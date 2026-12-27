import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 6510338081)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 1663051) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 123709085573321) (lf 9372026984762366017710)) (node (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 12691900407449651839000) (lf 16980476092))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (node (lf 11879686315) (lf 136354475212896) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 6913024035)) (node (node (lf 1253401) (lf 3539287) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 129207314768067) (lf 1941613)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 6107586579) (lf 132507192074449)) (node (node (lf 10847144912193109418018) (lf 139650191573046) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823350956091) (lf 14698496154) (lf 140203773386943))) (node (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 138554169589866) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 15638257831)) (node (node (lf 828750302635278472) (lf 3162467) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772698647) (lf 15906480325) (lf 1080994218401956012)) (node (node (lf 10625612834976808796184) (lf 128653061865496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399583387) (lf 6376054807) (lf 9445818463007429755056)) (node (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372703) (lf 1826911) (lf 141303956250849))) (node (node (node (lf 46732801187861) (lf 3473719) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 5436416071) (lf 136905372803303)) (node (node (lf 120409073868947) (lf 3309935) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 16040730831) (lf 69826438291503)) (node (node (lf 6644080675) (lf 131952670539816) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 6510272537) (lf 2039929)) (node (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 123710025162959) (lf 3293443)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 139652339056726) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 141302345490641)) (node (node (lf 10256777031044749778962) (lf 3342663) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607913) (lf 50033081278531) (lf 13355938164705535475786)) (node (node (lf 846764701413228692) (lf 3187075) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288719513) (lf 132505178579145) (lf 1974385)) (node (node (lf 98967322140834) (lf 105565330604086) (lf 98967322140834) (lf 98967322140834)) (lf 139101174472861) (lf 51133398278219) (lf 210015244632126))) (node (node (node (lf 1679533) (lf 3457315) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 1917034) (lf 11879686309) (lf 11879686309)) (lf 1459208065542299714) (lf 1892455)) (node (node (lf 1677893641) (lf 3359067) (lf 1677893641) (lf 1677893641)) (lf 11363446580124630417428) (lf 1679437) (lf 68727060930637)) (node (node (lf 10671579287) (lf 92369177608216) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 51132995624981) (lf 132507057856689)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956063) (lf 53332555816989) (lf 141304359002337))) (node (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (lf 12027736546106405347394) (lf 1908841)) (node (node (lf 50031738740763) (lf 3457383) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947542) (lf 6376005711) (lf 62129856929895)) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 52232641372183) (lf 203416228479026)) (node (node (lf 89464347790445215167578120) (lf 131954281152576) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309487) (lf 69825498701903) (lf 9482770506747171700960))) (node (node (node (lf 117108525670547) (lf 3440955) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 128107132035271) (lf 136904835915945)) (node (node (lf 2214830107) (lf 3457393) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 14966972615) (lf 132507192090831)) (node (node (lf 6644129827) (lf 100067638165556) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 6510256201) (lf 17249018041)) (node (node (lf 8560118009301034123400) (lf 123159530176596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238511067168) (lf 122610245099727) (lf 3482023)))) (node (node (node (node (lf 40134926082057) (lf 3227925) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 128657491050586) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 140752589668560)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (lf 1080969475564880040) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 1080978823360118984) (lf 62129722695761)) (node (node (lf 30239321546787) (lf 119858981978166) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401697964) (lf 12765570287955625000986) (lf 1720444884026638398))) (node (node (node (lf 647215) (lf 3309861) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 2080894) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 56631493189671)) (node (node (lf 88520954929289) (lf 3277149) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 7315529805) (lf 132507057873101)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 14295793812) (lf 141303419314353)) (node (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 53332555767885) (lf 141304358904001))) (node (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 118211393167559) (lf 66527500755017)) (node (node (lf 10404369013426501156891) (lf 3441003) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 7449731147) (lf 62129856897071)) (node (node (lf 123708011454621) (lf 105564391079976) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 14430036119) (lf 2039991)) (node (node (lf 128104447402149) (lf 116561655005256) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866527) (lf 69825364451359) (lf 9482770504547611443392))) (node (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (lf 11216124826914795126824) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 1712209) (lf 132507192058031)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 5704851481) (lf 208915598770268)) (node (node (lf 58827831861283) (lf 131955623329876) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389105) (lf 140202699612319) (lf 3227913)))) (node (node (node (node (lf 13423018121) (lf 3277079) (lf 13423018121) (lf 13423018121)) (node (lf 4094042157) (lf 1835104) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 1153045214564843680)) (node (node (lf 963857191877664914) (lf 3391829) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187619) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 5704933443) (lf 13577312605488510795824)) (node (node (lf 56628540137507) (lf 128655075131446) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808193998979228) (lf 122610245001371) (lf 141304358756543))) (node (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 138553901154406) (lf 3288719403) (lf 3288719403)) (lf 116561924391109) (lf 13208337187768711561254)) (node (node (lf 101715631349897) (lf 3342687) (lf 101715631349897) (lf 101715631349897)) (lf 103366241058964) (lf 13758980293) (lf 139104396091597)) (node (node (lf 35736342749209) (lf 119856968712216) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051482) (lf 14295793812) (lf 9445818464107210014896)) (node (node (lf 1035927981531652258) (lf 109964048269376) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691405487) (lf 68725987057693) (lf 141304224751809))) (node (node (node (lf 29138736029715) (lf 3522869) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1035941177416278210) (lf 66528037642281)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 100949364644900102929465414) (lf 61030076833839)) (node (node (lf 1008911880453079196) (lf 119858042454056) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860085) (lf 8120885333) (lf 1892567)) (node (node (lf 101716705222793) (lf 126457259802696) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751548574) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 954862087519248530) (lf 3408193) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783085) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 1474612) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 8120967193) (lf 17181941996)) (node (node (lf 129204361732267) (lf 119861129461846) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 9371950412022486253726) (lf 3260685))))) (node (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 129204361715875) (lf 131955757547606) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 6510321745)) (node (node (lf 47832446984211) (lf 3227973) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 50032947060803) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 1794139) (lf 2089087))) (node (node (node (lf 147339658756124) (lf 3178785) (lf 147339658756124) (lf 147339658756124)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 7181459523)) (node (node (lf 18143619768341) (lf 3178841) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 102157552558725185994768402) (lf 132507192074417)) (node (node (lf 96218610196643) (lf 105565599039546) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 122060489179290) (lf 1153061708313116862))) (node (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 139653681234026) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 828750302635262088) (lf 3359079) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638307680295) (lf 1062963875027697860) (lf 1135037413930401964)) (node (node (lf 10625756950164884652056) (lf 131951596797976) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105015911211163) (lf 52232641470535) (lf 811091)) (node (node (lf 57727649128485) (lf 1572928) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117047) (lf 53332690034775) (lf 141303956250817))) (node (node (node (lf 10182981046451145187346) (lf 3522871) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 35737416622121) (lf 5436416009) (lf 132506789404873)) (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 8120885321) (lf 8121032761)) (node (node (lf 8560118009301034123428) (lf 139651399532616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738222010417) (lf 123710025162911) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3522835) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 123159932829786) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 123710025113761)) (node (node (lf 87421443301523) (lf 3162443) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544936) (lf 58829979607107) (lf 13355938164705535475754)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 132506252353741) (lf 62129856946281)) (node (node (lf 98967590576290) (lf 109963377180726) (lf 98967590576290) (lf 98967590576290)) (lf 139100905971885) (lf 51133398278171) (lf 210015244501054))) (node (node (node (lf 13691617436) (lf 3178789) (lf 13691617436) (lf 13691617436)) (node (lf 12685025453) (lf 1966192) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 61029942616103)) (node (node (lf 88520954929301) (lf 3391835) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 6241755211) (lf 68727060930605)) (node (node (lf 12819095707) (lf 98966247473176) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594008) (lf 6241820693) (lf 141303419347153)) (node (node (lf 127005338443943) (lf 1523770) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705591) (lf 68725718605909) (lf 141304359002305))) (node (node (node (lf 5570256915) (lf 3211569) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 66528037642343)) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (lf 11437233557518980268054) (lf 7449747535) (lf 69826572574827)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 103366643761306) (lf 12617996332616565440534) (lf 2089209)) (node (node (lf 89464347826477860678582280) (lf 136352327729216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 69825498701855) (lf 9482770506747171700928))) (node (node (node (lf 117110136283283) (lf 3522875) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446957) (lf 114912455614601) (lf 128108608430249)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 16040714439) (lf 132507192090799)) (node (node (lf 87650737709102135901454371) (lf 102266661453876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 8120967253) (lf 16712016057)) (node (node (lf 8560118009301034107016) (lf 1736788) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208974138999439392) (lf 140202699612375) (lf 3547567)))) (node (node (node (node (lf 145140366901257) (lf 3277077) (lf 145140366901257) (lf 145140366901257)) (node (lf 4094009387) (lf 131956025983066) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 123709957996704)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (lf 1080969475564863656) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 1080987069898670284) (lf 62129722499121)) (node (node (lf 56627600613411) (lf 123157516910646) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401697948) (lf 12765570287955624935450) (lf 17249067247))) (node (node (node (lf 148439304618014) (lf 3162407) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906349229) (lf 128658296356966) (lf 15906349229) (lf 15906349229)) (lf 112163609419970) (lf 61029808136231)) (node (node (lf 88520954912905) (lf 3342685) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524836) (lf 7315497029) (lf 132507057873069)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 1745044) (lf 132506789224625)) (node (node (lf 1035923583082487970) (lf 136351925076026) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823216672799) (lf 68725987057749) (lf 141304358772929))) (node (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 127007486189767) (lf 66527500754985)) (node (node (lf 102815008792731) (lf 3457387) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 6375989319) (lf 69826572574799)) (node (node (lf 123708011454617) (lf 109962437656616) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 122060220711062) (lf 2089191)) (node (node (lf 128104984289447) (lf 117661166649416) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 69825364418639) (lf 9482761497348356702400))) (node (node (node (lf 117110136348821) (lf 3309887) (lf 117110136348821) (lf 117110136348821)) (lf 11216124835161333678124) (lf 128107132035209) (lf 136904835670185)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 62127843434569) (lf 140203907735759)) (node (node (lf 93469629776035) (lf 117659824472116) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 8120868889) (lf 208915598770236)) (node (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 8265145767599913156766) (lf 3178765)))) (node (node (node (node (lf 13423149193) (lf 3162395) (lf 13423149193) (lf 13423149193)) (node (lf 7315267629) (lf 126458870415456) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 140752589553824)) (node (node (lf 963870386017198226) (lf 3424597) (lf 963870386017198226) (lf 963870386017198226)) (lf 3557187603) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 5704933395) (lf 13577312605488242360368)) (node (node (lf 56628540203047) (lf 131953610063926) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 14899962058) (lf 17114718431))) (node (node (node (lf 13825851550) (lf 3424553) (lf 13825851550) (lf 13825851550)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 720660063086346376) (lf 3375457) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 15906480331) (lf 139104396091565)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 11584825526706189451290) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 68725718556749) (lf 141304224686305))) (node (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 1035945575865450695) (lf 62129453998121)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 14027448523) (lf 69826438324303)) (node (node (lf 1008911880453079192) (lf 123156577386536) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570860077) (lf 5839167513) (lf 1892535)) (node (node (lf 128105521225897) (lf 128656283091016) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 123710025195727) (lf 3219847))) (node (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 1044945627757707400) (lf 1117020816129196200)) (node (node (lf 6241624093) (lf 3375481) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 12396644407632502292552) (lf 140203773485263)) (node (node (lf 1315075283132653602) (lf 126455917625396) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 139100906021045) (lf 8120770585) (lf 140754468831420)) (node (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 1843297) (lf 3293453))))) (node (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (node (lf 129205167055019) (lf 136353804124246) (lf 129205167055019) (lf 129205167055019)) (lf 141300197630113) (lf 6510321697)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 58829040083011) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 132506252353743) (lf 9372026984762097385646)) (node (node (lf 810742502202319010) (lf 139650057355316) (lf 810742502202319010) (lf 810742502202319010)) (lf 139101174472885) (lf 52233044189259) (lf 69826438225983))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 7181459491)) (node (node (lf 1677910025) (lf 3277145) (lf 1677910025) (lf 1677910025)) (lf 11363464596172608782372) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3506559) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 1744981) (lf 141303419347177)) (node (node (lf 100616656707747) (lf 116560715481146) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956087) (lf 53332555817037) (lf 141304359002361))) (node (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 136355548954736) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 15503777959)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 123705863954589) (lf 136349643374616) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637226) (lf 52232641470487) (lf 811059)) (node (node (lf 57728185999397) (lf 126456722931776) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117039) (lf 69825498701915) (lf 141303956119745))) (node (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 14966972619) (lf 132507192090855)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 5839069209) (lf 206716307046456)) (node (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 140202833862863) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 1785946) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595480224) (lf 141302345490593)) (node (node (lf 100615582834835) (lf 3195211) (lf 100615582834835) (lf 100615582834835)) (lf 1080961229026328744) (lf 12175256455500821782594) (lf 13355938164705535279146)) (node (node (lf 2214846491) (lf 3375485) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 98967590600869) (lf 116560447045686) (lf 98967590600869) (lf 98967590600869)) (lf 139100905971869) (lf 52232909905995) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3195173) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 2031736) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 61029808365639)) (node (node (lf 84122774184073) (lf 3440987) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 7315497035) (lf 13429734148749316948012)) (node (node (lf 14966579355) (lf 100065759117336) (lf 14966579355) (lf 14966579355)) (lf 9150418326558640242840) (lf 12544200348022960848916) (lf 141303419347121)) (node (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 68725718605901) (lf 141304358969569))) (node (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 62129454243913)) (node (node (lf 10404224882845128286226) (lf 3211625) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835849238) (lf 5302214727) (lf 69826572574823)) (node (node (lf 106113677893785) (lf 100066832859176) (lf 106113677893785) (lf 106113677893785)) (lf 104466155389082) (lf 14967038151) (lf 2040039)) (node (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 69825364451415) (lf 9482770506747171569856))) (node (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 16040845519) (lf 140203907735783)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 6510256153) (lf 140754200363192)) (node (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 122610245099679) (lf 3383707)))) (node (node (node (node (lf 110512261243017) (lf 3211543) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234859) (lf 136354072559706) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 140752589668512)) (node (node (lf 118209782161559) (lf 3342673) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 5839167571) (lf 13577312605488510992464)) (node (node (lf 56628003282983) (lf 1490998) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401632412) (lf 12765561280206010400794) (lf 17249067231))) (node (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 131956831289446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 116561655931074) (lf 13208364209916567371846)) (node (node (lf 101715631349909) (lf 3211615) (lf 101715631349909) (lf 101715631349909)) (lf 103366442524820) (lf 7315628109) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 14295793812) (lf 141303419117745)) (node (node (lf 1035927981128999074) (lf 138550948364346) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 96111964126363120197550110) (lf 53332555767837) (lf 141304224751857))) (node (node (node (lf 84672462880915) (lf 3424565) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 7449731143) (lf 69826572574767)) (node (node (lf 864779649745649816) (lf 116559507521576) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504365) (lf 6510272597) (lf 2089175)) (node (node (lf 128105521160359) (lf 123158724870216) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 810733705035423890) (lf 3350935) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124835161333661736) (lf 1044949476249747652) (lf 1117024664621465800)) (node (node (lf 6241394717) (lf 3506547) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 8120967241) (lf 208915598639164)) (node (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 9371954918371161129118) (lf 3195149)))) (node (node (node (node (lf 368669) (lf 3195163) (lf 368669) (lf 368669)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 5570650179) (lf 7181492323)) (node (node (lf 963870386419859607) (lf 3408215) (lf 963870386419859607) (lf 963870386419859607)) (lf 3959873587) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 6107619411) (lf 13577312604388730732592)) (node (node (lf 10846928735012546469922) (lf 136351656640566) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356244535) (lf 14899962010) (lf 17114718399))) (node (node (node (lf 1204243) (lf 3457321) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 131957099724906) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 13208364209366475784230)) (node (node (lf 828750302635278484) (lf 3490145) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 14027432133) (lf 1135039063399416012)) (node (node (lf 53330676293661) (lf 1245208) (lf 53330676293661) (lf 53330676293661)) (lf 11584834533905444192282) (lf 5839151127) (lf 9445818464107209818288)) (node (node (lf 26940786663461) (lf 117660629778496) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117051) (lf 68725718556701) (lf 141304224686273))) (node (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 1035945575865442498) (lf 66527500509225)) (node (node (lf 120407194820755) (lf 3162479) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 14027448519) (lf 69826438324271)) (node (node (lf 2617548835) (lf 1376296) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 6510272585) (lf 1761463)) (node (node (lf 128104984289417) (lf 131954818023496) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588483047582) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 30238247673875) (lf 3522881) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 1044949476249747592) (lf 1117024664621220008)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 12396716465226540220488) (lf 140203773485231)) (node (node (lf 95119098552483) (lf 128654940913716) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 12691900401952093700120) (lf 17181941948)) (node (node (lf 129204227498147) (lf 1753174) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 6510338141) (lf 3326221))))) (node (node (node (node (node (lf 141841429446674) (lf 3293455) (lf 141841429446674) (lf 141841429446674)) (node (lf 129205167022243) (lf 138552827412566) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 12986944728738600452128)) (node (node (lf 10256632915856673923090) (lf 3227975) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132504104607917) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 123709085556937) (lf 9372022478413690945710)) (node (node (lf 94569275629730) (lf 102266795671606) (lf 94569275629730) (lf 94569275629730)) (lf 139101174472877) (lf 52233044189211) (lf 210015244632158))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 1884262) (lf 15906218155) (lf 15906218155)) (lf 111063963566275) (lf 13060772241828601151522)) (node (node (lf 2214797333) (lf 3293529) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3539327) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 5704933397) (lf 132507057856721)) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956079) (lf 68725987057755) (lf 141304359002353))) (node (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 12027664488512367419458) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3424615) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947558) (lf 5436465223) (lf 1957999)) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 47834326425623) (lf 679987)) (node (node (lf 89464347826477860678582308) (lf 128655746220096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117023) (lf 69825498701911) (lf 141303419248833))) (node (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 110514274869385) (lf 136904835915977)) (node (node (lf 981886983818403986) (lf 3441009) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772715033) (lf 16040714443) (lf 140203907735787)) (node (node (lf 6644097059) (lf 139649252048936) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 8120885273) (lf 17249018089)) (node (node (lf 8560118005452542083208) (lf 119860995244116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 140202833862815) (lf 3449251)))) (node (node (node (node (lf 13020446866) (lf 3195157) (lf 13020446866) (lf 13020446866)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 141302345375905)) (node (node (lf 118207768879251) (lf 3457359) (lf 118207768879251) (lf 118207768879251)) (lf 1080969475564880044) (lf 12175328513094859710530) (lf 13355929156955920744490)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 1008921229322191048) (lf 62129856913489)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 12765570287955625001034) (lf 1720444884026638398))) (node (node (node (lf 647199) (lf 3227941) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 2064508) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 61029808365607)) (node (node (lf 101715094462613) (lf 3490139) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 6241787981) (lf 139104396091627)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433495704) (lf 1745092) (lf 141303419314385)) (node (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 68725718605853) (lf 141304358904033))) (node (node (node (lf 10134659219) (lf 3326257) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 62129454243881)) (node (node (lf 10404368998033204142098) (lf 3391851) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579116744491030) (lf 6375989323) (lf 62129856897103)) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 14967038103) (lf 2040023)) (node (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 69825364451407) (lf 9482770506746634698944))) (node (node (node (lf 117108525703317) (lf 3211583) (lf 117108525703317) (lf 117108525703317)) (lf 11215908654132681343016) (lf 114912455598217) (lf 136905372803241)) (node (node (lf 6241361947) (lf 3391859) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 8120868937) (lf 2072701)) (node (node (lf 32438613270563) (lf 128657088397396) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744829) (lf 140202699612367) (lf 3178761)))) (node (node (node (node (lf 11275534473) (lf 3227927) (lf 11275534473) (lf 11275534473)) (node (lf 3288703013) (lf 139652607492186) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 1153045214564843680)) (node (node (lf 819742003801809042) (lf 3277139) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959857203) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 6107603027) (lf 13577312605488510992432)) (node (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 12765570287405265141786) (lf 141304358887647))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (lf 116561924366530) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3318163) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 14027432139) (lf 139104127639725)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (lf 11584834534455804051498) (lf 14295793812) (lf 9445818464107210014928)) (node (node (lf 1035927981531660455) (lf 139650460008506) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691405495) (lf 68725987057741) (lf 141304224751841))) (node (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 118211393151171) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 3195245) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 7449862223) (lf 69826438324327)) (node (node (lf 1008894837821505688) (lf 117659019165736) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064504349) (lf 5839167561) (lf 2089143)) (node (node (lf 128104984289445) (lf 1638472) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 105784551419033653416149022) (lf 3187075))) (node (node (node (lf 954848893111279762) (lf 3375425) (lf 954848893111279762) (lf 954848893111279762)) (lf 97318524526761) (lf 936859236700815496) (lf 1117024664621465768)) (node (node (lf 4093878293) (lf 3539315) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 123157382692916) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 6510157849) (lf 141304224653501)) (node (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 9371954918370892693662) (lf 3244301)))) (node (node (node (node (lf 630813) (lf 3244315) (lf 630813) (lf 630813)) (node (lf 7315365933) (lf 131956428636256) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 6913024067)) (node (node (lf 963870386419851410) (lf 3424599) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405347) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 6107586627) (lf 141303419363561)) (node (node (lf 10847144907794660253730) (lf 138550679928886) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738356244511) (lf 122060489179290) (lf 17114587327))) (node (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 16040927463)) (node (node (lf 828746454143238280) (lf 3514795) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638441930791) (lf 15906513101) (lf 1135039063399415980)) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559963) (lf 6376054855) (lf 9445818464106941382832)) (node (node (lf 31339370061863) (lf 119859653066816) (lf 31339370061863) (lf 31339370061863)) (lf 106115691372719) (lf 105180088500219139439820828) (lf 141304224555201))) (node (node (node (lf 46732801155093) (lf 3424567) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 1646665) (lf 13282160193960348811304)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136309) (lf 14966989007) (lf 69826438291535)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 8120967255) (lf 1144050660230742198)) (node (node (lf 128105521160329) (lf 136352864600136) (lf 128105521160329) (lf 128105521160329)) (lf 9371806279240076607646) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 30238650343447) (lf 3547567) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 1044949476249731208) (lf 1925227)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 114912858317001) (lf 9372026984762366017742)) (node (node (lf 99517145063587) (lf 131953475846196) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 12691900407449786056728) (lf 140754468831420)) (node (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 6510338129) (lf 3162383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2882528c0ff0055 0x294e4f98a050aaa 0x29562b5855913f5 0x29544f2855f13d1) (w 0x2862529ca5314ab 0x29664fe8a578abe 0x28b4513864b1455 0xb7c172896c94b7)) (q (w 0x2624178896894bb 0x158c4c74a5f94ba 0x158c4ea4a619316 0x15d44e94a638abe) (w 0x2532531ca6313f6 0x2622532c98905f2 0x1c429a4a6785e2 0x29ae325876494d3))) (q (q (w 0x1a62536c30d0181 0x1f9c4894a6f8846 0xca539c77114e3 0x242c4004a759002) (w 0x29de00380330fb2 0x109a53cc1990336 0xd8c3b94a7b8936 0x29fe1d5878894fb)) (q (w 0x166a540c36f068d 0x2a1624f8a838bde 0x2a1e35b86b50055 0x23ec544c91d10b5) (w 0x1fca546c2c71517 0x1c01187d51212 0x2a46250869c951f 0x18da549c7d5000d)))) (q (q (q (w 0x1f6c3fa4a958d92 0x200454bc0230fb7 0x2a6e24c802a9533 0xaa54ec25902e5) (w 0x1a6c34f82330976 0x2a861be802a953f 0xdfc5434aa386fe 0x1f9442982a6954b)) (q (w 0x17c42f7803a954f 0x2aae0cb82c69553 0x1672556c0810591 0x4cc2ce4aaf81c2) (w 0x23ac4644ab1868e 0x29e2430c8611193 0x23f2559c0850106 0xf3c01d4ab59222))) (q (q (w 0x12ec3bc4ab787a2 0x2aee25d85a09573 0x2af625d82270055 0xea55fc25d0075) (w 0x81c34f4ac18dde 0x2afe2758abe9587 0xa9c1f380a30591 0x1f9c428887710be)) (q (w 0xa5448d89210fda 0x2b161c0802a8147 0xa92461c91d1185 0x2112563c29706b2) (w 0x2ad4429484591be 0x221e47c8886956b 0x2192564c9011241 0x219619b87ed8fda))))) (q (q (q (q (w 0x18d241bc8f9106d 0x169c3ba4acb887e 0x23fc48088e6959b 0x2b4648e891a959f) (w 0x2b563c48ad391f6 0xaa44cc9111131 0x1fac42c4387870e 0x2b5e144841090b3)) (q (w 0x2a023f2c7e51189 0x24444874ad9877a 0x1dd456ec8fd15b7 0x2b86217852e95bf) (w 0x1d24428891d11d9 0x1fa63f4883c95c7 0x18da41ec3530ee9 0xd1a572c9031192))) (q (q (w 0xa242074ae786f6 0x2bae369878695d3 0x2072576cad30f15 0x33c400881d9216) (w 0x135c3c44aef8066 0x240443d4af18f16 0x242440d4af391fe 0x2bd631587649037)) (q (w 0x21da3f3c7e711fd 0x14ba42dc85b123a 0x1b5c31e4af78862 0x2b26564878895f3) (w 0x2b5653586cd15a9 0x214a57dc6bb0055 0x132c3c348539222 0x2bf642988788997)))) (q (q (q (w 0x22ea57fc2590075 0x1e2a45dc78715a2 0x29c442a4b018b8e 0x2bee35c8afa94e3) (w 0x20ea581ca710ee9 0x1b7c3c3483b9202 0x2c1e1c2877c960b 0xaa2584c0e10699)) (q (w 0xd6419c4b0b852a 0xcc3f18808961b 0x101a404c8b90fc7 0xaca45cc3130512) (w 0x1ae40154b0f86de 0x2c4e1898ad69623 0x132a58ac31315d1 0x110431a44cb8992))) (q (q (w 0xe341c58b10962f 0x201446f88709623 0x227a438c033076a 0xe943c5489f9202) (w 0x243258dc5c71633 0x2c7e3b88b1d95a2 0x79a590c3a50f11 0x2c960bf8b238346)) (q (w 0x2c9e3a082530e6d 0x1842560c6f11581 0xe1415a4b298bc2 0xc7c0a980c09657) (w 0xac1c4877c965b 0x1ae63bc86bb0d72 0xe1a35dc1510c29 0x1ef435c43878712)))))) (q (q (q (q (q (w 0xe4c01283908d73 0x108c25c84368723 0x222e484888a8727 0x23823c6c3a10f19) (w 0xcc3718807116e 0x2cbe02f82a691c3 0x2a4a598c3630ee9 0xe6c1a247d78fae)) (q (w 0x23fe53988fe9527 0xa92539c7f30045 0x2cce178829706a2 0x2c8259ac35107cd) (w 0xa541644b378dae 0x2a6654c80329673 0x217a3ecc90b0fb1 0xe9459dc2c71592))) (q (q (w 0x2041ce82c8967b 0x2d0636b8636967f 0x18d25a1c5c70f0d 0x1fac43e4b458dae) (w 0x249c43ec3e70fd7 0x2d263d38778968f 0x1fca5a5c7a70ef5 0x1236011848d1116)) (q (w 0x3023f9c6cb0f0d 0xc24060488b812a 0x24044634b4d812a 0x217a5a8c921169f) (w 0x2d4e490885f9202 0xe9458c8b55858e 0x18dc3f288ee96af 0x18da3f2c1970e92)))) (q (q (q (w 0x17c1544b59832e 0xca4038832e96b7 0x2d7e14a82a496bb 0x2d86364861d0c69) (w 0x1e1a47fc8ff0ec9 0x1dd25b1c771163a 0x1c1434c4b65963a 0x246c48e88e296cf)) (q (w 0x1e6e3cd869891c7 0x1dc248dc3590ee9 0x22fc45e4b698d46 0x200e4018032917b) (w 0x2ace1648ab3058d 0x2dae1a88297054d 0x23a25b6c3a10f11 0x248c38d88e991d6))) (q (q (w 0x2dc6569876496df 0x1e2a5b9cb510f0d 0x2b4c3c34b7596e2 0x2de6183841096ef) (w 0x226a431c87f10c5 0x13c04f489b9202 0xa925bdc0c10186 0x237c40c4b7d852e)) (q (w 0x2dfe0198087100a 0x2bea46ec90911b9 0x108c2524b81820e 0x1ffe48487fe9707) (w 0x261a5c2c3c50075 0xe3a5c3c297052a 0x1bd439f4b898456 0x23bc3a44b8b84fe))))) (q (q (q (q (w 0xa741ce82c691df 0xe3a5c7c2e1171b 0xa925c8c0270052 0xf2c55f4b93956a) (w 0x18ec56488c6957f 0x2b262ea878a918f 0xf5e1ec803507ad 0xf660808ab90055)) (q (w 0x2e562ce859b0466 0x943604b978efa 0xe844c44b99804e 0x2e7653f87891737) (w 0x2e7e14e83ab0671 0x2122442c9091109 0x1afa5d0c0330ffe 0x2a7a35ec6bd0052))) (q (q (w 0x1afe1a683450202 0x1c5c3b98adb11c9 0x2e96286873e9747 0x14744f34ba78f8e) (w 0x2eae24e84269753 0x2eb609080fd02ad 0x10225d7c16d0315 0x81c1a24bb1869e)) (q (w 0x2ed636b87869767 0x18da5dbc5070c25 0x55a5dcc1990c42 0x243c3b94bbb824e) (w 0x169c3b8490f9222 0x2efe00a80c0977b 0xd12471c8e30e2d 0x5bc0c54bc182e2)))) (q (q (q (w 0x14407f80789787 0x2f1e339876c978b 0xd12440c90b1101 0x23e44414bc9840a) (w 0x8c3ed884a9107 0x1f6400347db84de 0x2f2e0d3818a8fb3 0x1cfa5e6c3750ef9)) (q (w 0x279a5e7c739097e 0x1a8c3b94bd18b4e 0x36e06d800e97a7 0x1fea5eac7e70ec9) (w 0x19d23fdc023116e 0x36c1a34bd78eb2 0x2f6e07c82a697b3 0x17602e836b054d))) (q (q (w 0xb1a5eec5cb0f15 0x8a124c24b0492 0x1dc41b583690b6e 0xdac3ba4bdf8ee6) (w 0xca5f1c5b917c3 0x1acc01547ff8ffe 0x1ba401d4be58d62 0x4b41a34be78dd6)) (q (w 0x243e48788fc97d3 0x2f7c35386a50045 0xcc400890b0fea 0x102a3facbe30db6) (w 0x2444467480181fa 0x2f7e2e689e6919f 0x21525f5c14b0075 0x2fb615288559202))))))) (q (q (q (q (q (q (w 0x234a5f7c0150185 0xb7455648d391d6 0x2fce24f84ee97e3 0x1a625fac01508f9) (w 0x1d025fbc49f0dee 0x1a625fcc73909c2 0x8c45d74bfb893e 0xaa5d7c1eb03d2)) (q (w 0x5b40dc4bfd8306 0x11da600c1eb17ff 0xbbc1f34c0389fe 0x8841474c05827e) (w 0x1f54484882a980f 0x187c310800702f6 0x2e0e25c8b828fab 0x2f0a604c317161d))) (q (q (w 0xc945df4bc38446 0x30361928bc69817 0x28a57cc61d15f1 0x1f7400340a385ba) (w 0x1f7e3ef80068fbb 0x8a003c7e1000d 0x1fdc01147e18ff2 0x8e3fe80228fef)) (q (w 0xca3fcc8050065 0x202c0264033900e 0x5ae414816a809b 0x148a26cc88f09b1) (w 0x23043134523912e 0x1ff647987488c4f 0x1d22402c8ed0e91 0x23d43a4480791e2)))) (q (q (q (w 0x1d2647b87489017 0x13620b5c8eb02d5 0x22fc45744d991d6 0x21ae43f886a9053) (w 0x22a2026c87f0099 0x2474402487f923a 0x219e4888866900b 0x23ba447c9111155)) (q (w 0x240440348979222 0x20ce4848832900f 0x189a41fc909107d 0x242c40746279212) (w 0x20b6485882c901f 0x2232420c90b1081 0x242c46b488d9216 0x1fc647c87f09153))) (q (q (w 0x205a408c8f91021 0x23e4417481791f2 0x1f7647c87dc905f 0x1f823efc8df0fbd) (w 0x237c3fc47e191be 0x229e45b88a68ff3 0xca003c8b7000d 0x21d44274033916e)) (q (w 0x8e43a8022909f 0xf9243ac24d180d 0xb840cb82c710b6 0x61242dc29d073a) (w 0x89c34f41858446 0xb841f248ab8d32 0x10cc29748af873a 0x61a45bc4a10932))))) (q (q (q (q (w 0x22fe15b82b5045e 0xc4449e48c180d6 0x19643b24311932a 0x6160b7818491af) (w 0x237e34c88ab0d89 0x225c31c85470595 0x9c0714547832e 0x25cc2af898091d7)) (q (w 0x15844a248ed92ee 0x25e2477ca21140a 0x2446048f19236 0x108c21788de9183) (w 0x157c2bc893691e7 0x23de110869a91eb 0x23d44fd85671275 0x28642d38a0c91eb))) (q (q (w 0x15e449e48f991e2 0x1a8c51449019432 0x242e32c8a2c9213 0x11da477c8f511dd) (w 0x15dc4ef49118862 0x24ca48eca21128a 0x24ea603c9d50af2 0x301e60385750af6)) (q (w 0x4c404c491d923a 0x1c7c3928698981f 0x1c1401a85f69823 0xeac3c54c1389da) (w 0x24264848a2a982b 0x305e4d18b19130d 0x1a2260cc12d01c5 0x1fcc4cc4c1b8d92)))) (q (q (q (w 0x2e6a60ecc151336 0x26225cdc78b182a 0x305a60fc3a10756 0x18745a04c179736) (w 0x4fe09f86069683 0x308627484e5084d 0x139434f88ab0411 0x2f9434c4c238072)) (q (w 0x81c5f2869a984b 0x26cc60a8a4c984f 0x96c0b94c29933a 0x15d44a94c2b84ae) (w 0x108c2d0495392b6 0xbac1748928985b 0x253417e892c985f 0xe0c15a4c2f985e))) (q (q (w 0x13d454c4c3180e6 0x81c35f44f589ee 0xe741a983e49867 0x137c274847c986b) (w 0x28842d38a14986f 0x30ee14e82c69873 0x289450485c3142d 0x17142e389f88b87)) (q (w 0x282c2e689fa987b 0x25322e1c5c3187a 0x25a261ec94b05be 0x30f661e82e905ea) (w 0x25b261fc3a11385 0x252a620c95105ea 0x310662082f905e2 0x29d4621c88d091d)))))) (q (q (q (q (q (w 0x311e44b891e988b 0x1d444ca4c49982a 0x200a626cc151897 0xeb45bf4817902e) (w 0x1126310844896ff 0x313e50c855513f9 0x1df4628c389150d 0x313c4f54c538ef2)) (q (w 0x31563ee881e989f 0x216a62bc297112d 0x32c547485b84da 0xebc1d68a9898b3) (w 0x3176132871a98b7 0x187462fc74d144d 0x312a630cc531452 0x2df41f281bd058e))) (q (q (w 0x270c1d082ed06a2 0x217c40387eb18c2 0x3134490892710aa 0xa5c28e8a59145a) (w 0x25e451889fd141a 0x31362e18a2f12ba 0xb22630c91f0f0d 0x204440f4c638756)) (q (w 0x434632c0cf00c6 0x30141f380e90082 0x1db2086c2a70672 0xbb41f24c058646) (w 0xeac5554c6784da 0x31ae5a98c3a98d3 0x31aa636c85f1875 0x30541d582db032e)))) (q (q (q (w 0x31be3f5892698d7 0x31c62aa855d13a1 0x31c44f4855713a9 0x147c0648a7698e3) (w 0x65c5a040c98a42 0x31d60bc82a498e7 0xbd43b24c7786aa 0xf9263cca3712be)) (q (w 0x319c5224c7b84da 0x70c1f24c7d92c6 0xbc4640cb3318ff 0xd4451b895f18f2) (w 0x2dde5bb876498f3 0x29da641c351054d 0x5aa642c1950326 0x200c3ee81f102ee))) (q (q (w 0x147c64286370db2 0xa5c30e88970a42 0x147c44b416b9192 0x270a643c62303e3) (w 0xe845158c898d72 0x23ec568878b0fe6 0x19744eb4c8b8eca 0x322e17a8c8a991b)) (q (w 0x194c647c759144d 0x17145064c8b9916 0x1d3c5164c8b9916 0x31345178c8b1923) (w 0x1d92645c95d1462 0x1f9c3f582a518fe 0x1e2c490892710aa 0x314c4e183a106a2))))) (q (q (q (q (w 0x28bc5068a290b8a 0x322c4ae8c9105ea 0x31365188c4d052e 0x2dd61d082f916e9) (w 0x25e263fc5210fb9 0x1f5a626ca19189a 0x10a2645c5190a36 0x1b3453f4415882a)) (q (w 0x324e2b589ea9923 0x2a5a63bc29718ed 0x1c6a2d8c5b50b62 0x21ac49345b584c2) (w 0x325e3658a7e992b 0x168464cc0511831 0x14cc083802b1572 0x1df43bc8233172e))) (q (q (w 0x325664a8338972f 0x2e5a64dc4e51705 0x1046324c9d8662 0x1df45ca877898cb) (w 0x2bbe1228aee972b 0x43264ecc9d13d5 0x215414b83a106a2 0x1fac48f88671242)) (q (w 0x3274517410d924e 0x15c2994c4d989a 0x215464fc2a7193b 0x168464c85369943) (w 0xe241c38ab90982 0x328665089209933 0x181a651c2f51459 0x1040674ca58282)))) (q (q (q (w 0x207442081f50676 0x4600881ca994f 0x32a615380eb0671 0xa9a655c82f02f5) (w 0x32b614b835700c2 0x312a657c1fd0d35 0x1d3c4fe4cb18756 0x32ca65ac5551967)) (q (w 0x1b2c4e44cb78b8e 0x1b344e24cb9938e 0x32f61a889c29977 0x219c19c8aef066d) (w 0x33063ae899c997f 0x330e2928a530ad6 0xb2412488170111 0x205c65f885c902f))) (q (q (w 0xa5c65682a700b6 0x205c0238338997f 0x214454487ed0592 0x28b265fc297197e) (w 0x91454c4cc58ad6 0x28dc3668a44998f 0x3a664c7590d72 0x1d744ca4ccb889a)) (q (w 0x171c667c9fd199b 0x334e65a8cc499a3 0xea66ac75d14a5 0xe744d04cd78bd2) (w 0x14545044cd9939e 0x31366698c4c99b7 0x2dfa669c3bf0075 0x146c3ec4b7f875e)))))))) (q (q (q (q (q (q (q (w 0x313450c4cdd8a32 0x25fc366897a989b 0x1df464c8b9499bf 0xeac6614c998ef2) (w 0x171c3ae8a049987 0x338e0fa833a99c3 0x14946618cd51325 0x1d744ab4cc38756)) (q (w 0x263a673c5c719cb 0x1554674c7510e9e 0x330e6618a190756 0x32b4153805b019d) (w 0xb6c6604ceb852e 0x15ac53a881d19d6 0x14942c1835914a6 0x16cc48d891310aa))) (q (q (w 0x33b60af817a9983 0x17242e58cc112b9 0x33be03082aa9983 0x2114678c68703e9) (w 0x5dc2938821100e 0x2df463b82a719d6 0x21161228855052e 0xd6442282db19d1)) (q (w 0x255a422c9130b06 0x172c66088450e9e 0x1e243c58b01048a 0x1fb45688339066e) (w 0xd642d9891b121a 0x33ac19c4845852e 0x244c48688550fda 0x21944284cc1852e)))) (q (q (q (w 0x29cc432cc77042a 0x246c3b985bb0b7a 0x1fe43ff88211982 0x29ca660c29706b2) (w 0xce42dd8ceb1036 0x219c6568c771236 0x248448f885515b6 0xa5c1ac8cc115e2)) (q (w 0x33c02d82aa99d7 0x1a1c0fa801d02f2 0x1fb419c833702d2 0x244c4868855100e) (w 0x211450c4687852e 0x21165188c4d1986 0x1600080050a45 0x33a291c3ab1999))) (q (q (w 0xa9c3f080411042 0x27f2661c29718ee 0x5dc54745238a46 0x28b2679cb7d18ee) (w 0x28b2291c5230abe 0x25405f4cf58af2 0x33e63ae89fc99ef 0x1ab267dc7511319)) (q (w 0x265a67ec7fb11b2 0x7d267fc7510e9a 0x188c3444d018d06 0x2a5c65384850d4a) (w 0x1e144018a750fba 0xebc14b83590b92 0x32c42914485875a 0x34160bc82aa9a07))))) (q (q (q (q (w 0x2534672c55f19c9 0xa5c4324d078756 0x1b7436a86ac90cb 0x219c66183389a13) (w 0x1e24490891f10aa 0x1fec53a88d91a12 0x1dcc2db8865152e 0x172c14b83591236)) (q (w 0x1645774d098b92 0xa9c19c83370f12 0x243442a87ed15a2 0xa5c1ac8d091226) (w 0x172685c5c90b96 0x2792686cbe314e2 0x330a687c5c70e9e 0x246c19c81150b6e))) (q (q (w 0x217c56d88670592 0x1e2c490891f10aa 0x160c14b83591a1e 0x21543f68ca89a1f) (w 0x32a65f18913121a 0x1044098cf500c5 0x219c15383390fc2 0x1e2c490891f10aa)) (q (w 0x1dcc2db88651a12 0x160c14b83591236 0x2044685806299eb 0x1042e580cf103e) (w 0x2b4415383390f16 0x244c48688550fda 0xa5c1ac8cf5103f 0xd646544cf58b06)))) (q (q (q (w 0x34266848ca9852e 0xd646848ca10f15 0x32a440f8ca1852e 0x27ac2c1829706b2) (w 0x3386670899c903f 0x6da684c5c719d2 0x17dc688c173006a 0xaac00784e502ea)) (q (w 0x15c033859d0b42 0x1d3c616892d1a27 0x1d44299852f0e9a 0x31414b8359145a) (w 0x219c19c833703da 0x1e2c490891f10aa 0xb6c17a82f31a12 0xa5c1ac89eb103e))) (q (q (w 0x1e2410e8cc6903f 0x219c5688b7d066e 0xa5c47e88fb10a6 0x34563a78962998f) (w 0x2bba68bc5fd1235 0xce419b87890082 0x21543f68ad1054e 0x172468b8913121a)) (q (w 0x32a414b83590b96 0x345e65587f695df 0xcdc108815f0b6e 0x2b6c4338b7d1236) (w 0x1e2c490891f10aa 0xa5c1ac8ca915de 0x339e6738c3c95df 0x34562e389571a2a)))))) (q (q (q (q (q (w 0x4020817b0555 0x18c67682aa9a33 0x33b617b82151a32 0x1d443a78c2d1a25) (w 0x30b6299852f0e9a 0x24a416e87511299 0x20bc6768963185a 0x7b410a87f71022)) (q (w 0xce419b85b7018a 0x219c48d8be30ee6 0x248448f885515b6 0x25545778d150f16) (w 0x31341ac8d03103e 0x207e4228583052e 0x21162df87e11161 0xce4153885510d1))) (q (q (w 0x219442280ef01f2 0xd6448d8773096a 0x207c50c4865852e 0x225c1218d00903f) (w 0x2bbe02080450676 0x28c2616c1171985 0x11c067481f903e 0x1ffc4114115822a)) (q (w 0x2c743c54ced8282 0x340e2d385c51236 0x2654689c75b144d 0x28b43b286531a2b) (w 0x169c48d89130fce 0x346665883ab141a 0x313468c8d031419 0x219c5774d19903e)))) (q (q (q (w 0xce42c3878a95df 0x23f447d886715a2 0x346668c8a189a37 0x258a672cce512b5) (w 0xeac4a68ce50ea2 0x256e4ad89591a06 0x339640f8c4d1a32 0x152a5e8c5b317a1)) (q (w 0x2dfc3ec88870892 0x107c0658a751006 0x201c2c7859109a2 0x1d74502851d0aba) (w 0x227c43f8ad10f0e 0x267448d8913121a 0xebc14b8a151872 0x313440f8d09075a))) (q (q (w 0x339416d82f505e6 0x286467282db1896 0x26443a88a148893 0x1d445104b7f9a06) (w 0xbd42248b7f1326 0x339440f8c4d05b6 0x112640f8c4d12b6 0x28c2241c4830b1d)) (q (w 0x12dc28744498892 0x65c5468764903f 0x11244bc495b8ca6 0x2a3614e8c628893) (w 0x2dfe1d783ad14e9 0xcda61cc6d518b9 0x31361ad8773042a 0x1a6a62ec4e90075))))) (q (q (q (q (w 0x1d6c4f64c6383da 0x1ef4672c9f10d9a 0x15e44f94d099376 0x15ac4aa4d198ada) (w 0x33244e54d1d92c6 0xb6c53f8cbf06a2 0x292c4ce8a050756 0x17242e585830ad6)) (q (w 0x347468c89eb0b8e 0x30a42b5898c997f 0xcc466a8cbf182a 0x32fe42081f49853) (w 0x12d454b4cc994ea 0xd5e1ab8bda9a33 0x33144fa8d091319 0x1e2c1d08787182a))) (q (q (w 0x279c2b58a1497b7 0x11246148bdb0b8a 0x1d745014bdb9432 0x1d744de4c299336) (w 0x28d2684c989198b 0x280c61d8759032e 0x1ef44e14d1d9852 0xd5e14b83569a3f)) (q (w 0x1ef44de875d183d 0x1e02614c3ab1852 0xd3c2528d21950e 0x108c25c82a7006e) (w 0x15c07f805101c6 0x14bc299859d0b36 0x26446348a0e9a47 0x348c2e1875d0eb2)))) (q (q (q (w 0x23f447d88531512 0x31a62e082970662 0x3472614c3a11851 0xce41a7878115f6) (w 0x31407f8a890fda 0x348c2ce853310a2 0x283a68ec2970662 0x30a468e85c30eb2)) (q (w 0x31a43b286530cb2 0xb1a634c5c105ea 0x241c1d58a7f15ea 0x21644a6895f1512) (w 0x348c3ae875910a2 0x31a44ac8ce712ae 0x170414b84490662 0x30ea57ac5c70b8a))) (q (q (w 0x194c0cb87651516 0x267c51c83ab1517 0x281c17a875d0eb2 0x171c5ed8af512ca) (w 0x31a61c3878095eb 0x28da673c3ab19c1 0x2a241638759032e 0x338416d8d2310a2)) (q (w 0x28542e38a050b82 0x258c5258ce70b8a 0x2f6c14b833115ea 0x26f43de8a0295eb) (w 0x3fc028807497b7 0xe8468f8a2a99c3 0x1b3468a4ce78f16 0x1e1c60a8ce71a3b))))))) (q (q (q (q (q (q (w 0x347257acaf50892 0x3292673c787182a 0x4b42d04ca589ea 0x2bd657a8a2e9a3b) (w 0x165a68fc42d001d 0x16422cbc5910956 0x1be401d4d25818e 0x2bd450c4d278dee)) (q (w 0x34a61d58aac95eb 0x3202086c2ed0219 0x2f6c6148c8186a2 0x27125edc65905ea) (w 0x28d41d587bd18f2 0x2f6c6898759132e 0x1d942af86530cb2 0x1fac42a844905ea))) (q (q (w 0x2bd449087e7124e 0x34923deca2f12ba 0x20fc0fa45a98b52 0x28643de8a2c95eb) (w 0x2f6e291878a8f7b 0x32a4292852319e9 0x1714291ca0d0a46 0x15ac4f587bd17b6)) (q (w 0x1dcc2db8cc697b7 0xd6447e8adb1236 0x18ac6364c299952 0x246c4a6895f1226) (w 0x1d942fe875d0eb2 0x2bc44ab85cb1852 0x341c58087890f16 0x148a580c7bd17b6)))) (q (q (q (w 0x247c56d891b0b4e 0x15ac4f587bd1602 0xbd44ae452392ba 0x28b450c85230f7b) (w 0x2c0668e859a8a47 0xa9a5edc4e30949 0xd546824c29869e 0x4344e14355852e)) (q (w 0x31b61d0878a821b 0xe84633c35118cd 0x16c44138ca498f3 0x29d22d8ca750ff2) (w 0x171436a86cb194e 0x2bc407581770232 0x31dc19c878b0f12 0x219c56882a716fa))) (q (q (w 0x21ec43c887710aa 0xd44176826d07ca 0x1ed451589c30742 0x112451782970f72) (w 0x266a652c95d0a46 0x5dc0fa4cc78ea2 0x3a41558cf58676 0x341600e829701e2)) (q (w 0x28ac683c6cd19fd 0x344e60a87870f86 0x13d40e28d070e35 0x15c15382ab0382) (w 0xebc1ac82970a66 0x1aac5f183ad0756 0x1c6a68ec3590ee6 0x70468a86cd0c06))))) (q (q (q (q (w 0x14cc02b82ab038a 0xa5c68e8ca105b6 0x28ac1ac891b0b06 0x248c42a8adb11d2) (w 0x32946898921123e 0x344e29184490f86 0x23e648f8adb11f1 0x28aa68ec5a71235)) (q (w 0x349622485230f86 0x123a695c6ab18b5 0x1474403858f083e 0x181c27c84f70afa) (w 0x15f46828cec8afb 0x2dfc4528841111a 0x317c291457d8ff2 0x23e469287870d9a))) (q (q (w 0x280a452cca51a26 0x33fa47cc5c70e9e 0xeac6684d058c9e 0x1041aa81f499a3) (w 0x5dc1554d138002 0x33c00e80eb03ea 0x1fe442388211a26 0x1e2436a86cb0066)) (q (w 0x1fb45688339066e 0x246c489890d10aa 0x17141ac82970bfa 0x334447c85c90b96) (w 0x329422488a50f86 0x4343c548a58a46 0x4362928c3f1a06 0xbcc68685c51a15)))) (q (q (q (w 0xb6c68448f9852e 0x319419c4cd185da 0x243442a87ed054e 0x33446548ca11226) (w 0x172c2e38c3f11f2 0x1494452810d0b8a 0x4366528359052e 0x22965638c2d19e9)) (q (w 0x248448f885510ce 0x1fec36988470f0e 0x27c435186ab18b6 0x1dcc2db85b30b4e) (w 0x34341d683591236 0x27aa47cc29705e6 0x244c42a82a700be 0xd6414b82f311f2))) (q (q (w 0x246c2d989ea91f3 0x316c36989f0985b 0x28aa632c5b70b66 0x16e46324ca18da6) (w 0x32842d88a2a98cb 0xe841d683af0b63 0x10542964cd18f0e 0x226c4408cdd100e)) (q (w 0x10546508b7e882b 0x18415581770ad2 0x31944f58cd1003e 0xa5c1ac891310aa) (w 0x22f44868ad10f0e 0x263220acc2d122e 0xeac2d9888199ca 0x22061d588809137)))))) (q (q (q (q (q (w 0x1b7c4cd875b1469 0x6840e44c658da6 0x1b34134870f03de 0x33c00984fd0676) (w 0x22543f888370c0e 0x1f8c4018ced103a 0x16c2b48c6516fe 0x5e41aa889b1102)) (q (w 0xa5c20a801d0042 0xeb41d583af06b2 0x244c42a883b0742 0x243456887870fda) (w 0x7be6168917117a 0x27c43f986d30af9 0xe841d683af052e 0x2dfa1aac78710aa))) (q (q (w 0x107c34280211886 0x201c2c785b11942 0x1d841aa85170b52 0x1fb41d083ad075e) (w 0x244c48b88bd10fe 0x24345688787052e 0x23e461681ef0b4e 0x29c4153402186b2)) (q (w 0xd562d98cfa83df 0x32b40bb805b0909 0x171456382a718ee 0x28aa20ac29706b2) (w 0x7140e085ff0e36 0x149c40344fd8556 0x2454469848502d2 0x16c067833b1226)))) (q (q (q (w 0x17245bf881d0b8a 0x1fb41ac83af00c2 0x18614b891b121a 0x1aac13485ff0e31) (w 0x1e1420a84fd00c2 0x1fb448a88d311d2 0x246c4898855121a 0xeac663829706b2)) (q (w 0x1f0c010835519f6 0xbcc59740218756 0x843a88c1e80c3 0xd56538891a8043) (w 0x1e2c48f8adb1859 0xb6c6548d0e882b 0x121668189e719f6 0x3374067817719dd))) (q (q (w 0x211c41086870a36 0x215401987f914ea 0xcdc12283391226 0x13f614b890d0fda) (w 0x246c4868ad10f12 0x172c2e484850b66 0x846818359082a 0x32942918449021a)) (q (w 0x1b2c65f402192ba 0x464122810d94ea 0x916578878902ee 0x1c52010c0211431) (w 0x16f469544158d52 0x246c3b986d30b76 0x216456889190f0e 0x2292224c35910a2))))) (q (q (q (q (w 0x1fec4238359052e 0x148e42a82a6890b 0x72a2bec1691a01 0x8451845a9847a) (w 0x1a1667085368b63 0x10ca2d8c5b112f1 0x1c3e21186878972 0x64c31b47198a5e)) (q (w 0xf0466941938c42 0x22065b787888fe3 0x1dca44dc21d0ee5 0xd6e1ad88a58d56) (w 0x23e62dc835d0ee9 0x245e2db86a90ee1 0x2dbe1ad88f914e6 0x220636a82651101))) (q (q (w 0x270c616c7bf145d 0xbd446b4c438742 0x2722632ca4b148e 0x31f2640ca451902) (w 0x320263ec9cb06a2 0xbd43b282f50cb2 0x1fac63287bf18fa 0x248449388550fce)) (q (w 0x3202621cc430f16 0x348c4dd4c818fd6 0x31ee1a88c7a9943 0x2df419c8245066d) (w 0x21544338ad118ee 0x91643d887910ee 0x17342ac8ca1137d 0xe842e082970662)))) (q (q (q (w 0x33143b288fd10a6 0x307c4e582f50cb2 0x15644dd4ca18742 0x1fac63e8c7b194b) (w 0x235c5164ca9920e 0x28346918ca9195b 0x32842e082970662 0x31f2654c5cd1456)) (q (w 0x1f9c3f58c7d91ae 0x32fe3c48921124e 0x31ec4e287591379 0x1b3465689070fd6) (w 0x28ac6508ca9197e 0xbd417689ca9953 0x241c43c8c7c997f 0x32a463ec85910a6))) (q (q (w 0x1f2c5158ca1197e 0x30b62d88c43185a 0xe8463d8c6f0f15 0x43608c810c9887) (w 0x339a637cc531451 0xbd446b88fb15a2 0x13ec0118894998b 0x33166628a2c998f)) (q (w 0x28aa668c5d90c29 0x187444b4cc5998a 0x33966918a0c99a7 0x214c14b833113d6) (w 0x339e17a88d711fa 0x1e22677c7ef0025 0x15646734cf58d96 0x5aa673c5c10b9a))))))))) (q (q (q (q (q (q (q (q (w 0x31bc51385cf0ba2 0x27ac4fe875919ca 0xa5c42985c10662 0x235c48188fd0cb2) (w 0x29fc68a416b85ea 0x314c51486cb0c3a 0x2e545068517112e 0xa5c47d8ad10b82)) (q (w 0xbd446b88fd02d6 0x28ac5168a2f19ce 0x32020b5cc2d198a 0x1e2c490892710aa) (w 0x32fc4e483a116ea 0x30b462189c2985b 0x310c4e54c2d997e 0x30b665f8c2d148a))) (q (q (w 0x28ac6548ca118f9 0x31ea616ccbf185a 0x273463283a115e6 0x5ac65f8c2d148e) (w 0x2bce0a98b4c82d7 0x30b60a983090815 0x1e22621c56313ad 0x31be1d68c658daa)) (q (w 0x31f64eb856f13d5 0xea122c24518f5 0x257263dc5e30bc2 0x1b34519416b82d6) (w 0x2652640c7870fe6 0x1d343a88a2718d6 0x12fc1c34c6b82d6 0x32863bc877d0c22)))) (q (q (q (w 0x20242eb4ca98b82 0x32a63e28ca89013 0x220653a8b7f1101 0xe3a5bfcca9145d) (w 0x1df40828ca98466 0x170419886150ef2 0xbb41224cbf8f6e 0x291c4e683a106a2)) (q (w 0x16c46358b7f197e 0x2cba0b5c16b052e 0x54c30a424585de 0x5ae0b5895c965f) (w 0x2dfe06580c700c5 0x31ae42c89071959 0x163a65fc86b1231 0x316a662c90d10fe))) (q (q (w 0x316a672c5ad0b5e 0x152a673c5bd0b76 0x1c6c19d84c7022a 0x7140bb81c103ea) (w 0x316a263c2ab052e 0x246c3b983570d52 0xd6446b88fd15b6 0x32b267dc6d318ee)) (q (w 0x1e2c49087e71946 0x2b4467d8786995b 0x31ac51688d711f6 0x5ac5158cad1946) (w 0x20fc2c38ce298d7 0xa5c1ac8a73090a 0x4646614ca386ae 0x5dc65183391a36))))) (q (q (q (q (w 0x31bc1ab86a90d46 0x246c3b9835b054a 0x2b6c429886715a2 0xbd446b88fd11f6) (w 0x28ac5168359052e 0x2bc408c8cc09947 0x1fb4568833918de 0x31ba656c359052e)) (q (w 0xa5c6758cc3192a 0x249c6374cc186b2 0xce454b886b14ea 0xd6c2c385ad0b5e) (w 0x173c1ac82971236 0x328c635486b8ba2 0x58c0e34c6b82d6 0xcc42341c782ee))) (q (q (w 0x1c2c0e38cc89947 0xcec3c386d30e1a 0x21443f487ed15a2 0xa5c1ab80ef10ae) (w 0x72a0e3c3ad075e 0x68438887130152 0x201c20d861f09b2 0x1f74031851f0912)) (q (w 0x12140bb8aef0b56 0x21544338ac7054e 0x248448f89231076 0x204c41b88470f0e) (w 0x1f843fb87fb0da6 0xeb414b81c718b6 0x1aa448d835b0756 0x2a61ac87730d46)))) (q (q (q (w 0x1f642d680c90905 0x3ac0208a97194e 0x29d442081f50676 0x1e1c3f981770da6) (w 0x2b4456382a718ee 0x243442a87ed10fe 0xd6414b80a91226 0x1602054c3ad075e)) (q (w 0x7d42798847114e 0x219c474833b0e36 0x1b4c3c3891f1246 0xbcc3b082970bf6) (w 0x33240e08177038a 0x219c15581930676 0x248448f8855169e 0x341467f86cd0f0e))) (q (q (w 0x17ec42280f901de 0x14ac26340c9852e 0x219c4748ce90a2a 0x248448f8923113e) (w 0x1b4c41088470f0e 0x339c22487e10ff6 0xebc14b80c90b7a 0xd6c48d80a9075a)) (q (w 0xd643b986a30d52 0x187c40340a98756 0x326065858b0fae 0x219c0c981f50676) (w 0x33fc490891f169e 0x1b4c42387871a0a 0x16bc67287fb14e6 0xd6c35486a30152)))))) (q (q (q (q (q (w 0xd6414b891b0ee6 0x33fa054c3ad0756 0x2b443c386cd0756 0x2a651580a9121a) (w 0x162c403861f19fd 0x9046618cf31876 0x1fec42381f5005a 0x2b1c0bb80ef10be)) (q (w 0xa5c1ac82a70082 0x64c06441c190aa 0x33fc422864f0d9a 0x29cc5a782970bf6) (w 0x33a064c2db01de 0x71601780311a26 0x5a41558529100d 0x13ea0e3c85502ee))) (q (q (w 0x193c31d888108c2 0x201c06780030c4e 0x322c01686d50482 0x16ac0e281c703ea) (w 0x208442388930192 0x1fec54b8a730382 0x1aa435180ef0fc2 0x1dcc1ad83370672)) (q (w 0x2d3c56d88671236 0x1e2c490891f10aa 0xa5c2fd8a2b0152 0x2c7443240a986b2) (w 0x2192064c5cf15e2 0x5dc08641c190d6 0xcdc19c8c6f0f12 0x1fb45688ac718ee)))) (q (q (q (w 0x436489890d10aa 0xa5c2fd80c90382 0x173c67540c986b2 0x33a20bbc02f0062) (w 0xce4434885f0592 0x330408c85d5023a 0x16ec1ac85ab052e 0x706064891b0b7a)) (q (w 0x71648d85ab1959 0x3240e288510381 0xd6414b8177021a 0x3bc42240c98192) (w 0x21ac19c86a9021b 0x219c48d877306b6 0x5de1ac829715b6 0x5dc48f8d070f11))) (q (q (w 0x110427d41778bf6 0x189c327871b0c76 0x71c12080cf0006 0x219c47483370672) (w 0x247c4918b4f100e 0x1b541328c6f1242 0x17542e9851514ea 0x29cc410889519d2)) (q (w 0x1a8c3f08023152e 0xd6c43585bb0b7a 0xa5c2fd891b0ee6 0x32416d817706b2) (w 0x724231871c8383 0x1aac134857f0cb6 0x5a40fa81a102f2 0x21044518837100e))))) (q (q (q (q (w 0x1ffc40185cd0a2e 0x1b2c36684fd14ea 0x31bc3c48af10232 0x1fb456883370672) (w 0x2454486883b11d2 0xa5c2fd81c11226 0xb6c0bb876106b2 0x28ac65880c905e6)) (q (w 0x5ac2d88c6b0152 0x3260b0817a8153 0x5860af821103e9 0x25720b4cab5054d) (w 0x1eec3be416b8152 0x686143873c82ef 0xe840b58c89145d 0x71647e87648383))) (q (q (w 0x24f20e3c5170b21 0x7264e18995185a 0x6a108c50b0c35 0x41c30d80c30a1a) (w 0xc24207822b072e 0x17344fe426582a6 0x106e2e7878684d3 0x2812224cafb0ef1)) (q (w 0x2ca2231c57b0aca 0x19743b244838a0a 0x122614b8c9e890b 0x28b2263c2f306b2) (w 0x1cdc32484d98eca 0x1e1c3b986c70d42 0x21645688919120e 0x18442e084c710a2)))) (q (q (q (w 0x143417987c706b2 0xbcc24489ea898f 0x12144eb448986b2 0xbcc42c8907145a) (w 0x12264f584c70912 0x7242d8816b0382 0x1f1c1d083ab0736 0x2442263c16b0b62)) (q (w 0x270a279c02b18ba 0x28b2263c3a1098e 0x1f1c0e444fd8ae6 0x5ac2d884fd1386) (w 0x131c1d083ab0736 0x131e2e78b048393 0x1222295c1530185 0xe440b585b109fa))) (q (q (w 0xcc40e0876f0392 0x1224132893c8913 0x1f1c1d5839b132a 0x7043b781c90722) (w 0x7060b585b10662 0x11ea0e4c61d1529 0xa6c1534265802a 0x47c53a405980b2)) (q (w 0x25a27ec4d30913 0xc54587457f8252 0x189e54b84fc8b03 0x168232dc12702a9) (w 0x1c462998ce1116e 0x1c6a389c7450549 0x7ca3f6c26d0cb2 0x184a120c24102c6))))))) (q (q (q (q (q (q (w 0x2b3c3b2483b8242 0xd4c42d48418e2a 0xd1c112834c90af 0xd34112839890cb) (w 0x2a9c42e486b868e 0x228e113834a9103 0x186a453c6c70e71 0x108422e48b78a1a)) (q (w 0x2a9e286847c952b 0xdf41bf84c10055 0x2b3e3be8ab58ef2 0xe340154aef972e) (w 0x111453b4b298716 0x19b423f4b978886 0x9c01286c2985b 0x317603882b498b7))) (q (q (w 0x187c16580830fb9 0x13942d04c6b832e 0x3226402890c98ef 0x22ba5b0c44116c1) (w 0x1b345d148af84da 0x32b61d282c6994f 0x1e22660c2050d35 0xa9a661c3b10492)) (q (w 0xb52664c36300b6 0x1df2671c1a9077e 0x1b1c3c74ce78f7e 0x1b4c2e4878699d3) (w 0xfa407983e499d7 0x1b2430e87e481e7 0x33ee1b783448fcb 0x340638a84610c69)))) (q (q (q (w 0x34161de83750689 0x65c1748ae511ad 0x341e40288fa95cb 0x17c42cd4d098eca) (w 0x1f84436836c9a17 0x21b62dd877086db 0x16441cd80c5068d 0xb22686c5c50f16)) (q (w 0x229203fc3b300fe 0x10406648a586d2 0xb2408e878a9a1f 0x1b6c3ff4d138766) (w 0x346e0f787729a2b 0x348e3e1866d0ed9 0x34963ba834f1a19 0x34ae3c58af11011))) (q (q (w 0x2cd2091c123013d 0xf9259ac2d9073a 0xb1c0de8d2d86c6 0x215442f87eb054a) (w 0xa5416c8921124e 0xd32697c363074a 0xf72698c205079e 0x134c31a4d3384ba)) (q (w 0x34de102834c9a6b 0x13248dc5b31235 0x85c1f2404d80b6 0x31d210bc35f054a) (w 0x13e438d435f86be 0x31d62d5877489f3 0x2a3a69cc37b0571 0x146c44b4a8f807e))))) (q (q (q (q (w 0x8ec1f24d3b8542 0x5940ae82a49a7b 0x34f61238d3c82bb 0x225a69fc14b0c25) (w 0x54c2034d418536 0xd8c5d14d438612 0x44c3c54d4584da 0x13b434c41138222)) (q (w 0x18843ee4d478b36 0x17343c54d498c3e 0x35361d48a989a97 0x1cda6a7c6c70d35) (w 0x98439d4d518a0a 0x355636b87889aa7 0x102c20387310f91 0x35662e98b049aaf))) (q (q (w 0x356e1b385af0ee9 0x33026aec5cd0fe5 0xd545634d5f8df2 0x3586337876c86ab) (w 0x1de26b1c7bf18a5 0x13242444d658f52 0xa545c987648913 0x40c2064b9385be)) (q (w 0x35a611182089acf 0x38a6b5c7bb0ef1 0x12e42514d6d8202 0x35c62e687869adf) (w 0xb1a6b9c4c10865 0x16726bac29505b2 0x1cc0724c7798ee 0xa7c3ee4d7780d6)))) (q (q (q (w 0x1f1c30d4d3b9a76 0x8fc53a4d798a1a 0x35ee3c48af10226 0x24643f5860107cd) (w 0x18042fe87748c03 0x35f614487408c03 0x1df26bfc50d0c21 0x2bea6c0ca87071a)) (q (w 0x360e3be877906fe 0x31fa6c2c0fd01c5 0xc7400b451f8a3e 0xd745394c7f8636) (w 0xd763b887750d52 0x1afa11ec23d18c9 0x2a763498231153a 0xaa632c2330055))) (q (q (w 0xacc6c3c37706f2 0xacc0838c649b13 0x81c34e4c65856e 0x26dc63989ae9b17) (w 0x29bc3434d8d930e 0x29be1bd83448d0f 0xad26c7c2890e71 0x3fc5404d9185fe)) (q (w 0x6726c8c3b71b22 0x11fa41cc0331072 0x7926c9c47d152a 0x1c42994d95834e) (w 0x366607085a09b2f 0x1df26cdc0e10695 0x86c1f24d9d8f52 0x3686250859a9b3f)))))) (q (q (q (q (q (w 0x2db26d1c3a51559 0x135c38a4da58d96 0x1dc15c44c98992 0x36a61a987729b4f) (w 0x1e226d5c6e10f11 0x1c5a6d6c6d50762 0xb326d7c6ab04d6 0x1fac1f54db185ca)) (q (w 0x36d62de87749b67 0x16b454b4db786ce 0x3e44224db98b5e 0x36f607a83e69b77) (w 0x11626dfc6af0ef1 0x171458c4459884a 0x86c10f83ea9b83 0x371621084369b87))) (q (q (w 0x1d26e3cb650f11 0x372e2198dc98016 0xb2a5f8c29517e1 0x1eac5834dcd852a) (w 0xc640388bee9b9f 0x374e00480789ba3 0x1e026eac2070d35 0x5bc0c34dd786f6)) (q (w 0x376e3e18c049bb3 0x1dca6eec3a51ae9 0x17245824ddf86b2 0x22be1a988ae9bc3) (w 0x2d0a6f1c3591a35 0x2a5c244462d8c5a 0x379e00480749bcb 0xd8c5afc2d916bd)))) (q (q (q (w 0x37ae1d58c3a9bd3 0x137623d84dd08fd 0x35a22bfc0530afd 0x138c22c4d6982de) (w 0x15f610a857c88b3 0x338a6f6c74b1461 0x19345b04ce3860e 0x2d1630e8b4496c3)) (q (w 0xd7a611c4ed1845 0x1e0c010435f85da 0x5ae151816a8043 0x2a2572c65315c9) (w 0x6ec0e040a98f06 0x34ee3a28d3a8383 0x1bfe37f80390e01 0x82380c2e31b45))) (q (q (w 0x1e0c0b540218546 0x2a60dd80a882d7 0x7023f2c64f0fc9 0x96c01d41c18546) (w 0x37be00a81e89b47 0x24226f8c01503d5 0x10da6f9c6a10d32 0x37d623d847d097a)) (q (w 0x22045564df788ba 0x37e608383989103 0x166a6fdc2050d7d 0x12dc2894dfd8726) (w 0x8041a24dff89b6 0x119c23584c29c03 0x27a42d58a0a88d7 0x14c0714bd197a2))))) (q (q (q (q (w 0x322664487709c07 0x38164b5829d12d1 0x163c12584d111c1 0x2b4443f878b0f0e) (w 0x382658e8c6c9c0f 0x176c01d4e0b9b52 0xac54e800e9c1b 0x128424c80d901c2)) (q (w 0x383e1178344953b 0x1e42708c4e915fd 0x79a709c897123e 0x2c746d44e15834e) (w 0x2f9439e4e1796da 0xa2a70cc60b02a2 0x2c7458c4e1b8442 0x14c6c24e1d8ee2))) (q (q (w 0x22c0074d858252 0xeac14e82ce9c3f 0x207e26d881e9c43 0x5a711c32517dd) (w 0x6bc01d4e2583b2 0x38a61c3877e9c4f 0x11da715c3c71709 0x19c43a04e2d802a)) (q (w 0x163c08c8d0e9c5f 0x58c57a41198b2a 0x3bc3518a731a7a 0x30ec19c8337096a) (w 0xa7441e8da906b6 0x23f44338adb06a6 0x241c3f588fb1512 0x343e0a9861895eb)))) (q (q (q (w 0x782415c8331055 0x1f1c6c74e31802a 0x37be3388dee9c67 0xea71ac6d712f9) (w 0x167271bc25d0266 0x16ac3b84e398256 0x38e60998e389c77 0x184a71ec10302a9)) (q (w 0x380a395c6150e56 0x12741054e038252 0x1f0c6b0449d801a 0x195431c4d618642) (w 0x1b345a14e3f832e 0x314a720c8c91246 0x36043bc4e438f72 0x391612a82089b03))) (q (q (w 0x822723c79d0d31 0x82634e869904ae 0x2fa2724c3a50f1d 0x13c04b4be98266) (w 0x3936543869a9c97 0xaea727c80f1049 0x1d92728c2330462 0xb2a57ac2e515ea)) (q (w 0x230c5448e3f0e8a 0x29241d289c89ca7 0x16617780589cab 0x29aa72bc22f0315) (w 0xbc45354d079a0e 0x222e186888a9cb3 0x198c37784530c8d 0x396e06c802a8ddf)))))))) (q (q (q (q (q (q (q (w 0x39761a2834703fe 0x289a1b6c21f06d9 0x14ca72fc95d0ca6 0x1bac01d4e6180ce) (w 0xb5c15b8c3c9cc7 0x399e0fd83449ccb 0x394015812b06fa 0x247c4338b9e9cd3)) (q (w 0xa7c0c88cac9cd7 0x87c6cf4e6d85c2 0x1e2457888e09b3f 0x255c17c89bc9cdf) (w 0x39ce3dd8d829ce3 0x39d61598b5d0571 0xaa73bc7a71b05 0x184a73cc37306e2))) (q (q (w 0x4ac0724e7b82aa 0x1cbc30a4e7d8696 0x341e30e8d069cff 0xea740c1371ba1) (w 0xe7457a4e838406 0x3a1600b847695eb 0x1ffc53a8db906b9 0xd6c3c58af10ba2)) (q (w 0x2b4463788fd15b6 0x1ffc1ae4db991f6 0x33961d7835b19ca 0x36e467286d30835) (w 0x23ec56d8ad118de 0x2c443bc4c6f91fa 0x5fc1594b118efa 0x1b5c5b98b4099cb)))) (q (q (q (w 0xf4c048813496e7 0x12d454743d38292 0x85c153815d01f2 0xb1c1648b3114fa) (w 0x215442f8adb0fd6 0x1e24490891f124e 0x2a3e1b182d9052a 0x196e30d865b0c21)) (q (w 0x36e617d82eb1311 0x36e449882e51259 0xf9457e82a49b73 0xf9c09b861495fb) (w 0x3462743c36310f6 0x2cc410d8d7b01ea 0x248469683e714fa 0x86e1b1887b1226))) (q (q (w 0xe94317861f151d 0x67c415817a951f 0xf941528217037a 0x2a6a0dec3631a7a) (w 0x20ae2ce859b01b2 0x2b1254dc1971999 0x1c9411a4ac58706 0x1af411a4d198e62)) (q (w 0x127c68c82911a7b 0xe401b802b01ca 0x156416f8cce9af7 0x7442c04e898eca) (w 0x114428083df08fa 0x24c5798aff04b2 0x11da745c015165a 0x3c283844d0856))))) (q (q (q (q (w 0x3a360c1817f0056 0x101c1b78e211355 0x1e0c0f0818f1d16 0x3a34579899500f6) (w 0x23c0a98bef00da 0x184a579c015165a 0xec2f08e8b8a02 0x54c0498af304fa)) (q (w 0x3332579c015165a 0x2bcc4e18e8d85ca 0xba46664af385ae 0x28644eb8af312ba) (w 0x15642b5856f13fa 0x1b415a4af38eca 0x345636e8d149d1f 0x181a748c2270689))) (q (q (w 0x9fc39d48bb9176 0x61c15d4e938dd6 0x11442a94e9580da 0x3a66114828c9d2f) (w 0x7a40f38229051d 0x3a6e0828154851f 0x1fda5d1c26d1745 0x8b41454e9d905e)) (q (w 0x38da74fc73f0e6e 0x94439e4e3789da 0x3a8e288861a9d43 0xea752c3b7068d) (w 0xf9a1e5c3c90796 0x15bc4994ea786c6 0x9f40f04ea98ae6 0x3ab60d482d49d57)))) (q (q (q (w 0x3abe04a830905a9 0x3ac6539881b0199 0x257265fccbf0671 0x1a8c6a24c8d991a) (w 0x31e0638c589a8b 0x186262cc1830575 0x5fc70a4eb38a1a 0xac5628e8e9c2b)) (q (w 0x3ade25b84269d6b 0x1a1a23cc42b08f2 0x168275ccc2517ca 0x7a275dcc771706) (w 0x103a75ec2890cca 0x84275fc27d077e 0x1b6431b42118f8e 0x233c46246d9832a))) (q (q (w 0x3b0e3e38d0e9d83 0x3b160138029072d 0x3b1e0948053013d 0x3092764c25907b9) (w 0xea765c02b0932 0x38f43094ecd8bda 0x35fc28687c70a66 0x364083834a9d9f)) (q (w 0x3b4e25788449da3 0x1f2a76ac2191089 0x167419f87810ece 0x8d40e981729daf) (w 0xd0c06c802b02fa 0x19d46fe8c770862 0x74e2f787530cee 0x74e0e9833f18ed)))))) (q (q (q (q (q (w 0x286276ccaa30f01 0x15b449b4edb8b66 0x24ea76ec9fb13ca 0x27a276fc5550ab6) (w 0x3b7476f89350ac2 0x74e3a581d29dbb 0xacc15c831900ed 0x3b862e38a189dbf)) (q (w 0xdd43e84ee39462 0x5ca772c7810ef2 0x28b2773c1810c82 0x17a42ed8ee994b2) (w 0x8d2776c59b1dd7 0x19dc1ee817d0506 0xe401b87590eba 0x3b8e77189fc9ddf))) (q (q (w 0x3ba2770cee113f9 0x124406c802b1dde 0x31dc1a1833f1dda 0xfe476b4eef83a6) (w 0x136c77786110c26 0x74c63b8eed0b32 0x362c37f84ee87f3 0x28942aa89f69daf)) (q (w 0x31cc4ca4a259412 0x2d3c5148a2712ba 0x1d44512878b1242 0x17a42e08d8b0736) (w 0x18745134a258bb6 0x2dcc5134eed9452 0x289476b4eef9452 0x12f423286670ce6)))) (q (q (q (w 0x192421b8393086a 0x28961fc81d3001a 0x1d276bc1b702e5 0xfd41db8c0916f6) (w 0xdc11a829107e2 0x171c50f42918072 0x27fa1f8ca491406 0x1a221faca1b0b8e)) (q (w 0x247c4678a290d96 0x3bb44848a311902 0x28bc5978ee31456 0x1d43a8876707ba) (w 0x19cc29982910302 0x10cc015874f08e2 0x166c2408491093e 0xe401b800d0012))) (q (q (w 0x1e0406c834303a6 0x28943a68c77067e 0xc6c159407587f2 0x289c5b089d68523) (w 0x2d3c5148a1f93fa 0x28ac5188c811242 0x320618d8ce4944b 0x25744ca819716e5)) (q (w 0x1d445188a29144e 0x13946c58a250ce6 0x192403a85c10bd2 0x1d61fc874d03a6) (w 0x74e14587cd0e79 0xfe62f485db14a5 0x10d2771c3930b36 0x1d40068ee30cda))))) (q (q (q (q (w 0x33840c08d889dc7 0x5642998b5d16f6 0xf361e6802b077a 0xf345aec7af0c21) (w 0x10cc23886710eaa 0x17bc541849109b6 0x31dc06c8037001a 0x28a436b8a26879b)) (q (w 0x23ec56887891de3 0x28b461e8ef38eca 0x1d7404b80711462 0x241cd85530a66) (w 0x3bca04bcee9006e 0x3bce5188a2d1882 0x18443e38d7b0302 0xac3318671012e))) (q (q (w 0x138c24f84db0866 0xe6c324859b0922 0x3641a1800d0012 0x31dc19f8781079a) (w 0x317204bc0751dc6 0x30f43b243cd862a 0x25e77580969af7 0x2d12531ca631459)) (q (w 0x27f451389d70882 0x3bae5a78ee39452 0x28c43c58ef59242 0xe6c77cc6491def) (w 0x17046c586610cda 0x12e4541859b0bd2 0x3404b866d0866 0xe4c2d0407580ea)))) (q (q (q (w 0x3bee07185a0812f 0x240068437004e 0x3bf603a80370726 0x1dc476dcedb13d5) (w 0xaca780cadb1dff 0x18745724f0385fe 0x14545014f058d92 0x187431b4f0793e2)) (q (w 0x5cc3ab81b69e13 0x25f45b0896e9e17 0x2c324bec97b12e6 0x5fc0b94b0d852e) (w 0x3c3e07f80e29e1b 0x14ca788c5b11355 0x2463b8f139e1e 0x1d603a8efd006e))) (q (q (w 0x167a77dc0091df5 0x3bec77ec1330256 0x27f42ac8a2c9df7 0x176478bc9eb1e2b) (w 0x3c6633b873d0f9a 0x3bea78dc7c70e79 0x3421b8393004e 0x3c7605489809df7)) (q (w 0x3c7e12e82550d35 0x1e241f886cd07e9 0x35ec4d943f18f16 0x2d4463943f58b62) (w 0x289c51489951aaa 0x3c8e5188f2192ba 0x1d6478a4f258ce6 0x3ca63338f2793d6))))))) (q (q (q (q (q (q (w 0x15644fe85d91431 0x3cae51689eb0ad6 0x3caa796cdb90ec9 0xf24792cf291e4a) (w 0x166c099803b079e 0x19241c984351b16 0x3bec03a800d0736 0x3ca610081729df7)) (q (w 0x3c4c75d4f2f84b2 0x3c7c01a8efb0012 0x3cc64848a2e9e27 0xea799c26d1385) (w 0x3c4e03a8e391e26 0x2bb65188aed1e59 0x3cd62998071145a 0xe6c3248665031a))) (q (q (w 0x29f44e14f378b82 0x25e46f9891f15b6 0x28c40bf8a2f0f16 0x10cc0148f370cfa) (w 0xee412e800d0736 0x2e0c2cd85c10792 0xf3c75d833f0f02 0x3bec71c803b1e5e)) (q (w 0x35ea79bcf1300ea 0x1e2c51689210fce 0x19ac0158a311dce 0xe6c3248f370862) (w 0x170406c83c904aa 0xf3c75d8b830b36 0x1d477d8e390076 0x29743b24ee79e26)))) (q (q (q (w 0x1e2c4908a610fce 0x1cf43e685d91462 0x28b42e08433097a 0x19243388ef29e6f) (w 0x8d2779c6491e6e 0x19d4218802b02fa 0x2bb46cb8ef31e46 0xe6c3248ee7145a)) (q (w 0x94412a825d001a 0xec1e483cf0772 0x166c2e080d91c72 0xcfc3c080751706) (w 0x2bb67898efb1d76 0x19b439e84bd0865 0x3bce0c082349dcf 0x320433c84310056))) (q (q (w 0x1d3400687671dce 0x3cde1b189789dcf 0x2b6c3b98f399386 0x3cf63c58f3b923e) (w 0x28bc79fc9091462 0x3d063248f230cde 0xe6c576874d1dce 0xee4128825504ba)) (q (w 0x166c2e080d90792 0x3aec19f87811706 0x3bec71c803b079e 0xec78f8f1300ea) (w 0x10d203ac0751c72 0xe52576c4650842 0x27ba773c0270052 0x2bcc4f54efb8ab2))))) (q (q (q (q (w 0x3d0e25e873c9e27 0x3d16324839b1e45 0x10e27a3c56b1431 0x23aa7a4c46d097a) (w 0x23ae21a84390016 0x3d2e4fa856b1445 0x3bfa7a6c9090ee5 0x247c56d8a2f1212)) (q (w 0x3c627a7ca310f16 0xefc7a24f198f32 0x198c338866d1e32 0x9747a4873d0f32) (w 0x3c6601a88eb04a2 0x14405f83031e7d 0x3f40aa80e31c06 0x28bc3ae85f70c36))) (q (q (w 0x17047a4839b0f96 0x168447584710b36 0xf5a79fc3d70726 0xd401c8f3f0ea2) (w 0x3cfe1c9859b0f3e 0x3c3a7a2cf471459 0xefc7924f0f80a2 0x192478c879f1e7e)) (q (w 0x1684475859b0736 0x1de278cc0350726 0x1d7478a47998f32 0x166c3cc83d713d6) (w 0xf5c3a883931e32 0xe4c2cd8f190f32 0xfbe1f7878087af 0x1de23ccc3ed0c35)))) (q (q (q (w 0xf5e78c83d707de 0xea1f7c3f90075 0x3c661c98f159506 0xc2c33988bf1e21) (w 0xec2cd85db07f2 0xf6c04b88eb1e1e 0xe4c77e8f1907be 0xe4c77e8f14812f)) (q (w 0x1d41eb80968617 0x24843f384d8812f 0x274a1ebca310f16 0x26321edc5590ade) (w 0x28b41ed89bb05ca 0x1d9c3e685d907ae 0x13662e086490e7a 0x3c662e085d91e9d))) (q (q (w 0x3c6478b874d1df1 0x192479285c109b2 0x29745334ef99e92 0x267416c89ca94cf) (w 0x1e0477c4a6794ce 0xf242d0859b067e 0x9741dc83cf04a2 0x3be604b83930736)) (q (w 0x166a78cc1970391 0x3c961c98efd07de 0x166c2f485c11ded 0x192433686610076) (w 0xc2c1c98efd0736 0x3a792cef91e4a 0x3d462d08f3f81c2 0x3d3a7a9c56913f5)))))) (q (q (q (q (q (w 0x37f42e0803b0bb6 0x3bf41cd830b1e4a 0x1682185cef90726 0x25c1858781067e) (w 0x3c3c29940978726 0x25c75d812b0617 0x11b425e850e9df3 0x3c9618c82b48a1f)) (q (w 0x27f47a7c5651279 0xc2c75d4f5593ae 0x3d66035800e9eaf 0xb7c4ca4f5b8a66) (w 0x15d450c4f5d92f2 0x3d86027800e9ebf 0x3d8e4d082df1309 0x3c4271ace3512f5))) (q (q (w 0x108c0074f6585fe 0x3c2168a629ecf 0x38343a88cd71ed3 0xf3c78a4f6b8792) (w 0x1f3439e86749e2b 0x1d64287874f1edb 0x3cd40c44f6f8bb2 0x3cd62e086490cca)) (q (w 0x60c4bc8a6707ad 0x192477b8f350cfa 0x19bc7914ef78b82 0x60c7a04f238c92) (w 0x3bdc3a68f230cf2 0x10bc01582351ede 0xe4128800f085a 0x3dac78a83dd1a66)))) (q (q (q (w 0x3641a18e390736 0x166c2e0833f0f02 0x1d475d80e11ece 0x3da277bc0971df2) (w 0x6845124f159c1a 0x10bc015874d0ece 0x3c27684df085a 0x3c5470685c10bee)) (q (w 0x3bdc1dc83bd19ae 0x38406c8f670b36 0x25c71c8ef91d76 0x35544e2409780ea) (w 0xd4419c4cd7938e 0x2d844e44ef7852e 0x3be64de89b9138a 0x3c5652186a31491))) (q (q (w 0x3c8e4f185571411 0x269c79ac16b12e5 0x26b436689b09e83 0x3c8e79189f69ed7) (w 0x3dbe4e8856313c9 0x26cc5268f1d12c5 0x3dc67068a529e3b 0x36364d68d8d129d)) (q (w 0x267c51c8c7312c9 0x39846034f739482 0x5760ae81bc980f 0x6f601d84e51b31) (w 0x3d9e5578f670b35 0x1a627bacb511aa9 0x308c2cd4f7784ba 0xe4c77e8f770076))))) (q (q (q (q (w 0x2654175893c9847 0x29ac14b81689dfb 0x26dc51d8a49130a 0xa5c29189209eef) (w 0x29344e5898118da 0x1f143cc4f799366 0x3dee78f80968f33 0x1a627bec30b0b39)) (q (w 0x2a1401d46878d0e 0xec1858c769eff 0x1d404b8c231c72 0x38dc34c4c239ef6) (w 0x25c1c9859b18ef 0x3e0617287649c6f 0x36847c1caaf001d 0x3e16611809700ea))) (q (q (w 0x1d468f870f18ed 0x3e147bd81bd012e 0x1d671b8e391846 0x28ba04bcd870571) (w 0x308e7988adb0ee2 0x1d2c63bc7551dd1 0x28ac457895c9a3f 0x21e44d589951386)) (q (w 0xe41ef48af9846 0x3dee02a800e9c6f 0xad2750c25d1d41 0x20f44e14f85958a) (w 0x2a2c4b24f879356 0x26d44cf8a391496 0xd641a9896c9517 0x3e2e18182b69f13)))) (q (q (q (w 0x24da687c7b31a1d 0x3a7c6c5730ab2 0x25f44bf4f8f82e6 0x38de01b8e3692fb) (w 0x26944fb816b12e1 0x261403089489f23 0xba44ad406192ce 0x15647a08a089f27)) (q (w 0x1a7424f87049e83 0x3e5678f81ff0d36 0x2fce2f786fb17e5 0x260c4cf8bf1128d) (w 0x15fc2a94f97940e 0x3e6e33884329f33 0x270c7cecb3112f1 0x3e863ac8a629f3f))) (q (q (w 0x25e27d1c75d14c5 0x3d743b24fa585be 0x15d44c94fa78fce 0x1d545294fa99316) (w 0x95412882349f57 0x3ebe33684329f5b 0x28a45158c1b144d 0x3ec6776891511a6)) (q (w 0xad27d9c5db09dd 0x1b5c51e4fb5862e 0x1b2c5194fb7946a 0x270a519cfb70d9a) (w 0x26ac4ca8fb7873a 0x3eee3ca873c9f73 0x166c01d86f504fe 0x19ec25e8a831a16)))))))))) (q (q (q (w 0x3ef63a9870f0866 0x3efe4f7856b1439 0x27ac7e0c55913f9 0x3f16398825e9f87) (w 0x3df47e3c0371705 0xe745454fc98b36 0x25944cf89cd05d2 0x2d72545c9b51496)) (q (w 0xa0439e4b5d8bba 0x11b45ae8c769f97 0xe844e34fbd9f7a 0x1c3c2cd4fcd935e) (w 0x3f467e48dfc9f9f 0x365c2cd8fc71d9d 0x30fe61f89aa9d9f 0x29044cf86d714fd))) (q (q (w 0x18427e3c9b51472 0x48c05f4fd388da 0x26aa091c0c31182 0x267a7eac9950756) (w 0xf5a7ebc9b50756 0x3f6e6178fd99faa 0x25141d582e707ad 0x3f6c4d98963133a)) (q (w 0x3bc43c34fdb9462 0x3f7e47d8ad11fbb 0x23ec5688fd50f15 0x297453389689fc3) (w 0x25142b689f294bb 0x1e2a7f1c9011442 0x2dcc51b4fe5987e 0xfe7947e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14757800630218742456355),(3,222655534088210),(8,732891938021731965830582026265),(16,1008898684031033397),(17,224855228514332),(25,222656339492894),(38,1072081766720310875290756890643),(44,11363487116369768685587),(46,93091900048575593386844185),(48,6247611085872532137038899719929906),(58,1062977619862528191),(63,93696436745360302324047897),(75,918837140468826260),(81,115757045584086491657052185),(84,8855247873136459685929),(99,27505866598602031528951835),(100,1315105519970877477),(109,873801142920011931),(121,11806208975238511067165),(134,29017651170518961221894171),(137,210015244001311),(138,1270064574820999191),(140,7018411948854286449054533474811925),(145,4340963073255496175081492915060872),(159,106389051217826614904102937),(174,435612607472192712366031549903601534386215),(176,1342130966160039973),(180,13909115278344526905364),(181,1080956278068961333),(187,139104395993276),(194,98967523492005),(201,13208364209916566904867),(208,77380144857966262831554733),(222,8228234248008869593235),(224,76775939702581303783628841),(226,228706539601976),(227,12765570287955625025562),(228,13208377722364784074790),(233,2832537686050201964323873003097296572324872360),(247,14056689230934203318292),(248,1878054926790713394),(260,8707921659766498492578),(264,1085491219013312672),(267,792374714829109685930913316909),(269,126941897095516477280682037),(286,1720444884227596335),(288,1342104577746755623),(290,93090424349585941761245209),(292,11437481256048577101871),(306,8560194582591139291289),(308,117656267776091),(327,594281343638898662748470952072),(328,1121499673456353444),(389,117110471901339),(392,136901613240344),(426,4612100382032457539620),(427,11363613216609780801565),(429,1711436585461309485),(430,117279824591127131208507436),(431,11363487112521276825641),(438,32946032777861764011687964),(451,139101912703165),(456,1135012671898730676),(457,14228742341),(485,113262516986039),(486,959372836119945369),(489,77077323035165512447508633),(491,9372062939332953489464),(492,9445872488058130366619),(493,117661166936149),(503,9150589483687592968350),(504,945862965659049165430069387326),(506,7626814959474650847805444279566440),(508,1117015317832958159),(522,111225787599531549473243213),(525,1720444884026613839),(548,140754468872348),(556,126457461932231),(561,136353803739161),(565,8707786551778684231817),(572,8560212598639050645640),(577,1153054010859249871),(578,1693419985244192809),(580,1765463286167887918),(582,27203708975719462916685852),(590,7637866384454172639403),(611,1720444883556851791),(612,13577312604388730855503),(613,210015244394575),(620,1557204060323520584750821903676184676017065006128608706622),(622,1044948926493917320),(633,4523504766942617071336596155105416),(634,34155733437280435375947804),(636,111225344864159682557190192),(638,1765463285496799278),(647,1049461872507076805),(655,218259165700130),(657,15532428756830967447572),(661,8301904129062719357064),(675,567650477264741231835866289842069757640745),(702,1342132618984276011),(703,100065961246871),(704,869297544567750809),(715,12765570287405265166362),(724,732891937652797083806635180040),(728,1144037462735388731),(730,13577600837514064363600),(737,1144037465285902431),(768,37782510959185164251922488),(787,28714792440736857998065692),(790,115457101710117002365558855),(813,9445746390017544257688),(834,959374484850303128),(835,1071986469458477253),(860,16980517057),(861,1153045214564720797),(862,138554573168874),(863,1071985916682657962),(876,108202808927172077652664361),(887,1085494517682479270),(895,1144046262788374758),(896,93696436884977388666372121),(903,13624737989),(904,8670956120073295003800),(905,11363640238757300838436),(908,14295851208),(917,1085497817425494176),(932,237501088940082),(966,14093884489946221781051),(972,9187491972985677930685),(973,1148547663123964106),(990,92367097372725),(1002,3800475159739217780754),(1003,213859441066002),(1004,216058464321554),(1005,22971951976621062603735068),(1006,218257487577106),(1007,220456510832658),(1008,220457182003228),(1009,224855362748446),(1010,34156102471260893316792361),(1011,3449209),(1012,3481897),(1013,3547457),(1014,111225640025578958186094633),(1016,113262651236535),(1017,1720444884228071518),(1018,7707630123940640769769795096002590),(1019,217708402933788),(1020,220457316237342),(1021,222656205258780),(1022,233103042428978),(1023,213860246470686),(1024,77378373754336014710841499),(1025,217708537167902),(1026,227055728476210),(1027,231453774987314),(1028,29017724957496355705962526),(1029,235302065684530),(1031,3219733),(1032,3252501),(1035,421968579764885573702909716409178833223698),(1037,3186971),(1038,3219739),(1039,123159329726664),(1044,3514715),(1045,1058467972921122988),(1046,3219749),(1047,3252517),(1049,3186983),(1051,3252519),(1052,23576045938032805247467550),(1053,1013431975908991131),(1054,1711436584052072507),(1055,3186987),(1056,36574175502958530512158776),(1058,29017651170518961221894172),(1063,3350833),(1065,3416373),(1066,3449141),(1067,37783101291024319775170601),(1068,3547445),(1069,34155954726159423440871465),(1071,3449143),(1072,2941239),(1073,3547447),(1074,104466155413658),(1075,3416379),(1077,76169411041232688092774554),(1078,1711436585125978189),(1080,23576414949485369715179550),(1082,131954281685163),(1086,15975173135897138233376),(1087,3383643),(1088,1764723158218520291320311362822164),(1089,3252549),(1090,3187015),(1091,3252551),(1093,7932924203346387214472),(1094,3219787),(1095,3416411),(1099,229254751731762),(1100,3416405),(1101,1711436581904424997),(1103,3449175),(1105,1067456478330593434),(1106,1711436585461260333),(1107,9445818463007429492847),(1108,3219821),(1109,130857655943341),(1111,5111761502068322764316367616188508),(1115,1153054010859135136),(1116,72844901930781155104465056),(1117,38387453493361539474391072),(1118,3514721),(1119,828761848514101396),(1120,959367887847751827),(1121,3383655),(1123,38387453524891683191767078),(1124,3481959),(1127,3416427),(1129,3481963),(1131,1693419987928547369),(1134,3187055),(1135,9298240007917838893258),(1136,33854018603831621241389086),(1137,14130714927699797540912),(1140,3481969),(1141,7822320315492702863515),(1142,1117015867252965428),(1143,136354475983000),(1144,1711466822836650043),(1145,76171182144862936817508547),(1146,123159664853113),(1147,1071986469458288813),(1148,1711436584387567645),(1151,4612231013362907709496),(1152,15033630841),(1156,131957099831405),(1157,136347026006057),(1159,207266331328572),(1160,7859249836836194402440),(1163,1711436585461620813),(1165,14020088499304699224117),(1166,136354475868312),(1193,1008916278969049128),(1197,36573806351875683616440361),(1214,886437612311621326649788104756),(1295,13208904702351501041771),(1298,76775645036653104183443550),(1305,1080992568865448047),(1320,112161730027669),(1321,136354475983060),(1322,123159665344633),(1323,15033376855),(1324,15034138745),(1325,136355549855849),(1326,9150449851756031451193),(1327,864791196093849657),(1328,963880283634868278),(1329,136354475983048),(1330,7084369471803746623542),(1331,9150449851756030926901),(1332,117111143178393),(1333,1693419987928932408),(1334,6752269527285920612488),(1335,1139515171880214698),(1336,3121461),(1337,213310356422684),(1338,215509513912350),(1339,2877989338365145890834),(1340,31132717844420014532444178),(1341,986402131136774339),(1342,1711436585125814325),(1343,1720444884026351671),(1344,869299194237984922),(1345,140202431078602),(1346,140203504918735),(1347,139104127639708),(1348,3383607),(1349,623996741687014832859635843196),(1350,11437553315291949621270),(1351,314474552710824718271183757351),(1352,1062978719374139562),(1353,103366643761215),(1354,1035945575865442501),(1355,216059135492124),(1356,2878034374362090684444),(1357,118204412534823),(1358,586854611093760847591421329563),(1359,1071985916615409820),(1360,1139522868595875996),(1361,139101912670395),(1362,1139541013624758459),(1363,8892375602350102462600),(1364,140202699612334),(1365,93695551328666912121307177),(1366,93694961032856553415655449),(1367,122060489056403),(1368,986391685037809818),(1369,6287802019077125185725624383627314),(1370,1153060606049755323),(1371,140201558532283),(1372,140754468577483),(1373,130306826412186),(1374,130305752391836),(1375,1076469725167837367),(1376,132507192058014),(1377,1071985917487964323),(1378,112163139592373),(1379,11363757331797856657444),(1380,1720444882482872351),(1381,108202919607636519910236233),(1382,1711436584387829820),(1383,140754468511931),(1384,3383679),(1385,3137913),(1386,4686017992406457630776),(1387,77380144655277889710006432),(1388,1148524020402397338),(1389,3416445),(1390,3121529),(1391,207266331197500),(1392,14295867587),(1393,169881123831858),(1394,36574175502955781330231337),(1395,1139515171880214682),(1396,77380144655278989221634208),(1397,1720444884227965007),(1398,128107333345477),(1399,1153060607526346949),(1400,210015244378174),(1401,931024607972036575738135904341),(1402,37783396483986936281129015),(1403,14295867593),(1404,13208440772759499882534),(1405,139104396091548),(1406,160950945671164982053787009060),(1407,113262516822174),(1408,14698496159),(1409,169882935853116),(1410,1720444883556876367),(1411,140754468479157),(1412,986392784549527699),(1413,11363446581224343371796),(1414,11585118262331840045082),(1415,869297544769216676),(1416,140754468872373),(1417,77380144655277889508679840),(1418,77380144655278989020307616),(1419,108202919607636519910301769),(1420,1720444882952658999),(1421,14093884482798926438455),(1422,3137917),(1423,210564866211932),(1424,1720444884026400823),(1425,70124486727690471777525896),(1426,70124486754715368412176520),(1427,9445818463007429755055),(1428,139101912670389),(1429,1139516820946329748),(1430,8301904120816382165128),(1431,1153045214564720793),(1432,1711436584052072501),(1433,11363739320698083385380),(1434,11806208973589176557600),(1435,14093884488297558319159),(1436,11437260579666835972118),(1437,38387453335714659312222246),(1438,38387453349225458194333734),(1439,767549120891854861372280422425),(1440,13208440772759567261734),(1441,1720444884026662999),(1442,13208440772759567261766),(1443,14130498728526183071776),(1444,140204713058540),(1445,1148557009375559868),(1446,7932969247039242313864),(1447,3449191),(1448,3137895),(1449,3137847),(1450,14130485214428430483494),(1451,38386863053415099488682022),(1452,108202919607636519910039593),(1453,93090424309049696622772249),(1454,1148550411231912144),(1455,11363487116369903132708),(1456,13208377722364716834889),(1457,4686036005156035477596),(1458,210564866080828),(1459,628946084214071732560241180846),(1460,1711436585461702748),(1461,11363487115820214427668),(1462,1720444884026400827),(1463,14316384837784073674811),(1464,210564597743672),(1465,4685954937063872380966),(1466,38387859353256356664008745),(1467,4686017990757257560120),(1468,77378373745326066140258464),(1469,64684320570944889677881480),(1470,11363464597822077575204),(1471,83419239239165634297397269),(1472,1139543212782231701),(1473,128656686538949),(1474,1148531167630712990),(1475,102266795630643),(1476,7084401006900703273116),(1477,77380661380308926557708457),(1478,11437274092115052650534),(1479,11437274092114985426982),(1480,923343489412317364),(1481,4464580473187998277668),(1482,140754468716763),(1483,31133049908326391303356434),(1484,131957302050973),(1485,14094177263506634293307),(1486,14094177263506634424379),(1487,11585127268431583174682),(1488,167680758104094),(1489,309519166034519324153791086633),(1490,77380144857964064949215408),(1491,72846562326919315621159088),(1492,981901272838471763),(1493,1058459725174702275),(1494,123156108107928),(1495,71637414930178279128506504),(1496,9445602264933327044669),(1497,1058450378654703779),(1498,1720444883825385566),(1499,1013431975708008608),(1500,13208364209916567019555),(1501,1008928922883293336),(1502,1711436585126076507),(1503,7416419872882147139734),(1504,855787295844130979),(1505,12080996517),(1506,116560313409685),(1507,1153058407294894249),(1508,1058450378654703791),(1509,8523206504556082290853),(1510,140754468479163),(1511,9445818464106941358256),(1512,1008926177526521949),(1513,1711436585461702716),(1514,231455318671416),(1515,1117024664621342920),(1516,7158192487895150117023),(1517,1053954476615459010),(1518,1720444883153960991),(1519,8043735249083731468372),(1520,1711436584051974173),(1521,1711436584387518493),(1522,132507057873052),(1523,132507192090782),(1524,122608164495519),(1525,1013423178809458849),(1526,15532428756830967447588),(1527,7416419872882147139732),(1528,11437373172956055117849),(1529,9408897943914786971846),(1530,8560226109437932544153),(1531,1062978720179642575),(1532,9445818463007429746864),(1533,1071986469458632911),(1534,918833841128644764),(1535,1035927981531652261),(1536,4706088536082561923127191480361096),(1537,7637875394953573073032),(1538,1153058409375342745),(1539,1008923427942326393),(1540,1121502422638174372),(1541,9187383865151929393302),(1542,1153058407294771353),(1543,1004420374849577106),(1544,1157557611157856458),(1545,76775645059171102991573206),(1546,1720444882952609847),(1547,14094177265709348806750),(1548,1004404981955256466),(1549,109411956125732189210689610),(1550,115461271264294843655635003),(1551,864791192536604731),(1552,122609439637699),(1553,1878139599186640988),(1554,1085498367852232860),(1555,8892402629444485013660),(1556,11364045560524539576340),(1557,131403384914083),(1558,9187564030580252770440),(1559,819747501359702073),(1560,959372835851509917),(1561,1071985916682657955),(1562,96718677547955176495046704),(1563,1044957722989633672),(1564,111225861386504544165683241),(1565,11437260581316170539046),(1566,819754099503210553),(1567,105565599555647),(1568,864790095776915513),(1569,13422764119),(1570,32039412254177979615526942),(1571,210563054059570),(1572,38387010757986372278476850),(1573,2039862),(1574,114859537981652103437107245),(1575,15034138836),(1576,1139541013624791229),(1577,140754468823233),(1578,155585324793874),(1579,1878054926186668085),(1580,6936804533563641110676),(1581,138554371817629),(1582,959370087072440473),(1583,2039910),(1584,228706942304350),(1585,130857723322411),(1586,1067465274222354596),(1587,96718234826099056934559785),(1588,139104060276929),(1589,65969227092849154427492348360124604450),(1590,1720444882952659003),(1591,13909417057456738754619),(1592,123159531028567),(1593,108203546810446375008264233),(1594,1711436583985127484),(1595,17114792160),(1596,96718751551107552183230505),(1597,123710025162926),(1598,14228717689),(1599,136901614280841),(1600,1121499673456353443),(1601,93089686452799196591702036),(1602,31132717844412317951049746),(1603,1878059874593038386),(1604,4612172461069388365874),(1605,213860716535842),(1606,109962438058089),(1607,1761382),(1608,14093884491596093153335),(1609,14228070497),(1610,14130485216627722174490),(1611,14093884491596361588791),(1612,9445872496855834173626),(1613,128657827389637),(1614,1744917),(1615,11364153649114821074994),(1616,1153060607929073857),(1617,164382223220766),(1618,954868682239696960),(1619,314474553079800153585719148592),(1620,8744621485983115149468),(1621,1787953244006555682),(1622,93696436785893249061896230),(1623,1071986469458256035),(1624,136897720999995),(1625,2039894),(1626,16710901845),(1627,136897721278559),(1628,8855491103255029473344),(1629,8486367034861421453376),(1630,105557210390581),(1631,14056698240332883968026),(1632,1071986469458370735),(1633,115463853326510728799469615),(1634,14056842373115293614154),(1635,29017208394613598349262876),(1636,762608846267896463795855704083),(1637,968384434159239314),(1638,1761334),(1639,704566),(1640,1153045214363574432),(1641,1878059875398467634),(1642,136354475966647),(1643,115461049885357058189426750),(1644,9371810780636921716795),(1645,1144031961552691283),(1646,216059739791394),(1647,8855473082259450224692),(1648,98966449619093),(1649,869295345141883030),(1650,846777897163497635),(1651,139103321989308),(1652,1720506457818644542),(1653,1720444884227989583),(1654,23576414872910430543773720),(1655,213310087823369),(1656,90069069184355891866329122),(1657,51176819464275359883681238952865660946),(1658,1720444884228071486),(1659,7932928714642126176392),(1660,1499222),(1661,869299194237984938),(1662,4132561623149539852316),(1663,16710942774),(1664,7464813133368156222544847806677065),(1665,38388006895682099480059957),(1666,1148557006153932970),(1667,36574175489444981374386226),(1668,4464580494080531169330),(1669,140202431037599),(1670,7748737179928536761279703933476946),(1671,9408852909567780593817),(1672,69519950008388314459299999),(1673,115463853326510728799469599),(1674,1751970081485447198),(1675,2804103279580172009500),(1676,77682376290325531360313508),(1677,37782916629923850497703956),(1678,14020088499305101877301),(1679,2089184),(1680,139103993036956),(1681,1121528811856863416),(1682,63478344971090149719504019236122746962),(1683,131407411994782),(1684,767561210961707746907247755289),(1685,945824576950983527901086203934),(1686,96718677547956825762471984),(1687,115759333264081156944863273),(1688,1148547110146531482),(1689,9372022455321329320094),(1690,108202919607636519910367311),(1691,1058450378587496602),(1692,1139513522209980564),(1693,15386372533259505950771),(1694,623994323982931536294291259556),(1695,1013431975909269663),(1696,1878054926186618899),(1697,68009198652322638539915417),(1698,309519166034514820554163658793),(1699,1062978719374237898),(1700,218259971137554),(1701,1720444882751512638),(1702,314460346836166942910618894364),(1703,129758144053359),(1704,77380144857966264442429647),(1705,8892402629997261094961),(1706,1720444883825385534),(1707,42208100647479886865194521586801508512),(1708,1720444883556819023),(1709,1711436583984963613),(1710,14093884491596361850967),(1711,1062978720179380399),(1712,136905372475561),(1713,139103993340097),(1714,140204713017569),(1715,77378373754336014173970581),(1716,102266259726501),(1717,139104396083425),(1718,851282594758877330),(1719,981897982089142466),(1720,1720444884026613847),(1721,130305551278274),(1722,11437274093764252966950),(1723,8043739782374401204373),(1724,1085491218744877216),(1725,13872771297529086025832),(1726,77380144848956864553558185),(1727,1153054010859307209),(1728,140754468823221),(1729,140754468872379),(1730,102265387180183),(1731,112162871140533),(1732,918837140670292132),(1733,1062978718233223331),(1734,7261731582377901772452075353735226),(1735,77380144857966264442167465),(1736,7121289991998452179101),(1737,70126184003807081819349128),(1738,70126220726137000102748296),(1739,14295670937),(1740,120410080764051),(1741,986391685037899923),(1742,140204712927420),(1743,11806407135271785529389),(1744,129207516225731),(1745,131405465313438),(1746,14093884491596361637947),(1747,64080005230588764028600466),(1748,1711436585125814331),(1749,1720444883556614191),(1750,1720444884227645487),(1751,111225787599531549473120301),(1752,93696215424967663082061846),(1753,15975173134797358104608),(1754,1711436583582269469),(1755,1711436583582310429),(1756,864791194214801465),(1757,29017651170518961221894165),(1758,96717496956336108619628573),(1759,140754468872427),(1760,14093884482799194873911),(1761,11806407135271382786080),(1762,116561924382917),(1763,4686036005154961473596),(1764,878300893853974677),(1765,61662596385283664839377045),(1766,11437233557519181594646),(1767,140204712665269),(1768,7859218298442515480729),(1769,954862087989067925),(1770,1071986469458370723),(1771,139104060137653),(1772,94569476980901),(1773,1121528813937238169),(1774,11437553318590417379366),(1775,1711436585125765173),(1776,1720444883556900943),(1777,37782916625420250870333460),(1778,28714976930695593230434332),(1779,810737553594581141),(1780,11363757335096324431908),(1781,11437553315291949621286),(1782,2039934),(1783,72845197051658138817970329),(1784,70125113957525223174865049),(1785,1080994766009639021),(1786,8560244123836442230920),(1787,574473699359205628662618013832),(1788,9298023808193998979221),(1789,1071985916682657967),(1790,122060489261253),(1791,131956429430987),(1792,855787295844196515),(1793,102265051635863),(1794,837769598329061427),(1795,68623971425746554798507030023783464990),(1796,1715941283325288507),(1797,4686036004055584088123),(1798,1013432526403125406),(1799,855786745148817573),(1800,1004412131129745566),(1801,38387453497865138430525490),(1802,70126220762172394527023240),(1803,4686036005156035239995),(1804,5192893617573520432040601749684385),(1805,864788446912536744),(1806,38388006945223346661892151),(1807,873787398823288983),(1808,11437553315291882373142),(1809,9187383865151929393300),(1810,101716705083529),(1811,1040444774828761246),(1812,1153060608667123905),(1813,140201558548671),(1814,7674750867053080813721),(1815,77380144848943669944123561),(1816,60755311630180695435149465),(1817,72846562344937564031951017),(1818,8634112153374935605300),(1819,1144028117624897718),(1820,14698406047),(1821,1711436585126027349),(1822,864779649745617045),(1823,108202661326181395658629161),(1824,13245334264205454090327),(1825,139104932946113),(1826,860289794953273506),(1827,1148547663123792063),(1828,14093884489946221781047),(1829,819742003801809045),(1830,1139541563380416668),(1831,2367765),(1832,1067454278904684692),(1833,8376890204021711677795964230615062),(1834,9372026958915654115383),(1835,103915929772194),(1836,13872496541113814360117),(1837,986400481130938523),(1838,8670956115124821655739),(1839,126455112474729),(1840,14295441555),(1841,1085498917608079518),(1842,6715371537737561612345),(1843,855787295844180131),(1844,626463553862685261213461602450),(1845,14130777950603501297690),(1846,11437553318590417281059),(1847,945824577541351404649922805790),(1848,7896071247043240837177),(1849,139104395993275),(1850,614082641869839596455638401188),(1851,140204713058491),(1852,112163139592379),(1853,68010268644545904331948184),(1854,65893504672012992762839186),(1855,8892380105951139209376),(1856,7859218298442515423265),(1857,1058459173606678686),(1858,7674750867053080805528),(1859,8519245926844083963435903720292405),(1860,1693419987324805173),(1861,1013431975842226336),(1862,118205620691001),(1863,846777897163399321),(1864,1067457577909444781),(1865,72846488553457668425375913),(1866,465521072037501322492722258073),(1867,999917328669417622),(1868,1080961229026295973),(1869,864795043109781656),(1870,161083554103324),(1871,633898146676441610717519790248),(1872,9445818463005819003055),(1873,77380107905914827313840288),(1874,869298094726373530),(1875,96718677547956825762471968),(1876,109961364316245),(1877,58337459986447837458366600),(1878,7010591510958125162646),(1879,7932969250889076621465),(1880,22971730593165382785392658),(1881,9445818456959444656288),(1882,7527140877968797434009),(1883,941365035351441603),(1884,8892402629445357707420),(1885,128657558904986),(1886,72846303896839356083912840),(1887,77378373727311667563667616),(1888,2974055),(1889,8892344075503913148569),(1890,1135019818724311220),(1891,117659959255191),(1892,9371810785588482990238),(1893,8892402629446632571036),(1894,1004423127856955566),(1895,4888640138428706824236988341199029),(1896,986391134141128853),(1897,29017651170518961557438492),(1898,237712598388891330330898079772),(1899,69519950026403812748853411),(1900,139104060276923),(1901,123159530414173),(1902,123159665344664),(1903,64080005230591513344573586),(1904,123159664648287),(1905,108207494967681382668558440),(1906,76776124715054914449703099),(1907,1135019818925662394),(1908,16644833494),(1909,127248076626611792170180712),(1910,15705358435),(1911,8634112124236333826086),(1912,128658296529007),(1913,71333560148283137287602339),(1914,115763281340272815010472040),(1915,11584848046354197815322),(1916,886437612163975308768954900544),(1917,1053958869158281303),(1918,100065759666233),(1919,1711491017931202668),(1920,1878124204143911020),(1921,869298094457921700),(1922,4464621031426389106729),(1923,1080981572541087827),(1924,13208364211565901963302),(1925,77077507286426321207722147),(1926,815245002385178787),(1927,102265185853589),(1928,1144037463138140328),(1929,931024609115860823391748431976),(1930,9372026982006338330733),(1931,16644751572),(1932,108203030301612311140818985),(1933,72846562344933714600403120),(1934,76775940211555689762717816),(1935,129758144225455),(1936,70730646769477212795895870),(1937,1144031967324995710),(1938,846776247090618516),(1939,16644890836),(1940,842269348727128227),(1941,136354408915156),(1942,13872816334623797616744),(1943,860290344910356643),(1944,138554573144173),(1945,105560699969577),(1946,72543445194081598597414971),(1947,98964435640381),(1948,105565196886077),(1949,1724984222479786092),(1950,58035080741394615225794622),(1951,986394983572717723),(1952,628946083402194289444938260565),(1953,77380144857966262630260912),(1954,16644833365),(1955,15033376853),(1956,128107333427397),(1957,1135030265627771001),(1958,1711499815500619836),(1959,10201260105),(1960,986399382089195682),(1961,1008923970047221833),(1962,14362935448),(1963,8634062631925674623134),(1964,959373385405841557),(1965,117111008960674),(1966,100067638714425),(1967,15033376841),(1968,106663500767381),(1969,9371765743541136859193),(1970,76775054556170969553494184),(1971,999919527021469858),(1972,74961665921339462178324626),(1973,8855473085557985108026),(1974,2832537686050141112142395418012787935484051632),(1975,963886881912594516),(1976,74961629050369863658619038),(1977,7261726630617744612908877915062376),(1978,1616862092395864126),(1979,42207857213984595128880014827398299668),(1980,42208019379177981356527469071903948820),(1981,873787398487720084),(1982,999919528095203486),(1983,1148547112294006942),(1984,1693419987324641335),(1985,999919526820143266),(1986,918840439205175444),(1987,1711473424000327772),(1988,864790092890742843),(1989,824258248618221716),(1990,117657945710677),(1991,873791797339652242),(1992,76775644937549720843518036),(1993,4464575970687882510377),(1994,5152326321881675633140641840980141),(1995,767598994579597709721581092926),(1996,8191322751510791807128),(1997,8892380094404589273257),(1998,1711466822836650049),(1999,1711473423597674588),(2000,136354945827016),(2001,136354475868343),(2002,98964167139383),(2003,1896115510761693288),(2004,1008916279908573238),(2005,140204377374932),(2006,8707723493685574607012),(2007,9187564044324349452482),(2008,14057499976735543623754),(2009,71939388288306286689861830),(2010,1121502422705283220),(2011,105557344608311),(2012,105565600006207),(2013,77077913403062606544634032),(2014,631424382328753668355251544258),(2015,1053965472335077482),(2016,14362288213),(2017,14363033721),(2018,636374026755016864970199875750),(2019,945862360974778408338099003516),(2020,8634076146024165449914),(2021,77380144857966262831554735),(2022,8633941019887630368831),(2023,122060489162949),(2024,1053964373293834426),(2025,9445782428162425692357),(2026,102266796236863),(2027,9297996782744386895935),(2028,628948500220797807035689975864),(2029,628948500220797829578899652702),(2030,1720503715952058462),(2031,1697985717815205982),(2032,1697959326314913886),(2033,136354475966616),(2034,1720480623255085150),(2035,614088990132070369193433481254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f847f4cc2f0ec9 0x217c7894feb945a 0x28b27f6cc171242 0x9c2d08c19180e) (w 0x301e3878433086a 0x6cc0e98f6505a9 0x1d742fb803909da 0x3064701812d0012)) (q (w 0xe4c2d080270052 0x3f7c3b241b3886e 0x3aea7efc2d703a7 0x5b415b80731832) (w 0x23040078c0f05aa 0x28b2460c75d1e22 0x365c7884c0f9fbe 0x6cc5188c0f1182))) (q (q (w 0xb5c05f41b38b82 0x3064701876500a2 0x9c2d08a2d1fc2 0x3f6c21b83931462) (w 0x365c1fa48c18b82 0x3f6c4608a311fc2 0x11b433186710366 0x1d43248c0708e2)) (q (w 0x6ce7e885c11f7a 0x2e0c2ef830b0b41 0x365c61e430b8bb6 0xfd65168fd9185e) (w 0x230649b85631265 0x3f440d9830b0869 0x301e61f83d68617 0x2f52607c2810075)))) (q (q (q (w 0x31025eac92105ae 0x301e60382d70576 0x2f5416a4c3d9dce 0x1cf43638da30f0e) (w 0x61c61e87c70502 0x380c787803b0012 0xa401385c11832 0x28c45c184370b42)) (q (w 0x177c7ab85df0bb6 0x54c7f64bd5945a 0x3fac6bd82d716f6 0x28c47f083f51fb2) (w 0x11b43388bd5145a 0x177c2ec830b08e2 0x19247e885c10366 0x14ca0d9cfbd00ea))) (q (q (w 0x9c60c830b80a2 0x1c3c21984350b42 0x4b478743f59fa2 0x30f675d853317ab) (w 0x1c7c7e24cd599aa 0x4b42f4803b0ef2 0x1d466a81b50ebe 0x8343318fbd0ce2)) (q (w 0x16840138c190012 0x30f421b80290726 0xfd60d98fd107ea 0xfd266ac3ab1319) (w 0x3020d9c1b31ad6 0x2e1c70243f5862a 0x6cc37386869ad7 0x38160fc803a8d0f))))) (q (q (q (q (w 0x3a7abc069001d 0x29440288fbd995e 0x93470d4fc58b3a 0x14cc7e287950e7a) (w 0x1a6434d84990726 0x19c423681b30dce 0x17c46074fdb8d0e 0x3f6c3d887a30e7a)) (q (w 0x1d4542868708da 0x822343c1b30dce 0x168460c8fdb8012 0x9c014859b1fbf) (w 0x1a627f0c4370726 0x3fae387867b0dca 0x3fb62cd8bd50b41 0x1ac7decfbd0055))) (q (q (w 0x3d5c0154fef80e6 0x1a6c7418e051eaf 0x3fb424f84311cc6 0x6cc7f58fe10a66) (w 0x177c7f78f109c0b 0x365c4774e639f8a 0x31042e38b769fdf 0x26cc4d389a9136e)) (q (w 0x19247e98fef0b62 0x3fce6208b769fe3 0x3fbc2d889b3136e 0x1c7c7f885c10bbe) (w 0x1d747028e630d8e 0x19247f084310a66 0x3fbe34381b31fd6 0x1d7a731ce630a65)))) (q (q (q (w 0x167407f8e030aa6 0x3fc42f6875e9fe3 0x381458083930a66 0x3fac33184651fde) (w 0x3ef27f5c6870366 0x3f3a7f7c0d501ba 0x9c01484b91fbe 0x3fac7f8cf9b0ce2)) (q (w 0x4c402a4feb8366 0x3fd6741869a80ab 0x38127fbc3590675 0x398a702c1b31fe2) (w 0x12647cd83930d0e 0x398e0d98e051602 0x2b140158ef3001d 0x35e2779c07300d6))) (q (q (w 0x3bcc2994ff18296 0x1c8c34b8ff11e22 0xe4c3878f9b1cc6 0x6cc7028b010932) (w 0x261a0d9cfeb0d0e 0x19da343c9a3074a 0x17c478747238ea6 0x38167e48ebb0a66)) (q (w 0x28c2391c1b30e45 0x3832731c3d71faa 0x1f9c5794ef38bbe 0x3f627eac92110be) (w 0x61c5188a2d1cca 0x170460c80090eb6 0xa42cd85a11fda 0x192421b8393004e)))))) (q (q (q (q (q (w 0x139c5c14feb8cee 0x3f2661e8fc89ff3 0x1c8e0d987231fd6 0x166c3aa85dd1dd1) (w 0x1d4c33a4feb8726 0x38167028fea9ff7 0x27aa7a2cf4513d5 0xc3416a4f8d9f1a)) (q (w 0x338c0d487cb0cb6 0x176c2ec803b0ebe 0x16845808e031e8a 0xe4c013866b0b36) (w 0x381421b84351e92 0x3fae7c489aa9c0b 0x2eec6dc827d081d 0x299c4bc4bbb85ae))) (q (q (w 0x3ff60c182b294cf 0x1d43918fc91c09 0x48407147238366 0x822702c59f0c26) (w 0xa434e8b011d06 0x8265fb84370726 0x1ac039863f1f79 0x10c43a98f110a66)) (q (w 0x6cc33e86770412 0x4b401d4fbd8e46 0x3f3c34c85a10df2 0x3ffe3358bf70e1e) (w 0x26545158af51385 0x40065178af59356 0x400e37e81f90d35 0x3f14802c0350e09)))) (q (q (q (w 0x166c24f85331efa 0x40260be8172a00f 0x402e4c9855f131d 0x19d46fe8431200d) (w 0x1c8c7de8fff18ee 0xa47ef4c778366 0x3f7e21b8393004e 0x1bf4806cff5001d)) (q (w 0xa9a807c0690076 0x266c4bf901185be 0x26548088978a027 0xec0d18172a023) (w 0x39840078e8302fa 0x14cc807802b11de 0x31dc2f88fdf0862 0x11942368bf30eaa))) (q (q (w 0x1c8c7de8fff0cea 0x400c01d4bf38366 0x214c15489789cc3 0x5d46dc8f2d11fa) (w 0x3fd41298c2b081a 0xec3ae8d6b001e 0x41c034810300ae 0x1a6015806f00e6)) (q (w 0x19c5dd8b771461 0x1b1c12d9009001e 0x942e081f90d36 0x17a401d80690eba) (w 0x10c403a86490a66 0x1e1c51840699fbe 0x265a5ddc8fb15a2 0x26c2807c9ad182a))))) (q (q (q (q (w 0x403c366899b182a 0x28b43e48068a02b 0x3ffc33a8c7717e6 0x1a60d987231f7a) (w 0x1a46098bfb0bed 0x3ef47ff8c7717e6 0x23ba034c1b30e46 0x32bc015853300de)) (q (w 0x19c4774bfb8862 0x1c145fd800f0a66 0x1a401b80350bda 0x19d463b8bf31fbe) (w 0x1c8c0d98fbd1ffe 0x184c0908f7c80d3 0x166c2ce846d0726 0x26525f9c5dd1f9e))) (q (q (w 0x28c45fdc9ab14fe 0xb7c17b892c98ef 0x166c7be83929f7b 0x7e47ab85329fbf) (w 0xec37c8ff50d36 0x3ffc33e8431202f 0x3f7c2ed81b30412 0x1a727ffc72300d2)) (q (w 0x3d5a80cc69904ae 0x12647fa869b03f2 0x101c3e5501ba032 0x407608181070c36) (w 0x3c02782d50ebd 0x78480e802b02fa 0x94c5dd876505ae 0x14cc80d86c704b6)))) (q (q (q (w 0xec80c8499145a 0x11b401d90190726 0x3ffc33a867708e2 0x3f7c2e085db0bb2) (w 0x1a45f980750c92 0x20ea027c1b30e46 0x177c7e7859d08da 0x3812027c069009e)) (q (w 0x39ac60e40698bbe 0x1d6c51889951356 0x1e0475d834f018a 0x3f442e081b30ea6) (w 0x1e543bc4723809e 0x39ae2ad89449777 0x219c31b8b9f1359 0x1e1c490891f169e))) (q (q (w 0x28c40c78a33132a 0x1f441a7840104be 0x1d7401d87790f02 0x31477685c10bd2) (w 0x8345dd8a530dfe 0xa42d080e30012 0x30f421b8393004e 0x6cc03a86490e46)) (q (w 0x22fa106c04f1fa2 0x18341c780bb065e 0x1de43c0875b0f7e 0x2eee60e89aa8e47) (w 0x38c70180090e45 0x9c01484710cd6 0x3ab2391c437086a 0x1efc3af838f0602))))))) (q (q (q (q (q (q (w 0x19dc70187790f02 0xec39180270052 0x16847f68c3d086e 0x17742ed85d91706) (w 0x6cc03a8fd1041a 0x1d4c2fb420d809e 0x2fdc1048f7d0eb2 0xa744ca4209841a)) (q (w 0x31a43ca87d08e47 0x3f8421887791efa 0x13c0d982090cea 0x3f6c0714209841a) (w 0xe4c01380290b42 0x405a60ec20d086e 0x14cc7f684990bb6 0x307410682091efa))) (q (q (w 0x3de45bb8f769d5b 0x1b1c6d181e105ae 0x89475686771c9a 0x2ca4238822b045e) (w 0x41c24c870f0056 0x176c29980571fda 0x3df46b1834f0b82 0x8245f98c1d0f02)) (q (w 0x13c0d98649041a 0x5a60b487648413 0x3f12106c083172d 0x2e0c24c85f10f26) (w 0xe4c2998779006e 0x2fce02782091602 0x1f442ef883b0b39 0xe1c236877917e6)))) (q (q (q (w 0x2e0c24c870f0f02 0x6cc10480371602 0x3ccc4ae404f809e 0x3fe42f787a28367) (w 0xc7c5d642099706 0x166a41dc409081a 0x53405d479b8f36 0x30760838d6697e7)) (q (w 0x20026b3c4411c7d 0x1b9c3d148018202 0x3cce1b189a29d5b 0x12e45c186e71fdd) (w 0x17c401b8d0b0b3a 0xce412181f49a17 0x39ac4f94f778676 0x241a735cf8d140a))) (q (q (w 0x24a26d9c26d1b66 0x45c0674f798fca 0x17bc5c14f8d866e 0x3e3a7e2c59d0b42) (w 0x166a7c7c69b1b46 0x166a7edc49f0bb6 0x8ac1cb4fdf9826 0x32ee65d89c89fc3)) (q (w 0x8d2741ce831f1d 0x127c6a34fff84f2 0x405e03785329a8f 0x76e6ab81db0819) (w 0x1e1a80dc7210c2d 0x336c4fb501da02a 0x4a6094859e99b7 0x4a280fc3a51345))))) (q (q (q (q (w 0xe844e241298262 0x16cc4d25021935a 0x26da811c9b51352 0x3d0478e4cd999b2) (w 0x14c0074f419f22 0x3ec2578ed480a7 0x2da436587170e2a 0x25fa5b4c6a317a6)) (q (w 0x26f276ac9b102d6 0x2ddc1788ca5994a 0x544701859ca04b 0x11942ec86130aa6) (w 0xc4c159446588da 0x1a8c38b4e03958a 0x27b42b58a1aa04f 0xfaa7dfcfbf0dae))) (q (q (w 0x159c4e9502981ea 0x103a231c8c108c6 0x2d447e348c18e66 0x32ec3c34b519ee6) (w 0x17642cd4fc798da 0x2e3e0cb8b8ea057 0x40b64d28559134d 0x2db2817c6cd16d9)) (q (w 0x20f2818c83d163a 0xc7403b4e099c12 0x2792819c2b90566 0x31c663889d31ea6) (w 0x26527a9c8e50e2d 0x40d64ae89c310ae 0xae281bc74b009d 0x215c4d050399fda)))) (q (q (q (w 0x28ec5248967139e 0x351c5b34857936e 0x2e3c4b44b67a032 0x5ac4bd894b12da) (w 0x26bc3668d44a077 0x26dc4d8896b1346 0x3c3a4b5c94f135a 0x3aec5c189a3806e)) (q (w 0x216c4b44d459fda 0x25fc4bd894b12da 0x215c4b5816b1f12 0xeac5aa8a7e92d7) (w 0x25a40cb86cd05ce 0x25fc4bd894b1256 0x97c01d497b82d6 0x1a470286ff0bb6))) (q (q (w 0x5bc0b680090d3a 0x3b9c1499039030e 0xe4c21b8029004e 0x22fc0048c1880d3) (w 0x1f147e98fed0b42 0x1d40348673062e 0x9c1c98f49206e 0x199c339866d086e)) (q (w 0x408a034c04f086a 0x2d4479088af183e 0x61c0b7869d1462 0xa477387512072) (w 0x265453f8d8c82db 0x244c4868b4f15a2 0x3cc45a88a330ee6 0x3c82457c34f16ce)))))) (q (q (q (q (q (w 0x26ac45fc9950756 0xacc0c3816f0d3a 0x1d4418b8a31115e 0x1a4014839302da) (w 0x19b421b90370c92 0x13c21a86670ce6 0x28c44b58b5080d3 0x40dc5b386490ea2)) (q (w 0x199c339866d0726 0x5b6034804f086a 0x28c46b5897b1355 0x1f1430d81530ea2) (w 0x3d2481b816d115f 0x10d433386730cda 0x1a47888069009e 0x40dc02784350ce6))) (q (q (w 0x11b43b3865a80d3 0x1a429980731b2e 0x8a4159416d809e 0xc5c56287c50812) (w 0x1d4039802b02da 0x1a4218804f0a66 0x217c81d89aa82db 0x17043a88c171242)) (q (w 0x28c40348431200e 0x40dc027867302da 0x22bc03485331a8a 0x40dc236867302da) (w 0x1c3c7f6416d809e 0x1a4299816d115f 0x5b433688ae82db 0x5b602780690a66)))) (q (q (q (w 0x26ac4b5c16b12f1 0x22ba4bfca3112f7 0x1a4299816d0cce 0x215c527416d809e) (w 0x3c6098cae90af 0x5b481b90070e9e 0x14cc039802b00d6 0x35140348431009e)) (q (w 0x5b478880690a66 0x5b60278673206e 0x2892457cfed0a65 0x22ba512ca311dc2) (w 0x1a40b68b518e1e 0x5b43368b5082db 0x262034c04f00d2 0x1d3403441298252))) (q (q (w 0x1d9c3bc4069809e 0x13e034804f02db 0x1c12034ca611339 0x3b2a530c6992032) (w 0x16046d34b518dce 0xbe45bb458186de 0x27642b189fe96ab 0x369e794803a9b1b)) (q (w 0x290c78a86c91745 0x28ec5248967139e 0x406401d4a43949e 0x27b42ac89fe9747) (w 0x37c2ef859e9c0b 0xe4c8158f168b3f 0xec0d68da69dcf 0x30ac127873c835b))))) (q (q (q (q (w 0x2d5278ac03b1b4e 0x28b44ae89c31de2 0x3ca66af803a96ab 0x804803c63f04bd) (w 0x27aa0d7c03b035e 0x3b9c7a250239e8e 0x231456d8f4c9dcf 0x97c0c78637145e)) (q (w 0x290c1498a33144e 0x8041a2834f06de 0x3bb437f8fb30076 0x1d2c2cf800f1b16) (w 0x3d4a149cd991bae 0x3b6c364826d1846 0x28ac4ae89c31452 0x290e7988a27145e))) (q (q (w 0x308e1a2816f2065 0x362c611836f1485 0x19cc3338293001e 0x9c0148ee70cda) (w 0x10dc21a8f4915da 0xe4c6cc8dd70c92 0x3a149c04f00ea 0x361c015834503f6)) (q (w 0x1cc33a8a438862 0x1cc5214c2380d6 0x3d4e2998ee780d6 0x9fc1a282af03c1) (w 0x5fc01d82010346 0x3f3c58085db001e 0x3d4c387867b0032 0x14cc0358d971846)))) (q (q (q (w 0x5fc0d38da6855f 0x3f3c58085db001e 0x1ac7a9870f0cfa 0x13c14982af0a66) (w 0xa0432d4c2380ea 0x176c0d7803b0e62 0x3f3c58084bd001e 0x308c331870f0866)) (q (w 0x365c0278075055e 0xa4c299806b00e6 0xabe1d289c2835f 0x13c0358a431239) (w 0x1cc0d78d9700ea 0x26520d7c2930a66 0xdbc1e64a43855e 0x3d4e3a78f549847))) (q (q (w 0x26544e183a51e41 0x14cc7738f529e43 0x13c1498d9700ea 0x81c1a641af835e) (w 0x3b9e1b18bd28527 0x265a81bc8cf0d15 0x184281cc9c5074a 0x39544cd503b8f8e)) (q (w 0x40f614a89949cab 0x97a81fc1d704bd 0x3c8451841d183a2 0x410e0fd8172a083) (w 0xfe4713ce271b4d 0x2c042cd818d001e 0xe4c014866b1b32 0x13c0d78437086a)))))))) (q (q (q (q (q (q (q (w 0x8bc3209042886b 0x10c401581fb068a 0x411675d80d90cfa 0x389c10081d7200d) (w 0x401e0d385db0076 0x238e3f986cb11c5 0x19ac7e790071f41 0x37c070800f208a)) (q (w 0x13c03a84351d76 0x17a42ed8a62886b 0xa40c68e27200f 0x19946cc800f0866) (w 0x3f3c3878b01035e 0x10d602784350cc6 0xac2998107068d 0x12e41c9859903fe))) (q (q (w 0x3e0c31f8f510d36 0x411621a804f00ea 0x81c01d80df0699 0x10d45fb8d5f208a) (w 0x396a21ac04f00ea 0x2fde2cd859d0972 0x2e0c0fd80391e15 0x3c5272dc59b17ee)) (q (w 0x17bc2ee87950a1e 0x342e0278d0b1cb6 0x396e4fb85731291 0x30472d8fbf16ed) (w 0x17a478a840307fa 0x1d7c732902b0a9e 0x326c7a8454f8b82 0x39960278f671cb7)))) (q (q (q (w 0x3cc45178fb11e99 0x7ec1a2834f06fa 0x3c2e2cd8bf70902 0x3cc4517890f0ec9) (w 0x78416b8a2d121f 0x10c4015817d04ee 0xd3c0d180d91e2e 0x17bc01d8201068a)) (q (w 0x3ec67e280df1e16 0x27ac7dfc5731279 0x3b1c05d8e6aa08b 0x10c403c8757208f) (w 0xdf4682802b02b2 0xec10083451f62 0x1d5478585ef0bba 0x192433b867508e2))) (q (q (w 0x2421a81af00ea 0x3f1406c80df1cca 0x383c6854d05809e 0x13c03a8bf703f6) (w 0x1bd43d88fca9a17 0xe6413d8fba9e17 0x1bd410083451e16 0x2d247e280d91552)) (q (w 0x1d433d846d1a16 0x13c7328435035e 0x9fc12f4aa99a0a 0xec37a82010346) (w 0x2aa4338870f1506 0x1d47e280df1a0a 0x2dda541ce65009e 0x299c4874aa994ce))))) (q (q (q (q (w 0xdc45169009034a 0x7ec1a2834f06fa 0x243e33b864917ee 0x28c4533ca330f0d) (w 0xfe2682c90d15a2 0xac01d8d0b8862 0xd3c1a281fb0402 0x17045178d051e9a)) (q (w 0x68c81f81ac9f63 0x176c2ec803b0ebe 0x1bfc33b83411dca 0x2c042d080d91f62) (w 0x2a0c33a890f1936 0x13c0d784351cca 0x3647d8878100ea 0x243c64d85a11602))) (q (q (w 0x13c73281af00ea 0x6b621a86751506 0x2d0431c853f1401 0x28c448188c9144e) (w 0x31043b2490f9dda 0x243c0c790429f63 0x28b47d88b550eba 0x8bc1b88a311e42)) (q (w 0x2fdc33881fb068a 0x6bc03a86491f9e 0x10d4541804f1cca 0x153c7f3490f835a) (w 0x5cc0c78f170eba 0x634015843100f2 0x2c042e0800906e2 0x16841a08a3101b2)))) (q (q (q (w 0x28c42e08b551936 0x369c685802a8a9f 0xd145e0818503f6 0x19ec238846d0a9e) (w 0x10d473280750c92 0x168406c8b01035a 0x6bc027890f1936 0x54c23144359506)) (q (w 0x1b1c5bb82d7081e 0x298c2a7c7c71e36 0x3abc7d34d0b9462 0x248416b840f02ae) (w 0x1b1c38f878716ee 0x17a401d81a304be 0x28c45168d0b2056 0x19241a083990512))) (q (q (w 0x2c042e08e6500ea 0x243c64d85a101b2 0x19c454181af009e 0x10d47cd84bd0052) (w 0x401c01d4a83835a 0x2a0c1a282011d5f 0x399403a84350ce2 0x243c64d8b01035a)) (q (w 0x68c12f4a83809e 0xec2f48a629f37 0x39cc38f87311f36 0x19c43c08ab50682) (w 0x16845808a83086a 0x13c03a890f1936 0x3e3a0d6c1ad1cca 0x7fc06f8aaf045e)))))) (q (q (q (q (q (w 0x20ac24f81ff068a 0x13c03a859b0b3a 0x34c40de4435835a 0x1a72487c5f101c2) (w 0x6f2541c5a10682 0xac083800f00aa 0xa4c1a681ff040a 0xd1a02aca830b32)) (q (w 0x12e47a841bd8b32 0x362c2cc8292956b 0x13c0de84349ccb 0x10d47328f5100ea) (w 0x3e3e03a804f035a 0x3e3c54184b900a9 0x6b40278075086a 0x2ecc0de8f5080ab))) (q (q (w 0x2ecc7c18075009e 0x21aa0d6c04f00ea 0xe4c73c8533020e 0x13c0d784b90b32) (w 0x13c7328f5100ea 0xaa0dec1ad00ea 0x6f41bf837d156a 0x6b402780751cca)) (q (w 0x127c741800e837b 0x167441580df045e 0x6b40de8aaf0b36 0x24847ee41ad809e) (w 0x17a451881bd9dd6 0x3d441a282010076 0x1704324866d0cc2 0x3bfa21acc9b1602)))) (q (q (q (w 0x28942188a2f1a0a 0x17a42ed874d1e62 0x7ec100802b0076 0x170421a8e5b068a) (w 0x326c2d080d91602 0x3c700803a886b 0x366458084350bde 0x399c5fb44359936)) (q (w 0x1d43c084351ece 0x10d60d68055009e 0x3b5a2ccc7c31e29 0x17a40de4a838ea2) (w 0x12f41cc818d0b32 0x19847d78a310052 0x1704324866d0cde 0x326c2d080d91602))) (q (q (w 0x6bc02a84351cb6 0x28ba0c6c1ad009e 0x1e1c48f8adb1e9a 0x6340d7ca311466) (w 0x6b41a7874d0b82 0x25720c6c055086a 0x6322ccc99516b2 0x1e1a0c6c0550e96)) (q (w 0x286255aca331dea 0x28ac5188ee31c82 0x5b40c64d0593fa 0x19cc541418d80aa) (w 0x1d3411780391f9e 0x3d9c5fb8b830682 0x10d40c6859b0b3a 0x13e02a804f035a))))) (q (q (q (q (w 0x1565808d471745 0xaa0c6caa91459 0x6b60fb82571e86 0x10d64e38b191331) (w 0x23ec81c86d715a2 0x29743b283d716ee 0x2aa65188a2d1507 0x78409480b10c35)) (q (w 0x1c845bb82d705aa 0x19240d4825f0d8e 0x12f473c40b184fe 0x28c40588aa90a9e) (w 0x6b41a28e57145a 0x1d4324867b04fe 0x168406c800d0016 0x2c6027842300aa))) (q (q (w 0x8d4094ce7916a9 0x62451881f704f6 0x2c421586710056 0x19242ed85d90076) (w 0x15406c85c1001a 0x13c21185a11602 0x137c276873c8163 0xec0fb834489bf)) (q (w 0x2e8e14284df0a9f 0x1cf4363883b0319 0x298c3ae803b04fe 0x2e8c01584bd200e) (w 0x19ec06c85c100ea 0x2aa20c6c6491462 0x1dd241dce790eba 0x20ec2178f4b1db6)))) (q (q (q (w 0x1b1c3c3891f15b6 0x143c2fb827f0e7a 0xd3c51690070076 0x192433d8a31031a) (w 0x168458080550b82 0x2c6058804f0846 0x170427681a116a9 0x7dc13d8234831b)) (q (w 0x340c4818d0076 0x19c40158a310252 0x1924058846d0856 0x2c0402a80d90b82) (w 0x2c602784230b42 0x361c516842f18f9 0xec13f81ad068a 0x4a603a867b200e))) (q (q (w 0x7dc11084df0075 0x10ac0158d87068a 0x36403a80b10252 0x13c21185a11602) (w 0x4a611083448163 0x8d20c6c03b09be 0x20ee0c6827b035a 0x2e8e006820b0689)) (q (w 0x1cf46a3c24d0689 0xac25e8ba30de2 0x20ee00681891076 0x8ac015842f1e2d) (w 0x97a5d1c5e909be 0xd04015822b0c82 0x20ec5d1803b0de2 0x36402a866500ea))))))) (q (q (q (q (q (q (w 0x13c2118b010b42 0x3f2c1cc46418162 0x1bc43208029097a 0x1d441d8ba30076) (w 0x1684580805501b2 0x2c4332804f0846 0x340c6820a8c83 0x63412681ac831b)) (q (w 0x290c1eb418d868a 0xb941748950835b 0x28c40d686f194ca 0xe9417083d6835b) (w 0x6b44b189cb133a 0x6341b78a310eb6 0x192405886650c82 0x36458085c100ea))) (q (q (w 0x13c21180550b42 0x6360fb83ee8163 0x10ac216802b1a32 0xf5e006867b0312) (w 0x176c5168d0b1ed9 0x170403a86490bd2 0x7dc0e882348c83 0x28b47ae81d283a3)) (q (w 0x17043e385f70eba 0x25e4778902483a7 0x74c3e685d9145a 0x10bc51881d38b82) (w 0x190401d81d10056 0x1d432483d70ce2 0xf5e398871f0e5e 0x3dc241dce030cf5)))) (q (q (q (w 0x176c3e6883b085a 0x7dc111803b0bd2 0x15a450c483b8056 0x15bc4ea456993ae) (w 0x15a44f549518ad6 0x27f2532c7c70ad3 0x342e4eb8ba38ac6 0x2994700c7cd0bb2)) (q (w 0xd1441d842b085e 0xf5e03a83d7145a 0x176c01d81a904bd 0x17043e68b551552) (w 0x19040e9483b9462 0x20ec73c842b085e 0x1cc438f872f00ea 0x38020e9c6491462))) (q (q (w 0x74c6c3836f0856 0x3641eb8341145a 0x17a42ed8f6883a7 0x10e411a81f70076) (w 0x340c4800b0056 0x26f42b3893087af 0xca45bd89951632 0x15a43e385d90c1a)) (q (w 0x17046bd88fb15a2 0x1d6c5168a310036 0x3aba194c3d7085e 0x26521ebc02b03ee) (w 0x272a320c9c31632 0x6b441dc99d074a 0x1d6c2c08a3109b2 0xf5c014842f030e))))) (q (q (q (q (w 0x1d43248329068a 0x3642e0800d0016 0x198c398871f0e5e 0x28b2194c1d30cca) (w 0xec12f81b1035a 0x192473c87cd0bb6 0x16841a08b010b82 0x10bc79341ad8846)) (q (w 0x1994398871f035a 0x1d405881d30652 0x108c02a8b010b42 0x6341a240b1809e) (w 0x10b40d7802b069e 0x170403a86750856 0x1542d080d91602 0x636058804f0846))) (q (q (w 0x39520d6c1f71ffd 0x6c63c584350fe6 0xfbc0e9c3710359 0x35ec47d8ad10362) (w 0x383451043298b82 0x272c2d98371035a 0x1fcc3658d2f16c6 0x258c4ce8a450d46)) (q (w 0x26045258a3f13e6 0x6c2194c5c10652 0x153a1ebcad10eb6 0xac2168075200e) (w 0x24321f7c0d9085e 0x39e43b98a3107ae 0x28bc79883ef069e 0xca21ebc42f0b82)))) (q (q (q (w 0xca600681890eb6 0x28c41948d870689 0xac21c81f70cd6 0x19241fc803b00ea) (w 0xf6c81589508653 0x27ac194842b145a 0x2c04058818d07ae 0x108c02a85a101b2)) (q (w 0x9dc7dd40b1809e 0x10b4217867b0056 0x143c3a98f170dea 0x177458085ef0076) (w 0x168406c80b10bd6 0x3fea0c6c04f0846 0x17ac0c68f17085a 0x1e02058c04f0162))) (q (q (w 0x2c4015818d86fa 0x13c21185a101b2 0xf5e3c080b08653 0x1d742e08a831461) (w 0xfe473985f7145a 0xca421783d706ea 0x375c02a8b010c92 0xf5e02784230162)) (q (w 0xfbe3c0842f1541 0xfe601d85e914a5 0xfe401c87590bed 0xfbc58083d71ce6) (w 0x108c2d080d90162 0x77482343d7809e 0x1d6c306863f04be 0x19d433e81ab0ef2)))))) (q (q (q (q (q (w 0x2c042ed85d90076 0xfbc6eb800b00f2 0x10ac1eb87810682 0x108c19485a101b2) (w 0x3b940588075009e 0x742194c0b107ae 0xdf413b877f0f2e 0x19d433b842b0056)) (q (w 0x17bc01d87531cee 0x2c458080750652 0x13c21185a101b2 0x2fcc3f38fe88163) (w 0xca65dd8ec71242 0x101c16b83071cc5 0x192433d828907af 0x176c607840c87f3))) (q (q (w 0x3d947ec44d98f8e 0x1994287ca3105ae 0xfe66ab864907f2 0x355c1fc86710a1d) (w 0xfe62e0864909b2 0x30640138fc90871 0x108c02a85a10016 0x28b226cc04f0162)) (q (w 0x19c45188187180e 0x3432483f909b2 0x2c046b68fed0b82 0x2c60c80fd004a) (w 0x13c05884230b42 0x9f41eb43f980ea 0xf5e2e085db0076 0x19241eb87c903b5)))) (q (q (q (w 0xca417f82ba83b7 0x1d645188a2d1e82 0x19f40c38471085a 0x3432481db0cee) (w 0x3f40128d6d0b82 0x3a8a0edc00b1832 0x1f2c33a8fa10bb6 0x10b430d8f448653)) (q (w 0x76c3e5832908da 0x3fb4580807507f2 0x306407e802700aa 0x108c2d080b10016) (w 0x3edc4d541db809e 0x298c2168f168653 0x76c2ee804f0bd6 0x27442ba89e883b7))) (q (q (w 0x2c046b6878087af 0x2c05881db0b42 0x185a058c04f0846 0x76e11a8d190e66) (w 0x166a1fcce7f0c25 0x2c602784230162 0x10d63c386d70869 0x4102238ce790689)) (q (w 0x15c449e44d98ea2 0x24ca287c9d713d6 0x16822a7c5570ab6 0x1924790457191d6) (w 0x28c42e081bc8b67 0x1543a586490e9e 0x1984336804f0846 0x200460c41bd8162))))) (q (q (q (q (w 0x19f6140840c8c7f 0x10bc23881f70055 0xd3c0d6802a8e3f 0x1d3433c81af0856) (w 0x6b62e0800d0312 0x16041a28223030d 0x3400581ad06de 0xd141268408835b)) (q (w 0x6b638f81ac8b03 0xc8413e8bb1035d 0x17043e281ad0cd2 0x1c7e3a68678835b) (w 0x1bfc0e8834f035d 0xac38f866904ee 0x41020d7c42d085e 0x1d2c32487510e9a))) (q (q (w 0x19a455a8f2283a3 0x6b40d781d10ce6 0x3640de85c10c92 0x2c43a585d90b42) (w 0x176c01d805500ea 0x6b602784231602 0x7461b783170b01 0x27c4501855b1285)) (q (w 0x17a43a68a2484ef 0x1d421681af0076 0x6f42e080550162 0x108c2d080d91602) (w 0x3bfa03ac1ad009e 0x2d3c56d8f731e62 0x19245338921123e 0x28aa0d7c74d1462)))) (q (q (q (w 0x1b2c5b1471f8d96 0x28ac5178a291db6 0x15403a8f311462 0x13c21181bd0b82) (w 0x1d6058874b035a 0x3b320d6cef9138d 0x1d440d7472f8bd2 0x1cc63398c70835f)) (q (w 0x3bcc7e4872f035e 0x3f430d41af8b82 0x15c2397c7c51832 0x1cbc26c4571806a) (w 0x19cc33386490b42 0x108c0058f490ae2 0x17da26ccfc9035e 0xe401a84d90e9e))) (q (q (w 0x108c02a80b1035e 0x1d2c03a81bd009e 0x2c40b6859b0162 0x2dda027c04f0846) (w 0xba47d4407585e2 0x2b6c7c340b192a6 0x40ca0d7c91f02db 0x65c78441bd9b0e)) (q (w 0x255c4ff8a01131e 0x15c660f8cd889b3 0x1e8a333c7670c29 0x343c735472f8dea) (w 0x1d9e2ac89ea8e67 0x1e5e01d80df0b45 0x2902475c22f0731 0x86c51c49538436))))))))) (q (q (q (q (q (q (q (q (w 0x1e2471a89531aaa 0x684015495399ae 0xd2c12a820a92c7 0x2b444a94a21868e) (w 0x31047d888fb0fce 0xf5e4a883d692a7 0x9ca24dc49b0075 0x1dd2139c7ff1092)) (q (w 0xee433e495186d2 0x127c37486988cfb 0x290678f8bc88dd3 0x3ad2532c6eb1981) (w 0x2f048214a83862a 0x12042cd4aa186e2 0x36424a802a9553 0x1a2255ac59d0b36))) (q (q (w 0x11342134aa99552 0x2c7e58f878896ab 0x2d8e37a828104bd 0x1a2241dc83b1499) (w 0xdc47484bb1919e 0x2f0651987889777 0x1e1c72a86cd2071 0x1a541a54bc98f16)) (q (w 0x3a925f9ce790b42 0x12a40154c079cf2 0x16a60ca85a89833 0x307e1ac8297066d) (w 0xcdc3c481ed1a9d 0x262a434c8691242 0x264a4c5c96f05be 0x1c6a660c97705be)))) (q (q (q (w 0x1a844344cd784de 0x2b6c3f383591bbe 0x2d3c5a24d0f91fa 0x239e26484d311ce) (w 0x2802697c61f0c69 0x29a44774d4f9df6 0x15644f848ef94a6 0x2340074d579406)) (q (w 0x38062ec85529adb 0x38362de85bb14e5 0x167271ac8d31245 0xa6c5cb4e418bbe) (w 0x150c44b816512f2 0x91c269811f1012 0x1b5c5a08b451fe6 0x240c46488fd0b06))) (q (q (w 0x3bb42fd8a271f62 0x254e3248a2912a6 0x1b5c7f9875d1dc1 0x28a47908953144e) (w 0x1b5c2cc49538c92 0x35ec48188c91dda 0x17643084e55944e 0x21c272dc7c70a1a)) (q (w 0x3554269811f0382 0x23245688b450db2 0x1d945bb890311f6 0x1b5c4ae897905ea) (w 0x289c72a82bd1dda 0x254c1f086491452 0x39563ae8fc292a7 0x9043484e639e42))))) (q (q (q (q (w 0x1a46027852e8483 0x17047318b950e4a 0x1b5c4a986491fe6 0x5524a9c9530d72) (w 0x1dfa731c12101fa 0x254c5134e658f76 0x321466e8d4092a7 0x1e24269811f09fa)) (q (w 0x23ec56888fd16ee 0x23240c986350c6e 0x321617a87651206 0x111a4a9c9531451) (w 0x33764f580030ab2 0x33745cb856b1011 0x134c08f8803110e 0x2d1436c81931aaa))) (q (q (w 0x240c47d88c915a2 0x1b5c776876516ee 0x240c5794cdd93d6 0x232e46588c910c6) (w 0x1f1c6a0c1531d65 0x2d0454d8fc09ccf 0x337417e893d1196 0x14ba66ec45f13d6)) (q (w 0x16643ae8ee11d9e 0x2ddc48185c11192 0x13040274e778eca 0x24f41e68a69158a) (w 0x39dc17c82fd1386 0x19ec324858319ba 0x257436b89531dda 0x150c20c844692a7)))) (q (q (q (w 0x254c513441989a6 0x10ec03d855292a7 0x23240cb8639059a 0x337647d8a891206) (w 0x37626a6cdb71a99 0x254c5144dd98446 0x134c221880892a7 0xe9c08f8635190a)) (q (w 0x321617a821b0f0a 0x32144e18e5b1f81 0x23243f385830bf6 0x27ac7a38e891206) (w 0x1f7466483b4990b 0xcc401887318d6 0x1d140e0811f1012 0x3b2a439c6210c3e))) (q (q (w 0x1afc0ff861502a2 0x26ac4ca87c7076e 0x343c4ad89c30d8e 0x1f9c17a821b0f12) (w 0x27f454d863a92b7 0x343e6ac8cc989a6 0x1326dac36b1b69 0x13640d87d701a2)) (q (w 0x1343f7855b0025 0x18ec3ae89fd0a92 0xec40ca85a9132a 0x70408f8d0f10e6) (w 0x160c2fd895b0f0a 0x241c17a85c108be 0x240c46487e910a6 0x1d143a188fb1512)))))) (q (q (q (q (q (w 0x2b6c6da86210c3e 0x3d1c3248e8911fa 0x27ac3248979190a 0x15644044013945e) (w 0x18d40ca84d3009b 0x23243c2811f0c6e 0x337466640d19206 0x130a0cac5c113fa)) (q (w 0x1d9c0ca45498932 0x19244f585fb01a2 0x3b0c49e40d18b06 0x34417c82fd1386) (w 0x27ac7a385c10a1a 0x17ec02689ea81a3 0x18bc1678ccc809b 0x175408e878913fa))) (q (q (w 0x332208ec745023e 0xea0cacd5909ae 0x364406f8be50dd2 0x270c4ca836f1502) (w 0xeb41d383b11356 0x8dc37087890736 0x4740ca804c8fdf 0x3447a387ef0b06)) (q (w 0x240c47d88c91512 0x333a026c9eb0c92 0x3463b2855905d2 0x23ec568804d0025) (w 0x4e32489eb01a2 0xea026c7bb1b7d 0x1ba4532834b0256 0x2a446cd800f1766)))) (q (q (q (w 0x1abc41581ff06fa 0x270c5c78ccc823b 0x3b8408e89ab0d72 0x23ec5448013009a) (w 0x289c4ae89eb01a2 0x17044a9867b0c92 0xd9c6de87748027 0x241c3f588fd15b6)) (q (w 0x6563588548823b 0x68235dc6bb0055 0x14343e386bb0d66 0x16e41b387748fdf) (w 0x172c53a8a9710e7 0x13c0ca495b8b92 0x386420641958d62 0x2a0637582810772))) (q (q (w 0x50a4b1cbe512c5 0x5e46e182ad00be 0x1dd44bc85bb0d5a 0x39741a78d870ee6) (w 0x29d43ff88a91046 0x36dc3c5839b0752 0x2b6c4298ad10fd6 0x23ec48386df0dc2)) (q (w 0x1d945bb89ab11fa 0x2a4633f82f916ea 0x1b1c4b181511af1 0x14340ca8ad10f0e) (w 0x3424b1c9c30f8e 0x654548896311f6 0x1c2432485fb0a1a 0x27ac5178f4712ba))))) (q (q (q (q (w 0x4e00989530cf6 0x130a068cb290f01 0x3d1a4b1c4990a12 0x254c00989eb009a) (w 0x19c0074013944e 0x2a460ff869a80cf 0x126428484310985 0x361c72e45098d62)) (q (w 0x321673c8e5c96eb 0x2fca664c0730a65 0x1a440094bf381b2 0x270c5f989aa999f) (w 0x23f456d8a7d1bbe 0x33244bc82f50eca 0x1a843578be5145e 0x4c284895d199e))) (q (q (w 0x4e33d864912a6 0x14261dc83bb0075 0x39e24a9c3a71a99 0x2fce6c58bb30932) (w 0x8d2009c0131459 0x3dba667c1ff0306 0xa1466743db87b6 0x12646c54ccf86ee)) (q (w 0x4c3388c7c99bb 0x353608286169a1f 0x362e3e3814b1625 0x364618f81530821) (w 0x3e8c4c585751981 0x1f1c589498b8eca 0xec3758ff49983 0x3f42ce4dbd8dd2)))) (q (q (q (w 0x1c3c29b4e5b8c2e 0x39fe1bb8ffc9cef 0x652667c6b3199d 0x2b1420441958a16) (w 0x3a0e14483130f8e 0x343c5164e91832a 0x2e8c38c902a9a1f 0x19c44eb8f5f13ae)) (q (w 0x4e5168d0f0026 0x343e4d3829712e5 0x3abe1a882f107c9 0x275a759c75d17f5) (w 0x60c0f04eb58ade 0xee42064ecd8626 0x54c7424ecf9cf2 0x40475d85369d0b))) (q (q (w 0x36fc3bc8afb1702 0x3b340154ed78efa 0x33046c58aff02a2 0x362e14481951d22) (w 0x386614086eb1c31 0x2bea748c255068d 0x1cf26a6c7271a9a 0x2e043bc4eeb849a)) (q (w 0x4e0098a309df3 0x3e0a77dc5070c21 0x60c0bf8eff956a 0x3c5606c80769e13) (w 0x3bec6c483191f7d 0x19d433b89eb1e12 0x3c9e00987cb145a 0x11a47008d850b39))))))) (q (q (q (q (q (q (w 0x26d2234c6150c22 0x361652389cd205e 0x3c9c3b3846913f9 0x4c3e58a2d0cea) (w 0x27f41d28ccc88d3 0xbc43f387670436 0x270c4f589791d12 0x11a45168649145e)) (q (w 0x3a262ec8fc288d3 0x14ba234ca2d08d2 0x11b432d4f279fa6 0x365c299852f00e6) (w 0x25e436680749e83 0x289c3248a2b1386 0x11a479385c11e82 0x4c3e58a2d0cea))) (q (q (w 0x33da234cf4500eb 0x256a793c071002a 0x36bc3c483a7122e 0x23ec56d88e915a2) (w 0x265248bc8fd1206 0x240416b89791e4e 0x245c3b28e591f02 0x1b3450c8a2f1dc2)) (q (w 0x5467b8ee8922f 0x24f44ca897900e2 0xb5c17d82e505e2 0x270c366891716ee) (w 0x1d42348a2b144e 0x28b433a86770c92 0x81c0b940758026 0x14bc784846488d3)))) (q (q (q (w 0x59441c44659c06 0x5963c48897048e 0x3c3a48bc1a31d55 0x5406184070772) (w 0x379267bc27d02a6 0x1e2410c823d095e 0x86607d87170e2a 0xea232caf708c9)) (q (w 0xd1c4048cf7098a 0x2fec0498dad06de 0x543ae80c1132a 0x14ec2fd858302a6) (w 0x1e2408f839b0626 0x2abc78a82ba99ef 0x17641b78f09068e 0xe6c67b8eb30626))) (q (q (w 0x289c51586cd0f12 0x1f9c5798fbe99ef 0x27ac67b892110be 0x2bce2ec864908ca) (w 0x101c262827d0075 0x36b4689839b1012 0xd3c5688a890f12 0xa543b2816911f6)) (q (w 0x26547ae80570126 0x543ae80c30182 0x17ec2c1831f02a6 0x1fea67bc9790a76) (w 0x5ec26488310d52 0x2ee46d68b5b1012 0x1e2408f82f7052a 0x13c3424b5b8d9a))))) (q (q (q (q (w 0x13244f586a10b3a 0x36b402e880916b6 0x47c3ae8995052a 0x232456888a50f12) (w 0x23ec56d885311d2 0xbdc3b288fd1206 0x2bcc4bc8cf7127a 0x17ec0dd86490b06)) (q (w 0x28bc5138a2b0d9a 0x4112264c5d90a76 0x176432484651e26 0x1a163ae8f5c88cb) (w 0x248442f87e708ca 0x1924264878716ee 0x11965138a2b0d9a 0x24f2264cd970ecd))) (q (q (w 0x27f42648af38ace 0x19d4516807508ca 0x14ba264c0130cee 0x27ac5adc61308da) (w 0x54c2e089fd0ab2 0x1dc410c877299ef 0x3384298804f0d42 0x23a456887670b3a)) (q (w 0x23f448188fb15b6 0x33dc49e82f70eca 0x19242e084c912f2 0x28bc5138a2b0d9a) (w 0x28b403a846513fa 0x86600986770cea 0x1dcc1cb86a117e5 0x7841a78e57045e)))) (q (q (q (w 0x9f41df81a9080e 0x30403780910076 0x547ed8f5d0186 0x24f45148d9702a6) (w 0x15642b389eb16d2 0x248c16b8adb11d2 0x8643c38b77123e 0x28bc366846513fa)) (q (w 0x160c2fd8a2b144e 0x28b433a86770c92 0x324a10cc0750026 0x27aa1cbca191b2e) (w 0x11962b589011b2e 0x132610c8a19145a 0xcc27a884d19ad 0x21366d68ccc89eb))) (q (q (w 0x1e1c67585cb09ea 0x23a456888a517c6 0x23f448188fb15b6 0x1b341f081bb0c92) (w 0x13d65178a2b144e 0x13d45b4c6850ec9 0x19dc32484c912f2 0x286403a8013145a)) (q (w 0x28b410c8a590432 0x8662ac8a0880eb 0x28c2264c8ab1055 0x3fb4061407580ea) (w 0xdec59481591572 0x1de43be85ed1732 0xc6400a8d81172a 0x4c3e886750cee)))))) (q (q (q (q (q (w 0x1d746dc44f580ea 0x28cc5ca85c116ee 0x1f4432484f51b02 0x2a1a27ac0750026) (w 0x2ae63c08f2500da 0x1ddc2a4c5070a91 0x2fba3bbcd811652 0x2fce18c806d029e)) (q (w 0x2a1c02787770f01 0x124424a845c8eef 0x2ca426088ee99af 0x2ae267bc7790efa) (w 0x15342cd4ab9870a 0x12fc26084bb08ee 0xc4c15981830056 0x1dda2a6cb99002a))) (q (q (w 0x36be6c087d117e6 0xe841a8829710d1 0xec1e48e5c90d3 0x15644b94de596f6) (w 0x3964652497192e2 0x8ac0f04e0392e2 0x6940f04eab845e 0x2dec75f803a9d67)) (q (w 0x185466885db0bbe 0xc7c00a87bf02a6 0x318662b8c6099a3 0x5926cdc1ff1b35) (w 0x338475d4f09852a 0x3c56552877c9e27 0x27aa5a3cb471aa9 0x33248224f258ae6)))) (q (q (q (w 0x3b623bbc77717e6 0x2652793c04f0a92 0x177c7248de5061a 0x20ac2e085d90bb6) (w 0x2a1c35b8aa5029e 0x2db44d58f270d6a 0x270c72c88fb15a2 0x25e4366801519a2)) (q (w 0x2a965158a270eee 0x1adc41585c10f0d 0x1b345b689ab1e4e 0x38a26f2ca271456) (w 0x15263df804f0a92 0x5445fd826116f1 0x2a1c78a8c510e2e 0x270c3df85490d42))) (q (q (w 0x23ec4748ad11bca 0x24f417b87651206 0x19243bb8979154a 0x15265138a2b0d9a) (w 0x13c068850708ed 0x29bc55e859a81a3 0x35542e0839b187e 0x3447ea8777976a)) (q (w 0x27ac4658b450876 0x543248d9717e6 0x150c40440d199a2 0x134c08f83a702ca) (w 0x2d140e48d55166e 0x23ec5bb88c915a2 0x396417888fd1206 0x33444e180d112f2))))) (q (q (q (q (w 0x1b340dd86490b06 0x3643bb40d18bf6 0xe6c61f8ae71bae 0x1d9447d8ad11aaa) (w 0x339a0b2c9c305f6 0x5960b28777870a 0x20242a18f091a0d 0x3554269811f048e)) (q (w 0x23245688b450392 0x2ddc47e890311f6 0x5944bc82f70eca 0x3bb451480d1127a) (w 0x19242c185fb0a92 0x289c51586cd0376 0x19dc55c8dae81a3 0x59603a80130cea))) (q (q (w 0x2db44d58f151dc9 0x270c72c88fb15a2 0x28ac3668a2d0fa2 0x14bc4f54543944e) (w 0x34450c804f0ad6 0x19dc33a8075145a 0x20ac5fd45498026 0x1e1c2e08ee1169a)) (q (w 0x232e543814d0d6e 0x1d94774888b1eb9 0x53446589210fce 0x25e42a18549150e) (w 0x1b34324801502ca 0x28b40688a271456 0x4c33b867500ea 0x1d451680d11202)))) (q (q (q (w 0x59600986770cea 0x3443e884f519ed 0x19dc33a8075145a 0x2cdc66644f58026) (w 0x25e472c88fb15a2 0x296451589c309ea 0x1d406881651452 0x19d45138a2d0cee)) (q (w 0x15343c044f58026 0x10645a24543870a 0x1f8c48188891192 0xa541d887651a0e) (w 0x172c3ae89951eba 0x25e45da8d5519d6 0x24843f38b688a93 0x117c27a85430a92))) (q (q (w 0x28a452c8a191456 0x19d403a80d102ca 0x289c51680130cee 0x28b406889010c92) (w 0x1d400986750cee 0x1d65e68c988027 0x28c2068c10f0285 0xd0c1ea40138026)) (q (w 0x12840b2c59d1fde 0x1e8c7238f1f0d36 0x1ebc37385dd0eae 0x150e393861089eb) (w 0x19ec15981df1b15 0xef456287ef1ad2 0x1ba478f869b09ea 0x1ebc0ca87a30a86)))))))) (q (q (q (q (q (q (w 0x65600986e70bba 0x26a20efc065001d 0x3a27ac9c1107a 0x3b6c7c34549811e) (w 0x1e7c3ab81648a9b 0xec2f8859c82cb 0x1d940b688fc8fdf 0x17c43d1416d9516)) (q (w 0x5b21e3c3c71117 0xf145b1416d8eae 0x4c0ca8faa9197 0x2a96664802a832b) (w 0x2ae6027852f0329 0x65455c8cc917c9 0x4c3738a90832b 0x16747f7803a9523))) (q (q (w 0x1b9c3ca86e91b42 0x6240148d1903f2 0x2a441c886e7195e 0x222c01d41898026) (w 0x1a6c80184a102ca 0x1b9c014879b0dd2 0x2d2a0b2c0130312 0x943738e4d044a)) (q (w 0x1fba0b2c01302ca 0x2d4406c86e914ca 0x6260ca81650026 0x2a2c76d8c4102d9) (w 0x143472d416d8eae 0xac0b685dd0f5e 0x19ec027801312c6 0x65432481650312)))) (q (q (q (w 0x39720b2c0131692 0x1a645a8849906e6 0x4c37383bd1522 0x6842818e6082db) (w 0x62637387b1078e 0x39143d185dd14a5 0xf1c6de87550d36 0x5b40c487b10dce)) (q (w 0x596009867b02ca 0xf6a02ac4a100a9 0x19c4009816d8eaa 0x154007416582ca) (w 0x167478785368313 0x596348816483f3 0xe462ce80d51ef9 0x2a2a374cf890ee5))) (q (q (w 0x2b6c4d586e90eae 0x298c3388fb111fa 0x65432483910bba 0x4c3aa86af0d42) (w 0x4a0cac16517ca 0x150a0cac1951f56 0x1c9400981950bba 0x30cc007419582ca)) (q (w 0x128401d8391879e 0x2a142d085f1121e 0x4c37386b31056 0x5945f2819501b2) (w 0x1e8c1e28f7e832b 0x30742994543878e 0x17bc01d83c514a6 0x4c1e387550a86))))) (q (q (q (q (w 0x17740a886168a87 0x1c9c5f281950a86 0x1b9c0b287250e52 0x19c44c541658026) (w 0x28ba0cac6491f62 0x23f456d852f0a9a 0x1c9402787af032a 0x23ba2a1c0130f4e)) (q (w 0x13c3d7854d8eaa 0x4c2a187258e4a 0x270c5c789948a87 0x1e56513872992ba) (w 0x3ec23cdc7571356 0x23d4531867114d2 0x2a243cd47a78c92 0x1b0a3cdc67111f6))) (q (q (w 0x13c26080711ca2 0x6543d388f505ae 0x1924531879b0eca 0x656009875502ca) (w 0x1e6e4e18da91355 0x3eaa3d3cd971201 0x1e8a0cac013032a 0x3c3c09581212036)) (q (w 0x35fc2cd870f0a6e 0x6542ee85430b3a 0xca419c47ef8026 0x1fbc0b6488b932a) (w 0x17746bf47ef8026 0x150c00981950fde 0x65476b8faa832b 0x2e523f7c0130a86)))) (q (q (q (w 0x150c0ca87ef0bba 0xb1440241958026 0x1d5468542c58c72 0xa542a345438026) (w 0x25744fe8979132a 0x31047768755144e 0x2a2448188c911fa 0x19243ab8fb111f6)) (q (w 0x150c338801302ca 0x150e009872502cb 0x5943aa8d9711e9 0x60c0ed45478026) (w 0x1e8c6c3802b0686 0x185c3938721096e 0x37c06c867b02aa 0x16746bf8d970b36))) (q (q (w 0x65400985470bba 0x281a0b2c1650a86 0x3f0a0cac9f50ab2 0x596009875502ca) (w 0x310a0edc39b0f45 0x27f477485dd1afe 0x4c0b287b10eaa 0xcdc3508c6282cb)) (q (w 0xd4c56d88671b52 0x5960b28a2c8687 0x3c3a264c49f0991 0x150e2ce85370256) (w 0xea2a3c1211e1d 0x167430b86398242 0x2e3c4308e3e8e4b 0x1fbe7168e6a8e4f)))))) (q (q (q (q (w 0x101a47ac75514b1 0x23d4009490f8506 0x3df40908b5a92c7 0x19d44b1898b8b3a) (w 0xb7c805496382ca 0x23b63b288ef11da 0x23c41a783130569 0x2b6c4d58edb0eea)) (q (w 0xc4c1c08ffc91df 0x12644778bc514a2 0x23b447e859d0b36 0x19243ab87551bfa) (w 0x1f4c4b186770026 0xc4c7c247d382ca 0x1f4e3e98a2e91df 0x1d544768f0111f9))) (q (q (w 0x4c3248f310eae 0x1f4c35e804f12c6 0x3023e9ca2f02ca 0xe52476c125025e) (w 0x2bd21caca9f044a 0x1ecc0b286490eae 0x1f4e51780130fa6 0x3df24b1c49f11bd)) (q (w 0x38ac57a4a69806e 0x29a43e986490f46 0x2a2e00981650eae 0x2a460b2864915e9) (w 0xa0c80481d5081d 0x126434b800f0056 0x166c06e80d50242 0x19dc5488da10b3a)))) (q (q (w 0x1bf401d879d0fa6 0x5943ab8a691516 0xd47be40dd8026 0x29a454580dd0e06) (w 0x3760098fab02ca 0x28ba0eac35102d1 0x4840fc40dd81ba 0x1a5e2ce8fd30c2a)) (w 0xe4280873307a9 0x19d406e8697006e 0x1d5c3d1875502ca 0x1eac0130fa6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14757800630218742456355),(3,222655534088210),(8,732891938021731965830582026265),(9,1144050660432199899),(16,1008898684031033397),(17,224855228514332),(25,222656339492894),(38,139104396075233),(39,129758010237125),(41,106663500800151),(42,129758144454851),(44,11363487116369768685587),(46,93091900048575593386844185),(48,6247611085872532137038899719929906),(51,959373384130699413),(52,1117010368755318838),(58,1153060607526346945),(63,93696436745360302324047897),(75,918837140468826260),(81,115757045584086491657052185),(84,8855247873136459685929),(88,8265042165014186631225),(99,27505866598602031528951835),(100,1315105519970877477),(104,10625756950164750401559),(109,873801142920011931),(110,5111781308808121999205490130108537),(121,11806208975238511067165),(134,29017651170518961221894171),(137,210015244001311),(138,1270064574820999191),(140,7018411948854286449054533474811925),(142,13909408017268712341533),(145,4340963073255496175081492915060872),(148,855787295844212909),(159,106389051217826614904102937),(174,435612607472192712366031549903601534386215),(176,1342130966160039973),(178,1117025214377279707),(180,36573843236356631646584852),(181,1080956278068961333),(182,140201961259129),(187,139104395993276),(194,98967523492005),(196,1062978719373869202),(198,139104060137645),(201,13208364209916566904867),(202,1135024768069632121),(208,77380144857966262831554733),(214,886437612311621326649788203072),(215,1724984222882439260),(216,945862965659067162234245341278),(217,105564391481393),(222,616558220159672806966648078482),(224,76775939702581303783628841),(226,228706539601976),(227,12765570287955625025562),(228,13208377722364784074790),(232,77380439803184168775884975),(233,8707732500335073534116),(234,299612923976714479634269749268),(237,1153061708313116735),(239,873797844385079445),(247,14056689230934203318292),(248,1878054926790713394),(252,8191340774156578275486),(260,77380661348776582005170366),(262,255041944849050336551080542231),(264,1085491219013312672),(267,792374714829109685930913316909),(268,1144031961552986197),(269,126941897095516477280682037),(286,1720444884227596335),(288,7342970122034726864140270297251879),(290,93090424349585941761245209),(292,11437481256048577101871),(306,8560194582591139291289),(308,117656267776091),(313,33852800929542432855785502),(315,1080981572541415536),(327,594281343638898662748470952072),(328,1121499673456353444),(329,1058450378587398298),(343,105561639608375),(354,8377521562812139998024433421180951),(389,14295457939),(392,136901613240344),(404,105565599031351),(417,1032513932520806920036964327474),(426,4612100382032457539620),(427,11363613216609780801565),(429,1711436585461309485),(430,117279824591127131208507436),(431,11363487112521276825641),(438,32946032777861764011687964),(451,139101912703165),(456,77077802709064273244840082),(457,14228742341),(458,76171108344352201986490524),(459,123157450268793),(483,9445881514500852031647),(485,113262516986039),(486,959372836119945369),(489,77077323035165512447508633),(490,41875712494136442726070817752645845113),(491,123159531028601),(492,9445872488058130366619),(493,117661972889721),(503,76473265913203121821540508),(504,945862965659049165430069387326),(506,7121258451955640090760),(508,1085495618402238624),(522,111225787599531549473243213),(524,1468225710895726663),(525,1720444884026613839),(538,115461049714214774791528542),(548,140754468872348),(556,126457461932231),(561,1117010368755073145),(562,123157450006625),(564,1058448727910678691),(565,8707786551778684231817),(568,918840439607877802),(572,8560212598639050645640),(577,1153054010859249871),(578,1693419985244192809),(580,1765463286167887918),(582,27203708975719462916685852),(589,986399931912011934),(590,7637866384454172639403),(611,1720444883556851791),(612,8781708647058667856059),(613,210015244394575),(620,7261682063566814223793992525217878),(622,1044948926493917320),(623,9445818463006825767088),(633,4523504766942617071336596155105416),(634,114856217869528184902123612),(636,111225344864159682557190192),(638,1765463285496799278),(644,113262651236539),(647,14228717720),(655,218259165700130),(657,15532428756830967447572),(661,8301904129062719357064),(673,8191340774156578316474),(675,102265387180181),(676,968380583385440407),(678,1148554259455312053),(679,109961364037717),(692,15034122440),(696,9371810782839703068731),(702,1342132618984276011),(703,100065961246871),(704,77378373754336014912389295),(715,12765570287405265166362),(716,108205576227017358930927714),(719,1013430326239125663),(724,732891939128568139848995905544),(728,1144037462735388731),(729,70730757666127634998034559),(730,13577600837514064363600),(737,1144037465285902431),(768,37782510959185164251922488),(787,28714792440736857998065692),(790,115457101710117002365558855),(796,113261375922331),(799,633892704849857214972859474066),(800,1720480622986649694),(813,9445746390017544257688),(819,1121524415421202592),(830,77380144655277889911382176),(834,118209580572729),(835,7084387493899240202298),(840,129758010237141),(843,633895728345142005595171791034),(860,16980517057),(861,9445746397714931261612),(862,138554573168874),(863,1071985916682657962),(876,108202808927172077652664361),(884,14020390286112150356027),(887,1085494517682479270),(888,864791195288543289),(895,1144046262788374758),(896,93696436884977388666372121),(903,13624737989),(904,8670956120073295003800),(905,11363640238757300838436),(908,14295851208),(911,131949919068267),(913,12214296627),(914,77379554490088964239245486),(915,255045269468908817517598138409),(916,11437846116895210397755),(917,1085497817425494176),(919,9445881516150320775343),(920,9187528010580199375017),(932,237501088940082),(947,14228070487),(955,139103321989301),(966,14093884489946221781051),(970,11438017259179548672059),(971,8191340770308690239662),(972,9187491972985677930685),(973,1711473424000327788),(979,123159597981817),(990,92367097372725),(1001,5213203264880277165408325006213241),(1002,3800475159739217780754),(1003,213859441066002),(1004,216058464321554),(1005,22971951976621062603735068),(1006,218257487577106),(1007,220456510832658),(1008,220457182003228),(1009,224855362748446),(1010,34156102471260893316792361),(1011,3449209),(1012,3481897),(1013,3547457),(1014,111225640025578958186094633),(1015,614082944839254345500363096233),(1016,113262651236535),(1017,1720444884228071518),(1018,7707630123940640769769795096002590),(1019,217708402933788),(1020,220457316237342),(1021,222656205258780),(1022,233103042428978),(1023,213860246470686),(1024,9445602264933326889115),(1025,217708537167902),(1026,227055728476210),(1027,231453774987314),(1028,29017724957496355705962526),(1029,235302065684530),(1031,3219733),(1032,3252501),(1035,421968579764885573702909716409178833223698),(1037,3186971),(1038,3219739),(1039,123159329726664),(1044,3514715),(1045,1058467972921122988),(1046,3219749),(1047,3252517),(1049,3186983),(1051,3252519),(1052,23576045938032805247467550),(1053,9372062987717371166783),(1054,1711436584052072507),(1055,3186987),(1056,36574175502958530512158776),(1058,29017651170518961221894172),(1062,1720493263679266863),(1063,3350833),(1065,3416373),(1066,3449141),(1067,5152356033651359663286203113078910),(1068,3547445),(1069,34155954726159423440871465),(1071,3449143),(1072,2941239),(1073,3547447),(1074,104466155413658),(1075,3416379),(1076,126945918981154590035501109),(1077,76169411041232688092774554),(1078,1711436585125978189),(1080,23576414949485369715179550),(1081,1711436584387616797),(1082,131954281685163),(1086,15975173135897138233376),(1087,3383643),(1088,1764723158218520291320311362822164),(1089,3252549),(1090,3187015),(1091,3252551),(1093,777484379973568798378479206426),(1094,3219787),(1095,3416411),(1099,229254751731762),(1100,3416405),(1101,1711436581904424997),(1103,3449175),(1105,1067456478330593434),(1106,1711436585461260333),(1107,9445818463007429492847),(1108,3219821),(1109,130857655943341),(1111,120410819084474),(1115,1153054010859135136),(1116,72844901930781155104465056),(1117,38387453493361539474391072),(1118,3514721),(1119,70730646769477212795895867),(1120,633898146491870578942523408544),(1121,3383655),(1123,38387453524891683191767078),(1124,3481959),(1125,9408924951216685138086),(1127,3416427),(1129,3481963),(1131,1693419987928547369),(1134,3187055),(1135,9298240007917838893258),(1136,33854018603831621241389086),(1137,38387564223372725263777840),(1139,314470926117869365361472430159),(1140,3481969),(1141,9298023808193998921884),(1142,860288694569083016),(1143,918840439003750548),(1144,1711466822836650043),(1145,76171182144862936817508547),(1146,17114595449),(1147,1071986469458288813),(1148,1711436584387567645),(1151,4612231013362907709496),(1152,15033630841),(1156,131957099831405),(1157,136347026006057),(1159,58337681405931763935813792),(1160,7859249836836194402440),(1163,58337459986447837324140680),(1165,14020088499304699224117),(1166,136354475868312),(1192,1711436584051974189),(1193,7707630123939681408462028938928172),(1197,7707630123940124206880991633326124),(1201,76171182144862937220243660),(1205,1080962877890748475),(1208,963886880570417204),(1213,1080966177231274111),(1214,886437612311621326649788104756),(1215,1144046259231162536),(1221,70428231027304846820188346),(1233,113811936993429),(1295,13208904702351501041771),(1296,8633923006041897058458),(1298,76775645036653104854646984),(1305,1080992568865448047),(1312,1062978717293699247),(1313,105565331120191),(1320,112161730027669),(1321,136354475983060),(1322,123159665344633),(1323,15033376855),(1324,15034138745),(1325,136355549855849),(1326,9150449851756031451193),(1327,864791196093849657),(1328,76775645045663053291045066),(1329,136354475983048),(1330,1085497268340482223),(1331,14094393464882962882654),(1333,1693419987928932408),(1334,6752269527285920612488),(1335,1139515171880214698),(1336,3121461),(1337,213310356422684),(1338,215509513912350),(1339,2877989338365145890834),(1340,31132717844420014532444178),(1341,986402131136774339),(1342,1711436585125814325),(1343,1720444884026351671),(1344,5192893616666457123424463413010607),(1345,918840439003775129),(1346,140203504918735),(1347,139104127639708),(1348,3383607),(1350,11437553315291949621270),(1351,314474552710824718271183757351),(1353,103366643761215),(1354,1035945575865442501),(1355,216059135492124),(1356,2878034374362090684444),(1357,118204412534823),(1358,586854611093760847591421329563),(1360,7121298999197035692195),(1361,139101912670395),(1362,117111680049324),(1363,8892375602350102462600),(1364,109415978015841466134126690),(1365,93695551328666912121307177),(1366,93694961032856553415655449),(1367,122060489056403),(1368,986391685037809818),(1369,6287802019077125185725624383627314),(1370,999919526887252140),(1371,140201558532283),(1373,130306826412186),(1374,130305752391836),(1375,1076469725167837367),(1376,132507192058014),(1377,1071985917487964323),(1378,112163139592373),(1379,11363757331797856657444),(1380,1720444882482872351),(1381,108202919607636519910236233),(1382,1711436584387829820),(1383,140754468511931),(1384,3383679),(1385,3137913),(1386,4686017992406457630776),(1387,77380144655277889710006432),(1388,1148524020402397338),(1389,3416445),(1390,3121529),(1391,207266331197500),(1392,14295867587),(1393,169881123831858),(1394,36574175502955781330231337),(1396,77380144655278989221634208),(1397,1720444884227965007),(1398,128107333345477),(1399,1153060607526346949),(1400,210015244378174),(1401,10201538647),(1402,72542633564371649588830312),(1403,14295867593),(1404,13208440772759499882534),(1405,139104396091548),(1406,160950945671164982053787009060),(1407,113262516822174),(1408,14698496159),(1409,169882935853116),(1410,1720444883556876367),(1411,140754468479157),(1412,986392784549527699),(1413,11363446581224343371796),(1414,11585118262331840045082),(1415,869297544769216676),(1416,140754468872373),(1417,77380144655277889508679840),(1418,77380144655278989020307616),(1419,108202919607636519910301769),(1420,1720444882952658999),(1421,14093884482798926438455),(1422,3137917),(1423,4686036005156035461182),(1424,1720444884026400823),(1425,70124486727690471777525896),(1426,70124486754715368412176520),(1427,9445818463007429755055),(1428,139101912670389),(1429,1139516820946329748),(1430,8301904120816382165128),(1431,1153045214564720793),(1432,1711436584052072501),(1433,11363739320698083385380),(1434,11806208973589176557600),(1435,14093884488297558319159),(1436,11437260579666835972118),(1437,38387453335714659312222246),(1438,38387453349225458194333734),(1439,767549120891854861372280422425),(1440,13208440772759567261734),(1441,1720444884026662999),(1442,13208440772759567261766),(1443,314469112544483328403635109920),(1447,3449191),(1449,3137847),(1450,968384984049549507),(1451,38386863053415099488682022),(1452,108202919607636519910039593),(1454,1148550411231912144),(1455,11363487116369903132708),(1456,13208377722364716834889),(1458,210564866080828),(1459,76775645045663053291151562),(1461,11363487115820214427668),(1462,1720444884026400827),(1463,14316384837784073674811),(1464,210564597743672),(1465,4685954937063872380966),(1466,8670956115124821647541),(1467,4686017990757257560120),(1469,64684320570944889677881480),(1470,11363464597822077575204),(1471,83419239239165634297397269),(1472,1139543212782231701),(1473,128656686538949),(1474,1148531167630712990),(1475,102266795630643),(1476,7084401006900703273116),(1477,77380661380308926557708457),(1478,11437274092115052650534),(1479,11437445232199628939305),(1480,923343489412317364),(1481,4464580473187998277668),(1482,140754468716763),(1483,31133049908326391303356434),(1484,131957302050973),(1485,14094177263506634293307),(1486,14094177263506634424379),(1487,11585127268431583174682),(1488,167680758104094),(1489,14362288201),(1490,77380144857964064949215408),(1491,72846562326919315621159088),(1492,981901272838471763),(1493,1058459725174702275),(1494,123156108107928),(1495,71637414930178279128506504),(1496,15385080012813586153546),(1497,1058450378654703779),(1498,1720444883825385566),(1499,1013431975708008608),(1500,13208364209916567019555),(1501,1067459227311104173),(1502,1711436585126076507),(1503,7416419872882147139734),(1504,14094393464882962882622),(1505,12080996517),(1506,116560313409685),(1507,1153058407294894249),(1508,945862965659049147835735859294),(1509,8523206504556082290853),(1510,140754468479163),(1511,9445818464106941358256),(1512,1008926177526521949),(1513,1711436585461702716),(1514,122608030015637),(1515,1117024664621342920),(1516,7158192487895150117023),(1517,1053954476615459010),(1518,1720444883153960991),(1519,8043735249083731468372),(1520,1711436584051974173),(1521,1711436584387518493),(1522,132507057873052),(1523,132507192090782),(1524,122608164495519),(1525,1013423178809458849),(1526,15532428756830967447588),(1527,7416419872882147139732),(1528,11437373172956055117849),(1529,8301940156211544694937),(1530,8560226109437932544153),(1531,999919527021469868),(1532,9445818463007429746864),(1533,1720477324451766382),(1534,918833841128644764),(1535,1035927981531652261),(1536,4706088536082561923127191480361096),(1537,7637875394953573073032),(1538,1153058409375342745),(1539,918840439406518426),(1540,1121502422638174372),(1541,9187383865151929393302),(1542,1153058407294771353),(1543,1085480772847411358),(1544,1157557611157856458),(1545,76775645059171102991573206),(1546,1720444882952609847),(1547,14094177265709348806750),(1548,11544002637),(1549,109411956125732189210689610),(1550,9445602264932790018197),(1551,11585118262331840045098),(1552,122609439637699),(1553,959372836052836505),(1554,1085498367852232860),(1555,8892402629444485013660),(1556,11364045560524539576340),(1557,131403384914083),(1558,9187564030580252770440),(1559,819747501359702073),(1560,959372835851509917),(1561,1071985916682657955),(1562,96718677547955176495046704),(1563,1044957722989633672),(1564,111225861386504544165683241),(1565,11437260581316170539046),(1566,8634080649623792820410),(1567,105565599555647),(1568,864790095776915513),(1569,13422764119),(1570,32039412254177979615526942),(1571,210563054059570),(1572,38387010757986372278476850),(1573,2039862),(1574,114859537981652103437107245),(1575,15034138836),(1577,140754468823233),(1578,155585324793874),(1579,1878054926186668085),(1580,6936804533563641110676),(1581,138554371817629),(1582,959370087072440473),(1583,2039910),(1584,38387453497865138430500917),(1585,130857723322411),(1586,1067465274222354596),(1587,96718234826099056934559785),(1588,139104060276929),(1589,65969227092849154427492348360124604450),(1590,1720444882952659003),(1591,13909417057456738754619),(1592,123159665344712),(1593,108203546810446375008264233),(1594,1711436583985127484),(1595,1720514708115996782),(1596,96718751551107552183230505),(1597,123710025162926),(1598,14228717689),(1599,136901614280841),(1600,1121499673456353443),(1601,93089686452799196591702036),(1602,8670956115125022998715),(1603,1878059874593038386),(1604,4612172461069388365874),(1605,213860716535842),(1606,109962438058089),(1607,1761382),(1608,14093884491596093153335),(1609,14228070497),(1610,14130485216627722174490),(1611,14093884491596361588791),(1613,128657827389637),(1614,1744917),(1615,11364153649114821074994),(1616,1153060607929073857),(1617,164382223220766),(1618,963886881375723584),(1619,314474553079800153585719148592),(1620,8744621485983115149468),(1621,1787953244006555682),(1622,93696436785893249061896230),(1623,1071986469458256035),(1624,136897720999995),(1625,2039894),(1626,16710901845),(1627,136897721278559),(1628,8855491103255029473344),(1629,8855473088856519991360),(1630,105557210390581),(1631,14056698240332883968026),(1632,72846082535912671397879968),(1633,115463853326510728799469615),(1634,14056842373115293614154),(1635,29017208394613598349262876),(1636,14295670941),(1637,968384434159239314),(1638,1761334),(1639,8892389092256921264297),(1641,1878059875398467634),(1642,7822239212209657339963),(1643,8486488679886291034311),(1644,9371810782839703584831),(1645,1144031967324389459),(1646,8707921669113622519971),(1647,8855473082259450224692),(1648,98966449619093),(1649,869295345141883030),(1650,846777897163497635),(1652,1720506457818644542),(1653,1720444884227989583),(1654,23576414872910430543773720),(1655,213310087823369),(1656,90069069184355891866329122),(1657,51176819464275359883681238952865660946),(1658,1720444884228071486),(1660,1499222),(1661,869299194237984938),(1662,4132561623149539852316),(1663,16710942774),(1664,7464813133368156222544847806677065),(1665,38388006895682099480059957),(1666,5152326321277028228868244218118247),(1668,4464580494080531169330),(1669,14362935417),(1670,7748737179928536761279703933476946),(1671,963872586918969395),(1672,69519950008388314459299999),(1673,115463853326510728799469599),(1674,1751970081485447198),(1675,2804103279580172009500),(1677,37782916629923850497703956),(1678,14020088499305101877301),(1679,2089184),(1680,139103993036956),(1681,1121528811856863416),(1682,63478344971090149719504019236122746962),(1683,131407411994782),(1684,767561210961707746907247755289),(1685,945824576950983527901086203934),(1686,96718677547956825762471984),(1687,13208364209916567142467),(1688,1148547110146531482),(1689,9372022455321329320094),(1690,108202919607636519910367311),(1691,1058450378587496602),(1692,1139513522209980564),(1693,15386372533259505950771),(1694,623994323982931536294291259556),(1695,1013431975909269663),(1696,77380144799411770624581785),(1697,68009198652322638539915417),(1698,1053962722549907605),(1699,855787295844212911),(1700,218259971137554),(1701,1720444882751512638),(1702,633901773564603450791548403901),(1703,1053959974776938602),(1704,77380144857966264442429647),(1705,8892402629997261094961),(1706,1720444883825385534),(1707,1080981572541161584),(1708,1720444883556819023),(1709,1711436583984963613),(1710,14093884491596361850967),(1711,1062978720179380399),(1712,136905372475561),(1713,139103993340097),(1714,140204713017569),(1715,108202661326189092441350185),(1716,102266259726501),(1717,102266796671027),(1718,873798943896707223),(1719,981897982089142466),(1720,1720444884026613847),(1721,130305551278274),(1722,11437274093764252966950),(1723,8043739782374401204373),(1724,1085491218744877216),(1725,13872771297529086025832),(1726,77380144848956864553558185),(1727,1153054010859307209),(1728,140754468823221),(1729,140754468872379),(1730,945862361195968200433082531943),(1731,112162871140533),(1732,918837140670292132),(1734,1035945575462150246),(1735,77380144857966264442167465),(1736,77379554359467530467483801),(1737,70126184003807081819349128),(1738,70126220726137000102748296),(1739,14295670937),(1740,120410080764051),(1741,8670956106328527184019),(1742,140204712927420),(1743,11806407135271785529389),(1744,129207516225731),(1745,131405465313438),(1746,14093884491596361637947),(1747,7600900822769125843102),(1748,1711436585125814331),(1749,1720444883556614191),(1750,1720444884227645487),(1752,93696215424967663082061846),(1753,113945427755606422961070112),(1754,1711436583582212125),(1755,1711436583582310429),(1756,864791194214801465),(1757,29017651170518961221894165),(1759,140754468872427),(1760,14093884482799194873911),(1761,11806407135271382786080),(1762,116561924382917),(1763,4686036005154961473596),(1764,878300893853974677),(1765,61662596385283664839377045),(1766,11437233557519181594646),(1767,140204712665269),(1768,7859218298442515480729),(1769,954862087989067925),(1770,1071986469458370723),(1771,139104060137653),(1772,11476992165),(1773,1121528813937238169),(1774,11437553318590417379366),(1775,1711436585125765173),(1776,1720444883556900943),(1777,37782916625420250870333460),(1779,810737553594581141),(1780,11363757335096324431908),(1781,11437553315291949621286),(1782,2039934),(1783,72845197051658138817970329),(1784,70125113957525223174865049),(1785,1080994766009639021),(1786,8560244123836442230920),(1787,574473699359205628662618013832),(1788,9298023808193998979221),(1789,1071985916682657967),(1791,131956429430987),(1792,1013430327111630998),(1793,930995594896239626730460815463),(1794,1035945576267456614),(1795,68623971425746554798507030023783464990),(1796,4686035996358868475963),(1797,4686036004055584088123),(1798,1747465381138309164),(1799,855786745148817573),(1800,1004412131129745566),(1801,38387453497865138430525490),(1802,70126220762172394527023240),(1803,4686036005156035239995),(1804,633898146565729629324275212449),(1805,864788446912536744),(1806,38388006945223346661892151),(1807,873787398823288983),(1808,11437553315291882373142),(1809,9187383865151929393300),(1810,101716705083529),(1811,8523323606392395554974),(1813,140201558548671),(1815,77380144848943669944123561),(1816,60755311630180695435149465),(1817,72846562344937564031951017),(1818,3137899),(1819,1144028117624897718),(1820,14698406047),(1821,1711436585126027349),(1822,864779649745617045),(1824,123709756268698),(1825,139104932946113),(1828,14093884489946221781047),(1829,819742003801809045),(1830,1139541563380416668),(1831,2367765),(1833,8376890204021711677795964230615062),(1834,14228578425),(1835,103915929772194),(1836,13872496541113814360117),(1838,8670956115124821655739),(1839,126455112474729),(1841,105563922063512),(1842,1139543212715417788),(1843,8892344075503443386521),(1844,626463553862685261213461602450),(1845,136353804877976),(1846,11437553318590417281059),(1847,945824577541351404649922805790),(1848,7896071247043240837177),(1849,139104395993275),(1850,614082641869839596455638401188),(1851,117111613096084),(1852,112163139592379),(1853,68010268644545904331948184),(1854,65893504672012992762839186),(1855,842274297536159913),(1856,7859218298442515423265),(1857,72846082585455016682102953),(1858,557135889237524022544242639009),(1859,8519245926844083963435903720292405),(1860,1013432526403436665),(1861,1013431975842226336),(1862,118205620691001),(1863,846777897163399321),(1864,846779546028302490),(1865,72846488553457668425375913),(1866,465521072037501322492722258073),(1867,999917328669417622),(1868,1080961229026295973),(1869,864795043109781656),(1870,161083554103324),(1871,633898146676441610717519790248),(1872,9445818463005819003055),(1873,77380107905914827313840288),(1874,869298094726373530),(1875,96718677547956825762471968),(1876,109961364316245),(1877,6973698017312745242760),(1878,9445881516151193452734),(1879,96718529974004236287385648),(1880,22971730593165382785392658),(1881,55617340003330373889319048),(1882,13422764117),(1883,941365035351441603),(1884,8892402629445357707420),(1885,128657558904986),(1886,72846303896839356083912840),(1887,77378373727311667563667616),(1888,2974055),(1889,8892344075503913148569),(1890,1135019818724311220),(1891,117659959255191),(1892,9371810785588482990238),(1893,8892402629446632571036),(1894,58337349310489194053025928),(1895,77378779596215884910551200),(1896,986391134141128853),(1897,29017651170518961557438492),(1898,8855274923878597517424),(1900,139104060276923),(1902,123159665344664),(1903,64080005230591513344573586),(1904,123159664648287),(1905,108207494967681382668558440),(1906,76776124715054914449703099),(1907,14020088508102268690485),(1908,16644833494),(1909,77380144857966262831407275),(1910,15705358435),(1911,8634112124236333826086),(1912,128658296529007),(1913,123710025195694),(1914,115763281340272815010472040),(1915,11584848046354197815322),(1916,1153060609002545301),(1917,1153045214564819145),(1918,100065759666233),(1919,999919526350258338),(1921,869298094457921700),(1922,4464621031426389106729),(1923,1080981572541087827),(1925,9408924974858399916207),(1926,815245002385178787),(1927,102265185853589),(1928,1144037463138140328),(1929,8634062623128440471701),(1930,1153060608734486715),(1931,16644751572),(1932,108203030301612311140818985),(1933,72846562344933714600403120),(1934,76775940211555689762717816),(1935,129758144225455),(1936,70730646814520908402647144),(1937,1144031967324995710),(1938,14228070425),(1940,8707921675710759395486),(1941,136354408915156),(1942,13872816334623797616744),(1943,860290344910356643),(1944,138554573144173),(1945,7084387462558729584693),(1946,72543445194081598597414971),(1947,98964435640381),(1948,105565196886077),(1949,1724984222479786092),(1950,58035080741394615225794622),(1951,986394983572717723),(1954,16644833492),(1955,15033376853),(1956,128107333427397),(1958,1711499815500619836),(1959,10201260105),(1961,16711745688),(1962,14362935448),(1963,7859231816388424515733),(1964,959373385405841557),(1965,117111008960674),(1966,100067638714425),(1968,106663500767381),(1969,9371765743541136859193),(1971,999919527021469858),(1973,8855473085557985108026),(1978,1616862092395864126),(1979,6369414459848786694579663816376346),(1980,3407821181341525858087600866607128),(1981,873787398487720084),(1982,999919528095203486),(1984,1693419987324641335),(1985,999919526820143266),(1987,1711473424000327772),(1988,864790092890742843),(1989,824258248618221716),(1990,52177918696913520918137652931048202258),(1992,76775644937549720843518036),(1993,4464575970687882510377),(1994,5152326321881675633140641840980141),(1995,767598994579597709721581092926),(1996,8191322751510791807128),(1997,71938096822548198619160739),(1998,1711466822836650049),(1999,1711473423597674588),(2002,98964167139383),(2005,140204377374932),(2006,8707723493685574607012),(2008,13872816333525359730792),(2009,71939388288306286689861830),(2010,1121502422705283220),(2012,105565600006207),(2014,819738703185780789),(2015,10201538645),(2016,14362288213),(2017,14363033721),(2019,115461271246285942704291899),(2020,1053962723623739578),(2022,8633941019887630368831),(2023,122060489162949),(2024,1053964373293834426),(2027,9297996782744386895935),(2029,129207717552335),(2031,628946084324729675706699268298),(2032,9298010295745849467036),(2033,136354475966616),(2034,1720480623255085150),(2037,864793395117137981),(2038,120410080755861),(2039,589330793994154389098380648603),(2040,1085491218744877215),(2043,94905288791508336031121434),(2044,131407344656581),(2046,846777897163530409),(2048,76171181937670413842587752),(2050,9372026984762097385631),(2052,779216205366214819),(2054,71939794188732401953521810),(2055,115460902113240587350884446),(2056,93094003535883734136274964),(2057,6247576424156337638436999453360148),(2058,945858734049547451274579796062),(2059,14295474329),(2060,129758144315567),(2062,115461271246282647860666462),(2063,7084387463658375430199),(2064,8486367067297953923135),(2065,15034122361),(2067,111225787599531549674766384),(2068,96717496956335008839499805),(2069,123709756727498),(2070,963886880973070394),(2072,4686036005154961498171),(2073,75263454537274165730443410),(2074,58035154713018495121809467),(2075,15385080012813586153514),(2076,8486367065098930667583),(2077,1085491220154286273),(2078,12214247475),(2081,842268249215500451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5457a83c71709 0x1f4c32487a30eae 0x1fba1e3c01302ca 0x138427586bd009e) (w 0x353a1eac6970df6 0x1c0e7768f311552 0x1bf401d814b0c29 0x233c3ab8af50e06)) (q (w 0x1b1c34b864911fa 0x60c69e47038eaa 0x1bf412b82531d56 0x53c701803b0056) (w 0x355c6d18b7b02a6 0x1852399c76505ae 0x1d5c399879d8292 0x38147358efb002a))) (q (q (w 0xf1c3aa83d50e06 0x37434b86770c92 0x4c0b286750fa6 0x187460d40dd945e) (w 0x12645438fee82cb 0x3df46d0859b01aa 0x32ac42143c78b3a 0x1a5e0d18f0c87ab)) (q (w 0x4c06e83c71f55 0x1c0e17889c2878f 0x1e4c5ca473392f2 0xf1e00983c701ba) (w 0xf1c3e9c7a91729 0x222a1e3c0dd0026 0x1d9447e88671ad6 0x32923f7ca5d1356)))) (q (q (q (w 0x1fbc4d5897106a2 0x31429787570eaa 0x3f445ca859d0f56 0xf1c06e80130c92) (w 0x1fbc7e8854c8fdf 0x25821e3c3c70026 0x15364e4899b171e 0x1f4c1e347ef946a)) (q (w 0x32fa06ec01301ba 0xa741a98da9073a 0x37606e8a2c878f 0x1e8a421c61f0fb9) (w 0x1d2c06e45438a86 0x25c67788a309117 0x29764ed86d713c5 0x14ca4d2ccd51349))) (q (q (w 0xfe62ce83f90a8e 0x26ac2a3c751117d 0x37433786491462 0x1d3c06e48bf9116) (w 0x374336856894d3 0x2dec09788c08ad3 0xc8c0a980c10c32 0x1f04336866f0036)) (q (w 0x217436383429183 0x23044e18b8f118e 0xa740cb8565127a 0x19243a889950756) (w 0x275c220866f12ba 0x1d3c4d589fd0cda 0xd0e06e88bf0ad2 0x365c2b4c5611279))))) (q (q (q (q (w 0x26ac50c89fd0b62 0x1d3c1fc874b0cde 0x48a1a1c0dd0686 0x28ba091c071063a) (w 0x3743a58a310686 0x127c5f54343944e 0x1a74204841104ba 0x88c11882290d36)) (q (w 0x3bec35d8ac50566 0x312a1fcc7c5062e 0xfe44e1835310b6 0x26ac06e867912ba) (w 0x275a1fcc3431456 0x216e33986bb8aae 0x27ac4fe80dd07f2 0x19242a343f9989e))) (q (q (w 0x27ac4fe8a3110b6 0x3741fc888b1356 0x14421fcca69145e 0x3722a3c4db096e) (w 0x1dac632485b8ea2 0x13c21886c50462 0xd0c33c80dd0a5e 0x40d44d5488b87f2)) (q (w 0x19cc7e7852e917f 0xfe644583f901ba 0x4012445c6cd1461 0x222c51548c1806e) (w 0x291c3668a4e9117 0xd0c1fc897e918f 0x275c2ab89fc8687 0x1d3c545c9eb148f)))) (q (q (q (w 0x3741a1867301ba 0x2c021a1c0dd0e96 0x2a462978f7d0e1e 0x275c4fe855d1431) (w 0x2a465488342953f 0xd0c4c5874b1e21 0xfe406e8a910ce6 0xb6c179892c8687)) (q (w 0xd0e1a18a2685e7 0x2d5a1fcc7b51621 0x265414e819705c2 0x270c4ae8a311dc2) (w 0x1ee4583498b9356 0x1df477d8b289523 0x1d3c4c54aa98f6e 0x19e442d8a911552))) (q (q (w 0x216e06e834307f2 0x31c24c5c7b71729 0x166a554cd810f6e 0x1df43bc8b290976) (w 0x216c5134ab98f6e 0xfe45548d0490b7 0x216c3398a69144e 0xd0c06e86491572)) (q (w 0x1de2534cf1110b7 0x1ed453481771a9a 0x29a61a180dd0cf2 0x374534866d1455) (w 0x29a43378a2a94d3 0x5ac5184a6981ba 0x216c384897e9553 0x1cc606e873114d2)))))) (q (q (q (q (q (w 0x1cc2534c3510145 0x1852398c0dd0e9e 0x8cc650838f020a 0x1cc43db877d0ef2) (w 0x1d2c06e834310b6 0x2a1c6a240dd81ba 0x167429780ff009e 0x3761a180dd0a66)) (q (w 0x1db21a1c65512b9 0x3fc03b4655862e 0x315c48f407780a2 0x216e28a8c6d0e63) (w 0x17c55cc5230435 0x201c10d4ae785de 0x2d2e3a78c4e9693 0x436626810d0671))) (q (q (w 0x24c616c82dd1261 0x3745a6c7c10ed9 0x1f046bf4b519696 0x27f42ad893c96af) (w 0x217c10d8dec96b7 0xc944bc895d171e 0x26541ce8b5b063a 0x2d444f582d71386)) (q (w 0x2b9a5b1c9ab144e 0xa5c3a58a31187e 0x27ac4e1831112f2 0x2d8c1828f89057a) (w 0x2d8e3a789ab16a2 0xc8c5b4c74f16b5 0x2d465a889eb16c6 0x11d421284e308b9)))) (q (q (q (w 0xc144bf4b638726 0xb8c59f4305861e 0xa5c573430f853a 0x183c23f497f86a6) (w 0xe4c76380151816 0x3a1a573c59b0b3a 0x24f44bc8aad10be 0xa7419483250636)) (q (w 0x270c4d58995117e 0x1d2c182432985ae 0x2d2c06e876d0652 0xc165a88a2b144e) (w 0x4542be819b1c41 0xa745cf8807066e 0x211c625832990be 0x219c3f087fb1042))) (q (q (w 0x247c35486ab0b7a 0x1e2470b90311242 0x1eb4518888b187e 0x28ac5a58583060a) (w 0x26ac4e1835316a2 0x27ac4fe8515144e 0x1eb63e28c04860b 0x28c418b832112d5)) (q (w 0x26ac3e2874b0eda 0x2d445a580dd060a 0x56a182ca2f0e9e 0x1a72084c109024a) (w 0x24aa0add0191ad2 0x25fa45fc93105c6 0xc943b6497f8742 0x2d4618e876c967f))))) (q (q (q (q (w 0x1e2413086a1114d 0x244c49083e51b52 0x229e1d0835310f6 0x220602f82dd1101) (w 0x2e52167c631059d 0x11f25bcc3050f6a 0x12ec3604b8589c6 0x24d4187898c8977)) (q (w 0x2d8a602c9e51376 0x2de406e859b1bfe 0xc144c5874f18e2 0xc160208f7681bb) (w 0x37c24c5c6cf14e9 0x108c6b74b63863e 0x127601c849c8847 0x22fa231c76108c5))) (q (q (w 0xcc42b848bf87c2 0xc1e1838ebe8ae3 0x3fda1e9c5e707a5 0xa0c7664b79852e) (w 0xe4637e83909837 0x1b62628c2971bc5 0xee40e846d98c3a 0x18363068e1883a3)) (q (w 0x394a054c2a30151 0x1f0c6bf4c57832e 0x2a7634a8a9c9933 0x160261ecc3d0a5d) (w 0x182c74245818772 0x7063c181c09943 0x6c2655ce6901cd 0x1eec58841b18f06)))) (q (q (q (w 0x33463278f18997f 0x220266ac5fb0041 0x246554881852a 0xfc63c183f09957) (w 0x31aa1aec35b06b9 0x1b743fa4c6b8c42 0xca61d583288feb 0x5ea630c6cd18c1)) (q (w 0x16c15382ab05da 0x29cc3fb87d7105e 0x2fd62868bf4905f 0x293a673c0dd1459) (w 0x216e4e68a0710b6 0x302a398c7311f8d 0x30dc2fb8131024e 0x28c2093c0150ce6))) (q (q (w 0xc8c69147318e62 0x16c40938c7099ef 0x26ac3a58edd0546 0x219c086412799ce) (w 0x31b425a891f15b6 0xd4470483a11c16 0xa5c4dd89f713ea 0x270c122893c821b)) (q (w 0x26e463689e29a0b 0x19b42868b269a0f 0x1a8468387310f82 0x247c2ab86e90076) (w 0x216c4028897121a 0x1ba628a82970546 0x1cc64e782451291 0xaac3fb815f0fb9))))))) (q (q (q (q (q (q (w 0x14642948c4d066e 0x201c56d88670a36 0x31b4490891f10aa 0xe841a885bb0b7a) (w 0x28244de8a071c12 0x17ec2c1810d0dd2 0xefc60e4519852e 0x23401d80790502)) (q (w 0x6c5bd80c30182 0x54c1918cf70cde 0x364a03cc7c50f5a 0x14346b0808d802e) (w 0x275a1dfc54f0187 0x27f42ab83bf0cda 0xa8c28c89eb00f2 0x336c5718060877f))) (q (q (w 0xd6414b82a302d6 0x184190876c80c3 0x27f228dc7c50f5a 0x18603086730a9e) (w 0x27722a7cc0d1551 0x14542ab8f2318c2 0x146c030854f13fa 0x14644f587c5077e)) (q (w 0x177c2ed85dd0b82 0x1e433680c280c3 0x1e443a88fd680f3 0x155c4f08079118e) (w 0x293c28a8897123e 0x14644f58061140e 0x176c2ef85c10546 0xa5c67381270bba)))) (q (q (q (w 0x278c52e878c80c3 0x225c48f85571372 0x27ac45b89fd0a2a 0xe3c08282970d5e) (w 0x1df415187790466 0x1d4460243bf8f6e 0x193458b45199c46 0x31e44aa851913a2)) (q (w 0x249c42f8b4f0fd6 0xe8436687911242 0x26ec4f289f713e2 0x146e36687908a33) (w 0x1d44398857104ee 0x268213bc2971c46 0x273c4b38751171e 0x1db43a883268a9f))) (q (q (w 0x15c428d854c864f 0x247c13b854f0ea2 0x1d2444b885110c6 0x9de28c8297100a) (w 0x388c42a8245126d 0x1b343c6816b1242 0x336c28a8f07137a 0x3a8c28c829704ee)) (q (w 0xe3c0828107077e 0x8cc1a782a31722 0x9de3db87790efa 0x168422e800b0c7d) (w 0xfec3b686731942 0x291c2ed861b0f32 0x12ec26084bf13d6 0x9dc72186b9070e))))) (q (q (q (q (w 0x1edc3bc877d0466 0x17742ed85c100c2 0x1864d58ce7024e 0x289a13bc66f167d) (w 0x2a3c656406180c2 0x229c188885f077f 0x1d1451789c312fe 0x19b43b68a3105ae)) (q (w 0x16ec41743118f82 0x23c41ac8db5189a 0xa8c5178c3f1386 0x219c310861f0e8a) (w 0x248448f885515b6 0x4341888a311f8e 0x160c2e085fb0bba 0x17ec2ee810d148e))) (q (q (w 0x15f2188c5830b82 0x313460f87fb108e 0x16f448f8adb10ce 0x3824705878b0b76) (w 0x271451c82372042 0x434188803b1476 0x177c2fd85c10b06 0x4363a285dd0bb6)) (q (w 0x5ac42a8c0d1a09 0x222c4e1878d1242 0xc4651887b7116e 0x3a8a1fdcdbf1dd9) (w 0x1edc3a289eb0622 0x24fc6068ea28623 0x5ac4908855048a 0x27b451d89c51f8e)))) (q (q (q (w 0xe3c08283fb0622 0x1de41a782331722 0xa8c08687b70efa 0x1d142ee85db0b82) (w 0x9161908bc6821b 0x1f14151807902d6 0x4344f58a31148e 0x26ac2ee85db0bbe)) (q (w 0x186673812700c2 0x1e64f585551431 0x7ac0f3824f0371 0x49e14e8c48821b) (w 0x17043a88a31132a 0x27ac28a80dd0bba 0x20fc1948c4a8623 0x219c6268a731036))) (q (q (w 0x16f4490891f15b6 0x382c1d08c6d0b76 0x28bc51883531c12 0x145418887451386) (w 0x17744f585c10b06 0x201a188c9fd01ba 0x15c43c889210e46 0x28cc3a889fd0a2a)) (q (w 0x1edc6c08eed1462 0x17044f5831107f2 0x289c4bc80dd0bba 0x1db463f8d928623) (w 0x3882194c7c10a1a 0x14663a1854b0c62 0x26aa28dc66d0651 0x146c35d43118622)))))) (q (q (q (q (q (w 0x27ac4fe80dd0bb6 0x18ec042820c8a37 0x227c5a781970a32 0x24844ae888b10be) (w 0x19240938c150c42 0x14543e282450eda 0x27f44ca89eb148e 0x49e11b83171462)) (q (w 0x83620882510815 0x146c01d8127144d 0x176c3a885dd0b82 0x2d2206ec0dd0bbe) (w 0x49e14a83a505b2 0xe6c28cc6c71865 0x1a7a28dc78b0f0e 0x1bf410283910942))) (q (q (w 0x153625087968723 0xa4c01a85f11f06 0x384698454f81be 0xf442a743918722) (w 0x49a2a7c03b07a3 0xefe14a82d9077e 0x34ba2f8c0d90699 0x193427c463f8886)) (q (w 0xac06c8a2089f3 0x2aec362464d9b0e 0xc6c339828e8dd3 0x25743278f20851f) (w 0x1c8e5138a2b1462 0x1de20f7c1ef0ee9 0x130421c47319e2a 0x1e5e11983988873)))) (q (q (q (w 0xd123cccb651791 0xb6459c482f87ba 0xb64170894a90b7 0x23c67ba8b44914f) (w 0x40545cd86870f1d 0x252e29382a68f1f 0x25fe1648a8d203d 0x26c2394c7291355)) (q (w 0x12f428947ef8fde 0x1e2a289c47d08f6 0x43221ac4352072 0x94c14549e18316) (w 0xd2a4f1c7410e6e 0x291e06c8a219d22 0x27344b28b8f133d 0x6a40f449b5936a))) (q (q (w 0x2f32547c27f14bb 0x6e40f44aa98f72 0x9c01286c495c7 0x2a8c25f8610964f) (w 0x2ce63db877d0ef2 0x153601a80370a99 0x37c5578293001d 0x37c2ce42938a9a)) (q (w 0x2d2606f8e408a9b 0x201c5c8c29512f1 0x44c1f34b9b9242 0x301679d8788978f) (w 0x2f2624cec10d11 0x1cc2630c32302a6 0x54c5bd4c798f6e 0x9e47674c7f8646))))) (q (q (q (q (w 0x25e406e89aa99cf 0x1cfa030c0610622 0x51443540dd84a2 0x26e557809b026a) (w 0x1db209ac7970689 0x8c40c541458636 0x88411583448317 0x49430c43118516)) (q (w 0x6f611881bc8f2f 0x10d209acc5b0269 0x2c743b9486b9dea 0xd0c5134c5b8f16) (w 0x3846ec90328687 0x341e1a3834501b2 0x289c4ca8d6712b9 0x97a68cc9fd13ae))) (q (q (w 0xd0c4eb425f83da 0x6142f888ea8687 0xa4e2ef8292830b 0x196a2f8cef31671) (w 0x1df41bf8aa30a0e 0x3bcc5734b398f6e 0x2b9e5a58673167e 0x34be2ed8da1001d)) (q (w 0x2ecc103818502e5 0xec2ed8aaf1a5e 0x2e6c5e04bb38526 0x14545d98b9b9dda) (w 0x6dc51882af13fa 0x17c44f5899515ce 0x17c63a88a8b1696 0x2ce42ef80df0135)))) (q (q (q (w 0x112c24d8fb28137 0x3a6c3094ae78a02 0xd1c73186129767 0xec2ed85011766) (w 0x2a2c2f887510136 0x3034391409b9696 0x2d2c54587b70e62 0x183c5bd45f18ea2)) (q (w 0x5459f83251b26 0x30ac619460f8ce6 0x2abc6d0800f030a 0x25e20c2c205068a) (w 0x217c4e18a27077e 0x28bc5e489211767 0x6145cd4d2f932a 0x27f428a8d2f0b82))) (q (q (w 0x26543078a31055e 0x2a2c5a585f113d6 0x26c01a80390ea2 0xabc44089788137) (w 0x27f44ca89eb127a 0x17c614a8c46830b 0x26c5cdcb5b13d5 0x28cc6028a2e8137)) (q (w 0x183a623ca311e62 0xc9447683dd0072 0x156c4a34d31802a 0x22024faca0713ea) (w 0x26844c2894906c6 0x22064fb8a09139e 0xa5469ec1971675 0x260c4b288c7114e)))))))) (q (q (q (q (q (q (q (w 0x28e452789cd133e 0x220479c8184914f 0x2a2c5a58b3913ea 0x6163a8809b0736) (w 0xf72440cbb31225 0x3c7a2a6c5c10a9a 0x220453e48c78d42 0x231c6028cdf1976)) (q (w 0x27f428a8d2f0a9a 0x26544f588a71462 0x614698839b18f2 0x2d2c545809b0ea2) (w 0x2a8c19f8aba830b 0x311c3db877d0ef2 0x2d2c04d839b030a 0x1db43db8a2e8137))) (q (q (w 0x316a0c2c6730636 0xd3c518833f855e 0x183c3508077056a 0x3f6c53085a10b82) (w 0xa4c01484991056 0xc6c0c2899516ea 0x1254261454d9696 0x3c326842b0a0e)) (q (w 0xd1c640818301c2 0x2b6c7a6834f0522 0x26541578bc1123e 0xc6c3b687b70d7a) (w 0x6142a68a310ce6 0x26c5a58a8b0ea2 0xf742ef882a81c3 0x2d6a0c2cf1f1f2a)))) (q (q (q (w 0x1d444f580e11a62 0x1a2a070cb4b1516 0x33740c442918c3a 0x1e220c4c4991b32) (w 0x2ad4568800f0a32 0xcfc3b985c1121a 0x1a845188995055e 0x28bc24c8d990312)) (q (w 0xdec6c383770e46 0x38404d8d07069e 0x95434f41898ea2 0x12642cf8d3307ba) (w 0x946cd81bc84ab 0x61412a8d870d8a 0x6243918b4b18f2 0x26e04d80e10ea2))) (q (q (w 0x76401d86eb0e7d 0x2e445b40e18cda 0x364c0708185864e 0x14341498b570bb6) (w 0x26c33687c10eda 0xf72070cb4b1516 0x177c06ecd3301ba 0x1d4428680e116ae)) (q (w 0x2a2c04d866d0f82 0x95c09a40e19696 0x76401d873f0e82 0x177c6c981850cda) (w 0x39cc2868b570bb6 0x26c33687c10eda 0x3860708b4b1516 0x37606e85df0f2d))))) (q (q (q (q (w 0x38419485db16ad 0x19b4286875101ba 0x2d2c545809b0f82 0x1f1477d8c848137) (w 0x3765a58a8b0136 0xd345e28c6116b5 0xec1028b09013e 0x1d4414980dd0bb6)) (q (w 0x37604d8b4b13d6 0x74c0078ae70075 0x3645e1802b1542 0x39e42ce834501be) (w 0x1af437f8aaf1df6 0x1f145458aa901ba 0xaa070c09b1696 0x182c73c8ce7148e))) (q (q (w 0x1eb404641358a0e 0x3282046c7c5048a 0x39e4261861b19ae 0x234027876b0b02) (w 0x176c2ef803b026a 0x2aa406e86bd01c2 0x26c3e28a8b048a 0x54c5cd40dd9696)) (q (w 0xec2ed85010c32 0x2a2c06e83bb0772 0x3765a5809b0f8a 0x37640a980770695) (w 0x74474c8411056a 0x374604836f062e 0x26c3e28a8b048a 0x176c64c40dd9696)))) (q (q (q (w 0x37467b866d0186 0x1845a58a8b0136 0x1d3c030cb4b0ec2 0x30e3e082768137) (w 0x26a06ec05f1279 0x1c7c518409b8e96 0x40f44bc40e19452 0x6163a6809a826b)) (q (w 0x6263448e350f11 0x1a6a0dec1fb0695 0x34120e9c1ff0d66 0x24f20ecc9eb026a) (w 0x25e44fe899517e2 0x9de5b2878684ab 0x14ba0ecc1d912f1 0x40c299429395de))) (q (q (w 0x1bec264432782b2 0x2a5428943298bde 0xc9e1938b7a867f 0x191a09ec13d07cd) (w 0x3ce480844958356 0x9e420344c3945e 0x6cc38e427986e2 0x1326174899486e3)) (q (w 0x31040b4451992ba 0x101c0e782348a9b 0x195c4eb41cf8506 0x272c1e3899c8b03) (w 0x298a1e3ca4b1366 0x167e3a585eb0bba 0x298a2f5cb991951 0x2adc1a245ef8e96)))))) (q (q (q (q (q (w 0x1cea305c03b0402 0x183e14281eb0462 0x1e022f7c7550bdd 0x275a1a0c341157a) (w 0x1d2c51646478ca2 0x17bc3e98a2e8caf 0x182c77f46eb8b3e 0x12461cc802b0922)) (q (w 0xa543528dbb2025 0x29f459883631dce 0x214c46481ad12fa 0x1d9447e890315b6) (w 0x297c0348d8d0ca2 0x14942c18491041e 0x1f4c06c85fb0ea6 0x166c06f87570dd6))) (q (q (w 0x1d2c2cf85ef0b3a 0x396456e8ee680d3 0x1a44ee89b912de 0x1a637587531b1a) (w 0x1a4500856313b5 0x126c1e7872e80d3 0x2d742858505094a 0x167406f859b0f5e)) (q (w 0x1a46cb8462879f 0x1a62cf85ef079e 0x166c73b8d450a5d 0x1a603484918b3e) (w 0x150c37a86390c29 0x2d8224dc5051706 0x187436486a31892 0x2d741e7849a8a87)))) (q (q (q (w 0x28142a18a450f5e 0x277c51f8a371496 0x1f4c3a9874b00d2 0x17bc2cd84810b3a) (w 0x82429740698b3e 0x12443d9859b077a 0x1d542f7859f00d2 0x8263d58c5280d3)) (q (w 0x153a0c6c6b70319 0xca603483910652 0x7e21e7c1d31055 0x2f947f741f99f9e) (w 0x166c2ce849901aa 0xca40fc44919b42 0x1d5c80043298b3e 0xd41e887250f66))) (q (q (w 0x1d4c3a58a5b0652 0x166c24c85110fa6 0x1a42f78a850b3e 0x12441e781f88653) (w 0x167c03483290dce 0x100c5bd40698cae 0x1a3c51441f987fa 0xf3e216852e8653)) (q (w 0x101a248c44f084d 0xc7c5df449b8442 0x55405985328a87 0x184c23e87b301fa) (w 0xdc28084e30c22 0x1af42978b83009e 0x17742ce87d30b36 0x403207ec0691a3e))))) (q (q (q (q (w 0x9446f86c50942 0xe44071454f804e 0x546c940e3806a 0x1bf42a780e28723) (w 0xf1a071c03b006a 0x1ecc7f786a12002 0x1d4c30a879314b6 0x38c1e881210eae)) (q (w 0x16740628da1150a 0x166c24c874b0fa6 0xc2c07e8d1f0bba 0x38e68f85dd0b3a) (w 0x2a3a07ec1350985 0x792090c30d002a 0x1d92185c1ab002a 0x93434d43c79cbe))) (q (q (w 0x1ebc6bf43d18e5a 0x1a40718d1f0bba 0x38e09a816880d3 0x27a44ea855713f5) (w 0x1df42f587788987 0x25e409a854c8a9f 0x125633584948a9b 0x289a12fc26104bd)) (q (w 0xd9454c459f8c8e 0x17ae17289c28bbb 0x1d544fe45ef932a 0x16062c08a2c8c17) (w 0x242c4ae46399456 0x34ea347ca2b0ca3 0x18f631e82c70886 0x1b264e182f912b9)))) (q (q (q (w 0x2d8a375c0cf0675 0x1ec475646fb97fe 0xd6c706835c8dfb 0x9bc427889486b7) (w 0x1a47e1435d89f6 0x1c7e354886c80d3 0x1fda034c75500d1 0x28b2392c6a50d4e)) (q (w 0x8cc206406980d2 0x23dc39c472d845a 0xb8c4a246b38d66 0x1a63a580688e5f) (w 0x1a43e88acf0a5d 0x2b4c724476b945e 0x28fc4e387939f02 0x270c3f38f808f2f))) (q (q (w 0x1e5c3f98921145a 0x1e5e518899501c2 0x1e041188e27001d 0x10b42188aa314a2) (w 0x1f4c2c087968fa7 0x326c75d85331b32 0x176c2e080690a5e 0x28ac3b58a2f0bbe)) (q (w 0x3d745bb476b987a 0x1f4e5168a3101c2 0x28c23b5c76b1e55 0x17043cb486d80d2) (w 0x1e4a3cbc06914b6 0x29244e4899b1466 0x296c2e080690f2e 0x29623b5ca2d0ed6))))))) (q (q (q (q (q (q (w 0x1efc03a47938eb2 0x1dae3b58e8900eb 0x170403487a70fa5 0x1dac3c9902314b6) (w 0xb223b5ca2d145e 0x20ba087c111021e 0xdc01c8aa30682 0x2e0c25c8d4501fe)) (q (w 0x3fe034852f0a66 0x62477487591dd9 0x2b423e43418d96 0x28043ac85530026) (w 0x28c41a08a1d0abe 0xe6c1f98d8919c2 0x31a411886a11776 0x12e46a28bf709c6))) (q (q (w 0x14bc2998b830e1e 0x1d46ff848100d2 0x166c5ca859d01fe 0x1d65178a2b0ed6) (w 0xaa07fc85f0435 0xad46c480730462 0x1b2e3db87788683 0xd123b5c517142d)) (q (w 0x1e5e145824d04a2 0x1e9e3fb851f1089 0x27a3e9cbd1145d 0x144c2a8845d0016) (w 0x6e401c825b179e 0x13fc23e42d385a6 0xb4c0d586450076 0x51c20180bf002a)))) (q (q (q (w 0xad4477801502a6 0xc7c15b81cd02fe 0x2fba0e6c31f17de 0xad40e681e907fe) (w 0x79a0e6c31f002a 0x27c169c17f034a 0x2c9401d43ff801e 0x2b1462c802a8807)) (q (w 0x11ec0a684bd08bb 0xc7c00a8bef08fa 0x7a457f84068a27 0x191601c803504fa) (w 0x7a420382d10371 0x9f40f442d18c8a 0x243c01546458356 0x11ec25e882f958a))) (q (q (w 0x2fbc227806d08fa 0x22c0978147001e 0x19ac18f80151c2a 0x1d6c3ac809e8117) (w 0xec229851300ca 0x5433586450116 0xa0c168408b863e 0x3d842158ac50056)) (q (w 0xffc2288df485a3 0x340bf8b230076 0x27c13e8a5c87ff 0x11ec225844d0076) (w 0x2ac1ff8f6105a2 0x54038806500da 0x27e0e6808b063e 0x60c0158507189d))))) (q (q (q (q (w 0x5401b8d93021a 0x3744049808b0122 0x27c0a38bef00da 0x346fb41cd863e) (w 0x24c0a38dd1039a 0x22c00a809f006e 0x5fc1c28ede813f 0x145c28a89f8839b)) (q (w 0x27c3398f1685a3 0x145603480128a27 0x2eda289cd970a25 0x27ac5168f470bc2) (w 0x3d840bf89170076 0x2fbc036882f0856 0x19cc049831f002a 0x22062898d97013e))) (q (q (w 0xade007817f056d 0x6e4453cc1b0055 0xe415b800d0856 0x3c0bf8916856f) (w 0xadc01d845d0856 0x5444080ab029a 0x254047808b063e 0xaca15bc5130126)) (q (w 0x114423b84ff158a 0x3c0bf89170076 0x1b4055882e9103 0x53422e482f863e) (w 0x117618f882f17de 0x291451b81c9147d 0x11dc75b845c8393 0x5415b8881089a)))) (q (q (q (w 0x144c049808f063e 0x12dc26d84a6856f 0x2fba22ecf49084e 0xc7c036814d829a) (w 0x306c7d681b8894f 0x10ac562802b0306 0x34226845d08ee 0x27c3398515002a)) (q (w 0x144c04a8d970116 0x17847a3482f894e 0x27ac51686ff09de 0xe4c48b803b0eaa) (w 0x22040bf8f4915da 0x5435e882f001e 0x24c0478671063e 0x19cc04585131b2e))) (q (q (w 0x300a277c2b7013e 0x81c015800f0856 0x11441b7834b03fe 0x2d521efc03b07be) (w 0xac007842b092e 0x9640f08c1b02fe 0x543aa83df04fa 0x129c0728095063e)) (q (w 0x22c04f86730a2a 0x2562898093011e 0x11da15bc2b709de 0x101c215809508ba) (w 0x2ac0c181d70056 0x3c2268b2b0566 0x129c15b8385039a 0x14542898d97011e)))))) (q (q (q (q (q (w 0x54045809f0ce6 0x1a42fb408b863e 0x11e45fe40958be6 0x1d3c2fa8013021a) (w 0xec67187590eaa 0x2fa009c095001a 0x5418f808b03be 0x5fc48b803a813f)) (q (w 0x129c009809e8157 0x150c0a380ab165a 0x332c00a831f0116 0x19459680950156) (w 0x51c00a831f017e 0x3d12009c08b0a86 0x2cb40098c370ce6 0x5418f80bf00e2))) (q (q (w 0x2cb452940138116 0x5418f80bf00e2 0x3204571409f8116 0x1d4460681f9080a) (w 0xc7c00a809f0ce6 0xe40458543028e 0x60c1418b62813f 0x114c23e84ff0056)) (q (w 0x27c25380150cd6 0x27e009808b1d2e 0x2ac6278ccb0aa5 0x1c4009809f028e) (w 0xc7c05f8065165a 0x4e0458543002a 0xc7c00a86fb03d1 0x3af45e58b628117)))) (q (q (q (w 0x540098289063e 0x8bc47681ce813f 0x51c04f82310446 0xa2475e8b630076) (w 0x27e00a831f0c8a 0x14e2055c0e118ed 0xd8c55c41cd8862 0x75e2f08e96839f)) (q (w 0x7e621e843f14ed 0xaa15bc2ef1905 0xe9442d43df9ffa 0x10164bb89c11326) (w 0x10f65ce86870f11 0x21546b582b71385 0x25e449e878f1242 0x3b41b642b79356))) (q (q (w 0x176c2808610887f 0x21946fc834688bb 0x31447998d1a88ef 0x27342d589ba88f3) (w 0x13be1688ba8894f 0x144e4c883a5137d 0x1a1a29cc5ab13d5 0x10f22b8ccd90ae2)) (q (w 0xb444f245f38d8e 0xd142b842d189de 0x4ac69944ef8736 0xb422fac34b068a) (w 0x26a22fbccdb00d2 0x27044c9893b061e 0x6be0d78c168d0f 0x28c437dc0691419))))) (q (q (q (q (w 0x1e3e09880c08dff 0x39fa417c4c1070d 0x2b7c3b248818626 0x23be3e28244918f) (w 0x184247bc4eb08f9 0x1e42485cd93186e 0x54c33349179242 0xffc00746678f5a)) (q (w 0x5418c8093011e 0xffe6648afa811f 0x21d65e1887503c1 0x25963ee8621112d) (w 0x25be5038561128d 0x364c39a8c011bdd 0xc941938037006a 0x3382193c015181a))) (q (q (w 0x19563d687c50caa 0x2ea39ac5071221 0x2a9a488c06f029e 0xa540e7497d8cda) (w 0xc9a4c1c3a505b2 0x2e9a4c8c66d0e9a 0x11f24d4c2890ce2 0x86a4d9c50d0ce2)) (q (w 0x12b43b849b985e2 0x33bc2d449bb8b2a 0x2040418b970fae 0x18ec0c987e90ac6) (w 0xb2c163811b0c3e 0x232432986370e8a 0x2a240cb82e91206 0x1e147c9411b91f6)))) (q (q (q (w 0x1d1c3a1865316b2 0x1b7c269863a8327 0x65c6f544d3960a 0x1a943b845a985d2) (w 0xda43b949cd8b76 0xe2c3bd49db8d4e 0xdec73e8a6e93d3 0x28841ee834693eb)) (q (w 0x2a1c6eb4a4781ca 0x1d4452380350416 0x5bc11187b90f4a 0x61403289f50566) (w 0xc7415a806d18ba 0x1961bd877d06f6 0xd02105c37b0ef9 0x82c1bd80290ed2))) (q (q (w 0x130452847a59bae 0x2a1a4fac52f0a66 0x13042974a479992 0x1ed452386c11493) (w 0x1e963d2820b1bae 0x1943d2874f1db9 0xf72032c20b0f6e 0x29243c0420b8072)) (q (w 0x1adc39147a58056 0x1da43bd46b78c52 0x60415983170d6e 0x1ac1e7800f1902) (w 0x1d2c29980730f4a 0x1ca642f87288d6f 0xc5c3b4c7c50ed9 0x26846b8898e8f4b))))))))) (q (q (q (q (q (q (q (q (w 0x292e18f8ae8948f 0x92e3c3824b0f15 0x16a663988610b51 0x3222047c44d011d) (w 0x544d94a5d8a2e 0x30542a28a8c9367 0xa322a2cad11512 0x20047f042218442)) (q (w 0x24fa400c40b081e 0x26b44e28997061e 0x27cc2d58a1494bf 0x27dc2d58a1694c7) (w 0x150e0a9854294ef 0x2a1673c83bb0819 0x269c5018c6f13f1 0xf7a503ca071412))) (q (q (w 0xf7e1898c31158a 0x2a2e4a482eb1341 0x5ca547c3bb0689 0x15cc4f84aa1834e) (w 0x15944ef4aa79286 0x118e2318a05128a 0x11d24efc5e31a7d 0x113e2278aaf885a)) (q (w 0x1e220f8c61f03e1 0xd2a55ac6e1075a 0x2e3c4db4ab7840e 0x28ec4e789a112ce) (w 0x2aee2e28a189573 0x163c066841f18a9 0x2af63668d70883f 0xd2c1a2812b07b9)))) (q (q (q (w 0x10fe21f85908257 0x34da569c7b51b05 0x17c458c43c98792 0x1a6c273869c8be3) (w 0x82e01b820a95bb 0xea56fccc50ee1 0x9441464ae38bce 0x3a3a573c40b0822)) (q (w 0x17945714ae9863a 0x2bb63db8b3e95c7 0x1dfa577c4e70845 0x54c30d477f8f7e) (w 0x4a46a3828c9613 0x3141a44129880e 0x223c3ba8591069e 0xf142074b2595b6))) (q (q (w 0x1f1c2084b2b8502 0x93c39c4b2d82a6 0x1ca4513424f84b6 0x9a61348a0c8e53) (w 0x2ce64ff85cd141d 0x284259fc7b50ef1 0x26644e38a1d1b82 0x286c6e08a0e9333)) (q (w 0x266436b89c519fe 0x170c3a8874d0f22 0x201a4ccc74b0e9e 0x1dac4fb4a11826a) (w 0x28764cc8a308ed7 0x2bec1c4834f03b1 0x184168874910b2 0x14cc3a68eed0e9e))))) (q (q (q (q (w 0x1d446b5877d1702 0x1ed46c1874b1622 0x28725aacb3f0d5e 0xe242b88b5515da) (w 0xb44403892115f6 0x1d34776874f00c2 0x35ac3be8b810a66 0x360c3a58b110ea2)) (q (w 0x287659f86af0f6a 0x2ae44cc88b71a31 0x225c4908863118a 0x18416888070e92) (w 0x3bb43a585710e9e 0x14cc3a88d6b0e9a 0xe245888d830d5e 0x1ed43be81051702))) (q (q (w 0xe2650e8b3f15f6 0x1d2601b80350e0d 0x26663be8ef90a65 0x289c22083fb0e4d) (w 0x26ac4fe89951386 0x198433787b512ba 0x19b44eb8ad30712 0x2d021fdc74f0712)) (q (w 0x28a41d58c3b10c2 0x1c9e7398d631356 0x1ed64eb855d1965 0xb6c3938a190cda) (w 0x289c337895d032e 0x37b41c486490cc2 0xe261fd8979132a 0xe221fdc9a513ed)))) (q (q (q (w 0x16621c4c3f90ea2 0x259a1fcca2712e2 0x154a393c9590b9a 0x34c5f48347025e) (w 0x25662e28bb490c3 0x22fe45f893112d9 0x27bc4f687e51319 0x24fa3f2c9f112aa)) (q (w 0x329a498c9411ef2 0x28e24b3c6ab06ca 0x25c43c3496d9b0a 0x15b62b6893c934b) (w 0x2cf24f7c3ab1a05 0x9640db4a1d8d9a 0x2ae6149818484b3 0x2572569c74f16f5))) (q (q (w 0x1d445694aed8ce6 0x37c55480d902b2 0x2b40578ab90f6e 0x1942978ebb19c2) (w 0x2d3c50f40af8a66 0x166c2e08a671242 0x1c8c3a78c0b0e1e 0x5643a680af0ea2)) (q (w 0x3aec06c80df19c2 0xe24034852f0a66 0x2ae43db8aa900ca 0x28a41c48a2b10da) (w 0xac41c740af9f92 0x14ba0acc107045e 0x14ba057c185015e 0x2622436c5331e26)))))) (q (q (q (q (q (w 0x22fc496896905de 0x25be4b78a22917f 0x28ba50fc7f50f0d 0x171c5334a23815e) (w 0x2b443a789fd1462 0x28645118773121a 0x1a43a680af1e62 0x540d64aa9869e)) (q (w 0x346c0f58b4f05b2 0xa54192822b1226 0x338447583990ee6 0x26543a7810712f2) (w 0x15c75d86550ea2 0x14cc3a68f31069e 0x2bc35e852f009e 0xea0d6c1851552))) (q (q (w 0x176c00c800f1646 0x361c5fb8431085e 0x365c18d82b11cfe 0x3aec06f8051035a) (w 0x14bc02785331a8a 0x2bc35e81851552 0x2e120d6c0af145e 0x1c3c5c184db002a)) (q (w 0x23ae1578f3c8733 0xe642cd85c11462 0x14cc7988ce1145e 0x2bc03489950f8a) (w 0xe660c2852f1d76 0x3204326842f001d 0x3aec02883991ffa 0x14bc3b687511a8a)))) (q (q (q (w 0xe660d681850a66 0xf7c0358ae1001d 0xe643e78c81056a 0x6b403480af030a) (w 0x1a4512406b8eda 0x19360be81ea835b 0x33840078283002a 0x3aec2168a5100a2)) (q (w 0x1f3c29785330862 0x1a43a781ad0eda 0x1d341cc80af00d6 0xc6c436406b830a) (w 0x61403581ad864a 0x61405786bd0d22 0x1db40d6818480d7 0x616035866f0f82))) (q (q (w 0x14cc75d843114a1 0xd8c5f641ad8a5e 0x2c0c15243998436 0x14cc0378d2090db) (w 0xbc3714a25815e 0x3fc6ba402f805a 0xa3e0dc828e81ff 0x2c3c0e88e990821)) (q (w 0x35cc34c46e386de 0x3e2a554c70f11e6 0x1d3c0914ab980e2 0x1e3c33341238036) (w 0x1d3c191815318fe 0x92612488028ccf 0x184a3c7c2511d31 0x217c7cb4ad382a6))))) (q (q (q (q (w 0x15c445f892108f2 0x25b223cd01d170e 0x22fe51c89b516a6 0x1e3e208878f0815) (w 0x25b64ff864f12ad 0x26d63c38fc71ed5 0x184a536c01514d9 0x15cc49f4b03826e)) (q (w 0x26fa588ca3713da 0x2404c44a7894e 0x2c8e00480e48133 0x392004c00901cd) (w 0xf4007400b8016 0x146028800e807b 0x2ba007c0d7001d 0x1a403040d79c86))) (q (q (w 0x39612983d080c3 0x34a2073c6530b51 0x1d840e04253853a 0x16a60348b6687a3) (w 0x31aa4c8c0c31321 0x1e0c5e44b3d8e8a 0x1e663c18798967f 0x3fa193ccf7064d)) (q (w 0x1ecc58440ff85b2 0xe9e1d3878896a7 0xea45644b558daa 0x2d5e37083a69593) (w 0x29cc4a98d150f11 0x2c824e6cdb7139a 0x41c5434b218d9a 0x2d963388b8a96bb)))) (q (q (q (w 0x2d9e0a98309081d 0x34f25b2c50d16c9 0x2dd61768295074a 0x18c63a286310595) (w 0x8ac0f580150e1d 0x2a1c0ac838f009e 0x28942978533115e 0x289680b8325015e)) (q (w 0x14bc3be882f0ef1 0x199a5c0c7b7105f 0x2e166b08cf70036 0x2baa5bac6cd16e9) (w 0x4e41f445d38ba6 0xd8c63a41398746 0x54c3e38a4a8747 0x17441d4878a95d7))) (q (q (w 0x2e3e1d289b8970f 0x344a565c6df1595 0x34d25cac2df052a 0x2b8a36fcb050dbe) (w 0x2e5e7618b059e16 0xaa3d1cae30f45 0x102c2048151050e 0x24f25d4c7c7158a)) (q (w 0x28b4625895d05ce 0x2ece4ae893d05fa 0xb845dfcc4b1459 0x2f2e4ae89c305f2) (w 0x25e416d82f5177d 0x199c6384bbf92ba 0x1d3c00d87510246 0x2f2c5d98f3119ee))))))) (q (q (q (q (q (q (w 0x365c7e14bcb977e 0xba44ca8bb30eba 0x2efc4ae8bcb145a 0x2efe2d38a189767) (w 0x2f2e51486a71531 0x1cea5e8c75b1329 0xb644e14be99582 0xec140873897db)) (q (w 0x1f1c5608d511582 0x28b42868c4297ef 0x1d644fe89090e9a 0x2fdc0a587c70c36) (w 0x3ca5fbc6a11212 0x1f7453a872504c6 0xb3415087d9010a 0x11142218cad1cda))) (q (q (w 0x348c57c89c31486 0x2ecc4ae8d19032e 0x289c7768a291212 0x110e4fe876f132a) (w 0x35844c8855d13ad 0x217c5a787eb0886 0x28645a18921124e 0x1d2c4b88a310ea2)) (q (w 0x1d3c4fe89090e9a 0x2e142d9876c8887 0x28c422187c10186 0x24243a687510e96) (w 0x1c9431e89fc8887 0xd9c3a7885f169e 0x35546e38921123e 0x2ecc51489c31486)))) (q (q (q (w 0x26c50685ab1dda 0x65c516844313d6 0x289c4ae876f132a 0x155c65945b39de2) (w 0x16cc67b863d93ae 0x28b422189eb1212 0x3fa2d9ca2d1bda 0x26464e189951486)) (q (w 0xc8c18e89791bda 0x289c4ca85b3032e 0x27aa2d9c95d145a 0xc9450c8443196a) (w 0x24243a885b30186 0x16ce3a684438ec2 0x2ffe3248d7d1cbd 0x25f404684eb0e6d))) (q (q (w 0x15944eb866d0a1a 0x1f0c350874f13fa 0x24246b08017127a 0x15944eb4c018886) (w 0x156e2ad89fc9807 0x1d346004c058e9e 0x16ce2d9893c9803 0x1c1a605c4431279)) (q (w 0x275a5fcc73917f2 0x30de50c8c1b8aea 0x30ee27484e30b35 0x310a352c6a51451) (w 0x27f261ec9090cc6 0x30f661e8c478eb2 0x28a2624c7591dc1 0x1a0462246dd8dba))))) (q (q (q (q (w 0x164c2c8841d09a2 0x10762d788c701da 0xd1a2c9c55f188d 0x2fda340c3bb01be) (w 0x158c6234bf7987a 0x1e4a622c9d7187b 0x2b246234bf797ee 0x290c57886a51796)) (q (w 0x1b743ad8bf71386 0x2fdc3ad8a430f12 0x313e6cb89788dbb 0x27ac49e81431d4e) (w 0x1d644fe85590ace 0x367c54b88250b26 0x1b7449387eb0d4a 0x1d6c521899505ca))) (q (q (w 0x1e5a628cbf71386 0x1bbc0dd803b04f6 0x36c414f818f033e 0x34408789ab069e) (w 0x4e41f48c3507ca 0x1a84286873b04c2 0x217c2c98a190c52 0x24843f38f810c92)) (q (w 0x2a5c4128a731066 0x249c3f586a51b3e 0x290c4ca82e50dba 0x2b045fb89c30eb6) (w 0x43e4848c510216 0xc645fa86431bdd 0x98c4bc873b12ba 0x50c1f48ea704c2)))) (q (q (q (w 0x2a5c41286a1127a 0x265417286a51b3e 0x14345fb89c30eb6 0xb42c98a191212) (w 0x67e2b38c468273 0x30f44eb810f0272 0x1f9c3f58f810c92 0x265436e8921124e)) (q (w 0x2fdc3ad8a431386 0x249c07a887c821f 0x4e61b387891b8e 0x2c642a0885b189d) (w 0x21ec43b885f15a2 0x1b1c39d826101e6 0x27f42ac89eb0272 0x14340cf893d0eb2))) (q (q (w 0x3e0461e864913ae 0x1a84521810f023a 0x1d6c4ca82e51212 0x164c50c8bf71386) (w 0x3cc3a98a3081e7 0x3cc3a68a2c81e7 0x143433d873881e7 0x3ad2087cf0b0dea)) (q (w 0x98e48487c71a82 0x107213dc5d91f81 0x13444d48bcb1766 0x71c2c786c7022e) (w 0x21fc3c3878b0496 0x1a94484876f15a2 0x2eca14fc5170b56 0x1d941a782d715ae)))))) (q (q (q (q (q (w 0xa7c48688fb18ea 0x3ad42868b971462 0x1a843b7827b141a 0x17040a989090f8e) (w 0x1e84383427b84c6 0x292c6c784e104ba 0x10763248e5f17fe 0x3cc350826304f6)) (q (w 0x98e0a989090f8e 0x142c3b28ac51f49 0xec4908ea10fce 0x1fc4099878b132a) (w 0x292c26f8d910736 0x54c20e85c10512 0x1a8448480f30f8e 0x4c4488427b9462))) (q (q (w 0xa1c140802b0076 0x141433d801b0e72 0x186c3e3850b0a1a 0x9ec5d98b770d8e) (w 0x27ac3b0876f1462 0x54c20e85c104c6 0x1a8448480f30f8e 0xf14525810e84c7)) (q (w 0x1a841318ae30502 0x24243e3876101e6 0x24243e38b2f02a6 0x9ee0798a2684c7) (w 0x24f220ec5af17c1 0x38ba2a0c2630af6 0x15044eb45938a1a 0x2f2c36c8a288c87)))) (q (q (q (w 0x35fa36cc27b0d4a 0x24242a089d70f8e 0x1f1c14485928a83 0xec0a586168dbb) (w 0x3fc40a884f28ddf 0x283414f89eb0c36 0x1cdc0d082810a2a 0x28c43c386c71e36)) (q (w 0x5c2a085c10ec2 0x1d9447d8ad104c6 0x2ffc3b786dd1766 0x3cc3e386430a1a) (w 0x143458286a11212 0x242435085410c86 0x1d542af89fc8343 0xa7e0d088f484c7))) (q (q (w 0x13ce48080131eb9 0x225a2a0c1a114ad 0x222443884190586 0x91c31387e311f2) (w 0x2d046aa8b450b96 0x378451486a7176a 0x23ec56d88c915a2 0x3bb435288fd1206)) (q (w 0x28641f0827b01e6 0xa7c518845f0342 0x24f46cb86848587 0x1d942b5857913d6) (w 0x27f40d08a190586 0x150467c42c38a82 0x113421682648833 0x190e03380be84cb))))) (q (q (q (q (w 0x26ac1a4826500a6 0x63c72b8b3b0756 0x27ac57f8da31f36 0xd45e1813503d2) (w 0x5418f856b0072 0x13cc0458b630026 0x286420c89951202 0x15044fe8a310342)) (q (w 0x242472f82890c92 0xa7c07982c312e2 0x14e0d08a191836 0x300450c41a18cae) (w 0x14c6008a2c853f 0x68465b8a308587 0x28b414f8053145a 0x110c2b641a180a6))) (q (q (w 0x28b407982c31432 0x48a14fc9eb00a6 0x1d44091cddb0cde 0x27f422f8f4f0587) (w 0x14c516829f0e9e 0x348c4eb429f9212 0x28b44848317053e 0x24844d2429f80a6)) (q (w 0x2040cb8dcd10be 0x27f44ca895d1766 0x1d4449e8a311ac2 0x3cc67b874b0e9e) (w 0x28b40d0890904f6 0xa7c4bc876f00a6 0x3cc2b28c0a8343 0x28b40d089d7053f)))) (q (q (q (w 0x14c5168cb300a6 0x6863ab8a3080a7 0x32ca1a4ca431a95 0x1d54518429f853e) (w 0x110e1818c5c8833 0x13ce14f8ba31459 0x2e8a2a0c3a9178d 0x15b614f8a2d0eaa)) (q (w 0x16e4404875d0869 0x2f2c1b387750b5e 0x2b6c279853b0d4a 0x240c4648acb11fa) (w 0x117c079859f1dda 0x28c447d8ad116ae 0x270c14f8a2d0ada 0x313a32bc27b00a6))) (q (q (w 0x1f9c32b83a91372 0x15b451880531386 0x15bc4f5857b127a 0x33322b6c29f145a) (w 0x167c279856d1f02 0x3cc22f829f145a 0x24f214fc0531386 0x1d9417d82f1189e)) (q (w 0x1c1a279c0531386 0x290c307812109d6 0x4dc0a78b470056 0x270c13d80f317de) (w 0x54286878300a6 0x242414f89d717ea 0x4e40cc87a68adb 0x290c4c881271b8e)))))))) (q (q (q (q (q (q (w 0x9ec77686a5132a 0x1a9c0798ef11386 0x14c79c89791452 0x6941428dee8c1f) (w 0x15b403780670056 0x365c79c860f061a 0x5423f842d0862 0x17ec514852500a6)) (q (w 0xa7c4eb89090a1a 0x195e2268aae8adb 0x17ec292875d0c1d 0x15b449e856713fa) (w 0xd3c2fa89aa8c1f 0x1cec1f28c3504ae 0x1a8411b827f04e2 0x19243c189090e12))) (q (q (w 0x249c3f586531cbe 0x2a5c4258995166e 0x3bc43b18a430272 0x1a9c02989c301e6) (w 0x95e13d86a51452 0x95c01d85e10c25 0x24f42b389fd02aa 0xa7c4eb89090a1a)) (q (w 0x2c0c1f4425780a6 0x1d242f1873b04c2 0x2cdc49387eb04ae 0x33243ae89951486) (w 0x24f42b389fd0c1e 0x2424350850d0ada 0x14c4e1829f13ae 0x3cc72f86490f06)))) (q (q (q (w 0x95e3b1827b1452 0x37bc696831912f1 0x8dc13f824f04e2 0x270c48487090d42) (w 0x93e14f89d700a6 0x34b41f48e8112f1 0x212c1278bf904c2 0x4e44938a970fd6)) (q (w 0x1a844ca8a43166e 0x9ec07986a51212 0x14c4e1829f13ae 0x3ba43ae86a70f06) (w 0x1dbc12b87cd1202 0x19243c1876100a6 0x3bc451486531cbe 0x13cc3b180f304f6))) (q (q (w 0x77c6b680be8273 0x14345fa847f0842 0x25e4127c01505a6 0xb5c17282f1132a) (w 0x275c02989c31212 0x5242014257853e 0x23c05f80c103be 0x23e2268451002a)) (q (w 0x27ac2ac855113f9 0x1d744f042718272 0x23c13880bf1ba6 0x10dc014802701e6) (w 0x15644fe8bf5089a 0x15cc49e801508fe 0x27ac2b58a190a1a 0x4e414f89d71212))))) (q (q (q (q (w 0x100e293898284e3 0xc644ca8979024e 0x3cc7768271061a 0x14c4e18573127a) (w 0xf1a09cc13913d6 0x19c409c42719766 0x3cc484876f04e2 0x398a09cc29f13ae)) (q (w 0x184c506859d0ada 0x36dc3ba89eb0b5e 0x286428685c106ce 0x23f456d8bb512b6) (w 0x4e447d8ad116ae 0x1a9413d8a290d4e 0x275c48480531386 0x90457c44f3853e))) (q (q (w 0x2f2c313883f099e 0x2db41d484f314e6 0x3bc43538d55176a 0x3cc77686a51452) (w 0x240c46488fd119e 0x4e447d8ad116ae 0x90613d80531386 0x2f2a279c3a917b9)) (q (w 0x1a946f084f310e6 0x2b445ab88fd15b6 0x14c4e1813911f6 0x95c49e44f384f6) (w 0x14c4e1824105f6 0x11d2120c4f31432 0x170421d859b1ff2 0x1cec3638b770c6a)))) (q (q (q (w 0x3d450683eb04c2 0x1a841b387750b5e 0x14c4e1827b1dda 0x240c46488fd15b6) (w 0x143409c89070fd6 0x275c48484f31432 0x397c3b78bb3053e 0x354a07ac0f30482)) (q (w 0x44c3c483e90d8e 0x3d436f86d90752 0x9044ae8bb31cbe 0x3cc77686a10ede) (w 0x232402989c304f6 0x1fac47d8ad11206 0x28642868139120e 0xa7c4eb890909e6))) (q (q (w 0x2e1c6ad86d881eb 0x19c436f8a0d12ba 0x2b4407a86490a2a 0x240c47d8adb1192) (w 0x3bb4484813911fa 0xa7c4eb827b01e6 0x3d602989c30ec2 0x2e2c09ccae31afd)) (q (w 0x28c4120c50d0f5e 0xa7c4eb867101ea 0x3d451888f51212 0x3d41318a3084af) (w 0xfac130873c84c7 0x186c57181370dea 0x365c4bc83630c22 0x98c50c850d0f5e)))))) (q (q (q (q (q (w 0xa7c4eb89090d42 0x1fac5d980f51462 0x270c12b8271120e 0x14e3b780f300a6) (w 0x27ac12bc5590c15 0x24f407a8a3100a6 0x28c42b3860a80a7 0x10a2029c05301ea)) (q (w 0x389448540f58826 0x14343a0876d04c7 0x158450c42718cda 0x9c41f4c9fd04f7) (w 0x28407986a10e9e 0x28b4484829f13ae 0x1f041f440f380a6 0x14c516890901e6))) (q (q (w 0x16cc0298a2d0e9e 0x279a029c053145a 0x25a202fc93900be 0x3ce179892b05ce) (w 0x28aa138c5ab1079 0x2ab214fca2916c2 0x9b44a68929053a 0x217c3f587ef07ca)) (q (w 0xbce1a989131232 0xd3c1ac83451355 0x104e368898a87d3 0x3cb2214c5af0fed) (w 0x2542279c9210fce 0x173c5bb45278b4e 0x418245518da6 0x345420d430580c6)))) (q (q (q (w 0x1c4a20dcb870ffe 0x369a2b6c3691136 0x2ac22d9c0390346 0x139401d460f81be) (w 0x183c510859d0b42 0x183e3a580e089cb 0x1df436584c11651 0x153a313c7b70a5e)) (q (w 0x1edc5c0852f159e 0x13664b684d88a9f 0x5c3a6874f1215 0x194e28687c10cda) (w 0x2a5401c84eb1d3d 0xe401a85f88d0b 0x25f405b85328bf3 0x194c3b6850d0d0a))) (q (q (w 0x1f04336874f0e9a 0x14d405b8c2c8d0b 0x1f043b6850d0d0a 0x245a05bc6530cda) (w 0x186a29ac5710e52 0x1db43298c2d0172 0x1a163e0850d0cda 0x22dc05c8dc512f9)) (q (w 0x194c33687c10eda 0x278a05bc685016e 0x1a1405b80290982 0x2de33687c10a1a) (w 0x36a205cc3cb0689 0x215c45f89c305e6 0x2a7400542f39356 0x3cbc455803500a2))))) (q (q (q (q (w 0xd142fa812b0696 0x8cc15c84ef05e6 0x27f40128231044e 0xbce35086bd0d8a) (w 0x9da149c2930135 0x30ac38243cb8b9a 0x14ac239801a89df 0x8ac01581070c36)) (q (w 0x54c207840b1d8a 0xea115c7ad0646 0x54c03b8d7708ba 0x37647da834b151e) (w 0x30240e8836f0dc6 0x52c5424077862e 0x1bc54383ee83a3 0x26a1f7c5330a5e))) (q (q (w 0x2f7c4f245f59b2e 0x1a1658e8e3a8ca7 0x2ee40f880cb0fad 0xd6c2d585910d9a) (w 0x2b6c4478a0d144e 0x3054490891f169e 0x28ac517829d0c92 0x26ac13489951462)) (q (w 0x2c1c168807713d6 0x1d343d287510136 0x28c45a5874f0f8a 0x1d145a7859880ef) (w 0x65c3c48a1d1242 0x1d444ca83a505c2 0x270c366895d0c9e 0x28ac5138a3100ee)))) (q (q (w 0x41c01542e18e9a 0x2542cd4599845e 0x126464240959602 0x231a327c3b92032) (w 0x109c7bd46a586a6 0x12cc08c852c8d97 0x231a08cca97095a 0x57c68b44b38b5e)) (q (w 0xbb615382ab05da 0x2b4406785870f19 0x58443b802d0daa 0x6ec76a8ee718ce) (w 0x3bc1d082a30662 0x161e0af817b1662 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14757800630218742456355),(3,222655534088210),(4,981886984288174235),(5,981891931754954907),(7,873801142919995547),(8,732891938021731965830582026265),(9,905329640121639065),(16,1008898684031033397),(17,224855228514332),(23,13503521126143666995231),(25,222656339492894),(30,13020446739),(38,139104396075233),(39,129758010237125),(40,106663500800149),(41,15704498285),(42,129758144454851),(44,11363487116369768685587),(46,93091900048575593386844185),(47,8043735262827290992661),(48,1121522765751042260),(50,139104932552885),(51,959373384130699413),(52,2089179),(53,1121528264315855017),(58,614090803668788126025115467897),(59,628948804444636219330339971240),(60,15034122327),(63,93696436745360302324047897),(69,4706088541220902511881684694409369),(70,5050894465009030978569448900337857),(71,38552175952301679317696321556856512665),(74,1008926727417217226),(75,918837140468826260),(76,963859941059395735),(77,136904634491092),(79,596757225156414555084433989785),(81,115757045584086491657052185),(84,1080933733517140009),(85,14094456518576549871798),(87,139104932937947),(88,8265042165014186631225),(91,9187564039926101573800),(92,927844889882189994),(97,1121528813467279513),(99,27505866598602031528951835),(100,1315105519970877477),(104,10625756950164750401559),(107,139104932815041),(109,873801142920011931),(110,83568588398613),(112,139654084771951),(113,450664580426341551564208381972),(114,1157557611157397679),(115,38387859366772102945759273),(121,819754098428944425),(122,1459208065743650885),(126,93096586134130792160239636),(127,38388006751550968015790118),(132,554655173086694864564186710164),(134,574473698252265855907775398024),(135,348491517900040970919604098244655325765800),(137,210015244001311),(138,1270064574820999191),(140,4382567438804995756411093536257750656268730396),(141,113945723106197227126054953),(142,13909408017268712341533),(144,72846340826355751168843929),(145,616566985203964959748370374809),(147,38388006900180751506399285),(148,594269556538388465365521072288),(149,76773873942032803559751850),(154,12215287859),(156,9445881516150522192046),(158,96717644530288698296041501),(159,106389051217826614904102937),(162,1153058409375244457),(166,60755643707602818621972628),(172,864795044787560597),(173,1062978718233215141),(174,435612607472192712366031549903601534386215),(176,1342130966160039973),(178,13355951675504417628234),(180,36573843236356631646584852),(181,1080956278068961333),(182,140201961259129),(187,139104395993276),(194,1121524965176991913),(196,38387453542908282603651134),(197,130304208838818),(198,139103993028781),(201,886403455987681030135773323305),(202,1135024768069632121),(207,15503138841),(208,1499262),(214,1053962723623772332),(215,58035302350022579898269788),(216,115461271264300344905031774),(217,105564391481393),(222,846779545894019226),(224,9150157052351189786665),(226,228706539601976),(227,12765570287955625025562),(228,886440030384639507981885308966),(230,117111747322004),(231,314474551308705530535108558868),(232,77379554409009875885883551),(233,1085498367852109997),(234,299612923976714479634269749268),(235,1013428127551529110),(236,93095110394604895396364348),(237,1153061708313116735),(239,873797844385079445),(247,37782326334113491792052244),(248,1878057675569782834),(252,31132533399492327435911186),(260,140204713009345),(261,1144028117692047542),(262,9445602263833815408800),(264,1085491219013312672),(267,792374714829109685930913316909),(268,1144031961552986197),(269,126941897095516477280682037),(272,1080961229026320552),(277,42540407648899576916640359074885861529),(286,1720444884227596335),(288,9408924972660517576873),(290,1153058407294967977),(292,980542206960569807405618446366),(293,210015244501039),(295,4888635186667774761822311968743577),(297,93696436884974090198638617),(298,11437945196087818256446),(299,17113751637),(300,1035932929870856359),(303,8781505959233354866731),(305,42540001953665783165231753819460083864),(306,70125630596977421876273305),(308,119861129764959),(312,14020088496006164389947),(313,33852800929542432855785502),(315,4686036005155095937084),(316,58337681401428164442693792),(317,15033098265),(327,338961118958580175856539915184458863755400),(328,13355938164705535516714),(329,1153060609539752155),(335,13208949749336381251657),(343,105561639608375),(347,39881505303181512922935399828704444436),(353,75264524561030878875525273),(354,8377521562812139998024433421180951),(359,767553957849565963395292086294),(360,119861130461267),(361,70124486763725866201800840),(368,76775977105058132242374824),(374,51176819461799479583722522973120462868),(377,23204148713233553973959492116447255139812228923448),(386,3501622658611193589859203467763243903359320085),(387,9445602261084432310432),(389,574474001110883039772300050585),(391,11437373174605591011353),(392,7084405511049885106344),(403,338961285152716278373193213731963214831769),(404,13356496611058725240874),(415,4868352778576129051264676372455560),(416,71636714043979869497786549),(417,126457260343401),(420,14094177263506634268759),(426,4612100382032457539620),(427,11363613216609780801565),(429,14316384837784073576507),(430,15952379017738504635861429220750491688),(431,11363487112521276825641),(438,32946032777861764011687964),(440,111228259710937055594610768),(451,139101912703165),(452,16980582641),(456,574473699359187614264108327065),(457,14228742341),(458,76171108344352201986490524),(459,123157450268793),(460,314474551308705530535108558884),(465,14020088496006164389941),(467,1720444884026400815),(479,767561212363858469187100270645),(483,1693479915003781176),(484,1058448729051619482),(485,38388006954229446338076732),(486,959372836119945369),(487,14295834819),(488,4686017964915714072617),(489,9408852888124015198361),(490,1346600480524247074),(491,123159531028601),(492,9445872488058130366619),(493,117661972889721),(495,959378883769442473),(500,855777396077862965),(503,9335110964320541302937),(504,115461271246303540729077822),(506,7121258451955640090760),(508,886441843551989960257565425762),(509,9371900854832250650687),(511,1139543212782428341),(513,38388006841634506106396725),(514,767590531287203668072459927574),(521,1765473183786131486),(522,111225787599531549473243213),(524,1761406),(525,117582129842010983993188398),(526,1711436583984865309),(527,3858163686783393652603380487028206988073066514),(529,119860593516741),(532,14610384307464784412716),(538,115461049885357061880930398),(540,130306356609221),(542,14094177265709348806766),(543,470968908456795714128652305448048821485620),(545,959370087005331609),(548,140754468872348),(551,8560329698827103183043),(556,126457461932231),(558,1153045214363508937),(561,136353804779672),(562,123157450006625),(564,1058448727910678691),(565,8707786551778684231817),(568,918840439607877802),(571,76169411041232688092758165),(572,1557204060232087499485185015734133180981764370136656420884),(577,1153054010859249871),(578,1693419985244192809),(580,1765463286167887918),(582,27203708975719462916685852),(584,1040442578087477443),(586,8781690621113876734121),(589,58337681405931763935830176),(590,932356736383549611),(595,9298140914429498990656),(601,37783396443447392473645085),(605,1080994218401947820),(609,1008923978503880800),(611,1720444883556851791),(612,100063678767145),(613,210015244394575),(617,115465624213968196416954406),(620,7261682063566814223793992726593622),(622,1044948926493917320),(623,9445818463006825767088),(626,120409141239962),(631,76775645059171101783130275),(633,14131070751655731339368),(634,114856217869528184902123612),(636,111225344864159132801376304),(638,1765463285496799278),(644,113262651236539),(647,14228717720),(649,8043645207329901330495),(650,136355080093915),(652,100066833408057),(653,14094370921041806483550),(655,218259165700130),(657,15532428756830967447572),(659,14020088499305101828141),(661,8301904129062719357064),(666,5152301549780897912654175444779102),(668,116556621914203),(672,115464222261397151128420383),(673,8301940162808614428822),(674,124826276740063985788190775),(675,131955422748872),(676,968380583385440407),(678,475423987851963028988982951956),(679,76473745650166571187478708),(680,38387859393794252613476408),(685,14361993241),(692,10201342039),(694,114859316620743559686299693),(696,1144019870952112191),(702,1342132618984276011),(703,100065961246871),(704,136352864542825),(707,2329616238865518077602482675761872171546364887317721866258),(713,77380144848953015792959657),(715,12765570287405265166362),(716,112162870960277),(719,126457259958377),(724,8855500134100697309386),(728,1144037462735388731),(729,6899870506421901877406),(730,13577600837514064363600),(737,1144037465285902431),(745,1720444884227907663),(750,309508586679025420711510655004),(757,105561236906039),(759,105565331071033),(760,38387010757986372681130037),(761,14094388938190638989439),(762,1121522765750771865),(763,117661972283475),(764,1144036915530088623),(768,37782510959185164251922488),(773,2089046),(774,72846451614928575923609761),(775,136905305702511),(787,1139547610023633077),(790,115457101710117002365558855),(792,93695551495308344738373654),(796,136355549610089),(798,16711745621),(799,13208364209916567281731),(800,1720480622986649694),(801,64382458059931005006037128),(802,70126220802706440843501704),(803,109959283810407),(806,70124486732196270763696264),(807,8707921669112817213615),(808,136350717059177),(809,8043744303014377939028),(810,9187523507528918065301),(811,8560257641233065255107),(813,9445746390017544257688),(819,9187491964738602213512),(830,77380144655277889911382176),(832,986394433884217503),(834,1724947384008138837),(835,767590531287221683572158758999),(839,136355549347945),(840,129758010237141),(843,815247751231381667),(850,37783396443447942565027896),(857,9445818464107142906029),(859,5132066196406845131815596500361319),(860,16980517057),(861,13422485589),(862,138554573168874),(863,1071985916682657962),(868,105564391546937),(869,61058059683986560047562900),(878,8892393616748611903657),(879,115465624213968196417110095),(884,9298240007367009075354),(885,52177918696913520918137652931182428178),(887,77379554490082916790968494),(888,864791195288543289),(893,2089050),(894,9408924974309583626430),(895,1032282),(896,93696436884977388666372121),(897,105561236906037),(903,13624737989),(904,8670956120073295003800),(905,11363640238757300838436),(908,14295851208),(911,1711436585461522509),(913,76775645036653102706901160),(914,1783494179231195164),(915,9371927866528571777064),(916,15533194443543337681064),(917,1085497817425494176),(918,9445800424966601416864),(919,9150269673678358126647),(920,140754468823227),(921,105565196853305),(922,8301994212603360493704),(947,14228070487),(948,1121523865665151160),(949,1144034166347645011),(955,139103321989301),(959,1139540463197888700),(967,633897842784581568847011946656),(969,15503982713),(970,11438017259179548672059),(972,4868347815329626705044703030247484),(973,1711473424000327788),(974,1153045214564442265),(977,9445881514501254660270),(978,1121523865665151157),(982,1121523865665151129),(986,16711745633),(990,92367097372725),(1001,1135030266031145053),(1002,3800475159739217780754),(1003,213859441066002),(1004,216058464321554),(1005,22971951976621062603735068),(1006,218257487577106),(1007,220456510832658),(1008,220457182003228),(1009,224855362748446),(1010,4868357730335843326791920290250802),(1011,3449209),(1012,3481897),(1013,3547457),(1014,111225640025578958186094633),(1016,113262651236535),(1017,1720444884228071518),(1018,940872817863847750216039440414),(1019,217708402933788),(1020,220457316237342),(1021,222656205258780),(1022,233103042428978),(1023,213860246470686),(1024,5192920838652308857113610638590107),(1025,217708537167902),(1026,227055728476210),(1027,231453774987314),(1028,29017724957496355705962526),(1029,235302065684530),(1031,3219733),(1032,3252501),(1035,421968579764885573702909716409178833223698),(1037,3186971),(1038,3219739),(1039,123159329726664),(1044,3514715),(1045,1058467972921122988),(1046,3219749),(1047,140754468643009),(1051,3252519),(1052,23576045938032805247467550),(1053,9372062987717371166783),(1054,1711436584052072507),(1055,3186987),(1056,36574175502958530512158776),(1057,1787985683558973458),(1058,29017651170518961221894172),(1062,1720493263679266863),(1063,3350833),(1065,3416373),(1066,3449141),(1068,3547445),(1069,11437274093764252966934),(1071,3449143),(1072,7932991767787970224285),(1073,3547447),(1074,104466155413658),(1075,3416379),(1076,126945918981154590035501109),(1077,4746653364357473065933447602438238),(1078,37782326334113491792052260),(1080,23576414949485369715179550),(1082,594269254085536595229594140808),(1087,3383643),(1088,869297544567824553),(1089,3252549),(1090,3187015),(1091,3252551),(1093,139654083764327),(1094,3219787),(1095,3416411),(1099,229254751731762),(1100,3416405),(1103,3449175),(1105,1067456478330593434),(1106,1711436585461260333),(1107,61662338058802992224895112),(1108,3219821),(1111,120410819084474),(1115,1153054010859135136),(1116,72844901930781155104465056),(1117,38387453493361539474391072),(1118,3514721),(1120,1144046262788341919),(1121,3383655),(1123,4612231011163078885432),(1124,3481959),(1125,9408924951216685138086),(1127,3416427),(1129,3481963),(1131,1693419987928547369),(1134,3187055),(1135,9298240007917838893258),(1136,33854018603831621241389086),(1137,38387564223372725263777840),(1139,314470926117869365361472430159),(1140,3481969),(1141,58035080741394615225794615),(1142,860288694569083016),(1143,1121520015763841193),(1144,4685954937063872184382),(1145,76171182144862936817508547),(1146,17114595449),(1147,8818588616709818097800),(1151,4612231013362907709496),(1152,15033630841),(1159,58337681405931763935813792),(1160,8301994186211859808392),(1165,14020088499304699224117),(1166,136354475868312),(1176,4746653350453054897094785000423448),(1189,93090424430650735255265330),(1193,7707630123939681408462028938928172),(1196,14093884488297558581339),(1201,76171182144862937220243660),(1202,126045163873535462872596498),(1203,314474553079782138634903617581),(1205,1080962877890748475),(1207,1135030265762218108),(1208,139653682085999),(1213,1080966177231274111),(1214,9187564039926101622920),(1215,767580859659038056000489144342),(1217,4686035980413466746900),(1228,140754468872405),(1233,113811936993429),(1236,8892402623947866644649),(1241,8892344063958369771673),(1242,115461271246285946663985246),(1245,940939006552386073973335105562),(1254,63478344428853673424253514697448718366),(1261,1711436585058607149),(1263,1013428127618572447),(1268,1153060608666935469),(1271,38388006895682099278700597),(1274,130306423488667),(1283,933483565708962253147846688854),(1288,1896115510761504850),(1295,7748821341412801931678169761751070),(1296,103366643802266),(1297,136904902926460),(1298,5132066190059984538305297040875673),(1305,1080992568865448047),(1312,1062978717293699247),(1313,105565331120191),(1315,115461787683056913834795062),(1316,15906545869),(1317,77380144655278988214927513),(1320,112161730027669),(1321,136354475983060),(1322,123159665344633),(1324,15034138745),(1325,136355549855849),(1326,37782916801080430097506354),(1327,767592344675951105515920867415),(1328,76775645045663053291045066),(1329,9150566961835326505053),(1330,1085497268340482223),(1331,14094393464882962882654),(1332,115757045584085941901238297),(1333,1693419987928932408),(1334,7416415369282519769238),(1335,1139515171880214698),(1336,3121461),(1337,213310356422684),(1338,215509513912350),(1339,9371927890719908274269),(1340,31132717844420014532444178),(1341,986402131136774339),(1342,1711436585125814325),(1343,1720444884026351671),(1344,5192893616666457123424463413010607),(1345,918840439003775129),(1347,139104127639708),(1348,3383607),(1349,9371765728147974070329),(1350,11437553315291949621270),(1351,869298094726267039),(1352,139104932602037),(1353,103366643761215),(1354,1035945575865442501),(1355,216059135492124),(1356,2878034374362090684444),(1357,118204412534823),(1358,71637525768281353465749659),(1359,15034138824),(1360,1040424983753687203),(1361,139101912670395),(1362,117111680049324),(1363,1080980469003001968),(1364,76171182144862936817533125),(1365,93695551328666912121307177),(1369,6287802019077125185725624383627314),(1370,1720444883556589615),(1371,1058449279075770522),(1372,959367338091905177),(1373,123153825914971),(1374,14093884491596093415511),(1375,1076469725167837367),(1376,132507192058014),(1377,1071985917487964323),(1378,112163139592373),(1379,11363757331797856657444),(1380,1720444882482896927),(1382,1711436584387829820),(1384,3383679),(1385,1013431975909269657),(1386,4686017992406457630776),(1388,1148524020402397338),(1389,3416445),(1390,129758144356522),(1391,37782916783066031587999818),(1392,14295867587),(1393,140202833862830),(1394,36574175502955781330231337),(1395,633897842784581568847280406688),(1396,1121499673456255129),(1397,8892344059559786389657),(1398,136904835670056),(1399,131406270914757),(1400,210015244378174),(1401,10201538647),(1402,72542633564371649588830312),(1403,14295867593),(1405,139104396091548),(1406,160950945671164982053787009060),(1407,113262516822174),(1408,14698496159),(1412,1153045213625196697),(1413,11363446581224343371796),(1414,11585118262331840045082),(1415,869297544769216676),(1416,1117019165653401702),(1417,77380144655277889508679840),(1418,77380144655278989020307616),(1419,108202919607636519910301769),(1420,1720444882952658999),(1421,14093884482798926438455),(1422,3137917),(1423,4686036005156035461182),(1424,14093884491596093202487),(1425,981874339568910491),(1426,8458235278461229534261077261115474),(1427,138554573168797),(1428,139101912670389),(1429,77380661380287484470354080),(1430,72846082535912671599263897),(1431,1153045214564720793),(1432,1711436584052072501),(1433,11363739320698083385380),(1434,11806208973589176557600),(1435,14093884488297558319159),(1436,8486484176281428344927),(1438,983018086744087255410736029737),(1439,115461271246285946395549790),(1440,13208440772759567261734),(1441,1720444884026662999),(1444,123709756498079),(1446,1121528813937500344),(1447,3449191),(1448,1153058409375244441),(1449,1148541613997826201),(1450,1720444884227727407),(1451,1720444883556638767),(1452,108202919607636519910039593),(1453,14362542165),(1454,1139541013624758421),(1455,11363487116369903132708),(1458,77380661380305077797249193),(1459,77379554359468630448930969),(1460,16711352405),(1461,11363487115820214427668),(1462,1720444884026400827),(1463,14316384837784073674811),(1464,210564597743672),(1465,4685954937063872380966),(1466,38387564200831634094071849),(1467,4686017990757257560120),(1468,11585118260682169860122),(1469,64684320570944889677881480),(1470,11363464597822077575204),(1471,83419239239165634297397269),(1472,1139547610023633089),(1473,128656686538949),(1474,9187564039925564620953),(1475,1720444882751332383),(1476,7084401006900703273116),(1477,77380661380308926557708457),(1478,11437274092115052650534),(1479,126941897095547263807578165),(1480,12080046131),(1481,4464580473187998277668),(1482,115463853326546462927396895),(1484,131957302050973),(1485,14363033752),(1486,14094177263506634424379),(1487,11585127268431583174682),(1488,167680758104094),(1490,77380144857964064949215408),(1491,72846562326919315621159088),(1492,72846082585455016682127541),(1493,1058459725174702275),(1494,123156108107928),(1495,71637414930178279128506504),(1496,15385080012813586153546),(1498,1720444883825385566),(1499,1013431975708008608),(1500,13208364209916567019555),(1501,1067459227311104173),(1502,1711436585126076507),(1503,123153691680859),(1504,14094393464882962882622),(1506,116560313409685),(1508,945862965659049147835735859294),(1510,140754468479163),(1511,9445818464106941358256),(1512,1892406),(1513,1711436585461702716),(1514,122608030015637),(1515,1117024664621342920),(1516,7158192487895150117023),(1517,1053954476615459010),(1521,1711436584387518493),(1522,132507057873052),(1523,132507192090782),(1524,72846488539946319787458718),(1525,1013423178809458849),(1526,105556941922357),(1528,11437373172956055117849),(1529,8301940156211544694937),(1533,1720477324451766382),(1534,918833841128644764),(1537,13422485529),(1538,16710803481),(1539,918840439406518426),(1540,1121502422638174372),(1542,1153058407294771353),(1543,1085480772847411358),(1544,1157557611157856458),(1545,76775645059171102991573206),(1546,1720444882952609847),(1547,14094177265709348806750),(1548,11544002637),(1549,13422764129),(1550,9445602264932790018197),(1551,11585118262331840045098),(1552,122609439637699),(1553,959372836052836505),(1554,1085498367852232860),(1555,8892402629444485013660),(1556,11364045560524539576340),(1559,819747501359702073),(1560,959372835851509917),(1561,1071985916682657955),(1562,96718677547955176495046704),(1563,15034024057),(1564,111225861386504544165683241),(1565,14698537159),(1567,105565599555647),(1568,864790095776915513),(1569,13422764119),(1570,15503786105),(1571,1892438),(1572,127008626434143),(1573,2039862),(1574,114859537981652103437107245),(1577,140754468823233),(1579,1022569604983119101293452664854),(1581,4686036004055584063548),(1583,2039910),(1585,130857723322411),(1586,1067465274222354596),(1590,1720444882952659003),(1591,13909417057456738754619),(1592,123159665344712),(1594,1711436583985127484),(1595,1720514708115996782),(1597,123710025162926),(1598,14228717689),(1599,616562149537548458132774264968),(1600,1121499673456353443),(1602,8670956115125022998715),(1603,1878059874593038386),(1605,213860716535842),(1606,109962438058089),(1607,1761382),(1608,14093884491596093153335),(1609,14228070497),(1610,14130485216627722174490),(1611,14093884491596361588791),(1613,128657827389637),(1614,1744917),(1615,11364153649114821074994),(1617,164382223220766),(1618,963886881375723584),(1621,9335034398176925941915),(1622,93696436785893249061896230),(1623,1071986469458256035),(1624,136897720999995),(1625,2039894),(1628,8855491103255029473344),(1629,8855473088856519991360),(1630,105557210390581),(1631,139104395993269),(1632,72846082535912671397879968),(1633,115463853326510728799469615),(1634,14056842373115293614154),(1635,29017208394613598349262876),(1636,14295670941),(1639,8892389092256921264297),(1640,13208377722364716572713),(1641,1878059875398467634),(1642,756674562896650293),(1647,8855473082259450224692),(1648,98966449619093),(1650,846777897163497635),(1651,77378779596215884843425952),(1652,1720506457818644542),(1653,1720444884227989583),(1654,23576414872910430543773720),(1656,90069069184355891866329122),(1657,51176819464275359883681238952865660946),(1658,1720444884228071486),(1659,1121528811856863385),(1660,1499222),(1661,869299194237984938),(1662,4132561623149539852316),(1664,7464813133368156222544847806677065),(1668,4464580494080531169330),(1669,14362935417),(1670,7748737179928536761279703933476946),(1671,963872586918969395),(1672,69519950008388314459299999),(1673,115463853326510728799469599),(1674,1751970081485447198),(1675,2804103279580172009500),(1678,14020088499305101877301),(1680,139103993036956),(1681,1121528811856863416),(1682,63478344971090149719504019236122746962),(1683,131407411994782),(1685,945824576950983527901086203934),(1692,1139513522209980564),(1696,77380144799411770624581785),(1697,68009198652322638539915417),(1698,1053962722549907605),(1700,218259971137554),(1701,1720444882751512638),(1703,1053959974776938602),(1706,1720444883825385534),(1708,1720444883556819023),(1710,14093884491596361850967),(1711,1062978720179380399),(1712,136905372475561),(1713,139103993340097),(1714,140204713017569),(1717,102266796671027),(1718,873798943896707223),(1720,1720444884026613847),(1721,130305551278274),(1724,1085491218744877216),(1725,13872771297529086025832),(1727,1153054010859307209),(1728,140754468823221),(1731,112162871140533),(1732,918837140670292132),(1734,1035945575462150246),(1736,77379554359467530467483801),(1737,70126184003807081819349128),(1738,70126220726137000102748296),(1739,14295670937),(1742,140204712927420),(1743,11806407135271785529389),(1745,131405465313438),(1746,14093884491596361637947),(1748,1711436585125814331),(1749,1720444883556614191),(1750,1720444884227645487),(1752,93696215424967663082061846),(1753,113945427755606422961070112),(1754,1711436583582212125),(1756,864791194214801465),(1759,140754468872427),(1761,11806407135271382786080),(1763,4686036005154961473596),(1764,878300893853974677),(1765,61662596385283664839377045),(1767,140204712665269),(1770,1071986469458370723),(1772,11476992165),(1774,11437553318590417379366),(1775,1711436585125765173),(1776,1720444883556900943),(1779,810737553594581141),(1780,11363757335096324431908),(1781,11437553315291949621286),(1783,72845197051658138817970329),(1785,1080994766009639021),(1789,1071985916682657967),(1792,1013430327111630998),(1794,1035945576267456614),(1795,68623971425746554798507030023783464990),(1796,4686035996358868475963),(1799,855786745148817573),(1800,1004412131129745566),(1801,38387453497865138430525490),(1805,864788446912536744),(1806,38388006945223346661892151),(1807,873787398823288983),(1808,11437553315291882373142),(1813,140201558548671),(1816,60755311630180695435149465),(1817,72846562344937564031951017),(1819,1144028117624897718),(1820,14698406047),(1821,1711436585126027349),(1822,864779649745617045),(1825,139104932946113),(1829,819742003801809045),(1830,1139541563380416668),(1831,2367765),(1834,14228578425),(1835,103915929772194),(1838,8670956115124821655739),(1839,126455112474729),(1841,105563922063512),(1842,1139543212715417788),(1843,8892344075503443386521),(1845,136353804877976),(1847,945824577541351404649922805790),(1848,7896071247043240837177),(1849,139104395993275),(1850,614082641869839596455638401188),(1852,112163139592379),(1853,68010268644545904331948184),(1857,72846082585455016682102953),(1861,1013431975842226336),(1862,118205620691001),(1865,72846488553457668425375913),(1866,465521072037501322492722258073),(1870,161083554103324),(1872,9445818463005819003055),(1874,869298094726373530),(1876,109961364316245),(1879,96718529974004236287385648),(1880,22971730593165382785392658),(1881,55617340003330373889319048),(1882,13422764117),(1884,8892402629445357707420),(1885,128657558904986),(1889,8892344075503913148569),(1892,9371810785588482990238),(1893,8892402629446632571036),(1896,986391134141128853),(1897,29017651170518961557438492),(1900,139104060276923),(1902,123159665344664),(1904,123159664648287),(1905,108207494967681382668558440),(1906,76776124715054914449703099),(1909,77380144857966262831407275),(1910,15705358435),(1911,8634112124236333826086),(1912,128658296529007),(1913,123710025195694),(1915,11584848046354197815322),(1918,100065759666233),(1921,869298094457921700),(1922,4464621031426389106729),(1925,9408924974858399916207),(1927,102265185853589),(1928,1144037463138140328),(1933,72846562344933714600403120),(1934,76775940211555689762717816),(1935,129758144225455),(1936,70730646814520908402647144),(1938,14228070425),(1940,8707921675710759395486),(1942,13872816334623797616744),(1943,860290344910356643),(1944,138554573144173),(1946,72543445194081598597414971),(1947,98964435640381),(1948,105565196886077),(1951,986394983572717723),(1955,15033376853),(1958,1711499815500619836),(1959,10201260105),(1961,16711745688),(1962,14362935448),(1963,7859231816388424515733),(1964,959373385405841557),(1965,117111008960674),(1966,100067638714425),(1969,9371765743541136859193),(1971,999919527021469858),(1984,1693419987324641335),(1987,1711473424000327772),(1990,52177918696913520918137652931048202258),(1992,76775644937549720843518036),(1995,767598994579597709721581092926),(1996,8191322751510791807128),(1998,1711466822836650049),(1999,1711473423597674588),(2006,8707723493685574607012),(2008,13872816333525359730792),(2012,105565600006207),(2014,819738703185780789),(2015,10201538645),(2016,14362288213),(2017,14363033721),(2022,8633941019887630368831),(2029,129207717552335),(2031,628946084324729675706699268298),(2033,136354475966616),(2034,1720480623255085150),(2037,864793395117137981),(2038,120410080755861),(2040,1085491218744877215),(2052,779216205366214819),(2055,115460902113240587350884446),(2059,14295474329),(2062,115461271246282647860666462),(2065,15034122361),(2067,111225787599531549674766384),(2068,96717496956335008839499805),(2069,123709756727498),(2070,963886880973070394),(2075,15385080012813586153514),(2077,1085491220154286273),(2081,842268249215500451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c016857d112d 0xbbc03182710a52 0x204440d858716fa 0x1fdc5398831108e) (w 0xd6417680410ff6 0x307c14b8c4d10a6 0x2c340778a7d096a 0x2b6c59888670742)) (q (w 0x17ec2c585be84e3 0x12d414b8021112e 0xe8458680ef14fa 0xbb656d8b3110ce) (w 0x1ab42c3c67f00a5 0x3134368c7fb11b2 0x3bc53e84b5052e 0x2cc443383a1161a))) (q (q (w 0x9c6138870915b6 0x27ac56d835918e9 0x9c44e146d9941a 0xc8c06e82a68dc7) (w 0x3761ac829705ae 0x1da4330866912d5 0x26c42980dd0546 0x3764f586e30db2)) (q (w 0x3744f5891b1431 0x66c0fa40dd95b6 0x307c42f8e210332 0x2e7c1d58921022a) (w 0xd64198899517f6 0x2dbc40d883f0ea2 0x28ac4458bd3114a 0x16e45668867144e)))) (q (q (q (w 0x2b6c1ac87830eea 0x33a0faca190e9a 0x32c46264661805a 0xa5c029867f19fa) (w 0x2f8c0fa870910ce 0xd643ba8ddf096a 0x24a20faca1915b6 0xa8c079894d05ba)) (q (w 0x35845c28c9f01e7 0xd6414b88530ea2 0x9c44e181f501ba 0x14bc3488aee84e3) (w 0x3d34350869d0d36 0xeac60f81ed1bbe 0xd6416b876d132a 0x1d44138886715b6))) (q (q (w 0x7d437187c501ba 0x214c1ac8297193e 0x32206eca3101ba 0x28320fac21d1d3a) (w 0x372138ca191a3a 0x31c19d40dd8e96 0x147c0af8b78818f 0x1a0c06342dd8b16)) (q (w 0x9c2063c867190e 0x2caa138c06915b6 0x1ebc37e87a30c1a 0x318c60f46698dce) (w 0x163a371c39b0db3 0xc7c2fb805f0a72 0x108c08782a70a5e 0x17042f2828105ae))))) (q (q (q (q (w 0x1d5437e87a30cd2 0x1a6424086e30ea6 0x214c1ac82970dce 0x1e0c06e888f10ce) (w 0x28a413887af00d2 0x26741ce86d880bf 0x2812087c0dd10ce 0x1fda2fbca150a3a)) (q (w 0x874334c84505ba 0x214c1788b3306ae 0x1dd46ef84b510ce 0x3742fb8adb06b2) (w 0x1d5413885fb00d2 0x14a433445f78a4a 0x2ccc1538357043a 0xa5c2fb8a6305e2))) (q (q (w 0x1a406e886710a6 0x377c25a82710bf6 0x17de56d83590eea 0x26fc28e87551379) (w 0x27122fbc0690bee 0x1b9c37689c719a6 0x189435380c68cd3 0x1794211852e818f)) (q (w 0x271c34c876f094e 0x1a44df8897018e 0x17dc3348775096a 0x9c456d8ddf0d42) (w 0xcda211c29706b2 0x1a6c0f6842303b6 0x225c33480c7138e 0x1a44338297137e)))) (q (q (q (w 0x12d435082710f5e 0x2b6c1ac87751bbe 0x15b436841db8bee 0xa5c178889706ae) (w 0x377c25a870910a6 0x17dc56d83590eea 0x1d5c08741ed83b6 0x2b6c6ef86a10dce)) (q (w 0x377c02981ed03b6 0x2cac571410f95b6 0x31c16e889683b7 0x12d44338359052e) (w 0x43c2c3805e818f 0x17e56d8ddf0d42 0x1dd42d780c70e49 0x31e56d83591bbe))) (q (q (w 0x2f4c5098853158e 0x1a402f835915b6 0x1e8c2708616821f 0xc1c1e98ae30076) (w 0x250c1e181531002 0xb7c17b89611336 0x2f4c08782d705ea 0xd643b782a30662)) (q (w 0x9c43d9805f15b6 0x1d5c5978fbc821f 0x1d5c7de41ed8f66 0xf1413e840f02a6) (w 0xbd44ae81ed15c6 0x39aa0f6c7b305ae 0x31d418280a10a66 0xa9c02b80dd10ce)))))) (q (q (q (q (q (w 0x1fec42387e11026 0x12d4429829706ae 0x22941ac87751bbe 0x15644fc427d95b6) (w 0x17ec034827d0b7e 0xd5c01188b304e2 0xd643ba8ddf096a 0x28ac4298adb114a)) (q (w 0x17c08781ed0eaa 0x374516410f84e2 0x225a087c10f03db 0x159c0f6427d83ea) (w 0x2de4121816085e3 0xc1e1ac82970672 0x3244e18db311ad 0xc1c2c58897014e))) (q (q (w 0xa9c4338bd3060a 0x211c41887e11026 0x17ec29288450ff6 0x377c25a8ac7043a) (w 0x7b43818357052e 0x43c3ba885304e2 0x1ab2053cadb06b2 0x149442280a7018e)) (q (w 0x87401188db0bf6 0xd5c6ef84b5158e 0x7b438183590eea 0x214c56d8271021e) (w 0x284c63a89f08047 0xe7c0b08c1e814f 0x1d6458840c7805a 0x3244f28cf30c3e)))) (q (q (q (w 0x2dfc44b80a105e2 0x31c0678c750b16 0x29c5e983070082 0x20c44238023094e) (w 0x1f843fd88211026 0x2b1c1538357043a 0x1dd425a81ed0e06 0x1a402f810f1bbe)) (q (w 0x2b6c1ac876f052e 0x8e06e886710a6 0x219c14b82dd04f9 0x1dd42d78ddf096a) (w 0xc1202fcadb06b2 0x17c5be82ab05ee 0x1fdc40988470152 0x298c4fb87e10ff6))) (q (q (w 0xa5c2c18c750b5e 0x22945e9886710a6 0x1c243ba8ddf096a 0x2b6c1ac80dd0046) (w 0x2c34330857c814f 0x15f437540c7983e 0x28ea087c3ad075e 0x43c7b1875b1a92)) (q (w 0x14a402d8897018e 0x20844098847060a 0x3e43f087fb0fee 0xa8c5be82ab05ee) (w 0x2f4c4338853052e 0x1dd46ef84b5114a 0x9c656d83590046 0x225c0678117018d))))) (q (q (q (q (w 0x219c14b852900b6 0x36d41ac87751bbe 0x57c7c640c795b6 0xbd40bd8001022f) (w 0x20c418380c7054e 0xd6c3fd881b107e 0x219c42982971b6a 0x1dd425a88a517a6)) (q (w 0x9c456d8ddf06b2 0xc1c025811684fb 0x20c4423889702f6 0x1f843fd81f51042) (w 0x22945e98867052e 0x377c1ac8775096a 0x57c1ea404b95b6 0x12c0778b79060e))) (q (q (w 0x9f44fb80a9022f 0x2f4c3ba886704e2 0x8c38488a506b2 0xce213ec0a715b6) (w 0x16c0638897021e 0x2a402582ab0a52 0x377c4338853052e 0x293405383590eea)) (q (w 0xd6c41f881b1b6a 0x9f4011870913e6 0x45a025cadb01ba 0x1dd44528bd310ce) (w 0x7b41388adb06b2 0xd5c2fd8844814f 0x29c0dd82f50b62 0x229442982a303da)))) (q (q (q (w 0x8c3ba8ddf096a 0x12c2928adb06b2 0x3240548a30814f 0x162c4188297112e) (w 0x16bc3fd8847060e 0x22943ba8ddf096a 0xd64011870917a6 0x2a6053886715b6)) (q (w 0xc14063c2f71459 0x1f843fd8813108e 0x16bc0548b7d0556 0x12d40258525014e) (w 0x377c3ba8bd3114a 0x214c56d8359052e 0x28ac025c0dd10ce 0x43c63a8062814f))) (q (q (w 0x1c4108813108e 0x104310861f0fbe 0x31343ad833b144e 0x28c467e8f5d042a) (w 0x37443382a3145a 0x12d45be804b0046 0xd64155877501f2 0x377c029867f10a6)) (q (w 0x31c14b889715b6 0x214c1ac8b7d01ba 0xebc2c580ce800f 0x8546268a310676) (w 0x2034409881b0fc2 0x12d40118867052e 0x2b6c1ac87751bbe 0x2a406380628153))))))) (q (q (q (q (q (q (w 0x3740038529008a 0x2b6c3ba80f916fa 0x214c14b83590556 0x2a63e38b66800f) (w 0x264c4c48aeb1f79 0x31e17a895d05be 0x225c0e08683183d 0x377c06e8867052e)) (q (w 0x162c422410f95b6 0x12d402f8428822f 0x377c10e83590eea 0x45a02fc00715b6) (w 0xd5c67e810f0a52 0xf4417a8b0d054e 0x12c4338853052e 0x8741ac8775096a))) (q (q (w 0x43e0038adb1bbe 0xa9c294805f1089 0x225c10e85fb10a6 0x1dd46ef84b503ea) (w 0xa5c0038adb06b2 0x17467e411786ae 0x12c429829705ee 0x1dd425a8007043a)) (q (w 0x24f456d8ddf06b2 0x377c029867f03da 0x322c422405d95b6 0x307c586815f0b16) (w 0x225c4ae8a4b0736 0x1f1c0a9810f03ea 0x17443382970bf6 0x12d410e8a73014e)))) (q (q (q (w 0x2b6c6ef83590eea 0x12d468b41c1800e 0x377c10e83590eea 0x33a10ac00715b6) (w 0x57c19b833b075e 0x17e02f82150002 0x20840e080210376 0x87443382970fc2)) (q (w 0xd643ba84b5000e 0x2862067cadb1bbe 0xe6c14480c70152 0xd5c087833912ba) (w 0x29c06785b901de 0x2b6c1ac82970eea 0x1741f0886710a6 0x1a0c356405d83da))) (q (q (w 0x6ec17640a7843a 0x29c44b8c8b042a 0x1f8453988d91162 0x2c340af80ef0ff6) (w 0xa5c4e583a1183e 0x1c10e804b10ce 0x377c1ac8775096a 0x12e56d80dd00ba)) (q (w 0xa5c3f0882100bd 0x12d4003821d10ce 0x2b6c6ef83590eea 0x3bc61f8338800f) (w 0xa5c19881bb000e 0xd6402e877510ce 0x43c08b400795b6 0xa8c66a8c410042))))) (q (q (q (q (w 0xd6402e877510a6 0x28c4003804b15b6 0x193401540078046 0xc9480b801500ce) (w 0x2bdc01540218ce6 0x12e06c84e48047 0xd2a02ec313161d 0x71202fc6e903fe)) (q (w 0x9ba053c00705ea 0x1edc3be40a9847a 0x33e11389f4818f 0xaa077c7bf1799) (w 0xc7c6f7400f801e 0x2dec0988b2e821f 0x5418f81530a86 0x43e144810e822f))) (q (q (w 0x2b8c4d486f30ddd 0x706338850d1716 0x7a40f581a71cad 0x2e409541c58802) (w 0xaa0f6c035006e 0x36c0698215892e 0x622069c20703fe 0x36e36b88f1082e)) (q (w 0x145c44788990231 0x15bc07a4119903a 0x3dc076852d0b2a 0x29d44418119003e) (w 0x145c44788991006 0x38ec63a821f0b56 0x17443b288fd15b6 0x23432d401f8b9e)))) (q (q (q (w 0x143445b845d0206 0x2363e0809b0a66 0x1cb204dc7b70525 0x3b467e40f5878a) (w 0x163c2c8821f095a 0x3de2d38bbd0eea 0x40e3b682630e7d 0x34e208cc5e30f39)) (q (w 0x2572131ca6f1bb2 0x54c6bc42718026 0xec562820c84fb 0x46458485e10a0e) (w 0x4660a983150c2a 0x836208822d15cd 0x132413842938ef6 0xa4e65f829284e3))) (q (q (w 0x1ecc0a981db1a81 0xc540a9829283b7 0x101a149c3850026 0xaae1dc8345049a) (w 0xb764aa865913e1 0x280a176c5590eca 0xbb6176895711ae 0x26aa178c2ab2059)) (q (w 0x2b4460a82f106de 0x4c51882ed11f6 0x17046cb899504e2 0x177c01d827d02a6) (w 0x101a178c3150bb6 0xc161cd87850b6a 0xcdc19e80ed0229 0xac0b3820f19e2)))))) (q (q (q (q (q (w 0x1b44108847100a 0x2f43fc80330a8a 0x2f603d8af11a56 0x37ac1d58a7f1a26) (w 0x160c816829d151a 0x2a2456888fd10ce 0xaac11b82ed11f6 0x4c5188315158a)) (q (w 0x2edc7338d970bf6 0xbc44ca827102a6 0x37ac05e8a7e822b 0x28c45468cc30756) (w 0x219c2c18315053a 0x23f48168a8915a2 0x42c34082ed11f6 0x3a2c01d40bd958a))) (q (q (w 0x365c5db8e67017a 0x4c13889950bf6 0x2f60a982f1022a 0x279a08ac55913ed) (w 0x4542ac83fb1a96 0x45647d8ad1140e 0x8de56283cd1f85 0x2c22149c7bf0525)) (q (w 0x27da155c2370a0e 0x7c0e342198432 0x280c1b68dad01da 0x7e463855913f2) (w 0x7c329843f13cd 0x86416888c70ee2 0x255c32c8a02803f 0x71c2ac82dc838f)))) (q (q (q (w 0x23f44478adb003e 0x7e17688fb15a2 0x7c1cd878b14ed 0xcc41b78195080e) (w 0xbb447d811515a2 0x365c18a82a307c2 0x2b4c2e085f9051a 0x12a428382ab0f8e)) (q (w 0x2f414982370052 0x2654138801302a6 0x1c40e68a82803f 0x295205ec01f14aa) (w 0x7c05e8381079a 0xf340e68ac4803f 0x12bc27d40bd80e2 0x3eb45718614822b))) (q (q (w 0x2b9c3c7820d0816 0x2b142838b52832b 0x54c3d981db032a 0x8820cac013062a) (w 0x65452941c7849a 0x7e00f80bd0ec2 0xe14573820d13d1 0xd141008f3e817b)) (q (w 0x114401d83b91442 0x33c20cac36f089a 0x225c5cf833d0426 0xcc0248047108e) (w 0x330c68984d7102e 0x29fc60a83ab151a 0x205a019c867053a 0x344c26b80018002))))) (q (q (q (q (w 0x29fc60a83ab0066 0x2a2451889ab053a 0x1d9447e88fb15a2 0x1a040ca40499cbe) (w 0x4c05084550092 0x7c29d899504e2 0x3a54015419580d2 0x8063d88b2a83b7)) (q (w 0x28408c87b30091 0x14ec4ca82710026 0x2a4a024c01f072e 0x299c3c5803b040a) (w 0x8362e085e30bc2 0xe6c0ed849b0689 0xc54533878b0a36 0xc1451541db86de))) (q (q (w 0x2b5451342219cbe 0x13c40ed82211456 0x23a4568820d15a6 0x28c43b2890311f6) (w 0x54c13880131cbe 0x1241b781190f66 0xe5c00f831504fa 0x29dc0e38b2483b7)) (q (w 0x101c50b8a4f0ed6 0xec56883b9041a 0x17042f088fd11f6 0x397c4ef86130eca) (w 0x9c400981db0a0e 0x4643d981531b2e 0xc5413e804906de 0x1261cb8293003e)))) (q (q (q (w 0x2b423d83932055 0x2b140ca8e01056a 0x1242ec8515176e 0xe5c0a98d970ec2) (w 0x7c3ac8315003e 0x1268078a3a803f 0x1862056c36f151d 0x2d4406087210262)) (q (w 0x4660a487c1063a 0x656490885f0f29 0x4b405d84770a69 0x28c42e081330262) (w 0x1d7c00d86670292 0x4b43e08614825b 0x1d2c36381490232 0x46600d874f0712))) (q (q (w 0x4b60618cf7016d 0x1d440958f2f0689 0x4645f341db8e96 0xaa08cc7510e9a) (w 0xdfc025418d831a 0x83657b8b288097 0x127c7ef42218d6e 0xee41dd803b12c6)) (q (w 0x1d2c3a7874d190a 0x14dc53d8050846f 0x304c27484c11586 0x168441585a9012a) (w 0x1d2c11b80290932 0x8de3a7874d00c2 0x1392138c7b51431 0x1584499428d99c2)))))))) (q (q (q (q (q (q (q (w 0x139408385328527 0x1840e98ecb01b2 0x2520e9c74f0e9a 0x17d42b440959706) (w 0xa8e3a6874f13fa 0x5d415482db12b9 0x1db41f483f7046a 0x3384028832303f6)) (q (w 0x1394027842d00ae 0xa5473c852f0a66 0x25e478888eb0ee6 0x6b40148c4b0546) (w 0x215435e8f3100d6 0x299c48f8adb1242 0x9c450c89fd0b8e 0x1d343a780af00c2))) (q (q (w 0x13e511874b1462 0x14ca035c3171a45 0x1dcc1a78feb051a 0x2b447708434815f) (w 0x28c43a880af121a 0x18451180530e96 0x1cfa057c74f0e9a 0x339c01d850311ee)) (q (w 0x26ac73c868102ae 0x1f0c6b080170b62 0xa43a580af050e 0x1d3403081ad004a) (w 0x9c4027866d0e9e 0x1cec1189042815f 0x140c22584eb1e7e 0x7ec707904282af)))) (q (q (q (w 0x55c23a842d1e7e 0x82c0db831110ca 0x1d2c3a880390a06 0x19b43a7874d00c2) (w 0x55c04a852e82af 0xc9c67b85b11356 0x6b43a58751015e 0x184138804f0cda)) (q (w 0x76a04ac74f0e9a 0x1446c381fb0302 0x14cc75d842d1a8a 0x1840d680290a5e) (w 0x9c404a874f0e9a 0x9c4027809500d6 0x1b1c6ec86be809f 0x40745a1839b1812))) (q (q (w 0x1d3c3a8874d07e2 0x1ae3a58a310b8e 0xc5c69180d7046d 0x94c173895c812b) (w 0x28c4035892110be 0x2544d58c4b0e96 0x28642fa893d009e 0x9c418b8d2313fa)) (q (w 0x2bdc1ef874d0e9e 0x1d3c3a6806104e2 0x37400a8f9680d7 0x248448f833f10be) (w 0x26ac80e849f0756 0x14bc29982371fda 0x25e43398c4b0ea2 0x27f450c85c700d6))))) (q (q (q (q (w 0x184138804f1ac2 0x28c406b874d0e9e 0x33dc67040958e96 0x39e4299823709ca) (w 0x1ac04a85b11356 0x2bdc027874b01ae 0x1d3c3a6806104e2 0x37c71c847680d7)) (q (w 0x16c44d581d317ce 0x1ac027874b0712 0x1d3c3a680610a66 0x28bc4c189c2812b) (w 0x12c0c640af92f2 0x1d443a681948097 0x12c2b883f11356 0x14cc02b8095015e))) (q (q (w 0x312c3a58a310ea2 0x1841388af7009e 0x256035874f0e9a 0x28c4057cc9d1305) (w 0x25bc4e18c4b0e96 0x2544bc8673064e 0x1d3c030827100d6 0x15a206bc74d0ea2)) (q (w 0x28643e789fd181a 0x1d3c138874b01ae 0xada06bc09500d6 0x2894670859d0b82) (w 0xe24299804b00ae 0x28c43a8809501ae 0x9c457b804f0e96 0x1ac3a7874d00c2)))) (q (q (q (w 0x28642b489fc8097 0x1d343a7804b0bea 0x2c045f38c248097 0x25f4388870f1992) (w 0x14bc7ed8a95002e 0x13e3a7874d00c2 0x405c09681191d71 0x1d34030852f009e)) (q (w 0xc6c388404f8e9e 0x30c3378b4d011a 0x1d3c3a68061009e 0x16642778050809f) (w 0x193c34d849908ee 0x1542d48f1f1482 0x13c299809b0e96 0x1845a4803b040a))) (q (q (w 0x1ae3a6874f1fb6 0x397454e825d11bd 0x1304015823300be 0xec1028ed100d6) (w 0x25e40b589ab1692 0x14cc04d874b1462 0x1d3c7ed80610a5e 0x17e025804f0e9a)) (q (w 0xacc16b831705e5 0x130401582330462 0x1d2c3a787510e9a 0x6042778cae811b) (w 0x16a47ac84990056 0x33246cb808d00aa 0x14cc04d874b00be 0x1d3c7ed80610a5e)))))) (q (q (q (q (q (w 0x17e025804f0e9a 0x32046c484ef0729 0x1e947ac849902fe 0x1d2c34880550b52) (w 0x13c7ed85330136 0x1d3c3a680611992 0x2ff463240558636 0x332418d80550982)) (q (w 0x1d3c3a680610a5e 0x13942e0847880ab 0x23bc0108ce10b3a 0x28c43a88aa911e6) (w 0x1544bc853300ae 0x8cc350874b00be 0x14bc26086c5045a 0x1d3404d874f00c2))) (q (q (w 0x22ba010c04b009e 0x1c14349825d1cba 0x130436282330042 0x184297809b0e96) (w 0x13c3a6874f1fb6 0xd4429140218096 0x23bc4e182d910d2 0x16a4035870f1356)) (q (w 0x1544bc82950042 0x1d2c518804f00be 0x14cc02b852f1896 0x1d3c3a680610096) (w 0x1d440c287228043 0x843a6804b0e96 0x166c2e0886a809f 0x13c05b870f0686)))) (q (q (q (w 0x1d443488655030a 0x3aec299874b1462 0x184025852f0042 0x21aa027c74f0e9a) (w 0x3bcc2e083430772 0x410c79f8f67085a 0x14bc518818504b2 0x8cc1188227068a)) (q (w 0x3aec6a2804f13ea 0x12c299852f0042 0x1d34030874b0ea2 0x1f5438940218e9e) (w 0x104404182c1069e 0x25e40ee854b114a 0x28ac0a986670e86 0x2b6c58b863b1b2e))) (q (q (w 0x215444f8b4f1e9e 0x1d443c38921123e 0x11043248a2f1896 0x1db44eb874f13fa) (w 0x28c43e282451702 0x289c3a5888b0e96 0x28c43a7874d04d2 0x12e4ae874b0042)) (q (w 0x13e04082e70c61 0x24f4297846d1611 0x2d3c31b863b009e 0x1f143c3892110be) (w 0x9a40dd86790c92 0x312c0cb8a310042 0x1d343a7874b13fa 0x1db462f874b1116))))) (q (q (q (q (w 0x28aa025c04b0f8a 0x217c4908a0d157a 0x1d2c51881970596 0x289c62582950042) (w 0x27f4191893d0102 0x25e416b8c4b0e9e 0x257402583170e9a 0x153a025c04b0642)) (q (w 0x189c3bc877d16ba 0xaa027c5330f6e 0x60482140559492 0x275c011842d1eb2) (w 0xb344d58565031e 0x24f4040830f05c6 0x27f466485331b2e 0x217c62589c3074a))) (q (q (w 0x841348bc91242 0x1d3451887510e9e 0x17e297804b0e96 0x14cc02b81cf145d) (w 0x17c4bc829505b2 0x12c02789c3074a 0x12e625874b1462 0xe24517898312f1)) (q (w 0x5442858dca809f 0x185430889bf02a6 0x17e2e085cd1afe 0x26aa030c0211419) (w 0x2a341a7839b068e 0x216443182a70592 0x312c14a874b1462 0x11044be89d680d7)))) (q (q (q (w 0x1ac450854b0876 0x234040893c811b 0x1d440798c4b002e 0x10ec4be89d8811b) (w 0x1ac450854b0aca 0x3cc046893f0102 0x147462587510e9a 0x17c6b08979002e)) (q (w 0x15c02780610f82 0x312c010804b0a5e 0x14cc670874b1462 0x14cc02b804f1386) (w 0x1d2c5188c4b0096 0x17c5c289c280bf 0x12c2998057009e 0x1d443a58a311896))) (q (q (w 0x24f2027c74f13fa 0x365c7a9405f9806 0x12c05b806b809e 0x19bc18d8b4c8103) (w 0x1e94336806a811b 0x12c027808d0102 0x27442ab89ea8097 0x1d3c4fe804b0d76)) (q (w 0x280c64b8a00809f 0x384c40385cd1242 0x26ac3078eed053a 0x312c3a680651b02) (w 0x1d3c010804b05a2 0x1edc1c4874b1462 0xb447768a1080d7 0x20636687891242))))))) (q (q (q (q (q (q (w 0x1ca41a78c0d03b1 0x21540408731018e 0x1d3436687891242 0x1d3c010804b0ea2) (w 0x1d2c5188c5f009e 0xe24515806b0f6e 0x28c479b8dc680d7 0x143409681028103)) (q (w 0x1b3451587c10cda 0x1d342d580810d8e 0x13c3a58a310e9e 0x2060358a2f18be) (w 0x1f043368145016d 0x290400a828e811b 0x3cc41a78b5b1902 0x6bc70e87990d42))) (q (q (w 0xb8451782690b56 0x1d340358081011a 0x84625874f0ea2 0x1d2c518804f0096) (w 0x1d2c51882af1386 0x217c1df406b9896 0x182040c2d90436 0x1ae02589eb00d6)) (q (w 0xc5c4778d2305c1 0x25602589ea811b 0x12c035808d0c79 0x199a046c0950e96) (w 0x257204dc06b0ea2 0x27ac035863d11de 0x2da404a40b78096 0x103c0e3834c8187)))) (q (q (q (w 0x14ac4768bc50456 0x12c3a7875118fe 0x2dc0dd808d0f8a 0x30c67b81530646) (w 0x11cc584408d80d6 0x1f1406187ad011a 0x17c49b408d80d6 0x6c04d8095180a)) (q (w 0x1d3c05b808d0376 0x1dc3a8813480bf 0x1ac02788ef0e96 0x1de02f83890096) (w 0x28c41d580ef1355 0x17c0358c4b0e96 0x2ce45ac8726811b 0x1eb4324808d1c26))) (q (q (w 0x2324515893109b2 0x1dc3fe87e50ab6 0x183c776804f11de 0x1ac02f83891ac6) (w 0x1d443a6804b05a2 0x312c3a58a310e9e 0x2f344d5404b8042 0x312c3a58a310756)) (q (w 0x2bb43b6404f8f72 0xa7c1918cd113ae 0x17e51382551452 0x1ae4b9851d12e9) (w 0x2d3c4fe805f1455 0x183c3c8892110be 0x1ee40278e431522 0x312c51887510e9a))))) (q (q (q (q (w 0x1d3c010804b0b86 0x4f2027c3890e96 0x4ec044405f86c2 0x13dc2d288bb027e) (w 0x1f7c40c805f14e6 0x1b340cc82170fae 0xe946ee885b05b2 0x26f450181f10a42)) (q (w 0x1de4fd89f913fe 0x26fc289853d10b5 0x247c03580770a3a 0x22f4490885f10aa) (w 0x2cfc49387eb124a 0x1de55587d480d7 0x283c2d2841f0b2d 0xa9c154835100ee))) (q (q (w 0x85c02f8a7300c6 0x21404189c3101a 0x223c16382c902ce 0x17e5f68bf10a4a) (w 0x20c03bc2cf0a95 0x217c310861f0fae 0x17c513808d913e 0x842e18c4b0e9a)) (q (w 0x21543a5804b0e9e 0x17e4bc880710be 0x2d7c154836100c5 0x20c40682170faa) (w 0x2345f882d916ea 0x286c4bb89c1080a 0x215448f8a2b00be 0x149449387eb10be)))) (q (q (q (w 0x2484625806b100e 0x170c518874d167e 0x1d2c3a780210096 0x28c462582af0ea2) (w 0x13c3a789fd0e96 0x1d44110405f8712 0xa4c4e9406b8712 0x3d3c2bb8936811b)) (q (w 0x1d3c6cb806b011a 0x23652f89fe80d7 0x234035868713f5 0x217c02f80651b2e) (w 0x28c43a68b3f1242 0x1d3c010804b0b86 0x1d441c4804f0e96 0x27f40258078809f))) (q (q (w 0x2e42027c04f0e9e 0x13c14e89ab00ca 0xb0c638404f9896 0x12c2ae85611266) (w 0x48c49d405f8e9e 0x1d444ea85650986 0x348c3a7804b00be 0x365c49e405f862e)) (q (w 0x3b7400982e080cb 0x9ec032406b98e2 0x12c02f874f00d6 0x9ea02fc9790e96) (w 0x12c5df40658096 0x12c50c406b80c2 0x217c44f807680f3 0x34341a389210736)))))) (q (q (q (q (q (w 0x1dd42c8834f018a 0x312c5188adb111e 0x843a7804b0b86 0x152a03bc51d0e96) (w 0x1dc44e891f0c5a 0x8402585c31462 0x1de28e874b0e9e 0x247c41489131a49)) (q (w 0x1dc44b880b100e 0x1d2c51889ef1356 0x286428e8c4b052a 0x12c62f806100d6) (w 0x12b43fb408d80be 0x163c3ee836b06d2 0x7c431087710eea 0x247c4038adb111e))) (q (q (w 0x33dc49e40959242 0x1e4515855d13ae 0x2340418095157a 0x18428e806500d6) (w 0x317c62582951462 0x1d3c010804b0b86 0x13c517805f0e96 0x32ca02fc74f13fa)) (q (w 0x27b2030c93d00ca 0x20c44b855500ee 0x32cc625874d0542 0x1f4c3a782d1123e) (w 0x3ac40258021009e 0xd1c51083dd0216 0x16442c780c5095a 0xb4444785c30ea2)))) (q (q (q (w 0x1dd41a789ab0e9e 0x8448f8adb0fa6 0x12c3a5804f00be 0x1942aa89e680cb) (w 0x38743ba836506ce 0x1d3c2e187d31c12 0x2b6c025804f0042 0x28c46598b1b123e)) (q (w 0x182032cc4b0e96 0x2bc4ba406b9b2e 0x1d2c0108c4b1462 0x169c7ce407780d6) (w 0x2b6c032806b00ee 0x312c5188b1b123e 0x17c4e18cb30e96 0x10ac235842680cb))) (q (q (w 0x5bc0ef88ed0056 0xad415983dd0446 0x2ba41a38a210696 0xd3c0628481063a) (w 0x16442c786a112ee 0x38741df84f50eea 0x1843a887d30986 0x282c28e874d1436)) (q (w 0x2b6c490885f1966 0x270458c891f111e 0x17c5188c4b00ca 0x8402585c3009e) (w 0x25da030c74b0e9e 0xe94030806b0102 0x282c50d89c10a3a 0x1d2c518874d00ca))))) (q (q (q (q (w 0x17c02580211896 0x860278a2f1966 0xba408d8b3d0491 0x12e3a288fb1512) (w 0x2392027c7ab1799 0x136c309405fa06e 0x1dc2030c5db0b36 0x397c47f406580a6)) (q (w 0x1de07d884480d7 0x27f203ccd871441 0x20e49e80818ace 0x2d0202ec17f00b9) (w 0x23a446487170476 0x17c813408d8d9a 0x248c67a823d0486 0x17e30e86cd011a))) (q (q (w 0x175447880db088d 0x187444287ff023e 0x6fc230835c811b 0x1c54301821307c6) (w 0x2d043b982910e2e 0x2d3c56d88cf11d2 0x247c49184ab099a 0x23c456a81891242)) (q (w 0x18743668789163e 0xa4204ac64b00be 0x233c13787730426 0xea448f81bf15b6) (w 0x1e1c5bb8b7311c6 0x225404687ff109e 0x192c02f86cd1122 0x180c27d408d812a)))) (q (q (q (w 0x1dc40b287150956 0x248c56d88cf11d2 0x2a5a04dc64b123e 0x1dc407d82130956) (w 0x6fc0ce40af8ee6 0x1d9438b82bf02c6 0x2d3c3f388e91682 0xa440578913122a)) (q (w 0x20dc53a86cd02ca 0x17c04a811f1006 0x17fc08a405f8c96 0x245447287710e2a) (w 0x1fcc02f88d3119e 0x192c366808d0136 0x18d42668164811b 0x248448f8b4f119e))) (q (q (w 0x187436688e70f0e 0x2d3c4748d00812b 0x26e32589211246 0x233c5a788e51a01) (w 0x26c3f9805f11a2 0x25430e86cd011a 0x405c543405f8c96 0x2560998e10811b)) (q (w 0x2aaa04dc3ff1cc9 0x387c05d40af85ce 0x1b4c53a40b78292 0x142c0e8803a8177) (w 0x1e8a061cf1b0a0a 0x19c412740c79bf6 0x10c427f847e81af 0x79c11481e881b7))))))))) (q (q (q (q (q (q (q (q (w 0x6946b6864281bb 0xac26e842d01ba 0x36e00a830d01b6 0x8a079c09114d9) (w 0x36c01d81a901ba 0x11f206ec015061a 0x532081c4530a06 0x32ac0de4115863e)) (q (w 0x2ac0d2816a8233 0xdc4515412392f2 0x2b44518812303ca 0x1d9448188fb11d2) (w 0x2a840b5412d9356 0x4b44bc8a5b1462 0x166c08c87611356 0x140423786091706))) (q (q (w 0x1efc6ce84f108da 0x145423e41198f76 0x30ec03080b30eb6 0x6f465580750172) (w 0x186033876f0ec2 0x2b44518812302e5 0x1d64d5876511f6 0x5ac091c0151b29)) (q (w 0x19244bc8a5b1462 0x46403089ab00ea 0x19c1168231044e 0x2e6404186c11b2e) (w 0x1eec3508d9d0ec2 0x10b42608a590efa 0x2a1c037808280c3 0x1e04685852f00c2)))) (q (q (q (w 0x41c119805480c3 0x456037811480eb 0x4661048d630b61 0x4b66908af7070d) (w 0x2fe0338549017d 0x46608c81150259 0x78a096c4571755 0x1a740ad817117ae)) (q (w 0xe1c21784b900ce 0x1e0429785330802 0x3c4418f8c531c86 0x8246b18e431dca) (w 0x4644d5413b811a 0x8246b18e431dca 0x98a08cc13b011a 0x30c403983df07e6))) (q (q (w 0x3b946298a870d6a 0x8246b18e430d72 0x7c45448ab28277 0x29d209ec8fd11f6) (w 0x35ca09fcb870496 0x3ac06641459b92 0x96c61941498082 0x5360da81b704b2)) (q (w 0xec28285e11d85 0x1a6c70d873c82af 0xfe01f82c882b7 0x1ffa0b1c26b12cd) (w 0x3fa0b2cb87098e 0xa6c066416f874a 0x147c2c8814903de 0xd8c09f8803103a))))) (q (q (q (q (w 0x21fc3c583a90496 0xca066cb31121a 0x2b4447e8deb0322 0x2ea209fc8fb1512) (w 0xbfc28585050fe2 0x36c090803a8293 0x143478581388243 0x1fac30283e68273)) (q (w 0x17f458c4171924e 0x5c617283a502e2 0xedc20587c70251 0x4a60a9830306de) (w 0xfaa008c2fd0021 0xd9c81441858286 0x54457f88a68313 0x3a0c5628b13024a))) (q (q (w 0x496282850b0f8e 0x4461f2811107d5 0x26ea0c6c70d0826 0x3320cac8ad1226) (w 0x163c13b80eb09a2 0xab43a382990b22 0x29c41b1886d06aa 0x16b40ca40cd9662)) (q (w 0xec03380b681d7 0x540f2830b034e 0x14cc2188f56832b 0x1b9439d41a78a5e) (w 0x23042738da28353 0x29f20d6c69d0d36 0x1d7400f41af80a6 0x6fe1448b2c836f)))) (q (q (q (w 0x482079c14701e5 0x3cc06e41218ce2 0x2b141e640dd822a 0x137a079c1530422) (w 0xa2420487f11492 0xac429941cf87be 0x74e5708f5a83a3 0x6943ae809905a9)) (q (w 0x52c0e783ed03a6 0x3cc3e382110c22 0x1a7204cc3df0292 0xa402a852f0972) (w 0xa241898408839f 0x12ac267848c83b3 0x76e345868d0c46 0xec249849d001d))) (q (q (w 0x3e10281ff01a6 0x34e3c4824303b5 0x29e20edc2951985 0x1fe546807f00fa) (w 0xd8c07f829502b9 0xcdc0c7825e81ff 0xa741a98b8d186a 0x7761f7806682bb)) (q (w 0x36746b280750a65 0x219c1ce815c80eb 0x1fac47d8a8911fa 0xf3c7ad415d920e) (w 0x69e1e781a683cf 0x1bc29883ef0865 0xc4c0c341ef804e 0x61e1b782b9056a)))))) (q (q (q (q (q (w 0x1052109c3b11b55 0x187c223421789ee 0x287a110c6370c76 0x23f447d8adb15a2) (w 0x89e14d87dc8447 0x2bc414e80010065 0xce021803e8003 0xd0201fc1dd0a65)) (q (w 0x138430940439b0e 0x328c0f941dd89da 0x31e3d780c683e7 0x3e34d800f0d31) (w 0x722114c0211459 0x845a787e70eca 0x28645de8a2e8393 0x19ec18f84628457))) (q (q (w 0x1ebc78587390a1a 0x118a11ac0210502 0x6d418f82378382 0x1a5425188cb001a) (w 0x1d5c03482350d62 0x8042f287530eaa 0x1b9c3d186fd0c1a 0x1b2a034c0210f5e)) (q (w 0xc7c0e0809d08b6 0xf6c516409d8f5e 0x14dc04e832d04fa 0x14cc21c409d8042) (w 0x8dc19641b584fa 0x3074080809d036a 0x1a6461282030706 0x80420680690d3e)))) (q (q (q (w 0x18342f285e70502 0x1d543ab86fd0f46 0x843d786e70ea6 0x257414e80ae80d3) (w 0x2764d5893d132a 0x1e7c71585050c21 0x27f2034c7af00d2 0x1cbc4e540af827a)) (q (w 0x4060108db9133a 0x4f60108d0b1459 0x19c41c841b58eaa 0x2b8c5f28ea08403) (w 0x1ebc30d8611029e 0x6d43aa80830a1a 0x36fa0dac021145a 0x2d946c642038f5e))) (q (q (w 0x26b4172815d078e 0x28dc51c8997138a 0x8d601087af0f46 0x9fc3248ba50c8d) (w 0x8de17283c71f02 0xb9411b815d1355 0x8d44ca87af0f46 0x80c0da80c70ea6)) (q (w 0x1b9c3ab875500d2 0x270c1018a2f0452 0x8451688f500d2 0x31e72f8fb080d3) (w 0x296a0aeca590451 0x8433b41b58042 0x8d601086748407 0x1d7a11bc021146d))))) (q (q (q (q (w 0x844a2423b8042 0x9260108980848b 0x1f32127c0211409 0x843e442538042) (w 0x9660108a4484ab 0xcaa12dc0211339 0x8451f425f8042 0x9a601087d084c7)) (q (w 0x1f2a135c0211395 0x8419742718042 0x9ee010891c84ef 0x39d2143c0211e39) (w 0x8441d428d8042 0xa460108650851f 0x3f8a149c0210b01 0x8431c429f8042))) (q (q (w 0x86010868e8547 0x2832155c1b51ddd 0x240411442af8b46 0xae67ae8228856f) (w 0x96215fcca504d5 0x87406442c1954e 0xb0e04182288193 0xb4a13cc3b904f1)) (q (w 0xd42d942c98602 0x7063d881c0859b 0x27a081c6630205 0xc0c06b409f8cd6) (w 0x7b654781ec81af 0x8a2008c65d0021 0x1eec4cc42cf95ea 0x266189809885a3)))) (q (q (q (w 0x76a0e2c3fd0389 0x230c16241db85be 0x23e18c808e858b 0x2832169c7090369) (w 0x128450642d58932 0xb6e2f48a0c85b3 0x283216ec49f1419 0x176c50642df8bb2)) (q (w 0xb8e2ef8a0c85c3 0x2832173c5ed1419 0x36450640df81be 0x35606a8a0c81b3) (w 0x2832174cf3f1419 0x166c50642ed8b3a 0xbce2d08a0c85e3 0x2a181c5830945))) (q (q (w 0x160c591400b8b06 0x262c18008860b 0x3a02fc6a300bd 0x3f4114400f9baa) (w 0x2a6054827481fb 0x1cec03380b71581 0xa140ca823102fa 0x114c00a850d089e)) (q (w 0x12c438d40b79366 0x214025417d8e2e 0x21607a8ae28097 0x326c5c189a305d9) (w 0xbc45ea82f281eb 0xb9c16d803a84eb 0x2c18281de85b7 0x7ce12181f28017))))))) (q (q (q (q (q (q (w 0xbb2121c3511355 0x10945ed42e78b82 0xc2e1708612860f 0xc3e28282e10c2d) (w 0xc4606f82e305d9 0x364a18bc14b1581 0xbb218dc47d09d6 0xbdc49b431d85d2)) (q (w 0x31243f94321849e 0x186a191c8fb15a2 0x2fa404543258f7e 0x19c414480390a06) (w 0x44e0898cec864f 0xbc2195c2d505e1 0x1a62196c2dd05c2 0x8cc6c8432f85ba))) (q (q (w 0x12fc28843398506 0x1b0425f83248677 0x54c35e87bf0672 0x543388bae864b) (w 0x45c0e2890e8673 0x4c40978bb70056 0xdc193412f96f6 0x1704178409f813e)) (q (w 0x71637b832e8263 0x2f6205dc6d50175 0xb54284803b1cf2 0x375434c82dd05b2) (w 0xc42eb43279abe 0x212c45a826f005a 0x1e1c2448788805b 0x66c0fc426f9b5a)))) (q (q (q (w 0x210c5dc86370c6a 0xb74284419b9772 0x2c24283838683f3 0x2982197c7bf0efe) (w 0x4bc2a1433d85aa 0x1d64335801502a6 0xb6434c412f822a 0xcfc61382e8867f)) (q (w 0x16ac52e434181b2 0xd366728f588687 0x7840f186710031 0x2b0c013830283c7) (w 0xbc2013c00d184e 0xf64176435585ba 0x1de43be823305e2 0xd663ac8bc086af))) (q (q (w 0x1e021adc42d0921 0x1b040158533020e 0xce019806286bb 0x8421b0c5c516ed) (w 0xbec49e436382a6 0xdb66cb82fb9386 0x5540ee43718452 0x1a643ac84ef1182)) (q (w 0x55629781d30e1e 0x7320eec1d30055 0x365c13d407180e2 0x170419d8e7a839b) (w 0x6e41558039006a 0xa3411a81e5031e 0x34118822d0eb2 0x1e045248d7306ba))))) (q (q (q (q (w 0x14cc039809b0032 0x7345188d970a5e 0xe61d28cf4806b 0x796500898f1406) (w 0x3d52146c5cd0361 0x26c201ac0351b2e 0x352c6368fcd1aba 0x36944d342ab8b9a)) (q (w 0xaae1558a011406 0x271c4de8d5d1391 0xd42218f548677 0xcea01ac0350eba) (w 0x32e43c342ab8556 0xcee4d58b7118da 0x1d5401a8d9d153d 0x33246904035806a))) (q (q (w 0xc2a01ac03506ff 0x2e473183050a02 0xc2e0fd81bd03da 0x3d613a80f50a5d) (w 0x9d6114837100c1 0x26f21c0cafb0f01 0x1df20f2c28d03ca 0x2e0a134c38104d2)) (q (w 0x6f4178857f03ae 0xac16f80f50616 0xc120ebc52f15ee 0x6f60fd81bd03da) (w 0x15c40da84f31781 0x26c1148a310eb2 0x79c0eb81bd0eba 0xd413a8af70056)))) (q (q (q (w 0x365c29982b700e6 0xd46ce88f4806b 0x3d5201ac37f0452 0xf9c4e1409b8eb2) (w 0x249c30987eb026e 0x28c419d8bc10b82 0xa8c04d852f097a 0x2ca41a7822906e2)) (q (w 0x32fc01a837b0ae2 0x14ca04dc035041a 0x26c13d40f581ea 0x26e01a8b2915ee) (w 0x3d54299815902a9 0x2ca435a838d06f6 0x8c01a809b009a 0x9ec01a838d0716))) (q (q (w 0x13601a8b2915ee 0x1ea46b284bf0cb5 0x13401a8b29071a 0x2ca457b827a809b) (w 0x3d543ae804d006a 0x365c01a8b2915ee 0x1365cc8144806b 0x25e43c0834f01c5)) (q (w 0x14cc02b852f009a 0x13601a82b90546 0x26ac2a988611c95 0x28c459f816b0b82) (w 0x1d6411a810d12f2 0x35cc00684210316 0x6412f8d210f02 0x1532006c0350a5e)))))) (q (q (q (q (q (w 0x395c3ac8235021a 0x341a781071bce 0xa8c79688fb15a2 0x15c00c803504be) (w 0x8a40268f550a66 0x940d3400d85a2 0x69a012cd21156e 0x94083837d1bce)) (q (w 0x228c3c0402599c2 0xa9a026caa306ba 0xd644908855197a 0x1346b585711356) (w 0x2bdc15c8a3112f2 0x2c844d8409b806a 0x5a41a88987135a 0x1d640da8cdf1976))) (q (q (w 0x38e6b582b9087a 0x3cb4083c7590369 0x38c518410d8fce 0x26c012810d1242) (w 0xb0c299805719c2 0xa9a071c00d006a 0x14cc02b80250486 0x214c4908cf504c6)) (q (w 0x914380885d10be 0x26aa086c249052a 0x2bdc026835914d2 0x32443ac8236828b) (w 0x944d583510146 0x93c2998ce1028a 0x91412c8249021a 0x9ac12d828f1462)))) (q (q (q (w 0x3401a82b901c6 0x186c08281768147 0x28c3dd850d0cb6 0x17040d8400d801a) (w 0x794297870f05e2 0x1d9447d8ad11462 0x28e01a82b90546 0x2a8c01f8207039d)) (q (w 0x38e0f7803f9a42 0x269a082c71905e1 0x352c2e8898f0002 0x305c3c485c1020a) (w 0x3405080e30ae2 0x2a2456888fd0146 0xd415c876511f6 0x32740b440e38546))) (q (q (w 0x4360f78d21069e 0x3c40688e4f0065 0x216c1a88b3502d2 0xa540868571136e) (w 0x38c4c289cf1342 0x23ec4838a890fd6 0x17ec29282a30eca 0x3405080350572)) (q (w 0xb7c08240338146 0x1d645218bc08147 0xa8c3b288fb15a2 0xcc01a82b91462) (w 0x346387869c8067 0x2a1c01f838f044a 0x14bc03780331a42 0x8a400680350a66))))) (q (q (q (q (w 0x1ce456885f28067 0x5a4153864910a2 0x2bec732834f1712 0x1eec15c805700de) (w 0x14cc73980351ad6 0x34518803512f2 0x182019c2290066 0xae42998af71546)) (q (w 0x18201fc0350066 0x215429980571852 0x35ac07a82ab1242 0xd415c8979007e) (w 0x18601a8978807f 0x23657b808d1db1 0x19240da81230041 0x19c1a78b8902d2))) (q (q (w 0xac2168d21045e 0x2bdc297805700de 0x2346b580350a66 0xd415c803f00c2) (w 0x8a45188033001a 0x82c25282f0807f 0x7ec0de834505be 0x26a030c02b1546)) (q (w 0x2bdc03080f50012 0x10b4033806f00ae 0xfc29980330a5e 0x23047874009801a) (w 0xc0c16f875905da 0x7f434e869b15ba 0x2bdc015808d150e 0x14bc216806700de)))) (q (q (q (w 0x3401f80090a66 0x53c22440098066 0x243dd850d0c36 0x2603a800d0066) (w 0xc844de81d5134d 0x2e2006cd0f12e6 0x132019c781019e 0x14bc218802519c2)) (q (w 0x11f47598202804b 0x184c18380b50166 0x8b428082e105e2 0xd7401981bd0462) (w 0x1bc033875b009a 0x2a8c3c08025011a 0x14bc21684310a66 0x1f9c3998764804b))) (q (q (w 0x6d4019c9b51242 0x24176875b0b82 0xfe299803519c2 0x6d400685cd0065) (w 0xd4004803f0eb6 0x1d92006c53300ae 0x25e43ad81b50e06 0x3d415589210fce)) (q (w 0x2401a80251462 0x6b40b94033827a 0x348454381fd02b2 0x19c01180330eb6) (w 0x14cc518800d00de 0x4f4012852f085a 0x1e2a006c0350012 0x21445688d4b05ce)))))))) (q (q (q (q (q (w 0x91467082ef054e 0x4022019c24900ae 0xc3401181a510ea 0xcc0378067002a) (w 0x93c14b83510742 0xa1c1358a310492 0x10b4012800d1356 0x4f401a85330a5e)) (q (w 0xb44004875d0012 0xd2a004c0090eae 0x37c5f3400d99c2 0xb5417980258682) (w 0xfe24b86988067 0x1361148009186d 0x9a2030c0091431 0x2bdc2998aa300de))) (q (q (w 0x1be0048a5880cf 0x2402680671279 0x18611480610af2 0x2e72033c2d906b5) (w 0xd3c36389ab192a 0x9a46b585711c9a 0x294406a875d03fa 0xbb40628f0f00a2)) (q (w 0x3d457b80350012 0x14bc216853300c2 0x305a026c04d00de 0x26aa028c5c10eba) (w 0x15c030897916d6 0x21544e180350e66 0x14cc03080511242 0x3f92026c04d00de)))) (q (q (q (w 0x24030804d1576 0x1f5c643816080a3 0x8e45bf880d107e 0xa9c19b815f0196) (w 0xd445998ef71d5e 0x15e44d582970742 0x249c42a88670fd6 0x28640288921123e)) (q (w 0x1344bc87330a4a 0x270c01a800900c2 0x4d2004ca310452 0x1bc11440358eae) (w 0x89a004c0090eaa 0x3c144c3404d8532 0x1464d689af129e 0x9845688ce90e75))) (q (q (w 0xa5c1528afd10a2 0x265202bc3a106a2 0x28a45188a2b0072 0x37c17640399386) (w 0x1be437b80618076 0x1d6663871a80df 0xea046c2e30075 0x234037409b8792)) (q (w 0x364015406f8dee 0x2d60048fc28167 0x1d6c01c40b98452 0x1d60be80748073) (w 0x289a062c7590171 0x23ec56889951642 0x28ac062875d0eca 0x270c51880b9020e))))) (q (q (q (q (w 0x31474680b8818b 0x32fc05cc2291386 0x32e73980b8818b 0x2d2067ce6305d9) (w 0xb7c1ab40d58eb2 0x16c40b40df8f76 0x173c2e882a7087a 0xd4442e891f10a2)) (q (w 0x26ac44b88050be2 0x27ac2b9851712f2 0xae477685710a76 0x2406289c31ad6) (w 0x2e405a80df0196 0x16e518899501aa 0x2a245c38cc31cdd 0x147c16240c595a2))) (q (q (w 0x664319862f0c56 0x2d5c4bf82c71006 0x31421e8af1170e 0x2762062cad11512) (w 0x3abc13085930c8e 0x1d942b789791356 0x21dc47d89eb078e 0x3144ca40cb8572)) (q (w 0x39cc2b88d6b0196 0x19fc3dd87090012 0x16c65f82b90d5e 0x2e405a80d501be) (w 0x16e1148a311386 0x2e64fe89711ae1 0x3952062c55919f1 0x225a02dc05b0012)))) (q (q (w 0x8a2065c8531296 0x2cdc4ca405b80b6 0x22640c808881ab 0x8a402d80092045) (w 0x2611480b50eaa 0x2202dc1f112c9 0x2eec25d40b58eee 0x33d42e0839b05e2)) (w 0xc9419740df8fe6 0x3be077800881c7 0x28c0511361 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(2,14757800630218742456355),(3,229256563482677),(4,2072768),(5,54709723211336026663592027),(6,6936818043812565942421),(7,1071986469458370715),(8,89464975092337560468635673),(9,905329640121639065),(15,7416460412427028340857),(16,16107503721),(17,117111478648988),(18,8892393622245230207066),(19,72846562340419668203036763),(22,7950942277834306616325569369178152),(23,13503521126143666995231),(25,8892393622246438428762),(26,17114234931),(28,14094456518576550240448),(30,13020446739),(31,1071986469458518211),(33,8744716069821694279861),(36,115461787755116711727906910),(37,7646768033199679514113987288834071),(38,218257487732787),(39,140204712665275),(40,594281949503770031262218002490),(41,15704498285),(42,130306423488668),(43,328071418643694383287337093839371983298596),(44,11363487116369768685587),(45,126045163873540411748663314),(46,869297544567791779),(47,4686036011203685081191),(48,999912379524694106),(50,208922913775708),(51,8671010163268890681434),(52,17114734827),(53,69519433296866425078251576),(55,72241988732143958209445978),(56,959379434062127257),(58,61146779990769587048552854157449855004),(59,29017651170518961222033452),(60,918837140468916378),(63,421971238565678108005770425815823846531097),(64,14362288153),(65,14362542201),(66,633902377879885256821224874144),(68,14757782585029880373266),(69,4706088541220902511881684694409369),(70,1013432525530710106),(71,4706076166052451088585976551121049),(74,122608902725799),(75,918837140468826260),(76,72846082625987412858675369),(77,8670897558983346995354),(78,93698614028676682352484414),(79,596758434082211647316687134873),(81,1013428127954174042),(83,4612231011160864235561),(84,115463631965586241928658984),(85,14094456518576549871798),(86,869297544567799967),(87,7646998290046691406398746500980786),(88,8265042165014186631225),(89,918837139864772698),(90,16980385973),(91,4888635188482049065574078050803865),(92,115461787773155301640888411),(93,1765480880501809182),(94,633901773527511777319536885920),(95,64987621991061212061966472),(97,5192893617573557325512256091717806),(98,12281913429),(99,13872987476909075267705),(100,1315111021220003877),(101,126034132639502495969091634),(102,520008948342187202870274350437776786628644),(103,999904681198288986),(104,1062978718099087530),(105,4259935082890376304497749079219058487576592412),(106,14094132197272448720961),(107,72846082571938719637774489),(108,102814874558554),(109,574468561166168297214259200153),(110,70125556755953532657803417),(111,63475505163888917235061695986378039386),(112,139654084771951),(113,626470204061668943775539732633),(114,1157557611157397679),(115,38387859366772102945759273),(117,15495828021902727290906),(119,16980385979),(121,8892344070555104092313),(123,7708172341677884655314751455977554),(126,11364329362076512714772),(127,53175367128029112304420964251843616821),(128,105565331324985),(129,1085494517682479240),(131,16107888745),(132,554655173086694864564186710164),(135,8892235973167320187033),(136,11806208974138999439391),(137,945824576286783625665051852824),(138,7859218305039585222809),(139,633893310087579816827305664665),(140,626470204098517402523754987673),(141,113945723106197227126054953),(142,13909408017268712341533),(144,596751481651863140787316555929),(146,72846082607973014214877320),(147,38388006900180751506399285),(148,68009198638809090744451225),(149,76773873942032803559751850),(150,1058464123825193155),(151,38386022447873479835222424071152410777),(152,13556768858),(154,12215287859),(156,77380661380311126722027713),(157,9335110964320407085237),(159,933445176189055215596311224344),(164,8892344068356080853173),(166,8671005645374336860327),(171,72846082634994611509248153),(173,5192893617573557370556499038159016),(174,1835222),(177,38388006967746843095081005),(178,117582129842008784969932846),(181,1080956278068961333),(182,140201961259129),(183,4686035980413466746918),(184,38387859321730609516609591),(194,53174961403066621398457646538876485656),(195,7121285485099551572116),(196,96718677674059264596246557),(198,7951496880412847521809884244312120),(201,886403455987681030135773323305),(202,315820422525078769085299325576914874433689),(205,8053003010967138916664417909456914),(207,15503138841),(208,1499262),(212,72846488553457669969150128),(215,1711496509650378805),(217,105564391481393),(218,16108011625),(219,7933005281335228702841),(223,72846082535912671599206553),(224,9408924968810616201385),(226,1062978720179544154),(227,131953275003048),(228,127248298005563864844271654),(230,123159598137525),(232,117110673416357),(233,117111747158178),(236,77380144655278989490167977),(237,115463853326546462927396911),(238,959366237976281244),(239,873797844385079445),(241,72844569826326987182211224),(243,117111478722722),(248,1878057675569782834),(249,23576378033471526839533598),(250,4021836106215918444572),(252,8670884051483536875610),(256,596756620066324459212292563097),(260,140204713009345),(264,1085491219013312672),(265,1720444883556556847),(266,1058457525949923484),(267,111225787599531549473382477),(268,1144031967324389497),(269,126941897095516477280682037),(272,7261909808262209505800029934780454),(273,933445177628117448670375747614),(276,120),(277,1711506411899158619),(282,131957033582792),(285,139653413519542),(286,1720444884227596335),(288,9408924972660517576873),(293,210015244501039),(297,1157564759124213952),(298,1157564759124345056),(299,17113751637),(303,864792845495992472),(306,70125630596977421876273305),(311,118488824206725255684300855),(312,1157564759124345024),(313,33852800929542432855785502),(315,864792845495894168),(316,7121285486749020430496),(318,1085491218744877209),(328,11275214953),(329,13422698601),(335,15034122392),(337,16107765865),(343,122059347935322),(347,1835160),(348,12215287865),(351,117661972824128),(352,131955623657584),(353,1753240),(356,8560113508450185797768),(358,842269348928454819),(359,8855301948775836131432),(361,15435964521),(362,129206375243866),(364,129206240960602),(365,122609976328282),(366,129206509461594),(367,123710025162842),(368,123710025097306),(369,123710024704090),(372,873801142919979098),(374,14899429466),(376,14899822682),(377,13557252186),(381,105563317805113),(391,9445818456958437687386),(392,123707608784986),(395,8892407130847639511201),(397,72241878047169870420320392),(398,999905782454829146),(401,13909885486244750565483),(402,72544293987534709626052761),(403,71939794188746145781997658),(404,13356496611058725240874),(405,129207516110938),(406,129207717453914),(407,9335115474517641142425),(412,596758735206785338210514182297),(414,628946084214071732560241205338),(415,1071986469458436186),(417,4612172461069321281586),(420,14094177263506634268759),(422,64382458077957500022628501),(426,129207516127322),(431,11363487112521276825641),(432,38387859380283454134116408),(433,1085491219013312665),(438,959372285893877817),(459,123157450268793),(460,314474551308705530535108558884),(465,14020088496006164389941),(467,1720444884026400815),(479,767561212363858469187100270645),(483,1693479915003781176),(484,1058448729051619482),(485,38388006954229446338076732),(491,123159531028601),(493,117661972889721),(495,959378883769442473),(506,7121258451955640090760),(508,886441843551989960257565425762),(513,38388006841634506106396725),(524,1761406),(525,117582129842010983993188398),(526,1711436583984865309),(542,14094177265709348806766),(545,959370087005331609),(551,8560329698827103183043),(556,126457461932231),(562,123157450006625),(564,1058448727910678691),(568,918840439607877802),(577,1153054010859249871),(578,1693419985244192809),(580,1765463286167887918),(586,8781690621113876734121),(601,37783396443447392473645085),(611,1720444883556851791),(613,210015244394575),(617,115465624213968196416954406),(636,111225344864159132801376304),(638,1765463285496799278),(644,113262651236539),(647,14228717720),(652,100066833408057),(653,14094370921041806483550),(655,218259165700130),(659,14020088499305101828141),(668,116556621914203),(672,115464222261397151128420383),(673,8301940162808614428822),(675,131955422748872),(680,38387859393794252613476408),(694,114859316620743559686299693),(696,1144019870952112191),(719,126457259958377),(745,1720444884227907663),(750,309508586679025420711510655004),(757,105561236906039),(759,105565331071033),(768,37782510959185164251922488),(773,2089046),(774,72846451614928575923609761),(792,93695551495308344738373654),(799,13208364209916567281731),(800,1720480622986649694),(802,70126220802706440843501704),(803,109959283810407),(811,8560257641233065255107),(830,77380144655277889911382176),(834,1724947384008138837),(843,815247751231381667),(850,37783396443447942565027896),(857,9445818464107142906029),(860,16980517057),(868,105564391546937),(872,4612190481514137747484),(878,8892393616748611903657),(879,115465624213968196417110095),(888,864791195288543289),(893,2089050),(895,1032282),(903,13624737989),(911,1711436585461522509),(917,1085497817425494176),(921,105565196853305),(922,8301994212603360493704),(947,14228070487),(959,1139540463197888700),(969,15503982713),(973,1711473424000327788),(990,92367097372725),(1004,216058464321554),(1005,22971951976621062603735068),(1008,220457182003228),(1009,224855362748446),(1011,3449209),(1012,3481897),(1013,3547457),(1014,111225640025578958186094633),(1016,113262651236535),(1017,1720444884228071518),(1018,940872817863847750216039440414),(1019,217708402933788),(1020,220457316237342),(1023,213860246470686),(1025,217708537167902),(1026,227055728476210),(1027,231453774987314),(1028,29017724957496355705962526),(1031,3219733),(1039,123159329726664),(1046,3219749),(1047,140754468643009),(1052,23576045938032805247467550),(1054,1711436584052072507),(1056,36574175502958530512158776),(1058,29017651170518961221894172),(1062,1720493263679266863),(1065,3416373),(1066,3449141),(1071,3449143),(1080,23576414949485369715179550),(1087,3383643),(1088,869297544567824553),(1091,3252551),(1093,139654083764327),(1094,3219787),(1095,3416411),(1099,229254751731762),(1103,3449175),(1106,1711436585461260333),(1108,3219821),(1116,72844901930781155104465056),(1118,3514721),(1123,4612231011163078885432),(1124,3481959),(1127,3416427),(1129,3481963),(1134,3187055),(1135,9298240007917838893258),(1136,33854018603831621241389086),(1140,3481969),(1146,17114595449),(1151,4612231013362907709496),(1152,15033630841),(1160,8301994186211859808392),(1193,7707630123939681408462028938928172),(1196,14093884488297558581339),(1208,139653682085999),(1213,1080966177231274111),(1236,8892402623947866644649),(1241,8892344063958369771673),(1254,63478344428853673424253514697448718366),(1261,1711436585058607149),(1296,103366643802266),(1305,1080992568865448047),(1312,1062978717293699247),(1315,115461787683056913834795062),(1316,15906545869),(1324,15034138745),(1330,1085497268340482223),(1333,1693419987928932408),(1337,213310356422684),(1338,215509513912350),(1340,31132717844420014532444178),(1342,1711436585125814325),(1343,1720444884026351671),(1344,5192893616666457123424463413010607),(1348,3383607),(1349,9371765728147974070329),(1350,11437553315291949621270),(1355,216059135492124),(1356,2878034374362090684444),(1357,118204412534823),(1362,117111680049324),(1370,1720444883556589615),(1371,1058449279075770522),(1372,959367338091905177),(1374,14093884491596093415511),(1375,1076469725167837367),(1376,132507192058014),(1378,112163139592373),(1380,1720444882482896927),(1384,3383679),(1386,4686017992406457630776),(1388,1148524020402397338),(1389,3416445),(1391,37782916783066031587999818),(1393,140202833862830),(1394,36574175502955781330231337),(1397,8892344059559786389657),(1400,210015244378174),(1401,10201538647),(1403,14295867593),(1407,113262516822174),(1413,11363446581224343371796),(1418,77380144655278989020307616),(1420,1720444882952658999),(1422,3137917),(1427,138554573168797),(1431,1153045214564720793),(1432,1711436584052072501),(1438,983018086744087255410736029737),(1450,1720444884227727407),(1451,1720444883556638767),(1462,1720444884026400827),(1467,4686017990757257560120),(1475,1720444882751332383),(1477,77380661380308926557708457),(1479,126941897095547263807578165),(1481,4464580473187998277668),(1482,115463853326546462927396895),(1485,14363033752),(1488,167680758104094),(1491,72846562326919315621159088),(1494,123156108107928),(1496,15385080012813586153546),(1498,1720444883825385566),(1500,13208364209916567019555),(1501,1067459227311104173),(1502,1711436585126076507),(1510,140754468479163),(1511,9445818464106941358256),(1512,1892406),(1521,1711436584387518493),(1522,132507057873052),(1523,132507192090782),(1525,1013423178809458849),(1529,8301940156211544694937),(1533,1720477324451766382),(1537,13422485529),(1539,918840439406518426),(1543,1085480772847411358),(1544,1157557611157856458),(1546,1720444882952609847),(1548,11544002637),(1549,13422764129),(1552,122609439637699),(1553,959372836052836505),(1555,8892402629444485013660),(1559,819747501359702073),(1560,959372835851509917),(1564,111225861386504544165683241),(1567,105565599555647),(1569,13422764119),(1570,15503786105),(1571,1892438),(1572,127008626434143),(1579,1022569604983119101293452664854),(1581,4686036004055584063548),(1590,1720444882952659003),(1591,13909417057456738754619),(1594,1711436583985127484),(1595,1720514708115996782),(1597,123710025162926),(1598,14228717689),(1603,1878059874593038386),(1606,109962438058089),(1607,1761382),(1609,14228070497),(1611,14093884491596361588791),(1622,93696436785893249061896230),(1632,72846082535912671397879968),(1633,115463853326510728799469615),(1634,14056842373115293614154),(1636,14295670941),(1639,8892389092256921264297),(1640,13208377722364716572713),(1653,1720444884227989583),(1658,1720444884228071486),(1661,869299194237984938),(1662,4132561623149539852316),(1668,4464580494080531169330),(1669,14362935417),(1672,69519950008388314459299999),(1673,115463853326510728799469599),(1674,1751970081485447198),(1683,131407411994782),(1697,68009198652322638539915417),(1701,1720444882751512638),(1703,1053959974776938602),(1706,1720444883825385534),(1708,1720444883556819023),(1711,1062978720179380399),(1713,139103993340097),(1717,102266796671027),(1720,1720444884026613847),(1724,1085491218744877216),(1725,13872771297529086025832),(1727,1153054010859307209),(1731,112162871140533),(1739,14295670937),(1743,11806407135271785529389),(1745,131405465313438),(1748,1711436585125814331),(1750,1720444884227645487),(1752,93696215424967663082061846),(1754,1711436583582212125),(1761,11806407135271382786080),(1767,140204712665269),(1770,1071986469458370723),(1772,11476992165),(1775,1711436585125765173),(1776,1720444883556900943),(1780,11363757335096324431908),(1781,11437553315291949621286),(1785,1080994766009639021),(1794,1035945576267456614),(1795,68623971425746554798507030023783464990),(1805,864788446912536744),(1813,140201558548671),(1816,60755311630180695435149465),(1817,72846562344937564031951017),(1819,1144028117624897718),(1822,864779649745617045),(1831,2367765),(1834,14228578425),(1839,126455112474729),(1841,105563922063512),(1843,8892344075503443386521),(1848,7896071247043240837177),(1852,112163139592379),(1857,72846082585455016682102953),(1865,72846488553457668425375913),(1874,869298094726373530),(1876,109961364316245),(1882,13422764117),(1892,9371810785588482990238),(1897,29017651170518961557438492),(1904,123159664648287),(1905,108207494967681382668558440),(1909,77380144857966262831407275),(1910,15705358435),(1912,128658296529007),(1918,100065759666233),(1921,869298094457921700),(1927,102265185853589),(1933,72846562344933714600403120),(1935,129758144225455),(1936,70730646814520908402647144),(1938,14228070425),(1940,8707921675710759395486),(1942,13872816334623797616744),(1944,138554573144173),(1946,72543445194081598597414971),(1948,105565196886077),(1955,15033376853),(1958,1711499815500619836),(1964,959373385405841557),(1984,1693419987324641335),(1987,1711473424000327772),(1992,76775644937549720843518036),(1996,8191322751510791807128),(1999,1711473423597674588),(2012,105565600006207),(2015,10201538645),(2016,14362288213),(2017,14363033721),(2040,1085491218744877215),(2059,14295474329),(2077,1085491220154286273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28f451a80e712c1 0x1efc41740e79336 0x38c5cd40f18012 0x1dfa071c00907b6) (w 0x24f407ac009064a 0x241ba89eb0ae6 0x3c43ac80e2820b 0x25ea086c0091ac6)) (q (w 0x243df8bcd016a 0x54c05e410d821a 0x156479a4123862a 0x24b209ecf911356) (w 0x2b444978941192e 0x1d944f588fb0ae6 0xc9419789dc828b 0x244f882c10ade))) (q (q (w 0x554082814482ab 0xae408681b501e2 0x32c4f54105816a 0xd3c1ba89791ad6) (w 0x1d9447e810501ea 0x6d400480b50572 0x2d6078810d1dda 0x39c0918c2f0289)) (q (w 0x243df80ef00a2 0x2d4078810d036a 0x24a4572892c80a3 0x3bb44f58573127e) (w 0x2ddc2e086148197 0xae451580cb02a6 0x28cc07880b500a2 0x4340da80090f7e)))) (q (q (q (w 0x38a028c0091ac6 0x2f3409e40b58eba 0x2e6c0a98309017a 0x2d43ae80090f7e) (w 0x246b1805101e2 0x27c42b789dc80a3 0x1460288a30816b 0x11647cc40bd856e)) (q (w 0x182065c2f105da 0x38e16d806186aa 0x144004811914b1 0x39e0288a191926) (w 0x2400f813b07ad 0x2f40738051017a 0xd840838a5881cf 0x72449040ef9432))) (q (q (w 0x37c324866b031e 0xa0c11881eb03c2 0x275c00a8af70d82 0x28a41ba87810aea) (w 0x3bc6498009063e 0x37e0288a1901c2 0x3b844648cd1191d 0x25746bd8b771206)) (q (w 0x2f415c80df0042 0x28a44ca805101c2 0x308c1eb402181ce 0x2f40288021003e) (w 0x289a010ca2b0012 0x14415c8ad50f26 0x265401089ab0756 0x8400f8c1a8043))))) (q (q (q (q (w 0x14450c80bd0012 0x1d7452c40219456 0x28c40108051017b 0x182a028c7530043) (w 0x23f444b80df8a3a 0x6d415c86fb0eca 0x1440278d6b1dda 0x1d5c01080090412)) (q (w 0x240108dcf0042 0xf0420740218452 0x1ae4010404f8296 0x3bb41fc40098012) (w 0x172436d8b768043 0xa7c00f83d680a3 0x3be0048a2e81cf 0x244e181af145d))) (q (q (w 0xbc416c831c81e3 0x4163ad82b881eb 0x27ac086c7591f81 0x31ea091c2290233) (w 0x14346bf861b0c1a 0x43c04a8aea8277 0x1ccc3de8e671366 0xbb43e38e62812b)) (q (w 0xb7c2868d7f0c26 0x31d41a7867c827b 0x399c0a982df18f6 0x26545c789c30f8e) (w 0x2b6c00389ab0eba 0x2543b288fd0fce 0x15644fe8573127a 0x38a04ac009145e)))) (q (q (q (w 0x3c41d189ab1d26 0x270c5178adb000e 0x100c1df41458012 0x51442e875d132a) (w 0x10dc13e84c11386 0x544d9847f089a 0x397c7e08573127a 0x25e428680950c92)) (q (w 0x28bc5188123144e 0x2f9401240958012 0x25475a402581b2 0x14c01a8342812b) (w 0x1bec0348eed145e 0x27ac0048123012a 0xa2418f8338812b 0x8a2091c6dd01b3))) (q (q (w 0x2564f58f47012a 0x27e3ad80d9013d 0xae204ac0950451 0x8f403a40c5818a) (w 0x65c01640318062 0x156431d871b098e 0xed427e84891532 0x1e1c08f886f0062)) (q (w 0x1c7c4458ad5152e 0x2b440038db5114a 0x289c56d88e91192 0x23ec5178a2b1462) (w 0x3143b288fd1206 0x25e41f085fb08be 0x2404a810d036a 0x2f42016c2571d6a)))))) (q (q (q (q (q (w 0x1fb40ce40c5971e 0x132c26988350c42 0x58c4a98a970dbe 0x86c5c7888b16ae) (w 0x2b6c47488c915a2 0x23ec3f386fb0dfe 0x16ac2de88fd1206 0x289c46387650b76)) (q (w 0x3ce4399810d036a 0x28bc4bc8a2b1386 0x27ac0048095005a 0x25627c8220805b) (w 0x3d1a06cc75d0571 0xb611489eb005a 0x43628686630e6d 0x2b040818c0f174d))) (q (q (w 0x198c13e8ff1002e 0x35e418b89a8802f 0x10c480b802a8207 0x199400a80b708fe) (w 0x3ec15640b78a1a 0x2a0463d40fb81f2 0x34541d341458f8e 0x21a0aacb870836)) (q (w 0x3112043c54b007a 0x57e5158159802e 0x171407b851d188d 0x223c33f815f1432) (w 0x14c3b288fd15b6 0x270a07bc009145e 0x1d943f380f7018a 0x381a062c009145e)))) (q (q (q (w 0x24341e588dd005e 0x1ab420e85af11aa 0xbe2e6851d19fa 0xa2c02b8d5f1355) (w 0x270c4ae820f02f2 0x331459840578352 0x15c01784b5095a 0x5c28689c31e72)) (q (w 0x27f428e85cd14b2 0x3143248c8d0eb2 0x18a435080530cfe 0xbe0048a2b145e) (w 0x23fc2d381591431 0x15e0048a2b145e 0x15c64680170f25 0x9c04340579456))) (q (q (w 0x55426284d51452 0x2a5c5398a99102a 0x92c58c851d170e 0x9e6b886c70b9a) (w 0x16440e180e907d5 0x30fc01385af019a 0x14742e68d4b0ace 0x243b289c3145e)) (q (w 0x50c7278062804f 0xd7c15683eb0536 0x21e00e817904ce 0x16b456f84871c0d) (w 0x17342b38087004e 0x14342278c470a3a 0x28ac31485250bf6 0x1fac43f889f10aa))))) (q (q (q (q (w 0x24345688b871232 0x244c3f387650c92 0x2451789c314fa 0x1f9c3b28c8d0f26) (w 0x270c79c8a7d1226 0x28c44ae802f00ae 0x244bc802d145e 0x14c3728e32804f)) (q (w 0xea017c6650d42 0x4bc322809101b6 0xc7c08a8543002a 0x27c5794057805a) (w 0x1b6c3c340879886 0x2e542d68a990b9e 0x10743b889db03b6 0x23ec56d8ad11512))) (q (q (w 0x2460048a2f11fa 0x9c5158087188d 0x2b443ad8640810f 0x3241cc409f91f6) (w 0x4d41d2812718b6 0x23343ad882d132a 0x6ec314845f0cbe 0x1d946218009145e)) (q (w 0x27f428e85cd013e 0x245178f391386 0x9c51880870eb2 0x357c037402792f2) (w 0x1be3508053064e 0x2cbc187867d0119 0xd3c2bd893d02a6 0x26ac56d806f0ee6)))) (q (q (q (w 0x323424280a711fa 0x28bc3e3801713ae 0x2a6200bc00912ba 0x14411187f501a6) (w 0x233c47f85b90b6e 0x1dcc1b488fb15a2 0x28bc3b288fd15b6 0x5c3c940518012)) (q (w 0x5e01389791456 0x20c32480570545 0x40c685406f8eca 0x1d645158a590eb2) (w 0x23418e4017802e 0x71419f8d5f1baa 0x39470d40878dca 0x198c286810d0e76))) (q (q (w 0xa2a046c6e50d36 0x1a6c3598739049a 0x207c775815a813f 0x1a6c34c809f0cc6) (w 0x27e35080530dca 0x21c64680a71355 0x14c350895d011a 0x27a043c009145e)) (q (w 0x24517808704a6 0x2361d280fe810f 0x246442a87eb17a2 0x270c0438a7d1226) (w 0x25e43148a2f1456 0x21e0048017004e 0x14a04fc0cf0c25 0x316c01d86a11d26))))))) (q (q (q (q (q (q (w 0x27c2e082e305c2 0x2dc286875b0ae2 0x119c29740a78cca 0x12543ad825f03d2) (w 0xb8401d81ab04fe 0x199405b850d013e 0x27e01683111582 0xc4405bc1c51e51)) (q (w 0xb404f80a6818b 0x245178f39188a 0x5c0438a2b0f26 0x21c200bca31004e) (w 0x33d404880310ba2 0x28a479880e10fe6 0x2b4448188e90e12 0x301a013c00911f6))) (q (q (w 0x26546f9800f0926 0x42c5ca8d270076 0x224c27d8c390ffe 0x1aa46af8a73152e) (w 0xb0a007c7090d42 0x26541db87591a86 0x1c7405d8261172a 0x2a5c44984fb1082)) (q (w 0x23fc3b985ad069e 0x17ec1f08027001e 0x240c474855108be 0x107447d8a8915a2) (w 0x1d9447e8adb114a 0x2d5454c400f9356 0x270c79c81110b5a 0x257400781b31f3e)))) (q (q (q (w 0x1fac077841d114a 0x23ec4838adb15a2 0x5ac3b2855111fa 0x5c38489790522) (w 0x15c0cf893c801f 0x3fa007c00f0cd6 0xe9449388550fd6 0x1d6c4ca8641171e)) (q (w 0x25e431489fd0b9a 0x3bc00787591386 0x1aa42d688fe801f 0x1e4c0078c44804f) (w 0x3b4c0708840801f 0x3cc47a6806506d6 0x2294384802d0a4a 0xa443b288fd15b6))) (q (q (w 0x14245dd40318012 0x12a446f86c505ba 0x23fc3b989c300ee 0x349c05b86a114fa) (w 0x1c240b589ab0622 0x1d9447e8adb114a 0xc400485fb0522 0x5c4bc85250bf6)) (q (w 0xc6077802d001e 0xa443b283231451 0x2da02bc031002e 0x16dc3508a990216) (w 0xd1c1a788c70ee6 0x1e2c28d839b05d2 0x2b6c0338c490496 0x1d9447d8ad111fa))))) (q (q (q (q (w 0x2f8c6758c1b1432 0xc402b8a191356 0x23ec56d8ad1114a 0xa440b5876511fa) (w 0x5c3848979005a 0x2e82018c0ef001e 0x1b5436980a91a26 0x1de3ad80aa80af)) (q (w 0x5c384806f0071 0x189445281f28073 0x2b6c46786890d1a 0xbc4240803911fa) (w 0x17042ea80770662 0x3cc43f98cf50ba6 0x3843ac89fd1452 0x3c07780310e12))) (q (q (w 0xe60048979002e 0x1f9c56d806f01e1 0x1d6401c8921123e 0xc400b870912f2) (w 0x210402b871c8073 0x1d6c7698995026a 0x23fc53e877306d6 0x26ac18880b70d42)) (q (w 0x23a45688a89114a 0x240c47d8adb000e 0x25e4292876511fa 0xc40dd80ef002e) (w 0xe4016800f0bf6 0x3143ad8bfa80af 0x265203bc6a10e16 0x1d6c42a89c3011a)))) (q (q (q (w 0x21e447e891300de 0x25e431480071bbe 0x15c083803101de 0x652037c0170e12) (w 0x8b4118800d05ba 0x14cc46f823303fe 0x349c5938af700aa 0xb40338311018a)) (q (w 0x247c03b400d8012 0x344d5800700de 0xe402b86490526 0x3c00b870912f2) (w 0x28c43c9803101de 0x17046bf400d8ea6 0x29cc1b384b2801f 0x1d9447d8ad102ca))) (q (q (w 0xc63e3813a802f 0x2cbc6bf875d0195 0x514395403985be 0x1565f2815106e6) (w 0x142c02bc20508e1 0xb6a033cf1b0186 0xb6434f82af040a 0x2ddc28d86c7007a)) (q (w 0x22c0d180be80df 0x38c01283c880ef 0xb642e082ae810f 0xce35880328117) (w 0x181c16580a50281 0x2360c981970396 0x2c2c022857900c5 0x1dc4258808d02f6)))))) (q (q (q (q (q (w 0x214c54c82730b6e 0x22f448188c90fd2 0x203c56d8be3120a 0x1ffc4118a75105a) (w 0x2a2468987f9000a 0x23ec5688de10426 0x28bc3b288fd112e 0x8745c940058012)) (q (w 0x4d400283690ee6 0x25e40168525132a 0x23f456d800d144e 0x160048a2f0eca) (w 0x1160198025180d 0x14c5bb85cb00a1 0x28bc51889711452 0x22c03740518012))) (q (q (w 0x188453a87d9007a 0x141098d130c3e 0x39e455b8995026a 0x1440198025008a) (w 0x2a2429d83e10e12 0x25e447e80071356 0x1d9447d8ad11bc2 0x28c4517800d144e)) (q (w 0x15e408940058012 0x1b8467e84b10c0e 0x169c5de852712b2 0x378400283610b8a) (w 0x2b6c56888bd17c6 0x1d9447e88fb120a 0x1c240068a2712f2 0x241f08a2f1462)))) (q (q (q (w 0x3741328076800b 0xa2400a831f021e 0x192472f8647056e 0x34513802d000a) (w 0x39e41a340059432 0x296201ec033004a 0x21c4ca4005800a 0x1c59889ab02e2)) (q (w 0x1160048a2f15b6 0x265432083a50c01 0x2864517891f0eba 0x3c2028c0091386) (w 0x28c40288adb008a 0x25e452c89c31432 0x2451780051e72 0x296456d8050808b))) (q (q (w 0x3ce402285a71662 0x25e450c80051386 0x160048a2f1462 0xbca01cc7c70071) (w 0xf6012803d03f2 0x25c4771800f16ed 0x1c46489ab007a 0x28c43b288fd1206)) (q (w 0xf600487c7145e 0x397c323812315e5 0x25e401c89fd007a 0xf6002800d144e) (w 0x24f2022c7c700cd 0x257459781970022 0x984140828918f6 0xe6c3ae8995008a))))) (q (q (q (q (w 0x289c5bb878b0d8e 0x23ec56889030fd2 0x4ec4eb80550eca 0x1e1416340118f8e) (w 0x322022ca790336 0x11c154863118ae 0x16b407587710082 0x148444b856d1532)) (q (w 0x29d4401882d008a 0x265409a821303e2 0x275c00885d10eba 0x10744d584c70276) (w 0x1c4648ad11512 0x23ec3f38adb10a6 0x25e43b288fd1206 0x28bc518800d144e))) (q (q (w 0x2401e80050f8e 0x4401886468023 0x46002800d144e 0x23fc47e85851761) (w 0x225a018c76516ee 0x1fdc2458589009a 0x1944ed86890b5a 0x14c56d88cf083a)) (q (w 0x247c0078bb48083 0x14c01886470082 0x444b88eed1452 0x28c40068a2712f2) (w 0xf400287c7145e 0x9f416140118012 0x27f4002856313ae 0x87467e40118022)))) (q (q (q (w 0x265407e8de901f2 0x2cc453e84b50eba 0x25e45178adb10a6 0x19fc00889c30e12) (w 0x18ac3c4403d8012 0x1d744ca83a502de 0xf447e891f0eca 0x28c40068a2712f2)) (q (w 0x2451780111386 0x16340268804807b 0x133c40188090916 0x1a245ab8bb50a82) (w 0x24644698ad10fd6 0x14c0788915121a 0xf44b88eed1452 0x3451389790a76))) (q (q (w 0x270c00285fb1462 0x2451780111e72 0x370c2b38142807b 0x22a441186ad003a) (w 0x2b245ab8a750ffe 0x241c56887eb1ab2 0x2cc453e84b511f6 0x138c34c401d95b6)) (q (w 0x26cc00a82010636 0x192432382c30a1a 0x1a8400e8765018e 0x289c4bc8adb14fa) (w 0x28bc5188709001a 0x444e180050bf6 0x2433f803d13fa 0x48403d8910803b)))))))) (q (q (q (q (q (q (q (w 0x173428e86410a96 0xdc27484e305e2 0x26cc00a82010876 0x31c32382c30a1a) (w 0x227447e891f0eca 0x34513802d003a 0x27f400880051462 0x12040984005807a)) (q (w 0x2b4434480b9176a 0x3c448a890d11a6 0x25c47768a2900a6 0x28c4008803d000a) (w 0x345138979145e 0x463aa80058012 0x1b0a00ec0090455 0x54c1b18e67010a))) (q (q (w 0x158c4eb82c30272 0x201c489801d0f62 0x1a402989fd0a3a 0x4400486fb145e) (w 0x1a40068eed006a 0x37c4034011800a 0x444e18a7d1226 0x1a401a8eed00a6)) (q (w 0x25e451780050df6 0x252002c009001a 0x1fdc11e8247110e 0x157c5f182171532) (w 0x240c46488e91bc2 0x47c47e8adb114a 0x29ac47d8ad10f0e 0x460048ad5145e)))) (q (q (q (w 0xbc403082d500ad 0x15444268a98803b 0x229400e8027083a 0x23f400389ab15b6) (w 0x170402f8a290736 0x23ec5688787023e 0x222c56a8a2f14d6 0x289c51581b51462)) (q (w 0x2af400e40358012 0x1c4d5803513fa 0x28a456a839b11fa 0x2b443c385c100be) (w 0x222c5178a6b11f6 0x245138a2b1462 0x6cc0ba82cc803b 0xb640c480fb05d2))) (q (q (w 0xbc4422806105da 0x2d5453e86a9002e 0x4400e89c31f3e 0x17c3c38a290b82) (w 0xb42928a311116 0x23ec5688853036a 0x2b6c45289070fd6 0x29ac47e80071356)) (q (w 0x3451380051456 0x460048a2f12f2 0x45c161401791ea 0x2cf42b1895d13ae) (w 0x2a244ca81351a12 0x9c20e87f711f6 0x1ecc56d88a5036a 0x5c3aa89fd0a3a))))) (q (q (q (q (w 0x145158a6b11fa 0x28bc4bc800d144e 0x1d5c00480110df6 0x1d54008401d8022) (w 0x9b40888184806b 0xa9402d81f500b2 0x147431f804d1a12 0x29f40c6803513fa)) (q (w 0x17ec00e89c31e72 0x1f8454b8827002e 0x1bec013841d0fee 0x23243f588a50022) (w 0x240c4838adb10a6 0x28ac0da8a6b11fa 0x28bc4bc8a27000a 0x251a002c009001a))) (q (q (w 0x244cf400d8012 0x5e00482548023 0x3cc201ac00904e1 0x1411440098012) (w 0xf62e8878a806f 0x26a020c3b70689 0x1161888025065a 0x36a46cf8d5519f9)) (q (w 0x11e56d8ad10fd6 0x1f1c28685e30c31 0x1a143c3404d8296 0x35c453f89a680a3) (w 0x36401b4055948e 0x166114805794b2 0x54c3f885050c35 0x1f1c01b82b915d6)))) (q (q (q (w 0xbdc3de8733127a 0x8a44bc8059006e 0x1660598c06806f 0x2a5c3ed826f0e35) (w 0x17541d7878a80b7 0xde01b8a2a80c7 0x196188832d0075 0x192c3668dad00b5)) (q (w 0x1654001848e80b7 0x231c27d80ed0336 0x16c05485af0e36 0x23a447e888f00be) (w 0x23245dc851f004e 0x29d444688031206 0x84c3ff88911092 0xe3b288fb15a2))) (q (q (w 0x18ec31a81671071 0x2ad403185d30a7e 0x1c462891f0f0e 0x1b3432589ab13fa) (w 0xdc15c82bd01b2 0x1bfc003c00505ea 0x16457b89d680b7 0x54c03282790ac6)) (q (w 0xb449e89fd1452 0xb5c02f80570eba 0xae402d82f7006e 0x68202cc6ff000a) (w 0x1e00282b9000e 0x350a02dc0d90009 0x1cd403a8e7904c2 0x1ec2a5843b088a)))))) (q (q (q (q (q (w 0x150c00a88a5083a 0x275c44f8adb11d2 0x158c490891f1246 0x27f46b885cd0a3a) (w 0x15c2fd802d127a 0x16c36682b9076e 0x1ef417b8059000e 0x68401b864b000a)) (q (w 0x289c4bc80050572 0x12c165400781de 0x46c44b8a890d9e 0x560cb88fd11f6) (w 0x9e2a880271531 0x1e00381050039 0x8a200ec3af0079 0x1ccc0024007800e))) (q (q (w 0x365c002c229000e 0x270a016c901000f 0x1416f832b07be 0x26547788a7e806f) (w 0x135c11f8808807b 0x15045b683a107ca 0xf401b835318da 0x1fac37f85fb0a76)) (q (w 0x1d9447d890715a2 0x6d409e859e806f 0x365c4d5875d006e 0x1fa01bc005005a) (w 0xeac6f5800103e2 0x131c4ca8c77053a 0x14ec5138001803a 0x2b443ae89ab006e)))) (q (q (q (w 0x1d9447e88fb1512 0x16b4368404b9462 0x15e41e8da90b5e 0x2b446f5862b0879) (w 0x15c489890d10be 0xb4c4e18a27132a 0x83c01483df1462 0x3324025859f0046)) (q (w 0x143ae89ab006e 0x3c6c6d181e2806f 0x29240e8814b0906 0x3a0c0ec8b150a16) (w 0x1414480f30626 0x60c0bf81dc8097 0xdc0774057800a 0x6040fe8d10806f))) (q (q (w 0xbb455281e71e1e 0xf4178832b0e1e 0xb7c299852f1356 0xf600288fb15a2) (w 0x1f453a8c870fb1 0x173c66188e10322 0xa7453f8deb151a 0x257c4cb8049027e)) (q (w 0x26ac637801d0002 0x2b44016853b007a 0x1d9447e88fb1512 0x28c43ae80371cbe) (w 0x2f9c39e401d81de 0x13c016c6a100a6 0x140a487c705fe 0x4742dd8046806f))))) (q (q (q (q (w 0x1a9447e88fb120e 0x202201ecad50eca 0x7407340479a26 0x11a024c0050eba) (w 0x2a2460a8cc315e2 0x11e1d5829d15a2 0x15cc2cf801f1279 0x11a027c0050eca)) (q (w 0x23ec5688a890002 0x26544f5804f11fa 0x17ec5138a311356 0x1d7400e853b0092) (w 0x24f404789b28003 0x286400289eb0ae6 0x192472f859f0ad6 0x27ac56a803d1456))) (q (q (w 0x289c51889c31356 0x7407780010ae2 0x365c16140018eba 0x1d9c0028001003b) (w 0x12000c00113fa 0x54c1fa403d83ce 0x147400a4047800a 0x265414e80ae802b)) (q (w 0x38ac26289ab0eaa 0x1dcc1a784090736 0x1bec3b288fd15b6 0x1d5c3d8806900a6) (w 0x1414483130002 0x70400f82b68093 0x43ab80490b3e 0x16241944049800a)))) (q (q (q (w 0x233c1998335112e 0x2864079809c809f 0x2a243b989ab009e 0x23f447d85a715b6) (w 0x1d5c02483c700d6 0x1a477680530df6 0x12651380050002 0xa7c027c757003d)) (q (w 0x14024800107ae 0x2e6c13e83da80b3 0x12400080590eaa 0x142328a188093) (w 0x1a4029879a80b3 0x402488fd15b6 0x1d74161405b8eca 0x4dc1f38fb901ae))) (q (q (w 0xd4c48c87eb0c32 0x14c4d589c31b52 0x1428687af00d2 0x167c2868b8b15c6) (w 0x1ebc02d86491cbe 0x3bc000804900b2 0x13e02780048093 0xb0a02dc0491455)) (q (w 0xa7400a40638eaa 0xf7c4ca89fd12ba 0x1bec3aa800515ee 0x6d43b2805b1356) (w 0x289c00080490eae 0x1d5460189fc802b 0x400a8007127a 0xb3c3ab8000802b))))))) (q (q (q (q (q (q (w 0x560248015036a 0x13e000804f00c5 0x13c00a816d0001 0x2b6c29c8f86809f) (w 0x6d4027876511fa 0x5402480010df6 0x563ac800181de 0x144d483171981)) (q (w 0x52c17186148093 0x1c4015404f8f8e 0x1d6400e405b800a 0x3f0a000c0050002) (w 0x12000c001002a 0x2bdc1ef401587be 0x1407381cd000a 0x30bc00f80b0803b))) (q (q (w 0x14000875d003a 0xbf44ae401d94b2 0xe400e4067927a 0x1be1088ac48073) (w 0x1c60028153037e 0x2bfc0a5821107bd 0x15c02581e31c6e 0x1c414487c71992)) (q (w 0xbac49a404b800a 0x3c0284075931a 0x26a4026802d0d8e 0x3aa414487c70a1a) (w 0x1c4545804b00ea 0x416b875d0072 0x1bc208400f803a 0x30404981570502)))) (q (q (q (w 0x30bc00f81530036 0x416b800f0eba 0x3e002801d0f8e 0x4c016c0f307b5) (w 0xe6002801d001e 0xe45cd80990009 0x2faa025c00f003a 0x3a0c6608e3704ba)) (q (w 0x3bf2026c005158a 0xe602580010072 0x3cc1ed827d0039 0x3e002801d001e) (w 0x3c01c80670001 0xbec000400f81de 0x8c14281e2803b 0x79c66481a502fe))) (q (q (w 0x201cc0051b2e 0x12e002800f06da 0x12c05e80d707b5 0x3c00e80050eba) (w 0xafc17c8954803b 0x2025ce710ab2 0x76007801d0d92 0x23a028c5ef0001)) (q (w 0x1be00289b30ce2 0x3e007801d00a1 0x1d64007401d8eb6 0x44175800c80a3) (w 0x4658e8054801b 0x40ea02ac05102b9 0x142c5e78ac10266 0x199457581bf158a))))) (q (q (q (q (w 0x1c600287c70512 0x2b043b98011009d 0x1244d4834f0d8e 0x52c1084011805e) (w 0x49439f8ac1009a 0x2a2c00680110032 0xa2402a87c700e2 0x3c00082d70cca)) (q (w 0x360028051003a 0x30bc00f802d00a9 0x14400e8001001a 0x400e85ef000a) (w 0x1d746cb83da801b 0x74a007c0050026 0x8d400780190592 0xb5c61880290046))) (q (q (w 0x1400683df0002 0x36007893d1e4a 0x3e00080071df9 0x4c75a4011801a) (w 0x477e801d93d6 0x360028011001a 0xb600780118eb6 0x4c1ed87590019)) (q (w 0x4477e8005005a 0x1c033400d8002 0x3ad2008c00d0002 0x27ac3b389fd036e) (w 0x403380050022 0x1c72a400d801a 0xbec000800d0bde 0x1d5c006c001001a)))) (q (q (q (w 0x32007c00f0023 0x14009800f02da 0x3e00080111dfa 0x3400087570a31) (w 0x442f7400d801e 0xf5a000c001001a 0xc541b78013037e 0x3600280011846)) (q (w 0x11c33e809302ad 0xf5c1ed81530f8e 0x140008c2306de 0x4a452c400f8036) (w 0x4006801f0eba 0x36006800f000a 0x140008c230039 0x10240e38040801f))) (q (q (w 0x1418a836f076e 0x4611801701ce 0x46002800d001e 0x3c094801f1d69) (w 0x308c4f580050002 0x4600280010022 0x101c03681470015 0x33ec6ec81c70576)) (q (w 0xdbc37d8ad9077a 0x3c0088005062a 0x12005c001001a 0x1bc7e0400d872e) (w 0x3e0028d9713d6 0x1e2008c2df05e1 0x94179806505aa 0x3200bc0050027)))))) (q (q (q (q (q (w 0x365c63e400f801e 0x2732007c00f000a 0x35544f583650752 0x3bb46a787730dbe) (w 0x3814000804500a6 0x23ec56d88c915a2 0x397c1e388fd1206 0x12c15f875b0432)) (q (w 0x34007800b0eba 0x4c790401b800e 0x4e0008e5f000a 0x4c3ac80071f85) (w 0x3c00d8a310016 0xde402d4013801a 0x1455c8443045e 0x22200dc0011caa))) (q (q (w 0x32b46d887f90542 0x2e1c10984c7074a 0x257451389951536 0x14ec5688a891386) (w 0x2841e38fc311f6 0x46400ec00b0de2 0x4c00d80071462 0x3bc0038c7d001e)) (q (w 0x14c29c806a8027 0x1bec005800f0de2 0x1c3a980690eae 0x12007c0ef0026) (w 0xc0400240138632 0x7e18980048037 0x12016c1830009 0xac4002402f8302)))) (q (q (q (w 0x11e1b78004808b 0x12024c3770009 0x1cc002404b856a 0x13e45c8004809b) (w 0x12028cc310009 0xacc00240559b0e 0x19604b800480b7 0x12033cccf0009)) (q (w 0x10c002406b97e6 0x1b644080048087 0x12037ccc90009 0x3d64002407183be) (w 0x1d6056800480e7 0x1203bcf030009 0x174002407999f6 0x1ee0c3800480bb))) (q (q (w 0x1203ec1d90009 0x1a5c002407f83a6 0x161a68004810b 0x21e009802d1c61) (w 0x8407a802f08d1 0x3e0448188c9010e 0xd1476482511386 0x154015803b03ee)) (q (w 0x53c2a384b709b6 0x4418886150c22 0x2c01a82df0002 0x1d7437d8995036a) (w 0x23fa008c00f001a 0x1d6400840218bd6 0x1c401682148023 0x1ac025805b1be6))))) (q (q (q (q (w 0x9a009c0130012 0x375400980b51b5a 0x87c5c387890d8e 0x23ec4638ad1069e) (w 0xe947c082e5023a 0x6d4006800b1386 0x265400080090d42 0x3c4f585ab0eba)) (q (w 0x1d545188011000e 0x2400e84188013 0x263ae8011000e 0x27ac4ca85ab0041) (w 0x2400781b50016 0x1d6400880070eba 0x2b52004c9eb1f82 0xd244fe400b874a))) (q (q (w 0x3bc0038008801b 0x15451080e2800f 0x422004c033004a 0x540158347009a) (w 0x19c019802500aa 0x3e0008007002e 0x2904030842f1841 0x1b403d8005067a)) (q (w 0x11c00f805d002a 0x14c0078a2a8023 0x1f460881e8801f 0x4b422685090032) (w 0x10bc24b84270372 0x1ec002875d14ca 0x7c144805d002a 0x40338007008e)))) (q (q (q (w 0x17441d9878a8027 0x33f40378c18802f 0x26541d2811d1b3e 0x241c3f580530cfe) (w 0x1d9403389c31462 0x4c00080530eba 0x13a00cc0530d42 0x2afc7528037175a)) (q (w 0x125c01f84270476 0x5403d8005085e 0x11c00f828900ba 0x403386a1000e) (w 0xe44eb400580a6 0x6400d89fd0ac6 0x28242b389488037 0x64002801b001a))) (q (q (w 0x1c3b288fb15a2 0x1d74080400d801e 0xbea007c0070026 0x1c006800f000a) (w 0x1651580530d42 0x14c00280691455 0x15441b08002800b 0xe941d989c30022)) (q (w 0x3bf4518888b15aa 0x43ae8755132a 0x14c35081bb000e 0x1451386ab0e12) (w 0x52001c0070586 0x4002c05d00fe 0x2e1c5ab85dc801b 0x289c51889c3098e))))))))) (q (q (q (q (q (w 0x2b442d685af0ee6 0x23f447d88ff15b6 0x1d740048f2d0202 0x3400180070002) (w 0x270c06a8a288013 0x23ec5688a270dfe 0x34003875d1e5a 0x3bc417d8030801f)) (q (w 0x3bb40038a311452 0xc0068009001e 0x28c400589c28007 0x3bf40028a2b144e) (w 0x1c000875d132a 0x17c51440038006 0x165158a271462 0x20a001c7550005))) (q (q (w 0xe0018009800e 0x2e4f580071f7d 0x81403c40038006 0x3600080e30772) (w 0xf401581ff01a1 0x1d45f3400f80fe 0x2f940078c27040e 0x42978533009a)) (q (w 0x1046ec80768023 0x1140954013808e 0x3c234820714ca 0x1d740a685330a5e) (w 0x4001806f17ca 0x3e00580090022 0x14cc30a83111c79 0x42bc8a1905be)))) (q (q (q (w 0x3401a8007127a 0x1c49e8f25001e 0x36003893d0102 0x222c0cb857b0441) (w 0x84c3f1888912ba 0x24f45138017098e 0x2b4448188c9132a 0x30bc1e3853b11f6)) (q (w 0xc00380010026 0x204518800f001a 0x3c7a006c007127a 0x9dc09583450086) (w 0x1d74014804903fe 0x15ec4eb806f0046 0x34003893d0002 0x1c49e80810006))) (q (q (w 0x36003893d1e4a 0x164161813d0145 0x4f45cd400f800e 0x3c003829f0a1e) (w 0x28a47788030801f 0xc003875d185e 0x3c0068eed00a6 0x1400382c31462)) (q (w 0x1c0314003801a 0x1d6400440038006 0xe0778003000b 0x7c028806d0045) (w 0xc72f80010b3e 0x124042812a800f 0x194039800103f6 0x195c01180570052))))) (q (w 0x1d7402c850d00de 0x397c0da86490002 0x2400380030b3e 0x412080588003) (w 0x167c72f81b50c92 0x8a4002800b0006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h110 h114 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,Z4127,Z1041,Z1041⟩,Z1628,(R u44 Z2442 44)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,Z1198,Z1852,Z2703⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2042,Z2854⟩,⟨⟨Z876,Z4060,Z876,Z876⟩,Z1518,(R u44 Z2249 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1086 70),Z4144,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z527,Z3724,Z527,Z527⟩,(R u57 Z1232 57),Z1895,Z2753⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u57 Z2083 57),Z2891⟩,⟨⟨(R Z924 u3 3),Z4076,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1538,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3257⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4160,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,(R u123 Z2629 123)⟩,⟨⟨(R Z578 u108 108),Z3765,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1330,(R u70 Z1950 70),(R Z2802 u114 114)⟩,⟨⟨(R Z760 u8 8),Z4027,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1462,(R u44 Z2177 44),Z2911⟩,⟨⟨Z962,Z4094,Z962,Z962⟩,Z1566,Z2382,Z3307⟩⟩,⟨⟨⟨Z440,Z3577,Z440,Z440⟩,Z1163,(R u44 Z1804 44),Z2678⟩,⟨⟨Z625,Z3824,Z625,Z625⟩,Z1380,(R u71 Z1994 71),Z2824⟩,⟨⟨(R u1 Z802 1),Z4044,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u44 Z2230 44),Z3052⟩,⟨⟨Z998,Z4111,Z998,Z998⟩,Z1587,Z2413,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4131,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,Z2469⟩,⟨⟨(R Z496 u3 3),Z3651,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1207,Z1863,(R Z2721 u61 61)⟩,⟨⟨(R Z682 u110 110),Z3866,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1407,Z2049,Z2859⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4064,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1523,Z2281,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3483,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),(R (R Z4148 u50 50) u114 114),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1716 u2 2) u50 50),Z2594⟩,⟨⟨(R u44 Z542 44),Z3733,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1293 u58 58),Z1905,Z2767⟩,⟨⟨(R u71 Z723 71),Z4015,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,Z2124,Z2898⟩,⟨⟨Z929,Z4082,Z929,Z929⟩,Z1544,Z2333,Z3293⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4164,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1769 u3 3),Z2647⟩,⟨⟨Z596,Z3789,Z596,Z596⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2807⟩,⟨⟨Z772,Z4031,Z772,Z772⟩,(R Z1478 u125 125),Z2188,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z974,Z4098,Z974,Z974⟩,Z1571,Z2390,Z3311⟩⟩,⟨⟨⟨Z454,Z3593,Z454,Z454⟩,Z1176,Z1831,Z2682⟩,⟨⟨(R u6 Z635 6),Z3829,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,(R u71 Z2002 71),Z2835⟩,⟨⟨(R u1 Z811 1),Z4048,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u44 Z2234 44),(R u123 Z3085 123)⟩,⟨⟨Z1002,Z4115,Z1002,Z1002⟩,(R Z1612 u64 64),Z2419,Z3335⟩⟩⟩,⟨⟨⟨⟨Z161,Z3415,Z161,Z161⟩,⟨(R u6 Z1063 6),Z4135,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,(R Z1214 u72 72),Z1880,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R Z2060 u72 72),Z2871⟩,⟨⟨Z900,Z4068,Z900,Z900⟩,Z1529,(R Z2299 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3495,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),(R (R Z4152 u50 50) u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,Z2610⟩,⟨⟨Z558,Z3746,Z558,Z558⟩,Z1312,(R u6 Z1921 6),Z2782⟩,⟨⟨(R u71 Z730 71),Z4019,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R (R (R Z2165 u105 105) u108 108) u110 110),Z2903⟩,⟨⟨Z942,Z4086,Z942,Z942⟩,Z1552,Z2340,Z3299⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3563,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z1777,Z2655⟩,⟨⟨(R Z604 u5 5),Z3805,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u7 Z1974 7),Z2813⟩,⟨⟨Z781,Z4035,Z781,Z781⟩,Z1482,(R u123 Z2216 123),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z981,Z4102,Z981,Z981⟩,Z1576,Z2398,Z3315⟩⟩,⟨⟨⟨Z463,Z3610,Z463,Z463⟩,(R Z1186 u8 8),Z1841,Z2692⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,Z2011,Z2839⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R u44 Z2238 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1022,Z4119,Z1022,Z1022⟩,Z1618,Z2424,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3427,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1071 6),(R (R Z4140 u50 50) u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),(R Z2486 u108 108)⟩,⟨⟨(R Z522 u67 67),Z3708,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1225 57),Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R u57 Z2072 57),(R Z2883 u64 64)⟩,⟨⟨Z913,Z4072,Z913,Z913⟩,Z1533,Z2317,Z3247⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4156,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1745 u66 66) u114 114),(R Z2618 u59 59)⟩,⟨⟨Z570,Z3757,Z570,Z570⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2793⟩,⟨⟨Z745,Z4023,Z745,Z745⟩,(R Z1451 u61 61),(R (R (R Z2169 u108 108) u110 110) u122 122),Z2907⟩,⟨⟨(R Z950 u67 67),Z4090,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1562,Z2345,Z3303⟩⟩,⟨⟨⟨Z424,Z3570,Z424,Z424⟩,(R u71 Z1153 71),(R Z1795 u67 67),Z2665⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,Z1376,Z1979,Z2819⟩,⟨⟨(R Z789 u72 72),Z4039,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1488,(R u44 Z2226 44),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z994,Z4107,Z994,Z994⟩,Z1583,Z2409,Z3319⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3615,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1191,Z1848,(R Z2696 u114 114)⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,Z2028,Z2845⟩,⟨⟨Z856,(R (R Z4056 u50 50) u114 114),Z856,Z856⟩,Z1513,(R u44 Z2242 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z1034,Z4123,Z1034,Z1034⟩,Z1623,Z2434,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1043,Z4128,Z1043,Z1043⟩,Z1629,(R u44 Z2446 44)⟩,⟨⟨Z490,Z3635,Z490,Z490⟩,Z1200,Z1857,Z2707⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,Z2043,Z2855⟩,⟨⟨Z882,Z4061,Z882,Z882⟩,Z1519,Z2276,Z3211⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3469,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1089 70),Z4145,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z528,Z3725,Z528,Z528⟩,Z1269,(R Z1900 u69 69),Z2755⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,Z2086,Z2892⟩,⟨⟨Z925,Z4077,Z925,Z925⟩,Z1540,(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4161,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,Z2639⟩,⟨⟨(R Z579 u108 108),Z3784,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1333,(R Z1952 u110 110),(R Z2804 u114 114)⟩,⟨⟨(R Z761 u8 8),Z4028,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1468,Z2181,(R u57 Z2926 57)⟩,⟨⟨Z964,(R (R Z4095 u50 50) u114 114),Z964,Z964⟩,Z1567,Z2383,Z3308⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3579,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1168,(R u44 Z1817 44),Z2679⟩,⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u71 Z1997 71),Z2829⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u44 Z2231 44),(R u44 Z3072 44)⟩,⟨⟨Z999,Z4112,Z999,Z999⟩,Z1598,Z2415,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4132,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,Z2470⟩,⟨⟨Z501,Z3661,Z501,Z501⟩,(R Z1210 u72 72),Z1869,(R Z2722 u61 61)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1408,Z2051,Z2860⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4065,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1525,Z2283,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3488,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1097 70),(R (R Z4149 u50 50) u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2601⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,(R Z1294 u58 58),(R u6 Z1914 6),Z2768⟩,⟨⟨(R u71 Z726 71),Z4016,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1424,(R u44 Z2130 44),Z2899⟩,⟨⟨Z931,(R (R Z4083 u50 50) u114 114),Z931,Z931⟩,Z1547,Z2335,Z3294⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3546,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2652⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2808⟩,⟨⟨Z775,Z4032,Z775,Z775⟩,(R (R Z1479 u89 89) u125 125),(R Z2196 u59 59),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z976,Z4099,Z976,Z976⟩,Z1572,Z2392,Z3312⟩⟩,⟨⟨⟨Z457,Z3596,Z457,Z457⟩,Z1178,Z1832,Z2683⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R u71 Z2003 71),Z2836⟩,⟨⟨Z814,Z4049,Z814,Z814⟩,Z1500,(R u44 Z2235 44),(R u123 Z3087 123)⟩,⟨⟨Z1003,(R (R Z4116 u50 50) u114 114),Z1003,Z1003⟩,(R Z1613 u64 64),Z2420,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3417,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1065 6),Z4136,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,(R Z1215 u72 72),Z1881,Z2729⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R Z2061 u72 72),Z2875⟩,⟨⟨Z902,Z4069,Z902,Z902⟩,Z1530,(R Z2300 u61 61),(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3498,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1103 70),Z4153,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1742 u66 66) u114 114),Z2613⟩,⟨⟨Z564,Z3749,Z564,Z564⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1924 6),Z2783⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z2904⟩,⟨⟨(R Z947 u67 67),Z4087,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1553,Z2341,Z3300⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3564,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1778,Z2656⟩,⟨⟨Z609,Z3806,Z609,Z609⟩,(R u123 Z1368 123),(R u7 Z1976 7),Z2814⟩,⟨⟨Z784,Z4036,Z784,Z784⟩,Z1485,(R (R Z2218 u105 105) u108 108),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z984,Z4103,Z984,Z984⟩,Z1579,Z2399,Z3316⟩⟩,⟨⟨⟨Z466,Z3611,Z466,Z466⟩,(R Z1187 u8 8),Z1844,Z2693⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,Z2017,Z2840⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4053,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,(R u44 Z2239 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,Z2430,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3441,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1073 6),Z4141,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R Z524 u67 67),Z3710,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1226 57),Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R u57 Z2074 57),(R Z2884 u64 64)⟩,⟨⟨Z916,Z4073,Z916,Z916⟩,Z1534,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3510,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R Z2619 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3758,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1321 u122 122),(R u70 Z1941 70),Z2794⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,(R Z1453 u61 61),Z2170,Z2908⟩,⟨⟨Z951,Z4091,Z951,Z951⟩,Z1563,Z2346,Z3304⟩⟩,⟨⟨⟨Z431,Z3572,Z431,Z431⟩,(R u71 Z1155 71),(R Z1797 u67 67),Z2666⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,Z1377,(R u71 Z1988 71),Z2820⟩,⟨⟨(R Z790 u72 72),Z4040,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1490,(R u44 Z2227 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z995,Z4108,Z995,Z995⟩,Z1584,Z2410,Z3320⟩⟩,⟨⟨⟨Z474,Z3616,Z474,Z474⟩,Z1193,(R Z1849 u108 108),(R Z2697 u114 114)⟩,⟨⟨(R u6 Z653 6),Z3858,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,(R Z2033 u8 8),Z2846⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4057,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1514,(R u44 Z2243 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z1035,Z4124,Z1035,Z1035⟩,Z1625,Z2435,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1045,Z4129,Z1045,Z1045⟩,Z1633,(R u44 Z2448 44)⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,Z1202,Z1858,Z2712⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,Z2045,Z2857⟩,⟨⟨(R Z892 u66 66),Z4062,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1520,Z2278,Z3231⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4146,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨(R u44 Z536 44),Z3729,(R u44 Z536 44),(R u44 Z536 44)⟩,(R Z1291 u58 58),(R Z1901 u69 69),Z2761⟩,⟨⟨(R u71 Z720 71),Z3885,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2117,Z2896⟩,⟨⟨Z926,Z4079,Z926,Z926⟩,Z1541,Z2331,Z3291⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4162,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,(R u123 Z2640 123)⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,Z1336,Z1958,(R Z2805 u114 114)⟩,⟨⟨Z769,Z4029,Z769,Z769⟩,(R (R Z1476 u89 89) u125 125),Z2183,(R u57 Z2927 57)⟩,⟨⟨Z966,Z4096,Z966,Z966⟩,Z1569,Z2385,Z3309⟩⟩,⟨⟨⟨Z450,Z3589,Z450,Z450⟩,Z1170,Z1828,Z2680⟩,⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,(R u71 Z1999 71),Z2833⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u44 Z2232 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4113,Z1000,Z1000⟩,(R Z1609 u64 64),Z2416,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1055 u69 69),(R (R Z4133 u50 50) u114 114),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1637,Z2471⟩,⟨⟨Z503,Z3663,Z503,Z503⟩,(R Z1212 u72 72),(R Z1874 u5 5),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3873,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2054,Z2863⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4066,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1526,Z2287,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3489,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),(R (R Z4150 u50 50) u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2606⟩,⟨⟨Z555,Z3737,Z555,Z555⟩,(R Z1295 u58 58),(R u6 Z1915 6),(R Z2776 u50 50)⟩,⟨⟨(R u71 Z727 71),Z4017,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1425,(R Z2142 u58 58),Z2900⟩,⟨⟨Z935,Z4084,Z935,Z935⟩,Z1549,Z2337,Z3296⟩⟩,⟨⟨⟨Z391,Z3550,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2653⟩,⟨⟨(R Z601 u5 5),Z3794,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1347 u59 59),(R u7 Z1971 7),Z2811⟩,⟨⟨Z777,Z4033,Z777,Z777⟩,(R (R Z1480 u89 89) u125 125),(R u123 Z2213 123),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z978,Z4100,Z978,Z978⟩,Z1573,Z2394,Z3313⟩⟩,⟨⟨⟨Z459,Z3602,Z459,Z459⟩,Z1181,Z1837,Z2690⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,(R u71 Z2004 71),Z2837⟩,⟨⟨(R u65 Z821 65),Z4050,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R u44 Z2236 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z1004,Z4117,Z1004,Z1004⟩,Z1616,Z2421,Z3341⟩⟩⟩,⟨⟨⟨⟨Z187,Z3424,Z187,Z187⟩,⟨(R u6 Z1067 6),Z4137,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,(R u57 Z1220 57),Z1883,Z2736⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R u57 Z2067 57),(R Z2880 u64 64)⟩,⟨⟨Z905,(R (R Z4070 u50 50) u114 114),Z905,Z905⟩,Z1531,(R Z2301 u61 61),(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4154,Z1105,Z1105⟩,(R (R Z1743 u66 66) u114 114),(R Z2615 u59 59)⟩,⟨⟨Z565,Z3752,Z565,Z565⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1925 6),Z2787⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1430,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2905⟩,⟨⟨(R Z948 u67 67),Z4088,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1555,Z2342,Z3301⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3566,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1150 71),Z1780,Z2657⟩,⟨⟨Z610,Z3810,Z610,Z610⟩,(R Z1369 u89 89),(R u7 Z1977 7),Z2815⟩,⟨⟨(R Z786 u72 72),Z4037,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1486,(R u44 Z2224 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z986,Z4105,Z986,Z986⟩,Z1581,Z2401,Z3317⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3613,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1189 u8 8),(R Z1846 u108 108),(R Z2694 u114 114)⟩,⟨⟨(R u6 Z648 6),Z3840,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,Z2019,Z2841⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,Z1511,(R u44 Z2240 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1027 u5 5),Z4121,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,Z2432,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3443,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1658 1),(R u57 Z2499 57)⟩,⟨⟨(R Z525 u67 67),Z3718,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1229 57),Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R u57 Z2076 57),(R Z2885 u64 64)⟩,⟨⟨(R Z919 u3 3),Z4074,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1535,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z368,Z3512,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4158,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,(R Z2620 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3762,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,(R u70 Z1944 70),(R Z2800 u114 114)⟩,⟨⟨Z755,(R (R Z4025 u50 50) u114 114),Z755,Z755⟩,(R Z1454 u61 61),(R u44 Z2174 44),Z2909⟩,⟨⟨Z952,Z4092,Z952,Z952⟩,Z1564,Z2348,Z3305⟩⟩,⟨⟨⟨Z433,Z3574,Z433,Z433⟩,(R u71 Z1156 71),(R Z1798 u67 67),Z2667⟩,⟨⟨Z619,Z3818,Z619,Z619⟩,Z1378,(R u71 Z1991 71),Z2821⟩,⟨⟨(R u1 Z795 1),(R (R Z4041 u50 50) u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R u44 Z2228 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z996,Z4109,Z996,Z996⟩,Z1585,Z2411,Z3321⟩⟩,⟨⟨⟨Z477,Z3619,Z477,Z477⟩,Z1194,(R Z1850 u108 108),(R Z2699 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R Z2034 u8 8),Z2847⟩,⟨⟨Z872,Z4058,Z872,Z872⟩,Z1516,(R u44 Z2247 44),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z1037,(R (R Z4125 u50 50) u114 114),Z1037,Z1037⟩,Z1626,(R u44 Z2436 44),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3388,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1048,Z4130,Z1048,Z1048⟩,Z1634,(R Z2459 u64 64)⟩,⟨⟨(R Z495 u3 3),Z3645,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1204,Z1860,Z2713⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2048,Z2858⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4063,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1522,Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),(R (R Z4147 u50 50) u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2511 u50 50)⟩,⟨⟨(R u44 Z540 44),Z3730,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),(R Z1902 u69 69),Z2762⟩,⟨⟨(R u71 Z721 71),Z3886,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,(R u44 Z2121 44),Z2897⟩,⟨⟨Z928,Z4080,Z928,Z928⟩,Z1543,Z2332,Z3292⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1768 u3 3),(R Z2643 u113 113)⟩,⟨⟨Z590,Z3787,Z590,Z590⟩,(R Z1344 u59 59),(R u7 Z1965 7),Z2806⟩,⟨⟨Z771,Z4030,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),Z2185,(R u57 Z2928 57)⟩,⟨⟨Z973,Z4097,Z973,Z973⟩,Z1570,Z2388,Z3310⟩⟩,⟨⟨⟨Z451,Z3591,Z451,Z451⟩,Z1174,Z1829,Z2681⟩,⟨⟨(R Z631 u69 69),Z3828,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1383,(R u71 Z2000 71),Z2834⟩,⟨⟨(R u1 Z808 1),Z4047,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R u44 Z2233 44),(R u123 Z3083 123)⟩,⟨⟨Z1001,Z4114,Z1001,Z1001⟩,(R Z1610 u64 64),Z2418,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3413,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1057,Z4134,Z1057,Z1057⟩,Z1638,Z2481⟩,⟨⟨Z504,Z3684,Z504,Z504⟩,(R Z1213 u72 72),(R Z1875 u5 5),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R Z2059 u72 72),Z2865⟩,⟨⟨Z898,Z4067,Z898,Z898⟩,Z1528,(R Z2297 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3491,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),(R (R Z4151 u50 50) u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2607⟩,⟨⟨Z556,Z3739,Z556,Z556⟩,Z1307,(R u6 Z1920 6),Z2781⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1426,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z2902⟩,⟨⟨Z937,Z4085,Z937,Z937⟩,Z1550,Z2339,Z3298⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3551,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2654⟩,⟨⟨(R Z602 u5 5),Z3803,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1348 u59 59),(R u7 Z1973 7),Z2812⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,Z1481,(R u123 Z2215 123),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z979,Z4101,Z979,Z979⟩,Z1575,Z2396,Z3314⟩⟩,⟨⟨⟨Z460,Z3608,Z460,Z460⟩,(R Z1184 u8 8),Z1838,Z2691⟩,⟨⟨(R u6 Z642 6),Z3835,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,Z2005,Z2838⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u44 Z2237 44),Z3158⟩,⟨⟨Z1009,Z4118,Z1009,Z1009⟩,Z1617,Z2422,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3425,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1069 6),Z4139,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),(R Z2485 u110 110)⟩,⟨⟨(R Z521 u67 67),Z3703,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1223 57),Z1884,Z2742⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u57 Z2070 57),(R Z2881 u64 64)⟩,⟨⟨Z907,Z4071,Z907,Z907⟩,Z1532,(R Z2302 u61 61),Z3245⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4155,Z1110,Z1110⟩,(R (R Z1744 u66 66) u114 114),(R Z2616 u59 59)⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2788⟩,⟨⟨Z739,Z4022,Z739,Z739⟩,(R Z1450 u61 61),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2906⟩,⟨⟨(R Z949 u67 67),Z4089,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1561,Z2343,Z3302⟩⟩,⟨⟨⟨Z421,Z3568,Z421,Z421⟩,(R u71 Z1152 71),Z1783,Z2664⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,Z1375,(R u7 Z1978 7),Z2817⟩,⟨⟨(R Z787 u72 72),Z4038,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1487,(R u44 Z2225 44),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z990,(R (R Z4106 u50 50) u114 114),Z990,Z990⟩,Z1582,Z2404,Z3318⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3614,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1190,(R Z1847 u108 108),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z650 6),Z3841,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2025,Z2844⟩,⟨⟨Z847,Z4055,Z847,Z847⟩,Z1512,(R u44 Z2241 44),Z3199⟩,⟨⟨Z1032,Z4122,Z1032,Z1032⟩,Z1622,Z2433,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3445,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1077 6),Z4143,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),(R u57 Z2502 57)⟩,⟨⟨(R Z526 u67 67),Z3719,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1231 57),Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u57 Z2081 57),Z2890⟩,⟨⟨(R Z921 u3 3),Z4075,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1537,(R (R Z2326 u110 110) u125 125),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4159,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,(R u123 Z2625 123)⟩,⟨⟨(R Z577 u108 108),Z3763,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1327,(R u70 Z1947 70),(R Z2801 u114 114)⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,Z1457,(R u44 Z2175 44),Z2910⟩,⟨⟨Z956,Z4093,Z956,Z956⟩,Z1565,Z2351,Z3306⟩⟩,⟨⟨⟨Z437,Z3575,Z437,Z437⟩,Z1158,Z1799,(R Z2670 u50 50)⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,Z1379,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,(R u44 Z2229 44),(R u123 Z3050 123)⟩,⟨⟨Z997,Z4110,Z997,Z997⟩,Z1586,Z2412,Z3323⟩⟩,⟨⟨⟨Z480,Z3620,Z480,Z480⟩,Z1196,(R Z1851 u108 108),Z2700⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,Z2038,Z2853⟩,⟨⟨Z873,Z4059,Z873,Z873⟩,Z1517,(R u44 Z2248 44),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z1039,Z4126,Z1039,Z1039⟩,Z1627,(R u44 Z2440 44),Z3382⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
