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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (lf 11611234469) (lf 116561924366530) (lf 1925227)) (node (node (lf 87421443301523) (lf 105564391079976) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 7449731147) (lf 1974385)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 5839069209) (lf 1153061708313116862)) (node (lf 30239724216359) (lf 69823216705591) (lf 140202833862815) (lf 3195173))) (node (node (node (lf 147339658756124) (lf 3391859) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 118211393151171) (lf 68726792478797)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947558) (lf 62128917192783) (lf 141303419117745)) (node (node (lf 8191210140627843104918) (lf 128657088397396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 1558297154224209946) (lf 141303419248833)) (node (lf 1035927981531652258) (lf 140200551866551) (lf 141302345490593) (lf 3391797))) (node (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 1663051) (lf 1135039063399170220)) (node (node (lf 120407194837147) (lf 119858981978166) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 6107603027) (lf 2089175)) (node (node (lf 123708011454617) (lf 126458467762266) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 16980386005) (lf 3547567)) (node (lf 101716705222793) (lf 141300197744829) (lf 13208364209916567371846) (lf 3408193))) (node (node (node (lf 117110136283283) (lf 102264782405656) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 7315529805) (lf 132507192090855)) (node (node (lf 4093878293) (lf 128655343566906) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 6376054855) (lf 208915598770236)) (node (node (lf 93469629776035) (lf 2080894) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 69825498701903) (lf 3522835)) (node (lf 129204227498147) (lf 5033730115) (lf 57731273269289) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 56630151028807) (lf 13355938164705535475786)) (node (node (lf 118208171548823) (lf 119858042454056) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608667668) (lf 14027448523) (lf 13577312605488510992432)) (node (node (lf 6375596055) (lf 1638472) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433495704) (lf 6510256153) (lf 141304358904033)) (node (lf 56628540203047) (lf 69823216672799) (lf 140202699612367) (lf 3227943))) (node (node (node (lf 13691617436) (lf 3539315) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 128106595147973) (lf 13429734148749316948012)) (node (node (lf 720660063086346376) (lf 1474612) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579116744491030) (lf 12396716465226540220488) (lf 9445818464107209818288)) (node (node (lf 53330676293661) (lf 139652204838996) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 14698504347) (lf 9482770506746634698944)) (node (lf 31339370061861) (lf 140200551833759) (lf 141302345375905) (lf 3424567))) (node (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 12175328513094859710530) (lf 69826572574823)) (node (node (lf 120407194820755) (lf 128655075131446) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 5839151171) (lf 1761463)) (node (node (lf 1008911880453079192) (lf 1835104) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557187757) (lf 16980287693) (lf 3178765)) (node (lf 8560081976655523119240) (lf 141300197744801) (lf 13208364209366475784230) (lf 3195205))) (node (node (node (lf 117110136348821) (lf 117657945423896) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912544936) (lf 1679563) (lf 132507192058063)) (node (node (lf 1286299) (lf 139650460008506) (lf 1286299) (lf 1286299)) (lf 106115288719513) (lf 52232641372183) (lf 16980484285)) (node (node (lf 1315075283132653602) (lf 138553901154406) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 9298023808194401697964) (lf 69825364451359) (lf 3211543)) (node (lf 129205167022243) (lf 6644392003) (lf 132506789404873) (lf 3440987)))) (node (node (node (node (lf 145140366901257) (lf 3285391) (lf 145140366901257) (lf 145140366901257)) (lf 15906349229) (lf 12027664488512367419458) (lf 131407411765419)) (node (node (lf 819742003801809042) (lf 128654135607336) (lf 819742003801809042) (lf 819742003801809042)) (lf 101167217803412) (lf 13893198023) (lf 141303419363561)) (node (node (lf 12819112095) (lf 136352864600136) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 8120967241) (lf 141304224751841)) (node (lf 96218610196643) (lf 106115691405471) (lf 9371954918370892693662) (lf 3162411))) (node (node (node (lf 148439304618014) (lf 3424633) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 128106595131529) (lf 139104127639757)) (node (node (lf 828750302635262088) (lf 136351522422836) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819292327) (lf 132506252353743) (lf 811059)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860085) (lf 16980386011) (lf 3195139)) (node (lf 89464347790445215167578120) (lf 9371810785588751483038) (lf 6913024035) (lf 3391803))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 11216124835161333678124) (lf 129206509461699) (lf 69826572574767)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023605) (lf 102157552558725185994768402) (lf 206716307046456)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 1135030266031145116) (lf 3293453)) (node (lf 1400875) (lf 141300197728417) (lf 15503777959) (lf 3195211))) (node (node (node (lf 1237015) (lf 128653061865496) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 15906513101) (lf 131407411994831)) (node (node (lf 12684861589) (lf 119859653066816) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 6510272597) (lf 210015244632158)) (node (node (lf 99517413531813) (lf 139653681234026) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 123710025195735) (lf 3195163)) (node (lf 1417261) (lf 111063963566275) (lf 136905372803273) (lf 3342687)))) (node (node (node (node (lf 13423149193) (lf 3441009) (lf 13423149193) (lf 13423149193)) (lf 3288719399) (lf 127007083520195) (lf 129758144315562)) (node (node (lf 963870386419851410) (lf 139649252048936) (lf 963870386419851410) (lf 963870386419851410)) (lf 34638441930791) (lf 16040714439) (lf 132507057660081)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 12691900401952093700120) (lf 141304224555201)) (node (lf 127005338443943) (lf 140200686117039) (lf 6510338081) (lf 3178801))) (node (node (node (lf 13825851550) (lf 3539321) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 8560226109437932765320) (lf 1135039063399416012)) (node (node (lf 10404224882845128286226) (lf 105565330604086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558581) (lf 1008921229322191048) (lf 2040039)) (node (node (lf 123708011454623) (lf 138552827412566) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 14698586269) (lf 3350935)) (node (lf 128104447402149) (lf 11806208975238779568176) (lf 61029808365639) (lf 3277119))) (node (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 14295802005) (lf 141303956185273)) (node (node (lf 87650737709102135901454371) (lf 1917034) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 1826911) (lf 3244303)) (node (lf 10994736874783114616866) (lf 9445602264933595545760) (lf 62129454243913) (lf 3277139))) (node (node (node (lf 47832446984211) (lf 139648178307096) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 1695823) (lf 9372026984762366017742)) (node (node (lf 2214846491) (lf 128655746220096) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 6510272585) (lf 1720444884026638398)) (node (node (lf 98967590576290) (lf 138555109113976) (lf 98967590576290) (lf 98967590576290)) (lf 35738356211743) (lf 123710025162959) (lf 3211553)) (node (lf 7315267629) (lf 117111747289283) (lf 1117024664621465800) (lf 3359079))))) (node (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (lf 12684992683) (lf 116561924391109) (lf 61030211084363)) (node (node (lf 100615582834835) (lf 109962437656616) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 6375989319) (lf 62129856946225)) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 8120885273) (lf 141304359002361)) (node (lf 56628003282983) (lf 69823216705583) (lf 122610245099727) (lf 3227941))) (node (node (node (lf 1417373) (lf 3424627) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 1035945575865450695) (lf 68726792478765)) (node (node (lf 101715094462601) (lf 117659824472116) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579666835947542) (lf 62128917192781) (lf 9445818464107210014928)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 1558295504352788506) (lf 9482770506747171700960)) (node (lf 1384489) (lf 140200551866543) (lf 17248821457) (lf 3424565))) (node (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 58829040083011) (lf 1957999)) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 5704933443) (lf 2089143)) (node (node (lf 864779649745649816) (lf 128657491050586) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570810909) (lf 15101239453) (lf 3383707)) (node (lf 128104984289417) (lf 106115691389105) (lf 13208364209916567371814) (lf 3440961))) (node (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 7315497029) (lf 140203907735787)) (node (node (lf 10805813403) (lf 131953878499386) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 6376054807) (lf 25502392380)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 69825498701855) (lf 3178773)) (node (lf 129205167038635) (lf 6644342851) (lf 66528037642281) (lf 3277145)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 56630687899719) (lf 13355938164705535475754)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 14027448519) (lf 13577312605488510795824)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 8120868937) (lf 141304358904001)) (node (lf 10846928735012546469922) (lf 96111964126363120197550110) (lf 140202699612319) (lf 3309863))) (node (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (lf 11879702695) (lf 110514274869385) (lf 139104396091627)) (node (node (lf 828750302635278484) (lf 126455917625396) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015777091735) (lf 114912858317001) (lf 9445818464106941382832)) (node (node (lf 53330676293657) (lf 119861129461846) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 122060489179290) (lf 9482770504547611443392)) (node (lf 57727649128485) (lf 7084410014100092207262) (lf 1153045214564843680) (lf 3473719))) (node (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 5839151123) (lf 1144050660230742198)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 16980287645) (lf 3195149)) (node (lf 8560118005452542083208) (lf 141300197728441) (lf 16040927463) (lf 3227973))) (node (node (node (lf 954848893111279762) (lf 123155503644696) (lf 954848893111279762) (lf 954848893111279762)) (lf 1080961229026328744) (lf 15906480331) (lf 132507192058031)) (node (node (lf 10805813397) (lf 109964048269376) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 12617996332616565440534) (lf 140754468831420)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 69825364418639) (lf 3227927)) (node (lf 837765199746654370) (lf 13356277955) (lf 132506789404841) (lf 3490139)))) (node (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 12027736546106405347394) (lf 130857723322570)) (node (node (lf 963857191877664914) (lf 131952670539816) (lf 963857191877664914) (lf 963857191877664914)) (lf 103366241058964) (lf 14966972619) (lf 132507192074417)) (node (node (lf 14966595743) (lf 138551887888456) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 6510157849) (lf 141304224751809)) (node (lf 100616656707747) (lf 140200686117051) (lf 9371950412022486253726) (lf 3195179))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 128107132035209) (lf 139104127639725)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 12282290327) (lf 123709085556937) (lf 679987)) (node (node (lf 123705863954589) (lf 128657222615126) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 15101288605) (lf 3219847)) (node (lf 89464347826477860678582280) (lf 9371810785588483047582) (lf 7181459523) (lf 3440955))) (node (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 11216124835161333661736) (lf 129207314800843) (lf 69826438324327)) (node (node (lf 981886983952629915) (lf 105565599039546) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638497305) (lf 1744981) (lf 17249018089)) (node (node (lf 3422871587) (lf 138553498501216) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 1135030266031079580) (lf 3326221)) (node (lf 32438613270563) (lf 141300197630113) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 30238247673875) (lf 131951596797976) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 1679557) (lf 131407411994799)) (node (node (lf 1286293) (lf 123158187999296) (lf 1286293) (lf 1286293)) (lf 106115288703129) (lf 5839167561) (lf 210015244632126)) (node (node (lf 810742502202319010) (lf 136355548954736) (lf 810742502202319010) (lf 810742502202319010)) (lf 1564735) (lf 123710025195727) (lf 3244315)) (node (lf 3020251173) (lf 1459208065542299714) (lf 136905372803241) (lf 3375457)))) (node (node (node (node (lf 368669) (lf 3457393) (lf 368669) (lf 368669)) (lf 4228259887) (lf 118211393167559) (lf 130857655943338)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 16040845519) (lf 141303419314385)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 1794139) (lf 141303956250849)) (node (lf 1035923583082487970) (lf 140200686117023) (lf 1585320401457250336) (lf 3211569))) (node (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 1044945627757707400) (lf 1135039063399415980)) (node (node (lf 10404368998033204142098) (lf 109963377180726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 1080978823360118984) (lf 2040023)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 16980336845) (lf 3416479)) (node (lf 101716168335497) (lf 11806208975238779568160) (lf 61029808365607) (lf 3309887))) (node (node (node (lf 10182981046451145187346) (lf 92369177608216) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 106114751783081) (lf 1053962173398221003) (lf 69826438291535)) (node (node (lf 4093878299) (lf 123157785346106) (lf 4093878299) (lf 4093878299)) (lf 66524816023593) (lf 14295793812) (lf 140754200363192)) (node (node (lf 11208532131) (lf 1966192) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 53332690034775) (lf 3260687)) (node (lf 102816082665643) (lf 9445602264933595480224) (lf 62129454243881) (lf 3391829))) (node (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 6376005711) (lf 9372026984762366017710)) (node (node (lf 2214846487) (lf 131954281152576) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 8120967255) (lf 17114718399)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 140202833862871) (lf 3277089)) (node (lf 7315234853) (lf 117111747322053) (lf 1117024664621465768) (lf 3408231))))) (node (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (lf 15906218155) (lf 1630279) (lf 61030076801099)) (node (node (lf 118207768879251) (lf 116559507521576) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 7449731143) (lf 62129856913489)) (node (node (lf 6375596059) (lf 117661166649416) (lf 6375596059) (lf 6375596059)) (lf 7084382990303170461848) (lf 6510256201) (lf 141304359002305)) (node (lf 56628540153895) (lf 69823216705567) (lf 140202699612375) (lf 3309861))) (node (node (node (lf 1679517) (lf 3473779) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 1035945575865442498) (lf 68727060930637)) (node (node (lf 101715094446217) (lf 119858847760436) (lf 101715094446217) (lf 101715094446217)) (lf 11437233557518980268054) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 35736342749209) (lf 136353669906516) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 14967070923) (lf 9482770506747171700928)) (node (lf 26940786663461) (lf 140200551866527) (lf 15101206689) (lf 3359031))) (node (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 58829979623499) (lf 62129856929895)) (node (node (lf 120409073885339) (lf 1490998) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 5704933395) (lf 1892567)) (node (node (lf 1008894837821505688) (lf 136354072559706) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 95507501207548606221221916) (lf 16980385997) (lf 3178761)) (node (lf 6789194545579406164104) (lf 141300197744825) (lf 13208337187768711561254) (lf 3522881))) (node (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14027432139) (lf 132507192090831)) (node (node (lf 10537361557) (lf 136351925076026) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 52232641470535) (lf 17249050861)) (node (node (lf 29139809902627) (lf 131956831289446) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 69825364451415) (lf 3195157)) (node (lf 102816082649251) (lf 5570617411) (lf 66527500509225) (lf 3359067)))) (node (node (node (node (lf 1597603) (lf 3309933) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 56630687883331) (lf 13355938164155175485482)) (node (node (lf 100615985488019) (lf 1376296) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 14966989007) (lf 13577312605488242360368)) (node (node (lf 10805829787) (lf 128656283091016) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 5704851481) (lf 141304358772929)) (node (lf 10847144907794660253730) (lf 106115691405495) (lf 8265145767599913156766) (lf 3424553))) (node (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (lf 12819243183) (lf 128107132035269) (lf 132507057873101)) (node (node (lf 828746454143238280) (lf 128654940913716) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416639143) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 10625612834976808796184) (lf 123159664394326) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064504365) (lf 15101288661) (lf 3162371)) (node (lf 57728185999397) (lf 9371810785588751548590) (lf 7181492323) (lf 3522871))) (node (node (node (lf 84672462880915) (lf 3359103) (lf 84672462880915) (lf 84672462880915)) (lf 11215908654132681343016) (lf 129206375243971) (lf 62129856897071)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 6107586627) (lf 2039929)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 1135030266031145164) (lf 3244301)) (node (lf 8560118009301034123400) (lf 106115557105825) (lf 16040911047) (lf 3227975))) (node (node (node (lf 954862087519248530) (lf 1245208) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080969475564880044) (lf 14027432133) (lf 140203907735759)) (node (node (lf 12684894365) (lf 116561118134336) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 14430036119) (lf 2089087)) (node (node (lf 99517145063587) (lf 131957099724906) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 69825364418591) (lf 3277079)) (node (lf 1053937981860438178) (lf 13624713411) (lf 136904835915977) (lf 3211615)))) (node (node (node (node (lf 11275534473) (lf 3375473) (lf 11275534473) (lf 11275534473)) (lf 1433647) (lf 113812943986883) (lf 130857723322538)) (node (node (lf 963870386017198226) (lf 136350717116456) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163456660) (lf 16040714443) (lf 141303419347177)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 8120967193) (lf 141304224686305)) (node (lf 127004935774371) (lf 106115691372719) (lf 1843297) (lf 3260715))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 1044949476249747652) (lf 139104396091597)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 132506252353741) (lf 203416228479026)) (node (node (lf 106113677910169) (lf 131955757547606) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 14698586317) (lf 3227907)) (node (lf 97318121824421) (lf 9371806279240076607646) (lf 1892455) (lf 3277117))) (node (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 129207314768067) (lf 61030076833839)) (node (node (lf 981886983818403986) (lf 109963645616186) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119913) (lf 5704933397) (lf 17249018041)) (node (node (lf 6644097059) (lf 139653010145376) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 1135026967093543068) (lf 3162383)) (node (lf 58827831861283) (lf 7121298999747529801888) (lf 1908841) (lf 3211601))) (node (node (node (lf 30238650343447) (lf 136349643374616) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 15906480325) (lf 140203773485263)) (node (node (lf 1548445) (lf 1572928) (lf 1548445) (lf 1548445)) (lf 136902151184565) (lf 8120885333) (lf 210015244501054)) (node (node (lf 94569275629730) (lf 138554572243056) (lf 94569275629730) (lf 94569275629730)) (lf 35738356244535) (lf 140202833862875) (lf 3277083)) (node (lf 4094009387) (lf 112713432342723) (lf 132506789159081) (lf 3490145)))) (node (node (node (node (lf 630813) (lf 3482023) (lf 630813) (lf 630813)) (lf 3154468903) (lf 127007486189767) (lf 1941613)) (node (node (lf 1677910025) (lf 102266661453876) (lf 1677910025) (lf 1677910025)) (lf 34638307680295) (lf 8781650092566125297862) (lf 141303419314353)) (node (node (lf 14966579351) (lf 1736788) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 1558297154224275530) (lf 141303956250817)) (node (lf 1035927981128999074) (lf 105015911309487) (lf 17248821471) (lf 3309873))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 1044949476249747592) (lf 1080994218401956012)) (node (node (lf 10404369013426501156891) (lf 116560447045686) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813337) (lf 1080987069898670284) (lf 2039991)) (node (node (lf 123705863938201) (lf 123159932829786) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 16980336797) (lf 3449251)) (node (lf 128104984289445) (lf 11806208975238511067168) (lf 56631493189671) (lf 3350935))) (node (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 1679437) (lf 69826438291503)) (node (node (lf 2214830101) (lf 1523770) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 1761367) (lf 2072701)) (node (node (lf 11476967587) (lf 2031736) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 69825498701915) (lf 3293455)) (node (lf 129204361732267) (lf 9445602264933327044768) (lf 66527500755017) (lf 3424597))) (node (node (node (lf 10256632915856673923090) (lf 100066832859176) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405331) (lf 5302214727) (lf 9372026984762097385646)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 6510272537) (lf 17114587327)) (node (node (lf 30239321546787) (lf 139654889193596) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956079) (lf 123710025162911) (lf 3457315)) (node (lf 7315365933) (lf 112163609419970) (lf 1080992019110232232) (lf 3424615))))) (node (node (node (node (node (lf 141841429446674) (lf 3441003) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 56629748359235) (lf 61030076801067)) (node (node (lf 100615985504407) (lf 117659019165736) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594024) (lf 8120967253) (lf 141304358969569)) (node (lf 56628540137507) (lf 69823216672815) (lf 122610245099679) (lf 3162407))) (node (node (node (lf 1679533) (lf 3506547) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 1646665) (lf 68727060930605)) (node (node (lf 101715631349897) (lf 123157382692916) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579666835849238) (lf 12396644407632502292552) (lf 8892402629997261095088)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 14967070875) (lf 9482770506747171569856)) (node (lf 31339370061863) (lf 140200551833775) (lf 17248821409) (lf 3408183))) (node (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 58829979639883) (lf 69826572574827)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 6107619411) (lf 1892535)) (node (node (lf 1008911880453079196) (lf 139652607492186) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187765) (lf 16980385949) (lf 3227913)) (node (lf 8560118009301034123428) (lf 106115691323553) (lf 13208364209916567142438) (lf 3547567))) (node (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 13758980293) (lf 132507192090799)) (node (node (lf 12684861595) (lf 138550948364346) (lf 12684861595) (lf 12684861595)) (lf 106115288719529) (lf 52232641470487) (lf 17249050813)) (node (node (lf 29140078370853) (lf 136354877866086) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 69825364451407) (lf 3227925)) (node (lf 129205167055019) (lf 5570650179) (lf 13282160193960348811304) (lf 3391835)))) (node (node (node (node (lf 13020446866) (lf 3162479) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 118208171532435) (lf 126455112319016) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524820) (lf 16040730831) (lf 132507192107185)) (node (node (lf 10805829783) (lf 131954818023496) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 8120868889) (lf 141304224751857)) (node (lf 10847144912193109418018) (lf 106115691405487) (lf 9371954918371161129118) (lf 3457321))) (node (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (lf 16040468655) (lf 114912455598217) (lf 132507057873069)) (node (node (lf 828750302635278472) (lf 131953475846196) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642742935) (lf 132505178595529) (lf 811091)) (node (node (lf 10625756950164884652056) (lf 1753174) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064504349) (lf 15101288653) (lf 3187075)) (node (lf 89464347826477860678582308) (lf 9371810785588751548574) (lf 6913024067) (lf 3359035))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 11216124826914795126824) (lf 120410416439491) (lf 69826572574799)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 6107586579) (lf 8121032761)) (node (node (lf 6644080675) (lf 131956428636256) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 1008926177527169180) (lf 3260685)) (node (lf 8560118009301034107016) (lf 141300197728433) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 954862087519273109) (lf 126454038577176) (lf 954862087519273109) (lf 954862087519273109)) (lf 1080969475564880040) (lf 1712333) (lf 140203907735727)) (node (node (lf 1319069) (lf 117660629778496) (lf 1319069) (lf 1319069)) (lf 136901614297241) (lf 122060220711062) (lf 69826438225983)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 105784551419033653416149022) (lf 3162395)) (node (lf 1053944579064430763) (lf 13624729795) (lf 128108608430249) (lf 3318163)))) (node (node (node (node (lf 13423018121) (lf 3408241) (lf 13423018121) (lf 13423018121)) (lf 3288719403) (lf 118210990497987) (lf 1071986469458493610)) (node (node (lf 963870386419859607) (lf 138549740404776) (lf 963870386419859607) (lf 963870386419859607)) (lf 1499191) (lf 14966972615) (lf 141303419347121)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 8120770585) (lf 141304224686273)) (node (lf 100617059377319) (lf 106115691372703) (lf 6510338129) (lf 3309867))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 936859236700815496) (lf 139104396091565)) (node (node (lf 50031738707987) (lf 102266795671606) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 132506252353737) (lf 2089209)) (node (node (lf 123705863954585) (lf 136353804124246) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 16980336853) (lf 3260675)) (node (lf 101716168335525) (lf 1581121) (lf 61029942616103) (lf 3211583))) (node (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 981897982156300482) (lf 69826438324303)) (node (node (lf 2214830107) (lf 116560715481146) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 1531270608053633044) (lf 16712016057)) (node (node (lf 6644129827) (lf 1884262) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 1135030265628426396) (lf 3211535)) (node (lf 10994520702001000833058) (lf 9445602264933595545776) (lf 66528037642343) (lf 3342673))) (node (node (node (lf 47832447000599) (lf 138548666662936) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 1941709) (lf 140203773485231)) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 5839167513) (lf 1720444884026638398)) (node (node (lf 98967322140834) (lf 139654083887216) (lf 98967322140834) (lf 98967322140834)) (lf 69823350956091) (lf 123710025195679) (lf 3178785)) (node (lf 3288703013) (lf 117111478853827) (lf 136904835670185) (lf 3514795)))) (node (node (node (node (lf 630829) (lf 3359091) (lf 630829) (lf 630829)) (lf 4228243499) (lf 127008023060679) (lf 68727060930667)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (lf 30239992635415) (lf 1712209) (lf 132506789224625)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 1558297154224275482) (lf 141303956119745)) (node (lf 1035927981531660455) (lf 105015911309471) (lf 123710025113761) (lf 3375413))) (node (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 1044949476249731208) (lf 1135037413930401964)) (node (node (lf 102815008792731) (lf 117659958689846) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 5839167571) (lf 2089191)) (node (node (lf 123708011454621) (lf 1785946) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 15101239501) (lf 3482023)) (node (lf 128104447385737) (lf 11806208974138999439392) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 7315497035) (lf 110620845065368920025317422)) (node (node (lf 4093911069) (lf 126456320278586) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 5839151127) (lf 25502392428)) (node (node (lf 11476983971) (lf 2064508) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 69825498701911) (lf 3326223)) (node (lf 102815948431523) (lf 9445602263833815416992) (lf 66527500754985) (lf 3408215))) (node (node (node (lf 10256777031044749778962) (lf 102265856147496) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1482805) (lf 6375989323) (lf 9372022478413690945710)) (node (node (lf 6375612447) (lf 138551351017536) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 8120885321) (lf 140203773386943)) (node (lf 56627600613411) (lf 69823350956063) (lf 140202833862863) (lf 3178789)) (node (lf 11879686315) (lf 116561655931074) (lf 1117020816129196200) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249449b84f112a1 0x141c27a892c92ff 0x245c27d891a9303 0x25fe4bf89819302) (w 0x24bc4c1c4fb1291 0x255c2eb895a930b 0xb1444f498792ba 0x13fc4834989857e)) (q (w 0x1444482498b89f6 0x21f24c6c98b125a 0x264645c898f85b6 0x136a4c9c2d11171) (w 0x175c368499580ce 0x266617580ae932f 0x21124cdc3ed0c25 0x267e36f899d8e7a))) (q (q (w 0x1d5a4d0c7570061 0x1c0188731107a 0x26960c381891347 0x1bca4d3c33b0dc1) (w 0xd1c18f49a98702 0x18cc31880289357 0x26b642787a48c63 0x26c615089af905a)) (q (w 0x1a4d9c4550c31 0x19142e149b58e5a 0x1cce399874a936f 0x26e63ab874b8042) (w 0x19dc4ddc6750071 0x8442358028937b 0xa2235c6150c36 0xa21abc35706aa)))) (q (q (q (w 0x1e8414149bf8a76 0x162401c49c18e76 0x27160c282a09387 0x1ffa4e3c0770545) (w 0x1eae3d587ff903a 0x272603d80791349 0xe24e5c843105d 0xe24e6c3a50746)) (q (w 0x19a401c49cf8476 0x274e0f4861a93a3 0xa24e7c499139d 0x11cc01449d586b2) (w 0x1fe642787f893af 0x276613983310501 0x1baa3cac8110f29 0x277638289db86ba))) (q (q (w 0x16aa4e5c9cb0f41 0x1f322bdc70d0af6 0x20cc42947cd9056 0x1d0e3a187ae93bf) (w 0x17023c4c82b0f11 0x213c42647af8812 0x1bcc4f1c82d13c3 0x1f6e42187da93cb)) (q (w 0xf7a4f3c35f0051 0x157437a49e984ce 0x1cee39d87fa93d7 0x21024f6c3931355) (w 0x27be41788419086 0x213c40f49f18dc6 0x1e3a4f9c6b50f3e 0xcac371473f8e7e))))) (q (q (q (q (w 0x20d43ff85c28f1f 0x27de1a9831e93eb 0x1bc24fcc26707b9 0x20f43b849fb8c9e) (w 0xc405d87570ee3 0x1bd424386f28eaf 0x20c441987c293fb 0x1dbe41d876e93ff)) (q (w 0x1efa39ec73d1061 0x17223d2c7a5109e 0x277c37945c98ca6 0x265c32489e493bf) (w 0x280631b802893cb 0x1f043d0c8430f41 0x281611b80389407 0x1fce37889e10fe5))) (q (q (w 0x1e8a503c55f0de9 0x18d4500499d933a 0x28264ce86e29403 0x1bc23c6c8330f19) (w 0x9c41424a0b8cb6 0x283e066852a941b 0x1ce601887390ebd 0x99c1ea475f8fe2)) (q (w 0xd1c14647f185e2 0x284e20585c09423 0xe2c3ad88110f71 0x83414847b98062) (w 0x1f8641987e0942b 0x157c50bc37b0de9 0x286e4f0883e9433 0xdec3794a1d8dbe)))) (q (q (q (w 0x28860c881ca943f 0x8bc3514a2382da 0x19ac4e84a258d5a 0x27461ae828e8cd7) (w 0x289e17e8141015d 0xf6a4dfc53d137d 0x26fa514c10f0236 0x26fa515c6eb06be)) (q (w 0x1002516ca2b0c6e 0x151c31f4a2f88e6 0x279a518c4770052 0x152c50049e786c2) (w 0x15244f34a338dd6 0xda2519c7171466 0x10021b4c36b0046 0x204a1b5c3ed08ce))) (q (q (w 0xc432f875d0fde 0x28d602b82829027 0xf6a51bc33b0dc5 0x26d251cc373064e) (w 0x267c418472f8e5e 0x1d263a480209063 0xb4413983290501 0x26d63298a1e933f)) (q (w 0xc251dc2710545 0x20f439849b99372 0xa844ef87a88e63 0xa8a51fc37b147b) (w 0x1cba520c07706ea 0x194c2e144c98992 0x291620585c49487 0x1bc2523c2790545)))))) (q (q (q (q (q (w 0x194c2e04a498abe 0x1d063a087c49497 0x1bc23e2c8590776 0x190c3534a4d8c8e) (w 0x294619386e2949f 0x2ba529c08b015d 0x1ff252ac08b05d2 0x29664298a579066)) (q (w 0x214c3d4c8330f51 0xdec50b82a114b7 0x170c39d882094bb 0x170a39dc1850d6a) (w 0x15c1424a5f830a 0xc1c033830894c3 0x298e0308292860f 0x1702532c2710501))) (q (q (w 0x1b42533c6450b5a 0x286c3784a699062 0x286c3714a6b8dbe 0x2134427881494db) (w 0xcc437148158d0e 0x1fd63fb87f4909b 0xa823acc7590061 0x1bca4e4c2a31392)) (q (w 0x115c30c4a6f86ee 0x206e40e881a94e3 0x29ce37a89e30da1 0xf524f1c9e30de1) (w 0x1f1c3d64a7585fa 0x1f7641987dc8f5b 0x2bc05880470131 0x29e6139828094ef)))) (q (q (q (w 0x1f43ad88110ed9 0x20ec4074a7b8062 0x11661f68458901f 0xe23aac83b0ea9) (w 0x9c445b4a7d8732 0x19bc3554a7f84e6 0x208435a4a8184ba 0x9e41ba82a09043)) (q (w 0xa2542c2c11507 0xa2543c5450a8e 0xa02544c54b0a92 0xe7c4e74a8b9396) (w 0x171c4ef87fc939f 0x277e2b686f48ffb 0xcc1d64a8d8712 0xddc45c43ad875e))) (q (q (w 0x2a3e4d486f3075f 0x2a4613c83810621 0x18e631c80270c75 0x11aa31dc61d0c29) (w 0x39e192831d01ce 0x1c84549c4b70d55 0x2a5e2638918952b 0xfc254cc11d0071)) (q (w 0x38c0a24a9b88a2 0x56c0bc4a9d821a 0x2a8624d8038953f 0x1bc2551c1e90639) (w 0x16c42e14aa58ca6 0x80418e4aa7830e 0x2aae00980ae9553 0x5e2556c15f0639))))) (q (q (q (q (w 0x3940364aaf82ba 0x17dc36d4ab18092 0x2ad61a686ea9567 0xc723e4c83d0f91) (w 0x20ac3e54ab783ce 0x84399879a8f97 0x1cc40034733849a 0x2ae60ca81788e63)) (q (w 0x82c23b80ef0051 0xd3437583d707b2 0x1a9423886aa9577 0x2af6063800e88e3) (w 0x1d4601087ef0ea1 0x15602a83430505 0x89611382250541 0x7b255fc3430dc5))) (q (q (w 0x1d540184ac1840a 0x2b0e0f1831c8eab 0x2b16316862f0051 0x199c563c6650071) (w 0x2b2e08c831e9593 0x2462402c8431009 0x4e401c4acd8aca 0x1e8e41987a2959f)) (q (w 0x4c0584ad18502 0x202640e880895a7 0x127256ac2bd138d 0x4c21e4ad788a6) (w 0x114c338861295b3 0x1a9424786ac95b7 0x126c24686aa95bb 0x2b8609d83de95bf)))) (q (q (q (w 0x2a7a571c4530c25 0x2a7e0e781cd041e 0x682572c1710051 0x2ba60e78ae782b6) (w 0x1862575c4ab086d 0xb3c1dd4aed88a6 0x7fc1364aef8256 0x1cb441d877e95e3)) (q (w 0x16bc2d8800702d2 0x116623384588e5b 0x2ad2579c2f51421 0x8045574ab58e26) (w 0x2bd61818aaa955f 0x172257bc3031565 0x1c5c51645c98b5a 0x1cd639a8006945b))) (q (q (w 0x82003c737000d 0x1d3401047378e9e 0x863a980208e9b 0xc23a7c75b0061) (w 0x1d8402240318eba 0x5663be8158808b 0x1ad2268c7d909a1 0x207c35a4753904a)) (q (w 0x1d7641186b48eb7 0x1ad23b0c8270d69 0x20740ac46b59052 0x1df63fb87ea82b3) (w 0x1f92022c7c70089 0x213c3ad47c7909e 0x1ec642187b08eb7 0x20823ecc8430fcd))))))) (q (q (q (q (q (q (w 0x20cc3ae47e59086 0x1e1e41d87868ebb 0x1d923c8c83b0f21 0x20f43c04765907a) (w 0x1e4e41e87928f03 0x1d1a3e8c83d0fa1 0x20ac3b347479056 0x1dae415876a8ecf)) (q (w 0x1cd23c1c82b0f05 0x204400347359056 0x1cde4088736800f 0xc23a7c8110e9d) (w 0x1ef401040318fde 0x1ef61148af08043 0x61415087a50771 0x1e9613c83750582))) (q (q (w 0x186a0b9c20102e5 0xfc23f3c613040a 0x8340ba47eb88aa 0x1843f7c291051e) (w 0x2314177886c8fef 0x20762f186d09023 0x19020b9c15d02e5 0x21d240fc6130fce)) (q (w 0x20864a8893709fa 0x1fda411c84d1151 0x145443447f78012 0x7fc30a482589f6) (w 0x24b4281886a904f 0x14544364825904a 0x187c4ac48299292 0xb64160885e9057)))) (q (q (q (w 0x21f4161885a9067 0x178c4ae48339066 0x208641288209077 0x10da412c3f7086d) (w 0x144c488483d87f6 0x2192421c95110ea 0x21aa427c9070a2a 0x210c42785110a2e)) (q (w 0x24e08e80929087 0x213e34886950c25 0x19f4578c0330b21 0xe0437a4af98936) (w 0x20ae415895a95f7 0x2bf64698a17116d 0xeba57fc6450c11 0x22e21d7c6f515f6))) (q (q (w 0x2bf2580c3770702 0x16b452143af875e 0x2bf624b84249487 0x7aa581c12b0b35) (w 0xdc249861b0fce 0x2c1656286128927 0x2c1e0f48ac50c29 0x23344728afb12f5)) (q (w 0x222c28888829613 0xb2c164885a9107 0x21f416f885e9617 0xd6c1474b0b9616) (w 0x12844dc4b0d80d2 0x7a407344a18946 0xdd419583b8961f 0x123424b843c9623))))) (q (q (q (q (w 0x2c560ee86169627 0x251a58bc2790541 0x156e4aa893b0ab6 0x251e2ae855f1255) (w 0x251c49e85651259 0xafc43e455b8ab6 0xb5444d494790f6 0x23d24a3c9470592)) (q (w 0xb5444f4b1986ee 0xb4443d4b1b9102 0x112258dcb1b05b6 0x2c7e4d08b1d8fa2) (w 0x2bec590c7e510a1 0x2c9635e88c49647 0x1dac3ac4b2795f6 0x29ee1c18a7a8ed7))) (q (q (w 0x24ba209c5b10825 0x2474594c94909e2 0x2cb639a87729657 0x255a597c2730fc9) (w 0x92c3d24b318d7e 0x18c44f386ea8f4b 0x1a32599c54b0a92 0x1ae44ab42438486)) (q (w 0x2ccc4ac85ad166b 0x6941508b24966f 0xb341948a790772 0x1d0459b88f506ee) (w 0x21643d187a90eba 0x26144ae8b2710a6 0x24bc49f8273098e 0x257c44688a912c2)))) (q (q (q (w 0x1bc2593c55b1656 0x194c3f28b3790a2 0xe041514b398b5a 0x16c3b387729677) (w 0xf407c8b3d8176 0xc4457783bb01ae 0xc0436d40f98506 0x92c16683b8967f)) (q (w 0x2d0e1c089c49683 0xaec0c28a5b162d 0x21625a2cafb0702 0x13e44814b478e82) (w 0x241a5a5c4f11693 0x2d2e5a5891b09e6 0xa025a6c1851485 0x2d461968b4f82ce))) (q (q (w 0x259c44782d50da1 0x2d5612583b896a7 0x2d0644a8b4112e5 0x267c5abc1ab0771) (w 0x223c5a982d116b3 0x1b425a9c32912ce 0x2d6e32989e393c6 0x2d760c1817f1345)) (q (w 0x1cd40ea816502b1 0x2d742e186550eb2 0x16b43f284cf099a 0x1f920acc7ff04e6) (w 0x2d7e2d981d5899a 0x256c5b0ca3311e9 0x278437a8a4d06ee 0x24225b1c6d1105a)))))) (q (q (q (q (q (w 0xb545b14b658bca 0x177c362895696c7 0x157449f4b6396c6 0x1aec4ae4b6396c6) (w 0x2c9c4af8b6316cf 0x18c25b1c88d12c2 0x1b425b4c6eb0a96 0x1cf43a0828116ae)) (q (w 0x1bd442988590f46 0x2ccc47a83770652 0x257c49f89590aba 0x2d8c4468b6705aa) (w 0x2d5e4b08b2704e6 0x29ce1bb82db14e5 0x22a25b1c4cf0e69 0xfca5abc94916ae))) (q (q (w 0x141c48e43e387c6 0x2d461398b5096d7 0x2d5c5938b6b16cd 0x2d5e11f868c964f) (w 0x25225b3c6471351 0x18c43754b27964e 0x2cf601e8b3c96db 0x24723abc2210ead)) (q (w 0xca407c4b6f8a6e 0x214c3d1827306ee 0x21643a088510f62 0x2c9c5b7895e81f3) (w 0x2dbe16a895c964f 0x2ea5b8c12d0b35 0x1e4c0ec8313007a 0x117c3064b738ee2)))) (q (q (q (w 0x3641884b758c16 0x44c1ed4b778506 0xcbc02c828296f3 0x78430a432f84e6) (w 0x2bbc501828296f7 0xe045924b7d80ae 0x2e0635d892e96ff 0x157c5c04b8389e2)) (q (w 0x256c3238958970b 0x2e2632488f6970f 0x1ec41888757061d 0x2e3636488cc9717) (w 0x2e3e269897f0a0e 0xa8c112876b00fd 0x1dac5c587a68ed7 0x9cc197828300a6))) (q (q (w 0x1dac02083109717 0x1e7c4d687430546 0x25725c5c2731716 0x19244b94b918a0e) (w 0x2e4e3628a2d12ce 0x23125cac417001d 0x2e664978b978d92 0x2e0c5c84b9b8abe)) (q (w 0x2e76364897e9707 0x2e7e480837511a1 0x2df25d0c4bf1275 0x18c45154b7d8652) (w 0x2e0c5934ba38a7a 0x2e0e1ca8038964f 0xe1453d4ba58b06 0x130c262873094f7))))) (q (q (q (q (w 0x253c323894c8987 0x2c9e5938948974f 0x2ea645786491155 0x24da5c7c381171d) (w 0x230a5d5c55f0d92 0xe042698b8f173a 0x2eb63648886971f 0x1aec45f4baf8abe)) (q (w 0xe042788bb18d7a 0x2ea5c7cb8f1292 0x9cc197828300a6 0x2ecc15d8b8c9767) (w 0x25fc28389a10ee2 0x1e8c269851b0662 0x158c446884d108a 0x1641434b8d8ac2))) (q (q (w 0x2ede30381d8976b 0x13543ba875d0f2a 0x2d441418bb302ca 0x8843d1827314f2) (w 0x2ece15d8bb08f2b 0x211428d83310f2a 0x1e5435d88868f2b 0x281c1108563171a)) (q (w 0xc4418786f30dea 0x213441f874313c2 0x21323cac2730662 0x2ee64288b8d9082) (w 0x14c1434bbb93fa 0x76400d81670176 0xc4418781570c0e 0x20fc3d1875d0e86)))) (q (q (q (w 0x2522303c273108a 0x25845938b8f0f2a 0x400284d08f2b 0x24bc1c08b96800b) (w 0x134427d895c89a3 0x2e3e04580ac89a3 0x22f25dec6c9125d 0x20343144bbf8d7a)) (q (w 0x1ae4463480d8ea2 0x16cc3044bc18d7a 0x1d2c5b984430c42 0x1bbc3ac89a10e6a) (w 0xe1413983310ac2 0x2dfc26844438706 0x2f0e0b382868c13 0x2eb25e2c2650d59))) (q (q (w 0x1443ab4bad89f6 0xa0c188830f0de6 0x20fc3d1874313c2 0x9cc198884d108a) (w 0x1525e3c5610ac6 0x245a5e4cabf133a 0x1bd25e5c55f0d76 0x2f2e5e58bcd9772)) (q (w 0x20fc3d1874316ed 0x16a5bbcabf108a 0x2ec3b98767178e 0xc4437a803d0ac6) (w 0x1e8c3a189e10506 0x1d9e4268845107e 0x1dce28d82730662 0x2dde139833116ed)))))))) (q (q (q (q (q (q (q (w 0x146c13983310ece 0x2ec45d588cc8ecf 0xb545e68bab8abe 0x22523b3c7670576) (w 0xf43ab4bb18d76 0xa0c188830f0de6 0x20fc3d1874313c2 0x158c2b0884d108a)) (q (w 0x2f345bb82730662 0x2ec45d789468eaf 0x1d5c5e6855f110e 0x146c59386090ece) (w 0x18264b089490f2a 0x40608080410175 0x1d5e09687550eed 0x2f323b3ca1b0de9))) (q (q (w 0x1b1c4ab47958aba 0x177c5d8c8c5175f 0x3bc0584bcf8da2 0x1cf45e7895c97a3) (w 0x2f3e1c0884d108a 0x2f3a5e9c6bd1181 0x1e5449f4bcf96fe 0x25243048b27179e)) (q (w 0x2eb65d6888a979f 0x21f45d686bd1129 0x222c44487950702 0x18245938bcf10fb) (w 0x1f3420984ea9117 0x26843ac8a7b0e62 0x147c24083e9016e 0x131c27c875d0a3a)))) (q (q (q (w 0x278437886c9126e 0x211441f87e10f8e 0x9cc4a288cd109a 0x18245d58383070a) (w 0xaec16a82d3164e 0x222c15d8b251116 0x1af44a244139292 0x254253dc7951182)) (q (w 0x104c53d88c30d7a 0x182459382bb05aa 0x1824593887d1116 0x26c4368441392c2) (w 0x22a2304c5df030a 0x9e459d44138826 0xe141c189a090fb 0x90e32882429117))) (q (q (w 0x247a4d8c1d10c29 0x29ee49186490d8e 0x2df2593c8ed0e2e 0x14544924b3b84e6) (w 0x141c4424b7d8a12 0x2e4c47e4bab912a 0xaec4d48b8b0652 0x25e446689370702)) (q (w 0x15842b1851b0a0e 0x2eac5be891d0abe 0x2c2428388bc96fb 0xc2c5ce8b7d15f6) (w 0x2df63c981d89613 0x2e444938b271179 0x1bd41bb86f115f6 0x24642838944964f))))) (q (q (q (q (w 0x104c5848b270aba 0x1b2449a4b099292 0x1b244774b279196 0x23d25c8c8b91717) (w 0x1b245804b938e2e 0xe04593871711de 0x23045a18940964f 0x14dc2ad86c90d8a)) (q (w 0x2d0e139882d135a 0x2502593c377164d 0x177c29b855b0d8a 0x2d0e16a8b430da2) (w 0x15745a185371111 0x1b444d78b169687 0xe044d7c5df030a 0x1b2436288cf12d2))) (q (q (w 0x2d0c44b893905aa 0x25125a1c55f1612 0x2d0c4bc855d0a6e 0x1c5c49a49459612) (w 0x2e4c4ad4b0991de 0x2ec25a1c6f506ee 0x2bec5a18b938c92 0x25164a284130de2)) (q (w 0x2d0e3788afb1725 0x257a5b8c4a116e1 0x2d428f4945928a 0x19c433980389727) (w 0x25164a289488ce3 0x3e25cec381138d 0xca45ac40f9859a 0xb545848b2716b3)))) (q (q (q (w 0x2d4c47b4b098bc6 0x231c4b283810e2e 0x178c5848baf0d8a 0xb5436884fb0bbe) (w 0x21643a087a30826 0x22344a288530e7a 0xca4577494592be 0x25144ae4aef86ee)) (q (w 0x134437a49459292 0x134c26887729613 0x157449f84d116ee 0x2132268c9451612) (w 0x134448e477393de 0x13464a28bb90a0e 0x13444a2c2d51119 0xff2268c95d1292))) (q (q (w 0x23d24f7c3eb0852 0xcb45e14b098e26 0x3e447a432d84e6 0x2c9e1bb86f481f3) (w 0x2d4e3a7877b16e1 0x2dc63238b731341 0x594082855d0ca2 0x1bd437989fd01b2)) (q (w 0xa0c53c8b510622 0x1efc3d187b113c2 0x92c1dc87c30f82 0x23d41bb8329059a) (w 0x9cc389870f12b6 0x2234268841312be 0x2cee1678b3a96e7 0x7625d5c6bd1195)))))) (q (q (q (q (q (w 0x35c143831302ca 0x37600d827301ba 0x256c5d6c6491781 0x2ee457d86f10e3a) (w 0x2ebe268841316e6 0x1d7428e83e90891 0x12942518519098e 0x3743ab45198b36)) (q (w 0x1f8c3c987d10a32 0x24d206ec74f1116 0x2e6a28cc55f0d76 0xcb40ec47938702) (w 0xa1a3f1c001007a 0x6c06c81d902ca 0x1e5c3ba87e30176 0x194432380310e9e))) (q (q (w 0x2784188830f0de6 0x211441f87a30e86 0x15741988273109a 0x1e4c28c85610ac6) (w 0x2dcc2098baf0e3a 0x3e437a451989a2 0x3e62698b190f2a 0xb4c5e4855d178d)) (q (w 0xaec5c8479384e6 0x2cf418847e3859a 0x20fc3d187430506 0x1f8c5bb884d108a) (w 0x158c2af8b190f26 0x134c28c80f90aba 0x3e65b9833104e6 0x1e8c14180571239)))) (q (q (q (w 0x9cc169884d108a 0x193c4ad45198662 0x1e4c5a9895a8f27 0xddc1c183850fc7) (w 0xf8c26b4b3d8de2 0x1f743e484c30eba 0xf8c3c9888a87c7 0x16414381650a0a)) (q (w 0x1e8c48e8b3d003a 0x1bc41398331108a 0x21243fa883f13c2 0x29ec45e43e3909a) (w 0x1b1c4b247c98702 0x1f76327865b1196 0x1a140e9818f0361 0x12a41898649048e))) (q (q (w 0x1e242cd80bb0022 0x1d5c3b887d70e8e 0x1f7444587390eb2 0xcb43e480530a0a) (w 0xf8c00d801f02ce 0xe041c2833104e6 0x1e8c3c683770706 0x27843788743108a)) (q (w 0x213442487f5107e 0x293432780dc831f 0xe0c1c282731246 0x37637887a306ee) (w 0x181400f8b1d1115 0x14743f1879307d2 0x3742608b930eba 0xddc1c183850d9a))))) (q (q (q (q (w 0x21243fa87c70e86 0x27843788273108a 0x1464426818f107e 0x2674141401f8662) (w 0x594029844281bb 0x27641418b51065e 0x63e13983310aba 0x6a42cb868d12b5)) (q (w 0x1d720d4c287035a 0x2024221815709aa 0x2ec1898845108e 0x222c3b8855d00a6) (w 0xcc41c280590ac2 0x9cc426883f0e86 0x91c2cb868a80b3 0x63c0d480590c4e))) (q (q (w 0x211c404881b0dde 0x21143d1883f0e86 0x2eac1398331109a 0x1c7400f8bbf0702) (w 0xb4c51a401f8702 0x7c35e8b0080b3 0x55e4ce884c803f 0x130c05d81651769)) (q (w 0x1e5c3ba8607098a 0x1e8c018874f1342 0xc3c1108311108a 0x1bcc139883f0e86) (w 0x2f2c426883f13c2 0xcc45e685630ac2 0x104c07c801f0f2a 0x7e4468b7309a2)))) (q (q (q (w 0x2ee4d0864716f9 0x1bcc0b281050442 0x7c4a440f993fa 0x63e3128686803f) (w 0x6ca0d4c7a30505 0x7c4b041ad8436 0x119c1fe401f9152 0x5fc2e141b187da)) (q (w 0x61458b417f8b62 0x8861cb8b8283a7 0x91e16c812b0779 0x1b82143c1fb0dc1) (w 0xc4e19982d98c4e 0x1b7a196c3350dc5 0x1c644af43338c4a 0x104e1bb88f507c7))) (q (q (w 0x25e44ba82d51039 0x25cc5ac88fa8887 0x23f41948b408953 0xb542f184a8898b) (w 0x1c6426282d50da2 0x1e8c39e87410886 0x104c37a885310b2 0x12a63a084a88827)) (q (w 0x2d52268c53711d9 0x3e418745198652 0x27845a88a790622 0x1f043df87a30f62) (w 0x134447840f98f86 0x2e2c1bb856509ea 0x13461bb8b0111fa 0x14642cbc4f511d9))))))) (q (q (q (q (q (q (w 0x181641c8741098a 0x1814303c81d12b9 0x256c268893f0a6e 0x207426246058aca) (w 0x214c42c873d0e82 0x1b1447744c58de6 0x20e43a0851911ee 0x181426286490c0e)) (q (w 0x23f2262c95b09a2 0x1314268c2d5059a 0x7c20983e30e4a 0x14645a386f487c7) (w 0x41405d441386ee 0x181659989588177 0x207441689e11685 0x843eb460785aa))) (q (q (w 0x181c4ae4021894e 0x14dc49f460792b6 0x42345c91d0d0b 0x191c37947478e8a) (w 0x159427a868a8f1b 0x159c2b481588d17 0x1b14342860512ae 0x20bc2f1891d125e)) (q (w 0x56616a881d106a 0x2db4302c35f150d 0x16b44d48bb08f27 0x1f943c989590c8e) (w 0x151c298893f0982 0x564139882d13c2 0x1a2c16a881d105e 0x256c4ae895f003e)))) (q (q (q (w 0x12a20acc3e30c0e 0x1bd442988590f46 0x134447d837714e6 0xf8c20988f487c7) (w 0x104c47e43e389a2 0x131426883e312e6 0x27fc28c43e389a2 0x25d447f844306ee)) (q (w 0x5660ac84d107c6 0xf621f1c14114a9 0x2422209c14105d2 0x1944379444389fe) (w 0x2472262c3830953 0x1462268c9090a16 0x15e401c40f981f2 0x151c3c9457d8afa))) (q (q (w 0x5660ac888c8c0f 0x1bc4526864912c5 0x255c5a288c48d17 0x1e4e0ac86b90d7a) (w 0x25623e4c5311181 0x26a432387d78c0e 0x1f5c2d989a28fbb 0x1e40c0817d0eba)) (q (w 0x1ea41518b1709ce 0x1f241c087dd10a6 0x9cc2b6856b0aca 0x16ce3af856e8303) (w 0x1c7c35e81811701 0x256c35e88c50576 0x3645b8418192be 0xc4426286f302ca))))) (q (q (q (q (w 0x278453c828316a2 0x1f043df87a30f62 0xca416685190f86 0x15ac2b288f106ee) (w 0x14c45c082730ada 0xb3407c451992b6 0x25d447f83770652 0x7c3c981810a32)) (q (w 0x28d207cc15904e6 0x3e44464159859e 0x2dc05a805a81f3 0x20fc3e3851c816b) (w 0x25743b9881c8303 0x146607c895b16de 0x1bc432483811781 0x256c426883f13c2))) (q (q (w 0x59405d475f979a 0xc3c18884c50de6 0x1d0c4f089d916a2 0x2134422883f0f46) (w 0x2ee19882731776 0x2e344288bad0de5 0x256c5bf80bb0576 0x2ee07c85190ebe)) (q (w 0x76207cc14f02d1 0xa0a0a7c14d03e6 0x2ec44641659396 0x7ce13286a883b3) (w 0x23fc43b87210825 0x2d844af4519919e 0x1d0e48e837703b2 0x21b23afc4c10a3d)))) (q (q (q (w 0x104e47a88c50826 0xdcc28785190e2a 0x23d228cc3770702 0xdba3c9c3770c0a) (w 0xf743e4c20901ea 0x1c843ebc14105d2 0x1e4c46788ff10ee 0xdcc18585190a1e)) (q (w 0x1d0c4ae83770702 0x24ba28cc1d9003e 0x159c37847438aca 0x1f762a08bbe8f27) (w 0x11145ba830d0a45 0x2ecc5a8832f0e96 0x1e7c3f488071116 0x1d6c3ae85670aca))) (q (q (w 0x13042d686531672 0x28b43038bd31192 0xe0413986bd118e 0xddc47a871b0d72) (w 0x14644af83810fba 0x24da186c1d9003e 0x1b42197c5170a02 0x1b444ae45198bca)) (q (w 0x255c20f892e8bcb 0x17542ef8503087a 0xb4c39e895d0da2 0x1f74422884c8fbb) (w 0x146448447dd896e 0x543ee895d0ee6 0x764186809b05a6 0xdcc20982d3803e)))))) (q (q (q (q (q (w 0x7c39083770702 0x145c484441383b2 0xddc20988f48a33 0x1dce2b38a0a8827) (w 0x21b23eec1410161 0xdcc46282d30fae 0x104c1b487210702 0x7c185830d0dba)) (q (w 0x16b44db42d383b2 0xda6009843a861b 0xa0a209cb0d13a9 0x2682028c05104ee) (w 0x1f8e24187d78216 0x2842048c1150121 0x1d2c3f1480785e6 0x213635882809093))) (q (q (w 0xc7c19182331581 0x8740a881d69117 0x87619587a483af 0x26de18f82030649) (w 0xc7c192820306e1 0x27064e087a69397 0x10924ffc6430d49 0x12dc21e4a3587d6)) (q (w 0xd8c1b289d694ab 0xd9401449d78dd6 0x103c4d14a7986c6 0x17c421f4a7b881a) (w 0x94011863e963b 0x2cf6033828e9673 0x1e439a4b4185f6 0x2d0e0c285af054a)))) (q (q (q (w 0x51a5a2c75b107d 0x2d4605880ad021e 0xc82533c40b14cd 0xa825a9c11f0232) (w 0x79c30a4b5586f6 0xe1c11286f296b3 0xcec029828296c3 0x65c1ca82b496df)) (q (w 0x2dce32186f696e3 0x2dd632785610de1 0x37e1de80df0771 0x1cee32285ad0e75) (w 0x20725bbc3470639 0x27d60c282c913ea 0x2df6368875b1059 0xd1639b87b50689))) (q (q (w 0x147c1b980b3063d 0xa8a3dac55d0dea 0xb6203ac38900ea 0xf405c42d98682) (w 0xa8c08486f496ff 0x195c3aa4b8b8712 0x1c742f886da8caf 0x1b8c19387b49723)) (q (w 0x1bd44fe85b29727 0x43e08780989737 0xee25d5c1ed0645 0x159452e4bad8676) (w 0x2ec60d28bac975f 0x17025d9c23b0765 0x14c0224bb58906 0xa040fb83b8808b))))) (q (q (q (q (w 0xcdc5a741f7866e 0x1296252868c866f 0xee25a7c3530525 0x52c1404bb98432) (w 0x88c5dc414b82a6 0x2eee13b87e49773 0x2efe174814107a9 0x1bd23e0c8410f81)) (q (w 0x1bd207fc0fd01fe 0x190c30a4bc38aca 0x2f2632986f2978f 0xf641ea869d0e45) (w 0x2f362b58a0a9797 0x2d625e7c33f0dc5 0x55c4ec46738ce6 0x27662f986da82af))) (q (q (w 0x5d2303c7190c0d 0x2f4e147829305f2 0x1b423ebc47b0fad 0x2a2e15f82711516) (w 0x5125eac0e901a1 0x3ac1ed4bd781de 0x18f623b863c97b3 0x7aa5edc2010525)) (q (w 0x136421b4bdd8402 0x115a5efc0f30a9e 0x1594378446788ce 0x9c415c82a097c3) (w 0x18403480d097c7 0x1d042cc83ba97cb 0x1ab22ccc6e31096 0xd543754be784ce)))) (q (q (q (w 0x2fa62a38a871402 0xa2266c4cd16c5 0x525b1c47701ea 0xa25f5c2f905f6) (w 0xc7c19280f50406 0x189419a874897db 0x12a219ac6df0dc6 0x844014421b8436)) (q (w 0xd3c1a880288953 0x12a25f7c28d06a3 0x12a6148828d01e2 0x23825f8c1e90c31) (w 0x2fce45b88e9169a 0x1a925fac3530639 0xcac45b4bf784ce 0x2fee170828e97f3))) (q (q (w 0xe345fd80e51355 0xc43c5818a97f7 0x10f451a843e8f17 0x2ffe3e083ba97fb) (w 0xee2600c0cd0645 0xdec4e341f983f2 0x11ec24386869807 0x1a1e19586e088f7)) (q (w 0x1bca602c65d0de5 0x1a22328c651070e 0xa9a124c6270492 0x6840e24c07858a) (w 0x302e2ae8a169813 0x303658e8a350879 0x2b52607ca6d0de5 0x9c41524ad584e2))))))))) (q (q (q (q (q (q (q (q (w 0x304e2fb843e9823 0x305617b806715a5 0x1b2523c375148d 0x19c1494c178012) (w 0x306e0f486149833 0x2cfa60ec15d02e9 0xdec5f14c1f8e3a 0x308e19886e09843)) (q (w 0x309603382f70521 0x2922613c5611415 0x157c52645b98b72 0x299615c8a649853) (w 0x10fa615c381162d 0x242245c43b0916 0x5745ee40918096 0x30b635b896097bb))) (q (q (w 0x299a5b8c2e716e1 0x16b45254a678bb2 0x124e24d84929497 0x76219bc2cd066d) (w 0x177c4fa41d984fe 0x2ee37680ba93eb 0x1542169c1a305a5 0x19ea2a6c54d004a)) (q (w 0x300a2a8c679006e 0x1bb40ec46798586 0x2ee0d180ba83b3 0xb4a33dc5db0e75) (w 0x8e401c42d384fe 0x300e00981cc8e77 0x20aa617c013039d 0x1002618c61d0c26)))) (q (q (q (w 0x30ce21d843d08da 0x27044e34c35884a 0x30de0f380e69383 0x52407580130159) (w 0x11cc2ab40eb828e 0x5261b5852b01d2 0x30e624484650979 0xeaa61dc04b019d)) (q (w 0x2d1436f4c3d8236 0x227413c889a968b 0x31062f88434987f 0x2c7421e83eb145d) (w 0x2e4418082ff002a 0x204a621c5f1096e 0x1bc428e82270902 0x31164f087c70dea))) (q (q (w 0x1a1c623ca1b164d 0x312e2b980389893 0x1be2626c4971409 0x72a627c7e510a2) (w 0x2b143544c51832a 0x9a2629c59f027e 0x286c50b4c5583fe 0x2040074c578dbe)) (q (w 0xe0413c82a898b3 0x7060e0801498b7 0x9941ef4c0d981a 0x29f61cd8a7c98bb) (w 0x2dfa62fc5f50d59 0x416291851d020a 0x2dfe41788410f1d 0x1dfa630c1410b55))))) (q (q (q (q (w 0x17d4601477f8f0e 0x318e32988ac9807 0x228a08ac1151875 0x11440f64c3b89e2) (w 0xfbc22b4c65801a 0x1c744ec44918922 0x17842e249d985fe 0x19245244c67830a)) (q (w 0x2e8a634c7ff10aa 0x29e45b64ba38e26 0x184a635c53b0a7a 0x8d40f54c6d8df6) (w 0xa20f5c6190c26 0x2b2a637c53f0a86 0x18c430a4acb823e 0x31ce3b2877898e3))) (q (q (w 0x31d603182f3051d 0xa523e0c7c10d0d 0xdb263bc211041e 0x104c63cc20d01ea) (w 0x1b42209cb3d0522 0x11bc25d4c7b96fe 0xb1463d44bb8b56 0x319c35882a498fb)) (q (w 0x23ea63fc7f9135a 0xa4a640c97706f6 0x29e43758c83841e 0x1461678050990b) (w 0x104a643c20d02f1 0x322e1718c8980ce 0x2cf2646c2d1132d 0x14d401440ed81da)))) (q (q (q (w 0x18ac30b4c8f8a72 0x294e1758a529923 0x17a4334841d0ba5 0x78c06280288ba7) (w 0x2f52649c31d063e 0x2f56191831d022e 0x255a1a2c1fd0689 0xc7264ac88d0bbe)) (q (w 0xa408b835503be 0x5f45aa4c9781a2 0x7e264cc2c104f6 0x27f440941f983fa) (w 0xb6c4774c9b8de6 0x1c545f44c9d910e 0xa34183829297d3 0x327e22289b8860f))) (q (q (w 0xd2e1a583490051 0x3286191811701a1 0xcd2651c1231829 0x27f42b48ca58eaa) (w 0x20bc42083130dea 0x329e41689e1098a 0x32961c283131949 0x329c652864f0f25)) (q (w 0x20b442089e1098a 0x5b414644c5905e 0x91e1258246994b 0x2cca653c5431589) (w 0x83c31e4ca98e26 0x18f61ae828d0dd6 0x28da0f7c20303dd 0x1bcc4288cab9082)))))) (q (q (q (q (q (w 0x32be2a48a78995b 0xb2c45c4cb18dd6 0xb1442f4cb385ba 0x2b0a659ccb310c6) (w 0x280c1404ac386aa 0x211451b4a038772 0xdec2dd8cac996b 0x6343bf8168995b)) (q (w 0xee414081f7034a 0x2e5a0d2c33b1772 0xd6c4ea477f830a 0x1a7434a821293ab) (w 0x13d415f8b988d2b 0x6e4403469d8da2 0x106c25683b5087a 0x2241f18a05046e))) (q (q (w 0x10da403c013144e 0x3c259841707ea 0x2ee60b8816d0052 0xf541a38c5b11b9) (w 0x1bb40e2817b100e 0x2ee41f188c500e2 0x2140a08ad300c6 0x10da1f1c013144e)) (q (w 0xa420d84ad08e6 0xf8c12d82610072 0x5040448ad300c6 0x2e5a1f1c013144e) (w 0xf8c47a8807858a 0xb245cb43e3856e 0x252448483e3111a 0x13d4283850b125e)))) (q (q (q (w 0x18c14743e38da2 0x195e32c86569773 0x82c01480e9063d 0x81418e4cb788ee) (w 0xf6c07780291973 0x32de23b8713196e 0x1a9a3f9c7f30b35 0x106c2774cbb84ba)) (q (w 0x32fe103826a997b 0x7340e5820704d9 0x1e0e3c1874c84db 0x1aac351820b04d1) (w 0x330e11686a89983 0xe2662c38d063d 0xeea663c39d073e 0x96c0e24cc98676))) (q (q (w 0x1d243b780b89997 0x2d965b2888c999b 0x29e4667c1710529 0x265403384731512) (w 0x334e25b85aa99a3 0x314266ac47313a9 0x27545dc4c5182da 0x11941f84cd78052)) (q (w 0x10e61fa843919b3 0x336e1b186370dd5 0x337613385eb0399 0x19560c186550b85) (w 0xdba630c72118c1 0xe21b7c025004e 0x14244344cdf8b0e 0x338e496891719c3))))) (q (q (q (q (w 0x339627884f710d5 0x339443384fd1235 0x12fc4974ce399c6 0x339e37a896099cb) (w 0xa3414982f700d5 0x33ae2af894899d3 0x26144ae4ced92c2 0x33b6676892e99df)) (q (w 0x255a678cceb125d 0x299a679c9590b5a 0x25bc4a9896918d2 0x91a67ac97d1272) (w 0x258c4378c29168e 0x23dc4a58931111e 0x157c4a74cf792d6 0x24c24a7c977126a))) (q (q (w 0xa3267cc94b0abe 0x299c4844cfb85f2 0x295c4ac892f12ae 0x256c4b0868b10a6) (w 0x244c67a89748d17 0x33f617c8ca499eb 0xac60b082b10d95 0x33fe2c1857312fd)) (q (w 0x2564680c65312ad 0x25a2682c6f31a07 0x2cf2683c96f1792 0x251c3684d0985e6) (w 0x26364c6895c9a17 0x255c484840b1495 0x295c686c959125e 0x12fc46b4d0f90a6)))) (q (q (q (w 0xb841464d1191b2 0x19142d689f49a27 0x225c46789691a2b 0x345e4bc897512de) (w 0x245268cc5ad0b85 0x291649d896b148a 0x239a68dc16d02c1 0x3940674d1d803e)) (q (w 0x348600f88dc9a3f 0x348e49784f512b9 0x349e2b88d25923a 0x22c2694c7210d51) (w 0x8cc30a40bb8176 0x192467c48b18476 0x253e37a86f3129e 0x34ae00f8d0b11c9))) (q (q (w 0x2f24696ca591699 0x22344ab8959118a 0x348a698c9611a5f 0x1bda691c91d0d8a) (w 0x1bde41689e11a06 0x2572699c82b12bd 0xcec4544d359052 0x1b8469cc8f51a6f)) (q (w 0xffa69dc8511082 0x24721ffc42907d6 0x141c4a44d3d87c6 0x10b423684029a7f) (w 0x350e25f867a9a83 0x1af41d64d4584f2 0x352669f895c9a8f 0x1aa268fc0491a3d))))))) (q (q (q (q (q (q (w 0x33fc01c4d4b8e2e 0x214c39e85e49a9b 0x24122f2c9610dea 0x264a6a7c4f50a16) (w 0xae447e49939312 0xc324c9c993119a 0x334007430d830a 0x354e282892c9aa3)) (q (w 0x12e26aac1770425 0xa3a6abc42d08da 0x14044364d5985ee 0x24246aec92f1ab7) (w 0x3586030800e9abf 0x358e45482bf1189 0x3a6b2c5111291 0x296c37c4047808e))) (q (q (w 0x318e63188aa94b7 0x26326b3c2e11a41 0x7cc3454d6987ee 0xfe401486b90da6) (w 0x3c24d848d07ee 0x23da345c5590b22 0x2c26b5c8f91792 0xc426b6c0a90556)) (q (w 0x24ea188c2730652 0x228a6b7c91509e6 0x27541494d7183b2 0x35be6b789289ae7) (w 0x35d648184ff122d 0x23944bd80bb1129 0x237c5f9887e8177 0x21ec6a288aa92f7)))) (q (q (q (w 0x227444d88ad1142 0x19ec47148ab915e 0x344445b88df10fe 0x22be53f81d911c2) (w 0x22ae45788ab1145 0x24ec46882731a85 0x25dc44c88b512d6 0x22be47489711252)) (q (w 0x233c4b48b4d112d 0x27545314bf392de 0x52e0a581a49a23 0x21b20d2c23b0c25) (w 0x1b44165c8c50596 0x214c6734d438e7a 0x114c01c4ce79a86 0x35de24980389a8b))) (q (q (w 0xa4a6bcc2c50da1 0x172c33e4d7b86a2 0x3a408b80ce9afb 0x360636f895e9aff) (w 0x1bf42954d839082 0x25826c2c00b1afe 0x1b7c41f89e11a0a 0x25e26c4cd331b0f)) (q (w 0x362e493893909ea 0x14aa6c6c3731b0d 0xdac6c7c00b1afe 0xe545854d91945e) (w 0x17d435480b10e4e 0x25742f2882b056e 0x155c07980ef1b0e 0xdcc2ea85710d8a))))) (q (q (q (q (w 0x364e116823b0ab2 0x1d9e36f876712c1 0x16442ce86a91a66 0x47c2ac83731b26) (w 0x257c116823b006e 0x257c6998d8c9b27 0x364c2f885ed1b1b 0x36266c4895e9b2b)) (q (w 0xe467f85f10bda 0x36146c8811f1b2a 0x28bc6a0836b06e6 0x361623984030862) (w 0x352e6a586c90759 0xe540a38a531a69 0x294e08f80370b22 0x1bdc4ae869d1151))) (q (q (w 0x279c109817112c2 0x8cc1b98a53075a 0xdc2c886c5045a 0x17ec2ac891d023e) (w 0x8b42c886c51a96 0x26fc2ea80370476 0x353408f853d0a62 0xed21d6c6fd023e)) (q (w 0x1bde2c880370d7a 0x47c37e83ad0d76 0x35fc6c285310a56 0x28bc201800b0862) (w 0xeb6239836b1a82 0xd408b84590a55 0x34d66998d8294a7 0x1adc6a5c6c119dd)))) (q (q (q (w 0x35fe1d68d4d8a5a 0x360e27781150a55 0x46c6c2c0370769 0x360c36484ef08b2) (w 0x365638e81f288b3 0x3a6cbc04d001d 0x14b46774d9982de 0x14e46bf84591b37)) (q (w 0x116623989ef075a 0x11cc0d88d8f07f9 0x1fdc6cc82949b1f 0x351c17a8d9993aa) (w 0x363c1fb85f71a42 0x1364296847308b2 0x11666bf83ad191e 0x1c9c661c23b1985))) (q (q (w 0x2c46734d478762 0xf041e48695037e 0x2e9411d823303e6 0x323c26c85ff0072) (w 0xadc4ae8d571a8e 0x47c2c186c50bca 0x14dc22c85590a5a 0x17541b98d7f075a)) (q (w 0x17d46cc8d208783 0x179415b83c107ee 0x11cc1b985d51a8e 0x35fc2ac8c8f09b2) (w 0xeb42968d570a6e 0xf0622c811f0b06 0x1d9e699876712bd 0x10c40f983c91ad9)))))) (q (q (q (q (q (w 0x20844c683b1076a 0x164401b848d0936 0x14b41b987670782 0xeb429b8c8f09b2) (w 0x116408f85591afe 0x1d9e4ea828e8783 0xf0437b86bb0781 0x14b46bf8459023e)) (q (w 0x22c41da43ad875a 0x1b24277811b0783 0x11661d6847313de 0x14942c181a50071) (w 0x1b041d68459023e 0x259c0e988cc88b3 0x1cf436888e5112a 0x1e3c47a41d38f52))) (q (q (w 0x26bc44b46f791ba 0x239c467896912f2 0x74c42286f6935f 0x2c6c41988fc83a7) (w 0x2e9638581f29067 0x26ec673cad70071 0xe9e1d483a71377 0x22c42948c3d1b2d)) (q (w 0x227a1d4cb7b18da 0xea261ec3310656 0xe9e1d38c8f0df6 0xe9c1cd83991375) (w 0x1364216847313de 0xeb46c78d9107ee 0x46c08b8d96874f 0xea45c18d468753)))) (q (q (q (w 0x348237dcad716f6 0xea40f082b102de 0xe5c01c42b19a8e 0x1bec33386650562) (w 0x17c42f485f50d96 0xac664785370a5a 0x1bee0a38d6d1041 0xe24ddcce7072a)) (q (w 0x1862576c1e115da 0x2b454e83df0406 0x14ac13082e7022a 0xe456d84530bf6) (w 0x1c8c4dd823b0762 0xea46be8b7a9377 0x26ea1d4c0350066 0xf024ddc3a90d7a))) (q (q (w 0xac44dd8c8f0752 0x14dc64783f7074e 0x3644296853909b2 0x27bc6c78431085a) (w 0xac622c83ad08e6 0xe9e517800d1aed 0x34821d4c11f1385 0xaac1578d11038a)) (q (w 0x185c0268bdd03fe 0xed41d8800f0936 0xff421883a90b22 0x14b4293845908e6) (w 0xe9c6478aed09b2 0xac429281a5023e 0x2a844cd42ab875a 0x47c29281a50556))))) (q (q (q (q (w 0xa420d2c3ad0562 0x13d443442ab85c6 0xd46c242b18a1e 0x3cc07a8292874f) (w 0x24a40ec88a08753 0x14444a943ad91ae 0xf0629980288763 0x21e222cc01f11d1)) (q (w 0x16644c88b500b2 0x23624ddc2c90c11 0x126c33e4adb9492 0x19f25c1c5250c26) (w 0x185430c8c6d88a6 0x185a673c8b103c6 0x35441914d119a8a 0x162433a8ad69a8b))) (q (q (w 0x352a6a3c0390ceb 0x35de5178d6d8a5a 0x35ec100816f1a89 0x46c08f84ee9a8b) (w 0x1bea6bec6c90766 0x330c6be86cb073e 0x14e429681a50e4e 0x35dc517853709b2)) (q (w 0x17a4216843113de 0x13ba1cfc47307fa 0x80419185270122 0x323c1a48d7b1a12) (w 0x78c5768d548df7 0xd241328d451a62 0xe7c1c78391071a 0xdcc2ea83fd0bd2)))) (q (q (q (w 0x323c26c81a508e6 0x330a1cfca2f1aee 0x33ba6a2c0371aae 0xe7c6aac5fb0d8a) (w 0x294a1cfca2f0a5a 0x17d41fe4a53823e 0xdcc6738d889aff 0x341a6c2c537191e)) (q (w 0x258469a8d8710a2 0xff42f78d849a0f 0x11cc1cf8d7f034a 0x12721cfca2f1aee) (w 0xe9401c85890cda 0x364c01c45898746 0x266a67fc11f19fe 0x47c67f88b1158e))) (q (q (w 0x162423984030862 0xe7c1f683eb1a82 0x1b246974ac7834a 0x3616692896106e6) (w 0x1a4c6c4c49d0071 0x1a5634a82131986 0x14ac18d89b31b09 0x16242fa85d5158e)) (q (w 0xe7c1f683eb1a82 0x11cc20185e9034a 0xdcc1ce8d30958f 0x36146be897e9b0b) (w 0xfb451685890baa 0x17a46a0839f07d6 0x14c423984030bea 0x18626becac7034a)))))))) (q (q (q (q (q (q (q (w 0x26fc6be8d8583c6 0xe7c1f681a5158e 0x35f651b88a8958f 0x350c4228d8f91ea) (w 0x5c4054895d12be 0xc6c18c8213037e 0x123435f852b0bfe 0xe40a380990d3e)) (q (w 0xe841c986c10b12 0x6fe00585d50746 0xe863938d450765 0xfdc2c4c6c51319) (w 0x350e563839f0a5a 0x6fc1d086c91319 0x14e426c853714a6 0x6941f683eb0a5a))) (q (q (w 0x2b1c647839f07ee 0x263615f88a88743 0x364639e8d630da1 0x364e45d85111185) (w 0x25846c888531a09 0xe341b9895d0df6 0x350c1d0838d0d96 0x11cc2ea8a53037e)) (q (w 0x14b41f583ed034a 0x323c29b84d90a72 0x36141cf8ac707ee 0xfb40d28ac7191e) (w 0xe8c4e141bf873e 0x1b0469243a199fe 0x1ea439e8d3c8df7 0x2e1c4b086f310a6)))) (q (q (q (w 0x8b40a1821302ee 0x1c944b083b30b56 0x12724e1c95d06e6 0x270c1c780390b96) (w 0xc6c00685ef0d8e 0x175437d852b0632 0x14cc01486fb1a0e 0xdcc69983a10292)) (q (w 0x35040df83eb07da 0x294c23984030862 0x25fa1d0c1a5073e 0x1b044bf49c38d8a) (w 0x14c439586ea958f 0x12725c3c9bf06aa 0x2e1c1c780390b06 0x270c563855112fe))) (q (q (w 0x69452983a10a62 0x6fc1cf83eb07da 0x47c55043a19a82 0x22c44cd831b0a56) (w 0x17e24e1c3ed0c32 0x14b41fb85898b12 0xe7c4e181bf0742 0xe745d541bf834a)) (q (w 0x84c34f8694873b 0xc66295831b0632 0xc6e119822d0425 0x255a1cfc5f107f9) (w 0x20244ac895b15fe 0x36321d0ccf3108e 0xff429b85ed0d6e 0x11cc0df839f0802))))) (q (q (q (q (w 0xe8c1d28d468d2b 0x283e507800e8747 0x10b42f683a319cd 0x27bc20083fd191e) (w 0x11cc0df839f034a 0xe7469843a38d2a 0xdcc01480c501ea 0xd5436986ea873b)) (q (w 0x34d43fd8bf28d2b 0x2a864b08d331b0e 0x2a825c3c5730939 0xe741b986bd0d2a) (w 0x17b42ea800d0d6e 0x11cc20185f10bee 0x6941d189c3037e 0x1a563698d44873b))) (q (q (w 0x34005868b0631 0x1a541d986bb0a72 0xfb41f586b70a5a 0xe8c35e89c314a6) (w 0xe7464781a5037e 0x1a2e17a828e8633 0xecc1a4831902ee 0x342f986b70d2a)) (q (w 0x136429689c314a6 0xe8c1ce86bd191e 0x33d218cc1a5037e 0x1adc35c8d870d76) (w 0x14dc1fb83191a66 0x6fc1b9839d0a5a 0x6960d283a31386 0x6fe4b2865312d9)))) (q (q (q (w 0x6fc324864712c5 0xc661ba88f4837f 0xff21cec8dd118a 0x13d449743a388e6) (w 0x26ba4e1c91d0d2b 0x233c47f82c906ea 0x25e64738979112e 0x1aa24d7c52d145d)) (q (w 0x14dc5174a5384be 0x23841bb88f89543 0x348464588209757 0xfec2fa8d770d92) (w 0x2a3a67ac3a30292 0x27844b0897b1a06 0x1bdc422883f14ae 0x17d467a89790baa))) (q (q (w 0x33d66bb83a30bd2 0x33d258ccb1911b9 0x194c4d44cf5935e 0x239c4b4896f119e) (w 0xb8426c828e99ff 0x5241fd8d2113aa 0x21f44624d058746 0x20b43ff89ad12f6)) (q (w 0x251a683c6d1106a 0x341c15b8b0b0826 0xfec21484ef00e2 0x341e2ea896109b2) (w 0x2c43fb810f0159 0x348441082f3021f 0x341426c895d1a0e 0x26bc1d184310292)))))) (q (q (q (q (q (w 0x33d41d185e90bea 0xe0446e4cf59aee 0xe044674d05918a 0x34142f248e791ce) (w 0x17926a1cb0b1a0f 0x233443a8381058e 0x25846a188e5112a 0x278468186f0912b)) (q (w 0x341437a4d43905a 0x226a6a2c82d13c2 0x24924c4c9891326 0x20a44a888750a12) (w 0x264e58c86f492a3 0x350e15b8d430da1 0xad40ad84d90521 0x34843fb800f0126))) (q (q (w 0x350c4ae40938d92 0x24c6458d2082b7 0x28bc1fd896102b6 0xadc20940938ab2) (w 0x351469586d100ce 0x28bc1fd896112ba 0x17a42fa8093112a 0x35dc0d285d50746)) (q (w 0x2192049ccf50ab2 0x17920adc86909fe 0x97c01c44139632 0x24e4d780928fef) (w 0x24a44ac3811179 0xbcc05740939542 0x25345d58a069917 0x2c646984cf59266)))) (q (q (q (w 0x29fc61f4d2b92c2 0x30fe0ee803894ff 0xa8a698cb7b001d 0x26b446e88c50632) (w 0x29fc4a38d0b105a 0x149458a8038928f 0xdd447e4d438b16 0x20cc0e988e5119a)) (q (w 0x1340388081128e 0x80c1498039001e 0x185429481dd0402 0x13642ea8701109e) (w 0x28bc6478b7b1afe 0x19d40d286bf0cc6 0x11cc4f783fd085a 0x1b0c4bc8d430126))) (q (q (w 0x198c5178c8f1afe 0xff421686750d7e 0x2e94049847313de 0x28bc64783fd085a) (w 0x74e049866308e6 0x23ca419cd310051 0x239648088ef1492 0x184a4a3cb1b13c5)) (q (w 0x13bc365497986d6 0x3040648832974b 0x7fc12c8d108183 0x20ce3938ac90d52) (w 0x209e39388270d51 0x132688c1e10c31 0x3c064852b023a 0xab40cf40c99a22))))) (q (q (q (q (w 0xab60b781610522 0x1fbc04680810611 0x3484156800f009a 0x209c06485290c22) (w 0x10b42f488330066 0x323c4d783fd1afe 0x24c2398a2f09b2 0x2f746b9408d83a6)) (q (w 0x1852064cb150c2e 0x13640648453187e 0x3262398a2f191e 0xf6c1eb82f317ad) (w 0x24c0d280c90d22 0x28bc6478265135e 0x2082064c47313aa 0x3c0268d09011e))) (q (q (w 0x34844ea80c116f6 0x44c1708ba48183 0x1a441ed8a2907ae 0x34844ea80c90182) (w 0xff46bf82650bd2 0x136464789af13de 0x74c0468473145e 0x22da046c093034a)) (q (w 0x232049c8d306f6 0x34144b0408d9542 0x15dc62540c18bca 0x2344d78d548193) (w 0xab66a4891c83a7 0xa32158c2b11239 0xe8436f45e582e2 0x360c364844119fe)))) (q (q (q (w 0x34d442886f10ab2 0xff42f781bf19de 0x14e44d7896113de 0x74c6bb8473145e) (w 0x341a0e9c08d1a66 0xe864b0895d1ac6 0x172c30a820317b5 0x323c35f85fb1a42)) (q (w 0x2342fd8a2f09b2 0x17bc1d145cb83a6 0x231463e88f48c23 0xcc33e47ef91ba) (w 0x23c33e8d309043 0x5ac0b0408f8066 0x3c0428828904f 0x77430a8239104e))) (q (q (w 0x13bc229808f0072 0x14e46478cef1b06 0x25742fc81490852 0x74c2e586111a96) (w 0x6440b0408f811a 0xe433b8b149067 0x28bc2c58c8f0a4a 0x23c214842d0cea)) (q (w 0x74c2e586110bf2 0x20cc0074429811a 0x77430c458b83ba 0xe45178c8f0a4a) (w 0x2bec46346758b06 0x2bec471467791be 0x20ce33b86491196 0x19d60e98675011d))))))) (q (q (q (q (q (q (w 0x19d457c8ae30b21 0x172c308808f0852 0x2e0a33ac08d03a6 0x23c21486750066) (w 0x74c04685cb0c22 0x23744d488c4811b 0x18620e9c961011f 0x232214c613046a)) (q (w 0x13dc43a408d935e 0x5960b286d08b97 0x232308c07914f5 0xbf454e408d9542) (w 0x2f6233ac3d707b6 0x2d2448d40f181e2 0x102c6334a29922e 0x2d26331870095c7))) (q (q (w 0xac449b85cb1249 0x172e33d885a8563 0x84a47dcb8911f5 0x2b6c46d492584ae) (w 0x1bc2472c8e514de 0x2e8449448339066 0x2dee1bd88d295b7 0x2e2646f837711ed)) (q (w 0x23a2522c7ff1489 0x12c0074b9f973e 0x23840ec88ac8097 0x165e2cb88ee915b) (w 0x1a225d0c2b70529 0x194c5c44ba58c3e 0x24125c4c6f51756 0x56e0ad832f0a06)))) (q (q (q (w 0x1d4a197c69f07b9 0x9e40c285ad148a 0x25ac44c88d115b6 0x33fa34fc8e912e2) (w 0x1bc2522cbf314b2 0x221252ccb2711f6 0x234a5d5c88709ea 0x1b8c61e889d146e)) (q (w 0x234e0c28a84913b 0x2a1636882db1755 0x2eae46b84f511b1 0x2622542cb7f1509) (w 0x29ba5bfc6d10d92 0x1e3a5ecc78f1436 0xbec0354bdb988e 0x245a61fc293051a))) (q (q (w 0x2d2e5a589051aa6 0x223447a821d1189 0x311e35b808c843b 0x25ea625c6d70521) (w 0x295c4f088c51352 0x34ba633c845107e 0x25ec63ec8c50702 0x22a24bdc85314ae)) (q (w 0x258446e8cff83b2 0x312c106828e9a0b 0x34c66478c4b8dae 0x34840468a2f09b2) (w 0x2342fb8c47135e 0x194c67c408d8746 0x25ec4728cf5075e 0x2bc601b8af092f7))))) (q (q (q (q (w 0x311e30984290cf9 0x24c267ac2db13c5 0x33d267cc90b09fe 0x257444688f51a06) (w 0x350e69f891c99eb 0x23d26a2c1df001d 0x35264628d4786f6 0x357a6a9c3471a11)) (q (w 0xdec6974d558d76 0x35ea697c8c511ea 0xc92554c3511552 0x20143054d7383d2) (w 0x23ac4da88ba9aef 0xdec46348bb9216 0x32044654d8791ee 0x363613888c49903))) (q (q (w 0x33da0dcc1b90479 0x33de4b589651b0e 0x5826c8cd2f12c1 0x143c4364d9983be) (w 0x294a6cfc91d1b3b 0x1bc2529c66f0e16 0x2c6c3684da1837e 0x368e0c8823c9637)) (q (w 0x36964628a5f1119 0x343e0df8d0f0de1 0x25846868c691291 0x2322634c92f12b6) (w 0x1aa2686c8f9142e 0xc72246c48d0936 0x8a418e4da783fe 0xb1416488809b53)))) (q (q (q (w 0x6e410949919322 0x14144a441b983b6 0x142c4834dab9212 0x36ac48e4dad8a0e) (w 0x36be27f892e9b57 0x285c4624db19212 0x76c4924db391ea 0x2e2437849258692)) (q (w 0xadc17380c09713 0x17542ff826707aa 0x15cc3fb83da8183 0x359c68342e78e42) (w 0x17ac6b3c961056e 0x3065e585d50182 0x2f2c06085f51acd 0x3062ac85d505ce))) (q (q (w 0x246a173c31911b9 0x343218cc9030a22 0xc725e5c6f10ca6 0x1af46c84d0d8696) (w 0x2474286886c9acf 0x13dc432450d9212 0x17546974db589e6 0x36e612f83da9b6f)) (q (w 0x36ee18e822907ad 0x1b7a6dec34705ea 0x295c4208bf31a66 0x17546d0885310a2) (w 0x256a5f9c6b912c2 0x160c66f4dbf8c8e 0x2fce35e8bf299bf 0x323a6e0c5f71695)))))) (q (q (q (q (q (w 0x11cc2008527136e 0x35a26e1c1a5011a 0x149421480c919be 0x32466f897f1b86) (w 0x2fb266fc5250852 0x37162938473034a 0x371e6e1852d1ad1 0x15642ea86c90741)) (q (w 0x1bdc1d889088743 0x27545c488511082 0xec62ff8171052a 0x17ac44182c91b25) (w 0x257468382b70762 0xe8436485d512c2 0x15642398dc70d82 0x13646e183f719be))) (q (q (w 0x37142968537191e 0x370c1fb852d0b12 0x34921d8cd270743 0x2e8420945898742) (w 0x5d45f680c11a42 0x161c20189610bea 0x6942ea85890b0a 0x370c00685270ab2)) (q (w 0x3d407780f30046 0x11cc1d083b10aae 0x141c5d386f08183 0x258436f883f13c2) (w 0x2474699895d12be 0xec4060897f0b0a 0x3061d08cdf0ab2 0x30429883a10559)))) (q (q (q (w 0x2fb46258d208183 0x13642f98527034a 0x17c4201852d191e 0x30435b80c108e6) (w 0xec64db808c8743 0x25846d08d3510a1 0x32420184290bda 0x14942ac84730a5a)) (q (w 0x232064c3a10182 0x14944cd861703c6 0x149c0d283b08827 0x149663489568763) (w 0xe842ea8af90826 0x32464783b107ee 0xf6c36c83d48763 0x30435c83b08827))) (q (q (w 0x17b45c18bf28763 0x2bc41d884030bee 0x3042ac84730192 0x1c4c51540c98742) (w 0x348436989d68743 0x14dc20185f7136e 0x69406489bf0a62 0x1adc060852708e6)) (q (w 0x11cc20140c98182 0x30435d80c88763 0x3262f884028183 0x1616132834b0425) (w 0x323c30c8529136d 0x2a8c0bb85848b13 0x35122c2c34b03c6 0xd2c18f831d019a))))) (q (q (q (q (w 0x323c23981a5011a 0x16222f5c52d1ad2 0x33d22c4cc8f03c6 0x35fc2c4896119e2) (w 0x11cc0d285d5011a 0x14b46b485eb0a5a 0xc741a58d2e8bd7 0x3c6c281df12c2)) (q (w 0x35fc5f680cd0a52 0x323c0d285d5011a 0x17b62f584730d92 0x1a44441c1db1b11) (w 0xd2c33a831d0d36 0x14444a6467584c6 0x359445d469b921a 0x2dfc41689e10d36))) (q (q (w 0x35ea34dc96112ba 0x32c33a869b02e2 0x14ac6c18d850bfe 0x1b242f683ed07ee) (w 0x6942ea85eb13de 0x136429c80c108e6 0x209a2f5c52d191e 0x127401c81df0322)) (q (w 0x33429480cb001e 0x2342c48551136e 0x17e42fd842d07ee 0x11cc0d285eb13de) (w 0x14b46a58c8f0182 0x227450d88e4885b 0x1bda22ccd1d08b2 0x17b642885eb9082)))) (q (q (q (w 0x434209829308b1 0x1a4c10182010072 0x10a46c286430cca 0x13640d2899b1366) (w 0xe7c2968537191e 0x14ac23986bb0be6 0x10b42f881b10182 0xf5c1808a9c8827)) (q (w 0x1c74132834b07b6 0x25ea22cc6bd1b22 0x19fc6ca89610d7a 0x33c01a80331aae) (w 0x1754295841308b2 0x14b46478539034a 0x2c2f885f30362 0x30423986bb073e))) (q (q (w 0x33b46d0439f885a 0x16244b08d3510a2 0x14b41cf8537034a 0x1492209c42d0d76) (w 0x14ac0678035188e 0x23400583ed07ee 0xe7c29c85d50826 0x10b406086bb0a5a)) (q (w 0xe7e0b88290811b 0x23621686b70119 0x165a209c351187d 0x10b66c58bab150a) (w 0x24cc45f81851a31 0x2e7a22cc8871262 0x1b4c25d45259602 0x31842fa8d908977)))))))))) (q (q (q (w 0x162629580910baa 0x6e41a7834b1311 0x20bc01c86d104aa 0x17ec2a88d35093a) (w 0x1b24277858912ba 0x35044f781a50baa 0x361429580cb0806 0x3040a485330052)) (q (w 0x3494239808d06d6 0x10b44ae4589811a 0x10b62ea85f50e42 0x17ec3928a270561) (w 0x360c08685ab085a 0x27bc2c48115019e 0x2c20184311a82 0x524299836b0a56))) (q (q (w 0x11cc04684010182 0x256a216c08d0df6 0x5ec11e823f0d12 0x255c3fd88170b86) (w 0x33cc4b08d35037e 0xe40ed85511a66 0xa46c28551093a 0x52429585330196)) (w 0x27bc06081a50baa 0x10b40648d4106d6 0xedc08d08e6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14757800630218742456355),(3,220456510832658),(15,1144037462735388731),(16,29017208394613598349262876),(24,222656339492894),(34,1072081766720310875290756890643),(35,106663500767381),(37,106663500800151),(40,11363487116369768685587),(42,93091900048575593386844185),(44,6247611085872532137038899719929906),(58,93696436745360302324047897),(70,8707912667962621468869),(71,1720477324451766382),(72,100065961246871),(73,7084387493899240202298),(90,83419239239165634297397269),(93,76775940211555689762717816),(96,1062977620131143877),(100,9187564044324886380741),(110,14056689230934203318292),(111,11806208975238511067165),(115,1071985916682657962),(117,554657893206664477826278998166),(118,7859141737248313286809),(120,9445602264932790018197),(124,1315105519970877477),(127,210015244001311),(128,1270064574820999191),(130,856739739813442738857416294421),(135,4340963073255496175081492915060872),(138,102265051635863),(164,9298167941526634266821),(165,435612607472192712366031549903601534386215),(167,1342130966160039973),(171,562982392772861988),(172,93090424349585941761245209),(173,1117010368755073145),(178,36573843236356631646584852),(185,98967523492005),(191,13208364209916566904867),(192,1715923141182242890),(199,111225787599531549473243213),(210,1062977619862528191),(212,15532428756830967447572),(214,732891937652797083806635180040),(216,13624737989),(220,39549320100205198233345256197312585897),(223,1080992568865448047),(224,101716705083529),(233,1720514708115996782),(234,1878054926790713394),(235,1342104577746755623),(236,1080956278068961333),(237,628949710991521569249382932667),(245,8707921659766498492578),(247,1053946229137195179),(249,77380144857966262831554733),(251,792374714829109685930913316909),(252,11806407135271785529389),(269,1720444884227596335),(270,58035154713018495121809467),(272,113262651236535),(274,11437481256048577101871),(289,111225861386504544165683241),(291,96718234970215894479085593),(292,111225787599531549473120301),(310,594281343638898662748470952072),(323,1711436581904424997),(341,824258248618221716),(342,16644833492),(344,136353804877976),(357,100065759666233),(361,76775939702581303783628841),(364,1711436585461260333),(371,105565599031351),(387,614082641869839596455638401188),(390,108203030301612311140818985),(392,11584848046354197815322),(393,1711436585461309485),(396,1008922878186299476),(397,8707723493685574607012),(406,208915598368797),(407,633898146491870578942523408544),(409,208915598811213),(410,14316384837784073363500),(411,11363487112521276825641),(418,32946032777861764011687964),(421,112163139592379),(424,112162871140533),(427,139101912670395),(436,8560194582591139291289),(437,14228742341),(439,1135019818724311220),(462,105565600006207),(463,828761848849703060),(464,1139547610761879745),(465,13423386818),(467,1144028117624897718),(468,12148048029),(470,76775644937549720843518036),(471,14094177265709348806750),(472,14228717765),(480,123709756637356),(497,931024607972036575738135904341),(511,128107333345477),(521,616558220159672806966648078482),(532,129758144315567),(534,76171477283759818544996549),(540,8560212598639050645640),(545,13422764119),(556,7261682063566814223793992525217878),(563,981897982089142466),(565,1071985916615409820),(568,9445818464106941358256),(573,13577312604388730855503),(581,1044948926493917320),(582,9445818463006825767088),(584,119860459299015),(585,1058468521871622306),(592,34155733437280435375947804),(594,111225344864159682557190192),(596,1067465274222354596),(605,616566683710492424974672396448),(609,216059739791394),(610,13909417057456738754619),(612,1751948089373245458),(614,218259165700130),(616,14228717689),(646,14228717720),(652,13422764057),(658,9371810782839703068731),(678,138553499271380),(680,1144046262788374758),(685,1144037465285902431),(701,9408852905719489896608),(702,123710025162926),(706,40047780603580533267675313730252808360),(709,71031550027285117208395922),(715,963886881375723584),(716,37782510959185164251922488),(729,29017724957496355705962526),(732,115457101710117002365558855),(740,13208440772759499882534),(741,3407821181341525858087600866607128),(745,1085494517682479270),(754,846777897163530409),(757,229261060817021),(758,210569363144829),(770,139103321989309),(771,139103993340097),(772,36573806351875683616440361),(776,255041944849050336551080542231),(792,139104127639708),(796,138554573168874),(797,130857655681133),(798,77380587588830130597200053),(808,1720444884227645487),(810,108202808927172077652664361),(811,1751970081485447198),(821,132507192058014),(824,131407411994782),(825,1062978720179380399),(827,115460902113240587350884446),(828,93696436884977388666372121),(829,34156102471260893316792361),(834,16980287578),(835,1711436585125814331),(837,1121502422705283220),(842,14362288213),(846,1693419987324805173),(847,345765769376034298925217352747141928304744),(858,237501088940082),(891,208920095703165),(918,3800475159739217780754),(919,213859441066002),(920,216058464321554),(921,22971951976621062603735068),(922,218257487577106),(923,220457182003228),(924,224855362748446),(925,131405465313438),(926,3449209),(927,3481897),(928,3547457),(929,117656267776091),(931,213310087823369),(932,213310356422684),(933,216059135492124),(934,217708402933788),(935,220457316237342),(936,222656205258780),(937,233103042428978),(938,213860246470686),(939,23576414872910430543773720),(940,217708537167902),(941,227055728476210),(942,231453774987314),(943,1558297154224300058),(944,235302065684530),(946,3219733),(947,918840439205175444),(949,421968579764885573702909716409178833223698),(951,3186971),(952,3219739),(953,1720444883556851791),(958,3514715),(959,118204412534823),(960,3219749),(961,161083554103324),(963,3186983),(964,3252519),(965,23576045938032805247467550),(966,1720444884228071486),(967,208915598417979),(968,3186987),(969,1720444884026613839),(970,38388006895682099480059957),(976,3416373),(977,3449141),(978,34155954726159423440871465),(980,3449143),(981,2941239),(982,3547447),(983,108202919607636519910236233),(984,3416379),(986,945890769034245210117151350866),(988,23576414949485369715179550),(990,131954281685163),(992,1445724207110955067),(994,14130498728526183071776),(995,3383643),(996,1135011022429913265),(997,3252549),(998,3252551),(1000,3219787),(1003,1765463286167887918),(1004,3416411),(1005,3416405),(1006,8301904129062719357064),(1008,3449175),(1009,1765463285496799278),(1010,229254751731762),(1011,130857655943341),(1013,1058466322244468931),(1015,7084387493899106459752),(1016,72844901930781155104465056),(1017,4685968444013859700768),(1018,3514721),(1019,1085480772847411358),(1020,3383655),(1022,38387453524891683191767078),(1023,3481959),(1026,3416427),(1027,118205620691001),(1028,3481963),(1030,4132561623149539852316),(1031,3187055),(1032,136901613240344),(1033,33854018603831621241389086),(1034,14130714927699797540944),(1037,3481969),(1038,1693419987928547369),(1039,9298240007917838893258),(1040,9372026984762097385631),(1041,208919289897019),(1042,7859249834636969795720),(1044,15033630841),(1045,131957099831405),(1048,25301065836),(1049,115461271246282647860666462),(1053,136347026006057),(1054,7859249836836194402440),(1056,3416445),(1057,136354475868312),(1060,28714792440736857998065692),(1062,11363640238757300838436),(1063,1157557611157856458),(1086,11437553315291949621270),(1089,4827763193918136266123538928591006),(1093,8744810636617775857818),(1098,7822239212209657339963),(1109,39881586526911834102874981430835085439),(1110,72544183090872744565268586),(1111,345766766378200390712891476132107337924734),(1112,129758144225455),(1129,11437445232199628939305),(1139,9297996782744386895935),(1149,8855473088856519991360),(1170,8707732500335073534116),(1186,92367097372725),(1187,475423382946146716321047183454),(1191,945862965659049165430069387326),(1192,136354475966616),(1212,1071986469458575557),(1215,136354475983060),(1216,123159665344633),(1217,15033376855),(1218,15034138745),(1219,136355549855849),(1221,123158725075031),(1222,98964167139383),(1223,6715371514092491055158),(1224,864791195288543289),(1225,1720480623255085150),(1226,117111143178393),(1227,1693419987928932408),(1228,6752269527285920612488),(1230,3121461),(1231,11363739320698083385380),(1232,215509513912350),(1233,2877989338365145890834),(1234,31132717844420014532444178),(1235,1711436585125814325),(1236,1720444884026351671),(1237,869299194237984922),(1238,3383607),(1239,123709756580034),(1240,130857723322411),(1241,1062978719374139562),(1242,14093884488297558319159),(1243,104466155413658),(1244,2878034374362090684444),(1245,4464575970687882510377),(1246,140203773485214),(1247,16980336812),(1248,1764723158218520291320311362822164),(1249,14363033721),(1250,93695551328666912121307177),(1251,93694961032856553415655449),(1252,6287802019077125185725624383627314),(1253,76169411041232688092774554),(1254,140201558532283),(1255,1076469725167837367),(1256,1139516820946329748),(1257,1071985917487964323),(1258,112163139592373),(1259,1153060608667066549),(1260,136905372475561),(1261,1153060608667033781),(1262,1148557009039663285),(1263,1720444882482872351),(1264,3383679),(1265,4686017990757257560120),(1266,4686017992406457630776),(1267,139101912703165),(1268,77380144655277889710006432),(1269,1720444883154198590),(1270,1148524020402397338),(1271,128106796474565),(1272,25301065788),(1273,169881123831858),(1274,36574175502955781330231337),(1275,1139515171880214682),(1276,77380144655278989221634208),(1277,1720444884227965007),(1278,210015244378174),(1279,9445818463007429492847),(1280,139104396091548),(1281,160950945671164982053787009060),(1282,113262516822174),(1283,1720444883154165822),(1284,20737663036),(1285,1720444883556876367),(1286,11363446581224343371796),(1287,8191340768109130113186),(1288,869297544769216676),(1289,108202919607636519910301769),(1290,851281496790900884),(1291,1720444882952658999),(1292,14093884482798926438455),(1293,3137917),(1294,25703719020),(1295,1720444884026400823),(1296,70124486727690471777525896),(1297,70124486754715368412176520),(1298,9445818463007429755055),(1299,8301904120816382165128),(1300,1008923978503880788),(1302,139104395944129),(1303,14228693186),(1304,130307833209004),(1305,139104395894977),(1306,1035945575865442501),(1307,208915598417973),(1308,9445602257235134111805),(1309,11437260579666835972118),(1310,38387453335714659312222246),(1311,38387453349225458194333734),(1312,767549120891854861372280422425),(1313,13208440772759567261734),(1314,5111746645578704141187457295024232),(1315,11437274092115052650518),(1316,1720444884026662999),(1317,13208440772759567261766),(1318,1720444884228071518),(1319,8892393620597372223599),(1320,25502916733),(1321,9408924974858399916207),(1322,8892375602350102462600),(1323,3449191),(1324,115461271246285942704291899),(1325,1400689310483333182),(1326,38386863053415099488682022),(1327,108202919607636519910039593),(1328,93090424309049696622772249),(1329,959370086870974611),(1330,11363487116369903132708),(1331,13208377722364716834889),(1332,563016481123401784),(1333,572025879535648862),(1334,25703718972),(1335,1720444884026400827),(1336,71335294308875746953150634),(1337,38387859353256356664008745),(1338,58337681405927365620793497),(1339,64684320570944889677881480),(1340,139101912670389),(1341,31133049908326391303356434),(1342,140201558548671),(1343,102266796671027),(1344,77380661380308926557708457),(1345,11437274092115052650534),(1347,16980385964),(1348,16980287660),(1349,4464580473187998277668),(1350,1720444882482815007),(1351,14094177263506634424379),(1352,11585127268431583174682),(1353,77380144857964064949215408),(1354,72846562326919315621159088),(1355,981901272838471763),(1356,122609372348567),(1357,1058459725174702275),(1358,123156108107928),(1359,71637414930178279128506504),(1360,139102919368898),(1361,1058450378654703779),(1362,1720444883825385566),(1363,13208364209916567019555),(1364,7527127368819182772372),(1365,7416419872882147139734),(1366,855787295844130979),(1367,12080996517),(1368,116560313409685),(1369,1153058407294894249),(1370,1139547610761666747),(1371,1058450378654703791),(1372,8523206504556082290853),(1373,9445872482560639459512),(1374,873801142920011931),(1375,208915598319645),(1376,1067481766225600674),(1377,1139539911093215405),(1378,132507057873052),(1379,140204377374932),(1380,132507192090782),(1381,122608164495519),(1382,8043735249083731468372),(1383,1013423178809458849),(1384,15532428756830967447588),(1385,7416419872882147139732),(1386,11437373172956055117849),(1387,71939757236704607144108230),(1388,8560226109437932544153),(1389,1144031967324389459),(1390,9445818463007429746864),(1391,9445818460807802511536),(1392,77378373745326615895974041),(1393,108202661326189092441350185),(1394,918833841128644764),(1395,1035927981531652261),(1396,4706088536082561923127191480361096),(1397,7637875394953573073032),(1398,71335294313361752313847966),(1399,96718751479049958145302553),(1401,1121502422638174372),(1402,9187383865151929393302),(1403,1153058407294771353),(1405,1720444882952609847),(1406,1035950524204638402),(1407,109411956125732189210689610),(1409,12986944728737795022873),(1410,1085498367852232860),(1411,8892402629444485013660),(1412,141304224751680),(1413,819747501359702073),(1414,959372835851509917),(1415,1071985916682657955),(1416,96718677547955176495046704),(1417,1044957722989633672),(1418,8781713157803979694253),(1419,11437260581316170539046),(1420,105565599555647),(1421,13872816333525359730792),(1422,9187564030580252770440),(1423,32039412254177979615526942),(1424,210563054059570),(1425,38387010757986372278476850),(1426,2039862),(1427,1720444882952659003),(1428,15034138709),(1429,15034138836),(1430,155585324793874),(1431,1878054926186668085),(1432,2089062),(1433,1153060608600088769),(1434,2039910),(1435,228706942304350),(1436,138554371817629),(1437,29319587364915352709799961),(1438,959370087072440473),(1439,1153058409375342745),(1440,1121513417821560985),(1441,65969227092849154427492348360124604450),(1442,563009333626552370),(1443,3137857),(1444,9445881516151193452734),(1445,123159665344712),(1446,108203546810446375008264233),(1447,1139513522209980564),(1448,67706930276891641863372936),(1449,1004406083547381919),(1450,93696436785893249061896230),(1451,13577600837514064363600),(1452,1071986469458370735),(1453,38387859366772655654682680),(1454,31132717844412317951049746),(1455,1878059874593038386),(1456,115463853326510728799469615),(1457,15906349228),(1458,109962438058089),(1459,14093884491596361588791),(1460,1153060608600088764),(1461,14228070497),(1462,1153060608599883932),(1463,762608846267896463795855704083),(1464,869295345141883030),(1465,1720506457818644542),(1466,1720444884227989583),(1467,869299194237984938),(1468,77379480572492335946268831),(1469,7084387463658375430199),(1470,4464580494080531169330),(1472,2039894),(1474,136897721278559),(1475,71939388288306286689861830),(1477,115463853326510728799469599),(1478,229256563482677),(1479,7932928714642126176392),(1480,1121528811856863416),(1481,7748821407603778041931642973151314),(1482,968384434159239314),(1483,1761334),(1484,704566),(1485,945824576950983527901086203934),(1486,767561210961707746907247755289),(1487,9371810782839703584831),(1489,1139547610694770881),(1490,111225787599531549674766384),(1492,8855473082259450224692),(1493,963886880973070394),(1494,96718677547956825762471984),(1495,314464276250909056229360156710),(1496,6490680577825688097965428208623653),(1497,9372022455321329320094),(1498,108202919607636519910367311),(1499,90069069184355891866329122),(1500,846777897163399321),(1501,1878054926186618899),(1502,1499222),(1503,68009198652322638539915417),(1504,16710942774),(1505,1720444882751512638),(1506,77380144848956864553558189),(1507,129758144053359),(1508,1720444883825385534),(1509,115461049714214774791528542),(1510,1720444883556819023),(1511,208915598417949),(1512,828748653367820424),(1513,9187325324954648723604),(1514,981888085410529426),(1515,123156108132504),(1516,572025879535296571),(1517,572025878461554747),(1518,102266259726501),(1519,554663031731783739946193559688),(1520,1720444884026613847),(1521,11437274093764252966950),(1522,8043739782374401204373),(1523,77380144848956864553558185),(1524,139104395993275),(1525,136901614280841),(1526,112162938249370),(1527,918837140670292132),(1528,1062978718233223331),(1530,1139515171880214698),(1531,77380144857966264442167465),(1532,6863008519275973943350),(1533,7121289991998452179101),(1534,70126184003807081819349128),(1535,14056711752231344865312),(1536,986391685037899923),(1537,72845197051658138817970329),(1538,1720444883556614191),(1539,93696215424967663082061846),(1540,4665409825786960047547858786992264),(1541,14093884482799194873911),(1542,338961285152716275350657272241308573245592),(1543,572025879535271996),(1544,11437233557519181594646),(1545,9187415407943923081352),(1546,7859218298442515480729),(1547,954862087989067925),(1548,959370086870974617),(1549,1071986469458370723),(1550,94569476980901),(1551,1121528813937238169),(1552,11437553318590417379366),(1553,1711436585125765173),(1554,959366237774971033),(1555,1720444883556900943),(1556,14093884491596361900119),(1557,11437553315291949621286),(1558,2039934),(1559,70125113957525223174865049),(1560,1080994766009639021),(1561,8560244123836442230920),(1562,574473699359205628662618013832),(1563,1071985916682657967),(1564,131956429430987),(1565,963869282814042164),(1566,864790092890742843),(1567,75263454537274165730443410),(1568,9187564030580252786884),(1569,9187564039926839845057),(1570,8376949636931952490052127621267486),(1571,76775645045663053291045066),(1572,4686036004055584088123),(1573,1121524412468011156),(1574,1004412131129745566),(1575,38387453497865138430525490),(1576,70126220762172394527023240),(1577,5192893617573520432040601749684385),(1578,864788446912536744),(1579,4686036004055584088119),(1580,873787398823288983),(1581,11437553315291882373142),(1582,77380144655277889710039200),(1583,77380144848943669944123561),(1584,8892344075503913148569),(1585,8634112153374935605300),(1586,7637866384454172639403),(1587,63309635610721404454525846597648892008),(1588,5152326321277028228868244218118247),(1589,1153060608600137909),(1590,628946084324752197003370913966),(1591,15101239468),(1592,1139541563380416668),(1593,2367765),(1594,869298094323507353),(1595,1067454278904684692),(1596,1135012671898730661),(1597,4612231011161266937912),(1598,70730646769477212795895867),(1599,8376890204021711677795964230615062),(1600,9372026958920352137279),(1601,1067456477927940244),(1602,9445872488607349317780),(1603,103915929772194),(1604,76170185867533629189955737),(1605,7121258451955640090760),(1606,13872496541113814360117),(1607,14698586284),(1608,9335137999664885350570),(1609,8670956115124821655739),(1610,126455112474729),(1611,626463553862685261213461602450),(1612,11437553318590417281059),(1613,945824577541351404649922805790),(1614,7896071247043240837177),(1615,264946674347497482404600463388),(1616,65893504672012992762839186),(1617,7859218298442515423265),(1618,846777897163497635),(1619,1085497818096607445),(1620,1139547610694721729),(1621,229256563531829),(1622,314474552710824718271183757351),(1623,139102516650165),(1624,1153060608667197621),(1625,864791194214801465),(1626,230905830973493),(1627,76473745636633229967982779),(1628,1067457577909444781),(1629,72846562344937562890952873),(1630,999917328669417622),(1631,1080961229026295973),(1632,633898146676441610717519790248),(1633,9445818463005819003055),(1634,869298094726373530),(1635,113262516986039),(1636,96718677547956825762471968),(1637,58337459986447837458366600),(1638,22971730593165382785392658),(1639,6936804533563641110676),(1640,9335011869184880877721),(1641,9445818456959444656288),(1642,108314848895157),(1643,7527140877968797434009),(1644,941365035351441603),(1645,1153060609002479789),(1646,72846303896839356083912840),(1648,963853889651261525),(1649,123159665344664),(1650,14361993299),(1651,5152326321881675633140641840980141),(1652,64080005230591513344573586),(1653,123153825914967),(1655,16644833494),(1656,123159664648287),(1657,15705358435),(1659,345766766378200393735279839166572071682150),(1660,1035945575462150246),(1661,1121499673456353444),(1662,1121499673456353443),(1663,1080962877890748475),(1664,126452360929387),(1665,128658296529007),(1666,1144046259231162536),(1668,959372836119945369),(1669,13872771297529086025832),(1670,918840439607877802),(1671,594281949503896141944637423710),(1672,1062978718233108643),(1673,869298094457921700),(1674,4464621031426389106729),(1675,623996742056138889707432247420),(1677,815245002385178787),(1679,102265185853589),(1680,1144037463138140328),(1681,16644890836),(1682,16644751572),(1684,72846562344933714600403120),(1685,628944270603787702757120868456),(1686,115759333183037807350177833),(1687,70730646814520908402647144),(1688,9187528007831352942740),(1689,138554573144173),(1691,98964435640381),(1692,105565196886077),(1693,1724984222479786092),(1694,931024609115860823391748431976),(1695,15033376853),(1696,128107333427397),(1697,15034122361),(1699,105561639608375),(1700,105565331120191),(1702,17114554581),(1703,117661166936149),(1704,986394983572717723),(1705,959372836052836505),(1706,16711745688),(1708,846776247090618516),(1709,10201260105),(1710,14362542153),(1711,14362935448),(1712,959373385405841557),(1713,100067638714425),(1714,15033376841),(1715,76775977078046429478715496),(1717,115461049885357058189426750),(1718,140204377333973),(1719,1144031967324995710),(1720,72543445194081598597414971),(1721,1058450378587398298),(1722,963886881912594516),(1723,15385080012813586153514),(1724,1693419987324641335),(1725,918837140468826260),(1726,208919289897025),(1728,25503432812),(1729,67103463630901187827941532),(1730,1062978718233223341),(1731,8486367065098930667583),(1733,1135043459902242940),(1734,12214247475),(1735,208920095654013),(1739,873787398487720084),(1740,842268249215500451),(1741,136354140438741),(1742,10201538645),(1743,14228324473),(1744,14094393464882962882654),(1745,71938096822548198619160739),(1746,108205576227017358930927714),(1747,855787295844212909),(1748,855787295844212911),(1749,15034122440),(1750,123158725075029),(1751,14362288201),(1752,14362935417),(1753,1720480622986649694),(1754,109961364037717),(1755,70730757666127634998034559),(1756,77380144655278989490118816),(1757,77378373754336014912389295),(1758,77380439803184168775884975),(1759,131949919068267),(1760,9187528010580199375017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29140df8c670ded 0x1b6438f8961056a 0x434623819b0b56 0x45406780350066) (w 0x17540a4852b0a66 0x35041b580c1034a 0x324200800d0016 0x11cc201842d0bee)) (q (w 0x10b435b81db011a 0x1a44441831c822b 0x35044f781a50dd6 0x14ac06589bf06aa) (w 0xdac23980c1022a 0x9540dc4149811a 0x17ec2a8849d0072 0xd546c280cb0292))) (q (q (w 0x26fc6a089ef034a 0x11cc06081150a56 0x25fa0a4c08d06d6 0x52429889ef1b06) (w 0x11cc06081150a7a 0x14c4563808d06d6 0x359a0a4c08d022a 0xdac4df85d51b0a)) (q (w 0x52408a83a10bee 0x66e04684730806 0xd462386bd1a55 0x2c2ea819b019e) (w 0x3241b5852b0a7a 0x11cc20184010bee 0x5241d080c1011a 0x2360a486b7022a)))) (q (q (q (w 0x232060c4f51239 0x1b146cd40c99a46 0x14aa064c0c9011a 0x32208ac0390196) (w 0xdc2064c08d0d72 0x32d44b74149841a 0x2f2465a89688337 0x35ac3798c630336)) (q (w 0x6960f980288337 0x20b439e89e10335 0x36b418c419b9636 0x76e22780388373) (w 0x94215ac20d191d 0x1b8a128c7550f32 0xe3c6dc43198682 0x114c3328612885b))) (q (q (w 0xf0629783c08863 0x2d622c4c8b1156d 0xbcc66b46658cce 0xd245568d988ceb) (w 0x3d423485568d23 0xc7c2958c8f0782 0xfc22abc0cd136e 0x2874379469b882e)) (q (w 0x184c24c8c468df7 0xc7a392c45507e2 0x19b4354482786a2 0x19bc12f823c9107) (w 0xd261a48cb8913b 0x361a45dc1bf0de5 0x1bd43788c810c92 0x24361a58cc491cb))))) (q (q (q (q (w 0x6b24b7c45d0051 0x7445e341ad8306 0x1ecc429830f0de6 0x25ee126868c8f67) (w 0xcc4611861d0f65 0x262641788410e7a 0x120c40c8a571495 0x16bc2e0481988f6)) (q (w 0x26de041800e9337 0x21524f7c57109dd 0x26a44654a2b9012 0xb7442d4a4591c6) (w 0x9dc53d4a8585b6 0x13943f281531152 0x88c241810b0b66 0x194c5218a4b128e))) (q (q (w 0x20d43ff882f0a36 0x33cc2ca89571636 0x54e2ea89590336 0x194c4a386c919e1) (w 0x2564697815312ae 0x194c6d241538baa 0x342c41a87ff19e6 0x7cc1e0419b92ae)) (q (w 0x1ee24a3c721096e 0x2f24241810b05a6 0x27845258655155b 0x278c41a882d0ffe) (w 0x223445482d50da2 0x66c14b8cf30ca6 0xedc2ea895912ae 0x1b244e1415382a6)))) (q (q (q (w 0x183255bcd2f0337 0x14dc55b41d783ae 0x2ab2306c1530baa 0x27845258655169a) (w 0x278c41a882d0ffe 0x22a448e82d50d3a 0xedc5198653111a 0x54c67985d50c1a)) (q (w 0x434071814282a7 0x54e0a989568c1b 0x1f8c5ae84c31775 0x278c37984830216) (w 0x170c41689e1105e 0x20d43ff817f0b82 0x2562261c2d50da2 0x13d4208415382a6))) (q (q (w 0x16ca556c91d0006 0x1f345568a7b0a0e 0x2f24241810b0eb2 0x2784525865502fe) (w 0x278c41a882d0ffe 0x24743298cf30da2 0x1eb441a83e2955b 0x334a400c8010ffe)) (q (w 0x2b1e3908ab78282 0x2004521877f0d29 0x247455682df10da 0x14b46784801884e) (w 0x20d43ff8da50d92 0x232556c6d113c6 0x34244ca89d508ea 0xb6c16f88f510da)))))) (q (q (q (q (q (w 0x175428d8801155a 0x194c0a98cf30bfe 0xf94208408d911a 0x255a0a9c48309ca) (w 0x1c4277408d811a 0x6142e282a7080a 0x20b44d688350ffe 0x13961008c1c87cb)) (q (w 0x16ca046c08d12b1 0x60c2618483081a 0x1bbc08585c30b82 0x251c31783c08987) (w 0x23d426186f30c86 0x1cf428d8595196a 0x34fc34e88350ffe 0x2dbc1c544c3923a))) (q (q (w 0x1d643dd8b430e6a 0xb4c08585b30062 0x1eee2d885af0d62 0xe3407381e30781) (w 0x23d432188dd118a 0x32d437989890c12 0x171a304c73d05aa 0x2006241892f0efe)) (q (w 0x2f40224947979a 0x42022c76f0e5e 0x13a4022874509ee 0x23142e386c9125e) (w 0x1eec1c38183035a 0x1bbc169810b128e 0x109c28d85950c12 0x1cfc3d0883905aa)))) (q (q (q (w 0x20b44d688350ffe 0x16c42d786b10d5e 0x1a744178841157e 0x22a42618d3f0baa) (w 0x464af891d0baa 0x120c022c4f50b65 0x42c2e185c10306 0x2f641a87ff0dde)) (q (w 0x156449783e5172d 0x24742ca80bd0182 0x21b205ec51b0baa 0xb6c16f88f518c2) (w 0x34fc2ac84b7017a 0x11448e40bd923a 0xaa45cb40458b2a 0x424379892f0b76))) (q (q (w 0x426358810b0ada 0xb4e5e684871001 0x32c56284310071 0x23141a389ab17f6) (w 0xdf41c388dd11ea 0x197437983730706 0xb4c02243e5842a 0x34fc1f2851b0212)) (q (w 0x20b43ff89ad017a 0x11648e85d5106a 0x1b4427a82c91731 0x27840228010817b) (w 0x175448e80bd105a 0xc8c08b80388023 0x3c55184310cca 0x78c1aa89b31802))))) (q (q (q (q (w 0x2e5a022c62b137e 0x237451688f511a6 0x442988cf1008a 0x247405e882d135a) (w 0x17fc2ea8957111a 0x21045e74011811a 0x26cc0074045905e 0x26845e7874a8213)) (q (w 0x692169c5610ac6 0x294464941a5958a 0x21044f086f506e6 0x1b4446e882f105a) (w 0x6921f2c2db14e6 0x278437886430a66 0x23d439084b70a5e 0x69441680bc834b))) (q (q (w 0x22342ea852f07ca 0x17fc48e895f1a7e 0xc8a008c011011a 0x14c469f40bd8a52) (w 0x3a008c011123a 0x2f430b405f80be 0x2f61a58c8f03c6 0x324a0d2c3511925)) (q (w 0x265441443e58696 0x10c6008852d0192 0x21044af8a3711e9 0x22a416a86d1105e) (w 0x120e2ea888d0862 0x1bcc1b98585191d 0x14d424180bd0c86 0x44296801f11ba)))) (q (q (q (w 0x1b4441689e1011a 0x223421888a905aa 0x2f600885370baa 0x4405e862f191d) (w 0xe4401c4011811a 0x444ae408d871e 0x78c0b882128023 0x10c66a78d74817b)) (q (w 0x2f61a782630179 0x120e00885f509a1 0x130e17e814107bd 0x4e42d28ac91a51) (w 0x5ac0f0821289d3 0x2f631780bc8ac3 0x3592241c48312b9 0x442fa89090a5a))) (q (q (w 0xee2008c95d0906 0x23a241c32905a2 0x142c48445858d92 0xbc40b881c48b4b) (w 0x1d16004806a8c13 0x1dbe1a5838f07b5 0x1eee56286671629 0x200612f866718a5)) (q (w 0xc7a4a3c20308d5 0x47c5bc42338466 0x4600889609313 0x1aa4d5c1710781) (w 0xbdc6ce4a73818a 0x24744d5852f17de 0x2ab6008895d0bf6 0x23d446e864917b1))))))) (q (q (q (q (q (q (w 0x44556895b12be 0x1cf465a4aad92ae 0x23d448e88a90d3a 0x2ab44ae85d512be) (w 0x2ab6156869d8a5a 0x2bc60338013171d 0x1bcc1be833305a5 0x210440d89e10492)) (q (w 0x9264178835105a 0xadc4548af11189 0x1b446468d791052 0x25244af8cf10492) (w 0x2e3c67742498c92 0x231445480670026 0xb7416282d110da 0x192412489e3056e))) (q (q (w 0x2ab44ad895711ea 0x17e42fd85d50d3a 0x332a124c01112ba 0xe3c68f42d38322) (w 0x50400980b107aa 0x11e401c469d84b6 0xd1c18f85b30d3a 0x231404780890ca2)) (q (w 0x50400986c9015e 0xbc426e85950a36 0x23e379810b06e6 0xc7c2ab8a730529) (w 0xbc42b883471356 0x1bcc1b9808f0b0a 0x23e4ab895b0c92 0x1ea439e83e31b39)))) (q (q (q (w 0x14b448e808f10a6 0x96c01c408f8baa 0xdcc2d983d508f2 0x26b437986511716) (w 0x594416832713c2 0x13c04482710da2 0x2c405788c51ac6 0xbf40a080130d92)) (q (w 0x22a426e85950a36 0x1e14312875082cb 0x29842d9816908f6 0xb5c1388aa70ca2) (w 0xf8e32486f30216 0x1541f1852d1239 0xb6436488c504e2 0x1e8440d87ff13c2))) (q (q (w 0x20bc41a882d1082 0x59443682d70da2 0x175428d808f1152 0x256c32485950346) (w 0x15626e895f12ae 0x17542968d3d1b3d 0x5963648d62811f 0x214c3d4873d011e)) (q (w 0x175402a86f113c6 0x1564ab895b0c92 0x21b2047c52d0181 0x23c49743e38a06) (w 0x17e44ae824900aa 0x342202ac0110bf6 0x2dac047c99519aa 0x23c48e447b9292))))) (q (q (q (q (w 0x9244ae85071052 0x25ea2c2c0551292 0x128601884a10f3a 0x128434ec651172d) (w 0x2afc3788b750ac6 0x210440d89e105b2 0x17544178835105a 0x255c32483b70346)) (q (w 0x1b42250c95f12b6 0x161445484a102ca 0x444ae85fb0baa 0x261402a89490492) (w 0x24ea008c95d00aa 0x444b0405589ea 0x18c09e8ad28023 0x125433e424985ee))) (q (q (w 0x1ef412a8c710c32 0x2cbc59b42558c66 0x8c40af81a08943 0x1b9413083d682bf) (w 0xd5c3754231937e 0x78c60045858a76 0x12f424786128ea3 0x14f431847859872)) (q (w 0x1f163e28bc88f3b 0x16124bdc50f1239 0x14dc5b545858f3a 0x444ae85311292) (w 0x1e7607d812e8023 0x3a4d5c05d001d 0x17ac4174a61810a 0xe6444e45eb8da2)))) (q (q (q (w 0x29ce0118c8e913b 0x1b82556c6c10861 0xbf41ee4af1987a 0x23d446988c495f3) (w 0x1a1c46e4b01911a 0xeac3804b1591ea 0xeae01a80370cda 0xa7e2e2829f0eb5)) (q (w 0x171649384f51271 0x1b044e18d6d0021 0x18744d84b378022 0x21043d88687061e) (w 0x2cdc4ae49b18656 0x19bc1cc8700966f 0x2d76360898496b3 0x1d9a5b7c26107a9))) (q (q (w 0x46c057476785e2 0x80c1b64b758222 0x114c3f3436d88d6 0x1f9e2d68afe88d7) (w 0x23d257fc1911a35 0x217a5bcc8a905a2 0x2dfe46188bd0a12 0x2c22780cf0a55)) (q (w 0x38c0a340cf806a 0x113e2d7873481c7 0x25825c1c6b7166d 0x225446b4b899a06) (w 0x2e3e35e8c7c912b 0x17cc2ea896111ba 0x2cda5cccb83166e 0x17c46d54ba18d76)))))) (q (q (q (q (q (w 0x46c1974ba7966e 0x50405785ab14ee 0x17c42f980190602 0x190c4d8432f8e36) (w 0x23d446987fd0f4e 0x614280886d065e 0x1af4462838104f2 0x102c2f9888d0baa)) (q (w 0x237449785f11212 0x2cdc5cc8ba70d76 0x26c60338d308ffb 0x26c45ccc4fd10d9) (w 0x23744a4892f003e 0x1aec29686b70be6 0x43a3fecb370ffa 0x257a087c06705f6))) (q (q (w 0x2cdc35b89610ffa 0x114c56747fd92ae 0x18641eb83df0476 0x80410782070c2a) (w 0x14bc1e089d5051a 0x2c924d8c71f05ea 0x26c447a832b0f4a 0x256c46e8b37111a)) (q (w 0x13cc48447a58ffa 0x1e94567c5f71363 0x2cac48e892f166e 0x2b3c2ea8b8e8f4b) (w 0x237448e892f12c2 0x257c59b87a51706 0x81c10482928f4b 0x1e965d087a4959f)))) (q (q (q (w 0x291204bc0970099 0x25b444988cb1a5a 0x2e0e35e8b36948b 0x83c0b78725001d) (w 0x10dc2298424971f 0x80c3c287250c32 0x1b5c5c7828d0952 0x5429a8c8f00c2)) (q (w 0x17f4296899509b6 0x2e3e3fe8ba1166e 0x190410786d70951 0x2cdc5c780c907f6) (w 0x25c25c7c7fd0bfa 0x512322c1bf0c8a 0x81c1eb83df0222 0xbd44ea86d3051a))) (q (q (w 0x265429a8c8f1a56 0x18e40648a730a5a 0x1ff45c185d5171e 0x23724b8c7a5166e) (w 0x1adc4b8421d843a 0x33c2114971966e 0xe7c64740cf8fd6 0x31b41b6439f80c2)) (q (w 0x2754254858b1a22 0x5b467e8535191e 0x29cc067839f001e 0x17dc35d82f90ffa) (w 0x136463b40cf966e 0xe8c06483f90c82 0xbe42fb87fd019e 0x1aec63440c9966e))))) (q (q (q (q (w 0x1ff42ea80c90a5a 0x2cdc4b885f70f4a 0x2582064cb370d6e 0x13dc43c40cf8c92) (w 0x19021b6c9291276 0xd4410439f88ee 0x7743de8c088747 0x33c4ad41dd955e)) (q (w 0x25d4324897c819f 0x162e45588ae8847 0x1e963fe80c91a09 0x1ef648484f3125d) (w 0x2cdc35d87eb923a 0x1adc59b87a50bee 0x13e44a447a5966e 0x14b43fec909125e))) (q (q (w 0x1adc69048218f4a 0x20842fb87a50a5a 0x2cdc35d80c9166e 0x336c4df40c992ae) (w 0xb0452e47a58e1e 0x33c44628279030a 0x208647a888d12c2 0x1c4435e88ab91ba)) (q (w 0x3245d08c6b1746 0x13c44a648af966e 0x29124b8c9211266 0x83c1464975837e) (w 0x297617a863c948b 0x22aa539c7a50e26 0x2e0c53985310d76 0x22be59b80c9115e)))) (q (q (q (w 0x2e0e63587111695 0x31a2457c8af12ad 0x2e844ab87a51706 0x175429888af0bee) (w 0x14c469080c9166e 0x7644b048af8192 0x2cdc6e088ae9707 0x21b41bb8b3a915f)) (q (w 0x22a44b0891d1292 0x281259dc8f511ba 0x2e3e1ef83a70222 0x14c459b86bb115d) (w 0x83c37548af8192 0x2e8629d89bf14f2 0x14dc59b86b7115d 0x178444640c98192))) (q (q (w 0xd6c079828e8bc3 0x11dc23786ac915f 0x124072806a974f 0x2cbe59788509777) (w 0x32d25e3c4bf164e 0xb3c02b81a98352 0x2fce3ae8cb4979b 0x1d725fdc6bb1655)) (q (w 0xaf44314c0199ca 0x1c6c36d4c098572 0x308e5fd80c9183b 0x1ab4355862f0cfd) (w 0xd40198c0d1873 0x16ac07783c10286 0x26ba606c71b096e 0x2c744d7c43d07d6)))))))) (q (q (q (q (q (q (q (w 0x1c6c25b8cd3014e 0x24bc27b886c98a7 0x319e3d48cb498c7 0xc0c454888d11a6) (w 0x23d44628c6305f6 0x23744ab8c23123a 0x2f361398bcc98d3 0x247447a88111152)) (q (w 0x31a41728c3d052e 0x30f635d88dd1846 0xc04634c6bb18c5 0x308e611891d187a) (w 0xbb617682e51a09 0x290613c82c31481 0x10fa5e6c32b1799 0x271a2d1c5a3135e))) (q (q (w 0xbe443688a918ce 0x87413c82e70606 0xadc47a88dd118a 0x87435b82ec843b) (w 0x256c4ab80c90db6 0x33c5ec421d9846 0x2fec10e870712c2 0x255c46e88f51846)) (q (w 0x1c7c59f421d925e 0xbd417f8cfe85cf 0x1c7c35b86db12c2 0x2fec064821d11ba) (w 0x303210ec6bb1846 0xbb638d86db18a6 0x281a10ec21d12bd 0x219c1bb8aef168e)))) (q (q (q (w 0x245c47689291142 0x2f7430c47079236 0xb0c42e48678852 0xc0c36d49af9812) (w 0x281e17d86da938f 0x1bcc11f861d13fd 0x211442983b90d0e 0x1f0e1bb832b0f86)) (q (w 0x270602b82bd1381 0x1322154c5bd0551 0x13dc43044c98996 0x21a2265c8d711b2) (w 0x1d7414184bf00ae 0xdb437988530f46 0x229c27e885c80af 0x71c15b80571146))) (q (q (w 0x834321867f0472 0x1bac3528add064e 0x14f44df8a0104c6 0x7c516870719e6) (w 0x132c29287a50e1e 0x29fc35b8a2d0192 0x12e202bc21d0f4a 0x15a25cc6ad15ba)) (q (w 0x2bdc00f40578d76 0x1bac10484b88e0f 0x14ec29e89bf1402 0x235c27888d893ff) (w 0x27fc35d89490e0e 0x1c3c35b80c900ae 0x14c435e821d0f4a 0xa8c5bf4057843a))))) (q (q (q (q (w 0x1c41b687b30f52 0x6ec0b0800f009a 0x26cc36d82b70876 0x149430c8529003e) (w 0x14f4516806f0996 0x2b74212820d064e 0x14c44ff86bb0412 0x26cc55087a514fe)) (q (w 0x18ac37589bf0406 0x14a46cb404d8e1e 0x28c052861902c2 0x2bdc0cf86db0876) (w 0x199c1068aa1009a 0x82456e84250d4a 0x26cc29889ff0d76 0x1c3c37589bf0406))) (q (q (w 0x32402b86bd0c56 0x2cea026c6b7043a 0x2e3c0e340578d6e 0x14ec4f382ff0462) (w 0x26fc1d0820b041e 0x32402b8d0500df 0x15e35b804d043a 0x2592051c8ab19ed)) (q (w 0x28a0ddc97712ea 0x29e467d8a730d76 0x13435b80571742 0x214a02bc21d0a76) (w 0x6fc46e8a8f1802 0x33cc35d891d12c2 0x1bc2c540a394fe 0x15c50380a30d76)))) (q (q (q (w 0x87402686b70192 0x15e10e85310d7a 0x1c4c02686b70145 0x1be35e821d00ae) (w 0x87435d871119c5 0x5c441040a380ae 0x1d72118c2fb051a 0x24c446384bf04f2)) (q (w 0x2a3c429891d0462 0x23744b081bf19e6 0x1bc05186bd0d76 0x13435b89bf0dce) (w 0x87402b87110e26 0x10fc1b5861880af 0x9542b0878503ba 0x14f44df86e70dca))) (q (q (w 0x4c57b8ba30a76 0x2cea037c3030d7a 0x1adc10e80571746 0x28c0378d208147) (w 0x87402b804d0192 0x5bc084404d8d6e 0xa3c146805d0402 0xbec4df86e70dca)) (q (w 0x8740268c6b19c6 0x14c435d8b4b00ae 0x192c4d0404d843a 0x1be17e8c2e80af) (w 0x119a051c21116c5 0xdc63240c987da 0x56e366815a8213 0x26ba0eec70b16b1)))))) (q (q (q (q (q (w 0xc2c292421d876e 0x95625b8c408463 0x18221b6c5b50c89 0x8c3dd43a184c2) (w 0x132e2d6865488cf 0x36f2292c0271551 0x16844004561871e 0x16860c28c7e8b17)) (q (w 0x32da304c0271909 0xe3c6dd46458dd2 0xcbe19782e68cab 0x2a1a06acc9701a9) (w 0xdb2333c71519b6 0xbdc668436d8d02 0xc362ed830c8dd3 0x2ad21adc35b18e9))) (q (q (w 0x9c44e046458c8a 0x35600480d48e0f 0xcd23d2c6ed129d 0x16c45a143138626) (w 0x128632484a0866b 0x25723d9c4b715b1 0x2f1c4be47bb809a 0x2962400c8ff1272)) (q (w 0x44c57a4821965e 0x17dc5898591023a 0x20844b041138026 0x22ae1808b909043) (w 0x9fc00f81131695 0x1eec46e86b719c6 0x24a45ed89268227 0x56443648d791da)))) (q (q (q (w 0x2c9c48a415991ea 0x12dc51248eb91d6 0x208448ac71b0be2 0x2bc401c861d11d6) (w 0x1f9441f885109e6 0x9cc13f88010eb6 0x2f6c49c4801897e 0x235c400893b11de)) (q (w 0x97c1ca80f09003 0x2bc041803900da 0x17cc00c8a770162 0xb9c0a083011156) (w 0x545fe406d8e3e 0x2c625b89d90107 0x17c448440f19b6a 0x1b449784f301e2))) (q (q (w 0x3c613f8801123a 0x76456d89f300b1 0x166198827304fe 0xb9c02c82ff0db5) (w 0x36d449743318e3e 0x2e0a02cc0590bee 0x1284487439595ee 0x24bc25f84f31ade)) (q (w 0x3c41988059072a 0x1564400891d0e3e 0x1662bb85730aea 0x1b603685f10161) (w 0x108c37c86bd11cd 0x2144279891300da 0x24e44be84bf0fca 0x9fc400891d00b2))))) (q (q (q (q (w 0x15d42b985770ab2 0x14c413987bb0226 0x271a02cc8dd0226 0x1644ab40b18be6) (w 0x3c66568b5480b3 0x2f343e188110f52 0xadc358895f11ea 0x1c6c2f886db12c2)) (q (w 0x9fc411895e8663 0x258452c88511082 0x15642ba88d70662 0x15642ba88d70f7a) (w 0x23dc5ed89688663 0x15d42ac833112d6 0xbfc55943318a62 0x9fc03681d9072b))) (q (q (w 0x24744b087bd0e3e 0x15d42b985770662 0x1eec089805911ba 0x2474278894880b3) (w 0x72c11581a080db 0x9e45914113839e 0x257c5ed89608663 0x1342ba855911ea)) (q (w 0x2fac5fe44a18a62 0x1eee38d84b70db6 0x1abc27585bd18b5 0x1eee2f887ba8f87) (w 0x26c2250c4a111b9 0x24bc02685730f76 0x1ec30847bb923a 0x295c0c287c30b8e)))) (q (q (q (w 0x223406787a90fc2 0xcc457d85b110a6 0x1c7c1ca86db0baa 0x231448e87bd097e) (w 0x85417a8961125e 0x15643dd803912ae 0x15dc2b986bd0aea 0x9c45a2404d809a)) (q (w 0x15d61388bf28663 0x1bc41b98643161d 0x115408a46118dea 0x3ae01980ea822b) (w 0x9c415c80f10ae9 0x1eee062832481e3 0x12923dec40d1335 0x1b5414644a58bb2))) (q (q (w 0xbe42fb826c8bb3 0x22342ed8d2e8f87 0x20064ab895b12c2 0x100a06ec0dd0dc5) (w 0x8441b8440388ea 0x204653688e486e3 0x21ea410c2b91475 0xa0a411c2b90582)) (q (w 0x21f45bd48d789aa 0x2c0446e48e78546 0x10ec23684bc91d7 0x361c37a4913887a) (w 0x5e4089494f9796 0x1a8c117826882f3 0x8cc19149758d5a 0x7324bbc0c50467))))))) (q (q (q (q (q (q (w 0x26be12e899b832e 0x4524d9c1a10399 0x3a08ac033006a 0x45406585571ae6) (w 0x270613888a8822b 0x1bca4f9c8530eba 0x28c6c249ff9a76 0x1862512c4550782)) (q (w 0x324c5f680a30a52 0x28b637d89608a53 0x29da2c2c7110b09 0x1dba51dc3010282) (w 0x13446e425784ae 0x13602c84a11152 0x272a02cc22d0d55 0x155c04a81210266))) (q (q (w 0x22cc3838876812b 0x1b6a099c939124e 0x28c65c44a185f2 0x7fc104831c8edf) (w 0x83c20949cb84d2 0xdc606283708827 0x286e37a8a1b0dc1 0x30fa2f0c5e112ad)) (q (w 0xc7406280cd09ca 0x2b8c44640cd863e 0x24bc4848957118a 0x8f60e8823c94b3) (w 0x5222f0c5e11211 0x4520a4c1730f76 0x168c4e341158aee 0x5ce5fd85f70026)))) (q (q (q (w 0x84c379861d1439 0x28941e0864303c6 0x3c0bb841515ae 0x5820bbc4ad0ae6) (w 0x5dc55181e90292 0x45401c85730aae 0x27cc45d414984de 0x12fc0a4817799e6)) (q (w 0x257c4b08d47125e 0x24744628173033e 0x1af43f58bfb0a62 0x28942978c928293) (w 0xdc45f8417397f6 0x5cc0078aa31ae6 0xe42b984530aae 0x4565fd8531022a))) (q (q (w 0x14c42bb80cb0129 0x10540ed8b86812b 0xdec0994173895a 0x351c607413391fe) (w 0x4ce46281bf0266 0x2b6c4be83311169 0x33cc46283270266 0x77c1e041339a66)) (q (w 0x5cc0078133063a 0x25401c85730aae 0x14c435e81150aa2 0x2565fd87eb0292) (w 0xc0c5fe85a914ed 0x4562fb8013138e 0x4ce0f3852f0a51 0x23d44ab80f11151))))) (q (q (q (q (w 0x4cc0bb41498f52 0x25846a3892f097e 0x1af45fd891d118a 0x1c1c4544095812a) (w 0x231448e886d1a8e 0x9c45904133925e 0x67e631891c82ef 0x34cc0df89ff12bd)) (q (w 0xdc08a41db92c2 0x4c1818b750766 0x249c27b8876822b 0xcec383426f9272) (w 0x240446888b510f2 0x28f2198c9291276 0x208c1388371830a 0x233c45988970846))) (q (q (w 0x108e4b4897d11fe 0x9bc1988d390265 0x2541b98bfb0a62 0x52442241338d7a) (w 0x78c31d86df0293 0xecc01a867d0782 0x22c2137c4bf12c2 0x5244d343318c3a)) (q (w 0xcc44ff8ba911f6 0x258449784bf04de 0x1614462891d0846 0x1af4099811506e6) (w 0x4ce5fd87eb012a 0xdcc099853103b5 0x257a04acbfb012a 0x17dc17c86db0e22)))) (q (q (q (w 0x2fec29781a48267 0x351c50e88ba8293 0x1b6c3888d33118a 0x5244b085f705f2) (w 0x2fec3f586bd0266 0x339c1e04133812a 0x4cc08a8c628293 0x2fec3f586bd123a)) (q (w 0x4ce2d6860a822b 0x2fec066852f06a1 0x104a066c115012a 0xd4432080230ea2) (w 0x2fec2c281490a5e 0x45435e80cd1002 0x149c5f64095812a 0x2542f882ed0a5e))) (q (q (w 0xeca066cbfb0fd6 0xbb42bb8bb300b2 0x1c6c35e84b7019a 0x2fec3f580950be2) (w 0x16429783e480b3 0x5cc01c409597f6 0xa43488925001e 0xc7406580c5155e)) (q (w 0x155c297834b17da 0x191404a86390aa2 0x25602c8bfb0fd6 0xd2c12b89770051) (w 0x20a066c4b30b3e 0x20e38f839505ce 0x1b5c32a852f0695 0x15dc01c80cd0106)))))) (q (q (q (q (q (w 0x1c7c3f580950ae6 0x67a04acbfb00b2 0x15cc25685ab0282 0x2541c8838f0072) (w 0x2fec02c871f0fd6 0x5045dd8322812b 0x32fc1ef828f09ca 0x2bcc1a382f50ac2)) (q (w 0x1c7c3f58395012a 0x1646218bfb00b2 0x1b340268bfb0fd6 0x16635d804d97f6) (w 0x16204ac71b0161 0x36fc4b040598d6e 0x363445440cd92b2 0x52635c8058822b))) (q (q (w 0x18520b9c1df0645 0x5620d2c1e30c5e 0x21b20acc91d022a 0x22a449788c515aa) (w 0x9be53686f083b7 0x12f2176c7a91041 0x564454433188de 0xf96077814682b3)) (q (w 0x29da209ca351225 0x804191442387ca 0xeea293cd7b069e 0x4d453a41298252) (w 0x155e16488c48a53 0x9841ea81b70425 0x73c10786a6836f 0x1774484421384c6)))) (q (q (q (w 0x167e00b81c88b0b 0x16a61318171039d 0x2cca2eec6b712b9 0x9c647460b8e0a) (w 0xf2c1e88a768c77 0x191620c83f08c83 0x320a32ac2fd1555 0x4c5fe46918146)) (q (w 0xbac00989ae8e0f 0x66400981c88ea3 0x208e00980a88f77 0x185244bcc950da1) (w 0x24b234bc6970452 0x22ce48d890709e6 0x255a11ec23f0479 0xb144c748b58b0a))) (q (q (w 0x23ee16288f49177 0x1b0449748ff918a 0x20ee41d888c924b 0x8040f6492792b6) (w 0x23d416d888c92ef 0x263e573806e92fb 0x30fa4d7c70b1691 0x4d457c43a98752)) (q (w 0x27ce6a689c2938f 0x220644082df10c5 0x22fa4f9c6c113e5 0x188c3a649ff89ea) (w 0x27cc4ae4a258c42 0xb0e161887493e7 0x26124f9c6b713e5 0x3ec1514a6d8d8a))))) (q (q (q (q (w 0x28427740fb81fa 0x29d6633867894e7 0x1d041408bb116a9 0x32d442587a30f52) (w 0x2a8619d837b146e 0x2fbc034820f0051 0x151453c4aa3851e 0x1baa554c7110dd6)) (q (w 0xc72555c35d0e26 0x2ace1348229045a 0x2b5e247849b0b55 0x13b4212800b0131) (w 0xdc11c84711226 0x10f2159c2b30342 0x6642e880390956 0xf4405680130566))) (q (q (w 0x1d9c0098141026a 0xa440da816d051e 0x6d617e8ad305fa 0x6d40e683cd15a5) (w 0x6d617e8013051e 0xace0b681930395 0xe21e6c00f0132 0x333c01443d19446)) (q (w 0x4ec236847193aa 0x4c569843d0876 0x28141ea45d185fa 0xdc019825b039a) (w 0xf5415781a09227 0x732157c913039a 0xa20ccc19904b6 0x11b4489c9d516de)))) (q (q (q (w 0x1064031843d0876 0x46c09a800f15a6 0xbf40098c510102 0x1b1404c40818bde) (w 0x10742e8805d0d8e 0x17bc0cc80810072 0xaba040c2fd0026 0xfd44ea802904c2)) (q (w 0x106c61942af808e 0x5b45108039079a 0x96c4cd43cd801a 0x105420b80390132) (w 0xf3402382af0876 0x19c02e8063013e 0x6d404082fd0026 0xa42598b2a808f))) (q (q (w 0xd45fe811302e2 0x22404080870026 0x4d45698063182a 0x30d20dac2fd008e) (w 0x4d460a81b5001a 0x4c02380350112 0xd7467440478102 0x28bc21b41b582da)) (q (w 0x12fc49542af8966 0x17dc692446d8982 0x11cc3b344bf808e 0x12fe25f806709b6) (w 0x24744ae82af1a7d 0x2b4c031891307ea 0xffc2fb82fd0026 0xa42157c08f008e))))))))) (q (q (q (q (q (q (q (q (w 0xa22e8c00f02da 0x341fa81a10742 0xb4a2e8c0370ba2 0x11c41fa800f02da) (w 0x27c09d85d10072 0x20417e8013055e 0x12fc044808b010a 0x12ac4ea828c855f)) (q (w 0xb4c01c841b086e 0x244a2e8c00f02da 0x1d9e17e8063013e 0x1d9c569813b08e1) (w 0x105c21b8cd905fa 0xbf400982af0ba2 0xabe25f8089010a 0xfc4232848908b5))) (q (q (w 0x4ec569445b9a82 0x122617e806308cb 0x5c41d0831b0341 0x10dc1fa89d50052) (w 0x4c006841708b6 0x20402385f7166e 0x122425f808b011e 0x12742bc8d3e8637)) (q (w 0x1b0448e895d0aa2 0xffc1b582d30072 0x3c2e8816d1a82 0xbf400986390636) (w 0x23c04480850bea 0x11c2fb8081097e 0xfd4575431b855e 0x78c0f48029001e)))) (q (q (q (w 0xed420d83470646 0x113434d436b8072 0x5b4014800f07ea 0x96c11b81c50742) (w 0xbf400986c106d6 0x2cdc24480d10116 0x21404080470bee 0xc6c045c4bf0112)) (q (w 0x11dc2a741c5855e 0x22c22d8436846f 0x6f401483d507ea 0x2744146809f02e2) (w 0xd740da800f082e 0x23c0428489038a 0x11c2fb8b37097e 0x11e17e80130102))) (q (q (w 0x2062c689f30b21 0x44089843915c9 0x1b1436086bb0b1e 0x204006803916e2) (w 0x11c4d580ac8023 0xe2045c01305fa 0x22a089c16d05a6 0x44c51384890022)) (q (w 0xbf40238655026a 0x2040898b950026 0xbf4056805d144e 0x11c32a81350026) (w 0x2c4c2fb82ac8023 0x2b40338a270022 0x46023801305fa 0x2b40338a2712fd))))) (q (q (q (q (w 0x206023801305fa 0x19041e98cfd1365 0x2042fb86bd15ee 0x195409a82fd0026) (w 0x1ba040c037008e 0x12ac014817104c2 0x4c2f7841d087a 0x11c65e80810912)) (q (w 0x2e5427740818022 0x20409a81131656 0x17451380670022 0x195400982fd015a) (w 0x263c0e64011808e 0x1ba023c2fd0026 0x99c17e8cdd1572 0x6da040c0130022))) (q (q (w 0x83c100820d16ea 0x1bc01c81350102 0xbf40cc826719ba 0x28c65840818026) (w 0x6a2089cb3d0117 0xd5454341a98676 0x15e465e41b58dd6 0x101c20489a2836f)) (q (w 0x7163198a86837b 0x208212dc5e50051 0x229c47988c306f6 0x22e457788b6855b) (w 0x1bca157c89b10be 0x230a169ca8f0126 0xbb442942af855e 0xd12176ca1706f6)))) (q (q (q (w 0x11b454b431b81b6 0x23041bd88f086ab 0x2e7c118809286d7 0xd5423689168127) (w 0xdcc18e80928463 0xc7408b8bb286ab 0x2fe446743a18646 0x27cc11843b59172)) (q (w 0x1ea443e43d395b6 0x290446d43f590a6 0xffe47988c310d6 0x24fa1d7c5ed075d) (w 0x10264b0840793e6 0x2ba21cc4730aa5 0x27c4368445b823a 0x122638f839488db))) (q (q (w 0x50a24ec4990879 0x2c4c0a1c5ab01de 0x1be225fcbfd006a 0xd425d455190a6) (w 0xb9c0a0832f1476 0x2c42197c6bb0d7a 0xf3400744bb8f82 0x4c17b8089010a)) (q (w 0xf3607a8554810b 0x163639a85b10fc9 0x164649c84fd10ed 0x2ff43508ae91805) (w 0xc0c21180350066 0x31c2211c01315ee 0x20f22e8c02303c6 0x4f405445ed8966)))))) (q (q (q (q (q (w 0x17c452a463980ca 0xae413881a88c83 0x1a6e1388a748353 0x1a862f886b90845) (w 0x1d9e13385f51529 0x1f0625b85f50879 0x20f6291845f0dbd 0x6b20e2c1c50369)) (q (w 0x1e453d872f0e8e 0x5fc39f84ff00ee 0xa8408385af0b8e 0x177c2e186b1054a) (w 0x61416488350ffe 0x26ea083c82d135a 0x1abc2ef8a5f0dde 0x614615417f8d66))) (q (q (w 0xd8c37541ad8592 0x21de6508bf48e8f 0x2d2a460c0131825 0x11bc46088c38d76) (w 0x1394100802908e6 0x1c4428f80b30646 0xbec1478063051a 0x230642887d906a6)) (q (w 0x230448c84f11255 0x244e38189609183 0xc7a43bc35310ed 0x263e06882330766) (w 0x1aec118855b1181 0x2cf40a487030e22 0x1c444a4835305f6 0x113430986430de2)))) (q (q (q (w 0x263c01981ed0c62 0x1af448986bb0ab6 0xa438887130e06 0x21dc0ae800f0402) (w 0xa3459e814900c6 0xd4c17d828f00ba 0x244e23b86ea9183 0x21dc10080291182)) (q (w 0xa3c0a4806300ba 0xd4c17d8b3d051a 0x3cc0ae8bd280bb 0x81454480290752) (w 0xd4c375847717aa 0x8c0798bd29183 0x222c0248608931f 0x244c78b6d0052))) (q (q (w 0x266e1a986eb08ee 0x23044d1c5370291 0x1ac5e948c19336 0xea40ae8201131e) (w 0x2a2410085d880d7 0xd4c4d18bd500d6 0x21c2035c8c100ba 0x91c43643a989fa)) (q (w 0x2224263851e848f 0x21643ec8741048e 0x21ca123cc2910a2 0x25241d4824709fa) (w 0xecc01b84570c2e 0x149c1d080b3018e 0xb94013820f0402 0x298c1478bd305f2))))) (q (q (q (q (w 0x338c005800900c2 0x14945e940c78ab6 0x241a989f70092 0x13f443c424780d6) (w 0x91c1b980c712aa 0x1c4c02e83531612 0x1c0c4d1806b0e1e 0x1aec49788c10e22)) (q (w 0x1ae01b83b280bb 0x104c01a80d3012d 0x18240b786d9001e 0x2fac544854b07ee) (w 0xa3c149853709b6 0xb4a04bcb4100ba 0x6ec1b68961102a 0x127c3758b6d0c3a))) (q (q (w 0x10ec41285d50db2 0x17417a82f917d6 0x10ea063c3f70b6a 0x83c00a86eb0da6) (w 0x2a24063828d0bca 0x1a45a083f7082a 0x2002063c5b5012e 0x1baa0ddc5b50c66)) (q (w 0xa3417a81bb0daa 0x31c0078cfd02de 0x16d404b8a8900c2 0x2fac36b8bfc812f) (w 0x16d45448027097a 0x1bac3698bfc818f 0xa342f2820f002a 0x9c5a084bd018e)))) (q (q (q (w 0x1adc04b85b51512 0x31e3d488ea812f 0x31ba0ddc54716d9 0x91e50380671896) (w 0xb9617a871f0db5 0x1bd21b6c2fd13f1 0x6b2113c6f1044e 0x2121d4cb4d0f56)) (q (w 0x4c3e04085882e 0x2bec273887c8827 0x22fa20ac9e1135a 0x9aa25ec8d904f2) (w 0x290443744e783fe 0x176646f88f7118e 0xf6a2f2c1410ca9 0x24aa304c34b0722))) (q (q (w 0x24ec46c8935098a 0x275412d46179272 0xc7212dc2f1161a 0x6540b046558722) (w 0x1b562ae8afa8da7 0xac236bc20f02e9 0x143c49142b18d8a 0x140448846d990e6)) (q (w 0x56e0ad893710ea 0x10643d5c3f70869 0x7562d781d48f83 0xe0e32e83830de5) (w 0x23a2400c1e90645 0x2404468889911a6 0x13dc48f481592d6 0xd240748028904b))))))) (q (q (q (q (q (q (w 0x2bdc4614349863e 0x5242a6871310e7 0x252448e850910da 0x21e62ae894890eb) (w 0x1aec6718af71451 0x21cc2788ce09183 0x21ce4a488c10d76 0x147405c83e91659)) (q (w 0x23063248be087d3 0x141649685051209 0x1c405780eb04d9 0xbb42fb801302f6) (w 0xae41388b4b175e 0x246445e89171252 0x3ae181855b11da 0xc7a136c33117f9))) (q (q (w 0xdc1d98a7701c6 0x17dc009826d006a 0x45c1d940e38606 0x1412176c323063a) (w 0x3ac4a480e309e2 0x1b9c381870f10ea 0x1af40a4854d10e6 0x30ec45340e38d72)) (q (w 0x153402e80e31142 0x38e35d8ce30292 0x136a075c31b0a3d 0x5dc50b414988e6) (w 0x1ae01a806a82ef 0x2a6218dc1810dbd 0x160401c4331892e 0x153617a88ae8a0b)))) (q (q (q (w 0xf641ef822d04d5 0x1c0e17d8bb88b03 0x2f42282c57f0a09 0x28c554487380c6) (w 0x15345b648758376 0x1baa2a6c71306ba 0xd7c62e4237846e 0x36a4135435f950e)) (q (w 0xd22450c3d51b4e 0x1a8a1a4c4770146 0xf72461c6a7079e 0xf7a468c25f0732) (w 0x21da469c1410e42 0x2d3c191804901ca 0x8ac352404986a6 0x14dc5fd40e58472))) (q (q (w 0x2714141887a8457 0x21ee53f8957118a 0x217444f86791145 0x21ec35082af0506) (w 0x21643d187a90e82 0x30b402786f910a6 0x156c36d84db056e 0x1ae425c822b0a9e)) (q (w 0x29fc35b80930d76 0x1c3c35286430d7a 0x19fc0068a70809f 0x167a115c0e50342) (w 0x31c4ab42af812a 0x167e3a1893e818f 0x19e649885651281 0x31c429859f0df1))))) (q (q (q (q (w 0x12dc616822b055e 0x2b74321804f0a62 0x82404986ad0d4a 0x279c1ab8203041a) (w 0x3d4193802914f2 0x1ae435b870f0dd6 0xd9a027c6bb0d7a 0xabe07a897501c6)) (q (w 0x6141c08a5b162d 0x223446e88c50576 0x1ae44ab86bd1152 0xabc55a826712c2) (w 0x190c35d86b70ab6 0x25d2157c70f0d46 0x11bc1578aab0942 0x2e9c2a2853b0a92))) (q (q (w 0x1c3c375804f004e 0x13425b854e809f 0x239a157c4730762 0x1ea405488c500e2) (w 0xcc4298305028e 0x10bc33f86f90392 0x12e430c82b7185a 0x156c064822b0db6)) (q (w 0xabc29b854109b2 0x1ab43528add0c86 0x8341048a7f0126 0xa44f383570406) (w 0x1aec02789d708e6 0x3d435b86b90d7a 0x25c2027c70f0dd6 0x31c42986f91a02)))) (q (q (q (w 0x26408d8bed0126 0x338a04cc3050152 0x2c467141479156 0x263c61681470132) (w 0x10bc005800d0db6 0x3a40518403145e 0x1ae435e80f301de 0x1aec51886b70ab6)) (q (w 0x2c617c828e8133 0x20520a3caf719c5 0x338c45580930dea 0x1d7435a88530f5a) (w 0x250a101ccf314fe 0x232447c894d1816 0x252c60589408457 0x8ac32988f71782))) (q (q (w 0x156c35e86b90df2 0x1d72115c6b70d76 0x8ac42982af822a 0x258435c8cf30d7a) (w 0x8cc1b980390722 0x1af435c8203063e 0x1aec11886b70ab6 0x54212843a86cf)) (q (w 0xd9c4c78703001a 0x28c38784af028e 0x28c435c8a0101d2 0x2a244df86bb0c56) (w 0x4ca1d8c04f0c6e 0x100e32986f91456 0x744201882510dd 0xf6c1b983a70646)))))) (q (q (q (q (q (w 0x1ae4497830512b2 0x1adc61686bb0d7a 0xc16590822a83a3 0x2fb453f84038126) (w 0x30b40e8830100d6 0x1adc2ad8cf30d7a 0x74635c86bb0462 0x2fb453f84030d3d)) (q (w 0x17840e883df00d6 0x1ae467986bd0d6e 0x2d2a0e8c6bb0462 0x18d438780990762) (w 0x1aec3158a311402 0x13c31b8a89137e 0x1c3c0a38b4a8133 0x29fc182869e828f))) (q (q (w 0x8d411983db06aa 0x17840e8867f0476 0x1ae467986bd0d6e 0x10d20e8c6bb0462) (w 0xc8c0f6800d0802 0xd9c10180370932 0x18d430e814703a2 0x280407780e90146)) (q (w 0x1adc2ad86bd0d72 0x1aec118862b1462 0x13c31b8a89137e 0x51e38780990d56) (w 0x3400a84011639 0x263c38180b11696 0x18d435d8099028e 0x2a243158a310146)))) (q (q (q (w 0x13c50080f30c6e 0x51e1cd83da8133 0x2fb455983c30db5 0x7441018b4a83a3) (w 0x2d2a0e8c55b0462 0xbd4134803717fa 0x1af40e8828f17d6 0x28c31a870f0d72)) (q (w 0x1a6450080f301d2 0x26fc35d8a890132 0x13c31586371462 0x214c115896083a3) (w 0x2c46798a7f0eba 0x38c04982310d72 0x1aec0e882670d7a 0x26fc3158a310146))) (q (q (w 0x280407986371512 0x13e35b8099009e 0x26601a80330cfd 0x2c602785f10fd5) (w 0x13e4071c5411291 0x17c448480b1125e 0x2e02027c6bb009e 0x24a2058c90909f2)) (q (w 0x159444c41d1912a 0x111c64f41ed9112 0x8ae2ae8aa48407 0x87610e8c09113d) (w 0x248448f867b1179 0x21ba182c923110a 0x1bc21aac8710b96 0x142443643679712))))) (q (q (q (q (w 0xf0e1c087948763 0x9c4201c2cd1541 0x10be3248a3e884b 0x2f5a21dc5f71119) (w 0x4461ef83d70222 0x217c44d82cf1171 0x16444a9421d843a 0x111e4d1895e859f)) (q (w 0x19c6ac82b50521 0x19c5a8429185f2 0x32d419d8ad0856b 0x151650482808a13) (w 0xb6015802d0cbd 0x1f0a2c8cc6717c5 0x32fc1ef45cb8342 0x15861a38a110ac2))) (q (q (w 0xaaa2a6c54d0c79 0x1aec08742ab80ce 0x116c197410f8032 0x1aec18081411476) (w 0x8961128758865f 0x2aea116c22d197d 0x80443b445b871a 0x3cc544853700c2)) (q (w 0xf7c11683d880c3 0x24c42ed88868403 0x17860098998845b 0x12b6256841b0869) (w 0x342004c00901a1 0xec007400b8016 0x3e061800e8077 0x1a5a026c9f30099)))) (q (q (q (w 0x177c1d440c3845e 0x8be13c8b9c81a3 0x1a821d4c9f30e49 0x1ac419a4635812a) (w 0x18f637688e4866b 0x20422a6c04f0a99 0x22ac21146538dda 0xdf61be86f28847)) (q (w 0xdf232fc37f13bd 0x18dc51846978cba 0x17d435686378c56 0x287a34cc267096e) (w 0x251c0dd469f8c92 0x1a863318547150e 0xf7235ac5f51501 0x1ad2381c14105d2))) (q (q (w 0xdec1b846b5896e 0xa92166c2cd04e2 0xcba1b8c6b10b7a 0x16f64ec88ab0032) (w 0xb32045c08b16d1 0x15ac4fd42cd8c92 0xde409283bc8e1f 0x504390836c824b)) (q (w 0x15a41bf86f486f3 0x1d0e32d87ae8e4b 0xafe15f82711715 0x1e56505865b1769) (w 0x14123d6c26318bd 0x1f0e63087af94a6 0x1a8a0a3c139028d 0x1c023f5c5e9095e)))))))) (q (q (q (q (q (q (w 0x99401447018a0a 0x27541ec83d7027e 0xb1c43648118e42 0xb7c4ae8b25111a) (w 0x257240ac88d10da 0xb6c1608825964a 0x209242ec88d11ea 0x223445482bb05aa)) (q (w 0x43c1978b4a8577 0x22ac35d80190d7a 0xaec42e88151a66 0x21de1fd84da904b) (w 0xd644ea8c6f1316 0x24bc4e18b3d00ce 0x217440a82b70d92 0x20944ae82c9118a))) (q (q (w 0x26e215dc2bb111a 0x1a9a40ac9590c46 0xae447a48258cd6 0x257425b844290bb) (w 0x1b14497882b0d72 0x22261328c6e90f7 0x1c8443d88958d5a 0x37a43dc61d1056)) (q (w 0x1cd44d08a250482 0xa9c13e873100f6 0x103c2068b551932 0x2e442e488f51a92) (w 0xaec4468a59030a 0x255c67989591056 0xa9e49786dd118a 0x276431a84f91211)))) (q (q (q (w 0x1ea452b8741054e 0x2524524885310b2 0x1adc5c489610d7a 0x1aec497882b0d72) (w 0x16f46db86da854f 0x2584153871b012a 0x20ac35c86bd0d6e 0x2e02206c95d054f)) (q (w 0x164231ac90909e6 0x30b447a88c51a92 0x61418082fb1152 0x25744ab88c5081a) (w 0xc0c153440d911a 0xa9e36686bd081a 0x2f9c64a440d8d72 0x126435148998baa))) (q (q (w 0x17c425b86410106 0x1aec49785011212 0x54436871d0c3a 0x20e153882b13b2) (w 0x24ba44fc5011211 0x23a635d84f789ee 0x21b2041c6b90105 0xa9c436440d881a)) (q (w 0x1a9456e867e91d7 0x220e385888291f3 0x2524480c5111211 0x188631089589223) (w 0x24de41585e90885 0x24dc4a1c6c5125d 0x196632c8958926f 0xf9c2408603163d))))) (q (q (q (q (w 0x11b406d85210a3e 0x148627d894287cf 0x180e1c880cb063d 0x24dc362887b1385) (w 0x24de27f894290f7 0x21ec53649479212 0x205432f894290f7 0x23d46a489fd0c42)) (q (w 0x1bcc32c86c710f6 0x196643d86c71a92 0x147232fc52d127d 0x2564264893f0406) (w 0xef41278c990a5a 0x140c2b5891d025e 0x2054362892f09ea 0x14844a4882b0d02))) (q (q (w 0x214c42887d90f52 0x1d2c3cd87790e92 0x21643a0862103f2 0x352446282c50cb2) (w 0x80e43d88f50d8e 0x68c01c82591565 0x9ec0bd818d0ba6 0x3ec46e8327180e)) (q (w 0xef458883b90f3a 0x12dc353823f024a 0x14844a485b50c3a 0x1cf46bc85d50f52) (w 0x1de43a4878710a6 0x1d0431081f90e96 0x2314162865910b2 0x21ec47a86c71a92)))) (q (q (q (w 0x20ac10180f70cd6 0x1ecc2e78c0281f7 0x22a4353888d05ee 0xef4664823f0482) (w 0x1de430e886d025e 0xb1431081f90e96 0x21ec47a86c7118a 0x14844a4882b096e)) (q (w 0x140c4a141258056 0x242407d8125031b 0x1d046bc85d5126e 0x196442988590e7a) (w 0x1b1c6a488f5118a 0xcfc60740fb90f6 0x27845e1865e824b 0x1a9c11f80df0f7e))) (q (q (w 0x13d448e81250c86 0x242425b86c5125e 0x1146bc89370baa 0x20ac30e8d4901f6) (w 0x23d436388c5058a 0x37e290894910f6 0x37e06f86bf12c1 0x37e06f86b912b9)) (q (w 0x1a9207dc4b11105 0x294c33784b70bfe 0x1c8455b85a48407 0x15c434a42419056) (w 0x205415d83e684b3 0x190c08184810ece 0x1bd4113875f0a3a 0x1b744f087c70de2)))))) (q (q (q (q (q (w 0x40e26086211056 0xc9c15b89e90575 0x20fc41686e30da2 0x12dc3e189610206) (w 0x1b7412c893f0b4a 0x50441587210c3a 0x19fa081c2410ab2 0x2fdc247823b0dfe)) (q (w 0x175464a889906da 0x1874120810304b3 0x504415872101be 0x1b444ea898c8207) (w 0x214c661873d096a 0x47c37a88c50072 0x123426183730442 0x9642ac826706da))) (q (q (w 0x20ac06f87210282 0x18e2120c9610c3a 0x97c0148039023a 0x17fc00c86a504ca) (w 0x1c8425a84b70962 0x9ee0f98c6e823b 0xaec4f18643023a 0x1b3436e89610482)) (q (w 0x9642ac8103123a 0x20ac06f87210282 0xdb4101411d8c3a 0x474282825f0732) (w 0x1c8436680df0c3a 0x11b208ec1411056 0x51c1b683270576 0x5040ee80390736)))) (q (q (q (w 0x31842588c6f04ca 0x47455b80df116a 0x40c48e882b0e42 0x8ec1ed42038dba) (w 0x11b435288f9064e 0x187436e82bb0bfe 0x37c45a86cd1056 0x23144c6846c8477)) (q (w 0x130c110832713aa 0x22d4101823b06da 0x318401382650962 0x247408e8ab718de) (w 0x1c8406f81410206 0x12dc48441039056 0x17d428c411d8a2e 0x21b4390861d0d5a))) (q (q (w 0x80e41582670206 0x80a11dc0df12ad 0x20ac081886d023a 0x40c28b886c823b) (w 0x90625b8c5e8407 0x256212cc2031211 0x8ec31088150996 0x190c59b86a286db)) (q (w 0x42c2b486f3127e 0x25ea1ccc6cd0c3a 0x40c436839b98de 0xdb419687b887cf) (w 0x170c52f83990306 0x7cc32189e30de6 0x80c48484b707ce 0x21043ff89e10f2a))))) (q (q (q (q (w 0x1b444178835105a 0x47444682bb192a 0x33cc30e86dd12c2 0x1c841db823b01be) (w 0x99c120411d9056 0x29440a341838e42 0x77439080fb0072 0x774132839a83bb)) (q (w 0xaec368882f1082 0x187425b88990306 0x21b4415872101be 0x146436e811d0206) (w 0x472081c10310da 0x40c12c84b70f5e 0x24ba081c82b0c3a 0x2d7208ec6c109f6))) (q (q (w 0x446b141dd8206 0x40c4c141f39052 0x54c14e87e48407 0x1ce419687cf0f72) (w 0x292c2b182231092 0x188c5528a431792 0x1ffc4f08c2712b2 0x20bc41a882d1082)) (q (w 0x8ec06f8cf30c42 0x109c0818949076e 0x5920a9c1dd12c2 0x145448e886d011e) (w 0x25240a986d10a0e 0x54e101892f0206 0xda20b2c2031779 0x2b212cc41707ee)))) (q (q (q (w 0x964025829d80be 0x28f41c088dd0642 0x1cec6d1817b190e 0x4540e6891d140a) (w 0x141c01b8033155e 0x1bc008801305fa 0x231441481f3008e 0x2584081894902ca)) (q (w 0x99c2ea8203125e 0x54c5c4882b192a 0x252448081dd01be 0x1be2ee804b8206) (w 0x25720a9c0831291 0x2582041c04b0106 0x12c4ae806f170a 0x1be025895d02a6))) (q (q (w 0x20c4a482a70761 0x2474025895d01be 0x307c2f9810e8107 0x356c0b2c6bd02a7) (w 0x20c35d892f084e 0x20e415804b12ba 0xbd40418b911211 0x20e025895d1056)) (q (w 0x30443d4885306cd 0x223415d8077030a 0x25844ec892f118a 0x1adc35d86bd10da) (w 0x20ac11d80df1156 0x1b74025895d00de 0x37c0831152 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14757800630218742456355),(3,220456510832658),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(8,905329640121639065),(15,1144037462735388731),(16,29017208394613598349262876),(22,13503521126143666995231),(24,222656339492894),(29,13020446739),(34,207266330976285),(35,4706088541220902511881684694409369),(36,9335034388832285180068),(37,1053948424066375789),(38,1121522765751042260),(39,16980582641),(40,11363487116369768685587),(42,1144031961552986197),(43,14462756321575989264414),(44,136904634491092),(46,139104932552885),(47,959373384130699413),(48,9335011870834148286613),(53,1144028117692047542),(54,15034122327),(55,1053952826676322413),(58,93696436745360302324047897),(64,596757225156414555084433989785),(66,4706051406344565178882789412642967),(69,1153060608600088757),(70,113262651236539),(71,117110941851801),(72,100065961246871),(73,1144019870952112191),(74,1121528813467279513),(75,344407132413691497230870553511148297560167),(76,1144045712696983711),(81,1941693),(88,16711745633),(90,83419239239165634297397269),(93,76775940211555689762717816),(94,8892389092256921264297),(96,14228070487),(97,1157557611157397679),(99,15533194443543337681064),(100,119860593516741),(102,139654084771951),(103,139654083764327),(104,38387859366772102945759273),(106,9335034398176925941915),(110,4611956265194912890900),(111,128658363621485),(113,16980287584),(114,9445818463007429484711),(115,1071985916682657962),(117,57491321833104643008821926950787825716),(118,7859141737248313286809),(120,767561212363858469187100270645),(124,1315105519970877477),(125,77077913394049358902075568),(127,210015244001311),(128,1270064574820999191),(129,8634089642523490197613),(130,856739739813442738857416294421),(131,113945723106197227126054953),(132,932356736383549611),(135,75263491484806059574755481),(136,77379517465979383585308824),(137,9445872493555353034905),(138,12215287859),(142,17113751649),(146,4686036005153149534237),(148,96717644530288698296041501),(153,13355938164705535516714),(161,77379554490082915851157656),(163,77380661308229890700869791),(164,14295867540),(165,435612607472192712366031549903601534386215),(167,1342130966160039973),(169,616566985203964959748370374809),(171,562982392772861988),(172,93095110394604895396364348),(173,136353804779672),(175,126456052408487),(178,75264524561030878875525273),(185,846779545894019226),(187,38387010757986372681130037),(188,4706088536082561941140490478174344),(191,886403455987681030135773323305),(192,1715923141182242890),(193,8892393616748611903657),(198,15503138841),(199,111225787599531549473243213),(204,70126220802706440843501704),(205,14228578425),(207,14363033752),(210,1085498367852109997),(212,562985691240636436),(214,93696437038120666986373161),(216,13624737989),(218,1153060608667295931),(219,1013428127551529110),(220,123159531028601),(221,1153060608600187068),(222,31132533399492327435911186),(223,1080992568865448047),(224,101716705083529),(226,1153060608600187067),(232,9371900854832250650687),(233,1720514708115996782),(234,1878057675569782834),(235,7342970122034726864140270297251879),(236,1080956278068961333),(237,11437945196087818256446),(245,8707921659766498492578),(246,9371927866528571777064),(247,1053946229137195179),(251,792374714829109685930913316909),(252,11806407135271785529389),(256,633897842784581568847011946656),(265,596759038582046463027678879880),(269,1720444884227596335),(270,864791196094103609),(272,113262651236535),(274,980542206960569807405618446366),(275,210015244501039),(277,14093884488297558581339),(278,8486466136593211924566),(279,93696436884974090198638617),(280,119861130461267),(281,103366643802266),(283,77380587516763741741351068),(285,128651249950822),(286,8781505959233354866731),(288,77380144848953015792959657),(289,111225861386504544165683241),(291,9445854485755859476633),(292,8301940156211544694937),(296,33852800929542432855785502),(298,9187564039926101622980),(299,77378779596215884843425952),(300,70125630596977421876273305),(301,959378883769442473),(310,594281345041031378328207564936),(311,572025879535534140),(317,633898146676459634463287673025),(323,1711436581904424997),(328,9187464954135887290521),(334,64382458059931005006037128),(335,8377521562812139998024433421180951),(340,767553957849565963395292086294),(341,959367338091905177),(342,767590531287203668072459927574),(343,1896115510761504850),(344,136354945728664),(345,70124486763725866201800840),(346,554661519984123328310537298056),(349,1135035760232996921),(351,115463853326546462927396895),(353,9150269673678358126647),(357,100065759666233),(358,38387564200831634094071849),(359,1135030265762218108),(361,14094177265709348806766),(364,1711436585461260333),(370,1121523865665151157),(371,1121523865665151129),(374,76773873942032803559751850),(386,4868357730335843326791920290250802),(387,614082641869839596455638401188),(390,13208377722364716572713),(392,11584848046354197815322),(393,1747605571018563643),(396,208915598319661),(397,4612172458870298001482),(407,75263934206669875984933000),(408,122608902586519),(409,208915598811213),(410,983018086744087255410736029737),(411,11363487112521276825641),(418,32946032777861764011687964),(420,130305081458875),(421,112163139592379),(424,112162871140533),(426,4746653350453054897094785000423448),(427,139101912670395),(429,106115020071065),(431,77380587593328782422245536),(437,8043645207329901330495),(439,1135019818724311220),(440,93695551495308344738373654),(444,8892344059559786389657),(446,1720444884026400815),(449,1720444883556589615),(458,1153058407294967977),(462,105565600006207),(463,138554573168812),(464,76775607953990680858509482),(465,1144046262788341919),(467,1144028117624897718),(468,72544257098552912358441155),(469,633902378027445689815859151030),(470,76775644937549720843518036),(471,7084387493899240710238),(474,9298023806544864845878),(480,15101288620),(481,38388006895682099278700597),(486,1135026967093543101),(488,574466444697343664533032648840),(489,117661972283475),(497,10201538647),(498,123158188531870),(500,470967246921798504382763877910341709160466),(506,14130777950053544157206),(511,767590531287221683572158758999),(513,38388006751547119590850601),(515,2089050),(516,1032282),(518,1121524958465204248),(521,8892344063958369771673),(522,124826276740063985788190775),(529,41377110003993686324852680624795099289),(530,4686035980413466746921),(532,129758144315567),(534,77380144655277889911382176),(535,314470925933212747048526692390),(536,117661972889721),(540,1135030266031022236),(541,136904835670056),(545,13422764119),(547,16711901308),(551,1787985683558973458),(556,7261682063566814223793992525217878),(557,9445872482560438108343),(562,60755643707602818621972628),(563,1085496716369977517),(565,1071985918628978861),(566,563016480854605880),(568,61662338072320388378099860),(573,1008912431551029369),(577,96718529974004236287385648),(580,1121520015763841193),(581,1044948926493917320),(584,119860459299015),(585,1058468521871622306),(590,8818588616709818097800),(592,1153058409375244457),(594,111225344864159132801376304),(596,1067465274222354596),(598,8560302678328783478980),(604,633898146602654643219580125360),(605,37782916652443498103365680),(606,963872587053187123),(607,42540001953665783165231753819929641096),(609,77379554359467530467483801),(610,13909417057456738754619),(614,218259165700130),(616,14228717689),(626,11476992165),(627,1080961229026320552),(628,72846488553453819128053921),(635,14361993241),(642,140202833862830),(644,4611978783193049743396),(646,14228717720),(658,855786745685713044),(659,7527113854721228750996),(660,58337681405927365620785305),(674,4611956265194912890916),(678,9445872513347166339253),(680,1891581669866717246),(683,100063678767145),(685,1144037465285902431),(688,5192913425217062210271895998496928),(698,4612127416275209478197),(701,9408852905719489896608),(702,123710025162926),(704,633897842784581568847280406688),(706,109959283810407),(708,1062978717293699247),(709,72846451614928575923609761),(710,126045163873535462872596498),(712,4611978786491718869030),(715,963886881375723584),(716,37782510959185164251922488),(719,119861129764959),(720,1022569604983119101293452664854),(721,9482671412710016098440),(722,13422764117),(724,72846340749793457857699976),(729,29017724957496355705962526),(732,115457101710117002365558855),(734,9187564039925564620953),(738,1135024768069632121),(740,13208440772759499882534),(741,338961118958580175856539915184458863755400),(744,1139541563380555949),(748,767592344675951105515920867415),(752,7416415369282519769238),(754,8301940162808614428822),(757,7084387462562756493368),(758,8301994212603360493704),(769,986394433884217503),(770,139103321989309),(771,139103993340097),(772,77378779596215884910428319),(773,1148557008972718273),(774,105563922063512),(776,14094370921041806483550),(779,933483565708962253147846688854),(784,128651249950797),(792,139104127639708),(794,16711745621),(795,139104396091617),(796,8301994186211859808392),(797,14698586317),(798,115461271246285946395549790),(800,9187564039926101622920),(802,1040442578087477443),(808,1720444884227645487),(809,594280739175979822393152225340),(810,869298094726267039),(811,1751970081485447198),(815,15101239386),(818,1085497268340482223),(819,139104395993269),(821,132507192058014),(824,131407411994782),(825,1062978720179380399),(826,918840439003775129),(827,115460902113240587350884446),(828,8486484176281428344927),(829,34156102471260893316792361),(834,16980287578),(835,1711436585125814331),(837,1121502422705283220),(840,130304276013204),(842,14362288213),(843,1720444883556638767),(844,77380587593328782959190185),(845,38388006850631809085382681),(846,1720493263679266863),(847,14093884491596093202487),(848,9445881522748665979105),(858,77380661380305077797249193),(873,1040424983753687203),(874,14093884482799194824759),(875,130303403532450),(876,1080980469003001968),(884,1139527815861182617),(891,208920095703165),(893,572025879535648830),(896,9445881514501254660270),(897,77379554359468630448930969),(899,574473699359187614264108327065),(903,1720444884227907663),(914,1720444882751332383),(918,3800475159739217780754),(919,213859441066002),(920,216058464321554),(921,22971951976621062603735068),(922,218257487577106),(923,220457182003228),(924,224855362748446),(926,3449209),(927,3481897),(928,3547457),(929,108203546796935026034991177),(930,954852741670437013),(931,1153060608666935469),(932,213310356422684),(933,216059135492124),(934,217708402933788),(935,220457316237342),(936,72846340826355751168843929),(937,233103042428978),(938,213860246470686),(939,23576414872910430543773720),(940,217708537167902),(941,227055728476210),(942,231453774987314),(943,1558297154224300058),(944,235302065684530),(946,3219733),(947,8892402623947866644649),(949,421968579764885573702909716409178833223698),(951,130304880107693),(952,3219739),(953,1720444883556851791),(958,3514715),(959,118204412534823),(960,3219749),(961,161083554103324),(962,8855500134100294574284),(964,3252519),(965,23576045938032805247467550),(966,1720444884228071486),(967,208915598417979),(968,3186987),(969,1720444884026613839),(976,3416373),(977,3449141),(978,115461271246303540729077822),(980,3449143),(981,8560248631284561658051),(982,77380144848943669944098985),(984,3416379),(985,72846340934452039373889689),(986,945890769034245210117151350866),(989,574474001110883039772300050585),(990,13208364209916567281731),(992,8560329698827103183043),(994,314469112544483328403635109920),(995,3383643),(996,1135011022429913265),(997,3252549),(998,3252551),(1000,3219787),(1003,1765463286167887918),(1004,3416411),(1005,3416405),(1006,8301904129062719357064),(1008,3449175),(1009,1765463285496799278),(1010,229254751731762),(1011,13355951675504417628234),(1013,77380144857966264375173321),(1015,7084387493899106459752),(1016,72844901930781155104465056),(1017,4685968444013859700768),(1018,3514721),(1019,1085480772847411358),(1020,3383655),(1022,15034138824),(1023,3481959),(1024,1058449279075770522),(1026,3416427),(1027,118205620691001),(1028,3481963),(1030,4132561623149539852316),(1031,3187055),(1032,72846082585455016682127541),(1033,33854018603831621241389086),(1034,579393721339162456438645964828),(1036,314470926117869365361472430159),(1037,3481969),(1038,1693419987928547369),(1039,9298240007917838893258),(1040,11437274093764252966934),(1041,7416352313939464470676),(1042,72846488539946319787458718),(1043,918838790139060378),(1044,15033630841),(1045,131957099831405),(1048,25301065836),(1049,115461271246282647860666462),(1053,136350717059177),(1054,114860718573288765310738458),(1056,3416445),(1057,136354475868312),(1060,28714792440736857998065692),(1062,11363640238757300838436),(1063,1157557611157856458),(1070,105556941922357),(1075,1062978718233215141),(1081,828761847775830152),(1082,9445872513349985247413),(1083,117111747322004),(1084,123153825914971),(1086,11437553315291949621270),(1088,7084306412612870471737),(1092,1085491219550183601),(1093,8744810636617775857818),(1098,633898146602654643769939984577),(1099,1693479915003781176),(1102,9408924951216685138086),(1103,13422485529),(1104,594269556538388465365521072288),(1109,1121528811856863385),(1110,72544183090872744565268586),(1111,106115221594269),(1112,129758144225455),(1113,1008923978503880800),(1114,126457259958377),(1117,819747499278868537),(1120,14093884491596093415511),(1121,72846562344937562891100349),(1128,77380661380287484470354080),(1129,72846082535912671599263897),(1131,93090424430650735255265330),(1138,945862965659049147835735859294),(1139,767580859659038056000489144342),(1140,16710803481),(1141,9187532517472388096024),(1148,5192925804921273150664215358734510),(1149,105561236906039),(1151,105565331071033),(1152,13422764129),(1158,918840439406518426),(1160,15034024057),(1161,140754468577468),(1162,9187564045975026213039),(1170,2089046),(1171,136355549347945),(1185,1892438),(1186,92367097372725),(1187,15503786105),(1191,115461049885357061880930398),(1192,136354475966616),(1207,11544002637),(1210,633898146602654634422681567400),(1211,1053937981793280162),(1212,1071986469458575557),(1213,14228070425),(1214,105564391546937),(1215,136354475983060),(1216,123159665344633),(1218,15034138745),(1219,136355549855849),(1220,9445737374571684036767),(1224,864791195288543289),(1225,1720480623255085150),(1226,117111143178393),(1227,1693419987928932408),(1230,3121461),(1231,11363739320698083385380),(1232,215509513912350),(1233,16980582619),(1234,31132717844420014532444178),(1235,1711436585125814325),(1236,1720444884026351671),(1237,873797844385079445),(1238,3383607),(1239,9408924974309583626430),(1240,13422485589),(1242,14093884488297558319159),(1243,873798943896707223),(1244,2878034374362090684444),(1246,140203773485214),(1248,12080046131),(1249,14363033721),(1250,93695551328666912121307177),(1251,77378373754329416634458265),(1252,6287802019077125185725624383627314),(1253,7084405511049885106344),(1254,140201558532283),(1255,1076469725167837367),(1256,1139516820946329748),(1257,1071985917487964323),(1258,112163139592373),(1260,136905372475561),(1261,1153060608667033781),(1262,1148557009039663285),(1264,3383679),(1265,4686017990757257560120),(1266,4686017992406457630776),(1269,1720444883154198590),(1270,1148524020402397338),(1271,1013430327111630998),(1273,2089179),(1274,36574175502955781330231337),(1278,210015244378174),(1279,963870383936282678),(1280,139104396091548),(1281,160950945671164982053787009060),(1286,11363446581224343371796),(1287,8191340768109130113186),(1288,869297544769216676),(1289,108202919607636519910301769),(1290,851281496790900884),(1291,1720444882952658999),(1292,14093884482798926438455),(1293,4686036004055584063548),(1294,25703719020),(1302,1143983032211701822),(1303,14228693186),(1305,139104395894977),(1306,1035945575865442501),(1307,208915598417973),(1308,9445602257235134111805),(1309,616562149537548458132774264968),(1312,11437373174605591011353),(1313,13208440772759567261734),(1314,1067456478129332397),(1315,11437274092115052650518),(1316,1720444884026662999),(1318,1720444884228071518),(1319,8892393620597372223599),(1321,9408924974858399916207),(1322,8892375602350102462600),(1323,3449191),(1326,77380587629365828529954997),(1327,108202919607636519910039593),(1328,968380583385440407),(1330,11363487116369903132708),(1331,13208377722364716834889),(1332,563016481123401784),(1333,572025879535648862),(1334,15503982713),(1335,1720444884026400827),(1337,8191322751508845600905),(1339,64684320570944889677881480),(1340,139101912670389),(1342,140201558548671),(1343,102266796671027),(1344,77380661380308926557708457),(1345,11437274092115052650534),(1346,756688308402659385),(1347,16980385964),(1348,16980287660),(1349,4464580473187998277668),(1350,1720444882482815007),(1352,11585127268431583174682),(1353,77380144857964064949215408),(1354,72846562326919315621159088),(1357,1058459725174702275),(1358,123156108107928),(1359,71637414930178279128506504),(1361,71636714043979869497786549),(1362,1720444883825385566),(1363,13208364209916567019555),(1366,140201961259129),(1368,116560313409685),(1371,77380144799411770624581785),(1374,873801142920011931),(1375,208915598319645),(1376,1067481766225600674),(1377,1139539911093215405),(1378,132507057873052),(1379,8892344075503443386521),(1380,132507192090782),(1381,122608164495519),(1382,8043735249083731468372),(1383,99517682000020),(1385,7416419872882147139732),(1386,11437373172956055117849),(1387,1153052911347556512),(1391,9445818460807802511536),(1392,77378373745326615895974041),(1398,71335294313361752313847966),(1401,1121502422638174372),(1403,1153058407294771353),(1405,1720444882952609847),(1406,1035950524204638402),(1407,815247751231381667),(1409,12986944728737795022873),(1410,1085498367852232860),(1411,8892402629444485013660),(1413,819747501359702073),(1414,959372835851509917),(1416,96718677547955176495046704),(1418,1711473424000327788),(1420,105565599555647),(1421,13872816333525359730792),(1422,9187564030580252770440),(1426,2039862),(1428,15034138709),(1429,15034138836),(1432,2089062),(1433,1153060608600088769),(1434,2039910),(1435,136355080093915),(1436,138554371817629),(1438,959370087072440473),(1440,1121513417821560985),(1445,123159665344712),(1448,67706930276891641863372936),(1449,1004406083547381919),(1450,93696436785893249061896230),(1451,13577600837514064363600),(1453,38387859366772655654682680),(1454,17114595449),(1455,1878059874593038386),(1456,115463853326510728799469615),(1458,109962438058089),(1459,14093884491596361588791),(1461,14228070497),(1463,58337681405931763935813792),(1465,1720506457818644542),(1466,860288694569083016),(1467,869299194237984938),(1468,105565196853305),(1470,4464580494080531169330),(1472,2039894),(1476,139653682085999),(1477,115463853326510728799469599),(1478,229256563482677),(1480,1121528811856863416),(1481,7748821407603778041931642973151314),(1483,1761334),(1484,10201342039),(1485,945824576950983527901086203934),(1490,111225787599531549674766384),(1493,963886880973070394),(1494,96718677547956825762471984),(1497,9372022455321329320094),(1499,90069069184355891866329122),(1501,116558635663509),(1502,1499222),(1503,68009198652322638539915417),(1505,1720444882751512638),(1506,77380144848956864553558189),(1508,1720444883825385534),(1511,208915598417949),(1517,572025878461554747),(1519,554663031731783739946193559688),(1520,1720444884026613847),(1522,8043739782374401204373),(1524,139104395993275),(1526,112162938249370),(1531,77380144857966264442167465),(1533,16711942356),(1534,70126184003807081819349128),(1535,14056711752231344865312),(1537,72845197051658138817970329),(1538,1720444883556614191),(1539,93696215424967663082061846),(1541,14093884482799194873911),(1543,572025879535271996),(1546,7859218298442515480729),(1547,954862087989067925),(1548,959370086870974617),(1549,1071986469458370723),(1550,1121528813937500344),(1552,11437553318590417379366),(1554,959366237774971033),(1555,1720444883556900943),(1557,11437553315291949621286),(1558,2039934),(1560,1080994766009639021),(1563,1071985916682657967),(1564,42540448193913860576739585414705561773),(1570,8376949636931952490052127621267486),(1571,76775645045663053291045066),(1572,4686036004055584088123),(1574,1004412131129745566),(1575,38387453497865138430525490),(1576,70126220762172394527023240),(1578,864788446912536744),(1579,4686036004055584088119),(1580,873787398823288983),(1584,8892344075503913148569),(1585,14362542165),(1588,16711352405),(1591,15101239468),(1593,2367765),(1596,1135012671898730661),(1597,4612231011161266937912),(1603,103915929772194),(1604,76170185867533629189955737),(1605,7121258451955640090760),(1607,14698586284),(1608,9335137999664885350570),(1609,8670956115124821655739),(1610,126455112474729),(1613,945824577541351404649922805790),(1614,7896071247043240837177),(1617,7859218298442515423265),(1618,846777897163497635),(1619,1085497818096607445),(1620,1139547610694721729),(1621,229256563531829),(1623,139102516650165),(1625,864791194214801465),(1626,230905830973493),(1629,72846562344937562890952873),(1632,633898146676441610717519790248),(1633,9445818463005819003055),(1634,869298094726373530),(1635,113262516986039),(1638,22971730593165382785392658),(1639,6936804533563641110676),(1645,1153060609002479789),(1649,123159665344664),(1653,123153825914967),(1655,16644833494),(1656,123159664648287),(1657,15705358435),(1660,1035945575462150246),(1662,1121499673456353443),(1665,128658296529007),(1668,959372836119945369),(1670,918840439607877802),(1671,594281949503896141944637423710),(1673,869298094457921700),(1674,4464621031426389106729),(1675,623996742056138889707432247420),(1680,1144037463138140328),(1684,72846562344933714600403120),(1687,70730646814520908402647144),(1689,138554573144173),(1691,98964435640381),(1692,105565196886077),(1695,15033376853),(1697,15034122361),(1699,105561639608375),(1700,105565331120191),(1704,986394983572717723),(1705,959372836052836505),(1706,16711745688),(1708,846776247090618516),(1709,10201260105),(1710,14362542153),(1711,14362935448),(1712,959373385405841557),(1713,100067638714425),(1720,72543445194081598597414971),(1723,15385080012813586153514),(1724,1693419987324641335),(1725,918837140468826260),(1726,208919289897025),(1728,25503432812),(1730,1062978718233223341),(1733,1135043459902242940),(1735,208920095654013),(1739,873787398487720084),(1742,10201538645),(1743,14228324473),(1744,14094393464882962882654),(1746,108205576227017358930927714),(1749,15034122440),(1751,14362288201),(1752,14362935417),(1753,1720480622986649694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e06f850111d5 0x12c4ae806f1212 0x12e025895d1702 0x1b8a037c6c312c1) (w 0x20c5c041dd97fe 0x7ce36089608107 0x2572101c2e31679 0x36ba153c0831b5e)) (q (w 0xc86041895d0d82 0x2052196c6c9129d 0x20bc4208621179e 0x33cc41a87ff0e86) (w 0x1a5c21380df116a 0xc844b0882d13c2 0x12c47a808312ba 0x15a432f43678476))) (q (q (w 0xd9c4f0837f0dea 0x258402588f5105a 0x247428889490642 0xc86041895d0a16) (w 0xa9c1908d79172d 0x109c041895d116a 0x20e02588f501be 0x3b42d48c6f16a1)) (q (w 0x22a460a801300ce 0xb7416885f510da 0x1b7436882b70576 0x23d404189091056) (w 0x16a463740ed8096 0x126433f42a785ee 0xa46a482130ea2 0x2b4c091813d0f8a)))) (q (q (q (w 0x12c47a823b01be 0x1ecc00984b70dda 0x84e41580831212 0x37c6818d49181d) (w 0x300a168c04b1a72 0x17c014819304c6 0xb44175821300ca 0xfdc1fd82a71a72)) (q (w 0x25640258013087e 0x20c484882b096e 0xa9e20b87aa8427 0x140c49786c905a1) (w 0x2372168c21310da 0x2c4411a83270742 0x97412786a70772 0x20ac340861d042a))) (q (q (w 0x177c64a85d50dda 0x23144da88590e82 0x3524092874b0f36 0x23d406f8d030d9e) (w 0x18844ac86230096 0x209c37b42358476 0xe40db853f0122 0x24bc37682350766)) (q (w 0x20ac25b886d0a06 0x214442080831212 0x8ec4ac88c5136a 0x31ba048c04b11ea) (w 0x24404c86a704c6 0x140c49782d10d92 0x187425b821310da 0x1bb404189091056))))) (q (q (q (q (w 0x1b3c06f8c950baa 0x2eb417b88a88123 0x974072824f1806 0x20ac340861d042a) (w 0x20c484804b11ea 0xef465188a881cb 0x39447c823f175a 0x21643a587410f36)) (q (w 0x23146a489b5024a 0x37c310882b0c3a 0x23d404189090476 0x1b2431186ed0096) (w 0x244393882919de 0x1bb4366804b0dba 0x25642ef8c950baa 0x1b3c06f823b1a06))) (q (q (w 0x26dc056409181da 0x1ecc21f83eb1356 0x39600982b3096e 0x2bc4d5813707a1) (w 0x106c0098085015a 0x13b44974085882e 0x2be048891d09ea 0x2b460b86c902f1)) (q (w 0x9406f8085015e 0x1ecc20b8401004e 0x4c21f84f5125e 0x252425b850f10da) (w 0x2424415891d0a0e 0x6a2057c0910106 0x2314454857509aa 0x33cc05782eb05ee)))) (q (q (q (w 0x23d4287886d01be 0x246048891d0096 0x242057c2bb112d 0x20ac36e80af0bea) (w 0x246041890901be 0x3b602588f5008a 0x1e4423f81d70b91 0x3b43a488151092)) (q (w 0x2f245528a6f06fe 0x18844ac8d030c46 0x20bc40280df19e6 0x278434b88350ffe) (w 0x12c47a8091105a 0xbdc15a40918476 0x16ac09b886c81db 0x20c48484b70a1e))) (q (q (w 0x2444b0882b0e12 0x19b46378039123a 0x2a043d686a30a0a 0x258430e84b70e12) (w 0x20c48485f50122 0x2444b08b5d1056 0x24408e8960824b 0x6bc11f86a8823b)) (q (w 0x231452f81850c86 0xc9c149820302c6 0x8ec679861d08da 0x1cfc64a82bb111a) (w 0x49405788350ffe 0x20c48484b701be 0x20ac08e89490e12 0x19c36e809112c2)))))) (q (q (q (q (q (w 0x2bc41788411afa 0x37c02588f5024a 0x13d449240af8dba 0x2584057891d023b) (w 0x2492057c86d0122 0x2bc04889610a06 0x2be1f083f28123 0x1b6c092c1c1097d)) (q (w 0x58e2f884b70d5a 0x24bc0bcc4fd1291 0x187435d81630353 0x242404d804b01be) (w 0x2444ae882b0106 0x12c38d81a88097 0x1aec048895d1056 0x2574206809112ba))) (q (q (w 0x299c4ad404b8122 0x193402b408392b2 0x193c2b389e280af 0x1d5432b87928123) (w 0xa1c42640df8e4a 0x1adc06641638682 0x6be11684588353 0x1c6c48a89cb0d59)) (q (w 0x1aec25f41b7896e 0x1c6c2f880150d72 0x126466041c1896e 0x18620ebca35006e) (w 0x30e433f868f03fe 0x7fe6608ad708ae 0x84e01b80330b25 0x14b463785ab03fe)))) (q (q (q (w 0xfec0eb8641014e 0x1b6c25b86b707ee 0x17c435d86b90382 0x29458e41d78e36) (w 0x1b6c25b81d709b6 0x2960e085f10e36 0x75e04980c70aa1 0x75c0db862d17d9)) (q (w 0x46466086430cfe 0x30b42c98033023e 0x1adc35c86bb00b2 0x125c2ac80a505de) (w 0x70458e80a70b56 0x1c6c25b85f10db6 0x190c0eb40a784aa 0xcc5658cc112c2))) (q (q (w 0x272a0dbc5590b26 0x124c01b8adf00d6 0x100459c81b7001a 0x4f42d5802312ea) (w 0x1aec02c83cd0aaa 0x12dc02786b70d72 0x1c6c36d81c105de 0x29605380a50be2)) (q (w 0x294013847512e9 0x17c438d84b7014e 0x1ae435d8bfc814b 0x4f6663831c814f) (w 0x115a0dbc56504dd 0x70630a8619092a 0x5041ee87c907b1 0x14b45f241d78602))))) (q (q (q (q (w 0xc8c32a81411776 0xd1c2b084e50d16 0x18220ffc2f515e6 0x162433e422d8272) (w 0x19c50a8b3c846b 0x8ee17d8059191e 0x245a127c42b0151 0x2dc3974255959a)) (q (w 0x147c3248aa703aa 0x1f6449f89570626 0x214c4288a571082 0x257c13c85d515f6) (w 0x167c462896112b6 0x153411881ff11ba 0x1ae417286bd00b2 0xbd45fd86bb0e3e))) (q (q (w 0x295c6d2405992c2 0x1bcc21788530d62 0x23141bd82c1030a 0x192444685db0d7a) (w 0x255c4b0805911ea 0x7020ffc6b912b6 0x19141d44287801a 0xdc13642b388aa)) (q (w 0x9b62fb8013008e 0x117c231810509ad 0x8c2aa41058e96 0x28c66142b5804e) (w 0x1c840a088d307ba 0x1c6459942bb84be 0xaf41fa8afa8583 0x7ec3c180f8857b)))) (q (q (q (w 0xbbe468850485a3 0xa4426d80f50871 0xa461818067167a 0xf02181c2f11421) (w 0x932189c4551b0a 0x1c440dd43218436 0xd9e0b88c6e8377 0xd240da4369984a)) (q (w 0x3c01441b58e32 0xd341a486ea801f 0xdb617e8c028693 0x46c6378261138d) (w 0xbf40a085e514ee 0x99c1b643998026 0xe4051814686db 0x1d9c0c182670cda))) (q (q (w 0x51e2fa84b71502 0x27843708a390de5 0xe6e417882d1082 0x7340e78195190d) (w 0x17d45fb41cf879e 0xd409e82ec8743 0x113401443a98066 0x78c55e80bf0763)) (q (w 0x27fc45e40bf83d2 0x1f643ed810483d3 0x2ba082c7710982 0x36c26b85230a16) (w 0x1f2c082801d01c2 0x1f643ed87591342 0x1b7c37181fd0982 0x15a4368882f1082))))))) (q (q (q (q (q (q (w 0x36c406401d8ace 0x147428f81fd08be 0x1aaa057c6df0dc6 0x16aa070c6db024a) (w 0x4444641059312 0x318415d857c824b 0xad42c043bd896e 0xe9c08f8592879f)) (q (w 0xaec1ec83bd0a0a 0xe9e0a0872118c2 0xf461ef820b0b01 0x155c09243e18dd6) (w 0xf8633383e0824b 0x2ada1f3c4330b55 0xbbe386814105de 0x44179814107c1))) (q (q (w 0x12dc15d43e186ba 0xc7411483d48577 0x178c49143eb871e 0x13d436883f3910a) (w 0x221c40e893487eb 0xfac5d543f587ea 0x10041a388dc8803 0xfd441689e115f6)) (q (w 0x2314092801112c2 0xaec0a085590a5a 0xbcc2b985770072 0xc5406d81008803) (w 0x5540f88bb7061e 0x1dd43cb875b0052 0x1d3c018841500c6 0x1c44fe8b9b0156)))) (q (q (q (w 0xe044d48b8b0203 0x2eac13c887d1856 0x278441787b10a36 0x8541fa882d135a) (w 0x258417989d507d6 0x2b1c29685950022 0x231409281410a5e 0x4044d442158802)) (q (w 0x21f45b083811856 0x146c179827912c2 0x2eac4d689e10f62 0x4061fa882d105e) (w 0xfae4ea80f70c06 0x114c5768313141d 0xe436f861d0206 0x20bc42085c50782))) (q (q (w 0x2b1c29883eb07ea 0x23142ca852d0a5e 0x100410a8011024a 0x12f45c541038282) (w 0x40c0808961151a 0xfd441689e1135a 0x165446281250022 0x10042978ac70a5a)) (q (w 0x13d449441018282 0x7445e189188207 0x278430b810309ea 0x34244e14103905a) (w 0x1c641f041d193aa 0x24c45ad8932842b 0x2d6c49043139276 0xc4c27a8929123e))))) (q (q (q (q (w 0x126c3f586ca8627 0xd1c1ec83910072 0x5042d584770d9a 0xbcc15d81d10966) (w 0x1a4c08f83dc8783 0x17a418986131592 0x11a423b81250baa 0x14fc0a085ab0ab2)) (q (w 0xc4e17981d10966 0x10642e781611355 0x26614581ef0132 0x198457e800d03d5) (w 0xcc42c980ab0132 0xc4c461843515ae 0x50423985ab004e 0xe9c15d846908ee))) (q (q (w 0x4040e884b30782 0xd1c081409985e6 0x14fc04c858107ea 0x504092801105e6) (w 0x8540e880270202 0x15602a89288133 0x194406d801d0ebd 0x13d44958935068a)) (q (w 0x3ac48c401d88da 0x11b436f801d04aa 0x24d200ec0550462 0xfca02ac8870bc6) (w 0x362c00e805509ea 0x21043ec89e10616 0xfd4417882d0206 0x9fc1db86cd0a7e)))) (q (q (q (w 0x40446281250022 0x1c8410a81d108ba 0x21dc33a401d8132 0x15600e898100ce) (w 0x1541ac8d091301 0x21dc4ea401d803a 0x8da02ac0671a12 0xf3a04cc71706b6)) (q (w 0x1b8c2e240eb93e6 0x3ac41783271082 0x50438682ef07ea 0x3ae02a801105e6) (w 0x25fa080c22909cd 0x7402a86cd01d6 0x4ec1e840eb824a 0x1c1404c82370dd6))) (q (q (w 0x154075835d042a 0x44179801d13e6 0x16041e88746803b 0x7946a8405586ba) (w 0xe41c78233063a 0x2661a384170836 0x2a4418a81f5176d 0x10c02087970fca)) (q (w 0x2e2c243876b0062 0x2bec1c0887d16c2 0xc63d882791352 0x121c000c0010ed5) (w 0x2bec1c080311716 0x258446e82791352 0x20bc41689e1135a 0x26c021cc950da2)))))) (q (q (q (q (q (w 0x180c04c40eb8022 0x4404d841f0086 0x7426e88c5024a 0x34cc534409993e6) (w 0x22405541039a2e 0x1c2c468413b826a 0x15ec26e80ea83a3 0x7423d81410966)) (q (w 0xf3a075c125118a 0x504047801105e6 0x1c3402141e5842a 0x26c07589d503ca) (w 0x137446281250022 0x40a021c01d08f6 0x12b2075cc950d9a 0x1bcc01c864312f2))) (q (q (w 0x9ac1ea83730722 0x20b44f080eb0b12 0x17ec4b0839f0da2 0x79438682b5192a) (w 0x443668043068e 0x8540a0808f024a 0xbcc00e847b077a 0x2842d182008087)) (q (w 0x2644f7828f051a 0x10c59b852f13aa 0xef40a080110d9a 0x1b14179801d08f6) (w 0x19dc4b5401d803a 0x23e45d8c7a8087 0x23d4446840312bd 0x26645488c5022a)))) (q (q (q (w 0x23bc49c8425117d 0x132050c8a3110e 0x126c2c940eb8a5a 0x25445580a48207) (w 0x25e6578096824b 0x2192058c0b11291 0x6a453541e589fa 0x2524497855f1a66)) (q (w 0x1adc4b086bb1346 0xbd45c841eb888e 0x2784678894e83df 0x258435e86df107e) (w 0x1ae4223804b0d6e 0x127435541f58d76 0x51412b8039095e 0x7c46e834b0c06))) (q (q (w 0x99438e89d9002a 0x8c01386b703ea 0x1aec35c804d191e 0x51605881eb0be2) (w 0x20fc4f08ceb129d 0x22ac02586df0142 0x258435e81450846 0x7ac2f889a30d6e)) (q (w 0x1aec35c80b1088e 0x2840f781f48143 0x39a050c0b103d6 0xdcc579864309ca) (w 0x1ae43d288331492 0x25842af86bb0d7a 0xacc6a840e78d6e 0x1364191820f02de))))) (q (q (q (q (w 0x2bcc34584e5191e 0x13417a8b91068e 0x22320a2c6bb0d72 0x214c3d4822f058e) (w 0x2c9435b896101ce 0x21b4050814511ba 0x2e4449789490476 0x1ae435d80b105ea)) (q (w 0x1ae4026863b04b6 0x214c5b940e78d76 0x2b5401c87a908d6 0x180c6498373071e) (w 0x1dc15e88dd0696 0x323c130826d10da 0x22a449789490abe 0x1adc4b086bd13b2))) (q (q (w 0x2c431d80a1164a 0x39c35d86b9009a 0x187437d895e828b 0x323c2358d850c86) (w 0xe4229837312c2 0xd2c3018c93071e 0x1adc0a2801f11ba 0x13431d80e71346)) (q (w 0x28605086bb0d72 0x258435e85370131 0x1aec35c804d0d6e 0x4ac0ee40e78142) (w 0xdec35d8b9910d2 0xcec59286b712c2 0x24b434d886a8257 0x1adc4b086bb0256)))) (q (q (q (w 0xb3c10e88f5164a 0x39c45485f70846 0x1af435d80b10142 0x2bdc5cc412b8d72) (w 0x4ac4a48729125e 0x28435d80b10d6e 0x1ae4026853701ce 0x2e64497404d8d76)) (q (w 0x1aec026823b1292 0x1aec35c80eb0d72 0x28610784a8809b 0xa6c193872d1099) (w 0x13ac16c83df00f2 0xcbc35788a90386 0x171c1b4895b0282 0x295c6ad88411426))) (q (q (w 0x214c42887a30fc2 0x257c59286bd0de2 0x1aec497840b0baa 0xe542a086db1212) (w 0x33c35b89610e3e 0x1ae42cf89570d6e 0x1adc02689610d76 0xb1c1b840b1911a)) (q (w 0xf9c51d40e780ee 0x171c073886d0282 0x214c3d48a570b86 0x190c1d186f10206) (w 0x17f449785d50e3e 0x6144b0859f0346 0x21443ec851c81cf 0x2584026859f0de2)))))))) (q (q (q (q (q (q (q (w 0x1aec35b892f098e 0x24fc22086b7019e 0x14fc59a80e7103e 0x1adc35d86bd0d72) (w 0x1b6c2a0804d164a 0x343a058c0b10e3e 0x1ae435d89610b3e 0x1b6c2ea86b7009a)) (q (w 0x255a073c0b10e3e 0x39c244888d14be 0x2c946d0885314ae 0x6a438f86db0baa) (w 0x1342cf80b119e6 0x1ae435d86b712c2 0x24fc460895a8163 0x61415287a910a6))) (q (q (w 0x9c402686b712c2 0x21b403b8957164a 0x2c9435d892f0602 0xbd435c88a9056e) (w 0x2c417f888d0162 0x23d462b895e80ef 0x167c592861d12c2 0x15044b086bb009a)) (q (w 0x257a058c0770d6e 0xbb2073c8a9146e 0x315c02581e30b12 0x290446e834f12be) (w 0x31bc073806710da 0x23d44978b2509b6 0x214442088530f52 0x1aec026859f11ca)))) (q (q (q (w 0x150435c89610d7a 0x3ae05880770d6e 0x12c03580c91b09 0x1af437b8c570a4a) (w 0x13459286b712c2 0x23d463784d912be 0x167c47288511082 0x258435e86bb009a)) (q (w 0x1dc35b85410d72 0x210407380eb0162 0x167c47a88e510a2 0x1af435c80770a82) (w 0x13435b89610d76 0x2c6026893e80ef 0x257c47a869b10d9 0x2c9435b89611152))) (q (q (w 0x32603b8b81009e 0x190454a8499014d 0x21b2053c5f1096e 0x5405380e7913e) (w 0x2e0406489d904ca 0x262053cc6f00ee 0x1af405380950b7a 0x1adc03b804f12c2)) (q (w 0x2541238d54812b 0x26603b80a50e36 0x29e2f982f91839 0x1c6c12386bb1ab9) (w 0x17c44848077012a 0x254053809905ca 0x13cc48e407780ee 0x1dc04ac9b11206))))) (q (q (q (q (w 0x257a04cc6bb125e 0x24ca053c95b009e 0x1594429893516ce 0x33cc13c8c4f0eba) (w 0x17443a88dd0352 0x1dc1188b250d72 0x1adc4b086bb009a 0xaba064c711009e)) (q (w 0x1bcc429823119e6 0x2bdc0ac40eb8c92 0x7140dd80c7064e 0x1bcc42987a301d6) (w 0x1dc35e86b90c92 0x2cd404c86bb009a 0x32438886b712c2 0x303a063c04f12b6))) (q (q (w 0x382064c9611a6e 0x1c6c2f884b7024a 0x324321864912b6 0x1adc4b086bb0d72) (w 0x31c4af8b350132 0x17c425080a48193 0x4c2e540a58e36 0xc9c6318cfd0b12)) (q (w 0x315c329861d1a66 0x7fc4af859f075e 0x1ae406380c9014a 0x13459286bb0d7a) (w 0x1adc4b0809900ee 0x1adc4b08d4711ea 0x1ea407840a5964a 0x29405840c7996a)))) (q (q (q (w 0x7fa052c077123a 0x32617a84891722 0x18d2070c0771239 0x1adc03b80a50192) (w 0x1af419740c981c2 0x122444640eb814a 0x1dc48e80a50c6a 0x40e63480e081e3)) (q (w 0x75c1ee81010649 0x28ec3ee8b751562 0x1c7c03b86bb0d7a 0xc0407881a30192) (w 0x29408188ab0282 0xc5c30c8958824b 0xf341ee836f08d2 0x84c2c0826b073e))) (q (q (w 0x49421985ab056a 0x256c45482710cf6 0xc0417381411156 0x1aec03b82310206) (w 0x1adc02680a50e3e 0x2c9407881a30192 0x39c43440c9966a 0x6407580e111d2)) (q (w 0x1aec07880c90346 0x16435e81148193 0x29404c84890d6e 0x166064804f00ee) (w 0xdcc1c081b511b9 0x29459286b712c2 0x297c0f640e18192 0x17540708c4f0cf2)))))) (q (q (q (q (q (w 0x256c1aa81af05ce 0x1d4c18284f70ffe 0x33cc04c848900b2 0x32402786070352) (w 0x1ae403b8231014a 0x1adc4b086bb0d7a 0x2ca402cc04d164a 0x32a448e40778d76)) (q (w 0x313c03b86b919e6 0x13402c855b12c2 0x237204cc6b70d76 0x25841b983810692) (w 0x2963898b250d6e 0x247a053c6dd014d 0x1ae4053864900ee 0x6a465486b712c2))) (q (q (w 0x1de02780a50132 0xc34484843b0db5 0x76c4ac80830602 0x13c52e408392ae) (w 0x229204cc7131952 0x256a053c8a3098e 0x1ea452b892f0106 0x2640d486f910a6)) (q (w 0x29403b82311952 0x258435e86b90e26 0x13402c855b164a 0x1de02786b70d76) (w 0x1fa041c3390251 0x128c3f98b03024e 0x1c3b680830e92 0x19240c381f70e5e)))) (q (q (q (w 0xdec61088210572 0x23bc49a81d5099e 0x1e496892b1262 0x23c41b584df1041) (w 0x21440538007098e 0x1fd442987a90f46 0x18f442c874110ae 0x2664e2872c800f)) (q (w 0x2644a083e90a3d 0x16c14182850652 0x23d43b181f70106 0xa8c0aa807b00f2) (w 0x2b5426987d90542 0xaa4275408390ba 0x16bc39780790133 0x2963f087a90b62))) (q (q (w 0x2c9435c808312ae 0x16435d804d0ab6 0x1d743d487a30d6e 0xce402d40839152) (w 0x7dc3968a65050a 0xae416680790ec6 0x23cc15680a515aa 0x256c041894b114e)) (q (w 0x1d043d487a310a2 0x1c3ae84d310b2 0x1ae431e8853164a 0x13402c855b12c2) (w 0x351c35e86b70d76 0x24bc35b8961164a 0x1e02780770d76 0x16435d86bd012d))))) (q (q (q (q (w 0x1b9c0894083809e 0x241204bc2fb1682 0x144c43440a583ca 0x25c04180a51ab6) (w 0x176449840838d76 0x20c1ff892c814b 0x1c02e8097014a 0x1ae431e88530f52)) (q (w 0x13402c855b12c2 0x13c03b86b70d76 0x16403640078d7a 0x1c027c6bb125e) (w 0x237402e89c0800f 0x1e592800704f2 0x13f443281651695 0x17635d805909f2))) (q (q (w 0x1404459815310d5 0x16402e86bd120e 0x17617a8b910d76 0x354c03381491911) (w 0x1b600382f510da 0x2d2c671801103fd 0x1dc0bc806c80ef 0x1adc02c805d0d76)) (q (w 0x1640bc405d9152 0x1de02c894880db 0xdcc3d487e10131 0x2cc3da831f10a6) (w 0x1f64371851f064e 0x156c59289611082 0x1adc02686bb00b2 0x16e42754083898e)))) (q (q (q (w 0x258404187df10a2 0x1aec02680590ab6 0x2e4a041c4c70d6e 0x1d74428877d108a) (w 0x237404187e50ec2 0x9c435b89610786 0x2c44a484c7164a 0x25e02e8059166a)) (q (w 0xd0c1a0845f0e99 0x1b7c371851d0e6a 0x21043ec81d50b62 0x26642988510eba) (w 0x13e448488ab10d9 0x264460807712b6 0x131c036809700f2 0x2c9413889610162))) (q (q (w 0x13402c855b166a 0x257c02e86b70d76 0x17635d892f000e 0x1b6436806d1701) (w 0x1f942788083123d 0x2c9435c827d00f2 0x1aec11888511702 0xecc07b8ccd009a)) (q (w 0x2cc22f831f0466 0x156c35e851f0a3a 0x237435d82310fb2 0x214442086e3064e) (w 0x16435b805d009a 0x1dc278891880ef 0x315c371833d067e 0x13435d855b17b6))))))) (q (q (q (q (q (q (w 0x2864428884100b2 0x2c9435b89611702 0x43c1fd855280ef 0x19c14880f509b6) (w 0x16402686bd1682 0x35f4036c06d000e 0x2864428884100ee 0x2e0435b8b2512c2)) (q (w 0x229a03bc05d11ea 0x131c027806d018e 0x1dc49e894b11e6 0x2c9435b89610d72) (w 0x2e0402e8059009a 0x892003c00712be 0x26b41648107066a 0xd22026c6b1105a))) (q (q (w 0x205a027c7050726 0x12c36f40599aee 0x1b664a8a6880bb 0x21b403bc503125d) (w 0x20e0b6830280f3 0x1ffc34482191485 0x2e9204bc6491036 0x1e3410d821f00b2)) (q (w 0x16b4324809710aa 0x25e32486fa80b3 0xa640a881a70315 0x206c52186d10d12) (w 0x21144238a570e7a 0x1e2432481330dbe 0x16404b810b0eb2 0x211c36f40598bae)))) (q (q (q (w 0x287452680591012 0x170423e87e680b3 0x214c4288a57100a 0x16b432488190de2) (w 0x5d202cc5d700b2 0x9940884097801a 0xbdc66740999512 0x29e5a9858e814b)) (q (w 0x2a2058c11f1899 0xa3a054c13718b2 0x311a059c0f306ca 0xe2063c3ef0842) (w 0x34a425884b5045a 0x38661b87008193 0x10fa072c5f501c9 0x732073c3fb0956))) (q (q (w 0xa72075c1cb040e 0xfdc0758193136e 0xbac07380290916 0x21c2f040e78026) (w 0xfec237843e81e3 0xe40cb80eb0052 0x3ae00982eb01ce 0x3ce20e84af0879)) (q (w 0x4c17b887301d9 0x3d617e846481db 0x2a2429b81e1050d 0x3540b941038a92) (w 0x1524544853706ae 0x43e2a0898481ab 0x7a032c06501e9 0x2f7a07ac60b0582))))) (q (q (q (q (w 0x2982088c05f082e 0x44426d80ad07ee 0x4462a481030f0a 0x2b602f8a610159) (w 0x4c03286310221 0x14dc16080f505fa 0x4465308d9681eb 0x1b142fc815f038d)) (q (w 0xfb4364861910ce 0x136c09d80d30222 0x2a6a088c26105fa 0x1b1406341138842) (w 0x224294811f09de 0x124404f84ee818f 0x163c458842916de 0x17c08980c70072))) (q (q (w 0x1b9c130811109b2 0x152c54485490206 0x182c1608b331952 0x237204fc2fd0a6e) (w 0x29cc21b40c781ea 0x44c26d8785014e 0x2aa053c3f7082e 0x298418e83c9078a)) (q (w 0x40c0f180a700be 0xd3454485490a6e 0x1b9430582c1018e 0x1b1411a40a79666) (w 0x36142e881c108a2 0x144446d40ab83c6 0x27c00f80bb11aa 0x152429b86e70156)))) (q (q (q (w 0x32a437280a71512 0x7e599860b0582 0x1241e2806113a1 0x14dc54481e31586) (w 0x26b44e440499666 0x186417882d03aa 0x27e39282271341 0x29e01e80d90171)) (q (w 0xe4258857918c1 0x2ee1bd85908157 0x29c06e82770171 0x1d643b884cd0a3e) (w 0xdfc113833b013e 0x28dc41f87c70dea 0x30ac0be8030813f 0x20b44d689e1105e))) (q (q (w 0x2e613384c2814f 0x12d425882211021 0xbf457040c785c2 0x39c3a8803881bb) (w 0x4e407d803881eb 0x141463785ab04ca 0x2282081c4b714a6 0xd1c1c683d90e42)) (q (w 0xefa088c14105c6 0x3f41df411f825e 0x1a0c02b80fd8772 0x1fa4422883c80af) (w 0x49e5428880824b 0x9bc06c8481013d 0x1acc13a851f0a3a 0xcec2a281570512)))))) (q (q (q (q (q (w 0x2a204fca37133a 0x1eec0ca803900be 0x1a9a06cc0130392 0x1b2400e41298cc2) (w 0x4ce13388d28257 0x3d2078c13501e1 0x3c407540f58bea 0x4407640eb80ca)) (q (w 0x14fc4ea8d0881e3 0x4ee29f825a826f 0x51613382f107ad 0xe42258109001d) (w 0x3e0f381e3017e 0x21f403a80731349 0x1644138814a80eb 0x5ec11e40bf8676))) (q (q (w 0xcac5418b11061e 0x20bc3d8837504f2 0x20e43a0882d135a 0x3562a580d48213) (w 0xa4c14782f102e9 0xe1c6024149868e 0x546251818e8297 0x170c2e385af0821)) (q (w 0x55e13b873482a7 0x56618e81e31511 0xc20afc0671ab1 0x64fe82790002) (w 0x185417684950279 0xf92018c5890c32 0x29844118d97021a 0x2a8a09ec25900be)))) (q (q (q (w 0x26f45d9416586a2 0x5760ae897682f3 0x3094374835118f1 0x5ee4ca847302be) (w 0x184a070c70901c1 0x2572007c615001e 0xbf40ad418b800e 0x294c35284b70bfe)) (q (w 0x63e003825f0e12 0x67417e814702b5 0x183c22b889d001a 0x1b0c4f9818f0c5a) (w 0x7442bf86bf0d82 0x198c38089af0b16 0x184a0adc0070e12 0x97c1ed815b0146))) (q (q (w 0x198c4d787010b16 0x4fc2d5415b8e12 0x1bf413380fb158a 0x56c53e84b10e12) (w 0x1aac1e385aa81f7 0x198c38486fd0bfe 0x56c35f8a7d0962 0x67a07dc00701f6)) (q (w 0x1bf407d8ac70d82 0x329c081413f82b6 0x3ee38480fb027e 0x27cc2aa84691609) (w 0x18449741038cc6 0x40c07785aa80c3 0x6945f484b118de 0x1b0c384857f0756))))) (q (q (q (q (w 0x23f2077c66301f6 0x1c65988cd0586 0x231447d818a8207 0x1c6d8895c827f) (w 0x17d4383415b8d82 0x11b40478103031f 0x12dc46788b9076a 0xb1463d895e811f)) (q (w 0x1b042da808f11ea 0x3bc4e686a102b6 0x2374361870901f6 0x12ea047c0ef139a) (w 0x23d430e823f058a 0x1aac4af88dd118a 0x12dc04785d50d46 0x3bc4e686a102b6))) (q (q (w 0x198c361870901f6 0x23e598800712ba 0x33e2077c7090d41 0xb1408488970d6a) (w 0x25a446388f711be 0x1c384870112ce 0x1754549858482b7 0xb1444b8d7904ba)) (q (w 0x64c08488dc8327 0x23143848701058a 0x23c07086bf02b6 0x1b0c36080fb01de) (w 0x3bc4af818b0cc6 0x25745ae80fb11ea 0x325458d408f800e 0x3be4c2818a81c3)))) (q (q (q (w 0x17fa07dc007130d 0x1c3654109800e 0x64e003872682b7 0x25ca0cbc0070e45) (w 0x1c466419d800e 0x69e003872a834b 0xc220d4c00711f9 0x1c42141af800e)) (q (w 0x6ee0038306836b 0x25420e0c0071075 0x1c15841c3800e 0x1e0038926838b) (w 0x62a0e3c52b127d 0x358c0c541c99052 0x7462cb81a88397 0x3e20cec6d90339))) (q (q (w 0x7a40d240f983f6 0x75e03c818a834b 0x1a620edc2f108e1 0xd7448941dd8e32) (w 0x51e385814683cb 0x149a079c5e901e5 0x17bc04041e9804e 0x7ae38c835e8103)) (q (w 0xea2072c2e301c9 0x1fbc0c541ed8caa 0x7d61088a4483df 0xa7a0e7c3cb039d) (w 0xbdc04241f78ff2 0x7fe22a893e810b 0x24fa100c583127d 0x14c449f42138a5e))))))))) (q (q (q (q (q (q (q (q (w 0x866299893e842b 0x24fa10ec587127d 0x32c49f421f8a76 0x316062893e8197) (w 0x24fa112c53d127d 0x14d449f42298a72 0x8be6a8893e845b 0x115a069c51b01a5)) (q (w 0x146c00542318a36 0x2628d80088017 0x154a119c51b0a9d 0x1c140f242358a36) (w 0x8de1b480f083cb 0x3a02cc61f00b1 0xc84129400f9836 0x17c054866a8477))) (q (q (w 0x364107816b0d4e 0x4c25b87c104c6 0x218c6378413083a 0x6a40e889850a06) (w 0x1184346405f91de 0x1ec02640d98d12 0x46608c80d280f7 0xe20b5c71713b5)) (q (w 0x7b20d4c21d0402 0x26aa0aec03302ba 0xa2100c00b0012 0xa210ec225043e) (w 0x11a109c2130432 0x99c01b84af104a 0x19a404040378bea 0x17d41338239008e)))) (q (q (q (w 0x3fc3ab421986da 0x3761b080dc81ff 0x87e00985f5153d 0x99c500871701b9) (w 0x86610c83a081bb 0xa41cc81cf16dd 0x46e53b811b0a7e 0x1c642618261150d)) (q (w 0x20401a8036839f 0xac017856e806f 0xae3cd87ed049a 0x194437887d70de5) (w 0x17040c481bc8103 0x2a9c2278aa70b86 0x6f630281ce8313 0x4c0a0811b0bc9))) (q (q (w 0x46e03286c50bde 0x8ba112c1ff0c25 0x8960628225160e 0x8c211ccca51ac1) (w 0x3458389d3004a 0x8f62ae89e2804b 0x292123c8890e05 0x57400540a586c6)) (q (w 0xa40b8812682bb 0x80c147828d00d2 0x62c09f82b714f2 0x23d416e886c80d3) (w 0x1a62a48068827f 0x7b2126cac91921 0x222c00580331582 0x15040da4033801a))))) (q (q (q (q (w 0x35ec0ae81e8836b 0x27844f5896082bb 0x25243688093105a 0x2d944ca83fd02ba) (w 0x6d40338203014a 0x1a142a0818b00d2 0x1a62a4854b1512 0x29636085410ff9)) (q (w 0x8c4126406980d2 0x7a40f6806b0016 0x30620aecac303c6 0x5744ca81b110ce) (w 0x69c0da80670406 0x15242a586850a82 0x2a2403486330116 0x43c0c54069814a))) (q (q (w 0x5cc0f68008814b 0x15040e4400983be 0x258464a8d2e82e7 0x15040af89850d8a) (w 0x57e0c581730406 0x57c0d8c54116b9 0x434127415f8316 0x365c08c80d309de)) (q (w 0x5741fb898514c2 0x15240d3816f09b6 0x15043428a890a96 0xa4c101808b0316) (w 0x5cc034815f00ce 0x1a6657818b0362 0x2b22045c6c501f5 0x184a065c2250196)))) (q (q (q (w 0x1b1419640d3889a 0x62c2a08910821b 0xdcc0ac810c8233 0x43c2a4835713d6) (w 0x43634280e30aba 0x225c43680d50279 0x2de436885d50232 0x145436280690a82)) (q (w 0x38c08688530e7a 0x3564b0818b021e 0x35434288791325 0x2d7c0a740e38a82) (w 0x2d43b187910e5e 0xc3c0a680b7042e 0x267c18884830506 0x237413983770652))) (q (q (w 0x1e8c3d887410a2a 0x38c429885110b2 0x22a45bc84d31292 0x1a42a080d50d0a) (w 0x1a64b0818b11ea 0x29205ac6c30229 0x55a034c0690d82 0x345445b40a584ea)) (q (w 0x2de46f88e110fe 0x8fc4f08b730d4d 0x9cc1408a030f3e 0x222a06ac3770652) (w 0x1a32071c7451776 0x1a44e140218042 0xcc4d580e2821b 0x2a1c10a86910012)))))) (q (q (q (q (q (w 0x4340c5400986a6 0x8606c80208067 0x255a06cc6c50065 0x20b44f088c50d3e) (w 0x256c06c86c90da2 0x23d44b080330116 0x364403803281b3 0x199c019c18b11ea)) (q (w 0x38e5f4803281b3 0x1daa087c6c50219 0x15a414182d300a6 0x1e9c428879f0ace) (w 0x1f943ad81770652 0x143c26088a911ba 0x33cc04984dd123a 0x36447a8a7f0396))) (q (q (w 0x43410a80e300d2 0x14e4b088c5021e 0x26b43928b611935 0x13340fb40d993c2) (w 0x61c2df85bb0b6e 0x1a5c47382a10eb2 0x36416989fd0e4a 0x242a06cc9e1135a)) (q (w 0x120c11f82410b0a 0x1b4428588a911ba 0x1efc416891d112e 0x36446240e38396) (w 0x2fa40498a7f01c6 0x180438a868100d2 0x14c33381cb0c56 0x23d4019810f042a)))) (q (q (q (w 0x2f82019c18b12c2 0x2ef2029c92f1712 0x1a40cd40d989ea 0x235c3f240338066) (w 0x78c01840e38f42 0xce019818a821f 0x87208cc3530dd5 0x302c45e413d99b6)) (q (w 0x1fa0a6c91b11da 0x1a46a1407f8eda 0x434360818b0066 0x7542c640338316) (w 0x1c64004811880d3 0x262a380330c0e 0x238a086c6070065 0x34444940b7816e))) (q (q (w 0x466465896d12ca 0x53e01981bd033d 0x21b40abc1cf0065 0xcc1a6891d0a1e) (w 0x1504362814e82b3 0xbcc0a0805482bb 0xcc38c81c502bf 0xf6c24f8b5682e7)) (q (w 0x1e342ac83730b56 0x25640bbc647149a 0x2474287886d0282 0x206c0198719069a) (w 0x1b4441689e1106a 0x2d9c44d41878396 0x61c46e88ad03b2 0x256c368882d13c2))))) (q (q (q (q (w 0x1c2a081730396 0x13d46b8415d82ba 0x5720b9c3ad11ba 0x217a0aec0330c0e) (w 0x2784430887116ce 0x1b4448e882d0a1e 0x2a1c0fa89da830f 0x69e019871905e2)) (q (w 0x67601981bd0339 0x15040ce8159030d 0x69c0e5815d01f6 0x29fc071891c82b3) (w 0x55c193834d1152 0x72c368882f02b2 0x33cc07d8033034e 0x61a071c54102ba))) (q (q (w 0x2dc08c815f1616 0x3ec01987190012 0x26071854102ba 0x21bc42d89f510bd) (w 0x2de679891d0a1e 0x23244488a5f12c5 0x46430281768233 0x1ffc4f080b70282)) (q (w 0x1b4441a882d1036 0x38c00481cb12b6 0x1c6467981bf0a82 0x181c0ae80fb0066) (w 0x1b240a740098066 0x15422d8172816f 0x1c640cf814105d2 0x150405b86c90066)))) (q (q (q (w 0x142c48740098012 0x244b040559246 0x261205bc1c90013 0x2dac0048033003e) (w 0x6e200fc0091292 0x2dc019801d0092 0x7e05b801f0012 0x252411e808b1309)) (q (w 0x1243428b6a8093 0x72c0048949019a 0x354c0dc401f803e 0x2dc004801f003a) (w 0x29b44ab401f8066 0xe0400481cb13ca 0x7e462801f11ba 0xcc00f801d1201))) (q (q (w 0x256c0048949016e 0x1263648984803f 0x264b0801f0012 0x131c492401f8d7e) (w 0x101c368882f0fca 0x29fc67980fb0396 0xcc305801f009e 0x1b04595401f8012)) (q (w 0x1b040a7404f8012 0x1b0c004801f009e 0x1b04004401f8012 0x1504045c985009f) (w 0x9c434a8304816f 0x13c05b83d3034a 0x43400f88a90dda 0x1b0c004808b0d7e))))))) (q (q (q (q (q (q (w 0xbc4457401f8012 0xa205bc033003e 0x277417880b703ea 0xcc004801f03ca) (w 0x13c0af819e816f 0x7c05b808b0a82 0x2601980090e0a 0xe5c1ee404f8316)) (q (w 0x774286408b8272 0x7aa05bc04f0066 0x336019814105fa 0x13c0668a33016d) (w 0x3360e180b78066 0x3746d586c90431 0xcc0278717019a 0xcc0278a33016e))) (q (q (w 0xcc519804e816f 0x62c05b8984819b 0x3740ee809481bb 0x24bc066804f0066) (w 0x1b0c6908095816e 0x2dc1c68348816f 0x2de019804f0e2e 0xd7438b8d090131)) (q (w 0x11dc11940998066 0x1c5c09e816b0166 0x2dc17080990066 0x350a04cc04f0066) (w 0x62c00f80331466 0x70c00e81b88167 0xcc04c80b3016f 0x28cc00440998316)))) (q (q (q (w 0x2660c580990066 0x50446282e903d5 0x2ce04c80331b3e 0x17a454386371789) (w 0x16940198719096e 0x33604c80d112ae 0x24740668be911b9 0x2234059809912b2)) (q (w 0x4744b04095812a 0x181c0c58095123a 0x13e02780330132 0xcc0278a33003d) (w 0x199c004401f8316 0x260c58099003e 0x1b1c0e5401f92be 0x13e36286948067))) (q (q (w 0x2660c58095923a 0x190c56481310735 0x99c3b3861d158a 0xde2059c7210306) (w 0x2b1c209836d0162 0x10b2058cb79128a 0x5042be86e3064e 0x32d447a8721158e)) (q (w 0x1cf44208b8d11ba 0x21b405886d1105e 0x257c27a892f0a1e 0x105c51740b18012) (w 0x21b40098413087e 0x175464a86950a1e 0x26445484b70162 0x31456280ca8133))))) (q (q (q (q (w 0x247404c85a48163 0x99c17e821e8133 0x34fc04c818a818b 0x31401b4099923a) (w 0x2640c540378d8e 0x31606c81ca8133 0xbe017821b0041 0x1a343b981850055)) (q (w 0x1f5c4dc84f50b8e 0x1edc017838b0fc6 0x27943a586f10216 0x2afc16c8333019e) (w 0x206c3ff89e1171a 0x256c4b089571082 0x20bc41a882d12be 0x165421380c50da2))) (q (q (w 0x13c07d88a9076e 0x4742d280090132 0x13c07d846c8057 0xac4af8d3916f2) (w 0xae48e80090132 0x72a017c4a502a5 0xac69f404f8d92 0x1a8a015c18b123a)) (q (w 0x10fa04cc4b70bd2 0x2252062c5e9096e 0x32e39085e9096e 0x1c9406f865706f9) (w 0x13ac01d807c819b 0x256c065894680fb 0x131c4a140d18c3a 0x3444a4855d015e)))) (q (q (q (w 0x20bc42087d90c02 0x244af804b0da2 0x34465a88f481a3 0x257c01586d10e7a) (w 0xb462240d18012 0x202c41f81b7101e 0x131c4068629157e 0x19cc46e402d8aca)) (q (w 0x7c40b3826901aa 0x35609488f5111a 0xb422f8181146d 0x12dc47a8d3901aa) (w 0x131c2b289850196 0x17545b286c5125e 0x1874025860101a2 0x256c4af85b50056))) (q (q (w 0x29a44af402d8012 0x2f844a140d18012 0x20fc54a89e10c86 0x257c63786df04ca) (w 0x17545b28a6d0012 0x1f206ac95b01a2 0x11e42428959004a 0x1d244dc8769019a)) (q (w 0x285c26387250e96 0x2f843218565044e 0x6ac06b83be804b 0x2c64012809f0a3e) (w 0x131c2b28bc30a06 0x2436888f512be 0x4bc639805a804b 0xcdc14483bf04ee)))))) (q (q (q (q (q (w 0x6e00d8167048a 0x9418d84451889 0x131c2b285030036 0x165425b87c11286) (w 0x1e8c4ad85b509a6 0x212c3a087c70fc2 0x175441f89e10e4a 0x269c422873d0da2)) (q (w 0x29b4004895f11ea 0x211439e86d116ca 0x35447a8d39134e 0x257c4b0888d005a) (w 0x6e00488a90056 0x66404380e70071 0x1942f280130236 0xf8a012c02b05fa))) (q (q (w 0x257a016c443006e 0x250a01bc0091062 0xb600d895b005a 0x20b44f086c71b65) (w 0x286c07c850880cb 0x231408a837b0aea 0x179c40186c70f02 0x257c0d185b5084e)) (q (w 0x19436884430012 0x23d449784c70aca 0x1b14004895f1a72 0x22a400d8961005a) (w 0x6c32f8a6c8037 0x197c015401b8056 0x1a9c0618c54805b 0x18542f484b70132)))) (q (q (q (w 0x34cc01b40658cc2 0x243201bc0090d02 0x2314618800f0896 0x3dc15f86710072) (w 0x1f5425382430eaa 0x189433987490e96 0xdc53486810c3a 0x206c04884270b2a)) (q (w 0x20b44d689e1106a 0x20bc42082d9157e 0x22346c788dd0da2 0x1b444178841003e) (w 0x1a0445481c103b2 0x634436400f8036 0x3c2f780250037 0x1e8c3a080be801f))) (q (q (w 0x36cc65a837b10b2 0x24bc2b286c7118a 0x1b1447a88a90b6a 0x29a2007c01f001e) (w 0x3c4a340258c4a 0x29b4015865f14da 0x412007c6bf12c2 0x82c355866b0272)) (q (w 0x12dc0658c6f0422 0x12dc13d40378bd2 0x13a43048ac880fb 0x14fc317826500fa) (w 0x12c43fb407d98de 0x1c8456486a30d4a 0x329c0c140878212 0x12d40f38d0c8133))))) (q (q (q (q (w 0x6a204fcd290192 0x7fc30d81c703ce 0x278c30886430076 0x11c0c880ac817f) (w 0x7fc2ac81c6808f 0xa9404e812c815b 0x5fc0c281b30b36 0xfc28a805a813b)) (q (w 0x118404e8169141a 0x1e844dc82510dbe 0x1fd441a87ff0e7e 0x1d944208abf106e) (w 0x1d543bb89a10f02 0x26b45c5874f000a 0x20b44f08c270296 0x257c368882f0fca))) (q (q (w 0x7ec54540058012 0x45400283410dc2 0x22a401584d3118a 0x20bc420800f12ae) (w 0x16004895f0da2 0xfe11680b11219 0x257c02dc04b01a1 0x2b405f409d8012)) (q (w 0x16c44d087310076 0x140a58b8b0b5e 0xd2c40088c5022a 0x27411680b1007e) (w 0xac26e83b70d02 0x20bc5c688dd135a 0x20b44f08c271152 0x257c00789570da2)))) (q (q (q (w 0x3fa002c00912c2 0x2034230859b0a2a 0x1b7c18c822b0cba 0x309c002823d0aba) (w 0x21044f087f5157e 0x1b44417882d106e 0x1a0400789571152 0x241db895f12c2)) (q (w 0x3ac12c8046800b 0x99c00982fd06da 0x32542c2803b8392 0x255c01580050baa) (w 0x164c28949001e 0x2401fccab12bd 0x36cc1bd8598808f 0x257c42886c9118a))) (q (q (w 0x11c00488f51292 0x22a44c288f512c2 0x244af80051a72 0x27a023c02d000b) (w 0x190c1b988890e42 0x20b44f089e30dea 0xa8204ecca70da2 0x27e4d281890dde)) (q (w 0xa141b885a101f1 0x49436f803d0082 0x133c3f281631372 0x26843ac8781013e) (w 0x231408a814b03aa 0x242404e85690d92 0x2afc46e877300fa 0x2e343ff89e1135a)))))))) (q (q (q (q (q (w 0x20b439e88410f42 0xac368882f106a 0x258400789571152 0x11c002872112be) (w 0x2642c2403d8012 0xac01e8041992a 0xf6002800f12ae 0x74a04cc84100b9)) (q (w 0xdcc3648c6f0ede 0x60c04c88511792 0x12c5348c950b0a 0xac01e8b8912b2) (w 0x257c4b0800f12ae 0x75a01ec009000a 0x2761b98721048e 0x454546804d0fc9))) (q (q (w 0x2cc446809d118a 0x27845e184ff1212 0x1b444f1882d0cb6 0x1400789570056) (w 0x24bc26389610aca 0x244af8047007a 0xac02086d1105e 0x106002800f12ae)) (q (w 0x104029809910a1 0x25840078047007a 0x22a201ec00912be 0x2401e88f5007e) (w 0x2ec2db86f2807f 0x1b4436488c506f6 0x22a401f882f10a2 0x23d44b0800f12ae)))) (q (q (q (w 0x106004895f007a 0x13ac07a80710c71 0x197c2b284c71b66 0x4c0c78405006a) (w 0x16140eb84b70826 0x20bc42886d101c2 0x255c015803f0fbe 0xf40028961001e)) (q (w 0x1b04002c041125e 0x21140048d80806b 0x12c49784c70eba 0x24203895f011e) (w 0x3c67980b5006a 0xba002c005011e 0x1d3410d82230f9a 0x13ec55f81511372))) (q (q (w 0x20d43ff881b184e 0x42c417884105b2 0x265c41689e10de2 0xbe00489e512be) (w 0x2afc048869d1371 0x210416c865f004a 0x2784378810b105e 0x27944af8997105a)) (q (w 0x2584067802f1292 0x244ab895b01f6 0x24bc460865e806b 0x265c41689e1006a) (w 0x2584067802f1292 0xac4ab895b01f6 0xbe454800f000a 0xe640eb403596ba))))) (q (q (q (q (w 0xcd427f888d1212 0xac462811516fa 0x2afc3a6882d135a 0x210416c80fb004a) (w 0x1b0449784c70e1a 0x256c4cb882f006a 0x22a40078957000a 0x24017840712be)) (q (w 0xba01ec02f0d86 0x3f408f403f8d82 0x1a416880510496 0x1ef40528b7d0502) (w 0x15c01f892f098e 0xf447a8d39134e 0x1d2c3bd80350b2a 0x9455f874d0e6e))) (q (q (w 0x1d0416c802f080e 0x20e442087a10ffe 0x3ec4cb882f106a 0x22a44ab800512b6) (w 0x16004800f12be 0x64a007c0090c7d 0x240cb402f8012 0xfe0048c88806b)) (q (w 0x8d2020c0091a65 0x140c540098012 0x1362b486f4808f 0xa2028c38d0639) (w 0x222430440538452 0x15e09c87210a7e 0x1a64c2804f008d 0x28c69440998316)))) (q (q (q (w 0x50411084b115ae 0x11c0e583790172 0x2de4436872104ce 0x26402382d7128a) (w 0x1a32023c18b1152 0x2063a587330102 0x2662b683850de9 0x202023c04712b5)) (q (w 0x2062eb86490ca2 0x112204ec1e30425 0x36c0c485230006 0x8ec346846d094e) (w 0x20bc3ec80590102 0x2a9c26680251036 0x1f443ac88350ffe 0x1d543e987991342))) (q (w 0x1b4441689e10296 0x17040aa878a8007 0x26438784e10b8e 0x1fec42886f10706) (w 0x175c46e892f171a 0x72c14b804f0c92 0x16600282d5008e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(1,6378301701476573118406648817488226080593284570422093455622174),(2,12080586808),(3,16107503721),(4,123158993797211),(5,878288799226093659),(7,130307833036972),(8,905329640121639065),(13,15503392889),(14,7416460412427028340857),(15,124),(16,61146779990769587048552854157449855004),(18,4612231016111686656056),(21,1736884),(22,15100969050),(23,141304291655872),(24,76775497467183221668536490),(25,15503622201),(26,141304291786976),(27,77380144826435018461618369),(29,4888635188179780726196071541776553),(30,106114952667192),(31,7859231811991183466649),(32,16108044397),(33,115461787755116711727906910),(34,207266330976285),(35,1474672),(36,15033884793),(37,15704498285),(38,1720444882751307807),(39,14429880377),(40,869298094726373546),(41,117111679975514),(42,1080980472224227440),(43,8892344070555104141471),(44,56221692011972672336224309),(45,1053911040402456632),(46,25503285373),(47,596757225156450583881385844800),(48,7646998290046691406398746500980786),(50,596758434229920725488645963944),(52,15033860217),(53,1144028117692047542),(54,8486258947371389780024),(55,1499262),(58,421971238565678108005770425815823846531097),(59,14362288153),(60,14362542201),(61,7646768033199679514113987288834071),(62,633898146565729623827254091963),(63,14757782585029880373266),(65,869297544567791779),(66,4706076166052451088585976551121049),(67,4888645093211473689714290628821150),(69,77379554359465331914047647),(70,113262651236539),(71,17114734827),(72,38387859393794252613476408),(73,1144019870952112191),(74,15503884409),(75,107213927809189),(78,1058469620040949850),(80,1067465274222354605),(83,933445176189055215596311224344),(84,68009235419694051460546696),(85,72846082634994611509248153),(87,940939006552476154213025144914),(88,1085496715363180634),(91,8265096214257969045625),(94,8892389092256921264297),(96,14228070487),(98,8892371098750475075720),(99,8892344068356080853173),(103,139654083764327),(105,1071986469458518211),(114,72846082571938719637774489),(118,67707705116723724418359449),(119,1835222),(120,8265100722255575720089),(121,1085494517682479240),(125,16108011625),(128,131953275003048),(129,105565331324985),(131,113945723106197227126054953),(132,128108541313192),(135,76775497467183221668536493),(136,68009198638809090744451225),(137,1058464123825193155),(147,864783497633407033),(148,72846488553457669969150128),(149,7933005281335228702841),(153,72846082535912671599206553),(155,1013427027100213401),(157,1013427027100213417),(159,105563317805113),(161,77379554490082915851157656),(162,77380144655278989490167977),(163,9408924968810616201385),(164,7121285485099551572116),(165,1720444883556556847),(166,945853897682213227702101172308),(169,7261909808262209505800029934780454),(173,139653413519542),(178,8744716069821694279861),(188,8818602118711533289630),(189,959372285894271129),(197,120),(205,14228578425),(210,117661972742198),(214,93696437038120666986373161),(215,864792845495894168),(220,123159531028601),(221,64382384290980105672786084),(226,15503884440),(228,1835160),(229,12215287865),(232,117661972824128),(233,1720514708115996782),(234,1878057675569782834),(235,1753240),(237,7527140876318724554900),(244,842272647731691668),(246,1144017671995867295),(247,864793395251355752),(249,1761406),(252,11806407135271785529389),(256,54709723211336026663592027),(257,959370087005331609),(265,15100903514),(276,14295474266),(278,14295867482),(279,873801142919979098),(280,927853687049044059),(283,959377233696596121),(284,64382458077957500022628501),(286,38387859380283454134116408),(292,8301940156211544694937),(301,959378883769442473),(317,633898146676459634463287673025),(339,8560257641233065255107),(341,959367338091905177),(357,100065759666233),(361,14094177265709348806766),(364,1711436585461260333),(374,76773873942032803559751850),(421,112163139592379),(424,112162871140533),(435,1013427026294808741),(436,1013427026294808729),(462,105565600006207),(472,1058457525949923484),(515,2089050),(516,1032282),(521,8892344063958369771673),(534,77380144655277889911382176),(536,117661972889721),(563,1085496716369977517),(566,563016480854605880),(604,633898146602654643219580125360),(605,37782916652443498103365680),(610,13909417057456738754619),(616,14228717689),(626,11476992165),(642,140202833862830),(658,855786745685713044),(708,1062978717293699247),(722,13422764117),(724,72846340749793457857699976),(729,29017724957496355705962526),(754,8301940162808614428822),(757,7084387462562756493368),(758,8301994212603360493704),(774,105563922063512),(808,1720444884227645487),(815,15101239386),(818,1085497268340482223),(821,132507192058014),(835,1711436585125814331),(840,130304276013204),(842,14362288213),(873,1040424983753687203),(874,14093884482799194824759),(875,130303403532450),(891,208920095703165),(893,572025879535648830),(914,1720444882751332383),(920,216058464321554),(924,224855362748446),(928,3547457),(935,220457316237342),(953,1720444883556851791),(959,118204412534823),(967,208915598417979),(980,3449143),(992,8560329698827103183043),(1004,3416411),(1008,3449175),(1010,229254751731762),(1016,72844901930781155104465056),(1023,3481959),(1024,1058449279075770522),(1030,4132561623149539852316),(1033,33854018603831621241389086),(1037,3481969),(1044,15033630841),(1056,3416445),(1063,1157557611157856458),(1086,11437553315291949621270),(1099,1693479915003781176),(1112,129758144225455),(1114,126457259958377),(1149,105561236906039),(1151,105565331071033),(1160,15034024057),(1186,92367097372725),(1207,11544002637),(1213,14228070425),(1214,105564391546937),(1218,15034138745),(1224,864791195288543289),(1226,117111143178393),(1232,215509513912350),(1236,1720444884026351671),(1237,873797844385079445),(1238,3383607),(1244,2878034374362090684444),(1249,14363033721),(1255,1076469725167837367),(1264,3383679),(1265,4686017990757257560120),(1266,4686017992406457630776),(1270,1148524020402397338),(1278,210015244378174),(1302,1143983032211701822),(1315,11437274092115052650518),(1319,8892393620597372223599),(1322,8892375602350102462600),(1332,563016481123401784),(1334,15503982713),(1342,140201558548671),(1344,77380661380308926557708457),(1358,123156108107928),(1366,140201961259129),(1374,873801142920011931),(1375,208915598319645),(1378,132507057873052),(1380,132507192090782),(1383,99517682000020),(1405,1720444882952609847),(1407,815247751231381667),(1413,819747501359702073),(1414,959372835851509917),(1418,1711473424000327788),(1450,93696436785893249061896230),(1454,17114595449),(1455,1878059874593038386),(1456,115463853326510728799469615),(1458,109962438058089),(1467,869299194237984938),(1468,105565196853305),(1477,115463853326510728799469599),(1493,963886880973070394),(1503,68009198652322638539915417),(1520,1720444884026613847),(1539,93696215424967663082061846),(1541,14093884482799194873911),(1548,959370086870974617),(1549,1071986469458370723),(1557,11437553315291949621286),(1560,1080994766009639021),(1572,4686036004055584088123),(1576,70126220762172394527023240),(1580,873787398823288983),(1591,15101239468),(1597,4612231011161266937912),(1605,7121258451955640090760),(1610,126455112474729),(1614,7896071247043240837177),(1629,72846562344937562890952873),(1634,869298094726373530),(1665,128658296529007),(1673,869298094457921700),(1695,15033376853),(1697,15034122361),(1705,959372836052836505),(1711,14362935448),(1712,959373385405841557),(1724,1693419987324641335),(1725,918837140468826260),(1742,10201538645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ba016c02d00d1 0x16600281cb00b2 0x2efa027c04f0009 0x17b4010834b047e) (w 0x1c42758405081e 0x179400982d9157e 0x24243f088411036 0x13fc429885110aa)) (q (w 0x24bc5f08565098e 0x1a42ca802b10da 0x13c32481cb071a 0x251416b802d00b2) (w 0x1bc02385d7000a 0x255c45480050396 0x1ec1524021803e 0x41c3f289ad0c96))) (q (q (w 0xae0c2882f105a 0x9604880251371 0x8601080330079 0x62a016c3850099) (w 0x2de400240218042 0x76a002c18b0042 0x140338229045a 0x1b5446240219052)) (q (w 0x20b44f089611292 0xec45a40338da2 0x8401985d501f6 0x8636488dd11ea) (w 0x1445a80f11051 0x8601088dd18f6 0x255c44681ad1189 0x102444b882d135a)))) (q (q (q (w 0xcc46e403b91ba 0x7c0108c950076 0xce32f80218d92 0x30ac00081d500e9) (w 0x23140e982790702 0x255c000c02d0ee6 0x1b2446e803309ba 0x20bc41689ad13c2)) (q (w 0xb4a019c9610da2 0x1ea44f08c2b0b6e 0x23143c78845107e 0x96c4b088f512ae) (w 0x23740198c6f004e 0xce00286c90042 0x7a01dc3670009 0x2d7c39840338066))) (q (q (w 0x204c0be80731342 0x30ac43e856716c2 0x10c05382791352 0xb4000888f118e) (w 0x137432f88dd098a 0x20b44d689e10042 0xcc64a86d1105e 0x8600f89610d92)) (q (w 0x18740258ac90d51 0x31c39082e10116 0x2e2c2d9402d800a 0x1b2401080b68067) (w 0x27f4019403d800a 0x27844d68afb16c2 0x21b2019c38104f2 0x1b4428788b5003a))))) (q (q (q (q (w 0x40194043800a 0x20bc41689e1135a 0x2374462891d0086 0xf42ca895712c2) (w 0x6364802109ba 0x143c43680850825 0x141c4a48005123a 0x256c2ea8c95116a)) (q (w 0x237448e89e518f6 0x24c4ab896111ea 0x1b24010801f0002 0x8632f89850003) (w 0x2b1439080c704f5 0x278c3218d03019e 0x26142b282e1161a 0x144b08957125e))) (q (q (w 0xcc09d8c948067 0x140008021130a 0x86000892f0182 0x21b409b801d0861) (w 0x8449789850a06 0x2472010c0050002 0x13d40eb80ef06d2 0x23744978c7b192a)) (q (w 0x14010800111ea 0x5046454001803e 0x131c0154021800a 0x231413c80608057) (w 0x29f423c88dd0d82 0x1b8419383d706e6 0x101c368882f1082 0x1b0c385808f0096)))) (q (q (q (w 0x1413382f10002 0x51c00e81c88067 0x43618033116a 0x23c025806d000a) (w 0x140c46c40338002 0xcc4ab403d90c2 0x10e361801c8067 0x141c0e480ed1239)) (q (w 0x325445a80051292 0x12c58a404780b6 0xcc4178841011e 0x75a026c6d10002) (w 0xeec1ce80e50d92 0x212c3a085ab0246 0x237447a86870656 0x12dc384808f0096))) (q (q (w 0x12dc5408505000a 0x1342ea8c95116a 0x23c01980470e12 0x12019c01f0002) (w 0x2d7400040438086 0x136019895a808f 0xaa027c6c103ad 0x2314497888d04f2)) (q (w 0x1b04002853f04b6 0x1b4402688dd080e 0xcc02386c301f6 0x2015c9570002) (w 0xac07d81ef0d86 0x10c027402b8066 0x2ab400040438002 0x3ec2f580430056)))))) (q (q (q (q (q (w 0x29b4000c01f0066 0xce36280008057 0x712021c6c70001 0x10c00e8721006e) (w 0xde00280010056 0x5b40b081e118dd 0x4a2023c005032a 0x35846378acf0d22)) (q (w 0x12dc2f487c1008e 0x32ec01c4047800a 0x1a1c02f40398cd6 0x17a44288841007a) (w 0x358201ec0370002 0x1a9c10286910da6 0x190c637817104c6 0x11c025803d03a6))) (q (q (w 0x1f0402183690d8a 0x401584b70bd2 0x2b14032403d800a 0x81c0dd40478a86) (w 0x2b3c637404d8412 0x28b202cc00500ce 0x17a402c86a70c86 0x134637405b896e)) (q (w 0x1734353404d800a 0x16c00a8a55009a 0x12c25b85e90126 0xdc021803d008e) (w 0x3062026c0010056 0x14637820f0422 0xfec050800e80bf 0x17c00a81af018a)))) (q (q (q (w 0x401e8047009a 0x1402180370056 0xe44d580a8802b 0x104c62880f30832) (w 0x12dc2f482f70026 0xac00081c5000a 0x9240e24039802a 0x540158001158a)) (q (w 0x3a01ec0050072 0x4c2d4843f08ea 0x71400284b705ee 0x42f48039007a) (w 0x1bea007c0150056 0x12ec4b0823f149e 0x12c0e881a51756 0x12dc2f486c50126))) (q (q (w 0x3c03280150086 0x3e000802b006e 0x7445d58c4912c1 0x291c271892e8027) (w 0x4c34388450f52 0x18740e881a51756 0x54000800f0d8a 0x435f80370086)) (q (w 0x14021801c801f 0x560038a688027 0x4e00080130035 0x4362823703ad) (w 0x1c0f7401b800a 0x10c00780130036 0x1c01989c2800f 0x3e3628430800f))))) (q (q (q (q (w 0x96a009c65f1309 0x357a00dc005045a 0x1c0198985026e 0xcc0038431000a) (w 0x1b4441788410dee 0x26141b48d5e8057 0x1c019802b16ca 0x1c000800f000a)) (q (w 0x1e12d80048003 0x2232000c001003d 0x12007c86d05be 0x834637402b82f6) (w 0xce00282030556 0x13d40e882db1109 0x17d40424037993a 0x244201cc0050826))) (q (q (w 0xf641480050022 0x4436483690861 0x14fc01e4043800a 0x25ec023c00504b6) (w 0x10e01e804310da 0xb2c026c3690009 0xf6021803d0002 0x17e48e80110b49)) (q (w 0xf402180010596 0x11cc01f403d800a 0x1400082b7132a 0xfe01e8001001e) (w 0x304497812b0b49 0x3c002803f123a 0xac007c03d0002 0x400788ff0336)))) (q (q (q (w 0x25f4000800f027e 0x6e2000c001001e 0xbcc1a380110266 0x3e00280011aa6) (w 0x8421680890155 0x6e421881410e42 0x140008d53068e 0x4444c240118032)) (q (w 0x4007801d0d92 0x3e0078011000a 0x140008d5300bd 0xf5c08080508023) (w 0x141798347071a 0x46a98035016e 0x66002800f0022 0x44088801d0b49))) (q (q (w 0x354c48e80050002 0x6600280010032 0xf5403181350401 0x2ddc2728101052a) (w 0xd1c20389ed0726 0x4400c800505e6 0x350a007c001001e 0x46002800f01da)) (q (w 0x440dc800f0055 0x247401c86948023 0x66008800506d2 0x64002836909a1) (w 0x8bc0f440118022 0xfdc0148d7b02de 0x19c26d8229045a 0x46a18019800a))))))) (q (q (q (q (q (q (w 0x3a44008174803b 0xd440048d7b0046 0x19c4ca83fb00ba 0x225c4178841000a) (w 0x29b400789910002 0x34fc0a640218092 0x264444b882d13c2 0x1240108a6d001e)) (q (w 0x764b08011003a 0x2b3c36281090971 0x35ec014800d0dae 0x136c114822d07fa) (w 0x19c00280010026 0x4400e800f005e 0x3600e81b9000a 0x35ec1fe8023012d))) (q (q (w 0x44ca84730012 0x4400e800500ce 0x2600e81b9001a 0xc9c058809d0645) (w 0x20bc42086e300ba 0x1b1c006c001112e 0x4400786c9006e 0x4e00080190012)) (q (w 0x270a006c9910019 0x3436280010032 0x240088013001e 0x24019819a801b) (w 0x119c00582308027 0xbb40f6832300d6 0x1741a781e3063a 0x210463785430a7e)))) (q (q (q (w 0x26440008897105e 0xdcc090400b800a 0x167402d8abd18b2 0x5bc025866b0b4e) (w 0x35ec03286a70d5a 0x1f04637853f0d22 0x12dc00085e900b2 0x19c008800f0012)) (q (w 0x34004800b000a 0x2e008800f0026 0x301c3a7827d00fd 0x52c3b9837b16aa) (w 0x255c462877f0e4a 0x27844d688f5111a 0x225c4e1882d09ba 0x6600789910136))) (q (q (w 0x4c0058961012a 0x43a005c011001a 0x31bc02e834f0d22 0x240008067000a) (w 0x2644368882f1082 0x440058b650026 0x1342004c005001e 0x2600f80090016)) (q (w 0x3c015899100d9 0x2644025806c8017 0x23c361800f0022 0x2600f80090d7e) (w 0x12006c2f70009 0x5c4002401185e2 0x761a380048027 0x12010c34f0009))))) (q (q (q (q (w 0x19c0024023851e 0xbe3f880048053 0x12019c3510009 0x6ec0024035851a) (w 0xe66bd8004806f 0x1201ec5250009 0x924002403f817a 0x1260f480048087)) (q (w 0x1202cc6910009 0x26ac002405b82ca 0x17e6b0800480bb 0x12030c2030009) (w 0x20c00240639a26 0x19e0a4800480cb 0x12034c1450009 0x8e4002406b95fe))) (q (q (w 0x1b042728030800b 0x187402080330072 0x1b2426d800b08e6 0x2400080290056) (w 0x29b44c28d43001e 0x244c880148017 0x5e430a4015801e 0x104024803d022e)) (q (w 0xe403084e5002a 0x31bc29f802100b2 0x3c0008029009a 0xc200ac00b0012) (w 0x10410981e30042 0x29a2014c4070c3a 0x3ec015c8c511f6 0x2400580290d92)))) (q (q (q (w 0xa63628001001e 0x30c402e80130761 0x1040218023006a 0x1944012400d801a) (w 0x190c60d800d00aa 0xc9c0fe87250de6 0x114416846d13c2 0x23d41bd8d79058a)) (q (w 0x187407d800b001e 0x1b2446280010082 0x258401480150012 0x640f9400b8d82) (w 0x1b2401480150016 0x3ec007802a8017 0x1b14364800b0012 0x7c00a891d0d2a))) (q (q (w 0xfc11680528013 0x2e025895b0002 0x5c034884f0399 0x6840898417011a) (w 0x19941fc844d07e2 0x1c03380050d92 0x74008826700ca 0x36000803f0012)) (q (w 0x3e2b483890de9 0x2524406854312dd 0xdec605804503f2 0x27840258601118a) (w 0x258441c8741105a 0x1b24368803f11ea 0x187400680010096 0xba009c04b0016)))))) (q (q (q (q (q (w 0x273c662802d153a 0x113406983f102b6 0x1c033800507f2 0x74008826700ca) (w 0x401f861d0012 0x159405740058096 0x18044b0892f098e 0x20bc3ec88410096)) (q (w 0x1e00586d10026 0x2400686c90205 0x2c002813e8017 0x12c30e8009000e) (w 0x23c4ad400592b6 0xa002c04b000a 0x23d400d8091047a 0x33c4f2837b0712))) (q (q (w 0x1b0446282cb12c2 0x1a040d180090d92 0x75c00289570c4e 0xb2c53440038012) (w 0xe00180090d92 0xc002c00900f1 0x24740048d9c8007 0x18a001c003000f)) (q (w 0x2e00e805109ca 0x15c043872100f9 0x2c2c036861d0392 0xc00480010016) (w 0xbb42728036801b 0x11b430e83270b12 0x24093800100da 0x1400686c90006)))) (q (q (q (w 0x197c4a4400d800e 0x25ec004886d0a2a 0x54a008c00910da 0x223406781850a2e) (w 0x1dcc0a587390f9e 0x23144368957001e 0x20b44f088350ffe 0x2c585889709ba)) (q (w 0x4400180090002 0x21b403b8961001a 0x16c458400b8012 0x78c0d782ed063a) (w 0x31bc36480270042 0x21b400085151292 0x1dc001800b0012 0x21b44bd800910da))) (q (q (w 0x240e4400b8012 0x1b245858a68801b 0x2c02580030012 0x13a001c00903ae) (w 0x12001c0030012 0x7c001800b8d8a 0xc0238c948007 0x8403582ec801f)) (q (w 0xe402f800103be 0xa9c637803b004e 0x4364800d096e 0x22d464a80fb0baa) (w 0x16002800f0006 0x16ac1d2860d063d 0x2a0401985050286 0x3438484b70a7e))))) (w 0x17540048001000a 0xc45a8c9501f6 0x62c0058007001e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R (R Z1744 u66 66) u114 114),Z2700⟩,⟨⟨Z501,Z4035,Z501,Z501⟩,(R Z1291 u58 58),(R u7 Z1974 7),Z2859⟩,⟨⟨(R u7 Z697 7),Z4101,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u44 Z2232 44),(R Z3261 u125 125)⟩,⟨Z903,Z1547,Z2418,Z3489⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3835,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),Z1783,Z2761⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,(R Z1344 u59 59),Z2019,Z2905⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,(R Z1478 u125 125),(R (R Z2300 u46 46) u61 61),Z3310⟩,⟨(R Z950 u67 67),Z1573,Z2471,Z3564⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3874,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1168,Z1852,(R Z2805 u114 114)⟩,⟨⟨Z610,Z4068,Z610,Z610⟩,Z1380,(R u57 Z2070 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z784,Z4134,Z784,Z784⟩,Z1499,(R u110 Z2367 110),Z3339⟩,⟨Z994,Z1617,(R Z2615 u59 59),Z3615⟩⟩,⟨⟨⟨Z457,Z4018,Z457,Z457⟩,Z1200,(R u6 Z1921 6),Z2833⟩,⟨⟨(R u6 Z650 6),Z4085,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,(R u44 Z2175 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4152 u50 50) u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2390,Z3410⟩,⟨Z1037,(R u1 Z1647 1),Z2657,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1752,(R Z2721 u61 61)⟩,⟨⟨Z507,Z4039,Z507,Z507⟩,(R Z1295 u58 58),(R u71 Z1988 71),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z704 7),(R (R Z4106 u50 50) u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1426,(R u44 Z2236 44),Z3298⟩,⟨Z916,Z1553,Z2422,Z3501⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3841,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),Z1828,(R Z2776 u50 50)⟩,⟨⟨(R Z575 u108 108),(R (R Z4056 u50 50) u114 114),(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1348 u59 59),(R Z2034 u8 8),Z2909⟩,⟨⟨Z755,Z4122,Z755,Z755⟩,Z1482,(R u110 Z2311 110),Z3314⟩,⟨Z962,Z1579,Z2481,Z3575⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3878,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,(R Z1875 u5 5),Z2811⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,Z1384,(R u57 Z2078 57),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R Z790 u72 72),(R (R Z4140 u50 50) u114 114),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1509,(R u110 Z2372 110),Z3372⟩,⟨Z1000,Z1623,(R Z2620 u59 59),Z3633⟩⟩,⟨⟨⟨Z466,Z4022,Z466,Z466⟩,(R Z1210 u72 72),(R u110 (R u70 Z1940 70) 110),Z2838⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4089,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1407,Z2188,(R u110 Z3204 110)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4156,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1529,Z2398,Z3424⟩,⟨Z1048,(R u1 Z1659 1),Z2679,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3823,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),(R Z1768 u3 3),Z2742⟩,⟨⟨(R Z521 u67 67),Z4043,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),Z2890⟩,⟨⟨(R u71 Z720 71),Z4110,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),(R u44 Z2240 44),Z3302⟩,⟨Z925,Z1563,Z2433,Z3517⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3860,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),Z1841,Z2787⟩,⟨⟨(R Z579 u108 108),Z4060,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u123 Z1366 123),Z2045,(R u57 Z2927 57)⟩,⟨⟨Z768,Z4126,Z768,Z768⟩,Z1488,(R u110 Z2358 110),Z3319⟩,⟨Z974,Z1584,(R u57 Z2503 57),Z3591⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R Z1187 u8 8),Z1890,Z2815⟩,⟨⟨(R Z628 u69 69),Z4076,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1388,Z2086,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4144,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,(R u110 Z2378 110),Z3378⟩,⟨Z1004,Z1629,(R u123 Z2640 123),Z3663⟩⟩,⟨⟨⟨Z474,Z4027,Z474,Z474⟩,(R u57 Z1220 57),(R u70 Z1947 70),Z2844⟩,⟨⟨(R u70 Z676 70),Z4093,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u44 Z2224 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z882,Z4161,Z882,Z882⟩,Z1533,Z2409,Z3443⟩,⟨Z1057,(R (R Z1687 u105 105) u113 113),Z2690,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3828,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),Z1775,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z526 u67 67),Z4047,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1327,(R u71 Z2003 71),Z2901⟩,⟨⟨(R u71 Z727 71),Z4114,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u44 Z2247 44),Z3306⟩,⟨Z931,Z1569,(R u44 Z2442 44),Z3545⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3864,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),Z1848,(R Z2800 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4064,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1376,(R Z2059 u72 72),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z775,Z4130,Z775,Z775⟩,Z1493,(R u110 Z2362 110),Z3328⟩,⟨Z981,(R Z1609 u64 64),Z2606,Z3610⟩⟩,⟨⟨⟨Z440,Z3886,Z440,Z440⟩,Z1193,(R Z1901 u69 69),Z2821⟩,⟨⟨(R u6 Z638 6),Z4080,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,(R u110 Z2161 110),Z3096⟩,⟨⟨Z814,(R (R Z4148 u50 50) u114 114),Z814,Z814⟩,Z1518,Z2382,Z3385⟩,⟨(R Z1027 u5 5),Z1636,Z2653,Z3703⟩⟩,⟨⟨⟨Z490,Z4031,Z490,Z490⟩,(R u57 Z1229 57),Z1958,Z2853⟩,⟨⟨(R u7 Z688 7),Z4097,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R u44 Z2228 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4165,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1540,Z2413,Z3470⟩,⟨(R u6 Z1073 6),Z1724,(R Z2694 u114 114),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R (R Z1745 u66 66) u114 114),Z2703⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,(R Z1292 u58 58),(R u7 Z1976 7),Z2863⟩,⟨⟨(R u7 Z700 7),Z4102,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,(R u44 Z2233 44),Z3291⟩,⟨Z905,Z1549,Z2419,Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3837,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R Z1797 u67 67),Z2762⟩,⟨⟨Z561,Z4053,Z561,Z561⟩,(R Z1345 u59 59),Z2025,Z2906⟩,⟨⟨Z739,Z4119,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2301 u46 46) u61 61),Z3311⟩,⟨Z951,Z1575,(R u110 Z2475 110),Z3566⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3875,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1170,Z1858,Z2806⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,Z1381,(R u57 Z2072 57),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R Z786 u72 72),Z4135,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1500,(R u110 Z2368 110),Z3341⟩,⟨Z996,Z1618,(R Z2616 u59 59),Z3616⟩⟩,⟨⟨⟨Z459,Z4019,Z459,Z459⟩,Z1202,(R u6 Z1924 6),Z2834⟩,⟨⟨(R u70 Z661 70),Z4086,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R u44 Z2177 44),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,Z1525,Z2392,Z3412⟩,⟨Z1039,(R u1 Z1650 1),Z2665,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),Z1754,(R Z2722 u61 61)⟩,⟨⟨Z510,Z4040,Z510,Z510⟩,Z1312,(R u71 Z1991 71),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z706 7),Z4107,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u44 Z2237 44),Z3299⟩,⟨(R Z919 u3 3),Z1555,Z2424,Z3505⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3854,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z1829,Z2781⟩,⟨⟨(R Z576 u108 108),Z4057,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1354,Z2038,Z2910⟩,⟨⟨Z758,Z4123,Z758,Z758⟩,Z1485,(R (R Z2328 u105 105) u125 125),Z3315⟩,⟨Z964,Z1581,(R Z2486 u108 108),Z3577⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3879,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,Z1881,Z2812⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1385,(R u57 Z2080 57),(R u123 Z3050 123)⟩,⟨⟨(R u1 Z795 1),Z4141,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R u110 Z2374 110),Z3373⟩,⟨Z1001,Z1626,(R u123 Z2625 123),Z3635⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4024,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1212 u72 72),(R u70 Z1941 70),Z2839⟩,⟨⟨(R u70 Z670 70),Z4090,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R Z2196 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,Z1530,Z2399,Z3425⟩,⟨(R Z1051 u69 69),(R u65 Z1670 65),Z2680,Z3739⟩⟩⟩,⟨⟨⟨⟨Z187,Z3824,Z187,Z187⟩,Z1105,(R Z1769 u3 3),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z522 u67 67),Z4044,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1999 71),Z2892⟩,⟨⟨(R u71 Z721 71),Z4111,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R u44 Z2241 44),Z3303⟩,⟨Z926,Z1564,Z2434,Z3519⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1844,Z2788⟩,⟨⟨Z580,Z4061,Z580,Z580⟩,(R u123 Z1368 123),Z2048,(R u57 Z2928 57)⟩,⟨⟨Z769,Z4127,Z769,Z769⟩,Z1490,(R u110 Z2359 110),Z3320⟩,⟨Z976,Z1585,(R u57 Z2505 57),Z3593⟩⟩,⟨⟨⟨Z431,Z3883,Z431,Z431⟩,(R Z1189 u8 8),Z1892,Z2817⟩,⟨⟨(R Z630 u69 69),Z4077,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1389,Z2117,(R u123 Z3083 123)⟩,⟨⟨(R u1 Z806 1),Z4145,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R u110 Z2379 110),Z3380⟩,⟨Z1009,Z1633,(R Z2643 u113 113),Z3689⟩⟩,⟨⟨⟨Z477,Z4028,Z477,Z477⟩,(R u57 Z1223 57),(R u110 (R u70 Z1949 70) 110),Z2845⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4094,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1413,(R u44 Z2225 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z892 u66 66),Z4162,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1534,Z2410,Z3445⟩,⟨(R u6 Z1063 6),(R (R Z1716 u2 2) u50 50),Z2691,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3829,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1118 7),Z1777,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z527,Z4048,Z527,Z527⟩,Z1330,(R u71 Z2004 71),Z2902⟩,⟨⟨(R u71 Z729 71),Z4115,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2276,Z3307⟩,⟨(R Z947 u67 67),Z1570,(R (R Z2459 u46 46) u64 64),Z3546⟩⟩,⟨⟨⟨Z368,Z3866,Z368,Z368⟩,(R u71 Z1156 71),(R Z1849 u108 108),(R Z2801 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4065,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,(R Z2060 u72 72),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1494,(R u110 Z2363 110),Z3331⟩,⟨Z985,(R Z1610 u64 64),Z2607,Z3611⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4015,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1194,(R Z1902 u69 69),Z2823⟩,⟨⟨(R u6 Z641 6),Z4082,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1393,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z821 65),(R (R Z4149 u50 50) u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2383,Z3386⟩,⟨Z1032,Z1637,Z2654,Z3708⟩⟩,⟨⟨⟨Z493,Z4032,Z493,Z493⟩,(R u57 Z1231 57),(R u7 Z1967 7),Z2854⟩,⟨⟨(R u7 Z691 7),Z4098,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,(R u44 Z2229 44),(R u123 Z3255 123)⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,Z1541,Z2414,Z3472⟩,⟨(R u6 Z1076 6),Z1730,(R Z2695 u114 114),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),Z1746,Z2712⟩,⟨⟨Z504,Z4037,Z504,Z504⟩,(R Z1293 u58 58),(R u7 Z1977 7),Z2865⟩,⟨⟨(R u7 Z701 7),Z4103,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1422,(R u44 Z2234 44),Z3294⟩,⟨Z907,Z1550,Z2420,Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3839,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R Z1798 u67 67),Z2767⟩,⟨⟨Z567,Z4054,Z567,Z567⟩,(R Z1346 u59 59),Z2028,Z2907⟩,⟨⟨Z745,Z4120,Z745,Z745⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2304 110),Z3312⟩,⟨Z952,Z1576,(R u110 Z2476 110),Z3572⟩⟩,⟨⟨⟨Z391,Z3876,Z391,Z391⟩,Z1174,Z1860,Z2807⟩,⟨⟨Z616,(R (R Z4070 u50 50) u114 114),Z616,Z616⟩,Z1382,(R u57 Z2074 57),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z787 u72 72),Z4137,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1502,(R u110 Z2369 110),Z3351⟩,⟨Z998,Z1620,(R Z2618 u59 59),Z3619⟩⟩,⟨⟨⟨Z460,Z4020,Z460,Z460⟩,Z1204,(R u70 Z1935 70),Z2835⟩,⟨⟨(R u70 Z664 70),Z4087,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,Z2181,(R u110 Z3198 110)⟩,⟨⟨Z847,Z4154,Z847,Z847⟩,Z1526,Z2394,Z3413⟩,⟨Z1041,(R u1 Z1655 1),Z2667,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3816,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),Z1760,(R Z2726 u61 61)⟩,⟨⟨Z512,(R (R Z4041 u50 50) u114 114),Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z714 71),Z4108,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,(R u44 Z2238 44),Z3300⟩,⟨(R Z921 u3 3),Z1561,Z2430,Z3510⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3858,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),Z1837,Z2782⟩,⟨⟨(R Z577 u108 108),Z4058,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u123 Z1357 123),Z2042,Z2911⟩,⟨⟨(R Z760 u8 8),Z4124,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1486,(R u110 Z2356 110),Z3317⟩,⟨Z966,Z1582,(R u57 Z2499 57),Z3579⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3880,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1184 u8 8),Z1884,Z2813⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1386,(R u57 Z2081 57),Z3052⟩,⟨⟨(R u1 Z798 1),Z4142,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R u110 Z2376 110),Z3375⟩,⟨Z1002,Z1627,(R u123 Z2637 123),Z3645⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4025 u50 50) u114 114),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1213 u72 72),(R u70 Z1944 70),Z2840⟩,⟨⟨(R u70 Z673 70),Z4091,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R u123 Z2216 123),Z3211⟩,⟨⟨Z873,Z4158,Z873,Z873⟩,Z1531,Z2401,Z3427⟩,⟨(R Z1053 u69 69),(R u65 Z1673 65),Z2681,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3826,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1110,Z1773,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z524 u67 67),Z4045,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2896⟩,⟨⟨(R u71 Z723 71),Z4112,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),(R u44 Z2242 44),Z3304⟩,⟨Z928,Z1565,Z2435,Z3522⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R Z1846 u108 108),Z2793⟩,⟨⟨Z590,Z4062,Z590,Z590⟩,(R Z1369 u89 89),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,Z1491,(R u110 Z2360 110),Z3321⟩,⟨Z978,Z1586,Z2594,Z3602⟩⟩,⟨⟨⟨Z433,Z3884,Z433,Z433⟩,Z1190,Z1895,Z2819⟩,⟨⟨(R Z631 u69 69),Z4078,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1390,(R u44 Z2121 44),(R u123 Z3085 123)⟩,⟨⟨(R u1 Z808 1),Z4146,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R u110 Z2380 110),Z3382⟩,⟨Z1022,Z1634,Z2647,Z3690⟩⟩,⟨⟨⟨Z480,Z4029,Z480,Z480⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2846⟩,⟨⟨(R u110 (R u70 Z679 70) 110),(R (R Z4095 u50 50) u114 114),(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1414,(R u44 Z2226 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4163,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1535,Z2411,Z3446⟩,⟨(R u6 Z1065 6),Z1720,Z2692,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3830,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1122 7),Z1778,Z2753⟩,⟨⟨(R u44 Z536 44),Z4049,(R u44 Z536 44),(R u44 Z536 44)⟩,Z1333,Z2005,Z2903⟩,⟨⟨(R u71 Z730 71),(R (R Z4116 u50 50) u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2297 u46 46) u61 61),Z3308⟩,⟨(R Z948 u67 67),Z1571,(R u110 Z2464 110),Z3550⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R Z1850 u108 108),(R Z2802 u114 114)⟩,⟨⟨(R Z604 u5 5),Z4066,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1378,(R Z2061 u72 72),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,Z1496,(R u110 Z2365 110),Z3333⟩,⟨Z990,(R Z1612 u64 64),Z2610,Z3613⟩⟩,⟨⟨⟨Z450,Z4016,Z450,Z450⟩,Z1196,Z1905,Z2824⟩,⟨⟨(R u6 Z644 6),(R (R Z4083 u50 50) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,Z2170,Z3158⟩,⟨⟨(R u65 Z824 65),(R (R Z4150 u50 50) u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2385,Z3388⟩,⟨Z1034,Z1638,Z2655,Z3710⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4033,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1232 57),(R u7 Z1971 7),Z2857⟩,⟨⟨(R u7 Z694 7),Z4099,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R u44 Z2230 44),(R u123 Z3256 123)⟩,⟨⟨Z900,Z4167,Z900,Z900⟩,Z1543,Z2415,Z3483⟩,⟨(R u6 Z1077 6),(R (R Z1742 u66 66) u114 114),(R Z2696 u114 114),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3805,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),Z1749,Z2713⟩,⟨⟨Z506,Z4038,Z506,Z506⟩,(R Z1294 u58 58),(R u7 Z1978 7),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4105,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1423,(R u44 Z2235 44),Z3296⟩,⟨Z913,Z1552,Z2421,Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3840,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),Z1799,Z2768⟩,⟨⟨Z570,Z4055,Z570,Z570⟩,(R Z1347 u59 59),(R Z2033 u8 8),Z2908⟩,⟨⟨Z749,Z4121,Z749,Z749⟩,Z1481,(R u110 Z2306 110),Z3313⟩,⟨Z956,Z1578,(R u110 Z2477 110),Z3574⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3877,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,Z1866,Z2808⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,Z1383,(R u57 Z2076 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R Z789 u72 72),Z4139,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1508,(R u110 Z2371 110),Z3353⟩,⟨Z999,Z1621,(R Z2619 u59 59),Z3620⟩⟩,⟨⟨⟨Z463,Z4021,Z463,Z463⟩,Z1207,(R u70 Z1938 70),Z2836⟩,⟨⟨(R u70 Z667 70),Z4088,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1406,Z2183,(R u110 Z3200 110)⟩,⟨⟨Z856,Z4155,Z856,Z856⟩,Z1528,Z2396,Z3415⟩,⟨Z1045,(R u1 Z1658 1),(R Z2670 u50 50),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3818,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),Z1763,Z2736⟩,⟨⟨Z513,Z4042,Z513,Z513⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),Z2889⟩,⟨⟨(R u71 Z717 71),Z4109,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),(R u44 Z2239 44),Z3301⟩,⟨(R Z924 u3 3),Z1562,Z2432,Z3512⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3859,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),Z1838,Z2783⟩,⟨⟨(R Z578 u108 108),Z4059,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1365,Z2043,(R u57 Z2926 57)⟩,⟨⟨(R Z761 u8 8),(R (R Z4125 u50 50) u114 114),(R Z761 u8 8),(R Z761 u8 8)⟩,Z1487,(R u110 Z2357 110),Z3318⟩,⟨Z973,Z1583,(R u57 Z2502 57),Z3589⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,(R Z1186 u8 8),Z1889,Z2814⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,(R u57 Z2083 57),(R u44 Z3072 44)⟩,⟨⟨(R u1 Z802 1),Z4143,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,(R u110 Z2377 110),Z3376⟩,⟨Z1003,Z1628,Z2639,Z3651⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4026,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1214 u72 72),(R u110 (R u70 Z1946 70) 110),Z2841⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4092,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1411,(R (R Z2218 u105 105) u108 108),Z3231⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,Z1532,Z2404,Z3441⟩,⟨(R Z1054 u69 69),(R u65 Z1679 65),Z2683,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3827,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),Z1774,(R Z2750 u125 125)⟩,⟨⟨(R Z525 u67 67),Z4046,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1322,(R u71 Z2002 71),Z2900⟩,⟨⟨(R u71 Z726 71),Z4113,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R u44 Z2243 44),Z3305⟩,⟨Z929,Z1566,(R u44 Z2440 44),Z3524⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R Z1847 u108 108),Z2794⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,Z1375,Z2054,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z772,Z4129,Z772,Z772⟩,Z1492,(R u110 Z2361 110),Z3323⟩,⟨Z979,Z1587,Z2601,Z3608⟩⟩,⟨⟨⟨Z437,Z3885,Z437,Z437⟩,Z1191,(R Z1900 u69 69),Z2820⟩,⟨⟨(R u6 Z635 6),Z4079,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,(R (R Z2142 u46 46) u58 58),(R u123 Z3087 123)⟩,⟨⟨(R u1 Z811 1),(R (R Z4147 u50 50) u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R u110 Z2381 110),Z3384⟩,⟨(R Z1025 u5 5),Z1635,Z2652,Z3696⟩⟩,⟨⟨⟨Z484,Z4030,Z484,Z484⟩,(R u57 Z1226 57),(R u110 (R u70 Z1951 70) 110),Z2847⟩,⟨⟨Z686,Z4096,Z686,Z686⟩,Z1415,(R u44 Z2227 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4164,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1538,Z2412,Z3469⟩,⟨(R u6 Z1069 6),Z1721,Z2693,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3833,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),Z1780,Z2755⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1336,Z2011,Z2904⟩,⟨⟨(R u71 Z732 71),Z4117,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2299 u46 46) u61 61),Z3309⟩,⟨(R Z949 u67 67),Z1572,Z2470,Z3563⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3873,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,(R Z1851 u108 108),(R Z2804 u114 114)⟩,⟨⟨Z609,Z4067,Z609,Z609⟩,Z1379,(R u57 Z2067 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z781,(R (R Z4133 u50 50) u114 114),Z781,Z781⟩,Z1497,(R u110 Z2366 110),Z3335⟩,⟨Z993,(R Z1613 u64 64),Z2613,Z3614⟩⟩,⟨⟨⟨Z451,Z4017,Z451,Z451⟩,Z1198,(R u6 Z1915 6),Z2829⟩,⟨⟨(R u6 Z647 6),Z4084,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u44 Z2174 44),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),(R (R Z4151 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2388,Z3390⟩,⟨Z1035,Z1639,Z2656,Z3718⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4034,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1269,(R u7 Z1973 7),Z2858⟩,⟨⟨(R u7 Z695 7),Z4100,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,(R u44 Z2231 44),Z3257⟩,⟨Z902,Z1544,Z2416,Z3488⟩,⟨(R u70 Z1086 70),(R (R Z1743 u66 66) u114 114),(R Z2697 u114 114),Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
