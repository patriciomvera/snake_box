import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1866862 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1032294) (lf 286739) (lf 286739)) (lf 11879702699) (lf 13893198023) (lf 3195139)) (node (lf 1234000593027235859) (lf 855785096552530070) (lf 999919527894007962) (lf 3342667)) (node (lf 120409073901723) (lf 106115557187741) (lf 59930162274341) (lf 1032197)) (node (lf 810742502000967812) (lf 46734412161093) (lf 69826572574799) (lf 105565330604086))) (node (node (lf 565253) (lf 62126769446957) (lf 132506252353737) (lf 3162383)) (node (lf 83418980732527781374738436) (lf 101717107974297) (lf 121510733455565) (lf 3490145)) (node (lf 12684861589) (lf 9298023808193998979228) (lf 136905372803273) (lf 12080021521)) (node (lf 89464347826477860678565896) (lf 13893165251) (lf 141303419314385) (lf 12483280954))) (node (node (lf 7379454313395251101828) (lf 12550840499) (lf 1531272257522401300) (lf 3309861)) (node (lf 10671562903) (lf 7084382990303170461848) (lf 1826911) (lf 3482023)) (node (lf 1318945) (lf 864796144299327662) (lf 1062978719843958954) (lf 10201382936)) (node (lf 102815948431523) (lf 58829979607107) (lf 141303956185273) (lf 131954818023496))) (node (node (lf 1695879) (lf 101716973740181) (lf 53332287332377) (lf 3391803)) (node (lf 101715631349909) (lf 855786745484361882) (lf 12986944728738600517664) (lf 10201636888)) (node (lf 15235080355) (lf 9445602264933327044768) (lf 132507057873101) (lf 138549740404776)) (node (lf 11879686315) (lf 13758980293) (lf 140754468700348) (lf 14630764634)))) (node (node (node (node (lf 1335429) (lf 138554572243056) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 16040714439) (lf 3449251)) (node (lf 10403111059) (lf 1515577) (lf 53332555816989) (lf 3375445)) (node (lf 981886983952629915) (lf 139100906021045) (lf 13134568226422339960868) (lf 12080021511)) (node (lf 56628540153895) (lf 97926090784102505085681668) (lf 132507192090799) (lf 12214632502))) (node (node (lf 1613957) (lf 106114751783085) (lf 1745107) (lf 3522835)) (node (lf 117110136283283) (lf 136902151184567) (lf 139103053766813) (lf 3424613)) (node (lf 6375612447) (lf 69823350956091) (lf 131957033337000) (lf 1187942)) (node (lf 101716168319113) (lf 99135754527523827993837576) (lf 9445818464107209818288) (lf 123158187999296))) (node (node (lf 9887797121271134814212) (lf 12282388643) (lf 120960574963860) (lf 3522857)) (node (lf 12282224791) (lf 11584834534455803985946) (lf 69825364451407) (lf 3219847)) (node (lf 53328528777241) (lf 1581121) (lf 68727060930667) (lf 98967321215016)) (node (lf 129204361715875) (lf 129207314784459) (lf 16712007864) (lf 123159530176596))) (node (node (lf 927837191354318982) (lf 846777897163571364) (lf 1558297154291458122) (lf 3440961)) (node (lf 828750302635278472) (lf 68723570860085) (lf 141302345490653) (lf 12080685108)) (node (lf 55528088969251) (lf 13624713411) (lf 139104396091597) (lf 105565196386356)) (node (lf 11879686309) (lf 14832771277) (lf 141304224751857) (lf 131956428636256)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 62128917192783) (lf 3383707)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 53332555767837) (lf 3490133)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 57731273498665) (lf 15033491552)) (node (lf 100617059360931) (lf 918844288368394372) (lf 1974385) (lf 105565599039546))) (node (node (lf 1237127) (lf 106114751766697) (lf 1794259) (lf 3277079)) (node (lf 117110136348821) (lf 106115288703145) (lf 139103322218701) (lf 3359083)) (node (lf 12819112095) (lf 69823216705567) (lf 1630363545496281130) (lf 98966247473176)) (node (lf 8560118009301034107016) (lf 128107132035269) (lf 1728691) (lf 131954281152576))) (node (node (lf 918828892453732484) (lf 6863008549520194945170) (lf 14967005335) (lf 3178801)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 15101321375) (lf 3441021)) (node (lf 8264866511433774596240) (lf 11806208975238511067168) (lf 68727060930661) (lf 109962437656616)) (node (lf 1053937981860438178) (lf 981897982156300482) (lf 208915598770268) (lf 131955623329876))) (node (node (lf 663569) (lf 846777897163456660) (lf 122610379350227) (lf 3178821)) (node (lf 50029859676187) (lf 35738221977629) (lf 1013431976714698912) (lf 14630469637)) (node (lf 55528894341157) (lf 14161633475) (lf 1080994218401956012) (lf 123157382692916)) (node (lf 15906218149) (lf 15906611405) (lf 141304224686273) (lf 15704342628)))) (node (node (node (lf 873787397950718084) (lf 62125695688745) (lf 101553310987325458780586000) (lf 3244301)) (node (lf 46732801122323) (lf 31339638497305) (lf 123709890978005) (lf 3318163)) (node (lf 14832345243) (lf 139100905971885) (lf 62129454227529) (lf 16644104312)) (node (lf 1384489) (lf 1630279) (lf 13577312605488242360368) (lf 12483084346))) (node (node (lf 40134926082057) (lf 8855301943827497320592) (lf 14698569875) (lf 3522841)) (node (lf 7822230220957885309060) (lf 136901614280857) (lf 8265136760400524181660) (lf 3375473)) (node (lf 14966579355) (lf 106115691372719) (lf 129207851638955) (lf 116558433779736)) (node (lf 10994520702001000833058) (lf 1044949476249747592) (lf 1040487) (lf 119860189937736))) (node (node (lf 385055) (lf 1387141674337476628) (lf 14094483606) (lf 3473717)) (node (lf 84122774184073) (lf 855787295844221098) (lf 1843297) (lf 3359103)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 68726792429645) (lf 11275108392)) (node (lf 3288703013) (lf 5436448837) (lf 141304224522429) (lf 14630551642))) (node (node (lf 1712273) (lf 105015642841239) (lf 999920078253867210) (lf 3457353)) (node (lf 120407194837147) (lf 68723570810925) (lf 1153045214430625952) (lf 835589)) (node (lf 99517413499043) (lf 46734143692867) (lf 69826572574827) (lf 131953475846196)) (node (lf 4228259887) (lf 14027448523) (lf 141303956119745) (lf 15704342630))))) (node (node (node (node (node (lf 548899) (lf 131957099724906) (lf 548899) (lf 548899)) (lf 11879702695) (lf 14966972619) (lf 3219847)) (node (lf 10134659219) (lf 828762948696850582) (lf 1810525) (lf 3178833)) (node (lf 120409073868947) (lf 139101174472891) (lf 1603340847951945796) (lf 1089662)) (node (lf 810742502202318980) (lf 55530505183301) (lf 69826572574767) (lf 109963377180726))) (node (node (lf 1122437) (lf 62126769446953) (lf 8265082710607389065360) (lf 3211535)) (node (lf 99516071190675) (lf 136901614297269) (lf 139103053766869) (lf 3514795)) (node (lf 14832345237) (lf 1564735) (lf 136905372803241) (lf 12080783412)) (node (lf 97318121824421) (lf 927851487757353094) (lf 141303419314353) (lf 109964048269376))) (node (node (lf 237585) (lf 12148170915) (lf 12544200349672429617172) (lf 3408169)) (node (lf 12282175639) (lf 1531963) (lf 53332690034767) (lf 3252619)) (node (lf 35736342749213) (lf 864796144299327646) (lf 1071985919098699946) (lf 131951596797976)) (node (lf 129204227498147) (lf 12175256455500821782594) (lf 17181909224) (lf 138551887888456))) (node (node (lf 1433759) (lf 103915996995733) (lf 48933972287513) (lf 3350935)) (node (lf 101715631349897) (lf 1548349) (lf 12986944728738600452128) (lf 11274616837)) (node (lf 15235113123) (lf 9445602263833815416992) (lf 132507057873069) (lf 11275321384)) (node (lf 11611234469) (lf 14832738507) (lf 1153060608667254972) (lf 15033204832)))) (node (node (node (node (lf 1597573) (lf 16107159664) (lf 1597573) (lf 1597573)) (lf 12819226795) (lf 16040845519) (lf 3482023)) (node (lf 12013723795) (lf 35737953558581) (lf 68725718605909) (lf 3391829)) (node (lf 981886983818403986) (lf 139100906021037) (lf 1908841) (lf 12080701492)) (node (lf 96218610196643) (lf 117111478853827) (lf 131957436268750) (lf 12214648886))) (node (node (lf 73735) (lf 106114751783081) (lf 14698586323) (lf 3227925)) (node (lf 99516339658901) (lf 101717107875993) (lf 123709890928845) (lf 3457381)) (node (lf 6375596055) (lf 35738356211759) (lf 136355079848104) (lf 1032209)) (node (lf 128105521160357) (lf 99135754527527676485861384) (lf 9445818463007429755056) (lf 12885721152))) (node (node (lf 1417373) (lf 12282388627) (lf 117112082825364) (lf 3162411)) (node (lf 6715326495144419672198) (lf 1414163272302936090) (lf 69825364451359) (lf 3375485)) (node (lf 53330676293661) (lf 11806208975238779568176) (lf 68726792478821) (lf 100066832859176)) (node (lf 129205167055019) (lf 120410416439491) (lf 140754200363192) (lf 14227898452))) (node (node (lf 139273) (lf 846777897163571348) (lf 1558297154291458074) (lf 3473729)) (node (lf 828750302635262088) (lf 68723570860077) (lf 141302345490593) (lf 12885426181)) (node (lf 55528894275619) (lf 15235326147) (lf 139104396091565) (lf 109963242962996)) (node (lf 12685025453) (lf 15906513101) (lf 141304224751841) (lf 138553498501216)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 53331750395977) (lf 3227913)) (node (lf 1220629) (lf 35737953558553) (lf 68725987057741) (lf 3539285)) (node (lf 10805813403) (lf 139101174472885) (lf 62129454243913) (lf 1106020)) (node (lf 783718705347707014) (lf 954873085387358340) (lf 62129856946257) (lf 116560715481146))) (node (node (lf 1368199) (lf 132504104607917) (lf 1728707) (lf 3408153)) (node (lf 6641530511650192507012) (lf 106115288703129) (lf 139103322218653) (lf 3457387)) (node (lf 14966595743) (lf 106115691405495) (lf 130307900334251) (lf 100065759117336)) (node (lf 58827831877675) (lf 128106595131529) (lf 15168323762) (lf 138551351017536))) (node (node (lf 253969) (lf 1482805) (lf 14966907031) (lf 3211569)) (node (lf 84628054252196339615170568) (lf 105015911276699) (lf 14967070927) (lf 3473789)) (node (lf 8265006124671624773776) (lf 11806208974138999439392) (lf 62129722662989) (lf 116559507521576)) (node (lf 3288703019) (lf 1053955576194228418) (lf 208915598770236) (lf 138552693194836))) (node (node (lf 1187977) (lf 1499191) (lf 122610379350219) (lf 3342661)) (node (lf 50031738724379) (lf 68723839311925) (lf 1153045214564941984) (lf 15033475168)) (node (lf 88255274378863047984037892) (lf 15235375299) (lf 1135039063399170220) (lf 12080414772)) (node (lf 15906349229) (lf 7449747535) (lf 141304224555201) (lf 16107044964)))) (node (node (node (lf 73733) (lf 62126769446959) (lf 132505178595529) (lf 3260685)) (node (lf 46731190542357) (lf 35737953443865) (lf 123709890977997) (lf 3408225)) (node (lf 10805813397) (lf 139100905971869) (lf 62129454227497) (lf 1032199)) (node (lf 89464347826477860678582308) (lf 56629748359235) (lf 13577312604388730732592) (lf 128655343566906))) (node (node (lf 79790579942186610048679940) (lf 8855301943827497287824) (lf 1744981) (lf 3162395)) (node (lf 1237015) (lf 136902151184553) (lf 9298167940976811278492) (lf 3408241)) (node (lf 12819095703) (lf 106115691372703) (lf 1071986469458690250) (lf 119856968712216)) (node (lf 10994736874783114616866) (lf 1044949476249731208) (lf 1040439) (lf 123158724870216))) (node (node (lf 9961593105864873607174) (lf 1387139475112755220) (lf 14899789974) (lf 3506485)) (node (lf 101715094462613) (lf 855787295844221082) (lf 53332689952801) (lf 3383707)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 68726792429613) (lf 11275124776)) (node (lf 7315267629) (lf 6241787981) (lf 139104127525053) (lf 14630568026))) (node (node (lf 1204243) (lf 100617327796375) (lf 999920078253867162) (lf 3539273)) (node (lf 102814874558611) (lf 68723570810909) (lf 15772442819) (lf 1089638)) (node (lf 99517413531813) (lf 55530236715075) (lf 69826572574823) (lf 138550545711156)) (node (lf 7449485359) (lf 14027448519) (lf 1157563658807279808) (lf 16107044966))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138554169589866) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 16040714443) (lf 3227907)) (node (lf 10403094675) (lf 855785096552431766) (lf 53332555817045) (lf 3211601)) (node (lf 837756402579759250) (lf 103916399665325) (lf 1603340847951945764) (lf 10201653272)) (node (lf 1368103) (lf 55531042054213) (lf 69826438324327) (lf 119858981978166))) (node (node (lf 1220741) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 3244303)) (node (lf 117108257235091) (lf 106115288719529) (lf 121510733455517) (lf 3375461)) (node (lf 14832607389) (lf 35738356244535) (lf 136904835670185) (lf 15033573472)) (node (lf 128104447402149) (lf 1646665) (lf 132506789224625) (lf 116561118134336))) (node (node (lf 368657) (lf 12148170899) (lf 121510330671253) (lf 3424553)) (node (lf 10671546515) (lf 1414164371881812010) (lf 69825498701915) (lf 3449251)) (node (lf 53328528793625) (lf 864796144299262110) (lf 1941613) (lf 138548666662936)) (node (lf 129205167038635) (lf 12175328513094859710530) (lf 140754200363192) (lf 13422805064))) (node (node (lf 1695903) (lf 103916265447573) (lf 53332287234073) (lf 3375425)) (node (lf 720660063086346376) (lf 35738222026805) (lf 12986944728738332016672) (lf 11275378728)) (node (lf 8338730055520019054755) (lf 5033730115) (lf 139104127639757) (lf 100067638165556)) (node (lf 12684992683) (lf 15906480331) (lf 139104060407996) (lf 15033221216)))) (node (node (node (node (lf 1204359) (lf 16644030584) (lf 1204359) (lf 1204359)) (lf 16040452267) (lf 8781650092566125297862) (lf 3514795)) (node (lf 12013756563) (lf 31339772813353) (lf 53332555767885) (lf 3424597)) (node (lf 1286173) (lf 139100906021021) (lf 62129454243941) (lf 13422878792)) (node (lf 100616656707747) (lf 117111747289283) (lf 131957436268718) (lf 138550679928886))) (node (node (lf 188423) (lf 132503030849705) (lf 14295916739) (lf 3277077)) (node (lf 117108525703317) (lf 136901614297257) (lf 139103322218709) (lf 3506533)) (node (lf 10805829787) (lf 69823216705591) (lf 1925227) (lf 1187966)) (node (lf 101716705222793) (lf 128106595147973) (lf 1859795) (lf 12885737536))) (node (node (lf 1679517) (lf 12550824099) (lf 990909030104334484) (lf 3195179)) (node (lf 1253401) (lf 103916399648939) (lf 15101321435) (lf 3391869)) (node (lf 53330676293657) (lf 11806208975238779568160) (lf 59930565189709) (lf 102265856147496)) (node (lf 129205167022243) (lf 129207314800843) (lf 140754200363192) (lf 14227914836))) (node (node (lf 270353) (lf 828761849185206420) (lf 12765570287955624935450) (lf 3522881)) (node (lf 1269787) (lf 68723570860061) (lf 141302345474209) (lf 13422862408)) (node (lf 55528357437477) (lf 13624729795) (lf 1135039063399416012) (lf 116560312827956)) (node (lf 15906250925) (lf 14832738501) (lf 141304224751809) (lf 15033417824)))) (node (node (node (lf 1597587) (lf 8781505959783715651750) (lf 62128917192781) (lf 3178765)) (node (lf 46730922074131) (lf 35737953542185) (lf 68725987057693) (lf 3359067)) (node (lf 10537361557) (lf 139101174472877) (lf 62129454243881) (lf 835591)) (node (lf 819747502366670982) (lf 954875284410613892) (lf 13577312605488510992464) (lf 123157785346106))) (node (node (lf 1630343) (lf 132504104607913) (lf 1728659) (lf 3424537)) (node (lf 7822122132367603810436) (lf 136902151184565) (lf 139103053717709) (lf 3342701)) (node (lf 10671579287) (lf 106115691405487) (lf 130307900137643) (lf 105563317338136)) (node (lf 58827831894059) (lf 936859236700815496) (lf 1040505) (lf 12885934144))) (node (node (lf 385041) (lf 33538661720085) (lf 14899888326) (lf 3391797)) (node (lf 84628054252200188107210760) (lf 105015911211163) (lf 14967070879) (lf 3506557)) (node (lf 1335331) (lf 141300197744829) (lf 62129722662957) (lf 119858042454056)) (node (lf 3020251173) (lf 5436448843) (lf 208915598639164) (lf 14228111444))) (node (node (lf 1319057) (lf 101717107957911) (lf 122610379350171) (lf 3408201)) (node (lf 50031738707987) (lf 68723839311917) (lf 9445746397716005126304) (lf 819205)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 1957999) (lf 12080431156)) (node (lf 8707709976289488486564) (lf 6375989319) (lf 141303956250849) (lf 16912449636)))) (node (node (node (lf 172037) (lf 35737416605737) (lf 132506252353743) (lf 3293453)) (node (lf 46732801155093) (lf 106115288719541) (lf 139103322218715) (lf 3440993)) (node (lf 12684894365) (lf 7084401006900703232156) (lf 57731139051561) (lf 1106046)) (node (lf 89464347826474012186542088) (lf 13490512067) (lf 141303419347177) (lf 131953878499386))) (node (node (lf 6198790635083801870468) (lf 8855301943827363070096) (lf 1531274456747122756) (lf 3277083)) (node (lf 10256632915856606773254) (lf 136902151184537) (lf 9298154428528259072156) (lf 3441009)) (node (lf 14966579351) (lf 105015911309487) (lf 1071986469458690218) (lf 123155503644696)) (node (lf 102816082665643) (lf 1663051) (lf 843831) (lf 13422592072))) (node (node (lf 1302663) (lf 1387141674136010772) (lf 122059885166742) (lf 3522869)) (node (lf 101715631349911) (lf 855787295844155546) (lf 53332555735073) (lf 3408255)) (node (lf 15235063971) (lf 9445602264933595545760) (lf 110016382146554406048989228) (lf 128654135607336)) (node (lf 4094009381) (lf 7315628109) (lf 140754468831452) (lf 136354072559706))) (node (node (lf 1543675923) (lf 105015642742935) (lf 999920078253801626) (lf 3162443)) (node (lf 120409073885339) (lf 106115557187765) (lf 15772442787) (lf 16107044869)) (node (lf 774711505958748292) (lf 46734412128323) (lf 62129856897103) (lf 12080627764)) (node (lf 4228243499) (lf 14966989007) (lf 3162371) (lf 16643981414))))) (node (node (node (node (node (lf 1204357) (lf 15704506474) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 14966972615) (lf 3416479)) (node (lf 14161191059) (lf 855784546461073558) (lf 68725987057755) (lf 3342673)) (node (lf 981871590655615122) (lf 103916399665309) (lf 1603338648727093284) (lf 11275395112)) (node (lf 56627600613411) (lf 55531042086981) (lf 132507192090831) (lf 123157516910646))) (node (node (lf 1351813) (lf 97318524526761) (lf 8855446076609906966672) (lf 3260687)) (node (lf 117108525670547) (lf 106115288719513) (lf 139103053766861) (lf 3391845)) (node (lf 1302559) (lf 35738356244511) (lf 136355549880520) (lf 835601)) (node (lf 128104447402121) (lf 99135754527527676485877828) (lf 9445818464107210014896) (lf 119859653066816))) (node (node (lf 630801) (lf 12550856883) (lf 120960574963908) (lf 3457321)) (node (lf 12282159251) (lf 1414164371881811994) (lf 53332690034719) (lf 3187075)) (node (lf 35736342732825) (lf 864796144030826654) (lf 62129722712165) (lf 10201579544)) (node (lf 102816082649251) (lf 120410416455883) (lf 17181909176) (lf 119860995244116))) (node (node (lf 1695919) (lf 103915996881045) (lf 52233044189211) (lf 3408193)) (node (lf 828746454143238280) (lf 68723839311931) (lf 12986944727638820388896) (lf 12080021509)) (node (lf 1351717) (lf 13356277955) (lf 139104127639725) (lf 102266661453876)) (node (lf 15906218155) (lf 14027432133) (lf 1720444884026638398) (lf 128657893703776)))) (node (node (node (node (lf 1335431) (lf 16912466044) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 1712209) (lf 3547567)) (node (lf 14161240211) (lf 31339772813337) (lf 68725987057749) (lf 3473749)) (node (lf 6241361947) (lf 106115557138605) (lf 57731273498697) (lf 14228185172)) (node (lf 100617059377319) (lf 117111747322053) (lf 131957436039342) (lf 12214845494))) (node (node (lf 1122439) (lf 132504104607919) (lf 14295916691) (lf 3211543)) (node (lf 117110136316053) (lf 136901614297241) (lf 123709890928797) (lf 3539301)) (node (lf 10805829783) (lf 69823216705583) (lf 1630363545496281162) (lf 92369177608216)) (node (lf 6789194545579406164104) (lf 128106595147913) (lf 1859763) (lf 128655746220096))) (node (node (lf 1679533) (lf 12550824083) (lf 120960574849172) (lf 3309867)) (node (lf 18143619768329) (lf 103916399648923) (lf 15101321423) (lf 3416479)) (node (lf 7084274890716363292816) (lf 11806208975238779502624) (lf 59930565189677) (lf 105564391079976)) (node (lf 837765199746654370) (lf 129207314768067) (lf 2072701) (lf 128657088397396))) (node (node (lf 401425) (lf 846776247694688404) (lf 1558296054712582170) (lf 3547567)) (node (lf 32437673631771) (lf 35738221977645) (lf 1153045214564942032) (lf 14228168788)) (node (lf 55528894308389) (lf 15235342531) (lf 1135039063399415980) (lf 119858847760436)) (node (lf 12684992677) (lf 15906480325) (lf 141304224686305) (lf 835684)))) (node (node (node (lf 1597603) (lf 1450033) (lf 62128917192777) (lf 3195149)) (node (lf 46731190509587) (lf 35737953542169) (lf 68725718556749) (lf 3440987)) (node (lf 12684861595) (lf 139101174472861) (lf 57731273269289) (lf 1106022)) (node (lf 819750800968704134) (lf 954875284611965060) (lf 13577312605488510992432) (lf 12483067962))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 14698569923) (lf 3490073)) (node (lf 7822230220957683957892) (lf 136901614280873) (lf 139103053717661) (lf 3285391)) (node (lf 12819095707) (lf 106115691405471) (lf 131407411962059) (lf 109961363914776)) (node (lf 58827831861283) (lf 1044945627757707400) (lf 991335) (lf 116561655005256))) (node (node (lf 647185) (lf 1387141674337476644) (lf 14899888278) (lf 3424565)) (node (lf 84628054252200188107194376) (lf 102816351084699) (lf 1008928926708908190) (lf 3539325)) (node (lf 2885984291) (lf 106115557171361) (lf 68727060930605) (lf 123156577386536)) (node (lf 7315234859) (lf 5167996997) (lf 141304224653533) (lf 123159932829786))) (node (node (lf 1450129) (lf 105015777091735) (lf 122610245001371) (lf 3424585)) (node (lf 10404368998033204142098) (lf 68723839311901) (lf 1153045214564843680) (lf 1089636)) (node (lf 99517145063587) (lf 1613893) (lf 62129856929895) (lf 128654940913716)) (node (lf 3288719403) (lf 7449862223) (lf 141303956250817) (lf 1032292)))) (node (node (node (lf 303109) (lf 62125695672361) (lf 132506252353741) (lf 3326221)) (node (lf 46732801187861) (lf 101717107974313) (lf 123709890977949) (lf 3473761)) (node (lf 14832378013) (lf 9298023808194401632412) (lf 62129453998121) (lf 10201735192)) (node (lf 89464347826477860678582280) (lf 13893181639) (lf 132507057856721) (lf 138550948364346))) (node (node (lf 7379382255801213173892) (lf 12282405043) (lf 1531274456747122708) (lf 3490077)) (node (lf 100615985504407) (lf 136901614182553) (lf 9298167940976408625308) (lf 3457393)) (node (lf 14966841503) (lf 105015911309471) (lf 1071986469458493610) (lf 10201366552)) (node (lf 129204361732267) (lf 58829979623499) (lf 2039929) (lf 13422608456))) (node (node (lf 1433735) (lf 11363464596172608667668) (lf 53332287332425) (lf 3359035)) (node (lf 101715094462601) (lf 846779546229620890) (lf 12986944728738600517712) (lf 3539327)) (node (lf 11476983971) (lf 9445602264933595480224) (lf 139104396091627) (lf 131952670539816)) (node (lf 7315234853) (lf 14027432139) (lf 140754468831420) (lf 138553095848026))) (node (node (lf 1812111379) (lf 855785096552530086) (lf 990912328639266970) (lf 3195211)) (node (lf 102815008776339) (lf 106115557187757) (lf 128658095751330) (lf 16644087928)) (node (lf 810740302977712260) (lf 55531042021443) (lf 62129856897071) (lf 102266795671606)) (node (lf 4228243495) (lf 16040730831) (lf 3187075) (lf 16912449638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9b2408c0af0895 0x30c22c481382ee 0xdac1b4853a902b 0x182630486d0902f) (w 0x188c02d48198ba2 0x20761c287ba9037 0x154440fc2f30ba5 0x90417e82da9043)) (q (w 0x159c2b280509047 0x17f43638614904b 0x1502413c0050092 0x12414c4fb079e) (w 0x180c30b45fd8bfa 0x188c30bc0490c07 0x20ae0b381648c47 0x150c0f983e500a1))) (q (q (w 0xc34412482d8a7a 0x20c62538050905f 0x11ea419c60b0d55 0x49416d48358206) (w 0x20e60de82dc906f 0x20ee2d882cf08f5 0x11fa41ec3e50bb9 0x84c034483f87ca)) (q (w 0x1ac636d86b09083 0x14c2421c54b0a5d 0x102442048458a8e 0x19f436386709083) (w 0x6e60fb81b8908f 0x20f2424c42908ad 0xc3c028483d87c6 0x21361c285069097)))) (q (q (q (w 0x170a427c2e904ad 0xa8c14148518bea 0x10a422c4853847e 0x215e15485c690ab) (w 0x1712308c6110cbd 0x21662f6865f8552 0x1b6242dc4870ba9 0x20cc32c46d98db6)) (q (w 0x172242fc50710bb 0x1b3c3454861856e 0x196a432c67510c7 0x21a634888678d46) (w 0x1b04347486b84b6 0x21b622086ab8d56 0x1a42437c5ed0b8d 0xa7c141460d8c1a))) (q (q (w 0xc540284871847e 0x1976307865c90e7 0x1b3243ac5f90b85 0xa9414248778d9e) (w 0x134c1e6848090f3 0x182e305864690f7 0xa02323c2e70ba9 0xa0243ec23f0546)) (q (w 0xc2416d487f848e 0xc4c14e835c9103 0x154428685049107 0x221e12082da910b) (w 0x18ea444c52510c1 0x14842e1463b8d8e 0x18de35186369117 0x1a9a446c56b00a1))))) (q (q (q (q (w 0x133422b46a78d9e 0x22463678654911f 0x199a449c2b50b8d 0xa8c2e348959122) (w 0x22661078068912f 0x141c44dc6a70c85 0x1bf437a82230342 0x142c29086e30dd6)) (q (w 0x171c2e182ad0552 0x1b8e010801f0036 0x1a32375c33310fd 0x182432b46fd8c12) (w 0x22362b4888c90ff 0xd1244ec86d1099 0x191244fc13f041e 0x183c32446458d8a))) (q (q (w 0x22861b383a28c93 0x1a6a451c2a30b91 0x223a452c68b0d9e 0x105c272488f8862) (w 0x22a617482c6914f 0x22ae12082fd04d1 0x682115c22b06b1 0xae42e348ad8446)) (q (w 0x22c63678642915f 0x116a275c4eb01d1 0x1b0433c48b3873e 0x22d60c682828cf3) (w 0x20c232ac8b10ca9 0x14443a848318952 0x14743ad48b18a1e 0x1d7a458c8b10f7e)))) (q (q (q (w 0x35a3afc7c10a3a 0x20c245bc2990072 0x22e62ee85df062a 0x14445dc3170bc1) (w 0x22e42b585691062 0x1d7e3af87f2917b 0x22fe3e2851d0fed 0x230628f85190eb1)) (q (w 0x23043a8851b0f79 0xfb41ca47518ebe 0x21ce18b88728ebf 0x2232460c08b0195) (w 0x230e2f085df096e 0xe52462c42b08f5 0x19f2463c36907c2 0xa6412d467d8d8e))) (q (q (w 0x179a464c09d02de 0x217428248cb8652 0x209a466c16f1192 0x3cc07a83c1077e) (w 0x6cc0db846b08d2 0x6de218887a8367 0xe1428186ab0879 0x140c40c86a890f7)) (q (w 0x233e04e82589033 0x1742468c2f30ba9 0x17fc2fe48d38a96 0x17fe43685028bfb) (w 0x10fa46ac3850a05 0x185402448d7813a 0x2366242843c8c2b 0x7760ee81d906a5)))))) (q (q (q (q (q (w 0x1802311c62300b5 0x152c2e946018d92 0x23761c2844091b7 0x15362a683870a05) (w 0x166a46fc48f0ba1 0x105c2ca48e1882e 0xa8c11f826891c7 0x182630486a891cb)) (q (w 0x16ca307c60f0cd9 0x12742f0466d89fe 0x23a6156828291cf 0x165a475c3850879) (w 0x23c08348ed8446 0x23c615c80ea91df 0x67a479c14d09c1 0x5427f419f8446))) (q (q (w 0x217442648f58026 0x1ca247bc16f04ae 0x105c26f47298b72 0x151428148f988be) (w 0x23f60b7850491f7 0x112a47fc8f50b65 0x30c42a490186ee 0x2416054826e9207)) (q (w 0x11aa480c0931201 0xabc07440ed81da 0x21dc34d49078186 0x242e27085d51213) (w 0x3aa486c14d05e6 0x163c29d490f815e 0x181c36685d09223 0x1b3617485d48c0f)))) (q (q (q (w 0x140a489c1670a09 0xb5c24049158aa2 0xb5e2d883cf1052 0x962414c5470a09) (w 0x15242e849178cae 0x1a8635186a09233 0x962312c62500b5 0x1152348c69110ce)) (q (w 0x105c1d348678852 0x1afe36086be874f 0x19aa0d9c1b30a61 0x154446a45318d7e) (w 0x246e04681048cd7 0x19da48ec53905c1 0x1b1448b46778d8a 0x14e424049178da2))) (q (q (w 0x24862fb8892923f 0x1aa231ac6c50c69 0x182428246a98d8a 0x16ca491c5190ba2) (w 0x181c35d4925848e 0x1b1434646078b2a 0x174437e843c8d1b 0x140a493c551070a)) (q (w 0x88c2cd49298a1a 0x10f435585069257 0x94014844c8d57 0x24be1b483d2925b) (w 0x1882498c85d04ad 0x226c0ce46218d8e 0x11f41b883d2833b 0x10a4224437188f6))))) (q (q (q (q (w 0x5bc49888fc9137 0x5bc1c286aa9267 0x24de22f88ea926b 0x230c01280290895) (w 0x16f43c148c38852 0xcc44c49398f7e 0x1b3c345843c9133 0x9a409080b48d17)) (q (w 0x15242ca493b84da 0x24f620b85770a26 0xc7249fc13f0689 0xeea4a0c04d009e) (w 0x1420d4c1ab0352 0x1420d5c4b10966 0x23ba4a1c4b7096a 0x16cc16c82df067e))) (q (q (w 0x18c1a048ef848e 0x4fc42443418686 0x20f402843438276 0x251623c81f3022e) (w 0x10ac25185e1118a 0x1340258570928f 0x252e28d88ec9293 0x15ba047c08f11fd)) (q (w 0x20b22b6c56d009e 0x15be17082d9022e 0x174c47fc8770d75 0x16e43ea494d8b2e) (w 0x254629285ca929f 0x1f324a9c5511299 0x44c0a849558b72 0x10c42d94957825a)))) (q (q (q (w 0x256e1ce845492b3 0xb624aec1cd05b1 0x121c2e8495f83c6 0x258e0ad818092c3) (w 0x9624b2c3030bbd 0x180c32949678126 0x12301c2250092 0x148c2e246018c02)) (q (w 0x25a624387c68ca7 0x18724b5c5490ba5 0x175230ec0490d32 0x74217dc49505f6) (w 0x188402d469983ce 0x25b60e282d88c43 0x158e2b0856300a1 0xd724b7c13905b5))) (q (q (w 0x1b1432b49718226 0x14d629a847e8caf 0x16aa359c6c10d65 0xc821ffc5a707fe) (w 0x49425f85a7809e 0x53414b834c8d83 0x7860f082388d8b 0x24ba463c029118d)) (q (w 0x1d44ab492f87c2 0x5fe013817e92af 0x6020bec02702f9 0xa41cb4181804e) (w 0xe460148390872f 0x64a1cac0290729 0xcc0ca41938066 0x54e03a8152832b))))))) (q (q (q (q (q (q (w 0x8e20c1c0270305 0x9405c423980ee 0x65e01981968173 0x2102065c0310195) (w 0x1d40a84841806a 0x6e60e981b882a3 0xf201fc02f007d 0x1d40a7403d805e)) (q (w 0x53e03b823c80eb 0x8da0e9c0770475 0x9405b423780ee 0x2d601280b4816f) (w 0x1092012c0250165 0x1e421340b380f2 0x1e603c84228477 0xe4a017c02f0081))) (q (q (w 0xd41d140418052 0xe4e01888c0847b 0x2282014c0290ebd 0x1dc0f043a3806a) (w 0x78615a88aa80ef 0x258a211c5ed12c9 0x6c01d442583c6 0x106603884188077)) (q (w 0x2f2010c0210711 0x7c0b9402d805a 0x5ce0378224817b 0x23f2050c01d0141) (w 0x90444042258a22 0x109e2f888bc8713 0x23a2f8c5130cd5 0x143c43d408d811a)))) (q (q (q (w 0x19ae2a88922811f 0x123afc51d11ed 0x186c02440058c0a 0x186630c80488c0b) (w 0x16a024c61f0091 0x18a4040405b8c4e 0x1a8c31f81108103 0x186e33786388223)) (q (w 0x1a52040c66f0101 0x1b3c330461f8db6 0x18a6363864a8c4f 0x19fa31cc6c90c99) (w 0x1b0c309463f8d92 0x18ae361862a8c27 0x1812002c6c30009 0x1adc02d46058d6e))) (q (q (w 0x126331804880b7 0x62018c0310031 0xcc00c406180c2 0xd601a80188067) (w 0x6202ec05d0031 0x1c1c00c405f80be 0x193638980188c97 0x62330c7170031)) (q (w 0x1c2c00c46638e0a 0x19fe38680188cdf 0x6234ac71d0031 0x1c4400c46a38e32) (w 0x6638780188d6f 0x1a2006c00d00d1 0x44034400f801e 0x1ac015803a8023))))) (q (q (q (q (w 0xee011803e8057 0xba01ec0230079 0x80403b40238046 0x9e0138424805f) (w 0x193201fc6e50c95 0x1bec33040698dee 0x1de370866280d7 0x19fa212c6e90cdd)) (q (w 0x1c0c34a464b8dda 0x198637f86a28c9b 0x62331c6f30d6d 0x144449940198dde) (w 0x19fe0b685048cdf 0x1a560a6829b06a5 0x1a8e29d81e70a85 0x95a35bc3cf06e9))) (q (q (w 0x111a361c29502de 0xf3c1e484730722 0x7bc0be46c78856 0x2a4364c26d04d6) (w 0x1b6e0b7884e8d9f 0x1b8639882af0ec9 0x1b9629d86a30ae5 0x174a374c04d0209)) (q (w 0x154436d86ed90fe 0x91436746ef85d2 0xe3437246cf8026 0x31c14046f386d2) (w 0x112c09184468def 0x1bfe082847e8df7 0x1c162a485510fe1 0x5f2011c0730045)))) (q (q (q (w 0x1ce13582710486 0x1c1e21684fb0b65 0x1c2e27e82430b65 0x135c386c0630b1d) (w 0x16f43c7470f8816 0x1fca389c8010e23 0x1c1638288030a96 0x1fda38bc54b0a05)) (q (w 0x4e408247198a06 0x21ee2bb852e8e3b 0x2206403854b0fed 0x16e43c547198e32) (w 0x1162455c5bb1143 0x73a45ec0350062 0x19c20185430d46 0x83410881648d47))) (q (q (w 0x23de09981509183 0x248e3f684870fc1 0x24ce058831104d5 0x258e20a84110c45) (w 0x11622b7c1cd0add 0x11624b2c8bd06de 0x14fa4b9c44b06ce 0xb9436141bf837e)) (q (w 0x178418b882492eb 0x1ac40d943178bba 0xaf42e341b38c3e 0x209443985de92ef) (w 0x25e618b84b7096a 0x171a4bdc0f5104d 0xcbc311497d855e 0x88c470432f8662)))))) (q (q (q (q (q (w 0x173615e85cc92ff 0x260611182950695 0x10f236fc60f0dbd 0x88c34a4983914a) (w 0x261e0618280930b 0x115a4c4c2e504b1 0x2636214898b8186 0x2244283890104b5)) (q (w 0x188a480c16f0d4e 0x235a311c7270e2a 0x119426f498f88c2 0x14744264991882e) (w 0x274435898e9327 0x1244246861690d7 0x10ac2518448891b 0x11fc042871c8923))) (q (q (w 0x12440908051107a 0x7cc215892d128e 0x20f625185e10bba 0x177a496c403125d) (w 0x251423d4947904a 0x14224a2c5e10bba 0x10542ca499582de 0xe41d549978aa6)) (q (w 0x4400680329333 0x27e04f82589337 0x267627e81c30a79 0x274362889504b1) (w 0x165410c8962933f 0x12a445d42198b2e 0x14261c285089177 0x19321bec37d0879)))) (q (q (q (w 0x10fa4d0c2490496 0xb944cf46918d22 0x22ec41288b8933f 0x268e3af87f69177) (w 0xdf24d2c6430335 0x18940028615091a 0xeaa002c6211036 0xe1447588b709ba)) (q (w 0x19e404e84610072 0x196c31b860d0cb2 0x123604d80d686fb 0x198226ec4311315) (w 0x3c01f4625801e 0x18de2888506807f 0x109245bc48f12d1 0x1c8c0068011001e))) (q (q (w 0xb9c0a6834c884b 0x19fa391c329069b 0x75c162467f8ab6 0x920ebc2eb0ba6) (w 0x9fa475c115010a 0x4e423f49698322 0x26a6475847e934f 0x16ca4d5c0f308d5)) (q (w 0x26be12489ad89fa 0xca4362c2e50d89 0x122624489aa9363 0xe424d3c9a708f1) (w 0x11fa4d5c367075a 0xb944c049b38e3a 0x267e14b899e9303 0x137a4b1c07112c5))))) (q (q (q (q (w 0x1722484c6cd1212 0x155c2cb49b58a16 0xa64467421f843e 0x26e643f86cc936f) (w 0x139a4ddc429088d 0x18624dec4df0252 0xf841c846138c26 0xd424e0c369137f)) (q (w 0x174a4e1c29b029a 0x25a22abc2eb0aae 0xbb42ea49698492 0xa6c39149c5892a) (w 0x27262a285e4938f 0x140a4e5c9750fb1 0x12434349cd8a8e 0xc540d546878832))) (q (q (w 0x165218ac317128e 0x12b444d49cf8d76 0x274e354850493a3 0x1be038806f0b31) (w 0x275626884cf1335 0xc5618b84b30629 0x20a628d816f1051 0x275e21584990891)) (q (w 0x26aa4ecc3670721 0x276e44d844b0956 0xf9c2e183b10165 0x113c27c84f307fa) (w 0x233a1fec5eb095a 0x187c23448cf852e 0x17e442b49dd8d96 0x27862fc897693bf)))) (q (q (q (w 0x278e0ab81d50375 0x92119c2330b51 0x167c27c49e58106 0x27a61c287f493cf) (w 0x27ae22c84070745 0x27b600780110061 0x32a425c9331095 0x21a421f49ef826a)) (q (w 0x27c6151827e90d3 0xbe617c855b0ba5 0x1c94007800d0cc5 0x861eb80208cc7) (w 0xff608e812107f9 0xd5c392c13300e9 0x1441f584ef09f2 0x17742f081f307fa))) (q (q (w 0x1b1c23f4357895a 0x275c24c88eb08f6 0xf6c34343fd8856 0x174c2e882f705ea) (w 0x1a1e35386ba87b7 0x15e428186c79296 0x5bc4e949f38a36 0xb7c105869893eb)) (q (w 0x7941704699910e 0x3f423f49f785b6 0x27ee242898e93f3 0xc2c18683ef00a1) (w 0x20f425185e10bba 0x1441f785dc907b 0x27f6185830d1286 0x27fe18c831b00a1)))))))) (q (q (q (q (q (q (q (w 0x9aa500c5210775 0x281615c8a03815e 0x54a503c1710a09 0x8f422e4a098266) (w 0x2836201847e9417 0x1382507c5250b91 0x53446b8a11914a 0x39c097815291af)) (q (w 0xe142ff4a1381d6 0x28562dc806a8bff 0x1b442e947038e06 0x1bb63768258942f) (w 0x2c00480070e05 0x2615f85c6800f 0x2e0b7837d04b5 0x224a1bec0c102a5))) (q (q (w 0x4e416e47038bf2 0x16dc0354a19827e 0xce414246618cc2 0xd941e14a1b831e) (w 0x1136215844c943b 0x264a50fc5791089 0x14842e5499382de 0x2740054a218bee)) (q (w 0x237623188dc8017 0x1a42511c5230581 0xbcc04e848f08c2 0x27e178809e8d23) (w 0xaa512c213068d 0x72c170402b8c26 0x289e24786cc8c27 0x1662040c0990101)))) (q (q (q (w 0x10fa514c223082e 0x122c2ea4a2b8916 0xde61bc8826945b 0x174c413c8770ccd) (w 0xbcc4a64a2f8696 0x83c0c94a318446 0xa9c06186ea841f 0x11e4205853a854f)) (q (w 0x28d6172866e9467 0x28de10e816d0335 0x5c6177817104bd 0xbbe1c2886d1325) (w 0x21424c9c9b9109d 0xab432949b98a46 0xbbe04e82ee9473 0xc5251dc16b04b5))) (q (q (w 0x5f218ac0070be6 0x17ce135826f056e 0x41251ec119020d 0xfbc1c84a3f822e) (w 0x290e2dc864c9483 0x2916092811905b9 0x2092417c007105d 0x1c4164825800e)) (q (w 0x1460038050905b 0x109a418c0071061 0x1c4394427800e 0x2236003888c90e7) (w 0x158a49dc0071275 0x1c0d54563800e 0x250e00389428357 0xd24b2c00712c9))))) (q (q (q (q (w 0x1c45e4035800e 0xce0038032917b 0xc2030c00700c1 0x1c02e4031800e) (w 0x17e003805e80bb 0xc5a2b7c0070add 0x1c4cd4317800e 0x22e600388b89337)) (q (w 0x251245dc0071175 0x1c1ab4945800e 0x25e6003897886af 0x27b24a3c007128d) (w 0x1c4ea49ed800e 0x27fe00389fe93ab 0x27f2425c0071095 0x1c41e49fd800e))) (q (q (w 0x20f60908024800f 0x3c008800d00ed 0x283446240778e3e 0x1ad42ae471f8856) (w 0x1aa4283455d8092 0x209418d85e08d6b 0x1774186888c941b 0xc2c2ef4a478bc2)) (q (w 0x291c25981ab111a 0x292e1208a029493 0x29361f8812500a1 0xf2527c54711a9) (w 0x142528c2b70572 0x9a4529c305060e 0x7342a04a558482 0xa0c107828094af)))) (q (q (q (w 0x29662dc87a0841f 0x14ba4dfc817137d 0x90416c452f8a8e 0xab42e24a5b8612) (w 0x5f40d1835894bb 0xb6416d815f0226 0xccc14e827104fe 0x45441141a38096)) (q (w 0x11220d1c3330346 0xbcc3764a5f815e 0x298e1b58a4094c3 0x23a532c36b0721) (w 0x140a533c48f08be 0x105c1c285950d0e 0x1aec43b89188d0f 0x11fa49ec93d091e))) (q (q (w 0x14645274a698206 0x29ae1b58394949f 0x115a536c48f1231 0x154440c4a6f89ae) (w 0x29c617982589033 0x1412539c5590ba1 0x40c16f4a758a96 0x29e61b7823c94ef)) (q (w 0x29ee13680831275 0x11e253ec22306a5 0xbd41a54a7f879e 0x2a0e17385d29503) (w 0x22b601c829b1159 0x10e441a4a858a3e 0x2a1e21b85b2906b 0x1722544c853068d)))))) (q (q (q (q (q (w 0xe0421e4a8b855e 0x163c29e4381892e 0x2a362af85dc892f 0x1852547c36d0479) (w 0x5640be4a918aaa 0xb8c0b382689527 0x2a562a588db0a0a 0x27c254bc4311249)) (q (w 0xa5c3484a99847e 0x266428088e08d23 0x191433b86bf0342 0x105c272869d0d3e) (w 0xe414d814d0446 0x5401245018a3a 0x112421683908d3f 0x123c40c4a9b889e))) (q (q (w 0x24ea54fc385153b 0x9fa0acc01302b2 0x27d450b4aa1831a 0x73429e4a1785e6) (w 0x2a9618485e49547 0x1cb2553c15b02f9 0x17dc2e647298e52 0x1cb617485d28b9b)) (q (w 0x2aa604e828f04b1 0x83a376c2e90dd9 0x8fc49d8a7b0026 0x2aae009802494f7) (w 0x8fc06182a10505 0x2abe21485b2955b 0x1782558c28b04ad 0x199c34a4ab38606)))) (q (q (q (w 0x2ad611186959122 0x22624cdc00f1335 0x19544ba48998e52 0x1d7e14a875e8cab) (w 0x3c006801100d5 0x2244f74ab78e52 0x2a3e2008a8e93df 0x286a010c3650041)) (q (w 0x13f452b4365854a 0x19fe288867e9437 0x1a8a4b2c5ad12c9 0xa5451a46a38816) (w 0x188e37c8622946b 0x1bca4b9c42d12e5 0x147400546f386d6 0x147628c8a9e8017))) (q (q (w 0x1632343c5190d0d 0x1422c5c58b00ce 0x1bda2c6c729022a 0x153c50346f78496) (w 0x27ce2a389f28a9f 0x1eb2005c2990015 0x1742503c7410d22 0x1ca44cd4a57916e)) (q (w 0x2a7e06484569337 0x21aa55cc2111335 0x14ec3824abb82de 0x24f43f84abd8a8a) (w 0xee41f38394957f 0x57c0c94ac1876e 0xc820afc2ad05c2 0x63c13f4ac38242))))) (q (q (q (q (w 0x235e23088d6958b 0x11e408c83ed097d 0x8ea563c8c70902 0x1f5a1fcc3f907be) (w 0x2b2645b87c90916 0x281e3ba8a070fc9 0x5bc5584acb8f9a 0x1ca400689ec959b)) (q (w 0x143c28687c093db 0xe1422f83a68f83 0x22408243a78a32 0x1e742a88796959f) (w 0x2b4e02584be95a3 0xa256ac3e307a5 0xf450083b906ce 0x288427782bd0576))) (q (q (w 0x2b5e39485210842 0x122417684db0221 0x6e41e180f5012e 0x206c31c863f0c02) (w 0x75420881f712c6 0x16542cb837f02ae 0x152c40c854d0a0a 0x1afc36886a90daa)) (q (w 0x211442186cb0c3e 0x123c46986d30d66 0x3d62dc8774812f 0x260c47c41118efa) (w 0x1df20eac38508be 0x2cc27741f78b72 0x1ca40d6803c85db 0x136e09d8090835b)))) (q (q (q (w 0xb7a2a6c39f08a9 0x46c03a460181fa 0x18fe09a8ace8c73 0x194e15d85f70ca5) (w 0x260e3948a0d0bb9 0x129c25489ff128d 0x82c0e74a0d8e52 0x2b3e29d853f09fa)) (q (w 0x150429d820d039d 0x2b66250847e839f 0x1ca425584af00a1 0x6760ce863695b7) (w 0x32a4b7c13f12dd 0x10d405a4add8106 0x2b7e56e84570852 0xfa570c1190c7d))) (q (q (w 0x234a01fc7290022 0x209c5414ae3891e 0x7c41384ae58e46 0x49418f427183e6) (w 0x1ca45294ae783de 0x2ba62fa888a94a7 0x13cc27b83e90165 0x1ca400886248167)) (q (w 0x2bae0f8826e8c4b 0x2bb639489ff0bbe 0x47c50185b10891 0x112a577c0af023a) (w 0x12840284af18852 0x2002579c729094a 0x4dc51e4af58b7a 0x20ba51ec2df05b2))))))) (q (q (q (q (q (q (w 0x1ca4412482f8e52 0x20b6394882c904b 0x2102028c72900a1 0x1ca401d48418e52) (w 0xf6394803c8077 0x109a418c7291061 0x1ca443944278e52 0x2236394888c90e7)) (q (w 0x158a461c7291185 0x1ca40d545638e52 0x250e39489428357 0x32008c7290021) (w 0x1ca4007400d8e52 0x15be394856e801f 0x22e218bc729062d 0x1ca445d48b98e52))) (q (q (w 0x251639489449177 0x25e21abc72906ad 0x1ca44a349798e52 0x275639489d4928f) (w 0x212a4ffc72913fd 0x1ca44fe484b8e52 0x1e394800693fb 0x291a18ac7290629)) (q (w 0x1ca45244a478e52 0x29563948a549493 0x2932528c72914a1 0x70416c47298e52) (w 0x14409b830b149b 0xccc13f4af7820e 0x17be2f78a4895f3 0x2926186830b00a1)))) (q (q (q (w 0xbfe18082ff00a1 0xc0616f8137020d 0x3a279c5a109e5 0x15a44ff41c98392) (w 0x9a22b4c5e10bba 0x88c4e145a182ee 0x25e62f689789387 0x1c9627c872509dd)) (q (w 0x149457dc2ad0b91 0x25b6185896c95fb 0x2bfe15782ad0079 0x95a580c5f71115) (w 0x1aa581c34b112a 0x142035c4370872 0x11ec23c80fd0792 0x4841f78050960b))) (q (q (w 0x142583c89b1376 0x7d2188c311061e 0x7422cec5a30b3a 0x80412682370abe) (w 0x14408c8a4505b6 0x41a2afc3f103da 0x255c096824f093a 0x1440f382dd05b2)) (q (w 0xd7c1ad811f057a 0x157e1f885ed0abe 0x168e2db85b51001 0x8da2dac48b0c8d) (w 0x21dc4b0423783d2 0x2d4025817c8b6f 0x2b1249dc93b1613 0x226a585c23f053e))))) (q (q (q (q (w 0x23fc2cb4b0d8906 0x2536111894c91ff 0xa0a587c3cf039d 0x8fc14e833913da) (w 0x1172588c33b1132 0x1232589c0c7086a 0x84c0074147828e 0x1412246c40b027e)) (q (w 0x193258ac5470d8e 0x84c58bc00d0022 0x233258cc13f0816 0xccc16d4b1b8a8e) (w 0x2c662468b18963b 0xa124d1c9a30fa9 0x152453040bf817e 0x2c7e24288d694c3))) (q (q (w 0xa12590c4e9088d 0x1bec0124b23831e 0x1b0c3f74b258896 0x2ca64198506964f) (w 0x2c9a595c4290a99 0xbcc46886d10cae 0x2cb6124805c964f 0x2cbe41485470d8d)) (q (w 0x2bc2079c0f312f5 0x534015497b815e 0x285c3b2402b8296 0x2cce21084f69663) (w 0x11fa59ac3ed0621 0x2cde215871f125e 0x15ae18c856b0bbd 0x35258bc00f162d)))) (q (q (q (w 0x5160a284e10256 0x1f6a53fc43714fd 0x226a59cc7ff0916 0x4d41704b3b894a) (w 0x294c3004b3d8276 0x1e9424787a88c03 0x11e259fc81f0ba2 0x123c3f14b418862)) (q (w 0x2d1626984789687 0x1fea5a3c8c70862 0x16e43ff4b498b72 0x9342d94b4b901e) (w 0x65e0cb8164969b 0x2d3e3ff85bd0f19 0x20322d0c2b70b41 0x16e43fe4b518b46))) (q (q (w 0x5c2a683908ffb 0x2d1c2158479078e 0xace1598a02878f 0x1d721e3c4d3078d) (w 0x141c38b877702de 0x2d1e2dc87ee8a9b 0x11525a1cb430f95 0xa741344b53875a)) (q (w 0x10c422a4b558622 0x1fa44cf874296af 0x2d663ce87b10ef2 0x1eb43ba86c50e81) (w 0x2da5adc7e50f32 0x2de07380e90236 0x1e643d689810ee9 0x4540824b5d8eb6)))))) (q (q (q (q (q (w 0x2c40bc805096bf 0x11f25b0c24916aa 0x20325b1c13f026e 0x1c4a3fec5a30ffa) (w 0xb9c4a94b659156 0x1ed440582230aee 0x1fdc40087a1100e 0x11fa5b3c763101e)) (q (w 0x4c0828b698862 0xe544638b63009a 0x82c29e4b6b802e 0x27cc3d64b6d8426) (w 0x1d6c4f9c7fb0ff2 0x20225b7cb470b72 0x2d925b8c8050a8e 0x2dd60078b73867a))) (q (q (w 0xf1c4638b41027e 0x71c0b24b4196d6 0x2cdc5af844896d7 0x18c5a0842b0026) (w 0x2ddc27e8b6c96ef 0x1c145b887f496ef 0x2de619c8b6496e3 0x17ec2e34b7b96ce)) (q (w 0x23125bec33904ee 0x3a5bfc13f026e 0xf1c5a08b7f16ee 0xa34179866e96ef) (w 0x1d8c40087b51102 0x2e063fb877d0f1e 0xf1c5a08b7f16e9 0xd9c02043c796ee)))) (q (q (q (w 0x13c18f4b41875a 0x54374431f809a 0x203a5bac041072e 0x299c3f64b778e32) (w 0x1f1440788011102 0x1d02533c7f70faa 0x1efc3ba87e50016 0x16e43e6875b0fde)) (q (w 0x2e163048a829707 0x174a5c3cb7d08b1 0x273440447058e0a 0x17a4e6c7f5100a) (w 0x1ff25c4c4370872 0x2e2e0318b750a42 0x1ff42668b870681 0x231c5c484791682))) (q (q (w 0x2d7e0428b5e970f 0x11fc5c58b79170d 0x2de646383c71712 0x18c0468a3f0bc9) (w 0xf1c5c4847f16f2 0x14743f6408d918e 0x1f543e2880f1016 0x1ba41ca451d8fee)) (q (w 0x182374c011001a 0x2da25bcc4370872 0x2de45a24b69918e 0x231c5b18b690dd2) (w 0x2dcc046c3c7011a 0x18962d18624968b 0x10dc326ca150c99 0x231c41a8479142b))))) (q (q (q (q (w 0x10e4521806a96d3 0x42035c4ff124a 0x2d8c0358a4389a6 0xf1c5b28b69118e) (w 0x1122035cb45011a 0x2cdc09b8b5f0856 0xf9c03c408d80d6 0xab42e343b18762)) (q (w 0xe8401a4b458a52 0x115c43389ed018e 0x4400688bc96d3 0x17dc42b4b8789a6) (w 0x2e2e2158b869713 0x9b25c6c42b08f1 0xda40304b8f847e 0xdac45e4b91925e))) (q (q (w 0x16ca5c9c42b0b66 0xb4c5c94b958856 0x2341e38b370206 0x16e43d6406b80d6) (w 0x201c2a4880a811b 0x2e4e31f847c85a7 0x1cb25cbca590f31 0x1e84407877d05a6)) (q (w 0x200449e87ec85a7 0x203c3ea87c51016 0x25ac3e8493d900e 0x2e662ea848f0f9e) (w 0x8fc14e884b04d1 0x241612289049097 0x2e6e44d808308b1 0x100c534c43914d1)))) (q (q (q (w 0x2e4423c4b9d801a 0x6fc5674b91906a 0x13c0e74b9f8426 0x4423f83950b5a) (w 0x2b3a374c8c70dd2 0x1a8c2058a6b009e 0x2e7c3748b7908f2 0x2e6a351c8c716c6)) (q (w 0x205c4df805f075a 0x1a8c2158213173e 0x1122374c3c700d6 0x26fe215847b16be) (w 0x1ac3518b7f1715 0x2dfc4df86e9078e 0x1a8e1e3806b0d46 0x4dc02e843908f5))) (q (q (w 0x2de62188b868dd3 0x11f42d682d50a81 0x205c02f4b8b88f2 0xb5423f4ba18426) (w 0xb5629d853f0b5a 0x18431285210b1d 0xb5420580110082 0x2d8c5348b8b1742)) (q (w 0x1a8c03583c7118e 0xc401a845a8c4b 0x2e2e53f883516c7 0x2e86351806b078e) (w 0x2ada5d1cb730d45 0x102c58c8ab78b72 0xb565bf89c105aa 0xb541c58b9d1179))))))))) (q (q (q (q (q (q (q (q (w 0x2e8c215806b078e 0x18945bf86a31742 0xb56529826e80d7 0x41608c81370209) (w 0x1a9c43b85d11399 0xa421b8454878f 0x1a8e03586259682 0xce43ad89f30fdd)) (q (w 0x14945bd8b650b72 0x290c28587fd0a42 0xa41bb86a3027e 0x1a8e03583ed072e) (w 0xd044e6c5ed12ed 0x11642d982790726 0x27ce2f688568727 0x120409f83930ff9))) (q (q (w 0x5421b81050d46 0x231c5a0802914d6 0x12021c9c06b07da 0x2dc41e34105820a) (w 0x9241258060878f 0xe441d68b568d47 0x412521c06b07da 0x1ac521801506d2)) (q (w 0x14a2521c3930856 0x17dc1194b19856e 0x2e5413c83408467 0x2bcc290823314ca) (w 0x27b410984990762 0xe4c21587fd08b2 0x4fc03583ed1356 0x2d92119ca4309a6)))) (q (q (q (w 0x11644f6823316fa 0x10ac1f689ab09a6 0x1ac1c984a30932 0x8ce3fe8a43027e) (w 0x1ac1f689ab16ad 0x27b442a839484f3 0x11cc2698b9f0022 0xfb44d58279027e)) (q (w 0x1eaa119c23300d6 0x1da213cc7970c8e 0x2e3a1c9c2e905ce 0x59402f43b18542) (w 0x290e11f8b5490ab 0x9ba5a0c29f171d 0x1dda5aac123024a 0x1f5248cc7791232))) (q (q (w 0x91445e4b7b92aa 0x127c0284b7d8486 0x1ed446b874696ff 0x2e563f687d50efa) (w 0x1d8c3be89b70e8d 0x541e78104936f 0x102c2c74105886e 0x28c2205c4730a76)) (q (w 0x90416a4a318aee 0x134c0078b8685ab 0x5fa5c3c33f16ae 0x134c4f64b9d849a) (w 0x2e860e28540973f 0x2e8e105820503e9 0x2e725d2c5210721 0xcf45c34b9d8482))))) (q (q (q (q (w 0x21ec3f74b8796ca 0x1acc28187f10fe6 0x21ee36886d30d52 0x26ac1ca842b170d) (w 0x1ae03583ed0466 0x10ac4338b9f08b1 0x2ade55b8b16970f 0x2d9258bc33f067a)) (q (w 0x2e7e1b58437124a 0x200a035c23300d6 0x1fe2119c7fb0b0a 0x8ce119857b0af2) (w 0x11e44df8065125d 0x200e24c80288b0b 0x1eca5d3c4a30051 0x11e25d4c79f0652))) (q (q (w 0x2eae4e0839107da 0x234a5d6c5bb0f19 0x201c4078b770c12 0x25a445e4b778fee) (w 0x135422c86f713da 0x4e45af4baf89a6 0xc40c889ec9763 0x1725d9c28104fe)) (q (w 0x26fc2c68085133a 0x2ec423f499d88f6 0x13f40184bb588f2 0x2ede22c85b3018e) (w 0x2ee622c80831179 0x161459b8bb10891 0x2ec626688668b0b 0x1cb25ddc17b04d1)))) (q (q (q (w 0x92c5964bbd8aa2 0x26fc386899c965b 0x1c3623c83cd0892 0x267629d820d0a81) (w 0xc24dfc48f0fc9 0x6441434bbf8106 0x45c4b84bc18b62 0xb1c0fe81ba92e3)) (q (w 0x29f43ad41fd8596 0x26143d242c78f5a 0x1652165c7390ea6 0xca0edc59903b6) (w 0x16c4143899b1782 0x2ae442a858e8b33 0xa7c13448558a7a 0xcc43c429f847e))) (q (q (w 0x72442a48798062 0x8a611481f490ab 0x11f2519c3cd1465 0x1eb223ec13d026a) (w 0xc253ec7990652 0x18fc23d4ab98112 0x10c42668b529783 0x2f162a485969787)) (q (w 0x115c5e3c4070479 0x9fc06d82869793 0x8fc4c38a7a9797 0x10c42668478979b) (w 0x1d9c4688790979f 0x246a5e8c5d50726 0x246e2d8847f134e 0x9bc13482b90169)))))) (q (q (q (q (q (w 0x26fe4df87fe97a7 0x1aec2cb4bd58f9a 0x217e42f897497af 0x1e2a5ecc5511469) (w 0x1b22192c7ad064a 0xa8c5c785b302ba 0xa243774bdb847e 0x1eb44ba87748ddf)) (q (w 0x11225eec7ef0eb6 0xe441f68bdf976a 0x115a5f0c42b1382 0x28cc4884b939726) (w 0x1945af4911933a 0x10ac5da8b37125e 0x2e362668b8c97c7 0x2a4e4f88a931799))) (q (q (w 0x1fb25f2c2b5047e 0x203c40587d5153a 0x2f0c0204a9d8fee 0x1f344df88189787) (w 0x2d2c2dc87fb0fde 0x1042908bc3153a 0x26fe3fe83770a16 0x2ec64df83ad1761)) (q (w 0x1d8c3be8bd90f69 0x203c400880b1787 0x2e325ecc7f70f42 0x26fc4018bb11382) (w 0x2ec64e08bb4971b 0x17ec5f3c89716c9 0x2fae5c687fd17d3 0x1fbc3ad86ef0ee9)))) (q (q (q (w 0x16e42e387990ff6 0x17ec5f58bd91696 0x1bbe3fe8525171a 0x2d945a982a9175d) (w 0x1ff403583ad0dde 0x2f7a377c9bf0856 0x1bbc5f04b8d8856 0xa8c5d746ef937e)) (q (w 0x134c11e84590196 0x11240548b9309aa 0xc7c48d8a050856 0x24841f6804d1382) (w 0x2d9218fc521174a 0x2e6c0128bd98186 0x2e4c269823d08b2 0xfb418f842b0892))) (q (q (w 0x14845d289c1009a 0x1ff44df806b0dde 0x2d9448d8a92863f 0x170403580410a4a) (w 0x27fc1f083190bba 0x2e9c3fe85e50636 0x2ed42484319863e 0x27fc1f083190856)) (q (w 0xc6618f8ba70bca 0x16143868baf16c9 0x25044d583950856 0x17042f485ed0632) (w 0xc7c5d385dd0bca 0x163a18cc06b0ffa 0x3a18fc53b133a 0x11f45d946ef96d6))))) (q (q (q (q (w 0x1bba23ec87d0546 0x236a377c00f0322 0x2f5a386c7170c12 0x2d0c2bb8223078e) (w 0x1fcc3ac87ab0fe2 0xf1e5b887ef0fea 0x90416c815b17a5 0x1ecc2bb894a8e2f)) (q (w 0x1d843ff8809100a 0x1a9c36986bb0e0a 0x2dc41e385031066 0x1c5c17182fd0fe3) (w 0x14945e7864d1436 0x10402687fd0a42 0x2a941bb850b072a 0xc6403588c714d2))) (q (q (w 0x9940d740298052 0x71c0c5822d05b2 0x1061208177001e 0x19845298a4d00a1) (w 0x904293838f045b 0x8b6120822c8a4f 0x269c29384d30081 0x11e41c7803b0a56)) (q (w 0x2c4054822d07c2 0x10ac0358a5f0892 0x2a433083190052 0x106014842b0892) (w 0x16cc0e081c509fd 0xe3c529805105b2 0x1162116c0b10482 0x134c11e847d13de)))) (q (q (q (w 0x27041c88bab15b2 0x104120806b045a 0x11240548a5f0632 0xb52020c0290856) (w 0x11145798a5312be 0x904014804107da 0xb82014c31900d6 0xbcc4b54041839a)) (q (w 0xf8407e8050845b 0x1fba23ec47908f6 0x203a293c7ff0a9a 0x14ae3fb88070e1a) (w 0x125a020c24d0081 0xb3612782cd00be 0x247224bc24d12b9 0x1022a6c5af08ee))) (q (q (w 0x1932330ca1b08ee 0x14844e0871794d2 0x193246dc7fd0632 0x11dc16d891d849e) (w 0x1ac18c84970e2e 0xc401a845c88ef 0x125c23b883512bb 0x11de218831900d6)) (q (w 0x100c2a682cd0b65 0x1ac18c86610862 0x1ac18c86610e2e 0xc6433088db08ee) (w 0x13f442a42cd80d6 0xf845d283cd0c9a 0x2c1441d810103de 0xb3441a847908f6))))))) (q (q (q (q (q (q (w 0x1ff4218831908ee 0x11de4968716859b 0xb640e384d3001d 0x24b44d38477049a) (w 0x11f41268a4c838f 0xc6403581c71722 0x65a0e3c2cd0862 0x1c343f74197924a)) (q (w 0x14ac5a585b90ff2 0xb8c1bb850b08ef 0x1fda295c1c7059a 0x9fc5b24661968e) (w 0x17042d988bd02c2 0x11fc167852b0bba 0xc64035892d14d2 0x71c16687fd0862))) (q (q (w 0x2d3c43d87048a57 0x65c41e81611796 0x231c5b885250892 0x7bc5d280671756) (w 0xf8449782d10616 0x2e4423e883b077a 0x14ac41a847908f6 0x142c16681c705c6)) (q (w 0xc64014806b06ee 0x42014c7fd0862 0x10dc4d38a33133a 0x1dec3868776832f) (w 0x6f411441c78ee6 0xb3652982d88453 0x7d2168c4f309e1 0xa21f0c2cf173a)))) (q (q (q (w 0x1344d9447d973e 0x11f42c244f3872e 0x10dc1b4836b032e 0x10dc00a84f30052) (w 0xda423e87fd0a42 0x8a402844f38052 0x91c5b2422985fe 0x2cec38e452b85b2)) (q (w 0x2e1a2c2c47f176a 0x1354008470589aa 0xab4065471789a6 0x542c2471d8012) (w 0x11fa2c2c369086e 0x1dd241dc06316ea 0x2d2c2dc879905d2 0x12c05a86c890ab))) (q (q (w 0x17ec11f82a917ca 0x2d940618855112e 0x149422c8a9d08ee 0x1c5c2c284cd1076) (w 0x5403583770a16 0x1ff41b38437002e 0xa41b4836b032e 0x28fa23ec47d09e6)) (q (w 0x11fc4d385b3059e 0x11f423c42cf8bca 0x10dc1b4836b059e 0xb82014c029002a) (w 0x1b42167c24d0382 0xc2c41c436993ea 0x1d740b786b488fb 0x175438681c70da2))))) (q (q (q (q (w 0x8a45c082e3168e 0x9045ce8b4f05ba 0x149a0e3c925037a 0x2f4436885b90d52) (w 0x2ddc13a85c70bee 0x23c2114c2511696 0x2f6c49080cb1412 0x16cc4ce81c70452)) (q (w 0x126426a8b8712e6 0x12942228af30946 0xe5c0118015002e 0x148c5d289ab14ca) (w 0x1ac1bb850b0a42 0x11cc23883ed0906 0x71e3fe802908ea 0x8a61af85c106b1))) (q (q (w 0x1eba16ec5ed1171 0x2d3c48c82f311a6 0xb6c12082470fe2 0x2dc428188330da6) (w 0x2cbc3b6435f878e 0x1d4c3e787cb0f4a 0x13ce38e85c6878f 0xb8c1ac8bd911ed)) (q (w 0x13cc2e085fb08ee 0x26742858529044e 0x29943828459002a 0x1ac1bb89ab0722) (w 0x71c239847107da 0x12943fe84d5099a 0x89e01484a315e6 0x27dc167824f1179)))) (q (q (q (w 0x2bcc113838b0632 0xa423a847100d6 0xa41f68396844f 0x80411442cf844e) (w 0x47c0928a4506be 0x806241850b097e 0x806100847d1061 0x2d9442a82a300e5)) (q (w 0x12c091812508ee 0x2e52114c4bf153a 0x946128890716de 0x2824128823f16c9) (w 0x8a425482dd12b2 0xc7c00a80170402 0x1164535839513da 0xb3c1d983ad0a4a))) (q (q (w 0x133426984d5044e 0x1ac1bb850b038e 0x11c426083ed0906 0x1ff4014847508e6) (w 0x9040f182cc80d7 0x26ac43341c785aa 0x806035802907da 0x89e3bb88d10f5d)) (q (w 0x1ac10086250051 0x4408084808053 0xad4364406b886e 0xd41d0806a8403) (w 0x120408181c1037a 0x82c0e842298862 0x2b4a128c88705be 0x27dc57942cd809e)))))) (q (q (q (q (q (w 0xb5624c8446859f 0xc6600889ed1415 0x12fa1afc49b16fd 0x2bcc1af812507c6) (w 0x20d44fb82db0902 0xe741ba43958206 0x14ec204831e872f 0x10dc18fc3cf06ea)) (q (w 0xeb61278a7686eb 0xb8410a8101001d 0xcf400743e3849a 0xc2c4184471867e) (w 0x11f607e832088ef 0x2c72252caf31189 0x4a406a44f3848e 0xb1617482c48253))) (q (q (w 0x2042094c12b0251 0xb9c4a6412b8856 0x14ee054844c8a4f 0x1616063839d0069) (w 0x44e096811300e9 0x4b635388771529 0x140a0a5c14b09cd 0x2a9a312c3870ab2)) (q (w 0x23ec01446b583c6 0xb52382c50b06ee 0x87454042d58856 0x1c760e28050843b) (w 0x2eca35bc4fb0d6d 0xe7c1ce8b110dee 0x3423aec29d047e 0x3f438e40d18176)))) (q (q (q (w 0xcba38ec2db05b2 0x27fc2f2432f938a 0xfe006803e8eef 0xe5e27d83cf072d) (w 0x1564312860911bd 0x189612783948ab3 0x15be27e824d0add 0x1f3e26a81cb0019)) (q (w 0x93c1ca81b705c2 0x1423f8c4310206 0x32300c2410c02 0xe56127839509b6) (w 0x136e3cc86470f59 0x5d60ba81c303e9 0x70e00b84fb161d 0xbae2ad82eb0ba5))) (q (q (w 0xbe22adc49314e5 0xcba2a7c54f0c12 0xbfc38e42eb85d6 0x2a82197c2470666) (w 0x16bc16f471d8492 0x11d418581c51742 0x111a239c83108e6 0x93c2d948118856)) (q (w 0x198a41dc8f51073 0x6f416c46638022 0x21ee10582da837b 0x221e283885d1561) (w 0x16760e081790b39 0x9aa45cc95b16f9 0x592462c11b023a 0x1c7432648db839a))))) (q (q (q (q (w 0x2cd415948f18dee 0x2df2159c97b14be 0xace4bd82b30716 0x260a138c27115e5) (w 0x135444c48f5941a 0x262c556898709a6 0x180247bc431047e 0x6ba29ac0fd0a6a)) (q (w 0xd6a300c1ef03d6 0x23ee41885d70462 0x178248cc1c50759 0x24be41284a9105e) (w 0x15fc2c989bd1035 0x1ade21b86b69037 0xeb24a6c2610e0d 0x247e2d68103123e))) (q (q (w 0x65e27d83cf032d 0xb3a1c9c3930ba5 0x4403442cf88ea 0xc142ce4069801e) (w 0x167621c862488eb 0x2b442a882e70f61 0x9e613c85d10baa 0x4ee098813b01d1)) (q (w 0x1764312c17b053d 0xe5c4ae495b9062 0xe5c06289ec872f 0x15fc4a940c588ae) (w 0x2b8424043978436 0x2576547895388f2 0x10c4447895f88aa 0x25ae00a80ca911f)))) (q (q (q (w 0x1fda4b9c5b90f89 0x16e453349b38b72 0x26fe26e8a7a937b 0x10ac424895d10cd) (w 0x83c27d8bbe92bb 0x1c2c11f8bdb0b66 0x257c22b4a0b8546 0x59c44e495f8862)) (q (w 0xe1413582690126 0x1ff4290895e913b 0x59c0498b8e941b 0x28fe5c285f09467) (w 0x1ed2034c00d00d1 0x16e43ea87c5147e 0x16e45b34a3f8aa2 0x7a40f5826e948b))) (q (q (w 0x8041a08215029e 0x6545df85370a72 0x1c2c2d98953018a 0x22e422b8b531416) (w 0x1ff422a839d073e 0x2d9a062c5290862 0x142c2dc80c90eba 0x10c4294845508ae)) (q (w 0x6565b28a0d018a 0x1940d28b5f1681 0x2a3c11e88530902 0x13ec3268b13018e) (w 0x1c2c292823f0b66 0x1f120f4c7fd0862 0x7a45b24201870a 0x16e449e4215832a)))))))) (q (q (q (q (q (q (q (w 0x28fc2dc880a8683 0x149410a83410e06 0x28343fe8a59032a 0xa8c4df41959366) (w 0x6560ca8b4a842b 0x2a4579817b171d 0x14945d5864d0a76 0x10ac3858a0b0e0e)) (q (w 0x212a29bc23f0546 0x128457985fb02f6 0xb5429489bb112e 0x212e29b856d0052) (w 0x18c19d819313e1 0x1d7443348b9847e 0x12842fd8b611172 0x2bf4223844b112e))) (q (q (w 0x15b401482d51096 0x654506842b0a6e 0xd642fd41958ffa 0x12040f685c712ae) (w 0xf3c1ba826104c6 0x193427d8707020a 0x111c57982d50e16 0x4ac215844b0152)) (q (w 0x1932082ca0d0ffa 0x7cc0f889050e16 0xa41c7838b0ae6 0x2834294842b020a) (w 0x8cc2bb8806820b 0x6560ca8b6483db 0x1ff4130c52512b9 0x1544466874684c7)))) (q (q (q (w 0x1fdc3b1877d09ba 0x2d2c2dc880b0faa 0x2d940ca8a0d0a16 0xdd61f8857286b3) (w 0x2db459686a30631 0x102456743198b66 0x19345898a8f14f2 0x70c478831909fa)) (q (w 0x70e16683750862 0xc66124824b0c99 0x2834156888f0385 0x70e3fe83590a4a) (w 0x1ecc3bd8ba9133d 0x1f4c40787eb0e8a 0x15ec40744098f3e 0x70c5b245379012))) (q (q (w 0xd0429283588387 0x2912351ca0d0ffa 0x215c522484b8bf2 0x223a425c50b1096) (w 0x28343fe884b0a4a 0xf4c4a946a38d46 0x2d92425c39f073a 0x1fda0e1c1c30d46)) (q (w 0x2d2c40587a11786 0x2c4c01846a38b72 0x16cc54784fd08ba 0x117653f843108f2) (w 0x29fc3fe85250632 0x11e454784549173 0x70c45c48cd8862 0x1ff41ac85250682))))) (q (q (q (q (w 0xd64292888f141a 0x2d920e1cb650ffa 0x20c592835989ba 0x25740e148b98896) (w 0x23c45a988b891e3 0x70c424842b032a 0x28340f480c4832b 0x8543c540c596ca)) (q (w 0x29d42dd852502ce 0x105c35487ef0f7e 0x2f5446f86070da2 0x15243e6850b0fca) (w 0x1c0c3d641c38ffe 0x142c3ad852703d3 0x1fe411981c30a92 0x1fec40087ff018a))) (q (q (w 0x1ff40ca8799141a 0x1c3417381e8842b 0x85429287bf070a 0x70c3e6850b0fde) (w 0x1ffc06287f90466 0x1e6450687fb1002 0x1d6a062c7fd032a 0x1cb436886a911fa)) (q (w 0x1efa0e1c7fb0aa2 0x1aa40e1852511aa 0x142c2a8872d0da2 0x1e6450687fb0ffa) (w 0x6543f781950ffe 0x6543e680c50eea 0xe745b088bc818b 0x103c2dd83b50f16)))) (q (q (q (w 0x120c25080a90c0e 0x4ac223844b007a 0x15b429380290f5a 0x14a43ad81050466) (w 0x31421587990a16 0x28343fd85511002 0x98c0ca87ff0fde 0x9840e14105818a)) (q (w 0x142c3f781050eea 0x1ffc06287990ffa 0x15a2062ca0d032a 0x4162f4856b1062) (w 0x225a0cacb15100d 0x129c5e041c38bd6 0x1d7a0f4c3d3009a 0x17b445d421585ca))) (q (q (w 0x256427e81e884c3 0xdb420080350492 0x115c063895308aa 0x542062c0c50862) (w 0x8c447d83630676 0x129c15682dd10e6 0x267a0f4c8310952 0x1f943a087ad14fa)) (q (w 0x16e43cc87cd0eea 0x1cfc194899e84c7 0x1dcc3fb87cb0fc6 0x2d9216ec7ab0f2e) (w 0x2c3a340c5818a 0x15a63be87c50ec6 0x29ea2b5c0c7041d 0x2d643e8470d8546)))))) (q (q (q (q (q (w 0x1e44597879a8ebf 0x1d363cb874d0ece 0x2f723b3c16f1605 0x1d623c8cb5d112a) (w 0x209c1a647598a2e 0x1eb453e874109b6 0x1e643ff88010fca 0x136e06285c2869b)) (q (w 0x1fb43cbc6910e8d 0x21ce15f85c88f37 0x22e604281150169 0x172e06285f70b95) (w 0x172c45dc2a916c9 0x235606285c88b97 0x1f543da87970ef9 0x23c62dc87ec91bf))) (q (q (w 0x27bc22b48fb8fca 0x267c15f8744927b 0x137415188de92bb 0x172c5a58b650b72) (w 0xd641a649bf91aa 0x23c24f8c28917aa 0x172c46a89f1137e 0x26fe1518b648b97)) (q (w 0x1a8c15f85b911bd 0x237e45d88fb137e 0x1dea506c2a31759 0x2ea450686a312ba) (w 0x1e7c3e9880f0f66 0x27c445d88fb11be 0x172e2e588d51176 0x1e7e145828f0e69)))) (q (q (q (w 0x172c06285f50b89 0xee41b3880291ab 0x2ccc27780e31402 0x1d2071c5f50842) (w 0x13bc08f83b9825e 0x223c21080e309ee 0x17d4062843108ae 0x223a071c8d50b96)) (q (w 0x172c2fa80e315ae 0xab415186a281c7 0x38c0628b650b92 0x233c45187748843) (w 0x195c5b284dd0e82 0x15441738a830da2 0x10843fd87cd0f5a 0x2e5c33080e3018a))) (q (q (w 0x2d2c2e580c510ea 0x10864b184e681c7 0x1cc22e5c2bf0b89 0x203a351c79f0526) (w 0x1e6e3da877d0f36 0x1f523cfc5b91595 0x1c8a3cdc79f0f36 0x2982391c647104e)) (q (w 0x1fec3a087f9013a 0x16e43e687ad0eea 0x16ac1ff80788f3f 0x20c444685df03d6) (w 0x251403cc4a70952 0x17a406284311116 0x10741b843ff81c6 0x223408e811709ea))))) (q (q (q (q (w 0x127447385dd1282 0x109c08285e907fe 0x222c03c437181c6 0x17a41b88a8d093a) (w 0x1a1a03cc0e3018a 0x15a43fb43718a8e 0x1154425895e87ff 0xca43af442788ae)) (q (w 0x10c421344f58f62 0x1152213c0e3094e 0x2d92253c4570b0a 0xae42e445699146) (w 0x1a1e1f285708b0b 0x1a1c2f281170639 0x12c31f8456863b 0x10c423d8479063a))) (q (q (w 0x38c26d85ed00f2 0x10c449e431d884e 0x5dc1b984fe89b7 0x8fc5ed8b8f12b2) (w 0x11e445c84db0546 0x109c18e843108f6 0x1fe41b887be863b 0xc72213c7e50ff6)) (q (w 0x13d43ce431d86b2 0x136e2f585c286b3 0x2d8c29c808b12b1 0x17642eb817503ea) (w 0x6b40d4847b1062 0x2bfc06f82c113de 0xe741fc88c70776 0x11542e485c312a6)))) (q (q (q (w 0x10c426d826108ae 0x38c03c831d12be 0x231c1dd408b818a 0x17244a98a5107f2) (w 0x117206fc43108ae 0x10c411f8a0b12b6 0x22c06f8b6511ea 0xc74062807909b6)) (q (w 0x1fc0fe407981c6 0x37e0f987288117 0x2042071c3d71439 0xd2435141758946) (w 0x68e11f81a28353 0x2c1a0d6c5bb15e9 0x90c2d0431d83e6 0xace21482b288bb))) (q (q (w 0xbba27ac2a111ed 0x92437742ef88c6 0x168609f86e88a73 0x71a31fc44517c5) (w 0x90434c41c7809e 0x1a660278aec8d0f 0x2c6a2afc5db0abd 0x6c01545db8a36)) (q (w 0xae2148b688037 0xe5a128c24104a1 0x92c2b543978a1a 0x676288819c8ad7) (w 0x7a2085caf70215 0x40c1ca41e98bda 0x14d629a8050872b 0x862038c07107b5))))))) (q (q (q (q (q (q (w 0xc1c0d1406f80de 0x86606f831c8347 0x108a0f6c59103d9 0x1b400d43078abe) (w 0x1b626a8b788037 0xd5a18ec0130ad5 0x119428043578bd6 0x42e009810a87b7)) (q (w 0x8ea0f4c49d03d1 0x148c2e5450187d6 0x29722b5c5e90abf 0x22544ba45cb8a4a) (w 0x1e9417287530596 0x6600780188597 0x192a351c2970e65 0x192e0068011001e))) (q (q (w 0x621b8c57706e1 0x2882008c00d0022 0x233c3a34019857a 0xaec4a846e98f6a) (w 0x1ca61558b228ddf 0x17223afc2b712a1 0x13ec543479d8a42 0xa040af82869007)) (q (w 0xb341ba415f848e 0x20461e78542859b 0x21ca035c3cf00d5 0x11dc2ef48278a4a) (w 0x1b1c11244778bba 0x212e12388e88d8f 0xd4a0a5c14b0c2d 0x9fa447c5970a62)))) (q (q (q (w 0x86c1a8427f848e 0x1e5c407421b8656 0xd464fb81d08657 0xc7c4ce840b158d) (w 0xc7e21b83cf1222 0x102e2b98375107d 0x14d221bc3c914a5 0x14d64188aa50aca)) (q (w 0x17c02e80311511 0x14d448c896d0066 0x120229ac2410612 0x40c2d6891f086e) (w 0x99e13382de886f 0x1f8c3fa8abf0f79 0x1d1a3cbc7f30fde 0x17523f9c7631576))) (q (q (w 0x4740a84831922e 0x116208ec36106b6 0x30c54b84d314f2 0xb5a1adc43109ba) (w 0x27e216bc19708e6 0xf3c16b88250bae 0x10c4126824f117a 0xc4019828285af)) (q (w 0xb5e16b85b28063 0x176452483c914d1 0x20fe497847688e7 0x231e27e84fb1179) (w 0x6dc16f87cf123d 0x16bc463810308e6 0x20fc16b883f0862 0x11c410742d78862))))) (q (q (q (q (w 0x30c157898709a6 0x2d2a239c24709ba 0x30c45a42d785ae 0xc8241fcb650f9f) (w 0x150c109852b03e6 0x11fc38b80fd0396 0xf3c18f82cd14fe 0x1932190c5cf0862)) (q (w 0xc845a684311072 0x1ed2190c2d70862 0x14942e1432b8656 0x1c5e2398b648a57) (w 0x2d9241cc1ef0305 0x1fc408181b7162e 0xc8427d84fd0c9a 0x14fa16bc2d70b9e))) (q (q (w 0x294c18283c90816 0x3451281cb075a 0x10dc0db84d5162e 0x14d432687f10206) (w 0x90438585b31006 0x120216bc43105ae 0x115c1b6830593de 0x2e2190c43108aa)) (q (w 0xcf404882db0242 0x40c2188473018e 0x1f141b88806875b 0x20043fb87ed1016) (w 0x14941ad8b6486e3 0x2cba205c2bf0b92 0x151c4a548b583da 0x23563fd875b118f)))) (q (q (q (w 0x109a205c40b0e2d 0x237e1198b470b72 0x23d6123833d1589 0x134c26a800f00d9) (w 0x2dec46f8370801f 0xab42e4852500db 0x9dc16c48df85ae 0x23342e185c90bb2)) (q (w 0x10c422b82470a52 0xb640f5814e84ef 0x9dc1cf847107c6 0xdbc45e816102c6) (w 0x10c4492824716ae 0x17241518b82829f 0x16e43fc42778a52 0x1fec597875a91ef))) (q (q (w 0x8cc47b85b90eea 0x82452d8b47011a 0x2b0247bc33d04fe 0xa1a1dbc3b706d6) (w 0x29aa488c96502c2 0x11dc28083b507de 0x9dc47b83b70b82 0x134c01e8431124a)) (q (w 0x59c3864277801e 0x143459781950efa 0x202c3b1880703da 0x65640087b50fee) (w 0x6521e3c3c70fa1 0xcf4488845304ee 0x249446f814f001e 0xb5c2c58431048e)))))) (q (q (q (q (q (w 0x1f520a7cb650816 0x20ec0a7419586e2 0x109a0a7c2d70862 0x14743cb83410466) (w 0x2cbc3b0427796f6 0x20143bd87b31012 0xd042dc8a068683 0x1df21a0c233168e)) (q (w 0x202c3b18807116a 0xd0440087b50fee 0x2dec13b85cb08e6 0xb5c0a785fb112e) (w 0x2b5423d414f96ca 0xd064f782d78902 0x84c5478a790a85 0x30c39484590416))) (q (q (w 0x1dd44cf87988817 0x109e2dc8a7d0e82 0x196a23dc5b90fc9 0x105c46784e50d42) (w 0x1df4172814d08c2 0x1fb440587470f8a 0x98c3d087d50f6a 0x200c063803084c7)) (q (w 0x98c385823f10e2 0x10c4007818f0816 0x53c03c84d30982 0x204402f4263855a) (w 0x92c1a2820b0426 0xa0c14285af0492 0x1f541ff87ec80bf 0x14a4545824b9706)))) (q (q (q (w 0x98e21882631416 0xc741ce81910065 0x30c157845900be 0x282c21340338862) (w 0x3c57e80330862 0x98c0a7807909aa 0x1db4165879280bf 0xcc1ac82dd00be)) (q (w 0x282c04684d5001e 0x98c57e843100f2 0x232202fc47b029e 0x1d1c3be82e5156a) (w 0x1ed43f6880b0ec6 0xb7402f87a10faa 0x3c57e8a0b0066 0x1e426a843104c6))) (q (q (w 0x17e0368033829e 0x17a036c89910f9 0xc7405b419195fa 0x98e27a80c3055e) (w 0x1162036c06d10a5 0xabc2e48263075e 0x1e42165c4310186 0x2343a685b90652)) (q (w 0x26da16ec23306b2 0x1df411182e50d2a 0x1fb440587630e8e 0xb743d087d50f6a) (w 0x2f6c0ae8b0885bb 0xa8c53d8959063a 0x17c16582dd047e 0x53c21880330322))))) (q (q (q (q (w 0x1eec52787e68067 0x2d9202fc7e30fd2 0x2a3c18240338066 0x53e218845508ae) (w 0x57622f84650e71 0x5743db84610e6d 0xc841cf834082bb 0x646218845508ae)) (q (w 0x1dca16ec5e91471 0x174446882270a96 0xab429185c8860b 0x3a1a0c0330643) (w 0x26b21acc2ad11ea 0xc143d543ff849a 0x2132113c22715c6 0xd045b243058a1e))) (q (q (w 0xd045c187170683 0x291c254888c8817 0x268a213c5e908ee 0x203c17987c5052a) (w 0x102c3da87630efa 0x102e01984270682 0x2f6c35a88b904cd 0x90423982a314f6)) (q (w 0x102c133cb650862 0xeb4007440b8682 0xffc40184a7117a 0xeea1d6c2470862) (w 0x11e456383d307be 0xb6448886c108a6 0xe7401a847102c6 0xeb41db883b073e)))) (q (q (q (w 0x91c54b82a315fe 0x172421383410862 0xd0620580330a42 0x89a1d6c87b05bd) (w 0x9941d64227891e 0x1354229800d0122 0xffc01a8103086e 0x3621882410b66)) (q (w 0x1022132c34116c9 0x98c3cd43418f36 0x1e6a131cb4b0046 0x98e5a582630596) (w 0xb74445897d0495 0xd02125c0330bd2 0x92c131852310e6 0x92e5b282650066))) (q (q (w 0x2182131c52310e5 0x10c450542dd8a46 0xede01982dd0683 0x1d045ea829b0699) (w 0x14844de87ad0eb6 0xb741db84f50b92 0x92c08282650546 0xc143fa40338066)) (q (w 0xcc5b241058ffe 0x8d429185aa8067 0x103435b858b0bee 0x12fc1f483ed07e2) (w 0x120423c80fd03d2 0x266c43c83cb0742 0x10c41ac88f50e3a 0x1bdc13f8247130e)))))))))) (q (q (q (q (q (q (w 0xaa437580c90666 0xc1c55941e98066 0x16e43a042358bda 0x1184132c7470497) (w 0x123c36a86a109be 0x13042078b4b1732 0x23ec5bd84a7076a 0x255c1b085f704ee)) (q (w 0x82416c82e105c6 0x200c1b5836f0406 0x24940b080310326 0xf413f86f70862) (w 0x8d412382a9130e 0x2d94019833303d2 0x1fc419a839483d3 0xffc2188b63177e))) (q (q (w 0x115422b839f073a 0x12c2b942038862 0xb3448d8235809a 0x200c27d83cf063e) (w 0xce437b89690c9a 0x2c034427f956e 0x4401f8077084a 0x472005c64b0cc6)) (q (w 0x2c008c22f0672 0x17dc32989771416 0x134c21882a904fe 0x9840f4807909aa) (w 0x2d92005cb650066 0x2c58088bb04fe 0x1354269803304c2 0x2d92005c1e900f2)))) (q (q (q (w 0xcc13b803f93e6 0x4455b40698016 0x1e426a84d30552 0x1a42fb897703d2) (w 0xca008cb650066 0x13437f4069807e 0xed41fc823b07d2 0xf44b4864d073a)) (q (w 0x2d94165831d0672 0x22ec50785c90052 0x2c040348ab70ada 0xcc218800b0022) (w 0x7a403c84d509a6 0x462e083ba8017 0x11dc52483eb09dd 0xce2f5849d11ce))) (q (q (w 0x1a6031806500d5 0x1e3a035c28b1061 0xf3458b40779142 0x1934081859d0902) (w 0x476123880307fe 0xab442588990501 0x14a42e141e9848e 0x16f43c0422f8012)) (q (w 0x1d643f7423b8f5a 0x2d9213bc8b10f7a 0x10c4019811d823a 0x9fe00584cd00f2) (w 0x92c04682970f3d 0x202c2f887f68517 0x1aa414588010f8a 0xd6c5a585d10da2))))) (q (q (q (q (w 0x120c13f8b7116ca 0xcc0888b7b119a 0x9fe00584cd00f2 0x11f208ec4310239) (w 0xf8c16c82e103d6 0x2cf44f68b73049a 0x9342d9816302c2 0x4742c5883b006a)) (q (w 0x115413f839f073a 0x1e4019843108ae 0x13da08ec00b099a 0xd6c53c8113083a) (w 0x2a3c24085f5152e 0x1334218845515d2 0x29e41f085b28227 0x13dc20e859f0b4a))) (q (q (w 0x8a4089814f01ba 0x2a3c291835f0902 0x2ba42e185c7119a 0x10c422b84550bea) (w 0x5e401a40dd899a 0x1204529810317a6 0x2a3c24d849f06be 0x9042188455119a)) (q (w 0x44e00584cd00f2 0xdbc089888904cd 0x37408e82410b66 0x133403c843108aa) (w 0x80c0c840dd8016 0x17e44bb89df029e 0x133403c803301ba 0xab447a400b8016)))) (q (q (q (w 0x1e62fa855e8067 0xce01989ed03d1 0x1a8a06ec5b90f7d 0x159c2f241138352) (w 0x5e659787f6823b 0x1d8c3a382ef0fed 0x6463ea87c50efa 0x7a61c2816f110d)) (q (w 0xb7a101c5ed1565 0x1342d341c18382 0x1d8c4a587f68453 0x9fe3da82679016) (w 0x1f12145c35105c1 0xb2e40587f70a32 0x18c02e824f0515 0xa2e4628152849f))) (q (q (w 0x273a166c93b0d91 0x5d2182c6a7082e 0x298c0144007800e 0xc7e5ee8798860f) (w 0xae409580290b91 0x297c05782b904e2 0x146c40c412b8856 0x46c08f844884e3)) (q (w 0x1aa4442411b82a6 0xd4614a872e869b 0x20a21acc247059d 0x17821adc97510ba) (w 0x15dc2ca435f93fa 0x27fc5754361882e 0x211c07143958eee 0x120c4dd40e38042)))))) (q (w 0x10041b682d68743 0xede31f849086db 0xb621e5c2970dd9 0xdb424043cd8412) (w 0x17e02f87c886db 0xf4e3d18a4f0f55 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,254427066361588396300845661517396213053130167845699588),(3,140754468692181),(4,140754199847065),(5,16711901396),(6,581898014753707511509264310453),(7,14967070894),(8,77682671325647868398084232),(12,1121528811856863385),(13,29319255323512129057988617),(16,1459212463790161989),(17,13423149193),(18,810733705035423890),(19,12080996517),(20,129758010237125),(21,8191313736064663044254),(22,1252030385236402194),(23,131954281685163),(24,7158165463548002844818),(25,9187406393047214530718),(26,109414427410578),(29,13423018121),(30,11275534473),(31,16980582593),(32,1058450378587398298),(36,15089778950057228369924),(40,13691617436),(45,14794640053176776130566),(46,106663500832914),(47,107603253436822849469349984),(48,113812473921682),(52,8670969634170376511647),(53,37782326356633689086402580),(54,9187406390848056967318),(55,4103490942438558622028691486305885560546312196),(56,7707625167041995375460275823583236),(57,6936804533563573993620),(58,864779649745649816),(59,1490998),(60,1121528813467279513),(64,15975263202939601338387),(69,6369414459848786694576364610297875),(70,12885942336),(71,32644797613788317690273865),(75,1393950400817067627923708945881330515504578564),(79,11363577191111296720925),(80,10182981046451145187346),(89,77380107905923623541080224),(90,954848893111279762),(91,64079857652126527008161928),(92,954862087519273109),(94,10773348923201055662114),(95,7010591510957521100953),(98,128108004597946),(101,819742003801809042),(104,84630378686081858195890196),(110,13422813256),(111,15906611389),(113,3320792278522405650501),(118,1558330689530331227),(121,15121510078609214046209153087049875460),(122,12080635956),(130,13135216755762723889188),(133,76472601789873624123146395),(136,1474612),(137,6715425574330449731637),(141,8265100727204116177054),(142,1139539913106489517),(148,84628312650745602659000328),(149,1121516718034165913),(150,1032497610030232486351093956709),(157,860288694569083016),(162,7140101456227233525095251621126152),(163,693273021504083733080027897864),(165,534982368799151339983593044369800909946884),(167,999919527222755480),(168,1008894837821505688),(169,1008911880453079196),(172,64079857656643871671869592),(174,954873082366664793),(175,75262642876032423065501846),(184,93091014645394101443600404),(185,11215908654132681343016),(186,139102919499972),(188,38085332777476264607260713),(190,94569275629730),(191,98967322140834),(192,98967590576290),(193,98967590600869),(200,7822320306145646018686),(201,95668787273890),(202,8855491120852920500350),(203,1062978719441445059),(206,255046175978743024162051489800),(207,732894659248564768110910160904),(209,869297544702107805),(212,810731500172943415),(213,139103322218668),(214,55),(217,562164749229097569010686127702842412154884),(219,129207314800794),(220,1342104578082299938),(222,7010609527555859275949),(223,8781713157803979694253),(224,6936818042713255731354),(225,1139547610023387317),(227,855786745685713044),(228,1058459173606678686),(231,71335294344902343740719266),(233,1080969475564880040),(234,34155881083317010591031369),(235,14020939695025891532845),(237,13577312605488242360365),(238,11806208971939237896224),(240,1121502422638174372),(244,2109620688360076555118640133218345),(246,128650444660839),(251,12080439348),(254,777516413555760094552778883098),(256,900789201485340741),(257,1139547609687924923),(263,6789226075724734283926),(266,30528513220560428170911785),(268,15906545853),(269,96718234826095758131191840),(270,96718677547956825762406441),(271,111225787599531549472956457),(274,13134568225872584024105),(275,114856586804406360558280789),(276,1135019818925662388),(277,58337681405931764070031520),(278,14020088508102268690485),(279,1153058409912271001),(281,131957099847791),(282,138554573168797),(283,1080961229026295973),(284,1080969475564880044),(285,12886392896),(286,113263121064130),(293,10201587736),(295,70729318639943150436868250),(296,70729097265500169176367258),(304,1139547610694770881),(305,136905372278937),(306,1245208),(307,111230030598375278671396929),(312,4612194980716792545321),(315,13423149161),(316,14020606465495427686492),(319,111230030706484760546230380),(325,67706930276905387436548254),(335,846777347407683748),(339,106115422937241),(345,959377234502000793),(354,11585118262331840045098),(355,792339659780599849739247616032),(357,131954818138217),(358,524942193923226597285644402834),(359,67405768890801585246396594),(360,8892380105951139299488),(361,114857251103395487124193406),(362,123709756711108),(363,70730351788228314702299290),(366,136905372377257),(373,4237314471934450431324449677973685030027837444),(374,633897843965326331745513603272),(375,3726625148993387438105),(380,1711436584655953965),(381,1711436584387518493),(383,112163139592379),(384,539799590273130441112164728978),(386,107900798860221651819962441),(387,1049463522445557957),(392,112163139592373),(394,139103993340097),(395,1153060608600146113),(396,13020618931),(398,101167352053907),(399,11364059142800201285734),(400,136905372393641),(402,864791190858883131),(405,76169410870062361577431093),(407,8670956115125022974135),(416,9187537015028594417832),(417,14295752863),(422,15532721522146183782436),(424,6198790591647723200536),(427,76473745650161622579617944),(428,67405768890801585246396599),(429,34156102462244348481675305),(431,9445872497405590020283),(432,911158025053422657862850322505),(434,869295345141883030),(436,14056905430107817418793),(438,8634076146023964139674),(440,8855491120852114587733),(442,1135039063399309484),(444,115708633899865784369771796588578694283268),(446,8265006124671490531479),(448,12544348968460132917321),(452,1139515171880214682),(456,112163609419970),(457,14020390286112150356027),(458,76472675576851569235566740),(459,37783101291044111387164719),(464,14295793757),(465,113263121064133),(467,99136086627477145067790406),(470,846779546229661850),(472,824258248618221716),(475,9335106464020656857274),(476,864779649611399319),(483,594281948839714265106926649428),(485,37782916652443497901793300),(486,7010609527555859275943),(489,107601777508084738412945472),(493,279804977834532940315026071577),(510,71032693923598063117959320),(511,129206710657187),(524,12396644407632502292552),(528,3925084978689993585562763958556441324126519300),(529,1139547610761666747),(531,1139547611097424059),(550,990912328840544404),(558,1121499673456353443),(568,927846539149631651),(570,77682376290324982141395107),(573,15033426016),(580,12765583799854018551837),(582,131406606360739),(584,139102919499924),(587,1058450378654703779),(594,999919528095088794),(595,999914579487547554),(621,139104932921569),(622,122060489023641),(629,77681785949476976015360136),(633,869298094726373530),(644,107598382910851810100584484),(659,309519166034519324153791078441),(661,140754200109225),(663,13355951676603929239626),(664,3023169),(666,42041886268587288647777406148228325538),(667,1135039055815106663),(668,68311909709058663345578142),(669,8117553797861740028051),(678,71032767728592055201939643),(679,4612167960768899620909),(683,1711436585461309485),(684,4612154448320481894477),(685,1711436584656314445),(686,2271899778577775211282198008299524),(689,132507057873052),(692,16712007861),(693,1139547611097014425),(694,138554573168874),(695,1071985916682657955),(706,136904768397465),(710,112161730027669),(716,522472963416333114554352582802),(720,8117553787416043864223),(721,121),(730,14020088496006164389947),(731,1878069771338784859),(742,1121528813937238169),(749,34156102462255343195201561),(759,139104395993275),(760,107599010140683813457141833),(761,75262569062031781549850772),(766,14351864145614343290884),(767,32644834507274265884696596),(768,6973698017312745242760),(769,1541621601013594069809542570573828),(770,14794631044877875544068),(771,37783101322573159686963280),(772,3121509),(773,3481897),(774,3514709),(775,3547457),(776,3383611),(777,8670825501388973662362),(778,14315015698961427202052),(779,14499483139698522718212),(780,14610163604140780027908),(781,3547417),(782,14942204997467551956996),(783,3383643),(784,14351918195407746891782),(785,30830486434547406045691932),(786,846777347407716521),(787,3416379),(788,3186987),(789,3252501),(794,3449113),(795,13134545706772720853028),(796,864779649745617045),(797,3186971),(802,3449129),(803,1711436584052072507),(804,3547433),(806,13020446866),(809,136905372475561),(810,10957820879083925839913),(811,3449141),(814,3547445),(815,1153058409375342775),(816,100),(821,4612194980716792586276),(822,1053957774546190498),(823,32644797613770723356483625),(827,3449161),(828,3481929),(830,3187019),(831,13134644787066249257001),(835,71637488735172821102379162),(837,1878051628054650948),(838,3449173),(840,4612122914324849532953),(844,9445872475962764271764),(847,878300893853974677),(848,3514721),(851,3416421),(852,3449189),(853,31435797966662797806305316),(856,3383659),(857,3481963),(858,11476992165),(863,3481969),(865,11363649248705603084329),(866,96717644530288698228908057),(867,279807698323495990642088517673),(868,6789217068525479542932),(870,1711436584052023349),(871,959367887847751827),(876,3383679),(877,93091900251240875556249641),(879,3137857),(880,9187311813598091051032),(881,9445854472559705653253),(882,76171182144862937689981130),(884,93094372344667169217806389),(885,869297544769233046),(887,1153058407294967977),(889,76171182144862936817508547),(893,117112082825373),(894,3121493),(897,136904298733749),(898,1603409575146987621),(899,129206912049330),(901,129206710608035),(903,1080995317242650842),(904,12214845543),(905,1491070),(908,13135135692071627456580),(910,855785096552456355),(911,990912328840634522),(913,314474552489432264189546004505),(914,77379554481075716596400280),(918,1711436585125765173),(936,131954818482281),(942,7416487440072240963742),(943,1153058407294869673),(947,250083535267882065161221439529),(974,136905372541112),(992,1080973868778971237),(999,6789226075724801400985),(1017,3407821185270313383890162977013813),(1022,248),(1025,129207314702514),(1033,6789217068525546659988),(1034,115462009970841),(1035,1071986469458452675),(1036,4612194982366664163396),(1037,4371425195262223874927561236220382134541615110),(1038,8265042120479133573189),(1039,1711436585125814325),(1040,14020088508101866037301),(1041,869299194237984922),(1042,139104127639708),(1043,136902687924377),(1044,13134590746069744132137),(1045,8338730055520019046437),(1046,8781708649255677542556),(1047,1139541013624758459),(1049,3481957),(1050,999920078253678739),(1051,8154316667325106069658),(1052,103915929796773),(1054,851279295821291666),(1055,828760199313776793),(1056,131404995747998),(1057,13356005719799457685578),(1058,13355951676603929239594),(1060,14899912854),(1062,13134550210373489336356),(1063,11363757331797856657444),(1064,136905372795105),(1065,1121496924677259414),(1066,1135009372759384125),(1067,140754200043703),(1068,1139547610493231287),(1069,1711436584387829820),(1071,257522056057354327005107396644),(1072,136904768397481),(1073,3416405),(1074,2793801),(1075,14899912902),(1076,1391662868298637332),(1077,29319845709401078253256729),(1078,1607833451187699732),(1079,139104932602040),(1081,136904768299161),(1082,136904768757953),(1083,3416445),(1086,1121500773102297238),(1087,3121461),(1088,128651317190765),(1089,77380587377136758183862432),(1090,13134644792563942072356),(1092,136902688022697),(1095,2292184664666115886695801392857120),(1096,3416373),(1097,140754200043701),(1098,2629941),(1099,140754199961781),(1101,14765695124),(1102,3813548622131431906525349365325897),(1103,1004408282839204007),(1105,136904768413877),(1106,2892117),(1107,106389641527148872540430368),(1108,11585118262331840045082),(1109,1491071),(1110,732894659248600801855731433497),(1111,140754199945369),(1113,122059683864726),(1115,981901275388715101),(1116,116558635663509),(1118,115461741363346),(1119,109959619354665),(1120,8818561578617231671459),(1121,1153060609002741948),(1122,828761849185181853),(1123,111225344864161332093001769),(1124,11363649259700249501721),(1125,14093884489946221781051),(1127,11363577191111565156377),(1128,1711436584052072501),(1129,1711436585059000412),(1130,911196410661818223632375914561),(1131,29319919527918514207105049),(1132,12544222869320035377220),(1133,71032730672951778725888163),(1134,12544240880419002851348),(1136,111225344855152483302449200),(1137,111225344864161882050404425),(1138,1121499673590669476),(1140,9187302805307043135638),(1141,98966449619093),(1142,111225344864161882050142249),(1143,68312352435422232300568732),(1144,15033229408),(1145,106389051217826615440973849),(1146,842274297670394025),(1148,106389641527148872808964169),(1149,1835104),(1150,13134568226422339837993),(1151,14056927951404959334448),(1152,1032506375812002569117776650281),(1153,117111277412505),(1154,959370086870974611),(1155,1121496923267866760),(1156,309514329740872988889262284853),(1157,37782510954696409776357408),(1158,309514329740872988888255602713),(1159,7859141737248246145160),(1161,1603372184301797477),(1162,13134644792564009181252),(1166,106665178718370),(1168,136905372475573),(1169,1008926171755159645),(1170,124258908332215),(1171,37783101282031965873807433),(1172,13134590746619634556996),(1173,111225344855152482161532969),(1174,128657827389637),(1176,1607818056078630948),(1177,7859182271295569412253),(1178,257522056942901639629588832297),(1179,12544240887017348177993),(1180,13423263816),(1183,1004408282839204014),(1185,139103053717676),(1187,1153060608599883932),(1188,131957302050973),(1189,111225344864161881848815657),(1190,8670929088578919506069),(1191,14227923028),(1194,14228119636),(1200,1711436585126076507),(1202,124805442617490),(1203,1387190602873372725),(1205,878301993499820183),(1206,9335110951675620638893),(1207,1004406083547447455),(1208,9445602264933326889115),(1209,13422616648),(1210,11363649248705535975465),(1211,140754200043673),(1212,1139547610694721729),(1213,117111143178393),(1214,140754199961753),(1215,911158025053409143213663985705),(1216,96718234826099056934559785),(1217,1153060608600146101),(1218,96718234970215894344867865),(1219,855785096552530073),(1220,11363487115820214427668),(1221,122059885043865),(1222,122060086370457),(1223,12544222869869589602329),(1224,106389641527148872808865817),(1225,4612100382032457539620),(1226,107598382910851808959569961),(1227,111225344864159682825822285),(1228,812120101089506725772176728089),(1232,106664910282878),(1234,125732122414916735919767588),(1235,990912328639266975),(1236,66499000698575873895497877),(1237,128106796474565),(1239,129206710624419),(1240,96718751479049958145302553),(1241,843876),(1242,16711614569),(1244,136905372737705),(1245,14765695172),(1247,16711622837),(1248,13624737989),(1249,96718234970215894479085593),(1250,1711436584387567645),(1251,792320013149539043741066928153),(1252,139102986403949),(1253,93095331296102288367984681),(1254,139104932602009),(1256,139103322153108),(1257,1896074823731028004),(1258,1013432523383169186),(1259,123709756711060),(1260,112163609436357),(1261,8597196165376892264596),(1262,1715923141249425482),(1263,136904298733751),(1264,136904298733721),(1265,1342130966160039973),(1266,810733705035440277),(1267,77380144853461015077814432),(1268,1134975281523138629),(1269,1004418179047923862),(1271,100065961246871),(1273,139104932602039),(1274,15532644956004581548073),(1275,855786745484386458),(1277,12544222869319833788441),(1279,139101912670389),(1281,7859159753297432559769),(1282,9187437918794227794073),(1284,1008928924963709084),(1285,9187537010080792092840),(1287,136902688047273),(1288,12581116359116990382112),(1289,67706930276891641863372936),(1290,120410684539026),(1291,37782916828106973918961705),(1292,1004406083547381919),(1293,1062978718233223331),(1295,13356014728647979868202),(1297,616566985941798689501686956184),(1299,14020088499304699224117),(1300,911158025127196119508502192169),(1301,12544348970109601751060),(1302,1711436583985127484),(1303,37782916652445147639250992),(1304,2535581007550282500193285631811625),(1305,828762948897120277),(1306,32644797613773472336879657),(1307,732891939054790170753278222374),(1308,1153058409979240617),(1309,11363649243757330849812),(1310,66801195160903945496641682),(1312,130305551278274),(1313,918840439138066596),(1315,1153060609002799291),(1316,139101912670395),(1317,7859159754946901352601),(1319,13134590746069744394313),(1321,112162871140533),(1322,918837140670292132),(1323,14020507397294648033377),(1325,1139515171880214698),(1327,990909030104211609),(1330,124808261599429),(1332,990912328102273171),(1334,14020088508102268952661),(1335,8265123245203192529046),(1336,11363757335096391540756),(1338,13134644789265474297892),(1340,124808395817159),(1341,64079857665652720261169304),(1342,864793391560179775),(1345,1711436585125814331),(1346,89464679944441726964629529),(1349,136904768413849),(1351,13624737991),(1352,960675626661704320010273554436),(1356,1121500773102297254),(1357,990909029701714068),(1359,122059885043871),(1361,8781713157805590405283),(1362,1139540462862295221),(1364,11363577188362450542617),(1365,810737553594581141),(1366,100617462005913),(1367,15168348338),(1371,13825851550),(1372,106663500800151),(1374,8855509136350269907053),(1377,9298023808193998979221),(1380,1008926177526521949),(1382,93091014645396300601139241),(1389,123709890928812),(1390,819742003801809045),(1391,8191174110731111170197),(1394,314474552895283151809292992537),(1395,9298154414233064259749),(1396,136905372737737),(1399,7859141737248313286809),(1400,14295793812),(1401,121510733455532),(1404,7121285486749557342374),(1405,136904768413865),(1406,136902688039081),(1407,136901614297225),(1408,136905372541121),(1409,19647332235249631598346276),(1413,855784546662473897),(1414,14295400541),(1419,113262516986039),(1420,9187559540724453548213),(1423,29319919523414914579734553),(1424,9482639886412710297796),(1426,7859258839086237155474),(1427,4612145436171277082665),(1428,1914087023015657508),(1429,122060086567113),(1431,34156213169750180115161129),(1432,3691844244061663582164337337745449),(1435,8634067138824910708890),(1436,1135026959710658645),(1439,114856217959603475984515125),(1442,9445854494003539017911),(1443,1040484),(1444,16107167856),(1445,2064508),(1448,2031742),(1450,995395035397914781),(1453,792349332072929287970629664830),(1457,122058811130002),(1458,182),(1464,138554573144173),(1469,1736788),(1473,67707668218725379429564543),(1475,986405429671477406),(1476,136905372475575),(1477,8670969634721742938274),(1478,990912328840593594),(1482,554661217752650394309801787484),(1483,1523770),(1488,8707921672961711890605),(1489,8707723493685574607012),(1496,66499000698574775524999317),(1499,8670915579429908832434),(1500,945864786419400853),(1501,6936804533563976687785),(1502,14020088508101865988149),(1503,106663500767381),(1506,111225787599531549674766384),(1507,122608969900226),(1508,945865886266835094),(1510,64080079031086304787234980),(1512,14020390289414376366172),(1513,616558219569349973360910762130),(1517,9187424405246566531220),(1518,11364059139500860555323),(1523,17181909173),(1524,9298280541413258559669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866862,get4 s1866862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7e3e4881d0fc5 0xb5a1e9c3d30f5d 0x14c44e142d78202 0xf8e5aa8bd287c3) (w 0x1fda038c0711255 0x142100c7d50402 0x9ac52a80b103e2 0x77421043f98482)) (q (w 0x1a6c405809f0436 0x17a4263865d0c1e 0x2e54435869310c6 0x12144fd8461101e) (w 0x1c0426c814d0d22 0x1ed43a387d50e36 0x1aa04fc5c30efa 0x136c40782f30916))) (q (q (w 0xa243f0809f0fda 0x1d1c04e82bb0f6a 0x1f54156878f057e 0x1ae00582b70efa) (w 0x177c2ee84b113fd 0x17b42ef409f8bd6 0x6c27341dd8626 0x218c33c869b0756)) (q (w 0x2bbc075401b8d1e 0x13e210dc0b10572 0x12e2200c5dd07d6 0xe3c227440987e2) (w 0x281405785d913fe 0x17f417886148817 0x177418581aa85e3 0x103e2f5840d8bbe)))) (q (q (q (w 0x1f8a1d7c3af0045 0x10863b987d9163e 0x5743dd84630e79 0x1fac24287d2884b) (w 0x1f8a21bcac90fbe 0x114e3e587d9090a 0x11ce32b88cf0fa9 0x20043fb816f1109)) (q (w 0x146c2a889d288ef 0x30c05b447982de 0x203c2f787a088fb 0x1102240c2f305ca) (w 0x1e43a3809d08c6 0x143c426816f0ec6 0x126e3ea868d0d52 0x213224ec6570dd1))) (q (q (w 0x1e43b1816f117e 0x1fdc1a486a9093a 0x120624083a50faa 0x1fb43f0845f11b1) (w 0x1f543468481084e 0xbcc40783a50402 0x1422213c2e50f42 0x10f412a84831392)) (q (w 0xb8c34686a90882 0x17842b381aa84ab 0x1fb42f5840f0903 0x293c403825508be) (w 0x1e84213880b0596 0xb8c17982e5101e 0x20341d282010d52 0x9563fb87d50b46))))) (q (q (q (q (w 0x1e3c3da8acd0ec5 0x17ac4be89770012 0x202c2f88800881f 0x2002213c7d50fee) (w 0xe9410087f70936 0x1f5422f87ed0937 0x25dc12a87b4893b 0x1fdc32b85eb081e)) (q (w 0x118c3a3845f0fda 0x109c40742558faa 0x956354849d04aa 0x177440085451251) (w 0x1a342f5843d0906 0x1fdc12a83a50402 0x1f82207c6a90faa 0x1f54346800b11b2))) (q (q (w 0x103c48a880e884f 0x202c16584270fda 0xe9410087f70d52 0x109e24d840f84aa) (w 0x123c3a3856b101d 0x1d8c220843d013a 0x1aa442688bf0937 0x95420784270fda)) (q (w 0x1fdc3ea83a50402 0x5bc24d449d8d1a 0x103c21387ed093a 0x1f543fb868d04aa) (w 0x2a4212ac3a50402 0x9545a8440f8aa6 0x21245e3845884ab 0x112c5928083002a)))) (q (q (q (w 0x17a42e144278852 0xe4224ec5230937 0x32c2248015096a 0xe8c43340cb95ba) (w 0x32c24fc065027a 0x27ac42440cb8852 0xab421380cb0953 0x14ac2e38009056e)) (q (w 0x10a425444b18852 0x124425189a88953 0x179c36f86c4897f 0x29f43f287750f32) (w 0x8cc04685b90e82 0x6bc13d85b2899b 0x299411c80170302 0x94026804b0722))) (q (q (w 0x24a211cc0c70076 0x26442a3869d0d52 0x1f144008747100e 0x133440587ed0fee) (w 0xe445328817124a 0x112424184b50bae 0x1c3c26b80670472 0x17ac2f6849d0982)) (q (w 0x3241bb84b10b82 0x270425f84a90196 0x226a11cc4290a4a 0x26ac02684b5004a) (w 0x32c063823910ce 0xd12012c5250952 0xfbc033871d154a 0xd9c1d18035096a)))))) (q (q (q (q (q (w 0x19c49f40359356 0x2a9401884d70e3a 0x8fc1f7838d0052 0x8e65dd80508063) (w 0x226c058803113fe 0xd422a823f0bd6 0x170425480c70192 0x10a425885ed0a4a)) (q (w 0x250c2ec8bba8063 0x32c012823f0062 0x12c42e085250952 0x5ec14f8b64804b) (w 0x26ec21389430bb2 0x962588525004a 0xa12018c24d0381 0x135c4838343034e))) (q (q (w 0x101c37d81751412 0x30c4c688150952 0x14942e0802516ca 0x12c42f585ed0852) (w 0x1e044d8877e804b 0xd63c387650e66 0x1724065c2ad16c9 0x2b72012c0250383)) (q (w 0x16ec01a427b893e 0x1dfa14fc60f006b 0x195c3b287811312 0xd601a86690b76) (w 0x1ed43be8a71101d 0x2f4414f86d6893b 0xd404984490906 0x12b41af40358852)))) (q (q (q (w 0x27dc56182da853f 0xe8c0328adc86bf 0x27a43e144b18952 0x13365158441097f) (w 0xb3226ac881101d 0x203a166c6c90106 0x28cc06b44e59246 0x203c26287de89eb)) (q (w 0x140602584ba89f3 0x14762e886091329 0x25ec52f83ed0975 0x157e214821b0256) (w 0x178a2b5c5f90ddd 0x15de25689d1107a 0x13bc27b811f00e9 0x261c098828a8b17))) (q (q (w 0x4c615c823f120e 0x39c07585ed06f9 0xae410d80af0abe 0x121426288d681d7) (w 0x10ec39b800b0f72 0xa2e3e2876b0f46 0xdf63ea848f101d 0x9e013802f035d)) (q (w 0xbe22583ed1135 0x53e203839f029d 0x16762e485230bf5 0x171a2cfc2bf0012) (w 0x1a344fd459d8b3a 0x20bc24045a58d3a 0x169e41285e48903 0x116a240c4810819))))) (q (q (q (q (w 0x2ab406181a7075e 0x139a2d5c5850262 0x25822e5c14d08ca 0x229449b45e38aa2) (w 0x1ed22f8c4851322 0x74452d4609811a 0x1a1c0838063026e 0xfe405480b10aca)) (q (w 0xadc22e8bbb04d6 0x296a0e8c2410612 0x1ad405883018602 0xc24134826b0d9e) (w 0xc24180463f8482 0x41c12843018482 0x16cc4b284fb0182 0x2d8a060c2410866))) (q (q (w 0x304030805d09ae 0x28c0558a4b0016 0x17ac12082b904d6 0x2ac180815b03c6) (w 0x28c1348a4b0016 0x90418482b904d6 0x177c1f885e080bb 0xc040f1805100ba)) (q (w 0x9ac00580ab0146 0xc2415c8a4b04d2 0x56c2f9405d8482 0x250c02883e30246) (w 0xfc41208a3d03ce 0x18618485df0bc2 0x2ae02581230be5 0x14434380850d31)))) (q (q (q (w 0x90400980ab128e 0xc242ef85e107e2 0xc06251800a8183 0xc242f080c100c2) (w 0x2ac05a85f280c3 0x2ae1f1815b03c6 0x250c0f189bf04d1 0xc241808a3d0156)) (q (w 0xfe2055c05d0482 0x2a94184804f137e 0xfbc2c640c18156 0xb7c21484470892) (w 0xfbc4dd415b8482 0x2a94184815a83c7 0x2a6a0adc0c10156 0xf8e41285650162))) (q (q (w 0x17a41f181e30ae1 0x18fa0f1c061154a 0x5d40e8803d0022 0x18402e83ef07d6) (w 0x2c40e685f28023 0x78c00880510ae2 0x17a4120830902b6 0x3040558aa500c2)) (q (w 0x2d9421989248023 0xb7c29981cd0c9a 0x9ac05a88b91292 0x2ac5528011137e) (w 0x17a402e82410612 0x71c2f9401180c2 0x9041848389010a 0x24b2055c0110026))))))) (q (q (q (q (q (q (w 0x20d4534853b0a6a 0x17b4005842b0602 0x4400a801300c2 0x306151826a816b) (w 0xb7c033808914dd 0xd0c5ed86b5068e 0xc240548905004a 0x1842f685eb0482)) (q (w 0x2ac0088435016a 0x12c25c83948113 0x90418485f3009e 0x4400980610bd6) (w 0x12e4552415b816a 0x944025804f03ce 0x71e120830905be 0x21820e8c3850e6d))) (q (q (w 0x214c5058269034a 0x22e40e382410546 0x56c04380830026 0x1842f58011016a) (w 0x115a0d2c30900ba 0xeb40d2834712de 0x56c45c80870106 0x17b402e82410612)) (q (w 0x22405580610022 0x17615a886e8023 0x16a41b9841d07a1 0x1d52030c53f105a) (w 0x251a041c7a71396 0x171a043c5e10966 0x14ac06682530582 0x24e2044c5eb062a)))) (q (q (q (w 0x2aa43c040ab91ba 0x274055415b919e 0xb8c0ad865b0c1a 0x22418a85eb010e) (w 0x105c24386068113 0x56e25685e08157 0x261a0d2c0f308dd 0x108c40741c78542)) (q (w 0x11fa0f1c5450aa2 0xc4411c40f981f2 0x28520f3c2b11266 0xcdc16c42398872) (w 0x1f8c26287d884a3 0x13143e442b18fee 0x7c60f8817c8583 0x2c605884af0891))) (q (q (w 0xc0624389dd12c1 0xe0404d809506f1 0x2562318a2b087a 0x28aa04dc8c502a1) (w 0x11cc36843098dfa 0x1f843a382f3145a 0x232188c00b0f6a 0x29c326433785e6)) (q (w 0xdce20b85ca814f 0xde63f687b51016 0x1e9c3eb88d70e75 0x25242ef43818ede) (w 0x53450884428713 0x7543a14395813a 0x1e9c2f887b087c7 0xe561c283e3072a))))) (q (q (q (q (w 0xe543bc85f10edd 0x10843d5439587c6 0xe5414543e38e7e 0x4dc1a3439587c6) (w 0x1fba1f5c2df05b2 0x7563fd87bf03aa 0x16e43ed43ef8b72 0x6e2a9801a87e3)) (q (w 0x1efa210c4c507e1 0x1ac507442392e6 0x1f5221cc5250876 0x1f8221cc439004a) (w 0x19c1a2446f890a 0x28a43da44b980ca 0x17a425a8a468a57 0x146c0cd45359492))) (q (q (w 0xcf4309453b8446 0x10d4219864c8acb 0x16a617787c88ae3 0x41c214814f08b1) (w 0x21408a88b913de 0xb7c1998335156e 0x1ad413582d904a2 0x9040f082fd056a)) (q (w 0x134c5058ade829f 0x45445c81070852 0x1941a34115810a 0x2adc09f845684a3) (w 0x2efc04282db04a2 0x15c42d984fb0c9a 0xfac35a81cd04de 0x53e0a782410546)))) (q (q (q (w 0xb7c09b8115156d 0x9a413586b505b2 0x22f208ac241029e 0x22e4214870707fe) (w 0x4de12083ad010a 0x3402783d1037d 0x11640be81f109f6 0x19c12083ff0b66)) (q (w 0x150c1f283d0801b 0x10cc218814f8a7a 0x9ac006817d8b5a 0x84c4f7813704de) (w 0x72c1d682d9067a 0x3608a824100ce 0x16b429e84050a81 0x4de12a87c4822b))) (q (q (w 0x1d8c1f9851b1255 0x17420dfc59104ce 0x17ac2ee41cb93ba 0x9462f5897c83e3) (w 0x261c556889f0b55 0x2052135c23f055e 0xa0c2d889a1073a 0x6243c782af0186)) (q (w 0x162455b426f830a 0x14842fd42fd8b0e 0x2fa19ac5c90b8e 0x1d7c03940bf8556) (w 0x1932039c123056a 0x27a091c243048a 0x27e4c1808701be 0x7744a3856700e5)))))) (q (q (q (q (q (w 0x1ce2f68313062e 0x177a06fc31b0711 0x1ce20eec5e10812 0xbc412f41d183a2) (w 0x1d6a0b8ca3b02e2 0x4bc04d42458b72 0x4be11f82811106 0x2cc026811f05d9)) (q (w 0x3d659780f48557 0xbb63b888f30ed1 0x1f2a178c7f30ef9 0x1d02158c2b107c6) (w 0x244326431791ae 0x17a429a88c28123 0x15dc31c89e68637 0x1f1a1a3c4ad13a2))) (q (q (w 0x16e40c842c18582 0x10ec2f48b6512fa 0xe2624d85210a46 0x1dd43ad82ef0e81) (w 0x126c2918389073b 0x2d1c2f48b6512fa 0x17a45b2897d0322 0x10ec24d85210a46)) (q (w 0xe242f48be68713 0xe2624d85210846 0x1eb43ad82150f31 0x1efa10ac7750fde) (w 0x1f521cec7ef073a 0x148c2f7831b1706 0x25f41c4849b0a42 0x1e8218dc5e916ca)))) (q (q (q (w 0x16e43da877d10be 0xeb40b781f6875b 0xeb62dc876283ef 0x109c1bb89b303ee) (w 0x1484291850b129e 0x2d944be83890936 0x1f920fbc31b0bd2 0x26c406380c9068e)) (q (w 0x224421386670952 0x1e645ee87751002 0x7dc3e687410f5a 0x126c29085230636) (w 0x17a45b2897d0712 0x7de5b285e9112e 0x2d940fb85e910ad 0x7dc1ab85c683ef))) (q (q (w 0x1f944fd87748637 0xdca1a3c7410fb6 0x1efc1a38485114a 0x1f6c3fd87cd0fca) (w 0x1eda1abc7ad0e82 0x11bc3ea428b8516 0x15c40e4817c8713 0x144c3e087bc82fb)) (q (w 0x7460e8873e8393 0xf8e2e18a230b8d 0x8563e682150f7d 0x8ec0d481130ec9) (w 0x27443488ce8227 0x1ea439e879505ca 0xfec032858a8353 0x1074294423b847a))))) (q (q (q (q (w 0x47c1f2c4f7047b 0x47c03a83e4823f 0x8f4277411f8b86 0x1d208fc5c3023e) (w 0x12f2059c0b30556 0x1d416884f7083e 0x8562dc821480eb 0x1d402581830a72)) (q (w 0x64421885710b5a 0x116c064811f0166 0xab42e184330476 0x2cc0fb84290b8e) (w 0x8ec22d80c9023e 0x1d621985c7055a 0x2dec0c885b90739 0x1da414d87488167))) (q (q (w 0xa6414b874e823f 0xd44398411f823e 0x2ca08fc11f0e6a 0xe143ec423b8852) (w 0x196c30684411456 0xcdc14b846304be 0x274188808d01ba 0x8f60888b7b04ca)) (q (w 0x12fc231886d0209 0x99404e823d0f86 0x5945bd811102ce 0x8ec156818d004e) (w 0x16b403a85f50bd6 0x10a421885710b62 0x85203acb650076 0x6441f1859908e2)))) (q (q (q (w 0x10cc2b885290bea 0x13442288429086a 0x2d92082c075099e 0x16c4082818b11d2) (w 0x134455b84510ae2 0x2ca03ac075099e 0x10a403a85c90196 0x1d44ef8b6480eb)) (q (w 0x263c0e8843c80eb 0x16a43f140b382ba 0x41639e87bb0eae 0x17520c5c6530475) (w 0x1a3443b809505ea 0x1314176869d0d36 0x1dac3be877b08c2 0x1cc43b787710eda))) (q (q (w 0x1c8438486e70ed2 0x286c1134095886e 0x2f4459f83bd0a8a 0x1a3430f86d108d2) (w 0x2cc0fb84370d12 0x55404a84370702 0x1a4439d40b383ee 0x25405984c50f4e)) (q (w 0x235a059c15503ee 0x2cc3d9874509f2 0x7dc04a84370656 0x24343e940b382aa) (w 0x1e9439c87d50582 0x25421b815d0166 0xc22059c15503ee 0x1fac468809d084a)))))))) (q (q (q (q (q (q (q (w 0x1ea439e87c90fae 0x10dc0c580950166 0x15c40aa843103ee 0x41204ac0750852) (w 0x20aa059c42900ea 0x63428c8507039a 0x1e1c15883df00be 0x1a3c41980b30b76)) (q (w 0x16c42d6843f0352 0x10943f487bb0ae2 0x1f243f6873d013a 0x1d42188429012a) (w 0x59c013816480bf 0x1e1c28382ad031a 0x110434785bb1066 0x16b422983df0a32))) (q (q (w 0x1eec01d85710b62 0x1cf404e84250fd2 0x10a404a87c90fda 0x17e02f80750862) (w 0x17c3ab82ef0561 0x10c439e87c90f76 0xe5202fc0750852 0xde2059c485098a)) (q (w 0x1f843a383890b4a 0x16e41ab41058faa 0x10c402f828b020a 0x17e04a80750852) (w 0x1db43be84610165 0x17c398876f0ee2 0x25403a84290862 0x13142f8877280bf)))) (q (q (q (w 0x1dbc3b6876b0efa 0xfba059c7790e62 0x41604a84c5090a 0x2554082843107e1) (w 0x103c04741058852 0x20042bf86210fee 0x130c395871b0e02 0x139c0a484df098e)) (q (w 0x1a6c3e2880b082e 0x2cc3f089fb10c6 0xe240ae87d5012a 0x4143a384310852) (w 0x33c079808082cb 0xeac3d0839b0bfa 0x78c4cb83a7081e 0x16540ed87f70402))) (q (q (w 0x1c6c38081550392 0x1f1440584170e56 0x1a3c33c86bf0d26 0x20040a487d513f6) (w 0x57402f84e702ca 0x1f1440584170712 0x1d1c4fd88630d36 0x10c404a80b30fc2)) (q (w 0x10a408287d50ae2 0x1f9403a88f100bf 0x147202fc07500be 0x142c1ef87e30aa2) (w 0x17243f487710eae 0x17dc2fc84370fd6 0x10c44bb89cd057a 0x1b4203ac05f0852))))) (q (q (q (q (w 0x11f2040c82108f2 0x2562148435055e 0x1fbc3c582f303d1 0x1f343d687bf0ffe) (w 0x2ce21488510a16 0x1e22067c5bb1001 0x33c3c0878d0102 0x8c04a80b30ff6)) (q (w 0x1d43ba875b00be 0x7dc29440758fca 0x1f9403a80b389b6 0x1d415f883e80eb) (w 0x1d602f85710b62 0x1d2067c5eb045d 0x1f3c03b40758b7a 0x4162b885b1057e))) (q (q (w 0x414011809516c9 0x8a03ac05f00ea 0x16c415780950f9e 0x249a02fc05f0ae2) (w 0x203c3e287f708be 0x1c00540959016 0x4160f68800800f 0x3f40a9890716c9)) (q (w 0x1c2f581010406 0x111c59b88eb01b2 0x124405a84a30856 0x3a41d9830681b3) (w 0x2d9415789250b92 0x404475815301b2 0x111c2488b3701fa 0x128c10180b50856)))) (q (q (q (w 0x5d41db80070bd6 0x36615b8812816b 0x1f1205ac0b50015 0x1ed43f6876312fe) (w 0x1cf4147878681fb 0x55605a8b4a8293 0x170c2e482bb0bf5 0x3744718b4882cb)) (q (w 0x1f120c5cb710466 0x201c405880106c2 0x174436986bf0316 0x2dc40aa89bb0906) (w 0xa405a82d511f6 0x15b40e0850b0a4a 0x16320aac00b016a 0x111c2248b37071e))) (q (q (w 0x14a20c5c42b15e6 0x11dc3b141a982aa 0x726292880b0222 0x1240dc84c70911) (w 0x19c433986290c42 0x596012816483a3 0x1b0a0edcb491015 0x78e17988d110fe)) (q (w 0xddc31b41e9890e 0x3ac276890e83db 0x54a075c2b914be 0x3a4073813b015a) (w 0x12dc4a340ad8502 0x250c2ee40e78bc2 0x39e073830b105e 0x205405683af0b91)))))) (q (q (q (q (q (w 0x10a406182af048e 0xa342888900815b 0xa43798a408277 0x80e06184a882a7) (w 0x22ba10ac0af0761 0x3ae011842901d6 0x16ca113c21b00a1 0x4c405b422f8482)) (q (w 0x30c1578023063a 0x8de1028236816f 0x16bc1418161041d 0x8f6126891c8477) (w 0xd72140c37d0fd9 0x5f211bc363046e 0x5f625c83450426 0x1ce439d8a2d0e89))) (q (q (w 0x1fec45687ac8427 0xa2e3ad87410f7e 0x41a009c013020d 0x1ec3264015802a) (w 0x216042864c80f7 0x1932083c42f0c99 0x28c32641038206 0x296052864c8147)) (q (w 0x1932063c0c70c99 0x3ec32640ff81fe 0x2a6054864c81f7 0x2d2083c42d020d) (w 0x8fc0e3426184c2 0xaae1238564838f 0x362158c571094d 0x15c45dc40d98486)))) (q (q (q (w 0x93e07f824e8487 0x1ff2124c2490f9d 0x145451841a98352 0xb0618c8bb6857b) (w 0x16ca145c7510515 0x15e405542d1820e 0x26412d42ed8a92 0x262c0c789d48133)) (q (w 0x142212dc571155a 0xbbe28c855502da 0x88434586bb11c1 0x117c28c83850aaa) (w 0x44c42880348443 0x98c16e86530a46 0x44e156859c806b 0x241a17ac0c70951))) (q (q (w 0x1c2c05443098282 0xc762f5831a8623 0x206a195c0c90eb9 0x52e2be85930296) (w 0xcde55c81350029 0x4e19b81350025 0xa7419986eb1046 0x17d450941358346)) (q (w 0x68e057897d0436 0x86e19c833b156d 0x226a14ec5f712ed 0x2bec01a43378956) (w 0x1fbc2a587f8806b 0xce62e784d50b72 0xb521a2c921084d 0xabc21343518052))))) (q (q (q (q (w 0x109a1abc5c91146 0x1c921aec2af0546 0xd86026841f07da 0x2992150c2a11405) (w 0x134454f436387da 0xe062678b2a86fb 0x142c50b83ad0eb5 0xce433082af0b92)) (q (w 0x8c0d181110c12 0x2e242e4879d0a46 0x2cc43a541a3855e 0xa743c0826301d6) (w 0x1e2419c878b0a1e 0x1b82075c1a30f06 0xafc15c874b142e 0x643c0879d019a))) (q (q (w 0x209c288874a819b 0x1e2407580cd0f16 0xe82066c3390346 0x21dc28185d106ee) (w 0x2e245b240eb8d4e 0x2a0c1e987a48347 0x1002131c8770d4e 0x152415e40e181c2)) (q (w 0xaf62758456853b 0x1d8a1caca8b16c9 0x14a41ca439b8102 0xe8611985e6873b) (w 0x98c36886dd026e 0x82c55e85430726 0xa1459083231082 0x69c1d18a79156e)))) (q (q (q (w 0xaf454784c1099e 0xdf406188151316 0x1d40ed81ad00ee 0x44415f800909b2) (w 0x2e5c1ca89e1073a 0x133c01941379696 0x4dc5b2837d1316 0x33c1ce84d900ea)) (q (w 0x2d94124825a8067 0xcc2c282b90a52 0x1f8424588188067 0x1d640787f70402) (w 0x1c0c42483b909e1 0x16ca067c4290162 0x48c06784cf14f2 0x26ac1b384ab07ce))) (q (q (w 0xaa067c4290066 0x2eec300818f031a 0x2d941be8529047e 0x33c590844715b6) (w 0x10a4019803b0b82 0xe34063402b8ad2 0x6bc0bd817700a2 0x14a40c78b0b040a)) (q (w 0x226c56e82a31146 0x13442748b21156e 0xac22a8459099e 0x10a405880330076) (w 0x25ac1c8844a8057 0x116426880b195ba 0x171a067c42908aa 0xae01585c31632))))))) (q (q (q (q (q (q (w 0x12c40158033084d 0x10a44ed41238066 0x48c1568528826f 0x48e2e385c3026e) (w 0x4de34f8aab0485 0xcda0bbcb450b85 0x13440bb80cf15ba 0xcc091845508b2)) (q (w 0x22541a540cf8852 0xb94194829704b2 0xf2c3da4123811a 0x14fc5b88123101e) (w 0x2e5c0138217040e 0x63c0d7811104ca 0xec2e0852911ea 0xe6c40540278126))) (q (q (w 0x48e40787b50fee 0x2062dc80810eb5 0x9c2e482750b65 0xe4453280170302) (w 0x12c55b8add0ae6 0x4dc26784d1009a 0x17e4214845508b2 0x26ec4e080cf0bd6)) (q (w 0x5e019802b1136 0x1345558bbf0951 0x226c00b83670722 0x5e01580331376) (w 0x219c4f289d90895 0x13a425584af1092 0xcc01580cf002e 0x8fc06040178852)))) (q (q (q (w 0x1360b38636804f 0x22a060c48f10d5 0x180a000c0a10002 0x16542cd81d903f6) (w 0x33e475835e8117 0x4de189823704d1 0x1f12013c2e3004d 0x24c013417786f2)) (q (w 0x8cc59787f8804f 0x29f458141818ff6 0x604043848105c6 0x1dd408f87ef02de) (w 0x88c12885eb0386 0x1eb43fd8afd0eb6 0x6062f58480823f 0x22cc24684030a85))) (q (q (w 0x83c11d81cd08e2 0x63612380c3130e 0x1c7c55b85a10a99 0x2e2c08182ab08fe) (w 0x63e2158925135e 0x63a0d6c5370ffd 0x202a0c7c2471006 0x118c21e4105820a)) (q (w 0xcec04d41af870a 0x26e11f812f026e 0x39608d80a501c9 0x2922082c2330209) (w 0x56c18d844f01c2 0x17ac2e384ad053e 0x4be04e85fe81c3 0x10a444d83630895))))) (q (q (q (q (w 0x56e05a880e826f 0x1744245800b0fc1 0x201c40585490876 0xaec2ed876283f7) (w 0x25dc2e3877d0e8e 0x1fdc403880b0e06 0x70c5b242058bd6 0xf041df81708387)) (q (w 0x197404e852f0132 0x1a9435787470d62 0x89414a816f04a2 0x149440087630e22) (w 0x1ed439587010e36 0x70c3be88070a8e 0x266082880b040a 0x1d1a097c463025d))) (q (q (w 0x1f1409781718066 0x151c0e1877d0132 0x142c403880b0fee 0x56c40787e109b6) (w 0x273413f409983f6 0x183435d898f0e8e 0x1fb411286ad0d4e 0x29ea0fdc7630fee)) (q (w 0x141426081670b56 0x1af435c86a90366 0x1c0438d87b51296 0x1f8440585470e56) (w 0xa8c3b187ed0712 0x17b44e6809a840b 0x441518b97040a 0x142c40081fb0efa)))) (q (q (q (w 0xe243fb880b0a8e 0x65204dc43b0fda 0x1c4a0cac43b0a4a 0x295c40781950136) (w 0x151c3f6843b020a 0x201c04c87f71016 0x56a04dc43b0016 0x1fb4403880b14da)) (q (w 0x29b4407415b8132 0x1c420cac7ed1016 0x8145cb41fb90b2 0x2d94363877d0022) (w 0x1d8c28a81050f6a 0x201c40585471002 0xdc421c87f703f6 0x56c0ca843b1002))) (q (q (w 0x26640380990136 0x26e40089f30e21 0x56e40582230f6a 0xb8c354891311c9) (w 0x151c2cb888f0d7a 0x2d9414d814d0fee 0x201c082805d0f6a 0x202c3b185150fda)) (q (w 0x5e43da41959002 0x56c0ca877d0136 0x201c3a380250ec6 0x26e3ea81051016) (w 0x263448386fb1411 0x8c2de878f0406 0x56e21488010332 0x1e3c457823f0815)))))) (q (q (q (q (q (w 0x151c36385bd0efa 0x27343da815b0fee 0x201c08288011016 0x56c012876282b7) (w 0x172204dc7d50136 0xb0c169815b856a 0x1a041e180030372 0x12420887b50c9e)) (q (w 0x2f142ca894b0c3a 0x1aec4218845043e 0x140c35286a70d62 0x146c22383770052) (w 0x124c21581550ec6 0x234c3f08483092a 0x4143fb856d0bc6 0x1fb43ea872b0e02))) (q (q (w 0x26404d880f0a92 0xc74001c8071016 0x17ac45780990faa 0xd6c3b140498006) (w 0x2e5c4f080090f6a 0x1243be80e1063a 0x2643ea80030bd6 0x126403880b0fee)) (q (w 0x1ed4070c9df0e25 0x202c001877d045a 0x5e6024880f100e 0x99c28d80eb0d75) (w 0x2643ea81050ec6 0x202c40387f70a8e 0x126024880f0f6a 0x124015c8890055)))) (q (q (q (w 0x2643ea80030e06 0x2ac3f6400382f2 0x1f540128017101e 0x283c3e282cb149e) (w 0x1fdc0aa85470fc2 0x1aa4403880b020a 0x12615b80030da2 0x26640588ed0f69)) (q (w 0x5e640588e30fd9 0x10ec02e820516c9 0x1243b1851b0136 0x201c40587f7016a) (w 0x70c0088b97020a 0x1f8426381b2832b 0x1f5414080970016 0x151c39587010e36))) (q (q (w 0x8204bc7ed101e 0x25c21d80e303a2 0x5e45e285950822 0x2e5c0da87030fda) (w 0x5a40b683d703c2 0x26453a871902ce 0x14bc28d8195101e 0x1d8c3fb8547108a)) (q (w 0x201c40581050092 0x1aa439587010e36 0x1b4c35986bf0da2 0x12600186cb0c3e) (w 0x1aa404bc8290fed 0x201c40580030da2 0x1d1a071c0490efa 0x5543f089fb104e))))) (q (q (q (q (w 0xc368868d0faa 0x1d8c3f680490efa 0x1d8c292816501c6 0xb2c0bc40e381c6) (w 0x1afc08280e30f8a 0x203c2a480030da6 0x1df2071c8071016 0xbcc239417984aa)) (q (w 0x20a43b1856b0f6a 0x1df435487470fee 0x1d8a0cac80b101e 0x1fdc4058829104e) (w 0x1aa40bc87c5032a 0x1243be80030da2 0x20020bcc0e3100e 0x209c3da8763053a))) (q (q (w 0x24a4400419593c2 0x24c22583770fee 0x15243da8297093a 0x203c0ca87470852) (w 0x21d20cac80b0efa 0x5c40781950392 0x1b4432b86a902f2 0x38c40380490006)) (q (w 0x25e04b876281c7 0x26c2f580090639 0x202c3fb8255149e 0xc36886a9100e) (w 0x25c07180490efa 0x1b4435488071016 0x26024877d0006 0x243e28439012d)))) (q (q (q (w 0x1aa4024877d01c6 0x202c40380030da2 0x2658b82d88007 0x47a024c8c10b1d) (w 0x25e5748b650b72 0xdfc0c383bd0349 0x79431b819b0a82 0x120c0d588330c16)) (q (w 0x196434b85530aaa 0x11cc337816f0bba 0x21c11188c905ca 0x1f843fb87d50e8e) (w 0x1ed43b188010efa 0x25c38d872b0006 0x2d944be86e303b6 0x142c574840d172e))) (q (q (w 0x2d1a043c5c30512 0x2d2c04dcb490102 0x38e0888123011a 0x22043c08715d2) (w 0x12b40f8411f8452 0x21e574808701c6 0x14f42a0840507a1 0x31c084809081c7)) (q (w 0x13f427d80b906fa 0x171c04385ad0b5e 0x1c12982510636 0x28d42a281f10966) (w 0x1d8c3da8181172e 0x38409180030fee 0x2d9440085c30a42 0x21c5f3877c810f))))))))) (q (q (q (q (q (q (q (q (w 0xc9c07782c8810f 0x18a431086170376 0xf6420c86830d0a 0x19fc281859b02d2) (w 0x1aa435f8611110a 0x1b4436986cb0afa 0xb9c5418527072e 0x88c2a88511172e)) (q (w 0x2c00a82aa8173 0x15bc05780a30326 0x9b43a3878f1532 0xa2414d82910646) (w 0x50c17b8353069e 0x188430b8127021a 0xf6420c86830d0a 0x166c0df85750afe))) (q (q (w 0x1b5c35f860f0132 0x1cac380871b0da6 0x154400188010a22 0x202c3da8223101e) (w 0x3200ac2410ec6 0x174c17182690572 0x19fc2818167002a 0x9042a88511110a)) (q (w 0x202c001852d0172 0xe943fb880f0f6a 0x1c04395876309b2 0x17e4091877d0e36) (w 0x200404385f50bd6 0x1aec0df8070802b 0x5441986a70da6 0x14441d284d90e02)))) (q (q (q (w 0x17e43da88010ec6 0x1fdc2f5880f0aa2 0x5604385f51016 0x1d2038c591002e) (w 0x173c03887d50016 0x543e287630a3e 0x21e29488a280e3 0x19643058a8502e1)) (q (w 0x1ed43be816f12ea 0x60418a809f172e 0x1d8c038880f0bd6 0x164400180150f8a) (w 0x38c08a811e80e3 0x91c3838107039a 0x1c43fb4099924a 0x27e44b871280e3))) (q (q (w 0x28e038880b0bea 0x540c8897d16c9 0x28c038880b0bea 0x17d44be87128147) (w 0x249205cc0711016 0x1b6c1b08b9714ca 0x1abc3c7865d13be 0xddc0ce86370312)) (q (w 0x2e43a384270072 0x1f1421485c70512 0x203c40085f5002a 0x28c3fb816f03ee) (w 0x1d8c3be80711016 0x1c440585f5013e 0x116409e80b0802b 0x201a038c42910ce))))) (q (q (q (q (w 0x35c319812d1416 0x203c3da814d0536 0x1fdc29481f7068a 0xd742138517047e) (w 0x1fb4232880106ae 0x1f143a38039002a 0x112c04987130ec6 0xa6c06a409f8852)) (q (w 0x14a42e440a3829a 0x1ed4058c2a91712 0xea433d861b0146 0x200425485170176) (w 0x11941cc809f06ee 0x1d1c01c80150fda 0x27e38987630f8a 0x2e63f688a71015))) (q (q (w 0x270438c818f1719 0x145c4dd8377101e 0x1384400848309ca 0x1a9c34e80b903ee) (w 0x53405186330c6a 0x2ec26080b10f6a 0x1c4c04f845910ce 0x543f684650852)) (q (w 0x1d8c3e287470072 0x28b40138a2a813f 0x1a443be800b0fc2 0x203c3ea886310ee) (w 0x7fc10e402783ee 0x18c430b805b146e 0xb41fa84130c5e 0xea44cc84e100fa)))) (q (q (q (w 0x51c05180d7028a 0x190c33386750d36 0x53401c84650c66 0xfdc002402d8536) (w 0x14ac03e81ff02d2 0x4a40cf8a851386 0xbbc0a380a301ae 0x186c324860f0d7a)) (q (w 0x19ec33b86a710c6 0x8041ed89990cea 0x202c28f84170fee 0x119439587010e36) (w 0x5343ea87c50072 0x1d1c3da829b0fda 0x804013802c800b 0x1c4c13987f7117e))) (q (q (w 0x140fb880f0502 0x1cac380871b0f6a 0x1f143a384650ec6 0x27c3ea80150fda) (w 0x29ec419804c800b 0x10f434787f71002 0x1f143a384650ec6 0x5414087d50fda)) (q (w 0x9e00282a9013e 0x1bac36886cd172d 0x34c22180bb0d1a 0xb61548299013a) (w 0x18cc01680270ef9 0xe43f684650d16 0x1f543b187c50e8e 0x54140880f000a)))))) (q (q (q (q (q (w 0x59c3554027813e 0x27c1008026805b 0x21944cc402796ca 0x105c3fb8201126e) (w 0x98440583890a3e 0x1f54002802703ee 0x1d8c3a38465013e 0x163e280150fda)) (q (w 0x3f42a9814b1001 0x218c35f869b0a56 0x1cac380871b0d1e 0x8843b1851f08be) (w 0x27343da87c50fee 0x202c00a87ed000a 0x117c100843d03ee 0x5421d87ed0f8a))) (q (q (w 0x1360058388804f 0x10ec00a87ed004e 0x24840988b64804f 0x8c49a80950efa) (w 0x1fb43e2845f000a 0x10ec00a80270502 0x9e3b188bf0fee 0x269202dc0db0951)) (q (w 0x624146816f0276 0x28242fb852880fb 0x80c483898b0df6 0x10a45b2897d1516) (w 0x5400280270faa 0x15d437240058046 0x9e24184a10c0e 0x10ac5808a0b0005)))) (q (q (q (w 0x1b4204ac0050016 0xfa41da409f869a 0xf421484470eba 0x21f40e38bcd0192) (w 0x59c1348a4306aa 0x1b441bb86a9110a 0x1f8427285e304e2 0x203c5b2823f012a)) (q (w 0x2c0402e88931016 0x543f68763056a 0x2563fb8801000a 0x214c54c80c902f9) (w 0x282c214857102b2 0x7dc008800304d6 0x2d94151823f066a 0x25604a8005002a))) (q (q (w 0x643a382990181 0xe240f187b502de 0x663ea87ed0016 0x202a04fc09f0bc5) (w 0x20040b7809f0032 0x663f6800b0fc2 0x6340cd8655172d 0x27343da822304de)) (q (w 0x14440b782f1055e 0xc3f683891002 0x203c0fb880b16ca 0x2c00a80050032) (w 0x1fdc04a877d0faa 0x9bc3a340b18ec6 0x1ed44e687468173 0x203c05882950532))))) (q (q (q (q (w 0x2543be80050032 0x6600a87f70ec6 0x1c4c19784a1031d 0x1f84369872d172e) (w 0x1544442809f1066 0x1fdc0b780150fda 0xc40588010ec6 0x2543be80191602)) (q (w 0x25e440740b1800a 0x6458080030162 0x19744ba40b1800a 0x18dc0c786af172e) (w 0x5d403e83770f1e 0x14440b784a30856 0x26bc053844880fb 0x16b446d81068183))) (q (q (w 0x169c2b381830182 0x30612387070bca 0x97c1c78093089d 0x30606082e31492) (w 0x2ae44e180e50e8d 0xc8c19f811509fa 0x25b400488ef05be 0x250c2ec85d7038a)) (q (w 0x91c38380c1096e 0xdc5cb878f01ce 0x6844ba81850312 0x192432e860f0a76) (w 0x14440b780150fda 0x202c111807d052a 0x2c43da80030246 0x1df44008019000a)))) (q (q (q (w 0xde3b187f7012a 0x45427e80850895 0x1c1c00488ef05be 0x2e2042c247038a) (w 0x182c333853b130a 0xb944ba86591122 0x20043fb816f0fda 0x1ed414a8015000a)) (q (w 0x2543be87630162 0x250c1858084802b 0x4540244085896e 0x16b408381cd105a) (w 0x17942238839061a 0x2e5c3888247010a 0x18dc2a28377002a 0x1f401b86af044a))) (q (q (w 0x202c00181230446 0x1d8c04a877d02de 0x1ed400c87f71002 0xcfc55b40158162) (w 0x23ac20d835f0556 0xde1238af10776 0xdc1bb89310c6d 0x203c179829502de)) (q (w 0x2a2c3be87b503ee 0x135450b40498a42 0x26ea03ec80f0fee 0x1964241883303da) (w 0x1245cb884f1326 0x1c4c545803d00fa 0x540fb8521101e 0x6405887b5052a))))))) (q (q (q (q (q (q (w 0x1df40b788010a22 0x143b187f7012a 0x1cc06f81dc800b 0x23ea00ac3130bda) (w 0xdfc1e240198842 0x7840798b968093 0xdfc0b3816902da 0x11ac2ac88190a0a)) (q (w 0x1b4436586a90c3e 0x1be439387150ba2 0x16e42a8875b0fb6 0x2d2c0ed8b470016) (w 0x2dec47d84370032 0x56c285800b002a 0x2ce42e84015800a 0x52039c5b90aa2))) (q (q (w 0x5f454c40158e06 0x16e4002407d82b2 0x10641c38270810b 0x24ac2c186210d06) (w 0x1cc36986bf11da 0x146c26584c90aa2 0x1f6c39387150fde 0x2d2c0428b390eb6)) (q (w 0x23400584d9074a 0x76c5bd8005002a 0x206433e8048810b 0x24ac1ea84190d06) (w 0x1cc0e586d30d7e 0x1f6c3f7851b0aa2 0x16042bd8b390eb6 0x1265bd8579035a)))) (q (q (q (w 0x146c2a888ff00e5 0x2d2c3ad87ef0446 0x2140ed80490b72 0x14005808d16f6) (w 0x2fa426c8015074a 0x2942254015802a 0x3e41e780908093 0x21611c81250242)) (q (w 0x24627285d5101d 0x19aa04ac6410179 0x17ec11881b102ce 0x203c2e287c50076) (w 0x2bcc24c8a8b15fa 0xab43fb84830946 0xee00580051016 0x8fc13687070151))) (q (q (w 0x130448440b182f6 0xcbc23287a1018a 0x120c052859d0e8e 0x105c251880f0942) (w 0x14943e284990fda 0x26bc058877d1016 0xec0058af30856 0x4dc00282ad02aa)) (q (w 0x55421587070b66 0x1401d800b0a4a 0xc641e78026814b 0x154420b80a50b5e) (w 0x128c24c880f0fda 0x142c292800b0f8a 0x1fdc40581550076 0x9e0028321000a))))) (q (q (q (q (w 0xee1c5869f0895 0x1caa013c02716c9 0x10c02286230b72 0x15c02a8053008e) (w 0x187441080948087 0xa5400f815703b6 0x2c32022c25904ba 0x224416280450126)) (q (w 0x43c0eb804305d2 0xf7431383291152 0x11e43b881f11a2 0x1b6407b84671195) (w 0x278c33280590b06 0xca45a4822d1302 0x55c05e88d1021e 0x16d400587d880a7))) (q (q (w 0x14c12b82970142 0x18ec02381db1042 0x1854320864f0c56 0x7403f861d0c32) (w 0x10c44882e9008a 0x207c1ee82c503ae 0x189c19488a9021e 0x84a00ec87711a2)) (q (w 0x173c04187d700f2 0x2c448887705d2 0x10ec51388cf145a 0xd24448887705d2) (w 0xb0c2918034808b 0x16e418f4035803a 0xd444882530586 0xa244b340358692)))) (q (q (q (w 0x2552023c5c90892 0x7600e8045006a 0x16e43e68a2d0fb5 0xd6005887705d2) (w 0x21dc5a38bbd03b5 0x1e04329874a808b 0xcc40dd82c480a7 0x26bc03d80f700b2)) (q (w 0x18f40fe85bb00a6 0x5ac30e86050c9e 0x10c313801f02de 0xf7417d885b003a) (w 0xd421582f90a5a 0xba42ea8483032e 0x7e43b872d0a8a 0x7c12e80931135))) (q (q (w 0x120c02280351122 0x1cb419c82e90baa 0x28e43aa401f90ee 0x414782990f0a) (w 0x2244174825704ba 0x1d52000c43b0c4e 0x18b4000816f0ca6 0x187430285f70c9e)) (q (w 0xbe400f86f10f4e 0x11401a801d0086 0x17541ee82fb10b6 0x1cb419c852d05d2) (w 0xa432f400190ee 0xcb40498789089a 0x15740ef81d704ba 0x1eac3ec86f50bee)))))) (q (q (q (q (q (w 0x224419c852d0002 0xd400e80430c4e 0xbec42d80450b22 0x120c39683dd0a8a) (w 0x643b82e90baa 0x7e0b786530ead 0xa3439e897d0f0d 0x17340a440358532)) (q (w 0xd43ab85231472 0x17dc3f1801f04ae 0xba402280010f52 0x22aa000c01d1122) (w 0x74046800113be 0x111c38280468003 0x1a9c174800b0856 0x43fb80271122))) (q (q (w 0x15444dc880a803b 0x1fdc002872d0122 0x443b82e90b9e 0x168c3ee4001803a) (w 0x600087fc803b 0x2d9200fc59f0e8d 0x172201ac0050642 0x14291804580d6)) (q (w 0x218c34d8176808f 0xe2403a843d10de 0x2224005850b0402 0x143be82b710c2) (w 0x1f5423080351016 0x21bc40740538fda 0x1b440bb85e30576 0x2c12a87e10d3a)))) (q (q (q (w 0x1429287f70f8a 0x14c01a880b0fda 0x116022800480a7 0x1fb4022804d00a5) (w 0x283c03a40458e8e 0x143415f800b0faa 0x200400280450fee 0x6a026c0351016)) (q (w 0x105c49b808f0442 0x1f1410087b508be 0x1434026843910de 0x11415f88010fee) (w 0x6643ea800b0712 0xd440587ed000a 0x3c4263846c8037 0x194433e8621078a))) (q (q (w 0x1160ec808b02e6 0x1141a48373003d 0x1a6c35d861f11c2 0x15fc2be838306f6) (w 0x2ac40c80eb0d96 0x1f8427285e3013e 0x664380871b0e56 0x154428580030a5a)) (q (w 0x105c3fb8025101e 0x6c0b285250f8a 0xd440587ed000a 0x1c142ba8304803f) (w 0x7c013844702a6 0x203c3fb87c50aa2 0x10a4012850b0a4a 0x202c3f6800502ca))))) (q (q (q (q (w 0x200400d80350006 0x7e0e080048037 0x9e00d8035002d 0x1f5400d85eb00e9) (w 0x200428780270016 0x203a01ac7f70f8a 0x1d1c09780890aa2 0xadc15f82ad0efa)) (q (w 0x1f543e2801b000a 0xc01a85c7004e 0x200428780471016 0xe3fb80270f8a) (w 0x140018525003d 0x164b880128007 0x46a00dc38b088d 0x10a44c689070266))) (q (q (w 0x9e1238af8803f 0x1c6a01ac0250b39 0x53a022c7150b72 0xe42023c5430806) (w 0x1ba026c44706c2 0x1141754053808a 0x10c0e840558086 0x2140284043808a)) (q (w 0xb6c4fb83c90082 0x58c2d940418202 0xb5c09f82e1049e 0x8f408080650856) (w 0xb3c02089a6808b 0x8f4215813f027a 0xd0c4fb4041808a 0x40402084a5047a)))) (q (q (q (w 0x11619c85d08083 0x7145d081f31431 0xf3c27d89a715e6 0x106020842b00d2) (w 0x10ac007836d10cd 0x18c080804100af 0xa9410d822a8083 0x2e8c0de405980ce)) (q (w 0x19e027850080cb 0x17241c783b3044d 0x73416840698572 0x344254406b8482) (w 0x1be44d89bb0126 0x1d61f689ab00e1 0x83a03dc49f0951 0x225a03fc319018e))) (q (q (w 0x9ec25440838bea 0x22609c815e810b 0x1f6c045c5b90005 0x26ec37d84ba811f) (w 0x16ec00140918852 0x26ec042889a8127 0x18c19f8088810b 0xe7c15880c709ae)) (q (w 0x1c1c21482c1135e 0x88c5174089848e 0x1427940958aa2 0x1615486eb0666) (w 0x27e2a883691779 0x112200ec08f0039 0x42c01840a18b5a 0x12d44a184a31492)))))))) (q (q (q (q (q (w 0x4e08b80128063 0x28a052c3771651 0x8fc0f340a38072 0x2c64dd84270942) (w 0x8d40a88059170d 0x1ec1c689ab0432 0x26bc05882f50052 0x10ac0aa81650226)) (q (w 0x5841e681928053 0x27cc04b800280b3 0xa03dcb4b16ca 0xc0c0024097811a) (w 0x32c0594007800e 0x2d2c03d85eb0b8e 0x2c604587e480f7 0x23e2059c00b011d))) (q (q (w 0x76c00580dd0032 0xc21d86d50d42 0x2c0398b468173 0x173c21d800303b6) (w 0x2f62dc834680e7 0xab450780b900e5 0x1ce5b280b1091e 0x1a24279861f01d9)) (q (w 0x215446889fb011a 0x23c262811104ca 0x17541718b650016 0xc24785cf0876) (w 0xa9c42a40b98162 0x175405c897d0bf6 0x2c400185cf091e 0x154447e40b996ca)))) (q (q (q (w 0x16e43ad87750fde 0xc15785c90a16 0x10ec00581db017a 0x1aa40398b650006) (w 0x1ce05c86d10d1a 0x2e62e78015010d 0x131405c8a0f07dd 0x1cc151800b011e)) (q (w 0x2c4001843b091e 0xb453d407396ca 0x1efc05b845f070a 0xa8c21d850b0a42) (w 0x123c5c487ef1146 0xc2dc8b6500e6 0xb603982dd0162 0x1dd443984c5062d))) (q (q (w 0x10ec00587ad0fb6 0x1cc5c485230b72 0x2c4247800316ca 0x2c9c3ad40b9805a) (w 0xb405c87ad0eea 0x2d9403985b91712 0xb6058848f0006 0x564448ae90029)) (q (w 0x2d944ef809b0119 0xb400a80030222 0x992039c5cf0876 0x2bf441380771552) (w 0x234417986d10cae 0x1cc2b58111011a 0x2c047848b0006 0x173c21d802d002a))))) (q (q (q (q (w 0x54574802c802b 0x1ce2fa83e2802b 0xb44be85f50065 0x1204dcb65002a) (w 0x2e5c04682e30bf2 0x1b4436688d1145a 0x27423184cd0d1a 0x92c06e81110916)) (q (w 0x10ec2e7800b011e 0x26c5b2802d0006 0x17d45f34005802a 0x276002802d0137) (w 0x8bc006845d0ae1 0x28b4022827905c6 0x5404e802d0066 0x372006c48b000a))) (q (q (w 0x122c05cc24b035e 0x1a345a380150006 0xcc001800d0da2 0x2cc00a809d005a) (w 0xb400287030876 0xb8c44e8b46801b 0x37400685af145a 0x141518003002a)) (q (w 0x3621d800b011e 0x1b4434680b9168d 0x23c5b2848b001a 0x92c231843b0016) (w 0x36001801501ba 0x3428588610ea1 0xcc04e8005002a 0x1600a802d013a)))) (q (q (q (w 0x5a006c00312aa 0xc2dd807715fa 0x1e451c8072802b 0x3412980150bea) (w 0x27d45748276802b 0x54040875b0ff6 0xce440f86d10fde 0x5600185b90006)) (q (w 0x275c215818f1761 0x182016c49905aa 0xb7c19f81eb05fa 0x71422588eb05c2) (w 0x12bc56d8a650ac6 0x25f4492804d0956 0x91c383802d0bea 0xcc2d680988067))) (w 0x9dc50b87fb0a8a 0x94c2e7875b0102 0xb404587ef0006 0xac00d002a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,2039934),(2,16711131221),(3,9445872513347166363831),(4,7600905337914900496554),(5,16711901396),(6,16711843965),(7,14967070894),(8,139104932552885),(9,119859452272791),(10,41376785406200379223376529709347643445),(11,1121528263711826120),(12,123159933083743),(13,990909030104375491),(14,1785946),(15,75263897371727974032941192),(16,1459212463790161989),(17,13423149193),(18,139104932765865),(19,869297544769233062),(20,41875732781495086045919717418622853272),(21,9187559536327279419561),(23,117112082899092),(24,76472712510875411835805852),(26,9187487472134762463401),(27,23021338347662120740007466103267729363908370301064),(29,64383048432320701130834072),(30,11275534473),(31,16980582593),(32,120410818961567),(33,3858471302541530364795836436205177482095378436),(34,208922913775708),(35,71939757254721205347827882),(36,7859258839087176761497),(40,13691617436),(41,500914421684394363040611753699448920965124),(42,63140905975318706502384687631930187780),(43,1053962723623551130),(44,68613550872657761523794087),(45,7859213803640054816917),(46,139104932602037),(47,1121512319115255988),(50,71333560175305834697695396),(51,1135030266232520877),(52,75263491489317905539367065),(53,8670987645269814190251),(54,9187406390848056967318),(55,693312920779105502256131473433),(56,7859231819688704393368),(58,70428083412809414063079576),(59,1490998),(61,16711950460),(62,22747239857117513444791833042208604402681222774936),(63,873799495061930146),(64,50779570459821230170578997),(65,1121528813467394229),(66,990909029433131160),(67,9187559522581370806440),(68,616565172221144983215902515383),(69,2039911),(70,12885942336),(72,9298167939327208292548),(73,2039863),(74,309519165702284252952962465833),(75,16711680064),(76,41875469097791442607366718124755181748),(77,136905372737717),(79,37783101295547710611824681),(80,124809335447700),(81,693275741697894364183554891798),(82,1914138150507946020),(83,959373384130732181),(84,959373385405841557),(85,309519166034519324155938824265),(86,616561847269195565478891028633),(88,16711942240),(90,139104932937947),(91,616561847232338108877269958809),(95,7010586999661312336025),(98,128108004597946),(99,106664910143639),(102,75264524655613615191072822),(103,623979815249778180857485525141),(108,1121495824360300692),(110,13422813256),(117,15385543892921121308773),(122,445696801706969278888001675305),(125,873801142919995547),(127,873801142920011931),(129,986394983572717723),(130,16108044399),(131,14295916706),(136,1474612),(137,9298280532615017980073),(138,1062978718837366954),(142,1139539913106489517),(149,1121516718034165913),(152,75263897277147433921618056),(154,981890834189705397),(155,124808865579156),(172,64079857656643871671869592),(174,954873082366664793),(175,75262642876032423065501846),(191,98967322140834),(193,98967590600869),(197,1053962723623772332),(209,16712081601),(212,1080992569067528392),(219,129207314800794),(231,71335294344902343740719266),(233,1080969475564880040),(234,72542928333927728917741653),(237,1966192),(241,4612140932571649712169),(244,37782658542159247035506729),(251,16980582641),(263,6789226075724734283926),(266,959367338091905177),(269,113262651236535),(290,11275329576),(304,139104932815041),(306,1245208),(309,75263897277149083323506841),(325,732933046185684413472217808932),(336,7859159752747676745881),(341,1058448729051619482),(344,122059281064098),(345,959377234502000793),(352,1058461374442127543),(355,792339659780599849739247616032),(358,524942193923226597285644402839),(360,124259109585058),(366,136905372377257),(374,314474553079795649985689378889),(378,7859213803640659042466),(383,112163139592379),(384,4612172460519766843466),(387,1049463522445557957),(388,1121496922797965345),(392,8670929096825860694165),(399,11364059142800201285734),(402,864791190858883131),(405,7416487440072240963735),(410,9298280532615622033592),(412,15704498285),(416,9187537015028594417832),(418,75264524561030879076950168),(424,1062977620265361621),(428,67405768890801585246396599),(430,9187437925392304251063),(432,77380144799402424507302040),(434,869295345141883030),(442,1135039063399309484),(446,123709152485535),(448,123709354008777),(456,112163609419970),(464,14094393464876050399294),(483,594281948839714265106926649428),(496,111527576260495101869236249),(503,72542928446517719602004053),(508,71636714043979869497786549),(510,71032693923598063117959320),(511,129206710657187),(531,959376684947505304),(539,1135030266031145053),(568,927846539149631651),(570,77682376290324982141395107),(573,15033426016),(587,1058450378654703779),(622,122060489023641),(634,46526712268979888977657174882410242056),(664,3023169),(679,4612167960768899620909),(683,1711436585461309485),(685,1711436584656314445),(687,76171514123193772030501000),(694,138554573168874),(696,1728674),(731,1878069771338784859),(753,14020088508101866299483),(771,37783101322573159686963280),(772,1572928),(783,3383643),(786,846777347407716521),(794,3449113),(802,3449129),(803,1711436584052072507),(811,3449141),(822,1053957774546190498),(848,3514721),(852,3449189),(857,3481963),(885,869297544769233046),(893,117112082825373),(897,136904298733749),(899,129206912049330),(901,129206710608035),(903,1080995317242650842),(913,314474552489432264189546004505),(947,250083535267882065161221439529),(1022,248),(1036,4612194982366664163396),(1042,139104127639708),(1043,136902687924377),(1047,1139541013624758459),(1049,3481957),(1051,8154316667325106069658),(1052,103915929796773),(1064,136905372795105),(1067,140754200043703),(1073,3416405),(1075,14899912902),(1083,3416445),(1086,1121500773102297238),(1092,136902688022697),(1097,140754200043701),(1099,140754199961781),(1109,1491071),(1115,981901275388715101),(1123,111225344864161332093001769),(1129,1711436585059000412),(1130,911196410661818223632375914561),(1131,29319919527918514207105049),(1133,71032730672951778725888163),(1138,1121499673590669476),(1141,98966449619093),(1148,106389641527148872808964169),(1149,1835104),(1153,117111277412505),(1157,37782510954696409776357408),(1170,124258908332215),(1179,12544240887017348177993),(1185,139103053717676),(1190,8670929088578919506069),(1194,14228119636),(1210,11363649248705535975465),(1211,140754200043673),(1213,117111143178393),(1214,140754199961753),(1218,96718234970215894344867865),(1222,122060086370457),(1224,106389641527148872808865817),(1239,129206710624419),(1242,16711614569),(1244,136905372737705),(1245,14765695172),(1247,16711622837),(1248,13624737989),(1249,96718234970215894479085593),(1250,1711436584387567645),(1251,792320013149539043741066928153),(1263,136904298733751),(1264,136904298733721),(1273,139104932602039),(1285,9187537010080792092840),(1287,136902688047273),(1295,13356014728647979868202),(1308,1153058409979240617),(1312,130305551278274),(1313,918840439138066596),(1321,112162871140533),(1327,990909030104211609),(1330,124808261599429),(1338,13134644789265474297892),(1340,124808395817159),(1342,864793391560179775),(1349,136904768413849),(1356,1121500773102297254),(1361,8781713157805590405283),(1365,810737553594581141),(1367,15168348338),(1371,13825851550),(1394,314474552895283151809292992537),(1395,9298154414233064259749),(1396,136905372737737),(1401,121510733455532),(1406,136902688039081),(1407,136901614297225),(1408,136905372541121),(1431,34156213169750180115161129),(1443,1040484),(1444,16107167856),(1445,2064508),(1453,792349332072929287970629664830),(1458,182),(1473,67707668218725379429564543),(1475,986405429671477406),(1476,136905372475575),(1483,1523770),(1508,945865886266835094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866862 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3400a89b9002d 0x19640b780a4802b 0x171c18f875b06ba 0x21442fa8a390a16) (w 0x341298015002e 0x1fea00ac08b0fde 0x5457e808115d2 0x22ac04587ef0006)) (q (w 0xb604b80158006 0xfb425d8119106d 0xce06784490896 0x14200ac01500f5) (w 0x111c224838f014e 0x93446d404d820e 0xb64009828680a3 0x91c10682110556))) (q (q (w 0x2400982e080c3 0x6c0264009848e 0x12dc0184013820e 0x15c40e681148037) (w 0x13627e8aa28063 0x8fc1418159041d 0x4e4a1801280e7 0x1a03cc0031019)) (q (w 0x209c3ad40078bda 0x1fec3f781d5165e 0x235c3a08b4b03ee 0x1403d87e5090a) (w 0x1eb43ba87f9098a 0x7dc082807b0fca 0x2062dc80051696 0xc00e80070022)))) (q (q (q (w 0x2d2a047c00312aa 0x22c3e6409d801a 0x31c5e482c0814b 0x17c49283ff09f6) (w 0x23c57e805f8022 0xa047c09d0016 0x1c05b80111706 0x29e04785cf00f6)) (q (w 0x13ec29980fb05bd 0x2094123892507fe 0x1c3c02340b3905e 0x11c413e839f08b6) (w 0x10cc0e68051092e 0x60c05985ad0ae2 0x163a023c567105e 0x15c4026847100c2))) (q (q (w 0x135a018c1f70062 0x57a026c5cf00f6 0x134031833f01fe 0xac406382c1073e) (w 0xc449283ff09f6 0x7dc047800b008e 0x29c2e7807b0022 0xc04083c68063)) (q (w 0x2c00e8031020a 0x1c00881f7011e 0x277c04b4031813a 0x1b41048008808f) (w 0xcf400a81111532 0x277c00b8381156e 0x56018842906fa 0x25f4213836114c9))))) (q (q (q (q (w 0x277c04185f515d2 0xc42148925002a 0x11940514015808e 0x11c4004887c808f) (w 0xb442d9806b022a 0x4da004c031048e 0x91c38385ad0622 0x294c1fc404d8062)) (q (w 0xcd402680090ac2 0x542e780310546 0x22452080908013 0x1c1c2e780150ac2) (w 0x242026c031048e 0x542e7808905ea 0x18601882470e0e 0x14841578aff006d))) (q (q (w 0x18201bc031066a 0x173c026809909fa 0x109a030c0310012 0x1c1c00a80370092) (w 0x26427e85ad048e 0xc400485cf009a 0xdc1c782f4806f 0x13404c84fd00c2)) (q (w 0xc412387070012 0x7a43ba40098b9e 0x11943df83350546 0x1eb43a0814d09c2) (w 0x1b5435082450b72 0x173c089800311a6 0x1fbc3fc801d090e 0x131401bc0030b72)))) (q (q (q (w 0x9cc00480cd08f6 0x54001801d0062 0xcc19f84d68013 0x225c294839f0562) (w 0x170c16083ff0226 0x25f401b87070852 0x2400c88fb0bf6 0x91c00a85cf0006)) (q (w 0xffc06340098062 0xce21482470e0e 0x29d40fc81570085 0x165c1d08a1f0a9e) (w 0x1aa4359861f0042 0x105418086f90ff2 0x206435d86dd0822 0x1b4436986cb0156))) (q (q (w 0x2d1c2db86070b72 0xce4082804503b6 0x121c2e4850b0066 0x10ec00c88fb0222) (w 0x5400e80030062 0x2409a82a90dd6 0x2aba004c0090346 0x56018824702c2)) (q (w 0x1fe200cc4fd00a1 0x7dc3fd810501ea 0x4740c140219696 0x1d6a00cc0191072) (w 0x22c3d687ef0042 0x1c00880030032 0x91c0048b4b0036 0x2d2c01280150062)))))) (q (q (q (q (q (w 0x74a00ac0310012 0x159c0e281f500ca 0x2b401d40198616 0x4c025801909fe) (w 0x440fb8afd02fe 0x91c1688107000e 0xdac21340078062 0x91c168801109fe)) (q (w 0x14a4545805f0062 0x1ec00a800703ee 0x2d2a003c0091696 0xc40038009004a) (w 0x172429181a8800f 0x2657e82ad000e 0x2e1c433833d06b1 0x4601880070082))) (q (q (w 0x6a426e84751555 0xdbc53c840700fe 0x112c37d8af30022 0x17242e383071376) (w 0x1c018842b0b66 0x162008c009048e 0xcd4199802705fe 0x1484027856d06a2)) (q (w 0x16cc00885c90316 0x2d412380310856 0x19b2008c009000e 0x62c025803b048e) (w 0xabc01880070856 0x1dd2009c0110546 0x16e43d687ef03c6 0x120c0048003048a)))) (q (q (q (w 0x91c21585b30142 0x62c02580131556 0xaa401882a3055e 0x1c05a8b4b0022) (w 0x15c47581368013 0xc421585b3067a 0x1c00482af048e 0x4da009c0110546)) (q (w 0xabc1518013019e 0x16cc00480110552 0x2d412380310856 0x6dc55b4009800e) (w 0x1c1c4d781030556 0x1c21580410012 0xc45582470062 0x260168110800f))) (q (q (w 0x1da008c09300ed 0xd9c03840138b7a 0x10a4017844b0722 0x26ec02d8084802b) (w 0x109a00cc4290892 0x1ea00dc01900ea 0x2545a340098012 0x76c1738329048a)) (q (w 0x2e5c03d8003011a 0x1a42274021800e 0xa840578ae703de 0x1dc132823f042a) (w 0x23412282910536 0xc00380090042 0x5e00b807b0b9e 0x5e00b802b0011))))) (q (q (q (q (w 0x2600b809b0011 0x26004800d00f5 0x16e4455801f16b5 0x433380030652) (w 0x240038b970c12 0x4440fb8b4b0046 0x120c31a806e801b 0x2e5c4e387230cd2)) (q (w 0x1e40a6829b000e 0x1d6c3a087bf08ca 0x157c04587ad0fca 0x8c00485bf001a) (w 0x11a006c1f71696 0xa8c03987390176 0x16f43b680770262 0x1b4431a865712ea))) (q (q (w 0x1edc3e588b70c8e 0x1f243a9800b0f9a 0x1c5cb800d0f4a 0x2d2c00280230012) (w 0x4333400d83ee 0xe427a401796b6 0xa2c14d814d08ca 0x8c09882a30e82)) (q (w 0x243f287ad001a 0x18d400887bf0eb6 0x19a432b831f0c8a 0xc243a0401f800e) (w 0xb9414a8985058e 0x1f943d68007172e 0x2002010c0090eb6 0x4c43a089c30652)))) (q (q (q (w 0x4400f80210eea 0x1eb43f2875b0ff6 0x8c0048007172e 0xca403c401f801a) (w 0x1c5cb85bf1386 0x9e11187668043 0x1f94015c5b900f1 0xbe00480b0805b)) (q (w 0x22aa018c0090069 0x1c001800904d6 0x26fc018800c8067 0x14a201ac0090bf6) (w 0x171c2e182b7001a 0x25340544035806a 0x14a450580150b92 0x7dc01284290e16))) (q (q (w 0x282a00ac033006a 0x10a45b280151112 0x32403e82cc802b 0x1c50780731416) (w 0xcc00a82a3047e 0x13141f78954804b 0xbc005801d0006 0xd42428954806b)) (q (w 0x2c00e802f0006 0xde0128015006b 0x53448584c50005 0x143d2873905ce) (w 0xdc0fb8b4b086e 0xbc004802502ba 0x54005801d0066 0x565b28007172e))))))) (q (q (q (q (q (q (w 0x1fec46a85310041 0x1eb401781f7020a 0xcd43ad80150ff2 0x283c15187ef0012) (w 0x8604587410546 0x4143fd83e1118d 0x2b9440040258ff2 0x940fb8b4b0672)) (q (w 0xc9414988890eb6 0x1fbc3a0802100ee 0x1c5cb808b0f5a 0x4a00ac015005e) (w 0x5400f8015010e 0xb74010c015001a 0xbe0188034804b 0x5401082b7004a))) (q (q (w 0x7dc04e40158066 0x36290800c8043 0x29f43ba8a8b002d 0x2e5c00685b916ca) (w 0x7dc5a58015000e 0xc2004c0090006 0x840048b65055a 0x36156802f0013)) (q (w 0x16fc006802b003d 0xb9414a8026801b 0x1eb43f7875b14fa 0xc5a485b90eea) (w 0x1c5cb800d15fa 0x260088009002a 0x22006c0dd0005 0x26d404f4015807e)))) (q (q (q (w 0x16e412282a90fde 0x1c5cb8b491156 0x4445a580030012 0x2415d8a0e802f) (w 0x2c0400a8016803f 0x21f200ac01f0012 0xfa41aa83b50656 0xddc52188e51376)) (q (w 0x224c282850302ce 0x142c00f82b3007a 0x8600482b50b92 0x3141a084c10741) (w 0x20cc36985e3003a 0x1c07586dd0042 0x142c47d801f0006 0x154400882b50b92))) (q (q (w 0x1745a587030fde 0x2458087fb002a 0x1542c08052804b 0x1b4c2ad8557138a) (w 0x3ac01086bb1066 0x154415a85c90a16 0xcc4004805d1696 0x1d6c0128007172e)) (q (w 0xc37c87fb0fde 0x24580870311f6 0x16e400a8011003e 0x272006c00d0006) (w 0xc455800913e6 0x76a006c00d002b 0x24dc431869b11f2 0x12140028b4b03ee))))) (q (q (q (q (w 0x2d1c00184c5001a 0x4a00fc01d0006 0x2d2c2f687e510ae 0x7c002807b0012) (w 0x170c4ef801a800b 0x341d285c712ee 0x22c3e680090bf2 0x4e2df802d000a)) (q (w 0x69c10d80bf09ad 0x263407484070046 0x1d040a080c31206 0x105c34d899109c6) (w 0x22c3ba87fb0002 0x2e242e48b4b090e 0x131400882a913e6 0x240038b970006))) (q (q (w 0x136400e800d074a 0x600280a50026 0x242e482a91155 0xe940d480058006) (w 0xff2008c001001a 0x341d2800913c2 0xd92009c0010016 0x5c45580290186)) (q (w 0x24130800d074a 0x2c00280c5001e 0x4c00080070006 0x1d400c40058022) (w 0xd142e385c31712 0x17dc4bb800d074a 0x4002800b0012 0x160d180088003)))) (q (q (q (w 0x2400087030fc9 0x31400e400b8116 0x2c2e48003098a 0x415a80070982) (w 0x178c3f7400b8012 0x1d044c8869b10ee 0x2c0068a5f001f 0x121c00287fb0852)) (q (w 0x2d2c381808b0fca 0x24000801500ba 0x3641ba81ce8023 0x111429489c1026e) (w 0x1fe41d280070022 0xad42e4850b05da 0x1c0c3f2800d0006 0x1745a580050ff6))) (q (q (w 0x22c0048001002a 0x2143128528800f 0xe94187806714be 0x10a40028703001a) (w 0x5402e82b50b92 0x3a008c0090002 0x121c008800712f6 0x2d2c005800d003a)) (q (w 0x5438187e500ba 0x143fd80090002 0xa445540078116 0xc003812b0a52) (w 0x341d285c900ba 0x400a8703056a 0x3fe80050012 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h107 h108 h114 h115 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866862 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4157 u115 115) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1139 71),(R u71 Z1997 71),Z3319⟩,⟨(R (R Z391 u25 25) u41 41),(R Z1371 u123 123),(R Z2328 u125 125),Z3670⟩,⟨Z622,Z1510,Z2560,(R Z3937 u127 127)⟩,⟨(R Z896 u114 114),Z1704,Z2814,Z4064⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1178,Z2054,Z3382⟩,⟨Z443,Z1404,Z2360,Z3762⟩,⟨(R u70 Z676 70),Z1533,Z2690,Z3983⟩,⟨Z977,(R u107 Z1783 107),Z2902,(R Z4089 u127 127)⟩⟩,⟨⟨Z190,(R u121 Z1249 121),(R (R Z2141 u41 41) u58 58),Z3495⟩,⟨(R u107 Z507 107),Z1422,Z2382,Z3830⟩,⟨Z739,(R Z1582 u127 127),(R Z2751 u125 125),(R Z4026 u115 115)⟩,⟨Z1035,Z1869,Z3096,Z4109⟩⟩,⟨⟨(R u71 Z310 71),Z1298,Z2236,Z3591⟩,⟨Z565,(R Z1480 u125 125),(R Z2458 u64 64),Z3904⟩,⟨(R u65 Z834 65),Z1638,Z2782,Z4046⟩,⟨(R u70 Z1086 70),(R u70 Z1938 70),(R (R Z3207 u122 122) u125 125),(R Z4139 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z3333⟩,⟨(R u65 Z405 65),Z1375,Z2333,Z3707⟩,⟨(R Z630 u69 69),Z1514,(R Z2567 u58 58),Z3947⟩,⟨Z907,Z1715,Z2836,(R Z4070 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1191,(R u121 (R u107 Z2093 107) 121),Z3410⟩,⟨Z457,Z1408,Z2365,Z3778⟩,⟨(R u7 Z695 7),Z1538,(R (R Z2696 u114 114) u115 115),(R Z4004 u115 115)⟩,⟨Z991,Z1823,Z2909,Z4094⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z1257 121),(R (R Z2166 u108 108) u122 122),Z3515⟩,⟨(R u107 Z519 107),(R Z1452 u61 61),Z2396,Z3868⟩,⟨Z752,Z1587,Z2755,Z4032⟩,⟨Z1043,Z1886,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4115⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1317 u122 122),(R (R Z2297 u41 41) u61 61),Z3616⟩,⟨(R Z578 u108 108),Z1488,Z2464,Z3908⟩,⟨Z849,(R u65 Z1673 65),Z2793,Z4050⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),Z3301,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1155 71),Z2019,Z3341⟩,⟨Z417,Z1380,Z2342,Z3713⟩,⟨Z656,Z1519,Z2651,Z3964⟩,⟨Z935,(R Z1742 u114 114),Z2859,Z4077⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1200,(R u121 (R u107 Z2102 107) 121),Z3427⟩,⟨Z466,Z1412,Z2369,Z3801⟩,⟨(R u71 Z720 71),Z1550,(R (R Z2722 u49 49) u61 61),Z4016⟩,⟨Z1003,Z1837,(R u121 Z2944 121),Z4098⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1263,(R u107 Z2209 107),Z3545⟩,⟨Z550,Z1462,(R u107 Z2415 107),Z3876⟩,⟨Z787,(R Z1612 u64 64),Z2764,Z4036⟩,⟨(R Z1053 u69 69),(R Z1900 u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4119⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1321 u122 122),Z2303,Z3632⟩,⟨Z584,Z1493,(R Z2483 u108 108),Z3921⟩,⟨Z863,(R u65 Z1684 65),(R Z2802 u114 114),Z4055⟩,⟨(R u70 Z1102 70),(R u70 Z1951 70),Z3305,(R Z4148 u114 114)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1170,Z2033,Z3375⟩,⟨Z431,Z1389,Z2356,Z3756⟩,⟨(R u70 Z668 70),Z1525,Z2659,Z3974⟩,⟨Z951,Z1746,(R Z2884 u64 64),(R Z4084 u115 115)⟩⟩,⟨⟨Z161,Z1213,(R u121 Z2109 121),Z3439⟩,⟨Z473,Z1417,Z2377,Z3826⟩,⟨(R u71 Z727 71),Z1565,Z2745,Z4021⟩,⟨(R Z1025 u5 5),(R Z1850 u108 108),(R u59 (R u57 Z3010 57) 59),Z4104⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1292 u25 25) u58 58),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3568⟩,⟨Z555,(R Z1476 u125 125),Z2435,Z3880⟩,⟨(R u65 Z821 65),Z1634,Z2770,(R Z4041 u114 114)⟩,⟨(R u6 Z1069 6),(R u6 Z1918 6),Z3200,(R Z4133 u114 114)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1360,(R Z2323 u125 125),Z3656⟩,⟨Z610,Z1499,(R Z2487 u108 108),(R Z3927 u115 115)⟩,⟨Z876,Z1695,Z2808,Z4059⟩,⟨(R u7 Z1118 7),(R u71 Z1988 71),Z3309,(R Z4153 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4158,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1142 71),(R u71 Z1999 71),Z3320⟩,⟨(R u65 Z396 65),(R Z1372 u123 123),Z2329,Z3689⟩,⟨Z625,Z1511,(R (R Z2562 u49 49) u58 58),(R Z3938 u127 127)⟩,⟨(R Z897 u114 114),Z1705,Z2815,Z4065⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1181,Z2059,Z3384⟩,⟨Z450,Z1405,Z2361,Z3763⟩,⟨(R u70 Z677 70),Z1534,Z2691,Z3984⟩,⟨Z978,(R Z1795 u115 115),Z2903,Z4090⟩⟩,⟨⟨(R u6 Z255 6),(R u121 Z1251 121),(R Z2143 u58 58),Z3509⟩,⟨(R u107 Z510 107),Z1428,Z2384,Z3854⟩,⟨Z742,(R Z1583 u127 127),(R Z2752 u125 125),Z4028⟩,⟨Z1037,(R Z1874 u5 5),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4111⟩⟩,⟨⟨(R u71 Z311 71),Z1301,Z2238,Z3613⟩,⟨Z570,Z1481,(R Z2459 u64 64),Z3905⟩,⟨(R u65 Z837 65),Z1639,Z2783,(R Z4047 u127 127)⟩,⟨(R u70 Z1089 70),(R u70 Z1940 70),(R Z3208 u125 125),(R Z4140 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4164 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z3335⟩,⟨(R u65 Z408 65),Z1376,Z2335,Z3708⟩,⟨(R Z631 u69 69),Z1516,Z2647,Z3948⟩,⟨Z925,Z1721,(R (R Z2853 u115 115) u127 127),(R Z4071 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1194,(R u121 Z2096 121),Z3415⟩,⟨Z459,Z1409,Z2366,Z3780⟩,⟨(R u7 Z704 7),Z1539,(R (R Z2697 u114 114) u115 115),(R Z4013 u127 127)⟩,⟨Z992,Z1825,Z2911,(R Z4095 u114 114)⟩⟩,⟨⟨(R u70 Z277 70),(R u121 Z1258 121),(R (R Z2167 u108 108) u122 122),Z3517⟩,⟨Z521,(R (R Z1453 u25 25) u61 61),Z2398,Z3873⟩,⟨Z755,(R Z1609 u64 64),Z2758,Z4033⟩,⟨Z1045,Z1889,(R (R Z3103 u108 108) u123 123),(R Z4116 u114 114)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1318 u122 122),(R (R Z2299 u41 41) u61 61),Z3617⟩,⟨(R Z579 u108 108),Z1490,Z2471,Z3913⟩,⟨Z854,(R u65 Z1676 65),Z2794,Z4051⟩,⟨(R u70 Z1097 70),(R u70 Z1947 70),Z3302,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1156 71),Z2022,Z3353⟩,⟨Z421,Z1381,Z2343,Z3715⟩,⟨(R u70 Z661 70),Z1520,Z2653,(R Z3966 u114 114)⟩,⟨(R Z947 u115 115),(R Z1743 u114 114),Z2862,Z4079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1204,(R u121 (R u107 Z2104 107) 121),Z3433⟩,⟨Z468,Z1413,Z2371,Z3806⟩,⟨(R u71 Z721 71),Z1561,Z2733,Z4017⟩,⟨Z1013,Z1841,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4100⟩⟩,⟨⟨(R u7 Z285 7),Z1269,(R u107 Z2214 107),Z3546⟩,⟨Z551,Z1466,(R u107 Z2419 107),Z3877⟩,⟨Z789,(R Z1613 u64 64),Z2765,Z4037⟩,⟨(R u6 Z1060 6),(R Z1901 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4121⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1322,Z2304,Z3641⟩,⟨Z590,Z1494,(R Z2484 u108 108),Z3924⟩,⟨Z868,(R u65 Z1685 65),(R Z2805 u114 114),(R Z4056 u114 114)⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),Z3306,(R Z4149 u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1172,Z2043,Z3376⟩,⟨Z434,Z1392,Z2357,Z3759⟩,⟨(R u70 Z670 70),Z1526,Z2660,(R Z3977 u127 127)⟩,⟨Z973,Z1749,(R Z2885 u64 64),Z4085⟩⟩,⟨⟨Z162,Z1214,Z2117,Z3441⟩,⟨Z474,Z1419,Z2379,Z3827⟩,⟨(R u71 Z729 71),Z1566,(R Z2747 u125 125),Z4023⟩,⟨(R Z1027 u5 5),(R Z1851 u108 108),(R u59 (R u57 Z3012 57) 59),Z4105⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1293 u25 25) u58 58),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3569⟩,⟨Z556,(R Z1477 u125 125),Z2444,Z3881⟩,⟨(R u65 Z824 65),Z1635,Z2771,(R Z4042 u115 115)⟩,⟨(R u6 Z1073 6),(R u6 Z1920 6),Z3204,(R Z4134 u115 115)⟩⟩,⟨⟨Z368,Z1362,(R Z2325 u125 125),Z3660⟩,⟨Z612,Z1500,(R u121 Z2531 121),(R Z3928 u115 115)⟩,⟨Z882,Z1696,Z2811,Z4061⟩,⟨(R u7 Z1120 7),(R u71 Z1991 71),(R Z3314 u127 127),(R Z4154 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),(R u71 Z2000 71),Z3321⟩,⟨(R u65 Z399 65),(R Z1373 u123 123),Z2330,Z3690⟩,⟨(R Z627 u69 69),Z1512,(R (R Z2563 u49 49) u58 58),Z3944⟩,⟨Z898,Z1707,Z2817,Z4068⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1184,Z2060,Z3385⟩,⟨Z451,Z1406,Z2362,Z3775⟩,⟨(R u70 Z679 70),Z1535,Z2693,Z4000⟩,⟨Z981,Z1799,Z2904,Z4091⟩⟩,⟨⟨(R u6 Z256 6),(R u121 Z1252 121),Z2161,Z3510⟩,⟨(R u107 Z513 107),(R (R Z1450 u25 25) u61 61),Z2385,Z3861⟩,⟨Z746,(R Z1584 u127 127),Z2753,Z4030⟩,⟨Z1039,(R Z1875 u5 5),(R (R Z3100 u122 122) u123 123),(R Z4112 u127 127)⟩⟩,⟨⟨(R u71 Z312 71),Z1307,Z2241,Z3614⟩,⟨(R Z575 u108 108),Z1482,(R Z2460 u64 64),Z3906⟩,⟨Z840,(R u1 Z1647 1),Z2787,Z4048⟩,⟨(R u70 Z1091 70),(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125),(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1152 71),Z2005,Z3337⟩,⟨(R u65 Z411 65),Z1377,Z2340,Z3710⟩,⟨Z633,Z1517,Z2648,Z3956⟩,⟨Z926,Z1724,(R (R Z2854 u115 115) u127 127),Z4075⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,(R u121 Z2098 121),Z3417⟩,⟨Z460,Z1410,Z2367,Z3782⟩,⟨(R u71 Z714 71),Z1547,Z2700,(R Z4014 u127 127)⟩,⟨Z994,Z1828,(R u121 Z2942 121),(R Z4096 u115 115)⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1260 121),(R Z2168 u122 122),Z3519⟩,⟨Z527,Z1459,(R u107 Z2409 107),Z3874⟩,⟨Z758,(R Z1610 u64 64),Z2759,Z4034⟩,⟨Z1048,Z1892,(R (R Z3104 u108 108) u122 122),(R Z4117 u115 115)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1319 u122 122),(R Z2300 u61 61),Z3619⟩,⟨Z580,Z1491,Z2477,Z3916⟩,⟨Z858,(R u65 Z1679 65),(R Z2800 u114 114),Z4052⟩,⟨(R u70 Z1099 70),(R u70 Z1949 70),Z3303,(R Z4146 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1158,Z2025,Z3372⟩,⟨Z425,Z1386,Z2345,Z3733⟩,⟨(R u70 Z664 70),Z1522,Z2654,(R Z3967 u115 115)⟩,⟨(R Z948 u115 115),(R Z1744 u114 114),(R Z2880 u64 64),Z4082⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1207,(R u121 (R u107 Z2106 107) 121),Z3434⟩,⟨Z469,Z1414,Z2372,Z3817⟩,⟨(R u71 Z723 71),Z1562,Z2736,Z4019⟩,⟨Z1019,(R Z1847 u108 108),(R u59 (R u57 Z3000 57) 59),(R Z4101 u127 127)⟩⟩,⟨⟨(R u7 Z286 7),Z1286,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3564⟩,⟨Z552,Z1468,(R u107 Z2421 107),Z3878⟩,⟨Z792,Z1617,Z2766,Z4039⟩,⟨(R u6 Z1063 6),(R u6 Z1909 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4122 u127 127)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1351,Z2306,Z3653⟩,⟨Z599,Z1496,Z2485,(R Z3925 u114 114)⟩,⟨Z872,Z1687,Z2806,(R Z4057 u115 115)⟩,⟨Z1105,(R u7 Z1976 7),Z3307,(R Z4151 u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1174,Z2045,Z3378⟩,⟨Z437,Z1402,Z2358,Z3760⟩,⟨(R u70 Z673 70),Z1528,Z2663,(R Z3978 u127 127)⟩,⟨Z975,(R u107 Z1774 107),Z2896,Z4086⟩⟩,⟨⟨Z188,Z1215,(R (R Z2138 u41 41) u58 58),Z3446⟩,⟨(R Z500 u43 43),Z1420,Z2380,Z3828⟩,⟨(R u71 Z730 71),Z1571,(R Z2748 u125 125),Z4024⟩,⟨Z1032,Z1852,(R u59 (R u57 Z3014 57) 59),(R Z4106 u114 114)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1294 u25 25) u58 58),(R (R u107 Z2222 107) u123 123),Z3570⟩,⟨Z559,(R Z1478 u125 125),Z2450,Z3882⟩,⟨(R u65 Z828 65),Z1636,Z2776,Z4043⟩,⟨(R u6 Z1074 6),(R u6 Z1925 6),(R (R Z3205 u122 122) u125 125),Z4137⟩⟩,⟨⟨(R u1 Z370 1),Z1365,(R Z2326 u125 125),Z3661⟩,⟨Z616,Z1508,(R u121 Z2532 121),Z3931⟩,⟨(R Z894 u114 114),Z1698,Z2812,(R Z4062 u127 127)⟩,⟨(R u7 Z1124 7),(R u71 Z1993 71),Z3317,(R Z4155 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4161 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),(R u71 Z2002 71),Z3331⟩,⟨(R u65 Z403 65),(R Z1374 u123 123),Z2332,Z3696⟩,⟨(R Z628 u69 69),Z1513,(R (R Z2565 u49 49) u58 58),Z3946⟩,⟨Z902,Z1710,Z2835,Z4069⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1190,Z2061,Z3386⟩,⟨Z454,Z1407,Z2363,Z3776⟩,⟨Z686,Z1537,(R (R Z2694 u114 114) u115 115),(R Z4003 u115 115)⟩,⟨Z987,Z1820,Z2907,Z4093⟩⟩,⟨⟨(R u6 Z257 6),(R u121 Z1255 121),(R (R Z2164 u108 108) u122 122),Z3512⟩,⟨(R u107 Z516 107),(R (R Z1451 u25 25) u61 61),Z2386,Z3866⟩,⟨Z751,(R Z1585 u127 127),Z2754,(R Z4031 u127 127)⟩,⟨Z1041,Z1880,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4114⟩⟩,⟨⟨(R u71 Z313 71),Z1312,Z2280,Z3615⟩,⟨(R Z577 u108 108),Z1485,(R Z2461 u64 64),Z3907⟩,⟨Z845,(R u65 Z1670 65),Z2788,Z4049⟩,⟨(R u70 Z1093 70),(R u70 Z1944 70),(R (R Z3235 u61 61) u64 64),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4167 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1153 71),Z2011,Z3339⟩,⟨(R u65 Z412 65),Z1378,Z2341,Z3712⟩,⟨(R u6 Z642 6),Z1518,Z2650,Z3958⟩,⟨Z929,Z1730,(R (R Z2857 u115 115) u127 127),(R Z4076 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1198,(R u121 Z2100 121),Z3424⟩,⟨Z463,Z1411,Z2368,Z3783⟩,⟨(R u71 Z717 71),Z1549,(R (R Z2721 u49 49) u61 61),Z4015⟩,⟨Z998,Z1835,(R u121 Z2943 121),Z4097⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1261 121),(R (R Z2169 u108 108) u122 122),Z3524⟩,⟨Z532,Z1460,(R u107 Z2413 107),Z3875⟩,⟨Z786,(R Z1611 u64 64),Z2760,Z4035⟩,⟨(R Z1051 u69 69),Z1895,Z3158,Z4118⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1320 u122 122),(R (R Z2301 u41 41) u61 61),Z3620⟩,⟨Z583,Z1492,(R Z2482 u108 108),Z3918⟩,⟨Z860,(R u65 Z1682 65),(R Z2801 u114 114),Z4054⟩,⟨(R u70 Z1100 70),(R u70 Z1950 70),Z3304,(R (R Z4147 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1163,Z2028,Z3373⟩,⟨Z428,Z1387,Z2346,Z3737⟩,⟨(R u70 Z667 70),Z1523,Z2657,(R Z3968 u115 115)⟩,⟨(R Z949 u115 115),(R Z1745 u114 114),(R Z2881 u64 64),(R Z4083 u114 114)⟩⟩,⟨⟨Z141,Z1212,(R u121 Z2107 121),Z3437⟩,⟨Z472,Z1416,Z2374,Z3823⟩,⟨(R u71 Z726 71),Z1563,Z2738,Z4020⟩,⟨Z1022,(R Z1849 u108 108),(R u59 (R u57 Z3001 57) 59),Z4102⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1291 u25 25) u58 58),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3566⟩,⟨Z553,Z1471,(R Z2432 u127 127),Z3879⟩,⟨(R u1 Z798 1),Z1625,Z2768,Z4040⟩,⟨(R u6 Z1067 6),(R u6 Z1912 6),Z3198,Z4132⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1354,Z2317,Z3654⟩,⟨(R Z602 u5 5),Z1497,(R Z2486 u108 108),(R Z3926 u114 114)⟩,⟨Z873,Z1693,Z2807,Z4058⟩,⟨(R u7 Z1113 7),(R u7 Z1978 7),Z3308,(R (R Z4152 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1176,Z2051,Z3380⟩,⟨Z440,Z1403,Z2359,Z3761⟩,⟨(R u70 Z674 70),Z1531,Z2666,Z3980⟩,⟨Z976,(R u107 Z1777 107),Z2897,Z4088⟩⟩,⟨⟨Z189,(R u121 Z1246 121),(R (R Z2140 u41 41) u58 58),Z3456⟩,⟨Z506,Z1421,Z2381,Z3829⟩,⟨(R u71 Z732 71),Z1572,(R Z2750 u125 125),(R Z4025 u114 114)⟩,⟨Z1034,Z1860,Z3052,(R Z4107 u115 115)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1295 u58 58),Z2234,Z3589⟩,⟨Z561,(R Z1479 u125 125),(R Z2456 u64 64),Z3886⟩,⟨(R u65 Z830 65),Z1637,Z2781,Z4044⟩,⟨(R u6 Z1076 6),(R u70 Z1935 70),(R (R Z3206 u122 122) u125 125),Z4138⟩⟩,⟨⟨(R u1 Z373 1),(R Z1370 u123 123),(R Z2327 u125 125),Z3663⟩,⟨Z618,Z1509,(R (R Z2537 u114 114) u115 115),Z3934⟩,⟨(R Z895 u114 114),Z1701,Z2813,Z4063⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),Z3318,(R Z4156 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
