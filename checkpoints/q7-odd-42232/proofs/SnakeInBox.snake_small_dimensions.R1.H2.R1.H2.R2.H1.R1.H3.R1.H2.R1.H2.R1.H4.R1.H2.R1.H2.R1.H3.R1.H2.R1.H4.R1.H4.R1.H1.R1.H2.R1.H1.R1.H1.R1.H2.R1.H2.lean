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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14630838362) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 128107132035271) (lf 62129856929839)) (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388627) (lf 1745107) (lf 3195139)) (node (node (lf 828746454143238280) (lf 14227898452) (lf 828746454143238280) (lf 828746454143238280)) (lf 7084382990303170461848) (lf 68725718556749) (lf 3309887)) (node (lf 8265006124671624773776) (lf 12953575583) (lf 66528037642343) (lf 3187075))) (node (node (node (lf 1122437) (lf 12080783412) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 129206375243971) (lf 62129454063665)) (node (node (lf 12013756563) (lf 128654940913716) (lf 12013756563) (lf 12013756563)) (lf 828761849185206420) (lf 121510330785941) (lf 3195149)) (node (node (lf 981886983818403986) (lf 131956428636256) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 9298167940976408625308) (lf 3195211)) (node (lf 55528894275619) (lf 106115691421873) (lf 132506789159081) (lf 10200743941))) (node (node (node (lf 79791760605864921497911300) (lf 1187940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 15906480331) (lf 991335)) (node (node (lf 117108525670547) (lf 105565599039546) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558569) (lf 66526963769429) (lf 3408153)) (node (node (lf 14832345237) (lf 138554572243056) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 53332690018385) (lf 3473761)) (node (lf 96218610196643) (lf 1613893) (lf 1071986469458493610) (lf 14630469637))) (node (node (node (lf 1679517) (lf 116558433779736) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 14966972615) (lf 1711436585126035516)) (node (node (lf 12282159251) (lf 12885737536) (lf 12282159251) (lf 12282159251)) (lf 136901614297269) (lf 999920078253867162) (lf 3522857)) (node (lf 12819095703) (lf 9298023808194401632412) (lf 15772442819) (lf 3285391)) (node (lf 128105521160329) (lf 954873085387358340) (lf 68726792429645) (lf 1187975)))) (node (node (node (node (lf 1204359) (lf 1106020) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 936859236700815496) (lf 13503516619794991923246)) (node (node (lf 401425) (lf 131952670539816) (lf 401425) (lf 401425)) (lf 1482805) (lf 1794259) (lf 3326211)) (node (node (lf 50029859676187) (lf 136353669906516) (lf 50029859676187) (lf 50029859676187)) (lf 1414164371881812010) (lf 139103053766861) (lf 3440961)) (node (lf 1306066984232058915) (lf 12819325103) (lf 57731273269289) (lf 3416479))) (node (node (node (lf 1105927) (lf 12483436602) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 981897982156300482) (lf 13577312604388730732592)) (node (node (lf 29138736029715) (lf 102266795671606) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091763) (lf 117112082825364) (lf 3326221)) (node (node (lf 1946378261) (lf 15704342628) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 15101321435) (lf 3375445)) (node (lf 55528894341157) (lf 869299194305052832) (lf 131957033337000) (lf 12080021509))) (node (node (node (lf 7379454313395251101828) (lf 16107044881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 15906480325) (lf 8121032761)) (node (node (lf 117110136316053) (lf 123157785346106) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 66526426865689) (lf 3522841)) (node (lf 4228128799) (lf 103916399665309) (lf 53332287299617) (lf 3375461)) (node (lf 783718705347707014) (lf 55531042021443) (lf 62129722712165) (lf 819205))) (node (node (node (lf 385041) (lf 10201382936) (lf 385041) (lf 385041)) (lf 132503030849705) (lf 62128917192783) (lf 16980476124)) (node (node (lf 48932092846103) (lf 138551351017536) (lf 48932092846103) (lf 48932092846103)) (lf 101717107875993) (lf 53332555817045) (lf 3178801)) (node (lf 35736342749209) (lf 35738356244527) (lf 1603340847951945796) (lf 3441009)) (node (lf 8560118005452542083208) (lf 13490512067) (lf 132507057873101) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 16643981319) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 1044949476249731208) (lf 16175194319)) (node (node (lf 1450129) (lf 102266661453876) (lf 1450129) (lf 1450129)) (lf 1387141674337476644) (lf 1744981) (lf 3482023)) (node (node (lf 10404224882845128286226) (lf 14630568026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221098) (lf 139103322218701) (lf 3547567)) (node (lf 11476983971) (lf 7084410014100092207262) (lf 66527500738601) (lf 3539325))) (node (node (node (lf 1122439) (lf 13422960712) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 5167996997) (lf 1085498367919587504)) (node (node (lf 29139004497941) (lf 119858981978166) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552530070) (lf 14161600663) (lf 3260687)) (node (node (lf 10805813403) (lf 15704342630) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 15101321423) (lf 3490133)) (node (lf 99517413531813) (lf 5033730115) (lf 1630363545496281130) (lf 12482723845))) (node (node (node (lf 9887797121271134814212) (lf 16912449553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 5436465223) (lf 2039992)) (node (node (lf 7822230220957683957892) (lf 131953878499386) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279119897) (lf 66526426767385) (lf 3359007)) (node (lf 86441664369572614550798358) (lf 106115557138605) (lf 12986944728738332016672) (lf 3506533)) (node (lf 89464347826477860678582308) (lf 55531042086981) (lf 59930565189709) (lf 16107044869))) (node (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 101553901350691461298487312) (lf 16040845503)) (node (node (lf 84628054252196339615170568) (lf 13422592072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184565) (lf 51133398294605) (lf 3391797)) (node (lf 53330676293657) (lf 11732412989545260630046) (lf 7449944167) (lf 3539313)) (node (lf 58827026571307) (lf 1646665) (lf 139104396091597) (lf 12214919222)))) (node (node (node (node (lf 73733) (lf 10201735192) (lf 73733) (lf 73733)) (lf 7315267629) (lf 58829979607107) (lf 1080995317913600174)) (node (node (lf 10134659219) (lf 119858847760436) (lf 10134659219) (lf 10134659219)) (lf 103916265447603) (lf 1531274456747122708) (lf 3178761)) (node (node (lf 120409073901723) (lf 138553095848026) (lf 120409073901723) (lf 120409073901723)) (lf 855786745484361882) (lf 9298167940976811344076) (lf 3408201)) (node (lf 1351717) (lf 11806208975238779502624) (lf 62129453998121) (lf 1106053))) (node (node (node (lf 1122313) (lf 14630920282) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7315628109) (lf 1859795)) (node (node (lf 83417800140907063963435012) (lf 128655075131446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1515577) (lf 14094483606) (lf 3227925)) (node (node (lf 10805813397) (lf 131957099724906) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 14967070879) (lf 3318163)) (node (lf 56627600613411) (lf 13624729795) (lf 131407411962059) (lf 13422362629))) (node (node (node (lf 1286277) (lf 100065759117336) (lf 1286277) (lf 1286277)) (lf 35737416622121) (lf 14966989007) (lf 68726792364093)) (node (node (lf 100615582834835) (lf 116561118134336) (lf 100615582834835) (lf 100615582834835)) (lf 66524279021593) (lf 1558297154291458074) (lf 3227943)) (node (lf 14966595743) (lf 139101174472861) (lf 123709958095008) (lf 3391851)) (node (lf 92919941079177) (lf 117111478853827) (lf 62129722662989) (lf 16912449541))) (node (node (node (lf 1695879) (lf 105564391079976) (lf 1695879) (lf 1695879)) (lf 12148170915) (lf 132506252353737) (lf 15973728446)) (node (node (lf 101715094462613) (lf 136352864600136) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 68725987057749) (lf 3522869)) (node (lf 106113677893785) (lf 106115691372719) (lf 62129454243941) (lf 3449251)) (node (lf 10994520702001000833058) (lf 99135754527527676485861384) (lf 1135039063399170220) (lf 13422878792))))) (node (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 128106595147913) (lf 62129856897103)) (node (node (lf 1187857) (lf 11275108392) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 14698586323) (lf 3219847)) (node (node (lf 828750302635278472) (lf 14227914836) (lf 828750302635278472) (lf 828750302635278472)) (lf 9150449853405299277976) (lf 68725718556701) (lf 3350935)) (node (lf 8265006124671624741008) (lf 105015911309487) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 1220741) (lf 12214255633) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 129207314784459) (lf 13577312605488510992464)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 846776247694688404) (lf 121510330671253) (lf 3244301)) (node (node (lf 981886983952621714) (lf 136354475212896) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 1826911) (lf 3244363)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 136904835670185) (lf 10201636888))) (node (node (node (lf 110512261243017) (lf 835601) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 14027432133) (lf 991287)) (node (node (lf 117110136283283) (lf 109963645616186) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558553) (lf 53332287332377) (lf 3424537)) (node (node (lf 14832607389) (lf 138555109113976) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 53332690018337) (lf 3490145)) (node (lf 100616656707747) (lf 46734143692867) (lf 1062978719843958954) (lf 14630821978))) (node (node (node (lf 1679533) (lf 119856968712216) (lf 1679533) (lf 1679533)) (lf 91880723694654925561987088) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 12282224791) (lf 128655746220096) (lf 12282224791) (lf 12282224791)) (lf 106115288719529) (lf 990912328639266970) (lf 3162411)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 15772442787) (lf 3342703)) (node (lf 6789194545579406164104) (lf 954875284410613892) (lf 68726792429613) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 835591) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 8560226109437932765320) (lf 16175194347)) (node (node (lf 663569) (lf 136350717116456) (lf 663569) (lf 663569)) (lf 33538930286629) (lf 1728707) (lf 3350935)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881811994) (lf 123709890928845) (lf 3473729)) (node (lf 11208532131) (lf 12819325087) (lf 66528037642341) (lf 3441021))) (node (node (node (lf 73735) (lf 12885426193) (lf 73735) (lf 73735)) (lf 12685025453) (lf 1053955576194228418) (lf 132507192107241)) (node (node (lf 46730922074131) (lf 105565330604086) (lf 46730922074131) (lf 46730922074131)) (lf 105015777091735) (lf 990909030104334484) (lf 3162383)) (node (node (lf 4093878299) (lf 16107044964) (lf 4093878299) (lf 4093878299)) (lf 68723570860077) (lf 15101321423) (lf 3391829)) (node (lf 88253503491431971867082756) (lf 869299194036617376) (lf 1925227) (lf 12080685108))) (node (node (node (lf 237585) (lf 16107315312) (lf 237585) (lf 237585)) (lf 11745452199) (lf 15906611405) (lf 1693419987324829752)) (node (node (lf 117110136348821) (lf 12483067962) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023605) (lf 66526963769417) (lf 3162395)) (node (lf 6375612447) (lf 139100906021045) (lf 12986944728738600517712) (lf 3391845)) (node (lf 819750800968704134) (lf 46734412161093) (lf 68727060930667) (lf 1089636))) (node (node (node (lf 647185) (lf 128653061865496) (lf 647185) (lf 647185)) (lf 132504104607919) (lf 62127843418185) (lf 16980476092)) (node (node (lf 48930482233353) (lf 116561655005256) (lf 48930482233353) (lf 48930482233353)) (lf 136901614297257) (lf 53332555817037) (lf 3211569)) (node (lf 53330676293663) (lf 35738356244511) (lf 1603340847951945764) (lf 3457393)) (node (lf 8560118009301034123400) (lf 13893181639) (lf 132507057873069) (lf 12080021511)))) (node (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 1663051) (lf 16175194287)) (node (node (lf 1712273) (lf 105565196386356) (lf 1712273) (lf 1712273)) (lf 1387141674337476628) (lf 51133264076821) (lf 3514795)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844221082) (lf 139103322218653) (lf 3178821)) (node (lf 12013854883) (lf 1581121) (lf 57731139051561) (lf 3383707))) (node (node (node (lf 1237127) (lf 14227767313) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 5436448837) (lf 1085498367919390896)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 14966907031) (lf 3293455)) (node (node (lf 10537361557) (lf 16107044966) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 15101321375) (lf 3539285)) (node (lf 774711505958748292) (lf 13356277955) (lf 131407546245347) (lf 12483338298))) (node (node (node (lf 1286289) (lf 16912621692) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 6376005711) (lf 16712007864)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 1794139) (lf 3277089)) (node (lf 10805829787) (lf 106115557138589) (lf 12986944727638820388896) (lf 3539301)) (node (lf 89464347826474012186542088) (lf 97926090784102505085681668) (lf 59930565189677) (lf 16107217008))) (node (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (lf 8855301943827497320592) (lf 123709085573321) (lf 1949918)) (node (node (lf 84628054252200188107210760) (lf 13422608456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973658265) (lf 68725718605909) (lf 3424565)) (node (lf 87045020344130017658339344) (lf 106115691405495) (lf 61029808136231) (lf 3252619)) (node (lf 58827831877675) (lf 48933703852041) (lf 139104396091565) (lf 12482723847)))) (node (node (node (node (lf 172037) (lf 11274616849) (lf 172037) (lf 172037)) (lf 4094009381) (lf 12175256455500821782594) (lf 1974385)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 1531272257522401300) (lf 3211529)) (node (node (lf 120409073868947) (lf 15033204832) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 8265136760400524181660) (lf 3424585)) (node (lf 29139809902627) (lf 11806208975238511067168) (lf 66527500509225) (lf 1187845))) (node (node (node (lf 40134926082057) (lf 15033171985) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 14027432139) (lf 1859763)) (node (node (lf 83418980732527781374738436) (lf 131953610063926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953558581) (lf 14899789974) (lf 3277077)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 1827023) (lf 3375457)) (node (lf 56628003282983) (lf 15235342531) (lf 129207851638955) (lf 13422862408))) (node (node (node (lf 1417349) (lf 102264782405656) (lf 1417349) (lf 1417349)) (lf 62126769446959) (lf 16040730831) (lf 208915598770268)) (node (node (lf 10268893331) (lf 119859653066816) (lf 10268893331) (lf 10268893331)) (lf 106115288719541) (lf 12765570287955624935450) (lf 3408169)) (node (lf 10671579287) (lf 139100905971885) (lf 1013431976714698912) (lf 3441003)) (node (lf 128104447402149) (lf 117111747289283) (lf 62129722662957) (lf 16912523388))) (node (node (node (lf 1433759) (lf 109962437656616) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 8265082710607389065360) (lf 15973728446)) (node (node (lf 101715631349911) (lf 138551887888456) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 53332555767837) (lf 3359035)) (node (lf 123708011454617) (lf 106115691372703) (lf 66527500755045) (lf 3473785)) (node (lf 102816082665643) (lf 114912455614661) (lf 1957999) (lf 14227767303))))) (node (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 128106595131529) (lf 62129856897071)) (node (node (lf 139273) (lf 11275124776) (lf 139273) (lf 139273)) (lf 12550824083) (lf 14295916739) (lf 3227907)) (node (node (lf 828750302635262088) (lf 128657088397396) (lf 828750302635262088) (lf 828750302635262088)) (lf 1531963) (lf 139103322218715) (lf 3375425)) (node (lf 1335331) (lf 105015911309471) (lf 62129454243881) (lf 3375485))) (node (node (node (lf 1351813) (lf 12215001142) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 129206509461699) (lf 13577312605488510992432)) (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163456660) (lf 120960574963908) (lf 3260685)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 53332690034767) (lf 3342667)) (node (lf 55528357437477) (lf 869299194305118384) (lf 136355549880520) (lf 11274616837))) (node (node (node (lf 6198790635083801870468) (lf 1187942) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 14832771277) (lf 843831)) (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 31339772715033) (lf 66526426865737) (lf 3473689)) (node (lf 1302559) (lf 139101174472891) (lf 53332689952801) (lf 3514795)) (node (lf 100617059377319) (lf 55530236715075) (lf 1071985919098699946) (lf 15033171973))) (node (node (node (lf 918828892453732484) (lf 123155503644696) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494582086001678942224) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 6715326495144419672198) (lf 131954281152576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 999919527894007962) (lf 3195179)) (node (lf 14966841503) (lf 1564735) (lf 128658095751330) (lf 3375473)) (node (lf 8560118009301034123428) (lf 954875284611965060) (lf 110016824868412175078228012) (lf 10201653272)))) (node (node (node (node (lf 1597575) (lf 1106022) (lf 1597575) (lf 1597575)) (lf 837765199746654370) (lf 1044945627757707400) (lf 132507192090831)) (node (node (lf 1187977) (lf 138549740404776) (lf 1187977) (lf 1187977)) (lf 31339638464533) (lf 1728659) (lf 3416479)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 139103322218709) (lf 3506497)) (node (lf 11476967587) (lf 12819292335) (lf 62129454227529) (lf 3473789))) (node (node (node (lf 188423) (lf 12886089792) (lf 188423) (lf 188423)) (lf 15906250925) (lf 1053962173398221003) (lf 132507192074449)) (node (node (lf 46731190509587) (lf 109963377180726) (lf 46731190509587) (lf 46731190509587)) (lf 105015642742935) (lf 120960574849172) (lf 3211535)) (node (node (lf 6241624093) (lf 16643981412) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 1843423) (lf 3424597)) (node (lf 99517145063587) (lf 869298094524989600) (lf 61030211084363) (lf 12214255621))) (node (node (node (lf 368657) (lf 16643981329) (lf 368657) (lf 368657)) (lf 12819226795) (lf 1695823) (lf 2040040)) (node (node (lf 6641530511650192507012) (lf 12483084346) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638497305) (lf 53332287234073) (lf 3440925)) (node (lf 6375596055) (lf 139100906021037) (lf 12986944728738600517664) (lf 3424613)) (node (lf 819750800901554310) (lf 55530505183301) (lf 62129722712141) (lf 835589))) (node (node (node (lf 9961593105864873607174) (lf 131951596797976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 62128917192781) (lf 16980345020)) (node (node (lf 84626873552489231146975240) (lf 119860189937736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614297241) (lf 68725987057755) (lf 3309873)) (node (lf 35736342732825) (lf 35738356211759) (lf 1603338648727093284) (lf 3482023)) (node (lf 8560118009301034107016) (lf 13893165251) (lf 139104127639757) (lf 12080701492)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 58829979623499) (lf 16040943823)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 1387139475112755220) (lf 48933972254741) (lf 3547567)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 139103053717709) (lf 3227973)) (node (lf 15235113123) (lf 11806208975238779568176) (lf 66528037642313) (lf 1105925))) (node (node (node (lf 1368199) (lf 14228267092) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 6241787981) (lf 1085498367650955440)) (node (node (lf 46732801155093) (lf 12214632502) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552431766) (lf 14899888326) (lf 3326223)) (node (node (lf 12684861595) (lf 16643981414) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 14967070927) (lf 3359067)) (node (lf 810742502000967812) (lf 13624713411) (lf 131407546245291) (lf 12885426181))) (node (node (node (lf 1417361) (lf 92369177608216) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 7449731147) (lf 16712007864)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023593) (lf 52233044189259) (lf 3391779)) (node (lf 10805829783) (lf 139101174472885) (lf 123709958095056) (lf 3424615)) (node (lf 89464347826477860678582280) (lf 97926681079912863791333380) (lf 68726792478797) (lf 16643981317))) (node (node (node (lf 1302663) (lf 100066832859176) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 132506252353743) (lf 1949886)) (node (node (lf 84628054252200188107194376) (lf 128656283091016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 51133398294557) (lf 3473717)) (node (lf 106113677910169) (lf 106115691405487) (lf 13208364209916567142438) (lf 3408249)) (node (lf 58827831894059) (lf 99135754527523827993837576) (lf 1080994218401956012) (lf 12483354682)))) (node (node (node (node (lf 303109) (lf 11275477032) (lf 303109) (lf 303109)) (lf 7315365933) (lf 12175328513094859710530) (lf 62129856946257)) (node (node (lf 10403111059) (lf 12080414772) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 1531274456545656852) (lf 3227913)) (node (node (lf 837756402579759250) (lf 15033221216) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 9298167940976811344028) (lf 3457353)) (node (lf 55528088969251) (lf 11806208974138999439392) (lf 136905372803273) (lf 1089553))) (node (node (node (lf 79790579942186610048679940) (lf 15033573472) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243499) (lf 13758980293) (lf 1728691)) (node (node (lf 99516071190675) (lf 136351656640566) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813353) (lf 122059885166742) (lf 3326229)) (node (node (lf 14832378013) (lf 138554169589866) (lf 14832378013) (lf 14832378013)) (lf 95509714830349899919622172) (lf 1826975) (lf 3408225)) (node (lf 56628540153895) (lf 14161633475) (lf 1071986469458690250) (lf 14227767301))) (node (node (node (lf 1679493) (lf 105563317338136) (lf 1679493) (lf 1679493)) (lf 35737416605737) (lf 13893198023) (lf 208915598770236)) (node (node (lf 10671562903) (lf 123158187999296) (lf 10671562903) (lf 10671562903)) (lf 101717107974313) (lf 121510733439131) (lf 3424553)) (node (lf 12819095707) (lf 139100905971869) (lf 123709957996704) (lf 3457387)) (node (lf 128105521160359) (lf 117111747322053) (lf 68727060930637) (lf 1187847))) (node (node (node (lf 1695903) (lf 116559507521576) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 720660063086346376) (lf 119860995244116) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184537) (lf 68725987057741) (lf 3391803)) (node (lf 7084274890716363292816) (lf 12953575607) (lf 57731273498697) (lf 3506553)) (node (lf 129204361732267) (lf 128106595147973) (lf 62129856929895) (lf 14228185172))))) (node (node (node (node (node (lf 1597573) (lf 819207) (lf 1597573) (lf 1597573)) (lf 129204361715875) (lf 1044949476249747652) (lf 61030076833871)) (node (node (lf 270353) (lf 128654135607336) (lf 270353) (lf 270353)) (lf 6863008549520194945170) (lf 14295916691) (lf 3260675)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 139103053766869) (lf 3408193)) (node (lf 2885984291) (lf 12819325111) (lf 66527500754985) (lf 3391869))) (node (node (node (lf 1613957) (lf 12482723857) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 129207314768067) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 120960574963860) (lf 3293453)) (node (node (lf 2214830107) (lf 835684) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 53332690034719) (lf 3342673)) (node (lf 55528894308389) (lf 869299194305118368) (lf 136355549880488) (lf 11275378728))) (node (node (node (lf 7379382255801213173892) (lf 15704662122) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 14832738501) (lf 2039929)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542185) (lf 48933972287513) (lf 3490073)) (node (lf 2214846491) (lf 103916399665325) (lf 53332555735073) (lf 3539297)) (node (lf 100617059360931) (lf 55530505150531) (lf 1941613) (lf 15033475168))) (node (node (node (lf 253969) (lf 10201366552) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 1712209) (lf 139104127525053)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 1810525) (lf 3457325)) (node (lf 1318945) (lf 35738356244535) (lf 59930162274341) (lf 3408241)) (node (lf 8560081976655523119240) (lf 1630279) (lf 139104396091627) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 1044949476249747592) (lf 132507192090799)) (node (node (lf 1319057) (lf 100067638165556) (lf 1319057) (lf 1319057)) (lf 33538661720085) (lf 14698569923) (lf 3449251)) (node (node (lf 50031738707987) (lf 14630551642) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276699) (lf 123709890928797) (lf 3522881)) (node (lf 15235063971) (lf 12819292319) (lf 62129454227497) (lf 3506557))) (node (node (node (lf 319495) (lf 13422362641) (lf 319495) (lf 319495)) (lf 12684992677) (lf 1679437) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552530086) (lf 14967005335) (lf 3244303)) (node (node (lf 85837127663781805736280084) (lf 16912449636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 15101321375) (lf 3473749)) (node (lf 99517413499043) (lf 1597507) (lf 1630363545496281162) (lf 12214902838))) (node (node (node (lf 630801) (lf 16644186232) (lf 630801) (lf 630801)) (lf 16040452267) (lf 5436465227) (lf 16712007864)) (node (node (lf 7822122132367603810436) (lf 128655343566906) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279119913) (lf 66526963769369) (lf 3490077)) (node (lf 6375858207) (lf 139100906021021) (lf 12986944728738600452128) (lf 3457381)) (node (lf 1384489) (lf 55531042054213) (lf 68726792478821) (lf 1089638))) (node (node (node (lf 1302673) (lf 136349643374616) (lf 1302673) (lf 1302673)) (lf 132504104607913) (lf 62128917192777) (lf 139104060407996)) (node (node (lf 84628054252200188107210772) (lf 123158724870216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703145) (lf 53332555816989) (lf 3375413)) (node (lf 53330676293661) (lf 35738356211743) (lf 13134568226422339960868) (lf 3506545)) (node (lf 1400875) (lf 927851487757353094) (lf 139104127639725) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 58829979639883) (lf 16040943791)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608667668) (lf 1531274456747122756) (lf 3383707)) (node (node (lf 102815008776339) (lf 136354072559706) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 139103053717661) (lf 3342661)) (node (lf 8338730055520019054755) (lf 11806208975238779568160) (lf 66528037642281) (lf 1089543))) (node (node (node (lf 1630343) (lf 14630469649) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 12214648886) (lf 46732801187861) (lf 46732801187861)) (lf 855784546461073558) (lf 14899888278) (lf 3178773)) (node (node (lf 14832345243) (lf 16912449638) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 1827035) (lf 3391835)) (node (lf 1368103) (lf 15235326147) (lf 130307900334251) (lf 12885991488))) (node (node (node (lf 1679505) (lf 98966247473176) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 14027448519) (lf 2072701)) (node (node (lf 10256632915856606773254) (lf 109964048269376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 66524816023577) (lf 1558297154291458122) (lf 3195173)) (node (lf 12819112095) (lf 139101174472877) (lf 1013431976714698912) (lf 3359083)) (node (lf 89464347826477860678565896) (lf 112713432342723) (lf 68727060930661) (lf 16644087928))) (node (node (node (lf 1433735) (lf 102265856147496) (lf 1433735) (lf 1433735)) (lf 12550840499) (lf 132506252353741) (lf 1818814)) (node (node (lf 88520954929301) (lf 131954818023496) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 53332555767885) (lf 3506485)) (node (lf 123708011454623) (lf 12953575611) (lf 1908841) (lf 3424633)) (node (lf 58827831861283) (lf 99135754527527676485877768) (lf 1135037413930401964) (lf 12886007872)))) (node (node (node (node (lf 565253) (lf 12080021521) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 129206509478091) (lf 62129856716849)) (node (node (lf 12013723795) (lf 12080431156) (lf 12013723795) (lf 12013723795)) (lf 846777897163571348) (lf 12544200349672429617172) (lf 3178765)) (node (node (lf 981871590655615122) (lf 128657893703776) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 9298167940976811278492) (lf 3162443)) (node (lf 55528357404707) (lf 106115691421881) (lf 136905372803241) (lf 1187973))) (node (node (node (lf 79791760533807327459983364) (lf 819217) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 14832738507) (lf 15168323762)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 31339772813337) (lf 53332287332425) (lf 3227927)) (node (node (lf 12684861589) (lf 136355548954736) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 1843297) (lf 3440993)) (node (lf 88858040197222780681601030) (lf 8338874188302428700867) (lf 1071986469458690218) (lf 14228168788))) (node (node (node (lf 1417373) (lf 109961363914776) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 16040714443) (lf 208915598639164)) (node (node (lf 12282175639) (lf 12885721152) (lf 12282175639) (lf 12282175639)) (lf 101717107974297) (lf 999920078253867210) (lf 3457321)) (node (lf 14966579355) (lf 7084401006900703232156) (lf 123709823778976) (lf 3309933)) (node (lf 128105521160357) (lf 918844288368394372) (lf 68727060930605) (lf 1105937))) (node (node (node (lf 1695919) (lf 119858042454056) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 8855446076609906966672) (lf 3187075)) (node (node (lf 828750302635278484) (lf 123159530176596) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614182553) (lf 68725987057693) (lf 3309885)) (node (lf 8264866511433774596240) (lf 12953575599) (lf 57731273498665) (lf 3539321)) (node (lf 102815948431523) (lf 110514274869385) (lf 62129856929871) (lf 14630469639))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251608e800300c9 0x251e2bd858b1265 0x251c49385811255 0x24d42bc893e8b03) (w 0x12a24a3c581125a 0x37c25c49498192 0x2536347878a9297 0x1ab4036494f8cb6)) (q (w 0x1a043c186ac92a3 0x23ba4a9c00100da 0xccc32e4955879e 0xc4a4acc5d712af) (w 0x1924adc277067e 0x1a7a2f6c5ef0bda 0x2576028867d0f02 0x158c00a495f8002))) (q (q (w 0x109c2e149618ac2 0x19f400044278ac2 0x1a0e34186a08cfb 0x1ab635686a180a2) (w 0x1714119844100c9 0xa1400a49638b7e 0xd3c2f649658506 0x40d4895c92cf)) (q (w 0x1a34395849892bb 0x25ae348874e92d3 0x19ea4b6c1430625 0x226a4b7c38b0a7a) (w 0x19ca4b8c865016a 0xe2404049738c22 0x110433449758716 0x25e62fe891c92ef)))) (q (q (q (w 0x1d5a4bdc2550101 0x25f63c287578f26 0x16c24bfc5cf0b5d 0x82c2e249818b92) (w 0x25ee231897a9307 0x12da0fcc23703f1 0x10fc4bb49858902 0x10fc22585c292ef)) (q (w 0x15b24c3c1430a3e 0xca41484989879e 0x9d417082b29317 0x263e24084b8931b) (w 0x7c00e856d0f91 0xbc414a87a89323 0x265632087cc9327 0x1bea4cbc2e70ca1))) (q (q (w 0x1dcc36c46978d2e 0x1bee276865e8db3 0x1bd24ccc5370979 0xbd4329499b92d6) (w 0x267e3c4872a933b 0x1cc44d0c7450ded 0x269624d89a3852a 0x269e3a7876d0e5d)) (q (w 0x1a4c39849a98936 0x9d416e82b29357 0x1e243788294935b 0x26c61ab8064935f) (w 0x26ce29e86130101 0x1be24dac5370ced 0x14b425b46f98d2a 0xad24dcc481136f))))) (q (q (q (q (w 0x26f617189bb86fa 0x26fe13a82db0561 0xfba4e0c6450f99 0x122c22b864d0802) (w 0x14b42ae84b70976 0x27163c487869387 0xad24e3c5150cd1 0x13e424f49c985c6)) (q (w 0x273634886de9397 0x197a4e7c6f503a6 0xb8415849d18646 0x74c3d249d384ea) (w 0x275e13e82b093ab 0x15aa4ecc34b0625 0xc4a4edc5d70af2 0x26e43e249dd84ee))) (q (q (w 0x132426787bd13bf 0x278e2d1899c93c3 0x1f342d181bd0f49 0x1ddc3bc870893cb) (w 0x1b2e3c086ca93cf 0x19324f4c68f0eed 0x1d1436349eb8b3a 0x1924f6c77d0d8f)) (q (w 0x1e243a549ef8be6 0x27964f2864c93e3 0x1bc24c9c9930ca1 0x6c4c949f38f12) (w 0xbc43284993803a 0x15dc2d189d493eb 0x1c1a4eac01d0032 0xb8432849f793e6)))) (q (q (q (w 0x27ee347873e93f3 0x2024fec72d0aa6 0x26cc33b49ff84a2 0x27cc36049b38cea) (w 0x278606989e09403 0x1b6a501c3290df5 0x9840eb856d13e2 0x1e943da87d10f92)) (q (w 0xbac17385770b3a 0x7400c86510c9a 0xe1c18947a5803e 0xdcc4eb47d184fa) (w 0x28164a6872c93af 0x26fa503c94d0de5 0x17c44f749bf86fa 0x2826503865e93df))) (q (q (w 0x282e26687a50f71 0x12a4252850f0199 0x14ac1f780110766 0x1ef424089850972) (w 0x5c3d287b9098e 0x1f144fc80e70f2a 0x1de436e4a0b9416 0x270450587ac8dbb)) (q (w 0x1b82074c0e901a6 0x27843ea46e18d2a 0xd5433640e981d2 0x27861d983ee9383) (w 0x1eb2505c2e10ca5 0x1ee43d289d513ca 0x6436f871d07ea 0x120425c83e7003e)))))) (q (q (q (q (q (w 0x277a36fc64d0aee 0x1a4436280f502e2 0x1b1600d80190dbe 0x13e418d866d0fb1) (w 0x1c2424f839709ce 0x1b0c346868f0e56 0x640b880f50d82 0x270a347c01f0036)) (q (w 0x19dc339897b02ae 0x1e6c3ca852d0976 0x275434787c493ab 0xc4a347c6c50f7a) (w 0x26d43e049df8636 0x1a34395849f09d2 0x1f140b880f50d82 0x1ef4347836513aa))) (q (q (w 0x7c00d80190d8a 0x264a347c0e901a6 0x1b1636f86910dea 0x6c36289a50f79) (w 0x27d43d4801f003a 0x3a4069868f0f6a 0x1cac3c4873c81d3 0x1b164fe849e8d1f)) (q (w 0x3a436fc2b90ca1 0x264e237855081d3 0x1ad24d2c3290615 0x272a345c06d0d16) (w 0x1f5235ac01f0036 0x2642074c0e9132a 0x9840eb49918aee 0x272e17b8650932b)))) (q (q (q (w 0x1d3c34886f50529 0x275630586728d23 0x14ac4f2c3eb0975 0x1c763b6871c93fb) (w 0xaca506c63d0561 0x7040f44a0f8386 0x284e1be86769423 0x28561bf86130cf1)) (q (w 0x285e2be857f10f5 0x285c47985931109 0x23dc2c988889433 0x17dc31b4a1b9256) (w 0x287602a80570126 0x287e01980370979 0x23c049855d1079 0x16642c688829443))) (q (q (w 0x21ec2c788f09447 0xf8a43dca1b1446 0x144c2fb4a1b888e 0x25ea2fbc44b00ca) (w 0x288e33986770702 0x26c2512c2e3055d 0x27c07249b186b2 0x19ac28b89ee813f)) (q (w 0x17c44e34a278cda 0x13824e3ca271362 0x1e0438f4a298906 0x69c16682948e3f) (w 0x266c2b54a2b816a 0x257a515c1a71456 0x42c0878419082a 0x7cc0fb84d909ae))))) (q (q (q (q (w 0x28be4d38496945b 0x28ce1e78a318ad2 0x253e2b4894f0e99 0x197a51ac0b50525) (w 0x173c32d4a378666 0x19f633f867c9473 0x15a233fc9a90ad1 0x19044224a3b879e)) (q (w 0x28fe05a8498947b 0x213a520c3770751 0x69c4c44a43947a 0x1a7e34f8050948b) (w 0x213a523c31d072d 0x2c41494a498c82 0x29362cf8a489497 0x293e0b5836f0735))) (q (q (w 0x86e10d82150739 0x1a02356c6ad00d9 0x173c32e46818f06 0x17441e8856894a3) (w 0x294e27d84988ba3 0x18a252ac6451089 0x11bc3114a5788de 0xb8413a829c94b3)) (q (w 0x25364a6874c94b7 0x1c3a52eca050cc5 0x159431f46958d2a 0x297e21584e48e1f) (w 0x125a4c9c1711325 0x9843124a61879e 0x182c2f3863294c7 0xe42532c0930122)))) (q (q (q (w 0x1c4037834b13f2 0x1532533c651073e 0x69c4204a6982e2 0x29b613081d494d7) (w 0x1dda537c1a70ad9 0x15ec420477793f6 0xeec1db840a93f7 0x3c008856494e3)) (q (w 0x295c349876e94e7 0x29d606f81028d27 0x29de06f82e50205 0xfce31483f3092d) (w 0x69c148899b1311 0x1d563bc875494f3 0x29ee25f846f0a95 0x29a253ec0b50529))) (q (q (w 0x14dc28d4a698986 0x29fe02b80530a5a 0x12e431f83bb07dd 0x1cc3f082ab0552) (w 0x2a060d3856a8553 0x83a541c3c10951 0x29cc08f8319032a 0xb9c1af827d0c7e)) (q (w 0x2094427865113f2 0x19c442286450c82 0x154029866b0c66 0x24c048807100de) (w 0x19c653285370902 0xaa4532c6451049 0x18ac2ce8675108a 0x29fc32884810c9a))))))) (q (q (q (q (q (q (w 0x37c4c742a99486 0x29fc154867094e7 0x15c29685370a3e 0x17ec33a42a980a6) (w 0x29fe1b286250ce3 0x2a0a349c6930e85 0x171c3354a83814e 0x9f41884a858636)) (q (w 0xc7433588290b6a 0x1d2c2b545b58636 0x19ac34681a70b8e 0xe6c1af87071082) (w 0x1540298365070e 0x15dc15c89f91042 0x2074173882d0c9a 0xa423a5c65105d6))) (q (q (w 0x1c1c34686f114d6 0x19d430c85b5073a 0x20740b882610e96 0xae417382eb105a) (w 0x1c44fc86511042 0x212c296883d00e6 0x16d652a88251486 0x37c08182ed1485)) (q (w 0x295441285b51032 0x14b429b851f0552 0x23c046805700a6 0x37c17681028553) (w 0x1bc6047808d0b6b 0x197c3a5c9c50e79 0x1be41484a6b8a9a 0x1e1c32d4a878f22)))) (q (q (q (w 0x182c319468d8d1a 0x24450e4787908e 0x2a26194865e943b 0x2a2e048808f0759) (w 0x23c1be82e70755 0xbc45454a8d8122 0x2a3e0cc856a9517 0x1f843cf89610c31)) (q (w 0x46c31f807300e2 0x25f42d844dd89ba 0x25f62e4856a92c3 0x2092548c6f30525) (w 0x172c32d4a5594aa 0x1d0e3a287429527 0x5c42a687770c95 0x1abe357806c8eef))) (q (q (w 0x1cc639889a10525 0x12d24d0c7750c95 0x1db43b54a958902 0x2a66268864a952f) (w 0x14c02b855d0a3d 0x2a6e1548093011e 0x1c2a54eca2d0b61 0x1d042a94a9f952e)) (q (w 0x1dac0b884cd0eda 0xbfc311882d1032 0x20c42d4846f05f6 0x2992550c84b0aee) (w 0x2a044108aa393f2 0x168c40e85770e9a 0x2a9e5468a64954b 0x1da43128261105a))))) (q (q (q (q (w 0x168c40e8aa50ef2 0x15dc32888411542 0x2a86422884b0c9a 0x299c1af838714c9) (w 0x171c552c66b073e 0x17ec02a80531542 0x19cc33b8651108a 0x18ac55288449543)) (q (w 0x194432686731542 0x15402984e70cee 0x2a6c286883d0552 0x2a861a583909537) (w 0x146a54dca9b1485 0x14c02b8a9b0aba 0x2a6e1548093011e 0x472552c5d71475))) (q (q (w 0x2aa603780530142 0x297e008809d14bd 0x29ba38dc7790e35 0x1de43a688410afe) (w 0x28dc254878b0782 0xbac41080cd103a 0x2114029879f05c2 0x28f44fc884e94df)) (q (w 0xff453786529557 0x33425483b307be 0x384546882d1556 0x14844c284b50de2) (w 0x14c3cf805709ce 0x213c54d84890552 0x2a42290c853147a 0x2882378c78b0ef2)))) (q (q (q (w 0xaa42908a218a7e 0x16ee2dd84e48a43 0x19ea290c52114a9 0x16cc31f4a558722) (w 0x39404f866b14be 0x297e15582fd073e 0x1b0a537c3b909c9 0x16e427246c38ef2)) (q (w 0xfbc2ce84dd0c32 0x12d4326863b0776 0x1f843398a5f0722 0xaac037805700e6) (w 0x19dc24484b70ca2 0x28f44278a9b0552 0x259226ec0710a42 0x137431f830f14de))) (q (q (w 0x194452f82ab0722 0x12dc25a86770ce6 0x1e7c3f0807300ae 0x1224154807100de) (w 0x28f442785211536 0x13763bc874c861f 0x18fa290c94d0ad5 0x1a343b345b984fa)) (q (w 0x1de4396468d8c46 0x196c50284968e5b 0xada3a6c5d7079e 0x15e42b4496584fa) (w 0x29be130862894bf 0x15b2548c387056d 0x12aa555c497134e 0xa42556c023004e)))))) (q (q (q (q (q (w 0x1e043554aaf9336 0x2ac632288ae8d57 0x2a02559c481094d 0x19da55ac1a7155e) (w 0x2ae61c78ab78a7a 0x25d60408975156d 0x209440e82bb1569 0x18d41c385770b3e)) (q (w 0x210404980910cea 0x2aee315864c956f 0xd2c4168821156e 0xc6c33485c7068a) (w 0x19b255bc30f0cda 0x2092533c30f14ce 0xd7c5468ab5057a 0x167c40e8a671042))) (q (q (w 0x2aec33a86350aee 0x21042e3831b156e 0x24c18786690cda 0x299e02980550122) (w 0x19433484450c65 0xe84040879913de 0xe861bf835706b2 0x18bc23d84450cd1)) (q (w 0x21d432288848c5f 0xb1c15e88aa951b 0x22d255bca8d156a 0x2adc55ec9270c8a) (w 0x91c31985c7157f 0x1ff2560c31b0722 0x1fa41638a79131e 0x1fdc3fc88091587)))) (q (q (q (w 0xe340408033006e 0x16742cf862f1582 0xe84296831b0aee 0x19d4339853b0a7a) (w 0x17c423d43a194ce 0x1932318c6310c6a 0x1cc424b43a18742 0x2b1632289269583)) (q (w 0x19a2563c59f0c99 0x194255dc3a11576 0x2aaa564c677073e 0x2b2e0d38aab879e) (w 0x16243fe84bf1012 0x1fe440287e9138e 0x14f40408799101a 0x299c1af8ac90a5a))) (q (q (w 0xe8430986110512 0x2aec0a184e7158e 0x1fdc56187f88f33 0x146a4e3c033006e) (w 0x55c0b089c3130a 0x270e040853d0cee 0x20344048a17138d 0x1e6403183571386)) (q (w 0xe8430886130636 0x2aec0a18ac714ce 0x12f41dc842a86af 0x2040ae816109ca) (w 0x12242848677143e 0x299c55d83570a6e 0xe8430986110c16 0x237c18e8abe86af))))) (q (q (q (q (w 0x12fc53043a19196 0x231446188c90857 0x237421588d68a13 0x1cbc284831d11b2) (w 0x69c2b5874f0eda 0x12a2284ca8d156e 0x289c3a7c023004e 0x14241d047998902)) (q (w 0x2aaa1d0c37f071a 0x20143fe81a7097e 0x2043fc87e91012 0x14ec29e87990742) (w 0x18ac33986750a5a 0x299c32685770b3e 0x19ac2e3866d09ce 0x18d21abc9eb06ae))) (q (q (w 0x1fc21d0c2690c26 0x18ae40685098c8a 0x25ca4e1cab11205 0x18ac4ba49c78a76) (w 0x184c1c486748c57 0xd41c38964942f 0x285c4ba862b0066 0xd5e4e38a6706ae)) (q (w 0x125a315c03513fd 0x12da395c7890e56 0x1eba4b2c53d02c2 0x27fe3e789758c8a) (w 0x259424583ef0975 0x20429e816113d6 0x223a4b2c9c714ce 0x28c250fc89f0c8a)))) (q (q (q (w 0x29861e78a31897e 0x19b451384e7115e 0x22b445989ef06ba 0x15dc322888f0f5e) (w 0x2af431786330b8e 0xe34339852d0c62 0xd5c4b28613048e 0x2aae53389eb138e)) (q (w 0x289c2738a611205 0x23cc4f7835d0cda 0x2aac3e7889f123a 0x15dc1c68357157a) (w 0x18c431786330b8e 0x19cc29689c713d6 0x2594123861314ce 0x18be4e38a671366))) (q (q (w 0x1422318c59f1339 0xd41ab87ed131a 0xd5e317880d0066 0x238a284c3551541) (w 0x33a317c8cf0646 0x2596150829d027e 0x17f42c185cb0c45 0xbb432849b388de)) (q (w 0x184031835e944f 0x1444289806494c3 0x145c28a806494cf 0x5840b289849543) (w 0x4d44bb80649557 0x19b451484df0466 0x17d2514c4830a0e 0x298a55bc06100be)))))))) (q (q (q (q (q (q (q (w 0x1aac3744abb8b1e 0x258a55fc26300da 0x2b0e18c8311026a 0x1974564c9c50ecd) (w 0x18d2567c625159b 0x58c0404ad188f2 0x2b4e33a867708ca 0x12d256ac425077d)) (q (w 0x168c32a4ad787da 0xabc0e28ad295b3 0x20d417189d704fa 0x175c5674ad38ffa) (w 0x54c098817e95b7 0x2b7e29b867a95bb 0x12e2570c3e90969 0x82c1884ae387d2))) (q (q (w 0x2b9e321890895cb 0xc42574c4ed0cb5 0x19aa0c9c1930322 0x1dcc38a4aeb868a) (w 0x14434186ea8e2b 0x13b4549468384c6 0x1a06340800095db 0x1942566cacd0c45)) (q (w 0x167c3274aef85f6 0x1dac3b6874095e3 0x2bce27688fc8ed7 0x1a9a57ac5cb0cb9) (w 0xa4a353c0510e72 0x197a57bc0b10676 0x2b9a57cc4ff0676 0x2b4e56988af15de)))) (q (q (q (w 0x83a573c52d0ced 0x1aac0364afb844e 0x17a42f580648d57 0x17ae3c487588bd3) (w 0x240a379c7790de5 0x10c08247598c8a 0x1d763b6875c8ef3 0x2bf623284590c69)) (q (w 0x40a569c37715a5 0x18c1b14aff8086 0x5c416483969603 0x2b760478adc9607) (w 0x6d20d9c0250365 0x9c1f24025804a 0xf7e01383de836b 0x7221f1c02707c5))) (q (q (w 0xd40e641c9806a 0x6060478180839b 0x72a139c09104e5 0xcc07241cb806a) (w 0xf9601b897a81cb 0x7e20bfc08f02fd 0xc402341f98422 0x1160188044808f)) (q (w 0x5f20c1c08f0305 0x244138417d811e 0x34601180d08423 0x332067c023019d) (w 0x24c23e40cd8046 0x11f6049847e84e3 0x12223dc09308f5 0x9c1f040498062))))) (q (q (q (q (w 0xfbe01b83ee87c3 0x286a04fc033013d 0xdc4f04027804e 0x2e600d80b888ff) (w 0x11c2020c0190081 0x6401e44718116 0xfe00c803e807b 0xf521e9c01f07a5)) (q (w 0xbc0df43d5803e 0x35e01680d6837f 0x98a0d5c01d0355 0x6c05d42638112) (w 0x5ce04381728177 0x2a02132c08904c9 0x9dc4ec497b8afe 0x278617f8ad893b3))) (q (q (w 0x2a9250dc0371445 0x15f45194a238b06 0x29e62c98a789467 0x24c1c5631305) (w 0x1a1c00046858d0a 0x634480008d0f 0x142344c6a500a1 0x1aa402846a38d46)) (q (w 0x1a96358806c80a3 0x4ba036c6b300d9 0x1b3c09746a98d9a 0x5463688150825f) (w 0x87a0c4c6d50311 0x4ba10fc76d0dce 0x1c44364412f8e8a 0x1ace3c987348d63)))) (q (q (q (w 0x1bf20a8c79302a1 0x1e2439b46c98f12 0x6263c481888d9b 0x1b5a367c7810dc5) (w 0x1e0c37246d18f06 0x1b5e3c187208dab 0x1ae234ec7730d39 0x1dcc35f46b98ee6)) (q (w 0x1a163b986848d7f 0x1a22343c7610d0d 0x1d8435246898ec2 0x1b639c806c8d4b) (w 0x235ec7030d79 0x1c0c02840018e06 0xce019801480a3 0x5203cc0790029))) (q (q (w 0xa400a46e38f2a 0xc601880148053 0x5201ac0350029 0x1d400a4037806e) (w 0x1de03b801480eb 0x52372c7df0029 0x200400a46e78fc2 0x1c0e3fa80148dfb)) (q (w 0x52388c7e90029 0x203400a47219012 0x1cde3f280148e6b 0x5239cc7ed0029) (w 0x204c00a47458ff2 0x1db640280148ec3 0x523b9c8150029 0x1fdc00a47818fe2)))))) (q (q (q (q (q (w 0x1e263fe80148f07 0x20200ac80f0029 0x2c04040098012 0x3600680808017) (w 0xf2020c02b0081 0xac01f403d8056 0x1060428040807f 0xfa01ec0850079)) (q (w 0x84023403f810a 0x1160108044808f 0x1b8a024c0210091 0x1e5c0144017802e) (w 0xc601080308053 0x1b9a040c79d0dc9 0x1f0c37e46e38f3e 0x1b9e3d987028dcb))) (q (q (w 0x1c8237ec7a70e21 0x1f3c39a47038f96 0x1c863d187368e23 0x1d1239ac7ab0e71) (w 0x1f5c3b047378f76 0x1d163e3876c8e73 0x1e023b0c7db0ee5 0x1edc3c1476d8f5e)) (q (w 0x1e063df87888ee7 0x2ad200ac7d30029 0x1dac31447838afe 0x6942b5476b8a9e) (w 0x5c4169839c8f13 0x16f411385c48f27 0xd9c16083948f2b 0xb1c0d382908f2f)))) (q (q (q (w 0x1f0e1ef84a48f3b 0xa8414f822f0365 0x22d41768866845f 0x1f7e2bc88848fb7) (w 0x223a3f0c1a71315 0x17e23f2c85705da 0xad23cac5bd0f2a 0x1fa61438033006a)) (q (w 0x1f843f6ca070cb9 0x1e523f8c3290bae 0xac21edc3b507b6 0x121c31f47f581c2) (w 0x50425247f784f6 0x175c49447f98952 0xb0442c47fd8b96 0xb0c42a480185a6))) (q (q (w 0x122400c80110ea 0x9e40d94049811a 0x24b2402c29f054a 0x247a404c58f0b2e) (w 0xf64204480d92f2 0x21bc26688f8901f 0x133c42f48139246 0x1344432481591de)) (q (w 0x132e40988150996 0x1214409c5610c7d 0x158c13c863e902b 0x24e42e7892a92f3) (w 0x173c2b447fd8ffa 0x2ad60af811c954b 0x244a582c5fd0b5d 0x2152583c91f09da))))) (q (q (q (q (w 0x153a584c86d14de 0x26cc42f4b0b82e2 0x12e2586c86d10d2 0x1dda587c0370066) (w 0x94c0cb4b118b22 0x5640bf4b13849e 0x2c5e0af811e962b 0x2c6645c85cf1169)) (q (w 0x2c6e23684690d59 0x103a561c20b1585 0x3222cc45908c2 0x245a58ec53b0a7a) (w 0x170258fc92309da 0xc743ce41fd83fa 0x2c8e1e884969643 0xd642f644f789ee))) (q (q (w 0x87a592c6690cda 0x1d5c54e421f8ba6 0xbf43284a9d8d66 0x2400586e4964f) (w 0x19aa41cc839001a 0x145c28a85ed1362 0x15dc2b549b1964a 0x9740f9821e9653)) (q (w 0x1aea10fc1a5063e 0x24ea05dc0bb0d0e 0x9763eb884f1362 0x1a1e13082c70729) (w 0x125a595c1430a35 0x11bc47a4b2d8d1e 0x9843c94b2f9272 0x2cce0d182909663)))) (q (q (q (w 0x37c1584325864a 0x2cde1308394966b 0x2ce60dd81b912a5 0x120459dc0df096d) (w 0x15b45418294967b 0x1ab2541c9f113e6 0x28fa59fc8431016 0x13342a54b418986)) (q (w 0x164c4c44b4388de 0x2d44d18b40968b 0x2d261e7892c968f 0x2d2e2418507094d) (w 0x25dc271809b1569 0x28a45a5813f00ca 0x19a41198483155a 0x19aa271c5070cda))) (q (q (w 0x69c2b74a298bda 0x17642368622955b 0x2d2e01d83f8956b 0x2d3600680090069) (w 0xa4a5a7c0b70525 0x2d4605a8b0313ee 0x2d45a9cb270f45 0x21404481d696ab)) (q (w 0x1cc6398849896af 0x215a5acc31d16a1 0xc6c3364b5b82e2 0x2cc07a4b5d89ce) (w 0x2d86057849896bf 0xc945b1c19b12bd 0x37c0804b658522 0x6407480f096cf))))))) (q (q (q (q (q (q (w 0x253432e40e98036 0x2dae3a1854c96d3 0x2c39c4b6d8f1e 0x2dc600586fc96df) (w 0x2bca5b9c57f0ad9 0x2c39a4af389f2 0x2dd64108009001a 0x2dde1918171072d)) (q (w 0x1e2221dc43b08f5 0xc9c525447b8bc6 0x37c5068b3a864f 0x292e0d3883e941b) (w 0x3325bcc6c90e0d 0xaba5bdc1330136 0x2cec4344b7d838e 0x74c0d3880696ff))) (q (q (w 0x1532015c02b005e 0x1b4a0e9c551086a 0x220a0b9c1730d4a 0x42c26c44358b16) (w 0x1b4e2b1863e8d4b 0x17343114b8184fe 0xc74581446b88d6 0x1a9627786a48b9b)) (q (w 0x2e0e1d983fd07bd 0x1a1a5c2c45708f9 0xc943504687863a 0x1cea5c3c2cd064e) (w 0xb245ac4b898d66 0x2c6e0458b1a9717 0x2a225c6c2cd1469 0x12042524b8f940e)))) (q (q (q (w 0x152c0a585529723 0x2e4e34a87468297 0x2a225cac69d0d45 0x10f41ef4b9796da) (w 0x5c41cd443d876a 0x177c32e4b9985a6 0x9fc5be4b9b8656 0x13fc196865e96fb)) (q (w 0x13f42ee865a973b 0x2e6e5cd8b9d0d3e 0x239a59bc31d166d 0x125a5cec2cf058e) (w 0x17242b444f189e2 0xf442ec8aac973f 0x29de0bd8a76955b 0x157a5d0c50d1565))) (q (q (w 0x288404780930552 0x288626e856a8553 0x189a525ca4b16ad 0x25f25d1c08b0112) (w 0x142c1ef497d834e 0x25f62c7897c974b 0x28d25d3c23306bd 0x1acc26b4a358592)) (q (w 0x175c4964ba98f0a 0x2eb62eb86229757 0x24ba5d7c99b16e5 0x118423f4bb1879e) (w 0xca5dac4b91767 0xa4a5dbc00b001a 0x53c4a84bb98152 0x2eee0ad80e4829f))))) (q (q (q (q (w 0x2ef619484f30e61 0x19725dfc2e1055d 0x257219cc3390bc6 0x243a2495d8342) (w 0xf4a3a2c83d0016 0xe1c18843d38862 0x2f0e0ac817c9783 0x2f1619b816d0739)) (q (w 0x2aec5e3c9f10ecd 0x2f2e0d38a209793 0x2f3613085970c4d 0x277418b824d15f5) (w 0xc4c112831895f7 0x2f462748b40979f 0x1925e9c3650625 0x19a41a6834f0892))) (q (q (w 0x138e27185070cda 0x2f561ad835d00c9 0xbdc5ebc0c9053d 0x2f6e0d4856a97b3) (w 0x2f762f183350cc9 0xa1a5efc63d0e9d 0x140018355068a 0xf441e4895e97c3)) (q (w 0x1bf453c87ba97c7 0x14001859f0b3a 0xddc33b4be5800e 0x2fa6347854c97cf) (w 0x104251fc171147e 0x6025c2c40d170a 0x556082810102aa 0x16413e82e706bd)))) (q (q (q (w 0xe5214cc29900b6 0x163c1308a210e12 0xf3c33f4beb834e 0x2fbe130879697db) (w 0xa4a5f8c78b0cb9 0x2eec25b47ed8fda 0x1b943e3852909c2 0x127c27384f309f2)) (q (w 0xbfc1758721098e 0x18f400380050006 0x2d9a294cbdf0f7e 0x1c423e3c0230042) (w 0x1e9c2cf80151446 0x25ac37c8295034e 0xf3c24f872f0e66 0x2fce00380050006))) (q (q (w 0x1c844d580b50a51 0x16a451182ff0ea2 0xf3c1f8864d0e22 0x545ef87bf0f96) (w 0x2f9400380050006 0x1efc3e586df0c9a 0x1a442b7452997be 0x1bf45f981a70cb2)) (q (w 0x2d4c17d80b5098e 0x194429483330ee6 0x15dc00380050006 0x1f2c1e786df0c9a) (w 0xa52294cbdf0f7e 0xccc37c877316aa 0x175c2b587830ea6 0x1bf43888015034e)))))) (q (q (q (q (q (w 0x1cdc2d1859d0f96 0x19342bb86df0a52 0x1efc00380050006 0x6f40e8452997be) (w 0xbb43db87af04c2 0xa5405a87a316a6 0x2f7c3df86e10df2 0x9840e846598572)) (q (w 0x6f43db89cd1447 0xa443d78be10dea 0x171c335831b0532 0x69c32c875312f6) (w 0x1bf438880150572 0x168c2ce86510f96 0x1400385290ec2 0xfca14cc5770006))) (q (q (w 0x19b433584e70b8e 0x1d9c0eb82910636 0x27c44d586e10df2 0x98452287510ea6) (w 0x14a43b086fd034e 0x15dc0018005000e 0x1eec5ef87bf079e 0x19421f9c7b70532)) (q (w 0x2d7424f465985fe 0x1d4c4d586f90526 0xc6c56047af8ea2 0x171c334866b09ce) (w 0x2d426387af0ad2 0x1d841f986590e42 0xc00280070a52 0x2f7c3df83cf0aee)))) (q (q (q (w 0x1f4a1f9c2990f76 0x1d8436f83f306ae 0xc00280070a52 0x69c57787a687e7) (w 0x14a43b087af1312 0x15dc0018005000e 0x2d4c26380b5079e 0x1eec5ef87bf07e6)) (q (w 0x19343e586df0532 0x1eac13a89748533 0x1c4214cc7cf0532 0x14c44b943f38c8a) (w 0x1ce432087108a53 0x1c00282990f5f 0x19043e742998006 0x7141bc82b48f77))) (q (q (w 0x25d605a8bbc8fa7 0x1d3a522c5010cb5 0x69c5a2474f8902 0x19562ce86549583) (w 0x1cc25a2c59f0601 0xccc05a84f90986 0xaec1b38a4696a7 0x2d3e1988b4e948f)) (q (w 0xc625aac1a316c5 0x28da5aec2090712 0xf25b1c707138a 0x190439c403d972a) (w 0x2cce1978b3297bf 0x9845f0c46f0c4d 0x2fce279849897cb 0x1c325fac4f30cbd))))) (q (q (q (q (w 0x1144238470d96d6 0x11c62fe862488a3 0xada5b5c37d0ce9 0x27143834bf78392) (w 0x2fee1ca865d17f3 0x2ff61308333159d 0x19da5ffc2510391 0x19443eb4c018a46)) (q (w 0x300e15c87bb8f76 0x19d2602c7c713fd 0x5c40774c07870e 0x302e1b2867a9813) (w 0x2b9a606c74f0f01 0x94c33a4c0f86fa 0x304e07182b69823 0x1c002800317bd))) (q (q (w 0x1ec0718bf6982b 0x2fde4ff8299000a 0x1400182e717bd 0x305e3dd89ff000e) (w 0x1efc05a89df052d 0x3054176874f0e42 0x1f2c4ff8299034e 0xc37e87bb1806)) (q (w 0x2f7a14bc007000a 0x1eec4ff829985c2 0x277e0018007000a 0x12643b084e70cd1) (w 0x1c843df80b517e6 0x192c3eb82ed0e9e 0x1bdc4f989ab0eea 0x171c4ef8735052e)))) (q (q (q (w 0x15fc3dd8c0313fe 0x1437287cb0dfa 0x1645fb811f000e 0x266c4bd49df8006) (w 0xc37e87cb052e 0x1eaa14bc007000a 0x277c14b82998532 0x27fc02c8bf7023e)) (q (w 0xc00380050f76 0x1e0a14bc9ff070e 0xd9433b49df863a 0xc4ef829897ef) (w 0x300c4ff8007000a 0x1f2c60b87b70f76 0x30663358760982b 0xd7c39087bf12ea))) (q (q (w 0xb84176874f0e6a 0x1400186410fae 0x27fc02d8059000e 0x1ecc60a85c70f66) (w 0x1eec60186e5052e 0x1400186fd182e 0x56c4a24297800e 0x139c29b84e1096e)) (q (w 0x1c843df80b50932 0x192c3eb82ed0e9e 0x1bdc4f989ab0eea 0x1402e80031642) (w 0x1e7c02d8059000e 0x1f2c2bf87bb1806 0x1edc3d9848913fe 0x1bf43dd8299182e))))))))) (q (q (q (q (q (q (q (q (w 0x27fc00380050006 0xe1c4da4059852e 0x16614b805913fe 0x1f2c02dc1a7135d) (w 0xa5e3c58a3680bb 0x1eec02c82eb17bd 0x1c002800313fe 0xf3c4d48ac080b3)) (q (w 0x162e2c5864a8533 0x262a02cc0590f9d 0x1c60646e5971e 0x306237ec003000a) (w 0x14001831b0666 0x3ac1ce4735800e 0x27ac00a826103ae 0x1a444bd85c70e6a))) (q (q (w 0x1742bf86db0e0e 0x131c05a87370e22 0xbb417387210f6e 0x27fc00380050006) (w 0x1f2c0d386fd00b2 0x131c3e387a280bb 0x17432840eb93fe 0x3ac56c873680bb)) (q (w 0xc02e87a705d6 0x1644ff8007000a 0x140018bdf0dfa 0x1e8a02ec7cf000e) (w 0x8c01082d116ce 0x1e9a010c2b913fe 0x3ac166873715b2 0x1d3c60287bf0e42)))) (q (q (q (w 0xae400380050006 0x16402e80210fae 0x1c842648c0c8043 0x1eec17082df0e72) (w 0xc02c80210f56 0xe4ff8007000a 0xac2002c2eb15e1 0x2d414c400781c6)) (q (w 0x8e0ce895e8043 0x1e240114059834a 0xf244ae40238ad6 0xccc332405d87a2) (w 0xa8c17a81b281d7 0x114c0a7419d853e 0xa6609b811e829f 0x19b2229c13d02fd))) (q (q (w 0x15aa348c355027a 0x8ac13946fd8bae 0x1cd622483de8457 0x1cde0a181370629) (w 0x17b23a7c00312cd 0xc4b145ed8006 0x19600180648f13 0x17da3cfc00313dd)) (q (w 0xc4b245f78006 0x17a600185e88f47 0x2a823d3c00314cd 0xc01b47ab8006) (w 0x1ece0018b0e806f 0x1e201ac0030069 0xc3f440798006 0xce00180328f6f))))) (q (q (q (q (w 0x1da03ac00300e9 0xc56140778006 0x1efe0018b248f77 0x26c23e3c0031699) (w 0xc51447cb8006 0x1f5e0018bb68f9f 0x138a3f4c00317a9 0x97c35640038006)) (q (w 0x25162fe88a089c7 0x25760b784fb0a99 0x2c00680090e41 0x32c08f47219032) (w 0x742b749638186 0x343b6456f803e 0x2596412800b0012 0x14f44b3c3810ced))) (q (q (w 0x26a626e856c9317 0x26be2f6835d0cd9 0x19b4334834f0f3d 0x4c6098811e8f3f) (w 0x26c6225814300c9 0x2c5a4f7c5c91475 0x18ec1888319026a 0x28a630b867a93ff)) (q (w 0x28ee14182850ed9 0x192345c68b0ec5 0xd2403247638466 0x4fc3b14a67868e) (w 0x170a3b1c2a1053a 0x2de41844aa18416 0xac23cbc3670f2e 0x16ba560c2b317fe)))) (q (q (q (w 0x9dc1884ac38b92 0xc8c4544b0f8696 0x2c9606484a6962f 0x20d25a6c3330fd9) (w 0xedc39a4b67894a 0x2de45a88b6696f3 0x207417f85a31032 0x1bc0398b7517d6)) (q (w 0x20f415c863900e2 0x21042e3831b0552 0x19d41cf882d06ca 0x15c32685f50b66) (w 0x194433480550c36 0x14221cfc30f0cda 0x16cc33a839f05c2 0x15c33686690bea))) (q (q (w 0xc3c038806f00aa 0x29921cfc61b0ca2 0xd8a284c84505c2 0x14c4228509154e) (w 0x1561cf865100aa 0x16ce048808f1481 0x1e342d989571059 0x69c414856b12d6)) (q (w 0xf7a4abc5d70fe2 0x20d42528a41876e 0x168c416881916a6 0x255c40e82fb05fe) (w 0x15dc187863900ae 0x20f432882b90c9a 0x1541cf88530552 0x142441040559082)))))) (q (q (q (q (q (w 0x1e1a02ac65100aa 0x24c04885c70b9e 0x13e425f8a32873f 0x214a3c3c39f0a13) (w 0x129441a878706ae 0x211442088311482 0x15c02a884b0b3a 0x20f4326830f0c72)) (q (w 0x2f1c2b440558552 0x1e1e23783cf0c46 0xe5a410c58d13dd 0x175c4a7495797f2) (w 0x20e4276883c929f 0x1bc03985370a5a 0x15452149ef80e2 0x2a9e1e7883080ab))) (q (q (w 0xc5a5a8c5cf0ad5 0xeec1f74b678236 0xa8404c87a2971f 0x2f56130839c976f) (w 0x98453fca7f0729 0x2fae191865c97bf 0x28455482830dc5 0xec16989948143)) (q (w 0x138e12d84e28dc7 0x3424cac2ed0ca5 0x14c08281030132 0x125a047c08f011a) (w 0x197a1e5c5010796 0xfba554c3370a06 0x62c0124bff8772 0x2efa601c1ed03d6)))) (q (q (q (w 0x120c41c4bbf84ea 0x2d4e1648b52980b 0x154a541c4811505 0xe7221bc439086e) (w 0x295a10cc219043a 0x2a5c0eb8b4b0ace 0x1cfc3a086dd0e36 0x5c4130846f0aa2)) (q (w 0x8762c9803b05a6 0x10e64cb8b2701c9 0x1f0a2b3c0110199 0xf7a3e1c011090e) (w 0x2d2e25684a7090a 0x28922c5c4cf0b15 0x19a44294a2586fa 0x18263458608981b))) (q (q (w 0x1a2e1e784f9129d 0x3056007818b0f45 0x1932551caa31089 0x1f0c06641dd83ba) (w 0x20c41e788351696 0x14c02b81e70b46 0x19440ee8091011a 0x15a440e819900a7)) (q (w 0x1cc5ba897b0ad6 0x2114073807100de 0x213c3348aa30b8e 0x21142bc830f147a) (w 0x1f0e17a865083bb 0xccc5dc8af912bd 0x1f74041879b0592 0x20723eec2a9107a))))) (q (q (q (q (w 0x2a8c5ba897b00a6 0x1c40378073061e 0x15a437e819901ce 0x77442985d70af2) (w 0x16cc4144053908a 0x21140298a4883bb 0x18d43058a1c80a7 0x15a2048c0930122)) (q (w 0x2442bb859d154e 0x212c4298a43073e 0x29222d9c83500a6 0x212c2d9884506ae) (w 0xf045c845b380a6 0x1bf62bb86358ad2 0x287618786690b8e 0x213c1e089fb0ad1))) (q (q (w 0x24c046864d0822 0xc3c33485c7108a 0x15f431a408d943a 0x19a42e3808d1062) (w 0x2362d98845061e 0x14c42586fd0121 0x214c42385cf0b66 0x19d2049c30f011a)) (q (w 0x8e4132463586ee 0x214a11cc397073a 0x14c425808d073e 0xd9c4ab865c84cb) (w 0x20a441283230586 0x20f40b8827704ea 0x29c25346fd8552 0x20961998a9b0fda)))) (q (q (q (w 0x1a541cb836515bd 0xccc30580eb0f22 0x2844f784e09053 0x1bcc4e287dd075e) (w 0x1bac11c87090e0e 0x139c27e84ff0d42 0xb2419988251052 0x2dd40d381a90342)) (q (w 0x1cc132863f0dfa 0x20c038806f0f36 0xaa441e817100aa 0x23442980930902) (w 0x20e029884b0b66 0x20b442289f51491 0x293440e40838106 0x2440418b75034e))) (q (q (w 0x2114038806f00e6 0x20e04680531096 0x214c1cf8b290121 0x14c425808d0106) (w 0x13b4602883480a7 0x1c4037807309f2 0x2992041c2a9107a 0x2074422865105d6)) (q (w 0x1cc5ba8291034e 0xc6c37c807100de 0x1d4c187866d0dbe 0x21140298641109e) (w 0x2114320884f1546 0x175c1cf884a811b 0x24c5b480528127 0x20b2050c08d10a6))))))) (q (q (q (q (q (q (w 0x15431f86fd1516 0xca40ee882c80ab 0x20c02a8b750666 0x1cc050831b0cb6) (w 0x213c3c6807100de 0x2114029896b0c82 0x14e04688530126 0x2fc202ac1c3055d)) (q (w 0x2662041c3331796 0x6340d9408d8912 0x171c0498c0c8143 0x272c40c4093861e) (w 0x20620eeca4300a6 0x99652180530cb2 0x2f7a1cfc6511485 0x288441687090ed2))) (q (q (w 0x163c1cf82b905fa 0x2064132881d034e 0x19b418d809300a6 0x7745ba8a43061e) (w 0x1cc038806f1096 0x1482132ca4306ae 0x207407581a70b1e 0x13e417e82ff105a)) (q (w 0xaa441e8835011e 0x2dd404980531032 0x1cc038806f03ba 0x994429884b1486) (w 0xae40538b4c811f 0x2c9c3288ab3105a 0xc3c0298819011e 0x99442980931486)))) (q (q (q (w 0x1c403781dd16ea 0xae414a405380e6 0x15c5a58651014e 0x1be40d3859d061e) (w 0x2074422897b0ea6 0x14c0488a430b3e 0x1bc0ee8b7504ca 0x15e049807300e2)) (q (w 0x20f402b85091069 0x20c442980930552 0x211413280910b3a 0x1972029ca4300a6) (w 0xccc54340578652 0x32417982a080df 0x1ce1918bee80e3 0x23e05a82bf0525))) (q (q (w 0x29f2048c3290fd9 0x332049c03b139e 0xb7c15940eb801e 0xaba0eec27501be) (w 0x10a2132c27d070e 0x120431f42a9877a 0xc3e15d829085e7 0xabc18d83650729)) (q (w 0xaba1cfc275053e 0x19b21dec2db06fa 0x1ac439944fd868a 0x14e029884089ff) (w 0x18aa284c00b0f8d 0x343b9452180a6 0x16ce029800b0012 0x29e2315c74d1159))))) (q (q (q (q (w 0x3438846df858e 0x1bae029800b0012 0x2ffa37ec09d1775 0x9f45e0474d88ba) (w 0xf4e1d883d28ee7 0x2a823cdc2e30fa5 0x22c0a747c78ac6 0x11ee2bf847a829f)) (q (w 0x2cca3e9c58f1559 0xb1c4ef47dd858e 0x1dde16b87769033 0xf6a40ec7cd167d) (w 0x21c0b943db876e 0xbe0178b3882e7 0x172412c4cf1621 0x7402c405d803a))) (q (q (w 0x1a2e2c6868a80b3 0x14723c3c58d0f0d 0x1fd228cc51900c2 0x174c5ed451d8502) (w 0x1dde26787768ba7 0x196a3fac2d51049 0xcc15b482595e6 0x2c0048965006a)) (q (w 0x20a6029853d163a 0x12da284c0530a11 0x94c284482d81c6 0x20d602181ec9063) (w 0xf8a41ec16107c9 0xf8e206840f0886 0x2c00680090ec1 0x95430c484180a6)))) (q (q (q (w 0x211e30b8674908b 0x14ec425c6150ce5 0x214e1c68846909f 0x266659089f7166d) (w 0x7224e7c1631061 0x277e17583190322 0x4024f7c13f06c5 0x6040c181390086)) (q (w 0x2d41648c088307 0x28760e282ae93f7 0x243251ec4c3147d 0x28fe57988ff09e6) (w 0x25164518945113d 0x290e02980090fad 0x14c33b883d0ce5 0x47604e811c907b))) (q (q (w 0x292646885d71195 0x22a2526c1610721 0x2a1e4668a658c8a 0x1a941968545025d) (w 0x7e420d810f015a 0x254436a86d70d02 0x84c23482371636 0x188c31283c9030e)) (q (w 0x173c4a785d10ad6 0x2a5c3c584dd0f1e 0x26044bf87850d66 0x13e451c878d0eba) (w 0x61e2c6894e815b 0xf3c25f8b2d14f5 0x106e2d08636865b 0x157231bc641113d)))))) (q (q (q (q (q (w 0x18dc45246d582f6 0x1b5e1f584b48c6f 0x13860b2815d09c1 0x472545c13902f9) (w 0x38415b411d82b6 0x4c212820e9537 0x2a8617d8af0884b 0x26be02989af0cd1)) (q (w 0x17042b1824d0419 0x343734aa38b7a 0x2a9e029800b0012 0x170c2de824f0419) (w 0x142c2878064841b 0x93c33d450b80a6 0x392287c3890622 0x12340674aad8132))) (q (q (w 0x2b7e55684b70902 0x23426f81370239 0x2dc2046c48909ca 0x28e208ec053001a) (w 0x50c1b04af189f2 0x299e0298a6695f3 0x12d425d848d01c9 0x2b9c339838b07ca)) (q (w 0x1572588c0530a5a 0x29340ab84bb0802 0x2b9c33982550722 0x111413844018a5a) (w 0xada138c5590aba 0x1ce22acc6751062 0x14f429d800b163a 0x173c519473980a6)))) (q (q (q (w 0x14f429d80089653 0x2dba39cc0530e72 0xa8a596c053001a 0x1fa43358b338462) (w 0xb245dc4b3980a6 0x2d2e1748b34967f 0x93c18c8135023d 0x12d42318a430a1e)) (q (w 0x14b407080e30cf6 0x2d36240827d1372 0x4f45eb863d094d 0x12a25b4c0c90276) (w 0xba453a4b6f8902 0xc440ae829894eb 0x14c3a74b71862e 0x17b602985ec8e9f))) (q (q (w 0x1923c4c0530f11 0x14c1f2406580a6 0x11e029804687cb 0x286a022c0530089) (w 0x14c2fb4a1b80a6 0x1e6602987988bef 0x1e9a2f4c0530bd1 0x14c3d547a780a6)) (q (w 0x2c760298b1c8f57 0x22006c0530019 0x14c005400980a6 0x1eee02987ba8017) (w 0x1f2a3dfc0530f7d 0x14c3e747cb80a6 0x1f5e02987d68f9f 0xa3f4c0530fd1))))) (q (q (q (q (w 0x14c3cf400380a6 0x1d8e02987628f3f 0x2212029c0531361 0x249a2bdc57b0b22) (w 0x15ee2bd88830b0e 0x5741a681ff0621 0xaba2c3c11f00ca 0x173c4b0437386e6)) (q (w 0xd343d549b194a2 0x2f0620a86ac9777 0x2f2e1a7834d00c9 0xd061a1834100c9) (w 0x18f40d7835b0545 0x14c41bf800a8687 0x2f7e339867502ca 0x1fa2103c2070015))) (q (q (w 0x19b433485f18be2 0x2ffe0d6829c97e3 0x1bea602c2611731 0x14543f44c09938a) (w 0x305e3358669181b 0xc6c18e87d11199 0x1e642f88c169833 0x157c5e185548be3)) (q (w 0x190432188b69787 0x168c17586528c87 0x3076286866c9837 0x307e1ca89f70521) (w 0x308626084811205 0x2e4409f844900c9 0xd440324c239566 0x1844521435186a6)))) (q (q (q (w 0x275a612ca170cea 0x4f40324c2785ca 0xbec1d283a704da 0x8442f3820e9853) (w 0x1cdc18982430506 0x112c1168065026e 0xa14282811e8bcf 0xc541888add02a6)) (q (w 0x4f417e8065044e 0x112c2f383a9074a 0x1cde1c3867a8bcf 0x2b0408081d90541) (w 0x3c06c80bd0566 0x2cea06cc2df04ea 0xe3c1c686eb0a76 0x190416f8275166a))) (q (q (w 0x279e4f3864a83b3 0x23cc262859b072e 0x12ec08183eb02ce 0x190447082d50a76) (w 0x166c4f280488b37 0x62c442829d0636 0x76424580350386 0x1bac29d8b3d1206)) (q (w 0xd941c6837d071e 0x190459a81dd01be 0x36606c82df04ea 0x76658e848b0979) (w 0x3c2285c50b094d 0xb6401d864b13da 0x30ae4e28ae88b37 0x1e8c067805f0365)))))))) (q (q (q (q (q (q (q (w 0x9d416e8a1c985b 0x30c630a867a985f 0x29c3bf8695073d 0x2384130859b1532) (w 0x2b9c1be82ab055a 0x21a426880d305b2 0xe7e2ca80d90c82 0x7ac0f4822904e5)) (q (w 0x8a41cf88848453 0x24cc1be82ab055a 0x2b5a114c07f0c82 0xabc0e180330916) (w 0x8a41cf888505ba 0x24cc29680e104ea 0xe3457342298c82 0x169411482739486))) (q (q (w 0x36432388f3008e 0x20c433c42298c82 0x103a1cfca43071a 0x1e8c0d685a7008a) (w 0x122c03c8ae70556 0xfac23984b5152a 0x9d4323822904e6 0x8a629680d901c2)) (q (w 0x9ce1fa845107f1 0xfd630986110fad 0x19ca228ca8b0ab9 0x384296822907ea) (w 0x2ddc60487068453 0x7ac44247a38646 0x192c01c85770b2e 0x1c2436189e901e6)))) (q (q (q (w 0xb5c18d822b072e 0x192a115c93311c2 0x1b1c3be85818b02 0x8ac14f80a701de) (w 0x23840b882d7099e 0x1f5c29d8973123a 0xe341be82ab055a 0x384069827506ca)) (q (w 0x190411480d910d2 0x2a661fa867a8457 0x162a56bc9e90b01 0x29c49380ef13da) (w 0x1c241cb831b053e 0x24cc0b884cf15ae 0x165c4f38c0493db 0xb744f649e7899e))) (q (q (w 0x2a6449989e7110a 0x38406982750a76 0x8a448e80d910d2 0x19d24f6c22b0c82) (w 0x279c4998c0987ea 0x27b45218c2f110a 0x247406c886901c2 0x27b6320822b0452)) (q (w 0x2db637d84ed16d9 0x7dc4f881ab0ad5 0x162c2e489810eea 0x1b442fd8927128e) (w 0x30c44a8867b1262 0x30bc3eb844d0a76 0x191c130825f110a 0x210c40580e10512))))) (q (q (q (q (w 0x2b5c3ad89330456 0x21a4114891d099e 0x20720d5c64101b2 0x15442a9852509d6) (w 0xe7418f83211636 0x2b5c384873f0356 0x3024499880b0f9a 0x23344f6836b06d2)) (q (w 0x133c0b880e10456 0x8a448e80d910d2 0x26d448841ab8c82 0x6ae320822b0356) (w 0xd544e08453074d 0x24c4576891089d7 0x118c22f8c31011a 0x10722c5c67b1062))) (q (q (w 0x152c2ee844f075e 0x2ba426b80331526 0x290c48881c709da 0x162c291853b0a6e) (w 0x1b343a18b9b0e3e 0x3843ba877d138a 0x160446688430f9a 0x21a448e84cf1266)) (q (w 0x13ac49b8275055e 0x8ac0d588e105b6 0x160632080d90452 0xe941d5835302fd) (w 0x19e429d8a43048a 0xb6c157858107ea 0x9d432081ab11c2 0x8ac11480e101b2)))) (q (q (q (w 0x7cc2938abe8357 0x18942d88a9d046e 0x244454b875d09da 0x162c046878d0f0a) (w 0x172c33d85fb08be 0xfb44988a991266 0xcc226853b1862 0x30bc0e189370fae)) (q (w 0xabc470888509d6 0xae432482d705b2 0x21a407082750356 0x210c40587cd01b2) (w 0x23341158229123a 0x2c74618408d8c82 0x88401987d7041e 0xc440c983a30496))) (q (q (w 0x256c19f82af15ba 0x6ae070827505b6 0xc6c1a58b6d126d 0x15345c484d88443) (w 0x13a42538902846f 0x47c0998137046e 0x244411089dd020e 0x19dc29184af0a6e)) (q (w 0x2340d588e102e2 0x8a448e84cf0456 0x36432080e110d2 0x6ae1908b1a811b) (w 0x19d204ac09501ad 0xadc33b853b1062 0x1c4206bc275011a 0x8860ec84bd091a)))))) (q (q (q (q (q (w 0xfb4388848d096d 0x22144d681c30442 0xb5c4b9893313ce 0x26fc470891d10d2) (w 0x36432086eb0a76 0x35c1c68365011a 0x14b41f2867281b3 0x2b3a110c52d0976)) (q (w 0x234110422984c2 0x23655c80d901ae 0xb6c1bc8a430565 0x35e1bd852104ea) (w 0x366070848d0979 0x304a110c16d16bd 0x131442f422b871e 0x14ec00442378992))) (q (q (w 0x2ef4474424581b2 0x28f216bc0b51182 0x122c571435389d2 0xe340e28a9a89d7) (w 0xfac12245818502 0x14f425b458b8012 0x162e24685810b16 0x2c324c53b13c9)) (q (w 0x70c11582b7071a 0x13ac2c5871104fe 0x2e2c43444eb8c82 0xd941c382e9119a) (w 0x26f415b82b311c2 0x7622c5c27f0386 0x2442368c00d07da 0x148c29b8a3d09d2)))) (q (q (q (w 0x23841748869096e 0xe340e2879b056a 0x162c388848b0da2 0x12da2c5c641123a) (w 0x1d6e29686d18916 0x26ac24d83cf124d 0xc7405a82930dee 0xe1c17488cd10d2)) (q (w 0x26f415b82b311c2 0x1d6c388827f0386 0x13ac47984c50b16 0x70c115449b8c82) (w 0x1b44388422b84fe 0x190424d853d0456 0x126e29d84b68457 0x123400884c587de))) (q (q (w 0x912275c4eb0456 0x160427580d90a7a 0xe1c33b40d98456 0x156c22d8a428457) (w 0x59c5738673071a 0x27ec07784e7123a 0x1bdc4d586c70932 0x8ac466831d0526)) (q (w 0x38c0698a1311c2 0x37c43480b50992 0x99c0f142458c82 0x238401c82e309d7) (w 0x66435889fb01e2 0x13a424c8b470e66 0x24743758911038a 0x2d4296853b0a6e))))) (q (q (q (q (w 0x132406980e3048a 0x190406c80df10d2 0x76458e8a1a81b3 0x2d2c3cd827f0f6e) (w 0xdf406f8c270a3a 0x23432088e110d2 0x36416882cb0572 0x3660468641113e)) (q (w 0xad2078c5310ce5 0xba458e81d9838a 0x332165c0df167a 0xb2c066c4a90ff2) (w 0x3644818481011a 0x162e32083b30022 0x162c1c6838f0019 0x5c45b6458b87da))) (q (q (w 0x14dc48e8911099e 0xccc54a85230a5a 0x162c046889f126e 0x36448182cb10d2) (w 0x68449346c78c82 0x1f345dc82910cfa 0xb441d786411016 0x8e431089a08da3)) (q (w 0x1b444f98707073a 0x1f3434f86a70dda 0x8e616886411086 0x97c2bb83a11265) (w 0x1c1c3ba839d0c96 0xa440d489268c43 0x119c11c862113e6 0x74c2a6855109de)))) (q (q (q (w 0x5c426782d1039e 0x14dc4888b1d0a46 0x34c4c741d38c82 0x95c0f3803901e6) (w 0x192c1ce81990aee 0x1bcc4f486950522 0x74c39f87470d86 0x21a40b884cf05a2)) (q (w 0xedc25540398c82 0x48c08f85b90a2e 0x71401c8c1916f6 0x227c29e8537163a) (w 0x162c0088481011a 0x2a5432080d91206 0x162c3638ae7123a 0x190406c89030596))) (q (q (w 0xe9c29e84528073 0x48e6078a130cda 0x364481858b1529 0x11c0f141d38c82) (w 0x33437283d90332 0x99c2768265119a 0x14dc58e8911038a 0xb44008848103a6)) (q (w 0x36448182cb10d2 0x2474171808d113e 0x190401c88e1181e 0x99c0bf83aa83a7) (w 0x48c29e8b1d06b2 0x303c0e989371426 0xb2c01c88e105c6 0xe632080d91206))))))) (q (q (q (q (q (q (w 0xe41c68b1d1529 0x190406c89030b16 0x16544b989328073 0x1c244f4864b0c82) (w 0x48e26882d10b9a 0xf9409180f11239 0xd94046889f096a 0xdf44708387119a)) (q (w 0xe3437586d711e6 0x2cf44348481071e 0x48e32080d91206 0x23820e9c6110cf1) (w 0x118c33c42399426 0x3644818481096a 0x240a168c1230c82 0xfbc32080d9152a))) (q (q (w 0xb461f8803905a2 0x9241ff83fd03cd 0x18fc33d80cd031e 0x1bac1cf871104fe) (w 0x12d425b80e301c2 0x48c16888f30dae 0x240c240808d167a 0x48e01c864101b2)) (q (w 0x191c3bb8c09128d 0xa4c50080ee83cf 0x79c27384a7014e 0x6544ff88cd063a) (w 0x34c26781710c7e 0xadc43488e10572 0x9fc5a58a25055e 0xe340e285810e22)))) (q (q (q (w 0x14ec29b891d0dd6 0x48c291852d0a7a 0x227c48184810072 0xe6046864101b2) (w 0x29c2bd859b11e5 0x34c25284a707b2 0x304415a40d9910a 0x13a4481848101b2)) (q (w 0x14dc488803909ce 0x1c44296891d099e 0x1bac1c6851d16fa 0x366320853b0a7a) (w 0xc0c06c87f5124d 0x2214046864701ce 0x247447085230072 0x192a06cc6410a5a))) (q (q (w 0x184c33a40ef8af6 0x49c0a38b1a8247 0x1f7426c854d0a96 0x1df44f986cd0e86) (w 0x165c167864b0eea 0x79e3ce8926824f 0x1b3426c81071832 0x14dc488852313e6)) (q (w 0xc4412582b685a3 0xc6c18e88cd04fa 0x16b422a86088607 0x2f3453786b309ae) (w 0x79c0a485490dde 0x1c1c3b38395073a 0x202c3e6812705a2 0x244429182cf1086))))) (q (q (q (q (w 0x24742cb82350a6e 0x48c49982610a5a 0x37c1818039110a 0xe3447080d910d2) (w 0x227c29d853d0dd6 0x15b2093c641011a 0x249c37a81a712d6 0x120425283c103ce)) (q (w 0x49c27384e91206 0x36443480df0606 0x2474046889f11c2 0x165c29b89110a5a) (w 0x1bac1c681231266 0x1904442853b0a7a 0xb9415a40d98072 0x25f4493412781be))) (q (q (w 0x133c325877513e2 0x24c4418812710d2 0x165c06c88530cea 0x221416781231266) (w 0x2474046889f0072 0x14f4375838d0a5a 0x2dfa06cc6410a76 0x4420a4c4cf1842)) (q (w 0x2d94088c69f0d96 0x284c4708c190fba 0x10cc08381470762 0x135c2a6854b0252) (w 0x12645b0849709b2 0x267c4f986cd0e86 0x15ec32587750efa 0x202c3e68b3d1206)))) (q (q (q (w 0xe444282cf1086 0x3640a4808d113e 0x5c447041078c82 0x1df43a1854d1426) (w 0x25cc1c786ea828f 0x51c07742b58cee 0x2214167810710d2 0x524046889f0072)) (q (w 0x1b5a083c64101b2 0x240c30c81478902 0xa3c2f284990b56 0x8fc3af81d1034e) (w 0x23cc1988b1b0d4e 0x1514237839d0736 0x17ec5e6862508da 0x984421880b0f9a))) (q (q (w 0x1dec4e68a97133e 0x27cc3ee877f0d2a 0x24cc2cb864b0eea 0x233211fc2cf0c82) (w 0x1cdc147c3650d0e 0x1dfc34a823f0cf6 0xad449985970c96 0x227c01c8885059e)) (q (w 0x284c4708149011a 0x19da11fc64101b2 0x8fe06c823f071a 0x28dc3c589e901dd) (w 0x227c01c8885059e 0x364077c149011a 0x149c11f82390c82 0x41e32080d9020e)))))) (q (q (q (q (w 0x8fe3798b8d1205 0x2b9c339838f07c9 0x79a168c0df0976 0xccc51b878b0de6) (w 0x221460788e103cf 0x234320889f0072 0xc0e3208107123a 0x11443848ba1047d)) (q (w 0xc74499845b166e 0x233415a86eb10d2 0xe341c782d111c2 0x284c3398365070e) (w 0xb3c181893715ce 0x23444f8039110a 0x1904083891d01b2 0x137c22f86ea820f))) (q (q (w 0x8fe33984e1071a 0xc0e2448ae70a0a 0x238418181e7126d 0x227c01c8885181e) (w 0x41c48880d9011a 0x3bc48e41e78c82 0x8e432080d903ce 0x240a077c64101b2)) (q (w 0x12f426f82450a0e 0x464375846308be 0x233413e87370a1e 0xb3c18d8c19063a) (w 0x23444f8039110a 0x238408389110912 0x36407789371426 0x1e4c5bf40ef8c82)))) (q (q (q (w 0x984325877f0d2a 0xe444282cf0b2e 0x2444244808d113e 0x79c48e8149020e) (w 0x190406c8a1311c2 0xe3415a40ef81de 0x3bc49981078cee 0x19ba077c0d90c82)) (q (w 0x151c2e3839d0636 0x2a5c34a8bcd0c4a 0x524325877b0efe 0x2b9c33d891d0bf6) (w 0x139c046889f059e 0x24cc130859701de 0x238401c8885020e 0x46632080d91426))) (q (w 0x5244818ba11239 0xa4c32580a70926 0x1a1c38486f313d2 0xd941c388cd063a) (w 0x41c49985970232 0x22141678a1311c2 0x234320889f0072 0x83c0ef01b2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139102919499973),(2,136905372393641),(3,855785096552530079),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(16,30528623955072463600427033),(17,3969679664602973421370283956984697224433811460),(18,98967590576290),(19,121510263562434),(20,106663500726279),(21,10920940896787183771655),(23,2089281327771039405301756061679620),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(28,12282306681),(30,188180185631259202587132502020),(31,145140366901257),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,130306960498860),(42,7010591510958326489251),(43,1711436585125765173),(44,2048711556803578913924463196241926),(45,15385039451826013151252),(46,2048733840631423137338152290746374),(50,13691617436),(54,14942214005766452543494),(55,14056981969857986076708),(56,7859128224800700661913),(57,96718677764131257345040425),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,106663500726289),(65,37782916828106973918961705),(70,12282404985),(71,11363577188362450542617),(72,4612172439626495467540),(73,2109581070651414720753807682469913),(74,1252030385236402197),(79,819753549076562071),(80,94569476980901),(86,1393950400817067627923708945881330515504578564),(92,10182836931263069331474),(93,1703885825068828578298268649308164),(102,7859258839086237155474),(103,954848893111279762),(104,954862087519248530),(107,927847638929694901),(108,14966775929),(114,819742003801809042),(116,1261056277933662213),(117,810737553594581141),(119,12281913436),(120,15973753039),(131,16980041849),(136,1541606744221375002852857072451588),(142,7600842277073078861864),(145,16174792879),(147,869299193969426585),(151,129660688624812113319378964),(152,981873240057274514),(163,122060086567113),(165,12986944727638820388895),(167,14462675240287337824262),(168,124825059142337090847719446),(170,67706930276891641863372936),(185,193137990638882247014594314246),(190,864779649745649816),(191,1008894837821505688),(192,1008911880453079196),(193,554657893206664477826278998166),(195,4612194980716792586308),(196,1878024136908111907),(201,855787295844130979),(206,75262569062031781549850772),(213,153823748380749206129592357108796140601348),(217,94569275629730),(218,116561924391109),(223,10846928735012546469922),(228,95668787273890),(229,100067236446375),(230,100067236438178),(233,132506051010750),(236,7010591510958125162646),(238,100617462005913),(252,1342104578082299938),(254,8781713157803979694253),(259,1058459173606678686),(262,71335294344902343740719266),(264,1080961229026328744),(268,11806407135271382786080),(269,11806208971939237896224),(270,2292162378420493914619087646171161),(271,128452316392185424108691497),(272,693273021504083733080027897864),(276,309519166034519324153791086633),(277,14899699895),(279,6789217068525479542932),(283,900803496478711893),(287,67103500542408131333251174),(302,9335169511115562352746),(305,11215908654132681343016),(306,102816686727334),(312,8855450587356359884960),(313,55834228730646468823265333871926345736),(327,792339358213227732735833317417),(331,1891580569146892341),(332,995415375020777618),(340,981900731069595851),(357,7859191281793493180569),(360,123709957791897),(363,41874576550409952040758813476614742041),(377,15168348338),(391,11363487116369903132708),(402,11363460092572981370921),(403,11363460092572981239833),(406,34155881083317010591031369),(412,1711436584655953965),(416,112163139592379),(417,9335002860335821774996),(424,112163139592373),(425,29319919523414914579734553),(427,16980582641),(441,7121285486749557342374),(464,1085495067505189033),(478,869295345544609958),(485,12544348968460132917321),(489,1459212463790161989),(490,11953940561512800755778),(493,76171182144862936817508547),(495,112163609419970),(496,116561655931074),(497,8560244123836442230920),(498,131404995747998),(503,113263121064130),(505,106663500726327),(506,1085498912440246418),(512,8597196158778614431926),(525,8892393607402762928297),(530,7637866384454172639403),(531,1062978719374139562),(533,12544240887017348177993),(538,756671265435885608),(539,12986998773583127879712),(540,1121502420691771538),(541,1008921229322182856),(542,13624737989),(553,1008927823371681944),(556,1044957722989633672),(565,111225344864161332294426697),(568,111225344855154133039898672),(573,13134644787066249257001),(574,1080987069898670284),(575,113263121064133),(589,14094557334),(610,945865886266835094),(613,1117015866313211993),(622,3449189),(625,18776927656597554358921924727409786884),(629,58337459986447837458366600),(632,12544195846072802320452),(635,12544240887017079742541),(638,139102986444987),(639,2793753),(644,113261375971486),(645,1013427028240990356),(652,1135030266232520916),(654,104465954168979),(656,113262516822174),(660,16175079631),(684,7600914342914796273814),(691,878300893853974677),(695,1603340847951945733),(707,5131989433243117727418520215707794),(729,927847088032825408),(730,1121496923267866760),(732,124258908332215),(733,71032767724088456044175514),(742,96717644530288698228908057),(744,13134563722822712729677),(745,13134563722822712467501),(755,5132066195500445878982106867523752),(756,132507057873052),(757,3416427),(758,139104127639708),(760,139104395894965),(763,1067481769648562348),(789,4056932568687735245241479412228150),(791,8633941019887496151101),(792,136905372377257),(794,15973490875),(795,16644472884),(801,1491065),(804,13893181590),(810,136905372541112),(812,16711491737),(824,1556591),(830,14351864145614343290884),(831,32644834507274265884655636),(832,14499438098204019703812),(833,1541621601013594069809542570573828),(834,14647012050793696116740),(835,96718234826099056934559785),(836,14794631044877875544068),(837,4612194980717128228937),(838,37783101322573159686963280),(839,2892117),(840,1139516820744839325),(841,106691873031597623897301040),(842,3547457),(843,3383611),(846,3252489),(847,14315015698961427202052),(848,14499483139698522718212),(849,14610163604140780027908),(850,12765583799854018551837),(851,14942204997467551956996),(852,126940605530679197676290068),(853,14351918195407746891782),(854,1582216129875072045039775274549252),(855,14610172612439680614406),(856,3547417),(857,3383643),(858,12544348973408136634373),(860,3252501),(862,3350805),(863,3252503),(865,3449113),(866,240188176162224716727684694036),(868,3416379),(870,3416411),(871,3186987),(873,129206710583459),(874,1013431975909269657),(875,122059885240521),(876,3252519),(878,3449129),(879,30528513220560428238020649),(880,3547433),(881,732894659248600801855731433497),(882,4612100382032457539620),(883,873800593164091450),(885,113261375897702),(888,1715904447135522836),(889,3449141),(892,3547445),(893,1711436584387829820),(894,100065961246871),(897,106663500726372),(902,11843246596168608317472),(903,1053957774546190498),(906,3252549),(909,3449161),(910,3481929),(911,3187019),(912,927837191354384408),(917,1878051628054650948),(918,3449173),(920,27808540860932401333182484),(922,130305551278274),(923,130856783405239),(924,136354408546424),(929,3514721),(930,8265069193209423577184),(933,3121505),(934,13624737991),(935,1139541013624758459),(938,3449191),(939,3383659),(940,14227767351),(942,3481963),(944,1135013769598091388),(945,8744675526429528965284),(949,2292179711696774801765023678332960),(950,873798394140835894),(953,103366643867818),(956,7416419872882147139732),(960,954869784503271508),(961,32644797613770723356483625),(963,34156213174253781890277449),(964,8781708649255677542556),(969,96717644530287597978984473),(970,76171182144862937689981130),(971,19647258443769187041361961),(972,139104395894972),(973,869295345141883030),(974,11363649248705603084329),(975,139104395952315),(977,309514329630070912962005499929),(978,1121506820415225861),(979,139103322218668),(981,139103053717676),(983,136352462291090),(985,115461741363346),(989,71939757254703061325463715),(991,139103993299137),(993,16711590057),(995,1062978718233223331),(997,139103993241793),(999,139103993036956),(1000,103366643867802),(1001,107598567364772951683932201),(1005,1121498018752151576),(1006,1387144422915153961),(1007,756666866852470824),(1008,93091900251240875556249641),(1010,9187311813598091051032),(1012,139101912670389),(1014,4612172440176251281428),(1016,37783101282013821784203305),(1019,124259109609619),(1020,117112082825373),(1022,131957099831405),(1024,819747501359243321),(1026,6936804533563573993620),(1028,136347026006057),(1030,1053965465691218016),(1031,7859249834636969795720),(1033,129206710722738),(1034,129206912049330),(1036,32644797613773472336879657),(1038,30830486434547406045691932),(1040,13134590746069744394313),(1042,14020507397294648033377),(1044,8228175702863249784886),(1046,122059885043871),(1048,131405465313438),(1050,70125113957525223174865049),(1052,981897980142665818),(1054,14899798167),(1056,1135020367473262716),(1058,1080995317913600191),(1059,15772139695),(1061,15772401871),(1063,1925327),(1065,15772082351),(1085,131954818482281),(1186,1080992565509873716),(1187,16644964457),(1188,959382182505652377),(1189,115462009970841),(1190,3121509),(1191,4612194982366664163396),(1192,14462598659850004201478),(1193,1582191371073917402547305542893572),(1194,8265042120479133573189),(1195,14056711752231344865312),(1196,14020088508101866037301),(1198,106389051217824416216391709),(1199,1541626551262151142884897198227460),(1200,1715931938416320554),(1201,8043739782374401204373),(1202,927841590474686518),(1203,14899749023),(1204,1878051628054650900),(1205,3481957),(1206,8154316667325106069658),(1207,15973441695),(1208,8264952076524132671509),(1209,16175055055),(1210,309512516130751096919064748057),(1211,16980222155),(1212,129206710608035),(1213,13134568225872584024105),(1214,13134590746069744132137),(1215,13356005719799457685578),(1216,13355951676603929239594),(1217,1071985917487964323),(1218,14899912854),(1219,623992812530671267157087068330),(1220,13134550210373489336356),(1221,1581215),(1222,1121496924677259414),(1223,14295810198),(1224,23892664325),(1225,871543943390403563851205845017),(1226,136904768413849),(1227,16711688375),(1228,279804976653797196712353636393),(1229,2924853),(1230,136904768397481),(1231,3416405),(1233,1535758262815981588),(1234,11585118262331840045082),(1235,2924885),(1236,1896072624506175524),(1237,3514709),(1239,139103993299125),(1240,4612181473217049231402),(1241,111225787599529900138831945),(1243,15101214870),(1244,15101239446),(1245,869295895434543254),(1247,106115154485398),(1248,139102986444981),(1249,14228570196),(1250,3416445),(1251,1974479),(1252,7121298996997744017558),(1253,16711590041),(1255,1076482920313839767),(1256,1711436584052072507),(1257,1121500773102297238),(1258,16175161566),(1259,869297544769233046),(1260,1139515171880214682),(1261,13134644792563942072356),(1262,855787295844245658),(1263,5050790465048302566615113711018138),(1264,136902687924377),(1265,136902688022697),(1266,122059683864726),(1269,16712081609),(1271,9298023808193998979221),(1272,3416421),(1273,3416373),(1274,16711688373),(1275,2629941),(1276,16711606453),(1277,693275741697948407379888644118),(1278,123708951306390),(1281,14020088499305101877301),(1282,3121493),(1283,3121461),(1284,169882935853116),(1285,136904768413877),(1286,999903583230419097),(1287,6789226075724801400982),(1288,70124486727690471777525896),(1289,14899749047),(1290,132506050896047),(1291,16174768303),(1292,109962437927013),(1294,7010591510958326538409),(1295,12215287860),(1296,1896074823731028004),(1297,732894659248564768110910160932),(1298,869295345343209638),(1299,16711606425),(1300,129207515988143),(1301,32644834507272614469509145),(1302,57491281268285738268900803298793144324),(1303,1607835650412421188),(1304,267426484283631322373177286724),(1305,32644797613788317690273865),(1306,11363577191111565156377),(1307,1711436584052072501),(1308,1711436585059000412),(1309,873801144262352950),(1310,29319919527918514207105049),(1311,1008926177526521949),(1312,124808261599429),(1313,113261375897751),(1314,1711436585125978189),(1315,11806208973589176557600),(1316,1080966173539803194),(1317,10920940896787183771665),(1318,7084410014100092207255),(1319,96717644530285399425548319),(1320,1711436585059000380),(1321,12544222867670566150164),(1322,71939277486232558187692190),(1323,111225344855152483302449200),(1324,111225344864161882050404425),(1325,1121499673590669476),(1326,1535796199658586172),(1327,13134590746619634556996),(1328,923343489412317364),(1329,111225344864161882050142249),(1330,102266796040250),(1331,112162871140533),(1332,106389051217826615239647257),(1333,37782510954696409776357408),(1334,732894659248564768110910160904),(1335,111225344855152482161532969),(1336,8560311681679344820360),(1337,117111277412505),(1338,824251651280019592),(1339,1013416031312617608),(1340,30528513220557679190515753),(1341,106389641527148872808964169),(1342,11363577186163292930073),(1343,7464719049925096728631818762780720),(1344,13134568226422339837993),(1345,126038375476230382074372132),(1346,16979435581),(1347,12483739706),(1348,1711436584052023349),(1349,864779649745617045),(1350,12215189544),(1351,1603372184301797477),(1352,842273747578962070),(1353,1711436585461702748),(1354,14899912902),(1355,3481969),(1357,855784546461073555),(1358,562164749229097569010686127702842412154884),(1359,3023169),(1360,136905372475561),(1361,71939794188730202729169068),(1362,13134644789265474297924),(1363,927843789497942074),(1364,1711436583582310429),(1365,14295752863),(1366,819742003801809045),(1367,1607818056078630948),(1368,116560447201364),(1369,14765695124),(1370,111225344864159682825822285),(1371,131957302050973),(1372,1499295),(1373,111225344864161881848815657),(1374,1491044),(1376,6789226075724734283926),(1377,13355951676603929239626),(1378,819255),(1379,16712081577),(1380,3121521),(1381,257522056942901639629588832297),(1382,37783101322573159686864956),(1383,37783101322573159686701104),(1384,8892402627797768020144),(1385,954869236425367636),(1386,71032730776550515221758147),(1388,136902688047273),(1389,37783101322570960462118960),(1391,8191174110731111170197),(1392,122059885191363),(1393,115462211395734),(1394,8670825501939333480611),(1395,1843390),(1396,1711436585126076507),(1397,139104060186811),(1399,16711688361),(1400,14020088504803331416149),(1401,981901275388715101),(1402,1711436585461702716),(1403,11363757330148387692569),(1404,9298154414233064259756),(1405,586854307718535750471763902618),(1406,1085495068512084144),(1407,7416419872882147139734),(1408,9298082356639026282652),(1409,96717644530288698296016921),(1410,13355951675504417628234),(1411,8634085152667758051421),(1412,7464520996143164419003312824131608),(1413,106389051217826614904102937),(1414,911196411842599005430076940312),(1415,1139515171880214698),(1416,123707608973464),(1417,8818561578617231671459),(1418,1008928922883293336),(1419,6863008519275973943350),(1420,1053942376752324662),(1421,2292152470062705267505270049783812),(1422,14966874286),(1423,9150593986731625611357),(1424,11363649248705535975465),(1425,12544240884268300673101),(1426,990909030104211609),(1427,16711688345),(1428,309517352387503953385177653321),(1429,8265136760400524181693),(1430,9150512897751291936888),(1431,8855491107651666583633),(1432,96718234970215894344867865),(1433,8744603467186022228116),(1434,855785096552530073),(1436,9334971335138765807764),(1437,122059885043865),(1438,122060086370457),(1439,11363487116369768685587),(1440,12544222869869589602329),(1441,106389641527148872808865817),(1442,616566985941798689501686956184),(1443,29319845709401078253256729),(1444,1116958683990401093),(1445,855784546461098137),(1446,8302016734998805569719),(1447,11363577191111296720925),(1448,13134644789265474297892),(1449,4612122914324849532953),(1450,12629004730224578821920678820347691012),(1451,10920940896786378424337),(1452,240186059693386569398882836505),(1453,6641512467009475346465),(1454,1058448728716075162),(1456,12544200349672429494291),(1457,1445724206037213237),(1459,8080520683831013228691),(1460,7859141737248313286809),(1461,15973490871),(1463,14295793812),(1464,66801195160903945496641682),(1465,13134545706772720853028),(1466,927840490963058740),(1467,792319407653467451461401509913),(1468,130307363242181),(1469,98966449619093),(1472,129206710624419),(1473,128106796474565),(1474,72544109475046431921832072),(1475,7971749568271073798052581579292676),(1477,29319587364915352709799961),(1479,124808395817159),(1480,14765695172),(1481,2892097),(1482,9777116656828877504516),(1483,309514329740872988887852949536),(1484,96717644530288697490612249),(1486,1116998264529788969),(1487,13134590746069945851972),(1489,1657386792662138897),(1490,8302030245798358851778),(1491,8744621485983115149468),(1492,1715923141249425482),(1493,1116961435118608493),(1494,111225787599531549473415248),(1495,11400551763844023001124),(1496,1134975281523138629),(1497,122608969900229),(1498,1004418179047923862),(1499,64079857656643871470452887),(1500,11363464596172608577555),(1501,1139532216055341243),(1503,1121500773102297254),(1504,145655974592827369775372087065332959723524),(1505,8302025739449415205016),(1506,96718677547953526690521113),(1507,3023205),(1508,107900798860221651618373673),(1509,139101912670395),(1511,855786745484386458),(1512,12544222869319833788441),(1513,846779546229489727),(1514,96718234826097957221507104),(1515,7859159753297432559769),(1516,9187437918794227794073),(1517,13134568226422339837997),(1518,14020088501504192290861),(1519,130856984780963),(1520,111225344864159682557190192),(1521,16783227622449898147299546207893897220),(1522,911158025127196119508502192169),(1523,14899749051),(1524,12581116359116990382112),(1525,1711436585125814331),(1526,32644834507274265884696596),(1527,96718234826097957422948393),(1528,139104395952309),(1529,12544348970109601751060),(1530,1711436583985127484),(1531,1818687),(1532,3121473),(1533,37782916652445147639250992),(1534,309519166034519324153791029289),(1535,6936804533563976655011),(1536,1556575),(1537,70124486750212318741995656),(1538,96718234970215894479085593),(1539,15973441719),(1541,15973728319),(1542,1139532216055341237),(1543,15101075639),(1544,12752117927),(1546,64079857656643871671869592),(1547,139104060350645),(1549,136902688039081),(1550,139103322153148),(1551,19647332235249631598346276),(1553,1067474072261599404),(1554,1085471976351580311),(1556,75263786650731685355159721),(1557,1878069771338784859),(1558,4300326452619072284963998948040850),(1559,855784546662473897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c46687f1124d 0x46406c86768233 0x22141678107126e 0x1904046889f0072) (w 0xe3c07083f48073 0x240c57389b90ce6 0x23627684f3123a 0x2344888489047d)) (q (w 0x41c49b80391266 0x36407784e70c82 0x28da01cc0d90cee 0x17245e4408d89e6) (w 0x14ec28440d992fa 0xe432140ef8a7a 0x41e29686728073 0xdc208cc0c916dd))) (q (q (w 0x5c401e41498e02 0x6c4152403d82de 0x8e6041888e83cf 0x19aa11fc4790ab9) (w 0xeaa122c35b0be6 0xad613382a586f2 0xc0e0b0815b0631 0x250a1acc4f911b9)) (q (w 0x191445f43718072 0x2ffa1fac937073f 0x69c44343ff85ea 0x10ce2b68aa51142) (w 0x12d2228c3fd0969 0x2e2c43644938912 0x234447288a31242 0x40c09c80d08957)))) (q (q (q (w 0x6bc03241038202 0xe3c1c6800a89c3 0x24f42e4894089df 0xe241c5800a8a0b) (w 0x151e10281968a1f 0x14163fe8505125d 0x22722a4c26111bd 0xf822bdc8df0666)) (q (w 0xd821f0c3fd0766 0x22322c0c06100c6 0x235445388e91642 0x24f45cf89408b17) (w 0x14dc26f4595925e 0x165e5178aa489bf 0x166e00480391659 0x16b646980911149))) (q (q (w 0xda2f2c2eb0ca1 0x2a5452180e107da 0x172402b45f3896e 0x24ec4a1893f114a) (w 0xa82304c92d11a6 0x1fc1c8462184ea 0xc2e18e830a8723 0x2a8a074c0e90f41)) (q (w 0x12ea321c25503fa 0x1baa323c033006e 0x1b1e4b2864b8c8a 0xf84013848f0969) (w 0x232c4e888de804f 0xca4191889287c3 0x1b4612a86728d97 0x1882375ca93119d))))) (q (q (q (q (w 0x50c15146ed85ba 0x2a4c45047018282 0x1eca388ca891146 0x290a3adc27904f6) (w 0x14dc249475f82c2 0x1dd610185c28927 0x18ba3bbca7b11ad 0x18be1f0865f1472)) (q (w 0x10f41ef844709bd 0x1dec1fe84928ef7 0x130c48443fd8912 0x290a249c92310de) (w 0xac41578033038e 0x3842b18032855f 0x226a3bdc4b90c7e 0x2a24451477d80ae))) (q (q (w 0x93c2e1477f91a2 0xd9c46c47a18b7a 0x1f5e04c80328f6f 0x152444147f18ac6) (w 0x1fd630c867a8a93 0xada3dbc7b7115d 0x23024adc63d038e 0x2f5444249a18666)) (q (w 0x2cc446c49ad91c2 0xd24dac86110fa 0x18f415b850912b6 0x9d416e829c92b7) (w 0xcc01a89c8937b 0x272604e8032806b 0x2242230c46107dd 0x23024e6c6cb1342)))) (q (q (q (w 0x197c3658891146e 0xb9458a8a1293cf 0x27b61f784ba93d3 0xa8c14e82f7019d) (w 0x23841b388b693ff 0x18fc0c7822e9403 0x286e13a82e10c42 0x2c82517c94d0ad1)) (q (w 0x227a51cc1a7175e 0x249c44288e11642 0x2a6632289309527 0x151c0054abf9172) (w 0x2a944a68a508a8f 0x237c2e788e294a3 0x2b5e1058318954b 0x25862e5896115e9))) (q (q (w 0x2b9256bc28315ad 0xdc25e4add8506 0x90c1d244bd8066 0x13e445742438622) (w 0xed426f4ae59166 0x225a1dac3fd091e 0x241448088d901b2 0x2e0c54a43fd90fa)) (q (w 0x123e29b83b5088e 0x9f414283f31475 0x137e32288b287e7 0x2bb647f846f11d5) (w 0x24d445ec6451179 0xccc4524b158072 0x9c1da4b2d91ce 0x24a013c537091e)))))) (q (q (q (q (q (w 0x83a049c2bd037a 0xed64ee8317049a 0x2d9a247c27d1475 0x5b43564285850a) (w 0xb3c16c885693bb 0xc261948308859f 0x8a24a4c4831291 0x2cbc31142298646)) (q (w 0xac251dc939123e 0x13444754b3781ae 0xda11bc23710c2 0x69c5a844d187d2) (w 0x8fe0bd823e96bf 0x2825b2c16f0aa5 0x147415740a18446 0x9d41f583e901ae))) (q (q (w 0x2408e40d785b6 0x88e01f81d6823b 0xabe2b182830f75 0xd1c0d882770539) (w 0x174c4a68338868f 0x15613f80548673 0xb8c02a851d0069 0x120e24184a4806b)) (q (w 0xc422e9c00d0e89 0x934189474583f6 0x15b44cd830e8f77 0x2db6141831696cf) (w 0x10ee319843b0b81 0xa7a319cae10eb5 0x13aa3adc1390276 0x132447f41c18382)))) (q (q (q (w 0x2dec25344c9899e 0x15ac02e8568899f 0x2dbe3a7866c89d7 0x25425bec0af00b9) (w 0x52e302861d0296 0x1e02019c0db0065 0xe2c287800d0012 0x46c2dd828496ff)) (q (w 0xe3c42042858c72 0x21061c686748b77 0x1f403f861114a9 0x2c006870294ab) (w 0xe1c61285588e07 0xc8c4724b8984fa 0x196c32f8a490bae 0x8941b043e187c2))) (q (q (w 0x9542dd4b8d8f12 0x1bac3bf45bb8cee 0x1ec30c46eb8e22 0x6c44de471180fa) (w 0x16cc1b389648eff 0x223c5a08858937b 0x19ea5cdc8b3115e 0x1f41c84b9f871a)) (q (w 0x247c0b8886a8723 0x96c3028ada9743 0x1d963ab8764975f 0x2dc5be4bbd8c4a) (w 0x298c564866096fb 0x440724bc98646 0x2bc65178af0979b 0x18fc56085610fad))))) (q (q (q (q (w 0xb844bc82751436 0x66405386209437 0x1c0e00487028c43 0x12dc5eac83d0969) (w 0x191445d4bff8912 0x304e22585f89813 0x261441ec83d1529 0x2a0654088849833)) (q (w 0x2b0236fc31d0dbd 0x12ac4834c2181c2 0x21cc55d88928957 0x17244504c25913a) (w 0x3644674c27913a 0x232c43b88911182 0x307e0d38c1e9863 0x2d422c4c5891105))) (q (q (w 0xbfc3294c338afe 0x26c09980ce986b 0x30de6048932819f 0x30e615d82bf10b9) (w 0x30e661c82c310ad 0x223c4598b5910b1 0x17243c34b59915e 0x30ee17b86528f0f)) (q (w 0x153261ec60312a1 0x2241ce4c3f82d6 0xbe441a4c41810e 0x14e1198052906b) (w 0x1092098c1530261 0x141c241415380fe 0x120e1c98c38884b 0xad2168c52d05a1)))) (q (q (q (w 0x8cc61142b585c6 0xffe13c83fe9847 0x18ca61cc53312cd 0xe1c5a646338c7a) (w 0x27ee26189fa969b 0x151a010c4c70041 0x9dc57d45478506 0x20a629d882895f7)) (q (w 0x179a59cc0631671 0x6401e45e78cce 0x17ce24085f2807b 0x90a1dac2770769) (w 0x15e45d7424386ea 0x199e1408c2086eb 0x8a090c5870241 0x1e9c5f840238ade))) (q (q (w 0xa0454d4245848a 0x2a6e0298c228b0f 0xf22f3c5e715d5 0x3c333403d810e) (w 0x876266821c8ccf 0x8a090c00f0241 0x176c5ed40238afe 0x2f6e05b8498975f)) (q (w 0xc2a529c0b714a5 0x116c339430b86d6 0x13ae5b084ea97e3 0x2412610c59f1869) (w 0x68405d4c238bfa 0x2ee15d830f0526 0x2c6a621c2c910b1 0x1e1a622c6270fba))))))) (q (q (q (q (q (q (w 0xdfc0914c478bfa 0x312e17e86549893 0x762423c37f108d 0xd6432d41d985d2) (w 0xe34091435997d6 0xac44ef82b6989b 0xe245bf49df84fa 0x313e2918bf696ff)) (q (w 0x1a82628c25b0c49 0x2a7c1ce4b6596ca 0xe2c33b4c538c4a 0x11bc271862698ab) (w 0xdb412d839a8c4f 0x315e1988b1a84b7 0x2a4262ccbcf041d 0x345218965091e))) (q (q (w 0x160c5f0448f8a12 0x13942118a6692cb 0xa1608d8639050a 0x152211cac91575) (w 0x2fe43c944e5870e 0x1bc6378865e9523 0xaca5f0c13b02fd 0x37c5074c5b8a42)) (q (w 0x31761198362941f 0x22ea62fc5a30c99 0x318645a88b90b92 0x22b2613cc271145) (w 0x22dc45988bb188e 0x21ca623c8b9116a 0x2aea631c2bb0582 0x24cc4428c658b92)))) (q (q (q (w 0x9f41c18a1c98cf 0x31a606c8884943b 0x1542623cc47115d 0x2cbe48f8ba1165e) (w 0x23a44a080d91119 0x238a5d0c93d114e 0xb0c4574b2f965e 0x2182635c8d910c2)) (q (w 0x217a636c4bf099a 0x31b663688eb0986 0x2b8a369c2830da5 0x290a637c7b301ca) (w 0x173c4504c7181c6 0x1eee3dd831698e7 0x12cc00480a50536 0xdc08d82850a72))) (q (q (w 0x122413b863f0da6 0x9a40e281ea814b 0xbb462d8b348237 0x179c27e426981be) (w 0x201c41f86ac850b 0x17c2fc45398f92 0x14dc5ff45e780c2 0x2b9421186648a6f)) (q (w 0x22fc45588bb10ea 0xaec37844238c8a 0x19962d4864c8bf3 0x8c401246ad8cb2) (w 0x2ffe32288aa95cb 0x16244934c5b91c2 0x297a2c4ca1911e2 0x30944514a19934e))))) (q (q (q (q (w 0x31d62c28a62984b 0x310a63bc2eb1439 0x192c2474c438906 0x2d9a325c38b0712) (w 0xc5a5b3c3cf034e 0x18458041ff83fe 0xfee1fd85569603 0x21b4444802111ed)) (q (w 0x2e8449745579256 0x316662c83189743 0x26d647f89b5120d 0x8ba3adc75b0301) (w 0xc2124c2d985a 0x109654988cc8007 0x17121a3c2f5068d 0x10f42e0843d16f2))) (q (q (w 0x2524013865296f3 0xa1c40a402785ee 0x2a9a143c0110026 0x163c4a74949937a) (w 0x31e626f891c937b 0x60409c813d094d 0x31ee26e89da8273 0x21522fcc3330bf1)) (q (w 0x5bc1cb4c7d858e 0x2c844cd897c98ff 0x320e01c893e9903 0x24ec49685cf1285) (w 0x1df63be88c8990b 0x2714317858b125d 0x2b0c497458b93e6 0x24b2643c941127a)))) (q (q (q (w 0xe447c893f0b1a 0x2e9e55b8ba69913 0xc42645c38d03b1 0xa0c00582050a1e) (w 0x1c440ae867a991b 0x169c022840a991f 0x1d161c487448817 0x2bfa648c4e71721)) (q (w 0x14c5994aff85f2 0x15243c988de9667 0x24ac48d88671106 0x32562eb88a29927) (w 0x206a2c8c5911111 0x46a525c81f1496 0xada08dc2e90086 0x71e1c681c704fe))) (q (q (w 0x19a264bc20f0ee5 0x241a5d3c66d174e 0x320443a4aed95da 0x237a64cc8b5111e) (w 0x2f1c52b4c9b92fa 0x327601c88d2978f 0x1a82111c2610445 0x11ac3134c9f863e)) (q (w 0x230c41088ca88d7 0x23fc4aa891a9943 0x2d265a488f892ab 0x10d640484351115) (w 0x10d449f85911255 0x164601e83f8886b 0x742404cca1119d 0x269c2e84ca18332)))))) (q (q (q (q (q (w 0x2cc24c45d189ee 0x298c3b289809947 0x1d962e4860103ea 0x132443084c110c9) (w 0x23cc5f288848983 0x2a7c60244c991c2 0x23ac2c6868c994b 0x242c483890115da)) (q (w 0x1c0638089fe95db 0xc8c0398bf90cc1 0x1b2e36588908cc3 0x2912368c6d115cd) (w 0x23c44849ff8bba 0x119c537408f90b6 0x2e7e30b8b9e948b 0x8ce11682330751))) (q (q (w 0x22625a4cb491211 0x231a5fcc8c700ae 0x2d8c1ca4ca78a6e 0x26da5b1c33304c2) (w 0x14443f44bd597aa 0x32a633586690a23 0x154a655c3550cd5 0x1c7439e83f9007a)) (q (w 0x41201ec72f133e 0x41606582f716d2 0xfe622d84650ab9 0x2da612c83691731) (w 0x32b60d681c303d1 0x110c1a881e700c9 0x1de4207840d02f2 0xe8a0bcc2f90086)))) (q (q (q (w 0x1ec13381eb0a42 0xab40e641e780fe 0x9b40f381eb0746 0x1f5c1eb835100ca) (w 0x2c1f583e2839b 0x79e00981ad1422 0x1f5c0e683e90819 0x32406280f703ce)) (q (w 0x12f207bc2f90086 0x36c1f484b10966 0x5e41338835035a 0x36c1f58a4281b7) (w 0x36e06e80f702f2 0x36c2d180df1629 0x3de225851a81b7 0x1eba0bcc48b0971))) (q (q (w 0x2f406483e30b46 0x10c17c80db0202 0x6b40e0800a839b 0x7040bc81cc8383) (w 0xbe406d8aff02ea 0x2f40e084d10086 0x5d402182f90202 0x2c520bcc0db15fe)) (q (w 0x5e422c85a3137e 0x27920bcc0db0086 0x191a0e6c17901b6 0x7340e084bb07d2) (w 0x2bfc05e817502f2 0x36c17c80430202 0x18ec31e83be81b7 0x7a413680248203))))) (q (q (q (q (w 0xd4c48d402583d6 0x21920bcc89d121e 0x70663688ef098e 0x246449284e91215) (w 0x175c51041cd947e 0x40a0f3c1a70b1e 0x118425c41e981be 0x33404c8011130a)) (q (w 0xf7a0f5c4810952 0x39425380110a2a 0x11fc54a40e5955a 0x394136c07d02c6) (w 0x2ed44c240e58902 0xbac0f580e5055b 0x317c328865905ea 0x120415640e58902))) (q (q (w 0x7fe14181fe855b 0xc4a1a8c26d1559 0x1fb21a9cbcf13de 0x28921d1c0911342) (w 0x13fc07a43bf838a 0xf8e5d888fa87af 0x243c48c85cf1225 0x110e58c88be881f)) (q (w 0x11664558b17117d 0x23fc4aa81c1092d 0x9ce393827288c3 0x11fe11780991859) (w 0x327a258c62101e9 0x17c28f44bd8642 0x13fe223851e89a3 0x4140138119164a)))) (q (q (q (w 0x15cc4b2451b8902 0x1c6c54b8a6d07ee 0x154c39f87410dba 0x160c237803b02e2) (w 0x208445a43f784c2 0x5bc095839c8a43 0x15ce29b88368257 0x181e20b86070b5d)) (q (w 0x15542ae813d02f9 0x2cd40ab875a82fb 0x188617b82750b6a 0x32ac38dcab701ed) (w 0xf8c24b47279382 0x12a42238ab28ef3 0x1c0e0d387028f5f 0x24005852d0c8d))) (q (q (w 0x9a43634647801a 0x191c2e984c30e42 0x2c2cd87b30c7a 0x243c0800d0012) (w 0x1eca323c00b001a 0x2c00488358902 0x1d82323c647001a 0x20e4373897506ae)) (q (w 0x2c00485371712 0x1c841648647001a 0x26345ba85b3144e 0x243c08a430a12) (w 0x3441a800b001a 0x26ea4d0c0090016 0x290c28489a105ce 0x1c0c08e46c78d8e)))))))) (q (q (q (q (q (q (q (w 0x2dd415c82fb168e 0x2c9c4fa86510e42 0x12ec29685d309d2 0x20d43c080371486) (w 0x2c3d984891072 0x3112381c00d0012 0x1bcc54b80b70bf6 0x1e2c3c686f10cea)) (q (w 0xccc1b2836f06da 0xdb61308b63146e 0x293c05582190221 0x27fc55489d109b2) (w 0x1b3434a8bf315d2 0x1cf43a3872d138a 0x1c840b8854d0e7e 0xa41b68b751396))) (q (q (w 0x148c3238081002e 0x20e441a878109d2 0x12ec29685d30912 0x19342bb80371486) (w 0x1b1c00a82610f66 0x16cc0058009001a 0xa6433640178e06 0xd944a4831b13b2)) (q (w 0x1d1c34a8c05073a 0x272c39081710a9a 0x1e0427485230c8e 0x1ecc2448839106a) (w 0x290c25d852d0ba6 0x1b1c00a8261006e 0x16cc0058009001a 0x2f4c37340298e06)))) (q (q (q (w 0x4c4523839b0276 0x19b2040c1670302 0x3460688141027e 0x3f40b3870d0101) (w 0xa45ba830101a2 0x47413080170ec2 0x148c31e86470062 0x20e441a878109d2)) (q (w 0x1c0c2d987b30912 0x14b42e986c7002a 0x2401b8a430976 0xae4153800b001a) (w 0x1c8451e8b74802b 0x148c00a865905ea 0x20e441a878109d2 0x1c0c2d987b30912))) (q (q (w 0x290c25d852d0ba6 0x2c0068009006e 0x2dd45c58720802b 0x263413483650dce) (w 0x543b68829091e 0x174c38185b30ca2 0x1ecc25d863d0a5a 0x1e0401b8a430a12)) (q (w 0x2c0068009106a 0x2e54282908013 0x3613785a115a1 0x2d1a00ac0090b35) (w 0xd6c335401789d2 0xc629686d08053 0xde0b884cd0aa5 0x22040c5d715d1))))) (q (q (q (q (w 0x211c42780d19316 0x44629088b881fb 0x13a45a1868f0855 0x5040c6819c823b) (w 0x89c3d580650e02 0x19b4225827716e2 0x672098c34b0cd6 0x2ce209dc05f0282)) (q (w 0x1f3c0328afb0136 0x112c13b800f0276 0x4ee1a5866b0cda 0x4c609d85370261) (w 0x24cc48e899311e5 0xb8414f413b90d2 0x9a61e7885e8303 0xd0a14cc4490949))) (q (q (w 0x19da1a1c7ab0942 0xe441b6c67508ca 0x1126611890686df 0x2332247c38f0029) (w 0x191447944a18c8a 0x148632288e08a13 0x166e44382eb1171 0x22ec45a8579116d)) (q (w 0x54298884a8b67 0x11bc276868c8ba7 0x14f429d80148c8f 0x29d40ac81828d8f) (w 0x60e0218b3b01be 0x2cd233cc52d0cf1 0x13b43be46d185be 0x1b9e28286eb17f2)))) (q (q (q (w 0x1d403c80770029 0x22c427488b280eb 0x1e6396877880ef 0x1bae5f984f314b9) (w 0x23e2380c56f0f91 0x8dc4378909098e 0x1c0e11881b2846f 0x101a249c4c10925)) (q (w 0xdfc00a44c187b2 0x2ea457447218702 0x82c5b6476189da 0x1df65028bf28edb) (w 0x114425480990199 0x30403a4099930a 0x112c1bb8c288183 0x14dc28c834515d6))) (q (q (w 0x317c32c81c088a3 0x1f264aa84968f03 0x21a2414c46f006d 0x1f245a088358c8a) (w 0x212e322889e9073 0x225241ccb9b1072 0x215c44d88931052 0x191449949499146)) (q (w 0x96c10b8c569317 0x22b41cd8b030aa6 0x20a4074802d029a 0x316c62189fb02e2) (w 0x3a641a8858805b 0x31e20a6c6451239 0x252461b80e9005a 0x267c35886950e7a)))))) (q (q (q (q (q (w 0x1e0432c88390e66 0xe2c00a897318be 0x8ac33b825506ca 0x146409884e70ce6) (w 0xb629184510a6e 0x1a5423583311605 0x20a43a08747152e 0x241c48189050b06)) (q (w 0x17ec1b288eb10c2 0x317c32c8357109e 0x149c339867716fe 0x236447f88fd0a4a) (w 0x1fec44b88330f7a 0x4c42738523005a 0xb622885370a32 0x85e48185e51561))) (q (q (w 0x19aa12dc6170d8d 0x267c275446b956e 0x28f43bb44eb93e2 0x1ac65a0899f0e7a) (w 0x171c335831b1469 0x1ccc48e8a330df2 0x23bc43287c91236 0x4c427388dd1136)) (q (w 0x85c3c08c5f08a2 0x1d0629b85190cb2 0x2d40b88be9093d 0xcb6196886c893f) (w 0x127c46d811d11c9 0x226224fc3cf065a 0xcb424f88a3023a 0x219c0bc88de823b)))) (q (q (q (w 0x2254358885e82f3 0x139c0bc811d11ee 0x317c01684510262 0x146432c82170f02) (w 0x14641ab87410a6e 0x10ac495402d8a6e 0x163c0e8411d91ee 0x50c253417984c2)) (q (w 0xa6c3d740c7818e 0xa6e31c821794ce 0x702196c2e313ad 0x122c03a445193d6) (w 0x286c56f449f891a 0x33c08f84810a6a 0x171228cc09b0266 0x12dc25d863908ba))) (q (q (w 0x1bf400a853b0c2a 0x14d6188831702ba 0x126c00a8165096d 0x1d43eb809b0626) (w 0xa8c24f863f0ac2 0xb8429a80a10416 0x146400a449b84ee 0x284188831702ba)) (q (w 0x9dc24d829d053e 0x205436987b28937 0x1eec04d80cf0902 0x10a40fe451984ee) (w 0x1c0c2b080a500c6 0x1b4c31f84b90366 0x10a2052c07f04ee 0x6ce2df85c50882))))) (q (q (q (q (w 0x7f631c848b0912 0x1464151829f014a 0xc441c182550dfa 0x9dc03f82090f76) (w 0xca43c140a58936 0x126e13b83168883 0xf1e34083c70d41 0x16a28cc49f096d)) (q (w 0x183c00a405b858e 0x5642aa45358c1a 0x522afc62d0abe 0x278c40245338a66) (w 0x842306c14105e2 0x183e1d383ad048e 0x20a40b884d50aa1 0xf961f284ba89ab))) (q (q (w 0xe3c32886730556 0x2f92340cae70a5a 0x14c429946b18b32 0x31416f829e8a67) (w 0x9e413d80748dfb 0x19a4595866a84f3 0x1c0e322891084f7 0x213c4298ab90029)) (q (w 0x14c629880148e83 0x32ac3e785ef0c19 0x11aa306c3550f7e 0x3dc335435d86ba) (w 0x17ec3c440f78cda 0x1a4e349882888d7 0xda41b5831f0355 0x9a613488608357)))) (q (q (q (w 0x14c65098c390a61 0x220a152c26b0549 0xeaa3bbc8870b9e 0xa7a135c26b06fe) (w 0x28cc462478185ea 0xea23d9c8cd1186 0x59433947bb8702 0x23c46241658cea)) (q (w 0x14cc33b408f9152 0x123a091c1230f7b 0x48e2948123189a 0x21a23dfc7031161) (w 0x8644f88850042 0x238444286df1199 0x9ea36fc89f124e 0x23ca3e4c66b14c2))) (q (q (w 0x3ca010c9270042 0x133446447d78d86 0x105c5e0480590b6 0x216c5e88890882f) (w 0x227a41cc8c7118a 0x21a4488891d17a2 0x244c5e888a09327 0x1a3c41449a190d6)) (q (w 0x23cc4c984e90d1f 0x24444998903123a 0x31ba4ddc8e110d2 0xbac25a84b902c6) (w 0x4c0088ad907d2 0x265c26f49ef8916 0x10e41f249fb923a 0x30e4573852d17be))))))) (q (q (q (q (q (q (w 0x24121f2c48d093e 0x208449344399342 0x23cc4c9872f12d6 0x191449989031262) (w 0x184424083e50912 0xdfc00a884f0ce6 0x442410c6770702 0x22b45e8872f12d6)) (q (w 0x22bc4588859111e 0x184442788211176 0x19dc1c0837f002a 0x27ec4cb84890ce6) (w 0x3a2088c48107ca 0xe0639986f914fa 0xe044c986451735 0xe0650f89c309d2))) (q (q (w 0x2264458809310fd 0x218c48888fd11da 0x19d458981990702 0x15dc15c82fb06fe) (w 0x14ec3268651002a 0x18e44fd81110a7a 0x1204244849f0c7a 0x1f22049c3e5132e)) (q (w 0x52088cba70e36 0x256a1c0c6150c2e 0x19dc29e853b095e 0x7f2257c48d0916) (w 0x191a0fec49f040e 0x77c18042078b96 0x19d432686511626 0x18f431c853d002a)))) (q (q (q (w 0x77e2578093093e 0x217444982d711b5 0x77c33b42d791b2 0x10e621c891e83bf) (w 0x23ea257c6451375 0x23a443889251052 0x28dc62d48219282 0x1cfc3c589491042)) (q (w 0x12bc5cd495b839a 0x12be0e6895b0e5a 0x21720efc36d03bd 0xdb646c88dd1682) (w 0x21c44928b411215 0x1b2c3a58bf492b7 0x226444b8949114e 0x9a443346cb839a))) (q (q (w 0x120424484ae9293 0x1e2c4f38820895f 0x2e2c58649a18e7e 0x2bb42308a971012) (w 0x256c51b85cb0f1a 0x1374396836d0872 0x1b2c33985fb1342 0xe1c3a0853b0956)) (q (w 0x77c1b284af09de 0x12040e6849f0126 0x2d14328436d8912 0x1b7c47944398c9a) (w 0x13bc21c44ab9206 0x24c0ef836d138e 0x13a4519436d893e 0x231c46488cb1186))))) (q (q (q (q (w 0x12bc3228b58895f 0x12be4dd8c5b0382 0x316c2418c43111d 0x171c55884af0907) (w 0x26ec0ef83650f92 0x24c244836d06ae 0x191462344af8902 0x77c257850f109e)) (q (w 0x12241ab89bb093e 0x12be1b684810126 0x1942365c71b174d 0x442155c4bb0556) (w 0xd5c25783870e82 0x120404981df06da 0xe444f6436d8912 0xe462968b11149a))) (q (q (w 0xe4427784630555 0xdb429680310ce6 0x122c24f809303be 0x115c03e817c8127) (w 0x131c16b41df87de 0xaae46c885d11ae 0xb5e44982d310e5 0xb5c16682c910f1)) (q (w 0x217463e885685af 0x25a4360436d85ae 0x125a110c22109ea 0xe466368b411292) (w 0x28fc22bc77d146d 0x12be593809288c7 0x1b7e4ac81e70f15 0x120424682ed03d1)))) (q (q (q (w 0x22dc1998b6683d3 0x23844798937124e 0x120432685771206 0x2214049804903d2) (w 0x16a2246c4af113e 0x1964246864d06ae 0x186c356448d8126 0x289c45d44af8126)) (q (w 0x283c024471b86ae 0x127c31e82ed03d2 0x26a414b41e98126 0x19443ed83cf034e) (w 0x22fc279864d0aee 0x120445784891162 0x223c45d8c2110ea 0x39c38d88ab115a))) (q (q (w 0x191425781e90126 0x24e0498b27091a 0x47a0e5c2510395 0x1dcc18c834f013a) (w 0x1c4430c8559049e 0xe1c115867508ca 0x2f1c4be409d84fa 0xa5e2cc82610b92)) (q (w 0x8721a7c38b0029 0x55c229421d8a46 0x552244c3ad074a 0x149c35241558192) (w 0x1b3c355805103f2 0x28c20fcc7130e2e 0x123627483cf0b26 0x69c00b86811241)))))) (q (q (q (q (q (w 0x2224513892b10da 0x194462f88bb0572 0xe449f89330c8a 0x12be4838537122a) (w 0xccc51b8a070f39 0xf045b9455989da 0x161c37a80cd12d6 0x210446888311642)) (q (w 0x214c2ac8941013a 0x14f40d38015071a 0x24ac45188e50a76 0x289c4fc89970132) (w 0x14dc48a89210c9a 0x191445d8c1b1112 0x24cc2408039127e 0x289c4fc8098819b))) (q (q (w 0x1204066852d0c9a 0x24fc49986451176 0x27e445140998072 0x191445d8099095e) (w 0x26601c893f1266 0xa42037c06f146d 0x69c03740cd9412 0x19b428b87ce80df)) (q (w 0x1d3c3d58668895f 0x257a2c3c4af069a 0x136426b81290762 0x1be160806e8253) (w 0x10f41ed87350b79 0x24cc5138c08887b 0x1c6e13b863e8d9f 0x12433386210205)))) (q (q (q (w 0x192081c0df05da 0xe9c1d2813d045a 0xa0c1f946678896 0x147402a80748507) (w 0x147640288c287e7 0x1cd63fb881500e9 0x218446c87a311fd 0x1df648588fd118a)) (q (w 0x19dc33a86170a65 0x21e416288aa8f3b 0x1e8a3fbc80110ba 0xe3c2e9480586ce) (w 0x5c443845d390a6 0x22404c92511d2 0x12d24a4c6c718aa 0x70447f495b963a))) (q (q (w 0x2fbc46641c198da 0x257e45b888511c2 0x14c2436c6cf10d9 0x13a461f453190a6) (w 0x14f429d81fc92d3 0xfda0fec4bb0972 0xb4c51143f785a6 0x24cc37188e09343)) (q (w 0x1b8e442886911e6 0x47a007c00f023d 0xa0403a40118022 0x26e04d8074823f) (w 0x1d2140c48700e9 0x2f403a40a38146 0x2fe05f8074817b 0x1d2070c0e100e9))))) (q (q (q (q (w 0x45403a4117822e 0x1d60618074822b 0xa02061c27f023d 0x9d4368411f890a) (w 0x121e29b8b4c8503 0x2eba368c2750df9 0x9fc50746fd8af2 0x26a62458ae084ff)) (q (w 0x1d92245c48b12b5 0x57c64747658b1e 0x1146248845092b7 0x1b8a3bdc0c30ef5) (w 0x2cc11046e390f6 0x27629b809c8443 0x2502094c01b0251 0x12624e1c92508de))) (q (q (w 0x47c31f43d787ae 0x15a40d083c693db 0x214c3de43c78ad6 0x2bc14a45d38ba6) (w 0x60e17481828f7b 0x28261be82e30749 0x283e29d853d154d 0x97c395876714ad)) (q (w 0x12fc2c683cf0bb6 0x28462928ca68e57 0x22a2511c52d0969 0x3274250c4a10d02) (w 0x5ec17283aa8d03 0x19441758a6485cb 0x1b7c43b8a25919a 0x2992518c8d111aa)))) (q (q (q (w 0x233a51ac8cd144e 0x131c51985cf01fa 0x230c4668b2710b6 0xd5c46a84f31196) (w 0x290e29b88c7118a 0x135c2098643141d 0x275430585230cea 0x173c39488cf0d66)) (q (w 0x233451984970b8e 0x235427988c3079e 0x14dc46388c506ae 0x22444e68a788827) (w 0x167c15c82f710ee 0xd5c46a864d0ca2 0x290c20984c710b6 0x104e46188c51196))) (q (q (w 0x230c26386ad10b5 0x1ab620986ac8c87 0x232c52484f30f65 0x32a40474729918a) (w 0x3f4460408f8ba6 0xc6c04788c91052 0x19ac46786f90e7a 0x171c2e48733133e)) (q (w 0x23141e78a33092e 0x1a04464408f90b6 0x2354356808f09d2 0x104c46886430e52) (w 0x231446588cd1186 0x1532047c537118e 0x1c2439f839b189e 0x176c0dc8be28827))))))))) (q (q (q (q (q (q (q (q (w 0xf2402c80231342 0x126424b80b30156 0x137439686dd09ee 0xb4c13084c30826) (w 0x230443b885b02e2 0x1fcc30689e31396 0x23442bc87b1104e 0x1a0446484e906ae)) (q (w 0x231c46688cb011e 0x138a011c8c50a6e 0x149c508841307a2 0x5c451e872d0cfe) (w 0x49426180b50592 0x171c2f6885b1072 0x1fcc46087c9146a 0x23442bc87b1104e))) (q (q (w 0x1a0446484e906ae 0x231429b88c7119a 0x232c01180fd1122 0x21dc17d8ad88047) (w 0x20e4397896b12fa 0x232c3938891164e 0x233c464835711a2 0x191417088a880b3)) (q (w 0x233c2fe8c31024b 0x104c4f181108827 0x1a0401180590ca2 0x14dc466835711a2) (w 0x27ac5184023811e 0x233409288c11122 0x1944011808f1196 0x1664cb8a868047)))) (q (q (q (w 0x148c4c240238046 0x12bc60689ae811f 0x104c3a08a64824b 0x16446888cd0ca2) (w 0x34c3eb878a8827 0x13de4ea89850c5e 0x34c05382ad0951 0x1cfc36180f301ea)) (q (w 0x120427b85230a9a 0x147416981710076 0x230429f887710b6 0x8c4f588c300b2) (w 0x104c1ab88d509da 0x2242011c537118e 0x289c4e588a900de 0xd5c46a84ed0046))) (q (q (w 0x232c02c88c10826 0x8e43b8537118e 0x166296883d1371 0x8e01184a11191) (w 0x204209c74b1051 0x8e51280228943 0x16d227bc0e10559 0x1664537416782ce)) (q (w 0x14fe557897c8a3b 0x268a2ccc97900e9 0x2d940a5460d816a 0xa8a0a5c6030c3a) (w 0x5dc3dd41af835e 0x27240ad80108c3b 0x18bc0ad800e8c5f 0x190e01c8c848c5f))))) (q (q (q (q (w 0x19fe43585cf10cd 0x21c2340c777058a 0xb16340888d058a 0xb6445389f91909) (w 0x110c4468871059a 0x31cc44e4681858a 0xb144cb84428d5b 0x1ddc33f82d9190a)) (q (w 0x19fc1698aa50d02 0x1ab2162c6810eee 0xb541638c851396 0xb142e788e305b3) (w 0xb6446f46818eee 0xb6616287770d02 0xb1c64289cb114d 0xb6444688e905aa))) (q (q (w 0x9d459b42d5858a 0xde41bd801485b3 0x23d42e788f086f3 0x24142e789008d03) (w 0xb5459382c48e53 0x173c48f42c58c86 0x1f6c32842d59236 0x1d2e49380e70c8a)) (q (w 0x1ff23d8c6450885 0x173c49847b3958e 0x53c5cb47bb924e 0xdc2668b69170e) (w 0x1d2c33f81710b9a 0x743fe859d0d02 0xa242c5873d0e0e 0x1bec3c586f30726)))) (q (q (q (w 0x24a42ea883f100e 0x103c27680cd034e 0xc1432b82c50a6e 0x19343d987770652) (w 0x25d43a5867e803b 0x1ddc19484bf14f2 0x1a0432b87b3058a 0x162e3fe864d0b3a)) (q (w 0x2b143f0899b0865 0x7ac4cb83c10886 0x15dc00e8aa50512 0x1ff4326859d0eee) (w 0x39c32b87b3058a 0xb14593867e858b 0x103a00ec01d154a 0x7439485370b16))) (q (q (w 0x14cc339401d8cae 0x342219ca17058b 0x106a068cc49138e 0x1ff220dc26f08f2) (w 0x195c01c8c8501a2 0xbb417081ea8887 0x13cc26384568b17 0x19fc0f58729016a)) (q (w 0x103c1f88443154a 0x27e435686570a6e 0x148c1154457944e 0x8c3c787430a9a) (w 0x5c4266801d146e 0x103c2218aa509da 0x27e435686570a6e 0x2a541d981de803b)))))) (q (q (q (q (q (w 0x11dc2238bc283bf 0x14b40ef406180c2 0x7416a8061036a 0xfc422b87fd0cfe) (w 0x2ecc4a5401d8886 0x115c0f4801d1676 0x195c3d883f113f2 0x271c4a4401d8f76)) (q (w 0x255c32f4061942e 0xb5616f8bd6836b 0x190a221c4471481 0x20b200ec657003a) (w 0x14ac0a344578a5e 0x13061f484c088ef 0x1ff400e89eb0d01 0x131e32b8039190a))) (q (q (w 0x30844e5823910e9 0x22dc2be8b271156 0x289c45688b5098e 0x21d404187e48473) (w 0x195407382ff05ee 0x21d2297cc4b1156 0x14bc45b89e10afe 0x131c51388b50472)) (q (w 0x22b42be88b68473 0x3232297c8b513d6 0x10cc08f85290abe 0x139c18d8459094a) (w 0x15a432d865d0782 0x1b6c32b89f1138a 0x22ac0dd825903aa 0x196c1e08c908377)))) (q (q (q (w 0x9664f889c50ad2 0x514076860713b9 0xf34053875d043e 0x2944254878d179a) (w 0x2a540ef8beb07de 0x8c52a845901a6 0x1844dc852d1162 0x6ec12c86c10a6e)) (q (w 0x1674456803b0902 0x1eb441186570c9a 0xae445588590fde 0xd3c33b41bb916e) (w 0x6ee0dd887483bf 0x22c4276808f0a99 0x1cf407980d30a6e 0xec26682590d82))) (q (q (w 0x27ac456408f9166 0x6ec4598171011e 0x194415c8ac710ea 0x216426388ab0a5e) (w 0x23e45a88b90472 0x8c44782b90881 0x22dc03089f50ca2 0x6ec56388748377)) (q (w 0x23e26388b5011e 0x2254475897510bd 0x25d442a41bb91da 0x87e439887f10fa) (w 0x52051c0a30e1d 0x3c607881651082 0x2b9a0b2c6451161 0x18b400a855d02ae))))) (q (q (q (q (w 0xd3e29686130c22 0x16a417a809317a9 0x19341a786510a5a 0x5843ce4093820e) (w 0xc400a41618e22 0x1934083834f02c2 0x143c277840082c3 0x26dc28c867707ca)) (q (w 0x24c296864d02c2 0x3ec1f2817c82c3 0x11cc4fe83f9096a 0x24c0b0807d07d6) (w 0x1f6083852d0ca2 0x8a049c2550ebd 0x3ee18d83290622 0x18ba0b0c6051879))) (q (q (w 0x13cc4a7434f8266 0x127c40980bc87cb 0x2f341ef84a887df 0x2f4445143f9955a) (w 0x77a200c91510da 0xe2436341df8a66 0x602220c6730cea 0x8ec341418184ea)) (q (w 0x11ce3118629042a 0x24f21a9cb7b06a5 0x13be49b89410bfa 0x9843c98a2710d1) (w 0x296c18d89f511c2 0x1e4434a85a3110a 0x14dc48889270102 0x5bc19b89ac8a1f)))) (q (q (q (w 0x9845378a4f1636 0x202c3e688e10582 0x143c45b89f5110a 0x2d444a28199034a) (w 0x137454b869516be 0x2043c5878d0f22 0x14dc03e8911101a 0x17f43008927110a)) (q (w 0x141427785a30aee 0x1e4c513886a834b 0x168c44388e304c2 0x2afc4cb8a5b0636) (w 0x15ac4bd81991142 0x1e2c3c884dd0d2a 0x1f4489880d0102 0x24a449888870a6e))) (q (q (w 0x13bc2d18577034a 0x16a20d2c0990a0a 0x143e39b86c718ee 0x147a294c5fb16d5) (w 0x1fe40cc8a5b0b02 0x14be24081eb1722 0x294426e83c116a2 0x2ca4191878b120e)) (q (w 0x24ac29488e507c2 0x133461b850f0046 0x1f448a892109da 0x24e447b89330a6e) (w 0x15dc2fd86cf10da 0x238a287c4ef034a 0x24a458389130942 0x23cc2fe88f48943))))))) (q (q (q (q (q (q (w 0x1f4250880c8a53 0x13b420944a18bfa 0x238403e880d15d2 0x21a2209c4a11222) (w 0x14a428284130cb2 0x196443544a189de 0x13bc20984a10bfa 0x14dc57785050a52)) (q (w 0x6960d2850f0b52 0x5521fbc4cd07ed 0x23a2082c2f7020a 0x24aa0aac8db09da) (w 0x104e49389290bfa 0x128633988410d8d 0x8b424444ef8bf6 0x442244c7ab00a6))) (q (q (w 0x22aa088c07d0a6e 0x23da287c8b91932 0x17f459745298a52 0x13a408e455d8276) (w 0x1d0c2ae89151242 0x104c4c487511356 0x1124481411d8a52 0x78c0cc811d0893)) (q (w 0x3940e0811105ea 0x14dc2bb80470b52 0xdfc220852300fa 0x19cc363824704a2) (w 0x4460d285fb0cea 0x26408ec5fd157d 0x5c4261870c8a53 0x2474434895f09d2)))) (q (q (q (w 0xc6c29489331222 0x1e5a224c44901ee 0x3540a8455d945a 0x157425e8951021a) (w 0x1c1c382846d0d9a 0x5c41308c050ed6 0x21a445b88850bfe 0x210c4058911123a)) (q (w 0x14a449989310f9a 0x171c54d866d09ce 0xc041ae8449182e 0x15dc08885a30ca2) (w 0xd94291807d0a6e 0x8d4220802309de 0x19d433986c706fe 0x238206ac1a50bf6))) (q (q (w 0x44647288e30bfa 0x2afc08e8c811109 0x1b3c32c89cb128a 0x8c277841301aa) (w 0x1b1c1bf81110882 0x19342fd86750ce6 0x2acc22184a881ab 0x1a440bf41118902)) (q (w 0xd541d283ad02ae 0x1cc011411d85e2 0xe141c1801480e7 0x175c5fe41518622) (w 0x55e48c88db10fe 0x16fc2e1845f0851 0x82c3c4876c82ff 0xa8a0d2c2770e6a))))) (q (q (q (q (w 0x9dc2b1829b00ea 0x5760ae800e8537 0x129a1c1c5a91415 0x58c1fc43a5817e) (w 0xfe62408a950972 0x3ce0b882d301e5 0x11fa07cc0f90559 0x31ec3c54413982a)) (q (w 0x102622284088853 0x85e24082170149 0x5fa214c4290101 0x12a2221c0130ac6) (w 0x88c19e4445817e 0x1a9c35186ff0d3a 0xcf65b786688447 0xf52224c52712d1))) (q (q (w 0xfa4204445f8762 0x1fe4022807500ca 0x47c08c8b910952 0x11a4292854a8813) (w 0xf642b384a888ff 0x13be2eb883e897b 0x2452294c1cd1511 0x14a22aec9211406)) (q (w 0x14dc4e2865700fa 0x7bc5bc8b908a53 0x182c33a83650612 0x280c487430993d6) (w 0xc242ae85d71236 0x14a4194865f09ce 0x131c29b807d0d92 0x2c7a294c9c500ae)))) (q (q (q (w 0x2714194865f0072 0x245a2aec5370a52 0xdfc162455f8072 0x1f544a942c58cea) (w 0x182c083437f9022 0x271402b84c70aba 0x9ae13585328abb 0xb1461c86150029)) (q (w 0x2eac49f42c5908e 0x27142ae852900ae 0x31c27f40578072 0x2f5c59280270952) (w 0x136a013c2ff0192 0x1aac20e81090a4e 0x11cc13186e90e3e 0xf6425440c7842a))) (q (q (w 0x98e1ec84a48213 0x1b7429c857f1495 0xb1c1998c410e12 0x13c40e81cf0512) (w 0x1a4026806b0096 0x77440b447380ce 0xa8406980a701da 0x208c13a82e1131a)) (q (w 0x7540cc81b7037a 0x224042808716ae 0x1ac025804f103a 0x207c0338069009a) (w 0x20fa042c6dd0d86 0x207438480850afe 0x134035804b009e 0x216239806700d2)))))) (q (q (q (q (q (w 0x31041918061104d 0x289c4114085810a 0x21416982c1102e 0x3b63228822810b) (w 0x12c027881d132e 0x19c034804d00d6 0x216042882b03ab 0x1d9c4e28081107d)) (q (w 0x22404584ef0c52 0x20742c2883b0ae6 0x134035804b009e 0x214424806700d2) (w 0xb5c525408580fa 0x289c40b89f9132e 0x1da436e86451046 0x21242c281cf1746))) (q (q (w 0x12c027881d06ae 0x19c034804d00d6 0x307a0e7c08510a2 0x20ac40f831b0572) (w 0x49425786510a72 0x13c025804d0f96 0x224035806900ce 0x19d41b2835701aa)) (q (w 0x21442881cf0bf6 0x17041868aa285af 0x19ac13d806312ee 0x20cc274876b0b8e) (w 0x19d4339852305ae 0x22c0e785fb01aa 0x21242c28089010e 0x12c027881d06ae)))) (q (q (q (w 0x19c034804d00d6 0x14dc2b9807d1076 0x4e2042c08510a2 0x120459e85b502b2) (w 0x13c320881c810f 0x1a4026806b0096 0x216042884d00ce 0xdca09cc2750779)) (q (w 0x6c4285415984fa 0x47a0d8c0c900e2 0x1c60d88071035a 0x2edc25a81ad093d) (w 0x73e3fc84bc8363 0x77a16bc11500c9 0x77e2198a170c22 0x5dc30e80530ab5))) (q (q (w 0x106c1378611002a 0x11e41d08533001a 0x11d400a40538b42 0x11d457e8554861b) (w 0xe40ea884c86e7 0x12fc01e842a83ab 0x15f4042808b09d2 0x1ac025804f103a)) (q (w 0xf3c0338069009a 0xe403e884c8117 0x21456c881a8743 0x20fa1dec039109a) (w 0x20dc1de882f0116 0x75441588330a6e 0x2ba2045c3a11076 0x175c2b98a571592))))) (q (q (q (q (w 0x214441785391092 0x39456c85770b3e 0xe8441d808b0ca6 0x19c027804b009a) (w 0x206c044806b00d2 0x22601c884d010a 0x206c04482eb01d9 0x207401c884d010a)) (q (w 0x134035804b009e 0x102025c06700d2 0x660258019172a 0x22d2020c5011645) (w 0x192026c8bf0c56 0x80c08b81130842 0x127c31f404f8416 0xc4c56e81170ac2))) (q (q (w 0xe440840678716 0x1e241058b8c80d3 0x216174827e80d7 0x9dc5f382430d8d) (w 0x1c8433a4089867e 0x74a045c60b109e 0x313436340ed8a76 0x19142f287ee8227)) (q (w 0x194403441d380d2 0x1b6c54187fa83ab 0x1fac0d3802b002e 0x15fc0ea82b905c2) (w 0x1ffc40381d30fce 0x1f8c03e88030a6e 0x1a432287ef144e 0x285400a402b9016)))) (q (q (q (w 0x18f4064810880d3 0x8b4307410984f2 0x9ac11f41d3875a 0x74c01441d582f6) (w 0x3fa014c3550c1e 0x12e205ec0bd0066 0x271c03440ff8c5e 0x74e29b872680d3)) (q (w 0x237c43c8c3311c5 0x1234456423f91c2 0x22c445a88b310ea 0x1f1c21f84428487) (w 0xac0258a2c84d7 0xbe025802e84ff 0x1a8219fc04b0d3d 0x12c35143a18096))) (q (q (w 0x1460258050875b 0x1b21dec04b0d11 0x1aaa036c02b0096 0x1aba210c04b0056) (w 0x2542219c02b0096 0x19f2239c02b0096 0xac34244758056 0x6015800088f3)) (q (w 0x5ca257c02b1635 0xac0a741738056 0xac025805c829f 0xac0258a9c80bb) (w 0x12c01580ac89b7 0x12c0158b7c815b 0xac02584e289df 0x2ee01580ba89c7)))))))) (q (q (q (q (q (q (q (w 0x13fe015804b0c4d 0x1406015804b17c5 0x142e025802b16a9 0x13ae015804b09d5) (w 0x4a20d5c02b0355 0xf1a094c02b0096 0x105a1e3c04b0056 0x7e220bc04b0056)) (q (w 0x5820fcc02b0096 0x52a0b0c02b0096 0x88a0a5c04b0056 0x12c1bf42238096) (w 0xac02580c686ff 0xeb405484788057 0x31e210833e8097 0x14a64958357125d))) (q (q (w 0x31fa29cc475067d 0x181462845558662 0x37c64587388ab7 0x15ce263865a8abb) (w 0x27a2dac3dd1721 0xe3424745c182c6 0x22242bf8932891f 0x17342c787de8b9b)) (q (w 0x175603a84a68b9b 0x1bb216ac27505a9 0x8b43d541ad835a 0x134208ec11d1382) (w 0x14ec0a3422d80c6 0xd0e1a1811e828f 0x203a268c46f09a9 0x7861dd84c103c2)))) (q (q (q (w 0x105a1ddc0c3056d 0x472260c16f02d6 0x2e0c1fc411d964e 0x9b415644d5888e) (w 0x14ee028871684db 0x105a1a8c3510559 0x3d220bc1f503e6 0x5c416980f3012a)) (q (w 0x10cc36c81be812b 0x26bc28887ce81eb 0x214c1718210837f 0x8461d383a9162a) (w 0x8441d3c37d1629 0x19ac3e785ef027a 0x27a445e42118cda 0x24d455b85f50466))) (q (q (w 0xe9c57386670896 0x846335866d0422 0x5fa080c1010505 0xd7c13d8225050e) (w 0x19a4335814314c2 0x58c0af89de82ff 0x19d42328c4d1712 0x17ec3394163870e)) (q (w 0x2e443fc851e8467 0xd44559435f8902 0x17943df43519722 0x10f41ed87f0874f) (w 0xf6e5c88ab3055a 0xa44d7813d01ed 0xa61ab82f106aa 0x21fc487857f1221))))) (q (q (q (q (w 0x11ac567413d874e 0x2fea235c31b0692 0x22c2288c5d704c2 0xc222ffc70313f2) (w 0x1bbc2738af30d2e 0xb1c0d387e10dca 0x8c1c387be8613 0x243430586750612)) (q (w 0x243c1ab891900fa 0x17fc44c80d111b6 0x20a184c3a710fe 0x34446d8309081e) (w 0xd5c48c85ff1132 0x4f41d3887f121e 0xc5431e84ce8107 0xc6c07d8b2709ce))) (q (q (w 0x20942b981ef06ee 0x1e344c086e715ea 0x55c3a4896b0eae 0xe9c43f828912fa) (w 0x1f432b813d121a 0x244c48a890f0bae 0x222068c08301aa 0x27d444c408985e2)) (q (w 0x96441240d181a2 0x236c5318767138a 0xe9c43f80d501a2 0x175c03e813d121a) (w 0x3460418915121e 0x1d40d2815d15b9 0xa74151829b0196 0x205418d856b0332)))) (q (q (q (w 0x2a4432e40cb84ee 0xc8c052802281f7 0x243443180fb0636 0x98406885d700fa) (w 0x20c48a86df1132 0x2961d3887f121e 0x12b4050818f130d 0x10145ec82a1045e)) (q (w 0xbdc02486530212 0x1f405281050192 0x1b7c44c80d10cae 0x243c46d8083122a) (w 0x1aa052c3a710fe 0x3141f7806b8ac6 0x298c2fd80d10542 0x66409e878d152e))) (q (q (w 0xbdc32b891113b6 0x21fc46d86df1132 0x20943c584dd074e 0x245448785d7014a) (w 0x31603e890d0106 0x2444062827502c9 0x20c48a86df1132 0xe9c43f890f11b6)) (q (w 0x22c413b8072818b 0x6640628a5b053a 0x226417b891113b6 0xe9c43f88db0dbe) (w 0x1e4434a878b09ba 0x243c2eb80a5104a 0x1f44868083122a 0xe84120814e80e7)))))) (q (q (q (q (q (w 0x3ec5e28b99066a 0x218a062c2d314d2 0x29bc23680c500e6 0x2a5c3a1869514c6) (w 0x20943c6878f0f22 0x1f0405288fd039a 0x1f432b813d121a 0x236c130890f0bae)) (q (w 0x20c48a83a710fe 0x74a039c0d101fa 0x1f4655811d0052 0xaf44cb88b08053) (w 0x1d4c37c81a70522 0x226443f891312fa 0xe9c03989190052 0x2964878083122a))) (q (q (w 0x3263358ab701ed 0x20c03e80a50636 0x1efa052c0731232 0x19ac336848905ce) (w 0x218c16682910636 0x1d4c37c80a5164e 0x1f448a891312fa 0x24640148899034e)) (q (w 0x21fc487808300e6 0x22c2014c0fd074e 0x1ce48886450e82 0x2884384876914fd) (w 0x3642ff8898814b 0x21fc01488db01aa 0x20c48a890f074e 0x157c014c0731226)))) (q (q (q (w 0x18940fc83d280e7 0x17f458285b1156a 0x34635f84328107 0x1eac28382010885) (w 0xf0422240f78a2a 0x4840ff41058ada 0x14543d585071796 0x4761f68ad48213)) (q (w 0xec5b480d10129 0x2bc05b8538812b 0x26c1c5801081a3 0xed414f83110266) (w 0xd3c4e9412184ee 0x60401183870fa2 0x18ba099c31b0646 0xe2c62c413d826a))) (q (q (w 0x17f44b0414f80f6 0x250c49d893f126a 0x1e603c873e82af 0x1b1c00a80dd1309) (w 0x304c2de87a10c2a 0xd7c5c88063087e 0xe02031c07d0a6e 0x18e031843d04da)) (q (w 0x4442b08563017d 0x2cec1cf406380c6 0x8d426040bf8902 0x2fc29186c70a9e) (w 0xf041098b9109ce 0x321c4c085950ad6 0x1dbc26e85eb0e86 0x141431187690ece))))) (q (q (q (q (w 0x14dc01487d9125e 0x35403e89251282 0x160c03e89c3127a 0x24dc03188fb1282) (w 0x2a5c358803c817f 0x28cc395872f0bb2 0x160c497877907c6 0x7344e188fb097e)) (q (w 0x250429b80bf1216 0x24dc47d807d124a 0x176439e814a807b 0x1de4519872b133e) (w 0x242c25f803d125e 0x1f6449b80bf039a 0x23ec03e89250a6e 0x2c9c474403d9282))) (q (q (w 0x290421e403d807a 0x17ec29b80bf86be 0x1d2088c07d01aa 0x12a42de89790ac2) (w 0x1d6223843f03d6 0xf6c1168c130222 0x3542fd85370902 0x1e4410411180fa)) (q (w 0x21c426681cd1216 0x1d203cc92511f6 0x14dc1ed80bf0902 0x1d628285c700fa) (w 0x8b44bc871b0419 0x2e440f5874d171e 0x54363826d152a 0x141403a86150c2e)))) (q (q (q (w 0x120403e85370b8e 0x2e041d984f680eb 0x321c1a88b91152a 0x154426884e70a46) (w 0x1dbc2f587431052 0x44403a86230ece 0x13344e180290902 0x24bc2c6892510e2)) (q (w 0x2024474894111f6 0x14dc03e803d00f2 0x193417d85a8807b 0xf601e80798ca2) (w 0xe7a05fc4d506a1 0x24dc4e38675091e 0x16ec1fa4111807a 0x44430886130d8e))) (q (q (w 0xec079403d807a 0x1d0406a8ba081e7 0xf42ce85a313f2 0x4461c382ae807b) (w 0x185411282a90b85 0x16045c683610ec6 0x14dc52d82a1027e 0x7220a5c63904ea)) (q (w 0x265c01e41658316 0x2f42b0871a807b 0x13840cb40bd893e 0x16fc0e5841f0bce) (w 0x82c15789830366 0x1d6c05e80130ac6 0x4e29b896f04ee 0x193449b803d073d))))))) (q (q (q (q (q (w 0x2c0428f8ab2807b 0x2d74188809b022a 0x1b4c00a83890412 0x12040a3896f0506) (w 0x2f603e853713de 0x6065b9849500b5 0x7dc0c5c1f30a71 0x62a0c7c419082a)) (q (w 0x10aa0c5c419082a 0x22740cbc4e90d1e 0x228c42b8895112e 0x191437141a59136) (w 0x9dc3c082a30332 0x27445fa80230636 0x30120d9c0a709d2 0x10ac56241cb9726))) (q (q (w 0x13a4414873f0e5a 0xd5c4c541d38a12 0xb0c1b387a3007a 0x25540c341d383a6) (w 0x13cc47784911236 0x25642eb8a2e830f 0x226c48d89550b1a 0x7ce46e88ef0922)) (q (w 0x178c38e805104e5 0x28cc39782210bc2 0x704230803b05a6 0x18c444089cb10ca) (w 0x15f424889550f8a 0x61c477891b1242 0x14dc48e8029147e 0x31e20fcc8dd0922)))) (q (q (q (w 0x7cc4908c210206 0xa2081c49103f2 0x25c429b849108c6 0x7e444d81030382) (w 0x273a081c49111ba 0x8ac0ac89d708ca 0x720acc63505ce 0x247451f8a330116)) (q (w 0x704477891b0a6e 0x248200ec1030922 0xa200ec01d030e 0x40c593801d0a6e) (w 0x8a081c9eb003b 0x306c440418782b2 0x7ce44d84dd12f6 0x198c46e8329030d))) (q (q (w 0x226c0f9878b12b2 0x40c49085d7003a 0x124451f8a0b030f 0x246c29b891d09be) (w 0x28fc0c384de83e7 0x124429b891b123a 0x4e45138412830f 0x4e61708275137e)) (q (w 0x9940fcc24b0391 0x52c1a4846b00d6 0x276c31c819914b6 0x17ec40684dd1436) (w 0x98432d8adb0f16 0xb8409c88dd0266 0x28fc0c3814d1166 0x168c4408537123a))))) (q (q (q (q (w 0x246c2eb81f30aee 0x248400e84910cae 0x28dc455401d8206 0x10ac45a406b911e) (w 0x25c05c4103915a 0x126426c8a6912ba 0x1e3c39686b30e86 0x125a09cc78b0f0a)) (q (w 0x68c0cd83cb0252 0x217c057872d0d66 0x1e2c3c280cd10aa 0x2341998a3d08c6) (w 0x8aa094c4f90922 0x2d6c535414b82c6 0x142a094c4f90252 0x215c3728b6114a6))) (q (q (w 0x112429283c3012a 0x4a435a84970796 0x1cb436187430d2a 0x279c3c5878f0f22) (w 0x195c15589cd09f2 0x4a6248821f0376 0xe44396878b1049 0x14dc00e84f90922)) (q (w 0x4a61b6812882c7 0x175c34a857b1925 0xe440b185570e66 0x58e00e84f90922) (w 0x12440b181a51125 0x235a0b1c5370052 0x61e47288df0d16 0x289c2d48a0b02c5)))) (q (q (w 0xfb42454163932e 0x2efc070848f071a 0x1bb40d681db131a 0x1e2c3968499014e) (w 0x7427c813317ea 0xbac32985370052 0xe44502808c8337 0x61c0b1819b034a)) (q (w 0x7427c849118da 0x265c51385370052 0x28dc64a857a811b 0x18920b1cae90cbe) (w 0x175c0208553018a 0x130c0b8858504c2 0x215c43987a9113a 0xc589f2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,16980336853),(2,136905372393641),(3,855785096552530079),(4,136903023509662),(5,11364333820037950775332),(6,8892402623947866644649),(7,981874339568910491),(8,981891931754954907),(9,2810220605636402412271703642517627016337227929),(10,13825851550),(11,29319808815912930834153497),(12,2804229382568962916361),(14,1121519460906958933),(16,7379508369785925451861),(17,16711630906),(18,574462515688425413388788842632),(19,5111783781967490223461680637354137),(20,16711893082),(21,10160536686659991970354464988433234930675891394716176240288979575353155588),(22,9187487476534151176361),(23,255039224581425708654999519236),(24,1843375),(25,106663500783767),(26,873804443334140073),(27,106389051208812818109833241),(28,121),(30,16913473660),(31,145140366901257),(32,12544348975607159889997),(34,11275534473),(35,13423018121),(36,13423149193),(37,1541626553982603198926382958813188),(38,623982232805936190179504726070),(39,8670884048183659585691),(40,1842014031989407748),(41,1085491218744877225),(42,855785096552456355),(43,229256563482677),(44,1843413),(45,15385039456773815476244),(46,30528513202539431115063314),(48,16712081595),(49,76171514195263462844203161),(50,13691617436),(51,1058449279075893407),(52,132506050896030),(53,114855037232868172682199094),(54,222656339492894),(55,37782658519626954576404521),(56,8301994199407677218969),(57,1785946),(58,76171514195251367343489133),(59,8265123229802445840438),(60,136905305424065),(62,2040033),(64,14020088508101866299483),(65,10160590702404217831925931578192602464210466129119115970232543007788515332),(66,100616656674969),(67,75263897371727974032941192),(68,136902151200949),(69,16175161537),(70,75264487717082326685950037),(71,75264524655613617137229878),(72,4612172439626495467540),(73,131405465510039),(74,3568500364134525647802731632209790901890039833),(76,16107774064),(77,106663500800149),(78,1139542662825074871),(79,819753549076562071),(80,11476992165),(81,1053948977379295387),(82,2292179711696922245095630364344356),(86,20771479618803674398715927390476025860),(92,10182836931263069331474),(93,3434452248608184778661538516841414215388512260),(94,343046002905470158547903775305201643495576),(95,8597142115033665683608),(96,959373384130732181),(97,13020618931),(98,275402449326922959191368424147271830519186213424341044),(99,23576857594774246886965252),(100,76473413581746148623417532),(101,484601639795197036316535096643825431257149),(102,4612100382582213353508),(103,116558635663509),(104,210472778704296257388619669508),(106,136905305702511),(107,7416487440072240963742),(108,34156213169750180115161129),(109,905329640121639065),(112,106664910143639),(114,139104932765865),(116,12215058456),(117,810737553594581141),(118,16174932158),(119,14966702247),(120,15973753015),(121,693275741697894364183554891798),(122,23576045938032805247467550),(123,9335115480016541622435),(124,7859213803640054816917),(125,309517654397435780976500613145),(126,16712032449),(127,981900180776517787),(128,909835989534859443),(129,102766074184581428340760630),(130,7221065244832493839058218716536868),(131,1949921),(132,76472712510875411835805852),(136,1071985916481298595),(137,16175063223),(138,873801142919995547),(139,873801142920011931),(140,117111143178393),(141,72846340826355751168843929),(142,8670987643621889048771),(143,14295916706),(144,4746623645938032737936500185186466),(145,16175079607),(146,139103993241781),(147,869299193969426585),(148,1373279149853500334524534603085175718900995756658031812662),(149,96717644530285398955630619),(151,129660688624812113319378964),(152,139104932552885),(153,75263675875685049490219069),(156,63310081484496007080816323316106666036),(157,7140002459411470252413326398783553),(158,119859452272791),(163,14295883977),(164,14905252970223303507998),(165,136905372426423),(166,15033172023),(167,8633918497493796249754),(168,7600905337914900496554),(169,932356736383549611),(170,9298140903428007370816),(171,76171477301774759427014698),(172,136902151200951),(174,981889733067243675),(176,1765473183786131486),(177,7707909918641572476003928802811969),(178,95668787273893),(179,1121496922797965345),(185,23576414872910430543773720),(188,732894659137884303668652851236),(190,8302034746648669962392),(191,42041622597264557312863140889874579636),(192,69293230073153816623418761080763392036),(193,67707594436259282295267481),(195,72542928739267088745144384),(196,1878024136908111907),(197,2170443155347414701820859834843140),(199,264946674236744958717963943940),(201,855787295844130979),(203,279804977834519436113750794265),(206,75262569062031781549850772),(213,279803768318286905440125542404),(215,6936791021115491508372),(216,4503219878435945123345516708692119),(217,2329614738359587430347546105576185839619971493028170227733),(218,37782326356634788933599264),(223,1139539913441976476),(224,1008922878186553433),(227,100617059328150),(228,95668787273890),(229,106691872982036585170411545),(230,1135030266031145053),(231,64383048432321251893477528),(233,5050815196644788903590704259194905),(234,8892344063958034350233),(236,7010587002960048496790),(238,100617462005913),(239,16175079611),(240,68614399512964842432962729),(243,15532721522146049171497),(244,1121512319115255988),(245,959376684947505304),(252,94019519832226),(254,130857655910550),(259,309519166034514820556311453769),(262,71335294344902343740719266),(264,9335169525958969884792),(267,616565171815176986611338772632),(268,11806407135271382786080),(269,11806208971939237896224),(270,552155413402362908068916043801),(273,1814567518524178328518383081203470482805853223772391407620),(276,309519166034519324153791078441),(277,14899699895),(278,1135030266232520877),(281,1818735),(283,1117009269243445337),(284,9187564044870682124342),(287,107603031886711988440006692),(289,554663031436536737427056402486),(290,139104395993269),(300,15385543892921121308773),(301,16040943839),(302,9335169511115562352746),(305,990909030104375491),(306,102816686727334),(308,7822320290747986255896),(309,71335294322393141763981475),(312,8855450587356359884960),(316,13020602547),(317,9335115473969026334924),(319,856686849419560108615469981700),(320,104465887043737),(321,13020651699),(322,9335174003719872667816),(323,8670929088578986623156),(327,792339358213227732735833317417),(331,279806791370849825647346753577),(332,1067474072261771469),(338,8892199939423438495904),(342,117111411744918),(346,869295345141883040),(354,15772426433),(357,7859191281793493180569),(359,810731503931039785),(360,15100993689),(362,959370087005331609),(363,7527145383217088184475),(364,7600927854263769931926),(370,8301904132363267735705),(377,15168348338),(385,842270998262964375),(389,11584848044704527540250),(390,1085491219281592478),(391,11363487116369903132708),(402,11363460092572981370921),(403,11363460092572981239833),(406,869297544702009494),(412,4612167960768899620909),(414,139103993299131),(415,1747438439814627332),(416,112163139592379),(417,1139532216055521461),(419,1121499123700572329),(424,990909029433131160),(425,623979815249778180857485525141),(427,16980582641),(428,114856217869494648656535611),(430,1139542662825025693),(438,864790095777169465),(439,113812339900598),(440,16913465468),(441,8892375602351377604784),(442,37783101291044111387164719),(444,113262651236535),(447,614054530138126393590352691218),(448,16040943774),(449,9187559522581370806440),(456,841863307161880392237333520437),(464,1769956437951479812),(465,58035302093306951146840084),(466,8117526774614573990041),(470,1783467236833591300),(477,873802793596797078),(478,1805985234970443780),(479,869295345343258793),(483,65305546098179376534503584655198011396),(490,11953940561512800755778),(491,227807566732740204126902845448),(495,112163609419970),(496,14020606465495427686492),(498,37783101295547712759570500),(505,873802793664045225),(507,279805582297433740430358683673),(508,7859231819688704393368),(509,68010268698594050414518432),(510,579420018538358008603005010004),(511,1121499673456353443),(512,841874491201748636660444962901),(516,64382716368401679103885474),(517,614090802709476361153528791192),(523,264946674236744958718098243588),(525,8892393616748611903657),(528,213860246470686),(529,2810220603309786844996031346393257847032684604),(530,11364059142800201285734),(531,1062978719374139562),(532,37783101291044113534902308),(533,12544240887017348177993),(537,217708537167902),(538,136355549347945),(539,12986998773583127879712),(540,9187564021782884548760),(541,4888650045274046749079483991851178),(544,1949883),(545,8707921668563799457955),(548,106389051204313617334280223),(552,9187564039373056581717),(553,1008927823371681944),(555,123709152485535),(556,9298023806544864845878),(559,11953940561513002106949),(568,111225344855154133039898672),(569,215509513912350),(570,1751936541212688388),(571,123709354008777),(572,1787965338231652356),(573,13134644787066249257001),(574,1080987069898670284),(575,106389641527147773230252111),(577,864791196094103609),(579,123709353844919),(582,32644723808797074385346601),(583,13825990839),(585,1117015867118518361),(589,846779546430947482),(591,1728674),(592,1949879),(597,64080448001998225197564006),(599,279803768318201326599764410372),(600,46526712268979888977657174882410242056),(606,64383048432320701130834072),(610,945865886266835094),(611,15704498285),(612,7464421968194166824600752930734177),(613,1117015866313211993),(616,7139687984254075314605736073895961),(621,8376907545761727824966402764660740),(622,3449189),(625,279798025736176287515788148740),(626,842274297670344867),(629,8458032231207030175588179803283484),(631,3726625146794364149781),(632,12544195846072802320452),(638,139102986444987),(639,4103490942438477475053375112721451581448617988),(640,250089580155162485648684892164),(644,13422362679),(645,188186835202940982906828505092),(647,579413973540325053982940028982),(648,309519165702284252952962465833),(652,14899495062),(653,76171514123193772030501000),(654,111225344855139287552237609),(656,12885426231),(660,136897520074852),(663,2810232853475117745237260787462912634747289637),(664,129207717339319),(665,15101321390),(666,132507192090782),(667,219),(668,22972025741072761161400324),(669,1463711663290286084),(671,279806791370683183114479804452),(675,68311909709049317496742046),(676,864783495015989297),(682,96717644530288698027581469),(684,37782658542159247035506729),(685,111225344855152483705036847),(686,9150589463893497815160),(691,878300893853974677),(695,1603340847951945733),(697,208922913775708),(707,139103993241787),(708,13423149161),(709,9187437925392304251063),(712,3657463786142335804643263436271428078085144609),(715,309517352424397441532596756548),(716,8670929096825860694165),(717,9187532492732100952104),(726,614074481177551579073395228692),(729,131953610006582),(730,120960574922953),(732,124258908332215),(736,1004402784475480215),(742,131952670482533),(744,32342603052375556594769997),(745,15772426423),(746,8117526774614574145698),(754,16711606441),(756,132507057873052),(757,3416427),(758,139104127639708),(760,139104395894965),(761,8191313736064663044254),(763,1067481769648562348),(764,4612100385330925314068),(771,13355929156956256428111),(772,940910601334190783687191593080),(774,12581062295028123336729),(784,75263897277147433921618056),(791,119857237680279),(792,136905372377257),(793,122059281047731),(794,15973490875),(795,16644472884),(803,309519166034519324155938824265),(804,13893181590),(805,13825990843),(812,16711491737),(816,309519165960660268824035516457),(818,136905305424040),(824,1556591),(828,15973753022),(835,96718234826099056934559785),(837,4612194980717128228937),(838,37783101322573159686963280),(839,103065095523207541791662105),(841,2292179711696774792747378056495129),(842,3547457),(843,3383611),(846,3252489),(850,12765583799854018551837),(852,126940605530679197676290068),(857,3383643),(858,12544348973408136634373),(860,3252501),(862,3350805),(865,3449113),(866,240188176162224716727684694036),(867,1826990),(869,42041703731857149928325598032344596660),(870,3416411),(871,136905305038960),(872,846777347407585433),(873,129206710657187),(874,1013431975909269657),(875,122059885240521),(878,3449129),(879,4612194980714980483113),(880,3547433),(881,732933046185684413472217808932),(885,37782916769553033279799316),(888,4612100382582213353492),(889,3449141),(892,3547445),(893,1711436584387829820),(894,13134590743870720876589),(896,195720318353413),(904,131957436268703),(906,3252549),(911,3187019),(912,13826007231),(917,279804977834523939713378164781),(918,3449173),(920,27808540860932401333182484),(923,130856783405239),(928,1925303),(929,3514721),(930,846779546229661869),(935,1139541013624758459),(938,3449191),(939,3383659),(940,14227767351),(942,3481963),(944,4612172460519766843466),(946,34156102462244348481626153),(953,103366643867818),(954,8707921672961711890605),(957,1058461374442127543),(958,41875225666782005251897739189076607032),(959,846777347407716521),(960,9187325324955051434132),(961,32644797613770723356483625),(963,34156213169750182262906953),(969,96717644530287597978984473),(970,76171182144862937689981130),(972,139104395894972),(973,869295345141883030),(975,139104395952315),(977,309514329630070912962005499929),(978,1121506820415225861),(979,139103322218668),(981,139103053717676),(983,117112082899092),(987,7822284278442500808763),(990,11363577186163292930067),(993,16711590057),(996,626468994766882928522029383860),(997,139103993241793),(1000,103366643867802),(1001,107598567364772951683932201),(1006,1387144422915153961),(1008,93091900251240875556249641),(1012,139101912670389),(1014,4612172440176251281428),(1018,8855491119753006137518),(1019,864791195288797241),(1020,117112082825373),(1024,819747501359243321),(1026,309514329630070911312536723481),(1034,129206912049330),(1036,32644797613773472336879657),(1038,30830486434547406045691932),(1042,14020507397294648033377),(1044,106389641527147772022104089),(1048,131405465313438),(1050,10200997912),(1058,1080995317913600191),(1061,12080046132),(1063,1925327),(1065,15772082351),(1085,131954818482281),(1187,16644964457),(1189,115462009970841),(1190,3121509),(1191,4612194982366664163396),(1194,1008922878186094661),(1196,14020088508101866037301),(1197,131957100109979),(1201,8043739782374401204373),(1202,111225344864159132801376304),(1203,14899749023),(1205,3481957),(1206,8154316667325106069658),(1208,8264952076524132671509),(1209,16175055055),(1212,129206710608035),(1213,13134568225872584024105),(1214,13134590746069744132137),(1215,13356005719799457685578),(1216,13355951676603929239594),(1219,623992812530671267157087068330),(1223,14295810198),(1224,23892664325),(1225,102766959790472186743799893),(1226,136904768413849),(1227,16711688375),(1228,279804976653797196712353636393),(1230,136904768397481),(1231,3416405),(1234,11585118262331840045082),(1235,2924885),(1236,14899814595),(1237,3514709),(1238,792339659780599849739247616032),(1239,139103993299125),(1240,4612181473217049231402),(1241,111225787599529900138831945),(1242,6490965352095059700885056257687612),(1244,15101239446),(1245,4868332967908280241420528658874470),(1246,4612194980716792545321),(1247,106115154485398),(1250,3416445),(1252,106663500800151),(1253,16711590041),(1254,864793395117137981),(1256,1711436584052072507),(1257,1121500773102297238),(1258,16175161566),(1260,1139515171880214682),(1261,13134644792563942072356),(1263,75262642876032423065501846),(1264,136902687924377),(1265,136902688022697),(1266,122059683864726),(1269,16712081609),(1270,124259109585058),(1272,3416421),(1273,3416373),(1274,16711688373),(1275,2629941),(1276,16711606453),(1277,136904231624800),(1278,123708951306390),(1279,1711436585461522509),(1280,864791190858883131),(1283,3121461),(1284,869298094457880745),(1286,999903583230419097),(1289,14899749047),(1292,12581188424408348008516),(1293,9187537010080792092840),(1294,842274297670394025),(1295,12215287860),(1297,15101214918),(1299,16711606425),(1300,129207515988143),(1301,32644834507272614469509145),(1305,32644797613788317690273865),(1307,1711436584052072501),(1308,31133566403660103327064105),(1309,7464521016093097188125774514569320),(1310,29319919527918514207105049),(1314,111228886652534833166164009),(1318,7084410014100092207255),(1320,4612167960768899743804),(1323,111225344855152483302449200),(1324,111225344864161882050404425),(1325,1121499673590669476),(1327,13134590746619634556996),(1328,923343489412317364),(1329,111225344864161882050142249),(1332,106389051217826615239647257),(1333,37782510954696409776357408),(1335,111225344855152482161532969),(1336,8560311681679344820360),(1337,117111277412505),(1339,1013416031312617608),(1341,106389641527148872808964169),(1344,107600596538156704164782133),(1349,864779649745617045),(1350,12215189544),(1351,1603372184301797477),(1353,11364059139500860555323),(1354,14899912902),(1355,3481969),(1356,15704342583),(1357,15906545853),(1359,3023169),(1360,136905372475561),(1365,14295752863),(1367,1607818056078630948),(1369,14765695124),(1370,111225344864159682825822285),(1371,131957302050973),(1373,111225344864161881848815657),(1374,1491044),(1376,6789226075724734283926),(1377,13355951676603929239626),(1378,819255),(1379,16712081577),(1381,257522056942901639629588832297),(1382,37783101322573159686864956),(1383,37783101322573159686701104),(1385,954869236425367636),(1387,1058450378587398298),(1388,136902688047273),(1390,1058450378654703779),(1393,115462211395734),(1394,130304208838818),(1395,1843390),(1396,1711436585126076507),(1397,139104060186811),(1399,16711688361),(1400,309517654766546325379436159044),(1401,981901275388715101),(1403,11363757330148387692569),(1404,9298154414233064259756),(1407,7416460405278793474198),(1408,1135019818925662388),(1410,13355951675504417628234),(1412,7464520996143164419003312824131608),(1413,106389051217826614904102937),(1414,911196411842599005430076940312),(1415,1139515171880214698),(1418,2031798),(1423,9150593986731625611357),(1424,11363649248705535975465),(1426,990909030104211609),(1427,16711688345),(1430,9150449850652828827709),(1432,96718234970215894344867865),(1433,8744752085973725454484),(1437,122059885043865),(1438,122060086370457),(1439,11363487116369768685587),(1441,106389641527148872808865817),(1444,1117009269243183173),(1445,855784546461098137),(1447,11363577191111296720925),(1449,4612122914324849532953),(1456,12544200349672429494291),(1460,96717644530287048156061721),(1461,15973490871),(1467,792319407653467451461401509913),(1468,1071985917353828522),(1469,98966449619093),(1474,72544109475046431921832072),(1480,14765695172),(1484,96717644530288697490612249),(1485,841866934382196247516467134518),(1486,1116998264529788969),(1487,129207515930799),(1490,8302030245798358851778),(1491,76473413581743947855118516),(1494,111225787599531549473415248),(1500,11363464596172608577555),(1501,1139532216055341243),(1502,13392845164751415476272),(1503,1121500773102297254),(1508,2535581008154782303482700324364329),(1509,139101912670395),(1517,12544200349672429494301),(1518,14020088501504192290861),(1520,1008910231185637528),(1523,14899749051),(1526,32644834507274265884696596),(1528,14899880143),(1529,12544348970109601751060),(1531,1818687),(1535,105565330923584),(1536,1556575),(1537,70124486750212318741995656),(1538,96718234970215894479085593),(1539,15973441719),(1541,15973728319),(1543,15101075639),(1544,12752117927),(1545,1135039063399309484),(1546,64079857656643871671869592),(1547,139104060350645),(1548,1818837),(1549,136902688039081),(1550,139103322153148),(1552,136905372278937),(1554,911196411547577224679991902260),(1555,1080992565509857332),(1557,1878069771338784859),(1559,855784546662473897),(1562,136904768299161),(1563,16107618416),(1565,136904768397465),(1572,16174817455),(1577,2292184664666115886695801392857120),(1580,70729171052474814881349786),(1581,12886392896),(1582,9298226471827102138524),(1583,16711753897),(1584,1080992565644075062),(1585,810740296265965623),(1586,111225344864161332093001769),(1587,911196410661818223632375914561),(1588,415982009413057523098392731701),(1589,7822284278447064383545),(1590,954873082366664793),(1592,113261980008599),(1594,111225344864161881983033385),(1595,1121499123834806441),(1596,15033876576),(1601,16644964464),(1602,1135043461243666541),(1604,136355549610089),(1609,792354168956826382205434232892),(1611,70729097265501268822294690),(1613,107601482004391887077023785),(1616,89466598545432033873960998),(1617,12544200349672429297689),(1618,111527576260495101869236249),(1620,139104060448949),(1622,70124486763725866201800840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d4c64981e710a9 0x10044c980c50666 0x1cb454b87430d2a 0x1e2c3c6878f0f22) (w 0xa400e84f902c6 0x69c21440c58a6e 0x237c470889310f2 0xa400e80c511ca)) (q (w 0x10a447040c58a6e 0x3120b1c8e511be 0x289c0468c1b13f2 0x4a4011408d932e) (w 0x52c2ce845113f2 0x265c04680050c9a 0x14dc014801d144e 0x14ec1ea4005854e))) (q (q (w 0x2364ff84d70762 0x12aa062c005143d 0x40c1c886451842 0x148403541298922) (w 0x4a4396878b146e 0x7427c800513d6 0x90a035c061018a 0x2a8426380210c8a)) (q (w 0x27ac0358b2701fa 0x21d2010c0050a6e 0x10a445681a718be 0x191445a88bb0d16) (w 0x1429b8029003a 0x317c2e68a8080d7 0x175c3c588f309ba 0x249c49980810d16)))) (q (q (q (w 0x14dc014801d00d6 0x252010c021018a 0xdac29286c30d2a 0x1e8c535878b0f22) (w 0x22b422c835902e2 0x195c455887510b2 0x14dc014801d09f2 0x1ae00287f70046)) (q (w 0x23ca04ac7a311c1 0x19144938885091a 0xa400e84c70486 0x8431880050a6e) (w 0x191404a8868818b 0x93421d85c700d6 0x1b1c33a8365048e 0x2754305884f0fee))) (q (q (w 0x8c22880c501fa 0xa400e80611396 0x8431880050a6e 0x27141f0406b93d6) (w 0x13e41f040958e7a 0x16c2062c01d00d6 0x107430081f10bbe 0x1c5c38f842100a2)) (q (w 0x4a61d883d50e26 0x409c819f02c5 0x125c1d886b50d7a 0x1acc26b878b0e5a) (w 0x26c2000c4f90f0a 0x4392841d04fe 0x125c1d886b50656 0x43c26b878b0e5a))))) (q (q (q (q (w 0x13e43c286b309b2 0x1c7c26d841c8273 0x1a9435a8139067e 0x1e2c39684970762) (w 0x13e43c286b309ae 0x1c9400080508273 0x4e406a85ab083a 0x43c08681290bae)) (q (w 0x135c26c86a50762 0x1d7435986b5092e 0x1e2c3c687850e5a 0x152c23f846d018a) (w 0xa427c809514f6 0x1ac01082890a6e 0x844fa8023003a 0xec40cf84748003))) (q (q (w 0x1462b7894f0ad6 0x35439185ab0839 0x8540cf8acf08f2 0x2e424e83b10ad6) (w 0x13e419580510d6e 0x1cb403580210512 0x20943c584dd0ade 0x14629b801d0922)) (q (w 0xec420e860109b5 0xcfc257871f129e 0x1374261856f00a2 0x43408786a50f16) (w 0x20943c286b309b2 0x11b401184f90922 0x14dc0148761089e 0x2af2028c001003a)))) (q (q (q (w 0x11543464095800a 0x1ae421940c5889e 0x1a3431480b90476 0x314218846d093a) (w 0x8ec0b9412989f2 0x2eb42a7862909c6 0x314094809500a2 0xa2461d85771322)) (q (w 0x1d8400084c30042 0x2a5c3c5872d09ba 0x1a943c787430f1a 0x1acc26c810d021e) (w 0x13e424888250f0a 0x14dc0148023003a 0x278c330885480a3 0x144636885910ba))) (q (q (w 0x8c00284f90922 0x44fa801d0986 0x117c24e40518042 0xeb435d87150172) (w 0x1364352810f077a 0x1cb4359899109ae 0xf843c5878509ba 0x177c2ee80e91876)) (q (w 0x130c4fa80510bae 0x13e40118001097e 0xa2400285370052 0x600e806b0042) (w 0x316a028c15d062d 0x840008089000a 0x3164e580208173 0x2242fd801301a9)))))) (q (q (q (q (q (w 0x314074401385ee 0xfdc45640c5800a 0x6cc3c088b710ea 0x271418d8499014e) (w 0x1cf4535872d0dba 0x13e453481710e7e 0x1ac00285370052 0x8400082770112)) (q (w 0x7406284c301ce 0x22400e806b030e 0x232000c0210002 0xcd435a84970102) (w 0x1cb44e286cd066e 0x5c439f873d14d6 0x41f880b914d2 0xa427c80c50986))) (q (q (w 0xe6a000c01d0a6e 0x189415c85450482 0x138c14f84210c52 0x126402080a7067e) (w 0x2c22020c5d709f2 0x130c2a08bad0026 0x2a5c34a87010082 0x1e343c884dd0e5a)) (q (w 0x2042eb85cd0f16 0xcdc19a8023012a 0x1432b831b0646 0xa4293852500d6) (w 0x18cc4f1801d0a6e 0x4e01080010a46 0x175c2e68a6f1519 0x220c160839c8083)))) (q (q (q (w 0x150402088b50a92 0x1a543c68a970a86 0x23627c865f0f22 0xe744d6861f0845) (w 0x1e4434a84910cae 0x1e3454b80410bae 0xa8204ac4f90cbe 0x151404a82b9151e)) (q (w 0x13742eb85cd0082 0x197c3c5878d152e 0x3284150404189f2 0xbdc2c282c1037a) (w 0x249c45a85491106 0x126405380411926 0x278c0358005011a 0x27d400085230c66))) (q (q (w 0x1e4434a86dd0042 0x4c32f878b0e5a 0x27d462d801d09f2 0x1422000c021000a) (w 0x4e47888ad0d16 0x12fc3458ac50099 0x13e432b80010026 0x1ac61b8005003a)) (q (w 0x5f2000c07d000a 0xe8a002c0150a56 0x2c042214013814e 0x2ffa00ec20b15ba) (w 0x180c01540219836 0xf341e289b30c0a 0x235c237864714ae 0x21e454b86b30042))))) (q (q (q (q (w 0x253c0d3878d0f0a 0x58c04085d70af2 0x14dc014815511be 0x1f446e865711ca) (w 0x2b1c010c8e10f6a 0x23843a08bfe8053 0x1f8403080228057 0xac11f87530df2)) (q (w 0x194446f82b9034e 0xa6010802910f2 0x111c28f813712d9 0xae1a984a70952) (w 0x60c020c085093d 0x2214037889e809b 0x194432c823905ee 0x2d3c111406b924e))) (q (q (w 0x1f4c549830f0fba 0x1f3426e86dd0de6 0x221449381a711c2 0x96c5fb406f913e) (w 0xc6c53083950882 0x2aec2e3866b04f6 0x1f429b80d91262 0x227c4818001126e)) (q (w 0xa3a046c8e104c2 0x2342fd86710882 0xfc403787090ed2 0x22dc32682b90b52) (w 0x194444f88850b9a 0x24cc4e58659144e 0x4073892711c2 0xa0444b406f9206)))) (q (q (q (w 0x2565dd879e811b 0x17ec06a80cb08b1 0x1b7c55d8b31111e 0x13742eb88ab0cae) (w 0x1a543c68a970f16 0x27ac45d80810f22 0x1f44598001115e 0x12a205cc5371162)) (q (w 0x195c24080bd0026 0x22bc4f18483111e 0x181c04140138002 0x3d41f385748107) (w 0x119c2348145080e 0x185c30a8acd002a 0x20c45c80130bf6 0x223c19981a90342))) (q (q (w 0x2e443a89e30b46 0x156c2148a5f0782 0x21643d688b70b66 0x13742eb83f11156) (w 0x1d7454b878b0eaa 0x2043c286b30f1a 0x22d400089eb1176 0x14dc458807d1166)) (q (w 0x20a403188588027 0x191c3c780d50e86 0x14dc45884ed0102 0x195c30d85d70b1a) (w 0x22b44558001115e 0x106420a850a817b 0x25e26c84d7012e 0x27c44f9800b0ad5))))))) (q (q (q (q (q (q (w 0x69c0dc81790db6 0x1bf4068400b8b1e 0xf441e489f100b6 0x5bc198812e80b7) (w 0x25ac37e83ad0256 0x1ef405786f50dee 0xfc34c869d08ea 0x16c36d870703ae)) (q (w 0x69c13083c907a2 0x176c1d0405b8b1e 0xfc3128ab50d36 0x12740eb85fb016e) (w 0x26ac37087670882 0x15b43a8875313e2 0xfc445b800b00b6 0xae445980e70f5a))) (q (q (w 0x1dc17e88ab04c2 0x223c0d3853700fa 0xbfc43a858f05ee 0x445f83571176) (w 0xbfc1ab8665115e 0x2e4578001117e 0xc7405285c70f91 0x69c2c7800b1152)) (q (w 0x1f417b888f0572 0x22ec17f887504c2 0x14dc17e88ab06ae 0x22d44578001117e) (w 0x1564458400b8ca2 0x2c9c45588b50a6e 0x272c447865910ea 0x16a202dc07d1166)))) (q (q (q (w 0x16c45f835707e2 0x41202dc6590c9a 0x5fc4b580f70c72 0xa1c2e386f50cd2) (w 0x22a428788191642 0x167445d807d0aee 0x69c59388ab0c9a 0x272c447865910ea)) (q (w 0x16c45688b7116a 0x362001c00b0006 0x29645d88b901aa 0x1b7c45f85870005) (w 0x167445d88b5014a 0x21d4447805b115a 0x19644e5864d1156 0x1b12001c00b164e))) (q (q (w 0x22bc05a83cf00ee 0x11bc45f853701ca 0x22cc05e8171099a 0xc42c88ab00fa) (w 0x22b42cf88bb116a 0x3f4630400b8b46 0x22d42d188ad1466 0xd5c45b82fb0c9e)) (q (w 0x130c29b8077117e 0x2164000807d1166 0x40a02dc8af0006 0x21642d188ad0d1e) (w 0x22ec03e88b30006 0x29600088bf06ae 0x1cfc4ce872d1735 0x22cc00188591052))))) (q (q (q (q (w 0x29445f83571176 0x1f403b805b1156 0x16e45785370002 0x39402d8c5f1159) (w 0x4e001801280b7 0x2e447800b0c99 0x22ea009c013117d 0x22fc31888b5017a)) (q (w 0x2c02d8aef0026 0x1f4459400b95de 0xc1c598400b8016 0x1a5445484d9180a) (w 0x1cf43a381310d9a 0x1dc51e8a69111e 0x2c43a800310b2 0x22aa009c8b11166))) (q (q (w 0x69c306405b81fa 0x14dc03b888f1736 0x21d4457885900fa 0x31600580031002) (w 0x15d41e480ab005d 0x1cb43aa84970932 0x301425d870907ce 0x8cc1b28255149a)) (q (w 0x149c2928c010ce6 0x31409880130a46 0x22c43d6805b0726 0x22cc261853700ee) (w 0x1614001885900fa 0x445f83571176 0x22dc0058875115e 0xc7c2578552805f)))) (q (q (q (w 0x22a43a187650642 0x4c098876f0a4e 0x9840628abb18a6 0x22c43d6880102e2) (w 0x22cc261853700ee 0x1614001885900fa 0x445f83571176 0x2c43a88b7115e)) (q (w 0x2e6c4d3897c8027 0x4c45589f5111e 0xbc45c80d518c2 0x1dc00588750006) (w 0xd5c45d853700fa 0x22d44578001117e 0xd5c00586648027 0xea4229866c805f))) (q (q (w 0x19d43c182490636 0x27d43908c61111e 0x2c43a80030f96 0xae41ab807d116a) (w 0x14f401781470ca2 0x22dc0098c190d8e 0x2c2c0d58c04805f 0x1dc427387430d2a)) (q (w 0x2aec629866d0ede 0x22a406a8c611536 0x5c40988125182e 0xbc455830104c2) (w 0x194415c8c190a46 0x21643d683571176 0x22d42bf80130006 0x22cc45b800b10ea)))))) (q (q (q (q (q (w 0x1164535402f80fa 0x19444ea82170a46 0x22ec266808f0872 0x2e405e8171115a) (w 0x4c00188591156 0x2c43a88b50afe 0xbc45f84ed116e 0x14dc458807d1166)) (q (w 0x22ec045808e8007 0x27d444781a70852 0x4c00588750006 0x14dc45888b7116a) (w 0xbc45f807d1166 0x2e04a87988007 0x1752009c06d0291 0x304032402f823e))) (q (q (w 0x47c25284a707ba 0x1b629b891080b7 0x123a03bc53700e5 0xc42045c67712e6) (w 0xa2c32e408f827a 0x54c16b40958ad6 0x80c0278015083e 0x272415b404f8412)) (q (w 0x2f609e83188173 0xba060c27d02a2 0x16a017c11f04c6 0x2cea02dc11f04c6) (w 0x57c0a740418082 0x32e09a800e818b 0x1a2068c5170211 0x3124363406992ce)))) (q (q (q (w 0x26a4019406980d2 0x3a61f580148067 0x1b443e8862f0561 0x3d613b82df070e) (w 0xa0424780df0c91 0xacc60a8ac081ef 0x1eac02d410384ea 0x106420a853880b7)) (q (w 0x42601188d2820b 0x159c094c56513d9 0xd5c04e412b81d6 0x1460288310813b) (w 0x226c48f80d91101 0x36649088dd1236 0x2d2c475882904d1 0xe1c4818a5f15b2))) (q (q (w 0x2b4c46c82eb04fa 0x14dc0e689010bae 0x1d0c01e800111fe 0x196c3c5878f09ba) (w 0x241c2eb8537039a 0x1f401e80011202 0xcf404e412f8296 0x384262877a8273)) (q (w 0x7a42dc86d30ac2 0xb409c413d8262 0x272016c12f00fa 0x45418b412f827a) (w 0x16e436985610b6e 0x4563a785ed04fa 0x45424f820b0ee5 0x9ac09c41158e9e))))) (q (q (q (q (w 0x2209ec49f0416 0x45c4ef414990a6 0xfac0a4807b070a 0x1b4c2b080e10ef6) (w 0x14dc08a813d0b72 0x225a04ec09d025e 0x451b865f0266 0x21f436f8900822b)) (q (w 0x26d208bc00111b2 0x45c44b808d0266 0x241c08a87910d2a 0xe1c0e688d90296) (w 0x14dc016807d02b2 0xb604e803d0002 0x2254046c4cd01e5 0x276449887310ae))) (q (q (w 0x9f440a86d301c1 0x161444140f38902 0xd5c2e68529124e 0x47c1d24115807a) (w 0x64405e8192822f 0x4be1a98ab2817b 0x9945df813385da 0x564016827d017a)) (q (w 0x3a09ec139070e 0x64c4ef813512b6 0x9f409e82b7038e 0xac209ec14b070e) (w 0xe1c0ac89d30266 0x4ce016827d0272 0x4cc07083b71721 0xb413e813d13da)))) (q (q (q (w 0x45c50d812e8267 0x4e41c38159023e 0xb413e8133102a 0x274c62e801c822f) (w 0x82c1c081350606 0x45c0888add15ae 0x56413e81390266 0x82c4c3401d870e)) (q (w 0x274a088cadd0ac6 0xe1c13e8bbf017a 0x4be0a18362822f 0x1f444ad8137001d) (w 0x8b40888117025e 0x1f4016827d01a2 0x740a5838702b2 0x18bc0fc82b681a3))) (q (q (w 0x9f43b987d1026e 0x7e418c4111870e 0x4bc5df89d30c5e 0x9f411681110286) (w 0x741c3815900fa 0x1d14004411181a2 0x161c23280c5069a 0x44433a822b0f56)) (q (w 0xb413e801d01a2 0x3cc016401d870e 0x9f400e82eb0562 0x4d464b402d870e) (w 0x316431780c580be 0x31dc27282b1005a 0x9f41c3801d05d6 0x17e4014401d8a6e)))))))) (q (q (q (q (q (q (q (w 0xe2c1c48008805b 0x34622582988013 0x1dd421383b901fd 0xc4418a863b0506) (w 0x185400440f38406 0x446322800281ff 0x96c33b4117803a 0xa07fc44101fe)) (q (w 0x4ce00e812f8eb2 0x12a41ef83b307f1 0x191a09bc4810f5e 0x235c46e88e50b1a) (w 0x326c471413991be 0x317c479413d90f2 0x247449389330f0e 0x3fc1ab80d5022e))) (q (q (w 0x2a64000803d00fa 0x4cc07f801d0006 0x24141802a822f 0x12040a389e107b2) (w 0x4ce08b807d01ca 0x12a40998659026d 0xaec19987ed014e 0xa2426384810052)) (q (w 0x39401e801d0006 0x2bbc07f8537022e 0x3fc1ff81208267 0x256c4b1412185ea) (w 0xe5c1b281438632 0xb0c0b881210636 0x28ec2d88b0d03de 0x267409c81370aee)))) (q (q (q (w 0xc13b89e3068e 0xf406a84c7003a 0x18407f853700e6 0x2a5c08b80e500fa) (w 0x1e4434a878d0eba 0x740018ae91096 0x14dc0398133098e 0x45c072803d01fe)) (q (w 0x225413b80268243 0x278436785770c8e 0x131c2408121186a 0x1cc01e80d50266) (w 0x1f403080ff0a6e 0xc0a6811701ca 0x9e577807d003a 0xc445bd87af0681))) (q (q (w 0xddc04484810632 0x2f9c363824f164e 0x27c57140898c6a 0x1e429e80890506) (w 0x120400e8be7164e 0xfa41d981ea8113 0x9dc141809f0972 0x1d6204fc481003a)) (q (w 0xc01e80010112 0x1440944089803a 0x1e4113809f097a 0x1eac5558ab70902) (w 0xa14575807d0192 0x4c4593834509fa 0x9c07f80890a6e 0xc322806e80a3))))) (q (q (q (q (w 0x194203cc01d00a2 0x401e81310602 0x7400180790eb2 0x319a03cc051004e) (w 0x131c09c8a3b0c8a 0x6540a140898b9a 0x14dc13b82f30812 0x2240a38009184a)) (q (w 0x12a411680a7005a 0x13742b483c11722 0xc2768ae90f16 0x120402880d5003a) (w 0x14dc039865700fa 0x173426382590ece 0x2607f8079004e 0x2b12016c01d18f1))) (q (q (w 0x74001802d0012 0x2b14001400980fa 0x31a444f402d803a 0xc0436786451262) (w 0x4c400e80030ca2 0x9c0288009007a 0x148401680ff01aa 0x184028801d0006)) (q (w 0x10ec3fc85e88013 0x1b1c126824716f2 0x182c42786750902 0x199400ec07d13aa) (w 0x2e4407c8350804f 0x18a016c481094e 0x1584106405181ca 0x7ac21f89790b32)))) (q (q (q (w 0x304c0a084a30a3e 0x1441a8822d026e 0x120400e802701ca 0x7603e85370012) (w 0x24744408a391235 0x28e43a0859a804f 0x244e6802314a2 0x1861538357007a)) (q (w 0x220c433808d11e1 0x21a404688f280c7 0x9c0318061110a 0x162c1e082ad01a6) (w 0xa42c4807d05da 0xd5c01e80570d82 0x1aa013c0090046 0xb42738645003a))) (q (q (w 0xa401380030602 0x763288357007a 0x1b0c15680d30139 0x19443c582ed0b16) (w 0x1cc32286fb0006 0x7444d889f0a6e 0xf403e8009139a 0xb84088401d86ae)) (q (w 0xa013c651003a 0xb4c036880513f2 0x238448e888510d2 0x8c00e851b004e) (w 0xf4024807d0012 0x34c046401d86ae 0x1884170810310c2 0x2c8432288970006)))))) (q (q (q (q (q (w 0x27443c586c30de6 0x240c475890115e6 0x236447f887d0a6e 0x1f40048023003a) (w 0xd5c01e80010092 0x227c61d8868803b 0x2401186871732 0x874339402784c2)) (q (w 0x132461d85fb10d2 0x1c2c3798a971526 0x16a449380270e12 0x21ec00480231402) (w 0x24cc442891d11c2 0x9e479807d003a 0x5c4266803b0961 0xb8443486e305a6))) (q (q (w 0x238400e80490c42 0x23cc442807d123a 0xa636e86c3004e 0x2438486f3084a) (w 0x26b40b38868805b 0x8c18e82c71662 0x221448e88e10012 0x149440e403b80fa)) (q (w 0x10dc09d812d00da 0x2da428e836b0432 0x5c426680370f26 0x1cfc3b482d3180a) (w 0x227c310802910d2 0x984013802d0076 0x221449988f308de 0x2401188e1123a)))) (q (q (q (w 0x9e00e804900fa 0x2efc52d8c1102c9 0x30143c983650636 0x74332402984c2) (w 0x1f400487c8805b 0x24745138110806f 0xa01dc07d10ca 0x18603e82eb029a)) (q (w 0x139c3a086450149 0x171c2e48669123e 0x39447f83571242 0x16c40c78b0480c7) (w 0x26bc3ab891f01aa 0x2ac05984e70e92 0x2fb45198a5f12e2 0x255448e857700c6))) (q (q (w 0x23fc32788ef0382 0xd5c0728c5f1242 0x1cc48d80e70f8a 0x18e00480230a6e) (w 0x15a44ed83c10a5d 0x1974001878b09ba 0x247403a89210c8a 0x194c56c85770b3e)) (q (w 0xf4000832311fe 0x39c46e80090046 0x18403e891b0076 0x1f446e80630a6e) (w 0x72030c0610076 0x31e2031c06113d6 0x1ae32882e100fa 0x18c3a080d501b1))))) (q (q (q (q (w 0x39c035830100fa 0xee32880610076 0x2401187b70ef9 0x18601e800100fa) (w 0x18e2d884170b5d 0x193417a801d0b51 0x2be40ce406b8ca2 0x14dc11640758012)) (q (w 0x20542cc812500ea 0x12044bc802f00fa 0x17044c7402f80d6 0xbc13c863307d2) (w 0x286a017c9cb00d6 0x1204017806b13c6 0x1840008c6a805f 0x1d040974061807a))) (q (q (w 0x74c01d406b805e 0x1ac00180090046 0x1cc3a08003106a 0xc29089cb0a6e) (w 0x72c534406b8e82 0x221449988691402 0x24011811111c2 0x140203ac03b09d2)) (q (w 0x298c05980ab0bb6 0x1cb454b8499092e 0x30140c287090e16 0x249c49988690a32) (w 0x13a447088850f9a 0x148c29b80730076 0x8cc1b280930c8a 0x1d42918c010ce6)))) (q (q (q (w 0xd5c004800306de 0x18432b811500e6 0x272c3a089e30a6e 0x20d2030c02f00d6) (w 0xc01d80610986 0xc3ac89cb0e82 0xa2017c02f0e82 0x27e40884029953e)) (q (w 0x24cc0148c6680c3 0x238401d835701aa 0xa6442802f1262 0x3ec13089eb1265) (w 0xa401e84c70646 0xec0048023110a 0xa649388e1005e 0xa2035c5c909b5))) (q (q (w 0x18443482e115b2 0x24cc6528c648053 0x1b203ac93101aa 0x1d41ab803d100a) (w 0x280416189e3110a 0x249c43480290006 0x24011806111c2 0x442014c02f0076)) (q (w 0xa401380290706 0x272c3e18029003a 0x19342cf801c8053 0x2cc442b401d93d6) (w 0x3541fe402f90e6 0xc7464940618e82 0x100c539406d91be 0x1d603e8995010e))))))) (q (q (q (q (q (q (w 0x20c0f5805111e9 0x6a41e0875d0d66 0x1d9c3c687850342 0xdd421485d7129e) (w 0x23c4276805712b2 0x394329803d0aee 0x235c47b87b9063a 0xbac56c889511d6)) (q (w 0xa401d80090046 0x14629b8073003a 0x12a40538091005d 0x15e42eb894f0782) (w 0x1bec3c886951926 0x2401189cd09da 0x74014803b00fa 0x172451c8886805f))) (q (q (w 0x2c844434079984e 0x1d4c26d86f91142 0x1e603c85690e92 0xa441498327012d) (w 0x1c2438386f30d9a 0x220c494831d00da 0xf0403c889d10ce 0x12f4061812b0952)) (q (w 0x30045d384e70a2e 0x45433887410f4a 0x1d4247802f007a 0x240118481028e) (w 0x1cc00e802900fa 0xa4030402f8a6e 0x74028802d0132 0x139c035874880c3)))) (q (q (q (w 0x30045d3813d11c6 0x8401e86710e82 0xbc3da889311be 0x51c03a848f06da) (w 0xa4004802300c2 0xb404c853700e6 0xb2010c01d00a2 0x1b2a010c02107e2)) (q (w 0x82016c0370e82 0x7449940218bca 0x17942d4402f8042 0xde00e899500ea) (w 0x17944d689f70849 0xdc43481710592 0x8c44f88e1063a 0x84014803b0012))) (q (q (w 0x860108903005e 0xa403e80090059 0xf42488537003a 0xa010c0210002) (w 0x442016c0210a42 0x2664442402f8042 0x1b3c017889f124e 0xd9c63186510602)) (q (w 0x740118c5f005a 0xa400480210006 0xebc05d8926806f 0x12a44d283df021e) (w 0x29c37986970f5e 0x17e43c587850036 0x14dc03984ed0df6 0x15c3838b770aaa))))) (q (q (q (q (w 0x124401b80e5007a 0x8c18e83670902 0x8400182bb0012 0x227c01b80270076) (w 0x8400186450052 0x1bc4dd401b805a 0x74014807d0a6e 0x6e017801b006e)) (q (w 0x6c4cb85090005 0x10540fb804a803b 0xc9414a83270832 0x1d5c37c8ac31302) (w 0x69c4be87490ea6 0x21a444f88851262 0x8c3e68933124e 0xae432280d50012))) (q (q (w 0x27d42d1853700e6 0x19342ce801b01fa 0x2600d8b270ca2 0x2400189970035) (w 0xafc3984009803a 0x191441a889f016a 0x265c06480030636 0x1f424880fd164e)) (q (w 0x1cc274801b06ae 0x401e8009097e 0xe4cb81108003 0x403e89fb0035) (w 0x193405f81ea8003 0xfc400d8b27132e 0xc48140098012 0x14dc00080090036)))) (q (q (q (w 0x44fa801a8003 0x3b430980148003 0x41b840038cf2 0xc4406583188013) (w 0x18ba00ec3030037 0x8662c820f00be 0x6c18c815f0455 0xadc29b81c90322)) (q (w 0x4a00dc27d070e 0x6d43ae823d0c0e 0x19744d881710f1a 0x239c4918b1f10de) (w 0x24ec4968c85126a 0x429b80731286 0x5140048039165a 0x1cdc2fd8611002a))) (q (q (w 0xb7415c8305054e 0x9f41c382b105d2 0x1b1c000832d03be 0x28c06280108027) (w 0x70c62c801312b6 0x9f429b82b70036 0x840474013870e 0x26c4496401b98b2)) (q (w 0x8600089431276 0x2942011c4650455 0x250c49d892d165a 0x1b1c39b40278002) (w 0x56c2a380230053 0x2f400e8195031a 0x14dc1c380130036 0x17ec014402384fa)))))) (q (q (q (q (q (w 0x740f780390042 0xc6c00985370036 0x9f41c380230626 0xac0f084088027) (w 0x153448484670996 0x239c0b88a691616 0x2c7c615873d16d6 0x250c642886f1246)) (q (w 0x148c13281fb00e6 0x93c39b852d01be 0x127c2dc80e1076e 0x304102824b04fa) (w 0x4c29b807f070e 0x4200dc0390002 0xc4418c80a3026a 0x6c15b81c70496))) (q (q (w 0x9f429b801300f6 0x458a4013870e 0x43a08b148037 0x234c3d1886e803b) (w 0x8600089231286 0xfac1f4848f0775 0x2f744a6847a8047 0xae00089468053)) (q (w 0x24b2016c0010b4d 0x42d2402f8002 0xee0008934806f 0x229201ec00110dd) (w 0x4484404b8002 0x18600088f880a3 0x24fa035c0011285 0x449d406d8002)))) (q (q (q (w 0x1ce00088e680df 0x248a03ac0010fa9 0x444540798002 0x1f6000825c80f7) (w 0x18da03fc0011739 0x430440878002 0x2360008b2c8113 0x102a047c0011905)) (q (w 0x45a440918002 0x25e00085ac8127 0x8da04cc0010925 0x4644409d8002) (w 0x28e000837e813f 0x55a052c0010ab9 0x410840a78002 0x600084348157))) (q (q (w 0x18205dc0df03b1 0x1b403c803b12ca 0x37c17482b2817b 0x30c1dc85c4817f) (w 0x2fc12682550c76 0x252c29981c503b2 0x37c042849f1676 0x30601c807a817f)) (q (w 0x16d2062c03900e9 0x82c02740c98a2a 0x32e2d0811a809f 0x3ba069c4e90855) (w 0xb7465640d584a6 0x39616d82d881b3 0x17ca073c5610239 0x7c28040ed8a66))))) (q (q (q (q (w 0x3be29b80f4803f 0x12f207ac5cf15e1 0x15bc1e340f9890a 0x3f62c98aca81f7) (w 0x1da07fc4cd09a1 0x40e2c185fd040e 0x42087c4d30859 0x134c007401189a6)) (q (w 0x4462998040801f 0x4560ee82510501 0x14cc00a83eb0361 0x12d41f68014822f) (w 0x46e36380e301c2 0x1b2045c1130115 0xba089c06f0b96 0x476037806d0b92))) (q (q (w 0x48604587410072 0x474094c08b0035 0x5bc0b580c6823b 0x4ae27d8ca2818f) (w 0x282096c2cd0079 0x33c14f82a305ba 0x2861a58b0f13b2 0xce24f8033096d)) (q (w 0x71c30c848f0cf5 0xce06f803313ca 0xdf425080d5024d 0x29459e40cf9426) (w 0x46008809a81ab 0x2bfa04dc48f15cd 0x271404a40dd81ba 0x8c40f6409593e2)))) (q (q (q (w 0x10e02185a11806 0x11a06ec17501b9 0x49e0f181e50b42 0x1d42d7818b0b61) (w 0x19ba097c5ab023a 0x1943d584a7027e 0x3fc58240658bea 0x1d9c3b785eb0e86)) (q (w 0xf403085fd14b2 0x1b4037811d0076 0x138a07fc07900e6 0xdc0f6413182da) (w 0x12045924133808e 0x1dc04f80fe826b 0x192c36387f4826f 0x4da09cc1470e8a))) (q (q (w 0x3243f441378be2 0x4de09a81370cda 0x1fa424080d11951 0x1592068c137183a) (w 0x2e1453884a3035e 0x9d40a3847d005a 0x18fc16a877f008a 0x4130869300c2)) (q (w 0x1ec01e85f100da 0x1e41ad877f05aa 0x14343d585150686 0x1cc08e80d109ce) (w 0xe4092801b04ea 0xe5c0b4813081a3 0xfec25a4125872a 0xf641f481008263))))))))) (q (q (q (q (q (q (q (w 0x19408781390506 0x2f2c0a3800b00ee 0x35400d41018192 0x1bc14b807b01fe) (w 0x1cc068808700ee 0x1b402c8079005e 0xe4030800b013e 0x17bc079400b8b0e)) (q (w 0x192c369805b00be 0x3240a381011796 0x11ca005c4810016 0x2ee4082405b81f6) (w 0x1d5c37c8b05064e 0xf042b487490ea6 0x15940c280eb0952 0x17c07c80c305e6))) (q (q (w 0x324629806504be 0x35401e80ff02e2 0x20642fe807b0902 0x1e403a811d00de) (w 0x42418e807700b2 0x34404380730016 0xac00d802f0076 0xc2a005c03900da)) (q (w 0x1d04005405f821a 0x35401e400b8036 0xb1c032c2c900f6 0x34404380730016) (w 0x6c045801b0072 0x27e1e884f08017 0x1ea061c1a70301 0xb2403f803d017e)))) (q (q (q (w 0x13d45ed40bf80e6 0x32e06581108193 0x126c1c5800f0021 0x1e9c1138b33161e) (w 0x1dc1a582770cda 0x144c4d7400f9952 0x3bc0504011837e 0x9d4005834b070e)) (q (w 0x3c1b788448143 0x914573810706ba 0x116c002400f8022 0x3c168809b071e) (w 0x3e57381070062 0x4603184e31779 0x4ac059872d0d51 0x42018c4e90216))) (q (q (w 0x46274844908fe 0x17ac26d852700c5 0x13a4008873d0e76 0x45436380328023) (w 0x5bc1908031007a 0x1bc2fe85d10022 0x184036807300ea 0x1e4274803b1466)) (q (w 0x4243a0801180ee 0x22c09080a10056 0x144017800f0036 0x182018c00b0072) (w 0x12fc24786c713ca 0x1e406f8281022a 0x14400d800f0132 0x3e018800b0072))))) (q (q (q (q (w 0xb4404d845b02f9 0x48c07887110a5a 0x1642018c01b0ba6 0xf3c07e846f0e56) (w 0x2dc19887308067 0x15840db80b880c7 0x7bc1c085bd0312 0x1f443b98067009e)) (q (w 0xc74084827d070e 0x47414881850636 0x13ac02e801f0b8e 0x1bf40648b61092e) (w 0x13a44f8899f13e6 0xac00d803b00a2 0xbc018807900da 0x3c043803900e6))) (q (q (w 0x1ba00fc00b00ee 0x62027c11d08e2 0x65c1eb821b034e 0x13a40b880b5002e) (w 0x6a41978aae8033 0x286404f405d8dfa 0x75a033c5d907a2 0xfc026807b034e)) (q (w 0x1a740b084ff017a 0x641d683a1007a 0x19c03a84e300ba 0x11fc03984490076) (w 0x1e4036807709d2 0x1c1c39e876700c6 0x144274801f0db6 0xc403c802b0036)))) (q (q (q (w 0x21c01c8073005e 0x660058077001e 0x7e069804d00c1 0x1e400d8051133e) (w 0x2c03b802f0062 0xb2401e807f0182 0x3c04380730032 0xcc2a9403f8072)) (q (w 0x1cf4026806108de 0x30401e803f0e32 0x19c00c807f0592 0x21c036802b0036) (w 0x1442748073001e 0x1dc01880790016 0x4a401c802f0076 0x134061807a8033))) (q (q (w 0x1cc04389f10036 0x14425f80610132 0x12ea019c03b00f2 0x6dc01181fd04b6) (w 0x69c13081d1009e 0x13406f807b00fe 0xcc36d87670036 0x21c036803b0056)) (q (w 0x18404c802f00e6 0x4a403c8051097e 0x2c01880390032 0x127c4a5400b801e) (w 0x1e6c074400f810a 0x3e06f800f01ba 0x282200cc2c50015 0x2ec13382b517c2)))))) (q (q (q (q (q (w 0x11943a087110c32 0x2c509837d0cea 0x5dc1bd83aa8047 0xce607801a8063) (w 0x8c00d403f8016 0x2aa011c129007e 0xfe01c800b06aa 0xb3403c801700ed)) (q (w 0xe4025802300f6 0x4515811d0032 0x1ec01781a70252 0x601c804b0046) (w 0x2ac03e831b0a7d 0x69c094806d0016 0x144011803900f6 0x8c03d82cd0002))) (q (q (w 0x601c802f0096 0xf400580cf0035 0xfa000c0390002 0x1bc2000c0010252) (w 0x2e19d8503016e 0x5e13782f90085 0xf200cc1df0211 0xca437580b505a2)) (q (w 0x47400d80130212 0x12c0358077003a 0x8e000803900a2 0x1b5a00bc0170835) (w 0x70c4188533093e 0xb8c0188127038a 0x198a01fc26f001a 0x62021c293140e)))) (q (q (q (w 0x47403587830652 0x6a00cc001003a 0x10c05a803d0196 0x1dc2798053011a) (w 0x7408e806b00a2 0x6a021c0010096 0x1ec021809d05a2 0xec025802f0032)) (q (w 0xde200cc0230072 0x14d402a85f706e6 0xfc0188ae50462 0x5c20d800d04de) (w 0x6400d82b90b42 0xb340ea803c801b 0xe4025800d00f6 0xf2006c0190572))) (q (q (w 0x1fc164807b0196 0xe4025800d00e6 0x122006c0190036 0x5ec53b82a50222) (w 0x5c05f8026802f 0x184049809d0afa 0x6415c801b001a 0xbc025803b0046)) (q (w 0xea006c0010072 0x3d4082897f0ae2 0x2bc27781a10352 0x1dc00586f1019a) (w 0x28dc037878d0eba 0x1a4039808d003a 0x13e4025802f00ea 0x1ac028800d00f2))))) (q (q (q (q (w 0x7a005c0010072 0x1dc01e878b0e5a 0x1fc1648a3700f6 0x2c00d806900e6) (w 0x12c028807909f2 0x3401c806b005e 0x1b1c506400b8002 0x4c50e85310132)) (q (w 0x1dc0288bf305c6 0x36000837700d6 0x6c006808d0fd9 0x25ec277807b012e) (w 0x1e2c26e872d13b6 0x175c025894f0cb6 0x14403b84f30076 0x36036800100d6))) (q (q (w 0x26424f83e91445 0xdf4007805507e6 0xf40528040801f 0x2fcc00780730592) (w 0x276c4bd828d00f6 0x24c3c584dd0e5a 0xec2eb894f0cb6 0x14403b84f3005e)) (q (w 0x6c00082b900d6 0x12c036802b001a 0x2e0058039005e 0x1e52006c00100d5) (w 0x4044400f8002 0x260008008802f 0x4a00cc001014d 0x401040138002)))) (q (q (q (w 0x16c40fa81088003 0x40c2fe80130106 0x3403a803b0036 0x1b4037811d00ee) (w 0x1bc19c849100d2 0x15ac0d08569001a 0x1acc025801d023a 0x1e1426e8a970eba)) (q (w 0x742b9878b0f1a 0x1dc276802f0016 0x7e01c8079001a 0x2bdc1b4836b00b5) (w 0xf40008109167e 0x6c30380d50026 0x13742ac807b0076 0x1e343ae878b0de6))) (q (q (w 0x1e403b84ed146e 0x6a4037811d001a 0x1e403b84ed019a 0x1cc046801d001a) (w 0x12c017800b003e 0xaa000c039001a 0x2cfc051401f80d2 0xf40fa841900be)) (q (w 0x3542d8897f0212 0x6c30385710026 0x47403b800d0076 0x33403d81a100de) (w 0x7c039808d0ab2 0x1e14379875d0d2e 0x742b9878b0f1a 0x12c017800b0002))))))) (q (q (q (q (q (q (w 0x1e4006807709da 0xc3400240018072 0x115c001837d071a 0x400d848105a2) (w 0xde401a40038016 0x1ca002c3e907d6 0x1a401c807f00ca 0x21c001801b0016)) (q (w 0xb3c096804a8007 0xd4165800a803b 0x14c4009401f86fa 0x1600284b48043) (w 0x2ba432d84f311fd 0x9e12b8a568047 0x73a018c0330001 0xae41f98055023e))) (q (q (w 0xce018801b06fa 0xcc03080270265 0xc400d82b9003e 0x6642eb802b0016) (w 0xec21481a700f6 0xc0368077001a 0x1d9c01c804b005e 0x175c4a780950782)) (q (w 0x1b4025802f0056 0x1dc27680030062 0x7e01c8079001a 0xac1728257159d) (w 0x17f41be802f0bae 0x1b401d853100de 0xc01081090652 0x34025801b003e)))) (q (q (q (w 0x14b400240218072 0x1ec02a811f003e 0xdf415c8021003a 0x2c018801b0072) (w 0x14b422b85f2800b 0x11c01281c5004f 0x15408f8005006e 0xdf4010801d00f6)) (q (w 0x6c15c80030016 0x1601c801f0062 0xd94092842f001d 0x19ec2b1844d08ba) (w 0x2e7c1c080ed002a 0x2a544dc80e30006 0x1d74097400f8a5a 0x7dc3c680a90162))) (q (q (w 0x6400b80970bfa 0x1c1c007811300de 0x42459e8057007a 0x1dc00084870a5a) (w 0x2340398075010e 0xc036800d000a 0x192000c0390076 0x1cc043800100fe)) (q (w 0x6c00580050072 0x4c2001c0f70003 0x38c5c88ab31516 0x1629689b90902) (w 0x14b436a8bf104e1 0xecc5d2400b82f6 0x14b408c8135152a 0x31c4072400d8002))))) (q (q (q (q (w 0x45c4fe400f8002 0x46c15840178002 0x51c2478055185e 0x66000848104ea) (w 0x200ec2dd0001 0x9d4000401f85de 0x9616d80008043 0x2018c9bf0001)) (q (w 0x35c0004033985e 0xfe06d8000806b 0x2020c0d90001 0x45c000404380e2) (w 0x600880008093 0x62008c0170029 0x13cc2cb4017803a 0x4a404740198012))) (q (q (w 0x3c24f80e68097 0x841df805501c2 0xf04018837d004a 0x14c403c84ed129e) (w 0xe4015802f00ee 0x3e02580090252 0x12cc5a1840d00c1 0x1141c0867b0a46)) (q (w 0x13b406f80e3007a 0x24025803900ee 0x1d0c1e0800f005a 0xac040878f129e) (w 0x13b41be8031005e 0x2403b853100f2 0x6c02581290072 0x1e1429384da801f)))) (q (q (q (w 0x13cc03c8023015a 0x42407180510092 0x4c01883bf002e 0x1bc08980770042) (w 0x12c062803f003e 0x6c01c81290012 0xec007806f0bfa 0x4a401c802b005e)) (q (w 0x27400c401f8096 0x1bc03b80510126 0xe4015802f001e 0x1e400580590252) (w 0x7c005c0610c8e 0x1bc2fe811300ee 0x4a4015803b001e 0x66004804b0072))) (q (q (w 0x26f423383c10121 0x1dc03c84ed0d1a 0x3c03785fd0226 0x1ec015802f0076) (w 0xe402580090252 0xc0718035181e 0x2c00d80190062 0x1bc2fe811300ee)) (q (w 0xe4015803b001e 0x2e004804b0252 0x26400980010211 0xc00b874100a2) (w 0x2c01785d70056 0x2402581290072 0x3e1c680328003 0x5c008838f000d)))))) (q (q (q (q (w 0x3c00e80210006 0xc8c1cc40018002 0x301c06383650212 0x17ec301846d0cea) (w 0x1a5463a855b14de 0xa43c68791152e 0xac03c84ed0102 0x1dc01d802f0bae)) (q (w 0x24005807304c2 0x4a402580c50072 0x17f4514806e800f 0x123c2738bc9002a) (w 0x11dc002810908ae 0x1cc01d84870902 0xbc2eb802b0016 0x1ec003852d0006))) (q (q (w 0x2402580390002 0x291420840058252 0x253c3c683c1152e 0x1402884f30cb6) (w 0x2c0398003008a 0x1dc01785d70056 0x12c000807b005a 0x609480390012)) (q (w 0x1e4081874100dd 0xe400080610076 0x9a001c0090096 0x10c24080470082) (w 0xc00080370042 0xf92002c129001e 0x12c01780510126 0x302a003c0390012)))) (q (q (w 0x8a416985110bf6 0x34084803d0646 0x175c039852d090e 0x1c002807b0006) (w 0xac01780770002 0x2402580390016 0x1b0252 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h64 h107 h108 h114 h115 h122 h125 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3962,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1037,Z1831,Z2810⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4040,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1258 121),(R u121 (R u107 Z2093 107) 121),Z3319⟩,⟨⟨(R Z577 u108 108),(R Z4116 u114 114),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1422,Z2346,Z3611⟩,⟨Z789,(R u127 Z1570 127),Z2652,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3984,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),Z1884,Z2878⟩,⟨⟨(R u65 Z411 65),Z4058,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1319 u122 122),Z2150,Z3373⟩,⟨⟨(R Z631 u69 69),Z4143,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1484,Z2381,Z3663⟩,⟨Z854,Z1615,Z2692,Z3903⟩⟩,⟨⟨⟨Z164,(R Z4002 u114 114),Z164,Z164⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z454,Z4077,Z454,Z454⟩,Z1380,Z2235,Z3433⟩,⟨⟨(R u70 Z677 70),Z4163,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2440,Z3761⟩,⟨Z925,Z1693,(R Z2750 u125 125),Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4021,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,(R u71 Z2002 71),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u107 Z516 107),(R Z4096 u115 115),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1405,(R Z2325 u125 125),Z3515⟩,⟨(R u71 Z729 71),Z1531,(R u121 Z2531 121),Z3823⟩,⟨Z997,(R Z1743 u114 114),Z2770,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3966 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,(R Z1847 u108 108),(R Z2832 u63 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4044,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R u121 (R u107 Z2102 107) 121),Z3327⟩,⟨⟨Z584,Z4120,Z584,Z584⟩,(R (R Z1450 u25 25) u61 61),Z2363,Z3616⟩,⟨(R (R Z814 u25 25) u49 49),(R u127 Z1575 127),Z2657,Z3875⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R Z2885 u64 64)⟩,⟨⟨Z424,Z4063,Z424,Z424⟩,Z1349,(R (R Z2167 u108 108) u122 122),Z3380⟩,⟨⟨(R u6 Z638 6),(R Z4148 u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,(R u107 Z2409 107),Z3707⟩,⟨Z863,(R Z1637 u128 128),(R (R Z2696 u114 114) u115 115),Z3907⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R u59 Z3061 59)⟩,⟨⟨Z463,Z4082,Z463,Z463⟩,Z1387,Z2239,Z3439⟩,⟨(R u7 Z694 7),Z1513,Z2453,Z3775⟩,⟨(R Z947 u115 115),Z1701,Z2754,(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4026 u115 115),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1196,Z2019,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z537,Z4100,Z537,Z537⟩,Z1409,Z2330,Z3545⟩,⟨Z745,Z1536,(R (R Z2562 u49 49) u58 58),Z3828⟩,⟨Z1001,(R u107 Z1774 107),Z2782,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R Z1851 u108 108),(R u127 Z2840 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4049,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1291 u25 25) u58 58),Z2117,Z3335⟩,⟨⟨(R Z601 u5 5),(R Z4134 u115 115),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1476 u125 125),Z2369,Z3620⟩,⟨(R u65 Z830 65),Z1581,Z2662,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R Z2907 u128 128)⟩,⟨⟨Z433,Z4068,Z433,Z433⟩,(R Z1371 u123 123),(R u107 Z2211 107),Z3386⟩,⟨⟨(R u70 Z661 70),(R Z4153 u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,(R u127 Z2416 127),Z3713⟩,⟨Z882,(R u1 Z1647 1),(R (R Z2722 u49 49) u61 61),Z3911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4011,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,Z1391,Z2243,Z3460⟩,⟨Z709,Z1518,(R Z2460 u64 64),Z3782⟩,⟨Z973,Z1710,Z2759,Z3931⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4030,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1212,Z2035,(R u127 Z3257 127)⟩,⟨⟨Z551,(R Z4106 u114 114),Z551,Z551⟩,Z1414,Z2334,Z3564⟩,⟨Z758,(R Z1560 u63 63),(R u59 Z2599 59),Z3832⟩,⟨Z1008,Z1799,Z2793,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3980,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),Z1869,(R Z2855 u115 115)⟩,⟨⟨(R u65 Z396 65),Z4054,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1296,(R (R Z2140 u41 41) u58 58),Z3351⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,(R Z1480 u125 125),Z2376,Z3653⟩,⟨Z845,(R Z1611 u64 64),Z2666,Z3898⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u7 Z1118 7),(R u6 Z1925 6),(R u121 Z2942 121)⟩,⟨⟨Z442,Z4072,Z442,Z442⟩,Z1375,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3415⟩,⟨⟨(R u70 Z670 70),Z4158,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,(R u107 Z2421 107),Z3756⟩,⟨Z902,(R u65 Z1679 65),Z2738,Z3915⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4017,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1168,(R u71 Z1993 71),Z3178⟩,⟨⟨Z503,Z4091,Z503,Z503⟩,Z1395,(R (R Z2299 u41 41) u61 61),Z3501⟩,⟨(R u71 Z721 71),Z1523,(R (R Z2484 u108 108) u128 128),Z3803⟩,⟨Z980,Z1721,Z2765,Z3935⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4035,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1251 121),Z2054,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,Z1418,Z2341,Z3570⟩,⟨Z777,Z1565,Z2648,Z3861⟩,⟨(R Z1025 u5 5),Z1825,(R Z2805 u114 114),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,Z1835,Z2812⟩,⟨⟨Z315,(R Z4041 u114 114),Z315,Z315⟩,(R u121 Z1260 121),(R u121 Z2096 121),Z3320⟩,⟨⟨(R Z578 u108 108),(R Z4117 u115 115),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1427,Z2348,Z3613⟩,⟨Z790,Z1571,Z2653,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3985,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),Z1886,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z412 65),Z4059,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1320 u122 122),Z2161,Z3375⟩,⟨⟨(R Z632 u69 69),Z4144,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1485,Z2382,Z3665⟩,⟨Z856,Z1634,Z2693,Z3904⟩⟩,⟨⟨⟨Z187,(R Z4003 u115 115),Z187,Z187⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z457,Z4078,Z457,Z457⟩,Z1381,Z2236,Z3434⟩,⟨⟨(R u70 Z679 70),Z4165,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2442,Z3762⟩,⟨Z926,Z1695,(R Z2751 u125 125),Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4023,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1184,(R u71 Z2003 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u107 Z519 107),Z4097,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1406,(R Z2327 u125 125),Z3517⟩,⟨(R u71 Z730 71),Z1533,(R u121 Z2532 121),Z3825⟩,⟨Z998,(R Z1744 u114 114),Z2771,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,Z1848,(R u127 Z2834 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4045,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1280,(R u121 (R u107 Z2104 107) 121),Z3328⟩,⟨⟨Z590,Z4121,Z590,Z590⟩,(R (R Z1451 u25 25) u61 61),Z2366,Z3617⟩,⟨(R u65 Z821 65),(R u127 Z1576 127),Z2658,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R Z1901 u69 69),Z2886⟩,⟨⟨Z425,Z4064,Z425,Z425⟩,Z1354,(R Z2168 u122 122),Z3382⟩,⟨⟨(R u6 Z641 6),(R Z4149 u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1490,(R u107 Z2413 107),Z3708⟩,⟨Z866,(R Z1638 u128 128),Z2700,Z3908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4008,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z466,(R Z4083 u114 114),Z466,Z466⟩,Z1388,Z2240,Z3441⟩,⟨(R u7 Z695 7),Z1514,(R Z2456 u64 64),Z3776⟩,⟨(R Z949 u115 115),Z1704,Z2755,(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4027,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1198,Z2023,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,Z1410,Z2331,Z3546⟩,⟨Z749,Z1537,(R (R Z2563 u49 49) u58 58),Z3829⟩,⟨Z1002,(R u107 Z1777 107),Z2783,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1852,(R u127 Z2841 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4050,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2130,Z3337⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,(R Z1477 u125 125),Z2371,Z3632⟩,⟨(R u65 Z832 65),Z1587,Z2663,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u6 Z1918 6),(R Z2909 u128 128)⟩,⟨⟨Z434,Z4069,Z434,Z434⟩,(R Z1372 u123 123),(R u107 Z2214 107),Z3388⟩,⟨⟨(R u70 Z664 70),(R Z4154 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,(R u127 Z2418 127),Z3715⟩,⟨(R Z894 u114 114),(R u65 Z1670 65),Z2727,Z3912⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4012,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z474,Z4087,Z474,Z474⟩,Z1392,Z2276,Z3472⟩,⟨(R u71 Z714 71),Z1519,(R Z2461 u64 64),Z3783⟩,⟨Z975,Z1715,Z2760,Z3932⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4032,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1213,Z2042,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z552,(R Z4107 u115 115),Z552,Z552⟩,Z1415,Z2335,Z3566⟩,⟨Z760,Z1561,Z2613,Z3854⟩,⟨Z1013,Z1817,Z2794,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3981,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R Z1874 u5 5),Z2859⟩,⟨⟨(R u65 Z399 65),Z4055,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1307,(R (R Z2141 u41 41) u58 58),Z3352⟩,⟨⟨Z625,(R Z4140 u114 114),Z625,Z625⟩,Z1481,Z2377,Z3654⟩,⟨Z847,(R Z1612 u64 64),Z2667,Z3900⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R u121 Z2943 121)⟩,⟨⟨Z443,Z4073,Z443,Z443⟩,Z1376,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3417⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R u127 (R u107 Z2425 107) 127),Z3758⟩,⟨Z905,(R u65 Z1682 65),Z2745,Z3916⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4018,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1172,(R u71 Z1994 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u107 Z504 107),Z4093,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1402,(R Z2300 u61 61),Z3509⟩,⟨(R u71 Z723 71),Z1525,(R Z2485 u128 128),Z3805⟩,⟨Z981,Z1724,Z2766,Z3936⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4036,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),Z2059,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z559,Z4111,Z559,Z559⟩,Z1419,Z2342,Z3589⟩,⟨Z784,Z1566,Z2649,Z3862⟩,⟨Z1032,Z1826,Z2806,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,Z1841,Z2813⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4042 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1261 121),(R u121 Z2098 121),Z3321⟩,⟨⟨(R Z579 u108 108),Z4118,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1428,Z2358,Z3614⟩,⟨Z792,Z1572,Z2654,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3986,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z1890,(R Z2881 u64 64)⟩,⟨⟨Z417,Z4060,Z417,Z417⟩,(R Z1321 u122 122),(R (R Z2164 u108 108) u122 122),Z3376⟩,⟨⟨Z633,Z4145,Z633,Z633⟩,Z1486,Z2384,Z3670⟩,⟨Z858,(R Z1635 u128 128),(R (R Z2694 u114 114) u115 115),Z3905⟩⟩,⟨⟨⟨Z188,(R Z4004 u115 115),Z188,Z188⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,Z1383,Z2237,Z3436⟩,⟨Z686,Z1511,Z2444,Z3763⟩,⟨Z929,Z1696,(R Z2752 u125 125),Z3923⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4024,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1186,(R u71 Z2004 71),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z521,Z4098,Z521,Z521⟩,Z1407,(R Z2328 u125 125),Z3519⟩,⟨(R u71 Z732 71),Z1534,(R (R Z2537 u114 114) u115 115),Z3826⟩,⟨Z999,(R Z1745 u114 114),Z2778,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3968 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1051 u69 69),(R Z1849 u108 108),Z2835⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4046,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1283,(R u121 (R u107 Z2106 107) 121),Z3331⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1456,Z2367,Z3618⟩,⟨(R u65 Z824 65),(R u127 Z1578 127),Z2659,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R Z1902 u69 69),Z2891⟩,⟨⟨Z428,Z4065,Z428,Z428⟩,Z1365,(R (R Z2169 u108 108) u122 122),Z3384⟩,⟨⟨(R u6 Z653 6),(R Z4150 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,(R u127 (R u107 Z2414 107) 127),Z3710⟩,⟨Z873,(R Z1639 u128 128),Z2703,Z3909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4009,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),Z1958,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z468,(R Z4084 u115 115),Z468,Z468⟩,Z1389,Z2241,Z3454⟩,⟨(R u7 Z704 7),Z1516,(R Z2458 u64 64),Z3778⟩,⟨(R Z950 u115 115),Z1705,Z2756,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4028,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,Z2025,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,Z1411,Z2332,Z3550⟩,⟨Z751,Z1539,(R (R Z2565 u49 49) u58 58),Z3830⟩,⟨Z1003,(R u107 Z1783 107),Z2787,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),Z1860,(R u127 Z2846 127)⟩,⟨⟨(R u1 Z370 1),Z4051,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1293 u25 25) u58 58),Z2132,Z3339⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,(R Z1478 u125 125),Z2372,Z3635⟩,⟨(R u65 Z837 65),(R Z1609 u64 64),Z2664,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u6 Z1920 6),(R Z2910 u128 128)⟩,⟨⟨Z437,(R Z4070 u114 114),Z437,Z437⟩,(R Z1373 u123 123),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3390⟩,⟨⟨(R u70 Z667 70),(R Z4155 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,(R u107 Z2419 107),Z3733⟩,⟨(R Z896 u114 114),(R u65 Z1673 65),Z2730,Z3913⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4015,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,Z1393,Z2278,Z3479⟩,⟨(R u71 Z717 71),Z1520,(R (R Z2482 u108 108) u128 128),Z3787⟩,⟨Z976,Z1716,Z2761,Z3933⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4033,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1246 121),Z2045,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z553,Z4108,Z553,Z553⟩,Z1416,Z2336,Z3568⟩,⟨Z771,Z1562,(R Z2617 u49 49),Z3859⟩,⟨Z1019,Z1823,(R Z2802 u114 114),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3982,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R Z1875 u5 5),Z2862⟩,⟨⟨(R u65 Z405 65),(R Z4056 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),(R (R Z2142 u41 41) u58 58),Z3353⟩,⟨⟨(R Z627 u69 69),(R Z4141 u115 115),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,Z2378,Z3656⟩,⟨Z849,(R Z1613 u64 64),Z2690,Z3901⟩⟩,⟨⟨⟨Z162,Z4000,Z162,Z162⟩,(R u7 Z1124 7),(R u70 Z1938 70),(R u121 Z2944 121)⟩,⟨⟨Z450,Z4074,Z450,Z450⟩,Z1377,(R (R u107 Z2222 107) u123 123),Z3420⟩,⟨⟨(R u70 Z674 70),Z4160,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1505,(R u127 (R u107 Z2427 107) 127),Z3759⟩,⟨Z907,(R u65 Z1684 65),(R Z2747 u125 125),Z3917⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4019,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1174,(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u107 Z507 107),Z4094,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1403,Z2309,Z3510⟩,⟨(R u71 Z726 71),Z1526,(R (R Z2486 u108 108) u128 128),Z3806⟩,⟨Z986,Z1730,Z2767,Z3940⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4037,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1255 121),Z2060,Z3317⟩,⟨⟨(R Z575 u108 108),Z4114,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1420,Z2343,Z3591⟩,⟨Z786,(R u127 Z1567 127),Z2650,Z3863⟩,⟨Z1034,Z1828,Z2807,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3965 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1043,(R Z1846 u108 108),Z2818⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4043,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1263,(R u121 Z2100 121),Z3323⟩,⟨⟨Z580,Z4119,Z580,Z580⟩,Z1431,Z2361,Z3615⟩,⟨(R u1 Z798 1),(R u127 Z1573 127),Z2656,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3987,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),Z1895,(R Z2884 u64 64)⟩,⟨⟨Z421,Z4061,Z421,Z421⟩,Z1322,(R (R Z2166 u108 108) u122 122),Z3378⟩,⟨⟨(R u6 Z635 6),(R (R Z4147 u114 114) u115 115),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,Z2386,Z3696⟩,⟨Z860,(R Z1636 u128 128),(R (R Z2695 u114 114) u115 115),Z3906⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,(R u71 Z1144 71),(R u70 Z1949 70),Z3052⟩,⟨⟨Z460,Z4081,Z460,Z460⟩,Z1386,Z2238,Z3437⟩,⟨(R u7 Z688 7),Z1512,Z2450,Z3764⟩,⟨Z935,Z1699,Z2753,Z3924⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4025 u114 114),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1194,Z2011,Z3204⟩,⟨⟨Z527,Z4099,Z527,Z527⟩,Z1408,Z2329,Z3531⟩,⟨Z739,Z1535,Z2560,Z3827⟩,⟨Z1000,Z1746,Z2781,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R Z1850 u108 108),Z2836⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4048,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1286,(R u121 Z2107 121),Z3333⟩,⟨⟨Z599,(R Z4133 u114 114),Z599,Z599⟩,Z1466,Z2368,Z3619⟩,⟨(R u65 Z828 65),(R u127 Z1579 127),Z2660,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),Z1905,Z2897⟩,⟨⟨Z431,Z4066,Z431,Z431⟩,(R Z1370 u123 123),(R u107 Z2209 107),Z3385⟩,⟨⟨Z656,(R Z4151 u114 114),Z656,Z656⟩,Z1492,(R u107 Z2415 107),Z3712⟩,⟨Z876,Z1640,(R (R Z2721 u49 49) u61 61),Z3910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4010,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u7 Z1962 7),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z469,Z4085,Z469,Z469⟩,Z1390,Z2242,Z3456⟩,⟨(R u7 Z706 7),Z1517,(R Z2459 u64 64),Z3780⟩,⟨Z951,Z1707,Z2758,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4029,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1207,Z2028,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z550,Z4105,Z550,Z550⟩,Z1412,Z2333,Z3563⟩,⟨Z755,Z1540,(R Z2567 u58 58),Z3831⟩,⟨Z1004,(R Z1795 u115 115),Z2788,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u6 Z1071 6),Z1866,(R u127 Z2847 127)⟩,⟨⟨(R u1 Z373 1),Z4052,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1295 u58 58),(R (R Z2138 u41 41) u58 58),Z3341⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,(R Z1479 u125 125),Z2374,Z3641⟩,⟨Z840,(R Z1610 u64 64),Z2665,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),(R u6 Z1921 6),(R Z2911 u128 128)⟩,⟨⟨Z440,(R Z4071 u115 115),Z440,Z440⟩,(R Z1374 u123 123),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3412⟩,⟨⟨(R u70 Z668 70),(R Z4156 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,(R u127 (R u107 Z2420 107) 127),Z3735⟩,⟨Z898,(R u65 Z1676 65),Z2733,Z3914⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4016,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u71 Z1991 71),Z3158⟩,⟨⟨(R Z500 u43 43),Z4090,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1394,(R (R Z2297 u41 41) u61 61),Z3489⟩,⟨(R u71 Z720 71),Z1522,(R Z2483 u108 108),Z3801⟩,⟨Z977,Z1720,Z2764,Z3934⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4034,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1249 121),Z2051,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z554,Z4109,Z554,Z554⟩,Z1417,Z2340,Z3569⟩,⟨Z775,(R u127 Z1564 127),Z2647,Z3860⟩,⟨Z1022,Z1824,(R Z2804 u114 114),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3983,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,Z1881,Z2869⟩,⟨⟨(R u65 Z408 65),(R Z4057 u115 115),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1318 u122 122),(R Z2143 u58 58),Z3372⟩,⟨⟨(R Z628 u69 69),Z4142,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1483,Z2379,Z3661⟩,⟨Z852,Z1614,Z2691,Z3902⟩⟩,⟨⟨⟨Z163,(R Z4001 u114 114),Z163,Z163⟩,(R u7 Z1127 7),(R u70 Z1940 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z451,Z4075,Z451,Z451⟩,Z1378,Z2234,Z3425⟩,⟨⟨(R u70 Z676 70),Z4162,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2435,Z3760⟩,⟨Z919,Z1687,(R Z2748 u125 125),Z3918⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4020,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,(R u71 Z2000 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u107 Z510 107),(R Z4095 u114 114),(R u107 Z510 107),(R u107 Z510 107)⟩,Z1404,(R Z2323 u125 125),Z3512⟩,⟨(R u71 Z727 71),Z1528,(R (R Z2487 u108 108) u128 128),Z3816⟩,⟨Z992,(R Z1742 u114 114),Z2768,Z3941⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4039,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1257 121),Z2061,Z3318⟩,⟨⟨(R Z576 u108 108),Z4115,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1421,Z2345,Z3603⟩,⟨Z787,(R u127 Z1569 127),Z2651,Z3864⟩,⟨Z1035,Z1829,Z2809,Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
