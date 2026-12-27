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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3490139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 819750800901554310) (lf 136355548954736) (lf 819750800901554310) (lf 819750800901554310)) (lf 1597507) (lf 61029808136231)) (node (node (lf 1187857) (lf 14228168788) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 129207314784459) (lf 110016824868412175078228012)) (node (node (lf 88520954929301) (lf 1187940) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841239) (lf 14698569923) (lf 139104060407996)) (node (node (lf 10671579287) (lf 138550679928886) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 68725718556749) (lf 3277089))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (lf 8560118009301034123428) (lf 55531042086981) (lf 66527500738601)) (node (node (lf 14161191059) (lf 1187847) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 7315497029) (lf 13503521126143398363182)) (node (node (lf 10404224882845128286226) (lf 109961363914776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 117112082825364) (lf 16980582593)) (node (node (lf 106113677910169) (lf 12885721152) (lf 106113677910169) (lf 106113677910169)) (lf 95509714816837451367415836) (lf 9298167940976811344028) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 927851487757353094) (lf 61030211084331)) (node (node (lf 83418980732527781374738436) (lf 14228185172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497287824) (lf 7449731147) (lf 13577312605488510795824)) (node (node (lf 981886983952621714) (lf 119858042454056) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107875993) (lf 66526426865689) (lf 3514795)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (lf 9298023808193998979228) (lf 1827035) (lf 3350935))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 8560226109437932765320) (lf 1062978719843958954)) (node (node (lf 100615582834835) (lf 10201735192) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674337476628) (lf 62127843418185) (lf 843831)) (node (node (lf 12684861589) (lf 12080431156) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 999920078253801626) (lf 3293455)) (node (node (lf 99517145063587) (lf 128657893703776) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 12986944727638820388896) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (lf 57727649128457) (lf 13624713411) (lf 66527500755045)) (node (node (lf 663569) (lf 15033475168) (lf 663569) (lf 663569)) (lf 12819243183) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 720660063086346376) (lf 15704662122) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552530070) (lf 48933972254741) (lf 15973728446)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 123709890977949) (lf 3227941))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 117111478853827) (lf 62129453998121)) (node (node (lf 14161240211) (lf 11274616839) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 14832738507) (lf 132507192090799)) (node (node (lf 120407194837147) (lf 10201366552) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 14161600663) (lf 3162371)) (node (node (lf 8265006124671624773776) (lf 136352327729216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 1826911) (lf 3375413))) (node (node (node (lf 237585) (lf 3473785) (lf 237585) (lf 237585)) (lf 129204361715875) (lf 57729796874249) (lf 131407546245347)) (node (node (lf 99516339626131) (lf 15033491552) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 16040730831) (lf 16175194345)) (node (node (lf 4093878299) (lf 128654135607336) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 66526426767385) (lf 3211529)) (node (node (lf 29139809902627) (lf 131955623329876) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 1827023) (lf 3506497))) (node (node (node (lf 647185) (lf 10201636888) (lf 647185) (lf 647185)) (lf 12684992683) (lf 1663051) (lf 68727060930667)) (node (node (lf 12282175639) (lf 12214255633) (lf 12282175639) (lf 12282175639)) (lf 99517816152213) (lf 101553901283135817486237712) (lf 16712016057)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 1414164371814563866) (lf 53332555817045) (lf 3277077)) (node (node (lf 810740302977712260) (lf 835684) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819292335) (lf 1013431976714698912) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 14161633475) (lf 62129454243913)) (node (node (lf 1712273) (lf 1089638) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 1053962173398212802) (lf 1135039063399170220)) (node (node (lf 828750302635262088) (lf 16644186232) (lf 828750302635262088) (lf 828750302635262088)) (lf 1515577) (lf 1531272257522401300) (lf 2072769)) (node (node (lf 35736342749209) (lf 128655343566906) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 139103053766861) (lf 3375401))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 954873085387358340) (lf 132506789159081)) (node (node (lf 46730922074131) (lf 12214255623) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 14832738501) (lf 16040943791)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 14094483606) (lf 3227907)) (node (node (lf 2885984291) (lf 123158724870216) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 15101321435) (lf 3506485))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 114912455614661) (lf 130307900334251)) (node (node (lf 117108525703317) (lf 1106022) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 14966972615) (lf 16175145169)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184553) (lf 1558297154291458074) (lf 3244301)) (node (node (lf 29140078370853) (lf 14630551642) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 53332690018337) (lf 3490115))) (node (node (node (lf 1695889) (lf 12214255621) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 50033081278531) (lf 59930565189677)) (node (node (lf 6715326495144419672198) (lf 13422362641) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 208915598770268)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 51133398294605) (lf 3424537)) (node (node (lf 56628003266595) (lf 16912449636) (lf 56628003266595) (lf 56628003266595)) (lf 11806208975238779568176) (lf 59930430971973) (lf 3244369)))) (node (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (lf 128104447385737) (lf 55530505150531) (lf 66528037642341)) (node (node (lf 1812127763) (lf 16643981317) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 7315497035) (lf 62129856897103)) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 121510330671253) (lf 1974497)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 123709890928797) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 56630151012419) (lf 131957033337000)) (node (node (lf 46731190542357) (lf 12886007872) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 1695823) (lf 62129856716849)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 66526963769429) (lf 3350935)) (node (node (lf 15235063971) (lf 131954818023496) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 15101321375) (lf 3522875))) (node (node (node (lf 1417349) (lf 3441021) (lf 1417349) (lf 1417349)) (lf 3020251173) (lf 114912455598217) (lf 129207851638955)) (node (node (lf 7822122132367603810436) (lf 16643981319) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538930286629) (lf 1712209) (lf 1728691)) (node (node (lf 14832345243) (lf 116560312827956) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433495704) (lf 121510733439131) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 136354072559706) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575607) (lf 12986944728738600517712) (lf 3375433))) (node (node (node (lf 1433759) (lf 12885991488) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 68727060930637)) (node (node (lf 84628054252200188107210772) (lf 14630920282) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 14295916691) (lf 1711436585126035516)) (node (node (lf 10805829787) (lf 12214648886) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 68725987057749) (lf 3277083)) (node (node (lf 100617059377319) (lf 16912449638) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 1603338648727093284) (lf 3490133))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 13208364209916567142438)) (node (node (lf 139273) (lf 14630469637) (lf 139273) (lf 139273)) (lf 4228243499) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 84122774184073) (lf 835601) (lf 84122774184073) (lf 84122774184073)) (lf 100617327796375) (lf 14698569875) (lf 1958111)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 68725718556701) (lf 3359011))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (lf 8560081976655523119240) (lf 97926090784102505085681668) (lf 57731139051561)) (node (node (lf 10403111059) (lf 1187975) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 990909030104334484) (lf 16712081601)) (node (node (lf 106113677893785) (lf 12885737536) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3178801))) (node (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 1646665) (lf 1630363545496281162)) (node (node (lf 86321931657363) (lf 14630469639) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 14027448523) (lf 13577312605488242360368)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 66526963769417) (lf 3547567)) (node (node (lf 15235113123) (lf 14227898452) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 14967070879) (lf 3408193))) (node (node (node (lf 918828892453732484) (lf 1106053) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 1044945627757707400) (lf 1071985919098699946)) (node (node (lf 10268893331) (lf 11274616849) (lf 10268893331) (lf 10268893331)) (lf 1387139475112755220) (lf 62128917192781) (lf 2039929)) (node (node (lf 14832345237) (lf 128654940913716) (lf 14832345237) (lf 14832345237)) (lf 1414164371881812010) (lf 990912328639266970) (lf 3326223)) (node (node (lf 99517413499043) (lf 131956428636256) (lf 99517413499043) (lf 99517413499043)) (lf 12819325111) (lf 15101321437) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (lf 89464347826477860678582308) (lf 15235326147) (lf 57731273498697)) (node (node (lf 1187977) (lf 819205) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 981897982156300482) (lf 1135039063399416012)) (node (node (lf 828750302635278484) (lf 16107044881) (lf 828750302635278484) (lf 828750302635278484)) (lf 828762948696850582) (lf 51132995510293) (lf 2072825)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 121510733455565) (lf 3309861))) (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 1400875) (lf 117111747289283) (lf 66527500509225)) (node (node (lf 7748434236364146507923) (lf 11275395112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91880723694654925561987088) (lf 15906480331) (lf 16175194319)) (node (node (lf 102814874558611) (lf 10201382936) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 14966907031) (lf 3187075)) (node (node (lf 8265006124671624741008) (lf 138551351017536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665309) (lf 53332690034767) (lf 3391797))) (node (node (node (lf 368657) (lf 3506553) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 99135754527527676485877828) (lf 131407546245323)) (node (node (lf 117108525670547) (lf 819207) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 13893198023) (lf 16175194321)) (node (node (lf 6241394717) (lf 131952670539816) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 1794139) (lf 3227913)) (node (node (lf 55528088969251) (lf 136353669906516) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 1826975) (lf 3522881))) (node (node (node (lf 9961593105864873607174) (lf 11275378728) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 50033081294923) (lf 62129722712141)) (node (node (lf 10671546515) (lf 12215001142) (lf 10671546515) (lf 10671546515)) (lf 103916265447573) (lf 123709085573321) (lf 16712007864)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 53332555817037) (lf 3326229)) (node (node (lf 810742502000967812) (lf 15704342628) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819292319) (lf 15772442819) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 8338874188302428700867) (lf 62129454243881)) (node (node (lf 1204243) (lf 15704342533) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 1679437) (lf 1957999)) (node (node (lf 1269787) (lf 16912449553) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 1531274456545656852) (lf 2040049)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 139103053766813) (lf 3408169))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (lf 58827831894059) (lf 954875284410613892) (lf 136904835670185)) (node (node (lf 46731190509587) (lf 12214919222) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 14899789974) (lf 3260675)) (node (node (lf 1306066984232058915) (lf 13422592072) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557138605) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 1417361) (lf 3375485) (lf 1417361) (lf 1417361)) (lf 1053944579064422562) (lf 128106595147973) (lf 131407411962059)) (node (node (lf 117110136316053) (lf 15704342535) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 12765570287955624935450) (lf 3260685)) (node (node (lf 55528357437477) (lf 14630568026) (lf 55528357437477) (lf 55528357437477)) (lf 12953575611) (lf 53332689952801) (lf 3178821))) (node (node (node (lf 1302663) (lf 12214902838) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 58829979639883) (lf 68727060930661)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 1745107) (lf 208915598770236)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (lf 102816351084699) (lf 68725718605909) (lf 3490073)) (node (node (lf 88858040197222780681601030) (lf 15704342630) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568160) (lf 59930162274341) (lf 3391829)))) (node (node (node (node (lf 303109) (lf 3506533) (lf 303109) (lf 303109)) (lf 128104984289417) (lf 55531042021443) (lf 62129454227529)) (node (node (lf 10134659219) (lf 16644087928) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 5436448837) (lf 62129856897071)) (node (node (lf 50029859659795) (lf 100065759117336) (lf 50029859659795) (lf 50029859659795)) (lf 35737953558553) (lf 120960574963908) (lf 1974465)) (node (node (lf 53330676293657) (lf 116561118134336) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 139103053717709) (lf 3195179))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96218878664867) (lf 13490512067) (lf 136355079848104)) (node (node (lf 46732801155093) (lf 13422362631) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 5436465227) (lf 62129454063665)) (node (node (lf 981871590655615122) (lf 105564391079976) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 53332287332377) (lf 3416479)) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 15101321423) (lf 3277117))) (node (node (node (lf 1679493) (lf 3473789) (lf 1679493) (lf 1679493)) (lf 7315234859) (lf 128106595131529) (lf 1071986469458690250)) (node (node (lf 7822230220957683957892) (lf 16644104312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638464533) (lf 53331750412361) (lf 15168323762)) (node (node (lf 10805813397) (lf 119858847760436) (lf 10805813397) (lf 10805813397)) (lf 9150449853405299277976) (lf 121510733373595) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 138553095848026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575599) (lf 12986944728738600517664) (lf 3408201))) (node (node (node (lf 1695903) (lf 13422362629) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 84628054252196339615170568) (lf 15033171985) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107957911) (lf 1794259) (lf 16980484317)) (node (node (lf 10805829783) (lf 128655075131446) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 53332555767837) (lf 3440925)) (node (node (lf 100617059360931) (lf 131957099724906) (lf 100617059360931) (lf 100617059360931)) (lf 12953575613) (lf 1603340847750348836) (lf 3539285))))) (node (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 1450199766641705027) (lf 1908841)) (node (node (lf 270353) (lf 14630821978) (lf 270353) (lf 270353)) (lf 4228243495) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 101715094462613) (lf 1187942) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 1744981) (lf 1958079)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 123709890978005) (lf 3391779))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (lf 8560118005452542083208) (lf 97926681079912863791333380) (lf 66528037642313)) (node (node (lf 12013723795) (lf 10200743943) (lf 12013723795) (lf 12013723795)) (lf 62125695672361) (lf 14027432139) (lf 16175194347)) (node (node (lf 87421711769747) (lf 119856968712216) (lf 87421711769747) (lf 87421711769747)) (lf 31339638497305) (lf 120960574849172) (lf 16711950529)) (node (node (lf 7084274890716363292816) (lf 128655746220096) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 9298154428528259072156) (lf 3211569))) (node (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167038635) (lf 44535120453701) (lf 1630363545496281130)) (node (node (lf 99516071190675) (lf 14630838362) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 2214830107) (lf 11275108392) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 53332287234073) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 14227914836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 14967070927) (lf 3440961))) (node (node (node (lf 253969) (lf 1187845) (lf 253969) (lf 253969)) (lf 11879686315) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 100615985504407) (lf 11275477032) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 62128917192777) (lf 8121032761)) (node (node (lf 14832607389) (lf 131953475846196) (lf 14832607389) (lf 14832607389)) (lf 1414164371881811994) (lf 999919527894007962) (lf 3178773)) (node (node (lf 99517413531813) (lf 136354475212896) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 15101321425) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (lf 89464347826477860678582280) (lf 13624729795) (lf 57731273498665)) (node (node (lf 1319057) (lf 1089636) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 1053955576194228418) (lf 1135039063399415980)) (node (node (lf 828746454143238280) (lf 16107315312) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552431766) (lf 1531274456747122756) (lf 2072817)) (node (node (lf 8191210140627843104918) (lf 12483067962) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 139103053766869) (lf 3326245))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 32438747504683) (lf 117111747322053) (lf 136905372803273)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 14027432133) (lf 16175194287)) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 14899888326) (lf 3195139)) (node (node (lf 8265006124671490523280) (lf 116561655005256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021045) (lf 53332690034719) (lf 3424565))) (node (node (node (lf 630801) (lf 3539321) (lf 630801) (lf 630801)) (lf 129205167022243) (lf 99135754527527676485877768) (lf 131407546245291)) (node (node (lf 117110136283283) (lf 1106020) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 14966972619) (lf 16175177961)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 52233044189259) (lf 3178765)) (node (node (lf 55528357404707) (lf 138552693194836) (lf 55528357404707) (lf 55528357404707)) (lf 35738356211743) (lf 1843297) (lf 3547567))) (node (node (node (lf 1302673) (lf 12080021509) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 50032947060803) (lf 68726792478821)) (node (node (lf 12282159251) (lf 12483436602) (lf 12282159251) (lf 12282159251)) (lf 103915996881045) (lf 132505178595529) (lf 2072701)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 68725987057755) (lf 3227927)) (node (node (lf 1368103) (lf 16107044964) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 15772442787) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160359) (lf 1613893) (lf 66527500754985)) (node (node (lf 1543675923) (lf 16107044869) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 5436448843) (lf 62129856929895)) (node (node (lf 32437673631771) (lf 16912621692) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813353) (lf 12544200349672429617172) (lf 2040033)) (node (node (lf 53330676293663) (lf 136351925076026) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 123709890928845) (lf 3424553))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 1630279) (lf 136355549880520)) (node (node (lf 46732801122323) (lf 12483354682) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 15906611405) (lf 1974385)) (node (node (lf 120409073901723) (lf 98967321215016) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 122059885166742) (lf 3293443)) (node (node (lf 11208532131) (lf 13422608456) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 15101321423) (lf 3359035))) (node (node (node (lf 1679505) (lf 3391869) (lf 1679505) (lf 1679505)) (lf 1417261) (lf 110514274869385) (lf 131407411962027)) (node (node (lf 117110136348821) (lf 16107044871) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 16040845519) (lf 1859795)) (node (node (lf 10537361557) (lf 105565196386356) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 1558296054712582170) (lf 3293453)) (node (node (lf 55528894308389) (lf 128657491050586) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 53332555735073) (lf 3227973))) (node (node (node (lf 1433735) (lf 12483338298) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 58829979607107) (lf 62129722662989)) (node (node (lf 84626873552489231146975240) (lf 14228267092) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846776247694688404) (lf 14698586323) (lf 208915598639164)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 51133398294557) (lf 3522841)) (node (node (lf 96218610196643) (lf 16107044966) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779502624) (lf 1603340847951945796) (lf 3424597)))) (node (node (node (node (lf 565253) (lf 3539301) (lf 565253) (lf 565253)) (lf 128105521160329) (lf 55530505183301) (lf 62129454227497)) (node (node (lf 10403094675) (lf 16912449541) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 6241787981) (lf 61030076833871)) (node (node (lf 50031738740763) (lf 102264782405656) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 990909030104334484) (lf 1843393)) (node (node (lf 87045020344130017658339344) (lf 119859653066816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 139103053717661) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 13893181639) (lf 1925227)) (node (node (lf 46732801187861) (lf 13422878792) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 6376005711) (lf 13577312605488510992464)) (node (node (lf 981886983952629915) (lf 109962437656616) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719513) (lf 66526426865737) (lf 3449251)) (node (node (lf 12013854883) (lf 138551887888456) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697948) (lf 15101321375) (lf 3277119))) (node (node (node (lf 1417373) (lf 3506557) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 1044949476249747652) (lf 1071986469458690218)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 62128917192783) (lf 991335)) (node (node (lf 12684894365) (lf 123157382692916) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 999920078253867210) (lf 3244303)) (node (node (lf 88255274414894044026257412) (lf 15033204832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575583) (lf 12986944728738600452128) (lf 3424585))) (node (node (node (lf 1695919) (lf 13422862408) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 120410282221763) (lf 68726792429645)) (node (node (lf 84628054252200188107210760) (lf 15033573472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091735) (lf 1728707) (lf 16980484285)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 68725987057741) (lf 3490077)) (node (node (lf 783718705347707014) (lf 136355146301546) (lf 783718705347707014) (lf 783718705347707014)) (lf 12953559225) (lf 13134568226422339960868) (lf 3359067))))) (node (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 13356277955) (lf 62129454243941)) (node (node (lf 401425) (lf 15033171973) (lf 401425) (lf 401425)) (lf 7449600047) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 6789122479188201341064) (lf 15704342545) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 51133264076821) (lf 1827007)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 123709890977997) (lf 3195173))) (node (node (node (lf 73735) (lf 3441003) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 112713432342723) (lf 66528037642281)) (node (node (lf 12013756563) (lf 10201653272) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 13758980293) (lf 132507192090831)) (node (node (lf 102815008792731) (lf 123155503644696) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 14967005335) (lf 1135043461647171776)) (node (node (lf 8264866511433774596240) (lf 131954281152576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187741) (lf 9298167940976408625308) (lf 3309873))) (node (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082649251) (lf 44535120437257) (lf 1630362445917274154)) (node (node (lf 117108257235091) (lf 15033171975) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 14966989007) (lf 16175194349)) (node (node (lf 1946378261) (lf 11275124776) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 66526963769369) (lf 3178761)) (node (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 14967070879) (lf 3473729))) (node (node (node (lf 385041) (lf 1187973) (lf 385041) (lf 385041)) (lf 11611234469) (lf 1044949476249731208) (lf 62129722712165)) (node (node (lf 10671562903) (lf 12080783412) (lf 10671562903) (lf 10671562903)) (lf 103915996995733) (lf 101553310987325458780586000) (lf 1693419987324829752)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 1810525) (lf 3227925)) (node (node (lf 774711505958748292) (lf 138553498501216) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325087) (lf 15101304993) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 89464347826477860678565896) (lf 15235342531) (lf 66528037642343)) (node (node (lf 1450129) (lf 835589) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 1053962173398221003) (lf 1080994218401956012)) (node (node (lf 828750302635278472) (lf 16643981329) (lf 828750302635278472) (lf 828750302635278472)) (lf 855784546461073558) (lf 1531274456747122708) (lf 2072801)) (node (node (lf 1318945) (lf 12483084346) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 121510733455517) (lf 3227943))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (lf 58827026571307) (lf 918844288368394372) (lf 136905372803241)) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 14832771277) (lf 16040943823)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 14899888278) (lf 3219847)) (node (node (lf 1335331) (lf 119860189937736) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 15101321435) (lf 3473717))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 99135754527527676485861384) (lf 130307900334283)) (node (node (lf 99516339658901) (lf 835591) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 16040714443) (lf 16175177905)) (node (node (lf 6241624093) (lf 138549740404776) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 1558297154291458122) (lf 3195149)) (node (node (lf 55528894275619) (lf 123159932829786) (lf 55528894275619) (lf 55528894275619)) (lf 11732412989545260630046) (lf 53332690018385) (lf 3391811))) (node (node (node (lf 1433745) (lf 12080685108) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 58829979623499) (lf 59930565189709)) (node (node (lf 12282224791) (lf 12886089792) (lf 12282224791) (lf 12282224791)) (lf 846777897163571364) (lf 132505178579145) (lf 68726792364093)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 53332555816989) (lf 3408153)) (node (node (lf 56628540153895) (lf 16643981412) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 128658095751330) (lf 3211601)))) (node (node (node (node (lf 73733) (lf 3424613) (lf 73733) (lf 73733)) (lf 128104447402121) (lf 55530236715075) (lf 57731273269289)) (node (node (lf 1812111379) (lf 16107217008) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 5167996997) (lf 62129856929839)) (node (node (lf 50029859676187) (lf 92369177608216) (lf 50029859676187) (lf 50029859676187)) (lf 31339772813337) (lf 121510330785941) (lf 2040001)) (node (node (lf 35736342732825) (lf 138550948364346) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 139103322218709) (lf 3457321))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 56630151028807) (lf 136355549880488)) (node (node (lf 29139004497941) (lf 12885426183) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 8707854109071898132676) (lf 62129856946257)) (node (node (lf 120409073868947) (lf 100066832859176) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 53332287332425) (lf 3326211)) (node (node (lf 11476967587) (lf 128656283091016) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 1843423) (lf 3391803))) (node (node (node (lf 1286277) (lf 3416479) (lf 1286277) (lf 1286277)) (lf 3288703019) (lf 128106595147913) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 16107233392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 8781650092566125297862) (lf 1859763)) (node (node (lf 12684861595) (lf 109963242962996) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433594024) (lf 122610379350171) (lf 3326221)) (node (node (lf 55528894341157) (lf 131956025983066) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 53332287299617) (lf 3342661))) (node (node (node (lf 1695879) (lf 12885426181) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 12175256455500821782594) (lf 62129722662957)) (node (node (lf 84628054144109948558278664) (lf 14630469649) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 846777897163456660) (lf 14295916739) (lf 1711436585126035516)) (node (node (lf 6375858207) (lf 12214632502) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 53332555767885) (lf 3162395)) (node (node (lf 100616656707747) (lf 16643981414) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238511067168) (lf 1603340847951945764) (lf 3473749)))) (node (node (node (node (lf 1122437) (lf 3359079) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 55531042054213) (lf 66527500738633)) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 7315529805) (lf 61030076833839)) (node (node (lf 50031738707987) (lf 105563317338136) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 120960574963860) (lf 16980582625)) (node (node (lf 87046200935750735069642768) (lf 123158187999296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 3539313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 13893165251) (lf 61030211084363)) (node (node (lf 83417800140907063963435012) (lf 14227767303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827497320592) (lf 7449747535) (lf 13577312605488510992432)) (node (node (lf 981886983818403986) (lf 116559507521576) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184567) (lf 48933972287513) (lf 3482023)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401632412) (lf 14967070927) (lf 3309887))) (node (node (node (lf 1679517) (lf 3539325) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 936859236700815496) (lf 1071986469458493610)) (node (node (lf 10256632915856606773254) (lf 16912539772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1387141674337476644) (lf 53331750395977) (lf 991287)) (node (node (lf 14832378013) (lf 12080414772) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 999920078253867162) (lf 3260687)) (node (node (lf 95119098552483) (lf 15033221216) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 12986944728738332016672) (lf 3457353))) (node (node (node (lf 927837191354318982) (lf 14227767301) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 84628054252200188107194376) (lf 819217) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107859607) (lf 1728659) (lf 16980353213)) (node (node (lf 14966595743) (lf 136351656640566) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 68725987057693) (lf 3211553)) (node (node (lf 819750800968704134) (lf 138554169589866) (lf 819750800968704134) (lf 819750800968704134)) (lf 7121298999747529801888) (lf 7449944167) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281e09c800300c5 0x2826304861913e9 0x28244f4860f13d9 0x27dc3038a008c1f) (w 0x1482504c60f13de 0x7841794a0b81a6 0x283e0748530941b 0x284620584090cb5)) (q (w 0x1bc4509c73d10b1 0x285e3ad806a942b 0x1ac39688510eb5 0x107c4d84a198002) (w 0x28761cb86f29437 0xe8c1bb4a1f8ce6 0x17142ae4a21858a 0x1a1c0314a23890e))) (q (q (w 0x213c3f64a258d12 0x213c3a64a278eb2 0x4514c04f0e52 0x17ac2f680149457) (w 0x17ac2448660945b 0x1ca63948000945f 0x13c397c72f0e9d 0x18a3adc75b0e9f)) (q (w 0x197433182770956 0xb4416980149463 0x28d62c880629467 0x28a600081d71451) (w 0x157a51bc73f1031 0x5941bb4a39826e 0xf9c2e587089477 0x1b641b5855e947b)))) (q (q (q (w 0x207c4308790947f 0x290e34a89de9483 0x214c411c8611045 0x291e3368642948b) (w 0x198a524c6670c89 0x213c3e94a4b849a 0x9f411b4a4d8fc6 0x2946279852e949f)) (q (w 0x168c25484b50cc1 0x107c2fc4a5382ca 0x207e430881e94ab 0xe3416f4a578f52) (w 0x1de4416879e94b3 0xb0c19c830a8ef3 0x296e27985308f3f 0x7400d85f91115))) (q (q (w 0x1f863a087e094bb 0x1e3a3a2c7450f69 0x15b437a478f9082 0x297e2e085348f6b) (w 0x1baa530ca370f5d 0x215c3f94a638696 0x1ec2533c7db14cb 0xb8c3fc8a69901e)) (q (w 0x206441d87f694d7 0x1fe2536c5111033 0xcd41854a6f8e82 0x1eac1714a718586) (w 0x1d0c3d94a7390ae 0x13d42c2855e8f67 0x29de2db852e94eb 0xf641864a7989e6))))) (q (q (q (q (w 0xccc1844a7b8676 0x215c42a4a7d8586 0xc32540c84314ff 0x15e428a4a838676) (w 0x16fc2438564950b 0x1cfe39f8796950f 0xc223cbc3870de9 0xc22544c2c30672)) (q (w 0xeb41bb4a8b8596 0x19cc30385f6951b 0x2a461628376951f 0x1f12549c63314c5) (w 0x1dda54ac845108e 0x1cf44224777909e 0x1dce4078772952f 0x215c40a4a999096))) (q (q (w 0x2a6e2d7852e902b 0x1f0c3d5c8570f55 0x2a7e39e8808953b 0x1dba550c29300fd) (w 0xe343da4aa38f56 0xb2c1f18376954b 0xf461e88a8a954f 0x1eb2545ca130fe9)) (q (w 0xf6453e4aa99426 0x2aae55486f494fb 0xdf23cac8470f29 0x101c2204aad826e) (w 0x2ac619c86ea955f 0x201a559c37f06ed 0x2a6a55ac7f310ae 0x1b5c32e4a9b89f6)))) (q (q (q (w 0x2ae627285de956f 0x1d8a55dc38d06c9 0x2a1239cc06b0e72 0x29723b1c01d0032) (w 0xaa41074a5d8c0a 0x2af621e8532950b 0x20ec3ef4abf8b6a 0x2b0636c83088fbf)) (q (w 0x892561c1f70615 0xf141f94ac583ea 0x28d62c98a34958f 0x14d405185930271) (w 0x2b2627d85650aba 0x2b2e4dc86231295 0x2b36192803901fd 0x2b3e43e86231119))) (q (q (w 0x2512565cacb13d9 0x26ca568c6290c36 0x2b2c568893d0c3a 0x2b4625884329597) (w 0x1692569c33b060d 0x3c256ac4fb09e6 0x13d42af4ad7814a 0xef402e83ba95b3)) (q (w 0x102425384328777 0x1f8e42787e2877b 0x47c23a846f1455 0x8d42a8854f0232) (w 0x13ec5434adb8462 0x17d440c850c950f 0x205a56fc41f15bb 0x2b862fa8a15942a)))))) (q (q (q (q (q (w 0x1bc2571c3970de9 0x1cac3944ae58cda 0x1cae20f85f48e53 0x1b744824ae78c3e) (w 0x2bae05d850e95d3 0x23aa576cae91221 0x1d340274aef8dbe 0xc8c1c082de8e9b)) (q (w 0x2bce36e891095e3 0xfda57ac0b705c1 0xfe257bc195079a 0x1aa130c26104ba) (w 0x2144396475b8eb6 0x65c05b80f88e5b 0x2bee1bf82ee95f3 0x17d257ec66d0de5))) (q (q (w 0x52337c66f0842 0x1c0257fc2c70592 0x17d2580c6650ace 0x1b844824b03883a) (w 0x2c1e27286c4960b 0xbba584c4e50d79 0x205a585c3390586 0x1d0c3e54a139426)) (q (w 0x1f2e2f786da8e87 0x2ae2586c48d0ac9 0x140c09c4ab98336 0x2c4620f850c961f) (w 0x4ea589c2a90d7d 0x2c5603680510152 0x83258bc19b0bb5 0x7542fc4b198552)))) (q (q (q (w 0x211654f88449637 0x2a7e207840b08c1 0x2c7600780110bdd 0x1d0658387411079) (w 0x219c07480ed01b1 0x3a40874b1f80a2 0xb7c5308a549643 0x211c4104b2383aa)) (q (w 0x14dc27285d89043 0x2c5e29d8b16964b 0x17da593c65506f9 0x2c7436d4b2983aa) (w 0x2cb620a85209657 0xbd2597c0e914b5 0x1d044064b31819a 0x2cce0568b2c8e83))) (q (q (w 0x168c59ac70b15d9 0x15402885b70b82 0x3a41a2810e966f 0x2cee046808b1673) (w 0x1bd459eca7f100d 0x34c0884b3f8bb6 0x217c3d982de9683 0x1cec42a86f09687)) (q (w 0x21561c686f48e77 0x2d025a2c1c70bed 0x2d1e046808b069a 0xdf25a4c65504a1) (w 0x1acc32a8a2d0146 0x228c43387131512 0x1b6c576807100de 0x168c27a8b370e12))))) (q (q (q (q (w 0x14402a86ff0b4e 0x2d3636f89109697 0x1aca5a5cb4b11d6 0x1bc4518867145a) (w 0x195c2464b4f80e2 0x4409b856506fa 0x1c245a8c6db169e 0x13d45a5871316a7)) (q (w 0x15402885a70b46 0x2d2e37f8b3700e2 0x240450486730be9 0x3342908415121a) (w 0x205c56a86db169e 0x14437a88590e7a 0x2d5648a856700aa 0x2d4402a805115a9))) (q (q (w 0x1443848b550b4a 0x1c6459b807100aa 0x1bfc1bf8b4b0e2a 0x168c27a8b528b4b) (w 0xf0438d871d0b4e 0x15402980510b4a 0x169637f8b3700e2 0x23ac1e087171699)) (q (w 0x1bfc2d282cb058a 0x15922d2c05300a2 0x1b642448a2f06e6 0x2bbe1658aee95ab) (w 0x2d3c36d4b4b9222 0x1b6a2acc559026e 0x4ec58a800f1692 0x2d2c1ba83770ab2)))) (q (q (q (w 0x1b402980510e12 0x2c562d28b3700de 0x17da5a4ca450c89 0x70436d4b4b8cce) (w 0x1bc02982510386 0x2d363d682e08383 0x7060e08aef06e9 0x13d40e086a50e11)) (q (w 0x1c3438c85a30b4e 0x1540288911162a 0x28ca0e0c5a5166e 0x195432686db15aa) (w 0x2b52577c8a310ce 0x2bbc1ba8a330d22 0x228c02a805310ce 0x23ca56ac4f5166e))) (q (q (w 0x105421485f50c36 0xb8405689010a42 0x216439e87ad102e 0x239c18983970df2) (w 0xb2c51982c511d6 0x159c45188670db6 0x1cf6484866909ea 0x1cf436b855906ed)) (q (w 0x23bc2d185a715aa 0x1c5448a890d0e12 0x70438587130e2e 0x2cdc02a80510b4a) (w 0x4409b8b0c8383 0x169658288ea8ab3 0x1bc20e0c1c107c6 0x203c406473d8cd2))))))) (q (q (q (q (q (q (w 0x176c42286e6901b 0x1d7403548458336 0x1fe453482e08ebb 0x28ce42186e68ff3) (w 0x112a534c4f30a59 0x20ec41c4ad589ca 0x2c162a486e695df 0x2442540ca810dcd)) (q (w 0x168c58acae90e2a 0x1b9a5a7c05100aa 0x15245404b51952e 0x2d3e3858b4e96a7) (w 0x1f1a5aacadb0c89 0x2d3c5764b5795de 0x2d6620f8514969f 0x4e2395c6730e55))) (q (q (w 0x211c3ee4b5b814e 0x24043068b1a8fbb 0x216420a8847102e 0x35c4728ae30a42) (w 0x219c19c834311ce 0x1b6a58dc90500a2 0x103c5864b5d8586 0x70436d8139145a)) (q (w 0x228c03880550586 0x14b4036805110ce 0x7065a784fb166e 0x10bc2298b1b0dd5) (w 0x70406b8521080e 0x2cec076871711de 0x159c2d38a510a5a 0x2cdc028886700aa)))) (q (q (q (w 0x2ba44888b4f09f6 0x211c5a641c1922a 0xc845718b1b90b2 0x17ba5a6c3970176) (w 0x1b6c516840f0372 0x239c19c82c305e6 0x245443388a3169a 0x3b458f88e111de)) (q (w 0x14bc2968b3b0e4a 0x159c0e0858511ea 0x24445a784fb166e 0x19642b241c195d2) (w 0x7060e085a48cb3 0x1dc22d2c3ed0e11 0x1c2c0e04771908e 0x205a0e0cae91222))) (q (q (w 0x284c2fb4a2d908e 0x2c7e16586da95d3 0x1af439dc73b1069 0x1fd642387f4966f) (w 0x2cee3788a8b0a19 0x2bfa5a6c673083e 0x17d257fc8671146 0x205e4238415102e)) (q (w 0x23ba5a7c6070be9 0xaa43624b5f8e2e 0x112c533850c96c3 0xc3a533c607083e) (w 0x20642fc4b6387c6 0xf4c3934b658a1a 0x10242464b678e12 0x2dae53082de96d3))))) (q (q (q (q (w 0x12323acc84f0eb1 0x2db62af85610822 0x147a5b7c6e112e1 0x2dac5944b7189e6) (w 0x1ecc1704b7383aa 0x1b844a34b75903a 0x1b844bb4b77926e 0x27a25bdc9e916f3)) (q (w 0x107c5b24b7d8dc2 0x14dc5884b7f83aa 0x8401285209703 0x2e16370896e9707) (w 0x2a825b7cb6f1389 0x1fcc2864aa18066 0x1b8449b47f390ae 0x2e260c3852e970f))) (q (q (w 0x22445c5c6e110e5 0x25843708950971b 0x2b7629b8adc971f 0x2e464c883871349) (w 0xbcc177816101b1 0x184433486bc9727 0xc225cac4e50d2a 0x14c429986d90e0e)) (q (w 0x5f4560852e972f 0x2e660ad81a902fe 0x2e640878457172d 0xc1a5cbc34501d2) (w 0x18a1fdc3fd07f6 0x29421fec59d0b36 0x1a3a5ccc1870316 0x2c4a5cdc05f00ba)))) (q (q (q (w 0x1d643d14b9d8c3a 0x2caa5cfc2ab00d6 0x1843464b2b8152 0x55c518468b8d16) (w 0x20d2346c37d06ea 0x2e8e3798ba194fe 0x1b744e24ba58d7e 0x2ea62428412974f)) (q (w 0x272a5d5c43f0a59 0x2e925d3cba70e2e 0x136422f4bad8ce6 0x5e40a981a6975f) (w 0x105421a8bae834f 0x2ec627d86da975f 0x14b25d9c5c10e11 0x19a44e34bb58876))) (q (q (w 0x2ee621d8530976f 0x1aa5ddc24d06e9 0x1c22513c4e9144e 0x15b43784bbd8d26) (w 0x6f40dd8374977f 0x41e02081069783 0x1f525e1c24b06e9 0x2adc1ba47d59082)) (q (w 0x13c39787a4956f 0x15b439e472f8556 0x2f162b3855c8f4b 0x1af2396c72d0001) (w 0x20ec4054ba39746 0x15b44df48399072 0x2f2633486f2978f 0x1d5602788030ea9)))))) (q (q (q (q (q (w 0x2f2e05b839f05c1 0xdd23acc75900d5 0x1a140314bcd848a 0x215c4124bcf8d06) (w 0x1eb642387ac904b 0x442423c6e11389 0x20ec4144bd18082 0x20ee243855c9053)) (q (w 0xf025e9c041021d 0x5942d38bd580c2 0x66c19083f297af 0x7840f2825097b3) (w 0xef601283bc97b7 0x69a5b4c4a716d1 0x8c0f441a7811a 0x79e01181e683d3))) (q (q (w 0x10ba0f5c02303d5 0x94219442f804a 0x7f601981fc8867 0x6a2100c0330401) (w 0x23c15f41a9811a 0x7fe01981fe857f 0x293a078c03101e1 0xbc022425784ae)) (q (w 0x6b604681ac808b 0x6aa021c02f0085 0x2340d241ab811a 0xb0604782c0834b) (w 0x36a15ec08f0579 0x8406c40db8042 0x35e01080d681b3 0x11a278c09109e1)))) (q (q (q (w 0x942184047805e 0x110601a84408863 0x2b42527c03115ad 0xd45574ad1804a) (w 0x2fe00c80be955f 0x13a201fc017007d 0x5c01d44e98112 0xf600b803c8077)) (q (w 0x108a273c08909cd 0x742124423803a 0x7ce01581f2884b 0x76a014c02901bd) (w 0x6c0ec40df8036 0x76e00d81dc83b3 0x3020eec0870555 0x2140cf40c18032))) (q (q (w 0x676042819c833f 0x2ca2155c0870559 0xb1454642ad8c1a 0x2b5e1908af8951b) (w 0x1caa2acc5030ab1 0x29c595472b8c22 0x2b7e3058ade814f 0x292a57cc6231645)) (q (w 0x1cc40004a4b8bda 0x1cce39980008e63 0x239ac7350001 0x1d4c02740018e6e) (w 0x1d463a8804e8e6f 0x1aa027c757009d 0x1d8403547538ebe 0x1d5e3bd815080d7))))) (q (q (q (q (w 0x6ca0a8c77d02a1 0x1e140d9475f8f06 0x1d863e884048367 0x2002202c7cf0809) (w 0x203c0a8477b901e 0x1d86407876082a3 0x1ee23bac7cd0ee9 0x21843fe477d8f9a)) (q (w 0x1d7e430875e8f07 0x1ffa3c2c8570f6d 0x215c0d947b790ae 0x101642b84048367) (w 0x1e1a3ccc84f0f31 0x21443cd478790a2 0x1ee642887e48f37 0x1d9a3a5c8410e95))) (q (q (w 0x21043b647679082 0x1e2642087888edb 0x1cca398c8410e61 0x20b439b4733905a) (w 0x1d4e41687528e6f 0x1cd23e6c8030fd1 0x200c03547359006 0x1dae3e0876a80d7)) (q (w 0x23c6c7c10f19 0x1f0402740018f82 0xc60188014809f 0x5203bc0770029) (w 0xcc00a402f805e 0xd601a80148067 0x52039c0730029 0x228c00a407580ea)))) (q (q (q (w 0x1f3e46280148f83 0x523e8c8b50029 0x233400a47e59156 0x1ff646880148fd3) (w 0x523ffc8a70029 0x22f400a4801915e 0x203e46d80149007 0x52416c8c90029)) (q (w 0x22cc00a484191be 0x214645c8014909f 0x5242bc8c10029 0x2403f401591ae) (w 0x2e005807e8013 0x1fa006c00d00fd 0x9c01f407f90c6 0xee013803a807f))) (q (q (w 0xfa013c0270079 0x20c01d403d8106 0x9e04180268077 0x10a01fc01f0089) (w 0x7c0234043803e 0xbe00f802e808b 0x1fa023c8670f81 0x22143e7407f90ce)) (q (w 0x1f0643a87d08107 0x1fa23e7c86b0fc9 0x22443fe47d1911a 0x1fa643487fe8fcb) (w 0x200a3fec86f1001 0x226c40747ff90fa 0x200e444882c9003 0x213a407c89f1081)))))))) (q (q (q (q (q (q (q (w 0x21e4428482d90e6 0x213e44088569083 0x2dca00ac8970029 0x74c2fb48518c1a) (w 0x66c19583f890af 0x196c135866290c3 0xf1418c83f090c7 0x227e0ea82de910b)) (q (w 0x9cc0f348a3863e 0x251a453c2f305e2 0x75452c48ab8c0e 0x25f40cd8ac6915f) (w 0xc441a68339125e 0x196c43186909167 0xc4019830c916b 0x2aa437942d585aa))) (q (q (w 0xe3433988af1173 0x102421588b4917b 0x231607683089183 0x232616484f90db5) (w 0x233629081630a35 0x23462f585ed0029 0x235e334867313d5 0x236e19583191235)) (q (w 0x236c49b831b122d 0x116045804491b7 0xb1c36d81b905dd 0x187431389ee91bf) (w 0x290e52189e0958f 0x117a591c42908bd 0x15144dd4b2b885a 0x24825b9c9e51262)))) (q (q (q (w 0x249a5eec9b10a8e 0x2dcc5ee85430a92 0x2dce2f586da8a87 0xb1c36d4bdd89ee) (w 0x19b44f64bdf8bda 0x17d246bc8d713f6 0x1a543214be18cda 0x27842b689d497c7)) (q (w 0x24bc5b0891697cb 0x2fa60cd85dc97cf 0x24bc4958b951241 0xd4018853097d7) (w 0x2fbe310884497db 0x2fc63318863049d 0x20b25f9c1850275 0x1d6a5fac8010dbe))) (q (q (w 0x1a325fbc4e309ba 0x18744d3468d849a 0x13442324bf99276 0x172c00644c7898e) (w 0x15b44ec4bfb8b92 0x8fc32f4bfd93ca 0x30061c088a297ff 0x15dc601c4210a19)) (q (w 0x301616681fc8aef 0x2d563c1882316a9 0x34004800b0105 0x47c51548f991f2) (w 0x3043998768980f 0x1cce36b83088183 0x3026154831f07e1 0x26da605cab50a19))))) (q (q (q (q (w 0x2182606c9fb09ca 0x74416f4c0f8552 0xc221c4c38903a3 0xaa41f84c1181d2) (w 0x305626f85d89827 0x13cc60bc0e90a5d 0x240c467875a9833 0x307629d8aea9837)) (q (w 0x307e27285450bb1 0x307252ac62314a9 0x1432610c0bb14d6 0x27ba611c41f0fea) (w 0x163428f4c25883e 0x138c35e4c2789ea 0xe42274c298cea 0x3400480329857))) (q (q (w 0xe040ca83f2985b 0x17b4121865c985f 0x2f6454e82e09863 0x1de411c4c338176) (w 0x44c2af41238246 0x1fe63fc850e8ef3 0x93a619c3811865 0x17542274c358376)) (q (w 0xe420f8b11159a 0x1ebc3ef80bb0a76 0x2b363d8877314de 0x112a04cc0990051) (w 0x2d4287444b886a 0x30de27d8c169623 0xb7c1c481c91455 0x30ee074810c9873)))) (q (q (q (w 0x176a60ac57d1829 0x200261ec85d101a 0x18342fc4c3f8016 0x310e0af81109883) (w 0x1ff25e3c579178d 0x239c004800d0016 0xe1c0cd83f2988b 0x1bcc12d8362988f)) (q (w 0x30dc498425b871e 0xe2c57a4c498a72 0x3a45608c168717 0x25b460c891e9583) (w 0x55404e80d695eb 0x31360fd83069897 0x176a627cc171255 0x1e0224ec5df093a))) (q (q (w 0x158a0cec19d0ea6 0x18644a24781830a 0x314e08c855098a3 0xb3462ac5ed0db5) (w 0x138433586bc98af 0x19ae1c08bd889c3 0x1b6a5ecc56f18a5 0x27ba629c503059e)) (q (w 0x215442c87ad115e 0x1e063c0855c915f 0x31665b88c4b15b1 0x316e2038453085d) (w 0x302262ec4c509e1 0x1e0c4024c098702 0x318637d855c98bf 0x2fda619c3211865)))))) (q (q (q (q (q (w 0x18143754bf78112 0xa9433d86be98c7 0xc7c18a8af4854b 0x2bd65548854862b) (w 0x1af2632c67313b9 0x13cc28d4c678cf2 0x17640b785e098d3 0x31ae3a5875082df)) (q (w 0x1d3a636cb3d0bc1 0x129c2174c6f90ae 0x66c1fb4c718812 0x2cf43784c738656) (w 0x31de33d86f298eb 0xb346264c79871e 0x15fc1c886f4989b 0x15f433c86f08aff))) (q (q (w 0x15f663c857f0e9a 0x26a22bfc3811825 0x1432609c327063e 0x199c2fa45718ae2) (w 0x31ee3a3802698f3 0x17da63ec59716e1 0x7545a54c7f945a 0x32062ca842e9697)) (q (w 0x147a5a5c61d1695 0x217a641c4f50b0a 0x1e0c2a7477d8efa 0x19cc4f74c8590a6) (w 0x322633986bc990f 0x322e0d882590471 0x3102646c09b01ad 0x107c4f84a6194c2)))) (q (q (q (w 0x14c42688aae991f 0x2c00680309923 0x2fc636b8bf09927 0xb7a64ac04108c5) (w 0x325e1cb83210f5a 0x285a64cc0af05c1 0x604078417782ee 0xe342b987f89937)) (q (w 0x327e19c8306993b 0x19fe1ce867f0de5 0x200a514c1cf1451 0x200e47e800b0012) (w 0xdd2211c4970845 0x65c1fc4ca187c6 0x31bc3f74ca38736 0x205441a4c6f89ce))) (q (q (w 0x31fa653cb9d194b 0x189c3614ca983aa 0x9a41be4cab8552 0x15a460e4cad86ee) (w 0xedc1dc8062995f 0x32c606982f08773 0x75c2fb4cb3869a 0x32de0bf81a8996b)) (q (w 0x2e0a65cc4410a69 0x13342b14cbb8db2 0xb1457187fc997b 0x1400187970f82) (w 0x106c51547c1800e 0x18cc3754cbf8842 0x2bac55a85da9983 0x31742334aeb8336))))) (q (q (q (q (w 0x5ec0d44c5d88c6 0x2212661c111021a 0x216437948858552 0x331e45c82e0998b) (w 0x186c3fb8aef160d 0x14dc00a85150ce6 0x222414d82bb0af2 0x21ac39283510452)) (q (w 0xb8c1cb81d51082 0x14001802305c2 0x220420f801f000e 0x227a15dc88d1976) (w 0xd5443c87cf072e 0x2ec43486eb06a6 0x1c00280030576 0xaee4468cbb1102))) (q (q (w 0x21e43e7839715f1 0x21a4375835306aa 0x1c00280030176 0x21f44468cbb1102) (w 0x75456785f88e4b 0x32ec440887d083e 0x326c297489f911a 0x20c44485af0abe)) (q (w 0x2b3e2b385730af2 0xd0c3f4853f0a2a 0x1c002800306aa 0x2be665d88810db2) (w 0x1baa664c5791111 0x1c9444f886b15f2 0x1ebc3d88a3714de 0x220443e841f0576)))) (q (q (q (w 0x1f0215dc88d1976 0xb843d68859159e 0xd441a18879072e 0x1c002800306aa) (w 0xd4665d88810db2 0x14bc42a85e51991 0x216416582fb10ea 0xb8c37087ad105a)) (q (w 0xc1a887cf03aa 0x220436c8007000a 0xd145c542fb9976 0x1f9417d80bb10d2) (w 0xc15d84670dd6 0x9400f8007000a 0x964468cbb1102 0x9601283110dd5))) (q (q (w 0xc8415dc7171081 0xbee00380050006 0xd46010801f1875 0xd4443983130575) (w 0x1400182fb10d2 0x179618882fb800e 0x18bc00a872b0fc9 0x1ecc17181d510d6)) (q (w 0x14543fb87fb146e 0x1c0028003083e 0x139463686f08a2b 0x6a439180150ce6) (w 0x444086818f02f6 0x14dc28a80bb10d2 0x1ba438a88890af2 0x1c0028003111a))))))) (q (q (q (q (q (q (w 0x220402b8021003e 0x7e2f280251976 0x19cc42883970575 0x22343e787e5002a) (w 0x7c3ff86330c5a 0x1400180250bca 0x2b34171401f800e 0x1c2c407402583aa)) (q (w 0x14003801f02f7 0x39c0d4401f8006 0x21bc1618b8a8577 0x1f9200fc891003e) (w 0x1aac03f42e38dc2 0x1b743f245158d5a 0x1400f85e59002 0x224200fc003000e))) (q (q (w 0xf5418647258dba 0xf2461747c183f2 0x21ce05d8c9c90d7 0x1bc243ec40308ed) (w 0x13cc5c1489f8b02 0x1eee39b87ba959b 0x31da567c4f50a45 0x25c090439d873a)) (q (w 0x29560ea8a5495f3 0x2d62012c0bb0049 0x14ec3fc4b598a7e 0x2e0e1cb80bb0af2) (w 0x2e2e12583e506f9 0x2b8a617c28d0cb9 0xea61dc7c314fe 0x1b74400403b98d6)))) (q (q (q (w 0x31de125837c98db 0xdd264ec6a50e4d 0xe4c0e84cbb87ca 0x332627286c283a3) (w 0x15cc2874ccb8552 0x333e2b986f4999b 0x13a2668c3ad05e9 0x1afa669c5e1097a)) (q (w 0x7f41874cd58d2a 0x336653f87c299af 0x2e9266dc3f10de6 0x7f266ec2a9072e) (w 0xa4c0fe4cdf852a 0x338e0748a9a99c3 0x1c22672c6c90e11 0x196a673c6af0b8a))) (q (q (w 0xbca674c55d09aa 0x8600f80210046 0x1ff2011c00519bd 0x1c9444d802105f6) (w 0x1400180070622 0xd461a88b8c85f7 0x5ea66fcb3d15c5 0x220443c82fb1706)) (q (w 0x1c01087fd159a 0x21a2010c0050006 0x2222010c02106a2 0x17940108ceb8e2a) (w 0x8600380050006 0x1c22676c19b01f1 0x1c5c0104cef8786 0x213a010c7251136))))) (q (q (q (q (w 0xa546174725959a 0x3bc1874c2f83fa 0x140018c6c99e3 0x3bc66b4cf3800e) (w 0x2e3400f800500f2 0xc19f8c6c99eb 0x845c68007000a 0x2ec55982e4867f)) (q (w 0xd1456687e91102 0x2e3400f81d519e6 0x1f3c01082fb111a 0xb9600380050006) (w 0x2e34559c33918d9 0xc00380050042 0x15a438f888899e7 0x2ec666850f101e))) (q (q (w 0xd1456687e91102 0x29bc42186e71136 0x1ff417287b10f56 0x8417d8b8d19e6) (w 0x20c44687cf0c1a 0x33d409d8007000a 0x21ba172c00300ae 0xf8c172486f9566)) (q (w 0xe0442842e5971a 0x2204439817a90a3 0xd1456687fd0fd2 0xc36e889b0672) (w 0x21d45c68007000a 0x8417d808305ca 0x20e00380050006 0x157c2978181140d)))) (q (q (q (w 0x2ec28785670b82 0xd1456687e91102 0x29bc42186e71136 0xc60087b10f56) (w 0x15c003800500b6 0x8417d886700b2 0x13ec5c6888d0c1a 0x15e19f887910ea)) (q (w 0x225c67a85150e11 0x21841f982a90786 0x1400187cf0336 0x15c437405b800e) (w 0x1400187cf0042 0x15e0418b8d000e 0x14001871518d9 0x19cc0bd42e5800e))) (q (q (w 0x2bbc3738b9d1136 0xc3e287c7152e 0xbec4468007000a 0x1fc673825082f7) (w 0x16c1bf8ca10522 0x1fa4172888902f6 0x8c00a830f01d2 0x33d438486930a2a)) (q (w 0x7c02c83e30b82 0x183419f887905f6 0x1c00280030f9e 0x20c02b8b8d111a) (w 0x8e0ea8a72803f 0x8400f834318d9 0x1c0028003171a 0x107c5368a54803f)))))) (q (q (q (q (q (w 0x15e30c86e68043 0x139a02cc61d1951 0x2e745b08861097e 0x7c448405b8552) (w 0x1fe57a8a58803f 0xc00280070e49 0x21a41a283508107 0x7c6758b8d0a76)) (q (w 0x140018c6d0106 0xc22001c891000e 0x2ec010400581de 0x215c0e58a2a800f) (w 0x106c514401f8bee 0xe5c37c40218842 0xbd41a581e68107 0xb8c416417b85e2))) (q (q (w 0xc01980310f3e 0x12f40bb42e58bca 0xbee133824e82ef 0x4e219fc6730bed) (w 0x9bc15f435182ae 0x139e253848a897b 0xde228ac4b3085d 0x289230cc16502b2)) (q (w 0xc51847258006 0x18e00180628f8f 0x2e4a3e7c0031469 0xc5e747fd8006) (w 0xff600183fc90cf 0x2fb201ac0030069 0xc01948698006 0x1de00180768067)))) (q (q (q (w 0xc216ac00305a9 0xc03940318006 0x1d6001807480e7 0x30b2346c0030d19) (w 0xc649486f8006 0xe00183b890e7 0x1ff21dcc2a70eb5 0x28636d82f30142)) (q (w 0x176a43ac69512c5 0x1fa243cc1990af6 0x2384005800d0012 0x13d465e8ad88fd3) (w 0x33406a813a9103 0x7400d85fc9113 0x24006882c8bfb 0x2c0a446c8eb0016))) (q (q (w 0x594031467d8cfa 0x55c5f94891896a 0x225e36b837506fa 0x226e1a5834d0085) (w 0x20b2503c6b10e11 0x20c2416c2d105a6 0x9dc03148318e72 0xea41d58062944b)) (q (w 0xbbc0b08a249453 0x33841844a2585e6 0x199c3214a2b8616 0xeb416283749463) (w 0x29561c3896a946b 0x331a52cc0d30a3d 0x102c28a4a6d872e 0x2ace205842e94e7))))) (q (q (q (q (w 0x2b362bc853715bd 0x107c35e8ca50be9 0x29fc39e4af589ca 0x2c0e5ca8579106a) (w 0x2d7a57dcafb11cd 0x2d7e30986bf0552 0x19cc5c6c70b1229 0x102c2194b939202)) (q (w 0x1be40e38afa979f 0x205453f85f7055a 0x16c4704bed8dae 0x229c3f8839b018a) (w 0x106c4738731003e 0x17dc2fa82ad0396 0x1b5c450808110ca 0x16e04988e51202))) (q (q (w 0x216c37c808315f5 0x11c0f3805b146e 0x1a5427189090bda 0x1f0c41a8b5f16c2) (w 0x245447e857917da 0x1c5c385871511de 0x18cc20788e5120a 0x119c22f86050dd2)) (q (w 0x24404580530886 0x14145e789010dae 0x2e3202dcb9300aa 0x1c5447e4081959a) (w 0x15e439e40818102 0x23cc04089048fe3 0x16e4808b9300b6 0x16c040c7131219)))) (q (q (q (w 0x219666c83f280b7 0x2e744738a9311c9 0x205442d8835143e 0x23bc48a8be1146e) (w 0x199c34a87170e16 0x102c21784151212 0x70402d88f50a36 0x241430380550daa)) (q (w 0x22864808713121a 0x19cc1cb8b750be9 0x1c2c47789150642 0x3344708c450e2e) (w 0x22842f68047018e 0x1b403889050c0e 0x147c056841500de 0x102c4808713121a))) (q (q (w 0x70402d88f50a36 0x19a459d405b8daa 0x2b863398ae09143 0x13a202dc05b15d9) (w 0xe5c1704afb8fde 0x2d7e33685f69677 0xc225bac13706f5 0x110210ac30f042a)) (q (w 0x26c3fe4b8d881e 0xaa41fc4b9385e6 0x2fb6244855c979f 0x1bca5f9c39907e1) (w 0xcac5424c2d870e 0x140c51c4a858072 0xc24602830c9473 0x19ec15386be980b))))))))) (q (q (q (q (q (q (q (q (w 0xee615083b898db 0x36a649c3450dd5 0x144088810f0136 0x1bd2028c08d0116) (w 0x11a65ec39b0b06 0x13e427b848b1496 0x11e038805509ea 0x1102670c201043d)) (q (w 0x19dc3a64ceb881a 0x33d60da81e699e7 0x327a67bc4fb163d 0x13d447c4c9f8586) (w 0x2e0e1908b8299f3 0x127e251849f0bc1 0x97e12f826307f1 0x15a131c01101ad))) (q (q (w 0xf6456940578a8e 0x311460088ec99f7 0x1b403882c30596 0x20c43514cfd80de) (w 0x20c661a865c8d47 0x33fe20f857915c1 0x2bca680c6730de1 0x282681c9050e2e)) (q (w 0x23940ea88e715fe 0x119c21d86e90c66 0x23d456688f308be 0x16c048808b18d2) (w 0x24140798b1511fa 0x1c9c0e08415038e 0xcfc2fa86b51a06 0x181c59a89150ce6)))) (q (q (q (w 0x2bb2050cb15120a 0x286050890d0e26 0xfcc1fc827f0555 0xf1443286f284ff) (w 0x23b447583870636 0x23f40cd82c50586 0x33e447a42ab962a 0x1b403885790ada)) (q (w 0x1bc458a88fd00de 0x23bc02d82ab0db6 0x287c62242ab8e2e 0x243447786730556) (w 0x1b7448887130e2e 0x1bc0368071122a 0x28451b885b120a 0x2843858af28143))) (q (q (w 0x7dc18340a1920a 0xe5c6548cc48557 0x239e27d8a5e867f 0xe82488c24d0cb9) (w 0x6dc0f343a18f76 0x234045810e8f77 0x243252fc0a111c2 0x1c2c3898915143e)) (q (w 0x1eb442c8aed15e7 0xc0c10f88e519fa 0x23bc62281eb14be 0x1c5c1a282c3059a) (w 0x1bc036805300e2 0x284470808f0116 0x6f4100430395da 0x23940e38355043e))))) (q (q (q (q (w 0x21643d68c0105be 0x23c045806f185a 0xc4c57680a111c2 0x6f61cb830311d6) (w 0x22c037835519c1 0x2bb405088e1011e 0x75445c82de94bf 0xb440f58a5f11ca)) (q (w 0xc4c1cb81bd11da 0x311418188eb00a6 0x19cc038806f00da 0x1c4c38b890d11de) (w 0x2bb43858aed122a 0x2340458110837b 0x238457681bd069a 0x336444241eb8142))) (q (q (w 0x23bc1c38c2d1173 0x1c4c38b8915121a 0x23b44758aed0e16 0xba452f88e5058a) (w 0xc0c0de82c703d6 0x245433980808607 0xc0c33287010103 0x7040de81eb05ce)) (q (w 0x1c2c04041bd95da 0x164472408195da 0x20c1aa885900b3 0x1b40388c4500a2) (w 0x20405088e100de 0x1c4c486871711de 0x2c5447e88f50af2 0x146576870b122a)))) (q (q (q (w 0x105422f85290db5 0x24458388f30bea 0x6f458a88fd00b6 0x234045810f0102) (w 0x23841a686eb0c0a 0x1c4c48682a90142 0x1cec576871711de 0x23f447a85790102)) (q (w 0x1443858915162a 0x15e40408a1515da 0x245458a88fd11ea 0x2412046caed0e16) (w 0x239431988f3159a 0x1441a686eb011a 0x238458a88fd11ea 0x1c2c48a80810142))) (q (q (w 0x2bcc477405195da 0x1445a38c450e2e 0x1b405088e115da 0x20c2046c07100de) (w 0x1a4c10f851b008e 0x1af40e384151212 0x13942fb85f5172a 0x181431988f3120a)) (q (w 0x22c03783550dd6 0x2c5447e805b011e 0x2040e080a111c2 0x243402980550d22) (w 0x14438589150e26 0x2bbc42c8a2d15da 0x216402c808d10b6 0x1445a38c45011a)))))) (q (q (q (q (q (w 0x2bb40408713121a 0x1b403880a111c2 0xe34379404780de 0x14e1cb8b4280a3) (w 0x156069834905e5 0x331a02cc3871109 0x3c515405b871a 0x1b616187fd1726)) (q (w 0xc2a037c00f01ad 0x1c616180e9066e 0x20616583e3060d 0x1b6a045c4110915) (w 0xc4c16f408d89e6 0xdfc1e183f0811f 0x24616182f1060e 0x2861bf80ad05e1))) (q (q (w 0x6f619983d9060d 0x24020e0c7750ff5 0x2c4374047808e 0xc0e0238aa083d7) (w 0x2c004800d1081 0x2d344b74411808e 0x2400687e48e77 0x326a418c0470016)) (q (w 0x6dc17d48418146 0x21be2658cea85f7 0x262442c28d1869 0xb2c650409982e2) (w 0x108e201842282e3 0x5da3e0c33b0f81 0x183442b41778112 0xc56192831490af)))) (q (q (q (w 0x21420e8c31f03a1 0xcbc4224851863e 0x23864478c1a908b 0x672460c40b1181) (w 0x151c5f7419d810a 0x23ae29d8c4891cb 0x9200dc01b0041 0x186c67f40218c46)) (q (w 0x23b630d8af4804b 0x1682477c08918dd 0x18a2cfc59f00be 0x23122d0c04702aa) (w 0x19c465a48c5859e 0x21162a388448ce3 0x82472c32d11c9 0x2e0c4d14021864a))) (q (q (w 0x2f1c37848f39256 0xcc018830e91eb 0x2fec0058009111a 0x7aa47ec0470b96) (w 0x2e0c48d41eb808e 0x3bc297490192da 0x242614a81ea920b 0x27aa486c0410451)) (q (w 0x12b421949159606 0x203a219c46308ca 0x11c005800d0012 0x300454e857e901f) (w 0xdf40dd81fc8aff 0x5841e04a158686 0x56c020810c94bf 0x33b2550c1a90356))))) (q (q (q (q (w 0xc1a576c0bb0642 0x14ec5754af383f2 0x56425885a695d7 0x2bd61de85650aba) (w 0x129626184a509e1 0x15740ac84af0b4d 0x273a57fc4a50aca 0x2c565e389c10ae6)) (q (w 0x2cd630686071295 0x21d64b2887512c1 0x27144b088f313bd 0x11c004887291e7) (w 0x258439589569687 0x26e25a3c96512b2 0x2b525f7c60b0c0e 0x2b5630d841f0a6e))) (q (q (w 0x306e18d83c5188d 0x25544a8891912a6 0x31260518138986b 0x2632637c0bb00b5) (w 0x169a64dc9930ce6 0x56409c4ca180ba 0xfb2654c5650aba 0xc7c49b4cc5830e)) (q (w 0x1b844b54ce18626 0x1232676c98f19d7 0x174c0a84cf98952 0x47c0598bd90722) (w 0x1ee4396825708ee 0x9f45fb8a170f36 0x106c0d8825909ba 0x19bc2fb86bd0d7e)))) (q (q (q (w 0x28b442e866d15c2 0x214c3c18aef10b2 0x216c4148a49148e 0x2b82059c57915ca) (w 0x302c59241518c36 0x1afa1c8c41f0a6e 0x1054570447795de 0x302e07580728f73)) (q (w 0x15542a7817315f1 0x259c36e896095f3 0x33fe21e852c99fb 0x3122681c15b0349) (w 0x3b41874c498302 0x1624094855e9a0b 0x341e023848100c6 0x3426009848504a1))) (q (q (w 0x342e265840d0915 0x197c2f6828f049d 0xa441274d0d8cb6 0x18a127c6610cb6) (w 0x165602385950b32 0x1874362849b0be9 0x136c22645998552 0xa443844437886e)) (q (w 0x3c2687c3e506ea 0x13fc06c4d118136 0x344e688852f09e6 0x157468ac1591891) (w 0x345e27d856511ce 0x1c9432e4d19899e 0x15e45724d1b808e 0x347e0b283be9a3b))))))) (q (q (q (q (q (q (w 0x11c5144d2184e6 0x348e27f80f09453 0x17240058bfb1001 0x2b7a692c0470b96) (w 0x17240044d278cda 0x34960238d250b96 0x30fe023800d187d 0x3262694c27505e9)) (q (w 0xd046084d2b8642 0x34be0ab813a9a5b 0x2d0c687829106fa 0x3bc384852d09a6) (w 0xb2c53c85b701da 0x4543ae4d3189e6 0x1b6428f4d338ea2 0x34c0ae815f1962))) (q (q (w 0xbcc0f080309a6b 0x34de36c84f709f2 0x18a69cc4f30a41 0x34ee023858f0b16) (w 0x1c92590c3411641 0x11c3e34725808e 0x18e02380628f8f 0x10a01fc047007d)) (q (w 0x11c3e74043808e 0x219e02388668f9f 0x2e5a1fec04707f9 0x11c5fd4b97808e) (w 0x36023800c97f7 0x2a004c0470011 0x11c346400b808e 0x21ce02388728d1b)))) (q (q (q (w 0x2892001c0470005 0x11c44d4a25808e 0x11e02388909137 0x18263048621128d) (w 0x18244a2861513d1 0x1856063851e8c13 0x60c1d7824106e9 0x2d22448c13b00c6)) (q (w 0x1a4269ecafd0cda 0x11bc3ad4d3f8956 0xec41d780629a83 0xe9c1d280629a87) (w 0x78c1db82f4874b 0x92400543a78db2 0x35160f082ee8493 0x1ed26a3c2a918e5))) (q (q (w 0x2a9c4c74d4994fe 0x25e26a5c37f0702 0x1baa6a6c6dd0dbe 0x35463198d4f8686) (w 0x10a5e6c3af1799 0x27126a9c3450686 0x18a6aac53909e6 0x355e2ae812f0902)) (q (w 0x157a6acc4f515b2 0x12cc0314d579aae 0x356e5b88c6902c2 0xece1da83b300c5) (w 0xf421dac0cf05e1 0x16cc6834d5d867a 0x341e1f187088b67 0x28ac086821105e5))))) (q (q (q (q (w 0x3c07080c50616 0x305a108c3370586 0xfac1f488310b92 0x1b7419b82c31822) (w 0x2a5654a86e69abf 0x26d429e862b07e6 0x14cc087843d031e 0x1b744d1832d0b92)) (q (w 0xcb455e8044865b 0x6d44a382ef06fe 0x357c27e803303ee 0x20c42e48c19138a) (w 0xf0c1f483d907d6 0x1b74608807101d2 0x84610883370586 0xcb65fd84fd0a69))) (q (q (w 0x3ea2cac5950a3d 0xcc401c86e71532 0x357e53f8bbe8c57 0x2bca6b0cb150de9) (w 0x1c226b1c2c3066a 0x142c6154d658d5e 0x2dc42f489c509b2 0x35944f9873d0ace)) (q (w 0x1f7c3b980fd031e 0x210c424884b14fe 0x27e43158b05015a 0x15242db86dd0e1e) (w 0x142e01c83310c4a 0x2b442687430121 0x268c154862b160a 0x142c1ec82fd060a)))) (q (q (q (w 0x24ac2a480dd0662 0x24631282110dba 0x89c112826d057d 0xafc0488946857f) (w 0x27d41ec82fd060a 0x2eaa15fc07d0dba 0xc1c0fb803109fa 0xafc0488947066a)) (q (w 0x27d42db80ed0586 0x159c5b840918dba 0x29fc57386f1138a 0x2c140568843102a) (w 0x251c33983310c56 0xfa43878d6313f2 0x27a431a80911686 0x26d401f85490c4a))) (q (q (w 0x84449580dd0dc6 0x263a048c6dd13ea 0x1bcc616837f1a1e 0x328c25f88ee857f) (w 0x1d0c2cc8b61173a 0x216c42f8a2d15de 0x223c15482bf10b2 0x19cc19886270dba)) (q (w 0xfa44848708857f 0xafc4f444bf9686 0x27e44a3871d1346 0x2d0c1f4870f1ac6) (w 0x1734108892b0586 0x110c36e89f50b6e 0x181437342bf8122 0x216420a8a9708ba)))))) (q (q (q (q (q (w 0x15cc197873d1142 0x1c744fc89f31346 0x274c275870f1aca 0x27142a0852d09f6) (w 0x1b742db843d14d2 0x18dc02184648a17 0x142c17e87fd03c2 0x14b453484fd00ee)) (q (w 0x24415f843d09d6 0x24ac07682c30dc6 0x1b744fa85b70422 0x1ab435588728123) (w 0x24638c8090857f 0xe1c6238d490f85 0x189c11389468a17 0x3f437380370c0a))) (q (q (w 0xfcc3e28771152e 0x268c197837f097a 0x183c373459993ea 0x22863b9884b0c1f) (w 0x166417880ad01f2 0x268c0cd832f0a8e 0x159c3bc459993be 0x1e1427d879706ca)) (q (w 0x142c3e189d314fe 0x1c344fc8387188e 0x268c2e4832f0b32 0xbf4182898f10e6) (w 0xf0c1f183e907b2 0x24ac07680dd0586 0x1b7404889df0422 0x1de615f87088b33)))) (q (q (q (w 0x15a477ca970c1d 0x2b44f480f91532 0x1f141f9837f05e2 0x27d40cd854711de) (w 0x189c54a8d469533 0xcd454c4a958a8e 0x1de44fa8a95128e 0x3b406e82c30b92)) (q (w 0x2444ef82111256 0x27e23bcc5990dba 0x2ecc4e9850b0e1a 0x251c54a89f5057e) (w 0x3b43bc8b431ac6 0x2444ef82111256 0x1de636e898f0b32 0x2a663da856d1879))) (q (q (w 0x16a438689f9070e 0x274c573c98f0e12 0x1b742a382bf1766 0x7642fb4bab8336) (w 0x29244218235102a 0x27a450480570cce 0x1c244f987870d26 0x12e42e48d65142e)) (q (w 0xa9c4a38d6310e6 0x3b416b86e30552 0x27d42cc8903119e 0x277c2a388ef104e) (w 0x1b74108892b0122 0x16ac2b588e080af 0xe145fb85df0bc2 0x202402b83f90706))))) (q (q (q (q (w 0x233c44788ef0f8a 0xf241e38bab13ea 0x3b42cc898f0ef2 0x84449585470336) (w 0x1e1e36e809113be 0x2fdc2f08b010d81 0xfe41bf8383070a 0x15c3e28809106e)) (q (w 0x2ecc349872711de 0x2eac4fa878713a6 0x66c3bc83c9078e 0x223c07686e307de) (w 0x2444ef8547119e 0x263c2cc82111256 0x1e944e940578dba 0x133c6b28d1713e6))) (q (q (w 0x1b06384890909a6 0x19e425d840108f1 0x153c018873d0bb2 0x274c0fd856d177e) (w 0x16a42e485c11686 0x20342be87e30d82 0x210c4258a7f0f6e 0x263c481888f01da)) (q (w 0x277c2a389f50c1e 0x27e416183071256 0x15c4d183330e22 0x1b7410880910b32) (w 0x1b7402b89a30e36 0x8c42d68b9e80af 0x1afc3228b5504fa 0x274c57788290ada)))) (q (q (q (w 0x1b0468b885b10a6 0x19a43848693099e 0x10fc4f9871b13ea 0xc425c85c91aca) (w 0x358c0fb89f910e6 0xc1c4d189470e22 0xc44372832f0662 0x24ac07682c300ae)) (q (w 0x240c467888f0422 0x263c2cc809113be 0x2fec6b240578dba 0x994018887304a2) (w 0xdd45e083ff051a 0x28841d18307034e 0x69e07682c30666 0xbbc0db8bdb03f9))) (q (q (w 0x1c9c6b28a35075a 0x341c15f8909052a 0x5c21d1c2c3060e 0x2d0c146837d1a5e) (w 0xc1c1d185c90b82 0x27e21d1c0ed0586 0x15f61bf83ad1532 0x183e2ed8c5f0aa1)) (q (w 0x183c2b4851f1389 0x44c09d815502b2 0x17044e9857d1522 0xe82307c5a90a4e) (w 0x3e40a6849f04be 0x20dc3b983f90d7e 0x23bc42587c51012 0x189c15486ed0dce)))))))) (q (q (q (q (q (q (q (w 0x1a4c15f89f50e4e 0xcd44a3860f1a0e 0x268c197819b0746 0x166402b835d034e) (w 0x240c04889df0a8e 0x374076892b111e 0x84416b86dd0dc6 0x2461c28bf680af)) (q (w 0xfe41e483c704be 0x1d0c4c786bf1956 0x21244268a3515de 0xaa40fe86e70376) (w 0x1a4c14a8a950c4e 0x223c386870913ea 0x151c0cd8947119e 0x1c9c3558908829b))) (q (q (w 0x25401441a78e12 0x3f407f876d0053 0xfe42d582090eba 0x20343a186e70bb6) (w 0x217442f8771152e 0x1ed41e483c710b2 0x233c4c783870a16 0x15b42a3819b1206)) (q (w 0x277c0a681a6812b 0x1b74371892b1346 0xc441878a7d0422 0xb0c02b8309066a) (w 0x177c1308bf6834f 0x1cfc40687430416 0x2124425884d0ade 0xf2437388450413)))) (q (q (q (w 0x263c54a86270552 0x223c3868a3513ea 0xafe0cd8547119e 0x27e404a857d06e9) (w 0x151c36e86df057e 0x274c13d828d0336 0x277c2e485c103d6 0x16a449589a3128e)) (q (w 0x29f410886dd034e 0xcd4188830f03da 0x69e16180570612 0x27cc424866908ed) (w 0x189c1548d650dce 0x1c244fa86931212 0x27144fc85410e32 0x251c2db8a790e1e))) (q (q (w 0x69c36e892b1346 0xc441878a7d0422 0xb0c02b8309066a 0x14d427f87e4834f) (w 0x13fc29742bf865a 0x7dc15f843f0fca 0x27d454a894714e2 0x277c495832f0e1a)) (q (w 0xe862e48a7d1346 0x239c3cb84cb1789 0x1f0c4e98a7f09f6 0xe844fc8c470a16) (w 0x263c418832f0b92 0x1b7449589a313be 0xf0c02b8a7d0422 0xe860d383e907c6))))) (q (q (q (q (w 0x27d442c862516a1 0x13ec4e98719199e 0x1c3c4fc838714ee 0x29e44e2843d136a) (w 0xcbc2a085330dba 0x268c4c78831138a 0x29e42db86dd1256 0xe8e1548ba4865f)) (q (w 0xcba23bc3870cd2 0xf8c02b8a7d0422 0x15e1d081a707d2 0x128c13e81910eb5) (w 0xd8c1f883f30296 0x1d0c3cb8c2d04b6 0x210c4268a7f0f0a 0xfac38441a7870e))) (q (q (w 0x1b9c1e3820884b7 0x189c1548a95108a 0x252104c19b0662 0x1b744fc86dd0dbe) (w 0xb0c07783090622 0x25602b83eb0e1a 0x27a43048a8115f9 0x1a944fc89f3070e)) (q (w 0x2544e9432f9766 0xc4419a870d065e 0xfac16180ef0612 0x1b7449586dd00ae) (w 0x25636e898f0422 0x182409a8a811ac1 0x6ec1bf837d011a 0x7f44fc81bf1782)))) (q (q (q (w 0xc4418780790dba 0xb0c0778309066a 0xcbe02b83eb0e1a 0x1b74197809513bd) (w 0x14bc6aa89de812b 0x172c36e8719012a 0x1b744a3805701de 0xb0c0778309066a)) (q (w 0x277a04ac05707d6 0x172c387892b029a 0xc2419a8311061e 0x53616183eb01de) (w 0x19cc0ed87890ea1 0xa9435f820b0cf2 0x29fc577873f197a 0x150437388431092))) (q (q (w 0x271431382a9035e 0x240c4a381fd13ea 0x1a4c53c892b111e 0x5344fc87090e4e) (w 0xb5c36e86e3012a 0x29f42e580790422 0xcd4188830f03da 0x15c1f580ef0612)) (q (w 0x3bc53e89a30586 0xc2a02bc6dd00ae 0xb0c19983d51686 0x14d204ac3d70606) (w 0x2a0a6c0ed09fe 0x76e26a818b052e 0x33c2108c39707e5 0x172400442a587d6)))))) (q (q (q (q (q (w 0x19a4536432f829a 0xe8627e8bb88663 0xb3c1f481f91a09 0x2421e832e87ab) (w 0xf5c2e5852e87af 0x2af21ebc4ff07aa 0xfa4005857d8b92 0xb340fb82a5061e)) (q (w 0x1b741d083d70fca 0x263c619892a87af 0x268c1e183e30682 0x7dc53d830f0616) (w 0x10fc1964599859a 0x15a44e9432d801a 0x14bc2d485c115d6 0xc344d183411256))) (q (q (w 0xcb41f481f90f82 0x277c2cc87e509fa 0x13f4297432d8dba 0x27a2307c5b70b33) (w 0x1ec45378511083e 0x24ac1c080bb05c2 0x268c1f18341131e 0x7dc53d830f0616)) (q (w 0xcb430787e5059a 0x1b741eb89b50a7a 0xb340fb82a4865b 0x27a430f86e68a7b) (w 0x14f42cc87e48c1f 0xcb636e832d0b96 0x11042ccc5c90a5d 0xf5c19684ff0022)))) (q (q (q (w 0x5342e5832e87af 0xcb41ea83d7029b 0x277c4508aec865b 0x268c2a0870f0e1a) (w 0x24ac06e86dd0e22 0x87a197c6dd01d2 0xdc19d83d78566 0x1dd457680fb1346)) (q (w 0x143c61087fb038e 0x20c44e981f90ad2 0x16dc2e485c113be 0x359448446c18176) (w 0x18144f98709044a 0x3ec373873d006e 0x71c3ba884310b2 0x30843fd8a650fea))) (q (q (w 0x150436e85790a1e 0x17c44f440fb8176 0x29bc42185110dce 0xb8466387b10f56) (w 0x2ec38e89a3072e 0x24ac2a0832f13f2 0x17c636e832d01d2 0xcec38d80fb13e9)) (q (w 0x277c5c189a307b2 0x1b0419789f90be2 0x3a4077892b0a82 0x3ee36e832d01ba) (w 0x27e44fa802513d1 0x277c4da87110e36 0xb3416a871d0742 0x3a46ae88c51a5a))))) (q (q (q (q (w 0x1b744d1892b07b2 0xca4191831100ae 0x15c36e896101f6 0xc8e2f1851a81f7) (w 0x2fec196c1f90619 0x3a460c83410743 0x148446680d68be3 0x13cc02b85f10d83)) (q (w 0x101c00880fb138a 0xfac00646e58dba 0x1b9621f86e507d2 0x2a623b9c1f9061d) (w 0x277c4e985470336 0x29a42d485b70b82 0x15c4b089f9072e 0x27142f8892b0dca))) (q (q (w 0x9fa3bac6dd01f6 0x2dc3aa86bb0f4e 0x12742ef826107f2 0x1d0c17082df0dce) (w 0x217c3d68a97101a 0x151c194885910ba 0x73c4f447798336 0x223c64c82df0e52)) (q (w 0xca420086dd119e 0x9fc35d8a328f0f 0x1e1c3d587c307f2 0x223c3a687550f4e) (w 0x1aee19486dd1206 0xa9c3c3c70d13e9 0x27a23d8c7c307f2 0x1ec43d582df03ae)))) (q (q (q (w 0x176c2ef856f0d76 0x151c1948203093a 0x17044e985a90336 0x37452d449d8dba) (w 0xa6c111803701fa 0x1b9c1fc81c70c0a 0x1eb454b874305be 0x127440488110ee2)) (q (w 0x24ac0cd85470652 0x102c29140378dba 0x50409d8b1f0b3a 0x7e401b8d4b1896) (w 0x25842e585c117f6 0x1b9400884f300ae 0x29a436e80fb138a 0x1b943ba870f13be))) (q (q (w 0x1b7407d89c50be2 0x127633989e8806f 0x1b9453446bb8de6 0x1dd636e80fb138a) (w 0x10a40e3803f043d 0x2044c786c100fe 0x274c0fc82b30ada 0x13cc3ba85c117f6)) (q (w 0x17c449583290022 0x15c4b080fb138a 0x268c38e89df0676 0x27e23bac6dd006e) (w 0xdc4d187750e22 0x2fec53440378dba 0x2714372803707d2 0x287201bc6dd01f6))))))) (q (q (q (q (q (q (w 0x1e2c4fc8755093e 0x187c4fa80df0e1a 0x1b74481888f0c4a 0xb7c373836304b2) (w 0x29fc3c2880d15ae 0x1f243b887ad152e 0x66c33587c50f86 0x37e2a483810652)) (q (w 0x1c3c4fc81a70c1d 0x1f940d780df13be 0x80c29780dd01da 0xdc48188cf111e) (w 0xf0c02b89610652 0xf644d183e3131e 0x33fc4da85490972 0x13cc1f583e91062))) (q (q (w 0x3ec4e28c191256 0x137c47040df8dba 0xf1c1c585e104c2 0x1eb440687430b5a) (w 0x217c3bc819b0a16 0x268c03f885910ba 0x1c6c1c6856d0f6a 0x1c345d989f913a6)) (q (w 0x1b74481888f0d56 0x69e25c85490652 0x1c24470869309c1 0x19ac4358261078e) (w 0x27cc25c819b15e2 0x212457786dd1aca 0x1eac1c5884d0e86 0xca43128b051086)))) (q (q (q (w 0x27e41c68bc889bf 0x29fc26f89a30e22 0x27d43128b051086 0x24ac1948203034e) (w 0x258407d89c51832 0x37c6b289f300ae 0x199c4f441a78dba 0x2c144248aef0d7a)) (q (w 0x1aac4fa862509ca 0x69c4c78d070d26 0x271460c892b0652 0x27cc02b896101f6) (w 0x1b744ef80df1aca 0x2f243128b52834f 0x1c644d18d4b13ea 0x2ecc6838cfb0282))) (q (q (w 0x1f9426982cd03ee 0x1c3c076852d13f2 0x35944f981a714f2 0x24ac194803709e6) (w 0x258407d89c51832 0x50606f80570dba 0x1b7407d8a691389 0x110c01b81410882)) (q (w 0x14f422082be8283 0x50403d807901de 0x50601b86dd0886 0xa2c22a84530445) (w 0x1b6c38486c10372 0x20c425f87e5059a 0x14b429780ef01da 0x37c0a089b519fe))))) (q (q (q (q (w 0x271427980571832 0x37e01b86dd01f6 0x1b8c4228bab1411 0xb8455180f88283) (w 0x5042b3851f015a 0x70c44b898f0702 0x3742a3819b0db6 0xc3c49589a30622)) (q (w 0xb346968cfb060e 0xfa40fc83d50fca 0x17242e089df1062 0x37c2d485b70b96) (w 0x25844e284f3006e 0xde02b86dd01f6 0x37e36d840b0a35 0x2b4304862b1369))) (q (q (w 0x37428d851f0852 0xf2410440f9928e 0xa5457389f5152a 0x263c07c830d03da) (w 0x271427980df0596 0x233c44785670ad2 0x258401b8947064e 0x17044e985a900ae)) (q (w 0x16dc4ef819b0a8e 0xfa44628c4d0fca 0x1b742e485cb1062 0x37c47289e881bf) (w 0x15c37180f306b6 0x268c2d48037128e 0x37e36e85b713be 0x2fda07cc6090dcd)))) (q (q (q (w 0x176c2ec814502d6 0x1edc40681d10aa2 0x1b9c421884b0f56 0x27a207dc627064e) (w 0x44c6a581419146 0x16a43d587b70aa2 0xc3a0a2c5c113a6 0xb2c1ba81a7851a)) (q (w 0x8261bf8381131e 0x153c31f84c10d45 0x1ea46558b610f06 0xfe40a0816d0bae) (w 0x5143e1883507e2 0x240c467888f01f6 0x17044e985a9064e 0x16dc4ef862704f6))) (q (q (w 0x251c38689f50552 0x24ac0748209006e 0x20c41f489a301be 0x15c4b085c90b96) (w 0x28dc2fc40fb8dba 0x5044f487af03aa 0x2714279851b082a 0x82407d85670ad2)) (q (w 0x268c06f892b01d2 0x16dc4ef805712c2 0x27d431385c113a6 0x172c41883e90e1a) (w 0xdc36e89470b92 0x44c55340df8e22 0x21542a8837f131e 0x3ee53f87b70dea)))))) (q (q (q (w 0x189c4d1871b13e9 0x151c2ed86e70336 0x1cc4235875c828b 0x2f6404b811d1872) (w 0x1e0c17085510a9e 0x214c0e484010f5a 0x215403f82d510b2 0x30444628c4d071a)) (q (w 0x25846ae833d131e 0x9ec48188cf111e 0x1cc2104c0e90ada 0x223c3ae88e108da) (w 0x30e2111c903119e 0x21ac111847108d6 0x88e48188cf111e 0x263c16581a706f9))) (q (q (w 0x51c0e481130446 0xb7c2a8854f012e 0x1eb43c181d105c2 0xe5c571885910a6) (w 0x24ac07482091346 0x1f0c4038843028a 0x37c4fc856d01f6 0x20c44e9827b07d2)) (q (w 0x172c2e485c113be 0x251c19385a90b6e 0x15c36e8961006e 0x151c6aa8c4e81bf) (w 0x28b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139101912670389),(2,855785096552530079),(3,30528623955072463600427033),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(13,2048733840631423137338152290746374),(15,3969679664602973421370283956984697224433811460),(16,30528955996465790372356121),(17,15385039451826013151252),(18,4612194980717128228937),(19,145140366901257),(20,1252030385236402197),(23,106663500726409),(24,106663500767378),(25,106663836401810),(26,109414427410578),(27,12282306681),(29,188180185631259202587132502020),(30,145140367032329),(31,13423018121),(33,11275534473),(34,13423149193),(35,130306960498860),(39,15089778950057228369924),(40,1711436585125765173),(41,14056981969857986076708),(42,7859128224800700661913),(43,12282404985),(44,96718677764131257345040425),(45,4612172439626495467540),(49,13691617436),(53,14942214005766452543494),(54,64079857665652720261169304),(55,810737553594581141),(56,100617462005913),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,4612100382032457539620),(64,102816686727334),(65,14020088505352482988085),(69,981900731069595851),(70,15168348338),(71,11363487116369903132708),(72,153823748380749206129592357108796140601348),(74,927847638929694901),(76,152835740360727),(80,828761849184362517),(83,15704744083),(89,1393950400817067627923708945881330515504578564),(95,10182836931263069331474),(96,1703885825068828578298268649308164),(107,810733705035423890),(108,954848893111279762),(109,954862087519248530),(111,14966775929),(120,819742003801809042),(124,1693445826988933176),(125,1032497305732399955823213371445),(131,60755311598650549368701076),(145,17614096474918247351157474233877225490),(160,11363653752305230454825),(162,8191178593986149097561),(166,108863933497491),(168,4612194980716792586308),(183,12986944727638820388895),(184,103366643867818),(187,14462675240287337824262),(189,75262569062031781549850772),(206,193137990638882247014594314246),(207,10625756950164884652056),(210,864779649745649816),(212,1008911880453079196),(213,1008911880453079192),(214,1008911880453062808),(217,1878024136908111907),(222,869295345544609958),(224,2793753),(232,1387144422915153961),(236,10773132750418941878306),(237,131406606360739),(238,11215908654132681343016),(243,94569275629730),(244,98967322140834),(245,113261375971486),(249,10846928735012546469922),(254,95668787273890),(255,100067236446375),(256,100067236438178),(264,96718677547956825762471968),(266,8597038522895112151190),(292,1058459173606678686),(295,71335294344902343740719266),(299,1342104578082299938),(301,130856783372447),(303,11806407135271382786080),(304,11806208971939237896224),(305,878300893853974677),(319,6491123774564741343056225133461536),(338,100617260679327),(341,7010591510958326489251),(342,13134568225872584024105),(349,8265006124671490531479),(350,864788446912544936),(352,1080969475564880040),(369,106663500726327),(370,106664775925906),(381,102266259726501),(385,113262516822174),(394,8191313741004612739113),(401,1013432526000767172),(406,7010591510958125162646),(407,76471310279066342887194677),(408,37783101309038718083309588),(415,37782916828106973918961705),(424,851282594758877330),(452,11363460092572981370921),(453,11363460092572981239833),(456,34155881083317010591031369),(462,1711436585461260333),(464,67404809529489419767455894),(465,309519166034519324153791086633),(466,112163139592379),(467,9335002860335821774996),(473,112163139592373),(474,6936804533563976556697),(476,18776927656597554358921924727409786884),(477,1135012671898730676),(478,14228742341),(488,869297544769233046),(490,100617059377299),(491,58337459986447837458366600),(509,869298644213711014),(510,139103053717676),(514,1878041731241902147),(520,927847088032825408),(529,1459212463790161989),(530,11953940561512800755778),(535,112163609419970),(536,116561655931074),(537,8560244123836442230920),(539,812120101642985617424204242952),(544,113263121064130),(549,99139259480963673854910532),(571,309519166034514820554163707945),(590,68727060930662),(591,12986998773583127879712),(594,131956429430987),(606,1080969476370210990),(607,8191282210866801655959),(611,1044957722989633672),(624,111225344864161332294426697),(627,981897982089142466),(628,12396716465226540220488),(632,1080987069898670284),(645,309514329630070912962005499929),(650,130305551278274),(673,1117015866313211993),(684,70730351788226115544768659),(696,12544195846072802320452),(699,12544240887017079742541),(702,13893181590),(703,279804976653797196712353636393),(714,1013427028240990356),(716,14094557334),(719,1135030266232520916),(720,112161730027669),(722,71939277486232558187692190),(729,71032693923596414051778719),(754,136352462291090),(760,7859191281793493180569),(766,1603340847951945733),(772,11275280489),(778,990909030103982227),(780,995399983804268701),(812,71032767724088456044175514),(821,96717644530288698228908057),(823,13134563722822712729677),(824,13134563722822712467501),(830,13134644787616005333065),(831,1711436584655953965),(837,138554573168874),(838,71939757254703061325463715),(861,1711436585461661756),(864,7859258839086237155474),(914,139104127639708),(916,14351864145614343290884),(917,107599010140683813457141833),(918,14499438098204019703812),(919,1541621601013594069809542570573828),(920,14647012050793696116740),(921,1022421581367271574),(922,14942159955973048942596),(923,14794631044877875544068),(924,15089787958356128956422),(925,4056932568687735245241479412228150),(926,1711436585461702748),(927,3481897),(928,106691873031597623897301040),(929,3547457),(930,3383611),(933,3252489),(934,14315015698961427202052),(935,14499483139698522718212),(936,14610163604140780027908),(937,14794640053176776130566),(938,14942204997467551956996),(939,126940605530679197676290068),(940,14351918195407746891782),(941,1582216129875072045039775274549252),(942,14610172612439680614406),(943,1860009738398629923),(944,1932084926770348099),(945,12544348973408136634373),(947,3252501),(949,3350805),(950,3252503),(952,3449113),(953,7010587004609718722710),(955,3186971),(957,3514715),(958,3121467),(960,990912328639266975),(961,3383643),(962,3416379),(963,16979460198),(964,3252517),(966,3350821),(967,3252519),(970,3449129),(971,1711436584052072507),(972,3186987),(973,3219755),(975,1121496924677259414),(978,14020088508102268952667),(981,3416373),(982,3449141),(985,3547445),(986,1711436584387829820),(987,3416411),(988,7268580177124371767388),(989,94569476980901),(992,869295345141883030),(995,8781708649255677542556),(997,1053957774546190498),(998,3318091),(999,139103053766828),(1000,106663500726372),(1002,3252549),(1006,3449161),(1007,3481929),(1008,3514697),(1009,3187019),(1012,927837191354384408),(1016,14020088508102268952661),(1017,1878051628054650948),(1018,3449173),(1020,27808540860932401333182484),(1022,64079857656643871470452882),(1023,900826588974825544),(1024,1116999371088609400),(1025,8265069193209423577184),(1030,3514721),(1031,1135020367473262716),(1034,3416421),(1035,1896123752266924133),(1036,2924885),(1039,3383655),(1040,3449191),(1041,3383659),(1042,3416427),(1044,3481963),(1046,873801144262352950),(1048,113261375897702),(1052,3023201),(1053,8670969634721743126735),(1056,100065961246871),(1059,14227767351),(1063,954869784503271508),(1064,32644797613773472336879657),(1066,1711436584052023349),(1067,13134568225872583958569),(1072,96717644530287597978984473),(1073,1071985919098699949),(1074,14056711752231344865312),(1075,132507057873052),(1076,115461741363346),(1077,96717644530287048760139807),(1079,13624737991),(1082,1080992565509873716),(1084,106389051217824416216391709),(1086,12175256455500821782597),(1088,990912328840634522),(1090,102266125508775),(1092,8043739782374401204373),(1094,927841590474686518),(1096,5131989433243117727418520215707794),(1101,136901614280841),(1103,1711436585125978189),(1105,11363649248705603084329),(1107,6789217068525479542932),(1109,756666866852470824),(1111,614056042845044514807037206569),(1113,53174170745655082536453364999493484603),(1114,76171182144862937689981130),(1116,115154353575221052337217577),(1118,37783101282013821784203305),(1120,76171182144862936817508547),(1122,104465954168979),(1124,124259109609619),(1126,117112082825373),(1128,1080993118420090992),(1131,131957099831405),(1133,819747501359243321),(1135,945859288190328995),(1136,30830486434547406045691932),(1139,14698463382),(1141,74961592156864666091069525),(1142,34156213174253781890277449),(1145,67707668182696581336637542),(1146,14020507397294648033377),(1148,981897980142665818),(1150,8228175702863249784886),(1152,475423986818751692881856479285),(1154,122059885043871),(1156,131405465313438),(1158,70125113957525223174865049),(1160,8781713157805590405283),(1162,579393721486849012216569176137),(1283,129207515988143),(1284,16644964457),(1285,959382182505652377),(1286,6789217068525546659988),(1287,115462009970841),(1288,1071986469458452675),(1289,3121509),(1290,5050790465048302566615113711018138),(1291,14462598659850004201478),(1292,1582191371073917402547305542893572),(1293,8265042120479133573189),(1294,1711436585125814325),(1295,14020088508101866037301),(1297,1058466873409683663),(1298,8744675526429528965284),(1299,2271830445472209030955562512285702),(1300,112162871140533),(1301,6789226075724734283926),(1302,3449189),(1303,1062978719374139562),(1304,13355951676603929239626),(1306,1139515171880214698),(1307,3481957),(1308,999920078253678739),(1309,8154316667325106069658),(1310,15973441695),(1311,8191345281054270775475),(1312,2941225),(1313,1053965465691218016),(1314,3121515),(1315,13356005719799457685578),(1316,13355951676603929239594),(1317,1071985917487964323),(1318,2711877),(1319,819753549076562071),(1320,14899912854),(1321,623992812530671267157087068330),(1322,6863008519275973943350),(1323,2941237),(1324,990909030104211609),(1325,14295810198),(1326,23892664325),(1327,9298023808193998979221),(1328,11400551763844023001124),(1329,136904768397481),(1330,3416405),(1331,2292167331389503088785119655829574),(1332,14899912902),(1333,1535758262815981588),(1336,824258248953872534),(1337,130307363242181),(1338,1013431976647631002),(1340,15101239446),(1342,106115154485398),(1343,3416445),(1345,7121298996997744017558),(1346,732894659248600801855731433497),(1347,129207314800794),(1348,1121500773102297238),(1349,3121493),(1350,1139515171880214682),(1351,13134644792563942072356),(1352,855787295844245658),(1353,136902688022697),(1355,3449209),(1357,15101288598),(1358,2629941),(1359,8560311681679344820360),(1360,554657893206664477826278998166),(1362,14020088499305101877301),(1363,103366643867802),(1364,3121461),(1365,169882935853116),(1366,8080529691030267969683),(1367,113263121064133),(1368,136904768413877),(1369,124808261599429),(1370,2892117),(1371,71939794188723605458084010),(1372,871543943390403563851205845017),(1373,11585118262331840045082),(1374,122059683864726),(1375,123708951306390),(1376,999903583230419097),(1377,6789226075724801400982),(1378,70124486727690471777525896),(1379,136347026006057),(1380,76472749431393404698706078),(1381,131954818482281),(1382,37782916823603376439337033),(1383,990912328840544404),(1384,121510263562434),(1385,7121298996998348021926),(1386,99136086627477145067790406),(1388,999920078253891738),(1389,57491281268285738268900803298793144324),(1390,267426484283631322373177286724),(1391,32644797613788317690273865),(1392,4612194982366664163396),(1393,1711436584052072501),(1394,1711436585059000412),(1396,1715930838636208164),(1398,693275741697948407379888644118),(1399,3481969),(1401,7010591510958326538409),(1402,76170591776986187913904325),(1403,96717644530285399425548319),(1404,856739739850376759401481732117),(1405,14462751801482010001480),(1406,1711436585059000380),(1407,623994323614149800849548394705),(1409,37783101309059611555962953),(1411,111225344855152483302449200),(1412,111225344864161882050404425),(1413,1121499673590669476),(1414,579423041849166354041907200154),(1415,8080624266071344644251),(1416,12544200349672429494291),(1417,111225344864161882050142249),(1418,1008926177526521949),(1419,106389051217826615239647257),(1420,732894659248564768110910160904),(1421,1715904447135522836),(1422,15705333907),(1423,124258908332215),(1424,824251651280019592),(1425,7859249834636969795720),(1426,106389641527148872808964169),(1427,72241988714110318246510746),(1428,13134568226422339837993),(1429,7859249836836194402440),(1430,117112082432069),(1431,117111277412505),(1432,7859159751647963676819),(1433,117112081784853),(1434,1080956276592926821),(1435,37783101322573159686963280),(1436,1121496923267866760),(1437,11363757335096391540756),(1438,3121505),(1439,37782510954696409776357408),(1440,7859141737248246145160),(1441,113261375897751),(1442,1603372184301797477),(1443,881485851342687939621418737716),(1444,1715931938416320554),(1445,13134590746069744132137),(1446,37783101282031965873807433),(1447,13134590746619634556996),(1450,562164749229097569010686127702842412154884),(1451,3023169),(1452,102762421323924269040869396),(1453,837767947586076827),(1454,124258908299445),(1455,13134644789265474297892),(1456,111225344855152482161532969),(1457,842273747578962070),(1458,31435797966662797806305316),(1459,76171477301776965430919355),(1460,128656686538949),(1461,1607818056078630948),(1462,70730351792736862132076698),(1463,14228570196),(1464,14765695124),(1465,129206710722738),(1466,8080520683831013228691),(1467,12215189544),(1468,12214657124),(1469,1491044),(1470,819255),(1471,257522056942901639629588832297),(1472,12544240887017348177993),(1473,4612122914324849532953),(1474,109963377434696),(1475,100066833260584),(1476,122059885109407),(1477,1058448728716075162),(1478,124808395817159),(1479,12215287860),(1480,8633941019887496151101),(1481,64079857656643871470452887),(1482,111225787599529900138831945),(1483,616564567758158603161569534101),(1484,14295752863),(1485,131957302050973),(1486,111225344864161881848815657),(1488,3121521),(1489,37783101322573159686864956),(1490,37783101322573159686701104),(1491,14228660308),(1492,71032730776550515221758147),(1494,37783101322570960462118960),(1495,905298297328558149),(1496,15168397490),(1497,15973703870),(1498,122059885191363),(1499,8634031058344133632084),(1500,115462211395734),(1501,8670825501939333480611),(1502,14899724399),(1503,1711436585126076507),(1504,855787295844130979),(1505,8670825501939333480623),(1507,981901275388715101),(1508,1711436585461702716),(1509,11363757330148387692569),(1510,9335110951675620638893),(1511,96718234826097957221507104),(1512,7416419872882147139732),(1513,7416419872882147139734),(1514,9298082356639026282652),(1515,76170591772478738653487284),(1516,12765583799854018551837),(1518,129206912049330),(1519,129206710608035),(1520,13134644789265474297924),(1521,13355951675504417628234),(1522,8634085152667758051421),(1523,7464520996143164419003312824131608),(1524,106389051217826614904102937),(1525,911196411842599005430076940312),(1526,8670969634721743126723),(1527,1080973868778971237),(1528,71939757146614470708412578),(1529,96718677547956825762431021),(1530,1116999372430917778),(1531,2292152470062705267505270049783812),(1532,8855301938875063902272),(1533,14966874286),(1534,9150593986731625611357),(1535,8781713157803979694253),(1536,11363649248705535975465),(1537,12544240884268300673101),(1538,7010591510958058045590),(1539,123875410563966681466545386598760192196612),(1540,96718234826099056934559785),(1541,106663500832919),(1542,8855491107651666583633),(1543,96718234970215894344867865),(1544,855785096552530073),(1545,1116998264529788969),(1546,106390084249006641569701961),(1547,122059885043865),(1548,122060086370457),(1549,96718677692073663307112473),(1550,12544222869869589602329),(1551,106389641527148872808865817),(1552,29319845709401078253256729),(1553,15532613424209248034889),(1554,1116958683990401093),(1555,139102919499924),(1556,111225344864159682825822285),(1558,1711436585125814331),(1559,8707921672959430025378),(1560,1071986469458256035),(1561,29319587364915352709799961),(1562,6490846498365386159343272775655476),(1563,122060489023641),(1564,28134754036781940612997284530088870303296359809028),(1565,1445724206037213237),(1566,14056855885013754511392),(1567,9150512897751291936888),(1568,13134545706772720853028),(1569,8154289629232989634696),(1570,927840490963058740),(1571,792319407653467451461401509913),(1572,102265051635863),(1573,98966449619093),(1574,855785096552505507),(1575,999914578278924312),(1576,756671265435885608),(1577,124259512279187),(1578,129206710583459),(1579,129206710624419),(1580,8191345281055881330840),(1581,128106796474565),(1582,72544109475046431921832072),(1584,9335119976469209170122),(1585,16711614569),(1586,1008875043591921760),(1587,111225787599531549473243213),(1588,14765695172),(1589,9777116656828877504516),(1590,111225787599531549473120301),(1591,37782916742515490650759193),(1592,13624737989),(1593,96717644530288697490612249),(1594,194072191795292),(1595,8670825501388973662362),(1596,13134590746069945851972),(1597,213310087823369),(1598,139103322153108),(1599,1896074823731028004),(1600,8302030245798358851778),(1601,123709756711060),(1602,1715923141249425482),(1603,1116961435118608493),(1604,111225787599531549473415248),(1605,1342130966160039973),(1606,810733705035440277),(1607,1134975281523138629),(1608,1004418179047923862),(1609,136904768413849),(1610,8560194582591139291289),(1611,15532721495754548740121),(1612,11363464596172608577555),(1613,1080966173539803194),(1614,9298276037264613834944),(1615,1121500773102297254),(1616,9298167940976408625325),(1617,96718677547953526690521113),(1618,3023205),(1619,107900798860221651618373673),(1620,67103463608383188885553298),(1621,111225640025578958186094633),(1622,855786745484386458),(1623,12544222869319833788441),(1624,7859159753297432559769),(1625,9187437918794227794073),(1626,13134568226422339837997),(1627,1008928924963709084),(1628,8191300237911909744790),(1629,846779546229661866),(1631,16783227622449898147299546207893897220),(1632,136902688047273),(1633,67706930276891641863372936),(1634,7084410014100092207255),(1635,4612172440176251281428),(1636,111225344864159682557190192),(1637,911158025127196119508502192169),(1638,12544348970109601751060),(1639,1711436583985127484),(1640,9334894773945100435604),(1641,58492846981491014125376546817803092000),(1642,111225344855154133039898672),(1643,57430728741762265953616022),(1644,3121473),(1645,37782916652445147639250992),(1646,309519166034519324153791029289),(1647,1589839394113069109),(1648,819747495520706613),(1649,123709756465305),(1650,132506789331134),(1651,129207314800830),(1652,584378731273521082861757259978),(1653,102266796040250),(1654,12483739706),(1655,15973728319),(1657,960675626661704320010273554436),(1658,94569275646117),(1659,124259512311991),(1660,1053963822665654466),(1661,869295345343209638),(1662,16644472884),(1663,122059885240521),(1664,1711436585461653596),(1665,864779649745617045),(1666,855784546461073555),(1667,130856783405239),(1668,7637866384454172639403),(1669,119860459299015),(1670,71939794188730202729169068),(1671,999902483920076975),(1672,819742003801809045),(1673,8191174110731111170197),(1674,121508518387863),(1675,999919527357104314),(1676,8818543586760858321082),(1677,9335124487216131555484),(1678,14020088504803331416149),(1679,9298154414233064259756),(1680,9298154414233064259749),(1681,950359587537748119),(1682,136354408546424),(1683,309517352387503953385177653321),(1684,8744603467186022228116),(1685,11363487116369768685587),(1686,855784546461098137),(1688,8302016734998805569719),(1689,65798368007487139863547262943834980356),(1690,7859141737248313286809),(1691,64383085249239957565005972),(1692,14295793812),(1693,121510733455532),(1694,4612181473217049231402),(1695,1135039063399162028),(1696,145655974592827369775372087065332959723524),(1697,139101912670395),(1698,6936804533563976655011),(1699,96718234970215894479085593),(1701,6752201941399766540341),(1702,1491065),(1703,136904768413865),(1704,136902688039081),(1705,136901614297225),(1707,71032583247640519694049452),(1708,71032583247640519895376044),(1709,1067474072261599404),(1711,1878069771338784859),(1713,855784546662473897),(1714,129207516127422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e43a687770241 0x1c444d18d4b03a2 0x126c089816b0806 0x27e42ed85d9028e) (w 0x2c4428685510a9e 0x1edc07d880d0a1e 0x210c4258a650f56 0x30644e286090dce)) (q (w 0xc9c48188cf111e 0x15c4b08037128e 0x48636e80df028a 0x176c388819b1345) (w 0x212c07d880d13f2 0x48449580f91086 0x258401b8947064e 0x1b7406f814500ae))) (q (q (w 0x4862798cfe81f7 0x143c31e89c50d66 0x82c0ea82dd0d02 0x2fdc3aa82851056) (w 0xfe41fb89b5072a 0x1afc27185d309ca 0x233c44786931956 0x2bbc53282a91206)) (q (w 0x21343a188490e7e 0x1b9c42187ab03a2 0xc9c36e89f50c4e 0xf0c604898e834f) (w 0x1d0c0d387091a0e 0x27d431386e7109a 0xdc4a383270e1a 0x268c0a2805712c2)))) (q (q (q (w 0x1b7406f89f90e22 0x174c1ca83f8834f 0x1d0c0e88cab17ee 0x212442687ab15de) (w 0x189c15486e71086 0x1c3438489f50d26 0x268c0d3827b07d2 0x233c44789f90e22)) (q (w 0x258401b8947064e 0x1b7406f814500ae 0x216454b80f8834f 0xdc4a3832715c6) (w 0x7260a2805712c2 0x27d20e8c6dd01be 0x29fc5df871b093a 0x16b40d381d11346))) (q (q (w 0x3e207dc6dd01f6 0xc9c0a280fb1086 0x1b744b08037128e 0x50207cc0df00ae) (w 0x2b8c42c80fb8f5a 0x1c744d18141872e 0x1b744b08037128e 0x1b7407c89df00ae)) (q (w 0x69c38789f8834f 0x3e636e80f913be 0x268c387814113f1 0x258401b89470e3a) (w 0x277a0a0c6dd00ae 0x1b7406f81410392 0x359409a8830834f 0x27cc16583771a1e))))) (q (q (q (q (w 0x1bd439e898f06fe 0x1b9c4218a7f10aa 0xf6438d89f50c4e 0x251c19381a71346) (w 0x274c02b8961006e 0x5044ef814501f2 0x27120d3c6dd01be 0x14d42ae832f0b1a)) (q (w 0x4d441884d3099e 0x263c1658d071a1e 0xc9c1bf8d4b0702 0x15c4b08037128e) (w 0x268c07c89d309f6 0x37c0d389f90e22 0x218462741c98dba 0xaa4373884d0e86))) (q (q (w 0xdc4a383270c4e 0x274c27d805712c2 0x5044ef814501f2 0x69c4fc87111346) (w 0x1e1c0e486dd01be 0x3e636e81a713f2 0x19941fc837f0e01 0x1d0c65586bf0baa)) (q (w 0x1b9c424884d15de 0x1c244ef8693028a 0x15c4b083270e1e 0xaa431380f90ace) (w 0xdc4a3870d13ea 0x1b7406f87111346 0x271463e89de8283 0x1b9c0568507028a)))) (q (q (q (w 0x1f143d68a9705c2 0xf8c4c783811812 0x27d431381410786 0xc9c38889a30e1a) (w 0x1b744b08037128e 0x50607c80df00ae 0xf8c4c788bd13d1 0xdc07d8946834f)) (q (w 0x25840a089f9072e 0xd6a07dc0570dba 0x3bc0cf8c0501e6 0x1ac439388310b9a) (w 0x35943a787090efe 0x5b40a589f30946 0xfe45e48a1d073a 0x3ec3e2885907e2))) (q (q (w 0x1b8c1f783970552 0x3e406f8903111e 0x5044fc81a70d6a 0x258401b8947064e) (w 0x1ca07dc6dd00ae 0x195c4f9414b859a 0x1bbc4c7864302e2 0x1a4c35d837f071a)) (q (w 0x2ecc53f882508d2 0x274c42184fb0aba 0x277c0a2856d0dce 0x69c07d89a30e3a) (w 0xdc4a383270c4e 0x159c06f805712c2 0x1b740a089f901f2 0x5163be836481f7)))))) (q (q (q (q (q (w 0x277a0b6c38d00a2 0x14b20cfc56d0e32 0xfa41f588310996 0x67c4e984fb0aba) (w 0x5044fc80fb13ea 0x37c07c85670dba 0x30641ad8c04833f 0x15e441889c501de)) (q (w 0x277c35686ab0e36 0x1b8c0cf87190e12 0x3e406f803700ae 0x3ec4fa814113f2) (w 0x15cc57140378dba 0x2d2c3338ca680af 0xfac2de870881bf 0x3ee07180aa81f3))) (q (q (w 0x35320a0c3bd08c1 0x55c09e4037806e 0x69e08c8c06833f 0xf3a0e4c0d31a71) (w 0x19cc4bb41d18f7e 0x6640cd803a8413 0x88e0f282f68077 0x147c25883fd0006)) (q (w 0x158a142c1c901a6 0xa2e27a888116d2 0x3f215fc2c519a1 0x5d60c985db02ea) (w 0x274a0c9c50117d9 0xdf216ac9f90ae6 0x18a16ec1870302 0xdc502430d8762)))) (q (q (q (w 0x25e45ca8974864f 0xca64b7897d12f6 0x2772197c7431039 0x2e0c494433d8af2) (w 0xec65f5892c873b 0x27e41dec6e11301 0x11b61a58d4488d7 0x2f844b181d51291)) (q (w 0x17142b0449d8bf2 0xcf619e89c28947 0x14b226fc4530a59 0xf64393450789f6) (w 0x2584335892a8a7b 0x15264ef898f1346 0x434087815b01b5 0x17560aa813881b7))) (q (q (w 0x2a2ebc1e300c5 0x351a304c3eb07d2 0xa3c32e460f8e86 0x199c501461f852e) (w 0xf9c005462593fe 0x91c0e2462787ca 0x235c31289f08c57 0x18fe15489a08c4b)) (q (w 0x257a32bc6e911bd 0x10c2340c9a1072e 0xefa218c453080e 0x1bca351c05f00c2) (w 0x31e450146bb91ae 0x1752372c9f113fe 0x17042ae45d5813a 0x140428180768dcf))))) (q (q (q (q (w 0x1dd62e2855d0ddf 0x243bcc037187d 0x7a60f482788efb 0xbc23bfc4f50a3d) (w 0x235c0b647878692 0x265402d89668f17 0x3b421f80348f53 0x14bc5348b430f63)) (q (w 0x3400488688f7f 0x1e2c4b347e58b7e 0x259c33380508f17 0x26544fe8a051402) (w 0xb0c179481193de 0xfb603e83ec9057 0x25744b18b0312b1 0x210e4b2896112ae))) (q (q (w 0x211608482fd0221 0x2652424c38106c9 0x1e2c4ca484b86ca 0x14bc3d885068f17) (w 0x190632083628f63 0x3432426c2c91661 0x147a439c29717fe 0x220627a855f0baa)) (q (w 0x93a44bc03511cd 0x20ec00448a19566 0x13ec3f2483b8a06 0xc401a85328fcb) (w 0x20c6370883091bf 0x28a417a48e5911a 0x5640c1813891df 0x2b44280852c9207)))) (q (q (q (w 0x2b8450044318862 0x159250ec9ef140a 0x288603d818316d2 0x1da519c9030ac9) (w 0x1592536c2cd059e 0x1e5c4d04a6f9892 0xe1c4aa4a77931a 0x2f7c0394a7b871a)) (q (w 0x2a5619b882a9503 0xbd254bc3351055 0x21a254cc16302ca 0x18a551c2c70592) (w 0x122451945898b12 0xb240394a338022 0x28ca568c6db17be 0x21544b34a338a02))) (q (q (w 0x1a5466e4ad7932a 0xb144774ae78cd2 0x141e2e0850691df 0x1982510c18b1441) (w 0x30d44ae4aeb848a 0x1bd45728b9095e3 0x12c43734b0194ee 0x141a582cc71085e)) (q (w 0x2da2582cb0508a6 0x2409c4b3180f6 0x2d4e0ea896896a3 0x1572582c4fb1609) (w 0x2e46638842f0962 0x2794498853b1395 0x2eae0c285d4973f 0xc1c01881fb1685))))))) (q (q (q (q (q (q (w 0x175417a4bc58612 0x2fb6618807297b7 0x158e2ae8bab0ac5 0x1b6c07685ed0061) (w 0x2fb40314bab8a62 0x19825f6c1290266 0x1972603c5ed0486 0xbd2615c5ed0492)) (q (w 0x133c5b44c3584d2 0x16be2d78a689873 0x52a627ca1300a1 0x4cc039414b859e) (w 0x1ac411f865c98bf 0x264c42a896498f3 0x4341a781a890ab 0x30ac03a4c7d8212))) (q (q (w 0x32f63588bfe9957 0x334632d82910cc1 0x266a66ec57913bd 0x26c0184cf1878a) (w 0x25126a2c5ed1a5f 0x1acc384463f8c7e 0x33c667889709a93 0x352e4d383c512f9)) (q (w 0x353636c81fb061d 0x8e26aac3971305 0x8e61b383650506 0xd9e4d18bcf128d) (w 0x248c49f8c0f1335 0xd843a287d89abb 0x7ac6a6803286c3 0xbba3ecc6d9061e)))) (q (q (q (w 0x2a0a6a6c2c3066a 0x33a2541c0310066 0x34428f4ce9890e 0x262c2bc89869ac3) (w 0x28c0184d65932e 0x35a626884409acf 0x35ae53d8d5512a5 0x141c5d984d30881)) (q (w 0x254c57189829adb 0x27e26b7c6f514f6 0x15e44f14cdd99ba 0x33744e24d719406) (w 0x2564339885099bb 0x25e26b9c93f1336 0x229a6bac9a3078a 0xce441586db0372))) (q (q (w 0x284c2fa4d778586 0x7545308c009af3 0x268c600896094c3 0x27ca6bdc9e9128e) (w 0x17526bec97b0dc2 0x158c1458b6900f6 0x30244b6428b89ea 0x2a2b1c97d126e)) (q (w 0x284c57e462b8c56 0x15e44e34d7f97c2 0x360e126837c9b03 0x27ec4d28bcf1291) (w 0x361e1cb8bc89b0b 0x253a6b8cd711391 0x2d245e44b5396a6 0x1b844bd4b498cd2))))) (q (q (q (q (w 0x28146bf89ee9b13 0x7d414c4d8b93fa 0x360e1688d829b1b 0x2eea1b6c36d0cc1) (w 0xdcc3304bbb85a2 0xc401a853486e7 0x33a4668800c9b1f 0xa623c0c5010f02)) (q (w 0x2bb44964ce983f2 0x258c4e389a513c2 0x2f6e1a88bda9b23 0x25c26c0cd8113c1) (w 0x24ca6c9c9750af2 0x253c4f889e70042 0x864b489bd139a 0x2c1428084090dcd))) (q (q (w 0x754192807e8dcf 0x27b44c98965125e 0x1982582c94b1406 0x316c5344d9584d2) (w 0x316e2e086e70962 0xb2c16982e31059 0x365e370897485c7 0x36664e084e51359)) (q (w 0xdc4fb86e112fd 0x26a41cb89669b37 0x1b9a6cfcd8b1b3b 0x10c62e08c5b0862) (w 0x140400681350ac9 0xdec14782508dcf 0x1846504c5b9522 0x3686241800c9943)))) (q (q (q (w 0x146a6d1c48300ed 0x1a9c32d4da58b0a 0x2d0c65c46a7890e 0x161c2c44cb9801a) (w 0x1626165882c8b0f 0x169a416c009187d 0x34ec2c381650952 0x28e465683770aca)) (q (w 0x11a42ae4c3f826e 0x11f40314da78ace 0x14042af855d025e 0x36a621d841288fb) (w 0x2dd26d5cd3b0a45 0xf7c0054b7585a6 0x368c3ba4dad87c2 0xf941f387789b47))) (q (q (w 0x1de61f383e50012 0x212a6d7cd3b15b1 0x295c170484b8226 0x13d42c28a5894af) (w 0x36ce1c683629b63 0x36ae27a80d51b55 0xe8a505c4f51415 0x11a432143a3870e)) (q (w 0x278460686bc9b6b 0x3345674c0d93f6 0x36e604a83089b6f 0x3b46ddc43b0069) (w 0x2b946d38a469b7b 0x2d7a6d3c82514fe 0x54c0d24dbf83aa 0x6642f04dc182f2)))))) (q (q (q (q (q (w 0x1eee13387ba9b87 0x2fca6d2c4f51b49 0x120425b42a38546 0x37163e78d5697e7) (w 0x2f126e3c24500c5 0x10f421d8095118a 0x371a04ac3330586 0x2f161bb8375025e)) (q (w 0xc326e3c0030e01 0x12da186cbc5179a 0x1204277842d0b16 0x12246d44bc58d06) (w 0x34ec6ac4da98bd6 0x13a40ca85dc9ab3 0xb4c61f44e9942e 0x17b4168868c987f))) (q (q (w 0x13a63f784e88d1b 0x1fbe4c287971331 0x37262f5848910c5 0x1a9c00586a91855) (w 0xb1417746a78bda 0x3ea354c3a903ca 0x284c33f40fb818e 0xb3415546718ce2)) (q (w 0xaac4628a828557 0x13d428d467f8676 0x200e00688029507 0xdd26dac8231b69) (w 0x2c3c2b04dcb847a 0xa3c1bb4b0f8aba 0x3736168837a851f 0xbc26e7cbb51545)))) (q (q (q (w 0xf5a0aec15b02ba 0xb4c07d43d783ea 0x356207dc4f5026e 0x13c422f4dd190c6) (w 0x9cc137821e9ba7 0x375609b807684e7 0x157c29780a306a1 0x15044e040a389f6)) (q (w 0x312c28f43518a8e 0x17dc00d85f48a83 0x375e5328c1c8a8f 0x3766695857b0035) (w 0x1e9e43e87cd0f4d 0x285a3e6c0b50035 0x5be34d86b702de 0xc26edc0d10efd))) (q (q (w 0x1746d54ddd81c6 0x4dc32c8b749b57 0x12243c046598daa 0x29ec37947818bd6) (w 0xf94346807496eb 0x266c68e899e9bbf 0xcf46c0866d185a 0x2e2219ecb011aca)) (q (w 0x345864b018b82 0xf8c6724b8996a2 0x2c00687d09acb 0x2b641e1884a9b03) (w 0x1e5c2b385c11766 0x26a41c38a7f0f0a 0x212e3528995140a 0x2fb4567c5d5159d))))) (q (q (q (q (w 0x1e063c08bf315b2 0x34ca5f9c3e91059 0x32842ae47898f12 0x1a9c24386ef1a1a) (w 0x19ac54b89668d4f 0x1f0c32f85d504ce 0x212c2438a871a76 0x27944d489950f02)) (q (w 0x10c41e186c90da2 0xfac1f4882d0d9a 0x1b462e08c191262 0x8cc11a878903b1) (w 0xd941b1866b04b2 0x28b43a2874316be 0x107442c885310be 0x1b444fe8d8b15fa))) (q (q (w 0x18ec4dd89310406 0x22643028cff1832 0xe1c4f7890f11b2 0x27944ca8a051352) (w 0x20b425c83c309f6 0x170467283eb07d2 0x7a368c0371b36 0xd944a68097028e)) (q (w 0x1fd43a286310a1e 0x106c21089bb145a 0x19b4693885910a6 0x23ac4fe833d1b16) (w 0x1b444e586a70af2 0xf0c1f583e9105a 0x170467286cd0d92 0x226430289e51b36)))) (q (q (q (w 0x27bc4fb890f11b2 0x265450289a9070e 0x1c3438d8719006e 0x51e2438dd0803f) (w 0x170400f8d651b35 0xcf65678ad8803f 0x2d42318c4a90ac9 0x30fa353c17902a6)) (q (w 0xf9c03986c98a06 0x17c25a8b0e8d9b 0x1e0627d8cfe8da3 0x141c624843b1619) (w 0x163c27a87898a5e 0x3374680484b8b16 0x14ba567c9f513d2 0x2b6627d855f0302))) (q (q (w 0x326c3398387134d 0x29dc586c6f10dea 0x1f1c13483be961f 0x14f629e8708987f) (w 0x141a66ec48710c5 0x29406b4ce5887a 0x23345518b4301ce 0x36a4297808d0a42)) (q (w 0x134c68c40a589ea 0x161c2d9855c81af 0x15946038c5e8b67 0x1ec03c86b29547) (w 0x3466351848c980f 0x4a4240872517d9 0x157c44081930aba 0x2592440c4f50b1a)))))))) (q (q (q (q (q (q (q (w 0x3532699c9a70702 0x1f3c37f8d6583ca 0xc0c5a18a709ba3 0x1c2451183e907d6) (w 0x307448d4a719ba2 0x37864ba897112a2 0x1b5c3298a6f0429 0x378e6d48d8e94df)) (q (w 0xfcc13e816b0245 0x3ac5a1412387e2 0x9f62978de302d7 0x2a8e56886531545) (w 0x4424181390ac9 0x2c045d94de380f6 0x37961f487089603 0x1c021f6c07b07d9))) (q (q (w 0x2c0462480a31736 0x1232051c55f0a5e 0x312402f852d0876 0x2bb44974de78a5e) (w 0x278c4e489a712ca 0x37ae06b87889bd3 0x12ec11987a703b9 0x27840cd892c8f4f)) (q (w 0x37be267848c9bdb 0x24d449d8aed122d 0x322a6f8c93f1286 0x24c6d987310f3a) (w 0x17ac38488010786 0x18f446c88990bda 0x7c29e8d9a8127 0xa8434d8bac8f3b)))) (q (q (q (w 0x1b6c1808d9a9be7 0x9ec0498bb30a5e 0x106c3c08b01105a 0x73c3ce8da51396) (w 0x1d1420a863512ce 0x21645168a8f10a6 0x280433985670de2 0x28144f789f7003e)) (q (w 0x9f41ea8d9a8127 0x17b42f588010f02 0x9f620a86370c6a 0x24c13e8b5d1b35) (w 0x26543028567143a 0x1c22049c037003e 0x14f407c827d97e6 0x30b41e2814481f3))) (q (q (w 0x3e46cd4145870e 0xdc00f80931446 0x1754083409389f6 0x24c42b2834101c2) (w 0x20b40d48c33090e 0x29c412d8de512ce 0x26a438789e5132a 0x1c2440083c31b36)) (q (w 0x7c31a86370bd6 0x164c01b88811396 0x24c3e786891862 0x20b412d8d9a81c3) (w 0xdc0708cdd18f2 0x38604987cf0d12 0x288c6cd825b04f9 0x1c4427d803701c2))))) (q (q (q (q (w 0x4540b640938126 0x13c39c81d90792 0x12ec43e87eb0f1a 0x2a3c35e8be30936) (w 0x28b45778829046a 0x362c5a48df3054e 0xe1c5d6885910b6 0x236444c8a05185a)) (q (w 0x199c4fb8695121e 0x20ca070c9ef13fa 0x41e35f80f99046 0x9e4234829b17c6) (w 0x6e437d86ff0aca 0x17bc38489030386 0x4563e78695163a 0x14bc1f683011761))) (q (q (w 0x27dc6f181151766 0x164c4f789fd0cce 0x80c04989a901c2 0x7c50089950c6e) (w 0x1e2401b854b0c0a 0x38431a85910b26 0x18dc10180931352 0x181400f8a01132a)) (q (w 0x38405180370a96 0x18dc10180931352 0x26542a586051402 0x1f32051c01f006e) (w 0x5b62878115817a 0x1e9a051c4fb0145 0x2a3c5f18a4904ba 0x216442d8a2d1052)))) (q (q (q (w 0x281450e873d0936 0x27bc33386bf0d7a 0x76650089fd0d2a 0x17541ee817907fd) (w 0x71c1a3837f05ee 0x216c54788111792 0x291c4138829145a 0x159c2af855d08d2)) (q (w 0x20d435f829b03b2 0x2654101854b1b4e 0x28044fe86670d2a 0x5e650283ef13de) (w 0x28c38889f709f6 0x7c31b86050126 0x36a40a54093806e 0x16cc02e8a6f0db6))) (q (q (w 0x1abc41683eb0862 0x366c39384fb0d62 0x24c00f86350c6e 0xf1461940a3806e) (w 0x24c44f289cb12fe 0x39c387858d01de 0xdc4ca8ad90a5e 0x1abc41680a312ce)) (q (w 0xdc4d480930d62 0x64c62f855e84b7 0x2a8c2188da884f3 0x2f7c13c87cf0df6) (w 0x20b400f863504b6 0xdc04986b10d5e 0x18d2051c4fb0146 0x164c2c880931bd6)))))) (q (q (q (q (q (w 0x80c4d480a301c2 0x7c50089950c6e 0x3862a58605006e 0x157c2ae84cf1bcd) (w 0x28c049863501c2 0x366a051c4fb003e 0x1ac4416852f01de 0x13ec01b80930d5e)) (q (w 0x38638880a28127 0x280439e8ba103b1 0x27920ecca0513fa 0x272c0ec85790e3a) (w 0x384502817909ea 0x80c05183ef0126 0x7c302854b0c6e 0x24e01b899513ee))) (q (q (w 0xe1c5898ba10ded 0x157468a85648147 0x3820bcca9b01c3 0x96e29681d990de) (w 0x347213ec01101e1 0x76453443019af2 0x34ba0ecc4f514a2 0x35dc36d8a2b0bd6)) (q (w 0xf5619c8bdf0586 0x96e27d825b0a5d 0x96a019c1b50065 0x20aa1eec0930c5a) (w 0x2b3224dc1c7015a 0x246c0453d8ce6 0x24fc1d1899a8b67 0x9b413782f48e73)))) (q (q (q (w 0x9be69788a684db 0x9bc2f68d190cad 0x10ec36d87170dd2 0x14b46e780e1087a) (w 0x24c1ee86390a5e 0x18cc12d426f89f6 0x9be049826f0caf 0x1e0601a80771ba5)) (q (w 0x1cc03b80751711 0x1e36370897c8f13 0x257a3cec4b50d21 0x21bc29647a7968e) (w 0x261a3e6c4fb0aba 0x1fa413c9c91ae6 0x25944d381d5063e 0x1fe4c9894b1ae2))) (q (q (w 0x1ba4419c3e91899 0x10f421d8b4311be 0x14bc07680ef0a5a 0x220604984fb04b6) (w 0x2e1a3e8c0090fa1 0x2dd442c8a2d055a 0x2e3c676807f0ce6 0x1c5c235807f96f2)) (q (w 0x220412d86330e2a 0x240e13783dd0126 0x16c18a8ce11275 0x2946768c790cca) (w 0x34ec05685ed08d6 0x14844258d2f171e 0x33fc21d87170a36 0x220412d863309be))))) (q (q (q (q (w 0x240c27a8a5114d2 0x1ce2052c26f0126 0x1c5c6bd4315976e 0x14442c87ad0cae) (w 0x27a4339826f12c2 0x27e41ee89f5131e 0x28aa052c093014a 0x37bc2b2426f81da)) (q (w 0x25521eec0110a06 0x137e4af8935173a 0x24a053c0a707b9 0x19aa049c0a50e16) (w 0x2ec5ac40a58e86 0x2d7a1eec999123e 0xd5437545038c1a 0x2740aa80d88caf))) (q (q (w 0x1ce604986ea81b3 0x119a425c60b1afd 0x944da488195fe 0x24bc39589209207) (w 0x1fd43d383dd1706 0x1fba1eec579145a 0xf7442c88550a7a 0xe744af43dd8af2)) (q (w 0x248a1cec3dd1342 0xd5442f8cf1014a 0x27244138a1f0686 0x270c4e0899b12b2) (w 0xd544a340a5930e 0x27a44b088f3117a 0xf76188898f13ea 0xf7461b835500fd)))) (q (q (q (w 0x31ba03fc7130e72 0x14f64ae89270ce6 0x2b8420a84fb1101 0xd0c6a98b050c0e) (w 0x1b84049839d1bc2 0x15e46b788590fea 0x1c4c39c83dd014a 0x262c29e89e2873b)) (q (w 0xf740528311073a 0xe7603f87130e72 0x26844ee8b8312bd 0x29403f839d1252) (w 0x1fe389873907ba 0x2964d383871165 0x24844b78c1b1331 0x217c3a180a5004a))) (q (q (w 0x15e41a68339161a 0x261464d8acc814b 0x2bd457f8467014a 0x2dbc44d809309f6) (w 0x1c4c03f87390672 0x1fc39c83391b2e 0x217c3a18c1a814b 0x2b3c4958979073b)) (q (w 0xf764c789df1346 0xd341ee80a516f1 0x1c4c03f87390672 0x1f0c5e7894e80ff) (w 0xb844c087ab0686 0x66c61980bb078a 0x11aa052c3810622 0x265c0528933068a))))))) (q (q (q (q (q (q (w 0x29650189ab13ce 0x2944b483390779 0x1fc4fc89cd0e72 0x24fa03fc7170e26) (w 0x270c4ac89c9117a 0xf763c689f4814b 0x14f61898317123d 0x1c2203fc71500fd)) (q (w 0xc6c48c473987da 0x1b842b1453d8a7a 0x33ac5ba885f0e86 0xcc605d83308ac7) (w 0x23b203fc70b00fd 0x26944cc87a78cce 0x36f429647ef933e 0xd3437548278a5e))) (q (q (w 0x22ce624852e9103 0x27d44f987a71369 0x22f64f489c513be 0x176a476c699142d) (w 0xd3c48648f3832a 0x11e13b8046921b 0x21f2273c40909cd 0x1f4684487d892e)) (q (w 0x29be2c68a82943b 0x185229ec3ef0a79 0x9dc6ad461589f2 0x11b6163846c94e3) (w 0x36a2519ca330325 0x1ac46ef4aa38a02 0x2b662c78dda959f 0x34c2580c6d91b9d)))) (q (q (q (w 0x170468b4b0d87c6 0x2bb629d8aec968f 0x1a142c4f30509 0xb4431540078a7e) (w 0xa2e28c828a8c57 0xea47ec5c911f9 0x13cc3df403b802e 0x1ec637787b08f7f)) (q (w 0x37ca5acc2c518b5 0xb3c1374b6f8c0e 0x2246448813e84df 0x34123c0c02f0f01) (w 0x11c5384b87859e 0xa161a4828494e3 0x1f9201dc0850075 0x3c13740858b86))) (q (q (w 0x1f96007889084df 0x31f225fc0ef097d 0x19dc65a48918082 0x2ede05e850e9763) (w 0x151a5e7c3c91091 0x1a544e345479622 0xb840e780c097e7 0x246a047c313011e)) (q (w 0x2c3ff40c18642 0x1e9a3ffc009001a 0x4b40b347a78d2a 0xcb61a0832c82cf) (w 0xc3a62dc62d0dd5 0x28561658309142a 0x32843ce83710cbd 0x292c37787750aca))))) (q (q (q (q (w 0x171467384870d5e 0x31be244866298bf 0x1ac41258acf0bd6 0x1b9e24486e6959f) (w 0x1b3263cc6330cad 0x31f603c85c70dce 0x189c1f3800d0fa1 0x360c63e47d187ca)) (q (w 0x4dc5c54c7d826a 0x31f2567cacf05a6 0xa8435f4cb587ce 0x2c7658e8c528543) (w 0x1d3a653cca70559 0x2d5c1fc4ce19b86 0xee43614d058d7e 0xe5c6074d0989ca))) (q (q (w 0x345e65682509a2b 0x2d0c446858916c5 0x33220f5c1eb001a 0x156c1bc45898c22) (w 0x1b362e386cc8ab7 0x31f2446c4811451 0x2d8e567800b0c4e 0x1b5432c888d0ac9)) (q (w 0xbb41bd4659826e 0x22365d08b9c85db 0x27744f889151365 0xaaa48ac9ed13d2) (w 0x1a545d24cc987c6 0x27c44f586130552 0x34664f489a1128a 0x34c64d28ded1b09)))) (q (q (q (w 0x143a6adccd910c1 0x2c6c37a4d739032 0x156e2ad8aea9af3 0x33dc2df8b8d0a61) (w 0x33de27d8c3701d2 0x28aa6c0c3030615 0xd1460885bf1b5a 0x36161658c3701d2)) (q (w 0xf02561c0e91585 0x21042b24d8b84ee 0x14b4297840d1b53 0x1e9c4b74dbd89f6) (w 0x25dc4bc897512fa 0x37c49b4dc392f6 0x25444bd896d12fa 0xc4c18c89349b9f))) (q (q (w 0x376e3338b9c9ba7 0x2bca6efc9f5128e 0x212579c2cb07be 0x2162df85c30016) (w 0x25226f3c1bf061d 0x27cc4b189fb194e 0x37b66ef89f29bd7 0x269a6e1cdc312e1)) (q (w 0x253a3f7c99b0fde 0x25a44d58a0301be 0x33e42af40df93fe 0x37ce4208cf98aca) (w 0x26926fac25106f1 0x2a22581c9991606 0x25c26fbc79f0606 0x37e64cd89230636)))))) (q (q (q (q (q (w 0x119423184ad09e1 0x14bc4378da89bf7 0x248a6d4c4fb0a5a 0x24826fec5370a8a) (w 0x37f66fe89ad0a76 0x14bc6de843d1be5 0x2126dec4fb0a5a 0x14ba042c34315e6)) (q (w 0x3152042c08509f6 0x3c45dc4c5585a2 0x3bc5a14bb990d2 0x1eec06c82ec9be7) (w 0x361419c806d1aee 0xdea176c4fb058a 0x2ac175828f851e 0x19642e1852b0012))) (q (q (w 0x1b6c62a8035026e 0x195a2e1c4fb058a 0x360460846598c5e 0x1d6a6bbc0e9068a) (w 0x360644588cb11fe 0x224c46989070eb5 0x17c02e86908eb7 0x234e48a89c29127)) (q (w 0x2bcc07787b11685 0xf8c1a180850556 0x141a042c5c100fe 0x8ac69e47b1971a) (w 0x2f5c6f5839702e2 0x234c421855d0fde 0x1ec462f84cf0c4a 0x1a4c04282ed0042)))) (q (q (q (w 0x13ec6838b1f19ee 0x2162e0807f0e16 0x28f41f38c7d180d 0x1b8445e42ed80f6) (w 0x2b3c5d98dc30d26 0x21427d8cb907ca 0x170403f870b05da 0x27d448189f88f63)) (q (w 0x370c37089c513be 0x1ec462f88d3010a 0x1c4c2e0807f0e16 0x1ba423340858e2e) (w 0x35dc6a880810086 0x189468c89ec8f63 0x364c44686f88fdf 0x26044b6897d126e))) (q (q (w 0x369c41a488d8dc2 0x251c4fc89f3173a 0x1fbc44689a313ea 0xdfc3d880f118f2) (w 0xb446878af50c4a 0x1b2434989091b1e 0x2d0c1f28acf1766 0x1c2c3898aff05da)) (q (w 0x141c297843d0876 0x170403f8717010a 0x1ec373407f89f6 0xc4c6bc408580f2) (w 0x1b9e3398ade8d93 0x1d22c3c5871aad 0x28e4123823d08fa 0x1ec6370896c88fb))))) (q (q (q (q (w 0x8ac14c48bd9346 0xb4e1698aac91a7 0x253a481c819169d 0x280c4d58969194e) (w 0x2592483c9f913e2 0x184c58944df89be 0x2ab6265845c922b 0x30257ac34315e5)) (q (w 0x2ba43f740c18a7a 0x1fa574c6250df2 0x20c40f5407f8e2a 0x1c02418c3e707ca) (w 0x1b6c6e28a3f0d12 0x1c041b68560947f 0x1b6418686870902 0x9142ad430d947e))) (q (q (w 0x350c3e785930e4a 0x2c6c7436d8b22 0x18c42ac455b801a 0x906120837a8ab3) (w 0x2db42b0c05f17a9 0x156451c459197ae 0x11442f44559826e 0x914342865c88a3)) (q (w 0x26845fc85f48b27 0x252c00389b88c63 0x27c2003c9ed125e 0x345c1be40df81be) (w 0x27046ae89c88d0f 0x5760ae81a8947f 0x157c2c88ca11be9 0x1b343438501058a)))) (q (q (q (w 0xf9c2e3807900f6 0x5646f14501826a 0xb7a2c8c5650aba 0x35ec4c745c7872e) (w 0x1aa61a586a88d9b 0x29ce6388a730cc5 0x2bfe5ba808312a5 0x29ce6388a730cbd)) (q (w 0x1eb43a18b3b15e1 0x2bfc59dc85910be 0x260c02d895496db 0x171c5784b6d96da) (w 0x216442f87ad0e86 0x21543398afe8b8f 0x306c4bb485594ee 0x148420a8b4f1252))) (q (q (w 0x2cec5168743015a 0x29de616885910be 0xd3450584310dd5 0x36bc69d854095ff) (w 0x30e4360454189ea 0x13d460380a71952 0x25e2053c54100c2 0x2b8253bc3c514ee)) (q (w 0x2b825bacb790c0e 0x251c4f48b798c3a 0x10541ee8b7596ea 0x2f56252804308ce) (w 0x2f5e4978c1b12f9 0x6640d880970245 0xe5c1088db31576 0x29dc1e282088247))))))))) (q (q (q (q (q (q (q (q (w 0x48e5788bd70246 0x264c64d8b4f1319 0x148420a8123131e 0x28b43a28743015a) (w 0x214c42f8b3b0b8e 0x2f54549885510b2 0x48e31e86eb0622 0x48c104cd9713bd)) (q (w 0x2b444d8b6c8247 0x2b8420a852108ce 0x269c4d086730c0e 0x1bac18881231346) (w 0x159c12a846b094a 0x3846de855f1b5e 0x152c52881d91082 0x1c2c38a871709ea))) (q (q (w 0x48e2e080930e26 0xf0c2b18b7513e9 0x159c20a87090cca 0x129c24686b11856) (w 0x2d0c018877f1a72 0x414070840d19fe 0x29a40ec80e701c6 0xd545c7846b14a2)) (q (w 0x24c0918aff0dd6 0x1c2c38b84f50b82 0x1a545d141238e26 0x35fc5998cc684ab) (w 0x27b44fd831317de 0x129e1cb89f512fa 0x6a40ad815f0a3d 0x24006802e82b7)))) (q (q (q (w 0x15942f58dd48ac7 0x17143578487028e 0x17165168a8e828f 0x1fba2e3c39917ed) (w 0x13d40a3477f8d02 0x2b2c5b08946828f 0x129c4b2485593ea 0x226e2038b90894f)) (q (w 0x25ec272839704a9 0x29de4ba896f12a2 0x258c6d388351729 0x25744af887512ae) (w 0x20c1898b1a95e3 0x29de53b8af1072e 0x2584364c3970d91 0x13d42538a7712f2))) (q (q (w 0x139434a8b36894f 0x269c4cf8999134a 0x129e31284a71346 0x2b3c62a81471685) (w 0x318c2534a7789ea 0x226c69c80ad020a 0x129e5348a5109ea 0x226e4be86c912c9)) (q (w 0x1f3457f8567094d 0x29dc38a87171b52 0x2944385871305da 0x268a253c1230b82) (w 0x216c57786e11bda 0x12342ae85670df2 0x1a4c1bf85611b9e 0x91c1688bb306ea))))) (q (q (q (q (w 0x189446f877f07ca 0x2bfc63c80fb1686 0x129c6de8cff0876 0x294453482ed14ee) (w 0x1c2c38b84f50b82 0x1c2c23581230e26 0x48e18f891681f7 0x27c44cb857f12d1)) (q (w 0x35b2176c9ab129e 0x7641f18b1f081e 0x170453480fb09ea 0x34c459a8dde83b3) (w 0x2bbc3a18631093a 0x216442d885f145a 0x10541bf877f0df2 0xc440b889070ace))) (q (q (w 0x1a4c0538c590d82 0x327c62682910c4a 0x12fc5a18c571766 0x33fc4138d510c12) (w 0x294407680ef03b2 0x1c4c07d85c1186e 0x1c5c27a87150e16 0x3ee12981e8814f)) (q (w 0x23bc1d4826706f5 0x6641f941d9858a 0x33e402f8c4883d3 0x2792129c0e1091a) (w 0xdc5004267806e 0x27bc3368a048753 0x28c44f8449d93fa 0x1c9a253ca0313fe)))) (q (q (q (w 0xeec07d457f87b6 0x186c4f740fb801e 0xeee01b89bb1402 0x18c64d4814512fd) (w 0xcb237cc13319f1 0x189c1ba432d87d2 0x189e168800b048e 0x1dfe35683e50e11)) (q (w 0xfee16583fb02e1 0x7aa53bc00b17e9 0x32b435686ab026a 0x2bc617c82cb1a0e) (w 0xae615c81e50451 0x2bc258dc0a70e4d 0x16343e64af187c6 0x2bc46cd4b338b82))) (q (q (w 0x170458d87cd1a76 0x170412d80a71666 0x20d46d389ee8f9b 0x1c6c5008695172a) (w 0x27dc5998a050f9a 0xdc4dd89fd13ca 0x1f362e080a709ea 0x2c6e60381830e11)) (q (w 0x16142ae886f0b5d 0x16be2e084f50f9a 0x1b4a3e6c3370611 0x1c02599c65f04ca) (w 0x2cd62c68689075e 0x157c220818111cd 0x292c0a34b3b8326 0x15920a3c6af090e)))))) (q (q (q (q (q (w 0x170412d4b6d8266 0x1de63bc870896eb 0x1204094886717d9 0x2e460c9855d0abe) (w 0x2fc406682fb1869 0x121c2c880770cbe 0x164661884f500fa 0x2cd45eaccb51059)) (q (w 0x29c6ac8acf028e 0x2dd401b85c10b5e 0x2dd6600894c8b5f 0x11825ebc0c70a39) (w 0x34a2230c6370086 0x21f25f7cdc70006 0x2b8243ec423149a 0x2d6c5f74a4d9412))) (q (q (w 0x2e6e6e38b9b0d1e 0x2f8a0f5c6df03d5 0x1b7e334885b1052 0x1aee3218a450d75) (w 0x29161f381351959 0x15745f7ccff16d1 0x20a443e8a4697e3 0x21f639e8ae110b6)) (q (w 0x32ea5fac00d0f01 0x37bc5b3447d88fa 0x30d61f28dca97f3 0x29c27a8bf90ab9) (w 0x2fe62d7842d0852 0x21f461bc56718d1 0x369c41a86bd09ba 0x281450489f70d2a)))) (q (q (q (w 0x110c282854b14de 0x279427a85c10b5e 0x27f44f78a010cce 0x2fc2624c0a7006e) (w 0x31362d784f50b1a 0x28145fc85671499 0x27bc6248415189a 0x170405380371402)) (q (w 0x2f4e1a78bd2949b 0xe341e18bbd0d75 0x259c50289950f16 0x29bc312803713fa) (w 0x15742af84690226 0x29342e080a709ea 0x132c2068cf88d77 0x95425d887c8f17))) (q (q (w 0x28244fb869517c6 0x20441c6885b1052 0x27bc4b38a05132a 0x189401b89fd1402) (w 0x152c35d85670b1a 0x16bc22180a70a0a 0xa2c6134255949a 0x17d235dca4d04aa)) (q (w 0x204442c8a2d1412 0x28044f786670d76 0x95420a803713fa 0x2e6a12aca4d014e) (w 0x16342af855d1662 0x157235dc28b09ea 0x2f842b388131b6a 0x199c502869515c2))))) (q (q (q (q (w 0x27bc50486bb13ee 0x28046248415085a 0x293412a803713fa 0x16bc05384f50b82) (w 0x367a35dcda504ab 0x2824683846b006e 0x21f407d813890fb 0x18c6d880410582)) (q (w 0x119438e8153034a 0x1f427584cb0bd2 0x30e45b4843100f6 0x1a2c35d8415085a) (w 0x16c453a870f0aba 0x29c27a82550b0a 0xfa43b940fb8b5e 0x1a442448caa82a7))) (q (q (w 0x69602f805d116a 0x1e040688b631165 0x64c5118bd70a3a 0x29bc2ae80fb0902) (w 0x9562d784f50abe 0x157c12a8c4b0a39 0x4e212ac4f50b82 0x20b2160c079159e)) (q (w 0x7ae053813503d6 0xb040f58a810679 0x157c12a8dab1b6e 0x3ec27a8a230326) (w 0x40c29741eb8b82 0x16bc27a852108ce 0x15fc38441038126 0xcf605382558d62)))) (q (q (q (w 0x2fd2218c0fb0b1a 0x16bc0a38b63196a 0x121c654448181f6 0x13c4081448980f6) (w 0x162c27a84810912 0x7ac21880fb0b1a 0x40e27a86c10b82 0x12060a38cb50011)) (q (w 0x40c67f816b0a5d 0x7ac21885af09ea 0x2f7c46f41038b82 0x3ec2d784f51546) (w 0x34a20b5c1030b82 0x33429041eb808e 0x40e27a810302d6 0x28144fb8c4f169d))) (q (q (w 0x28044b3899513de 0x18c59a813882d7 0x17456c85408863 0x16bc21680fb0862) (w 0x17042c6855f0206 0x315c6cd443189ea 0x13d421884eb80e6 0x16bc081842901f6)) (q (w 0x9540054431814e 0x10a407d80a711be 0x10c42e085af0206 0x2814339816a8863) (w 0x10c20b5ca0113de 0x10a407d84f509d6 0x10c605385af0206 0x13ae27a81470911))))))) (q (q (q (q (q (q (w 0x10c607d85c10862 0x251431f88611341 0x15064f689dd1252 0x252a2bfc67312c9) (w 0x27461346218c42 0x10c427a858d0abe 0x2b3c24046bb8b82 0x3ac12a80088903)) (q (w 0x13d435d8cff0a5e 0x10c407d85af014e 0x59c39242558b82 0x371c00186150356) (w 0x59e066858d0e22 0x6ae13b82751099 0xbd417881e106b1 0xb9406a82c718ae))) (q (q (w 0x371c0018a590e4a 0x29c27a858d0e22 0xbd428c855e85cb 0x1a4413b827517b6) (w 0x1ac403a8c2b058e 0x13ac27a8079159e 0x16bc214842d05ca 0x2c44b42e581f6)) (q (w 0x10a427584319686 0x170417285af01f6 0x13d4540810304aa 0x40c12a842901f6) (w 0x9e40b342e58b5e 0x59e00784f50b1a 0xcf20d5c1ab0d21 0xb9407d85c102ce)))) (q (q (q (w 0x16bc081842d04aa 0x1abc2c88d3a84f3 0x2aa19ec0091076 0x9e419e813301d6) (w 0x3340b384810356 0x9542e082e50592 0x16bc27a8103085a 0x17b40d240eb81f6)) (q (w 0x1e435882c100ea 0x1df40c08a788207 0x288c0c98103014e 0x29d438784f50b0a) (w 0x3ee07d80eb0b62 0x29d407d809d1905 0x33a2075c0eb0b62 0xd5c08540fb856a))) (q (q (w 0x1041ab41039122 0xc3a099c10b0212 0x59e1f481fb059a 0x2654502849d0c61) (w 0x21444a641a5806e 0x26544f789a913ee 0x6ae01b849d12ce 0x1c241f285d50a39)) (q (w 0x1ab403c84f50abe 0x1dfa0fdc5c101d6 0x239a12ac0eb0b82 0x1c340d58c9501e2) (w 0x4e43c58de50e36 0x13d412a8ca90b1e 0x1ab40fd80790b82 0x29c2d780eb003e))))) (q (q (q (q (w 0x40e0d481028273 0x6920fdcdbd0b5d 0x4e40088cf90226 0x1ab438d82551bca) (w 0x1c342e084f500fa 0x2ab209cc0a701d6 0x13bc59541a589da 0x2c24680350ac6)) (q (w 0x28e409a8da1034a 0x95627a855d0abe 0x9e667f800d14ed 0x9e215ac3e70e11) (w 0x95469d8af109ea 0x16bc053801f0272 0x159212ac5c101d6 0x9e62ac8137034a))) (q (q (w 0x15943c586cb08b9 0x9e412a8135056a 0x16bc075801f09ea 0x5c212ac5c1014e) (w 0x1e2c2b2427984a2 0x32545d981830583 0x1c3427a85a50356 0x170405380eb003e)) (q (w 0xb962d782550272 0x6ac02086cb08cd 0x3ac00f870d05ca 0xb962d78255014e) (w 0xb9219ec0410355 0x7ea172c5c11832 0x336433543578b82 0x28144d4893115ae)))) (q (q (q (w 0x12064f28967132a 0x1c34246c3c3006e 0x159c17280a701d6 0x2e22275c2551506) (w 0x1c24277c6ab120a 0x3ac27a835709d6 0x163c12a81390b82 0x4e61728a830b16)) (q (w 0x4e212ac6f91711 0x366a09cc0eb0e36 0x170468382e5814e 0x4d45788a7689d7) (w 0x15742b285591a76 0x13ac61c86ad0d56 0x170407580a709ea 0x13ae2d781390852))) (q (q (w 0x16bc2e084f517e1 0x94c081451d8272 0x2112081c4f507da 0x28840d48103067a) (w 0x3ac38684f50e12 0x16bc21485c1014e 0x14742c784eb0516 0x123438441038272)) (q (w 0x170428e85670206 0x13ac05380eb0e1a 0xcf602081088207 0xd5c0a581f7061d) (w 0x9545108789067a 0x1a9c2c78b510356 0x1aac2ae856501c2 0xa2c0818c390d5a)))))) (q (q (q (q (q (w 0x1c3405384f509d6 0x10b421485c101d6 0x3ac38d85af0272 0x15745f78c688207) (w 0x4e627a85af0b82 0x17040758af103f5 0x40c50581391a76 0x40c50583568357)) (q (w 0x13d40d28ca884ab 0x1c241f58b89163a 0x3ac2d784f51bca 0x13ba0d2c58b0b1e) (w 0x13d412a81a50d5a 0x170405380eb003e 0x6ac09c858b0b1e 0xbc0188108834b))) (q (q (w 0x78c09b81a906b2 0x76452282f103ca 0xb145148af111de 0x1b4a018c0eb014e) (w 0x4240f582b108b2 0x163c0d48b5b1712 0x33e428c858b1a76 0x6a627a842904a6)) (q (w 0x13d40d48a210e11 0xc405380eb003e 0x16bc0d284290a32 0x4e42c78d3b0b16) (w 0xc439c85c10206 0x16bc0d284290a32 0x4e42c78d3b0b16 0x2d1a0d4c5c10206)))) (q (q (q (w 0x384353810908aa 0x30e435686ab0aca 0xc407584f50352 0x16bc0d284290a32) (w 0x4e42c78d3b0b16 0x17040fd85c10206 0x28842768b888213 0x13d46f287090da6)) (q (w 0x379a0d4c0eb0b5e 0x1aac2f780e10c12 0x7ac13681a91872 0xc408482c316ba) (w 0x162c0d284290a32 0x13d409c858f1a76 0x29c2d780eb003e 0x3ac38d81030b82))) (q (q (w 0x1a946f282e48063 0x38601885c101d6 0x2e4441d81930861 0x3842e080eb0d4a) (w 0x40e27a80311446 0x1a9405381470ef1 0x121c599410981d6 0x246c7413989da)) (q (w 0x4e46188dc909ea 0x1a9469d858f10ce 0x7c2e080e10206 0xc405385af01d6) (w 0x12040638132803f 0xf0c0be83eb198a 0x7c03980370e12 0x29c2d7870d0212))))) (q (q (q (q (w 0x37242b380e10b82 0x1a942c788671862 0x40c69d80eb0062 0x3860c38708814f) (w 0x2fb416480cd0156 0x13d4053801f00e6 0x37242e085af178a 0x1a942c788671862)) (q (w 0x40c69d80eb0062 0x3ac38c80eb0e36 0xc66cc89c8803f 0x2652053cca5160d) (w 0xc044fe40eb806e 0x26ec502849d083e 0xe1c45c410393ca 0x4ce1c1874e8213))) (q (q (w 0x4e623e8c350f9d 0x34220a0c4a50281 0xeb409c414789c2 0xf144cf4139858a) (w 0x31820c9c98b12ea 0x59c03a41a58c9e 0x17da0d4c07d04a6 0x1eac6eb85f51bb2)) (q (w 0x28243b78667102a 0x3a44988aed13de 0x5c4187837f01ba 0x24241488d9b0596) (w 0x27f438489671352 0x2b3c1f281390e22 0x243c46c807900fa 0x280400f89cb13ca)))) (q (q (q (w 0x4e601b85c10e1a 0x32a40d4840d0a59 0xfa43588909170e 0x1e403e8d9b1bca) (w 0x4e609c85c109f6 0x6a638486ad0e4d 0x17040d483e91b35 0x2e1c65441a98272)) (q (w 0x2f8c2348d9b07f6 0x1fc4334885b1052 0x1ac4484829113fa 0x1c6c3848a0113ee) (w 0x4e450281a907b6 0xdc4f289cb09f6 0x1e403e85c1003e 0x277209cc01f00fe))) (q (q (w 0x26ea0d4c9c11436 0x31444a641ab984a 0x18844f641d9958e 0x113a0ecc1d91402) (w 0xf144bd41eb8076 0x3943e641fb9322 0x94e0e3820a81cb 0x9562bb88190cdd)) (q (w 0x143a072c2c301c9 0xad4416426d8172 0x1c34359428b8d66 0x353425e82208563) (w 0x37446d181e103ee 0x91432f42e5866a 0x1bbc3ba8dc50df6 0xc3219ec4871496)))))))) (q (q (q (q (q (q (q (w 0x1954169430d86da 0x4d46c1830d00e6 0xc36357833c85a7 0x2141f382d30569) (w 0x248a042c30d105a 0x27044cd89590cd6 0xbec5ed84a2856b 0x33743318c530f9e)) (q (w 0xb4e24386af00f6 0x1bfc2ea82fb05e9 0x69451185650cbe 0x29b403d82d30daa) (w 0x121c38483ed1466 0x1c220d2c6af0e22 0x4c67c42d3993a 0x156a186c1350a02))) (q (q (w 0xb04473433d8012 0x61e27d81870306 0x14ba1abcd750a91 0x2db46c7436d81ce) (w 0x13ec5688bdf0ca6 0x248c29c892687b7 0x2c74654435186a2 0x35c1f68bb287f7)) (q (w 0x11564338a2e8863 0xa2c3d3843d1375 0x27f400f89cb13ee 0x13ec2968a01010a) (w 0x4e42e0870d13de 0x14b2042c03713ca 0x159409a882d09a6 0x2d9c3498a4708d2)))) (q (q (q (w 0x20a427d81390b82 0x28144f28d1d10b6 0x7c01b89cb010a 0x7c186882c826b) (w 0xdc27d81390b82 0x26ec30581028517 0x14b44f7843d13ee 0x27f409a871b0516)) (q (w 0x272c04284fb0b82 0x40e01b89ef003e 0x4dc1b884551001 0x339c62f8a4b025e) (w 0x2f543578487150e 0xdc09c801f0206 0xac45d94085810a 0x4e42e0882d030e))) (q (q (w 0x132c1fd4103806e 0x1c44218807b09f6 0x259c1728042825f 0x24c412d8c330282) (w 0x239c564814d01d2 0x26a42188093025e 0x35c5d983c30e22 0x1704081807b0e1a)) (q (w 0x7c4e589e50272 0x40e01b8085132a 0x2cec272856714cd 0x23ac3868a011376) (w 0x27dc4f2801f1396 0x13ec07788e7086a 0x2ec52b8602825f 0x259c0f683110702))))) (q (q (q (q (w 0x52c1ed82a50612 0x4bc1b6843b1262 0x272c27d89ef1412 0x26a43868995003e) (w 0x239c21a89f70e22 0xfac5d9869301de 0x4e42e0882d1b36 0x4be0818085006e)) (q (w 0x26ec115836115a9 0x10f432f838113de 0x1bec4b389a9086a 0xf0c3888b470226) (w 0x121c5438a23034a 0x28040978ce70d5e 0x4e42e081030e1a 0x7c4e589e509f6))) (q (q (w 0x40e01b8085132a 0x1d141b281130581 0x1e5c1c383c510a6 0x13ec359871b1352) (w 0x272c0818a050af2 0x61c5d989e5003e 0x26542e08139105a 0x1e5a097c037010a)) (q (w 0x1acc38d89a9073a 0x4bc47380e71262 0x28142bc8085132a 0x279400f89cb0206) (w 0xdc41681871766 0x289a097c5c10272 0x18c2f084930976 0x24c465081290336)))) (q (q (q (w 0x11a41b6855d0aca 0x349c69e8a470466 0x243c46c84fb0b82 0x216c414838702d2) (w 0x26543cb885d101a 0x272c5028579010a 0x7c081803713ca 0x1ad438d89a913de)) (q (w 0x25fc47589f70d66 0x61c5d98693025e 0x279409c85c1105a 0xdc4fe801f1396) (w 0x4a421e825a8253 0x1fc2097c5c1010a 0x78411041358dbe 0xfd4195829b129a))) (q (q (w 0x12043a1819b188e 0xc1442f88011262 0xe1c0a680e905fa 0x1c6c4d484310f2e) (w 0x27dc04981351402 0x239c5a384690906 0x35c5d983c3025e 0x4e42e089fd0252)) (q (w 0x28142bc8085132a 0x279400f89cb0206 0x5b45474093806e 0x243c46c89ef02d6) (w 0x1a9450088eb13ee 0x1fd451689671766 0xb4c53e8ad710b2 0x3bc2e0809307d6)))))) (q (q (q (q (q (w 0x2146cd8139105a 0x272c0818a050af2 0x35e01b89e5003e 0x32842d386d11a19) (w 0x2a1c5118489025a 0x1ec67386af090e 0x21406b84fb003e 0x2162e081030126)) (q (w 0x351a049cb9d1271 0xc544e640d796ae 0x24e049898c8207 0xe1c02c8cd90ded) (w 0x25c44e4893f0253 0x261a096c9cd130e 0x7c03f40a5814a 0x11f2042c085025f))) (q (q (w 0x1cf45e4856706fe 0x254a09ac0850b62 0xb146ce413994f6 0x14b209ac1351792) (w 0x13ec04285b10582 0x358c19889668283 0xc1c48a8311129a 0x1a4c14a8aef1262)) (q (w 0x27dc42d8ce30596 0xf9409a8d9b1766 0x1c744d4801f1396 0x1c6450089fd0cd2) (w 0x2143878037140a 0x2f8c2348ca8803f 0x379414a89f7170e 0x216c4bf882907d2)))) (q (q (q (w 0x7c4ca8c2d028a 0x26a433481410226 0xdc4fe8a051402 0x1c6438e870f09f6) (w 0x7e03c80850b62 0x4d668384d30a0d 0x4d20a2c679113d 0x96a09ac0850b62)) (q (w 0x52e04285b119ca 0x16c438c8b1b0281 0x7c01b882d010a 0x50626c8b60803f) (w 0x7c6cd81350295 0x4d654d8084803f 0xcf20a5c6b11bc9 0x52c27d813501de))) (q (q (w 0x375209ac0850b62 0x1bbc2c385651b92 0x1abc04285b11496 0x13ec0bc414d890e) (w 0x30fa042c0850b62 0x4d46cd416b82c2 0x5340424135803e 0x7e00f8135090e)) (q (w 0x7a042c1031391 0x6ac4e5401f825e 0x4be35784408207 0x4d638187050319) (w 0xe5c1548c3b07e1 0x113c01d85e0829b 0x1fdc53287df100e 0xd3469a81108077))))) (q (q (q (q (w 0xf1c639416d81aa 0x7dc1124179853e 0x88c031418783c2 0x118c0d184ad0766) (w 0xd3c0208bd108ca 0x89c18183fe831b 0x68e03e80790566 0x89c1ff83050401)) (q (w 0xecc03182b70346 0x10ca0d1cd2f084e 0x784562800b087a 0x10ec23141a58026) (w 0x4040d28d2f0346 0xd3c02080d3019e 0x14a42958d8e8203 0x24340f080e30876))) (q (q (w 0x2d0a071c18d0566 0x4040c680e3087a 0x3a46cd40e381ce 0x14c2071c0e30c66) (w 0x18cc2f2410189fa 0x43406280d30866 0x636020834f01c6 0x68e0f083d70015)) (q (w 0x6840d181010319 0x1041a780e317a6 0x43406281a31b76 0x2f4c0d08041069e) (w 0x29f46cd410181c6 0x10408084c70c66 0x38c55e410181c6 0x10ec46f418d8202)))) (q (q (q (w 0x4040c681a30a66 0x4345e980c50342 0x38e071834f0082 0x104a080cc3d177d) (w 0x14920c6c6d70db2 0x34c37f8003085a 0x115c02241a39966 0x6ae38383a0834b)) (q (w 0x37f44d8853f124d 0x279c2b489cc8403 0x2772110cb1513b6 0x8964e189d10ad2) (w 0x75430e867318fd 0x96e07480da844f 0x14c2145c67519e5 0x26c0088a511ad2))) (q (q (w 0x26e27985210d82 0x1ec0c48aaf14d1 0x13cc6488a50852b 0x9061688240853f) (w 0x3442158c44b14d1 0x297c1bb42b3852a 0x355466342b7995a 0x7e467d42c180b6)) (q (w 0x7060e080fe85a7 0x26f2172c3870ded 0x333428882fd991e 0x25b452a89808607) (w 0xc3624d80fe860b 0x4ca18acc231011 0xc542f04133870a 0xcc602e85a2862b))))))) (q (q (q (w 0x296419ec4b10b45 0x13cc0b68aff0392 0x11343008588869f 0x1e543ee8aef1632) (w 0x66c2f088091016 0xaa430884e50072 0x6640a483f886c3 0xdc600f88f68293)) (q (w 0x12c42048d9500c5 0x11e02381650bd6 0xe76239869d0c85 0x57218ac4e50629) (w 0xb0c59c8c1102fa 0x1c8415d417d869a 0x34c1a7810d0222 0x17da15dc34d02da))) (q (q (w 0xbf4286434f9ae6 0x14842588b708743 0x2c2db88de8767 0x23921ebc00d0012) (w 0x200c29d87e91aee 0x1df443486d907ae 0x213c00680090016 0xf5e005800d0012)) (w 0x241edc4f310d1 0xf5e1eb800d0016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139101912670389),(2,855785096552530079),(3,72542928631195542101860405),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(13,2048733840631423137338152290746374),(15,219),(16,623989487468050383928588173436),(17,15385039451826013151252),(18,4612194980717128228937),(19,145140366901257),(20,1252030385236402197),(23,106663500726409),(24,8855446078258770772049),(25,106663836426386),(26,109414427410578),(27,121),(29,3802418629932866004509909876814021335510777896),(30,145140367032329),(31,13423018121),(33,11275534473),(34,13423149193),(35,1058467421688979645),(39,15089778950057228369924),(40,1711436585125765173),(41,14056981969857986076708),(42,7859128224800700661913),(43,14020088496006164389941),(44,96718677764131257345040425),(45,4612172439626495467540),(49,13691617436),(53,14942214005766452543494),(54,64079857665652720261169304),(55,810737553594581141),(56,100617462005913),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,16711901396),(64,102816686727334),(65,14020088505352482988085),(66,41875550224949744935675603260174663739),(69,981900731069595851),(70,15168348338),(71,28135032820598249706795323529964865252462692450308),(72,153823748380749206129592357108796140601348),(73,911180090163266938587069292602),(74,7416487440072240963742),(76,152835740360727),(77,959376684947505304),(80,828761849184362517),(81,2535581008154782303482700324364329),(82,594275298788421643018084974648),(83,107900798851212253072007216),(89,1393950400817067627923708945881330515504578564),(95,10182836931263069331474),(96,6715425574330449731637),(107,111527576260495101869236249),(108,116558635663509),(109,64079857652126527008161928),(111,623994323982949552891488075886),(112,130856783175831),(113,905329640121639065),(114,855784546662342809),(117,16644522042),(120,819742003801809042),(124,3023211),(125,72846562137745039782396073),(128,309517654397566402960766468128),(129,1117009269243183173),(131,13392845164751415476272),(132,115154796513254352259309609),(138,250089580155203019694128889862),(144,122060086567113),(145,6198790591647723200536),(148,309519165960660268824035516457),(150,41875550170472524820356493500469641281),(151,1076489516981215426),(153,118779765975004035110010884),(154,1076448282543341718),(156,7084387492799594340404),(160,111228886652534833166164009),(162,1711436585461522509),(163,275380615581339697792283261488201052227716684684771332),(164,96717644530285398955630619),(165,129207515930799),(166,309519165370242859625922076713),(168,4612194980716792586308),(169,824256600089108630),(173,8265100727204116177054),(174,67706930276905387436548254),(179,100617059328150),(181,623993719557086362710129983637),(182,9187437914944326279304),(183,4371425195262223874927561236220382134541615110),(184,103366643867818),(186,7140101456227233525095251621126152),(187,14462675240287337824262),(188,96717644530287048156061721),(189,75262569062031781549850772),(190,75263897277147433921618056),(195,70124486763725866201800840),(198,909835989534924979),(201,8265006138417130242111),(206,193137990638882247014594314246),(207,981888635099136155),(209,76473745528551236353540249),(210,128106460676233),(211,15121510078609214046209153087049875460),(212,1008922878186094661),(213,8228126159969149329558),(214,1008911880453062808),(217,1878024136908111907),(222,869295345544609958),(224,103064173001323283021463560),(228,117111143178393),(232,14905252970223303507998),(236,136355549347945),(237,131406606360739),(238,11215908654132681343016),(243,94569275629730),(244,96717644530288698296041501),(245,3657463786142335804643263436271428078085144609),(249,10846928735012546469922),(253,8633913996089433268287),(254,95668787273890),(255,100067236446375),(256,8265096218104245723221),(260,15033876576),(264,96718677547956825762471968),(266,8597038522895112151190),(272,1135030266031145053),(273,6936804533563641110676),(274,1008926177526317149),(275,15532721522146049171497),(284,777516413555760094552778883098),(288,846779545894019226),(292,1058459173606678686),(295,71335294344902343740719266),(297,89466598545432033873960998),(298,32342603052375556594769997),(299,1342104578082299938),(301,64079857665652169498574984),(303,11806407135271382786080),(304,11806208971939237896224),(305,878300893853974677),(307,16644833376),(310,12544200349672429297689),(311,101167352053907),(313,6973698017312745242760),(316,70729097265501268822294690),(318,878301993499820183),(319,6491123774564741343056225133461536),(322,1139527815861182617),(325,117269973957727574904930308),(327,846779546229661850),(330,959376685014442135),(335,117111411744918),(336,111225344864161882050142255),(337,96718677547956825762406441),(338,100617260679327),(341,855785096552456355),(342,13134568225872584024105),(344,812155769012979470398418133060),(345,64382679479417679725650069),(346,6490925734386287186057427394478139),(347,623979815249778180857485541525),(348,72846340749793457857699976),(349,9187487472134024011912),(350,864788446912544936),(351,1139513522209980564),(352,58035302093306951146840084),(361,869295345343258793),(362,1135026959710658645),(366,842270998262964375),(369,106665178718370),(370,14020088505352482988091),(374,5111642645316998729479975353172024),(381,102266259726501),(382,1135017065582338117),(384,309517654766546325379436159044),(385,102767992727026588623478804),(386,9298023806544864845878),(390,46526712268979888977657174882410242056),(394,279804977834523941363450978336),(401,1013432526000767172),(403,16913465468),(404,911196413097301902852216561718),(406,824254950418882710),(407,2924865),(408,9298167940976811278509),(414,9298167940976811221148),(415,37782916828106973918961705),(423,267426484283608802176016875540),(424,1008922874965074009),(427,6490925728341436736077993987588155),(432,18777434768839288988990606578356133913),(435,792339659780599849739247616032),(438,122059884847257),(440,737297),(441,71335294344902343807885467),(452,11363460092572981370921),(453,11363460092572981239833),(456,34155881083317010591031369),(462,13355929156956256428111),(464,102767992727044730833797205),(465,309519166034519324153791078441),(466,112163139592379),(467,9335002860335821774996),(468,16644964464),(472,911196413097193790069055168536),(473,117112082899092),(474,6936804533563976556697),(476,18776927656597554358921924727409786884),(477,136355549610089),(478,138550679928935),(488,869297544769233046),(490,9187537010080792092840),(491,113261375897689),(493,117111008805010),(494,16107618416),(502,932350688801276086),(510,139103053717676),(514,1878041731241902147),(520,927847088032825408),(529,1459212463790161989),(530,11953940561512800755778),(535,112163609419970),(539,812120101642985617424204242952),(544,113263121064130),(552,68010268698594050414518432),(560,614090802709476361153528791192),(565,16912924796),(566,1121499673456353443),(571,309519166034514820554163707945),(590,1135043461243666541),(591,12986998773583127879712),(595,109417084915129651676692554),(607,999912379256201367),(611,1044957722989633672),(623,911196411547577224679991902260),(627,119860593516741),(628,35810715198224682062466819711858944584239661842438),(632,1080987069898670284),(641,107599010113662215692558372),(645,309514329630070912962005499929),(650,130305551278274),(670,810731500172943415),(672,792354168956826382205434232892),(673,1117015866313211993),(675,3969995447304150959290508576430745461536718854),(688,1135019818925662388),(696,12544195846072802320452),(702,13893181590),(703,8855247872040303894580),(708,111225344864159132801376304),(713,8892402629447102455981),(714,1013427028240990356),(716,14094557334),(719,1135030266232520916),(720,112161730027669),(729,113261375897700),(737,581898014753707511509264310453),(738,15532721522146183782436),(739,170159960773503991156263611414821665292292),(747,918833840860192924),(760,7859191281793493180569),(766,1603340847951945733),(775,130870389374329168664535065),(780,995399983804268701),(783,1062978719843868847),(786,138554573144173),(787,927844889882026142),(789,68311909709049317496742046),(799,864783495015989297),(800,94904772507883941151604795),(811,136904768299161),(812,136905372278937),(824,4612167960768899620909),(830,13134644787616005333065),(831,873804443334140073),(832,864790092891062333),(835,70729171052474814881349786),(837,138554573168874),(838,1071985916682657955),(849,1135019818925662394),(852,1121499123700572329),(868,4612100385330925314068),(870,11364059142800201285734),(882,107603696185707707914584132),(883,309519165776233375328939712585),(914,139104127639708),(916,14351864145614343290884),(917,107599010140683813457141833),(918,14499438098204019703812),(919,1541621601013594069809542570573828),(920,14647012050793696116740),(921,1022421581367271574),(922,14942159955973048942596),(923,14794631044877875544068),(925,4056932568687735245241479412228150),(926,1711436585461702748),(927,3481897),(928,106691873031597623897301040),(929,3547457),(930,3383611),(933,3252489),(934,14315015698961427202052),(935,14499483139698522718212),(936,14610163604140780027908),(937,14794640053176776130566),(938,14942204997467551956996),(939,126940605530679197676290068),(940,14351918195407746891782),(941,579387977797812130688010534940),(942,14610172612439680614406),(943,1860009738398629923),(944,1932084926770348099),(945,12544348973408136634373),(947,3252501),(949,3350805),(950,3252503),(952,3449113),(955,3186971),(957,3514715),(958,136353267695774),(961,3383643),(962,3416379),(963,6936791021115222990996),(966,131953610063975),(967,3252519),(970,3449129),(971,1711436584052072507),(972,3186987),(973,3219755),(974,1135039063399309484),(975,1121496924677259414),(978,14020088508102268952667),(980,614074481177551579073395228692),(981,3416373),(982,3449141),(984,105565330923584),(985,3547445),(986,1711436584387829820),(987,3416411),(988,7268580177124371767388),(989,11476992165),(991,8191313736064663044254),(992,869295345141883030),(995,8781708649255677542556),(997,1053957774546190498),(1000,113262516985956),(1002,3252549),(1004,522472963416333114554352582802),(1006,3449161),(1008,3514697),(1009,3187019),(1010,76472601789873624123146395),(1012,927837191354384408),(1015,76171182126824895787335740),(1017,1878051628054650948),(1018,3449173),(1020,27808540860932401333182484),(1022,64079857656643871470452882),(1023,927851486079336520),(1025,1008919577906888800),(1030,3514721),(1031,1135020367473262716),(1032,940910601334190783687191593080),(1034,3416421),(1035,1896123752266924133),(1039,3383655),(1040,3449191),(1041,3383659),(1042,3416427),(1043,999914579487547554),(1044,3481963),(1045,828762948898160788),(1048,13825990843),(1049,101167352111267),(1052,3023201),(1056,100065961246871),(1057,594281949282526205864425005108),(1059,14227767351),(1060,11584848046354197815322),(1061,37782879930115227409481788),(1063,954869784503271508),(1064,32644797613773472336879657),(1066,911196411842671053677930348609),(1067,13134568225872583958569),(1072,96717644530287597978984473),(1073,1071985919098699949),(1074,14056711752231344865312),(1075,132507057873052),(1076,115461741363346),(1077,96717644530287048760139807),(1079,13624737991),(1081,8707921659766834151599),(1082,1080992565509873716),(1084,106389051217824416216391709),(1088,136904768397465),(1090,102266125508775),(1092,8043739782374401204373),(1094,2810220603309786844996031346393257847032684604),(1097,138554573168797),(1101,594266231623165875646714355732),(1104,4787230559942928534560860313845922),(1105,11363649248705603084329),(1107,6789217068525479542932),(1109,756666866852470824),(1111,614056042845044514807037206569),(1114,76171182144862937689981130),(1118,12886392896),(1120,76171182144862936817508547),(1122,104465954168979),(1124,124259109609619),(1126,117112082825373),(1128,1080993118420090992),(1129,8781505959783715618859),(1131,131957099831405),(1133,819747501359243321),(1136,30830486434547406045691932),(1142,970579147049783329211019296774),(1143,918837140468826260),(1145,106389051217826615440973855),(1146,14020507397294648033377),(1148,981897980142665818),(1150,1004407182455062582),(1152,475423986818751692881856479285),(1153,12581188424408348008516),(1154,122059885043871),(1155,623994322433369000904334622828),(1156,131405465313438),(1160,8781713157805590405283),(1162,111225344864161881983033385),(1283,129207515988143),(1284,16644964457),(1286,6789217068525546659988),(1287,115462009970841),(1288,1071986469458452675),(1289,3121509),(1290,75262642876032423065501846),(1291,14462598659850004201478),(1292,1582191371073917402547305542893572),(1294,932356736383549611),(1295,14020088508101866037301),(1298,8744675526429528965284),(1300,112162871140533),(1301,6789226075724734283926),(1302,3449189),(1303,1062978719374139562),(1304,13355951676603929239626),(1306,1139515171880214698),(1307,3481957),(1309,8154316667325106069658),(1310,15973441695),(1311,6490965352095059700885056257687612),(1312,2941225),(1313,1053965465691218016),(1315,13356005719799457685578),(1316,13355951676603929239594),(1317,1071985917487964323),(1319,819753549076562071),(1320,14899912854),(1321,623992812530671267157087068330),(1324,990909030104211609),(1325,14295810198),(1326,23892664325),(1328,31133566403660103327064105),(1329,136904768397481),(1330,3416405),(1332,14899912902),(1333,1535758262815981588),(1336,15906545853),(1337,1071985917353828522),(1340,15101239446),(1342,106115154485398),(1343,3416445),(1346,732894659248600801855731433497),(1348,1121500773102297238),(1349,3121493),(1350,1139515171880214682),(1351,13134644792563942072356),(1352,855787295844245658),(1353,136902688022697),(1354,824258248618221716),(1355,824258248953856148),(1356,995395035397914781),(1358,2629941),(1359,8560311681679344820360),(1360,554657893206664477826278998166),(1362,14020088499305101877301),(1363,103366643867802),(1364,3121461),(1365,169882935853116),(1367,113263121064133),(1368,136904768413877),(1369,124808261599429),(1370,2892117),(1371,71939794188723605458084010),(1372,871543943390403563851205845017),(1373,11585118262331840045082),(1374,122059683864726),(1375,123708951306390),(1376,999903583230419097),(1377,6789226075724801400985),(1381,131954818482281),(1382,37782916823603376439337033),(1385,7121298996998348021926),(1386,99136086627477145067790406),(1389,57491281268285738268900803298793144324),(1390,267426484283631322373177286724),(1391,32644797613788317690273865),(1392,4612194982366664163396),(1393,1711436584052072501),(1394,1711436585059000412),(1395,309519165923820844763268423721),(1396,41875550224943699420940156492925337636),(1397,8707921672961711890605),(1399,3481969),(1401,842274297670394025),(1402,1121499123834806441),(1403,96717644530285399425548319),(1404,856739739850376759401481732117),(1405,14462751801482010001480),(1406,1711436585059000380),(1407,1121516718034165913),(1408,122059281047731),(1409,4746579081303256567797633476370496),(1410,623994322212008072021699067996),(1411,111225344855152483302449200),(1412,111225344864161882050404425),(1413,1121499673590669476),(1414,1013429777221509303),(1415,14020606465495427686492),(1416,12544200349672429494291),(1417,111225344864161882050142249),(1418,1008926177526521949),(1419,106389051217826615239647257),(1421,1080992568328839323),(1423,124258908332215),(1424,824251651280019592),(1425,7859249834636969795720),(1426,106389641527148872808964169),(1427,72241988714110318246510746),(1428,13134568226422339837993),(1429,7859249836836194402440),(1430,117112082432069),(1431,117111277412505),(1435,37783101322573159686963280),(1436,1121496923267866760),(1438,3121505),(1439,37782510954696409776357408),(1440,7859141737248246145160),(1441,113261375897751),(1442,1603372184301797477),(1444,4612194985665601437738),(1445,13134590746069744132137),(1446,37783101282031965873807433),(1447,13134590746619634556996),(1449,9297969753449839763493),(1450,562164749229097569010686127702842412154884),(1451,3023169),(1452,70729097265500169176367258),(1454,124258908299445),(1455,13134644789265474297892),(1456,111225344855152482161532969),(1458,31435797966662797806305316),(1461,1607818056078630948),(1463,37783101291044111387164719),(1464,14765695124),(1465,129206710722738),(1466,762646023799256852598085869621),(1467,12215189544),(1468,4612194980716792545321),(1469,1491044),(1470,819255),(1471,257522056942901639629588832297),(1472,12544240887017348177993),(1473,4612122914324849532953),(1474,109963377434696),(1477,1058448728716075162),(1478,124808395817159),(1479,12215287860),(1481,64079857656643871470452887),(1482,111225787599529900138831945),(1483,616564567758158603161569534101),(1484,14295752863),(1486,111225344864161881848815657),(1487,9150593983434902667353),(1488,3121521),(1489,37783101322573159686864956),(1490,37783101322573159686701104),(1491,14228660308),(1492,71032730776550515221758147),(1493,8670915579429908832434),(1494,37783101322570960462118960),(1495,905298297328558149),(1496,13134590744420476690477),(1498,122059885191363),(1499,12544200349672429494301),(1500,63476021940629866139549842),(1501,1058450378654703779),(1503,1711436585126076507),(1504,855787295844130979),(1505,8670825501939333480623),(1507,981901275388715101),(1509,11363757330148387692569),(1510,9335110951675620638893),(1511,11584848044704527540250),(1513,7416460405278793474198),(1516,12765583799854018551837),(1518,129206912049330),(1519,129206710608035),(1520,13134644789265474297924),(1521,13355951675504417628234),(1522,8634085152667758051421),(1523,7464520996143164419003312824131608),(1524,106389051217826614904102937),(1525,911196411842599005430076940312),(1529,8634031051746929598548),(1531,2292152470062705267505270049783812),(1533,14966874286),(1534,9150593986731625611357),(1535,8781713157803979694253),(1536,11363649248705535975465),(1537,12544240884268300673101),(1538,7010591510958058045590),(1539,131957436268703),(1540,96718234826099056934559785),(1541,106663500832919),(1542,7464521016093097188125774514569320),(1543,96718234970215894344867865),(1544,855785096552530073),(1545,1116998264529788969),(1546,106390084249006641569701961),(1547,122059885043865),(1548,122060086370457),(1549,96718677692073663307112473),(1550,12544222869869589602329),(1551,106389641527148872808865817),(1552,29319845709401078253256729),(1556,111225344864159682825822285),(1557,8781713157804248031390),(1558,1711436585125814331),(1559,8707921672959430025378),(1562,846779546229661869),(1563,14295793757),(1567,623993719557086362710129983644),(1568,13134545706772720853028),(1569,8154289629232989634696),(1570,927840490963058740),(1571,792319407653467451461401509913),(1573,98966449619093),(1578,129206710657187),(1579,129206710624419),(1581,136905372541112),(1582,72544109475046431921832072),(1586,1008875043591921760),(1587,111225787599531549473243213),(1588,14765695172),(1589,9777116656828877504516),(1590,111225787599531549473120301),(1591,8781708649257691013290),(1592,13624737989),(1593,96717644530288697490612249),(1594,194072191795292),(1595,8670825501388973662362),(1596,136902687924377),(1597,213310087823369),(1599,1896074823731028004),(1600,8302030245798358851778),(1602,1715923141249425482),(1603,1116961435118608493),(1604,111225787599531549473415248),(1605,1342130966160039973),(1606,810733705035440277),(1609,136904768413849),(1611,15532721495754548740121),(1612,11363464596172608577555),(1613,1080966173539803194),(1615,1121500773102297254),(1617,96718677547953526690521113),(1619,279807698323495990642088517673),(1622,855786745484386458),(1623,12544222869319833788441),(1624,7859159753297432559769),(1625,9187437918794227794073),(1627,1008928924963709084),(1630,1062978718233125037),(1631,16783227622449898147299546207893897220),(1632,136902688047273),(1633,67706930276891641863372936),(1634,7084410014100092207255),(1635,4612172440176251281428),(1636,842274297670344867),(1637,911158025127196119508502192169),(1638,12544348970109601751060),(1639,1711436583985127484),(1640,1062978719843958959),(1641,58492846981491014125376546817803092000),(1642,111225344855154133039898672),(1643,57430728741762265953616022),(1644,3121473),(1645,37782916652445147639250992),(1647,1589839394113069109),(1648,534982368799151339983593044369800909946884),(1653,102266796040250),(1654,12483739706),(1655,15973728319),(1656,7822284278442500808763),(1658,94569275646117),(1662,16644472884),(1664,1711436585461653596),(1665,864779649745617045),(1666,2292184664666115886695801392857120),(1667,130856783405239),(1668,275380615581335613240420343180608564062020228350001156),(1669,119860459299015),(1670,71939794188730202729169068),(1671,999902483920076975),(1672,819742003801809045),(1673,8191174110731111170197),(1674,792319408243907378657047683097),(1677,9335124487216131555484),(1679,9298154414233064259756),(1680,9298154414233064259749),(1681,950359587537748119),(1682,136354408546424),(1683,309517352387503953385177653321),(1685,11363487116369768685587),(1686,855784546461098137),(1687,106663500767381),(1689,8855301945472603103291),(1691,64383085249239957565005972),(1692,14295793812),(1694,4612181473217049231402),(1695,1135039063399162028),(1696,145655974592827369775372087065332959723524),(1697,139101912670395),(1698,1058470720022175893),(1699,96718234970215894479085593),(1700,8855491119753006137518),(1701,8855301946572114747451),(1702,846777347407683748),(1703,136904768413865),(1704,136902688039081),(1705,136901614297225),(1709,115153763279410692893253657),(1711,1878069771338784859),(1712,990909030104015001),(1713,855784546662473897),(1714,846777347407716521),(1715,106663500800151),(1716,122608969900226),(1717,864793395117137981),(1719,14020390289414376366172),(1720,9298240000219713241181),(1722,864791190858883131),(1723,9187406390847855640729),(1724,4612100382582213353492),(1726,15704965226),(1727,4612167960768899743804),(1728,30226023524740091458338844),(1729,1058450378587398298),(1731,14020088508102268690485),(1732,128655075131495),(1733,9298226471827102138524),(1734,71938096822548198619160739),(1736,46527726490980527795162845075072548886),(1739,123157516968032),(1740,8265096218101628436561),(1741,2031798),(1742,9150449850652828827709),(1750,927846539149631651),(1756,62266800982128803282567318),(1759,107599010113662765448470569),(1760,105563922063512),(1763,1139540462862434485),(1766,846779545692692634),(1769,810740296265965623),(1773,111225344864161332093001769),(1774,106663500783767),(1775,911196410661818223632375914561),(1776,841866934382196247516467134518),(1780,46527848185438149705185388758982918166),(1784,46527523637167885263735504893341138966),(1785,113261980008599),(1787,9187406390848056967318),(1788,7822284278447064383545),(1789,72544109475047531433476232),(1790,954873082366664793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37ec3ff8b4d0b65 0xbc38586e9101e 0xf6c427856907ae 0x5443484fb11f2) (w 0x14cc2db88030e26 0x3400480351686 0xbc462240158016 0x333c57180ad06fe)) (q (w 0x201c3fa8a7f199a 0xfee2b483d71012 0x63c0cd810f0fd1 0x1c2c40783fb0bb6) (w 0x16a436c83d7005e 0x23e41ed884f0ad2 0x1c5c208886909f6 0x2d0c29985b71006))) (q (q (w 0x2c0068009006a 0x2e3be8009802a 0x1c02006c5691841 0x65c13f40158e4a) (w 0xd634a8914805f 0x43e0cd85450bc1 0x37ea13fc673177d 0x12cc2d043d7898e)) (q (w 0x26d21edc51b0a3e 0x24ac4fa89df1572 0xffe19c82f087f7 0xc52208c41f1241) (w 0x12cc28d43158336 0xff428b83a68827 0x109e5f989c8874f 0x26d2218c3eb0015)))) (q (q (q (w 0x1b844d144338dc2 0x25dc30389788897 0x15b459b444d92fa 0x1724005444f89ca) (w 0x5fc55044558b96 0x10460b80e91642 0x11963c1885288b3 0x1c2223ec3371821)) (q (w 0x40450144819a1a 0x269c385819b0c4a 0x40600f89d70e2e 0x120e5718cd91a29) (w 0x1cc03b80750015 0x1d63fa83a080e7 0x222a03bc0310bb1 0x9d434844878bfa))) (q (q (w 0x9d613a81e68913 0x11721a8c351173d 0x32145df448d8852 0x9346e6449b8ada) (w 0x32e06580728947 0x24aa252c4e5021d 0x1b844b044ad8dc2 0x255425289568967)) (q (w 0x12f64b2891912ba 0x277a256c4ad1235 0x1ac422a44e18dc2 0x2054532854689d7) (w 0x26e45c089ec89db 0x26d41c889e889df 0x284667439193ea 0x201c3fa8a7f0606))))) (q (q (q (q (w 0x1dc4e040a19012 0xaa430e820a80ef 0x3440b2851e8607 0x13d61ef8c7681a3) (w 0x1b5451482eb0765 0xf4619d83d08a03 0x141e27f84fd00e5 0x13cc2df83d51a25)) (q (w 0x2740aa80d90276 0x1b5426586628a23 0x1724357852f0a66 0xdec0c188410016) (w 0x62c297451786ea 0x2741bb85990016 0x1b6c2f580731a5e 0x1eec12682f50a0e))) (q (q (w 0x62e16283390a2e 0xdec0c185110015 0xbbc17887bb06ea 0x21a20c5c2c50316) (w 0x3642798bdd18aa 0x1446162828f013a 0x170c030848b17fd 0x14c40f382750bd6)) (q (w 0x1f41628c550db6 0x198c255848a83cf 0x13f427d82758cba 0xbc40f385178daa) (w 0xa5c420851105ea 0x92c147837507be 0x62e0c582c500fa 0x1b5432e84cf0cc1)))) (q (q (q (w 0xa3e162837a83cf 0xa5e39684190e9d 0x2a011c31f0045 0x2e5c036437b8b7a) (w 0x106631983391056 0x177a1dac34d0769 0x1446252819b0a9a 0xdea28ec6291995)) (q (w 0x324039437b8b76 0x33c19b82f08193 0xb1c16480728a53 0xaf615e86d28593) (w 0x14b4299807b1a45 0x310a29cc3d71bf6 0x1a4c3e34547819e 0x15363a084a48a93))) (q (q (w 0xf1c1e483830121 0xe0e20889228123 0x1ca208c34b05e1 0x11cc6a040ab8156) (w 0x277c65789608ab3 0x12922adc92b13a6 0x156c2b4855d956a 0x27d44e289df136a)) (q (w 0x157e4d1892b13a6 0x14b429881891771 0x44660843b0686 0x37822b1c4fd0026) (w 0x3bc29945658dc2 0x15de27e84411212 0x37c217fc2ff0a65 0x1dc46c88de915ce)))))) (q (q (q (q (q (w 0x267a2c2cae310b2 0x8042c289a71606 0x27046fe85848b0f 0x157c42185871336) (w 0xc841b045859596 0x27344a789bd0a76 0x26ac499896913ce 0xc2406e85851406)) (q (w 0x15dc35784d305fe 0x1c2428386d903ee 0x1c542af870b0442 0x1c4c279871709f6) (w 0x1abc358800a85ff 0xd0c010858509a7 0xc3c18382a501ba 0x1c4c38a822105fe))) (q (q (w 0x13ec36c87090e16 0x1f62010c71709e6 0x842e585c90a4e 0x145a010c4ff09fa) (w 0x113a124c5070492 0x1b842af42ff8cd2 0x279c25289bc860f 0x145e50189ab1266)) (q (w 0x12f428b8ae31179 0x15de110880910b2 0x15dc3fa83071bc1 0x1c2c38987150442) (w 0x1c5c27984fb0042 0x279c60e89cc8043 0x8842b243079266 0x2cf466745658fea)))) (q (q (q (w 0x256425e89690272 0x24a209cc22112b6 0x143405d84bd8706 0x261a2c2c2010a1e) (w 0x217c3a18585056a 0xf8c09c83071ade 0x8841e187f50aca 0x1c54389855f0e16)) (q (w 0x35bc68385768273 0x4e440488590a2e 0x1c5438287070442 0x254209cc70b0e26) (w 0x30645e853d0182 0x13ec38b81390041 0xcac49a402189e6 0xc8449d413992aa))) (q (q (w 0x246209cc139064a 0x48e09c891f0246 0x37f460e84bd0a19 0x287c11388588273) (w 0x96a192c9dd056b 0x96e27984ff068a 0x11225ec2b512ed 0x1b641a2825b1586)) (q (w 0x7fa010c0210a0e 0x14744a441ff8526 0x29c5a5425b936e 0x29e31482a90cce) (w 0x330a27dc34b1419 0x16b45ec44ff81a6 0x1e643ac804f04ae 0xf7212bc7d30fae))))) (q (q (q (q (w 0x26e431986eb0686 0x14dc56f89f48a7b 0x1c544dc89e30ad2 0x25944e4834b1982) (w 0x188c56e455f93da 0x1ff22b2c569083e 0x17dc0e382f3172e 0x216413782c3145a)) (q (w 0x280c37086f112fa 0x1bac302870b13ea 0x15a42b289b90e2e 0x25944e4871513c6) (w 0x157e2af894b13da 0x1bc22b2c33907b9 0x1c2c38a8a031ae2 0x28022bbc0371402))) (q (q (w 0x14f622180370a7a 0x275c01b855f1401 0x28044b28565003e 0x228c4f6455f806e) (w 0x252c2af83970acb 0x269c42c87ad0a7a 0x1c2c38b85771406 0x252a29ec0371402)) (q (w 0xdc5008c790aca 0x2e0c42c892f0f5a 0x269c4f1839715c6 0x1c5c38a8a031ae2) (w 0xdc50089c90e16 0x1d0c45185408abf 0x2b8c42c885f0f5a 0x1bac4b28345072e)))) (q (q (q (w 0x25f46a8894b1562 0x1c5c4d389f50dc2 0x28043858a030ada 0x278c00f89d7006e) (w 0x2b8c55488a28acb 0xf543124577872e 0x6fc0394585977e 0x1a8c21d8081163e)) (q (w 0x168c02184af1656 0x2c2c63488cd0392 0x140c5f081c7082a 0x216451683d513f6) (w 0x27b42bb89650b0a 0x159430286e904de 0x1c5c50189a70ada 0x252c00f89d70e16))) (q (q (w 0x2804370897d1aa2 0x278c4fa84f3006e 0x15de2b685768acb 0xdc50087150ac9) (w 0x19743828c9e8acb 0x13f420c87bb0066 0x9bc31288d107aa 0x2ac419c870b0e2a)) (q (w 0x157c33289650e2e 0x25f46a885650a7a 0xdc50089f50dc2 0x14e0298ae28067) (w 0x2d0229ecaab05bd 0xd3452c82bb0bce 0xc640ea80528577 0x230428a865a80a7))))))) (q (q (q (q (q (q (w 0xc8c60b451598e2 0x3a414f432389e6 0x34c54a455f8066 0x32dc0228b388acb) (w 0x134422087170356 0x305c5078323119a 0xd1401984f301d2 0x13cc15d43238abe)) (q (w 0xc8c3c642bb808a 0xb1436d432393ea 0x9bc0be80da8abf 0x36e0748345008a) (w 0x2b8c1bf8b0b12c9 0x2d9442c81c7199e 0x27b4277841f0fea 0xcc4dc89e30a6e))) (q (q (w 0x275c4e48a030ae6 0x269c302832300fe 0x27d43c687150e2e 0x1b84649897c84df) (w 0x9be38589f504de 0x1b5c18581bf1455 0xb4616882e28617 0xb8e46282ab00e5)) (q (w 0x1ca16ac2d51389 0x2702191c8c917ba 0x261c491899b0a16 0x275a277c9cd137e) (w 0x24bc4d38d4b0a16 0x161650189e31326 0x247c49d831d12d9 0xf14285431d91b6)))) (q (q (q (w 0x4b6096899a8b0f 0x162e5848b131331 0x279c4d5819b1265 0x16465fd852c8b1f) (w 0x8066fe82011381 0x23ca2ccc26f125d 0x172412445a18ad2 0x169629985310b96)) (q (w 0x2121b0c32b06c1 0x2164e28987084e 0x26d44fa8a851345 0x3c22d3c9471256) (w 0x3c09d40f1801e 0x3e007813e8b5f 0x1ca008c0110275 0x274039413b859e))) (q (q (w 0x4fe27c8072813b 0x1ca054c0a900e5 0x4dc039409f813e 0x3160628072826f) (w 0x1ca063c0c700e5 0x3b403940c38186 0x4c6098807281db 0x1ca092c12500e5)) (q (w 0x334039412b8256 0x336166813a80e7 0x11f209dc4f7027d 0xb2c27a413f8586) (w 0x11f600f8b0c859f 0x14a227ac507104d 0xb1c27d44f98586 0x13ee3038bb0858f))))) (q (q (q (q (w 0x2ed2166c2cd1585 0x13f42c8452989fa 0x16460c28b1a89fb 0x2eaa0a6c31f0299) (w 0x2b2c2d345b1819a 0xd5e1ab898e8b4f 0x280a2d9c6ed15d1 0x143a2ddc9e709ca)) (q (w 0x4ec36d41c18382 0x271401289de8b7b 0x16fe4f489b513f2 0x17dc2fa81cf052d) (w 0x11661a08458852f 0x1b54585816b1055 0x2a3c1ea8339038e 0x216415a8a2d12a6))) (q (q (w 0x1c2c4c5899704fe 0x26241f7898d0e2a 0x26443498203003e 0x5ae4c980eb0d2a) (w 0x265c2e0c70b01d5 0x264c4c68ca71936 0x71c58589948b87 0xdfc5168a8f006e)) (q (w 0x326c0498ba5106e 0x170c4a985c1132e 0x181c10182a902d6 0x2c1a049c98d1326) (w 0x19dc15387f3106a 0x5ae29b861b083e 0x35da2e0c5b70a59 0x25ac36b85c90b96)))) (q (q (q (w 0x12a4364865b0902 0x168c0568061096a 0x13cc6348d39119a 0x1a4c4c884a5123a) (w 0x17345848b950ada 0x262a2e1c9971312 0x1cac4c385c30e2a 0x216c5778607130a)) (q (w 0x2d3c20a885d101a 0x264c50f8859145a 0x170e4c789971936 0x24e42e18d5119d5) (w 0x263c4c98997056a 0x2e040e489868b87 0x31e45a78985082a 0x263464d85c312a6))) (q (q (w 0x260c4c78a2d0fea 0x262c4cb856d1326 0x170e00f89890e2a 0x170c42c827f1319) (w 0x264c00f8989132e 0x196438587151316 0x24e40498cea8b87 0x1c4c38b8983131e)) (q (w 0x173659e84a48127 0x24742b685d584fe 0x1c2c4c185c3132e 0x262c38989930e2e) (w 0x33b46a88715130a 0x263400f89890126 0x170e076829e8127 0x2d820c7c18f1671)))))) (q (q (q (q (q (w 0x2f7c03945e58c52 0x180605d8a6a8bcf 0x5ba075c09301d5 0x5be34c86b719c2) (w 0x42304c1e305e9 0x16ba30acd670302 0x36e230ac6150302 0x219437a46218586)) (q (w 0x18c619b8cb08c53 0x2412327c4b11565 0x16d409045b98b72 0x123621d848c8b6b) (w 0x2a329c34909fd 0xdb622a812106da 0xdc24e871311ad 0x105461b46558dda))) (q (q (w 0x205453f85f50de2 0x19be05487ca8cd7 0x1bb44f982d50e79 0x1a46370897285ab) (w 0x23b234ec6731859 0x55430a46a78d36 0x1aee2b98ae08d5b 0x1b062838b730189)) (q (w 0x784031842b01d9 0x358c144821f03ca 0x10bc290428983f2 0x1d6a13ecd1104fa) (w 0x1a6434d86790cf6 0xaa44db825b160e 0x259212dc9490c26 0x1b464eb8599195e)))) (q (q (q (w 0x1cba1ffc2c307fd 0x1af4362825d0502 0x258c66f84a48dbf 0x1bbe49689e1136e) (w 0x16142b683431609 0x1bb4137831113ae 0x1be638a89e305ae 0x252a390cc4b056d)) (q (w 0x17d40ea86051a9e 0x133433145fb8bf6 0x9346d68abd03b6 0x3a46088a2b0616) (w 0x1a544ff41db8596 0x24aa185c9f91406 0x268c1548861172e 0x2c2c179837f0e2e))) (q (q (w 0x18cc4a382c30672 0x9fc42f87430e2a 0x133600f89d313d2 0x2fdc0cc839b06cd) (w 0xc641548b6115ee 0x251c467888f1346 0x74c26689790e2e 0x36fc5af8875038e)) (q (w 0x217c5168aef0e86 0x290c13f885910b6 0x251c00f871513a6 0x181434a869713d2) (w 0x74e312830b0c66 0xaa44308b971259 0xdfc3198949134a 0x1c5c19c882b1616))))) (q (q (q (q (w 0xab40e389631afa 0x217c51687430bee 0x2754521827f10b2 0x27cc4a4801f0e2a) (w 0x18cc30281d313d6 0x74e01986250616 0x341c22a8af50c71 0x1be419c8964899b)) (q (w 0x2c2c35185a28df3 0x26c63488cd038e 0x10545af872b89e6 0x21644e48d7f145a) (w 0x269c5878d27070e 0x133404989ed0e2e 0x278c2b6854507ba 0x27d400f871513ae))) (q (q (w 0x9bc2cc89fb1372 0xc2c0e986050d26 0x27542ea89a4899b 0x26da2eac9eb17ca) (w 0x290a397c9b50d2a 0x175634a87150baa 0x290c5df856d0b99 0x17544e989a30e2a)) (q (w 0x30640d580c68b9b 0xca42eac2cd01d2 0x72405688750d92 0x2b8457784151a72) (w 0x16fc5df856d10b6 0x24ac38a83551486 0x17344f489d31346 0xca6185872f0c4a)))) (q (q (q (w 0x21d436485d512f5 0x105469c81c9015a 0x2f940128ae1084e 0x24b438a83551486) (w 0xca434a89eb134a 0x1894397830b0b9a 0x181431c801f0e2e 0xd820e9c1d3099a)) (q (w 0x65412d43298a8a 0x2bbc3a183f90332 0xe5c18f885b10be 0x96e4a482a915c6) (w 0x5b61a6816d09fd 0x13364ce856d1355 0x27a44f5869513d9 0x16fe2ac854e89ff))) (q (q (w 0x27122eac72f1371 0x1a544d14427884e 0x74a39cc9a7134a 0x190437b41d38e16) (w 0x306c3e18a7f0f0a 0x25f44d38d4b070e 0x29fc57289ec8c83 0x275c2b687c30e83)) (q (w 0x278c3858a03003e 0x4023adc9fb0e2a 0x15b401989b90a8a 0x1c544f1870b1406) (w 0x4062cc801f13ae 0x1ac41786e10d41 0x235408085ab0b5a 0xa0400f89d71216)))))))) (q (q (q (q (q (q (q (w 0x25f418d875b07ee 0x166438a89e30336 0x17ba080c717134e 0x123404685010c4e) (w 0x136437589c91372 0x176c5f4853b0a8a 0x278c38b89a70336 0x1a8616285990e2a)) (q (w 0x17243508741100d 0x4041e187090b52 0x16643208993147a 0x275c38a89e30ada) (w 0x27ec3858a03003e 0x2ac40e987170d26 0x16a42df410183a6 0x1e0c3a1870904c2))) (q (q (w 0x217c1e183cb079a 0x2dc29e862910a6 0x226c1cb819b15c6 0x25f418b8717134e) (w 0x1664485889511aa 0x275c38a89e30ada 0x1c2c5018965003e 0xc5e4fd81010d26)) (q (w 0x105431285fb13d9 0x151426c89b908ce 0x341c2d485db17d2 0x203437586f91aa6) (w 0x2b8c42c885d145a 0xc5c38b89a70336 0x280c2b6810112ca 0x1c544eb89e30e16)))) (q (q (q (w 0x74c3498599003e 0x1c242d485dc8203 0x8441fc83c30d72 0x84634983970336) (w 0x217442f880d0e86 0x258c4d28ae30642 0x8461908210862f 0x217c40687431346)) (q (w 0xc5c34a873d10ba 0xf2e43a81010ada 0x290c213802509fd 0xf362ea81010e2a) (w 0x189c43a888902f5 0xdfc1cb8377186a 0x1c2c1858a3d003e 0x1c1c36b87170e72))) (q (q (w 0x16fe2e484550d26 0x18546b3840b1199 0x1b5400f83770c4e 0x361c5f245fb8dae) (w 0x1a544e9464195c6 0x1a865218be50ada 0x19a45f5865710a9 0x195c37746f98d2a)) (q (w 0x129437c89f304b6 0x216c42e8aef101a 0x17ec28088750c82 0x2e3427286eb0a62) (w 0x28f40e985d5079a 0x1a8452187170e72 0x7c38a870b0616 0x1a4c38386d50202))))) (q (q (q (q (w 0xc5c496425b8b92 0xf3638b86570696 0x21d44bd805309fd 0x25240e988811aee) (w 0x14ac6fb8d8880a7 0x10c49683d7062e 0x28f44f983cd00a6 0x1a8452187170e72)) (q (w 0x1c54349870b0616 0x172436b8101003e 0x14e0e9825b0dd6 0x1a8416a85bf0ded) (w 0x19a434a8715003e 0x328c2e3425b8202 0x1d0c5f483f915ee 0x96c42e885f101a))) (q (q (w 0x1a5c00f86a10b52 0x66c34a88cf111e 0x1ce408087151486 0x103c07885ee84b7) (w 0x25e412d852d0a5e 0xcac15486d50672 0x28f439c86951256 0x1baa078c1010d26)) (q (w 0x4a4049425b83a6 0x1a8419c80f112f2 0x19a434a8715003e 0x21d2078c7390202) (w 0x24ac12d80f10906 0x1c54521801f0d42 0x40434a89470e72 0xb5615a84fe81e3)))) (q (q (q (w 0x251c078888110ea 0x1ce4080869503a6 0x1c541e58a4281e3 0x24ac080801f13a6) (w 0x298c1e5c1d30cae 0x40434a81d301e2 0x33042e685d481e3 0xf2c080801f0696)) (q (w 0x40434a892b0cd2 0x1b6c31380a88797 0xb14548843b087a 0xdfc1e18539147a) (w 0xfe41fb872f131e 0x20343a184a500b2 0x74c349885d10be 0x21d419582a90336))) (q (q (w 0x7c350892b0906 0x25e408087151486 0xf3613f84fe8153 0x21d412d83390152) (w 0xf2c4a380430906 0x1c5452186a11256 0x40400f869513a6 0x1ce2054c0f10e72)) (q (w 0x3c64a3810105aa 0xf2e0e9888110e9 0xf2c078835504b5 0xf32054c9f30152) (w 0x1a544ea880714fe 0x40438a8a43003e 0x25246a881fa81e3 0x275419084830a16)))))) (q (q (q (q (q (w 0x290c39c84a5136e 0x7c38a86a101e2 0x1a5449687170126 0x2ac46be41fb8202) (w 0x1a540e981fb10ea 0xc6c1fb41fb8202 0x217c4bd83c30e86 0x16a447a8d070e12)) (q (w 0x17842ed86b90d6e 0x7c34984270a76 0x343c005425b8336 0x14e40298501087a) (w 0x1bac0218a3d011a 0x26dc12d8a931562 0x74c07980f1094a 0x1a5438a8a430d42))) (q (q (w 0x40438b8739003e 0x24b2029c2c50d26 0x1a540e980531102 0xb544a440538202) (w 0xc5c49686eb06aa 0x1c5c39c805310ea 0x290c00f86a103a6 0x14e08086950e2a)) (q (w 0x7ec37583451af9 0x14c080869503a6 0x14c38b80a880a7 0x14c385830a80a7) (w 0x2dc4327852080a7 0x16404940a989e6 0xf841ef800a80b3 0x133c24540f186ea)))) (q (q (q (w 0x128a080c65d0cc2 0xb14191824d0f8e 0x140403982f483a7 0x16ba0fdc2c50bda) (w 0x18e4558425b8306 0xc2e063851e85ab 0x29a4298818904f9 0xcac07e427d89e6)) (q (w 0x171442c40fd8336 0xc8e257845e862f 0x9fa1e5c2d10db5 0x17b40804317862e) (w 0x31c29041018026 0x191c34b8236879b 0x1e8439884031462 0x10ba11bc7550ea2))) (q (q (w 0x11e28f8521008e 0x10921f0c5ad0b41 0x10ec19144278806 0x2334021807300c6) (w 0x4ec0e48c690a42 0x13742d585d88647 0x120e5ee807288bf 0x128e21482630a41)) (q (w 0x12642508af90a25 0x1d1c3a487770e9e 0x128633988fe8933 0x12be4f18aa513ad) (w 0x19cc4ee8aa513a1 0x7c38a8713095e 0x2ff2257ca7f00a2 0x29fc1c686f5006e))))) (q (q (q (q (w 0x2762267c01f095e 0x226450c44ff806e 0x1c64267450191b2 0x1446438a00899f) (w 0xdc53f84cf095e 0x1484068833c80a3 0x34c6588a5915fe 0x16b42a9433d86aa)) (q (w 0x1f8c3ac8479022e 0x97436f81dd0f46 0x133e36c852083bb 0x148229cccd30bb5) (w 0x10a428d45a18852 0x171637088e88b7f 0x20d453f827f11fd 0x21c04484a10d8a))) (q (q (w 0x238430988fb06e2 0x12c0348049009a 0x1c4c485806500ce 0x1c2c48940898e2a) (w 0x5fc0ad40898112 0x56e2798c191672 0x12402686dd11c1 0x194033804b00d2)) (q (w 0x6f2044c089121e 0x7942ca417f8586 0x4ea0dec0d300aa 0x6f60de805503c2) (w 0x2e4c29681e10a0d 0x165646684a28943 0x243a2e3c12b00c5 0x2efa2e6c0370e2a)))) (q (q (q (w 0x19cc1b88b071742 0x244c4788d811216 0x1c2c66086050c5e 0x12c2e688fb0dd6) (w 0x19c032804d0092 0x224471808700d2 0x1712043c037121e 0x22447180870686)) (q (w 0x1344708037121e 0x19c02580690092 0x31ac01e404980ca 0x300a00bc049002e) (w 0x1cec4bb403d8b02 0x342c45a404b9302 0x275c38989d8809b 0x49c23f806280cb))) (q (q (w 0x19e12682450262 0x4c42f585070db5 0x1a61f383771776 0x21e26881ab0881) (w 0x3a401085310a5e 0x22a4452834318f2 0x22dc16b82ad0422 0x28b4339856d0e2e)) (q (w 0x217c3a1885d101a 0x208430186e11162 0x7c461827f10b2 0x1c54463870b11ba) (w 0x232c46a8607005a 0xcf2044c7130056 0x22fc452812789e6 0x330445d8ad5094a))))))) (q (q (q (q (q (q (w 0x30fa108c8c7005a 0x141c1b8c7c7049a 0x58410883d50daa 0x2c2c19c82c31056) (w 0x14c4588089115a 0x203430186e10d26 0x21740e387dd1042 0x181c13f831710b2)) (q (w 0x231c46a88b70ada 0x1c4c38b88c311ba 0xb400f870b0e2a 0x2362015c8cb0056) (w 0xb32015c02b0dba 0xac467402d8682 0x1b6406985a08057 0x377408540898592))) (q (q (w 0x185429840c5818a 0x27cc30889b68217 0x12456d4211981a 0x1243a642cd8056) (w 0x1346024874e8883 0x13a298c0490ea1 0x12439b404f8092 0xac024806a8b03)) (q (w 0xac024875280d7 0x12401587588b43 0xac024875c8b8b 0xac0248a168b9b) (w 0x17ee01587288bab 0x1cb2320c02b0e61 0xac00046478056 0x193e01587348003)))) (q (q (q (w 0x672350c02b17ed 0xac0bb419d8056 0xac024801a82ef 0xac0248b548037) (w 0x12401580b28d6f 0xac02481a68167 0xac02484e8834f 0x124015811489d3)) (q (w 0xac02483b8822b 0x23e015808e8773 0x1b7601580491a11 0x51e0158049028d) (w 0x1b7e0158049197d 0x13b6015804909d9 0x242145c0490515 0x12409940918056))) (q (q (w 0x12401582968267 0x1240158558852f 0xac02482568ab3 0xac02486a684af) (w 0x124015816e8d4f 0x124015823682df 0x12660248498846f 0x772280c0490a01)) (q (w 0x1102015c02b0092 0xe540f440498bf6 0x7a66ee852e83bb 0x3492150c69b0541) (w 0x27ba196c0e9065a 0x1bc2377ca0515fa 0xcd40fe46f98caa 0x1ca65ae8733061e))))) (q (q (q (q (w 0xee2396c42d18d1 0x624527472f832a 0x10c61f484308313 0x12ec2a284d109d1) (w 0x66c5f485db092a 0x252c30689f4892b 0x13a430e88aa89d3 0x296469b810c89d3)) (q (w 0x187606983490082 0x1cc637d8d610e49 0x147a39ac1b505e5 0xd24111473780e6) (w 0x18c616186308447 0xcc239cc1e1152d 0x1aac15e433180c2 0x172409042bd80fa))) (q (q (w 0xe9e1d3813a8243 0x88a288c4e50a21 0x88e06983fd0dfe 0x103c246821d1645) (w 0x1236066830e843b 0x1cee0cc81950ab1 0x2c220d1c0890345 0x1c1c26b473d9072)) (q (w 0xa7a26bc4310e0a 0x3b45154295852a 0x13c3eb4741819a 0xace159829e8e8f) (w 0x156225fc4bf193d 0x3fa2acc2330462 0x66c19580fd0052 0x17343c781f28053)))) (q (q (q (w 0x6360c682d081ff 0x7ce4e88d0113ad 0x7cc3918ae31339 0x2ec28787f510b2) (w 0x1c8e38589da83e7 0x1c7c4e741f383e6 0x1d2638a89ce8e3f 0x26ba0f9c1f30a76)) (q (w 0x14fe29f874d9526 0x1c4c4eb86e713a5 0x7cc4ad853f13a2 0x1b9e0f9895b0e9a) (w 0x1c5c4e883151339 0x26bc37180650a7e 0x7cc4ad834b1982 0x19637389db0e3e))) (q (q (w 0x274c5668c79135d 0x19449289d10ce6 0x1c2c4ed8715139e 0x7ce38989d680cb) (w 0x19cc63a406580ca 0x168c0b282f6862b 0x34c52c82190962 0x1294492816d0392)) (q (w 0x273c38b899d062a 0x1c5437589db13ae 0x26bc385871309e6 0x26fc4e8834b1526) (w 0x23342d1431580ca 0x26ba29fc4f318d2 0x17ac1e646e39982 0x1e74254865b0bda)))))) (q (q (q (q (q (w 0x13cc634853f0662 0x12944ea8693124a 0x19cc3768b951612 0x274438a89cf0c0e) (w 0x354434846e793ae 0x2d3c20a86e7135e 0x21745168aef101a 0x2674041885910b6)) (q (w 0x256c03289bf0e2e 0x275c4e88673062a 0x196389872313a6 0x1c5c42d8a1f1339) (w 0x27443398b4f146e 0x276c20a89d303e6 0x1942b3870b18d2 0x31a41598b708107))) (q (q (w 0x3cc032856703e7 0xace041895b1526 0x206c22a87e10561 0x13943398b4f0512) (w 0x276c4eb841501aa 0x1c4c6348b71053e 0x2a4c03285670e16 0xd2c37189d30c16)) (q (w 0x3cc549803f13a2 0x256c1a586e30a8a 0x20e15987490106 0xa7c28a88c11a89) (w 0x14c144cc6916e2 0x19463c85670d26 0x249432b862f0e16 0x205c63442b18106)))) (q (q (q (w 0x19cc1588b09106e 0x1942b3870b13b6 0x274430283550dc6 0x249432b862f13ae) (w 0x882041c7490106 0x1c2c04180650e2a 0x274430689d280cb 0x2e92041c0651282)) (q (w 0xac61bf83ab0a92 0xace33982a919b5 0x23d2167c157059d 0x2c4c41a8a7f0cd6) (w 0x25040298717133a 0x1c5404189cf00ca 0x1c4c4eb89d10ce6 0x74c12d8bba862b))) (q (q (w 0xbd40fd80d500e6 0xdfc2fb81c705de 0x1bca0e9c2c517ba 0x62c04941fb9ab6) (w 0x24940fd837f070e 0xc543398715139e 0x275c15a895b0552 0x1944a089d10e26)) (q (w 0x1eec0dc8a528317 0x32cc17988a70a4a 0x114375808908b6 0x62c0b680d3069a) (w 0x256c18a86ed0e2a 0x267438989d7056a 0x62e032894113a2 0x1b040dcc5ed06e1))))) (q (q (q (q (w 0x1a4c18a82f3019e 0x20c42d8aef1626 0x1bb44e98a8f038e 0x267415a895b069a) (w 0x216451680651282 0x2744339818b11ea 0x1c544e7871313ae 0x96c161869084b7)) (q (w 0x275c15a895b13a6 0x25044e8899d0e26 0xb1402c425b80ca 0x96c58582ef12e6) (w 0xd344e98a8f038e 0x25044ce82b512b6 0x1d0c42c8a2d00ca 0x19cc0c588f510be))) (q (q (w 0x273c38989d713a2 0xa1c0bb40598e2a 0x328c639839909a2 0x5de1958b1703f6) (w 0x138c0bb80591249 0x20343a18b1316c2 0x216c42e885f15de 0x62c4df822111ea)) (q (w 0x1bb404189cf1106 0xaa44e886730e2a 0x275c0328941133a 0x16639187170e26) (w 0x95c211406589fe 0x2f8c3228c290d7e 0x1db42e640838d2a 0xd242a386528317)))) (q (q (q (w 0x1b5428f41fb8082 0x350c3f2824084af 0x9062cd83fd0b1a 0x24f212dc43f1751) (w 0xa218ac58b1612 0x62e01c81790316 0x55404e83e70021 0xb145ac82f106ea)) (q (w 0x2a9c3568a888693 0xe1c1ff809307c6 0x55c30a437186fe 0x151e22d852489ff) (w 0x28044fb86951691 0x20222a4ca0513fa 0x39c528407580ea 0x334435784550016))) (q (q (w 0x184254879d0cb6 0x1c5400f853f18d2 0x145414a84d28b17 0x17b4063458b8b16) (w 0x31e2c580a90bd6 0x162e2798c170779 0x11542ee827b0e75 0x31a42b3858b0b52)) (q (w 0x1b942fb841504b2 0x209440684a71492 0x20dc41a883d145a 0x22744f886250d7a) (w 0x279c501801f00b2 0x16ec4ff80530e2a 0x26f450186110e2a 0xea12cc9f9018e))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc33a8aef0a3a 0xe8417e8adf02d6 0x26f429b861113e2 0x9644e682210b76) (w 0x1c544f38a03003e 0x5ba01dc9f9137a 0x5ac5328675100e 0xec4f883a115be)) (q (w 0x96411089cd0a6e 0x279c00f889d13f2 0xee50189bd0e2a 0xee01d87171355) (w 0x5be29f8ab30a29 0x1c540298693003e 0x2f7c2f5807284b3 0x12a404d85210cb6))) (q (q (w 0x1e7412c82fd8962 0x7c27982890662 0x96638a80530d26 0x8844e680750a2d) (w 0x279c4de89330a8a 0x5bc27982fc80eb 0x199438a801f0512 0x157c127416f8c4a)) (q (w 0x21bc5c6833117be 0xa545348c690136 0x1abc358800b08aa 0x7c332862502de) (w 0x170a0b7c4f30e2a 0x31a45348c57080e 0x159c2d484a703e6 0x203425285df0a22)))) (q (q (q (w 0x1af441a883d104a 0x164279825902de 0x279c49985450b76 0x280c4de89f10c36) (w 0xec03a858f1356 0x1c4c38b801f0e2a 0x1d601c80fc8077 0x1b0a07ec05301bd)) (q (w 0x20dc2fc8603175e 0x1e443ca8815103e 0x10c0f683030f26 0x76e15481db0102) (w 0x1b0c1fc81990d41 0x1ebc3d58aef0f86 0xe0460083c9078e 0x19dc0ed809305da))) (q (q (w 0x1c544f3889d120e 0x280c15489f90c0a 0x27c45a986e90c5a 0x18cc4a78969063e) (w 0x31ea0edc9ab0076 0x1f0c2e2820f181e 0x1ebc3d583c90e7e 0xd741c08c0105da)) (q (w 0xc7c4f88b530552 0xa264d5894f12d2 0x1a342838b730e81 0xa244cb83e30596) (w 0x76c34986990d36 0x1814221871513ce 0x18b450189f90c66 0x1a320edc6e90076))))) (q (q (q (q (w 0x34fc32e429587c6 0x10643dd81e30cc6 0xf5436a862d0e2a 0x12fc60241e38c66) (w 0x1ac438187050d5e 0xf5428384f303c6 0x1ba401d863303b6 0x303c5cb893283b7)) (q (w 0x71c58582f306fe 0x20fc51687430bee 0x3f401a82c3106e 0x1c544f389ff0c4a) (w 0x280c319894f0c0a 0x18b44d589f913e2 0xd60ed86e90076 0x1abc134808b0cc1))) (q (q (w 0x1a8c61f83bf144a 0x7c58582f302c2 0x7f2045c6d50586 0x12ac24440fd836a) (w 0x327c38286630cba 0xf5436a87bb01fa 0x7f430a8d82836b 0x5841f180811512)) (q (w 0x6d458582f30116 0x6d600f82c307aa 0x157a01ac7170069 0x31628380c50bd6) (w 0x11ec44985d70389 0x292c13a865d03fe 0x4c2f6824d0d1a 0x28f4162815d018a)))) (q (q (q (w 0xd41de40c5803e 0x2ac41de403593f2 0x1c4c02989f901be 0xef206fc0350e2e) (w 0xd437580df0686 0x290430140df93f2 0x33418781ed0416 0x13d421a843b0a56)) (q (w 0x48462b84311bf6 0x354c188871509e6 0x1804183415d8dd6 0xaa40ae8221139a) (w 0x24cc4a7896916a6 0xc441a283430672 0xec38a801f0dd6 0x27e4501860701be))) (q (q (w 0xd438b89ab13e2 0x168c5b8415d88d6 0xdd404e812b0ac2 0x2c1f2824b1716) (w 0x48451e82d118aa 0x1c5400f856309e6 0x362c245865e838b 0x10ec0b8812b0ac2)) (q (w 0x131c1eb824b1716 0xb2c14a8d0711fa 0xce4144899707c6 0x1c5c37583431aa6) (w 0x1a6434d846b05f2 0x280c303815d0d26 0x110c38a89e7003e 0x27c44fc80350076)))))) (q (q (q (q (q (w 0x8a01ac71301be 0x122011cc410a12 0xee23a846f0462 0x37e2b4855d1701) (w 0x24644ab895912be 0x169a0aec95d12ca 0x104417a81c70dc2 0x333c049837f058a)) (q (w 0x76e05685690f2e 0x14144ee81a902a1 0x278a0a8c5731362 0x1fc02c81510e26) (w 0x35444a141518a0a 0x6a64ae8a2d055a 0x216450f8717133d 0x19cc0a8895d0352))) (q (q (w 0x2ac40d4c71313c6 0x78e4ee89df1b2e 0x27744ef81a91b2d 0x7fe14681fc8353) (w 0xeac15881b90102 0x1b540e38b0b0116 0x290c51683d5151e 0x1bc45d688590d26)) (q (w 0x1c5c4cf83710552 0x6a427089750672 0x250c03f89df162a 0x19cc0f186050c66) (w 0x54428286ed13ba 0x2fa0a8c71313c6 0x154458b8879012e 0x1fd43c1880d0a1e)))) (q (q (q (w 0x25e42c885310ba 0x11a4544843509ad 0x81452389550c06 0x268c49d89a5055a) (w 0x8da0d4c71300a6 0x1544166811b022e 0x191405981b10b5a 0x9740d48b131292)) (q (w 0x1afc31f85f715c2 0x1e0c26c84e314ba 0x28b44108aef1052 0x216442d8853166e) (w 0x15e402986f90caa 0x181400f805902a2 0x1c0c29941178e26 0x4340d2811b8b4a))) (q (q (w 0x3a463c8117172e 0x9bc1a286eb0e2e 0x21c60b410d8e26 0xb42838087941e) (w 0xd14282810d01b6 0x23d2086c71701d2 0x141409c87f510b2 0x45e00f81510af2)) (q (w 0x19cc3a186810a81 0x4e408b80070ff6 0x1e0a885790a0a 0x1414003815d12a9) (w 0x2662003c01f00b2 0x45e4d389a1004a 0x43431c8ab1000d 0x10fc27e40078e2e))))) (q (q (q (q (w 0x327c076843107d2 0x2a5c39c82130f3e 0x21643fa850f015a 0x5442bc8371199e) (w 0xd0c375801f00b2 0x4e45458056834b 0x45c00381a502ba 0x5442bc85051bfa)) (q (w 0x1c5c086801f00b2 0x2b8c2bf8680800f 0x1afa02bcbbf0dea 0x19cc01e85e102ee) (w 0x14ec0cd86130552 0x246449a886d12be 0x89c48b41398af2 0x4e41cb8b830a82))) (q (q (w 0x20343a186d10ab6 0x217442f87f515de 0x15e402b885910b6 0x15e00f805902a2) (w 0x255449d81d5062d 0x15c4d389a11346 0x15e00f805902a2 0x269c4d083171345)) (q (w 0x6d441985068273 0x4e41b885b307aa 0x2ac40368605038e 0x1c6a880570672) (w 0x5442bc85050dda 0x1c5c086801f00b2 0x71c09c40078e26 0x7c02c83711616)))) (q (q (q (w 0x14744a2405786fe 0x1b618a86731366 0x153c20187470849 0x1c5c7410d828a) (w 0x251c63c892a828b 0x9415a8b83136a 0x5760a889f51346 0xad44b78c79126d)) (q (w 0x25f4480896d004a 0x1c5c5bd815d0dc2 0x1c0a881450e26 0x245c2c3893a828b) (w 0x201c53f8b0e82bb 0x1c4c2bc8b0e82ef 0x19ec32241a582a2 0x13c23c8697045e))) (q (q (w 0x1f4c3eb87e30b8a 0x4e20d4c403084a 0x1dac0008097039a 0x1fd428684030ec6) (w 0x214c3c1854f10b2 0xb3469e40018af2 0xe3c00087eb08f2 0x1fd428684030ec6)) (q (w 0x154408f854f10b2 0x25e2bc88530f06 0x11043f186b708f1 0x100c5ec8763012e) (w 0x153c42c87f50a1a 0x25e2bc88530f06 0x11e43f58001009d 0x19cc04b80530c7a))))))) (q (q (q (q (q (q (w 0x100c08f811d0352 0x14342a7855117b2 0x1fd441487830ec6 0x69442c885b10a6) (w 0x2c942ec845f09c6 0x7c02c857902ee 0x544389814505ae 0x17ea000c7170126)) (q (w 0x2b842fb8403039a 0x18f423c404f8bfa 0x2e9432080530fce 0x100c2fb825d039a) (w 0x13c3b280bf0a26 0x51416b8579071e 0x28b42fe87f50e26 0x54428288f510b2))) (q (q (w 0x1a5c35b404f803e 0x1f8c570840308f2 0x17f402784410d42 0x2f6442c8a2d0a76) (w 0x1e0c2a8811d023e 0x15e428288f510a6 0x126c25d84e30126 0x40a8801f00b2)) (q (w 0x25e0038b7a809f 0x5de25d84c1166d 0x2fc14087670b99 0x138c2898b370d8a) (w 0x6962bc8177092e 0x1b141dc82810339 0x25c0278c890bba 0x181452e8177034a)))) (q (q (q (w 0x14ec0a282d71102 0x1fd4516849b0002 0x203442d8aef10b2 0x47408f8bd910ba) (w 0x23d442987830aa2 0x24c0a885790a0a 0x245a027c01f00b2 0x246c48f8a930252)) (q (w 0x15e4282804f1bfa 0x54429d8093000e 0x13e0a280010e2e 0x1f5405f84270a25) (w 0x47c2c085310ed2 0x29742a7855117b2 0x214c51687f50f06 0x12b44408b0f10b2))) (q (q (w 0x13c339867b0cf2 0x429b853b0e2e 0x7c02c85790126 0x1c4c0a282d7000e) (w 0x1c45e400182a2 0x52424c404f8e2e 0x154435f8c6d004e 0x1e0c3a18693041a)) (q (w 0x3143fa879515de 0x216442d885310be 0x15e437686f50fde 0xc6431f888b06ba) (w 0x25dc4f4894503de 0x1f4430a8abc817f 0x1eec1ba828f0e0e 0x2fc1bf83b505de))))) (q (q (q (q (w 0x1640a889b318f2 0x1c5c3898007003e 0x18141a68001058a 0x2fe02781451102) (w 0x110c29b80a11649 0xe42050c5790dda 0x14a094c579170a 0xd3438b8693018a)) (q (w 0x3145ce8b76818b 0x216c577812918f2 0x28405f827f0ce6 0x164376834d009e) (w 0x5443898007003e 0x12b40a28001058a 0xca44b740a1800e 0x76c2088979126e))) (q (q (w 0x29fc1bf850f015a 0x201c59f87f50f2a 0x15e458b819b1012 0x1c4c003801f00b2) (w 0x51400082c50e2e 0x544050853b01e6 0x1c5c0a88713022e 0x143413f810c8003)) (q (w 0x1edc1cd83990ec6 0x201c59f87f514fe 0x13c58b819b1012 0x28429d80010886) (w 0x54400f80590af2 0x174c14383f68003 0x171436286bf0622 0x2b422083b905e2)))) (q (q (q (w 0x19cc2bc850f007a 0x32240628be6809f 0x121c027853b0b9e 0x28b43fa8aef0e86) (w 0x13a442c885b10be 0x24c04b827f0ce6 0xdfc1c3839b0732 0x16ac38980070dda)) (q (w 0x54400f80590b5a 0x42d48b011526 0x2d845bb404f828a 0xfe204bc67309d2) (w 0x25dc31f89450632 0x2bbc2e885cf012e 0x1bd442f874310b6 0x1ae444640a18af2))) (q (q (w 0x141437683f906ce 0x25c339885f0e86 0x15e437a885b15de 0xc445a282f2817f) (w 0x13a404b85d3017e 0x216c5778a2d0ce6 0x25e2bc86f510b2 0xc640f7825305e5)) (q (w 0x18fc4a2834d0c26 0x25c2a089e912ee 0x1c050850f015a 0x16a45808a930e26) (w 0x1e540a287170002 0x21643fa885f0e86 0x5442bc804f0dea 0x60038717117a)))))) (q (q (q (q (q (w 0x26cc4b780250865 0x945be804a809f 0x1bb4000804f0a6e 0xf7400381510af2) (w 0x638a80070e26 0x17ec3d1802f0881 0x19f420b81d7039e 0x1d0c30585f5192e)) (q (w 0xc8451682ad10be 0xe5c42c87ad1a56 0x9605682c0800f 0x9345dd85610201) (w 0x12e6a887b0805f 0x2e5434d86990055 0x113c583841d082e 0x1e0c025899909ca))) (q (q (w 0x216c429893b15de 0x19cc3038ae103aa 0x13344d0813904fe 0x1bb44d3801f00b2) (w 0x268c43b8715133e 0x28ea025c7130057 0x148425885a302b2 0x141a027c7210a3e)) (q (w 0x25e22c8059805a 0x2714000870b13f1 0x2fe09f89588143 0x1a4c02981d30609) (w 0xad45ce8c0f12a2 0x28b4339896d0dda 0x1d0c42d8aef10b2 0x1c4c4be827f10be)))) (q (q (q (w 0x1c544ba800112e2 0x1482062c01f12e6 0x1bb427981c5004a 0x25c454980c112a2) (w 0xe7404140258002 0x3fc21a86028107 0x136426e816908ba 0x1ac43578ba30016)) (q (w 0x20c4bd80250d26 0x25441cb81d7039e 0x31449b8a930c66 0xa8418b8b4f082a) (w 0x246c4388979089a 0x28b4339844312da 0x20a457788591042 0x9fc429878310b6))) (q (q (w 0x25dc000871312fa 0x7c4b9871512ea 0x1294063891a804b 0x113c42e8053101a) (w 0x7c4b9856d04fe 0x1bb435a86730c36 0x25bc4b6800112e2 0x1c4c25e897c8183)) (q (w 0xd4c4b6834d12a2 0x1c2c4c08355126e 0x4363858980818b 0x1baa08bc9710002) (w 0x1c4c4be40c5818a 0x25dc3858981056a 0x3040864129926e 0x25dc4be871512ea))))) (q (q (q (q (w 0x1ba4094862f1982 0x2602086c3ef018a 0x159c111841515c2 0x25f409d8a590a42) (w 0x314302862f058e 0x4a608b897701a6 0x71c38a831712e9 0x68c4be82f31302)) (q (w 0xaec4bc862d0112 0x2bfc4b989770252 0x314374811701a6 0x43438b896c818b) (w 0x260401280c512a2 0x25dc060897c804b 0x1c5c01289810e26 0x1c544ba40258e16))) (q (q (w 0x1ac0e84025804a 0x30609d873680d7 0x147c21680cb00c5 0x1522062c13b0a36) (w 0x7c4e940cb9b3a 0x45e00f8064821b 0x1bca094c4ff06e9 0x187209cc5f705b2)) (q (w 0x171a0a2c0e303f6 0x19c005847b143a 0xc3a033c24b048a 0x13fc1be41499ace) (w 0x3c616580f102a3 0xcdc54680d9057d 0x4ec2df80c082ef 0x4ec2df80c48183)))) (q (q (q (w 0x16602c8c16818b 0x9020cec1570b5d 0x92c22a41a58b3a 0x319a0d4c1711a0e) (w 0x14a46ee41b189c6 0x6e60698786836b 0xc220e2c43d0015 0xf8c27c8aa70c2a)) (q (w 0x15f20e8c2c5066e 0x74e09f843101d2 0x24420edcddd14b5 0x134457d41e38bda) (w 0x7ee1fe80c483df 0x12623a846f0091 0xe0a102c0931329 0x330469689ad094a))) (q (q (w 0xb2c1f189c5169e 0x19cc5d3899b0686 0x270403f82211386 0x28b440680350002) (w 0x884378885910ba 0x270c4e4867300fe 0x1c4c38a80350002 0x17ac3a0420d8e16)) (q (w 0x26b41b089228427 0x266c49f89c91382 0x1bd41b88958844f 0x270a117c00115c6) (w 0x44cd893f056a 0x2fc1b88a3e846f 0x217c3a1823712b2 0x266c38989c9045e)))))))) (q (q (q (q (q (q (w 0x1c5438b83e30442 0xd4000807f041a 0xcfc4cf40bf8e16 0x8364ae89dd1286) (w 0x1bcc4ae8397133d 0x151403a422f977e 0x2f7462a80ec80eb 0xc2a11bc4f30596)) (q (w 0x5445e042418276 0x1c845b841518376 0x327c12ec34504a7 0x2fc16581510102) (w 0x9d638583e30e2e 0x28540ab85910b5d 0x9d418781671782 0x9d638983e30596))) (q (q (w 0x1c5c544825d0611 0x2fc165870b07c6 0x3b42058c6884bb 0xb2c13a85bd04ba) (w 0xf54129425d817e 0xf8c38b813b0482 0xb2c12e8bdd0e16 0x362c0174253817e)) (q (w 0x134c0ab82dd1512 0xa545dd8d83049a 0xb2c385825d04a6 0x294a017c3e30e2e) (w 0x94e5dd85ed049a 0xb2c64f81511511 0x5941e0425d87c6 0x16440ac85ae84eb)))) (q (q (q (w 0x94c12e8275154e 0x2fc16581a50662 0x1c4c1f187170e2a 0x7fc18741a5805e) (w 0x5c455381590c2a 0xdf2129c3e30596 0x327c544861503fe 0xcc4129816504ea)) (q (w 0xf8c38b87150596 0xbe38581a5005e 0xd0c1848237017d 0x2fe1f182cb005e) (w 0x69602e815704f1 0xc2405f86870c2a 0xbc1a18af51992 0xbe00f82cb07c6))) (q (q (w 0x2a205fc6c90095 0x34bc52840a98242 0xf9400587070152 0x2a609d83cb07ce) (w 0x261f383e50011 0x2e642698663090a 0x2a45ee85eb06de 0x2a42798c548153)) (q (w 0x139c25485228153 0x1c542d141ff8916 0x18c36b8bcd04ae 0x230429042538152) (w 0x94c1e58d1b0b26 0x2a4346813b00c6 0x1a3409d851e84a7 0x1864129425d8152))))) (q (q (q (q (w 0x197a129c0a904ba 0x94c13ac4b50952 0x27415b425384ba 0x350c1d286d70bd6) (w 0x1a3455b865d1452 0x18540268a5a84bb 0x219c1ba83790dae 0x18c12e82770e4a)) (q (w 0x94c054861904ea 0x198c204851a809b 0x1a3409d86d705a2 0xdf2026c04d0152) (w 0x13412ecbdd013a 0x136054868d04a6 0x4de5ee813706f9 0x4dc36b8c6f05a1))) (q (q (w 0x136054868d009a 0x4ac04e83b300c5 0x1a3409d8bdd048a 0xada09bc04d0152) (w 0x4ec5ee85e70e2e 0x1a3412283fd026e 0x18c1d9804d0152 0x4ec026824502ca)) (q (w 0x2a409b83770d1a 0x90406281f2826f 0x9140178bdd026e 0x316054868d009a) (w 0x284423f88cd00c5 0x12d420941378cb6 0x233420384fc82cb 0xb4409b816500c6)))) (q (q (q (w 0x91412580c50dae 0x2a4346813b009a 0x17430c83da809b 0x101c275852c818b) (w 0xcc2120c4f30a36 0x101c38a852d0aae 0x31c625425389e6 0x94c0c685210876)) (q (w 0x18c39288670482 0x157c1e58379018a 0x19343258a710b7a 0x134054864902ca) (w 0x42a062c4f318aa 0xb445758a2f081a 0x9141ba83790dae 0x2f7409884d28217))) (q (q (w 0x42c62a804d06d6 0x4c605484f3018a 0x10342d185e30a59 0x1b5c1688aeb145e) (w 0x9140308131195a 0x13cc062810b075e 0x102457540618152 0x2dc412e86d705a2)) (q (w 0x2a412280610a36 0x18606284f318aa 0x2f742f5847f06e5 0x13ac5284131813a) (w 0x3344131800b01ce 0x10ac23f82c504b6 0xecc0268bdd0bd6 0x13cc062806100c6)))))) (q (q (w 0xb4459383ca82cb 0xecc09881650483 0x134054806100c6 0x18606284f318aa) (w 0x10242038cd109f9 0x4c627988cd0bd6 0x184098812b0481 0x2a42798c55018a)) (w 0x13242f4404d809a 0x10ac2d1406189aa 0x54c51f0a42 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711131221),(1,139101912670389),(2,855785096552530079),(3,518611098646841659419736179510903050543108),(4,136903023648955),(5,13825851550),(6,29319808815912930834153497),(7,981886984288174235),(8,981891931754954907),(10,1139539913106489500),(11,2804229382568962916361),(13,30528513202539431115063314),(15,219),(16,1121512319115255988),(17,69293230073153816623418761080763392036),(18,16711598134),(19,145140366901257),(20,46528618602528837103726346122064764936),(21,9187559518179431022645),(22,100616656674969),(23,16711639223),(24,8855446078258770772049),(25,16107774064),(26,16913473660),(27,121),(29,2170443155347414701820859834843140),(30,12544348975607159889997),(31,13423018121),(33,11275534473),(34,13423149193),(35,71032251161202949640134804),(36,264946674236677399775751061508),(37,1121501868720652341),(38,136904969986235),(39,343041848662280668344012570585599772606616),(40,229256563482677),(41,136905305702511),(42,7859128224800700661913),(43,616566682197670237200714571837),(44,122058072989849),(45,4612172439626495467540),(48,1076484020765319328),(49,13691617436),(50,1785946),(51,8670884048183659610267),(52,1058449279075893407),(53,2877975834164675854366),(54,61148544763446615069864739875154829377),(55,810737553594581141),(56,100617462005913),(57,959373385405841557),(58,84628386370172851560062998),(59,7140002459411913190439479361077332),(63,16711901396),(64,102816686727334),(65,1240306482227077372061270944603589167994441666152014461757699307880452),(66,5111761502069060661103112785559636),(67,63475985056160463585484950),(68,959377233696678041),(69,41875732769111755647906381158466101412),(70,15168348338),(71,3434452248608184778661538516841414215388512260),(72,279803768318286905440125542404),(73,16711630906),(74,7416487440072240963742),(75,8265046674112379166873),(76,152835740360727),(77,959376684947505304),(78,106663500800149),(79,106664641708181),(80,16711843942),(81,2535581008154782303482700324364329),(82,594275298788421643018084974648),(83,279806791370849825647346753577),(84,623989487689469876102744998036),(85,63475763668198435427893396),(89,20771479618803674398715927390476025860),(95,75262716383735505240891412),(96,990909029500231842),(97,873787398689071253),(99,76171514195263462844203161),(100,873797844385112213),(101,5111781310923889613345396733444138),(102,13020618931),(104,959382182035693721),(107,111527576260495101869236249),(108,116558635663509),(109,616561847232338108877269958809),(111,279804977834519436113750794265),(112,130856783175831),(113,905329640121639065),(114,855784546662342809),(117,1523770),(118,106664910143639),(120,65894058083342404176658583),(124,3023211),(125,72846562137745039782396073),(126,95668787273893),(127,23576045938032805247467550),(128,8707921668563799457955),(129,1117009269243183173),(131,13392845164751415476272),(132,115154796513254352259309609),(133,584378730683090147470256480412),(134,835674),(135,106389051208812818109833241),(138,3726625146794364149781),(139,90),(141,15772205206),(144,14295883977),(145,864790095777169465),(146,873787398823321755),(147,623997043697203380475542184089),(148,65893467774016297914032279),(150,41875550170474338356722951415113941076),(151,1076489516981215426),(153,14499483151245609754628),(154,1076448282543341718),(155,589330793994185919244648603820),(156,940942028867007175288410284085),(157,14295916706),(159,104465887043737),(160,111228886652534833166164009),(162,8265100722255575720089),(163,4103490942438538339619089089158193055208275972),(164,58639912838314124087935131),(165,129207515930799),(166,37783101241484724075405353),(168,65893467774016297712771223),(169,824256600089108630),(173,75263897371727974032941192),(174,31904879720022948884019363621082947624),(179,100617059328150),(181,279804977834523939713378164781),(182,75263897371727973898723464),(183,76171514195251367343489133),(184,103366643867818),(186,7140101456227233525095251621126152),(187,626461739957447017302272155812),(188,96717644530287048156061721),(189,75262569062031781549850772),(190,75263897277147433921618056),(191,106115154485414),(195,70124486763725866201800840),(196,1004402784475480215),(197,3568500364134525647802731632209790901890039833),(198,909835989534859443),(199,1121496922797965345),(201,8265006138417130242111),(206,981888633555632283),(207,981888635099136155),(209,9335174014715727093913),(210,70729060353993774285955227),(211,225328059175747842285173432324),(212,1071985916548440247),(213,8228126159969149329558),(214,1008911880453062808),(216,111225787599531549473382477),(217,1878024136908111907),(218,999909629067731095),(220,7859159751647963717785),(222,8301994199407677218969),(224,227807566732740204126902845448),(226,110514274680990),(228,117111143178393),(232,8043627195683929759897),(233,110513200996505),(236,136355549347945),(237,959375585301512345),(238,96717644530288698027581469),(241,1071986469458370723),(243,1062978718837366954),(244,999914579017613465),(245,3657463786142335804643263436271428078085144609),(247,277323052425806766473933455364),(249,990909029433131160),(253,1139527817203384482),(254,95668787273890),(255,65894316427841875360628884),(256,1008922878186553433),(258,12483231802),(260,15033876576),(262,554655172680776405354755719264),(264,7464521016093097188127423916245098),(265,8670992132926254416034),(266,8597038522895112151190),(270,68614399512964842432962729),(272,1135030266031145053),(273,9335047913924818444441),(274,1008926177526317149),(275,326708294928348972593787343833703434092628),(279,114856217869524886367338587),(283,1058463022971281559),(284,777516413555760094552778883098),(292,1071985918092099742),(295,71335294344902343740719266),(298,32342603052375556594769997),(299,124809335447700),(300,76171514195251367343489135),(301,8670987643621889048771),(303,11806407135271382786080),(304,11806208971939237896224),(307,16644833376),(310,12544200349672429297689),(311,136905305038960),(313,6973698017312745242760),(318,7859231819688704393368),(319,14020088508101866299483),(322,1139527815861182617),(325,14315182367886666858500),(331,65305546098179376534503584655198011396),(335,117111411744918),(337,96718677547956825762406441),(338,100617260679327),(341,855785096552456355),(342,13134568225872584024105),(345,309519165702284252952962465833),(346,4612194980714980483113),(348,72846340749793457857699976),(350,596758434119136668358750339240),(355,1121495824360300692),(356,13020602547),(359,8670820997789681836189),(360,13020651699),(361,869295345343258793),(362,9187559522581370806440),(366,842270998262964375),(369,873802793664045225),(370,14020088505352482988091),(381,102266259726501),(383,309519166034514820556311453769),(384,309517654766546325379436159044),(390,46526712268979888977657174882410242056),(395,37783101291044113534902308),(398,864791195288797241),(401,64382716368401679103885474),(402,67704458093397199984959529),(403,16913465468),(404,279805582297433740430358683673),(406,9150589463893497815160),(407,2924865),(408,1135030266232520877),(414,5111783781967490223461680637354137),(415,37782916828106973918961705),(420,4746623645938032737936500185186466),(423,267426484283608802176016875540),(424,1117015867118518361),(427,792349332072929289072020750438),(435,792339659780599849739247616032),(438,959382182841139353),(445,15101321390),(452,11363460092572981370921),(453,11363460092572981239833),(462,13355929156956256428111),(465,309519166034519324153791078441),(467,1139532216055521461),(468,16644964464),(472,911196413097193790069055168536),(473,117112082899092),(476,279798025736176287515788148740),(477,136355549610089),(486,7859258839087176761497),(488,869297544702009494),(490,9187537010080792092840),(496,106389051204313617334280223),(502,932350688801276086),(509,7140002459411470252413326398783553),(510,139103053717676),(511,1121499673590669460),(514,1878041731241902147),(529,1459212463790161989),(535,112163609419970),(536,13825990839),(539,812120101642985617424204242952),(544,1747438439814627332),(549,12885426231),(551,309519166034519324155938824265),(552,68010268698594050414518432),(554,1826990),(559,106389641527147773230252111),(560,614090802709476361153528791192),(562,3121499),(566,1121499673456353443),(571,309519166034514820554163707945),(574,123709353844919),(576,71939794188741198583644332),(577,8670929080881868193941),(579,195720318353413),(582,873802793596797078),(586,3925083617560566476540403209700416939431763972),(590,1135043461243666541),(591,12986998773583127879712),(592,4503219878435945123345516708692119),(593,64383048432320701130834072),(594,106389641527147772022104089),(599,1878137942200246325),(601,12080046132),(615,117111143162004),(616,1769956437951479812),(617,16040943774),(623,911196411547577224679991902260),(624,15033172023),(628,131952670482533),(629,16040943839),(630,8458032231207030175588179803283484),(631,41875225666782005251897739189076607032),(632,1080987069898670284),(636,846777347407585433),(637,13134590743870720876589),(638,13289152686),(640,614054530138126393590352691218),(641,107599010113662215692558372),(643,1728674),(645,309514329630070912962005499929),(648,7139687984254075314605736073895961),(664,1783467236833591300),(668,7140240110045289796713630539513888),(670,4612100382582213353508),(671,9298167939327208292548),(672,792354168956826382205434232892),(673,1117015866313211993),(675,8597173647378151014537),(676,76171477301774759427014698),(678,2292179711696774792747378056495129),(684,264946674236744958718098243588),(690,959367338091905177),(696,12544195846072802320452),(699,37782658542159247035506729),(706,41875550200192757538778524084886962232),(708,111225344864159132801376304),(712,131957100109979),(714,64383048432321251893477528),(716,136905304703000),(719,1135030266232520916),(720,220457316237342),(722,130857655910550),(723,732933046185684413472217808932),(728,1058461374442127543),(730,123709354008777),(732,123709152485535),(736,15101214918),(738,213860246470686),(742,217708537167902),(746,215509513912350),(754,111225344855139287552237609),(755,8670929096825860694165),(760,7859191281793493180569),(765,1751936541212688388),(766,1603340847951945733),(772,6936791021115491508372),(775,130870389374329168664535065),(778,119857237680279),(783,1062978719843868847),(784,7600927854263769931926),(786,138554573144173),(787,927844889882026142),(788,37782326356634788933599264),(789,68311909709049317496742046),(792,959370087005331609),(803,1769950939722170372),(807,1823994135250616324),(810,15704498285),(811,136904768299161),(812,136905372278937),(821,15385543892921121308773),(823,1053948977379295387),(824,4612167960768899620909),(830,13134644787616005333065),(831,873804443334140073),(835,70729171052474814881349786),(837,138554573168874),(846,14020088508101866037307),(848,279803768318201326599764410372),(849,1135019818925662394),(851,1765473183786131486),(852,1121499123700572329),(859,8376907545761727824966402764660740),(861,37783101295547712759570500),(868,4612100385330925314068),(870,11364059142800201285734),(878,4103490942438477475053375112721451581448617988),(879,250089580155162485648684892164),(887,14020660539472852377660),(892,208922913775708),(914,139104127639708),(916,519992247228614990721893810326),(917,2810232853475117745237260787462912634747289637),(918,120960574922953),(919,2292152469157117802024758612819972),(920,9335119983615632097433),(921,1022421581367271574),(922,6789217068525412442260),(926,106691873040607022645256265),(928,873799495061930146),(929,3547457),(930,3383611),(933,3252489),(939,126940605530679197676290068),(943,1860009738398629923),(944,1932084926770348099),(950,3252503),(952,3449113),(957,3514715),(961,3383643),(962,3416379),(970,3449129),(971,1711436584052072507),(973,3219755),(974,1135039063399309484),(978,14020088508102268952667),(980,614074481177551579073395228692),(981,3416373),(982,3449141),(985,3547445),(986,1711436584387829820),(988,7268580177124371767388),(989,11476992165),(991,8191313736064663044254),(992,869295345141883030),(997,1053957774546190498),(1002,3252549),(1006,3449161),(1017,1878051628054650948),(1018,3449173),(1020,27808540860932401333182484),(1030,3514721),(1032,940910601334190783687191593080),(1034,3416421),(1040,3449191),(1041,3383659),(1042,3416427),(1044,3481963),(1048,13825990843),(1059,14227767351),(1060,11584848046354197815322),(1061,37782879930115227409481788),(1064,32644797613773472336879657),(1067,13134568225872583958569),(1072,96717644530287597978984473),(1073,1071985919098699949),(1075,132507057873052),(1077,96717644530287048760139807),(1079,13624737991),(1081,8707921659766834151599),(1088,136904768397465),(1090,102266125508775),(1092,8043739782374401204373),(1104,4787230559942928534560860313845922),(1111,614056042845044514807037206569),(1114,76171182144862937689981130),(1126,117112082825373),(1129,8781505959783715618859),(1136,30830486434547406045691932),(1143,918837140468826260),(1153,12581188424408348008516),(1154,122059885043871),(1283,129207515988143),(1284,16644964457),(1287,115462009970841),(1288,1071986469458452675),(1289,3121509),(1295,14020088508101866037301),(1298,8744675526429528965284),(1300,112162871140533),(1302,3449189),(1306,1139515171880214698),(1311,6490965352095059700885056257687612),(1315,13356005719799457685578),(1316,13355951676603929239594),(1324,990909030104211609),(1325,14295810198),(1328,31133566403660103327064105),(1329,136904768397481),(1330,3416405),(1332,14899912902),(1337,1071985917353828522),(1340,15101239446),(1342,106115154485398),(1343,3416445),(1350,1139515171880214682),(1351,13134644792563942072356),(1353,136902688022697),(1356,995395035397914781),(1358,2629941),(1359,8560311681679344820360),(1363,103366643867802),(1367,113263121064133),(1368,136904768413877),(1371,71939794188723605458084010),(1373,11585118262331840045082),(1374,122059683864726),(1375,123708951306390),(1376,999903583230419097),(1381,131954818482281),(1382,37782916823603376439337033),(1385,7121298996998348021926),(1391,32644797613788317690273865),(1392,4612194982366664163396),(1393,1711436584052072501),(1399,3481969),(1401,842274297670394025),(1407,1121516718034165913),(1408,122059281047731),(1411,111225344855152483302449200),(1412,111225344864161882050404425),(1413,1121499673590669476),(1415,14020606465495427686492),(1416,12544200349672429494291),(1417,111225344864161882050142249),(1419,106389051217826615239647257),(1423,124258908332215),(1425,7859249834636969795720),(1428,13134568226422339837993),(1430,117112082432069),(1431,117111277412505),(1435,37783101322573159686963280),(1439,37782510954696409776357408),(1447,13134590746619634556996),(1451,3023169),(1454,124258908299445),(1455,13134644789265474297892),(1461,1607818056078630948),(1463,37783101291044111387164719),(1464,14765695124),(1466,762646023799256852598085869621),(1468,4612194980716792545321),(1470,819255),(1471,257522056942901639629588832297),(1472,12544240887017348177993),(1477,1058448728716075162),(1478,124808395817159),(1479,12215287860),(1486,111225344864161881848815657),(1499,12544200349672429494301),(1503,1711436585126076507),(1504,855787295844130979),(1505,8670825501939333480623),(1507,981901275388715101),(1509,11363757330148387692569),(1511,11584848044704527540250),(1513,7416460405278793474198),(1518,129206912049330),(1519,129206710608035),(1520,13134644789265474297924),(1521,13355951675504417628234),(1524,106389051217826614904102937),(1525,911196411842599005430076940312),(1534,9150593986731625611357),(1536,11363649248705535975465),(1539,131957436268703),(1540,96718234826099056934559785),(1541,106663500832919),(1542,7464521016093097188125774514569320),(1543,96718234970215894344867865),(1544,855785096552530073),(1545,1116998264529788969),(1546,106390084249006641569701961),(1548,122060086370457),(1549,96718677692073663307112473),(1551,106389641527148872808865817),(1557,8781713157804248031390),(1558,1711436585125814331),(1559,8707921672959430025378),(1562,846779546229661869),(1571,792319407653467451461401509913),(1578,129206710657187),(1579,129206710624419),(1581,136905372541112),(1582,72544109475046431921832072),(1586,1008875043591921760),(1588,14765695172),(1592,13624737989),(1593,96717644530288697490612249),(1596,136902687924377),(1599,1896074823731028004),(1600,8302030245798358851778),(1604,111225787599531549473415248),(1605,1342130966160039973),(1606,810733705035440277),(1609,136904768413849),(1612,11363464596172608577555),(1619,279807698323495990642088517673),(1624,7859159753297432559769),(1630,1062978718233125037),(1632,136902688047273),(1634,7084410014100092207255),(1635,4612172440176251281428),(1638,12544348970109601751060),(1640,1062978719843958959),(1642,111225344855154133039898672),(1643,57430728741762265953616022),(1655,15973728319),(1656,7822284278442500808763),(1658,94569275646117),(1662,16644472884),(1665,864779649745617045),(1666,2292184664666115886695801392857120),(1667,130856783405239),(1669,119860459299015),(1673,8191174110731111170197),(1679,9298154414233064259756),(1680,9298154414233064259749),(1685,11363487116369768685587),(1687,106663500767381),(1689,8855301945472603103291),(1694,4612181473217049231402),(1697,139101912670395),(1699,96718234970215894479085593),(1700,8855491119753006137518),(1702,846777347407683748),(1704,136902688039081),(1711,1878069771338784859),(1713,855784546662473897),(1714,846777347407716521),(1716,122608969900226),(1717,864793395117137981),(1719,14020390289414376366172),(1722,864791190858883131),(1724,4612100382582213353492),(1727,4612167960768899743804),(1734,71938096822548198619160739),(1740,8265096218101628436561),(1741,2031798),(1742,9150449850652828827709),(1759,107599010113662765448470569),(1760,105563922063512),(1763,1139540462862434485),(1769,810740296265965623),(1773,111225344864161332093001769),(1774,106663500783767),(1775,911196410661818223632375914561),(1785,113261980008599),(1788,7822284278447064383545),(1790,954873082366664793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464782 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267a062c6e10049 0x92095c99b0ad2 0xd4000802f108e 0x13602681318e16) (w 0x1484217840704f9 0x113a0b2c4f30766 0x26644cf89a70c36 0x89c4e242419342)) (q (w 0x80401a82210002 0x9163858034844f 0xb4402742538002 0x48463c84290012) (w 0x4c438a870b09e6 0x1c0c38388d284bb 0x13f410b821b0c8a 0x101c088821114d2))) (q (q (w 0x10bc32b835504de 0x168c0af825d02ca 0x2b41d985210a3e 0x216c6638aef1052) (w 0x12c1178313072e 0xb5c38a865509e6 0x1c2c01a802f004a 0x7c03280530262)) (q (w 0x4463898717009a 0xd2c026846d0691 0xdf42c8888882bf 0xdfc1f983c30423) (w 0x8ac18d819b02be 0x1814606864517d6 0x1aa4531824102ca 0xbc01282c51526)))) (q (q (q (w 0x19401a80530caa 0x1c54389804d003e 0x20a457781310e16 0x12cc42f874310b6) (w 0x19540178025177e 0x13400f80650222 0xcf20afc70b006a 0x18142278957058a)) (q (w 0x57c32b8c7904de 0x14c088865509e6 0x13400f8065006a 0x4c438587150e26) (w 0x1c54017802509c2 0x1b846ef41118e2e 0x13a432a8241181a 0xc8c0e1821082bf))) (q (q (w 0x137c00f82c5011a 0x2fc0af81210012 0x31a42908331015a 0x216451685f5082a) (w 0xbc012856d177e 0x1c54279871700a6 0x20d400f80650dda 0x44427486550cd6)) (q (w 0x822004c04d0262 0x245be404d805e 0x1c540178025009a 0x902004c713048a) (w 0x1c5400f80650caa 0x1c2c063402f80a6 0x179c2f5824e809b 0x168c04d84a917be))))) (q (q (q (q (w 0x5943ce81630a32 0x1c2c02681f30662 0x7c00484f30e26 0x29844ee40bf8e2a) (w 0x62a063c9df1286 0xcac01c843702ea 0x9406d89230402 0x1f7440687430dc2)) (q (w 0x216442e885f0ee2 0x26b45e386170f2e 0x266c4e0893f00fe 0x438a80090126) (w 0x2584440892a8223 0x240498c0918e6 0x1a7412241318552 0x27a409887c314fe))) (q (q (w 0x240498d750c72 0x27d44a389df1346 0xc32098c7150e26 0xcac0cd85450072) (w 0x5f419c892b0b4e 0x277c4d18713008a 0x4c44da89470e2a 0x1b3401cc7950ee2)) (q (w 0x57e00487c50f5a 0x303c1b3818f1255 0x240498381063e 0x1c544a389df1346) (w 0x4342d588e082c7 0x97c24f83fb029e 0x21840bc85e50792 0x351c0cd8545021e)))) (q (q (q (w 0x24ac40488370656 0x58c4b0817d0072 0x1394154813102be 0x277c4a389f5136a) (w 0x1c5400480931346 0x91201cc713008a 0x240498861070e 0x12c122410d8552)) (q (w 0x1b4063404b92aa 0x1c54257883504b2 0x26c20a87131596 0x1b60048093006a) (w 0x1c5406d870b044d 0xca2063c01f0e26 0x25744ab89190ada 0x1c2c01a806d126a))) (q (q (w 0x11438a80c702b6 0x1b600f80650072 0x1d43b780510489 0x252c2cc89b912ca) (w 0x1b4004809313c6 0x1b8401287130e2a 0xa7c06e804b0072 0x34842a340758136)) (q (w 0x34c2b2804507fe 0x324c38a800902da 0x1664632820c818f 0x36e30287150c5a) (w 0x31c06d804502b5 0x44e082091926 0x31e38a8927006a 0xf3460c80e90355)))))) (q (q (q (q (q (w 0xf0c0c982ab0a0e 0x13ec0e781a71092 0x1941aa888712ba 0x2a3c4298745003e) (w 0x105432b86050cfa 0x21645168b4f082e 0x24049899f0d3a 0x26c44ee867313be)) (q (w 0x1c5400089c118f2 0x34c267812681b7 0x28b45a7841501b6 0x277c34e867310b2) (w 0x24c32c89dd0b32 0x44e0899f0012 0x31c38a8927006a 0x138401240c78e16))) (q (q (w 0x1caa06dc7150686 0x28b42fa8a8f082a 0x1b84379802510b2 0x18bc4ef816f13c6) (w 0x27043758cc10c0a 0x24c01a8001070e 0x31c079899f0012 0x7c06d871513ba)) (q (w 0xc9401a40db8e16 0x2784029847681e7 0x4c64f180090126 0x53e38a82531381) (w 0x4c44ae83d50325 0xe1c4ee82b50566 0x1c4c38589e3006a 0x53c37584f30c0a)))) (q (q (q (w 0x250c19580090126 0x31c38a899f01b6 0xce438a8208818f 0x1c2c07940c7818e) (w 0x36c4a1871313c6 0x1c544cf80c712ba 0x24c67884ee818f 0xd400087150012)) (q (w 0x574084879681b7 0x1c5400480930b0a 0x31c2b6831d004a 0x156432140f3806a) (w 0x4ec52c41098c8a 0x4c606982c70446 0xda20a7c1990e5d 0xf0c3cd81191916))) (q (q (w 0x16b438485d50772 0x2c1c0a785dd0b52 0x19cc33e86930d32 0x270c5478b6f1912) (w 0x1814317826f0062 0x1d1440688810222 0x214c42e8a2d15de 0xe1c3cb885910b6)) (q (w 0x27144cd887f135a 0x1c5401a82210002 0x24c00f8065018e 0x44631e870b0012) (w 0x4b40e3808b07a9 0x44e18673062e 0x1c2c05080350442 0x44462d8c7904de))))) (q (q (q (q (w 0xd3406387150012 0x1492045c01f00ca 0x116c65882f31a42 0x1c540b680090112) (w 0x226069834d0dd6 0x4ec023c6a3008d 0x11410c82c705ee 0x1bac069870b0112)) (q (w 0x241a6808b02da 0x1b64023408b8e2a 0x1ca023c2f305ee 0x2f7451282690202) (w 0x2435182e7077e 0x134a080c0d5003e 0x2c2c05f4111826a 0x11e00480470202))) (q (q (w 0x2282080c2e90905 0x147c63884b10f3a 0x78409d81010a42 0x24375863903ca) (w 0x2fa023c713008e 0x11e38580470672 0x2fe0048d1f02f5 0x1c2c05f801f0661)) (q (w 0x30438a8bdd0bce 0x2fe02384f317be 0x2c0421d818914b5 0x22c02380bf0592) (w 0x11c54983d4817f 0x28fa023c4f3017e 0x1d0c66086eb0c5a 0x266c1c3879710be)))) (q (q (q (w 0x24c01a82210002 0xce438587150012 0x2fe045804700fe 0x43a096c70b0441) (w 0x26b46cc885d101a 0x2c3c4cd89231392 0x4b438580350002 0x1fc04580c70e2a)) (q (w 0x1c4c05f8009008e 0x36c0008df8817f 0x22c05f870b006a 0x3302023c04700fe) (w 0x432045c0c50672 0x199c5ce80bf96ae 0x24fc38980531392 0x271c4cd89231386))) (q (q (w 0x14fa06dc047018e 0x71c20a8b0b0d46 0x1d0c2a085f70bea 0x1bdc42c885f145a) (w 0xd4312856d00ae 0x2ac4302862d0e16 0x152c062808b01b6 0x11c06387150012)) (q (w 0x15e00f806504a6 0x14c4fa80bf1bbd 0x27cc4d180c70e26 0x27d2045c947008e) (w 0x22c4f440bf8e26 0x15c49583391982 0x27d406b8dda8117 0x251c38989f300a6))))))) (q (q (q (q (q (q (w 0x24ac0458d751526 0x24c02b89a313d2 0x15e02380c70012 0xe402b82d50189) (w 0x1da01cc71300ae 0x8840008d5f100e 0x31c38a80350c4a 0x37f400f870b00ca)) (q (w 0x31c02380570e26 0x269c3338ade80ef 0x266c09589a51342 0x22e03289a31332) (w 0x43c30586670e79 0x271c49189c31392 0x94c4e289ad0062 0x31c6fe808b00a6))) (q (q (w 0x11c02b8713003e 0x3e408440318e2a 0x27243058667028e 0x27144d689c710fe) (w 0xc42b482250ade 0x22c03b85ab0b5a 0x1c5400480931bfa 0x1940298057018e)) (q (w 0xc60238713003e 0x16b422280ff0c05 0x27d44f685db1096 0x15b4227810f0a8a) (w 0x20c5a740778336 0x1dc4da89b91366 0x11cc11882350466 0x303432186451836)))) (q (q (q (w 0x20343a184870762 0x208457788290f06 0x214c42e885f145a 0xe1c172885910b6) (w 0x5bc302802f0ada 0x141438586eb006a 0x14c00f80650062 0xe4101834b0e26)) (q (w 0x1c54004809300ae 0x2a2017c047018e 0xbdc09d82c901a2 0x8641638131024e) (w 0x1bac0698aff008a 0xbc1a6871502da 0x422789ac8063 0x1c2c02980350c4a))) (q (q (w 0x9bc018807f00ca 0x18140638047005e 0x212018c02f1102 0x31e402380090e16) (w 0xd3401886eb0c0a 0x22201cc253005e 0xbc01880390346 0x303c48c402f8e26)) (q (w 0x29401a4031926a 0x24fc18f87130012 0x1c2c01789591336 0x266403689b88073) (w 0x2cba022c713005e 0x1c54649815b08ae 0x26c02689b6808f 0x105441487830106))))) (q (q (q (q (w 0x216c42981cf03ae 0xc5c3398ae1106a 0x15b40288a1f16de 0x1bac01a86051366) (w 0x26e443d83810e16 0x33044ab89ad1332 0x31c00480930686 0x7c0328713005e)) (q (w 0x2b402d8030809b 0x19cc57084150a42 0x217c3a185410c0e 0x24c6b5856d0f6a) (w 0xbc06387150012 0x13cc02382450e26 0xe2018c01f00ca 0xac1224039809a))) (q (q (w 0x11c091803112aa 0x114019802f0072 0x2722015c713009a 0x12c036826f00ea) (w 0xac221802f0e26 0xd0c07480868063 0x144403810e8067 0x248c38580350442)) (q (w 0x7c38a80090126 0xbc01080310066 0x31c01584e50886 0x5bc12c844e8073) (w 0x1c4c063870b006a 0x84019801f00ca 0x266a022c443005e 0x184402289590072)))) (q (q (q (w 0xe6018802b005e 0x5bc4f680070f69 0x22544e4870b006a 0x269c2cc89651a66) (w 0x7c03280330072 0xac22180210062 0xbc06380090126 0x8605f80078e26)) (q (w 0x324c02380330c71 0x1b32015c4f30e26 0x112018c367153a 0x354437589b50c0a) (w 0x66c19080310686 0x268c1c0802b1256 0x31c004809312c2 0x27140108007005e))) (q (q (w 0xd5a003c253000e 0x9438a86570dc2 0x217c3a18633000e 0x35ac00f80650f6a) (w 0x24385802f006a 0x53449f4021818e 0x42b689c912b2 0xf14389802f018e)) (q (w 0x1c01280090126 0x8400f8065048a 0x600380250896 0xae003844b0049) (w 0x251429084e90f71 0x35e4137814d015a 0x3cc5c78d6b0ada 0x1c4c063870b006a)))))) (q (q (q (q (q (w 0xf14279801f00ca 0xac6e980090126 0x8400380250002 0x1c0624001805e) (w 0x100404789e88043 0x148455d842f023e 0x2b43d687450766 0x1b2442c88530032)) (q (w 0x7c032856d0f6a 0x1443e18c4703ba 0x1414000870b006a 0x24c1c083c509e6) (w 0x1c01283130012 0x1b840178961018e 0x2840158007004a 0x142a000c7170042))) (q (q (w 0x24c44b38a050642 0x1e00089e51352 0x260758065006e 0x1541428a291a41) (w 0x660e484b10372 0x3ea010c001064d 0xdf2012c24b07be 0xb74015c375033a)) (q (w 0x94402e8614805f 0x167c25b40318d0e 0x36fc4b384f31452 0x21646bf8a2d082a) (w 0x27dc4a686ef0c1a 0xdc50289fd13de 0x124438c8d070d96 0xdfc03d8591030a)))) (q (q (q (w 0x6ec5e0802b06fa 0xc3c00f81fd0026 0xce00082cb07c6 0x259c3d28a131b7d) (w 0x27f44f7894d13ca 0x7f201ac001140a 0xc3c01986db037e 0x335a019c2cb07c6)) (q (w 0x341a01cc2cb07c6 0xac1be81850d8e 0xcc34580390376 0xb2c1f1830f003e) (w 0xa0c1ce806a8057 0x66c42d86291052 0x2ff449886f31a7a 0x12744fb89a913ca))) (q (q (w 0x19450289fd13de 0xdc6ce8001003e 0x1aac00581690042 0xd7417c8d070d26) (w 0xc241a083350622 0xf4438c82cb07c6 0x42019c4550002 0xcc2c8866f034a)) (q (w 0xc3c01581f70d0e 0xae1f182cb003e 0xc634380310251 0x18ac35580610e4d) (w 0x6dc0c08dc102b2 0x544569802f0386 0x149c68382cb003e 0x41f182ab0682))))) (q (q (q (q (w 0x27f469e89ee8067 0xdc01cc001140a 0x7c017822b06fe 0x149c68386930596) (w 0xcc30a404587c6 0xce00f8045154e 0x281401a871d0195 0x1aac0ec83a9006e)) (q (w 0xd6000801f00ca 0xd4022c4551a0d 0x18ac02f815511de 0x8ac0db81810c2a) (w 0xbc0e186db0066 0xf8c015803102a2 0x112019c2cb003e 0x8ac01b80390d26))) (q (q (w 0xac00f8031005e 0xf8c019837706fe 0x874191402b8596 0x272c26c8543009e) (w 0x66c58b8be90bb6 0x1a54500871b1352 0x216c40388290c8a 0x27945fe8bbf1abe)) (q (w 0x27f424e89f71262 0x8f41158065140a 0x16dc07485a90102 0x3b420582911a0e) (w 0xa341658507163e 0x1f41f180f1048e 0xdc000802b003e 0x19bc0ab8010805f)))) (q (q (q (w 0x59c146837506fa 0xac03c802f061e 0x461f182cb003e 0xf0c4ca8719000d) (w 0x7c03287091a0e 0x1bd2015c0010e36 0x7c53f871917fa 0x12542a7402f8002)) (q (w 0x16a41e3853d04c2 0x1c190819b0716 0x1ad403289310056 0x1f0c4d489e51132) (w 0x21643d6802f100e 0x2ff437a88530f06 0x28146ce801f0e32 0x259c38686a50e36))) (q (q (w 0xc4445740078002 0x33409f8c1112ce 0x10f421d8bfd0862 0x1c342d2894d140a) (w 0x1c6c00f80e9012e 0xae00087190d4a 0x259c332885113dd 0x21bc09f894d19a2)) (q (w 0x1c1c19689f7171a 0x272c60c84550b92 0x26ec07485370b4a 0x26a438c89e50056) (w 0xae00086a50e36 0x1ef41c483cf0545 0x136c2e285a10882 0x201c3d68c150bb2)))))))) (q (q (q (q (q (q (q (w 0x21640cc81950f86 0x1bd459f831f005e 0x4fc4a689671b3a 0x1154383832d04f6) (w 0x1c6c4d488990b52 0x43868a0505f2 0x1fd4081850c805f 0x272c1c386f510b2)) (q (w 0xbc6838c19132a 0x27943868a0517fa 0x26a4352801f1376 0x26a2017c0010e36) (w 0xc600080370e36 0x341c0d482cf08a9 0x11543838bc28067 0x1a940198d9a806b))) (q (q (w 0x262a019c00110ce 0x366a01ccc2d177e 0x55c05540458002 0xcfc4b380c905ea) (w 0x27bc4fb894d0c1a 0x3ec14c8cf5006e 0x1a9402283e901da 0x1a1443386650062)) (q (w 0x17ac2f686d70daa 0x400586cf0ca2 0x11e000870d064e 0xf0c06180c90011) (w 0x172c09287090156 0x14ba025c01f1816 0x1c241f6804d81da 0x17ac02580470b92)))) (q (q (q (w 0xcc36a86d70bda 0x1c3401883ef10ce 0x24c2023c6a50e32 0x279450289950a16) (w 0x2d74003404b8002 0x1140238037009f 0x1c242e585c90492 0xcc07586a50786)) (q (w 0x156000826680a7 0x7bc3f6829d0b89 0xf8401e85ab0a72 0x272c2ed85e1159a) (w 0xb0c1fa808d06a2 0x24c400383870336 0x22644f7899513ee 0x1fd44068743006e))) (q (q (w 0x15b442c885d10be 0x219c0a186b50072 0x1540298045008e 0x1c6401886650066) (w 0xc9c000801f00ca 0x141a01cc0010e1a 0x198c68585350e6a 0x1c41618707110a)) (q (w 0x7c09f8337019e 0x10c4246405381d2 0x253202bc43d0876 0x259c0178851012e) (w 0x1c6435280530056 0x219c332803107de 0x26544f786850d06 0x27dc6cd80010066))))) (q (q (q (q (w 0x40238039006e 0x1154283852c8067 0x1c2466285a48073 0x2af4218404788aa) (w 0xcac02540538e12 0xdc000894d1262 0x11c029805b81d2 0x19431d803903c6)) (q (w 0x1c6401883ef003e 0x1c241e180330e1a 0xe600086a508aa 0xaf2029c3c300b5) (w 0x79c32d82430986 0xfbc35286d50a0e 0x14d202dc0330062 0x194218805b00a6))) (q (q (w 0x1c3438c8031003e 0xfbc02386a50e12 0xe435284550062 0x11e6838d9a8073) (w 0x435284550072 0x1b4c13282bc8073 0x132c262863b0cbe 0xc41f786a5087a)) (q (w 0x112029c0010066 0x1c2401c80530862 0x2201cc6a508aa 0x3774697835905e2) (w 0x122c35187070a5e 0xfa443986d70bd6 0x7c1e183e50c3e 0xc41f7870d0e32)))) (q (q (q (w 0x1a9403c8c2b0492 0x401c807d0066 0x1542b683268013 0x7c03287190e1a) (w 0x2dd44ca40538002 0x21643d6803713de 0x41f780211ade 0xc8a02ac00119fa)) (q (w 0x16c419886d308a6 0x3042f584d90536 0x150c0278be910c2 0x2cfc406874306a2) (w 0xe1c0cd885d10be 0x26544a689310f2e 0x30ac1248037140a 0x4fc03e803300f2))) (q (q (w 0x16a4022805300aa 0x1c3401880390e12 0x2400f86a50e32 0x438c82670002) (w 0xdc37a8a04809f 0x8842a9877b10ba 0x2e2c089809d03fe 0xdfc36b85eb08d2)) (q (w 0x92c55b865d0cbe 0x2438485a9009e 0x1f403c82491856 0x1a9400f80650072) (w 0x4019870d0e32 0x11a423285528013 0xdfc32f81130dea 0x115401a824b1716)))))) (q (q (q (q (q (w 0x2ff4023801f00ca 0x7c38c870d140a 0x43528033058a 0xcc2d480468067) (w 0x1d7a019c0010d4a 0x17ec11681cd03e2 0x16ac3f681ef0b8a 0x2e405885390bc2)) (q (w 0x33340cd8b170836 0x24c41f0803d0a1a 0x272c6cd809706a2 0x214c4fb889907de) (w 0x217440688590fea 0x110c4f289950f2e 0x40417840358002 0x25fc19a82c31a9a))) (q (q (w 0x30460d83311a3e 0x13cc0a28bdf1262 0x217c3a183ef006a 0x2ff44f289950f2e) (w 0x67a01cc001140a 0x2ac18482f10306 0xb0c5ee80ed0bce 0x13cc5ef801f066a)) (q (w 0x8ac53981c8808f 0xf1460d83631262 0x2e044e5804712fe 0x1d143a180391376) (w 0x2164429885f0fea 0xcc4ca8797070e 0xc435280650d6a 0x2ff44f789e50012)))) (q (q (q (w 0x7c38c870d140a 0xcb460c40338002 0x244ca8045000e 0x115201cc0010066) (w 0x243528d07004a 0xd4015802e804b 0x944ca8039000e 0x27bc5fe8033008a)) (q (w 0x7c03286b5140a 0x2438687190062 0x2822003c0370002 0x431b40098002) (w 0xae00089ee804b 0x27da017c0010c69 0x449840318002 0xd600089668067))) (q (q (w 0x26ea01cc0011395 0x439340478002 0x14e0008a04809f 0x25fa02ac0011401) (w 0x44fe405b8002 0x19600089a880c3 0x2792035c0011131 0x44a6406d8002)) (q (w 0x1de000835a80eb 0x304a03dc0010a85 0x467e407f8002 0x21600088108103) (w 0x1272043c0011b39 0x41d440898002 0x23e00084608117 0x1ea2049c0010205))))) (q (q (q (q (w 0x41a8409b8002 0x28600083ba813b 0xcb2052c0010a01 0x42a440a98002) (w 0x600081d8817f 0x1b40188589008d 0xdc03a40c380aa 0x31e01b806a818b)) (q (w 0x19a064c59b0e59 0x15a45c04067849a 0x33e19a81868197 0xdb2068c3330c41) (w 0x17ac12d40d789e6 0x3ae1bd87be81b7 0xf3200ec01d0dbd 0x7c0e840f18276))) (q (q (w 0x3ce3368300803f 0x128a07cc0370055 0x17f414b40fb89ee 0x4063118b7e81ff) (w 0x4da081c5450a21 0xbfc08b410d89ee 0x4f2089c6110d2a 0x152c245411f8a96)) (q (w 0x4962a5848e8247 0x432007c54b001d 0xa4c09f410d8bd6 0x10f4250412780e2) (w 0x2a094c37b0016 0x3bc076852d087e 0x15bc1dc412b88aa 0xf2408e8364825b)))) (q (q (q (w 0x48c2f5865c8263 0x1a2422a8cbd047e 0x32421881fb0e12 0x4b209ac1170242) (w 0x19a402a412d8ad6 0x1954010413780c2 0x154333802a827b 0x53601b814780c2)) (q (w 0x4f6003870d0279 0x315c36d85eb0099 0x2a646e3404d8586 0xbec121847b00c6) (w 0x1b540f385070cb6 0x1c246838431009a 0x442026c4550586 0x48c02f81ad001e))) (q (q (w 0x4c2f681bb0cc2 0xcd407e81fd02ee 0xa9407280ef0612 0x13435784d30e0a) (w 0x1c3c38882c3022e 0x47c02e8480801f 0x10c41f187050996 0x2ac39485350306)) (q (w 0x2f7462b85e701da 0xb0c08b800f09e6 0x19940a6800f88aa 0x3e4339808a8027) (w 0x4f404080130042 0xccc1098c2e8027 0x30ac2db804f02fe 0x199431286b10296))))))) (q (q (q (q (q (q (w 0xfa46b1807900fa 0x1c0417580aa809b 0x48c02f84a9023e 0xc3c1468a350cbe) (w 0x1b6c2f580ed0e82 0x45c3588c2b0492 0x358c03c807d0586 0x1340a6805f87d2)) (q (w 0x2c400e404d8cca 0x204026801280f3 0x1c340a34013827a 0x15ec136404d8112) (w 0xbd419a87ba80fb 0x28d454680d905e2 0x6d42974089875a 0x35a460c40ab8a0e))) (q (q (w 0x10c438440b1965e 0x2ac55e81670d66 0x2a460c40ab81d2 0x54c22a853481b3) (w 0x2f4a072c0cd01da 0x29fc09c40e781ce 0x68407340f9902a 0x190c01d864481cf)) (q (w 0xee31e804d00d6 0xff428f81610e01 0x27c3e5406380c6 0x1c1c3818d8d013f) (w 0x27a088c4f308aa 0x13cc15781110476 0x104591409f88aa 0x87a088c43b01f6)))) (q (q (q (w 0x4140ef81f5055e 0x3234697804101ae 0x13cc088809f0a5e 0xd7c102404180ba) (w 0xcc3138d4710c2 0x34c00180ef1492 0xd402d88250e86 0xaa43708835107e)) (q (w 0x1d434a8b13194e 0x154030804d0062 0xdc03680650056 0x1c4438780c90242) (w 0x10ec697870d0012 0x16e279852f0a5a 0x35346898c0701c1 0x1040ef81450006))) (q (q (w 0x14b421d8d2f00b6 0x1c3427884f30a5e 0x174064870f0242 0x16e34780628083) (w 0x2094406810317c5 0x1a545848835107a 0x1340188033008e 0x1b4032805500c2)) (q (w 0x27e0cb83b880c7 0x34e01f802f0451 0x18a06bc4f314b1 0x3522070c1170142) (w 0x48461a883108aa 0x38638680e08207 0x6fc381829908a9 0x30413582710082))))) (q (q (q (q (w 0x234347843104ae 0x1c0416180c90242 0x106070870d008a 0x38402080c90005) (w 0x17ba001c70f01ae 0x317454f85190c12 0xb0c09084f1004a 0x1b6c3188d650086)) (q (w 0x4154854d008e 0x1d4019870d00aa 0x1b41db8d650c62 0x165c1fe859b074e) (w 0x19402680030ace 0x2dc2000c0450586 0x3a001c01501aa 0xc37d800f80be))) (q (q (w 0x3a001c0450002 0x11400080030dfa 0x64404f4001806e 0x177a001c3f107e6) (w 0x14b200ac4db0b56 0x111c2fa404188a2 0x4bc683405f8892 0x1dc0fc80e508aa)) (q (w 0x8dc5ee8733061e 0xf8c58f82cb18aa 0x10a421d818c80ef 0x16c092810305a2) (w 0x350c090870d022e 0x364022409f8192 0x184053807500c6 0x1940008081022e)))) (q (q (q (w 0x154387806d0056 0xdc023870d0142 0x403b80448143 0x20c408540778142) (w 0x23341fe86ff01b6 0x1cc462a8c6901e2 0x14b42758a10814f 0x17240f440c183b6)) (q (w 0x29c0608aaf080e 0x28462a80770e62 0x174344810a80ef 0x350c4188c5503f6) (w 0x1dc0648121013e 0x3fc2ea407789e6 0xe2c64c8048813f 0x207441187b317c6))) (q (q (w 0x148420a85f51026 0x2342f781af00de 0xa9c02e80fb019a 0x66c0648d0500b6) (w 0x13cc06c803300c6 0x184428869500ea 0x1c3c036806b009a 0x1dc1028381022e)) (q (w 0xc4000808100ca 0x15400480450056 0x2cb42fa405b806e 0x101202ec02b09e6) (w 0xee42fd843908e2 0x17433a85f30516 0x2054035886b07f2 0x73c17080ad00aa)))))) (q (q (q (q (q (w 0x1b40cd802b05be 0xcc1c583811932 0x11c43b040638f56 0xa2c2e285fb0872) (w 0x154035805d0be6 0x2f3a02ec02b039e 0x4ac297406f823a 0x1bc02e827b08aa)) (q (w 0x32641c580630f92 0x1d405680d90066 0x1e1460082e105be 0xc41c088150f56) (w 0x81400484f318ae 0xdc032802b00ee 0x1c3c00081170102 0xfe202ec04500b6))) (q (q (w 0x540cd84a5025a 0x66c035804700f6 0x134a00ac06d0066 0x315c09a84eb120a) (w 0x218c086406389e6 0x1cc4275840f10de 0x5460c8b2f0162 0x1f0c403886b00c6)) (q (w 0x45c02d84f300ba 0x8141c0870f00da 0x4040806500ee 0x5601b8055008a) (w 0xc8403a80d90065 0x19400a831f00b7 0x11401b80010102 0x10842b840018e1a)))) (q (q (q (w 0x8e0ea8022802b 0x1e202ec575176d 0x7c044406380fa 0xb0c00083ad07c6) (w 0x2b40e3834e803f 0xcd416182f11a9a 0x4241dc810680ef 0x2e43fa875680f3)) (q (w 0x2262b4811900fa 0x15a41f0845f00f1 0x1adc2d6810880f3 0x1e44038805104a) (w 0x115405540798ad2 0xe140448033024e 0x1a5412a80790332 0x154032806b00c2))) (q (q (w 0x15a40188adf008e 0x303a03cc11700da 0x1a840998857065e 0x226271869b0d4e) (w 0x341441f80910c1d 0xf842f080891626 0xcac154819b0ad2 0x143c0e580628113)) (q (w 0x1fd43f988570bee 0x2244048807145a 0x13e403b803300ea 0x3c39286fd0286) (w 0x24018820500f2 0x1c34009801f00aa 0x1c3c0368569008a 0x19403582d70056))))) (q (q (q (q (w 0x45c00080370072 0x115455e8046801f 0x4fc09385370862 0x1c3c04e806d01d2) (w 0x401b8039008a 0x5ac0f5400f801e 0x4e20f810109ca 0x7e05e83950ff1)) (q (w 0x6cc2f581ed0291 0x19c11584d30cb6 0xf8c553817100d2 0xdfc1c082050596) (w 0x199402682df035e 0x1434276801b003a 0x1eac27d805d1622 0xe42b4881514ca))) (q (q (w 0x15400480450062 0x194015870f00da 0x45c0078081006e 0x3354030401b8002) (w 0x75400b401d809a 0x3406f81c104c2 0x362b4819b0176 0x13ec0eb839316d5)) (q (w 0x10844818014802f 0x75410740158cea 0x30c013809700ea 0xcc3a586a70dba) (w 0x5c006853109a2 0xc400a806b0772 0x15a422f806507c2 0x7c0368055022e)))) (q (q (q (w 0x1e4c3e18807106a 0x11401c85690036 0xac387806d0012 0x3c040803700ca) (w 0x11a006c001022e 0x299400bc0cb012e 0x1c3c03680450072 0x31400081170056)) (q (w 0x34190803300fe 0xdc007808100ca 0x139400985e08037 0x1f6c4038097008e) (w 0xc8406280330036 0x11400a800d00fe 0x3c04080550012 0x401c856900ca))) (q (q (w 0xc408b870f00da 0x3638680370056 0x11404b802300e9 0x2740328081102a) (w 0x1b401c8537008e 0x15c08d40138062 0xaa4105801d03da 0x3a403a807f03aa)) (q (w 0x1e4c41a8045012e 0x15401880090026 0x27401580650102 0x1b401c8537008e) (w 0x1c3c01b800d0e1a 0x283a000c00f0002 0x712006c02d0a0e 0x3a400680e70f82))))))))) (q (q (q (q (q (q (q (w 0x49c07e8070801b 0x63888000801f 0xe7c2c180bd1af1 0x291c2ff80308027) (w 0x73c0eb80f30092 0x35e429e80b5022a 0x216c41481170026 0x21c0038ae300c2)) (q (w 0xac035871b00ca 0x1c640368579006a 0x401b80530072 0x21643fa80168027) (w 0x2b8c03a81170066 0x1c6c032807f0642 0x1b42bc8013008a 0x14c01580350072))) (q (q (w 0x4e0008719006e 0x2b0200ac1d718fd 0x2bcc38e809d08aa 0x45c01c8ccd0676) (w 0x5e00083d300a6 0x11400b8087198d 0xab408a80750136 0x216451687f5151e)) (q (w 0x19cc01a8ae10de2 0xe408b85730062 0x5e02a800100a6 0x274283843b0b81) (w 0xf6400682ab05c6 0xcc0548058801b 0x333400680650642 0x2a3c15682db00ea)))) (q (q (q (w 0x24c42c8a2d0fea 0xc43398ae10de2 0xe408b85730056 0x114000831100a6) (w 0xd402a8009002e 0x3600980370056 0x13a009c001077d 0x402940178002)) (q (w 0x7600088b48037 0x8200fc0010109 0x405f40218002 0x4600080108047) (w 0x37ca000c0010095 0x9e16583d105a6 0x8e435381730a9d 0x11043d081b1092e))) (q (q (w 0x2bc2fd86470c9e 0x9c102809b071a 0xcc20080db1796 0x11406c83d90cfe) (w 0x15b401a806b0062 0x15431e801b022e 0x73c2798415000e 0x1e0c59485f700ea)) (q (w 0x1eb400a8aef0e8a 0x216442d8853145a 0x154339827f15c2 0x45c2b68035000e) (w 0x8cc10240158036 0x1a5400880830c8a 0x1ac01880450226 0x18402681170036))))) (q (q (q (q (w 0x19c4282871b00aa 0x73c2fa801b00c2 0xd400a804d0bee 0x28b457788290f06) (w 0x1be442c885b10a6 0x15b4015800d002a 0xdc036801b022e 0x9e0038016802b)) (q (w 0x2f2c1e383c9013d 0xcc00082051a56 0x1141ce80d90022 0x28b42bb80750062) (w 0x216c41488590f5a 0x1b408b856d15c6 0x75c030804d0036 0x1b408b856d0a7a))) (q (q (w 0x19404380270036 0xd4015800d002a 0x22000c0370036 0x1c6c0044015800e) (w 0x1bc69580a4804f 0x814019823308ea 0x4406c8645148e 0xc4022839d0bfe)) (q (w 0x18402681170036 0x15dc29e8075039e 0x1d140138065010e 0x216c42987ad1052) (w 0x400a86f910b2 0x15b401a802b001a 0xdc036801b022e 0x19200ac7190003)))) (q (q (q (w 0x1c6c01b807f00b6 0x20400a8045001a 0x19fc2f8800c802b 0x15cc4e0402787b2) (w 0x2c1a016cbbf0de2 0x1c7400040498536 0xaac09d85948097 0x1141ec831105c6)) (q (w 0x124069404f8096 0xc44013804f008e 0x24006804b008a 0x75403a81c70ce6) (w 0x45c00d8031062e 0xd4015801500aa 0x3e420a8835006e 0xac004867315c2))) (q (q (w 0x540258055006a 0x1b400d81170ada 0x1efa013c71d006e 0x7201ac5b70b72) (w 0x132c1e180030926 0x2c38485ed0972 0x540a584d301d6 0x16dc5348a7901de)) (q (w 0x2dc414803a8007 0x1a5411a885b015e 0x184011801f0136 0xcc3e18003026e) (w 0x16dc1028c1900a2 0x20408b800108fa 0x9c043806500d6 0xc400a80550036)))))) (q (q (q (q (q (w 0x1fc02d4001806e 0xdc03280810002 0x6022800d004e 0xe000800f0ac9) (w 0x102006c1d30001 0x3bc6348b711a06 0x3e2db8a7909e6 0x35c53484071901)) (q (w 0x5600085b70392 0x6e0008df301a1 0x760008129157d 0xaac6b1812b0611) (w 0x13cc16181210862 0x1c6404e401f8002 0x9e19a80008047 0x201dc3470001))) (q (q (w 0xb0c000404185e6 0x12e19980008093 0x2027ca7d0001 0x353400040519ac6) (w 0x15604a800080a7 0x202bc2b90001 0x1cc000405981c6 0x176067800080b7)) (q (w 0x2031c1bd0001 0x4a400040198032 0x606b800080cf 0x11200ec01d0015) (w 0x6400040038006 0x66013801e8003 0x14d402d843f0861 0x9cc06e81f7042a)))) (q (q (q (w 0x2b400980f700ae 0x71c029804102c2 0x2cfc5af805f0b52 0xfc03d860b021e) (w 0xcc0cd8019008e 0x1840188001004e 0x21643b88a2d0056 0x15b4378885d101a)) (q (w 0x124026811700da 0x1c0088205070e 0x84279871b00ca 0x26407a4001806e) (w 0x148421180ad0aaa 0x1db43ea80290a8a 0x105409885cd040e 0xcac0cd817910c2))) (q (q (w 0x1834281803317c2 0x13cc00080750006 0x21643b88a2d0056 0x1d0c42987830e8a) (w 0x216c414839d10be 0x184036856d0de2 0x141402681170062 0x44102838705f2)) (q (w 0x8438d8065000e 0x1712000c045006e 0x14e408487ed0d3e 0x66c03e803d07c2) (w 0x19435a80330046 0x217440688590fea 0x1bc442d8829073a 0x2b3408b80610ada))))) (q (q (q (q (w 0x1b438d80010072 0x1c02680310056 0x3401b8021018e 0x2b340238011040a) (w 0xac03680010072 0x84003804d0062 0x638c8045006e 0x141c06d40038116)) (q (w 0xb4c15580ed0036 0x13c1ec804b0092 0x1b42b68ae1082a 0x2401581170e3a) (w 0xc0108001006e 0x307c2318046800f 0x134c38485a90a56 0x3a407780330086))) (q (q (w 0xc01b81170ada 0x105400380250042 0x9fc42e8ae1101a 0xf64027802b0012) (w 0x45c38e806d0ada 0xc00080370042 0x16b435b4007808a 0x1b401680b310a6)) (q (w 0x3bc01c80670ae6 0x13c1698019040a 0x4dc08b80490022 0x31c02c803b00c2) (w 0xdc00080210006 0x1c0308695008a 0xdc004802b0062 0x1b2008c0030002)))) (q (q (q (w 0x4e023844f0e3a 0x1a5409b81170022 0x24018800700c2 0x8400180370002) (w 0x136420a808e8023 0x1b42b68b3716f2 0x18434a8137022e 0x240158031000e)) (q (w 0xc010800100ea 0x3bc02a871d006e 0x114008804f001a 0x1a5409b81170026) (w 0x24018800700c2 0x840018001006e 0x460008017000f 0x12009c3e900a1))) (q (q (w 0x3400c801d07d6 0x4400980270092 0x1a545038060800b 0x10c42b380a30016) (w 0x16d400782050b72 0x194018847d09e6 0xac3398009000e 0x1d400885b7001a)) (q (w 0x840018037000a 0x504233400b8002 0x2b8442d841515de 0x2c01c85730de2) (w 0x1c032800d0086 0x45c01586730012 0xc0028075004a 0x1600080370042))))))) (q (q (w 0x13cc01f805d0069 0x14017804900c6 0x2e00080130022 0xac01c80930d75) (w 0x3601b80210006 0xcac159869319dd 0x81401983870746 0x1942db847d002a)) (q (w 0x2c03a80110ce6 0xac08b8005001a 0xc01b80070012 0x2280010042) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3739,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z950 u115 115),Z4162,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1640,Z2613⟩,⟨⟨Z315,Z3918,Z315,Z315⟩,(R u7 Z1120 7),Z1886,Z2778⟩,⟨⟨Z554,(R Z4002 u114 114),Z554,Z554⟩,Z1360,(R u121 Z2107 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4075,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2346,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z999,Z1710,Z2662⟩,⟨⟨(R u65 Z403 65),Z3940,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1172,(R u6 Z1924 6),(R Z2831 u63 63)⟩,⟨⟨(R Z601 u5 5),Z4020,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,(R (R Z2167 u108 108) u122 122),(R u128 Z3303 128)⟩,⟨⟨Z771,(R Z4095 u114 114),Z771,Z771⟩,Z1506,Z2378,Z3524⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,Z1035,(R Z1795 u115 115),Z2704⟩,⟨⟨Z443,Z3958,Z443,Z443⟩,Z1214,(R u7 Z1974 7),(R Z2883 u64 64)⟩,⟨⟨(R Z632 u69 69),Z4039,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1409,Z2239,Z3337⟩,⟨⟨(R u65 Z835 65),Z4115,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1533,(R u127 (R u107 Z2420 107) 127),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3881,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1848,(R Z2751 u125 125)⟩,⟨⟨Z503,Z3980,Z503,Z503⟩,(R (R Z1292 u25 25) u58 58),Z2023,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u70 Z676 70),(R Z4057 u115 115),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1449 u25 25),(R Z2326 u125 125),Z3388⟩,⟨⟨Z873,Z4142,Z873,Z873⟩,Z1572,(R Z2461 u64 64),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u65 Z1673 65),Z2649⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3924,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),Z1895,Z2788⟩,⟨⟨(R Z575 u108 108),Z4006,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1371 u123 123),Z2132,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2359,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,Z1721,Z2666⟩,⟨⟨(R u65 Z412 65),Z3945,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1181,(R u70 Z1940 70),Z2836⟩,⟨⟨Z610,(R Z4025 u114 114),Z610,Z610⟩,Z1391,(R u107 Z2211 107),Z3317⟩,⟨⟨Z789,Z4099,Z789,Z789⟩,Z1512,Z2382,Z3563⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3862,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1043,Z1818,Z2727⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,(R u121 Z1252 121),(R u71 Z1994 71),(R u128 Z2890 128)⟩,⟨⟨(R u6 Z641 6),Z4043,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,Z2243,Z3352⟩,⟨⟨Z847,Z4119,Z847,Z847⟩,Z1537,(R u127 (R u107 Z2425 107) 127),Z3618⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3904,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),Z1852,Z2755⟩,⟨⟨(R u107 Z510 107),Z3985,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1303,Z2034,(R u128 Z3096 128)⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,(R (R Z1454 u25 25) u61 61),Z2330,Z3417⟩,⟨⟨(R Z895 u114 114),(R (R Z4147 u114 114) u115 115),(R Z895 u114 114),(R Z895 u114 114)⟩,(R u127 Z1578 127),(R Z2483 u108 108),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u65 Z1684 65),Z2653⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3928 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R Z1904 u69 69),(R Z2805 u114 114)⟩,⟨⟨(R Z579 u108 108),Z4010,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1375,(R (R Z2141 u41 41) u58 58),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z745,Z4085,Z745,Z745⟩,Z1491,Z2363,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1013,(R Z1743 u114 114),Z2692⟩,⟨⟨Z425,Z3949,Z425,Z425⟩,Z1193,(R u70 Z1949 70),(R u127 Z2847 127)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1395,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3321⟩,⟨⟨(R u1 Z798 1),Z4105,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u127 Z2411 127),Z3569⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1826,Z2733⟩,⟨⟨Z460,(R Z3968 u115 115),Z460,Z460⟩,(R u121 Z1260 121),(R u71 Z2002 71),(R u128 Z2902 128)⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,Z1419,(R (R Z2299 u41 41) u61 61),Z3375⟩,⟨⟨Z856,(R Z4133 u114 114),Z856,Z856⟩,Z1561,Z2442,Z3629⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3909,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),Z1863,Z2760⟩,⟨⟨Z521,Z3991,Z521,Z521⟩,(R Z1318 u122 122),Z2061,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4066,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2334,Z3434⟩,⟨⟨Z911,(R Z4151 u114 114),Z911,Z911⟩,(R Z1609 u64 64),Z2553,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z993,Z1699,Z2658⟩,⟨⟨(R u1 Z379 1),Z3933,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u6 Z1915 6),Z2812⟩,⟨⟨Z590,Z4016,Z590,Z590⟩,Z1380,Z2161,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z755,Z4090,Z755,Z755⟩,Z1496,Z2368,Z3517⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,(R Z1027 u5 5),Z1758,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z434,Z3954,Z434,Z434⟩,Z1202,Z1958,Z2869⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2235,Z3328⟩,⟨⟨(R u65 Z828 65),Z4109,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,(R u107 Z2415 107),Z3596⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3876,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1063 6),Z1838,Z2745⟩,⟨⟨Z469,Z3973,Z469,Z469⟩,Z1280,Z2011,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z668 70),Z4052,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1426,Z2309,Z3382⟩,⟨⟨Z866,Z4137,Z866,Z866⟩,(R u127 Z1567 127),(R Z2456 u64 64),Z3652⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3914,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R Z1875 u5 5),Z2767⟩,⟨⟨Z550,Z3998,Z550,Z550⟩,Z1322,(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),(R Z4071 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2341,Z3446⟩,⟨⟨Z929,(R Z4156 u115 115),Z929,Z929⟩,(R Z1613 u64 64),(R (R Z2565 u49 49) u58 58),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z4163,Z951,Z951⟩,(R u1 Z1647 1),(R Z2617 u49 49)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3921,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1124 7),Z1889,Z2782⟩,⟨⟨Z555,(R Z4003 u115 115),Z555,Z555⟩,Z1362,(R u121 Z2109 121),(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u71 Z726 71),Z4077,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2348,Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3801,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1000,Z1715,Z2663⟩,⟨⟨(R u65 Z405 65),Z3942,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,(R u6 Z1925 6),(R Z2832 u63 63)⟩,⟨⟨(R Z602 u5 5),Z4021,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,(R Z2168 u122 122),(R u128 Z3308 128)⟩,⟨⟨Z777,(R Z4096 u115 115),Z777,Z777⟩,Z1508,Z2379,Z3545⟩⟩,⟨⟨⟨Z188,Z3859,Z188,Z188⟩,Z1037,Z1799,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z448,Z3961,Z448,Z448⟩,(R u121 Z1246 121),(R u71 Z1988 71),(R Z2884 u64 64)⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,Z1410,Z2240,Z3339⟩,⟨⟨(R u65 Z837 65),(R Z4116 u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,(R u107 Z2421 107),Z3615⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),(R Z1849 u108 108),(R Z2752 u125 125)⟩,⟨⟨(R u107 Z504 107),Z3981,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1293 u25 25) u58 58),Z2025,Z3052⟩,⟨⟨(R u70 Z677 70),Z4058,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u25 25) u61 61),(R Z2327 u125 125),Z3390⟩,⟨⟨Z876,Z4143,Z876,Z876⟩,(R u127 Z1573 127),(R u128 Z2464 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,Z973,(R u65 Z1676 65),Z2650⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3925 u114 114),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R Z1900 u69 69),(R Z2800 u114 114)⟩,⟨⟨(R Z576 u108 108),Z4007,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1372 u123 123),Z2135,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2360,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,Z1724,Z2667⟩,⟨⟨Z417,Z3946,Z417,Z417⟩,Z1184,(R u70 Z1941 70),(R u127 Z2840 127)⟩,⟨⟨Z612,(R Z4026 u115 115),Z612,Z612⟩,Z1392,(R u107 Z2214 107),Z3318⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,Z1513,Z2384,Z3564⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3863,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,Z1820,Z2729⟩,⟨⟨Z454,(R Z3965 u114 114),Z454,Z454⟩,(R u121 Z1255 121),(R u71 Z1997 71),(R u128 Z2893 128)⟩,⟨⟨(R u6 Z648 6),Z4044,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2276,Z3353⟩,⟨⟨Z849,Z4120,Z849,Z849⟩,Z1539,(R u127 (R u107 Z2427 107) 127),Z3619⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),Z1854,Z2756⟩,⟨⟨(R u107 Z513 107),Z3986,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1307,Z2042,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z688 7),Z4063,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,Z2331,Z3420⟩,⟨⟨(R Z896 u114 114),(R Z4148 u114 114),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u127 Z1579 127),(R u121 Z2531 121),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,Z1687,Z2654⟩,⟨⟨Z368,Z3929,Z368,Z368⟩,(R u71 Z1153 71),Z1905,Z2806⟩,⟨⟨Z580,Z4011,Z580,Z580⟩,Z1376,(R (R Z2142 u41 41) u58 58),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z746,Z4086,Z746,Z746⟩,Z1492,Z2365,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,(R Z1744 u114 114),Z2693⟩,⟨⟨Z428,Z3950,Z428,Z428⟩,Z1194,(R u70 Z1950 70),(R Z2855 u115 115)⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,Z1402,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3323⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4106 u114 114),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1518,Z2412,Z3570⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3873,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1056 u69 69),Z1828,Z2738⟩,⟨⟨Z463,Z3969,Z463,Z463⟩,(R u121 Z1261 121),(R u71 Z2003 71),Z2908⟩,⟨⟨(R u70 Z661 70),Z4049,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R Z2300 u61 61),Z3376⟩,⟨⟨Z858,(R Z4134 u115 115),Z858,Z858⟩,(R u127 Z1564 127),Z2444,Z3632⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3910,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),Z1866,Z2764⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,(R Z1319 u122 122),(R u121 (R u107 Z2093 107) 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4068,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1471,Z2335,Z3437⟩,⟨⟨Z919,(R Z4153 u115 115),Z919,Z919⟩,(R Z1610 u64 64),Z2560,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3782,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z996,Z1701,Z2659⟩,⟨⟨(R u65 Z396 65),Z3934,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u6 Z1918 6),Z2813⟩,⟨⟨Z593,Z4017,Z593,Z593⟩,Z1381,(R (R Z2164 u108 108) u122 122),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z758,Z4091,Z758,Z758⟩,Z1497,Z2372,Z3519⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,Z1031,(R u107 Z1774 107),(R (R Z2697 u114 114) u115 115)⟩,⟨⟨Z437,Z3955,Z437,Z437⟩,Z1207,(R u7 Z1962 7),Z2878⟩,⟨⟨(R Z628 u69 69),Z4035,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1406,Z2236,Z3331⟩,⟨⟨(R u65 Z830 65),Z4110,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,(R u127 Z2416 127),Z3602⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3877,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1067 6),Z1841,(R Z2747 u125 125)⟩,⟨⟨Z472,Z3974,Z472,Z472⟩,Z1283,Z2016,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4054,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1427,Z2311,Z3384⟩,⟨⟨Z868,Z4138,Z868,Z868⟩,(R u127 Z1569 127),(R Z2458 u64 64),Z3653⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3915,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1881,Z2768⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,Z1351,(R u121 (R u107 Z2102 107) 121),(R u128 Z3198 128)⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2342,Z3454⟩,⟨⟨Z935,Z4158,Z935,Z935⟩,(R u128 Z1617 128),(R (R Z2566 u49 49) u58 58),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z4165,Z952,Z952⟩,(R (R Z1661 u41 41) u49 49),Z2647⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3922,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),Z1890,Z2783⟩,⟨⟨Z556,(R Z4004 u115 115),Z556,Z556⟩,Z1365,Z2117,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z727 71),Z4078,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,Z2356,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3803,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1001,Z1716,Z2664⟩,⟨⟨(R u65 Z408 65),Z3943,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1176,(R u70 Z1935 70),(R u127 Z2834 127)⟩,⟨⟨Z607,Z4023,Z607,Z607⟩,Z1389,(R (R Z2169 u108 108) u122 122),(R u128 Z3309 128)⟩,⟨⟨Z786,Z4097,Z786,Z786⟩,Z1509,Z2380,Z3546⟩⟩,⟨⟨⟨Z189,Z3860,Z189,Z189⟩,Z1039,Z1800,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z450,Z3962,Z450,Z450⟩,(R u121 Z1249 121),(R u71 Z1991 71),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z4041 u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,Z2241,Z3341⟩,⟨⟨Z840,(R Z4117 u115 115),Z840,Z840⟩,Z1535,(R u127 Z2422 127),Z3616⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3900,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),(R Z1850 u108 108),Z2753⟩,⟨⟨Z506,Z3982,Z506,Z506⟩,(R Z1295 u58 58),Z2028,(R u59 Z3061 59)⟩,⟨⟨(R u70 Z679 70),Z4059,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u25 25) u61 61),(R Z2328 u125 125),Z3412⟩,⟨⟨Z882,Z4144,Z882,Z882⟩,(R u127 Z1575 127),(R u128 Z2469 128),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,Z976,(R u65 Z1679 65),Z2651⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3926 u114 114),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R Z2801 u114 114)⟩,⟨⟨(R Z577 u108 108),Z4008,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1373 u123 123),(R (R Z2138 u41 41) u58 58),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z735,(R Z4083 u114 114),Z735,Z735⟩,Z1488,Z2361,Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1006,Z1730,Z2690⟩,⟨⟨Z421,Z3947,Z421,Z421⟩,Z1186,(R u70 Z1944 70),(R u127 Z2841 127)⟩,⟨⟨Z613,Z4027,Z613,Z613⟩,Z1393,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3319⟩,⟨⟨Z791,Z4102,Z791,Z791⟩,Z1514,Z2386,Z3566⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3864,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1048,Z1824,Z2730⟩,⟨⟨Z457,(R Z3966 u114 114),Z457,Z457⟩,(R u121 Z1257 121),(R u71 Z1999 71),(R u128 Z2896 128)⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2278,Z3372⟩,⟨⟨Z852,Z4121,Z852,Z852⟩,Z1540,Z2435,Z3620⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3907,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),Z1857,Z2758⟩,⟨⟨(R u107 Z516 107),Z3988,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1312,Z2043,Z3158⟩,⟨⟨(R u7 Z694 7),Z4064,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2332,Z3425⟩,⟨⟨Z898,(R Z4149 u114 114),Z898,Z898⟩,Z1581,(R u121 Z2532 121),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z986,Z1693,Z2656⟩,⟨⟨(R u1 Z370 1),Z3931,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u6 Z1909 6),Z2807⟩,⟨⟨Z583,Z4012,Z583,Z583⟩,Z1377,(R Z2143 u58 58),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z749,Z4087,Z749,Z749⟩,Z1493,Z2366,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1022,Z1746,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨Z431,Z3952,Z431,Z431⟩,Z1196,(R u70 Z1951 70),Z2859⟩,⟨⟨Z622,Z4032,Z622,Z622⟩,Z1403,(R (R u107 Z2222 107) u123 123),Z3325⟩,⟨⟨(R u65 Z821 65),(R Z4107 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R u107 Z2413 107),Z3589⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3874,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1057,Z1829,Z2739⟩,⟨⟨Z466,Z3971,Z466,Z466⟩,Z1263,(R u71 Z2004 71),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z664 70),Z4050,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R (R Z2301 u41 41) u61 61),Z3378⟩,⟨⟨Z860,Z4135,Z860,Z860⟩,Z1565,Z2450,Z3635⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3912,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z1869,Z2765⟩,⟨⟨Z548,Z3994,Z548,Z548⟩,(R Z1320 u122 122),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4069,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2336,Z3439⟩,⟨⟨Z925,(R Z4154 u115 115),Z925,Z925⟩,(R Z1611 u64 64),(R (R Z2562 u49 49) u58 58),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3783,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z997,Z1705,Z2660⟩,⟨⟨(R u65 Z399 65),Z3935,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1165,(R u6 Z1920 6),Z2818⟩,⟨⟨Z596,Z4018,Z596,Z596⟩,Z1383,(R Z2165 u108 108),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z760,Z4093,Z760,Z760⟩,Z1499,Z2374,Z3521⟩⟩,⟨⟨⟨Z163,Z3831,Z163,Z163⟩,Z1032,(R u107 Z1777 107),Z2700⟩,⟨⟨Z440,Z3956,Z440,Z440⟩,Z1210,(R u7 Z1967 7),(R Z2880 u64 64)⟩,⟨⟨(R Z630 u69 69),Z4036,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1407,Z2237,Z3333⟩,⟨⟨(R u65 Z832 65),Z4111,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1530,(R u127 Z2418 127),Z3610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3878,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),(R Z1846 u108 108),(R Z2748 u125 125)⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,Z1286,Z2019,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u70 Z673 70),Z4055,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R Z2323 u125 125),Z3385⟩,⟨⟨Z870,(R Z4140 u114 114),Z870,Z870⟩,(R u127 Z1570 127),(R Z2459 u64 64),Z3654⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3916,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1883,Z2770⟩,⟨⟨Z552,Z4000,Z552,Z552⟩,Z1354,(R u121 (R u107 Z2104 107) 121),(R u128 Z3199 128)⟩,⟨⟨(R u71 Z720 71),Z4073,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),Z2343,Z3456⟩,⟨⟨(R Z947 u115 115),Z4159,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u128 Z1626 128),(R Z2567 u58 58),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,Z963,(R u65 Z1670 65),Z2648⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3923,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),Z1892,Z2787⟩,⟨⟨Z574,Z4005,Z574,Z574⟩,(R Z1370 u123 123),Z2130,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2357,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,Z1720,Z2665⟩,⟨⟨(R u65 Z411 65),Z3944,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1178,(R u70 Z1938 70),Z2835⟩,⟨⟨Z609,Z4024,Z609,Z609⟩,Z1390,(R u107 Z2209 107),(R u128 Z3316 128)⟩,⟨⟨Z787,Z4098,Z787,Z787⟩,Z1510,Z2381,Z3550⟩⟩,⟨⟨⟨Z190,Z3861,Z190,Z190⟩,Z1041,Z1812,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z451,Z3963,Z451,Z451⟩,(R u121 Z1251 121),(R u71 Z1993 71),(R u128 Z2887 128)⟩,⟨⟨(R u6 Z638 6),(R Z4042 u115 115),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,Z2242,Z3351⟩,⟨⟨Z845,Z4118,Z845,Z845⟩,Z1536,(R u127 Z2424 127),Z3617⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3902,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),(R Z1851 u108 108),Z2754⟩,⟨⟨(R u107 Z507 107),Z3984,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1301,Z2033,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,(R (R Z1453 u25 25) u61 61),Z2329,Z3415⟩,⟨⟨(R Z894 u114 114),Z4145,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u127 Z1576 127),(R u128 Z2477 128),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,Z977,(R u65 Z1682 65),Z2652⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3927 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R Z1902 u69 69),(R Z2802 u114 114)⟩,⟨⟨(R Z578 u108 108),Z4009,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1374 u123 123),(R (R Z2140 u41 41) u58 58),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z739,(R Z4084 u115 115),Z739,Z739⟩,Z1490,Z2362,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1008,(R Z1742 u114 114),Z2691⟩,⟨⟨Z424,Z3948,Z424,Z424⟩,Z1190,(R u70 Z1946 70),(R u127 Z2846 127)⟩,⟨⟨Z616,Z4028,Z616,Z616⟩,Z1394,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3320⟩,⟨⟨Z792,Z4104,Z792,Z792⟩,Z1516,(R u107 Z2409 107),Z3568⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),Z1825,Z2732⟩,⟨⟨Z459,(R Z3967 u115 115),Z459,Z459⟩,(R u121 Z1258 121),(R u71 Z2000 71),(R u128 Z2900 128)⟩,⟨⟨(R u6 Z653 6),Z4046,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R (R Z2297 u41 41) u61 61),Z3373⟩,⟨⟨Z854,Z4132,Z854,Z854⟩,(R Z1560 u63 63),Z2440,Z3623⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3908,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),Z1860,Z2759⟩,⟨⟨(R u107 Z519 107),Z3990,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1317 u122 122),Z2049,Z3178⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,Z2333,Z3433⟩,⟨⟨Z907,(R Z4150 u114 114),Z907,Z907⟩,Z1587,(R (R Z2537 u114 114) u115 115),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3778,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z987,Z1696,Z2657⟩,⟨⟨(R u1 Z373 1),Z3932,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u6 Z1912 6),Z2810⟩,⟨⟨Z584,Z4015,Z584,Z584⟩,Z1378,Z2150,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,Z1494,Z2367,Z3512⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,(R Z1025 u5 5),Z1752,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z433,Z3953,Z433,Z433⟩,Z1200,Z1952,Z2862⟩,⟨⟨Z625,Z4033,Z625,Z625⟩,Z1404,Z2234,Z3327⟩,⟨⟨(R u65 Z824 65),Z4108,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u127 (R u107 Z2414 107) 127),Z3591⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3875,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1060 6),Z1835,Z2742⟩,⟨⟨Z468,Z3972,Z468,Z468⟩,Z1269,Z2005,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z667 70),Z4051,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1423,Z2306,Z3380⟩,⟨⟨Z863,Z4136,Z863,Z863⟩,Z1566,Z2453,Z3641⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3913,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R Z1874 u5 5),Z2766⟩,⟨⟨Z549,Z3997,Z549,Z549⟩,(R Z1321 u122 122),(R u121 Z2098 121),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4070 u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),Z2340,Z3441⟩,⟨⟨Z926,(R Z4155 u115 115),Z926,Z926⟩,(R Z1612 u64 64),(R (R Z2563 u49 49) u58 58),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3784,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,Z1707,Z2661⟩,⟨⟨(R u65 Z402 65),Z3936,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1168,(R u6 Z1921 6),Z2819⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,Z1386,(R (R Z2166 u108 108) u122 122),(R u128 Z3302 128)⟩,⟨⟨Z761,Z4094,Z761,Z761⟩,Z1500,Z2376,Z3522⟩⟩,⟨⟨⟨Z164,Z3832,Z164,Z164⟩,Z1034,(R u107 Z1783 107),Z2703⟩,⟨⟨Z442,Z3957,Z442,Z442⟩,Z1213,(R u7 Z1968 7),(R Z2881 u64 64)⟩,⟨⟨(R Z631 u69 69),Z4037,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1408,Z2238,Z3335⟩,⟨⟨(R u65 Z834 65),Z4114,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1531,(R u107 Z2419 107),Z3611⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3879,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1847 u108 108),(R Z2750 u125 125)⟩,⟨⟨(R Z500 u43 43),Z3976,(R Z500 u43 43),(R Z500 u43 43)⟩,(R (R Z1291 u25 25) u58 58),Z2022,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u70 Z674 70),(R Z4056 u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,(R Z2325 u125 125),Z3386⟩,⟨⟨Z872,(R Z4141 u115 115),Z872,Z872⟩,Z1571,(R Z2460 u64 64),Z3656⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3917,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),Z1884,Z2771⟩,⟨⟨Z553,(R Z4001 u114 114),Z553,Z553⟩,Z1356,(R u121 (R u107 Z2106 107) 121),(R u128 Z3200 128)⟩,⟨⟨(R u71 Z721 71),Z4074,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2345,Z3470⟩,⟨⟨(R Z949 u115 115),Z4160,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1634,(R u59 Z2599 59),Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
