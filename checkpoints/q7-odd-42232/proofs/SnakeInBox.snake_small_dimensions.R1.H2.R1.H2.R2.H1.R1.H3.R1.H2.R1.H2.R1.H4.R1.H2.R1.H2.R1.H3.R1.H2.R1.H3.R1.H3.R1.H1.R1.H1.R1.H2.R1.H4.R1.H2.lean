import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 125354526933016) (lf 17314136068) (lf 17314136068)) (lf 93696104730989123407855654) (lf 15369789635) (lf 8657969217)) (node (node (lf 12147925139) (lf 16644915306) (lf 12147925139) (lf 12147925139)) (lf 139101174472861) (lf 132506789404841) (lf 3506473)) (node (lf 125906229469349) (lf 15369543875) (lf 8855504637150434525356) (lf 3539297)) (node (lf 11879686309) (lf 16040714439) (lf 2056371) (lf 11275378728))) (node (node (node (lf 1613957) (lf 138549740404776) (lf 1613957) (lf 1613957)) (lf 31339772813353) (lf 107598678076773038304034852) (lf 3219847)) (node (lf 10330320810210796666888) (lf 140200686117039) (lf 13355938164705535475786) (lf 3424567)) (node (lf 100617059360931) (lf 12101532530700077023300) (lf 132507192058031) (lf 3506539)) (node (lf 35737416605737) (lf 1810643) (lf 141303956185273) (lf 16912449541))) (node (node (node (lf 368645) (lf 128655075131446) (lf 368645) (lf 368645)) (lf 136901614297241) (lf 108203214782563847118798886) (lf 3244301)) (node (lf 12819095703) (lf 96718788228421268288241696) (lf 62129722712141) (lf 3195205)) (node (lf 89464347826477860678582308) (lf 1663051) (lf 62129856946257) (lf 3473779)) (node (lf 3691421747) (lf 188024407769110) (lf 141304224653533) (lf 16107044871))) (node (node (node (lf 139273) (lf 131954818023496) (lf 139273) (lf 139273)) (lf 417835) (lf 62129454243941) (lf 3277079)) (node (lf 15235080355) (lf 9445602264933327044768) (lf 132507057873101) (lf 3408215)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 141303419314385) (lf 3359103)) (node (lf 93091568025196665124454420) (lf 14966964382) (lf 140204578824415) (lf 15301640209)))) (node (node (node (node (lf 1335443) (lf 16644243480) (lf 1335443) (lf 1335443)) (lf 93696104730988573316399126) (lf 15504007331) (lf 141304358969585)) (node (node (lf 6641530511650192507012) (lf 138554572243056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1135012671898681516) (lf 136905372803301) (lf 3457325)) (node (lf 8412526037914533249156) (lf 15369609413) (lf 1957999) (lf 3457381)) (node (lf 15906218149) (lf 5436448841) (lf 137454121795762) (lf 12214902838))) (node (node (node (lf 319495) (lf 109963242962996) (lf 319495) (lf 319495)) (lf 31339772715033) (lf 130307497681093) (lf 3293443)) (node (lf 10330428900450345582600) (lf 864796144030826654) (lf 131407546245291) (lf 3359035)) (node (lf 6715398561535624495238) (lf 12101532530700077006856) (lf 131407411994831) (lf 3309935)) (node (lf 11215908654132547092496) (lf 14832787605) (lf 17114833147) (lf 1187847))) (node (node (node (lf 1679517) (lf 139650191573046) (lf 1679517) (lf 1679517)) (lf 101716973658265) (lf 128108608643239) (lf 3162383)) (node (lf 1318945) (lf 106115691421881) (lf 59930565189677) (lf 3342663)) (node (lf 89464347826477860678565896) (lf 129206509461699) (lf 62129454063665) (lf 3309941)) (node (lf 12148170915) (lf 16711753881) (lf 1139548160517701820) (lf 17046757502))) (node (node (node (lf 1319057) (lf 126459138850916) (lf 1319057) (lf 1319057)) (lf 4362575917) (lf 62129454243881) (lf 3473689)) (node (lf 29140078370853) (lf 15235326147) (lf 130307900350637) (lf 3539287)) (node (lf 129204227498147) (lf 15906513101) (lf 9445818464107209818288) (lf 3473791)) (node (lf 103915996995733) (lf 193522637176912) (lf 1153061708313116862) (lf 16107044881)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 105015642841255) (lf 1876069) (lf 141304224751809)) (node (node (lf 100615985488019) (lf 139654889193596) (lf 100615985488019) (lf 100615985488019)) (lf 1564735) (lf 136905372803273) (lf 3375413)) (node (lf 56628540153895) (lf 1468229558448218118) (lf 69826438324327) (lf 3408231)) (node (lf 16040468655) (lf 132505178595533) (lf 1675407238955302964) (lf 15301640197))) (node (node (node (lf 1368199) (lf 131953475846196) (lf 1368199) (lf 1368199)) (lf 35737953443865) (lf 1062977070778040516) (lf 3449251)) (node (lf 12684894365) (lf 1144019320927797406) (lf 9224444023324234498218) (lf 3375425)) (node (lf 1384489) (lf 128107132035271) (lf 140203773452495) (lf 3441009)) (node (lf 106114751766697) (lf 1613973) (lf 2072701) (lf 12080021511))) (node (node (node (lf 1302663) (lf 128655746220096) (lf 1302663) (lf 1302663)) (lf 136902151184537) (lf 131407143526567) (lf 3293455)) (node (lf 106113677910169) (lf 141300197744817) (lf 62129722662989) (lf 3457353)) (node (lf 128104984289447) (lf 5436448843) (lf 111225898279995991998988336) (lf 3219847)) (node (lf 819754100241744018) (lf 1810525) (lf 14093889002893308969022) (lf 11275477032))) (node (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (lf 8389107757) (lf 57731139051561) (lf 3277089)) (node (lf 10773132750418941878276) (lf 8338874188302428700867) (lf 132507057823949) (lf 3490139)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 958563) (lf 1105925)) (node (lf 103915996881045) (lf 193522637078560) (lf 8658083965) (lf 16912449553)))) (node (node (node (node (lf 565253) (lf 126455112319016) (lf 565253) (lf 565253)) (lf 855785096552431766) (lf 107598678076773038304280612) (lf 1157564759124345024)) (node (lf 1253401) (lf 8523341879) (lf 9150666052578913616040) (lf 3506485)) (node (lf 127004935774371) (lf 927851487757353094) (lf 140203907735787) (lf 3539303)) (node (lf 12819226791) (lf 1080978823360086160) (lf 974951) (lf 16107044869))) (node (node (node (lf 6198790635083801870468) (lf 105565330604086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 136901614297269) (lf 1062977070777794724) (lf 3383707)) (node (lf 990895282853224596) (lf 70922862583857) (lf 9224444022773874507946) (lf 3506497)) (node (lf 57728185999399) (lf 15638012101) (lf 9372026984762097385646) (lf 3539313)) (node (lf 7084346957107568115856) (lf 22951804950) (lf 14020102025498287898684) (lf 13422362631))) (node (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 4228358187) (lf 1044962122311188646) (lf 3227925)) (node (lf 12013838499) (lf 7121298999747529801888) (lf 68726792429613) (lf 3195211)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 132507192107185) (lf 3441021)) (node (lf 93089501971846011145191444) (lf 16980353229) (lf 1720444884563640382) (lf 12215001142))) (node (node (node (lf 151736094466052) (lf 16644882534) (lf 151736094466052) (lf 151736094466052)) (lf 106115557138605) (lf 128108608659657) (lf 3375401)) (node (lf 125905692565667) (lf 1459221259950268420) (lf 139104127590605) (lf 3440993)) (node (lf 90673421238059478307651620) (lf 13893198023) (lf 811059) (lf 1089553)) (node (lf 846776247694688404) (lf 7181475939) (lf 8658083905) (lf 98966247473176))))) (node (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855638) (lf 15369789603) (lf 141304359002361)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 139100905971885) (lf 136904835915977) (lf 3522857)) (node (lf 125906229502117) (lf 13758963909) (lf 9298240007368015970476) (lf 3375461)) (node (lf 12685025453) (lf 16040845519) (lf 1859795) (lf 12080021509))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 31339772813337) (lf 130307766132963) (lf 3227907)) (node (lf 10330428900450345598996) (lf 140200686117023) (lf 13355938164705535475754) (lf 3473719)) (node (lf 127005338427555) (lf 12101424440460528091144) (lf 140203907735759) (lf 3342701)) (node (lf 62125695672361) (lf 1728709) (lf 17249018041) (lf 17046683653))) (node (node (node (lf 630789) (lf 131953610063926) (lf 630789) (lf 630789)) (lf 106115288703145) (lf 108203214755541699262988326) (lf 3260685)) (node (lf 14966579351) (lf 96718788228421268288176160) (lf 62129722712109) (lf 3260741)) (node (lf 89464347790445215167578120) (lf 7181279307) (lf 62129856946225) (lf 3506547)) (node (lf 434227) (lf 2040009) (lf 1153060609606910172) (lf 2031623))) (node (node (node (lf 270353) (lf 16644636744) (lf 270353) (lf 270353)) (lf 1414164371881738282) (lf 57731273498697) (lf 3375385)) (node (lf 12013887651) (lf 9445602263833815416992) (lf 132507057873069) (lf 3424599)) (node (lf 1400875) (lf 15906480331) (lf 9445818464107210014928) (lf 3383707)) (node (lf 93091568025198314593222676) (lf 17047478430) (lf 1153061709118554334) (lf 15435874321)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 101717107957927) (lf 15772442819) (lf 141304358969537)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 1135012671898681500) (lf 132506789388457) (lf 3178801)) (node (lf 8412526040113556504708) (lf 8412634141899923931268) (lf 62129856929895) (lf 3506533)) (node (lf 15906349229) (lf 62127843418185) (lf 8389566565) (lf 12885426181))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (lf 35737953542185) (lf 125909316706469) (lf 3326211)) (node (lf 10268893333) (lf 1144019871287656622) (lf 138004616011947) (lf 3391803)) (node (lf 8486285992611741450374) (lf 13490512069) (lf 131407411994799) (lf 3342703)) (node (lf 11216124835161333661712) (lf 14161584277) (lf 16980599019) (lf 1105937))) (node (node (node (lf 1679533) (lf 109964048269376) (lf 1679533) (lf 1679533)) (lf 136901614280873) (lf 131407277777095) (lf 3211535)) (node (lf 4362346521) (lf 106115691421873) (lf 68726792478797) (lf 3375433)) (node (lf 101716168335525) (lf 113263389532354) (lf 111225898279995991999184976) (lf 3252619)) (node (lf 12148170899) (lf 16644636824) (lf 1153060608667254972) (lf 10200743953))) (node (node (node (lf 1450129) (lf 128658162139236) (lf 1450129) (lf 1450129)) (lf 8389140541) (lf 57731273269289) (lf 3490073)) (node (lf 55528357437477) (lf 13624729795) (lf 139104127639757) (lf 3359067)) (node (lf 129204361715875) (lf 14832738501) (lf 9445818464106941382832) (lf 3506559)) (node (lf 99517816152213) (lf 193520221159456) (lf 1148555359906676926) (lf 16107315312)))) (node (node (node (node (lf 73733) (lf 105564391079976) (lf 73733) (lf 73733)) (lf 855785096552530086) (lf 59930162274341) (lf 141304224686273)) (node (lf 711652314142883974) (lf 4362592311) (lf 136905372803241) (lf 3391797)) (node (lf 1324087979945549830) (lf 127007083520195) (lf 1648379043718709350) (lf 3424615)) (node (lf 11745452199) (lf 132505178579145) (lf 8523800679) (lf 15435874309))) (node (node (node (lf 1630343) (lf 16644472884) (lf 1630343) (lf 1630343)) (lf 106115288719541) (lf 1062977070778040484) (lf 3482023)) (node (lf 14832378013) (lf 1581121) (lf 8781713157805590528170) (lf 3408193)) (node (lf 26940786663461) (lf 15638012103) (lf 140203773452463) (lf 3457393)) (node (lf 132503030833321) (lf 14832672917) (lf 14020102025498824900700) (lf 12214255623))) (node (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 136901614182553) (lf 131407143297191) (lf 3326223)) (node (lf 725166411895472272) (lf 141300197744801) (lf 62129722662957) (lf 3490121)) (node (lf 101716705222821) (lf 5167996997) (lf 111225898279995991730552880) (lf 3375485)) (node (lf 1482805) (lf 761933) (lf 1720445434923499582) (lf 12080021521))) (node (node (node (lf 945853788350218387) (lf 139653278580836) (lf 945853788350218387) (lf 945853788350218387)) (lf 68723839311925) (lf 62129453998121) (lf 3309861)) (node (lf 99517145063587) (lf 1613893) (lf 132507057823917) (lf 3318163)) (node (lf 7315267629) (lf 14027448519) (lf 958515) (lf 1089543)) (node (lf 846777897163571364) (lf 1585337443753263136) (lf 70927023841345) (lf 17046683665)))) (node (node (node (node (lf 1122437) (lf 128654135607336) (lf 1122437) (lf 1122437)) (lf 855784546461073558) (lf 107598382910851810972958756) (lf 3162371)) (node (lf 18143619768341) (lf 106115691372719) (lf 1925227) (lf 3522869)) (node (lf 100617059377319) (lf 1035941177416278150) (lf 132507192090799) (lf 3359083)) (node (lf 16040452263) (lf 1080978823225868432) (lf 7986798647) (lf 16107217008))) (node (node (node (lf 7379382255801213173892) (lf 109963377180726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106115288719529) (lf 1892455) (lf 3178761)) (node (lf 10805829783) (lf 35738221944865) (lf 1941613) (lf 3522881)) (node (lf 57727649128485) (lf 13490495625) (lf 1974385) (lf 3359091)) (node (lf 8855234388183685070992) (lf 22952198166) (lf 14020088509751603462204) (lf 15301640199))) (node (node (node (lf 1695919) (lf 125357748158536) (lf 1695919) (lf 1695919)) (lf 516157) (lf 1071984270166769830) (lf 3277077)) (node (lf 15235063971) (lf 9445602264933595545776) (lf 110016382146554406048989228) (lf 3244363)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 132507192074417) (lf 3473789)) (node (lf 93091568025198314593337380) (lf 16980353181) (lf 141304358985967) (lf 12885426193))) (node (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 106115557138589) (lf 128108608659625) (lf 3408169)) (node (lf 125906229436579) (lf 13490495683) (lf 139104127590573) (lf 3473761)) (node (lf 11611234469) (lf 14966972619) (lf 1666396741098553394) (lf 10200743941)) (node (lf 846777897163456660) (lf 7181492323) (lf 8658067569) (lf 100065759117336))))) (node (node (node (node (node (lf 1335431) (lf 128653061865496) (lf 1335431) (lf 1335431)) (lf 93696104703966975552176150) (lf 15772475619) (lf 141304359002353)) (node (node (lf 12147957909) (lf 139653681234026) (lf 12147957909) (lf 12147957909)) (lf 139100905971869) (lf 136904835915945) (lf 3195179)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 9298226494919463764140) (lf 3391845)) (node (lf 15906250925) (lf 8781650092566125297862) (lf 1859763) (lf 12080685108))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (lf 35737953558569) (lf 128108474425541) (lf 3252619)) (node (lf 10330428896601853558792) (lf 140200551833775) (lf 138004750246123) (lf 3506487)) (node (lf 127005875298467) (lf 12101532526851584983048) (lf 140203907735727) (lf 3211631)) (node (lf 62126769446957) (lf 1728661) (lf 16712016057) (lf 17046741118))) (node (node (node (lf 1207006484530069508) (lf 16644489270) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 106115288703129) (lf 108203214782563847118569510) (lf 3293453)) (node (lf 14966841503) (lf 96718788228421268019740704) (lf 68726792478821) (lf 3342661)) (node (lf 89464347826474012186542088) (lf 181426532745291) (lf 70926084202545) (lf 3539315)) (node (lf 450611) (lf 1646745) (lf 1153060609606910140) (lf 16912449543))) (node (node (node (lf 401425) (lf 138551887888456) (lf 401425) (lf 401425)) (lf 1548349) (lf 57731273498665) (lf 3408153)) (node (lf 8338730055520019054755) (lf 13356277955) (lf 139104127639781) (lf 3473751)) (node (lf 7181017131) (lf 14027432133) (lf 9445818464107210014896) (lf 3408255)) (node (lf 101716973740197) (lf 8657805393) (lf 1153061709118554302) (lf 15436226662)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 105015777091751) (lf 15772442787) (lf 141304358904001)) (node (node (lf 3691192343) (lf 16913465468) (lf 3691192343) (lf 3691192343)) (lf 1135012671898615964) (lf 136904835899593) (lf 3211569)) (node (lf 8412526040113757855876) (lf 1630279) (lf 69826572574827) (lf 3539301)) (node (lf 11879702695) (lf 7583965261) (lf 8389566517) (lf 13422362629))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 35737953542169) (lf 130307766132901) (lf 3350935)) (node (lf 10268893321) (lf 1144019871287656606) (lf 131407411765419) (lf 3440955)) (node (lf 8486322024707362447494) (lf 128106595147973) (lf 140203773485263) (lf 3375473)) (node (lf 132503030849705) (lf 1810629) (lf 17114816747) (lf 10200743943))) (node (node (node (lf 918828892453732484) (lf 125357211287616) (lf 918828892453732484) (lf 918828892453732484)) (lf 136901614280857) (lf 131407277777063) (lf 3244303)) (node (lf 1297071879269580816) (lf 141300197744829) (lf 68726792478765) (lf 3408201)) (node (lf 128104447402149) (lf 128656686547147) (lf 111225898279995991999184944) (lf 3449251)) (node (lf 12282388643) (lf 761931) (lf 2089087) (lf 10201735192))) (node (node (node (lf 1712273) (lf 131956697071716) (lf 1712273) (lf 1712273)) (lf 4094074925) (lf 62129454227529) (lf 3522841)) (node (lf 55528894308389) (lf 14161600707) (lf 139104127639725) (lf 3391835)) (node (lf 95669055742114) (lf 15906480325) (lf 9445818463007429755056) (lf 3539327)) (node (lf 103916265447589) (lf 193522637176864) (lf 2105473) (lf 2031633)))) (node (node (node (node (lf 172037) (lf 109962437656616) (lf 172037) (lf 172037)) (lf 855785096552530070) (lf 64328208785445) (lf 141303956250817)) (node (lf 819738705199775878) (lf 8523358271) (lf 136904835670185) (lf 3424565)) (node (lf 1324114368224616454) (lf 127007486189767) (lf 1648386740367253606) (lf 3457383)) (node (lf 12819226795) (lf 941365585509941392) (lf 1040503) (lf 15436128358))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 101717107974313) (lf 1044961022799544484) (lf 3514795)) (node (lf 12684861589) (lf 35738356260897) (lf 9224444023324234301610) (lf 3440961)) (node (lf 26940786663433) (lf 13490512009) (lf 8855513644349823500462) (lf 3482023)) (node (lf 132504104607917) (lf 120960373522580) (lf 14020102025498824900668) (lf 12214919222))) (node (node (node (lf 1695879) (lf 16644571200) (lf 1695879) (lf 1695879)) (lf 7084382990303170461848) (lf 1071984270166999238) (lf 3178773)) (node (lf 11208532131) (lf 106115557171377) (lf 68727060930605) (lf 3539273)) (node (lf 128104984289445) (lf 7315497035) (lf 111225898279994892218925104) (lf 3391869)) (node (lf 64325524299813) (lf 1024093) (lf 1720445434923434046) (lf 12080783412))) (node (node (node (lf 1220629) (lf 128658296356966) (lf 1220629) (lf 1220629)) (lf 68723839311917) (lf 132506789404901) (lf 3211559)) (node (lf 125905424130211) (lf 55530505183301) (lf 139104396091597) (lf 3375457)) (node (lf 4094009381) (lf 14966989007) (lf 974947) (lf 139269)) (node (lf 846777897163571348) (lf 1859683) (lf 8658083953) (lf 17046839422)))) (node (node (node (node (lf 1220741) (lf 131952670539816) (lf 1220741) (lf 1220741)) (lf 1515577) (lf 107598678058756990325784612) (lf 3187075)) (node (lf 31338296188951) (lf 106115691372703) (lf 61030211084363) (lf 3359031)) (node (lf 127005338443943) (lf 1646665) (lf 140203907735783) (lf 3391851)) (node (lf 16040583343) (lf 1728707) (lf 974903) (lf 2031621))) (node (node (node (lf 368657) (lf 125356540198966) (lf 368657) (lf 368657)) (lf 136902151184567) (lf 61029808136231) (lf 3178765)) (node (lf 12819112095) (lf 96716463925156082222497824) (lf 62129722712165) (lf 3547567)) (node (lf 57727649128457) (lf 15638077641) (lf 62129856946281) (lf 3391859)) (node (lf 8855301943827497320592) (lf 188024407769110) (lf 141304224768189) (lf 15435874311))) (node (node (node (lf 927837191354318982) (lf 126457259802696) (lf 927837191354318982) (lf 927837191354318982)) (lf 499763) (lf 1071983720075411622) (lf 3162391)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 132507057873125) (lf 3342667)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 141303419363505) (lf 3506557)) (node (lf 93091568025198314593337364) (lf 138553297830044) (lf 141304358985919) (lf 13422362641))) (node (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472885) (lf 136905372803303) (lf 3424553)) (node (lf 99517413531813) (lf 125907571876035) (lf 9298240007368016167116) (lf 3490145)) (node (lf 12684992683) (lf 16040714443) (lf 2056419) (lf 10201636888)) (node (lf 1499191) (lf 15504023779) (lf 70926889525313) (lf 105563317338136))))) (node (node (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (lf 93696104730989123407757334) (lf 15504007363) (lf 141304359002305)) (node (node (lf 12147990677) (lf 16644964464) (lf 12147990677) (lf 12147990677)) (lf 864795044384964764) (lf 128108608430249) (lf 3244331)) (node (lf 8412490009117514285188) (lf 15369576645) (lf 9298240007367613317292) (lf 3424613)) (node (lf 12684992677) (lf 1712209) (lf 1728691) (lf 12214255621))) (node (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (lf 35737953558553) (lf 128108474425509) (lf 3260675)) (node (lf 10330428900450345598984) (lf 140200551833759) (lf 131407546245323) (lf 3522871)) (node (lf 127005875364007) (lf 12101532530700077023240) (lf 140203773485287) (lf 3285391)) (node (lf 62126769446953) (lf 14832787653) (lf 140754200363192) (lf 139271))) (node (node (node (lf 1417373) (lf 138550679928886) (lf 1417373) (lf 1417373)) (lf 136902151184565) (lf 108203214782563297027211302) (lf 3326221)) (node (lf 999903581619609750) (lf 96718788228420168508112928) (lf 59930565189709) (lf 3227975)) (node (lf 89464347826477860678582280) (lf 113813212455107) (lf 62129722499121) (lf 3277173)) (node (lf 12282405043) (lf 2039961) (lf 1153060609606779068) (lf 17046683655))) (node (node (node (lf 663569) (lf 139651399532616) (lf 663569) (lf 663569)) (lf 4362575925) (lf 62129454243913) (lf 3424537)) (node (lf 1351717) (lf 13624713411) (lf 130307900350669) (lf 3490135)) (node (lf 163834346438699) (lf 14832771277) (lf 8892402629997261095088) (lf 3441023)) (node (lf 101716973740181) (lf 8657805345) (lf 1153061709118423230) (lf 15704342545)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 101717107859607) (lf 8634112179769926238370) (lf 141304224751857)) (node (node (lf 1252030384833748998) (lf 17047683198) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 1135011022027194524) (lf 136904835899561) (lf 3244337)) (node (lf 1368103) (lf 6912811079) (lf 69826572574823) (lf 3359079)) (node (lf 12819243183) (lf 7583965257) (lf 7852564533) (lf 13422862408))) (node (node (node (lf 1237127) (lf 128654940913716) (lf 1237127) (lf 1237127)) (lf 31339638497305) (lf 130307497435301) (lf 3416479)) (node (lf 10805813397) (lf 1144019871287591070) (lf 9224444023324234498250) (lf 3350935)) (node (lf 8486322024707295297670) (lf 14027399367) (lf 140203773485231) (lf 3408241)) (node (lf 132504104607919) (lf 1810581) (lf 139654890217706) (lf 11274616839))) (node (node (node (lf 18119524358) (lf 126456722931776) (lf 18119524358) (lf 18119524358)) (lf 136902151184553) (lf 128108608413863) (lf 3260687)) (node (lf 106113677910173) (lf 106115691389089) (lf 68727060930661) (lf 3424585)) (node (lf 101716705222823) (lf 1679437) (lf 111225344864161882050265136) (lf 3187075)) (node (lf 12282388627) (lf 23220420682) (lf 1720445434923499630) (lf 11274616849))) (node (node (node (lf 10134659219) (lf 16644866148) (lf 10134659219) (lf 10134659219)) (lf 8389107765) (lf 62129454227497) (lf 3178785)) (node (lf 55528894341157) (lf 14161633475) (lf 139104396091621) (lf 3440987)) (node (lf 1417261) (lf 15906611405) (lf 974965) (lf 57349)) (node (lf 103916265447573) (lf 1585337443753263136) (lf 70927023841393) (lf 2031761)))) (node (node (node (node (lf 303109) (lf 125355600674856) (lf 303109) (lf 303109)) (lf 828762948696850582) (lf 107598678076773038304280644) (lf 1157564759124410608)) (node (lf 819742003801809030) (lf 69823350956087) (lf 8855486620552901755048) (lf 3473717)) (node (lf 1324114369164140550) (lf 127007486173379) (lf 132507192090855) (lf 3506535)) (node (lf 16040452267) (lf 1080978823360118928) (lf 8523800631) (lf 15704342533))) (node (node (node (lf 79791760605864921497911300) (lf 139650057355316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101717107974297) (lf 1062975421309026468) (lf 3547567)) (node (lf 14832607389) (lf 35738356162593) (lf 9224435015574619766954) (lf 3473729)) (node (lf 57727649128487) (lf 14027399365) (lf 9372026984762365821102) (lf 3506545)) (node (lf 132504104607913) (lf 22952198214) (lf 14020102025498824769596) (lf 12885426183))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 9150449853405433495704) (lf 1071984270166999206) (lf 3195157)) (node (lf 11476967587) (lf 141300197728433) (lf 68726792429645) (lf 3162443)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 141303419363565) (lf 3416479)) (node (lf 64324987297813) (lf 8389369933) (lf 14093889002893308969022) (lf 12214255633))) (node (node (node (lf 151734215417860) (lf 131956831289446) (lf 151734215417860) (lf 151734215417860)) (lf 68723570810925) (lf 136904835916005) (lf 3227943)) (node (lf 99517413499043) (lf 1459208065542299652) (lf 139104396091565) (lf 3408225)) (node (lf 7315365933) (lf 16040730831) (lf 974899) (lf 1187845)) (node (lf 828761849185206420) (lf 6913040483) (lf 70927023743041) (lf 92369177608216)))) (node (node (node (node (lf 1351813) (lf 16644374568) (lf 1351813) (lf 1351813)) (lf 35737953558581) (lf 107598678076771388835266596) (lf 3195139)) (node (lf 84626873552489231146975240) (lf 140200686117047) (lf 61030076801099) (lf 3408183)) (node (lf 127005875314855) (lf 44535120453701) (lf 132507192058063) (lf 3441003)) (node (lf 1450033) (lf 1728659) (lf 17249018089) (lf 2031749))) (node (node (node (lf 630801) (lf 126456051843126) (lf 630801) (lf 630801)) (lf 136901614297257) (lf 108203214782563847118798918) (lf 3195149)) (node (lf 14966595743) (lf 96718788228421268288241712) (lf 68727060930667) (lf 3178821)) (node (lf 89462576903014139050622984) (lf 8560226109437932765320) (lf 70926084202605) (lf 3424627)) (node (lf 1466419) (lf 188024407769110) (lf 139105067180221) (lf 15704342535))) (node (node (node (lf 1187857) (lf 128656283091016) (lf 1187857) (lf 1187857)) (lf 499755) (lf 1908841) (lf 3211543)) (node (lf 12013854883) (lf 9445602264933595480224) (lf 139104396091627) (lf 3359063)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 132507057856689) (lf 3539325)) (node (lf 93091568007182266614972436) (lf 17047478478) (lf 141304358887647) (lf 13422960712))) (node (node (node (lf 10537312403) (lf 131957099724906) (lf 10537312403) (lf 10537312403)) (lf 139101174472877) (lf 132506789404873) (lf 3457321)) (node (lf 125905692598437) (lf 13758931139) (lf 9298240007368016167084) (lf 3514795)) (node (lf 15906218155) (lf 14966972615) (lf 2056403) (lf 11274616837)) (node (lf 34638307581975) (lf 15772459235) (lf 8658067521) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21bc43c8461110d 0x225608f84589127 0x13a44bc6310eb1 0x1d4432548998c96) (w 0x10fa44dc04f0c3e 0x9cc2da489d8b32 0x1742450c4cf113f 0x2252451c5970532)) (q (w 0x13ac02648a58b0a 0x1d8c34e44ed89da 0x186c3a7863c914f 0x2454c001008a) (w 0x18fa30dc61d0c36 0x18fe022861d8c42 0x12e40c583630099 0x123c08248ab8962))) (q (q (w 0x2456c4370862 0x1622457c6210c3e 0x23410148b1880a 0x1c2631987089167) (w 0x1c5244dc89b0001 0x22d635187158e6a 0x22de29186050bc5 0x170a45cc4030b11)) (q (w 0x1d8c33c48bb86c6 0x17cc2da48bd8e1e 0x178a45fc58d04e6 0x67402e48c18c12) (w 0x1c6e3b1871a9187 0x23161fc84bd0945 0x132461c3811185 0x10d4219836d09e6)))) (q (q (q (w 0x1b5c3a786be918f 0x22ee1b088ba8daf 0xf741b0836f096d 0xfdc20c4361816e) (w 0x23263b1870e87bb 0x232e0e1826f03b5 0x23360e38239042d 0x19dc312864d009d)) (q (w 0x1dbc467c1170c4b 0x23343ce48d18eea 0x1a44469c1d90f06 0xc9246ac017002a) (w 0xf0c46bc78d061e 0x1a4c31786cd11b3 0x1e74466878303b2 0x4dc046878711a2))) (q (q (w 0x6400b80150026 0x984087809d0116 0x1d2c363413784be 0x18542d3464d8c9a) (w 0x1d343b346c7848e 0x233a46dc6e311a3 0x233e3ba876f011a 0x19ec317869311a5)) (q (w 0x5c00a80130292 0x97c130809d0116 0xf0c3ce425f8f0e 0x44412f846b0f1a) (w 0x4de0878137119e 0xc9412fc6350da5 0x233e12f868084c3 0x1e8411e861105c5))))) (q (q (q (q (w 0x99415d826f0f16 0x1e2a15dc19f0192 0xa4415b8219047a 0x237630385c291a7) (w 0x86414e829b00b9 0x237e3bb8771047a 0x98c470c6390d51 0x1e0c0e182bb11aa)) (q (w 0x43c3c388d3119a 0x171427d81ba8577 0x16c17185810912 0x237c30882170b4e) (w 0x1e2c3d08791047a 0x994133826f0b1e 0x540e181d903be 0x23343c18777002e))) (q (q (w 0x7642b981e291a7 0x18bc34988d283b3 0x1e7415d81490cf6 0x5c009808d0f0e) (w 0x43c04e80c90116 0x169a0f1c1370262 0x235630882bb847a 0x1e8233bc74b0ced)) (q (w 0x169c131861104de 0x70c11e82190522 0x1e2a46fc8cd0f06 0x18e435488df0196) (w 0x43c06488d30d22 0x117c04687870f3a 0x22c098813703c6 0xfdc20e4137813a)))) (q (q (q (w 0x1aa61ea85b683c7 0x1d82469c74d0e61 0x1c2434b48df8ec6 0x239646f86ca91c7) (w 0x1a6a473c27f0099 0x1894089469b8c6e 0x4dc04687750ede 0x4de28484568227)) (q (w 0x852312c1b705c5 0x1c42474c1c70466 0x91c2d348eb8c5e 0x802477c60b11db) (w 0x237c34848f1838a 0xff423b845491e7 0x1d563ab875491eb 0x179247bc3d90b85))) (q (q (w 0x93c2d348f98a3a 0x182c47ec48511f7 0x240627d804c91ff 0x15ec34887630e75) (w 0x2416319867e9207 0x852483c26b0b6d 0x1102484c1c70472 0x47c3c9490b8e2a)) (q (w 0x2436192877f061e 0x1dfa487c1450efd 0x8cc16e4911827e 0x1d842e9491384fa) (w 0x11f409549158c72 0x9fc0c681510376 0x184416e82e10b4e 0x1aa248bc7770ee2)))))) (q (q (q (q (q (w 0x54448849198bda 0xb842d3819f02a3 0x18c433d87591232 0x77c34986950c5e) (w 0x245c3d0858d04de 0x8643c181bf039a 0x1e7411e8909042a 0x1e1c00b80150026)) (q (w 0x122408349118f16 0x3540a681810376 0x71c46681f305c6 0x169c3bb801104fa) (w 0x1e6248bc23d0c22 0x5142fa877f0926 0x18bc3b0867b0ba6 0x4c34886930c72))) (q (q (w 0xca248dc45f002e 0x1e641c78145119e 0x123c244878d0efe 0x77c2c787910786) (w 0x245c3c181c31236 0x4c30885a708be 0x8f400c8017002a 0x133c23083dc922f)) (q (w 0x47c08087930f22 0xf0c3c6491b802e 0x1dfc0a28473123b 0x71c46681f31236) (w 0x5c00988cb0f06 0xd1c1ce82f09237 0x134007840705fe 0x40c04080870256)))) (q (q (q (w 0x7d40f980fb0202 0x1e4418681c7119a 0x16342c583b70f06 0x185416687991236) (w 0xa6c14e805d0022 0x1e8c2ca87770ee2 0x1e4a48dc23d053e 0x1dfc192830f11fa)) (q (w 0x117c1e181450f1a 0x6400b80130b4e 0x1b2c38186e31236 0x18e431886790d22) (w 0x17c42e987610ece 0x1e7411e89170f42 0xa7c14d87a30b2a 0x1e1c06489110522))) (q (q (w 0x44c04680cb0f16 0xb02089c08b013a 0x1d8c358491184ce 0x111a48dc69d122f) (w 0x1bfc33544478a22 0x247e27b804c8cd7 0x1a4a382c7570e09 0x125448749218eae)) (q (w 0x243e00b801308be 0x172491c3d507d9 0x163435449258332 0x7644908664924f) (w 0x5c00a80130152 0x24ae46f86f49253 0x14c42f1492d8b9e 0x24c6382867a925f))))) (q (q (q (q (w 0x1e82499c5950ba5 0x24cc3d1860304d6 0x1e8a49ac5ed0582 0x24d43c5860b1266) (w 0x17e449949358bda 0x198c31c8761126f 0x24e600980150152 0x8e42e383af03e9)) (q (w 0x1e843c185a9038e 0x24ee132826b04ce 0x243c0a2890d0f19 0x8e408785a708be) (w 0x6400b8013119a 0x243e08f8456921b 0x1e4424485f50f31 0x9740ef85a70b1e))) (q (q (w 0x24e43c5823d1266 0x19943178693002e 0x24d448687831252 0x1d8433386310d6a) (w 0x19fc36886630c72 0x5405486690c66 0x5442d3425d8026 0xb6c10c819f021e)) (q (w 0x24ec3c5823d053e 0x24a4132825d0f46 0x1b4449a890d0f06 0x18cc3b086b50cfe) (w 0x199c33486390c62 0x5400980a90cc6 0x11842204151802e 0x1e443cc83f70a1e)))) (q (q (q (w 0x7cc3d081010c1e 0x248a12ec26504d6 0x1d8431c86f50bda 0x98c34281668c67) (w 0x192c2bc83fb0c42 0xfc42a4804f0882 0x1e8430787990a1e 0x1c4c12e82c30c66)) (q (w 0x18c435886f50d56 0x1d943b386390c5e 0x1043ba876f0ec2 0x71c2f68595043a) (w 0x47c3c9810f0f06 0x1e0c3bf88cd0ba6 0x16540a8822d0462 0xe3c48e40418bda))) (q (q (w 0x1d8431c86f507e2 0x1e2c30a87990ba6 0x1062ca85ed0082 0x143c19288e50ba1) (w 0x1e343cc830f0bee 0x1e4c22f84950926 0x1dfc466811f0b4e 0x4c11682310f06)) (q (w 0x9762ca821d0032 0x23f424a88d70f25 0xb0e22f80190026 0x152600c801311b1) (w 0x106e20d85710841 0x1e443cc83290a8e 0x120c23b847d0f1a 0x1dfc0a185490f26))))))) (q (q (q (q (q (q (w 0x43c2d3845f0586 0x6400b8013119a 0x108638186cb0cf2 0x8bc3bf82c30b4d) (w 0x87436584210f06 0x10861fb84428587 0x1e4c3c68791061e 0x43c08f8495091e)) (q (w 0x17c4499454788be 0x3540f9827d0f42 0x15263b8843b0256 0x11f43cc85f51265) (w 0x169c2a385490f26 0x71c46689090536 0x10fa2a4c5950116 0xc3c287862187ee))) (q (q (w 0x1e4c3c687990f22 0x117c24a8493091e 0x1dfc2ca85a711fa 0x1d842a48783045e) (w 0x1e2c16186390e1e 0x54410e804104ba 0x22c089808d0f0e 0x97637a89228083)) (q (w 0x1e342a4c30f076d 0x97431c86df0786 0x233408f87930b32 0x8b411887830efe) (w 0x182c301878b0f42 0x1c5a12ec1510bda 0x1e342a3830f04c2 0x1e4c22f84950b32)))) (q (q (q (w 0x1dfc466811f0b4e 0x4c11682310f06 0x1e4a130c21d0032 0x12142a3c5470b32) (w 0x1c3c11785a70efe 0x242410c86390f06 0x9843c5829f0586 0x87402087a304ba)) (q (w 0x1e1c089808b02a2 0x96c4944041811a 0x225c34a4151845a 0x9bc0f0891904bb) (w 0x5430887a10b1a 0x1c3c2a34261802e 0xb0c3bf8639023e 0x96c2d38929045e))) (q (q (w 0x85410c81bf04c2 0x1e0c0a8878b047a 0x22c02082911212 0x106089808d0f0e) (w 0x247a089c29f11d1 0xc1c218415189ea 0x6400b81e284c3 0x106020879c83c7)) (q (w 0x1a0a161c74d0cf9 0x9f42e345478c6e 0x18c6278804c8c5f 0x1b2a319c3d507d1) (w 0xfc2325c70f0ec6 0x18b43294665871e 0x90c312462d809e 0x19743a7866e8c4b))))) (q (q (q (q (w 0x19761ff85888ca7 0x522334c30f087d 0x1d8c36f466f834e 0x1041e3877a8cf3) (w 0x19fe3a686e28cfb 0x24cc341c8db076d 0x165c14b85d28d0b 0x19f633e879c8d27)) (q (w 0x110a371c5191181 0x1d4a46bc6390e1e 0x43c10b48d991be 0x246612685a6921b) (w 0x24ca48ec1870099 0x147422b491f8532 0x24d6087845c9253 0x582368c7350da1))) (q (q (w 0x6dc16d49398362 0x24f608781449277 0x115249fc51d08a9 0x9f40fa4941862a) (w 0x118c23288149287 0x21742388818928b 0x11c440e4945928a 0xd4054494790c2)) (q (w 0xa042e34949845e 0x25361fe84349297 0x21ca4a3c94710d9 0x15aa4a7c86708e2) (w 0x11b440b49518a42 0x11bc42d495388e6 0x251e4a38953102a 0x178c2f382a31185)))) (q (q (q (w 0x22ee45d834a92a7 0x48e290812308ad 0x25561b483650861 0x57a473c28111cd) (w 0x256611d8957823e 0x171c2e283db02a1 0x239c27a88f692b7 0xa2247bc61312b6)) (q (w 0x1752144c28b008e 0x1062145c5f7052a 0xd0c454495d91c6 0x5944b0c3cf12bf) (w 0x1944379872892c7 0x112328c04f0a26 0x17c44d463d8c7a 0x80a02fc7a90eee))) (q (q (w 0x2341de47298382 0x19d43a8861e8eef 0x234c333461f8002 0x234e0e2857a8f53) (w 0x29c34e87630cc5 0x11f430785a68d3b 0x259e26285b492cb 0xf444b4c2f30769)) (q (w 0x25b611982e292d7 0x15524b7c5110881 0x152a4b8c601071e 0x71c0f94973871e) (w 0x225c38349758472 0x25de0e28202912f 0xe3c4bcc5fb0aa9 0x25f6149820092f7)))))) (q (q (q (q (q (w 0x14344bfc5950b9d 0x260e288843e9303 0x174a31bc6370d75 0x32c33246bb852a) (w 0x261609284588ccb 0x16ca4c3c12508b9 0x92c2d3498987aa 0x263611f82169317)) (q (w 0x173a4c7c5f90d25 0x8fc4ab49918a1a 0x26560d3854c9327 0x51a4cbc08d0775) (w 0x16744cb4999834e 0x1b843ab873c932f 0x267637f86a49337 0x18d439b499f8dce))) (q (q (w 0x5b425c463592e2 0x268e20284ae9343 0x1c4a4d2c2990bb1 0x269e3b387138e9a) (w 0x1d9c350c74d0d41 0x1a4c4d5c2011353 0x1cf24d6c5f7052e 0x4442bd844111d6)) (q (w 0x26be1c783e891d7 0xfb24d8c1110881 0x193402749b38196 0x26d6099854c8c9b) (w 0x26de2c780ed07b9 0x26e614885090bc9 0x179231ac6350df9 0x70c0ed49bb8522)))) (q (q (q (w 0x26fe1fd843e937b 0x16dc4e0c7550ded 0x151c0a449c387da 0x18e43b086ba938b) (w 0x1d8c39646398ea6 0x152c3b0c761138f 0x272e28785ce9393 0x16da4e6c6790de9)) (q (w 0x27341f649cf84de 0x274e065899713a3 0x2756218844b05e1 0x1bf24ebc4bf0b65) (w 0x11d421846fd8dfe 0x276e1fc841893b3 0xa5c4eec99f0405 0x277e0468227132e))) (q (q (w 0xc3c4f0c6830b9d 0x12f44ed49e38a1e 0x279e14a85d093cb 0xff4080847b0869) (w 0x183c244856c93d3 0x27ae277806d00d6 0x178a4f6c7350e65 0x16342db49ef8b52)) (q (w 0x11dc22b49f184e6 0x27d628484ae93e7 0x1cfa4fbc9a70b9d 0x23462bd85cf11a2) (w 0x16224fcc9ed0d6d 0x1c5437249fb83a2 0x27fe1db843f13fb 0x2806302851d13dd))))) (q (q (q (q (w 0xff4501c1c70b11 0x281e38a843e940b 0x1b3a353c6bd0d4d 0x267436946cf8e9a) (w 0x267650387688da7 0x1c1a333c74d0ccd 0x225c20c47078e9a 0x162c2fd846d0b66)) (q (w 0x282629385e2940f 0x16ca505c1a70aa9 0x7044594a0d898a 0x28463ac85ba941f) (w 0xeda509c60313dd 0x16644ff4a1593fa 0x193c393866093ff 0xeda50bc04f011e))) (q (q (w 0x54250cc57b1336 0x76a50dc01d016a 0x1d3c3244a1d91c6 0x234c4cd89968c93) (w 0x21d2469c59d0e9f 0x27ea4cdc3f707f2 0x26da4fdc00b001a 0x10e250ec0ed143a)) (q (w 0xc44924a1f8912 0x1cf639e857a924b 0x25f2510c4931315 0x288e112897d838a) (w 0x27c2512c27d0551 0xda41ca4a278bfe 0x28ae01084349453 0x152a516c26b10a1)))) (q (q (q (w 0xe3c2858467097e 0xf6c1ec804c945f 0xdcc1c085669463 0x32c05145678632) (w 0x26764ce85d08147 0x228a4c2c4091309 0x245c36f49c99392 0x32c4cb82c10dbf)) (q (w 0x15c1554917844e 0x27743bb42ab855a 0xab62b9856f011a 0x277602480470a01) (w 0x2122519c59510f9 0x20e251ac59d0b2a 0x228c2e88a37852a 0x28ee23789949473))) (q (q (w 0x110251ec11f0425 0x28fe1fb85930a1e 0x13f627e804b09fd 0x1cba279c4f30c61) (w 0x18c62da84ff8eaa 0x271c3874a418a9a 0x169a4e3c54b0e1f 0x198c0534a43891e)) (q (w 0x291e28885ce948b 0x16d2524c10f0409 0x236c4cb4a4b91b2 0x293e3b0854c949b) (w 0xc3422a4a518b9e 0x1b063a886c094a7 0x6a4022861d0d19 0x18c6318854a8c3b)))))))) (q (q (q (q (q (q (q (w 0xc9a52ac7550dc1 0x267c1df4a578da2 0x16740468223040a 0x1cd437d4a598382) (w 0x1bcc32247338e66 0xbe41944645808a 0x26fe18789be94b7 0x132324c649009d)) (q (w 0x1c72270c4e109c6 0x1d3434a44e38eae 0x43c18684588d2b 0x24ae49583f08e3b) (w 0xdde2b283770ad9 0x29761c183750ad5 0x297e065822d0581 0x422082c01f0209))) (q (q (w 0x7c0834109803e 0x42e00f810a820f 0x4aa185c0210615 0xc4097412b8062) (w 0x43600f810c825f 0x4a20dec06b0379 0xc409641298062 0x2560178094825b)) (q (w 0x24a04bc02f012d 0xcc4614093805e 0x1a603480d29187 0xe201dc02d0075) (w 0x1ac0dc402d805a 0x1ae03581ba8073 0xe5a00ec01d0111 0x1b41ca408980da)))) (q (q (q (w 0x6e6036839a81a7 0xc620ddc0330635 0x1b41cc43198066 0xe562d686e28637) (w 0x22c2036c06d1451 0x4c01b43978b5a 0xe662d488b6806f 0xbda17cc01905f1)) (q (w 0xac18842f78032 0x45e01481168623 0x23a08ac0290229 0x5c078408f804e) (w 0x6a603281a881e3 0x1da03cc01500f1 0x18c0664077802a 0x6ae03281aa819b))) (q (q (w 0x48a1cdc58d1195 0x11944db41238812 0x22c62c689ce8dc7 0x28fa45bc48f11f5) (w 0xfec22348cb88c2 0x259e2c58966888f 0x28ba4dbc59d0eed 0x162c45049cf8bf6)) (q (w 0x254e01989529143 0x226a2b3c0330acd 0x101c4ea4a298052 0x28762c78a1c93ab) (w 0x281a4d6c5971359 0x16744ef4a07899e 0x28be2f88a5093bf 0x2311c6230001))))) (q (q (q (q (w 0x18a400046278c4e 0x631580008c53 0x112315c6430089 0x191c02246418c82) (w 0x13e327804e808b 0x15ea0bcc68902f1 0x1cec2bd46438e82 0x193e39f857a8c8f)) (q (w 0x15ea344c7430af5 0x1d242c8457b8e8a 0x16463a385908e77 0x1b9a0bcc73502f1) (w 0x1bfc37846e78dfe 0x19b635e866c8de3 0x191a35ec7630dd5 0x1d5c35546478ec6))) (q (q (w 0x1bae3ab86ec8d57 0x193a376c7570e79 0x1d4432b464f8e9a 0x1b663a886d88caf) (w 0x188a32cc74b0cb1 0x1c9c36146238e96 0x189e39386268d87 0x13a315c7270c55)) (q (w 0x1bcc314404f8e4e 0x635780008c53 0x3a022c6af0089 0x154007402f805e) (w 0x1abe3b8800e80ab 0x3a011c023001d 0xcc00740318062 0x146028800e8067)))) (q (q (q (w 0x3a029c053001d 0x1f2400746f38f56 0x3e3da800e8dff 0x172001c00300b9) (w 0x1c02e4005800a 0x1840128036800f 0xee00d803a806f 0x1aba00dc01b0059)) (q (w 0x1dcc011402d8022 0x1763bc86f28047 0x3a357c7a50dfd 0x164c223400f8f12) (w 0x1bce2f8897e888f 0x1aea37fc5fd1141 0x119450e47278bf2 0x1cf62ca8a2e8e6b))) (q (q (w 0x1cfe1f787330aa9 0x8043a0c91b057d 0x71414982250222 0x1d160bd81048e87) (w 0x1d1e0658231058d 0x12e23a1c59b0e85 0xafa3a4c4af02fe 0x76a3a5c293044a)) (q (w 0x1d360e1822b01da 0x7dc0fa8187020d 0x20023abc0810ea3 0x20623b1c83d0482) (w 0x3b41cd477188c2 0x1d1606b87448f57 0x1ed625787490a0d 0x1f26019803108b9)))))) (q (q (q (q (q (w 0x133c3d5825d0b69 0xccc24c48a184de 0x20aa199c45708ba 0x126645885b3099e) (w 0x1d5e00481cb0ead 0x1ed617382ff0f69 0x28760e5839f0b11 0x34071834b0971)) (q (w 0x12fc267886a945f 0x8c411287fa947f 0x204411387f694a3 0xf0c4a34a6194a2) (w 0x2996237886e94c7 0x812533c40708a9 0x30c0494a69933e 0xe74205858894d7))) (q (q (w 0xf8c02c83de94db 0xf8e0e4858887bf 0xd41934a6f881a 0x7c5154a71871e) (w 0x21fc262886c803f 0xfe420b4a2b947e 0x29ce2628416947f 0x26444204a759336)) (q (w 0x28da53bc91f1086 0x20e251bc5d3123e 0x20fa53cc2950532 0x29ee51b891f0b26) (w 0x25be1fd859312dd 0x29f64038a0b0fed 0xc6a53fc0cb07dd 0x273c3ff4a8186ea)))) (q (q (q (w 0xbc2541c8071006 0x5b2542c37f06f6 0xdec543c4b90e92 0xc2421b4a8980b6) (w 0x2a3605f80689517 0x2a3e043827b03e9 0x214a548c38d1151 0xafa549c81308de)) (q (w 0x1d3254ac29304d6 0x23cc2e9474d84ce 0x332479c2950e9a 0xfb454bc04f0ce2) (w 0x2a6e13688a89533 0x2a763e1879d1135 0x188c36d4a9f8fda 0xc4400086c88db7))) (q (q (w 0x18ac3384aa18056 0x194c047462b819a 0x12ec2e14653819a 0x2a9637687649547) (w 0x13b2553c1cd0255 0x16ac2e185c70502 0xbd41aa841a9553 0x2aae550834508e2)) (q (w 0x1e0c3d887d31135 0x5e62648178955b 0x128a557c59510e5 0x2ac635e871b12c6) (w 0x226a559c1c30dd9 0x2ad63d7877f0f9e 0x1afa55bc61b0ca9 0x69c3a14ab98c92))))) (q (q (q (q (w 0x13b447385c49577 0x16ac55483db07b2 0x19c03183f09553 0xac3268310957b) (w 0x1e243ec8aa88c9b 0x19f455e889a8f13 0x1bdc1db83bb0056 0x68c45447d98dc2)) (q (w 0x33411789bc957f 0x1e244204ac184b6 0x2b0e14c8a790f13 0x2162562c38f064d) (w 0x1e943fa88851552 0x19543d6861a958f 0x541178077078e 0x248412d81e1137a))) (q (q (w 0x1f6607681c30fb2 0x7844de822f00ed 0x70c1e9863d04da 0x2b2456083ec9593) (w 0x13c324865b0ce2 0x106232dcabd0056 0x85422f85811546 0x1902551c23d0b4e)) (q (w 0x77c03b826d0cb2 0x21241108997137a 0x70c1e883d31546 0x216433e808b01da) (w 0x25a232cc8910e9a 0x12ec140841b003a 0x16040e785c30b8e 0x8541e3845f0b0e)))) (q (q (q (w 0x2aa24b4c23d0b4e 0x1df640287cd0efa 0xf1c3be89970f11 0x23a3c4c3f912d2) (w 0x88411788af0cbe 0x16ac2e38265137a 0x22c33e878910a2 0x19fc1db83bb0056)) (q (w 0x23cc3b387070d2a 0x197e1fc80ed1266 0x137c15f81a71115 0x16ac49085c30d66) (w 0x22143a6822b04ce 0x197e1fc865f158e 0x1e261178a9b1379 0x1d9c1e386951016))) (q (q (w 0x1fc43d088911266 0xf44076865f0f8a 0x174c32c47cd87a6 0x1b9c3b28abd0776) (w 0x1bb438186f50d22 0x70c3e686470d12 0x19f436d8aaa8cb3 0xedc1dd83cf0056)) (q (w 0x1d94383867f0dd6 0x1b6e1fc83f70ece 0x5f41e78341096d 0x13b434885c50d7a) (w 0x2214518874d0b56 0x1b6c2e987a5158e 0xfe432f83db00be 0x98a32fc0ed07ea))))))) (q (q (q (q (q (q (w 0x19f456389631536 0xeec1e785d306a2 0xac55e83e90e9a 0x1b9c37887650d5a) (w 0x193c50c86f50d22 0x197c32386890dda 0x1b6c327465f8386 0x197c44889330ece)) (q (w 0x70c07687d90cb2 0x197e1e387f68cb3 0x24cc3b6863714be 0x2aa4409829504ce) (w 0x1e043e883f91036 0x23dc4c8881c8f9b 0x85455485811036 0xa544088813047a))) (q (q (w 0xeec2e9891f0116 0x1a2437686e70eca 0x20843e887810f9a 0x19660e186591046) (w 0x19241f683590c79 0x32c1f882c104d2 0x196632c8aac8fb3 0x1df61fc83c70ef9)) (q (w 0x1df44b4c3c70ff9 0x2af4015867d0f12 0x1bf41e983b70776 0x1dac36d86950cfe) (w 0xa4447989330ece 0x1a1c0b3477d81da 0x98c15f81a10c46 0x1a4449088e10d66)))) (q (q (q (w 0x2b1c3a6822b04ce 0xa443be87a30f8e 0x208a0b3c3f90386 0x10620b3c1670f9a) (w 0x172c2d384bb08be 0x26f44248265047a 0xf1c406822f132e 0x1a1e3a6885901da)) (q (w 0x28c41e7816f12bd 0x1d34563868707a2 0x19f43d287f51046 0xac55e83bb0ba6) (w 0x1a4437386f10eca 0x1bb450c87030dea 0x70c0b386470d12 0x5940bc41678522))) (q (q (w 0x5e607582690342 0x202a0b3c1671559 0xf4c3c48687878e 0x1d9c34a864f0db6) (w 0x22440e180ed1266 0x1f143f887a11042 0x19641488167106a 0x196623e85a682cf)) (q (w 0x220236dcab700ed 0xfe43cf87ef1552 0x223c40f88f310aa 0x1bd432d8a188de3) (w 0x174c14a86470d22 0x1e740e186ed0eca 0x1bc4447881f01da 0x59e0b3888d1066))))) (q (q (q (q (w 0x1f843dd87911135 0xdcc069416782ce 0x1df61fe84308de3 0x1e261ce830105e1) (w 0x18f23cfc6db03b9 0x26bc1e98ac901d2 0x186c36486550622 0x23dc42743118002)) (q (w 0x10cc010857d07fa 0x13bc4f58489143e 0x264428888770043 0xc1c1ff885e8d93) (w 0x8450f8433061e 0x21d23d2c4ef0912 0x1e543f2884f1552 0x1fac3cd8aa88f9b))) (q (q (w 0x143c3cdc87f10a6 0x23d436487a50f9a 0x19f432d850901ce 0x1a441dd85d30b9e) (w 0xc3437086f70eca 0x70c50c86ed0c8e 0xe3c01a8a568cb7 0x212c3fe86e508e6)) (q (w 0x8f412083c3076e 0x11dc47a85a7061a 0x2b0c284850f0f9a 0x2aa2120c5d30b9e) (w 0x1b2642f878f0fbe 0x1394218478f8786 0x212c4288307091a 0x2afc2a9478f8f1e)))) (q (q (q (w 0x1f341e988f50a12 0x11cc1c7830f135e 0xac186867d0f1e 0x1bf41db83bb157a) (w 0x1da43b5867f13da 0x2142120c2410ece 0x170c2e585ab11ce 0x10c400f8309075a)) (q (w 0x1e6c27789eb0912 0x1f8c18842418482 0xedc1fd87930f7a 0x1dac34a867f0dfa) (w 0x172a3c7c9910ece 0xc24473879b875a 0x21dc27784890862 0x1e543f2884f0f1e))) (q (q (w 0x1e3e32d83fb07ea 0x201c11e89971085 0x2af433e831110a6 0x1a5433f86fd0776) (w 0x14242e787670ed6 0x1e56015830d11ea 0x264453b823d10a5 0x1e541db86e70ed6)) (q (w 0xe0418c47958936 0x3544c284570f4b 0x239c0c38255020a 0xc0418483ad0b96) (w 0x13bc4f580210862 0x169c1e383c30f2a 0xfec3c78477003e 0x7e32d83f50482)))))) (q (q (q (q (q (w 0x297c00b802b0db5 0x18dc4de81dd076e 0x1d9c3b686950cfe 0xa5411582671266) (w 0x173a00fc1c3003e 0x144446840218eca 0x293448f424187f6 0x8f43fb88110cb7)) (q (w 0x206423b85a7078e 0x1f44554881b0482 0x87c0ee42418f02 0x19543308077011e) (w 0xeec52f861b0c4e 0x1db434a867f0c6e 0xa5413389330ece 0x1dfc3d782411026))) (q (q (w 0x80a00fc1c3003e 0x123442e408f8532 0x8ac15f424188ee 0x12242194627834e) (w 0x198618789fe8cab 0x20a4286878187f6 0x11dc2468831105a 0x1fe23c7c45f0912)) (q (w 0x19fc4cb8795878e 0xaec412891f0ece 0x1e14554882f0f1e 0xc3c41447858faa) (w 0x1e3e23b848d105a 0xf1c10e87d90ff1 0x1f4c3d887830b4e 0x1bf431b83b70f1e)))) (q (q (q (w 0x1d9c3b5876d0cfe 0x1e1441382951266 0x1e8c44d401f803e 0x7c3c2c7f30f8e) (w 0x21ec4f18864803f 0x122423b848d1112 0x1f3631b876c8f1f 0x99c405893314be)) (q (w 0xaec42b83c7052a 0x19fc4cb86868fa3 0x1f44423891f0ece 0x7c41a88910f1e) (w 0x173a00fc167153e 0x27344d7416791b6 0xbcc073894c8f1f 0x1bbc4b182628fa3))) (q (q (w 0x2a841db47d58d5a 0x221c28688808fb3 0x9041c788768fbf 0x77a3f2c4770912) (w 0x22ea3f5c015002e 0x12c425b830106fa 0x17140c3817d086e 0x1fbe27d83ff0b56)) (q (w 0x1fd643f838f10bd 0x22ee425823d1075 0x170a468c11112dd 0x16ac27287ef1462) (w 0x23860d387468fdf 0x26161f483d314b5 0x34a4f5c1a7057d 0x624082495592aa))))) (q (q (q (q (w 0xfa252bc4350862 0x2a861e98a9b8712 0x29a18fc31f07d1 0x1ef44544aa38196) (w 0x14342a54aab8fc6 0x11dc4274abf871e 0x1fb444d4ac1909a 0x145c22a4ac38f86)) (q (w 0x2b2627685c4958f 0x152a565c0ed0835 0x10ca566c4d1071a 0xca2567c3fd08ea) (w 0x24d40a24ad1806a 0x1c0018030926b 0x2b5604687f695a7 0x152a56bc4890b4d))) (q (q (w 0x4ec2a84ad99522 0x3a44de413b8a96 0x8f43fd4adb84da 0x14344294add84a2) (w 0x14344354adf90a2 0x143c4294ae190da 0x2b8e4268ac10912 0x10da572c50f109d)) (q (w 0x1940a44ae785e6 0x1c0c20c4ae980c2 0xa4c4244aeb8c8e 0x3740b64aed90b2) (w 0x2bc61ff843295df 0x20c2579c3fd0865 0x20b257ac82f0a1a 0x20ba57bc8310a1e)))) (q (q (q (w 0x1c543214af987f2 0x2bf656d88a895f7 0x2bfe34c866b0149 0x292580c3c70f59) (w 0x10600a80130082 0xaea052c3c30f71 0x1dc0f04b038912 0x7861eb8a9a80ef)) (q (w 0xf5e3ae86fd07d9 0x223c54dc3c71019 0x1e9c0004b05845e 0xd1436e8001808a) (w 0x22c448a87528dbb 0x1fac5614b0787aa 0xf5445887590d2a 0x2af454c4ac38386))) (q (q (w 0x1d7437e8b011533 0xac1df4b099162 0x2af41f6889b0136 0x1d7433f86fd1612) (w 0x7741ea88b10eb2 0xa540e1826f0fd6 0xf54458409b9586 0x26c34d875f1587)) (q (w 0x98204dc01f160e 0x1bf454c4b0987fa 0x2a661ea88b10eba 0x8ac00f8a9f1602) (w 0xeea585c09b045e 0xf1c3fb83ed013a 0x1d7433f86fd103e 0x2c2c1ea88b10eb2))))))))) (q (q (q (q (q (q (q (q (w 0x222a04dc01f0136 0x12342448867135e 0x26cc42c4b0b8576 0x265c4244b0b9616) (w 0xf1c4068b0b161b 0x1a543d58873111e 0x1d7437e87590cfe 0x2c1441183d51162)) (q (w 0x7e00f809b1046 0x9ac04dc0cb0581 0x9c41ad88a88583 0xd6e2db85b307d2) (w 0x23a582c2950581 0x7c556408f838a 0xfc41c7864c803f 0x1a6433c86fd076e))) (q (q (w 0x19362e7850f0d22 0x2c2e0668a9107e1 0xac0128ac50f71 0x2c3e35586b2958b) (w 0xd661f8835907d9 0xeea588c0350649 0x2c2c37c867f142e 0x285e0278671052a)) (q (w 0x193413680e900ed 0x195c48f81c3142e 0x19c414a80cd1132 0x1622027c5d3009e) (w 0x152a03bc1cd081a 0x297a066c38b0982 0x193614a838b84ce 0x219232bc4dd0861)))) (q (q (q (w 0x285e23986718786 0xe3c5684b0b9112 0xc3457184549627 0x1b3c568832705ea) (w 0x18fc5488aa10df2 0x1f6c3c5822f15b6 0x143c42785090f6e 0x24d2571c473006a)) (q (w 0x261449ac30d01da 0x241436886fd064e 0x2b8c1c786970d32 0xf0c425803508e6) (w 0x226442786c1080a 0x173c42885090a1e 0x1f6c3db88531322 0x183c30882950f16))) (q (q (w 0x22a234cc5d3045e 0xf0c42586c19542 0x70c3f5876b0dfa 0x8bc3b3869515b6) (w 0x18dc32687b70fb6 0x2a7c30886990eda 0x1aec4294699803e 0x1f6c3db804e930b)) (q (w 0x183c4c286990f16 0x1aec00f8a9f0c22 0x99c115879e809f 0x70c3e0879910a6) (w 0x115c20288508f3f 0x25a24c2c5090a1a 0x99c31349698c22 0x25a4571c2950c4f))))) (q (q (q (q (w 0x1db434a86370f3e 0x183c34c804f0ece 0x13e54f801f0c22 0xbd418688f510e1) (w 0x1be43678ad1064e 0x18fa34cc0351542 0x296a3cfc22f15b6 0x24143688327126a)) (q (w 0xe3c34c879f0d2e 0x1b141e18865006a 0x18b444c887b080a 0x142428788831616) (w 0x1fc43e285cf1322 0x8bc30a88890f42 0xc9c18783108d33 0x219401a838f08e6))) (q (q (w 0x1a5436786fd0786 0x1f1434c87670ed6 0x185444487a10fe2 0x13c54f801f0d0e) (w 0x77432686da8623 0x1d9c3b686950c6e 0xa54133822b0ba6 0x1f143d0831110ae)) (q (w 0x226a027c1c3009e 0x7763c587db0f6e 0xafc188c9150d61 0x1a66133822b034e) (w 0x1db431b864d0cbd 0x184440982950ba6 0x13c00f8a9f1042 0x197e33c86ca809f)))) (q (q (q (w 0x226a36dc0671521 0x1e7e3e087990fd2 0xfa249ac7591585 0x2a4645889699382) (w 0x2b6c36d8b0b87aa 0x24d433386950082 0x27044584935845e 0x2941ea8b15935e)) (q (w 0x24d630a879f126a 0x2a6258bc299160d 0x13c00f89350566 0x19fc1e04935953e) (w 0xf5445887591533 0x13c49a802b004e 0x68c26a854c926b 0x2c1c14a81dc89ab))) (q (q (w 0x22c20eec04f126a 0xf0c40a425d84ba 0x22c43ae86fd135e 0x1854027881d07aa) (w 0x2a7c00f82951026 0x7e0278b0703ba 0xc82027c0e715cd 0x18dc38041dd8cbe)) (q (w 0x134426988a8926b 0x7c3c24ae78aaa 0x2c2623c8b08960f 0xc2a04dc2950135) (w 0xb1258cc2e706be 0x10ca58dc2310196 0x27042d94b1d88ee 0x133c4da83dc963f)))))) (q (q (q (q (q (w 0xbd445449b59196 0x2c8e0d185549643 0x2c12583cb071559 0x99c4f54b058462) (w 0x1bb2188c2950622 0x9c1de49eb87f6 0x2b22593c02b164b 0x3b43f04ac98b56)) (q (w 0x13e44804b2995d2 0x19c03285529203 0x2cb607681449657 0x190a597c9ed0a95) (w 0x1ef444d4b318e12 0x1f5c44d4b338fc6 0x279259ac7b30f0e 0x19fc2a449e581da))) (q (q (w 0xc461158310966f 0xc2a59cc46f13c9 0x226a196c32d05ca 0x2cee3d087f10f8a) (w 0x22a259ec18b050d 0xf3a59fc7bb0fc2 0x1aa35ec7530d7a 0x19b43744b418306)) (q (w 0x2bfc3bd4b43814e 0x54009867d0fd6 0x2bfe3d6889a8027 0x19c03083290fb9) (w 0x276618489d8968b 0x115a5a3c0e70735 0x1c0174b498a2e 0x16145434b4b800a)))) (q (q (q (w 0x18545814a878b02 0x47c11f815c9607 0x6a445f80f0969b 0x18fc322868d0ce6) (w 0x2cac2a6817506ba 0x78c4da85b30b6a 0x1d544f683dd082e 0x1d943b487070e26)) (q (w 0x17bc267858b0ece 0x5d6287846107ee 0x84a0f1c02b1151 0x5d42e743dd8472) (w 0x5d62f7850f0b26 0x162c13b84d90b69 0x1a362028ac684ef 0xbda45fcb31082d))) (q (q (w 0x15e40ed42f786a6 0x26d638386950832 0x162c563c26b0b69 0x27925a7c5fd099e) (w 0x27962c783f91662 0x28ec598c7050e5d 0x2d4e3aa8b4e96a3 0x9cc11580ed1369)) (q (w 0x4042194b558b16 0x2d66376869e96af 0x2d6e1de86ed0dc1 0x24725aec2930559) (w 0x17142e18433016e 0xa0c142804c923b 0x197e32f832696bf 0x51c05382b7040d))))) (q (q (q (q (w 0x1ba4482866d0d4e 0x11ac01a89b70dca 0x4440468599061e 0x110c325832696c3) (w 0x1664187846b006a 0x2d964fe844296c7 0x227a5b3c599077a 0x11c282489f8b1a)) (q (w 0x2140fa45058092 0x13a4273804c96d3 0x276e07789da96d7 0x152244ec50b1139) (w 0x18044d74b6d8b32 0x2dc62fc8a3696df 0x1d4a5b9c3fb13fd 0x2c7c4d74b758c8e))) (q (q (w 0xf825bbc5fb163f 0x2dee2f28b798706 0x226a5bec59d1165 0x463bc87730022) (w 0x1dce18783fb1139 0x6f23bcc1a70e95 0x22760ae8161031a 0x4a25bfc755120d)) (q (w 0x5825c0c4590a42 0xa5c1004b83836e 0x254e3038952970b 0x27925c3c27d03f1) (w 0x1a9c10249e588de 0x2e2e0878a689713 0xb260fb82c903f1 0x296249dc6131275)))) (q (q (q (w 0x281a5c6c111061e 0xa4c4884b8f81da 0x120422b4911843e 0x187e30f81149723) (w 0x69c5c9c38f0aa5 0x19de33b868e972b 0x1a3e306829f0bc9 0x16d45cbc7550d65)) (q (w 0x4aa5cdc2bf1733 0x164c5834b9d8332 0x27f64fe83bc973f 0x2e8609580570125) (w 0x2d325d1c18f0379 0x18442d34b4d890a 0x22c1488214974b 0xfb44e089f0974f))) (q (q (w 0x2436045890c9753 0x1cd25d5c0bb05c1 0x179239ac2670386 0x9741cd4bad8a4e) (w 0x8ee11d821884bb 0x226a5d7c0eb1151 0x8e011805d005a 0x7d40fc824b020d)) (q (w 0x176202845c805b 0x7d25d8c0b300d1 0x2bc2e38bb38b02 0xb3e13e82cf0166) (w 0x6f25dac17b02d9 0xd7c1a54bb78306 0x2eee1b6830a9773 0x22aa276c01109d9))))))) (q (q (q (q (q (q (w 0x4402648ab8022 0x22b600888ac809b 0x239a463c011118d 0x4447b48e78022) (w 0x546008815091ef 0x13824adc01112b5 0x4427944e18022 0x28c60088a3089e7)) (q (w 0xca3e4c0110f91 0x4401840338022 0x15600880548063 0x142017c011005d) (w 0x4402940518022 0x1fbe00887ee80a7 0x2472569c01115a5 0x44554491d8022))) (q (q (w 0x2b260088ac89553 0x24025b5c01116d5 0x445a549018022 0x460088b5e9697) (w 0x1d0a5afc1a51151 0x209c3a1c1a70c02 0x203c41688251062 0x4440468802977b)) (q (w 0x2efe2ce82010406 0x20ba5e0c05f1461 0xc3c4ff8bc38a16 0x2f16414883108ce) (w 0x85c5e3c0c10125 0x8025e4c5870426 0x29aa5e5c1c1043e 0x1c8c26d4bcd80e2)))) (q (q (q (w 0x1f2c3224045808a 0x5c20d44db8ef6 0x120428340198032 0x117409489e90c8b) (w 0xd8c17382eb08aa 0x7243e481c7150e 0x1792391c1cb080a 0x16a45e7c5330542)) (q (w 0x196441f4bd18c0e 0x2f5608e845697a7 0x16041da842f03f1 0x2f5e2e385cb0afe) (w 0x16ac27682850b8d 0x162c2fd88a097b3 0xdbc05b804c9143 0x2f762fe8a4097b7))) (q (q (w 0x19e41db4bdf8b16 0x18b6316872a97c3 0xdb4395c18b0099 0x7cc2198435016a) (w 0x2f8e0e4840303ee 0x7dc0f980b50e55 0x1d2c58782628e57 0x17423a5c293038a)) (q (w 0x2e7410a4b0f8b26 0x12f42504b9d842e 0x2eb62d68bac97cb 0x124c5f3c23f0b4d) (w 0x3b44ae874c97d3 0xa04276495d88e2 0x191623d864497d7 0x11625f6c2910ba5))))) (q (q (q (q (w 0x2a942e94bef821e 0x1bb434f88b297e3 0x2fd61748bba97e7 0x16ca5fbc2e90615) (w 0x105e20b87090eb6 0x2fe638a87690de5 0x106220bc4cf082d 0x43c0ad4bfb898a)) (q (w 0x1e06233878097fb 0x22ca44ac47b1129 0x9d415f48b3852e 0xd4118866e97ff) (w 0x22c484466f88e6 0x300e23b85a69803 0x862602c29f0bcd 0x1ed2553c215154e))) (q (q (w 0x1d9c4c747b58602 0x134e269863c980f 0x7ca31ec0d5020d 0x259c20c826501ce) (w 0x30262c584c507f2 0x11021eec1c707b9 0x19d408b4c0b87ee 0x104c4b84117915e)) (q (w 0x1b3c4f6814915a2 0xfc437c86fb0586 0x8c406581a7071e 0x175a33ac471006a) (w 0x2c00e4c0d934e 0x30460e18688981f 0x18ba609c1c10409 0x25da60ac5a90c0e)))) (q (q (q (w 0x35c08349778526 0x30665c48718982f 0x4a209bc10f026d 0x9bc2da4c1b81be) (w 0x17c458b4c1d8b1a 0x21412481f6962f 0x30861358778983f 0x2afa611c5f10b65)) (q (w 0x12243634abf88e6 0x23762d488dc984b 0x24ca00ec0090039 0xd2a613c3bf11b6) (w 0x8c40a44c2985de 0x23945684c2b806a 0x30b634a89bc91cb 0xb0c053890d0289))) (q (q (w 0xa644784c2f8cce 0x30ce0e289ea9863 0x30d6119829f0425 0x2b4a61bc105086d) (w 0x17c4924ad3800a 0x1c00287c8924b 0x25064a0805f0006 0x2fd25dac0d71769)) (q (w 0x64c57744298852 0x1e26200878895df 0x1d3202ec52700b9 0x16541dd474d8b1e) (w 0x2c3e2888b0e97eb 0x28323b9c4670ee5 0xfec4c14a0d8b16 0x2a261c18a889307)))))) (q (q (q (q (q (w 0x276a326c5f90c99 0x13c44ec49db8b1e 0x1cd6115873493b3 0x2e12507c59d141d) (w 0xfe45f24b858b2e 0x30862fe8c2097cb 0x29d2555c7931555 0x16145174a758b16)) (q (w 0xba617487b4945f 0xb023dac063152d 0x17e404d42c18bfe 0x2a5e2fc8b048137) (w 0x26d2582c599166d 0x165445949b58b1e 0x2cde2cc8be09167 0x7a3c0c50b0f01))) (q (q (w 0x16545b8401f8b9a 0x2f86015889a96e3 0x2eba5b0c22516c1 0x167448a4baf802e) (w 0x105e2c58416922b 0x260a5efc4cf17bd 0x163c59c49838b26 0x132626489da9673)) (q (w 0x26024edc223141d 0x126c53a4a0f8bea 0x28be2c08a2e94eb 0x7a459c2271165) (w 0xacc5b8401f83a6 0x23ce2c788f296e3 0x66c569c05f15a5 0x30ee06088c29873)))) (q (q (q (w 0x226a61ec9030e99 0x67429a4c3f8f42 0x310e29785e49883 0x10fc23284611039) (w 0x20c45e1882c988b 0x31161fb8c449787 0x2d2e02f80031695 0x311e231846110c1)) (q (w 0x312611382930581 0x312e41388250ff2 0x2ef6413826b1779 0x20925bacb750b65) (w 0xfe45394c4d838a 0x313e0468b6694e7 0x194646f86510b9d 0x1762563c639158d))) (q (q (w 0x115a628c6ed0eca 0x7141044c53824e 0xbac1a542098532 0x315e288882e98ab) (w 0x17aa62cc4bf105d 0x2c0494c5b8a66 0x31561bc8c5498bb 0x317e088846b0885)) (q (w 0x1654630c5f50b9d 0x318e38a87690a1e 0x2f6602f8bd90b85 0x5b20cac19502d9) (w 0x319625b84af032e 0x17c00180070045 0x143c60688ca98cf 0x7741de48cb8b26))))) (q (q (q (q (w 0xef60cd812883bb 0x30362c2845914ce 0x152a634c5fb110d 0x30ec22b4c6b89fe) (w 0x30ee02f821708b2 0x120c19f83c90035 0x6240fd401b80be 0x2dc146433f8316)) (q (w 0x163400f4c6d830e 0x143c233899c98df 0x214a4cec5710ade 0x1caa638c88b052e) (w 0x4045ab843506da 0xdbc1da4c7380be 0x28c42814c7586da 0x6240fc450380be))) (q (q (w 0x17c00885c51463 0x2fee1fc8bfa98ef 0x1c002803308b5 0x31e602f8ad30006) (w 0x13b263dc31508b5 0x17c45544ed80be 0x13602f804c9157 0xea461c05f1185)) (q (w 0x17c463403b80be 0x239e02f88e6918f 0x54247bc05f11ed 0x17c4ad415180be) (w 0x286e02f8a1a92b7 0x13ca270c05f09c1 0x17c00344f380be 0xe02f8002800f)))) (q (q (q (w 0x1fba002c05f0009 0x17c48e47ef80be 0x2aa602f8aa8923b 0x2daa564c05f1591) (w 0x17c4804b6b80be 0x4602f80109203 0x2f8a4a9c05f12a5 0x17c3954be380be)) (q (w 0x2f6e02f8bda8e57 0x20aa02fc05f17d5 0x2a2a5f5c58b0b1a 0x2a2e2c1804d1202) (w 0x31f62c3808703f1 0x31f41d489010b91 0xea62c3857f03f2 0xea414182851515))) (q (q (w 0x3dc14181f88753 0xf842f54a8b8b0e 0x5fe0bf85c498ff 0x11620b5c16b0009) (w 0x240a3d2c4570f4a 0x240e3a6858f07ee 0x170c640c4f50021 0x69c58d4c838b8e)) (q (w 0x321e3088aa8990b 0x322628889f712dd 0x1eaa642c6011909 0xf640084c8b91c6) (w 0x2b0a646c5c50b86 0x32046464c8f8bfe 0x71c3954c8192b6 0xf2424b4c91846a)))))))) (q (q (q (q (q (q (q (w 0x1d2457749199232 0x324e2bf85830972 0x9ee13d82790099 0x179264ac11f042d) (w 0x7243574c978546 0x24b41f746af8396 0x49c15282129933 0x327607d81f69937)) (q (w 0x115a64fc3730631 0x49c1528c5b0afa 0x32860c0806a98b7 0x57c0ae81810379) (w 0x1acc3aa86a89947 0xda652c26b0582 0xd9417840378c76 0x32521a3c347070a))) (q (q (w 0x2f7231dc1c7046a 0x8d451e4bdd834e 0x18342f44ca7838e 0x994354460d8a3a) (w 0x67c1c3856a9953 0x24143688147064e 0x158c0c280389957 0x14a45a54cad8ad6)) (q (w 0x2d2c10b4caf8a56 0x24940e382330536 0xd041e74cb1853a 0x32d637e83f09967) (w 0x2e4244ac3fd1129 0x14c463d4b918a3a 0xa9c048821a98f7 0x32e62d48588996f)))) (q (q (q (w 0x229265dc48718f5 0x1a452c4870626 0x2402003c2a5054e 0x29c44444cbd8502) (w 0x2d4265fc8211016 0x8a5a8cb39097a 0x3202660c1cf039a 0x3a302c5a90c0a)) (q (w 0x115a007c409080e 0x17aa661c3fd08f6 0x3f40fd4cc58b5a 0x332617989e8998f) (w 0x16240e481cb0065 0x33162938cc49997 0x7ea666c6e1132d 0x512667c1010486))) (q (q (w 0x12ca668c0ed0456 0x24fa259c4b50afa 0x82225ac57d08fa 0x31a444642098b2e) (w 0x16742cc883e927f 0x33562cc8a3299a7 0x335e44585f310a5 0x33662fd85f11115)) (q (w 0x266c43583fb10d1 0x28ce2c98a329337 0x336e43b830f10c1 0x2dca66eca831009) (w 0x21fc66d8b738a22 0x1dca66fc88b10ee 0x2244441887b18c6 0x338e3e68c8499c3))))) (q (q (q (q (w 0x2222672c4090b11 0x21a2670c86519c2 0x2da2673c86b0a22 0xc3c4c14245848a) (w 0x21ac434885b19d3 0x33b611981f299d7 0xe2c4014cef84f6 0x1622678c84f105a)) (q (w 0x20a2679c45d01be 0x33d6416882f0ee6 0x15a267bc5f1106d 0x318c67a456986fa) (w 0x318e41688371062 0x33e615382a50009 0x20fa67dc6371909 0x222267ec5930b2e))) (q (q (w 0x335a67fc883097a 0x162c5fd4d018bde 0x28ac67f887097f7 0x33fe3e68a969457) (w 0x2132681c58f0839 0x2e344034d05834e 0x21dc40e88611086 0x21242cd887c9a0f)) (q (w 0x17dc42b4cfd99fa 0xa32684c8911112 0x2222685c0490096 0x336666c88910bea) (w 0x3436444860110ad 0x343e44785ef110d 0x7d2688c1c71285 0x17fc4294d138492)))) (q (q (q (w 0x144443d4d158bf6 0xb9418c4d179106 0x33fe67f86ba9a33 0x346e438858f1069) (w 0x20b268ec2330ea1 0x2fac68d4c5798ae 0x7da68fcb071a37 0x14442ec4d21838e)) (q (w 0xaa602d82a89a47 0x3496448859310f5 0x212c427877310a5 0x221425f888a9a4f) (w 0x32fe65f88649a53 0x1ca020c0410ef5 0x336c1e04d2b80fa 0x34042fe88589a5b))) (q (q (w 0x2bd441b4cd799ae 0x340600f883495eb 0xe12687cd0f1119 0x269c58741b98372) (w 0x21bc2c5888c870b 0x22243a188209a5f 0x1d0e423885710f6 0x7d2158c05b0561)) (q (w 0x17e442b4d318466 0x9ec0fa4d338be2 0x34de483884c9a6b 0x34e6137826b104d) (w 0x215268ec1c71a39 0x33ba69dc8870c02 0x6742f14cef838e 0x333e13d8cce9a7b)))))) (q (q (q (q (q (w 0x219443d87731111 0x8d46904d3f9106 0xac602c82b09a83 0x34224cec30f1339) (w 0x180442c4cd799ae 0x17e44294d099116 0x34266848d438bea 0x20a25decbbd1069)) (q (w 0x20dc418882d133a 0x2d2e0608b4a933b 0x202a6a2c5ff10a9 0x351e41a884713b6) (w 0x7d26a2cd451119 0x144443f4d49848e 0x143443a4d4b90ee 0x202a6a5cd4b0a1e))) (q (q (w 0x353642b88350716 0x34dc2db8a0d1459 0x353e149884c941b 0x21426a8c0ed1069) (w 0xa5442b4d53852a 0x355e14a884c9aab 0x17626acc299108d 0x354c4994d5b934e)) (q (w 0x84c11b8bcc9abb 0x313211bc5870436 0x2db44324c4d8386 0x5a425b4d5f90f6) (w 0x163c4194169881a 0x5d4429483390de 0x358e07e81f29ac3 0x14e26b2c8b11061)))) (q (q (q (w 0x247c41f453980ae 0x143c48f88429acf 0x65c25b4d679ace 0x90c0fb4d69895e) (w 0x35b6037802e9ad7 0x210a682cd05102d 0x86a6b7c8530526 0x20fa090c5870242)) (q (w 0x20126b8c83b16da 0x265c4014d73932e 0x71c11a81f29aeb 0x2b9657288529aef) (w 0x213a6b3cd670b9d 0x97c39b4d79852a 0x316662c88309af7 0x20c26bec01f105d))) (q (q (w 0x12fc2a64d7f803e 0x354c2888d789b03 0xa544254d798ba6 0x206c54b88049b07) (w 0x173a6c2c88310a2 0x16226c3c6bb15ca 0x241c4294d899982 0x16dc2d98a2d097e)) (q (w 0x288e0888a229b17 0x343231cc639120d 0xa4c41f4d0d9a2a 0x36c3a84d8d909e) (w 0x71c11c8d210b12 0x213c3a6882c9b1f 0x20c26c8c8691032 0x1c3c21f4d079a0e))))) (q (q (q (q (w 0x20c4416882f139e 0x15c42b7858d1052 0x1c3e4d588a2887f 0x84a4d5cd6d1739) (w 0x225c4b34d93824e 0x39c20d489794ea 0x31c6638884294eb 0x3656444850d1121)) (q (w 0x293a6a8cd511041 0x173a527c9910a1a 0x1a4c4204d979a96 0x1be41f64d9990a2) (w 0x211414b88549b37 0x36644c88c709b3b 0x17e442a4c718ba6 0x17dc42a4d9f911e))) (q (q (w 0x173a6d0c88f110e 0x17fc42c4d799af2 0x206a699cd331122 0x20ba565ca3f1596) (w 0x365a51fcacb147e 0x349c4284acb99aa 0x368e2fd886c9a4f 0x7ca6d2c595160d)) (q (w 0x1bf44d74da7848e 0x2d565aa87589b53 0x217441d8a231095 0x162c4364dab902a) (w 0x18044284dad9112 0x36c61fb86689b5f 0x1d4253cca7915d9 0x100c0174aed848e)))) (q (q (q (w 0x1a2c0d54db38802 0x2141e541ab8c92 0x684555468b876a 0x36de18788649b6b) (w 0x223a6dcca55144d 0x138c2504d9d9b3a 0x2cbe1c78b2e9b77 0x98a57ec4cb15f9)) (q (w 0x7ea6dec26f0386 0x139c39540838106 0x100c4d54dbf885a 0x71c21b81f70802) (w 0x2f761358bdc9357 0x370643f87f50a95 0x2fea6e1ccb10429 0x5ec60b4dc581da))) (q (q (w 0x2ffe0d08bfe82f7 0x305e01580290885 0xdc26e3c0110b91 0x19416243938726) (w 0x442e34dc980c6 0x18418783269b97 0x1aec4134dcd80ce 0x19c03183f29b9f)) (q (w 0x90c07e81569ba3 0x81e353820682af 0x202a6e9c1c30c8d 0x7d26eac7fd120e) (w 0x2f92057c0af0162 0x2acc0104dd789c6 0x376e15285e49bb3 0x37763f18dcd0fb9))))))) (q (q (q (q (q (q (w 0x377e51188b518bd 0x7ea69ac2431a69 0x214a6f0c24301e6 0x16cc2db84cf04d6) (w 0x5f41464de39a6e 0x15c29a4de59156 0x99c418453580b2 0xa4c5be4de790a6)) (q (w 0xaa602c82a89bd3 0x20126f5c1011a81 0x2df44024ded8196 0x210c511881c9bdf) (w 0x3e421b4df190a6 0x1c6c39640f989f6 0x23411482049be7 0x265427f85b89beb))) (q (q (w 0x339c4394df784d6 0x217c288886699cf 0x315e62b88369bf3 0x302638287551811) (w 0x16245ce840b1ad9 0x8e453781c71b1e 0x164c18786848817 0x8a410386e88d0b)) (q (w 0x2c1a103c9b7011a 0x3482537c87d0be2 0x30126fdc0e700ea 0x31ac2d94dfd8c16) (w 0x37fe6b6875098d7 0x26aa700c09700e5 0x2212211c4270846 0xf8a213cd4b0a16)))) (q (q (q (w 0xdbc28343e38806 0x14e602c85389357 0x380e436850f10e5 0x3816444850f1121) (w 0xc9a57dcafb0cd1 0x2e7c41b4d7b9af6 0x1d063a08bca973f 0x2f2e110822f0ff5)) (q (w 0x7a600c2911801 0x1f34326401f8bf2 0x23ce2fc88f29c0f 0x20ba704c1890b89) (w 0x209a705c82b097a 0x18044274e0d8c02 0x3846300884c9c1f 0x15b2709c46b102d))) (q (q (w 0xeda70ac36f06ce 0x11945fd4e1797c2 0x87c11187fc9c33 0x7141138de89c37) (w 0x387611c85a69bd3 0x1fea48dc91b1bd1 0x169a70fc7fd0526 0x2ed425b4e2184a6)) (q (w 0x89c3fc4e239ad2 0x182c2d34e259c36 0x38a646d891e9c4f 0x20525f1c0fb17c5) (w 0x2072715c86108d2 0x38ae715846b08ce 0x35dc16bc2d702c1 0x22d44684d778202))))) (q (q (q (q (w 0x22446928d009c5b 0x383670688309a03 0x38be41385f9106d 0x38c62b6837701a5) (w 0x1ffa719cd75107d 0x38d642588290c9a 0xb1a578c4e515e1 0x2f6a71bc06300ca)) (q (w 0xb9c5dc4bdb8316 0x28ce2e68a329773 0x32724ecc3fd13b1 0xdfc18c4c9d8392) (w 0x34461198d109c73 0x389207cc40301f1 0x16a44a94e258566 0xb3e16982ce92a7))) (q (q (w 0x140a047c597011d 0x10244c342d386de 0x261e2cd8a228a07 0x55a213c43b084d) (w 0x164c52341578362 0x291e2f886329447 0x3032633c00518cd 0x166c62f4c0d801a)) (q (w 0x19a62cc866898bf 0x36c24d8c59b1361 0x16644df4db18b32 0x12665f58498937f) (w 0x31da4aec58f12b9 0x17cc5634c778096 0x2afe2fa8abe958f 0x33ca644c5931911)))) (q (q (q (w 0x17cc31c4cf38812 0x6ae03281aa8be7 0x377a211c3fd0845 0x180433a46398b36) (w 0x2fc62ca8bf08ceb 0x2b2a67fc5f119fd 0x16741034acb8b9a 0x1d0610f8740840f)) (q (w 0x278a6bbc2331aed 0x17fc65249e38b2a 0x377e66a85d2994b 0x37da638c5cd18e1) (w 0x166457d45fd8bfa 0x2b665958ad895f7 0x2f621adcabd06b5 0x73c65b4bd98b56))) (q (q (w 0x109e29d8426996f 0x36c2299c53318b5 0x17dc5714c5b88c6 0x108e212842295c7) (w 0xd6a212c5cd1bbd 0x4842c4435b8be2 0x1600281cd19f2 0x742044c3690111)) (q (w 0x3882005c00b001a 0x2032090c60f0926 0x12545f341d18bf2 0x2c36586880c86d3) (w 0x36ea5f3c2a11885 0x1d9435d4c438976 0x15ac03685649b63 0x15964f1886480db)))))) (q (q (q (q (q (w 0xf726ddc8911112 0x32c1eb4ddf821e 0x37de0e7809287af 0x38864cb899f1bd1) (w 0x317a71dc801107a 0xffc32b4e3d8e22 0x5740c6812e8caf 0x4045f18e3f82c2)) (q (w 0x35866b0884c9c83 0x385a721c48f16ad 0x119c4e34e178cfe 0x1dce285838f0ee6) (w 0xfc42eb82b70aa5 0xade3b387310df2 0x175e2a689f9058d 0x29c201bc037014d))) (q (q (w 0x2d7c2a949c7861e 0x9cc4704a71871e 0x2e4e2338b929c8b 0x391e247824b18e5) (w 0x231a724c30f18bd 0x212a463c0470206 0x34cc2e747738ee6 0x39363048a209c97)) (q (w 0x393e4398e030de5 0xb8416d80b100d1 0x394e0c8815e9ca3 0x10e272ac1870219) (w 0x87c39440ff81fe 0x395e70588308e53 0x89610f8225101d 0x260a72cc4bd1475)))) (q (q (q (w 0x19d440d4385870a 0x260e43f885f100a 0x396e6f687f507e1 0x217272ec23f1485) (w 0x38ac43b881908e6 0x2b4e5698ca29c57 0x397e46689251211 0x390272dce5b10a1)) (q (w 0x1fe2730c48f0496 0x261c40b4e638136 0x57a732c84d107a 0x64401c4e678aba) (w 0x2c1a734c56d0ac6 0x46c0af4e6b8bf2 0x124c2d3411b835a 0x2cfa0d6c24f0c2a))) (q (q (w 0x1f9c4544b3f8f22 0x26c2736c7970f7e 0x66c25c4e6f8e26 0x6bc14d8e509ce3) (w 0x126624c8d64835f 0x202c4108b61108d 0x10c26b2c87b10ca 0x213a728c4350312)) (q (w 0x4441034d619ac2 0xec0b04207861e 0x39d60068a569ce7 0x174a73bc1890215) (w 0x384c4344a4b9496 0x20f472488169c27 0x216a73cc85b10d2 0x1c3a4a2c9451c26))))) (q (q (q (q (w 0x11a44ca4e138222 0x37e66fc885c9cf7 0x39f622b838108b1 0xdf61be837908a9) (w 0x39fe22c8c3908a9 0x14da606c3131819 0x14de22c84550336 0x3a0641581c11079)) (q (w 0x3a0e4308a0f10bd 0x6a742c61111f9 0xcc22c4315862a 0x230c22b40338062) (w 0x21ca492ce7f124a 0x143442f4e8795c2 0x276c4064e8990c2 0x2002745c8371092))) (q (q (w 0x20ac4edc83d13b6 0x64c0cb84569d1b 0x6440c684568327 0xdfc1c18454832f) (w 0x3a4637083b69d1f 0xaea394c6a10e51 0x13fc5054e938c2a 0x219433a880a9d2b)) (q (w 0x214274bc8571042 0xbac73f4e999306 0x30ec51e4e9b86fa 0x39fa74ec11f047e) (w 0x14ac5ea4e9f8632 0x23460c8c5e97ab 0xc3c2cc81110452 0xa7c11e8aa69833)))) (q (q (q (w 0x271e23489c6954f 0x213a62fc30f136d 0x17fc42747738ee6 0x204c60c88389d43) (w 0x3a8e42787fd1096 0x1dce429877310a1 0x10a658c84290971 0xfc258ccb190966)) (q (w 0x246c6244ea5939a 0x3aa640388431d4f 0x3332755c03b1cc1 0x30e47294ead8eaa) (w 0x166c6224ad395a6 0x22e60e688b8988b 0x17aa729c22b0fed 0x47c6514eaf854a))) (q (q (w 0x3ace0e68ce49d63 0x2dda75ac51d1181 0x3aa44294b778b16 0x182432c4ea99112) (w 0x3ae620383189d6f 0x200275dcdf317c9 0x238c59c4ebd8196 0x1de440a4ebf8e9a)) (q (w 0x116a760c84b1076 0x10240284eb99d72 0x11b44374ec3880e 0x12846f9854a9d8b) (w 0x277459e454b871e 0x217c724881a967b 0x61c2194e4990ea 0x3b1e480804d0b92)))))))))) (q (q (q (q (q (q (w 0x3b2642f8c5b10d5 0x6ce0d980fd02c1 0x1082764cec910e9 0x181c5544ecb821e) (w 0x101c20480529d9b 0x20f46a789da80a7 0x3b3e18982f093b7 0x3b4644183f910e1)) (q (w 0xd761ae835707d1 0x28c66e380111461 0x3b4e438862110f5 0x21324edc9db1055) (w 0x200440b8d050e8e 0x2ca43e74ed590da 0x47c63d4ed78fa6 0x171c59e85c298f7))) (q (q (w 0x8e40e38c9a967b 0x3b662ce8a189937 0x25c276dcb391099 0xfe44694edd9662) (w 0x3b862ce88429dbf 0x3b62549ca931099 0x38844084ed9838a 0x374c4134ee38fee)) (q (w 0x62c058828e9dcb 0xa3e16d82e104f6 0x3b9e202848517a9 0x39fe23b83fd1cfd) (w 0x2862774c31908b9 0x9a415f4eeb87f2 0x3bb66e48b5f0c7e 0x20e2066c0cd14e1)))) (q (q (q (w 0x1d5448388511866 0x3bbe38a84209867 0x221c762cec510c5 0x3bce532881e9de3) (w 0x3bd620481191cf9 0x32ea77bc0cb0ffd 0x47c6614cbb823e 0x694261854c9987)) (q (w 0x3bee20487509df3 0x33c2097c0d5025d 0x22c44164d8d9b1a 0x11d422a4efd90f6) (w 0xfe45ac447587fa 0x3bfe428859d16fa 0x262a780c2eb0631 0x14946ed4f03890a))) (q (q (w 0x332e1fe8cca9e0b 0x190626584cd0c81 0x3aba783c47b16ad 0x40c2194eaf8a5e) (w 0x3c2e0b8861c9e13 0x65402d805718fd 0x16b425c80e3150e 0x12c41b184b898ff)) (q (w 0x38c2c08585145e 0x256c2ab85c8945f 0x45433b81a89e1b 0xf544e9411582e2) (w 0x9f430885c482e3 0xcde19b89548353 0xdde21883770ada 0x16c0c883370ac5))))) (q (q (q (q (w 0x2a3a19bc3770862 0x27341dd456d848e 0x336451a808d135e 0xc041da83d11782) (w 0x161c0e386af1092 0x91c6128a8f1116 0x20344338087008e 0x34cc0b84677878e)) (q (w 0xc041da8bc11122 0x161c0e386af1092 0xf1c4068087008e 0x7d2357c67710b2) (w 0xf440088bd70b46 0x1240b889d31122 0x21641e3880d010e 0x2f5a787c6af0cee))) (q (q (w 0x17b469980111782 0x3c4604380470092 0xb02787c6771e1e 0x199c31b80a71802) (w 0xf541f686f90e02 0x8c401a80111122 0x37ac11c882303ea 0x32c7888f0f1092)) (q (w 0x203443380870092 0x1abc33b8859078e 0x11e421842c18786 0x47c61d467787fa) (w 0x1abe2c0857d147a 0x300613d8cc70099 0x8a663c3c9153d 0x161c178407b80f6)))) (q (q (q (w 0xa744614f0f8b0a 0x230e1fe890f112a 0x39c2788c0c307c1 0x121474e4e7195de) (w 0x169a78ac4051e27 0x2f6c6464f17890a 0x3c6e18688f49e33 0x26d278ec1a10c7d)) (q (w 0x3c7e076846f099e 0x3c86218859f0b95 0x2122791c0d50f49 0x40c0264f259c42) (w 0x2db2794c2c11e4f 0x317a795c6cb0cf2 0x13442694f2d8cfe 0x134e6b1804c89a3))) (q (q (w 0x20e2797ca790709 0x3cc641287fb0c9a 0x210c41c850d0515 0xa2e6388d990b2e) (w 0x165c638c2990401 0x1db435086371e62 0xa2e626828b0ece 0x1a4c14b87290ecd)) (q (w 0x7f42cb8a368e53 0x224470285ce9b33 0x34ae0e58d2a9e63 0x159a799c26b0b71) (w 0x16c01c85af09ba 0x6646c94f358632 0x3cd41e48941012e 0x11f446386c700e6)))))) (q (q (q (q (q (w 0x183c1fe81cb1c8e 0x114c03e857f0c12 0x8e41268e00812f 0x1f42bf81cb012e) (w 0x25e23e83fd0066 0x66623a851f1cfd 0x115c73e85210005 0x159c02d80388007)) (q (w 0x13421883051a32 0x664001809709e6 0x72c72388c70d8e 0xe1fe847d0066) (w 0xc1418c868d0b5d 0x231c279804d0862 0x182430783fd08fa 0x16ba04bc00300b2))) (q (q (w 0x24409484570a2e 0xc02b80971a56 0xcc0e58e470afe 0x182430783fd08fa) (w 0x11f41fe8033143a 0xff45c084748007 0x14860cb8950812f 0xc6429081291cf9)) (q (w 0x387404b83c3193e 0xcc0e58e470006 0x3ca2001c3fd08fa 0x14746998a3513c2) (w 0x25542908cad0a12 0x253421884ef09e2 0xc341728313062e 0x1b1c70e898b012e)))) (q (q (q (w 0x25e00183fd08fa 0x71c51a8683146d 0x23d45ed830d03ea 0xb042ab85a3076a) (w 0xe740268431010e 0x231c36389d90602 0x17b400183fd08fa 0x2f8a001c0970c12)) (q (w 0x25e001847d0b46 0xc64290c51f1959 0x34363832b193e 0x10d40e48e470246) (w 0xff423e800301f6 0x16bc1f14097812e 0x13741fe84350746 0xc07d8acf09de))) (q (q (w 0x11f404b84750a3a 0x327c02d85208007 0x2d6447840978632 0x19fc3b38d988247) (w 0x159e3678ad08a43 0xed4016800d0615 0x13dc0a884f5010e 0x320c2c0857f0b96)) (q (w 0xd941da402d8c1e 0x7bc2df80111cd2 0x320c2bf802d0506 0x1b1c4b2860f0786) (w 0x36120f7c00308fa 0x292c3b684c50c6e 0x29121b2c58b0ba6 0x89c01a808d122a))))) (q (q (q (w 0x224443282990196 0x202c4108857108e 0x2ffc45445bf9a66 0x2af44cb87f70f5a) (w 0x19fc37e86370082 0x1d9c3b5876d0cce 0x23a463c297131e 0x16fa48ac7670d42)) (q (w 0x7bc1e383c307aa 0x16fe23e86c707a2 0x20343fe826b06c9 0x19fc4cb43659a66) (w 0xd40468b429283 0x211c43280cb132e 0x2546405882110ae 0xf0c10e824d07aa))) (q (w 0x1b1c0f785bf1d6e 0x116a0f7c3d108fa 0x26dc087830d1cce 0x1d9c350867f0412) (w 0x1ff442c808d123e 0x5bf8bda 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,1121528813870424245),(2,631424986238126017978182123670),(3,1148531167764930743),(5,107214598996147),(7,1040456320707346486),(8,139101912670389),(9,5608332646754361425925),(12,1603340847951945733),(13,75264155603631956639121576),(14,810737553594581141),(15,6198678030798056595509),(16,1873567822254096494),(17,13020446866),(22,626472924403031014967829037237),(23,106663500767378),(24,106663836401810),(25,8560329705972988919954),(27,960726097949411487549638254614),(28,864788446912544936),(29,13423018121),(32,153941828894725),(34,277331515939669825595971338244),(38,13691617436),(39,1062975421307985957),(40,106663500832914),(41,127008828154002),(42,113812473921682),(46,1148547113099509926),(47,1139541013624791229),(52,88521290514584),(53,1080961229026328744),(54,77380144857964063674138800),(59,1126029113553248419),(60,18522472469),(61,873797844385079445),(65,6936804533563037032601),(68,131957301846222),(71,1396185707231764502),(73,86871620378770),(74,100065759912082),(75,5192893615759984016062883554656424),(77,11806488200064943980569),(81,10330469446041131466772),(82,16710696967),(87,828761849185181853),(102,500916914047738641235938350876214505291780),(105,114912791199944),(120,1315079681447624741),(124,1139536612960870563),(127,8707908163811694452905),(130,810742502202319010),(131,1026915284316102818),(132,1026919682362613922),(133,1026919682631049378),(134,1026919682631073957),(137,1148524020133961878),(138,3763424048353619796005),(139,459396851423035396),(141,72846340749794557503545480),(144,1139547611097014425),(145,292188911735959661536245858342),(148,819750800968704162),(149,1035923583082487970),(150,1035927981531660455),(151,1035927981531652261),(155,1044962122310475815),(157,911162558709727166455712391205),(168,139104396091548),(171,7121258459103539544200),(179,1544805049456050286),(180,9224435015573008916643),(181,1058459173606678686),(184,576529476142686233),(186,572025879736934501),(188,15680214403342947164201),(189,125355802558629),(191,9445872513896586518699),(201,1044962122311000235),(202,105014904578210),(203,1044962122311016623),(204,9187564043226515554462),(212,9335178538108912672949),(213,504438345926279174),(214,136905372475561),(215,633898145016018457556510032024),(217,72846340749793457857699976),(220,594283158134536328401124917446),(221,126457663258823),(222,1080969475564880044),(232,1143997876893392920),(236,11363464596172608667668),(238,35667148961726999302799382),(240,1585337445967831113),(241,342312607295864836),(247,75264524642085775758131293),(259,3800358076045517463577),(260,1396185707164516374),(274,810740296265965623),(283,8228198220861722239142),(285,7121298996997744017558),(288,1121524415688654920),(290,869298094323679385),(302,4722929483404359933988),(303,3514697),(304,1062977070778040521),(315,14020102025497817817133),(317,112163139592373),(324,138551351550132),(325,39881586432818718529884390709990457382),(327,633901471185425953764293410992),(340,113812339941558),(341,139650863194294),(342,4316853399310570020889),(344,139651869827254),(347,8518928984571507348741329479401537),(349,1153058409375342775),(352,9372067511657896845438),(353,3449129),(356,7121303499498463723668),(359,9334921801040624099485),(361,1080994218402095276),(363,636371305011517603738155253896),(372,76171551088753261007118531),(379,178125917454405),(380,178127595208773),(389,1026932878649893058),(392,38690312232149738615906345),(394,75264155603635255375331496),(396,113263121064130),(397,131955422773448),(399,12987084339226262167621),(406,1049464071194730693),(409,614090803816416130059610685606),(411,77380144848956865963114671),(415,1067454278904684692),(419,589327771199949475862355165379),(428,193522637053984),(429,940940820015051104744204451844),(430,193522637054021),(432,76171551066228664860909738),(434,345768760220099970738854333329957825527832),(436,1153058407294886057),(443,77380144848956865963114672),(446,1044962122311262411),(450,38690312182605197462782014),(453,11806492703664705544217),(457,72846488485888830205403332),(458,1148554810352296158),(459,1148547113099608242),(460,1148557009375445199),(461,1387177408465379364),(468,1139536613967569060),(478,1076460377775333538),(491,1715941832946884633),(494,1121500773102297254),(495,2080991),(497,1126025815018348707),(517,5071218966085360156933259036893352),(523,316950433158352898087405191236),(525,13134568226422339960868),(528,108203214755541699464314918),(529,70428378623756191166537896),(530,1720501510083698750),(531,1144042955796766823),(532,619041959473772370093965615274),(543,39881586526907601681639954195216662598),(547,13208440772759499882534),(570,1085498367584018630),(588,114856808327464831859794012),(601,1071986469458493610),(602,9408970018003714105542),(612,13134563722822712467501),(616,14315182367886666760196),(617,61662153604879651886669980),(618,911162559152462536124746014761),(621,1824041417069395992),(624,132507057873052),(625,3416427),(630,139104127639708),(633,132507057823900),(638,1135039063399416036),(639,3121521),(641,1071983718196240547),(642,1135037413930598557),(656,1544840233895321655),(665,9408884439713913954479),(666,1080995317913796767),(667,628946084140271246017618886854),(668,1144046262788341919),(675,3547433),(676,188024408039497),(677,2596428236965737328271940244815945),(690,76169705909881701441347687),(691,127243279797535159152353305),(692,77380144848943670346997936),(694,1121502422235496605),(701,1945619917995524146),(712,1801508028521676852),(735,2865991524943676211201189823752208821197996087),(747,21269940117223320082347608765878370336),(761,4686036009554618843201),(766,309519166034519324155603066921),(770,140204713058485),(774,9408924972110560370878),(781,26105397252),(782,22971951976619962823475204),(783,459389154841640964),(784,108203214782563847118823494),(785,26642268164),(786,77380144655277889508679840),(787,96718788444595699803660329),(788,27179139076),(789,22971951954095916298928132),(790,24629084166),(791,9445872513898734166197),(792,2596457949340253387774216989442108),(793,193522637447248),(794,106691873031597622286622768),(795,3547457),(796,31133455745716408388345897),(797,1040432131384615062),(798,1026915284316119205),(799,1769956437951381508),(800,14610384316261950685188),(801,1909591120976560178),(802,76171071441878296795906217),(803,1860051525075484722),(804,26105479174),(805,2941257),(806,1441221704109432857),(807,1896080322094448690),(808,8376952117345945651267899935031302),(809,288260065180450839),(810,9187564045975294853284),(811,1085496718383685828),(812,1153058409979633848),(813,70377267453977),(814,1126029114828538034),(815,12654934852911363571720),(816,495453140528414793),(818,12987084350771134210073),(819,3449113),(820,13208364209916567371849),(821,3514649),(822,3547417),(823,89464679944441726964629529),(824,138555176222792),(826,4169419064357259911193),(827,1062976521022021828),(828,3383639),(830,188421),(831,3449175),(833,25703661638),(834,576530578204598334),(835,138555176222744),(836,1927605519486042162),(837,9150575967940103405749),(838,1085496718383702214),(839,9408965510005838586039),(841,1720445434923065399),(842,3449141),(844,316951037805770658742108856361),(845,3547445),(846,11474127033020337799176),(848,3449143),(851,3547447),(852,1711438235534524476),(853,3416379),(855,9261310487121687404713),(861,1720445434923499585),(862,25569230922),(864,106390194821357200147005444),(865,3285317),(867,1121528813937238197),(868,9445872486409130819656),(871,3449161),(872,3481929),(873,2695479),(875,2711877),(876,3219787),(877,508951291066630148),(878,477423346976653316),(879,2810177),(881,13134568225872584024105),(883,3514711),(885,3416411),(886,1878065923584966706),(888,114912656949447),(889,210015244755054),(894,3514721),(895,14020088508101866037301),(898,3416421),(899,3449189),(900,3481957),(903,2596462901704762542436816211296294),(905,3449191),(906,3481959),(909,3383659),(910,1044962122310148135),(913,5111756551216446610158013136617644),(915,210015244697665),(916,38690312232123349665751062),(917,8744675526429528965284),(921,3023201),(922,3984960646212582023209),(925,1819522427031158836),(926,38388006967750141965828144),(927,316946806196426608513774911520),(928,2596440602764017399259206200459302),(929,623994323835375601401323290684),(930,98967523492005),(931,96718788228420167971184665),(932,9224444022773874507949),(933,38688024574643933265870889),(934,1387164214929825833),(935,531488534281248793),(936,68915560935102388437794964),(938,3416445),(939,1026921882258309267),(944,3137905),(945,9187505471133934075928),(952,8486258940773246214184),(953,594281949503833087151874867264),(955,1540295948444819481),(956,96718788444595699669458985),(958,1062977070912282820),(960,62129588461641),(962,2080894),(964,125907638993091),(967,1544805048516313161),(970,136901277679640),(973,1153060608667066556),(975,1966192),(978,8560329705973391835302),(980,3023129),(981,11363757354887600840745),(986,35186586877958),(996,8781690634857503539346),(998,3137857),(1000,1044962122511458341),(1002,8518876980509690167081751462068228),(1004,1540295950592442372),(1007,1117024664687730799),(1010,1121524415688654929),(1013,11363716797751741530117),(1015,140754468823269),(1018,1080992566852010065),(1049,136354744139893),(1097,1117024664420122729),(1098,1040457421293019305),(1099,569491108309670555356087484476),(1100,26306805766),(1101,1073790980),(1102,594281343638898661648959307912),(1103,14020102025498287677493),(1104,4612194980714376503337),(1105,1720445434923434039),(1106,8523301092793580413097),(1107,3383607),(1108,342297762009759748),(1109,75566645434563579096678556),(1110,616565474637103347060052426914),(1111,26373832708),(1112,1711438235534327861),(1113,11437553318590417354777),(1114,2941239),(1115,1153058409174016169),(1116,1126025815018365091),(1117,9187379370342488735798),(1118,2941225),(1119,292188912105083718936683905074),(1120,9408965514404086792414),(1121,70126220964840976305021097),(1122,13355951676603929239594),(1123,3407821185875735650481302592225335),(1124,3383655),(1125,38690312209626245336907814),(1126,1121496924677259414),(1127,2695465),(1128,108203546810446375008264233),(1129,63778251530265),(1130,1139547610493231287),(1131,124825944775242850415198246),(1132,3137917),(1133,3137879),(1134,1148557009039884481),(1135,3383679),(1136,96718788444595699669344281),(1137,2924853),(1138,115758484511196181992644633),(1139,139101912703165),(1140,869299193969549462),(1141,2393611568569308744343827520045097),(1142,1153058409375342773),(1143,1148554809747972277),(1144,11437512784544570728486),(1145,4686004475007955542057),(1146,1121527164602982598),(1147,139105000104129),(1148,9445881521099398504638),(1149,1153058409375342761),(1150,1153058409308233897),(1151,1148554809680863401),(1152,139104127590556),(1153,35667112162810044870967337),(1154,3481897),(1155,14020102025498824769601),(1156,1121500773102297238),(1157,128452722261108885795127334),(1158,828762948695810071),(1159,8781695141208057634985),(1160,11806492703664235782176),(1161,77380587377136758183862432),(1162,1724948480029810710),(1163,4722659250934311739417),(1164,633900564601858820065830699161),(1165,176475978784793),(1166,633901773896640339969205616844),(1167,210015311880247),(1168,3416373),(1169,193522637447200),(1170,8560329705973794463902),(1171,1711438235534065717),(1172,9408924972660920434854),(1173,210565067309088),(1174,1589841045729755246),(1175,9445881521098727342287),(1176,2924841),(1177,210015311880254),(1178,2892097),(1179,210015244263486),(1180,70124818809618394554597512),(1181,76473450290568017609162921),(1182,89466672332408328242364424),(1183,138555110064257),(1184,28253282329),(1185,9334921797192333541524),(1186,1035953272043929705),(1187,1080989268317634665),(1188,84627500836372126210662420),(1189,9445872513898734166173),(1190,1044962122512498852),(1191,9371972920119112048681),(1192,623982233175181861813721464888),(1193,1148557008100188353),(1195,70126220762173494508462216),(1196,70126220802705891154796680),(1197,1153060609606951100),(1198,32644723813290777065725993),(1199,3947941025936226435076),(1200,104576031414252553503817732),(1201,104576031414252003748003844),(1202,1139547611097522360),(1203,14020102025498220863548),(1204,209465555779664),(1205,115458653790277),(1206,77378373745326066475860128),(1207,13208440772759567261734),(1208,111225344855152481691770928),(1209,111225898279995991999184969),(1210,1121499673590669476),(1211,11437512786193838170134),(1212,111225787599530449961615408),(1213,111225787599530449961558064),(1214,11437512786193838170150),(1215,210015311880302),(1216,1720445434923458667),(1217,594281948396884305549516906561),(1218,574474000778796584057216819264),(1219,1396172513696210985),(1220,1711438235534524524),(1221,1153058409375244457),(1222,9187302805307043135638),(1223,210015244263479),(1224,14093889002893308993643),(1225,75264192600692998406480008),(1226,911162558709727166457323200553),(1227,22951682073),(1228,732894659248564768110910160904),(1229,128658297356387),(1230,5152326320066995406403524295639092),(1231,2810167),(1232,619041959399944847107084877986),(1233,9224444023324234539210),(1234,1720444884563640375),(1235,3137895),(1236,3137847),(1237,9298240007367613456556),(1238,38387564029689900451643430),(1239,1585337445162647625),(1240,108202919607636519910039593),(1241,1585337443753140249),(1242,1042378157912797450335838183460),(1243,188021186420761),(1244,1153061709117513791),(1245,1153061709118554175),(1246,11363716799950966136868),(1247,13208364211565901963337),(1248,3121505),(1249,4722929496600915443744),(1250,130870057148278909912252424),(1251,12101573075741106839577),(1252,316951037621289730848450019383),(1253,14093889002893308993639),(1254,2892119),(1255,13577366650333239763017),(1256,188574834851872),(1257,576511334200827929),(1258,591806673925196236353848246467),(1259,114852675792886373922201692),(1261,93700163600222568689369188),(1262,1080994218402152605),(1263,571992890495352857),(1264,576530579211534406),(1265,576530578875932745),(1266,35667481124732908035522601),(1267,14093889002893308969025),(1268,1040457421158785193),(1269,15385116046008651669554),(1270,3481969),(1271,1153061709319880926),(1272,14020102025497213935669),(1273,9187550532427633672358),(1274,9224435015574619766895),(1275,1616862643493978222),(1276,3023169),(1277,9224389965832370176180),(1278,197370256605206),(1279,495453140528414790),(1280,1148557009375518942),(1281,1126024165750923445),(1282,9224412494276874133685),(1283,37783101282035264677027876),(1284,9445881521098995851486),(1285,911162558709718157057434591273),(1286,940905160429916523847199129692),(1287,210015244656747),(1288,15495828035648367591484),(1289,1148557009912447198),(1290,24093048902),(1291,9298280477634134351913),(1292,531488534281371698),(1293,1139543212782231701),(1294,137454121558163),(1295,9187564045975294607524),(1296,1153058409979224233),(1297,1720445434923409511),(1298,76471605598141849628164254),(1299,1711436584052072501),(1300,2617376772),(1301,1135039063198040173),(1302,1053947874310438973),(1303,1071985917756334243),(1304,626473225859614559696311394452),(1305,15436079223),(1306,17047142519),(1307,14094177263506701672566),(1308,115459500142646900101660782),(1309,911162558709727166457121873961),(1310,8523251547150365376681),(1311,7221117229246240740037890902106180),(1312,2596457949340253387774216989278256),(1313,1153058409173942441),(1315,193522570338384),(1316,93697912764109926076661782),(1318,25703145497),(1319,316951037805770682384629170224),(1320,819738699427684393),(1321,1071984270166999111),(1322,3121495),(1323,70126147164355531113824418),(1324,315282214042779673),(1325,6653432566578965844597690037501956),(1326,9445818460807802511536),(1327,96718788228421268288217113),(1328,819747501359243321),(1329,1121528263912783977),(1330,1117018059497611305),(1331,1071984270166769859),(1332,103669742715787666243502102),(1333,122605748281490),(1334,137454725652658),(1335,628943059833185560826534068326),(1336,500916914047738640328210968497114889371652),(1337,107599010154196811563966532),(1338,13134824933800324931652),(1339,115461271264294843723014262),(1340,139650863120447),(1341,14094348405793723777151),(1342,61149356000404803658362929197324181528),(1343,12987084339226731880473),(1344,131956362322120),(1345,911196412949619837479378837528),(1346,8338932739496235008195),(1347,8781708636060866953378),(1348,9224430507026988785826),(1349,9335002860335821774996),(1350,122606352302232),(1351,869295895300423837),(1352,576529477954830389),(1353,8855464081660016664640),(1354,96718788498638894929469488),(1355,11806488233050628235289),(1356,231455117066262),(1357,139654687866904),(1358,2031632),(1359,248),(1360,193522637054025),(1361,10330469446041131466760),(1362,1724943536254369842),(1363,631424684154186520116147323030),(1364,140754468823233),(1365,126450682921004),(1366,1474612),(1367,139653278523492),(1368,8376907545761727842980796240543748),(1369,1878065923584966709),(1370,1376296),(1371,18589204484),(1372,21810511878),(1373,38689795655735291723309097),(1374,23623368721),(1375,111225861386506745001091113),(1376,9187527992980496220224),(1377,208915800236085),(1378,1477290636524453895),(1379,4686036009554618974273),(1380,1153060608599883932),(1381,14094393464882962890879),(1382,111225898279995991730724941),(1383,1085497268072390820),(1384,99135754491495030840434713),(1385,4868370110340477774517897425830024),(1386,756688303973269527),(1387,1153058409979617464),(1388,7464243680950084947618390249357316),(1389,11363716797751741489193),(1390,1121502422502916120),(1391,8855491103255029473344),(1392,8855491123046238773348),(1393,11806488226453558566953),(1394,8855473088856519991360),(1395,61147084234341282243797929755676819460),(1396,10920940896786378424337),(1397,292188912105083718936683757604),(1398,616563055457095872614973587604),(1399,11544125607),(1400,1139539913912131748),(1401,1062977070912282788),(1402,9372026982009962094644),(1403,8855473082259450224692),(1404,1053941275630002228),(1405,35062907520951454840463410),(1406,419248647587059743590381569159971681124356),(1407,83564494454788),(1408,16710303751),(1409,1121528813735911607),(1410,28253675593),(1411,9371756729744946544756),(1412,129757876101321),(1413,70377133441077),(1414,1540370722752495742),(1415,14093889002892570714174),(1416,99135754459968184181399577),(1417,99136086640974748669255705),(1418,4722929494951648108597),(1419,572025880072085557),(1420,75566645434564679346725034),(1421,96718788228421267482812441),(1422,9187541525228378931364),(1423,38690238436166247408959561),(1424,30528070480676712874033156),(1425,911162558709718157057434427433),(1426,188024407769095),(1427,22952198151),(1428,89468922835185321613008913),(1429,13577380161132323209233),(1430,732891939054749636707095986184),(1431,128453091209504457738747977),(1432,3023205),(1433,15435874308),(1434,1490998),(1435,27716804678),(1436,13134590746069744132137),(1437,2064508),(1438,5192923331761425247986971185774772),(1439,125351037075500),(1440,1080967826297438376),(1441,12654718653737749102600),(1442,1477290635920179217),(1443,1387199403328471093),(1444,8892389116999288766630),(1445,113262516879511),(1446,9187518980837935972488),(1447,1711436585461653569),(1448,316946806270227100554290962473),(1449,1878069771674361921),(1450,943348092852287876447051620393),(1451,8707908163813707784361),(1452,1400684363083694130),(1453,4353954072832996950038),(1454,4316853400959837462553),(1455,34154958601973392925048836),(1456,3800358077694784905241),(1457,31133455777243253436629017),(1458,103669742931986839857840166),(1459,3837386691973973590038),(1460,846777897163571353),(1461,130307900350620),(1462,22952075337),(1463,1585329197415997505),(1464,210018935758913),(1465,572015983528304710),(1466,316950433342874385868319850546),(1467,4612194984565687418953),(1468,16040845470),(1469,9445881521098190209182),(1470,11437260579666835947545),(1471,15385161086953331589185),(1473,72846340790327503502999688),(1474,93696436785893249061896230),(1475,9334921795542864658580),(1476,130870573657116822674391062),(1477,103671550775930616767987734),(1478,3800358072197092548633),(1479,309519165702432888234212499497),(1480,9408924972110828609702),(1481,111225898279995991663386672),(1482,911162558709727164256219570217),(1483,3121473),(1484,11843386224801097809980),(1485,2596457949340068717646204941828144),(1486,69520023853916902279889046),(1487,76773431130070601960316980),(1488,69519433486040152369455250),(1489,1080969476504428716),(1490,1139547610493231288),(1491,828762948696006679),(1492,4722929483404963913760),(1493,77378373754333815150731415),(1494,1153061708111863998),(1495,3726584599003481112582),(1496,121506840690840),(1497,1130506872912519316),(1498,11678343333),(1499,1080969476370210990),(1500,13826089157),(1501,1067478469435760834),(1502,623994323835375601402128957492),(1503,767592343199653063989620260905),(1504,16980353196),(1505,8855491124149307170868),(1506,72544183153923134986141748),(1507,105013562237074),(1508,7785354762053322211474),(1509,819738698890780713),(1510,122609707712663),(1511,9445881521098727104687),(1512,1148557008704118959),(1513,77380440019353652018593846),(1514,8671014676765800259753),(1515,77380587539282837779161236),(1516,1153060608600146101),(1517,15906611389),(1518,309520072839573508968824709161),(1519,309519166034501308106014162992),(1520,4764860420),(1521,1044961019980849315),(1522,13355951676603929239626),(1523,9445881521098995540143),(1524,1153058409979240617),(1525,125356406186101),(1526,1720480069606957174),(1527,1044962122311188519),(1528,4722938503800572854322),(1529,292188911735959661536245858329),(1530,22952271894),(1531,1026945523302072517),(1532,197370861035630),(1533,13134644789265474297892),(1534,8560081976655388672039),(1536,61662338072320388378099860),(1537,1153058409308528824),(1538,9445881521098123124919),(1539,230905965191223),(1540,8458220421367664541708856381472869),(1541,108203214782563847118823462),(1542,70126220838741285646262440),(1543,878300893853974677),(1544,1927605519486042165),(1545,93696104703966975753502742),(1546,1148557007965921461),(1547,13208400238713586335751),(1548,31133455745708161044389913),(1549,819753550150434983),(1550,1711438235534458933),(1551,815249400431673497),(1552,11806479219254303842345),(1553,14020097521899197530204),(1554,1121528813735911605),(1555,4722938504898205433878),(1556,116012302827723),(1557,732891938021772498227228344345),(1558,15532680960609324802084),(1559,573066081850885121093778439421687280902152),(1560,11437553347727542640678),(1561,69290755839559980299298135564664758364),(1562,9408708772937415934118),(1563,584376917884683553083911110818),(1564,131405465313438),(1565,574474002033287802400930152614),(1566,292188911846802260512756613161),(1567,138546786729990),(1568,8855513644349823500479),(1569,15385651971065773834314),(1570,886437609876110615935302811703),(1571,1080973868778971237),(1572,1441220604597821465),(1573,96721149938648736873816116),(1574,12215287859),(1575,31435871780650792790573081),(1576,38387748726843908242784306),(1577,8781695141208057634991),(1578,13691871431),(1579,9371999958213174616116),(1580,8855491096657825472564),(1581,1612349146651205705),(1582,107212988154007),(1583,1540287702308937753),(1584,1720444884563665006),(1585,76775645036653103243755572),(1586,75566571647587285130903714),(1587,13825851550),(1588,136355549028477),(1589,2596457949340253387774216989540432),(1590,1135028615018684581),(1591,6198682539346090704949),(1592,93696437024584029312532518),(1593,70126147164348934111248553),(1594,130306222432404),(1595,77380587633836988806045844),(1596,8781695141206715383966),(1597,77077581330128137985908905),(1598,950362887616233629),(1599,77077802709081866437550252),(1600,1153060609606951093),(1601,9445872513900143673525),(1602,11806425149670294888473),(1603,139104932946113),(1604,4722938498853173518374),(1605,13171538274111136899113),(1606,1153060609606910133),(1607,208915598417973),(1608,8744675525879773077668),(1609,1071985918092066983),(1610,8523224525002509721750),(1611,9445881521099196866719),(1612,38690312232148091160625184),(1613,9408961000904961990831),(1614,1031425481885638804),(1616,1080961229026295973),(1617,594281343638898662748470952072),(1618,4612208471722451992601),(1619,1040435979809628329),(1620,1711471770840572020),(1621,4739256843879305619504799390590219523744645128),(1622,633898146676441610717519790248),(1623,1076489519061254295),(1624,927847638929694901),(1625,23221330012),(1626,235853834747936),(1627,1148518521434792083),(1628,1148557008368713906),(1629,9408879922918737764521),(1630,1139541013222138045),(1631,6653254344320476361908790487744582),(1632,13020618931),(1633,1071983720276615337),(1634,1148547113099706558),(1635,1646745),(1636,1040457420152053829),(1637,75566387153116153976996021),(1638,27917738009),(1639,8449527626197978390676),(1640,732891939054790169103742320648),(1641,15436529783),(1642,17047535735),(1643,1144052859924906113),(1644,139654890127489),(1645,1080990367828803655),(1646,911196413097328924447967518744),(1647,76775645036653103243198568),(1648,76776087785534671073902716),(1649,14130714902957698392089),(1650,1126026914529951907),(1651,9371999958216395841636),(1652,13208440772759567261769),(1653,886435798775308937215613927524),(1654,7121289989799294681252),(1655,918840439138066596),(1656,792351145461631672921854099518),(1657,9224444020573777477795),(1658,108207494967673684744871988),(1659,1144013270056673332),(1660,1148531167496429731),(1661,15975389310328653553689),(1662,139653413257335),(1663,4686036009551195873305),(1664,628949710769921915493649711220),(1665,107598235323386771133603876),(1666,8412580081106571526193),(1667,594280739471127756712449343600),(1668,139654084427905),(1669,138552223989949),(1670,138554572800129),(1671,1144052860462170241),(1672,1139516820879220884),(1673,6936791021115222990996),(1674,131954281291901),(1675,9298212981914779746415),(1676,113263121064133),(1677,138553767395445),(1678,68915892985504563731906708),(1679,76776087731461784570167414),(1680,828762948898160788),(1681,14093884494345141018686),(1682,1144052859253260407),(1683,108207716346633461786214464),(1684,9372026982006338330733),(1686,103372013050144048399908886),(1687,138555109965941),(1688,7121289989799294681236),(1689,139654889734273),(1690,7527140876319328641172),(1691,940903345712733296570326089820),(1692,105565196886077),(1693,136355549544577),(1694,9445881521098123108527),(1695,108208159095515029616263292),(1696,824258248953856148),(1697,131954281291903),(1698,138555109671041),(1699,93701048998901009083236414),(1700,9187347846801680384148),(1701,1080992568865448047),(1702,792357794553639553382315163710),(1703,1026926274868142135),(1704,9297969753449839763493),(1705,1053947874444656703),(1706,1135012667737473087),(1707,1026926276680384575),(1708,1135007170179334207),(1709,1616862093134118974),(1710,14094366420188609372266),(1711,1540369626462486652),(1712,72544035706077933556703296),(1713,6936804533563976687785),(1714,623991300413976876711884587073),(1715,115461271246280445213532278),(1716,9224435015574619766959),(1717,7121258461852318597268),(1718,106663500767381),(1719,1080969475899916351),(1720,1540357529821167670),(1721,1540359725622575159),(1722,1540357526599286839),(1723,636371306339701190894801985672),(1724,115461049885357058257051766),(1725,13614165544744260255752),(1726,579410346246123166311272841322),(1727,594265626717547729610062332016),(1728,911162559152462536124947824688),(1729,900825487113781311),(1731,115461271246285942771671158),(1732,1126024165751013559),(1733,940906974040006874675475808348),(1734,792351145461640695515882455142),(1735,619045283687622302266452934804),(1736,93095774639526633083830374),(1737,8523251547150365376687),(1738,9372081028500267327595),(1739,115461271264321232002080886),(1741,230906032521248),(1742,1144050657680343103),(1743,139654621298817),(1744,1144050660901650561),(1745,1080989263552553060),(1746,9371756729744946618484),(1747,9187347846801680384164),(1748,1932114616470175817),(1749,767592344971126032294111789128),(1750,1135039062794477680),(1751,1053947874578931818),(1752,1873567822254096449),(1753,125909316329618),(1754,8485961682854189867049),(1755,1135017065582485575),(1756,1544803397839364149),(1757,76776087785515972530503783),(1758,1414199006632255530),(1759,71637525831346041698820274),(1760,7464521016092211420151063285416040),(1761,62266800982128803282567318),(1762,107599010113662765448470569),(1763,9335178530961013440693),(1764,11806492703664705568785),(1765,9445872513898734256309),(1766,1477237859294978065),(1767,115459500133639700846919732),(1768,193522637176849),(1769,1860051525075484725),(1770,940910599267759072385698594840),(1771,15385093524711979917386),(1772,38690312232151390903615541),(1773,9445881521099196784815),(1774,1477307135037341713),(1775,1121500773102297127),(1776,7121289988698977624212),(1777,940906973818645945790961188956),(1778,623997346445266222128456769692),(1779,1080969475765698621),(1780,170428664832025),(1781,1031424932129874068),(1782,1053925882802479137),(1783,767593552125670840301001302066),(1784,767595366990482119991485136999),(1785,3023211),(1786,93696104699460626541756441),(1787,824257148703932567),(1788,9371999958214516793416),(1789,828762948897120277),(1790,9408965514402811355319),(1791,564559297605601783394453438615),(1793,9372026978706796634212),(1794,9372081028500267327591),(1795,1724948480633774105),(1796,9445872513896586518693),(1797,8634103146174741323828),(1798,1080969475765837876),(1799,1035933476069449830),(1800,1026926276814708836),(1801,21270224090765416260302434594978152489),(1802,9445818460807668277424),(1803,231455116623876),(1804,107599010113662215692558372),(1805,864774695164502069),(1806,1153058409375260853),(1807,864791194214326296),(1808,4362526745),(1809,9224435015574619766949),(1810,810731500172943415),(1811,1148554809747972280),(1812,188574835138615),(1813,1080990367829262441),(1814,93998668429974482205466665),(1815,1144019870549024820),(1816,77380144848956864285180080),(1817,1540357528612962406),(1818,96721445131589912500363336),(1819,11806492703664571351057),(1820,122608969900226),(1821,1026920780799967297),(1822,125732085710593518691868713),(1823,574473698252265855907775398024),(1824,574473699912481836888856273032),(1825,9187541524128665608361),(1826,792320315381066004991995879449),(1827,9187509997278986649769),(1828,886435798775182818832452173879),(1829,115461787854199198374084718),(1830,1148554810351853737),(1831,115461787800175793920598116),(1832,1044961022799544493),(1833,6198790591647723200536),(1834,1026924630970269861),(1835,8855491123049795526708),(1836,911162558709727165907366060073),(1837,871582331840061643264327942250),(1838,1153058409173934249),(1839,9187406390848056967318),(1840,75264118804708954893262984),(1841,792336032412908225546835918900),(1842,93700163600222567883661412),(1844,633898146602654634422681567400),(1845,76773431130070052338827329),(1846,128649974612012),(1847,127243501266566929411661865),(1848,75566534713553545113993383),(1849,70125077064037075755761816),(1850,70126147164355532120555688),(1851,1067478468093321378),(1852,886434589775576235609181421666),(1853,911162558709727166457256091689),(1854,1044962122311262374),(1856,1026920782679015475),(1857,14094393464880949616712),(1858,1139547610426122409),(1859,9372026982013183320164),(1860,8855491107653075984456),(1861,93701122785877303921459262),(1862,93700163555185471024562238),(1863,1044962122311393487),(1864,27918254150),(1865,1121528813937238199),(1866,943348999731138044204811821097),(1867,623982233175118802620966117477),(1868,594281948396992400739753869413),(1869,8560329705973593170078),(1870,75264192600716638376313001),(1871,70126220951337324852560030),(1872,1035933476069548134),(1873,4665449442890753062651164967305266),(1874,188574834753568),(1875,68723839262745),(1876,9298239982625514258544),(1877,616563661248256823829464424600),(1878,25568927769),(1879,9408965506706229878959),(1880,4868352778877179779426981237825672),(1881,1126026914529992867),(1882,9408965514404086735070),(1883,1148554810352263352),(1884,71939646596776959445368998),(1885,13614206093635862962250),(1886,1026904284635602977),(1887,4169446101348187021353),(1888,6490866307219403400793224450211900),(1889,127008828022930),(1890,1117018065336148073),(1891,626473226302449032197855346844),(1892,108207494967689079249813610),(1893,108205022599511867673845830),(1894,140204713009345),(1895,69823804956933137469309123),(1896,1135035764259651683),(1897,7261726629408744745081686582952006),(1898,6490965353303247542641548289933372),(1899,89468923177520469366997009),(1900,63778251653175),(1901,881482223826967479481662873641),(1902,107900798851212251461328944),(1903,522476387425509401),(1904,131953610121328),(1905,819747501359243304),(1906,124828675235647578654392384),(1907,1121525515335098537),(1908,71939609680759268614619302),(1909,4353954077782879813682),(1910,65304815980953965806594515873294237700),(1911,128452722234086738140643366),(1912,1117024664285675625),(1913,1117018063188664425),(1914,1044962121035882659),(1915,900803493190180897),(1916,911162558709727165907567386669),(1917,571997215297214292179675316372),(1918,114857251058329800143585372),(1919,38883813386585307255773742950441697305),(1920,113263322398919),(1921,1153058409308135593),(1922,9445881521099398111407),(1923,8707903660214080413865),(1924,8707908163813707784365),(1925,22971951976617763598893060),(1926,9335178533711067709628),(1927,909835989534924979),(1928,14966964375),(1929,9187519004478375608489),(1930,9187537021625664159913),(1931,1153058409308160169),(1932,9445872513898801242293),(1933,1121527164602982471),(1934,118779765974997436832284676),(1935,1042383296179572205836602613801),(1936,626472924218568081130238017724),(1937,70126220951334025914785955),(1938,1144014369366482969),(1939,1031436477001932956),(1941,22079660105),(1942,1896072072871206937),(1943,5152207463313457604672643712999494),(1944,945862966101816006412774326375),(1945,14020102025498287898689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25564c789a91bd1 0x27664aa83d51015 0x27644488ea71019 0x1b1c1e1803b0b7e) (w 0x288412589651c9a 0x1a4a4ecc1ef08fa 0x211a349c891149a 0x92c4b289d907aa)) (q (w 0xf724ecc3c703de 0x3041574a458182 0x1b1c6538c950236 0xec23e8eb7038e) (w 0x8e408dc3c70786 0xc5c5334a4b93b2 0x85c28f81250062 0xf1c0e380931cbe))) (q (q (w 0xc525875708fa 0x224228fc9d90472 0x8c40514a4d87aa 0xf54405882110ae) (w 0x14241868a668147 0x237c33c85cf077e 0x1d4403a80a30cc6 0x242409280310116)) (q (w 0x17b40e3823907ba 0x7ca051c5951c3a 0x12cc0bd8aef02fa 0x1a3428b84e105d6) (w 0xe7404385890b5e 0x30ec09280310ea2 0x71c3638a4d0146 0x11f41e389651d6e)))) (q (q (q (w 0x292c3ab851f1d86 0x28e4ec82390006 0x3b0c029805518f1 0x1a4c42340538812) (w 0xd94400405590ae 0x28d453080cb12a2 0x162c506436594f2 0x1a341b28857109a)) (q (w 0x1bf41f683b7061a 0x1d943b5867f0eaa 0xd9651a8a370ece 0x1ff441c8521132d) (w 0x263c06587fa89c3 0x147e37c876707da 0x263c284800f08a9 0x1fea007ca351c96))) (q (q (w 0xfa41a880cb118e 0x1bac37e83cf07da 0xc3400787650ed6 0x254428f867f076e) (w 0x3e51a84e114c2 0x212444881711019 0x2a2007c00f10b2 0x1be43338c2f1bf6)) (q (w 0x8c4065803507da 0x208c4a7880d10ce 0x22c5fa44e1838e 0x147e2e982911212) (w 0x1be437a867f11be 0x29cc6f645218b2a 0xedc186831f0d1a 0x162c1f687070cfe))))) (q (q (q (q (w 0x16dc15a85d2863f 0x11c418f87590ece 0x202c3ff87f70b16 0x14841f680cb1002) (w 0x1d5c00784e10b2a 0x169c2f683c70786 0xc0518eb712ca 0xd6a15ac47d0d8e)) (q (w 0x2ebc49e431f8eb2 0x2fd4045809d042e 0xfb418f82c30cfe 0xd4290847103c2) (w 0x204c42c884b0b16 0x1e2c42b87fd109a 0x71c15a87db0f6e 0xf1c1e18757001e))) (q (q (w 0x3adc4b285a70bda 0x11f436380030146 0x2762ca8c26801f 0x20f208dc11b001d) (w 0x162c1dd8801011a 0x241c2df8838856b 0x1d9433f8755056a 0x3c0018a370ece)) (q (w 0x46c51a83c30076 0x3adc2d385ed078e 0x3e23e86c70146 0x203202ac0551015) (w 0x3c42c884913a6 0x3adc05186c700aa 0x11f42d385ed12ca 0x1bda007c11b078e)))) (q (q (q (w 0xf5c69b411b96fe 0x12ba18fc84d1002 0x37b442843d798aa 0x32c08d83ec89c3) (w 0x11f436383648237 0x173412680a30006 0x16c4007824b0472 0x14864cb880086cb)) (q (w 0x1be21b2c3c306c9 0x28c08d45bf9282 0x158c25d89888cc7 0xfa437083870eaa) (w 0x167404685bf0776 0x216441c86090a3a 0x28c23e86c70cc6 0x158e1b2800f0472))) (q (q (w 0x16c405186c71ba9 0x198e007824d08fa 0x116c656818d0ad5 0xedc1f4830d070e) (w 0x1d643ae867f0dfa 0x182428e859d0cc6 0x1b1c2b1880d0ff6 0x92c11c80a308fa)) (q (w 0xd961b2800f049a 0xe21c3c5ad1345 0x19a2069c0d30096 0x17ec4f1456397f2) (w 0xc9c21e8b928cc7 0xb0c36789ed1332 0x32c1f986f90df6 0x69c233838f006a)))))) (q (q (q (q (q (w 0x1a4e79589c6887b 0xc041da8bdb086d 0xef422c48c7873a 0x24f61fe88f5077b) (w 0x2c8a4a0c2911bbd 0x34c656494f8986 0x71c63940d380da 0x156699805492cb)) (q (w 0x3a097c12f02c1 0x267c60949a38496 0x8840468c5f13b3 0x188c3204a0d8222) (w 0x190614f82188c47 0x59e2ca816717e9 0x28562cc8a150889 0x178a481c1c31205))) (q (q (w 0x15e47374a4b8b5a 0x4442e8870f0ece 0x5042a28c0a8ba3 0x23da0a0c67b0e22) (w 0x13b42e44a738b52 0x2dfe2858e7a9647 0x2e0642d84bd10bd 0x13e615804f15a1)) (q (w 0x17ec2c584cf1311 0xb8c0c2806a9727 0xa8615182a11762 0xb742f380b31519) (w 0x10b404142a18542 0x91c30189191202 0xa8413e85a90352 0x91c0d4827d182a)))) (q (q (q (w 0x1162041c6030b52 0x2172150c7a505da 0x199640188770cca 0x210248cc08709d9) (w 0x7d25d7c80513a6 0xe0c2f34bf98472 0x21325ffc2a90bca 0xa9c6334c279c76)) (q (w 0x14fc2a182c698e7 0x206c11f88408a7f 0x24761b5891c98f3 0x16ac64ac5c30862) (w 0xc9264fc3ff09ca 0x241436889990e3a 0xf54635432588e6 0x389a635c38f0bf6))) (q (q (w 0x304c3d94d2b891e 0x278269bc0270052 0x330c18685090b2a 0x278672e85ed112a) (w 0x319a6c2caef0971 0x31ee15282a718f6 0x366649988db17e9 0x367a6eac0d50251)) (q (w 0x24ca6efcd450b52 0x19fc1dc4ded9352 0xf842994dfb8eb2 0x380622f805b00ae) (w 0x47c65d8cb718cd 0x32de4438ec51de6 0x2442f285a30429 0x16142be8c67054e))))) (q (q (q (q (w 0x101c02983fd196e 0xea71dce0108be 0x8fc7588217015a 0x298c47f811f1976) (w 0x14c1fe8cb71c76 0x380422f8585080e 0x32c1ea8ba880a7 0x2b641888071112)) (q (w 0x200a5d4c60b0575 0x32de427883f1bd2 0x2bfe3bd87cb15fd 0x57a5a4c4051691) (w 0xf1c5f4803b025e 0x3441e5412f8926 0xe7c1ce87c881a3 0xdb46b583b501e6))) (q (q (w 0x10144d585070e46 0x11ec2408243067e 0x8c1a48a868f93 0x17c4a18de10396) (w 0x90c63385290f92 0x346243848501a2 0x161c22e832d0769 0x10142758bc11286)) (q (w 0xe74774432d867e 0x26ac283836d076a 0x16c295811d065a 0x1204121833f080a) (w 0x142196c47b090e 0x161c1ce8d6b01e6 0x12941da8c67143a 0x141c3e4836d0a52)))) (q (q (q (w 0x90c19f84051356 0x146196847b0902 0x13b402f8bc10171 0xcfc19680d100a2) (w 0x33c05c40518486 0x10a422c85291872 0x2ed41da82fb05ca 0x37842c381cb0046)) (q (w 0x17c5e0894303f6 0x10142d584e509da 0x17e0288243067e 0x34d428385170e45) (w 0x33e121833f199e 0xe746b580f30065 0xed2068c587073e 0x7d469a8bdb06da))) (q (q (w 0x31d4067432d8486 0x1440688bd500be 0xec0ae4051880a 0x1c8c1788ecf08a6) (w 0x2f542c3804b06c6 0xec49c405f880a 0x33e1b682fb009a 0x3b3c068c4a708a9)) (q (w 0x6c40b0803b0626 0xcc067805f009a 0x21404084050486 0x7242c3808709da) (w 0x211202fc05103d6 0xbee44788090cb6 0x2f4147433f9a1e 0x2a3416c428f85c6))))))) (q (q (q (q (q (q (w 0xa3c30b82a3198a 0xc4787834918ce 0x6c40ab811d089e 0x214276804d0076) (w 0x7241218051010e 0x121424384810396 0x2a144f7403184f6 0x161c2c28607069a)) (q (w 0xac403482d8823b 0x3c3c08e834d00b2 0xec0ab844f089a 0x8c60081b1010a) (w 0xc427e89dd0a02 0x71c0e4824304f6 0x11ec24384810396 0x4762c3868a8063))) (q (q (w 0x1214243803106de 0x21401d81568063 0x19141748051089a 0xdb4185848109fa) (w 0x1420abc48708f6 0xec460040519232 0xdb40ab805113ba 0x90c240847b0062)) (q (w 0x21406740318b02 0x27742808c010312 0x146121830106da 0xec767837d0699) (w 0x55e28081b102c2 0xd8c1b78ecf0239 0x55a08ec5870b0a 0x14046008189010a)))) (q (q (q (w 0x1444f489dd023a 0x161c12188f7174a 0x7242c280330b02 0x146018805f0396) (w 0x115474d8557051d 0x6cc01d83131d9e 0x9ec600804d010a 0x161401985870486)) (q (w 0x6dc28281cb0392 0xc402f89e909fa 0x7ac739411d80a2 0xdbc76783b5010a) (w 0x13f40db811d06c6 0xcc2c3824313d2 0x17c0e581c90b0a 0x33a08ec0510062))) (q (q (w 0x1414600808503d6 0x14408e830106da 0x72c018803300be 0xc612185850392) (w 0x90c547827b09a5 0x90c00783ca8067 0x162435782fa80a3 0x14427e83971a1e)) (q (w 0x2da41b184071d9e 0xcc1b689e90486 0x2dda02fc031073a 0x219c4398891149a) (w 0x38a441e40cf9116 0x308a08ec58b056a 0x174c6ac811d07aa 0xedc33f87590ece))))) (q (q (q (q (w 0x3a742f68a35019e 0x13f41cb805f11da 0x3b3c178830d00a2 0xd8c25d8407073a) (w 0x2da4019836d13d2 0xf2a028c2430062 0x3b3c028805f890a 0x3cc0118407073a)) (q (w 0x7d40f98b690102 0xcc1b683630486 0x32c465340518062 0x121416b88ec819f) (w 0xe5c19f411d8486 0x12045c1415789fa 0xec067811d02ae 0xcb418b808503e2))) (q (q (w 0x101c1ce8ecf05e2 0x27a41b182430046 0x144018803306da 0x2041cf83b480a3) (w 0x12040db8158819f 0x12ac1d28588823b 0x7dc072811d09fa 0x14408c80f30812)) (q (w 0xdbc06789e90486 0x146018803306da 0x90c13e8b6900bd 0x47630888ec80bf) (w 0xe74767805f0d16 0x7cc0798023080e 0xdbc067805104fa 0xc4019836d06c6)))) (q (q (q (w 0x59c44740318486 0x16c29489a080a3 0x33e00c879080bf 0x3420abc7330aa1) (w 0x346202836318aa 0x17202fc40500bd 0x56620285271b0a 0x20120d8c1671019)) (q (w 0x1320d9c80d0a1a 0x10cc21881030612 0x2e605d80b8851f 0xac6651805715a5) (w 0x262216bcc550965 0x1a2174c3d50d7a 0xdb439540af815e 0xc2e1fe894d0866))) (q (q (w 0x35b46d983010869 0x34841858b9d00de 0xf72037cbe3038e 0x2e7402b80c10256) (w 0x21ea196c1c70472 0x1fc011433f9e62 0xd361c78a7e80ff 0x1fe470688271052)) (q (w 0x18041a6436d9062 0x10a639983e8869b 0x212a23dc9dd0b89 0x29c2240c8610c02) (w 0x5d442e44a5959a 0x5d6430886510b6 0x13a255c78f16d9 0x69c2398a0b0976)))))) (q (q (q (q (q (w 0x16402d82ae89a7 0x13ae1bc84b880b3 0x26c2091c1c50245 0x346473a44ed916a) (w 0x140673e84590f4a 0x26ba03cc0790151 0x293458f45059382 0x10243d245079122)) (q (w 0x159c37c452b801a 0x15bc4fb86688acf 0x1d844f346178ae2 0x63c0354645972a) (w 0xea035c2dd05c6 0x123c72084350676 0xffc26e86548677 0x319417380228cab))) (q (q (w 0x265a173c5810396 0x22c04e46bd933e 0x1c8e3aa85b8813b 0x38723e4c611116d) (w 0x14d45bc48b58912 0x180c29ac5e70bca 0x1a9c4c349198b52 0x22c0b349398e32)) (q (w 0x283c3b08abe9343 0x293618688949357 0x3cca538c4731729 0x43c2804a859382) (w 0x13ee27d8f0896d3 0x128a03ec07d0045 0x2dde2b884c302ca 0x8a5bcc6a1180d)))) (q (q (q (w 0x2e125c1c1c90396 0x60401c4b7996f2 0x35543424337866e 0x2ed66178d9a972b) (w 0x29a60468a69132d 0x1d9c5eac6670151 0x301e247898a9803 0x27f2617c5f713cd)) (q (w 0x3141f049fd861e 0x31d677188129873 0x22a2651c60113a5 0xdf45dc4cbb96ee) (w 0x139457884311c46 0x142447a4bb98b56 0x343e77b884a998b 0x1972322c4730c89))) (q (q (w 0x40444e465d8b56 0x4047838161030a 0x23a44ec3fd0496 0x265c11486e90d4e) (w 0xc346624d35811a 0x269e4d389b0998b 0x11ea65dc3431975 0x8a4709447b850a)) (q (w 0x280c11b8eae9aab 0x1ed601a87b4846f 0x35ae5b7873314e1 0xd32173c1c905cd) (w 0x1f3458d46358c6a 0x11526c2c2950d76 0x16ac59143bd877a 0x128c12c8c849647))))) (q (q (q (q (w 0x1cbc39c84e30c6e 0x15c42858b7f0bae 0x1b6a12cc1a70196 0x4f46004b7f84d2) (w 0x4f60658d850d76 0x2f1e1ee8bc71199 0x2ba5d0cba11739 0x71c10a89130176)) (q (w 0x6be02b81ae9227 0x179c600c2a318cd 0xddc19b84329b37 0x183c2448376866f) (w 0xf0c718437789de 0x15f42e18e151b67 0x13bc307848906ee 0x209c710882486ef))) (q (q (w 0xb543cd4de18ff2 0x183c2d38153066e 0x122427784330862 0x24742e1479b86ee) (w 0x287c0a98e68923b 0xb54026836b06ce 0x170c2e280b70306 0xddc3cd857d0b4e)) (q (w 0x54e307848909de 0xb547348a21050d 0x2dc0258e1506ce 0x36ca143c60f0b4e) (w 0x2dc143804d0306 0x2de30785c30b8a 0xba143c2991a45 0x3142f2402f8122)))) (q (q (q (w 0xb560e188368123 0x23021b3ca5d0731 0xdae63383e10a4a 0xdde2f280c513dd) (w 0xe6605b84f71781 0x1f4a277caf91055 0x39c1a188a9137a 0x37bc0ad84a102ca)) (q (w 0x43c01482630082 0x1c7c336869b0d4e 0x193c2bd81230d5a 0x209c6f487f88a4b) (w 0x1fe23cdc9db0b1e 0x309a4edc8271c42 0x14944ed89ef8b1e 0x2fdc4fd4525989a))) (q (q (w 0x286252ec3b51776 0x20ec57cc30f0b1e 0x334c412883f107a 0x348e2c788d297ef) (w 0x276c2928e1f1a9e 0xec4cd8cd317ee 0xf0c28485590a3a 0x54c5ff836b06ee)) (q (w 0xa0413284df0976 0x313405b81510b8e 0x4841cc8c8317d2 0x149630785a7043a) (w 0x37bc29582871c65 0x1a9c373810f1d16 0x15ec34481230ece 0x3a7a091ca350c9e)))))))) (q (q (q (q (q (q (q (w 0x48c5fb42879dea 0x163c06382871336 0xe7c6138023012a 0x37841ef8583073a) (w 0x286c27a815314ba 0x4846418c4d0162 0xaac26f85a7043a 0xa045f4852514f2)) (q (w 0x54430783990b8e 0x8a04ac3c3016e 0x33a440a407380e6 0x1ebc59040b19036) (w 0x3bc0768a3f1c6a 0x3b5c38389b50b1e 0x398c41340c78586 0x1d8c326884c81df))) (q (q (w 0x1fdc32688128243 0x31c143ce3508e2 0x18dc02080ef0242 0x8743b3876d0cce) (w 0x204a063c25503fa 0x3b44de40ef926e 0x24ca155c6950b1e 0x2132292c5cd1c5e)) (q (w 0x1a444de4559926e 0x21441fc8ee50af7 0x163c2ca85d30bf2 0x3bc292855901da) (w 0x34a063c21d018e 0x28042c180ef9d1e 0x21741da8f050a3a 0x107c4ae82f310ce)))) (q (q (q (w 0x107e39a80ed0b1e 0x3c1428e80ef1401 0xfd44cd83f9110a 0x26f4471841e81df) (w 0x3b42c785c704ca 0x1c242388418883f 0x26f420f86971096 0x171c132858f01da)) (q (w 0x1474330882c883f 0xe41b380d30a12 0x20dc4148f0508e2 0x206220fcc83083e) (w 0x142428e89450cc2 0x3c1401c836701a6 0x3bc20f8823102a 0x2514330886881df))) (q (q (w 0x34c284851d1336 0x216c782803906ce 0x12ec0a980ef10e6 0x87450d84f709be) (w 0xa041e382550786 0x169c05b81510b8e 0x25430783991906 0x3b46e9857a8073)) (q (w 0xa5441388130b1e 0x355c6a983f90b2a 0xf0c1e38039018e 0x320c26f84bb02a6) (w 0xe642e3828104ca 0x87404a80b702a2 0x214201cc60f0b4e 0x15d427783f9003e))))) (q (q (q (q (w 0x206c69a8804803f 0x144457d40959082 0x20143ff8803038a 0x31e14c8b7c816f) (w 0x1ff440980351659 0x43c2848c51052a 0x2db46c8845908aa 0x1a4418682871c6a)) (q (w 0x286433d86b30dc2 0x38bc0e18ab30c8e 0x213200fc01f160e 0x30f200fc01f1cd6) (w 0xb5442c882307f2 0x7c41b8873110a 0x7e2d585a90afa 0x24146158f1d1131))) (q (q (w 0x25740768697098e 0x216441184710e9a 0x1fcc41b8885101a 0x16a443387a30f8e) (w 0x2abc2ca80ef8b56 0x1b02140c5a90aea 0x36143b581a10dfa 0x38bc3fc88291b9e)) (q (w 0x1f4c3d88783104e 0x1562143c58f101e 0x20ac6ab81210f9a 0x48612a81fd050e) (w 0x15c409080ef10e5 0x16a40a98281003e 0xf1c1e185a7043a 0x3b7a00fc60f0072)))) (q (q (q (w 0x221440688490b1e 0x16ac2d4883710e6 0xc341de80b681df 0x1ffc77584710246) (w 0x28d43a787f7100a 0x38c2090c299189a 0xed45e083d9036a 0x77c17984bb00ea)) (q (w 0x1c14490841d0832 0x52426481aa8247 0x191c0d5c67b0e06 0x3b423880350246) (w 0x2b7442087b31076 0x15f429d81211022 0xf0c10e85ab0afe 0x3bc51a8c4d0566))) (q (q (w 0x16a42d3801f047a 0x54c01c860f078e 0x48e1fc80948243 0x3bc091858f0241) (w 0xf1c2d3801f047a 0x54c01c85ab0c1e 0x209469a87f88243 0x34d44004123901e)) (q (w 0x4840efc817107a 0x7c11e80ef0246 0x183c1e385a702a6 0x34d457f401f8072) (w 0x1bf40f783ec8243 0x2dc4342876b107e 0x1fec41d80cb0bf2 0x48e53c81211072)))))) (q (q (q (q (q (w 0x7be4068f2510b1 0x91c0f7812318e9 0xf0c2d3801f0472 0xe42d4860f078e) (w 0xfe43cd8bf0803f 0x1d9c3508def0bf2 0x29e4613898f189a 0x209c2c78efe8247)) (q (w 0x313461381230ffa 0xfe45f8412394f2 0x2094420858f0bf2 0x29e407781231072) (w 0x2fa45108c27189a 0x8741e3801f11f6 0xe42d485ab0b4e 0x212200fc1530c1e))) (q (q (w 0x20e4412881111e6 0x2c1c4ef81d08073 0x3be01c8c4d050e 0x20344118b6110f9) (w 0x334c01c80ef10ce 0x2164090881281df 0x334c613803901de 0x388448188028073)) (q (w 0x309c6698ee313b6 0x3be626899b1d46 0x2f4c41d858f15f5 0x313412a80ef104a) (w 0x142428c899b184e 0x16a45ff836b06ee 0x117c0a9860f0072 0x7c248847d0926)))) (q (q (q (w 0x212c481885c8073 0x3be42d8829102a 0x2164411890310f9 0x2cca090c83710e6) (w 0x3bbc37241238f26 0xe61e3803883a3 0x1c544688aa910d5 0x124c40b860f0d46)) (q (w 0x7c22f847d10d2 0x8840888c7102a6 0x21a42cd8493102e 0x7be0a9801f08fa) (w 0x20f40f78a7310e5 0xe40a9882b1d02 0x20545b6881883df 0xb564cd86ec8503))) (q (q (w 0x31a1b3ca730071 0x2de0e080b70446 0x2dc4338b6d10f9 0xb5434f86e1078e) (w 0x54c3078aa91336 0x163c01c849108be 0xd9c67e81c103de 0xb201cc01f08fa)) (q (w 0x131c454402d875e 0x1e343dc889a816f 0x2409541ef8fba 0xd9e10a821314d6) (w 0x21a441e8b8d1001 0x54c415881710b6 0x7c248847d0926 0xe460c87f88733))))) (q (q (q (q (w 0x10761cc83f7189a 0x163c1108b590409 0x107441487ff011a 0xe641fb8c4d0222) (w 0x7c23e849119a6 0x2342c78b5a883b 0x205440787f7061e 0xfdc6268493083a)) (q (w 0x11f42488cd30732 0x2be4412441d803e 0x11f4669841d1076 0xfdc626801f0922) (w 0xe441f43998732 0x7c23e8399105a 0xe661878ed88073 0xb44a1441d9336))) (q (q (w 0x12440a9824704fa 0x183c6408581003e 0xab431c87f6805b 0x15cc7518a61061e) (w 0x266c2488493083a 0x7c23e81530b56 0x32042d4802d14f2 0x217a20ec60f0072)) (q (w 0x36ac40a88671c5a 0x1244249845f083a 0x32042d48cfd0b56 0xb400f847d0c1e) (w 0x21f220ecb350072 0x7142d4884f13be 0x20fc4018c81005a 0x11f43078039083a)))) (q (q (q (w 0x322201cc3c7003e 0x219c42f810f0bf2 0x1d5c2d485ab178e 0x166407782391902) (w 0x183c42e884b078e 0x11f4249845f02a6 0x107601c801f0922 0x107e1878b6516d9)) (q (w 0x26c0658bd50d69 0x213c43e80350462 0x1d420f88191006 0x3544ba8d2104ca) (w 0x33544cd810f1742 0x1d5c2d485ab178e 0x54c11c81c71902 0x7c23e849308be))) (q (q (w 0x26e3078039078e 0x2c1a263cd570ab1 0xfdc1438ab31c5e 0x1b8433f8767098e) (w 0xf1c248812116da 0x124c23e841d0136 0x27fa090c153003e 0xddc28485191336)) (q (w 0x1fe2143c5a9061e 0x20043fb87fd0e9a 0x13262c78c10898f 0x108426487831451) (w 0x2cfa26fc30f07ee 0xc9c15e83890342 0x213401a822f0196 0x131c26f882b102e))))))) (q (q (q (q (q (q (w 0x1b4438a86371bba 0x1b9437486e71242 0x17941488b6d0dc2 0x994143836b0a46) (w 0xc3c09085a912b6 0x183c1e3849108be 0x124c23e841d0136 0x3342090c153003e)) (q (w 0xd434b8905022e 0x200c4278d91105a 0x1e4c43487bd1032 0x124c22f81530242) (w 0xf1c0fe801f08fa 0xe620e809b0072 0x340c61582f51b69 0x3b434b8709120a))) (q (q (w 0x2064401884f1b22 0x20b208bc5750b32 0x166443441218b32 0x54c01c8121022e) (w 0x7c23e849308be 0xe620e809b078e 0xe204dc667014d 0x1b9c5b6402d805a)) (q (w 0x45e23e8cd50992 0x1982090cc570cc1 0x117c090811719ce 0x1b8a08bc47d1336) (w 0x1c0c3488adb016e 0x20a42c78dd3045e 0x20543ee86c90ffe 0x45c3dc878d10b6)))) (q (q (q (w 0xf1c01684910926 0x335455481531336 0xe4539801f08fa 0x374c0d540b78c1e) (w 0xd408bc22f1566 0x20b443a858f01da 0x1ef442e88191006 0x266c66a80b710d2)) (q (w 0xb45548a73078e 0x11f424880390566 0x54c00f845f0926 0x129200fc53b0c1e) (w 0xe2c14885e50a12 0x1bec38089ed0c6e 0x1e4c18e8e0f0cca 0x21dc23687bd0fc6))) (q (q (w 0x7c2d48803109e 0x2aa42fa887e805b 0xdfc28140399a12 0x3141f08bff1512) (w 0x10145d685271412 0x54e2ca8858816f 0x6867128e1b104d 0x1cc416186cf009d)) (q (w 0x13e1c781a714e2 0x215c405834d10c9 0x189c3fb41ab9112 0x203a1c4c38b050f) (w 0x204a20ec8270462 0x107620e822f045a 0x10743fe8e530ff1 0x161c2c18f12894b))))) (q (q (q (q (w 0x137e6b08856898f 0x15fc0868e551c11 0x9cc78f87588a47 0x1742292c22b0dfe) (w 0x203c41b8af7052e 0x15662cd843b104e 0x69c25e8edd1671 0x16fc1f8457b88e6)) (q (w 0x201435e8dee8ba3 0x189e1298f168c1f 0x352c2338b05056d 0x221443a885f0fea) (w 0x165c39442b790fe 0x1244ee8dc68c73 0x21cc4f288228d13 0x1a4644288371116))) (q (q (w 0xb8c16d80bd1761 0x2fe05f82dc8d93 0x53e22b814f0ad5 0x2d344ab81810215) (w 0x209411688388ad7 0x15aa371c1a10ff6 0x65a2b5c485047e 0x6f402d81911d72)) (q (w 0x255c1688ca6837b 0x21cc2c588908dff 0x1cd65d389328e53 0xf0c097805b00d9) (w 0x124c1278615036e 0x1d3e2d6840a80db 0x222a3abc0c51249 0x16a405b47638b2a)))) (q (q (q (w 0x7040768aea8f37 0x171c1ed8ac88f9b 0x238e54c876691a3 0x166c1fd89eb1c79) (w 0xbfc17848f3861e 0x24961ed890091f7 0x2e720c7c18f1941 0x24de2c2821701c2)) (q (w 0x250e13e80310b89 0x566202874902b1 0x256e5f1807d03e9 0xb724daccd91b75) (w 0x202a0c7c2e3031e 0x224442388211a6a 0x7147028d5493d7 0x20844058d59108e))) (q (q (w 0x280667e889110f6 0x200c42781a71b09 0x36aa50dc8771032 0x143c35089ed12e6) (w 0x109475487670ed2 0xf0c1e38e2b1436 0x33f453c8619180e 0x28fe66b82c10976)) (q (w 0x8e46df86190b4d 0x139426e8a3f038e 0x143c66d4a3f96d6 0xa0408889b10886) (w 0x16cc2b88e331ae2 0x1d9433f87130eaa 0x17b45008d670ece 0x10b41da88ed07a2)))))) (q (q (q (q (q (w 0x33f41e38e2b085e 0x161c0e383c303f6 0x15b4123827b199e 0x12ec04382c1147e) (w 0x13945b584e709ba 0x319c29684b88583 0x8da216c5ad02da 0xbbc21682a51ce2)) (q (w 0xcb45ce80710046 0x13a411c8dbf17c6 0xb042d685891c8e 0x29b4011407187fe) (w 0x16b45f18237943a 0x1fda177c3ff0582 0x212a216c80717ba 0x1ff44098839040e))) (q (q (w 0x3ec0724207909e 0x14bc254812d046e 0x32da096c3ff0b5a 0x1a8433f8dab0a92) (w 0xf542dc454999a6 0x9943a185490eb2 0x343411b80fb18fa 0x12ec17782470786)) (q (w 0x391c5b584e509ba 0xffc16085ad0b12 0x5aa177c3c700e2 0x17942f184b9018a) (w 0x2ffc614812d046e 0x139c1ff85ad0b12 0xbbc6df85a1048e 0x1c41ff8e470582)))) (q (q (q (w 0x212c651883a80e3 0x3292096c8610ffe 0x222440388531ade 0x204c114883882d7) (w 0x3292177ca610ffa 0x182c03547438526 0x3ccc751406b848e 0x15243ac85b30ae2)) (q (w 0x1ac68682ef12a2 0xf0c1e88bdb0166 0x21c18083b5078e 0x2dac27284dd0976) (w 0x6fc2c382c109d2 0x7240e58023038e 0xf1c19d40b380e2 0xffc059824b0202))) (q (q (w 0x32da038c071038e 0x2ce350867f16da 0x16342da85490eb1 0x12944a88bbd1a72) (w 0x137425d8d0d0397 0xf0c1e3807109ca 0x2db404687fe8583 0x334c7198d710776)) (q (w 0x15266de88288677 0x16ce2fd83d5135d 0x19fc35586f90a92 0x15261e1833b0dc2) (w 0x20844058a0d10c9 0x152441a887b108e 0xdec68384b902c6 0xa8c633852d0bc6))))) (q (q (q (q (w 0xa441e382c117ce 0x1c427284dd07fe 0xb0666983c30b5a 0x219418781111429) (w 0x152643d88471042 0x2cdc39685fb12e5 0x16346354a01861e 0x16d2500ca01105a)) (q (w 0x163413785fb1d5a 0x280441487ff1076 0x14242a483c71a0e 0xf0c71582c10bca) (w 0x1c427284dd0976 0xf5465142c18b5a 0x15263ff883b1096 0x72a500cd6510ad))) (q (q (w 0x17b430583c70976 0x137427280710582 0xb0669c85b88397 0xdb20e5c3c30395) (w 0xdb668681ab04ba 0x1d5431b82c11a99 0x34341b686f70e02 0x2194349880a86db)) (q (w 0x2836444887b1042 0x17ac14883d506d9 0x16b425c834b06f6 0x16d461687588697) (w 0x1a4c414436d8b1a 0x20c4416880f0ff2 0x25cc3dc8ad88b6b 0x34340568852942b)))) (q (q (q (w 0x25cc4ca884a815b 0x1ee45af884a943b 0x19c1c7838d002e 0x1634318836d1482) (w 0x34e42528e2b0b6a 0x16841b3436d8a12 0x15c15385e50bd6 0x17941a48006871b)) (q (w 0x1e22003c5ad18fe 0x1c29684a70376 0x8c1808a570b3e 0xffc2c48077039e) (w 0xf0c2d6807109d2 0xd9c2f340078396 0x283203bc59f0b4a 0x2ea468680ad06da))) (q (q (w 0x14bc2968cf900ee 0xd2c50640778b5a 0x10d425280e701ae 0x137425d83ff1752) (w 0x8c03884e709ca 0x141bd8c9281af 0xe342f18bc90126 0x1dc06b859f0b4a)) (q (w 0xe7c1ce83a30046 0xf0c1e380070b0e 0x139426e84bb07fe 0x160e585ad00e2) (w 0x1e42b80cb1015 0x300203bc4ff12f5 0x2f9c2f185e70a5a 0x141a06bc5ad0c16))))))))) (q (q (q (q (q (q (q (q (w 0x12ec44581cb99b2 0x1394448858d09ba 0x1c441b83c310ce 0x3354583434b800a) (w 0x25cc3b085ce86db 0x16344188af71052 0xdb6715836d0ade 0x3814680861710c9)) (q (w 0xf0c715836d10f6 0x33641a580710976 0x1626e84e5000a 0x2224448856510f5) (w 0xdb61ea834c8697 0x8c07a83a30869 0x123c1ff839f073a 0x278c41440f5800a))) (q (q (w 0x16344188837105a 0x13746b3438d9312 0x19fc46f8b0d19a6 0x12ec1c687590ea6) (w 0x34ac66c834b00e2 0x139400283c3049e 0xf54003452f89ba 0x15961c789af07e2)) (q (w 0x1be42b2854910c9 0x3434056833b0cfe 0x1c427284dd0a5e 0xf54160452f8786) (w 0x1bdc33f87551abe 0x8b412e42c18df2 0x20a43ff884b07aa 0x39c160856510ca)))) (q (q (q (w 0x73c0118301086a 0x18642d688b90b12 0x139426e84bb015a 0xffc1e1848f00e2) (w 0x14bc72e85ed01ea 0x272c43340ad800a 0x1bf41f4838f10ba 0xe343a9875d11be)) (q (w 0xe3207accd507aa 0x21dc4308b6d14aa 0x2b45d4834b01ea 0x12ec2978e5d0bda) (w 0x123c03884e509ba 0x2b61e380050786 0x3d62f688b71a19 0x3aba0e7cd25067d))) (q (q (w 0x16b402d805707c2 0xb063b0897284bb 0xa1e40382870ff9 0x24a19fc2310879) (w 0xe7c01140098012 0x8e04080228127 0x3302040c39d0125 0x149c1c34093914a)) (q (w 0xe363008a70870f 0x2c5a063c1c5018d 0x149c0ac439f8b2e 0x3d607a893e82b3) (w 0x37fa21ec5931395 0x7c041452f9706 0x16d62cb870e8107 0x35aa19fc601067d))))) (q (q (q (q (w 0x7c48c45eb8c02 0x1c3e2fc8d848c63 0xe2220fc599083d 0x11840a043898c02) (w 0x1f362c787cc8283 0x4f2452c2ef12a1 0x484416413d8bf2 0xade66a82b68243)) (q (w 0x385a145c6e30515 0x180406645f98b36 0x246660b88a8819b 0x107a49fc38f1111) (w 0x2042c4495187ee 0x112622481251397 0x283630185a90bc9 0xa3a51fc02f00e5))) (q (q (w 0x10246b64a4196d6 0x13445054a55880e 0x297623786db0c92 0x16b415487571411) (w 0x4940174a61975a 0xea407d808094d7 0x29c65c181f88753 0x16d244fcb55113d)) (q (w 0x3c645ec45b58222 0x27445b64a7391a2 0x2a263048be893a3 0x2e4c4e0c9c10699) (w 0x27364e68b6c9533 0x8a557c3d513a1 0x37ac5f18ab38802 0x2434223496592ca)))) (q (q (q (w 0x1d9c33f8713077e 0x982511c5991446 0x1f443374261891a 0xd41fe8905064a) (w 0x2e0c2c443258462 0x27164e2870c8fa3 0x11b41c78b5f15cd 0x2b9e28485ce9593)) (q (w 0x26aa529ca53076d 0x11cc5054aeb897e 0x2bfe060800895f3 0x8a58bc213119a) (w 0x71c7598589080e 0x71c0928b16965b 0x30462e4b178472 0x8e40e38213119a))) (q (q (w 0x9942d588d09667 0x2d5614f8bac966f 0xd34192c3250df5 0x2d6e1bd8c3896b3) (w 0x2d865d6829f016d 0x9e40da80af12d9 0x233213cc615038e 0x2d96083863d0012)) (q (w 0xebc1d8856906e1 0xb2467782cb0722 0x71c13c8b6512ea 0xa6c14e8c670c2a) (w 0xb2e0e38dc28593 0xa6e14d829d18cd 0x2cfa1c8c6150cb1 0x39b2262c4cd098a)))))) (q (q (q (q (q (w 0x1336262886b09b2 0x3a2b4c50902cd 0x36e41db4b718472 0x16541db4ba187aa) (w 0x135c265886a974f 0x196612a86588997 0x2aba265c4cb0999 0x227c41444cd8196)) (q (w 0x227e42d88151096 0x20e2288c5110ac5 0x2c3a5d8c83f099a 0x1c443b2896f1282) (w 0x17c458381c71812 0x25be66a858b047a 0x147a537c58b14dd 0x71c60486e10eca))) (q (q (w 0x8f44b785f114de 0x2d9a28fccd508be 0xf74484810f0116 0x16ea4b7c87d08be) (w 0x1c443aa8c0907ca 0xc3c2c58b630842 0x2ccc004802287cb 0x9941f2810f119a)) (q (w 0x2bc5b2896d1a42 0xb2414e855f04f2 0x117c26581c712de 0xc3c4068cd51336) (w 0x8f428f887d10ce 0xf1c1e181ad0c2a 0x9e659a8e9308fa 0x20dc6e2822f1915)))) (q (q (q (w 0x6b428f880d04f2 0x3a4c23e845f078e 0xe0c7884279966a 0x2eaa164cdfd0d1e) (w 0x4ac2f480090ab6 0xb242c0821306ce 0x8f40d7829f154e 0x226a0d7c47d0c2a)) (q (w 0xb263df87e70f2e 0x3a4c0d681af04f2 0x21ca13cc3c7166a 0x21a4673885b0ac6) (w 0x144441143679336 0x9e440c881b102a 0x11f44cd81af06ce 0x3a4c1e181ad08be))) (q (q (w 0x2dd213ccb35078e 0xba61ea82e9093e 0x243a1b3c76112fd 0x165468f4383890a) (w 0xfec5e243e58b9a 0x8a4412449f905e 0x2532288cbcb0ff2 0x2e4447a814b1a32)) (q (w 0x52e1fe84770a3a 0x203a28fc59d17e5 0x209441487f91832 0x157e710880a8ab7) (w 0x261a0cec19d1695 0x2d0c4cb476189da 0x8942ac496d811a 0x1566413882d104a))))) (q (q (q (q (w 0x28424b7cb971841 0x11a42ac4a118556 0x203c2e688310bee 0x17422acc82d104e) (w 0x13e461b4a6f871e 0xe3441c44f98096 0x2aca553c8111076 0x24041d9843701f2)) (q (w 0x3e65e0810307b6 0x16145c18301086d 0x240408180f903f2 0x215207cc3db1782) (w 0x445d985cb0b46 0xea41da83091b8e 0x7cc2d088548767 0x15f42e5810309f6))) (q (q (w 0x371c008804d1706 0xecc04383090602 0x2ace2018ab289f7 0x10dc0f88f2110a9) (w 0xece1d984fb1566 0xed4217830114e1 0xecc4808087050a 0xa0c07c43b38752)) (q (w 0xa0e1d980f99782 0xece2c288c71705 0x159227dc1c50b69 0x2fe22b3c38f0ace) (w 0x1bec2b245b5838e 0x23d418683270da2 0xe3c40980350132 0x2fbc10448c790a6)))) (q (q (q (w 0x2622104c08d061a 0x133c20c87090eb6 0x54a2bac5750ade 0x17b42ba88570c06) (w 0x215a0a9c85510a6 0x2e4c0ed8851166e 0x1c143aa89211672 0x15d607685770ade)) (q (w 0x52456881a31641 0xe3c2ba867b0d9a 0x1f6c425803502a6 0x1ff420e87b70f16) (w 0x2a4c429882701da 0x15520a9c4110262 0xe3c3ad89ed1e16 0x7dc1d981fa883b))) (q (q (w 0x9f40c781f28767 0x15d636b8344831f 0x11cc55f8ad11019 0x11dc3be4577871e) (w 0x1c26702887a8daf 0x220a3becb2d1b1d 0x2a4e43d88890a16 0x21ac1ea8a9910a1)) (q (w 0x2174285885e9533 0x2a662858a98957f 0x162c4c483d51381 0x270654c8869109e) (w 0x34544e083c71005 0x2a665498abf1456 0x142c587c3c71009 0x2a4c68a89c11532))))))) (q (q (q (q (q (q (w 0x10724e0ca2b157e 0x2e4c20b8a0705ea 0x1f8c17ac5fb07aa 0x266c55f88690f26) (w 0xbd443544178566 0x105c28587970fce 0x125c09889c10566 0x2a4c22f8a2b1336)) (q (w 0x105e1e1879f157e 0xf1c20ec6931009 0x123c285881b157e 0x1bdc37589608f2f) (w 0x14142dc8271135e 0x1ef425f85fb07aa 0x1e5c43a87930fc6 0xf0c3cf8abf1526))) (q (q (w 0x109c43e4271882e 0xe3c27f8af8882f 0x109e40087ff1726 0x2fec50580eb0db5) (w 0x1d643ad870713da 0x1ee43c6885b1726 0x69c1e384270c6a 0x13fe2828b92884f)) (q (w 0xf54213884d1096 0xf4c0f18cbe884f 0x202c33781ab01d6 0xf1c16186cf0dfa) (w 0xe3c57c87310e6e 0x1fc4438886510ae 0x343451584270f42 0x1bf41a687f681d7)))) (q (q (q (w 0xf545c9875d078e 0x208440a88171026 0x121422f80eb81d6 0x6ae13884770786) (w 0x1de44f807713ad 0x21c4432857b1069 0x346c0d3807703c7 0x209c1fc8b8e80ef)) (q (w 0x1dc42688571096 0x109e1ea885680ef 0x1dc21383d503c5 0x1d7437e8b6e80ef) (w 0x205440983d51312 0x1de68d80771042 0x3a520d5c1ab0f3d 0x206c4288b93071e))) (q (q (w 0x21fc441886b10be 0xf0c22f8d0d0356 0x9c423b8a2b090a 0x222c0e588668357) (w 0x3a1c2c58a2b0786 0x1e7a0e5c27108ee 0x72e0e581e38a1a 0x1f042e6862d0a29)) (q (w 0x317429745158fd2 0x44c58b85e90186 0x10ec28a462d853e 0xf5428289d68a2b) (w 0x22c089475b8bf6 0x1be433f83bb056a 0x2fac6d183d5135e 0x2643ad856f0b16))))) (q (q (q (q (w 0x182c316479788ee 0x1e5c28a462d848e 0xf542fd84fe8a2b 0x1e5c1e388008f2f) (w 0x11dc28a879f0f2f 0x14560d581cb04e2 0x1ffc31689971075 0x19fc59c8829078e)) (q (w 0x216c5c987590e0e 0x12141e1851510c2 0x6ac0e5827108ee 0xfe417a41cb8a12) (w 0x1f3c40e8815102e 0xf0c22f81cb0efe 0x9c423b8a2b090a 0x211a0e5c1ab0566))) (q (q (w 0x2ce441a862d132e 0x208443887070cfe 0x1b0217ac3c71016 0x1f143d08515929e) (w 0x271243ec8210fe2 0x20d46a88b39045e 0x1054568489f9042 0x1b9448286d10292)) (q (w 0x211c114899711a6 0x21f42a2889f0c5a 0xd417a86f90e62 0x365449f83c71016) (w 0x2224768882110ca 0x117c28481cb10e2 0x9c423b84850786 0xf5458f41ab8356)))) (q (q (q (w 0x308a0e5c5fb0b16 0x217a282c3d50a0a 0x72e435887f0396 0x28ac1e181ab1106) (w 0x14520d5c27108ee 0x1b9433f89ed0df2 0x117c1c783c7161a 0x208c3f987a30f8e)) (q (w 0x105c2418867090a 0x234a138c8851116 0x1b442bb8149082a 0x265c37289ed120a) (w 0xf1c40680350452 0x117c42482710a8a 0x120c43384851046 0x11dc74383f9097a))) (q (q (w 0x9c6442888b082e 0x244c0c7829d015d 0x68c360429d838e 0x1bf42a381490a8a) (w 0x3b4117870b0e1a 0x8f414e88371672 0xd433a88590c22 0x1fcc3d187c70132)) (q (w 0x203404cc88b1046 0x12140d5845f078e 0x11dc743848310ce 0x9c4442888b082e) (w 0x10560d3863484e3 0x209c0a981c313c9 0x3afc20a87f882a7 0x2574418415382a6)))))) (q (q (q (q (q (w 0x54e1fc815310a6 0x203c1a689350711 0x105640e88130fee 0x1d340e186950fa9) (w 0x1e643f488531bce 0x54c25e8e570f82 0x54e74c84150822 0x20544258ebf1051)) (q (w 0xf4474c815310c2 0x140c040877d167a 0xa7c148845f092e 0x376c633837f141a) (w 0x284c30185a906ee 0x6ac28483c30822 0x21ac285886c82a7 0x120c246841590d2))) (q (q (w 0x108c1d48a028aef 0x1df428180808c5b 0xdfc11c862d092e 0x16a41bb8ddb18ce) (w 0x1ae2281ca130c06 0xe2430083d11b52 0x21b442d882b167a 0x18b621d84771582)) (q (w 0xe240658cb50d71 0xe3c4278e0f1006 0x142c20e881a8c6b 0x2f0c3cf8abf0c6a) (w 0x54c2bb85030c5a 0x180c2d4829f0522 0x54e0d58509141a 0x142c6d784e113a1)))) (q (q (q (w 0x180c14f8abf005a 0x3baa016c509141a 0x21fc43b8cdb0b32 0xf440e1858f005a) (w 0x180c2d48b3d1786 0x10542848a0d053e 0x242078a02805b 0x71c4c68b33179a)) (q (w 0x218420f8876881f 0x27b45af8970883b 0x213c70786650df6 0x107c3c987e30f7a) (w 0x32441a7841d157e 0x12ec207810f029a 0x12144cd802d191a 0x117c0a98e5d06d2))) (q (q (w 0xddc5068a13053e 0x14240d586030b52 0x1b22016c271078e 0x1ac123814d830a) (w 0x2ffc54685c70b8a 0x180c2d4847b144a 0x2f6c0a6406b80b6 0x267c5be414d9782)) (q (w 0x54e3fc8825132e 0xfac2a287b50291 0x9942e383d1135e 0x1bf42a381db158a) (w 0x1c2c386869b04be 0x54c2c780ed1672 0x16a45ff8c4d0566 0x142450682910c06))))) (q (q (q (q (w 0x284c1f08511071e 0x142430185a906ee 0x88c0e0851e8293 0x203c3fb88110b1e) (w 0x283414883f90292 0x70430741498a12 0x20bc40d88410442 0x20f435e8e8c86d3)) (q (w 0xa441b481491002 0x1ac0a4c509141a 0x121423b848307c2 0x16a41bb8a13005a) (w 0x9c42848a0d0c06 0x1f32207c45f0356 0x103a20ec3f90b3a 0xf1c035440f878e))) (q (q (w 0x20ec20e882880d7 0x217c40a885b1702 0x103c3cf441d90c2 0x117c1f0806b083a) (w 0x180c2d483771426 0x6ac2848271141a 0x120c23b8485005a 0x1ae55f8860805b)) (q (w 0x1804332850b1cb5 0x2144285884e84e3 0x27b457c440f90a6 0xb2628582c888f7) (w 0x30540d483c70299 0x180c2d480830496 0x48c164879e8107 0x163c6be41a9805a)))) (q (q (q (w 0xf1c74c42c995ea 0x120c2e684771d0e 0x6a46a584850566 0x210a0f1c1a903c6) (w 0x121440e85039a6a 0x45a28fc1a91a96 0xa7457a858f01da 0xf1c22f851f047a)) (q (w 0xfe43b187c10c22 0x207401a8e8710fe 0x11dc0f18adf090a 0x120c74485cd0356) (w 0x25208bc1a91a96 0xe4164451f878e 0x165428f823d053a 0x3a1c24281170a1a))) (q (q (w 0x18441e385cd08ee 0x352c0d581e315be 0x6cc3cf40398352 0x6a42e683c70072) (w 0x94447e80948073 0x184415d8d4b174a 0x210204ac50d0072 0xc9472d411792aa)) (q (w 0x352c744898315c2 0x17340d98adf0bee 0xf1c1e1850d1036 0x2e8a0d4c039012a) (w 0x57c109856b01fa 0xec2c2840902ba 0xf0c1c1811f1986 0x6cc08b81a9047e)))))))) (q (q (q (q (q (q (w 0x142404a8adf078e 0x14346a585cd0072 0x169c4aa8c78812b 0x186428680390262) (w 0x6a62e680950566 0x27b474487f509a5 0xf0c1fe82c30d9e 0x391457086b50d6e)) (q (w 0x220c2fd8d4b0a4a 0x14340d4881b012a 0x2bd470e81168353 0xe415986190352) (w 0x45e28680950b9a 0x10240d4c0231df5 0x115453388f50b0a 0x91c2848327061a))) (q (q (w 0x17340d9811715be 0x1fd474480391a96 0x1bec52341ab8a1a 0x11cc01a81ab0da2) (w 0x2544418e890fea 0x4c42e681b30a1a 0x1bfc2df88408357 0x23b412381ab1036)) (q (w 0x352c01c83c30076 0x17340d9811715be 0xf0c3fa8a470a1a 0x45e28680951106) (w 0x17ec1e187f50c65 0x6ae28680951106 0xbcc18683211d11 0x14f436b88f51612)))) (q (q (q (w 0x142425d84cb0a82 0x143404a88831a96 0x1bdc3678755183a 0x45c57a81ab0df2) (w 0x143404a88830bf6 0x102401140958b9a 0xf1c04a4117880e 0x381c39340958f3e)) (q (w 0x6ce04580728357 0x1e7a0f1c3d513e1 0xf2455f42c98b66 0xb263ae86fd0592) (w 0x200c0658a8507d9 0xf5443a84bf078e 0xc86207879f0bf6 0x134e2fd8a2d0b71))) (q (q (w 0x210410e89651035 0x28b4624853f0e8e 0x78c5e184d30a86 0xf5401c840f09c2) (w 0x1c0431b88050bf6 0x1bdc3aa8b93082a 0x2f0a0f1c79f0a16 0x1d540f188ef1162)) (q (w 0x17ec1ea80390dee 0x78e3cf8095082e 0x2f0c4208ead1161 0xf5401c88ef1752) (w 0x2543cf84170bf6 0xd341e1885e882b 0x10541ea81e3081e 0xf1c3cf850b100a))))) (q (q (q (q (w 0x17ec1648efc83c7 0xf5401c832111de 0x16c43cf8095082e 0x1d6433f8d7503c6) (w 0x23bc5d4883f1dfa 0xf542fd81e30642 0x25420b80390b62 0x1af45df41e38f3e)) (q (w 0x93c41f8c4d1032 0x2834148811d11aa 0x9c2164c803043a 0x33c435c86fd0786) (w 0x383c2078a0d0522 0x2a4c30185a70592 0x105c284803903c6 0xf82138c0950f3e))) (q (q (w 0x9c411c832197fe 0x169c2d483770592 0x2a4c30185091426 0x1e7c20b81e30072) (w 0x31e2138c3c7012a 0x1ac3fa86930ba2 0x2a4c01c86030b4e 0xf1c270880503c6)) (q (w 0x105c138850b1b5e 0x1ae1e1879f012a 0x47446a824f06d1 0xe430185a700d6) (w 0x78c5498a0d0522 0x142c04a84170a12 0x1ae1e3879f04e2 0x78e19388cf1331)))) (q (q (q (w 0x151437c873110f9 0x220c448889f05ea 0xfe450342718a12 0xe3c13883d50396) (w 0x251c035879f012a 0x28ac07681d3006a 0x251c0a4879e8397 0x28d40e0869084e3)) (q (w 0x2540e582711092 0x23540e542c983a6 0x21c20e5c0390592 0x2ea41388d1b0eb6) (w 0x74c0e5887310d6 0x72e3cf80950072 0xb2643988ef1055 0x20940a48d1b11a5))) (q (q (w 0x5264778ba909de 0x161420484070351 0x212451a8df48353 0x302445381bf038e) (w 0x43c19386cd0d96 0x6a422a8457061a 0x4741238cd91122 0x5244428837071e)) (q (w 0x142401a81cb0592 0x1ac3cf80950072 0x2ea420e41bf928e 0x25401c886711de) (w 0x17ec17441cb928e 0x20442c788210b3a 0x2ea40a48271189a 0x208c40b84bd11de)))))) (q (q (q (w 0x25401c81bf1036 0x5260e589470f3e 0x2ea413887971015 0xe40a4880d11de) (w 0x5260e5879f012a 0x1b3c37d87310a29 0x11cc01a83270da2 0x219c4068823071e)) (q (w 0x22143e387a30fe6 0x2545d28e2719b2 0x52447a830d0f3e 0xe40358509078e) (w 0x304c3698326837f 0xe3c2398035011a 0x208c4248a3515ea 0x54a0e5c867101a))) (q (q (w 0x17a41488d47183a 0x253468c837f12a6 0x51c07385450a86 0x1d544538547028a) (w 0xc9c36686cb0daa 0x43c1868473006a 0xe3c28483fd08ae 0x204452c880e84e3)) (q (w 0x115c087830d04e2 0x284a138c50907fa 0xf1c13842f586fe 0x182c2848c4d11ea) (w 0x22ec52c882884e3 0x23d418682b304e2 0x14241fe8457021e 0x9c6123823d043a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224855228514308),(1,1121528813870424245),(2,9187546031027096690856),(3,1135012669415194657),(4,89620802109591),(5,107214598996147),(7,1121528813870055605),(8,139101912670389),(9,5608332646754361425925),(12,1603340847951945733),(13,75264155603631956639121576),(14,810737553594581141),(15,16980582641),(16,1873567822254096494),(17,106664775925909),(22,75264487762136468122746991),(23,873798943896756375),(24,1067480118233309353),(25,918840439003824297),(27,960726097949411487549638254614),(28,1121528264315969647),(29,13423018121),(32,153941828894725),(34,277331515939669825595971338244),(38,13691617436),(39,321264608108886769957835230279130753081369),(40,1144050653384785942),(41,77077876509571710614691945),(42,9372081002115880910972),(44,139651869835455),(46,1148547113099509926),(47,75566534736074293841854626),(52,88521290514584),(53,1121528264315945071),(54,9187564047074873319593),(55,70126146975197200005791908),(56,9187546031027096690869),(57,7748506307153129291924),(59,343042512911143185386739598797413098020968),(60,84634990227982898484682760),(61,873797844385079445),(62,873797844385112213),(63,106663500816533),(64,1728674),(65,77078356174458322677145781),(68,131957301846222),(71,1396185707231764502),(72,9445881521099197112479),(73,1040442027123564713),(74,1121528264315101295),(75,5192893615759984016062883554656424),(76,23204159875856815955536101480155258510855111254041),(77,15532410729236439154696),(78,680113921000521790),(81,1121528813870030941),(82,16710696967),(86,1121526615115612389),(87,6789217068525009748120),(88,886435797668234036681680674856),(89,15533194443543068999753),(91,9445881521098995851456),(92,8117414156583860101268),(95,77379480572492335946334367),(99,1396185707231764505),(102,61146779990770494038042948460108365828),(103,1603406818918072325),(104,1067482319874220235),(105,5192893617573409665995122121490600),(107,1148554809949536449),(117,343046002946032506408563475448808476598376),(119,569521334222555379896152932424),(120,1315079681447624741),(122,1135039062862012545),(124,139103590654133),(127,8707908163811694452905),(130,810742502202319010),(131,1026915284316102818),(132,1026919682362613922),(133,1026919682631049378),(134,1026919682631073957),(137,1148524020133961878),(138,3763424048353619796005),(139,127008828203157),(141,4722929496600915484697),(142,1139547610493231285),(144,628944270603733614475977760820),(145,1884262),(148,819750800968704162),(149,1035923583082487970),(150,72542928739298428517580872),(151,5192913425520658782783802619314345),(155,1044962122310475815),(157,911162558709727166455712391205),(158,314472437164274241628893552660),(160,69122472503842501682720688015981985828),(164,5050914273258695981674275047407727),(165,5172631015917044136464488219484329),(166,77380587575312184889507992),(167,5192893617573409778599407530746025),(168,139104396091548),(169,55012766304913394867011634),(171,106692426456441132593840176),(172,9408965506706834014406),(179,70377267904534),(180,9224435015573008916643),(181,623994322433377999306959487032),(184,576529476142686233),(186,76171182108830290634858568),(188,15680214403342947164201),(189,125355802558629),(191,9445872513896586518699),(199,5192923328737376479801646840610976),(201,1044962122311000235),(202,105014904578210),(203,1044962122311016623),(204,9187564043226515554462),(206,131405465510039),(208,864790094702649399),(212,8523422707575772586152),(213,572022028224602137),(214,136905372475561),(215,631424684560195039221014397080),(216,9371630606963938885654),(217,7748506307153129275415),(220,594283158134536328401124917446),(221,126457663258823),(222,594281345077816767987995476134),(223,616566683747273307187011977327),(229,190087290065628670615533672557318095330837026753151014),(231,115461787854225593565446268),(232,103669742931986840059166758),(236,11363464596172608667668),(238,35667148961726999302799382),(239,8412535045112915288164),(240,1585337445967831113),(241,18777455009153188243196111291085537288),(247,1638472),(259,569512871446625129718159507518),(260,767592950577887064322942099481),(274,810740296265965623),(283,9224430507024169975970),(285,7121298996997744017558),(288,1121524415688654920),(290,869298094323679385),(300,174244014115138560291616478593901046079513),(302,140203504623791),(303,3514697),(304,1121526064957112521),(312,2843683972602405386673408855911372808373788697),(315,14020102025497817817133),(316,75264524655621864212635702),(317,112163139592373),(320,1540357529821052968),(321,1139536612692500544),(323,6490965342422029650323555052068888),(324,138551351550132),(325,4868357718849941226792528162840614),(327,8707908163813707784348),(333,113262651236535),(334,5192923328737376479802746553565336),(336,8560329705974130081958),(340,113812339941558),(341,15532613406614914244649),(342,4316853399310570020889),(344,4868370110340477774517897425895560),(346,103371570112087109447630965),(347,628946084140262221769356427329),(349,1153058409375342775),(352,115759370103550851404333129),(353,3449129),(356,75264192587187693726498868),(357,7600927854263769931926),(359,9334921801040624099485),(361,1080994218402095276),(362,126039150807004854073851954),(363,8781713157804114108586),(371,71335294344899594626162860),(372,316950433342874387518258503730),(375,864791195288797241),(378,9408979025202767323335),(379,178125917454405),(380,178127595208773),(381,1144050657009008768),(389,70126220964836027831566500),(392,38690312232149738615906345),(394,75264155603635255375331496),(396,113263121064130),(397,131955422773448),(399,564558691961861635441655840860),(400,77380661420836374328033438),(402,7160265064091183276578421141217305),(406,75264118597542821405933727),(409,614090803816416130059610685606),(411,633898146602654645969835524264),(413,1540357529821167768),(415,34155954847763760607993881),(419,589327771199949475862355165379),(421,76776087785532470036791420),(422,12987016785231851560985),(428,193522637053984),(429,940940820015051104744204451844),(430,193522637054021),(432,76171551066228664860909738),(434,75264524642085222445195380),(435,202868486299758),(436,70728875873038939101937726),(437,9408965514404086530206),(438,12987070839972252098585),(443,9445881522749269983391),(446,1044962122311262411),(449,9187550532427431993513),(450,38690312182605197462782014),(451,1148547663124029642),(452,96720264359788370515705909),(453,11806492703664705544217),(454,13577312605486161862697),(456,1121528813870129336),(457,72846488485888830205403332),(458,1148554810352296158),(459,1148547113099608242),(460,522474188201074743),(461,1387177408465379364),(463,69827377422389),(468,139103590572213),(473,1031425481885646996),(478,70126220951332925597876386),(491,75566645439072129009680583),(494,1121500773102297254),(495,2080991),(497,1126025815018348707),(498,9298185932831976325247),(517,5071218966085360156933259036893352),(525,13134568226422339960868),(526,4868357729730937695133439380750408),(527,468430992672628774),(528,108203214755541699464314918),(529,70428378623756191166537896),(530,1720501510083698750),(531,138551350763584),(532,202868486013008),(534,39880247694732444822504076117904203800),(542,1720445434923458663),(543,39881586526907601681639954195216662598),(547,13208440772759499882534),(548,9224421502573828522151),(570,1085498367584018630),(573,1052287723188251495201325457449),(576,1080973874617655368),(588,114856808327464831859794012),(591,8855491107656632688692),(594,864790095777169465),(597,576522881623359561),(601,1071986469458493610),(602,9408970018003714105542),(610,1026889441832951884),(611,1121523314969731241),(612,1927605518479409205),(613,128658162294893),(614,4722929489452814835737),(616,14315182367886666760196),(618,911162559152462536124746014761),(621,1824041417069395992),(623,76171182108830290097987648),(624,1053947876122378273),(625,3416427),(629,75566645434563580304875690),(630,93998041227164627107242025),(631,1053967669210669108),(633,132507057823900),(636,626466879220427023623757562018),(637,316951037510577715916812247081),(638,1135039063399416036),(639,4722929494952252244041),(640,574474002144125901626037043366),(641,8855256880339271098393),(642,38690312263676588496617545),(643,628949707006542901488714088521),(648,819754098428944425),(656,1540356427087642679),(657,77380587534774289812488357),(661,1044962120566096035),(663,68915929883496310778380439),(665,9408884439713913954479),(666,77380661420845722995835070),(667,628946084140271246017618886854),(668,1144046262788341919),(675,3547433),(676,60453375350194466657804360),(677,2596428236965737328271940244815945),(684,594280739175979851533096312884),(685,4056932585312494636480367595782194),(687,1134990677303107639),(689,38388006954236044213239881),(690,106394770149875216917864521),(691,41874576466241212855607167130345480217),(692,131400230494230),(693,616563963442741677045356707976),(694,1121502422235496605),(698,178677753675851),(701,34156102462248746930839593),(712,1801508028521676852),(729,193522436022345),(730,1121499673590669460),(735,23689879577),(744,576504736459784217),(747,21269940117223320082347608765878370336),(757,4169459607199803777065),(761,4686036009554618843201),(764,1896072071662927876),(766,309519166034519324155603066921),(770,140204713058485),(774,9408924972110560370878),(779,38690312227644492338749513),(781,26105397252),(782,22971951976619962823475204),(783,459389154841640964),(784,108203214782563847118823494),(785,4612176969611717165060),(786,77380144655277889508679840),(787,1153058409308037273),(788,27179139076),(789,22971951954095916298928132),(791,9445872513898734166197),(792,9408979025202499076286),(794,4665429628595462526509099986174005),(795,3547457),(796,4722938475760140591126),(797,1040432131384615062),(798,1026915284316119205),(799,1769956437951381508),(800,9408708773487305867414),(801,1909591120976560178),(802,316951037805770683481858777129),(803,1860051525075484722),(804,26105479174),(805,2941257),(806,1441221704109432857),(807,1896080322094448690),(808,8376952117345945651267899935031302),(809,288260065180450839),(810,1121528814138859684),(811,1085496718383685828),(812,5192913425520695640242053776212120),(813,70377267453977),(814,1139539913710649522),(815,12654934852911363571720),(816,495453140528414793),(817,572025879736934473),(818,871582331692487668682808148033),(819,3449113),(820,13208364209916567371849),(821,3514649),(822,3547417),(823,89464679944441726964629529),(824,138555176222792),(826,4169419064357259911193),(827,1062976521022021828),(828,3383639),(830,188421),(831,3449175),(833,25703661638),(834,576530578204598334),(835,138555176222744),(836,626473226597619456474856464541),(837,9150575967940103405749),(838,1085496718383702214),(839,9408965510005838586039),(841,508963387640979481),(842,3449141),(844,316951037805770658742108856361),(845,3547445),(846,11474127033020337799176),(848,3449143),(851,3547447),(852,1711438235534524476),(853,3416379),(855,9261310487121687404713),(861,1720445434923499585),(864,106390194821357200147005444),(865,3285317),(867,1121528813937238197),(868,77379406785514941327999128),(871,3449161),(872,3481929),(875,1121526065091354820),(876,3219787),(877,508951291066630148),(878,477423346976653316),(879,2810177),(881,864791196094103609),(883,3514711),(885,3416411),(886,1878065923584966706),(888,114912656949447),(889,210015244755054),(894,3514721),(895,5213153742139295070122232398553224),(898,3416421),(899,3449189),(900,9372081028507380973679),(903,4686004455215605293081),(905,3449191),(906,3481959),(909,3383659),(910,1044962122310148135),(913,15385161086952794718268),(915,210015244697665),(916,1144052859119059061),(917,8744675526429528965284),(921,3023201),(922,115459204999272808234082327),(925,1819522427031158836),(926,38388006967750141965828144),(927,316946806196426608513774911520),(928,2596440602764017399259206200459302),(929,4612208471722049331225),(930,98967523492005),(931,96718788228420167971184665),(932,9224444022773874507949),(933,38688024574643933265870889),(934,1387164214929825833),(935,5172631014103618509052995293323432),(936,68915560935102388437794964),(938,3416445),(939,8560329705974935437503),(944,33249297426094275942604841),(945,139654083829872),(952,8486258940773246214184),(953,594281949503833087151874867264),(955,1540295948444819481),(956,96718788444595699669458985),(958,619045283798383846345544212648),(960,62129588461641),(962,2080894),(964,125907638993091),(967,1544805048516313161),(970,136901277679640),(973,9445881522748263293120),(975,1966192),(978,8560329705973391835302),(980,3023129),(981,11363757354887600840745),(996,1139547610291904681),(998,292186494105857024637622722601),(1000,1126024165751013557),(1002,8518876980509690167081751462068228),(1004,1540295950592442372),(1007,1117024664687730799),(1010,1121524415688654929),(1013,11363716797751741530117),(1015,140754468823269),(1018,1080992566852010065),(1049,136354744139893),(1097,1117024664420122729),(1098,1040457421293019305),(1099,569491108309670555356087484476),(1100,26306805766),(1101,1073790980),(1102,5050914272654343882935243027849352),(1104,4612194980714376503337),(1105,1720445434923434039),(1106,76169706198142317115932796),(1107,3383607),(1108,342297762009759748),(1109,75566645434563579096678556),(1110,616565474637103347060052426914),(1111,26373832708),(1112,1711438235534327861),(1113,11437553318590417354777),(1114,9445854494553026257077),(1115,1153058409174016169),(1116,1126025815018365091),(1117,9187379370342488735798),(1118,2941225),(1119,292188912105083718936683905074),(1120,9408965514404086792414),(1121,70126220964840976305021097),(1122,13355951676603929239594),(1123,23021427557449559487068336500431509801746704105497),(1124,3383655),(1125,38690312209626245336907814),(1126,1121496924677259414),(1128,1153060609606901948),(1129,63778251530265),(1130,1139547610493231287),(1131,124825944775242850415198246),(1132,3137917),(1133,3137879),(1134,1148557009039884481),(1135,3383679),(1136,96718788444595699669344281),(1137,210564396138518),(1138,115758484511196181992644633),(1139,139101912703165),(1140,869299193969549462),(1141,2393611568569308744343827520045097),(1142,1153058409375342773),(1143,1148554809747972277),(1144,11437512784544570728486),(1145,35062796835966917395497001),(1146,1121527164602982598),(1147,139105000104129),(1148,9445881521099398504638),(1149,8338874189951964594371),(1150,1153058409308233897),(1151,1148554809680863401),(1152,139104127590556),(1153,4353895527686773055529),(1154,3481897),(1155,14020102025498824769601),(1156,1121500773102297238),(1157,128452722261108885795127334),(1158,828762948695810071),(1159,8781695141208057634985),(1160,11806492703664235782176),(1162,1724948480029810710),(1163,4722659250934311739417),(1164,7261394823392441142172082740789252),(1165,176475978784793),(1166,633901773896640339969205616837),(1167,210015311880247),(1168,3416373),(1169,193522637447200),(1170,139104127590621),(1171,1711438235534065717),(1172,9408924972660920434854),(1173,210565067309088),(1174,1589841045729755246),(1175,9445881521098727342287),(1176,2924841),(1177,210015311880254),(1178,2892097),(1179,8486524692189158899862),(1180,1616848895437365289),(1181,76473450290568017609162921),(1182,616564265785084220624243851426),(1183,1135039055814860873),(1184,1121496924676415527),(1185,77380587633864477603438761),(1186,1035953272043929705),(1187,1080989268317634665),(1188,84627500836372126210662420),(1189,9445872513898734166173),(1190,1044962122512498852),(1192,468430992873955366),(1193,1148557008100188353),(1194,69823350890521),(1195,70126220762173494508462216),(1196,70126220802705891154796680),(1197,574473396389772863569915166877),(1199,3947941025936226435076),(1201,104576031414252003748003844),(1202,8560320675683251953833),(1203,14020102025498220863548),(1204,209465555779664),(1205,115458653790277),(1206,252231817850200072),(1207,14056981996246869139497),(1209,111225898279995991999184969),(1210,1121499673590669476),(1211,11437512786193838170134),(1212,111225787599530449961615408),(1213,111225787599530449961558064),(1214,11437512786193838170150),(1215,210015311880302),(1216,1720445434923458667),(1217,594281948396884305549516906561),(1218,574474000778796584057216819264),(1219,1396172513696210985),(1220,1711438235534524524),(1221,1153058409375244457),(1223,210015244263479),(1224,14093889002893308993643),(1225,75264192600692998406480008),(1226,911162558709727166457323200553),(1227,22951682073),(1228,732894659248564768110910160904),(1229,128658297356387),(1230,5152326320066995406403524295639092),(1232,83021718872174),(1233,1121528813870031017),(1234,1720444884563640375),(1235,115758705980227952251953193),(1236,3137847),(1237,4685981960860928122921),(1238,38387564029689900451643430),(1239,1585337445162647625),(1240,108202919607636519910039593),(1241,1585337443753140249),(1242,9372081028505367707751),(1243,188021186420761),(1244,1153061709117513791),(1245,1153061709118554175),(1246,11363716799950966136868),(1247,13208364211565901963337),(1249,4722929496600915443744),(1251,12101573075741106839577),(1252,316951037621289730848450019383),(1253,137454121533602),(1254,23690272841),(1255,13577366650333239763017),(1256,576517383326867488),(1257,576511334200827929),(1258,591806673925196236353848246467),(1259,114852675792886373922201692),(1260,103669742715787666444828694),(1261,864790094702633012),(1262,1080994218402152605),(1263,571992890495352857),(1264,9187519006127642976383),(1265,576530578875932745),(1266,35667481124732908035522601),(1267,14093889002893308969025),(1268,1040457421158785193),(1269,9372080996617383247996),(1270,3481969),(1271,8412580088805770305589),(1273,9187550532427633672358),(1274,9224435015574619766895),(1275,1616862643493978222),(1276,3023169),(1277,9224389965832370176180),(1278,1616857144324857878),(1279,495453140528414790),(1280,623991300414021920405813657724),(1281,1126024165750923445),(1282,9224412494276874133685),(1284,9445881521098995851486),(1286,1148557009912447166),(1287,210015244656747),(1288,2535588435190296797479214879514665),(1289,1148557009912447198),(1290,7464421948849324555406679690543108),(1291,9298280477634134351913),(1292,531488534281371698),(1293,4868347815329110308802281329311846),(1294,7464421968192691085074856435056681),(1295,9187564045975294607524),(1296,1153058409979224233),(1297,455617249380884731266694176838),(1299,1711436584052072501),(1300,2617376772),(1301,1135039063198040173),(1303,1071985917756334243),(1304,626473225859614559696311394452),(1305,15436079223),(1306,17047142519),(1307,14094177263506701672566),(1308,115459500142646900101660782),(1309,911162558709727166457121873961),(1310,8523251547150365376681),(1311,63475763690725230194712724),(1312,8671014675666288681116),(1313,1153058409173942441),(1314,9187302806956109193367),(1315,193522570338384),(1316,93697912764109926076661782),(1317,1153061708313223390),(1318,1040457420286271559),(1319,316951037805770682384629170224),(1320,819738699427684393),(1321,12618644930687500304502),(1322,127008827957397),(1323,70126147164355531113824418),(1324,315282214042779673),(1325,6653432566578965844597690037501956),(1326,61147084234340374221105512041832038404),(1327,96718788228421268288217113),(1328,633902377806129810124039520438),(1329,1121528263912783977),(1330,1117018059497611305),(1332,4353683833214512447513),(1333,8523269560998045147287),(1334,137454725652658),(1335,4722875429763403743257),(1336,873801693950935188),(1337,1153060609606901941),(1338,13134824933800324931652),(1339,115461271264294843723014262),(1340,139650863120447),(1341,14094348405793723777151),(1342,61149356000404803658362929197324181528),(1343,12987084339226731880473),(1344,131956362322120),(1345,911196412949619837479378837528),(1347,8781708636060866953378),(1348,1148554810351870121),(1349,9335002860335821774996),(1350,122606352302232),(1351,869295895300423837),(1352,576529477954830389),(1354,96718788498638894929469488),(1355,11806488233050628235289),(1357,139654687866904),(1358,2031632),(1359,248),(1360,193522637054025),(1361,10330469446041131466760),(1362,1724943536254369842),(1363,911184322289390085587700924470),(1364,140754468823233),(1365,126450682921004),(1366,1474612),(1367,576529478692970528),(1368,8376907545761727842980796240543748),(1369,125909316575381),(1370,1376296),(1371,18589204484),(1372,21810511878),(1373,38689795655735291723309097),(1374,23623368721),(1376,9187527992980496220224),(1377,208915800236085),(1378,1477290636524453895),(1379,4686036009554618974273),(1380,61147084234340374627064499246775451652),(1381,14094393464882962890879),(1382,111225898279995991730724941),(1383,1085497268072390820),(1384,99135754491495030840434713),(1385,4868370110340477774517897425830024),(1386,756688303973269527),(1387,1153058409979617464),(1388,7464243680950084947618390249357316),(1389,11363716797751741489193),(1390,1121502422502916120),(1393,11806488226453558566953),(1394,8855473088856519991360),(1395,1720506457886023798),(1396,10920940896786378424337),(1397,4686036006805235638313),(1398,616563055457095872614973587604),(1399,11544125607),(1400,1139539913912131748),(1401,1062977070912282788),(1402,9372026982009962094644),(1403,8855473082259450224692),(1404,911162558709718143862825295913),(1405,35062907520951454840463410),(1406,419248647587059743590381569159971681124356),(1407,105014300442775),(1408,16710303751),(1409,1121528813735911607),(1410,28253675593),(1411,9371756729744946544756),(1413,70377133441077),(1415,136904902000664),(1416,99135754459968184181399577),(1417,99136086640974748669255705),(1418,4722929494951648108597),(1419,9187518980838741270680),(1420,75566645434564679346725034),(1421,96718788228421267482812441),(1422,9187541525228378931364),(1425,1139539913106489500),(1426,188024407769095),(1427,22952198151),(1428,89468922835185321613008913),(1429,13577380161132323209233),(1431,128453091209504457738747977),(1432,3023205),(1433,9187356851252155957400),(1434,1490998),(1436,13134590746069744132137),(1437,2064508),(1438,5192923331761425247986971185774772),(1439,125351037075500),(1440,1080967826297438376),(1441,12654718653737749102600),(1442,1477290635920179217),(1443,1387199403328471093),(1444,1085496718383702182),(1446,9187518980837935972488),(1447,1711436585461653569),(1448,316946806270227100554290962473),(1449,1878069771674361921),(1450,9445881512852389896375),(1451,8707908163813707784361),(1452,4706091025560509935512246559252505),(1453,14966939839),(1454,4316853400959837462553),(1455,34154958601973392925048836),(1456,9445881521098995851447),(1459,3837386691973973590038),(1460,574474002144125901626037043239),(1461,130307900350620),(1462,22952075337),(1463,1585329197415997505),(1464,1121528813870047413),(1465,572015983528304710),(1467,13355969692651907538989),(1468,4685765759488022167590),(1469,9445881521098190209182),(1470,11437260579666835947545),(1471,4169328987966397267972),(1472,8634103157169857601608),(1473,13020602547),(1474,93696436785893249061896230),(1475,9334921795542864658580),(1476,130870573657116822674391062),(1477,103671550775930616767987734),(1478,3800358072197092548633),(1480,9408924972110828609702),(1481,208915598811237),(1482,76169410761976522088439881),(1483,3121473),(1484,11843386224801097809980),(1485,2596457949340068717646204941828144),(1486,69520023853916902279889046),(1487,76773431130070601960316980),(1488,563014829305503797),(1489,1080969476504428716),(1490,1139547610493231288),(1491,22952271942),(1492,1148554809747972279),(1494,1153061708111863998),(1495,70728875746916156215885889),(1496,569510453225807800960939376665),(1497,1130506872912519316),(1498,2051917674535322768139522388650498935868301320),(1499,1080969476370210990),(1500,9335110974768318030050),(1501,1067478469435760834),(1502,623994323835375601402128957492),(1503,767592343199653063989620260905),(1504,16980353196),(1509,819738698890780713),(1511,9445881521098727104687),(1512,1148557008704118959),(1515,77380587539282837779161236),(1517,15906611389),(1518,309520072839573508968824709161),(1519,309519166034501308106014162992),(1520,4764860420),(1521,1044961019980849315),(1522,13355951676603929239626),(1524,1153058409979240617),(1525,125356406186101),(1526,1720480069606957174),(1530,22952271894),(1533,13134644789265474297892),(1534,8560081976655388672039),(1535,9445881521097116483766),(1537,1153058409308528824),(1538,9445881521098123124919),(1539,1153058409173917865),(1541,108203214782563847118823462),(1542,70126220838741285646262440),(1543,878300893853974677),(1545,93696104703966975753502742),(1548,31133455745708161044389913),(1549,819753550150434983),(1550,1711438235534458933),(1551,815249400431673497),(1552,11806479219254303842345),(1554,1121528813735911605),(1555,1026926280371798116),(1556,116012302827723),(1557,732891938021772498227228344345),(1559,14093884494345543729217),(1560,11437553347727542640678),(1561,69290755839559980299298135564664758364),(1562,9408708772937415934118),(1565,574474002033287802400930152614),(1567,138546786729990),(1568,8855513644349823500479),(1569,15385651971065773834314),(1570,886437609876110615935302811703),(1571,1080973868778971237),(1572,1441220604597821465),(1573,96721149938648736873816116),(1574,12215287859),(1575,31435871780650792790573081),(1577,8781695141208057634991),(1578,13691871431),(1579,9371999958213174616116),(1580,8855491096657825472564),(1581,1612349146651205705),(1582,107212988154007),(1583,1540287702308937753),(1584,1720444884563665006),(1585,76775645036653103243755572),(1586,75566571647587285130903714),(1587,13825851550),(1588,136355549028477),(1589,37783212016549500606545993),(1590,1135028615018684581),(1591,6198682539346090704949),(1593,1148531167496429742),(1595,77380587633836988806045844),(1597,77077581330124838779936937),(1598,950362887616233629),(1600,1153060609606951093),(1602,11806425149670294888473),(1603,139104932946113),(1604,4722938498853173518374),(1606,1153060609606910133),(1607,208915598417973),(1610,77380587633867229000147170),(1611,9445881521099196866719),(1612,38690312232148091160625184),(1613,9408961000904961990831),(1614,1031425481885638804),(1615,1153060608600244453),(1616,1080961229026295973),(1619,1040435979809628329),(1620,1711471770840572020),(1621,4739256843879305619504799390590219523744645128),(1622,633898146676441610717519790248),(1623,1076489519061254295),(1624,927847638929694901),(1625,23221330012),(1627,11438017259179548541030),(1628,1148557008368713906),(1629,7342521988647310642189114535886852),(1630,1139541013222138045),(1632,13020618931),(1633,1071983720276615337),(1634,1121523316177100871),(1635,1646745),(1636,1040457420152053829),(1637,75566387153116153976996021),(1638,27917738009),(1641,15436529783),(1642,17047535735),(1644,139654890127489),(1645,1080990367828803655),(1646,911196413097328924447967518744),(1647,76775645036653103243198568),(1648,76776087785534671073902716),(1649,14130714902957698392089),(1650,1126026914529951907),(1653,886435798775308937215613927524),(1654,7121289989799294681252),(1655,918840439138066596),(1657,9224444020573777477795),(1658,108207494967673684744871988),(1659,1144013270056673332),(1661,15975389310328653553689),(1663,4686036009551195873305),(1666,8412580081106571526193),(1668,139654084427905),(1669,138552223989949),(1670,138554572800129),(1671,900825488791502881),(1672,1139516820879220884),(1673,6936791021115222990996),(1674,131954281291901),(1675,9298212981914779746415),(1676,113263121064133),(1677,138553767395445),(1678,68915892985504563731906708),(1679,76776087731461784570167414),(1680,828762948898160788),(1681,454917442125602841),(1683,108207716346633461786214464),(1684,9372026982006338330733),(1685,9408960999806121476265),(1686,103372013050144048399908886),(1687,138555109965941),(1688,7121289989799294681236),(1689,139654889734273),(1690,69822679687193),(1691,11437801045707048001543),(1692,105565196886077),(1693,136355549544577),(1694,9445881521098123108527),(1695,108208159095515029616263292),(1696,824258248953856148),(1697,131954281291903),(1698,138555109671041),(1700,9187347846801680384148),(1707,1026926276680384575),(1708,1135007170179334207),(1709,1616862093134118974),(1710,14094366420188609372266),(1713,6936804533563976687785),(1716,9224435015574619766959),(1718,106663500767381),(1721,1540359725622575159),(1723,636371306339701190894801985672),(1724,115461049885357058257051766),(1725,13614165544744260255752),(1727,594265626717547729610062332016),(1728,911162559152462536124947824688),(1729,900825487113781311),(1731,115461271246285942771671158),(1732,1126024165751013559),(1733,940906974040006874675475808348),(1734,792351145461640695515882455142),(1735,619045283687622302266452934804),(1737,8523251547150365376687),(1739,115461271264321232002080886),(1740,70377267511318),(1741,77380661420835825511833774),(1742,1144050657680343103),(1743,139654621298817),(1744,1144050660901650561),(1745,1080989263552553060),(1746,9371756729744946618484),(1747,9187347846801680384164),(1750,1135039062794477680),(1751,1053947874578931818),(1752,1873567822254096449),(1755,1135017065582485575),(1758,1414199006632255530),(1760,7464521016092211420151063285416040),(1763,9335178530961013440693),(1764,11806492703664705568785),(1765,9445872513898734256309),(1766,1477237859294978065),(1768,193522637176849),(1770,819750800968704165),(1771,15385093524711979917386),(1772,38690312232151390903615541),(1774,1477307135037341713),(1775,138005353857153),(1776,864791196094103604),(1777,940906973818645945790961188956),(1778,623997346445266222128456769692),(1780,170428664832025),(1782,170982649094206),(1783,767593552125670840301001302066),(1784,767595366990482119991485136999),(1785,3023211),(1786,93696104699460626541756441),(1787,824257148703932567),(1788,9371999958214516793416),(1789,25569050646),(1793,9372026978706796634212),(1797,8634103146174741323828),(1798,1080969475765837876),(1799,1035933476069449830),(1800,1026926276814708836),(1804,107599010113662215692558372),(1806,1153058409375260853),(1807,864791194214326296),(1808,4362526745),(1809,9224435015574619766949),(1810,810731500172943415),(1811,1148554809747972280),(1813,1080990367829262441),(1816,77380144848956864285180080),(1817,1540357528612962406),(1818,96721445131589912500363336),(1819,11806492703664571351057),(1820,122608969900226),(1823,574473698252265855907775398024),(1825,9187541524128665608361),(1827,9187509997278986649769),(1828,886435798775182818832452173879),(1830,1148554810351853737),(1831,115461787800175793920598116),(1832,1044961022799544493),(1835,8855491123049795526708),(1836,911162558709727165907366060073),(1837,871582331840061643264327942250),(1838,1153058409173934249),(1840,75264118804708954893262984),(1842,93700163600222567883661412),(1846,128649974612012),(1849,70125077064037075755761816),(1851,1067478468093321378),(1852,886434589775576235609181421666),(1854,1044962122311262374),(1857,14094393464880949616712),(1858,1139547610426122409),(1863,1044962122311393487),(1864,27918254150),(1865,1121528813937238199),(1867,623982233175118802620966117477),(1868,594281948396992400739753869413),(1870,75264192600716638376313001),(1871,70126220951337324852560030),(1872,1035933476069548134),(1873,4665449442890753062651164967305266),(1874,188574834753568),(1875,68723839262745),(1876,9298239982625514258544),(1877,616563661248256823829464424600),(1880,4868352778877179779426981237825672),(1881,1126026914529992867),(1882,9408965514404086735070),(1883,1148554810352263352),(1885,13614206093635862962250),(1886,1026904284635602977),(1888,6490866307219403400793224450211900),(1891,626473226302449032197855346844),(1892,108207494967689079249813610),(1893,108205022599511867673845830),(1894,140204713009345),(1895,69823804956933137469309123),(1897,7261726629408744745081686582952006),(1898,6490965353303247542641548289933372),(1899,89468923177520469366997009),(1901,881482223826967479481662873641),(1903,522476387425509401),(1904,131953610121328),(1907,1121525515335098537),(1910,65304815980953965806594515873294237700),(1912,1117024664285675625),(1913,1117018063188664425),(1916,911162558709727165907567386669),(1918,114857251058329800143585372),(1920,113263322398919),(1921,1153058409308135593),(1922,9445881521099398111407),(1926,9335178533711067709628),(1927,909835989534924979),(1930,9187537021625664159913),(1931,1153058409308160169),(1933,1121527164602982471),(1937,70126220951334025914785955),(1939,1031436477001932956),(1942,1896072072871206937),(1943,5152207463313457604672643712999494),(1945,14020102025498287898689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103e21a80d514ad 0x16742fd858d05d1 0xda456e87f91016 0x254c62683c704e2) (w 0x182c1bf85e90522 0x16c6ea84330976 0x23d4123840f1a32 0xff411e850908ae)) (q (w 0x87411e82470396 0x115c186810f037e 0x14240a483fd11ea 0x1ac1e3879f012a) (w 0x163428341498072 0x2544488d290f3e 0x72e1fe8b56837f 0xc40e587290a0d))) (q (q (w 0x224469481bf106e 0x23f44338ba50bda 0xe40a488ff049e 0x526035879f012a) (w 0x161410981811745 0xe0c08f823f12ae 0x174442441bf969a 0xec40680cb037e)) (q (w 0x1ac01c8509078e 0xe3c0a48d0910b2 0x72e04a88670f3e 0xe3c138c0cb0ba1) (w 0x21644248a9b0f3e 0x25443381491a12 0xc3408781e285d3 0xff447a850103c7)))) (q (q (q (w 0x142457a857b10e6 0xe3c442806b0072 0x254433882308e6 0xc9443943698f3e) (w 0x387430c809907e2 0x32c01a823106d2 0x11cc17483c7101a 0x219c1c781cb1046)) (q (w 0xe444288591a12 0x524035879f012a 0x72e0f184568133 0x78e23983fd11ea) (w 0x72e23981cb08a9 0x2b441a6807512d5 0x19ac12f86fd0152 0xd423980cb071e))) (q (q (w 0xa4450642e98462 0x1ae457c8b1b1456 0x72c2c182e90e6e 0x69c01a823103c6) (w 0xe3c03580390a12 0x26220e5c79f0c02 0x84465c41e3897e 0x15bc0f18821141a)) (q (w 0xc3409283b70102 0xe22108c45508ae 0x203c03b8a0d0522 0x14c40b877d097a) (w 0x8442be858307fa 0x1c0433f87550c6e 0x206c1f886f90dee 0x6fc30080cb0396))))) (q (q (q (q (w 0xe403583c70076 0x14e3cf838f0a12 0x319c106837f08b5 0x180c15280c50b4e) (w 0x3aa03bca13141a 0x21440358509118e 0x1e7c0a4881308e6 0x3ae0a48d0d0ffa)) (q (w 0x159425f847b0df5 0x14c40287f71016 0x6fc3cf838f01d6 0x1dc68683c70076) (w 0x142401c806b0132 0x9d44af40538292 0x1d5437585b9079e 0x12fc1ea83ed0dee))) (q (q (w 0x1f743ff88650196 0x217c42587b90f1a 0xf1c03b8d0d00a6 0x1ac3cf80390a12) (w 0xc8201cc0990292 0x28343018053818a 0x159203bca130b52 0xad2075c75d0dfa)) (q (w 0x15bc33f83b71e36 0x15945d789d70df2 0x34342a480eb07aa 0x52404c803900ee) (w 0x1ae284879f00d6 0x211c405800714dd 0x343403580eb90ca 0x26401c850900ee)))) (q (q (q (w 0x1592035c79f0292 0x1ac41c87fd0b7e 0x1dc68680eb0a92 0x14243cf80990072) (w 0xe61e183c70292 0x1ae50987571419 0x319a03bcc7b194d 0x364c109821514d6)) (q (w 0xc54189829b1982 0x214200dc23d0036 0x24c51e40999752 0x3462049cc7b047e) (w 0xba439b41cb80b6 0x255c0c88eb0841b 0xb3c0344191837e 0x9f416d82e3017a))) (q (q (w 0x154a034c611048e 0xf5c22a421186ce 0x27ca04ac509012a 0x8c405342758a12) (w 0x1f46a442cf8196 0x139c5b5827b05b7 0x34cc00f8d08862b 0xc961fe8b688643)) (q (w 0x2e0a1a6c0090a5d 0x1d321b3c1c7181a 0x2c1a1b4c67b1242 0x140c4034389946a) (w 0x2b9427d43d7903a 0x10564098839109e 0x201c4298de91085 0x13403e85b4882f)))))) (q (q (q (q (q (w 0x2f8c18282fd04f6 0x23d203ec48d048e 0x6c19780890a52 0xc2c081807d0cee) (w 0x6e2468367048e 0xc4c19583150ced 0x2f8c1b3801b127a 0x13200dc48d048e)) (q (w 0xbf4173827b05b6 0x10cc2188103060a 0x91c5f1801b000a 0x3282002c3ff091a) (w 0x63c0f980af00ae 0x236451b401b84fa 0x1634670407d9bc6 0x16ac539408998c6))) (q (q (w 0x2f5c0438900831f 0x71c67642db8b96 0x7dc536802285fb 0x304a182c0fd038e) (w 0x8bc3e7430b8d3a 0xc4e1e381ad0f96 0xc562c685fb0d51 0xf1c3e5432f84de)) (q (w 0x134e3aa8ac288f7 0x2aaa273c7e90bf6 0x19545678e6d11e6 0x16ec07684bb0fc2) (w 0x6b43ee83d50f9e 0xfc01e858d0786 0xf0c73944fb81ce 0x124c12781b7078e)))) (q (q (q (w 0x2c0c27d87d68a07 0x140c3e780ed0fc2 0x139c189839b01ce 0x24843aa826f0386) (w 0x323c3ed43138fda 0xc62189c7550626 0x245448f44e78786 0x1aa2281c22309f7)) (q (w 0x1d542c6826f0be2 0x204411187f68a0f 0x21da285c1d30a22 0x323c429450d8bf6) (w 0x147e3aa8c8e8a2b 0x16ea292c599109d 0x204c213885115fa 0x9bc2d8851f0f6e))) (q (q (w 0x70c3f583130eaa 0xe6c07386550b1a 0x2a242d3821d1242 0x1d5428a84890c12) (w 0x1454581879e8a2b 0xc563aa83148a2b 0x147e18083a31b11 0x1e1413783150a29)) (q (w 0xfd437643158a0e 0x39c567843319a6 0x3d4521821d0736 0x24842d881c3091e) (w 0x16342dd84bb062a 0x1d5445885ed04de 0xff466986ec8a2b 0x163418a81c307ea))))) (q (q (q (q (w 0x14f62fd879e862b 0x2d1a29fc7551162 0xcdc7138433043a 0x145418a853f0912) (w 0x16ec25d88b10bda 0x141c3c287550b1a 0xc561ea892104de 0x35c28ace8f0ead)) (q (w 0x141c3c2453f975a 0x58c1bd84b28a83 0xa440628dbd07c2 0x3162d685e30bca) (w 0x14341fb85990dd9 0xed22a1c0c50a4e 0x1464062454580fe 0x15ee2f686ab0aef))) (q (q (w 0x16ec26584bb09a6 0x150418a826f0b1a 0x70c2a183d50eaa 0x134c2f685410d56) (w 0xf542dd84cb0976 0xc543aa826f0b1a 0x150c2bb886c8a87 0x16ec25d84cb0bf6)) (q (w 0x150426985ed07aa 0x1d54137858d062a 0x15ec63443158d56 0x134c1ea85bb0976) (w 0x1d54137858d062a 0x134c311888089a7 0x16ec3ce87c30626 0x9bc2c6831507aa)))) (q (q (q (w 0xc4c54e44d38eaa 0xd540224541862a 0x155c17289d4808b 0xfdc26442eb85d6) (w 0x155e2a086cc8a87 0x34c22bbc48f12c9 0x1d2402f457b838e 0x1624176831906f2)) (q (w 0x1174657821680bf 0x11dc3f642ed880a 0x29c05587ca86f3 0xc3419386d50cda) (w 0x3040fb808b05da 0x71c1ee8239119a 0x2ae030806300ce 0x2a4176c0850f95))) (q (q (w 0x18403186d50cda 0x1ea405445bf80ea 0xf1c28487cb0a9e 0xc9c209830d08ba) (w 0x19c03a85bf168a 0x1014032806100c6 0x2f7c3f845bf8fba 0xc3422e818f0a12)) (q (w 0x1940308067064e 0xaf22f4c7dd080a 0x19b431b80a703fe 0x1f6c3e585e90daa) (w 0x7dc123824d0b42 0x19403080630b7e 0x2ac3eb847d0fd2 0x117c24187dd01ce))))))) (q (q (q (q (q (q (w 0x18c14982bc83ff 0x133c4bd42bd80ca 0x9f42fbc7f10bd3 0x18dc39882bd0fb6) (w 0x99403286d50d9e 0x167c6468360857b 0xbc41da84a7095a 0xc9c179830d08ba)) (q (w 0x2e0c0f482bd168a 0x9940ff85870b02 0x1fa4202806100ce 0x39c05587d708fa) (w 0x7fe22f84830fba 0x17b42f785c50fe1 0x1e1428484a71392 0xc3422e805d05e2))) (q (q (w 0x2d1419382f30826 0x1f74202806100ce 0x1765c185810b0e 0x63a15ec0650bd1) (w 0x1cc415e87f10b3e 0x1fa422f805d0d9e 0x17624187dd08fa 0x17407385bf03f1)) (q (w 0x39c05587d703fe 0x194030814715d2 0xfc1bc8b3f08be 0x1f7423e87e9007a) (w 0x1fc202ec7ed0906 0x2cac26785ed031e 0xc3422e85090a9e 0xb0c12f8731064e)))) (q (q (q (w 0x184033805d0d02 0x2cfc22f840500ca 0x1fa401e803f06f2 0x1fb424187dd08fa) (w 0x63c2f68abc80bb 0xb0c37e87310bee 0x17408781470d02 0x2cfc22f806500c2)) (q (w 0x1fa401e803f06f2 0x1fb424187dd08fa 0x321c3a687da80bb 0x19ec49087ab0fe2) (w 0x4c402e87d31dae 0xfc1bc8b3f08be 0x1f5a02ec7ed007a 0x1d545c940ab92ea))) (q (q (w 0x1f74267897b0e5e 0x1fb423e84830fd2 0x2cfc22f80650fe2 0x7fe01e803f06f2) (w 0x1f6c15ec23108f5 0x7fc02e8361990e 0x7c3f6405d8fda 0x1f4c1b48ed683ff)) (q (w 0x1fa423784110262 0x1fb464387db03fe 0xfbc49a8dc886d3 0xf443018785052a) (w 0x18c03385c90b8a 0x2ae14980aa86f3 0x18dc57482c501ce 0x155439887390586))))) (q (q (q (q (w 0x18c03383790976 0x4dc595437980ca 0x1adc16189ed028e 0x101403280610d6a) (w 0x9941bc413780ba 0x16ac1b481371c6e 0x1f6c0ff87e908de 0x1fb41b087ed190e)) (q (w 0xd8664387ec826f 0xd841b4c6010fb5 0x4de0ff87e9026e 0x1740ffc4051771) (w 0x1a3209bc1370fc2 0x145c259835f18aa 0x1a543ac832e86bf 0x11ea197c7e90736))) (q (q (w 0x1fb41978361845e 0x4dc3f8805d06be 0x1cba197c0e7085e 0x17bc2a8835f862a) (w 0x115c28485270f0a 0x1fb436b840f0976 0x174202806500ce 0x1d1419781370fe2)) (q (w 0x1fa21bcc7d30262 0x17419783790cae 0xcbe09887450fa6 0x115c284835f0a9d) (w 0x19c267846f0fda 0x1fc402e840500ca 0xb5c22d435f826e 0x6241af87e90a2e)))) (q (q (q (w 0x42408680d50096 0xf43a2832f167e 0x1f4c02e8131007e 0x62602e8b48821b) (w 0x1fb43e583c90fb9 0x4fc0a1822f08e2 0x4fe076806500c2 0x43c09f83130cf5)) (q (w 0x1f4c09b87f10312 0x1f8426e8ace8313 0x10ca0c4c10d0312 0x43406e816d09d2) (w 0x5b6202805d0326 0x17420284a90865 0x5b422b42d7821a 0x5b602e840505ae))) (q (q (w 0x1fcc2f7859518dd 0x10cc06884b90b5a 0x1fc402e84050262 0x1fa408687d3026e) (w 0x1d544c442d78312 0x1fcc2f785510e5e 0x10cc28485270976 0x1014032806705ae)) (q (w 0x1fc43e9858d00ba 0x6243f4810d026e 0xc4c397410d82da 0x25e409b87f10fa6) (w 0x43459f84cf08de 0x19c01e81890fd2 0x4dc3f88065007e 0x17b447687ec821b)))))) (q (q (q (q (q (w 0x6262ff87da82db 0x38da0b6c7f102da 0x162c59f42d784d6 0xfc01e83650006) (w 0xcbe1e187dc8627 0xc4c1afc7e908e6 0x1fc4086805d02da 0xf545ac4379826e)) (q (w 0xf0c3ee83c70f96 0x5b418987e90fb6 0x4dc3f8810d00ba 0x15545a9872e87df) (w 0xde41f78b3f099e 0x19c01e83130fd2 0x5b43f88065007e 0x1f6c02e8137021a))) (q (q (w 0xde43f643ef8fda 0x104e1798b4486f3 0x133c3f080050dae 0x1b3c4f685550976) (w 0x1fa455e86f90df6 0x1fb403280670626 0x4340b683ef06f2 0x4c402e81370fe2)) (q (w 0x9f471b87da80bb 0x2bcc3f0410d84ca 0x2cac25d84bd08be 0x4de03280670aa2) (w 0x1fc46018967167d 0x23a4132827d059a 0x22c0f987d70fb6 0x28410e82290462)))) (q (q (q (w 0x1cbc33387550152 0x39b403080630e62 0x1fb401e803f00ba 0x28604287cb00ea) (w 0x39b429d8039026d 0x1fc2054c03d007e 0x1fa400f81378626 0x1fb402e80a10152)) (q (w 0x1b1c0c487f08143 0x369a0b6c01f08fa 0x1fc41b4818984fa 0x7ce0b687e90bf6) (w 0x18dc6e4810d0155 0x1f6c05482310e72 0x17400f81890fd2 0x282055c7ed03e6))) (q (q (w 0x1fa2050c7ed03e6 0x1fc44f683130152 0x1f2c71b80ab0d6e 0x91c12682650fb6) (w 0x2840fb81f9043a 0x28602e87ed03e6 0x38da055c3fd1639 0x9cc11585ff1732)) (q (w 0x1bdc1f5410d8b1a 0x18c03383d50a82 0x7ce2398c6a8313 0x1f4a1b4cb311671) (w 0xfae05083798312 0x1fa43ee84731689 0x253418382f3003e 0x1b3c59c87e108ee))))) (q (q (q (q (w 0x39b405487310e0e 0x2843e9803d007e 0x1fc400f87e900ba 0x25b43e543ef87d6) (w 0x235410e82510fae 0x116e03080630b4e 0x11dc2a78369167d 0x39b4032806708be)) (q (w 0xda601e803f00ba 0x17b4300845b0fb5 0x1fc400f87e907de 0x2843e9836907d6) (w 0x1fc400f80390fd2 0x1f82050c05d07d6 0x28425d84bd0156 0xfac3f8801f0fd2))) (q (q (w 0xf401f805d1cda 0x2ca44988b388143 0x2ae01f803d167e 0x1fb2050c0a10fd9) (w 0x6243f843eb8786 0xc3e98189803e 0x104c21843ef8fda 0x97c398854f0976)) (q (w 0x19403386810586 0x2caa22dc47707fa 0x11642f6830d1af6 0x50c10e810f1806) (w 0xe4239845b15d2 0x1fb423b83ef0fd2 0x19c1fe83eb0fba 0x39c02e806500c2)))) (q (q (q (w 0x7c3f443eb8142 0x2fec2a983ef8fe2 0x1b3436787050e62 0xcba23dc06500ce) (w 0xc34284847b064e 0x184033845908ae 0x284073805d1cda 0xf401f83eb167e)) (q (w 0x11ee10e85a70bda 0x23343e582290fad 0x4243a8852f00f6 0x43c23d8409080e) (w 0x4c403280610286 0x8741f580a101ce 0x4fc00787d280f7 0x1ec23781390fd2))) (q (q (w 0xf401f83eb167e 0x1bf455e407b843a 0x169c2f6807b0d02 0x293c3f9407b843a) (w 0x42603285ed0c06 0x8a43ed829d0fad 0x4241e387cb1856 0x2fec20c87f10ade)) (q (w 0x1f4c39887070586 0x1f7425e83690a9e 0x11f424187e90072 0x19c10e807b08be) (w 0x284073813100ca 0x39b41f58b3f07f2 0x1ee01e803f00ba 0x1fa401c84bd0a9d)))))))) (q (q (q (q (q (q (q (w 0x1cc45fd87f1003e 0x2ba433d82c30e0a 0xfc736806500ce 0x11c41974109807a) (w 0x284073807b0212 0xf401f83eb167e 0x1fb203dc7ed00ba 0xf1c3f640a186c2)) (q (w 0x42411487ca8213 0x2843e981c70fae 0x2adc03c40a180f6 0x12f42a787310cce) (w 0x23b4601845f167e 0x18c3ba8067048e 0x39b43d3806500c2 0x74c050803d007e))) (q (q (w 0x1e602e853b0072 0x1f843f884771929 0x4e625d84bd097e 0xa4c3e58cfb0e71) (w 0x4fe03d81c70fae 0x117c23983670fb9 0x1f6c09c813f0a9e 0x19c29d803900f2)) (q (w 0x174736813100ca 0x16042c2803d007e 0x4da03cc7cb00f6 0x1e43f4801f02da) (w 0x182c3f940798fda 0x4fc46f87db1146 0xe425f85510e5a 0x19c3f683130fd2)))) (q (q (q (w 0xfc02e8e6d00ca 0x1ec0e387d7007a 0x1c3a09bc0790bda 0x180c3ed87f30b2e) (w 0x1fc43f680650c22 0x1f5c3e58079026e 0x1e6084807b038e 0x11dc22d8b69028d)) (q (w 0x4c403280610156 0xf401f805d1cda 0x1f4c050807b0b0a 0x1fa401c847300f2) (w 0x9441e487dd0722 0x1e41bc410980ba 0xd7c09bc01f0fe2 0x1cc4046809a827f))) (q (q (w 0x4e415d854f0fae 0x194030806300ce 0x12fc39e409b88ee 0x182c30887f30fe2) (w 0xe405580650136 0x1f2c09f81370fd2 0xfc02e8e6d0212 0x1ec2c08585007a)) (q (w 0x1fb403c87d30142 0x18dc1338e368137 0x1f4c05080a90e72 0x1fa404d87db00f2) (w 0x2472050c7ed00ba 0x12fc08640a98c06 0x1f4c01e803f1cda 0x17404d87db00f2))))) (q (q (q (q (w 0x32642cb87d68157 0xf443f983011982 0x2ac3f88ec70152 0x414217804b008e) (w 0x1f8406c847714ae 0xe43008b510142 0x4c403180670fd2 0x161401e803f1cda)) (q (w 0x1e43e9807b0b02 0x1743f6809b0fb6 0x1e43e987ed0312 0x39c2098a1e80bb) (w 0xf0c3ee846b15d2 0x2aac08684bb098a 0xb0c01e803f00ba 0x17fc71b86b50d9e))) (q (q (w 0xcba03cc2730456 0x39c574807b88d6 0xfc02e8aab0caa 0x38dc35a82c3007a) (w 0x1f9c139822b0bfe 0x119476b407980f2 0x1ad41618079167e 0x74c11582731c6e)) (q (w 0xfc02e8aab0262 0xbb203cc5ff007a 0x7dc0458075013e 0x1f5c0e38239119a) (w 0x51c073810f0222 0x194030806315d2 0xf401f805d1556 0x26e16186670fa6)))) (q (q (q (w 0x26a04fc23900dd 0x17455586b500f6 0xb5c03c803d007e 0x1b2a03cc2bd0bfe) (w 0x37342cc830f11ae 0x117c1ee810f00f7 0x185415d84910fba 0x2aac5818b3f07ee)) (q (w 0x26e01e803f00ba 0x2863658679174d 0xa7c3f98dcd061e 0x117c24887dd0136) (w 0xfc02e8aab0576 0x1e43ed8615007a 0x44403d87dc8137 0xfdc232809b0fae))) (q (q (w 0xfc02e8aab167e 0x1f6c1e18c25007a 0x444185407b80f2 0x2f2c66987d7011a) (w 0x12441e48e930f96 0x174555806100c6 0x1f4a030c03d007e 0x11ac6ee807b0aae)) (q (w 0x1ec3e980610fba 0xf401f805d1556 0x38da030c0790fb6 0xffc130407984e6) (w 0x2abc3ee407b8fc2 0xfc02e8aab00c6 0x1843f485fb007a 0x133c03d87e68137)))))) (q (q (q (q (q (w 0xf5439f84bb097e 0x17ec032806300ce 0x1fa4234809b0fd2 0xfc02e8aab00c2) (w 0x1a4c3e54061807a 0x1843f8801f0fd2 0xf401f805d1556 0x1761e383c30fba)) (q (w 0x33b2030c1c71869 0x1fb203dc1c704fa 0x3cc040405d80ba 0x44538409b983e) (w 0x3e41da83090602 0x4262c182a08157 0x1fb430085ff07dd 0x43447f87da821b))) (q (q (w 0x4363f6805d0f9e 0x1fb402e88ff0f9d 0x1bf46e841378fe6 0x39b425f85510e6e) (w 0x19c01e85090a4e 0x4e60868065007e 0xec4e981bf0fad 0x12141e383c30f96)) (q (w 0x4343f6805d0f9e 0x4e409b87db0fe6 0x4e63f487f307aa 0x1f4c03c8b97144d) (w 0x1743e7821d0496 0x3adc09c40798fda 0x4343f683d500f2 0x1e609b87db0fe6)))) (q (q (q (w 0x1f2c11f85d10fad 0x1fc430186270b4e 0x19c3f9810d00f2 0x1f3c3f6848500c6) (w 0x1a84459407980ba 0xa5c0e082c50d6a 0x1f4c3e587db0fae 0x92c129824f047e)) (q (w 0x1fb40328063043a 0x19603c805d0f9e 0xec4aa81910fad 0x12141e383c30f96) (w 0x1e402e87cf0fda 0x24ac499410d8fb6 0x432031c06300ce 0x121400f8065174a))) (q (q (w 0x19602e87cf0fda 0x1fc455e85070ded 0x1f5a032c07900ca 0x18c1488ca70532) (w 0x1743e780650fa6 0x2e943f8406380f2 0x121419085f1049e 0x173402e87cf0fda)) (q (w 0x1fca031c06300f2 0x93c24985f11c4e 0x17fc2fd87db0fd2 0x1963f6805d0f9e) (w 0x37742cc825f0991 0xfc0318aab07ee 0x34ac59f845f007a 0x389c24a803d007e))))) (q (q (q (q (w 0x1fa430087db049e 0x1fb403287f1003e 0x1f4a033c05d0f9e 0x18c71380670106) (w 0x1fa430087db049e 0x1fb403287f1003e 0x1fca02ec05d0f9e 0x7c3f4805d0bea)) (q (w 0x1763f680650fe2 0xf0c3ee89cd1579 0xfc0318aab0fda 0x2bba01ec05d007a) (w 0x34462a84b10096 0x11542d68589150e 0xfe202852708ae 0x17622a82f500d5))) (q (q (w 0x1ffc031c3351139 0x1be45c989af1002 0xedc370867f0eaa 0xc3424289a30f3e) (w 0x1963fd859d07aa 0x16740328ba10ff1 0x1743fe87fb1016 0x10141c18455061a)) (q (w 0x196242852711fe 0x19e38086371891 0x2132035c17100c9 0x26bc5c9884b00c6) (w 0x1d5437c89a310a6 0x2964370867f104e 0xc340358427132e 0x23fc22b810f08aa)))) (q (q (q (w 0x1214202852700ba 0x12ec1c3406380ca 0xf3c2b783411312 0x19fc3aa86eb076e) (w 0x32c1f686f90dee 0xc34031883907aa 0x23fc202838308aa 0x18e03284850a4e)) (q (w 0x18c42b8e21108d 0x17447f838300ca 0x17624284050a4e 0xe0c47f85ed14c1) (w 0x18e24284050a4e 0xf2402f8587007d 0x46422a85ad1dce 0x1214202852708ae))) (q (q (w 0x141202ec06300ba 0x9f42e2405f899e 0x1963098aa880c7 0x1ae40087771079) (w 0x18ec61d8a5503e9 0x71c08f8ca7046a 0x34612d85d280f3 0x2b143658679164d)) (q (w 0x1664244848d0f82 0x2c92086c7c308be 0x1eec21087170dce 0xa422f8599021a) (w 0x143c630410d8056 0x1eec1fb8b66826f 0xa4013802b193e 0x238c21e4139821a))))))) (q (q (q (q (q (q (w 0xac2f686030f8e 0x7c3e08599004e 0x1efc1fd8b66827f 0x9c015813f0272) (w 0x32ca09cc7c30052 0x4fe2d684af07aa 0x16dc1e781770089 0xf42f883d51312)) (q (w 0x4fc3e3850f008b 0xfec28487bf015a 0x11143dd83f50ae2 0x1bac38a84210886) (w 0xf0437086e50eaa 0xac3e181390f8a 0x10ec01480270ede 0x11ac3d741398b32))) (q (q (w 0x9843d887b91c86 0x1141ff80ad0b1a 0x4e421d876f0f76 0x1efc37086eb0eaa) (w 0x7c3e28029088e 0x1b9438a81370f82 0xac1e0867f0ece 0x1b7209fc599004e)) (q (w 0x162c4c484d909ae 0x17c41ea83cf027e 0x4dc3e0801f0f8a 0x1b8437587550ede) (w 0x1c54223867f0ece 0x166401383c10dca 0x4de3e1802b0052 0x39744c58d370f61)))) (q (q (q (w 0x29209fc5a7043a 0x43409f87af08d6 0xf0437486a70272 0x1664013802b0f86) (w 0x1eec23180a4821b 0x4363e18139021a 0x1f041ea89af0149 0x17b430186090f8a)) (q (w 0xf0433f86f9021a 0x166409b87c70f86 0x2662086c0270056 0x1d142594137917a) (w 0x1ebc66483228273 0xc3e08473071e 0x4343de80250056 0x50e18a87b0827f))) (q (q (w 0x1f1408687bd0006 0x259c2894147803e 0x9dc31f826f0e4a 0x1eec2c583650f62) (w 0x1d9c0f086f3028e 0x1b8433f87550df2 0xac2ca85f1077e 0x7c3e280270ede)) (q (w 0xf408687bd0f82 0x1edc1238142828f 0x1ba433680a70196 0x8743d683b90dc2) (w 0x51c3e38eb7078e 0xac3e0801f0f8a 0x4343de8025004e 0x1edc1168aa28287))))) (q (q (q (q (w 0xf1c47f87b10f5a 0x11cc3dd87af027e 0x1b443368ac508da 0xac1dc86e50dd2) (w 0x4343de8025004e 0x330a012c143063a 0x11cc3dd87af15ce 0x1ef42fa8ac508da)) (q (w 0x1b440a1831d021a 0xefc33f87670dca 0x943e38595004e 0xa452c87b30056) (w 0x4fc3dd40298056 0xa43d88ac508da 0xac1df86e50da2 0x16540a1831d004e))) (q (q (w 0x29458080250f8e 0x181c2d48942804b 0x9601287c2804f 0x2142014c03d1136) (w 0x213c42688131c32 0xf0c24b402b8bfe 0x2f042e381ed0b4e 0x377c64040a5803e)) (q (w 0x4362f68d3b1a8a 0x17fc421801f108d 0x2209fc8390c02 0x23341ee8143854e) (w 0xa442ff8206828f 0x266c2ff8ea282db 0x7140b685e50a32 0xf1c0a3813f1402)))) (q (q (q (w 0x3cc0528d0d0786 0x17b407b80d501f6 0x29608683210876 0xc8406a83c7028d) (w 0x162c32340f7821a 0xac38188a71cca 0x16b44cd80f301ce 0x7142cd843b01f6)) (q (w 0xc8405280f7027e 0x2942d48c3f021a 0x9401e810d0642 0x29623e89288057) (w 0x3de1908d0d10f6 0x5b622c8e7d09cd 0x3606d80d5001a 0x10620bbc6010f3d))) (q (q (w 0xf41fc80cf1976 0x138c2508705004a 0x1ff41fc89970dc2 0x5dc429884d10a2) (w 0xb458b84bb027e 0x39c1e3818f191a 0x3422f85cd01f6 0x7c2f683210b52)) (q (w 0x383c43b400d821a 0xac086801f001a 0x3dc0528ea0801b 0xc84015800d1a1a) (w 0x3606d80d5021a 0xae10b8aff0425 0xb610b81430425 0x4ba052c46b0cd1)))))) (q (q (q (q (q (w 0x93c0db851b0786 0x1e7a036c61500da 0x316c40040db935e 0x3de389867f18be) (w 0x43642589550ffd 0x28a2097c9550ff1 0xf44b14143807a 0x943244189804a)) (q (w 0xf444c41b7807a 0x9430d41c1804a 0xf401287d483c3 0x81e01288ae83db) (w 0xd6a115c0250c51 0x9436d4251804a 0xf401288a884a7 0x97e0128ad884b7))) (q (q (w 0x2ac2139c03d17c1 0x194213bc025007a 0x2d7a150c025007a 0x1872153c025007a) (w 0xf448c42bd807a 0xb5e01e85f8858b 0x336012803d0199 0x187a176c0251dd9)) (q (w 0xf426842f5804a 0xc4e0128b7e8617 0xc8e01e802514b9 0xcbe012803d1591) (w 0xcd601e802512bd 0xd6e012803d1571 0x96012803d0d81 0x208201ec03d0c55)))) (q (q (q (w 0x3b4a1afc81d0bde 0x21ec3848db713ee 0x1d9c33f833a86c3 0x356c60543698b9e) (w 0x200c046816686f3 0x20744f18814870f 0x20d21afc35f1032 0xee6432880b171a)) (q (w 0x2d9c37485791711 0x4440468229136e 0x7c43843c1861e 0x11ac1e043eb90da) (w 0xfbe41487f90783 0xfaa1bcc29106f1 0x7c2d8887707ee 0x2346ac8d988827))) (q (q (w 0x10f633e80288843 0x1116287892d135d 0x1882223c9551099 0x33401e445b84e6) (w 0x8540878378807b 0xdc2066c593042e 0x2aa1bcc31b09fa 0x1f7a055cc7d010e)) (q (w 0xd4c17c447b8072 0x2ac21783b485f3 0xcc41b9831a8157 0x172c1b887890ac2) (w 0x3ec0f8804d0046 0x2acc14784370206 0xea407c83b5010e 0xcc66e383090637))))) (q (q (q (q (w 0x1a8435a82a7057d 0x123620684b6885f 0xb1a248c3cd0311 0x21c05542c7854e) (w 0x239a055c9010752 0x23742e2849587b2 0x12a62d48607094f 0x29da256c7271045)) (q (w 0x3e416d44b18ade 0x240414280aa85b7 0xa1618d80ab81f2 0x160c04080fb0869) (w 0x13165ed83b48637 0x36dc052864b1621 0xa9463940a590ca 0x23240a18442854b))) (q (q (w 0x15bc6db8b110d96 0x110e43287a10ae2 0x2592268cf2719dd 0xeca245c48b046a) (w 0x40412589e90762 0x139c50b882089cf 0x211a282c0031112 0x141e087812514b2)) (q (w 0x19b43b38735059d 0x22441db86e90cfe 0x25c2f685a30c12 0x4a46608b0310ae) (w 0xc3418c805b0a0e 0xf1c40580350ade 0xb3e41083c310ca 0x66449e8cc1147d)))) (q (q (q (w 0x66409289ea8333 0xe8c16788f50a3a 0x103c44483010762 0xf1c432850108e6) (w 0xff422f88210786 0x14aa0ccc505106a 0xdcc0a741198232 0x182428e814b08ea)) (q (w 0x2fa20a5c3fd1d6e 0x1544c983830aba 0xec1fe81ad0296 0x8ec4d08890829f) (w 0xe04158829b1752 0xe0c08f88950a12 0x3d401d83fd047e 0xc661e383c3029e))) (q (q (w 0x304c2e7810f04e9 0x1ba433f86a70ece 0xff42b78891132e 0x3aa13ac08d0446) (w 0xc64423827511fe 0xf0c0a7888901ea 0x20d418cc3c71016 0xc640cc4373911a)) (q (w 0x223422f8505106a 0x20844d18dac8333 0xf0c432847108da 0x22340cc8d1b10e2) (w 0x21c423186708333 0xe0e2458e608633 0x2a244488d331729 0x2d744234505835a))))))))) (q (q (q (q (q (q (q (q (w 0xe0c41a822d0a0a 0x208444481ad10ae 0x36dc405846b08ce 0xf0c1e388650076) (w 0x22340cc887b0632 0x20a423988308333 0x19c1f94319901e 0x1fdc40880cb07aa)) (q (w 0x19e239838f1026 0x69c425891b1529 0x2054430883b1096 0x11cc75443f38ffe) (w 0x186470e82ef07e6 0x16341e183190b9a 0x37521f9c3c708be 0x3ec3d283bd0396))) (q (q (w 0xff421884330602 0x212c23988528397 0x1fdc4aa88108a0f 0x186470e83f31026) (w 0xf0c2c6845f0632 0x20621f9c5cd078e 0x1fdc00180cb155e 0x144e409880f102a)) (q (w 0xeec33f87670d75 0xc5ce808b0ade 0x2f8c28bc239038e 0x1d9c53d451b8472) (w 0xc28d833b0cfe 0xf0c1e38aad08be 0xc427452b8b1a 0x212c413855588d6)))) (q (q (q (w 0x16341f985130a56 0xfce1e383c30332 0x212c41385551025 0x200c0b8883e8a27) (w 0x1ffc0b8883a8a57 0x20422aac52b08d6 0x38742aa87f702e2 0xf1c1e1845f0006)) (q (w 0x11d418080968aab 0xff4280851d081e 0x203c414846b105a 0x117c30485130aaa) (w 0x210a23ac3c30b1a 0x15220b8c80702e2 0x23820b8c17108e6 0x1ffc43083bb0dbe))) (q (q (w 0x8c45a145558ade 0x201c1dd80cb006a 0x9ac045855508e6 0x2c5c4e585dd1212) (w 0x15bc0b88e1d038e 0xff41e383c308be 0x19fc2ed8a5282e3 0x71c58b86f91396)) (q (w 0x207403385651c3a 0xc6422f856f102a 0x19e71583fd0b1a 0xc6403381710a0d) (w 0xfcc3c284751c56 0xf1c1e181990b1a 0x34542ff851280cf 0xf0c0cc858d00ce))))) (q (q (q (q (w 0x14043538a4880cf 0x265c41686e907fa 0x2094288855b011a 0x1b1c749880f0ff2) (w 0x5c62b985710ade 0x2a3c57785810971 0xe422b8a41008e 0xfce12383fd0a12)) (q (w 0x8c47482cd0af5 0xc340458789127a 0x1d9c33f83b70776 0x2f8c476856f0de6) (w 0xfcc4778785048e 0x5c4715831908eb 0xd041e183c700ce 0x19e0cc858d08be))) (q (q (w 0x22dc2738d771cc1 0x144e1e383c30076 0x230c11d85091341 0x34ac3c2811f1986) (w 0x1be4523423b849e 0x155e4cb85558cfe 0x20942aec831071e 0x1fe4233882d0476)) (q (w 0x1e1428988291062 0x6b41e18d2b01ea 0xf1c2c6845f049e 0xedc526882c8ac3) (w 0xf0c33f882916da 0x274c1f688250df2 0xf1c3fc80cb0ade 0x163441383d50af3)))) (q (q (q (w 0x22ca2dfcd150af7 0x15842df45d19bda 0x96a2dfc0670332 0x330a1a8ca7f06a2) (w 0x2db4379882d0a12 0x1be437a867f11be 0x209454487851246 0x32c1e188291d4e)) (q (w 0x209c3fc85bf0bfe 0x19c2b083c70b1a 0x15dc75545618332 0x1584273824b0786) (w 0xab2033c067078e 0x4640404561861e 0x19e0338a9e8b7f 0x19fc0d9c1b30775))) (q (q (w 0x4222f4c56f0df2 0x21322fbc081024a 0x268c0d68869099a 0x1bfc0c845f98b16) (w 0x17e4436846710d2 0x200470e85ed0472 0xf0c42d83c70076 0x251a307c58b08be)) (q (w 0xf0c307894516e2 0x251a307cd2f1a36 0x186e1e18945001e 0x17fc30ec9d31099) (w 0x91c426883d0146 0x28e2c5824d1002 0x183c05183c31289 0x187e68d8d2f0c36)))))) (q (q (q (q (q (w 0x345430ec3d50c39 0x91c12688010c3e 0x20f46978d1b0c36 0x1872126c58b0c1e) (w 0x1b640e0461b8bda 0x186c2ab82c88c3b 0x34bc2c6886d071e 0x111c43942c98b16)) (q (w 0x200416481ad1c9a 0xf0c4c583c710b6 0x346c307883d049a 0x6642c580671a5e) (w 0x24ac35d406788be 0x262c065860310e6 0x216c4a38801071e 0x7c2b783c3078e))) (q (q (w 0x21342d883eb0c02 0x1e7a0ccc45f023a 0x20ea126c7ff08da 0x212c42e89550322) (w 0x25540c888428aaf 0x155c236885310ee 0x262c3018785049a 0x311c4a3803b0496)) (q (w 0x7c0cc83c3078e 0x21da0c8c45f023a 0x1dc20ccc81d08ca 0x172a0ccc19908de) (w 0x21e4019803107b2 0x11c42318581103e 0x3bc443188f70c26 0xca237c27d10de)))) (q (q (q (w 0x250c2e5858107b2 0x2ba019c27d0062 0x189449d8581017a 0x644019889311ee) (w 0x2f61218cc704fa 0x1e4028808d1089 0x17b4309889308f6 0x117c6638809017a)) (q (w 0x644237827d0b9a 0x2f040da86c8817b 0x8cc04381510b96 0x9f469a88451a22) (w 0xd9c12288090c26 0x3bcc232888710f2 0x21bc22f80bd103e 0x2f60c8846f04fa))) (q (q (w 0x2024257808d0ad1 0x10146638031108a 0x224c2f68ef300f2 0x1942d588d1110e) (w 0xd0413e846f017a 0x196033819108be 0x36741e285d11011 0x224c6d08079108a)) (q (w 0x173422f85731de2 0x13205ec19110aa 0x21c1d881510726 0x8d46b181f51782) (w 0xd044aa8845038e 0x1e44ef8844836b 0x6d4431846310f2 0x19c22f85731012))))) (q (q (q (q (w 0x3c34172845480f3 0x118c5e088790d16 0x16142c38b8301fa 0x344c5d981fb10c6) (w 0x1e40428249078a 0x2154437845f017a 0x1e6033819100ca 0x307c33f80f30365)) (q (w 0xbfc4998b830ece 0x17342b783b51b3e 0x21442a829507b2 0x2142c3809a810b) (w 0x1bf41e683ec810b 0x367c06589330ed6 0x202442a82950b9a 0x19403c8011010a))) (q (q (w 0xe4a03cc0670322 0x2161ec84f50606 0x202403a82310279 0x17242bf83c5076a) (w 0x3c3422b40758ade 0xed431e85830afe 0x13dc0a8808703f2 0xd9c779888700ea)) (q (w 0x11c4431846510f2 0x117c0c8886f103e 0x1024195845880eb 0x21c0fc81070c7a) (w 0x26e1b384f702a2 0x22043b481790669 0x26c2e485ab0e4e 0x1e7422f856f00ea)))) (q (q (q (w 0x119443c806510aa 0x11c443180850022 0x3bcc443886f103e 0x19c1a0819100f2) (w 0xd441e2880880eb 0x367c35d876b0dfa 0x1d41e88bc102de 0x1e440f847110c6)) (q (w 0x15bc2e6806510aa 0x19c0c8886f0f3a 0x19b40db803680cb 0x89c06589970dd2) (w 0xf14404808d10aa 0x11b40138077108a 0x3bc44498a651de6 0x1944478605110e))) (q (q (w 0x19c22f819110de 0x1961e18828806f 0x7c2c7883108da 0x2134300827080eb) (w 0xec2b5883d1d0a 0x21a41e381191002 0xf0c42d8467071e 0x117c03a85b107d6)) (q (w 0xdc419801f14c6 0x141c409403780ce 0xc041d8807280eb 0x103c092820b041e) (w 0xf0c12a85f70a02 0x1934143407787fa 0x1db431b8079852a 0x180c3c285cf010b))))))) (q (q (q (q (q (q (w 0x1d403b8c030bda 0x38ac18c81ff0072 0xdc2b783c70786 0x1de033845f003e) (w 0x30c445d84731021 0x17d42e787670d42 0x171c2d4878507ae 0x103c18483ad11ce)) (q (w 0x38ac1fe8501021e 0x2e941e18039043a 0x235430883c7190e 0xdc2b780770566) (w 0x1de033845f003e 0x304c2e7810f1309 0x1ba433f86a70ece 0x1b8c41c808d132e))) (q (q (w 0x1ff42b78d4313c2 0x26e4298827078e 0x2f60468b8b132d 0x2c10e88390f4a) (w 0x180c65c85a71cba 0xff42df809b0f0a 0x214c4258467109e 0x7c2b9856f0ffa)) (q (w 0x26e3e483c708be 0x69402083351ae5 0x1a943a0866b0dce 0x15bc4be89db0526) (w 0x55c1f840fd8c02 0x37bc1e68276824b 0x1ac433386a10082 0x1062b985710d6a)))) (q (q (q (w 0x13843bd81a50669 0x1044888a5f057e 0x10630082670526 0xd0c1c782a70249) (w 0x21043fd883b0196 0x18046f080410f0e 0x2f041d680fe8083 0x34f42f340ff8b86)) (q (w 0x10209ec3e118ce 0x8743cf80ff0976 0x1fbc2d38e5d0072 0x117c00f85a90c06) (w 0x1dc04d87c9078e 0x26ba020c067006e 0x1e7c71a80ff879a 0x1bf431b83210f0a))) (q (q (w 0x20920a8c76b0eda 0x54435d412f825e 0x26c1e3801f0ade 0x1f2402083210f0a) (w 0x106033803700ee 0xff44c981971d61 0x1061e1804080ef 0xa3c16d85a312b5)) (q (w 0xc042be85810022 0x2ac14283310612 0x117c1a0804101f2 0xde54f803700ce) (w 0x26ca020ce2315e1 0x2ddc19a40678bd2 0xc0452b415189c6 0x55e0408cc31b12))))) (q (q (q (q (w 0x2ae07c80ab0661 0xc2421a81f10769 0x2043e840f984f6 0x10cc21880fb0602) (w 0x1a24293805082f3 0x372c0268f0d0bda 0x1462848bc10022 0x106c17b81e10d7d)) (q (w 0x21bc3ce80370976 0x64607383410156 0xf2a0cbc1891189 0x160c1ec83b50606) (w 0x17b41e880668367 0x7e40838c771462 0x6cc40480230022 0x2f0406c854480cf))) (q (q (w 0x10c472884351202 0x41e2fb8d8881b3 0xac20d9c9ed0dc9 0x55c18b823f023e) (w 0x22e401d878914ae 0x2ac00f83c31b12 0x55e46a83c707fa 0x55c0dac3c30bed)) (q (w 0xe7406a816c82af 0x3620b6c3fd0102 0x55c0b685890016 0x2a7c05583fd086a) (w 0xa2c3c2400b8682 0x319405485ed01b3 0x11c055801f0b86 0x175a023c3091d8e)))) (q (q (q (w 0x1fec0658343054e 0xdc07e87871082 0x6cc4cb40a98dc6 0x212c41c815792e6) (w 0x99401b80a90ffa 0x1e7c06c86030b8e 0x265a054c01f0072 0x3f43fe808d13b2)) (q (w 0x17b409f85c704ca 0x11c25d84e50152 0x1e7c08780df1bc2 0x162400f856f0f4a) (w 0xc0408386e3153e 0x2ac1fe800b060e 0x18444a540478682 0xff454f8ec7008e))) (q (q (w 0x2c1d6800b0612 0x2c1d18a9f078e 0x11e09788268017 0x842054c5211079) (w 0x115c134850904a6 0x1fdc0878779034e 0x31c478877b0ffa 0x204433a883a818f)) (q (w 0x20f441c88430ff6 0x37e149891681b3 0xdc06f81571095 0x387c217897c81bf) (w 0x15bc06f877b0ffa 0xf0c06c879f05de 0x37e00f8039078e 0x15cc2b78a690ff9)))))) (q (q (q (q (q (w 0x12ec06c80df02ee 0x168c1a7818f0b86 0x7e40fb82650022 0xe842c3800b003e) (w 0x42406a810f074a 0x16fc1e382ef0102 0x1e1206fca9f0786 0xfac41e884d135a)) (q (w 0x2ab42d3858f0c06 0x15cc17780df04aa 0x16fc1e3800b0b62 0x2a7c1e18109021e) (w 0x3f62fa89c881bf 0x2004054808d13b1 0x29a43fc412f9056 0x15cc2b7812f0b1e))) (q (q (w 0x20f42c78824825f 0x47410e812f02db 0x42408780df174a 0x2c54f83c3078e) (w 0x3b5206fca9f036a 0x1a0435c866f03aa 0x205c1e1885b05d2 0x18041e38801003e)) (q (w 0x163c1f588d5109a 0xf0c01d41b58b62 0x19d403241b78ad6 0x20c441387f9101e) (w 0x235400f81b51056 0xf1c06f8eb3036e 0x20a2032ca9f0016 0x209c3fc880f0cea)))) (q (q (q (w 0x6fa0dac82b1062 0xec3018059033a 0xf0c4c58ca70c76 0xf1c46a80650efa) (w 0x37c0058a9f003e 0x396c24888c480cb 0xc3422a84050072 0x105c6cc83b70cfa)) (q (w 0x19fc37584e30dfa 0x1d9c3b2876b0d42 0x1e142b78a37184e 0x12ec53a419d94f2) (w 0xeb40088dc703f6 0x3c3c17982ff0762 0x114c38385891706 0x309c158876708a2))) (q (q (w 0xd042b7819d146e 0x37c005801f006e 0xec125811d00ca 0x180c3c285ed0786) (w 0x12420eaca9f1316 0x396c25e88c5019e 0x1bac27186fd082e 0x1d943b587070d42)) (q (w 0x309c28485290ece 0xdc2b7819d146e 0x180c3c285ed0016 0x4740ea80651316) (w 0x67654f801f0786 0xed42d18bbb0b85 0x2f042d18c7683ab 0x101c0d4802303aa))))) (q (q (q (q (w 0x105a0eac5850812 0x1da435089ed12e6 0x10a44b941f98ece 0x4b43cf820b871e) (w 0xf4401b820f803e 0x5da113c01f0072 0x1b2c1934235803e 0x204c13b838f006a)) (q (w 0x8d43fe878b10a6 0x89c2408c271d32 0x63c64680390976 0xf4400f80370ae2) (w 0x90e25e8e98844f 0xf5c613820f1c46 0x17043c281fb012a 0x89c2f686030b46))) (q (q (w 0xc3408e801f006e 0x162403281c9077a 0x37c005819d03aa 0x441e88341153e) (w 0x432008c3af07b2 0x1e1451c80d903f2 0x17b430184bb0072 0x7a42d385c91646)) (q (w 0x441da808703ce 0x47400f80370ade 0x1940e483bd05ca 0x6740ea85891706) (w 0xf0c06f8a9f0016 0x4654f83c7153e 0x200204ac3c7153d 0x11c2c780df888e)))) (q (q (q (w 0x5b430186110f0a 0x60c5fe8254833b 0x2f04473812f030e 0x5b42e185c507b2) (w 0x6145fe4183843a 0x61e0b68bc1025e 0x4ba0adc1bd02b5 0x171c0c5815b021e)) (q (w 0x95408c8e77030e 0x60c10e816d003e 0x6742d383c30076 0x205c2c7880e82b7) (w 0x1e4419a886a830f 0x1e0c19a882e8317 0x153c0d1818b0b1e 0x1fe20c5c0370e62))) (q (q (w 0x5b405489970b1e 0x20c42c783ea837b 0xca41a9825a83ab 0xe3c2a781350346) (w 0x27b436880cf03aa 0x6f437086e50e0a 0x524097841d030e 0x12ec0ad88fd190e)) (q (w 0xf0c10e803b0306 0x5b404a819d0b4e 0x7c00580650022 0x2e54f80370b62) (w 0x15bc3c28cd90b9d 0x1961e185008023 0x346c54f812f87fa 0x20c209ac1310016)))))))) (q (q (q (q (w 0x420a4c8890b1a 0x56e2848b490a4e 0x2e4469985cf0f09 0x36020b6c56f035a) (w 0x3ccc1a18b77057a 0xf543c1882f18b2 0xdcc07a81490b1a 0x1cc438f803702da)) (q (w 0x27cc0ad85090eb2 0x56e3b38d1b07fa 0x5b6410858d101d 0x2c54f813502b6) (w 0x6b42ae8784826b 0x20a441288b70c16 0xf1c2c68c4b0ff2 0x346c1e1811f06e6))) (q (q (w 0xf1c28f825482b7 0x215c39387851d6e 0x60e68d83fd0ade 0xb3c4f5851d11e9) (w 0xc040c183c71606 0x20d468d83fd081e 0x149c66c813a8307 0x13a457784b90a12)) (q (w 0x10cc25d83351106 0x151c0a280e701d2 0x8bc01a8ad10daa 0x43c1fe80370682) (w 0xf0c432893f0f42 0x524343800b153e 0x1d9c39888350306 0x56c20782f302da)))) (q (q (q (w 0xff454f81350d6a 0x20a2074c00b1a36 0x4ee1e1858d0b66 0x1d5a0c1c3c702e1) (w 0x23e475a851f0552 0x209c39387850c12 0x163409d81490306 0x15bc0ad840f01d2)) (q (w 0x1d9c37c86b507fa 0x346c54f81350786 0x8ec41340e98016 0x1fe44cb8579104a) (w 0x3d409ac58d07aa 0x4ee68d83c706e6 0x52c0a78d330269 0xf1c09d83c3035a))) (q (w 0x19fc0058d1b153e 0x32c3ca40e981d2 0x1dac37e83ed026b 0x142428e87850b9e) (w 0x17fc1db830d11ea 0x16341ea8183104e 0x9dc3c30ade 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224855228514308),(1,1121528813870424245),(2,616566683784297404122275422376),(3,1135012669415194657),(4,89620802109591),(5,9335178528762727669835),(6,864790645331746945),(7,1121528813870055605),(8,14094456525174021726318),(9,5608332646754361425925),(12,1603340847951945733),(13,42540427909016588122535090918889160856),(14,810737553594581141),(15,16980582641),(16,1873567822254096494),(17,106664775925909),(18,1585337442477899780),(19,9408979015304142561449),(20,4),(21,6789226075724600074392),(22,77075810226508334487593112),(23,873798943896756375),(24,1067480118233309353),(25,9445872503451561664681),(27,7852597323),(28,136905305702511),(29,13423018121),(30,500914421684391887159758550293841984028676),(31,77077692015109374614028450),(32,626473226450050009684435026122),(34,7708172342282827225512225907965956),(35,7084369478402897338420),(38,13691617436),(39,321264608108886769957835230279130753081369),(40,42041906583189378724882170468529176598),(41,77380661420836374328107190),(42,9372081002115880910972),(44,139651869835455),(46,1148554809949610153),(47,38690312263676588496560201),(48,1148524020133961894),(49,9445872513899807908021),(50,616564265785084236017272422566),(51,1551072582221675852825090320667080629485195584029204586561),(52,9335174003719268597912),(53,103371570112087108977721414),(54,9187564045425605877929),(55,70126146975197200005791908),(56,9187546031027096690869),(57,7748506307153129291924),(58,8855337980870450290752),(59,41377089721584385089005512534349127816),(60,6490965342422029650323559414243381),(61,1139516820879220900),(62,39881464738361094701287871720134180956),(63,106663500816533),(64,1728674),(65,77078356174458322677145781),(66,7768757147452084887032236245262389),(68,628949711139100025437411508341),(71,1396185707231764502),(72,9445881521099197112479),(73,77078208523943437877567657),(74,153),(75,5192893615759984016062883554656424),(76,77078208532951185679532096),(77,5132066193081819417943407923634240),(78,680113921000521790),(79,75264192591685799487275172),(80,22079856710),(81,5050916748232080120163812112310389),(82,41874738656187959370755114300214681625),(84,1540356429101334628),(85,1139548160047792309),(86,1121526615115612389),(87,6789217068525009748120),(88,886435797668234036681680674856),(89,15533194443543068999753),(91,9445881521098995851456),(92,8117414156583860101268),(94,6161743976165036933145),(95,77379480572492335946334367),(98,777503725332585612965160394805),(99,16071280910684689896452494629140207705255247880086888561180727),(102,3732416506929019375277651251748965),(103,1603406818918072325),(104,1720445434923499581),(105,5192893617573409665995122121490600),(107,1148554809949536449),(108,594280135008262986493647323190),(109,1585399018820436041),(111,8412580072311418028087),(116,75566424055595005962526795),(117,623982233175181853016017830001),(119,569521334222555379896152932424),(120,1315079681447624741),(122,1135039062862012545),(123,127247854914344955606016055),(124,574473397570508613769858883765),(126,38387564232380474274218039),(127,1585337445162508361),(130,810742502202319010),(131,75566424055620296810971319),(132,1044962121304572070),(133,1026919682631049378),(134,7379562404183682908215),(137,1148524020133961878),(138,3763424048353619796005),(139,127008828203157),(140,1044962120566120611),(141,4722929496600915484697),(142,1139547610493231285),(144,628944270603733614475977760820),(145,1884262),(146,38689795687284129957019680),(148,819750800968704162),(149,1035923583082487970),(150,72542928739298428517580872),(151,75264192600718287442346150),(154,1121495267624255521),(155,888875104198522682748199813128),(156,71939794188730201990824101),(157,56829547736553687989091441021868286069),(158,1153061709118292126),(159,1121501872546390070),(160,69122472503842501682720688015981985828),(161,319492),(163,77078208303239565996744856),(164,1135039059573252208),(165,631424684560190556515195224233),(166,77380587575312184889507992),(168,126034833741905577711853572),(169,55012766304913394867011634),(171,316946806270231605803722661913),(172,9408965506706834014406),(179,70377267904534),(180,9224435015573008916643),(181,623994322433377999306959487032),(182,1135006073419112488),(184,41377110003993383207859467693312614452),(186,76171182108830290634858568),(187,16107184193),(188,9224435013925553848501),(189,125355802558629),(191,9445872513896586518699),(195,1026919682362220584),(196,1558304301116645380),(197,571713260970888410819725053744720500056105),(199,140754468823221),(200,59155777881103462004914850483887759432),(201,1044962122311000235),(202,105014904578210),(203,896373164695471599898598277124),(204,1080990365681262693),(208,864790094702649399),(212,8523422707575772586152),(213,572022028224602137),(214,136905372475561),(215,631424684560195039221014397080),(216,9371630606963938885654),(217,3023191),(218,594280135008262985394135695412),(219,616563963442741677045356707992),(220,594283158134536328401124917446),(221,126457663258823),(222,12618599867200012746869),(223,5050914274467769514852533597970568),(224,392),(229,584377824763664334576378355880),(231,115461787854225593565446268),(232,103669742931986840059166758),(234,75264487735085726119665776),(236,11363464596172608667668),(238,35667148961726999302799382),(239,8412535045112915288164),(240,3186692),(241,14020102025498824941675),(246,126941159077133091793682436),(247,1638472),(249,37783212016549500606292009),(252,63641658551931710634936721180338225225),(255,1139539913912148197),(259,3219460),(260,767592950577887064322942099481),(261,38689795687284131567992905),(262,111531155000907393808015385),(264,38690312209630093829079088),(274,810740296265965623),(277,3317764),(282,139104932077633),(283,9224430507024169975970),(288,1121524415688654920),(289,4868357721268161746860064168058981),(294,8855337958875989843992),(296,114860939943243543059595268),(300,174244014115138560291616478593901046079513),(301,5100634116),(302,140203504623791),(303,911162558709727166457323028484),(304,1121526064957112521),(313,581636),(314,345768760524432692551926950254013112033305),(315,124825649645354268595290116),(316,75264524655621864212635702),(317,112163139592373),(320,1540357529821052968),(321,1139536612692500544),(322,1139536613363712181),(324,138551351550132),(327,8707908163813707784348),(333,113262651236535),(334,5192923328737376479802746553565336),(336,124826313813715363312779366),(338,140201558532279),(339,508948543697199108),(341,15532613406614914244649),(342,4316853399310570020889),(346,103371570112087109447630965),(347,628946084140262221769356427329),(349,1153058409375342775),(352,115759370103550851404333129),(353,3449129),(354,886400735277397600362803068932),(355,6490688019973550194992937510895620),(356,42706561126091887604780128853849202713),(357,7600927854263769931926),(361,1080994218402095276),(362,126039150807004854073851954),(363,231454110310404),(365,1153060608197230773),(371,71335294344899594626162860),(373,636374026791901367361190027459),(374,7971779294550044654125307113439236),(375,864791195288797241),(378,56077777690628),(380,178127595200581),(381,1144050657009008768),(382,869298094457921700),(386,619041050823818574287913427106),(389,1747458785142415364),(392,38690312232149738615906345),(393,508951292476366852),(394,229264885522485),(396,8855337974273380524084),(397,1044961021792911541),(399,564558691961861635441655840860),(400,139654688407681),(401,911162558709686610417150140420),(402,70126220964844823857397799),(406,75264118597542821405933727),(407,911162558709686616466410446852),(409,614090803816416130059610685606),(410,58828905611268),(411,633898146602654645969835524264),(413,1540357529821167768),(415,34155954847763760607993881),(419,589327771199949475862355165379),(421,76776087785532470036791420),(422,564559297605601777896224129175),(428,193522637053984),(429,325),(430,193522637054021),(431,76171182108814895324586024),(432,345768760341888529939408239940795632631912),(434,75264524642085222445195380),(436,569512871077555118263237525614),(437,9408965514404086530206),(438,12987070839972252098585),(441,623991906020796492377161171061),(443,9445881522749269983391),(444,41875550224954581672142918923828396228),(446,1044962122311262411),(449,75264524637608014654021768),(450,38690312182605197462782014),(451,69518843014570163923894327),(452,9371765743543955488884),(453,11806492703664705544217),(454,13577312605486161862697),(456,1121528813870129336),(458,1148554810352296158),(459,1148547113099608242),(460,522474188201074743),(461,1387177408465379364),(463,69827377422389),(468,139103590572213),(473,1031425481885646996),(476,623982232732324871863326400553),(478,70126220951332925597876386),(480,4353895512292939079705),(494,1121500773102297254),(495,2080991),(497,1126025815018348707),(498,9298185932831976325247),(501,1121521659863236708),(503,495230422984376448064785121321),(505,5050914272654343882940741391392879),(517,5071218966085360156933259036893352),(519,70126147164355531113824423),(521,9335174024063387304035),(522,39881505303180303480372750206915559480),(523,11438062295175822246000),(526,4868357729730937695133439380750408),(527,468430992672628774),(528,76169041827095047897014297),(529,70428378623756191166537896),(530,1720501510083698750),(531,138551350763584),(534,39880247694732444822504076117904203800),(542,23),(543,39881586526907601681639954195216662598),(545,5111662433616952513542410083835929),(546,38690312232149741166362697),(547,8412580058565710372889),(548,9224421502573828522151),(557,108203214782563847118823428),(570,338961118999219282649502134094159313608821),(576,1080973874617655368),(581,1085493416560074921),(582,9224435015573008892067),(586,139103053553853),(588,114856808327464831859794012),(591,8855491107656632688692),(594,864790095777169465),(595,9445881522749269967041),(596,140204713017537),(597,576522881623359561),(598,14094456478986345652264),(600,115461271264294843723014261),(601,1071986469458493610),(602,9408970018003714105542),(610,1067468573562609812),(611,1121523314969731241),(612,1927605518479409205),(613,128658162294893),(614,4722929489452814835737),(616,8449527626198112706716),(617,229265288175669),(618,911162559152462536124746014761),(621,1824041417069395992),(623,76171182108830290097987648),(624,1053947876122378273),(625,3416427),(627,1121523316177674409),(629,75566645434563580304875690),(630,93998041227164627107242025),(631,1053967669210669108),(633,132507057823900),(636,626466879220427023623757562018),(637,576530575050334230),(638,1135039063399416036),(639,4722929494952252244041),(640,574474002144125901626037043366),(641,4722938470262448005142),(642,623997044324257564392151638089),(645,819747501359177781),(646,1080990363064180838),(648,819754098428944425),(649,9187523509727941533865),(650,1044962122311393471),(651,338961285091752670200895485678519174733889),(653,338961285152713790100407304110480447938625),(655,1126025816092221623),(657,77380587534774289812488357),(658,126456723071040),(661,69519949927301528316330049),(663,68915929883496310778380439),(665,9408884439713913954479),(666,77380661420845722995835070),(667,628946084140271246017618886854),(668,1144046262788341919),(670,16107184253),(671,633902378322652155536880713921),(672,27985420341),(673,1927605518613651509),(676,60453375350194466657804360),(677,2596428236965737328271940244815945),(682,188574768013392),(684,594280739175979851533096312884),(685,4056932585312494636480367595782194),(686,594265625204901175075954655257),(687,1134990677303107639),(688,35364880581803948944842777),(689,38388006954236044213239881),(690,106394770149875216917864521),(691,41874576466241212855607167130345480217),(693,616563963442741677045356707976),(694,1121502422235496605),(698,178677753675851),(699,9187509974189376708777),(701,616563357651652779574733807733),(712,1801508028521676852),(730,1121499673590669460),(735,1044962121304572073),(757,4169459607199803777065),(761,4686036009554618843201),(763,1044962121304572087),(764,41377109994075354639750159756402696217),(766,309519166034519324155603066921),(774,9408924972110560370878),(779,38690312227644492338749513),(781,77681896490297390673616921),(782,331),(787,1153058409308037273),(791,9445872513898734166197),(792,9408979025202499076286),(794,4665429628595462526509099986174005),(795,3547457),(796,4722938475760140591126),(800,9408708773487305867414),(801,1909591120976560178),(802,316951037805770683481858777129),(807,1896080322094448690),(809,288260065180450839),(810,1121528814138859684),(812,5192913425520695640242053776212120),(813,70377267453977),(814,1139539913710649522),(815,12654934852911363571720),(816,495453140528414793),(817,572025879736934473),(818,871582331692487668682808148033),(819,3449113),(820,13208364209916567371849),(822,3547417),(824,138555176222792),(826,4169419064357259911193),(830,188421),(831,3449175),(833,25703661638),(834,576530578204598334),(839,9408965510005838586039),(841,508963387640979481),(842,3449141),(844,316951037805770658742108856361),(845,3547445),(848,3449143),(851,3547447),(852,1711438235534524476),(853,3416379),(855,9261310487121687404713),(861,1720445434923499585),(865,3285317),(867,1121528813937238197),(871,3449161),(872,3481929),(875,1121526065091354820),(876,3219787),(881,864791196094103609),(883,3514711),(885,3416411),(886,1878065923584966706),(888,114912656949447),(889,210015244755054),(894,3514721),(895,5213153742139295070122232398553224),(898,3416421),(899,3449189),(900,9372081028507380973679),(903,4686004455215605293081),(905,3449191),(906,3481959),(909,3383659),(910,1044962122310148135),(913,15385161086952794718268),(915,210015244697665),(917,8744675526429528965284),(921,3023201),(925,1819522427031158836),(929,4612208471722049331225),(930,98967523492005),(931,96718788228420167971184665),(933,38688024574643933265870889),(934,1387164214929825833),(935,5172631014103618509052995293323432),(936,68915560935102388437794964),(938,3416445),(944,33249297426094275942604841),(945,139654083829872),(953,594281949503833087151874867264),(956,96718788444595699669458985),(958,619045283798383846345544212648),(960,62129588461641),(962,2080894),(964,125907638993091),(967,1544805048516313161),(973,9445881522748263293120),(975,1966192),(978,8560329705973391835302),(996,1139547610291904681),(998,292186494105857024637622722601),(1004,1540295950592442372),(1010,1121524415688654929),(1015,140754468823269),(1018,1080992566852010065),(1098,1040457421293019305),(1099,569491108309670555356087484476),(1102,5050914272654343882935243027849352),(1104,4612194980714376503337),(1105,1720445434923434039),(1106,76169706198142317115932796),(1109,75566645434563579096678556),(1110,616565474637103347060052426914),(1114,9445854494553026257077),(1115,1153058409174016169),(1116,1126025815018365091),(1119,292188912105083718936683905074),(1120,9408965514404086792414),(1125,38690312209626245336907814),(1126,1121496924677259414),(1128,1153060609606901948),(1129,63778251530265),(1130,1139547610493231287),(1133,3137879),(1135,3383679),(1136,96718788444595699669344281),(1138,115758484511196181992644633),(1139,139101912703165),(1141,2393611568569308744343827520045097),(1142,1153058409375342773),(1143,1148554809747972277),(1144,11437512784544570728486),(1146,1121527164602982598),(1148,9445881521099398504638),(1149,8338874189951964594371),(1150,1153058409308233897),(1151,1148554809680863401),(1152,139104127590556),(1153,4353895527686773055529),(1154,3481897),(1155,14020102025498824769601),(1156,1121500773102297238),(1157,128452722261108885795127334),(1158,828762948695810071),(1159,8781695141208057634985),(1160,11806492703664235782176),(1167,210015311880247),(1168,3416373),(1170,139104127590621),(1171,1711438235534065717),(1175,9445881521098727342287),(1177,210015311880254),(1178,2892097),(1179,8486524692189158899862),(1180,1616848895437365289),(1183,1135039055814860873),(1184,1121496924676415527),(1186,1035953272043929705),(1187,1080989268317634665),(1188,84627500836372126210662420),(1189,9445872513898734166173),(1192,468430992873955366),(1194,69823350890521),(1196,70126220802705891154796680),(1204,209465555779664),(1207,14056981996246869139497),(1209,111225898279995991999184969),(1210,1121499673590669476),(1211,11437512786193838170134),(1215,210015311880302),(1216,1720445434923458667),(1217,594281948396884305549516906561),(1219,1396172513696210985),(1220,1711438235534524524),(1221,1153058409375244457),(1223,210015244263479),(1224,14093889002893308993643),(1226,911162558709727166457323200553),(1227,22951682073),(1229,128658297356387),(1230,5152326320066995406403524295639092),(1232,83021718872174),(1233,1121528813870031017),(1234,1720444884563640375),(1235,115758705980227952251953193),(1236,3137847),(1237,4685981960860928122921),(1238,38387564029689900451643430),(1239,1585337445162647625),(1240,108202919607636519910039593),(1241,1585337443753140249),(1242,9372081028505367707751),(1243,188021186420761),(1244,1153061709117513791),(1245,1153061709118554175),(1246,11363716799950966136868),(1247,13208364211565901963337),(1249,4722929496600915443744),(1251,12101573075741106839577),(1253,137454121533602),(1255,13577366650333239763017),(1256,576517383326867488),(1262,1080994218402152605),(1265,576530578875932745),(1266,35667481124732908035522601),(1267,14093889002893308969025),(1269,9372080996617383247996),(1270,3481969),(1271,8412580088805770305589),(1273,9187550532427633672358),(1274,9224435015574619766895),(1276,3023169),(1277,9224389965832370176180),(1278,1616857144324857878),(1279,495453140528414790),(1280,623991300414021920405813657724),(1281,1126024165750923445),(1282,9224412494276874133685),(1284,9445881521098995851486),(1286,1148557009912447166),(1287,210015244656747),(1288,2535588435190296797479214879514665),(1290,7464421948849324555406679690543108),(1292,531488534281371698),(1293,4868347815329110308802281329311846),(1294,7464421968192691085074856435056681),(1296,1153058409979224233),(1297,455617249380884731266694176838),(1301,1135039063198040173),(1303,1071985917756334243),(1305,15436079223),(1306,17047142519),(1307,14094177263506701672566),(1309,911162558709727166457121873961),(1312,8671014675666288681116),(1313,1153058409173942441),(1314,9187302806956109193367),(1315,193522570338384),(1317,1153061708313223390),(1320,819738699427684393),(1323,70126147164355531113824418),(1325,6653432566578965844597690037501956),(1332,4353683833214512447513),(1334,137454725652658),(1339,115461271264294843723014262),(1340,139650863120447),(1341,14094348405793723777151),(1342,61149356000404803658362929197324181528),(1344,131956362322120),(1345,911196412949619837479378837528),(1347,8781708636060866953378),(1348,1148554810351870121),(1349,9335002860335821774996),(1350,122606352302232),(1351,869295895300423837),(1352,576529477954830389),(1355,11806488233050628235289),(1359,248),(1360,193522637054025),(1362,1724943536254369842),(1363,911184322289390085587700924470),(1366,1474612),(1367,576529478692970528),(1370,1376296),(1373,38689795655735291723309097),(1376,9187527992980496220224),(1379,4686036009554618974273),(1381,14094393464882962890879),(1382,111225898279995991730724941),(1384,99135754491495030840434713),(1385,4868370110340477774517897425830024),(1386,756688303973269527),(1387,1153058409979617464),(1389,11363716797751741489193),(1393,11806488226453558566953),(1397,4686036006805235638313),(1398,616563055457095872614973587604),(1403,8855473082259450224692),(1405,35062907520951454840463410),(1409,1121528813735911607),(1410,28253675593),(1411,9371756729744946544756),(1413,70377133441077),(1415,136904902000664),(1416,99135754459968184181399577),(1417,99136086640974748669255705),(1418,4722929494951648108597),(1419,9187518980838741270680),(1420,75566645434564679346725034),(1431,128453091209504457738747977),(1433,9187356851252155957400),(1434,1490998),(1436,13134590746069744132137),(1437,2064508),(1438,5192923331761425247986971185774772),(1439,125351037075500),(1440,1080967826297438376),(1447,1711436585461653569),(1450,9445881512852389896375),(1453,14966939839),(1456,9445881521098995851447),(1459,3837386691973973590038),(1462,22952075337),(1463,1585329197415997505),(1464,1121528813870047413),(1465,572015983528304710),(1467,13355969692651907538989),(1468,4685765759488022167590),(1469,9445881521098190209182),(1470,11437260579666835947545),(1472,8634103157169857601608),(1473,13020602547),(1474,93696436785893249061896230),(1475,9334921795542864658580),(1485,2596457949340068717646204941828144),(1486,69520023853916902279889046),(1487,76773431130070601960316980),(1488,563014829305503797),(1491,22952271942),(1492,1148554809747972279),(1494,1153061708111863998),(1496,569510453225807800960939376665),(1497,1130506872912519316),(1498,2051917674535322768139522388650498935868301320),(1499,1080969476370210990),(1502,623994323835375601402128957492),(1503,767592343199653063989620260905),(1504,16980353196),(1511,9445881521098727104687),(1512,1148557008704118959),(1517,15906611389),(1518,309520072839573508968824709161),(1521,1044961019980849315),(1522,13355951676603929239626),(1524,1153058409979240617),(1525,125356406186101),(1526,1720480069606957174),(1530,22952271894),(1535,9445881521097116483766),(1537,1153058409308528824),(1538,9445881521098123124919),(1539,1153058409173917865),(1543,878300893853974677),(1545,93696104703966975753502742),(1548,31133455745708161044389913),(1549,819753550150434983),(1550,1711438235534458933),(1552,11806479219254303842345),(1554,1121528813735911605),(1555,1026926280371798116),(1556,116012302827723),(1557,732891938021772498227228344345),(1559,14093884494345543729217),(1560,11437553347727542640678),(1561,69290755839559980299298135564664758364),(1568,8855513644349823500479),(1569,15385651971065773834314),(1570,886437609876110615935302811703),(1571,1080973868778971237),(1574,12215287859),(1575,31435871780650792790573081),(1577,8781695141208057634991),(1579,9371999958213174616116),(1580,8855491096657825472564),(1581,1612349146651205705),(1582,107212988154007),(1583,1540287702308937753),(1584,1720444884563665006),(1585,76775645036653103243755572),(1587,13825851550),(1589,37783212016549500606545993),(1590,1135028615018684581),(1602,11806425149670294888473),(1603,139104932946113),(1604,4722938498853173518374),(1606,1153060609606910133),(1611,9445881521099196866719),(1613,9408961000904961990831),(1614,1031425481885638804),(1616,1080961229026295973),(1620,1711471770840572020),(1621,4739256843879305619504799390590219523744645128),(1622,633898146676441610717519790248),(1624,927847638929694901),(1627,11438017259179548541030),(1628,1148557008368713906),(1630,1139541013222138045),(1632,13020618931),(1633,1071983720276615337),(1634,1121523316177100871),(1637,75566387153116153976996021),(1638,27917738009),(1641,15436529783),(1642,17047535735),(1644,139654890127489),(1645,1080990367828803655),(1646,911196413097328924447967518744),(1647,76775645036653103243198568),(1649,14130714902957698392089),(1650,1126026914529951907),(1653,886435798775308937215613927524),(1657,9224444020573777477795),(1658,108207494967673684744871988),(1659,1144013270056673332),(1663,4686036009551195873305),(1666,8412580081106571526193),(1668,139654084427905),(1669,138552223989949),(1670,138554572800129),(1671,900825488791502881),(1672,1139516820879220884),(1674,131954281291901),(1675,9298212981914779746415),(1677,138553767395445),(1678,68915892985504563731906708),(1679,76776087731461784570167414),(1680,828762948898160788),(1681,454917442125602841),(1683,108207716346633461786214464),(1685,9408960999806121476265),(1686,103372013050144048399908886),(1687,138555109965941),(1690,69822679687193),(1692,105565196886077),(1693,136355549544577),(1695,108208159095515029616263292),(1696,824258248953856148),(1697,131954281291903),(1700,9187347846801680384148),(1707,1026926276680384575),(1710,14094366420188609372266),(1716,9224435015574619766959),(1718,106663500767381),(1721,1540359725622575159),(1724,115461049885357058257051766),(1727,594265626717547729610062332016),(1729,900825487113781311),(1731,115461271246285942771671158),(1732,1126024165751013559),(1733,940906974040006874675475808348),(1734,792351145461640695515882455142),(1735,619045283687622302266452934804),(1737,8523251547150365376687),(1739,115461271264321232002080886),(1740,70377267511318),(1741,77380661420835825511833774),(1745,1080989263552553060),(1746,9371756729744946618484),(1750,1135039062794477680),(1751,1053947874578931818),(1752,1873567822254096449),(1755,1135017065582485575),(1760,7464521016092211420151063285416040),(1771,15385093524711979917386),(1772,38690312232151390903615541),(1776,864791196094103604),(1777,940906973818645945790961188956),(1778,623997346445266222128456769692),(1782,170982649094206),(1784,767595366990482119991485136999),(1785,3023211),(1786,93696104699460626541756441),(1787,824257148703932567),(1788,9371999958214516793416),(1789,25569050646),(1793,9372026978706796634212),(1797,8634103146174741323828),(1798,1080969475765837876),(1799,1035933476069449830),(1800,1026926276814708836),(1806,1153058409375260853),(1807,864791194214326296),(1808,4362526745),(1809,9224435015574619766949),(1810,810731500172943415),(1813,1080990367829262441),(1816,77380144848956864285180080),(1817,1540357528612962406),(1818,96721445131589912500363336),(1820,122608969900226),(1823,574473698252265855907775398024),(1827,9187509997278986649769),(1828,886435798775182818832452173879),(1830,1148554810351853737),(1831,115461787800175793920598116),(1832,1044961022799544493),(1835,8855491123049795526708),(1836,911162558709727165907366060073),(1837,871582331840061643264327942250),(1838,1153058409173934249),(1840,75264118804708954893262984),(1852,886434589775576235609181421666),(1857,14094393464880949616712),(1858,1139547610426122409),(1864,27918254150),(1865,1121528813937238199),(1867,623982233175118802620966117477),(1870,75264192600716638376313001),(1871,70126220951337324852560030),(1872,1035933476069548134),(1873,4665449442890753062651164967305266),(1874,188574834753568),(1875,68723839262745),(1876,9298239982625514258544),(1880,4868352778877179779426981237825672),(1881,1126026914529992867),(1882,9408965514404086735070),(1885,13614206093635862962250),(1886,1026904284635602977),(1888,6490866307219403400793224450211900),(1892,108207494967689079249813610),(1893,108205022599511867673845830),(1894,140204713009345),(1895,69823804956933137469309123),(1901,881482223826967479481662873641),(1903,522476387425509401),(1904,131953610121328),(1916,911162558709727165907567386669),(1918,114857251058329800143585372),(1920,113263322398919),(1921,1153058409308135593),(1922,9445881521099398111407),(1927,909835989534924979),(1930,9187537021625664159913),(1931,1153058409308160169),(1937,70126220951334025914785955),(1942,1896072072871206937),(1943,5152207463313457604672643712999494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53e02d80571d3d 0x4a40adc3a319c9 0xc040a781071836 0x346c1fe83c3081e) (w 0x19454f800b01d2 0x346c1fe8a9f01d2 0xe8c18d40658016 0xfcc341801081d3)) (q (w 0xd042b785cd0c32 0x64c25c41078006 0x41c3c28527007e 0x7ac60183b505a6) (w 0xc34728843503ca 0x28145c183bd0602 0x5e4074858907c6 0xd041fe800309ce))) (q (q (w 0xfe032800b153e 0x3ac083c58b184d 0xf1c1e188ef01d7 0x1be44d7885a8307) (w 0x27ac33f858b07aa 0xc340c1856f076e 0x6a42c481c9077a 0x17b41e383c30efa)) (q (w 0x2a7c0078dad0b4e 0x64e01f800b00ca 0x1d9c53b89f50021 0x3c3c18683b70cfe) (w 0x1e142b785891706 0x37040cb8870833b 0x138c4f680cf056a 0xf44383867f0dd6)))) (q (q (q (w 0xed43b387650ed2 0x8c01c8a2b14ee 0x15bc0ce8407080a 0x1e146d685ed006e) (w 0x2c30c80310dfe 0xf1c01d85a7001e 0xfc0c983c30232 0xc654f834100ca)) (q (w 0x3ae1e383c301d5 0x23bc0758c9b1d61 0x17b46d681930062 0x19400585a7001e) (w 0xf0c1e3803b007e 0x34340754031953e 0x8e412381939b5a 0x65c05188a4832f))) (q (q (w 0xf0c12382390496 0x3ac43be4197878e 0xec47780eb1936 0x3c6d683c3078e) (w 0x1bfc68e419d832e 0x108442341c99d66 0xb2441e41e59016 0x79e2c5885b1002)) (q (w 0x7240f381e50f09 0xc41d8819d0c32 0x3c1e183c70076 0xfc0cb85a70bda) (w 0xc654f800b00ca 0x4241d280d503ed 0x65c01885870102 0x1940058a9f0786))))) (q (q (q (q (w 0x186c400400b807e 0xeea018c58b107a 0x15bc04689730366 0x6cc51d403f806e) (w 0x216c40a884b132e 0x3884429403f807e 0xbb40e0403f807e 0x25cc1a187390c6e)) (q (w 0x387c3cf87ff100a 0xdc01f877b0ffa 0x1ff201fc0d90072 0x544370406582ee) (w 0x36bc300878b132e 0x42411a88528213 0xe406c803f00ca 0x1df458b8080807f))) (q (q (w 0x77c2c589ea81b3 0x3b3444041098f0a 0x1e7469a888f066a 0x388442a8bc102de) (w 0x9c2f682fa82ef 0x21540bb881f0066 0x9e42288091c42 0x2c69784790795)) (q (w 0x9c1da4033812a 0x254019800b0672 0xf2a013c0950796 0x19c04a800b090e) (w 0x162442a8409080e 0x25401381c71a22 0x9e1a080330156 0x16245c18ecf0795)))) (q (q (q (w 0xd0401383b1022e 0x2e1c12b4027812a 0x1441b8819103ee 0x8a4102810f0666) (w 0x1ba440f87050d4e 0xcf423f84870dc2 0x15bc1e58997063a 0xd04055800b0ae6)) (q (w 0xe841d185870b06 0xcc1d280811516 0x2024422808d004e 0x3cc6a04051812a) (w 0x3ce2b787d880cf 0x18dc2a983130e8d 0x3cc37286e913da 0xccc69d81a70a12))) (q (q (w 0xf2c18e847f110e 0x344442a8067103e 0x2041d280510892 0x2ac01385830b0e) (w 0x10ec01b83410066 0x254404879d0016 0x323425d803e804f 0x120c0c982ef031e)) (q (w 0x25406c847d0b3e 0x9c0058477090a 0xde4540892e8067 0x22aa01fc48d06e2) (w 0x42401f84fd0a4e 0x7d40fb827b02f6 0xe8c1d083a50c5e 0x6a42c489cb0ada)))))) (q (q (q (q (q (w 0x149c543403f81b2 0x9ec05f85e680a3 0x3c3c09e82ff0546 0x19e5c1844b0a62) (w 0x325c2f1831707c1 0x2f3c60d806708ba 0x11dc24281a90b3e 0x2f02033cb830b4a)) (q (w 0x2fe034862f030a 0xfc0338109191a 0x121423e80d90066 0x11dc24185a50b3e) (w 0x2c1a08095004e 0x12a425d818a804f 0x321c2b78c610f0a 0xf1c0de867f0ece))) (q (q (w 0xdc20e838f1a36 0xe40c38beb03aa 0x170a019cd1b190e 0x239a01fc5c5092a) (w 0x5341da85c705fe 0x16940198d89181e 0x121424185850b0e 0x184401f89dd078e)) (q (w 0x11f40138d1b190e 0x3662033c00b08ee 0xa7c04587850bea 0x112410982170522) (w 0x121424185a50066 0x9c5f5847d03aa 0xce033800b08ee 0x19e417858f10d5)))) (q (q (q (w 0x20a43fc8675104d 0x180409240f39056 0x2134682838f0196 0x3cc2c7885b1002) (w 0x27e447040f3830e 0x21341328601071a 0x2e0425e85c51002 0xe403380f30976)) (q (w 0x61c5f581d51a36 0x45e2c7882681e7 0x163c41441259582 0x355c34c414d90b6) (w 0x1e140da858f0ade 0x12140c380f316c2 0x49430083c70b3e 0x754241843b0066))) (q (q (w 0x2c23b8beb08fa 0x27bc55640f3804e 0x11dc01983c701e6 0x2e54f80270016) (w 0x96a013c5710cc1 0xf6c4a5403396ee 0x171a079c4a91202 0x1532092c5c5124a)) (q (w 0x181c0794177854e 0x217c013887481e7 0x9a0bdc01f0072 0x1e3419a4185806e) (w 0x5bc00f8039030a 0xf0c3f7817b1782 0xdc0058a9f0c06 0x64655388428317))))) (q (q (q (q (w 0x2a7c301818b0b85 0x2c3c983348317 0x2f040b7817b0316 0xf0c00580370b86) (w 0x5ee54f86030fde 0x7c09e8c4106ed 0x21da0c5c6310c06 0x64e42e882d0c6a)) (q (w 0x217c40a82590ffd 0xdc0c284811096 0xe400581930f3e 0x39741e384a5153e) (w 0x18c4148818b17fe 0x2ac005817b0976 0x1fbc1e180f30682 0x5ee54f8603003e))) (q (q (w 0x349a020c3ff0081 0x1c4c31b828115c6 0x361c3b3876d0cfe 0xfa0c2c56f1a12) (w 0x337c0c28193997a 0x123c2cf87ef18c6 0x6161e18785003e 0xb120c9c6110325)) (q (w 0xd0c5fa8ef90cfa 0x1bf469386651cb6 0x1dac33f871313da 0x337c56587670ed2) (w 0xdc2b8856f0072 0xf0c1e387850016 0x1020cbcd09153e 0x6140c9819709ca)))) (q (q (q (w 0x2ac00f800b006e 0x2ae0bd8341153e 0x494272859f0081 0x2ac0928611032e) (w 0x2a7c00f834102f6 0x1c1c06781768083 0x33ac3b489ed159a 0xdc56587670e26)) (q (w 0x2ac25e8ec88157 0x1c4c6758d270f3e 0xdc6848acb0ece 0x7c01c80410016) (w 0x2fa092ca9f0f0a 0x264205fc611078e 0x19c0a685f50582 0xfc25d80bf03aa))) (q (q (w 0xdc2b781250c22 0x7c01c80410b62 0xcd201fca9f0f0a 0xf0c54f41258f22) (w 0x2ccc060834c82f7 0x5ec01f418587ba 0x64e13b872c807f 0x210c40e84ed1be1)) (q (w 0x65e2b8856f10ee 0x1c1427180cf0065 0x19c1a181bd0dc2 0x2fc14f84bb03aa) (w 0x16c401b84a9078e 0x104318801f0072 0xce0058a9f007e 0x676434802710b5))))))) (q (q (q (q (q (q (w 0x1c4c2718b770589 0x15c42b787310e5e 0x6a477c825e8353 0x1e34425885f0686) (w 0x6a601b80270902 0x6ce332873312e5 0x6a4427885d1c1e 0xf0c01c800b006e)) (q (w 0x2a7c00f879f153e 0x130c09240338066 0x32340ea8067097a 0x180c1e380330976) (w 0x2a7c00f85b1007e 0x14e415740338082 0x81c0218344807f 0x126c020c1c10db2))) (q (q (w 0xf0c33240338066 0x10e00f876b0dfa 0x4966ab8295022d 0xd1208bc1171099) (w 0xf0c66d41a98c3a 0x17f441341b5803e 0x7062c683d518b2 0x1d2a0e4c61710f5)) (q (w 0x7f40cb81a704d6 0x58e0b182b30262 0x4444d88035026d 0x202c43d888910ca) (w 0x98425b850902c6 0x15c41ff80ad095e 0x294400580370682 0xcc686809503fa)))) (q (q (q (w 0x21ea09bca9f0566 0x36b20b1c8690b16 0x2a7c686813701d6 0x4de0fe82b30066) (w 0x17920cbc1fd0211 0x65c304839500a6 0x1a8c38a89b10a12 0xdc2b88163130e)) (q (w 0x4c40198a9f0016 0x4dc04a81fd0566 0x12dc0bc874480a7 0xffc05684890caa) (w 0x2c1a0813700a6 0x14aa029c131153e 0x1c5428489b11d42 0x2efc02b86a301a6))) (q (q (w 0x15c45ff829306d6 0x294415981310ae6 0x32b209bc60903fa 0x182446080d306ea) (w 0x4444aa880282f3 0x65c6f68b84832f 0x4dc3c28321052e 0x294401b85731402)) (q (w 0x4c415984890786 0x2c019809503fa 0x162c73c4137953e 0x7f409885711402) (w 0x7962c5880083bf 0x58c159893903bd 0x2a7c00581370786 0x1d8209bc0950066))))) (q (q (q (q (w 0x4dc54f80390ae2 0x21720efc03700a6 0x1bf443b83c306da 0x200c25f89950e6e) (w 0x77c43d887510ee 0x14c09b8d0d0072 0x2a7c00580370566 0x2172029c0950066)) (q (w 0x200c25f83c302ae 0xdc43d887510ee 0xe404a80330016 0x2341024137953e) (w 0x15cc2b78df482af 0xe44d887190d4e 0x77e0888571006e 0x77c40283c31505))) (q (q (w 0x1c4c39880950016 0x2a7c01c81371362 0x202a0efc571006e 0x15cc2b781df1bea) (w 0x1a9c08880950066 0xe409b89b10e32 0x4de2b88037153e 0x26c438c86a702ad)) (q (w 0x202c43d82290222 0x15bc01c81370a7a 0x2c01b85730ae2 0x4de04a8033153e) (w 0x4441e18db7189d 0xdc2b8880b10f6 0x2a7c01980950016 0xec421b41578a7a)))) (q (q (q (w 0xffc0568e230766 0x156c4768247092e 0xf0c0efc5730ae2 0x380c4d38e4e83cf) (w 0xda20f4c58b0ae2 0x2b41e184af0a12 0x182c3c281e907fe 0xdc1a0856f03ce)) (q (w 0x4c40fe8a9f0016 0x16340ab8137012a 0x7a61ea878e83cf 0x20b4002885d132e) (w 0x79c43b880302c6 0x2540198a9f0016 0x16340ab81370262 0x2b41308ea2800b))) (q (q (w 0x162c002884d07fe 0x2a7c00585730ae2 0x14c09881fd012a 0xf043384005826e) (w 0x15bc002880b10f6 0x2540198a9f0016 0xf0c60c8864800b 0x15cc2b8880b10f6)) (q (w 0x15bc1f7882c826f 0x20041e0885a82af 0xf0c0ab8c2502c6 0xf0c75141e78ade) (w 0x4dc2c5858d03ce 0x15c40988053000a 0xcc54f800b0ae6 0x205a002c1fd012a)))))) (q (q (q (q (q (w 0x37a029c8210b16 0x39343c280550b16 0x37e0fe8d1b00a6 0x204c40a85ff0999) (w 0xe0c3fb88211032 0x37e06f83c30076 0x16344138ea70ff1 0xab44dc89fe83d7)) (q (w 0x1541e186091b6e 0x6840f5880b10f6 0x2c01b857101be 0x7f404a8033153e) (w 0x309402941a1800a 0x2a7c0d081ad02da 0x39220d0c0050066 0x27b438a81df139e))) (q (q (w 0x26dc3c286e50c16 0x7f42b8830f0cc6 0x207440a88190fee 0xf0c01d8e611042) (w 0x254019800b0682 0x74c0d0800503fa 0x7a403541df953e 0x162c6d1885b061e)) (q (w 0x1ae0b18dad0ade 0x7743c083530351 0xdc2b78db7011a 0x36b41c7800b02c6) (w 0x25440588650342 0x77c1e1806b0066 0x2540198a9f0016 0x3aa035c1a103fa)))) (q (q (q (w 0x36b454f8d0d03fa 0x6a603580330342 0x207479686f90ac9 0x39843fb8819102a) (w 0x7f404a800b0076 0xcc0358d0d000a 0xf0c0d48a9f0342 0x2b44fa4005953e)) (q (w 0x34fc035c66907fe 0x36dc4db86e50e2a 0x2a7c01b83410ae2 0x202c0028d1b0342) (w 0x2194005887b012a 0x1ac67a41a98066 0xc3c4db86e50e2a 0x163441687f91052))) (q (q (w 0xdc1a085710352 0x346c04a8a9f0016 0xcc0d080050292 0x2912002ca9f0786) (w 0x3172035c00901c2 0x1ac070c023065a 0x8e42c48d8f126e 0xcfc42b406b838e)) (q (w 0x704405887b10ca 0xe40a48535053e 0x686244859f0112 0x21ec6db814316cd) (w 0x2c01b85710f42 0x4820d4c17b0066 0x20a4416849f0c12 0x6842d381a90b1a))))) (q (q (q (q (w 0x2c01b857102da 0x2a7c0bd80950066 0x145c51188508343 0x3a4c3048785061e) (w 0x1e7a0eece1d0bda 0x77e2b78785088a 0x77a0f4c60b18d9 0x77670e85ed03ba)) (q (w 0x1c8a0efcdf902cd 0xeec0b386e1093a 0x9942b781dd10ea 0x16d40f4878503be) (w 0x38742f6803300de 0xed41e881a10846 0x33045ce808b1ada 0x2a7c0408d8907fe))) (q (q (w 0x77443d800b02f6 0x17b40f4878503be 0x108c03785b51c3a 0xcc1da83d10342) (w 0x22c0408d8907fe 0x5ec6608b9d1ada 0x6a20eec00b153e 0x10ac69081a107aa)) (q (w 0xffc0458d6d03ba 0x2046608d89173a 0x178c04441a18016 0xdfc244859f150e) (w 0x6ec52b805b0702 0x1e241808a030b12 0xcc1a081a10802 0x2c54f817b0102)))) (q (q (q (w 0x21ec20f88648343 0x9c43241a98ae2 0xe42bd81dd90f6 0x39742f68a890c16) (w 0x21ec282886483d3 0x816090882883f7 0x7a404481fb0b1a 0x147c21841e98ae2)) (q (w 0x15dc0f483ff015a 0xcc01b81a1091e 0x6860058a9f02f6 0x12bc3c483810375) (w 0x6ee1ff80ad1b12 0x362418085a514ad 0x81e11f82390102 0xe40a481c103b9))) (q (q (w 0x41402581811c62 0x6a2025c16d0872 0x2c01b87a10286 0x5e2082c03302f6) (w 0x127c28481439e0a 0x1634414882d0cc2 0x2c01b8571020a 0x77a107ca9f02f6)) (q (w 0x414045858d0242 0x15c4279807f00e6 0x10042c28081006e 0xcc0bd80890f0a) (w 0x15c410240738016 0x21ec68b80a480ff 0xbcc03f858d1016 0x1e1419080730096)))))))) (q (q (q (q (q (q (q (w 0x15c42d285a3041e 0x8e40b6823d006e 0x2040dd8033047e 0x81c1a0800b02f6) (w 0x12e54f80950342 0x21ec4328d170cc1 0x15c43c2807f0b1a 0x1224304814280e7)) (q (w 0x142401c8b031512 0x36dc5b9878503ba 0x83a03fc87b1106 0x12c45c860901d2) (w 0x22654f84891606 0x1cc11c80fb00dd 0xcc00580370112 0x2a7c244804b02f6))) (q (q (w 0x8fc2bb81e880df 0x20b4187843e8113 0x29601c858d1052 0x29411c83a51939) (w 0xdc03f808900de 0x22e40bd80330016 0x3272037ca9f0096 0x734015407f8472)) (q (w 0xfc29682a48057 0x86c05c8008807f 0xac11e8289007e 0xeac1d3804d00fe) (w 0x37432a84370612 0x12bc6b484b71c46 0x73403780ad02d2 0xd0402584031172)))) (q (q (q (w 0x2540198a9f0016 0x1fec3498842807f 0x3984408883b107e 0xcc423858d104a) (w 0x2540bd803b153e 0x12e002803f0016 0x2094612813f155d 0x309441c80cb0b1a)) (q (w 0x20ec2c688250096 0xfc3fd8847107e 0x140198a9f0016 0x211a01fc09502f6) (w 0xb2025c83d0b16 0x1ac20f8081021e 0x8e40b185711512 0x107a016cd1b038e))) (q (q (w 0x17c4026c6851282 0xb43c2806f8ae2 0x12aa016cd1b02c6 0x58c03fc5fb07aa) (w 0xb46d6858b10b6 0x25401b858b10b6 0x12c54f800b02f6 0xb6019803f000a)) (q (w 0x1592044c9b502c5 0x19fc03086f91a1a 0x2240d48b6d021e 0x2c0b180371b5a) (w 0xfc68d80050096 0x5ec0168865012a 0x51c04040898066 0x2a240d4806b021e))))) (q (q (q (q (w 0x17b4510406b9a36 0xac148852f0d0a 0x43c1ee88cd1666 0x15c40358785083e) (w 0x219468d823902c6 0xfc025802d0112 0xcc04a800502f6 0x1601b800b153e)) (q (w 0x136a005c01f0f3d 0x138c0d38b770e1e 0xd542b78c2f0eca 0x154c571873b0fea) (w 0x1db44f68637132a 0x15bc61781a70ed2 0x4362402d806e 0x138c52d8b770003))) (q (q (w 0x26443b387650d9e 0x214401a8343071e 0xb43c587fd1096 0x20ba016c0370ade) (w 0x20a2019c8830b1a 0x1fe201fc8650b1a 0x73a035c80b0b1a 0x1b4446f86fb148e)) (q (w 0x36b2044cad10d96 0x7944054095871e 0x21942c5885a814b 0x1c543b488a28173) (w 0xdc2b8850f1362 0x163441240dd8f3e 0xee443d40e9908e 0x21ea082c1570b1a)))) (q (q (q (w 0x4862c682230ac2 0x48441a85ef1339 0x5241e3806b0532 0x15ea090c03f0b9a) (w 0x5b403680550642 0x346c01b810500e6 0x1562e68121078e 0x15740f581ad02e1)) (q (w 0x15423b803f0b1a 0x1b61e3806b1a36 0x173403682751069 0xf1c0358d1b00aa) (w 0x6b405e850080db 0x300c10e8cd90642 0xf1c035806d0bda 0x15bc68d805508ee))) (q (q (w 0x1734002857d0ae6 0x208423e813680ab 0x33641908a210d8e 0x1b62f885ed0b9a) (w 0x309400781e700a5 0x1ce12381d3035a 0x216c1c785550569 0x2f62c5856f1b5a)) (q (w 0x19fc19d847708e9 0x391c1a0891f0ece 0x486002857d0b02 0x2f209bc35b05f1) (w 0x15403680730242 0x1d9c51b40738b16 0x2f62b789970cfe 0x11dc3508637018d)))))) (q (q (q (q (q (w 0x263c40187670eda 0x1ff43cf80dd052e 0x391c17780bd0fee 0x16042be80370ade) (w 0x111c05240bd800a 0x1ba43538b84818f 0xcec75180df032e 0x391c05e82ef0006)) (q (w 0x15f42b98571018e 0x154036858b0b02 0xfc2039c073000a 0xe3c2fa8b77007a) (w 0x35cc3bd879f0686 0x138c4f686fd132e 0x1d943b4876b0cfe 0xe414c85d90ece))) (q (q (w 0xdc2b7801f0b56 0x196c405403d800a 0x15602a806d00e6 0x16ac741403d807a) (w 0x19fc3b38055003e 0x1401e87ff132e 0x1dac37e80fe807b 0x210c42085f5141e)) (q (w 0x156002801f0b56 0x29042b68cff1071 0x2bac41f884108ee 0x391c408856f0cc6) (w 0x2ec2036c57d0b02 0x1b44218c250006 0x211c02580e90be2 0xf43fd883b00aa)))) (q (q (q (w 0x20b201ec3c7000a 0x15ec3a240558c2e 0x137432a8b030966 0x17342c68af718ae) (w 0x4e2036c5091a36 0x345c26e865503f6 0x142468d85cd0e12 0x163467b806c80e7)) (q (w 0xf42e6834100e6 0xdc2c6805480db 0xdc0e4806d007e 0x21ea02ac06d007e) (w 0x33da039c5710cc2 0x1b402a80730b1a 0x15601f85cd006e 0x2b441c7813b0291))) (q (q (w 0x1bcc3b386cf0cfe 0x3a740b6806b006e 0x16042be8d1b08ee 0x512036c2f3000a) (w 0x199c161894903ae 0x1c19085cf0ece 0x8bc01a85cd0ade 0x24fc4728010800f)) (q (w 0x20d42e680071606 0x5b4035803700da 0x15f468d84771d3a 0x1e17980050b02) (w 0xc3401b80a11621 0xbcc003850911ea 0x5b4280810f081e 0x346c02a84771d3a))))) (q (q (q (q (w 0x16042be806b007e 0x1e1e3803d000a 0x19f4012c6fd0049 0x59c3b5821102e6) (w 0x31842fa838f1356 0xdc2b781d500ce 0xc8401640558072 0x104423b88d50016)) (q (w 0x16c41e385cd00aa 0x1c2d5801f0072 0x204a016c005007a 0x203c23b81ab11aa) (w 0x15bc01687f7030e 0xb601e8007078e 0x15611f84850d5d 0x6ac23b88d51095))) (q (q (w 0xb43ff8829029a 0xf1c01e856f00aa 0x2dba016c005000e 0x349c71a879f079a) (w 0x1db438986fd0c6e 0xc846c387670ed6 0xf42e6856f11aa 0x1c00f85ab078e)) (q (w 0x1e2036c02d000a 0x18dc6938ceb091e 0x361c3b3876d0e26 0x163c2e6856f0642) (w 0x10dc06a802a80e7 0x239c13f8309115a 0x12ec0cf80c905c6 0x1bf44b9855307e2)))) (q (q (q (w 0xe3c3b4876b13da 0xdc2b78c610bea 0x142d580390afa 0x337c308823d003e) (w 0x318c2c78073033a 0xf1c01e85cd006e 0x7c00285ab0072 0x286036802d000e)) (q (w 0x17d4644890d02cd 0x217c430885d047a 0x1b463180a100e6 0x7c2d58039005a) (w 0x160401b83c7000e 0x1e01e85cd000a 0x184403481550539 0xb600f823900f6))) (q (q (w 0x23340458b6d03bd 0x349c0218441021e 0x361c3b3867f0e26 0x15c42b7802d0642) (w 0xe401e8007006e 0x1734002801f0b56 0x143c2b14043878e 0x36b40b1817506c2)) (q (w 0x173466c85710ade 0x16e425f804080db 0x35b469685b504ca 0x2334599802b0116) (w 0x15c42b78441021e 0xf40038239006e 0x1d543b387130cfe 0x1f941f440418eca))))))) (q (q (q (q (q (q (w 0x1dac37e83d50082 0x1b41e3834b0022 0x17340218cd9006e 0xd4c2ba82f88023) (w 0x1e7c33188028083 0x22403787e480e7 0xf1c2e68cd900e6 0x2184287885c80e7)) (q (w 0xe424d804100e6 0x391c1a5835f0022 0x15f401b806d0822 0x1c01e80050b02) (w 0x462e6804319b2 0x43c46683c70309 0x124c0b180b9083e 0x15c402180110912))) (q (q (w 0xf40038239006e 0x58c02680b88023 0x2fb41ee40438ae2 0x107c33f810f0ece) (w 0x17b42b8856f0776 0x33fc427404d9c3a 0x1b643d88031032 0x1b4026851b1095)) (q (w 0x3a4c2458b9d0116 0xf1c00285810ade 0x38742f6804317c6 0x1c11c8011006e) (w 0xdbc07c404d807a 0x2a3c26881f5051e 0x2e7430c8c5d1ada 0x2f8c0268e47065a)))) (q (q (q (w 0x15fc2be80370086 0x8e42e680050b02 0x4470e85ed078e 0x2aa021c03d000e) (w 0x33ac6938e5b097a 0xec438986fd050a 0x7d466f87670ed6 0x4742de80391b0e)) (q (w 0x17b4021801f0b56 0x15bc00883c71c3a 0x142c080370682 0xf400382390b9a) (w 0x19fc1868ba68023 0xec4011876705e2 0x16f401c81f50b9e 0x15f41a0856f0b56))) (q (q (w 0x8e400285810afe 0x441e38b1716e2 0xf40038e1d0bda 0x328405d82d88087) (w 0x49c1658cb118ce 0x8c1788b33062e 0xd046a482fd0762 0x8e42c0857f0afa)) (q (w 0x2c5c002805516e2 0x25401a865e809b 0x294029830d0776 0x8c07c82f10172) (w 0xd042b783af0762 0x142bf857d006e 0xa3c5ed80f880e7 0x854045807315da))))) (q (q (q (q (w 0x1864547804d059a 0xf1c70e8b170086 0x17342c0857f0afa 0x1540038b710472) (w 0x10e002803d0022 0x2ccc22783b105e1 0xd0458b87510046 0x8e42c0857f0afa)) (q (w 0xf1c23b800500aa 0x44021803d000e 0x4608388a4800f 0x20ec3ff8ea71095) (w 0xedc23b871c807b 0x1a8433f80b30402 0x1dec40283d503da 0x15f42b9856f1d4e))) (q (q (w 0xa4c13583c705de 0x229401e80110b5a 0x1e1400283c70b52 0x12ec1054043800e) (w 0x72c01c8d0d1d52 0x3a8c213800308ee 0x16b401b85730ae2 0x16a4452803d0022)) (q (w 0x1c3c28005078e 0x27b401c819080e7 0xfb441f86fb0006 0x1fec1ea80cb155e) (w 0x442d68043027e 0xf1c2d488a5007a 0x1cc0038785000a 0x1ce25f820a8087)))) (q (q (q (w 0x21d4286807b87aa 0x15bc4fe86688113 0x22443b40958ae2 0x2343988cdc8113) (w 0x22433480950e26 0x309423b803903ba 0x16b42d480370ae2 0x1e1447783c7000a)) (q (w 0xf541054095800e 0x622055c5fb0143 0x128c4b980a707ce 0x1bac27189ed0cda) (w 0x265c37086e50dd2 0x28ac05587a11106 0x58c1c880391b5a 0x8a401a808d0782))) (q (q (w 0x15bc04a8053014a 0x16b42d480370ae2 0xf1c00280070f0a 0x20fa029c043048e) (w 0x309423b8039004e 0x16a401b80530096 0x10c47780050b5a 0x242a025c0070f0a)) (q (w 0x309408886e50072 0x205405c8241132e 0x23bc025883b0ffe 0xdc2b8856f0086) (w 0x1c3c285ad0b52 0x2852021c3c7000a 0x12fc13b872d09aa 0x217c43083d50bf6)))))) (q (q (q (q (q (w 0x15c43c68865102a 0x11dc04c404b806e 0x12ec51584bf009e 0x17ec05085fb0072) (w 0xe42d4857d006e 0x1400387850b5a 0x8c40658bb4809f 0x27c2f6885301ce)) (q (w 0x11dc60183d51752 0x160401b804f10da 0x8e40038785000a 0x2242c580350086) (w 0xe42d4804b004e 0x1400387850b5a 0x1b0c17c404f806e 0xdc74b85670b22))) (q (q (w 0x9ec47d852e80a7 0x1840268477089e 0x15f41a088ef0226 0x1c3c280050afe) (w 0xf1c0218b170472 0x1346868052809b 0x74c027887b1112 0x16a41e3804b004e)) (q (w 0x1c3c285ad0072 0x1ea026c037000a 0x207440d804f8bf6 0x17ec10540539042) (w 0x2014027879e80c3 0xdc029804d1016 0x16b41e380390096 0x1c3c280050b52)))) (q (q (q (w 0x17fc06589d08097 0x162c1ea884d009b 0x51c0708750809f 0x13c0d4810f119a) (w 0x122405c80a502c6 0x3c3048e1d035e 0x16a42c080370096 0xf1c00280070f0a)) (q (w 0x22d2021c0430472 0x17b40c1404b8c12 0x77402a84851e06 0x36b451580390156) (w 0x10c7238e4d0172 0x16a42c0857d006e 0x1400387850b5a 0xdc1b981dc8087))) (q (q (w 0x93c69540539a36 0x3d42bd805280f7 0x1ec24785ad0072 0x1e142d480431a36) (w 0x215a029c005000e 0x2a2407481eb0abe 0x346c1e3807b00a6 0x1c3c285a90086)) (q (w 0x1bc46564053800a 0x18242be84b518a6 0x21ec09b844280f7 0x104401b850900f6) (w 0x13c42d3825502da 0x14c2be8609066e 0x346c1e3806b0912 0x1400387850b52))))) (q (q (q (q (w 0x147403d40898086 0xdc04481dc80f7 0x15f419b84f100f6 0xf1c30485a704aa) (w 0x16a40218d1b0912 0x14003878500a6 0x209c026882c8113 0x1ec044858d07aa)) (q (w 0xcdc035825509e2 0x182424483c70b4e 0x10c68d803f0afa 0x1400387850b52) (w 0x544397404d80a6 0x7043d08857071a 0xdc02681490072 0x5b42d68033007e))) (q (q (w 0x1e142d4804300a6 0x3a2019c005000e 0x4bc5d4810f14d2 0x15bc01c81dd08ee) (w 0x346c2d680370ae6 0xf1c0358835045e 0x10c029816d0066 0x1400387850b52)) (q (w 0xc340878caa809b 0x12d428e85010dca 0x12240748105132e 0x20d4117804d1606) (w 0x182c68d857d006e 0xcc1e3806b006a 0x10c029816d007e 0x1400387850b52)))) (q (q (q (w 0x1ae2448170809b 0x52401c8c5900c1 0x1342c683d500d6 0x346c0298033078e) (w 0x16a42d68043007e 0x1401b80070f0a 0x59419a40058786 0x160028a9e800f)) (q (w 0xed2019c30f16e5 0x12418484f9003a 0x10ca00ec57f0afa 0x21da01bc3fd1e46) (w 0x10e43c8e0f003e 0x1261bd837f02b1 0x13602d805707c1 0x1402029cea516d9))) (q (q (w 0x14d202dc3fd08ee 0x1ae2d4801f053e 0x103a03dc5151759 0x16c0948c1b02b6) (w 0x23bc1fe88b7179e 0x103a02dc4771752 0x23d44f98e3905ca 0xff445b805b0bc2)) (q (w 0x12ba02dc47711de 0x2262d685e516b6 0x270a03dc07b1411 0x25d471f40958196) (w 0x5840c6889d176e 0x404247824b02ba 0x142452580388133 0x1abc75981b68143))))))))) (q (q (q (q (q (q (q (q (w 0x29e242823f098e 0x162c26781a71735 0xa8c02483e08157 0x23bc1e18497175a) (w 0x12606b860b0b5a 0x2ce0ae818102bd 0x2f650e89731029 0x3c00180a306c9)) (q (w 0x3ac41e3803a8147 0x182411f85330126 0x2b421940c7890a 0x134c37040ad87fe) (w 0x201c4218831132e 0x150439780bc81bb 0x209c0e08bdc81bf 0xb7206fc0df101e))) (q (q (w 0x1340bc40e79682 0x25a026c51d1d6a 0x12d462980d3062e 0x2ea42be86090a3a) (w 0x5f461484b6812f 0x3794146872b0a5a 0x25d40fb80b51a16 0x2d62c181c70b5a)) (q (w 0x862069c0d50255 0x25fa074c5091342 0x19fc46f8ba7198a 0x330207ac6f90dea) (w 0x243c44a84c705d6 0x9207cc3fd1d3a 0x25fc108876b0346 0xd241a381b881ff)))) (q (q (q (w 0x121437f856a8203 0xa4404e4105849e 0x57408588cd07ba 0x27611f802b0166) (w 0xc2a059cb330a5d 0x1bb40a0410783c2 0x4861fb88ea8217 0x1c6c25080070945)) (q (w 0x125c5b08b3c800f 0x4de30a8ad68257 0x4e626b84d904b5 0x160c4138a890e9d) (w 0x1464044868f018a 0x132c2ff85ad072a 0x18242dd85b70976 0x23e2044c7550d56))) (q (q (w 0x13bc46940c58c12 0x1fdc3a188128277 0x2ffc048836a827f 0xdf478040918c12) (w 0x50e1e088688283 0x1b820a2c8db174d 0x212c4278b6d062a 0x30120aac3c302a3)) (q (w 0x1d64128415796f6 0x28d468f41598df2 0x101400f86150a7e 0x2b6c19a415b88fa) (w 0x1c3438d869b17ca 0x5762c78b390e06 0x1ea0afcbff0315 0x2eca03dc4050b5a))))) (q (q (q (q (w 0x2f8c0118161898a 0x2bc05d82ca82cb 0x8cc0e3829b05b2 0x19040618156815f) (w 0x30e2d4829f0c0e 0x33cc07184eb145d 0x149c2d6840d072e 0x3ce2d480f281c7)) (q (w 0x181c5e8892f1b35 0x12b440941578b52 0x5b6003872c82d3 0x5600a801703b1) (w 0xf3a00bc1451265 0x1bac1ea8989000a 0x11a440b41458eaa 0x7c0cc83eb10d2))) (q (q (w 0xf1c05341719676 0x58c02780b8814f 0x17e405c404f814a 0x203a05ccb3b014a) (w 0x5ce4138829071a 0x5e61da83c31631 0x6061e382551805 0x12f42368b2f0c85)) (q (w 0x1e7c40287ff07f2 0x60e01c80651002 0x265c32783f91009 0xe3c68741858cfe) (w 0x31aa0c5c3e907da 0x212c429858b08da 0x1bdc0c5418d909a 0x65e4cb87f68323)))) (q (q (q (w 0x212c428807310a5 0x514010407380ea 0x204c76d88508043 0x6761fc87cc8333) (w 0x20720d0c5f50f3d 0x21fc770886d033a 0x10744b9819d9062 0xf1c32c41a3928e)) (q (w 0x14040a781288353 0x2db201bc3fd006e 0x1e0442541298dc2 0x53e428884f10a6) (w 0x17ec0a284bf161d 0x146404841b78f3e 0x57a048c5ad072a 0x35fa0afc5a90c06))) (q (q (w 0x21a20a4c7630292 0x5c5b68cdb169e 0x1d9c33f85b102ea 0xa5449987650eaa) (w 0x2efc56a808e8373 0x20020ddcb35038a 0x706426881719fe 0x2cec069819b1419)) (q (w 0x9ac1ee878512ea 0x1d1c148829504ca 0x1ff2069c1a7190a 0x1b4442983c7138e) (w 0x2db459d86e5003e 0x213c425882702a2 0x12ec53e419b9026 0xf444f680cb0b86)))))) (q (q (q (q (q (w 0xe3c25586e500a6 0x69e300853b16da 0x1bf477c83590589 0x1adc35c871313da) (w 0x166413388e10d6a 0x20a41fd80cb0c02 0x3bc3f7803910be 0x69c40a878d0ffe)) (q (w 0x38ac2cc85a90c06 0xfc04a40ef8a76 0x9ac1ea84ab0ffe 0x25630080ef1676) (w 0xfc1ea85ff1385 0x7c13380cb1676 0xfe43088290ffe 0x26fa077c5ff155d))) (q (q (w 0xc9c3f787f50072 0x20c4481803507d6 0x7c3018e2b103a 0x166406580ef1676) (w 0x1b9438a86d1061e 0x2e8459d40ef96da 0x3bc3cf87f9003e 0x166404a803f061e)) (q (w 0x1504748403f8246 0x1fba04ac01f1676 0x36943c240ef8c06 0x31c2ef81be834f) (w 0x8fc0498f170076 0x15043b24093890a 0x6fe0028dd6818f 0x2ce46681470165)))) (q (q (q (w 0x71c3a880e11739 0x1e94599850081c3 0x1320a3c47707fa 0x28a026c47d012e) (w 0x25e00f8b3b0472 0xfe45f2800511a5 0x34342b285488147 0x2134141817b1676)) (q (w 0x31442980390146 0x1e1442887fd0522 0x71404789770406 0x1b842718b3505de) (w 0x19fc37c86e90d4e 0xff44e5408f8776 0x23c0e380d9162e 0x2cec07581e2811f))) (q (q (w 0x1e1404986031d52 0x17b401c8e5b12fe 0x3c0c4d184e70786 0x1d5437c8767011e) (w 0x23e1dd86e10cfe 0x3ac25886030f09 0x9340c184bd03f2 0x17b401c879f0ffe)) (q (w 0x71478189a30786 0x612062c805166a 0x28ec398872f037e 0x14ec30084bd0072) (w 0x17fc59d40eb838a 0x60e00f800f012e 0x14da047c43d011d 0x1e1402c8017061a))))) (q (q (q (q (w 0x17b42be82910bba 0xfb40658072802f 0x16a459d83d5036e 0x1b8433f87850df2) (w 0x242404583bb02ce 0x11dc70e85ed002e 0xc01c84e702f6 0x34341ea818a802f)) (q (w 0x31843c285a91676 0x1a9c37c8767082e 0x1e120b3c6e90cfe 0xeea0dfcb3b1972) (w 0xe400b8167087a 0xe047800302f6 0x65c3fe80eb0f3d 0xe40b389971ae6))) (q (q (w 0x3b7c3fe4017966a 0x7c0c1801110a2 0x5e6138b35002e 0x214442984e30145) (w 0x3ae4cb8e210dc2 0xc04783c3002d 0x31401c80ea802f 0x2cd461380171346)) (q (w 0x26ac0df40178006 0x214c42584bd031a 0x31601c881310a2 0x1cc438380190051) (w 0x1e7c25e8601017a 0x251c01c80c51306 0x216c106838c8033 0x64426881710da)))) (q (q (q (w 0x16a459d40198072 0x19142f5878507aa 0x1943cf87f70ffe 0xf0c01c80190ffa) (w 0xc00b805516e2 0x23c2be857f0b02 0x63408d842c8007 0x2cec6868a2b07aa)) (q (w 0x24c3be89470b52 0x2045b880390786 0x37ea00bc3c7162e 0xf546c5830d0116) (w 0x177459d88f51212 0x300c2d485ed0bb6 0x2c5c0408017140a 0x1e1459a823916e2))) (q (q (w 0xc2b785950b3a 0x17c4254003878e 0x7042c585f310a6 0x18642ca83d51806) (w 0x16ac3c283211676 0x3c540408237072e 0x71c5b88b170786 0xc20283c70472)) (q (w 0x3c0c084807c802f 0xc8459d861907aa 0xf1c2d685ab0f0a 0x5c59a859d0006) (w 0x3c0c1e180108033 0xf1c3c2861900fa 0xf5400b8b350b3a 0x30843fe40119676))))))) (q (q (q (q (q (q (w 0x19fc31b899700ab 0x378c09f87590ebe 0x17405b82ef0062 0x2cec75483d50022) (w 0x5c59a8003078e 0x2a8419740118032 0x1ff43bd83c3021a 0x1bf420b80a9132e)) (q (w 0x1dac350867f13da 0x1e1448f87670ed2 0xf1c008818f0c06 0x4600b8b350006) (w 0x442f680b70641 0xc82008c0030032 0x3c04b85ed00f6 0x1540cb401988fa))) (q (q (w 0x1c0433f8637132e 0x3aa401e85650df2 0x5ec0ff8b3b1a1a 0x6400884e708ee) (w 0xf1c0018017166a 0x4fc4b789068007 0xbbc59a8d0d02d6 0x3412008cb3b07aa)) (q (w 0x2e041c785530486 0x62a00bc947017a 0x116a00bc0170e66 0x2db443040198e22) (w 0x19fc37e818b10ee 0x13c6f187590eba 0xc2cf80ad0063 0xf5430485ed078e)))) (q (q (q (w 0xf5401840559676 0xb9c11b405f9676 0xffc07d81030862 0xc2cf805f00e2) (w 0x18242d685ed078e 0x26a453d405580aa 0x1e1453c82ef0376 0x1ffc54b884a80bf)) (q (w 0x1d9c33f8b6d0502 0x1e14036876d0c6e 0x1c659d800319aa 0x2db4037867f02b1) (w 0x5a43c5884b08d6 0x17c1ea80710e4e 0x33543c283c700da 0xefa036cb3b0006))) (q (q (w 0xf74045810f03a2 0xa4418784631212 0x174c427884b109a 0x1be00186bb14f6) (w 0x118c59a8ecb0139 0x212c4268c5f061e 0x1f601d884f0ffa 0x1d943aa80b90d51)) (q (w 0xec036838300de 0xc66a8619078e 0x9ac2f680550f0a 0x19fc249807d1676) (w 0xe0c03787670e26 0x18641e3803b00da 0x1543c2800319aa 0x6e426f40558bda))))) (q (q (q (q (w 0x1e140368c071442 0x1b659d80550006 0xc6038e4d0061 0x1e7a018cb3b07aa) (w 0x34a037c3d50956 0x2054096818b126a 0x1bc43087ff1096 0x48c037c3d50006)) (q (w 0x23e0188b3b0006 0x38405980d50169 0x24411c804b0e9e 0xc0368031011e) (w 0x2d2018c055078e 0x12c3a780e1001a 0x343472680910472 0xf1c00180310642))) (q (q (w 0xac06a8d20801b 0x8e420580e1074a 0xc41d4865c8063 0xc02f85ab038e) (w 0x63c30185ed078e 0x143c07b4031801a 0x1d9c3508417196e 0x398453c810d084a)) (q (w 0x1e1401d8003166a 0x361c582876680ab 0x167c569817880db 0x8c0178059032a) (w 0xac1ee8081060a 0x3340c5810f07a2 0x360c42d88cb188e 0x1bf401d850f00da)))) (q (q (q (w 0x29b46c3800b0ed6 0x92c2bb85ab038e 0x180c02a878519aa 0xf1c00f818f0bda) (w 0x2e001800d0062 0x1bf40058665109d 0xc66a8d870ed6 0x1e142f6801f078e)) (q (w 0x2e006818f0c06 0x65c4cb89870ff9 0x2cd4350867f196e 0x2e1e1800a801b) (w 0x382017cebd1099 0x23341ee80c10012 0x1d9c3898441021e 0x266c3c285931b0e))) (q (q (w 0x2c01c82390006 0xc606987fe8013 0x1c4c31b806d0162 0xe143b3876d19b6) (w 0xadc4f382951436 0x32e43c2832119aa 0x53c24b84230752 0x7c71580391c3a)) (q (w 0x8e400583c30006 0xc43cf4059838e 0x1c4c31b80b116da 0x361c3b3876d0cfe) (w 0x38ac00485930506 0x17b41e18003003e 0x2c02c86030f0a 0x17a004c0030246)))))) (q (q (q (q (q (w 0x57c00480030642 0x2600580030012 0x2cec68683c300dd 0xc600181230012) (w 0xc8466a80711af1 0x2c1e180090f0a 0xd5c12d40598006 0xc7c1f484e1112e)) (q (w 0x21c146816f07da 0x33c04486f71a42 0x9942dd87590e0e 0x38405980d512ea) (w 0x25141ea804f0472 0x12c26580030786 0x2459d803100b2 0x2db4425405f8016))) (q (q (w 0x1b8402f85ff1d42 0x13c4ba82650112 0x12c07080b301aa 0x2cec02c83d50472) (w 0xc1e180310012 0x21441fd8ea28063 0x30ca025c5ff1d42 0x1bbc37083cf000a)) (q (w 0x334c1ea800d0676 0xc459a81c50096 0x2c1e180091676 0x14ac427400d8006) (w 0x2cd40e2804b001a 0xc0048b3b0062 0x200a004c3c30016 0x2862006c84f1d4e)))) (q (q (q (w 0x16c40e28ea7014a 0x118c79787848063 0x21443b9884d1c9a 0x266c669830f0062) (w 0xec73084cb007a 0x3400580090786 0x152018c003166a 0xc459d801f02be)) (q (w 0x241e1800b0006 0x28840af8d0c8063 0xc01885ed0642 0x10a018c0090016) (w 0x3434240845f0cc2 0x28844c5899b0072 0x2c00185ed1486 0x10e004824b0786))) (q (q (w 0x1cb420c8ef901e1 0x8ac00386730e06 0x1cbc1ac8176800f 0x2f9439084e30dfa) (w 0x216c0658007000a 0xc3c3ff878d10be 0x4c40e989ff036a 0x3aec4b940079336)) (q (w 0x21740d988768097 0x117c64684bb000e 0x16a43018a431316 0xf0c0a780430496) (w 0x2472680390006 0x26cc66e404f8016 0x28ac0a286f70e5e 0x13c59d83d50aee))))) (q (q (q (q (w 0x2c0018e4d029e 0xc4004824b0786 0x2f8c04c40318086 0x92c1e1803b091e) (w 0x2db4332404f8012 0x2e04623800680ab 0x2174430885b02ea 0xe4693804f00aa)) (q (w 0x1d9c389867f0786 0x246bc876b0dfa 0xc0188cd50f0a 0x1f2003c0430016) (w 0xe0c26580b9158e 0x1c00f84931676 0x35e43b3867f0e26 0x10c018878519aa))) (q (q (w 0xf0c01d800b0006 0x2ab2001c3c70012 0x1e001803f02aa 0x3418780951bc1) (w 0x2fa459a8cd3007a 0xf0c30483c7000e 0x1e00f8b3b0006 0x260a885411b61)) (q (w 0x20b43fc84cd1051 0x2cec1e18009104e 0x335419087850006 0x11c0638a368013) (w 0xf1c004400b8006 0x2cea003c01f000e 0xc843c2801f0016 0x3e45f44009878e)))) (q (q (q (w 0xc004800b814e 0x2cd2004c00708fa 0xc00485970016 0x263c2800708fa) (w 0x2ab2005c5950f09 0x240058b070b1a 0x7c59d80030642 0x16ec0c287588013)) (q (w 0x7ac0a58c270996 0x34e459a81a9189a 0xf0c03d83d50006 0x11f40048609078e) (w 0x2e00f8b3b000e 0x2c006ca890099 0x2e00380090786 0x34005859d1669))) (q (q (w 0x1e00380090786 0x150431b88e1101d 0x62c37b8701036e 0x343469c83d500e6) (w 0xe40018b3b0f3e 0x8340b94009800e 0x203c41487f91062 0xff428f8a568017)) (q (w 0xe400b879e801b 0xae46154017800e 0x1a5c34a890503da 0x2074436874d01da) (w 0x194300879910fe 0x70c00389470902 0xc005801704ce 0x2142005c0070072)))))))) (q (q (q (w 0x204c429884d02ba 0xf44005878b104e 0x16a4759800d167a 0x1c03d80390012) (w 0xc1e384a50bee 0x11540a08050801b 0x974293839701c6 0x343018009080a)) (q (w 0x37a004c3c70bee 0x2cec3cf8d0d1456 0x3600380390006 0x12f40cc82770e05) (w 0x2b04429885107f2 0xf44005878b104e 0x3430185a90256 0x117c00380030072))) (q (q (w 0x16b42cf8b608017 0x2423b843b0016 0x3940be817e8017 0x3409585231782) (w 0x112401585a1016e 0x160c2bf85870102 0x117c00380030016 0xf0c1e3800908ee)) (w 0x13 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178675740147716),(1,16711680181),(2,958539),(3,16712081600),(4,9408961000905565986984),(7,1121528813870055605),(8,623994322433378008105468461121),(9,5608332646754361425925),(10,1387141674337476613),(12,125732639166975970152062980),(13,42540427909016588122535090918889160856),(14,626473528423182927468688638104),(15,16980582641),(16,4722938508749717749868),(17,106664775925909),(18,1932114613785427972),(19,526981636522041417),(20,4),(21,828762947891519640),(22,76473745618618830988681368),(23,1026926278358106145),(25,572015983528304713),(27,4787223140463938228856288628342952),(28,136905305702511),(29,13423018121),(31,5172631012591354267744205985218625),(32,58280827772997),(34,7708172342282827225512225907965956),(36,631424684523310577514974716072),(37,2596428236965737328271940446142537),(41,576517382521561120),(45,633902378322634139488566706369),(46,1148554809949610153),(48,37783101322573159686963273),(49,9445872513899807908021),(51,1053967669210816618),(52,9335174003719268597912),(53,633902378470289159620784562359),(54,594280739175736628012804530249),(58,8855337980870450290752),(59,41377089721584385089005512534349127816),(60,6490965342422029650323559414243381),(61,1153061708111872231),(63,68727060881481),(64,1728674),(65,77078356174458322677145781),(66,7768757147452084887032236245262389),(77,5132066193081819417943407923634240),(79,75264192591685799487275172),(80,9445881520549575508079),(81,109411956134739388330860569),(83,9187519005577887252649),(84,1540356429101334628),(85,2596457948433116098518201127075881),(87,62266801000143201792032920),(95,9335178538108979781813),(97,77078356057342739045867686),(104,1720445434923499581),(107,1148554809949536449),(108,619045283798383831502002913432),(109,1585399018820436041),(110,77077876257342088901795952),(112,5050889512642898154600556127338648),(115,5192891128091365998975965111582880),(116,72240328313485050709540991),(117,72544183117855854925635609),(119,1148557009912422629),(121,140204712960193),(122,13024522839355120681087),(126,38387564232380474274218039),(127,2596462900193605457082909439893508),(128,39881667668933276248912305466841284803),(130,5213195832101922085669134478360712),(131,62129722662916),(133,1438558697858509981796478422811309057820114980),(137,1148524020133961878),(138,3763424048353619796005),(139,1026926280237293632),(140,1044962120566120611),(142,1139547610493231285),(144,2393611568569308744345476787486761),(145,1884262),(146,8412580087704580956223),(148,27918131273),(151,75264192600718287442346150),(154,1121495267624255521),(155,1121528813735911608),(156,68726792429572),(157,70730572973465126568362009),(158,1153061709118292126),(161,569521331196874961810612363289),(162,229256765349996),(163,616563963479711728035641475224),(164,628949711138856796967840768112),(166,1026930678283804744),(169,55012766304913394867011634),(170,9187514482183157317685),(171,1148557008704356545),(173,41377110011421628939499232483490463872),(174,279807698286593470555597643780),(175,77078356174458872432951478),(176,75868839883372605277118612),(177,1135033565236338790),(178,5091471664221337638959000273223861),(182,13614192581737469198340),(184,9187514501977252790377),(189,201),(192,633900564269812903348289306792),(195,1026919682362220584),(196,1558304301116645380),(197,106392851688491551124496476),(200,125735664802325617919795292),(201,111527465629593347673522180),(203,1540323441738440744),(205,75264118674110063190540352),(206,39881586521950401358503819299397632055),(208,16107184255),(209,4103663826486422520296947345612566737139367991),(211,1144013272673943668),(213,572022028224602137),(214,136905372475561),(215,631424684560195039221014397080),(216,9371630606963938885654),(222,12618599867200012746869),(234,75264487735085726119665776),(247,1638472),(249,37783212016549500606292009),(255,1139539913912148197),(260,767592950577887064322942099481),(261,38689795687284131567992905),(274,810740296265965623),(301,5100634116),(313,581636),(316,75264524655621864212635702),(327,8707908163813707784348),(336,124826313813715363312779366),(341,15532613406614914244649),(349,1153058409375342775),(355,6490688019973550194992937510895620),(357,7600927854263769931926),(362,126039150807004854073851954),(363,231454110310404),(365,1153060608197230773),(378,56077777690628),(392,38690312232149738615906345),(396,8855337974273380524084),(400,139654688407681),(401,911162558709686610417150140420),(402,70126220964844823857397799),(413,1540357529821167768),(430,193522637054021),(443,9445881522749269983391),(451,69518843014570163923894327),(452,9371765743543955488884),(453,11806492703664705544217),(456,1121528813870129336),(460,522474188201074743),(461,1387177408465379364),(463,69827377422389),(478,70126220951332925597876386),(495,2080991),(498,9298185932831976325247),(503,495230422984376448064785121321),(519,70126147164355531113824423),(521,9335174024063387304035),(522,39881505303180303480372750206915559480),(526,4868357729730937695133439380750408),(527,468430992672628774),(531,138551350763584),(576,1080973874617655368),(588,114856808327464831859794012),(595,9445881522749269967041),(596,140204713017537),(597,576522881623359561),(612,1927605518479409205),(613,128658162294893),(616,8449527626198112706716),(624,1053947876122378273),(631,1053967669210669108),(637,576530575050334230),(639,4722929494952252244041),(640,574474002144125901626037043366),(641,4722938470262448005142),(645,819747501359177781),(646,1080990363064180838),(648,819754098428944425),(649,9187523509727941533865),(658,126456723071040),(672,27985420341),(673,1927605518613651509),(677,2596428236965737328271940244815945),(684,594280739175979851533096312884),(735,1044962121304572073),(774,9408924972110560370878),(787,1153058409308037273),(795,3547457),(796,4722938475760140591126),(807,1896080322094448690),(809,288260065180450839),(817,572025879736934473),(830,188421),(831,3449175),(834,576530578204598334),(842,3449141),(848,3449143),(851,3547447),(852,1711438235534524476),(861,1720445434923499585),(867,1121528813937238197),(871,3449161),(875,1121526065091354820),(881,864791196094103609),(883,3514711),(885,3416411),(886,1878065923584966706),(894,3514721),(905,3449191),(906,3481959),(915,210015244697665),(936,68915560935102388437794964),(938,3416445),(945,139654083829872),(956,96718788444595699669458985),(962,2080894),(964,125907638993091),(973,9445881522748263293120),(975,1966192),(978,8560329705973391835302),(996,1139547610291904681),(1104,4612194980714376503337),(1115,1153058409174016169),(1119,292188912105083718936683905074),(1128,1153060609606901948),(1130,1139547610493231287),(1135,3383679),(1139,139101912703165),(1143,1148554809747972277),(1144,11437512784544570728486),(1150,1153058409308233897),(1151,1148554809680863401),(1160,11806492703664235782176),(1167,210015311880247),(1168,3416373),(1171,1711438235534065717),(1187,1080989268317634665),(1192,468430992873955366),(1196,70126220802705891154796680),(1204,209465555779664),(1209,111225898279995991999184969),(1210,1121499673590669476),(1215,210015311880302),(1216,1720445434923458667),(1227,22951682073),(1229,128658297356387),(1230,5152326320066995406403524295639092),(1234,1720444884563640375),(1238,38387564029689900451643430),(1239,1585337445162647625),(1243,188021186420761),(1245,1153061709118554175),(1246,11363716799950966136868),(1253,137454121533602),(1262,1080994218402152605),(1265,576530578875932745),(1266,35667481124732908035522601),(1270,3481969),(1277,9224389965832370176180),(1282,9224412494276874133685),(1286,1148557009912447166),(1288,2535588435190296797479214879514665),(1292,531488534281371698),(1296,1153058409979224233),(1301,1135039063198040173),(1305,15436079223),(1306,17047142519),(1315,193522570338384),(1325,6653432566578965844597690037501956),(1332,4353683833214512447513),(1340,139650863120447),(1348,1148554810351870121),(1350,122606352302232),(1351,869295895300423837),(1352,576529477954830389),(1359,248),(1362,1724943536254369842),(1370,1376296),(1373,38689795655735291723309097),(1384,99135754491495030840434713),(1389,11363716797751741489193),(1405,35062907520951454840463410),(1411,9371756729744946544756),(1413,70377133441077),(1417,99136086640974748669255705),(1418,4722929494951648108597),(1419,9187518980838741270680),(1434,1490998),(1437,2064508),(1438,5192923331761425247986971185774772),(1439,125351037075500),(1450,9445881512852389896375),(1462,22952075337),(1468,4685765759488022167590),(1470,11437260579666835947545),(1487,76773431130070601960316980),(1491,22952271942),(1492,1148554809747972279),(1502,623994323835375601402128957492),(1521,1044961019980849315),(1524,1153058409979240617),(1525,125356406186101),(1530,22952271894),(1535,9445881521097116483766),(1537,1153058409308528824),(1545,93696104703966975753502742),(1550,1711438235534458933),(1554,1121528813735911605),(1555,1026926280371798116),(1560,11437553347727542640678),(1569,15385651971065773834314),(1570,886437609876110615935302811703),(1574,12215287859),(1581,1612349146651205705),(1582,107212988154007),(1585,76775645036653103243755572),(1603,139104932946113),(1613,9408961000904961990831),(1616,1080961229026295973),(1620,1711471770840572020),(1633,1071983720276615337),(1637,75566387153116153976996021),(1638,27917738009),(1641,15436529783),(1642,17047535735),(1644,139654890127489),(1645,1080990367828803655),(1649,14130714902957698392089),(1653,886435798775308937215613927524),(1670,138554572800129),(1674,131954281291901),(1677,138553767395445),(1678,68915892985504563731906708),(1679,76776087731461784570167414),(1681,454917442125602841),(1690,69822679687193),(1692,105565196886077),(1697,131954281291903),(1710,14094366420188609372266),(1721,1540359725622575159),(1731,115461271246285942771671158),(1734,792351145461640695515882455142),(1737,8523251547150365376687),(1739,115461271264321232002080886),(1772,38690312232151390903615541),(1785,3023211),(1787,824257148703932567),(1797,8634103146174741323828),(1798,1080969475765837876),(1800,1026926276814708836),(1810,810731500172943415),(1813,1080990367829262441),(1817,1540357528612962406),(1818,96721445131589912500363336),(1835,8855491123049795526708),(1836,911162558709727165907366060073),(1838,1153058409173934249),(1858,1139547610426122409),(1865,1121528813937238199),(1888,6490866307219403400793224450211900),(1918,114857251058329800143585372),(1921,1153058409308135593),(1930,9187537021625664159913),(1931,1153058409308160169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1866953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc442e98ce30ff1 0x61c09281d5022e 0x1c0018595160e 0xf942d887850642) (w 0xf1c00187850642 0x2c4c418400b8012 0x38d440783190ff2 0x1db4367863700f2)) (q (w 0x1c00186bb0ece 0x26046ae400d8b2a 0x2cec36581ff11be 0x214c2c6838f15a2) (w 0x1ff4425881300ea 0x1654583800d104e 0x1e1419080070006 0x140420782f308ee))) (q (q (w 0x2c23b83fd078e 0x2600180090786 0x24005c3c3007d 0x2146c3400d8006) (w 0x1c3c2832119aa 0x2e00180090016 0x2e7c14a83c31339 0x20b4706800d0f0a)) (q (w 0x2400380030016 0x2c1e1819a8017 0x261e380090006 0x180c005cb0b1675) (w 0x121403b80a6801b 0x5e11f80070006 0xf0c1e3803b0246 0xec00b40318012)))) (q (q (q (w 0x64200bc3c3078e 0x180c59d83d50a82 0x1ffc0d5884a807b 0x1e1466a800700da) (w 0xc400480170786 0xd7435a82c6807f 0x132445f864f0dfa 0x8b4065826707ee)) (q (w 0x212c3c6814d10b6 0x10e2cc81c30ffe 0x14c3738543005d 0xbe2cc838f16da) (w 0x1e3442d81070085 0x169c72e845f005e 0x8fc001803f007a 0xf1c01880090786))) (q (q (w 0x2862017c0070f3e 0x336c20981d50b32 0x286201ec0070006 0x149408b83f7061e) (w 0x397401e86011c22 0x17b46868d150902 0x1c00181c3005e 0xc400480170786)) (q (w 0x209c09a80528013 0x1c418838f1c1a 0xc400488290006 0x3962004c0030786) (w 0x20ac4178e570326 0xf0c0f74017904e 0xc69c80aa805f 0xc60048b350526))))) (q (q (q (q (w 0x2400183210711 0x24077815e807b 0xfdc076810a807f 0x213408b81110442) (w 0x3834300803f1026 0xc3cf8c4d1a1a 0x2cd42cd843b000e 0x45c09040438012)) (q (w 0x11e2cd8813109a 0x1bb438882731889 0x61c40b877f07ee 0xddc28480471576) (w 0x23440b8813d04ca 0x16a401f815f17fe 0x1e7c62685b10c06 0x166c21d80070006))) (q (q (w 0x11e0218009166a 0x1acc00883c91d81 0xf542a081550956 0x2cec5de8d390b1a) (w 0x1e7c21d8043008e 0x48c00380030012 0xf444d7841c8023 0x1e6c1e18b3d128e)) (q (w 0x1bf459d86030b52 0x1e7c35986b90a82 0x4400380030012 0x10c3bc8ab48087) (w 0x1e7c3008b3504ce 0x5a021c0070012 0xe459e84ef07a2 0x2cec30185a90f36)))) (q (q (q (w 0x1e0c415880f0062 0x2cd411286010086 0x1c00180090f3e 0x180c3cd40178022) (w 0x22844f28b3b10a2 0x204c426859d0442 0x313459a8017104e 0x1c00180090f3e)) (q (w 0x26bc76040178022 0x12ec0a286b30dee 0xc0469c83d5006e 0x17b4301840f1676) (w 0x11dc1fe81810a02 0x1e7c008801702f6 0x4600480070006 0x19f400bc2d705e9))) (q (q (w 0x2de431c83110ece 0x28d41908c4d0e4e 0x2cd411280110f0a 0x1c3cf80030012) (w 0x5ec23b83248063 0xc44188559135a 0x313459a8007044a 0x443c280030012)) (q (w 0x30c4087812e8063 0x1d9c20a86a108ee 0x209c409891f0442 0x2cd400380030062) (w 0x2451a8a790642 0xc8a018c0110f0a 0x27b431b877904d2 0x1da43b687831056)))))) (q (q (q (q (q (w 0x45c3cf891f0622 0x28d401e8031030e 0x1c00887850642 0x460018009166a) (w 0xa4c62683c702a5 0xc60018009166a 0xc01883c71c49 0x26b2018c009166a)) (q (w 0x1e7c3b3867d002e 0xc626891f09f6 0xc410f80110262 0x2459a80071a86) (w 0x11843768018802f 0x1dec6c6858f07ee 0x313401f83c71002 0xa4c35a838b0b3a))) (q (q (w 0x4f41bb8509166a 0x2cec2d4860317fe 0x1e7c3008759124e 0x99c00380030012) (w 0x6600b87850062 0x1dec0c483d304b5 0x6402e862709c2 0x6944938b3b0c06)) (q (w 0x98c1c58911057e 0x1ab435a86ef0eb2 0x99c1498011189a 0x180459a8031043e) (w 0x2400b87850f3e 0xa200bc0070006 0x5c1338695002a 0x2459a8031043e)))) (q (q (q (w 0x34342138a90802b 0xe3c00188271676 0x5e00a800710a6 0x26f200cc3c31095) (w 0x119c42681150136 0x12ec4b9855108da 0x14242e385c304ca 0x304c0c5837707a2)) (q (w 0x27b435386f9027a 0x1ba433f8bff1242 0xeec2d486e10dca 0x140c3c2800d002e) (w 0x167441380110262 0x2cd404680030dc6 0xc741e387fd0012 0x1c00a8853071e))) (q (q (w 0xff44fd87a4801b 0x1742df80eb109a 0x43c0088007090a 0xeec37486a71826) (w 0x2cd42ce87fd011a 0x209c00483c70dc6 0x309a001c003002a 0xc427803f18b6)) (q (w 0x4f438a83770a12 0x16a41dd8bff0dca 0x342f683211a1a 0x2cd4046859d000e) (w 0x541e387fd0012 0xe00a8019063a 0x7c43c48317015d 0x32840b0836302ca))))) (q (q (q (q (w 0x27c14781270612 0xff40a384d1140a 0x8f4547839108ee 0x2c5c0408003038e) (w 0xb440748cc2800f 0x46401d8959020a 0xf1c2428f17023e 0x263c28003047a)) (q (w 0xbc4168b1510ed 0x1504094400d87aa 0x198c008c02f1062 0x562f8802f001a) (w 0x18545f481371a3d 0x173459d85f1002a 0x56001823d1466 0x172c2e1801d11cd))) (q (q (w 0xf3c4b983d10976 0x2c1c24b80050f3e 0xf1c2e6802f063a 0x235422f80390c22) (w 0x1da44f687650dd6 0x321c00f8a331b2e 0x376200bc003002a 0x1f24675899b0b1e)) (q (w 0x365c3b38713002e 0x321c63180391466 0xbc18e85cd003e 0xc00a88d508be) (w 0x5600a801f0342 0xe42fa89e3070d 0x7c64383c70f3e 0x5459a802f0006)))) (q (q (q (w 0x17c4342882c802f 0xa6400b8b3b073e 0x560178015166a 0xfbc06e81ad101d) (w 0x150437c8efd135e 0xcec370867f0eaa 0x1e141e3802f063a 0x2cec1ea8003002a)) (q (w 0x6ba00bccd3166a 0x660018ba91512 0x6400684ab0021 0x543c283c7002e) (w 0x3659d83d5005e 0x462fd80110a19 0x1b842a083ef101d 0x6b4017831d16da))) (q (q (w 0x4400c8cd3166a 0xc1e38b3b001a 0x333200bc0150f0a 0x5c41688030a82) (w 0x340088019166a 0x543c283c71676 0x200c6918868801b 0x3cc4cd83c7105a)) (q (w 0x34643806b166a 0x543c280030c16 0x119c0138afa8023 0x266c626879f0022) (w 0x321c079806b0072 0x1e14305800d003e 0x360178003002a 0x463fc859d14d1))))))) (q (q (q (q (q (q (w 0x3cc01c89a50f09 0x1d9c59d801f190e 0xc34f86a10a82 0x1b840f98196802b) (w 0x2842c6854101ba 0x3cc02d8b3b0c1a 0x30c447887850522 0x103c18080370976)) (q (w 0xff4280810f0022 0xaec59a8c4d116e 0x11dc1e38c03043a 0xbc18e800d0006) (w 0x14040878011002a 0x2cd462688b707fa 0xf1c601821d0576 0xc74006800308ee))) (q (q (w 0xaec59a859d005e 0x46001800d08ee 0x15043fc8209136d 0x1d9c3b286a10cfe) (w 0x291a00ac00d123e 0x240a4838f01ea 0x1e1400a8b350c2a 0x17b43088b3b0c16)) (q (w 0xbc18e83c70022 0x34001847707fa 0x68c6f980a28013 0xe4705882f0ff2) (w 0x2cd4004802f063a 0xfe40b689728023 0x321c01c881b097a 0x203c40b838f0016)))) (q (q (q (w 0xc744a380030efe 0x1cda005c009005e 0x16a42534017804a 0x5c13682aa8033) (w 0x6425d89730e62 0xc308802f034e 0xf4c0008a5a802f 0x1cc4367838f0416)) (q (w 0x1a5456d802f12e6 0x6425d89730e62 0x5c40081a7006a 0xc3088009005e) (w 0x30a000c1c30026 0xa7c0ab8a0d089a 0x69c11e801791aa 0x34000882b0022))) (q (q (w 0x24017831d128e 0x321c01c800b078e 0x382c02540018006 0xba008c02f1056) (w 0x130459f401d8a96 0x442c7801d0986 0x42b8800500ce 0x251c0018c870072)) (q (w 0x6004802f063a 0x461ea89690931 0xbc0008b3b071e 0x4459d40018012) (w 0x5c00140118012 0x1bd446f897e802f 0x39c170401d8072 0x8bc32981b0804b))))) (q (q (q (q (w 0x1da44f689731cae 0x14440fe82b30baa 0x741f880090072 0xf1c1c78c870f0a) (w 0x862013c02f0006 0x15c0938d931bee 0x3240138291004a 0x5c3c2801d07e2)) (q (w 0x18441e3800b0a22 0xc1c78011190e 0xbc18e8947001a 0x6000821d0012) (w 0xc744a3819d1669 0x1e7a005c009005e 0x3b40cb40018002 0x1d6434a839b0152))) (q (q (w 0xf1c2a08c1d0dc2 0x132c59a8391043a 0xc23e8e9302b6 0x7c59d8009001a) (w 0x4ec3fc40118002 0x346c1e38011003b 0x11f4749815b166a 0x400f80030012)) (q (w 0xfd45524001801a 0x346c14c80150ba6 0x28d459a8c4d1676 0x23fc0538e850f0a) (w 0xc00083c7090a 0x372000c009001a 0xf1c59d8cd90bf6 0x57405440118002)))) (q (q (q (w 0x2cd437081971ae6 0x452009c50b0026 0xb7c13281db0266 0x2df4609819f0522) (w 0x1ba44f686a70a9e 0xacc4cb808d0dca 0x279440240158b3a 0x167400a87f71002)) (q (w 0x17b400180131242 0x142c017838f166a 0xbc18e8039128e 0x27740058a8d003a) (w 0x10ec0ab80190976 0x42f688fd078e 0x313459a8009001a 0x2e0018011190e))) (q (q (w 0x400581a10f09 0x2cec00b87848017 0xc11e85fb0bea 0x321c5aa8cd88023) (w 0x32009c5ed0006 0x1e7c008c0010022 0x17c43c2400b8016 0x5600f8b3b0002)) (q (w 0xf540cb8a110151 0x1504370826f166a 0x5403d84cb003a 0x3a4c59d821d166a) (w 0x2c00f847d0722 0x17b447e83c70012 0x2e00680030002 0x1e143708c430951)))))) (q (q (q (q (q (w 0x19c00885f5037a 0x7c64381d50072 0x15c40028d1b17d6 0x41e380090016) (w 0xfdc1cc40018006 0x185451081af166a 0xbc00083c70d8e 0x7c59d858b0006)) (q (w 0x16b428c89ba8013 0x23416a86a70406 0x206437086e90452 0x30940048e331006) (w 0x714123800f19a6 0x185451081af166a 0xc00083c70d8e 0x2600f8b3b0b16))) (q (q (w 0x244008143102d 0x30940d78b3519a6 0xf1c30a8a210d8e 0x4123800f005e) (w 0x17c448f40098006 0x2e3c2801f1676 0x107c3c885710089 0x384015810f12a2)) (q (w 0x1bac3b3800b166a 0xcc370867f0eaa 0x2884612853b16da 0x3c01783c70c2a) (w 0x117c00f8b3b048e 0x1e1400180010d8e 0x1d4c654400b8012 0xac06a82a112ea)))) (q (q (q (w 0x2cd413c80e10936 0x20640b18d350be2 0x309429d800b1006 0x2cec1e386151442) (w 0x2466a8785003e 0xc0008247001e 0xc04188ee8013 0xb408e400b8002)) (q (w 0x144a006c0030002 0x1fc59d400f891e 0x243cf843b0016 0x17d44f14011805e) (w 0x1e14004879f005e 0x9f416d40118022 0x5600080030c22 0x2b441e784bf0081))) (q (q (w 0x1bdc36786eb028a 0x14341ea89af0df2 0x200c71588191676 0x10441e3800f002a) (w 0x2443b838f063a 0x440018001005e 0x14341ea84fe802f 0x21a40048877005e)) (q (w 0x3f200cc011002e 0x21d43c28b35097a 0xf1c005800d0072 0x11b400c8b3b190e) (w 0x21dc1c7801710d2 0xbc00180110012 0x132c18086d68017 0x92008c00b0976))))) (q (q (q (q (w 0xa7c64d8c5d0176 0x16bc011860b0226 0x2c5c00680d91a3a 0xf1c0048003048e) (w 0x23f2006c0010016 0x3658b800d020a 0x20466580110041 0x17b43c285af146a)) (q (w 0x2cec4778be3077a 0x11dc1fe8c03000e 0xbc18e800f002a 0x2c1e38003048e) (w 0x3e00480390002 0x28ac3c28a350041 0x17b4308860b1676 0x3c00480390006))) (q (q (w 0x160405f80628023 0xc12380690036 0x5600083c70012 0x28ac1ea80610f3d) (w 0xe44a380151676 0x3c017831d0012 0x40088f030022 0xc007800d0016)) (q (w 0x400583c70076 0x1d8a006c02f063a 0x251c009802100c2 0x1e1478a8009000e) (w 0x2c5c0e389cb0b5a 0xf1c017831d080a 0x2cec1ea80010016 0x3e001800d190e)))) (q (q (q (w 0x243cc813910d9 0x3c54017831d000e 0x400583c7038e 0xc0068c871676) (w 0x1e4407f4011801e 0x441c784cf102e 0x4c6438b3b001e 0xc740018007128e)) (q (w 0x1e1478a8009005e 0x2c5c0e389cb0b5a 0x2c2028001078e 0x404165400f801a) (w 0x2e9c5fa830d0116 0xf7c3c280810012 0x8c20289cb0b5a 0x71c78a80070ea2))) (q (q (w 0x2c5c0018247001a 0xbc18e800f0a12 0x1e000800b078e 0x3441e780050d51) (w 0x19fc3aa86eb0ece 0x4c2ca80070dc2 0x272c2d687850012 0x41e38b17038e)) (q (w 0x2cec1ea800b080a 0x16001800d190e 0x2cec01783d501b5 0xa642e9876b0dfa) (w 0x3464385cd19b2 0x2cd42cb80090006 0x16c0244005800a 0x1e1430580d711fe)))))))) (w 0x24005800d000a 0xc017831d0002 0x153e 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h13 h17 h23 h29 h33 h39 h43 h45 h48 h60 h106 h108 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u108 Z2223 108)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4025,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1344,(R u121 Z2522 121),(R u48 Z3284 48)⟩,⟨⟨(R u106 Z457 106),(R Z4159 u60 60),(R u106 Z457 106),(R u106 Z457 106)⟩,Z1523,Z2680,Z3514⟩,⟨Z886,(R u106 Z1727 106),Z2802,Z3764⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),(R u121 Z2941 121),Z3906⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4046,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1377,Z2567,Z3320⟩,⟨(R Z549 u44 44),Z1569,(R Z2721 u61 61),Z3575⟩,⟨Z935,(R Z1820 u44 44),Z2839,Z3808⟩,⟨Z1174,(R u108 (R u106 Z2144 106) 108),Z3096,Z3935⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4072,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1411,Z2616,Z3375⟩,⟨(R u71 Z729 71),Z1610,Z2756,Z3633⟩,⟨Z973,Z1852,Z2862,Z3839⟩,⟨(R u57 Z1220 57),(R (R u43 (R Z2196 u41 41) 43) u47 47),Z3198,Z3971⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4109,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u29 (R u13 Z1445 13) 29),Z2648,Z3427⟩,⟨(R u65 Z834 65),Z1638,Z2782,Z3718⟩,⟨Z1003,(R u70 Z1940 70),Z2902,Z3880⟩,⟨Z1294,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3251,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1348,(R u121 Z2529 121),Z3295⟩,⟨⟨Z468,Z4163,Z468,Z468⟩,(R Z1529 u93 93),Z2684,Z3531⟩,⟨Z895,(R u106 Z1736 106),Z2806,Z3780⟩,⟨(R u70 Z1102 70),(R u48 Z2022 48),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4051,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1383,Z2573,Z3325⟩,⟨(R Z553 u44 44),(R Z1581 u93 93),Z2730,Z3589⟩,⟨Z945,(R Z1825 u44 44),Z2844,Z3824⟩,⟨(R Z1184 u23 23),(R u106 Z2150 106),(R u121 Z3132 121),Z3940⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4076,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1415,Z2624,Z3382⟩,⟨Z739,Z1614,Z2760,Z3651⟩,⟨Z977,Z1890,Z2878,Z3848⟩,⟨(R u121 Z1251 121),(R u108 Z2269 108),(R Z3209 u122 122),Z3978⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4147,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u29 Z1483 29),Z2654,Z3436⟩,⟨Z856,(R u65 Z1676 65),Z2786,Z3724⟩,⟨Z1037,(R u70 Z1947 70),Z2909,Z3884⟩,⟨Z1301,(R u48 (R (R Z2456 u44 44) u47 47) 48),(R Z3262 u123 123),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4033,Z35,Z35⟩,Z1359,Z2541,Z3303⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1534,Z2690,Z3563⟩,⟨Z907,(R (R Z1769 u33 33) u39 39),Z2817,Z3786⟩,⟨(R u71 Z1146 71),Z2040,(R (R Z2972 u42 42) u60 60),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1392,(R Z2588 u122 122),Z3333⟩,⟨(R u70 Z673 70),(R Z1586 u93 93),Z2748,Z3614⟩,⟨Z951,Z1831,Z2849,Z3828⟩,⟨Z1200,(R u108 (R u106 Z2158 106) 108),Z3158,Z3947⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4097,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1420,Z2633,Z3388⟩,⟨Z771,Z1622,Z2765,Z3656⟩,⟨Z984,(R u6 Z1909 6),Z2883,Z3868⟩,⟨(R Z1263 u93 93),Z2329,(R Z3233 u61 61),Z3982⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4151,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u29 Z1490 29),Z2663,Z3472⟩,⟨(R Z866 u17 17),Z1687,Z2791,Z3739⟩,⟨(R u6 Z1069 6),Z1952,(R u57 Z2916 57),Z3896⟩,⟨Z1312,(R u48 (R (R Z2460 u44 44) u47 47) 48),(R u48 Z3267 48),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4042,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1373 u123 123),Z2563,(R Z3314 u112 112)⟩,⟨Z527,(R u29 Z1547 29),Z2699,Z3569⟩,⟨Z928,(R Z1794 u107 107),Z2834,Z3792⟩,⟨(R u71 Z1153 71),(R Z2062 u112 112),(R u57 (R u43 Z3013 43) 57),Z3931⟩⟩,⟨⟨⟨Z188,Z4064,Z188,Z188⟩,Z1405,(R Z2593 u122 122),Z3341⟩,⟨(R Z682 u77 77),Z1596,Z2752,Z3618⟩,⟨Z960,(R u108 Z1839 108),Z2857,Z3832⟩,⟨Z1210,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),(R Z3182 u61 61),Z3955⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4101,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u29 Z1430 29),(R Z2644 u123 123),Z3415⟩,⟨(R u65 Z826 65),Z1634,Z2771,Z3663⟩,⟨Z999,(R u6 Z1920 6),Z2889,Z3876⟩,⟨Z1290,(R u106 Z2372 106),(R (R Z3237 u47 47) u61 61),Z3986⟩⟩,⟨⟨⟨(R (R (R Z446 u9 9) u14 14) u42 42),(R Z4155 u60 60),(R (R (R Z446 u9 9) u14 14) u42 42),(R (R (R Z446 u9 9) u14 14) u42 42)⟩,Z1518,Z2676,Z3508⟩,⟨Z878,(R (R Z1718 u33 33) u42 42),Z2796,Z3760⟩,⟨Z1079,(R u71 Z1997 71),(R u57 Z2927 57),Z3901⟩,⟨(R Z1320 u122 122),(R u57 Z2493 57),(R u48 Z3274 48),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1345,(R u121 Z2523 121),Z3291⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,Z1525,Z2681,Z3515⟩,⟨Z889,(R u106 Z1730 106),Z2803,Z3775⟩,⟨(R u70 Z1097 70),(R u71 Z2004 71),(R u121 Z2942 121),Z3907⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,Z1378,Z2568,Z3321⟩,⟨(R Z550 u44 44),Z1570,(R Z2722 u61 61),Z3577⟩,⟨Z937,(R Z1821 u44 44),Z2840,Z3817⟩,⟨Z1176,(R u108 (R u106 Z2145 106) 108),(R u108 Z3097 108),Z3937⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4073,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1412,Z2618,Z3376⟩,⟨(R u71 Z730 71),Z1611,Z2757,Z3637⟩,⟨Z974,(R u45 Z1860 45),Z2863,Z3840⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u108 (R u106 Z2263 106) 108),(R Z3205 u122 122),(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4110 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u29 Z1450 29) u61 61),Z2650,Z3432⟩,⟨(R u65 Z835 65),Z1639,Z2783,Z3719⟩,⟨Z1004,(R u70 Z1941 70),Z2906,Z3881⟩,⟨Z1295,(R (R (R Z2431 u107 107) u109 109) u112 112),(R Z3258 u123 123),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1350,(R u121 Z2531 121),Z3297⟩,⟨⟨Z474,Z4164,Z474,Z474⟩,(R Z1530 u93 93),Z2686,Z3545⟩,⟨Z896,Z1742,Z2807,Z3782⟩,⟨(R u70 Z1103 70),Z2023,(R u57 Z2951 57),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1386,Z2577,Z3327⟩,⟨(R u108 Z557 108),(R Z1582 u93 93),Z2735,Z3591⟩,⟨Z947,(R u108 Z1827 108),Z2845,Z3825⟩,⟨(R Z1187 u23 23),(R u106 Z2152 106),(R u121 Z3136 121),Z3941⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4090,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1416,Z2626,Z3384⟩,⟨(R u48 Z758 48),Z1615,Z2761,Z3652⟩,⟨Z979,(R (R Z1900 u69 69) u109 109),Z2880,Z3854⟩,⟨(R u121 Z1252 121),(R (R u108 (R Z2274 u107 107) 108) u112 112),(R Z3210 u122 122),Z3979⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4148,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u29 Z1485 29),Z2657,Z3437⟩,⟨Z858,(R u65 Z1679 65),Z2787,Z3733⟩,⟨Z1043,(R u70 Z1949 70),Z2910,Z3885⟩,⟨Z1303,(R u48 (R (R Z2457 u44 44) u47 47) 48),(R Z3263 u123 123),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4035,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1370 u123 123),Z2560,Z3305⟩,⟨(R Z522 u107 107),(R u29 Z1535 29),Z2691,Z3564⟩,⟨(R (R Z919 u17 17) u23 23),Z1775,(R (R Z2829 u23 23) u39 39),Z3787⟩,⟨(R u71 Z1148 71),Z2049,(R u57 Z3010 57),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4060 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1402,(R Z2589 u122 122),Z3335⟩,⟨(R u70 Z674 70),Z1587,Z2749,Z3615⟩,⟨Z952,(R u108 Z1833 108),Z2850,Z3829⟩,⟨Z1202,(R u106 Z2161 106),(R Z3179 u61 61),Z3949⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4098,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1421,Z2639,Z3390⟩,⟨(R Z787 u112 112),Z1623,Z2766,Z3658⟩,⟨Z988,(R u6 Z1912 6),Z2884,Z3873⟩,⟨Z1269,(R u48 (R u45 Z2331 45) 48),(R (R Z3234 u47 47) u61 61),Z3983⟩⟩,⟨⟨⟨(R Z417 u77 77),Z4152,(R Z417 u77 77),(R Z417 u77 77)⟩,Z1494,Z2666,Z3495⟩,⟨Z873,Z1693,Z2792,Z3756⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R u57 Z2918 57),Z3897⟩,⟨(R Z1317 u122 122),(R u48 (R Z2461 u44 44) 48),Z3268,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4043,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1374 u123 123),Z2564,Z3317⟩,⟨Z528,Z1565,Z2700,Z3570⟩,⟨Z929,(R Z1797 u107 107),Z2836,Z3801⟩,⟨(R u71 Z1155 71),(R Z2063 u112 112),(R u57 Z3014 57),Z3932⟩⟩,⟨⟨⟨Z189,Z4065,Z189,Z189⟩,Z1406,Z2594,Z3351⟩,⟨(R u71 Z717 71),Z1601,Z2753,Z3619⟩,⟨Z964,(R u108 Z1840 108),Z2859,Z3833⟩,⟨Z1212,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47),(R Z3183 u61 61),Z3965⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4106,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u29 (R u13 Z1431 13) 29),(R Z2645 u123 123),Z3417⟩,⟨(R u65 Z828 65),Z1635,Z2776,Z3665⟩,⟨Z1000,(R u6 Z1921 6),Z2892,Z3877⟩,⟨Z1291,(R u106 Z2374 106),Z3239,Z3989⟩⟩,⟨⟨⟨Z450,Z4156,Z450,Z450⟩,Z1519,Z2677,Z3509⟩,⟨Z880,(R u106 Z1721 106),Z2797,Z3761⟩,⟨(R u70 Z1089 70),(R u71 Z1999 71),(R (R u57 (R Z2929 u41 41) 57) u61 61),Z3903⟩,⟨(R Z1321 u122 122),(R u57 Z2499 57),(R u48 Z3278 48),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1346,(R u121 Z2525 121),Z3292⟩,⟨⟨(R u106 Z463 106),Z4161,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1526,Z2682,Z3519⟩,⟨Z892,Z1731,Z2804,Z3776⟩,⟨(R u70 Z1099 70),Z2005,(R u121 Z2943 121),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1380,Z2570,Z3322⟩,⟨(R Z551 u44 44),Z1578,Z2728,Z3578⟩,⟨Z939,(R Z1823 u44 44),Z2841,Z3820⟩,⟨Z1178,(R u108 (R u106 Z2147 106) 108),(R u108 Z3098 108),Z3938⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R Z4074 u60 60),(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,Z1413,Z2619,Z3378⟩,⟨(R u71 Z732 71),Z1612,Z2758,Z3641⟩,⟨Z975,(R (R (R Z1875 u5 5) u33 33) u39 39),Z2868,Z3841⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u108 (R u106 Z2264 106) 108),(R Z3206 u122 122),Z3975⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4111,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1481,Z2651,Z3433⟩,⟨Z840,(R u65 Z1670 65),Z2784,Z3721⟩,⟨(R u29 Z1013 29),(R u70 Z1944 70),Z2907,Z3882⟩,⟨Z1297,(R u48 Z2449 48),(R Z3259 u123 123),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4031,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1353,(R u121 Z2532 121),Z3299⟩,⟨⟨(R u43 Z484 43),(R Z4165 u60 60),(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1531 u93 93),Z2687,Z3546⟩,⟨Z897,Z1746,Z2808,Z3783⟩,⟨(R u71 Z1142 71),(R u48 Z2025 48),(R u57 Z2953 57),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4057,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1387,Z2580,Z3328⟩,⟨(R u108 Z562 108),(R Z1583 u93 93),Z2742,Z3593⟩,⟨Z949,Z1828,Z2846,Z3826⟩,⟨Z1196,(R u108 (R u106 Z2154 106) 108),(R u121 Z3142 121),Z3943⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4095,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1417,Z2627,Z3385⟩,⟨(R (R Z760 u14 14) u15 15),Z1617,Z2762,Z3653⟩,⟨Z981,(R (R Z1902 u69 69) u109 109),Z2881,Z3861⟩,⟨(R u121 Z1257 121),(R u45 (R u13 Z2285 13) 45),Z3211,Z3980⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4149,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u29 Z1486 29),Z2659,Z3439⟩,⟨Z860,(R u65 Z1681 65),Z2788,Z3735⟩,⟨(R (R Z1051 u69 69) u93 93),(R u70 Z1950 70),Z2911,Z3886⟩,⟨Z1306,(R u48 (R (R Z2458 u44 44) u47 47) 48),Z3264,(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4036,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1371 u123 123),Z2561,Z3308⟩,⟨(R Z524 u107 107),(R u29 Z1538 29),Z2693,Z3566⟩,⟨(R (R Z921 u17 17) u23 23),Z1778,(R (R Z2831 u23 23) u39 39),Z3789⟩,⟨(R u71 Z1150 71),(R Z2059 u112 112),(R u57 (R u43 Z3011 43) 57),Z3928⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,Z1403,(R Z2591 u122 122),Z3337⟩,⟨(R u70 Z676 70),Z1590,Z2750,Z3616⟩,⟨Z957,(R u108 Z1834 108),Z2855,Z3830⟩,⟨Z1204,(R (R u106 Z2168 106) u122 122),(R Z3180 u61 61),Z3950⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4099 u60 60),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1422,(R Z2641 u123 123),Z3412⟩,⟨(R u65 Z821 65),Z1624,Z2768,Z3660⟩,⟨Z990,(R u6 Z1915 6),Z2885,Z3874⟩,⟨Z1287,(R u48 (R u45 Z2332 45) 48),(R (R Z3235 u47 47) u61 61),Z3984⟩⟩,⟨⟨⟨Z421,Z4153,Z421,Z421⟩,Z1496,Z2674,Z3500⟩,⟨Z875,Z1705,Z2793,Z3758⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R u57 Z2920 57),Z3899⟩,⟨(R Z1318 u122 122),Z2488,(R u48 Z3272 48),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4044,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1375,Z2565,Z3318⟩,⟨Z533,Z1566,Z2703,Z3572⟩,⟨Z931,Z1799,Z2837,Z3803⟩,⟨(R u71 Z1156 71),(R u121 (R u106 Z2098 106) 121),(R u57 (R u43 Z3015 43) 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4070,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1408,Z2613,Z3372⟩,⟨(R u71 Z720 71),Z1608,Z2754,Z3620⟩,⟨Z970,(R u108 Z1842 108),Z2860,Z3835⟩,⟨Z1213,(R (R u43 (R Z2194 u41 41) 43) u44 44),Z3188,Z3967⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4107,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u29 (R u13 Z1434 13) 29),(R Z2646 u123 123),Z3422⟩,⟨(R u65 Z830 65),Z1636,Z2780,Z3670⟩,⟨Z1001,(R u6 Z1923 6),Z2894,Z3878⟩,⟨Z1292,(R (R Z2379 u109 109) u112 112),Z3241,Z3991⟩⟩,⟨⟨⟨Z453,Z4157,Z453,Z453⟩,Z1520,Z2678,Z3510⟩,⟨Z882,Z1722,Z2800,Z3762⟩,⟨(R u70 Z1091 70),(R u71 Z2000 71),(R u121 Z2939 121),Z3904⟩,⟨Z1322,(R u121 Z2516 121),Z3279,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1347,(R u121 Z2528 121),Z3294⟩,⟨⟨(R u106 Z466 106),(R Z4162 u60 60),(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1528 u93 93),Z2683,Z3521⟩,⟨Z894,(R u106 Z1733 106),Z2805,Z3778⟩,⟨(R u70 Z1100 70),Z2011,(R u121 Z2944 121),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4050,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1381,Z2571,Z3323⟩,⟨(R Z552 u44 44),Z1579,Z2729,Z3579⟩,⟨Z942,(R Z1824 u44 44),Z2843,Z3823⟩,⟨Z1181,(R u106 Z2148 106),(R (R Z3100 u122 122) u123 123),Z3939⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4075,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1414,Z2620,Z3380⟩,⟨(R Z735 u77 77),Z1613,Z2759,Z3645⟩,⟨Z976,Z1879,Z2875,Z3847⟩,⟨(R u121 Z1246 121),(R u108 (R u106 Z2265 106) 108),(R Z3207 u122 122),Z3977⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4112,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u29 Z1482 29),Z2653,Z3434⟩,⟨Z845,(R u65 Z1673 65),Z2785,Z3722⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R u70 Z1946 70),Z2908,Z3883⟩,⟨Z1298,(R u48 Z2451 48),(R Z3260 u123 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1356,Z2537,Z3301⟩,⟨⟨(R (R Z495 u9 9) u15 15),(R Z4166 u60 60),(R (R Z495 u9 9) u15 15),(R (R Z495 u9 9) u15 15)⟩,(R Z1532 u93 93),Z2688,Z3547⟩,⟨Z898,(R u43 Z1754 43),Z2811,Z3784⟩,⟨(R u71 Z1144 71),(R u48 Z2028 48),(R u57 Z2955 57),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1389,Z2586,Z3331⟩,⟨(R u70 Z670 70),(R Z1584 u93 93),Z2747,Z3613⟩,⟨Z950,(R u108 Z1830 108),Z2847,Z3827⟩,⟨Z1198,(R u108 (R u106 Z2156 106) 108),(R (R Z3155 u93 93) u109 109),Z3945⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z4096,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1419,Z2630,Z3386⟩,⟨Z768,Z1619,Z2764,Z3654⟩,⟨Z982,Z1905,Z2882,Z3866⟩,⟨(R u121 Z1258 121),(R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61),(R (R Z3232 u47 47) u61 61),Z3981⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4150 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1488 29),Z2660,Z3469⟩,⟨Z863,(R u65 Z1684 65),Z2790,Z3737⟩,⟨Z1057,(R u70 Z1951 70),(R u57 Z2914 57),Z3895⟩,⟨Z1307,(R u48 (R Z2459 u47 47) 48),Z3266,(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4041,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1372 u123 123),Z2562,(R Z3311 u112 112)⟩,⟨(R Z525 u107 107),Z1541,Z2696,Z3568⟩,⟨(R (R Z924 u17 17) u23 23),Z1784,Z2833,Z3791⟩,⟨(R u71 Z1152 71),(R Z2061 u112 112),(R u57 Z3012 57),Z3929⟩⟩,⟨⟨⟨Z164,Z4062,Z164,Z164⟩,Z1404,(R Z2592 u122 122),Z3339⟩,⟨(R u70 Z679 70),Z1595,Z2751,Z3617⟩,⟨Z958,(R u108 Z1836 108),Z2856,Z3831⟩,⟨Z1207,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47),(R Z3181 u61 61),Z3953⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4100,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1426,(R Z2642 u123 123),Z3413⟩,⟨(R u65 Z824 65),Z1628,Z2770,Z3661⟩,⟨Z998,(R u6 Z1918 6),Z2887,Z3875⟩,⟨Z1289,(R u48 Z2343 48),(R Z3236 u47 47),Z3985⟩⟩,⟨⟨⟨(R (R (R Z443 u9 9) u14 14) u42 42),Z4154,(R (R (R Z443 u9 9) u14 14) u42 42),(R (R (R Z443 u9 9) u14 14) u42 42)⟩,Z1499,Z2675,Z3501⟩,⟨Z876,(R (R Z1715 u33 33) u42 42),Z2794,Z3759⟩,⟨(R u6 Z1077 6),(R u71 Z1994 71),(R u57 Z2922 57),Z3900⟩,⟨(R Z1319 u122 122),(R u57 Z2490 57),Z3273,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4045 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1376,Z2566,Z3319⟩,⟨Z548,Z1567,Z2712,Z3574⟩,⟨Z933,Z1800,Z2838,Z3805⟩,⟨Z1163,(R u121 (R u106 Z2100 106) 121),(R u108 Z3095 108),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4071,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1410,Z2615,Z3373⟩,⟨(R u71 Z721 71),Z1609,Z2755,Z3632⟩,⟨Z972,Z1848,Z2861,Z3837⟩,⟨Z1216,(R (R (R u43 Z2195 43) u44 44) u47 47),Z3193,Z3969⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,(R u29 (R u13 Z1436 13) 29),Z2647,Z3424⟩,⟨(R u65 Z832 65),Z1637,Z2781,Z3716⟩,⟨Z1002,(R u70 Z1938 70),Z2898,Z3879⟩,⟨Z1293,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3245,Z3992⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4158,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1522,Z2679,Z3512⟩,⟨Z884,(R u106 Z1724 106),Z2801,Z3763⟩,⟨(R u70 Z1093 70),(R u71 Z2002 71),(R u121 Z2940 121),Z3905⟩,⟨Z1339,(R u121 Z2519 121),(R u48 Z3280 48),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
