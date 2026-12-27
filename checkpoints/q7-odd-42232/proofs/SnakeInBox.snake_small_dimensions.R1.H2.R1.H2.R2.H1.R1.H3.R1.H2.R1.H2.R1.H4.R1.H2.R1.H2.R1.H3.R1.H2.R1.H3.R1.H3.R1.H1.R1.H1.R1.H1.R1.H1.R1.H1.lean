import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1471775 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 139650191573046) (lf 17314136068) (lf 17314136068)) (lf 136902151184567) (lf 123710025212121) (lf 3162407)) (node (node (lf 99516339626131) (lf 16913465468) (lf 99516339626131) (lf 99516339626131)) (lf 869299194036617376) (lf 61030211084363) (lf 3318163)) (node (lf 10773348923201055662084) (lf 5436448837) (lf 140203773452463) (lf 11274616837)) (node (lf 12819226791) (lf 999917878962176198) (lf 139104060407996) (lf 14362001425))) (node (node (node (lf 1613957) (lf 126457259802696) (lf 1613957) (lf 1613957)) (lf 4094074925) (lf 15772459235) (lf 3522869)) (node (lf 7896026202252887867526) (lf 11953940561512800755716) (lf 68727060930667) (lf 3424615)) (node (lf 127005875314855) (lf 14966989007) (lf 132507192107217) (lf 15435874309)) (node (lf 8855301943827363070096) (lf 136904298930377) (lf 70927023743073) (lf 1245268))) (node (node (node (lf 630801) (lf 125358687682646) (lf 630801) (lf 630801)) (lf 1135012671898615964) (lf 130307497435301) (lf 3506497)) (node (lf 14832345237) (lf 127008023109831) (lf 139104396091627) (lf 3359091)) (node (lf 101716168335525) (lf 132506252353743) (lf 2056371) (lf 12080701492)) (node (lf 103916265447603) (lf 68725987057741) (lf 3416479) (lf 123156577386536))) (node (node (node (lf 270353) (lf 131956697071716) (lf 270353) (lf 270353)) (lf 1144019871287656606) (lf 130857387704518) (lf 3342673)) (node (lf 7084274890716363292816) (lf 119311039013061) (lf 1957999) (lf 3539325)) (node (lf 7315365933) (lf 12544200349672429731860) (lf 17114833147) (lf 15704580202)) (node (lf 105015777091735) (lf 140202833862815) (lf 3260687) (lf 128654940913716)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 136902151184565) (lf 123709622460577) (lf 3424553)) (node (lf 810733704834072708) (lf 14161584323) (lf 13355938164705535475786) (lf 3473761)) (node (lf 125906229502117) (lf 14027432139) (lf 9372026984762365821102) (lf 12214255621)) (node (lf 1450033) (lf 999917328870719638) (lf 14093889002893308837950) (lf 15435874321))) (node (node (node (lf 319495) (lf 138551887888456) (lf 319495) (lf 319495)) (lf 68723839311925) (lf 15504007363) (lf 3473719)) (node (lf 119309428007063) (lf 1026932878448541828) (lf 59930565189709) (lf 3441003)) (node (lf 127005875364007) (lf 16040714443) (lf 132507124990128) (lf 2031621)) (node (lf 450611) (lf 6376104019) (lf 70926889525313) (lf 15436284006))) (node (node (node (lf 1679533) (lf 16644751446) (lf 1679533) (lf 1679533)) (lf 8523358271) (lf 1062975421309026468) (lf 3342661)) (node (lf 14966595743) (lf 1646665) (lf 139104127639757) (lf 3506547)) (node (lf 828759099802173576) (lf 8855378520966094717072) (lf 137454121795762) (lf 13422362631)) (node (lf 101716973625493) (lf 138553499295948) (lf 3547567) (lf 131952670539816))) (node (node (node (lf 1319057) (lf 128658296356966) (lf 1319057) (lf 1319057)) (lf 96718788228421268288241712) (lf 1071983720075411622) (lf 3473749)) (node (lf 11208532131) (lf 972888033719779464) (lf 69826438324327) (lf 3441023)) (node (lf 11879686309) (lf 52232641372183) (lf 2072701) (lf 16912449543)) (node (lf 828762948696850582) (lf 1008928926440472734) (lf 3326229) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 131954281152576) (lf 1089541) (lf 1089541)) (lf 136902151184537) (lf 1013431976446263456) (lf 3309867)) (node (lf 118207768879251) (lf 15235342531) (lf 9224444023324234498250) (lf 3375461)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 62129856946257) (lf 13422862408)) (node (lf 62126769446953) (lf 53332287348809) (lf 140204511707358) (lf 2031761))) (node (node (node (lf 1368199) (lf 15301640276) (lf 1368199) (lf 1368199)) (lf 139101174472885) (lf 8634112179769926238370) (lf 3359035)) (node (lf 7969822190145161576596) (lf 118210990497987) (lf 68727060930661) (lf 3285391)) (node (lf 8486322024707295297670) (lf 8781650092566125297862) (lf 132506990543024) (lf 139271)) (node (lf 12282388643) (lf 1558297154291384394) (lf 3187075) (lf 16912679036))) (node (node (node (lf 1433735) (lf 126458870415456) (lf 1433735) (lf 1433735)) (lf 106115691372703) (lf 61029942616103) (lf 3408201)) (node (lf 999903581619609750) (lf 99135754527527676485877828) (lf 132507057823917) (lf 3187075)) (node (lf 163834346438699) (lf 696403) (lf 7986798679) (lf 14362001415)) (node (lf 846776247694688404) (lf 6510338135) (lf 3195149) (lf 100067638165556))) (node (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 96718788228420168508112928) (lf 62129454243913) (lf 3408215)) (node (lf 12013854883) (lf 7181279307) (lf 132507192058063) (lf 57349)) (node (lf 15906218149) (lf 103367511405016791359471638) (lf 14020102025498287898684) (lf 11275477032)) (node (lf 35737953558581) (lf 70925010329693) (lf 3277079) (lf 117659958689846)))) (node (node (node (node (lf 565253) (lf 13422461000) (lf 565253) (lf 565253)) (lf 1548349) (lf 7181475939) (lf 3391797)) (node (lf 118209782145171) (lf 46734412161093) (lf 9224435015574619766954) (lf 3506533)) (node (lf 1324114368224616454) (lf 15906480325) (lf 111225344864161882050265136) (lf 15033171973)) (node (lf 132504104607913) (lf 123709622509721) (lf 1148555359906676926) (lf 12080840756))) (node (node (node (lf 6198790635083801870468) (lf 2031700) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 139100905971869) (lf 13134568226422340206628) (lf 3375425)) (node (lf 10805813397) (lf 127008023060679) (lf 68726792429645) (lf 3457393)) (node (lf 89464347790445215167578120) (lf 62128917192781) (lf 811059) (lf 1245319)) (node (lf 11363464596172608782372) (lf 8389369941) (lf 3252619) (lf 105564391079976))) (node (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 140200551833775) (lf 108203214782563847118569510) (lf 3195211)) (node (lf 106113677893785) (lf 99135754527527676485861384) (lf 139104127590573) (lf 3416479)) (node (lf 3020251173) (lf 117661905731730) (lf 2039992) (lf 15301927012)) (node (lf 93696104730989123407855638) (lf 123710025162959) (lf 3326221) (lf 117659824472116))) (node (node (node (lf 1220629) (lf 139653681234026) (lf 1220629) (lf 1220629)) (lf 106115557171377) (lf 62129454227497) (lf 3539287)) (node (lf 1351717) (lf 128656552321218) (lf 140203773485287) (lf 1187845)) (node (lf 16040468655) (lf 122610110881991) (lf 139104127525053) (lf 12885426193)) (node (lf 1405158271937331240) (lf 106390194929471084095537184) (lf 3277089) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 109964048269376) (lf 1204359) (lf 1204359)) (lf 136901614297257) (lf 123710025179345) (lf 3227943)) (node (node (lf 99516339658901) (lf 17047683198) (lf 99516339658901) (lf 99516339658901)) (lf 869298094524989600) (lf 59930565173323) (lf 3375457)) (node (lf 125905424130211) (lf 6241787981) (lf 9372026984762366017742) (lf 11275378728)) (node (lf 16040452263) (lf 999917878962176150) (lf 2089087) (lf 15033171985))) (node (node (node (lf 1105927) (lf 128656283091016) (lf 1105927) (lf 1105927)) (lf 8389107765) (lf 15369789635) (lf 3359031)) (node (lf 7896026205551422750854) (lf 125907571876035) (lf 62129722712141) (lf 3457383)) (node (lf 100617059360931) (lf 16040730831) (lf 132507192107185) (lf 15436128358)) (node (lf 1466419) (lf 136904298930329) (lf 70927023743041) (lf 14362542166))) (node (node (node (lf 1207006484530069508) (lf 126458199326806) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 1135011022027194524) (lf 129757741859012) (lf 3522881)) (node (lf 14832607389) (lf 7896134315035445444742) (lf 139104127639781) (lf 3391859)) (node (lf 101716705222821) (lf 132506252353741) (lf 1859795) (lf 12214255623)) (node (lf 101716973740197) (lf 68725718556749) (lf 3449251) (lf 125355600674856))) (node (node (node (lf 401425) (lf 16644866148) (lf 401425) (lf 401425)) (lf 1144019320927797406) (lf 130857387704486) (lf 3375445)) (node (lf 8265006124671624773776) (lf 119310502109321) (lf 62129856929895) (lf 3359103)) (node (lf 90673421238059478307651620) (lf 12544182333624451366932) (lf 16980599019) (lf 16107044871)) (node (lf 101717107859607) (lf 140202699579599) (lf 3326223) (lf 131953475846196)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 136901614280873) (lf 1013431976714764496) (lf 3506473)) (node (lf 1237015) (lf 15235326147) (lf 13355938164705535475754) (lf 3490145)) (node (lf 6641602578041397330052) (lf 13758980293) (lf 9372026984762097385646) (lf 12214902838)) (node (lf 35737416605737) (lf 1777753) (lf 14093889002892771967038) (lf 15704342545))) (node (node (node (lf 581639) (lf 139651399532616) (lf 581639) (lf 581639)) (lf 68723839311917) (lf 15504007331) (lf 3506487)) (node (lf 119309428007061) (lf 1630279) (lf 59930565189677) (lf 3457387)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 1085498367919390896) (lf 2031749)) (node (lf 12282405043) (lf 778333) (lf 70926889394241) (lf 15704719466))) (node (node (node (lf 918828892453732484) (lf 138552827412566) (lf 918828892453732484) (lf 918828892453732484)) (lf 69823350956087) (lf 129757741613220) (lf 3227975)) (node (lf 12819095703) (lf 44535120453701) (lf 139104127639725) (lf 3539315)) (node (lf 828759099802157192) (lf 8855446076609906966672) (lf 8523800679) (lf 13422878792)) (node (lf 846777897163571364) (lf 123160135041180) (lf 3383707) (lf 16644374568))) (node (node (node (lf 1450129) (lf 131956831289446) (lf 1450129) (lf 1450129)) (lf 96718788228421268288241696) (lf 62129454243941) (lf 3490133)) (node (lf 11476967587) (lf 972891882211819656) (lf 132507192090855) (lf 3473791)) (node (lf 12685025453) (lf 103367511432038939215151174) (lf 1711438235534458972) (lf 17046683655)) (node (lf 855785096552431766) (lf 1144037465621446814) (lf 3162391) (lf 105565330604086)))) (node (node (node (node (lf 73733) (lf 16644571200) (lf 73733) (lf 73733)) (lf 136901614182553) (lf 1013430876934635680) (lf 3457325)) (node (lf 118209782161559) (lf 14161633475) (lf 9224444023324234498218) (lf 3391845)) (node (lf 8412526040113757855876) (lf 14832771277) (lf 62129856913489) (lf 688133)) (node (lf 132503030849705) (lf 53332287332425) (lf 140204511707326) (lf 16912449553))) (node (node (node (lf 1630343) (lf 15435874388) (lf 1630343) (lf 1630343)) (lf 139101174472877) (lf 1876069) (lf 3391803)) (node (lf 7969822186296669536392) (lf 127007083520195) (lf 62129722662989) (lf 3375473)) (node (lf 1384489) (lf 1712209) (lf 974947) (lf 1187847)) (node (lf 12282388627) (lf 1810525) (lf 3195139) (lf 17046896766))) (node (node (node (lf 1695879) (lf 128657893703776) (lf 1695879) (lf 1695879)) (lf 140200686117047) (lf 108203214782563847118798918) (lf 3424585)) (node (lf 158333969637392) (lf 99135754491495030974873608) (lf 139104396091597) (lf 3219847)) (node (lf 95669055742114) (lf 712787) (lf 7986798647) (lf 15033171975)) (node (lf 846777897163456660) (lf 8523620447) (lf 3244301) (lf 105565196386356))) (node (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (lf 106115691421881) (lf 62129454243881) (lf 3424599)) (node (lf 15235080355) (lf 181426532745291) (lf 132507192058031) (lf 1105925)) (node (lf 15906349229) (lf 103367511432038389123694614) (lf 1711436585126035516) (lf 12080021521)) (node (lf 31339772813353) (lf 53332287299617) (lf 3293463) (lf 123157516910646)))) (node (node (node (node (lf 1122437) (lf 117661166649416) (lf 1122437) (lf 1122437)) (lf 4362575925) (lf 7181492323) (lf 3424565)) (node (lf 118209782210711) (lf 55530505183301) (lf 9224444022773874507946) (lf 3539301)) (node (lf 100616656707747) (lf 15906611405) (lf 111225898279995991998988336) (lf 15033475168)) (node (lf 7084346957107568115856) (lf 136903762043081) (lf 70927023841393) (lf 12215058486))) (node (node (node (lf 7379382255801213173892) (lf 16912449620) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 864795044384964764) (lf 13134550210374361710628) (lf 3408193)) (node (lf 12684894365) (lf 118211393151171) (lf 68726792429613) (lf 3482023)) (node (lf 89464347826477860678582280) (lf 62128917192777) (lf 1666396739890462770) (lf 11274616839)) (node (lf 11363464596172608782356) (lf 8389369933) (lf 3260675) (lf 109962437656616))) (node (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 140200551833759) (lf 108203214782563297027211302) (lf 3244363)) (node (lf 123705863938201) (lf 114912455614661) (lf 8855504637150434525356) (lf 3441021)) (node (lf 7315234859) (lf 51132995624981) (lf 16711876792) (lf 15435874311)) (node (lf 93696104703966975552176150) (lf 140202833862871) (lf 3162383) (lf 123157382692916))) (node (node (node (lf 151736094466052) (lf 16644964464) (lf 151736094466052) (lf 151736094466052)) (lf 869299194305118384) (lf 57731139051561) (lf 3359067)) (node (lf 29140078370853) (lf 5436448843) (lf 140203773485263) (lf 1089553)) (node (lf 11745452199) (lf 119311441649815) (lf 139105000063196) (lf 13422362641)) (node (lf 101717107974297) (lf 106390194929471084095471648) (lf 3293473) (lf 131953610063926))))) (node (node (node (node (node (lf 1335431) (lf 12885590080) (lf 1335431) (lf 1335431)) (lf 136901614297241) (lf 123710025179297) (lf 3309863)) (node (node (lf 702645114753925252) (lf 139654889193596) (lf 702645114753925252) (lf 702645114753925252)) (lf 13356277955) (lf 59930565173291) (lf 3408225)) (node (lf 125906229436579) (lf 6241755205) (lf 9372026984762366017710) (lf 12080021509)) (node (lf 16040583343) (lf 972895731106496662) (lf 14093889002893308969054) (lf 15033573472))) (node (node (node (lf 73735) (lf 131954818023496) (lf 73735) (lf 73735)) (lf 8389107757) (lf 15369789603) (lf 3408183)) (node (lf 101715094462601) (lf 125907840344261) (lf 62129722712109) (lf 3506535)) (node (lf 127005338427555) (lf 13893198023) (lf 132507057660081) (lf 15704342533)) (node (lf 3691421747) (lf 136903761928345) (lf 70927023611969) (lf 15033630816))) (node (node (node (lf 1417373) (lf 128657222615126) (lf 1417373) (lf 1417373)) (lf 1564735) (lf 129757741858980) (lf 3547567)) (node (lf 990895282853224596) (lf 8486430125394151096454) (lf 130307900350669) (lf 3424627)) (node (lf 792726454291169416) (lf 132506252353737) (lf 1859763) (lf 12214919222)) (node (lf 103916265447589) (lf 139103322218701) (lf 3482023) (lf 126455112319016))) (node (node (node (lf 663569) (lf 138553766936676) (lf 663569) (lf 663569)) (lf 1581121) (lf 127008761233574) (lf 3391829)) (node (lf 8265006124671624741008) (lf 972891882211819716) (lf 69826572574827) (lf 3383707)) (node (lf 11611234469) (lf 12544200348022960848916) (lf 17114816747) (lf 2031623)) (node (lf 855785096552530086) (lf 140202699579551) (lf 3178773) (lf 16644472884)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 136901614280857) (lf 1013431976714764448) (lf 3522857)) (node (lf 152835740327942) (lf 13624729795) (lf 131407546245323) (lf 3514795)) (node (lf 8412490009117514285188) (lf 14832738507) (lf 9372022478413690945710) (lf 12885426181)) (node (lf 62125695672361) (lf 53332287348821) (lf 14093884494345342271550) (lf 16107044881))) (node (node (node (lf 1122439) (lf 14362001492) (lf 1122439) (lf 1122439)) (lf 106115557138605) (lf 15772442819) (lf 3522871)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 68726792478797) (lf 3309933)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 1085498367919390896) (lf 16912449541)) (node (lf 12148170915) (lf 761939) (lf 70926084087873) (lf 16107372656))) (node (node (node (lf 18119524358) (lf 139652339056726) (lf 18119524358) (lf 18119524358)) (lf 8523341879) (lf 1892455) (lf 3342663)) (node (lf 14966579351) (lf 57729259987013) (lf 139104396091621) (lf 3252619)) (node (lf 1400875) (lf 1728595) (lf 8523800663) (lf 688135)) (node (lf 846777897163571348) (lf 138553499295900) (lf 3227913) (lf 138549740404776))) (node (node (node (lf 1712273) (lf 16644882534) (lf 1712273) (lf 1712273)) (lf 96718788228421268288176160) (lf 57731273498697) (lf 3539285)) (node (lf 15235063971) (lf 972891882211803272) (lf 140203907735787) (lf 3506559)) (node (lf 15906250925) (lf 103366625961301253300994070) (lf 1711438235534458940) (lf 1245201)) (node (lf 855784546461073558) (lf 1144037465621381278) (lf 3211543) (lf 109963377180726)))) (node (node (node (node (lf 172037) (lf 138551351017536) (lf 172037) (lf 172037)) (lf 7084382990303170461848) (lf 1859683) (lf 3522861)) (node (lf 100615985488019) (lf 8338874188302428700867) (lf 8781713157805590528170) (lf 3424613)) (node (lf 1368103) (lf 15906513101) (lf 111225898279995991999184976) (lf 1089620)) (node (lf 132504104607919) (lf 123709622509769) (lf 140204511576254) (lf 17046683665))) (node (node (node (lf 9740061023700435124228) (lf 15704342612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 139101174472861) (lf 55531981545509) (lf 3440955)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 68727060930637) (lf 3408241)) (node (lf 26940786663461) (lf 53331750395977) (lf 974899) (lf 1105937)) (node (lf 819754100241744018) (lf 6510321749) (lf 3219847) (lf 98967321215016))) (node (node (node (lf 1433759) (lf 131956428636256) (lf 1433759) (lf 1433759)) (lf 140200686117039) (lf 108203214782563847118798886) (lf 3457353)) (node (lf 158336117121040) (lf 99135754527523827993837576) (lf 139104396091565) (lf 3375485)) (node (lf 128654538801323) (lf 14430134467) (lf 7986667575) (lf 15033491552)) (node (lf 1499191) (lf 69825498701911) (lf 3260685) (lf 109963242962996))) (node (node (node (lf 14161207443) (lf 16644915306) (lf 14161207443) (lf 14161207443)) (lf 106115691421873) (lf 57731273269289) (lf 3473751)) (node (lf 12013887651) (lf 113263389532354) (lf 140203907735759) (lf 1089543)) (node (lf 11879702695) (lf 122610110882003) (lf 14020102025498287898684) (lf 12214255633)) (node (lf 35737953558569) (lf 106390194929471084095537232) (lf 3326231) (lf 125356540198966)))) (node (node (node (node (lf 1220741) (lf 123158724870216) (lf 1220741) (lf 1220741)) (lf 4362575917) (lf 1594332549051351139) (lf 3473717)) (node (lf 6715326495144419672198) (lf 55531042054213) (lf 1941613) (lf 3359079)) (node (lf 127004935774371) (lf 14027448523) (lf 111225898279995991730552880) (lf 15301640197)) (node (lf 8855234388183685070992) (lf 119311441666201) (lf 70927023841377) (lf 12886147136))) (node (node (node (lf 7379454313395251101828) (lf 17046683732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1135012671898681516) (lf 13134568224772871192612) (lf 3440961)) (node (lf 14832378013) (lf 127007486173379) (lf 110016382146554406048989228) (lf 3506545)) (node (lf 89464347826477860678565896) (lf 12396716473473078755344) (lf 2056419) (lf 11275395112)) (node (lf 11363446580124630417428) (lf 53332555767885) (lf 3326211) (lf 11274977320))) (node (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 864796144030826654) (lf 131407143526599) (lf 3260747)) (node (lf 123708011454621) (lf 119310502125765) (lf 9298240007368015970476) (lf 3473789)) (node (lf 3288703013) (lf 46734814781461) (lf 16711876792) (lf 15436144742)) (node (lf 101717107957927) (lf 123710025162911) (lf 3211535) (lf 125356405981236))) (node (node (node (lf 151738241949700) (lf 138554572243056) (lf 151738241949700) (lf 151738241949700)) (lf 869299194305118368) (lf 62129453998121) (lf 3391835)) (node (lf 55528357437477) (lf 5167996997) (lf 140203773485231) (lf 1245189)) (node (lf 12819226795) (lf 122609976631447) (lf 139105000063164) (lf 688145)) (node (lf 136901614297269) (lf 106390194929471083827036192) (lf 3178789) (lf 16644489270))))) (node (node (node (node (node (lf 1597575) (lf 117660629778496) (lf 1597575) (lf 1597575)) (lf 106115288703129) (lf 123709890961617) (lf 3408169)) (node (lf 810731505810817156) (lf 13624713411) (lf 61030076801099) (lf 3440993)) (node (lf 125906229469349) (lf 7315628109) (lf 8855513644349823500462) (lf 12080685108)) (node (lf 8781505959783715651750) (lf 999917878962077846) (lf 14093889002893308969022) (lf 15301640209))) (node (node (node (lf 188423) (lf 16644636744) (lf 188423) (lf 188423)) (lf 35738221977645) (lf 15772475619) (lf 3424567)) (node (lf 119307280507017) (lf 918844288368394372) (lf 68726792478821) (lf 3359083)) (node (lf 127005875298467) (lf 14966972619) (lf 132507124990160) (lf 16107044869)) (node (lf 434227) (lf 1008925627905540248) (lf 70926889525345) (lf 15302066276))) (node (node (node (lf 1679517) (lf 131955757547606) (lf 1679517) (lf 1679517)) (lf 4362592311) (lf 125909249589412) (lf 3178821)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 130307900350637) (lf 3473779)) (node (lf 828755251310133384) (lf 8265082710607389065360) (lf 1728691) (lf 12885426183)) (node (lf 103916265447573) (lf 139103322218653) (lf 3514795) (lf 128654135607336))) (node (node (node (lf 1187977) (lf 139653278580836) (lf 1187977) (lf 1187977)) (lf 96716463925156082222497824) (lf 130857387475110) (lf 3424597)) (node (lf 8265006124671490523280) (lf 936859236700815496) (lf 69826572574823) (lf 3408255)) (node (lf 15906218155) (lf 1761367) (lf 139654890217706) (lf 2031751)) (node (lf 855785096552530070) (lf 1144037465621446862) (lf 3227925) (lf 138550545711156)))) (node (node (node (node (lf 873787397950718084) (lf 128655746220096) (lf 873787397950718084) (lf 873787397950718084)) (lf 136902151184553) (lf 1013431976714698912) (lf 3195179)) (node (lf 152837887811590) (lf 14161600707) (lf 131407546245291) (lf 3195235)) (node (lf 8412526037914533249156) (lf 15906480331) (lf 1974385) (lf 13422362629)) (node (lf 62126769446957) (lf 48934106603593) (lf 140203773386943) (lf 2031633))) (node (node (node (lf 1237127) (lf 15033172052) (lf 1237127) (lf 1237127)) (lf 106115557138589) (lf 15772442787) (lf 3178809)) (node (lf 7969714099905612644488) (lf 1468229558448218118) (lf 68726792478765) (lf 3342701)) (node (lf 8486322021408760414342) (lf 16040845519) (lf 132507124760752) (lf 17046683653)) (node (lf 12148170899) (lf 778315) (lf 3162371) (lf 2031768))) (node (node (node (lf 1302663) (lf 125359358771296) (lf 1302663) (lf 1302663)) (lf 106115691372719) (lf 61029942616163) (lf 3375433)) (node (lf 14966841503) (lf 44535120437257) (lf 132507057823949) (lf 3449251)) (node (lf 7181017131) (lf 5839167571) (lf 8523800631) (lf 1106004)) (node (lf 828761849185206420) (lf 1826911) (lf 3178765) (lf 139649252048936))) (node (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 96718788228421268019740704) (lf 57731273498665) (lf 3359063)) (node (lf 11476983971) (lf 1663051) (lf 140203907735783) (lf 3539327)) (node (lf 12684992677) (lf 103367511432038939215151126) (lf 1711438235534327868) (lf 11274616849)) (node (lf 1515577) (lf 1843297) (lf 3227927) (lf 12214501430)))) (node (node (node (node (lf 303109) (lf 139650862661696) (lf 303109) (lf 303109)) (lf 1414164371881738282) (lf 6913040483) (lf 3375413)) (node (lf 118208171532435) (lf 1613893) (lf 9224444023324234301610) (lf 3457381)) (node (lf 56628540153895) (lf 14832738501) (lf 111225898279995991999184944) (lf 14362001413)) (node (lf 132504104607917) (lf 136904298930391) (lf 140203706269886) (lf 11275534376))) (node (node (node (lf 110512261243017) (lf 16107044948) (lf 110512261243017) (lf 110512261243017)) (lf 139100905971885) (lf 13134568226422340206660) (lf 3350935)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 68727060930605) (lf 3441009)) (node (lf 89462576903014139050622984) (lf 62127843418185) (lf 811091) (lf 1245191)) (node (lf 1482805) (lf 8389402717) (lf 3227907) (lf 100066832859176))) (node (node (node (lf 1695903) (lf 16644833376) (lf 1695903) (lf 1695903)) (lf 140200686117023) (lf 108203214755541699262988326) (lf 3490121)) (node (lf 123705863954589) (lf 99135754527527676485877768) (lf 139104127590605) (lf 3391869)) (node (lf 128654404575394) (lf 14430134419) (lf 2040024) (lf 15301640199)) (node (lf 93696104730989123407855654) (lf 8523604055) (lf 3293453) (lf 12080283700))) (node (node (node (lf 945853788350218387) (lf 138554169589866) (lf 945853788350218387) (lf 945853788350218387)) (lf 106115691389105) (lf 62129454227529) (lf 3490135)) (node (lf 8338730055520019054755) (lf 128656686547147) (lf 140203907735727) (lf 1106053)) (node (lf 12819243183) (lf 119311441748167) (lf 139105067180221) (lf 12215001142)) (node (lf 35737953542185) (lf 106389051217826615441096736) (lf 3178785) (lf 126456051843126)))) (node (node (node (node (lf 1351813) (lf 125357748158536) (lf 1351813) (lf 1351813)) (lf 8389140541) (lf 15504023779) (lf 3506485)) (node (lf 7895918115861830975622) (lf 55531042086981) (lf 62129722712165) (lf 3408231)) (node (lf 127005338443943) (lf 14027448519) (lf 111225898279994892218925104) (lf 15301910628)) (node (lf 8855301943827497320592) (lf 136903762043033) (lf 70927023841345) (lf 13423018056))) (node (node (node (lf 368657) (lf 123159664394326) (lf 368657) (lf 368657)) (lf 1135012671898681500) (lf 13134568226422339960868) (lf 3473729)) (node (lf 12684861589) (lf 127008023044291) (lf 132507057873125) (lf 3539313)) (node (lf 97318121824421) (lf 132505178595529) (lf 2056403) (lf 12080021511)) (node (lf 11363464594523139899412) (lf 68725987057749) (lf 3350935) (lf 117659019165736))) (node (node (node (lf 139273) (lf 128658162139236) (lf 139273) (lf 139273)) (lf 1144019871287656622) (lf 131407143297191) (lf 3342667)) (node (lf 123708011454617) (lf 119311039013063) (lf 9298226494919463764140) (lf 3506557)) (node (lf 4094009381) (lf 12544200349672429731908) (lf 16711876792) (lf 15704342535)) (node (lf 105015777091751) (lf 140202833862863) (lf 3244303) (lf 126455917625396))) (node (node (node (lf 99516071190675) (lf 139654083887216) (lf 99516071190675) (lf 99516071190675)) (lf 869299194305052832) (lf 1925227) (lf 3440987)) (node (lf 55528894308389) (lf 7315497035) (lf 140203773452495) (lf 1245317)) (node (lf 16040452267) (lf 122609976533143) (lf 139104999932092) (lf 1187924)) (node (lf 106115288719513) (lf 106390194929469984315408416) (lf 3309861) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20e4424838d10ad 0x22260908464910f 0x1192445c0930709 0xd5c007488d823a) (w 0x170c36d488f86aa 0x22462ee804c8b87 0x1342d986d30bb9 0x224e2a884528bbb)) (q (w 0xe0244ac29d1039 0x8a42b648978572 0x161a44dc4b11133 0x222244ec54f049a) (w 0x1324025489f8a8a 0x1b9431144cb8996 0x16bc36885ce9143 0x2451c0010086))) (q (q (w 0x11522d8c5b10b5e 0x16d42e848a589c6 0x172c33145d18086 0x16d42d98000914f) (w 0x16d6453866e8b67 0x1a5a454c11703ad 0x177400045c58b8a 0x1a8e35d86a28bbb)) (q (w 0x13d42c848ab8c52 0x22be2128548915b 0x2142458c30f0af5 0x167c2b648b389c6) (w 0x61402d48b58452 0x1a9e37286a6916f 0xa9a45bc32d116d 0x22e622384450632)))) (q (q (q (w 0x111418c84d10095 0xc3445848bb888e 0x22f61a8853a9163 0x10e245fc3a30ab5) (w 0xa7421d48c1882e 0x231618b804a9187 0x6e2463c6e50d39 0x155a464c1a70446)) (q (w 0x7f40f448cb872e 0xd441b148cd8356 0x23462ef804c919f 0x192a2dcc5ef0b72) (w 0x15622efc5df0d9a 0x1b3c37445ef8412 0x1634469c6730c97 0xe6c2ab48d586d6))) (q (q (w 0x23662b1857c91af 0x171c32b48db8986 0x2376100855a8caf 0x1562318c5cb0c61) (w 0x1b3430148df8402 0x23861a983628c07 0x238e00c80150e26 0x1872472c6e50dc5)) (q (w 0x82c2ae48e78b8a 0x23ae36c866491d3 0x187a476c20f0ab1 0x19a2477c66b0d1a) (w 0xd8c478c6970d76 0x23d62e3866a91e7 0x16a47bc2330095 0x188247cc3e509ee))))) (q (q (q (q (w 0x138423146218b92 0x23f61ed838291f7 0x1a7a47fc3d30b11 0x82c2ac45c18b82) (w 0x240e0d481d69203 0x233e00c8015119d 0x1182482c8e50c2d 0x1b6436b4907883e)) (q (w 0x242627785928daf 0x1b02485c4d90095 0x243629d86170dca 0x79a487c21f0add) (w 0x1622488c1ab03fa 0x7f42ac491387ae 0x6400a88e0922b 0x245e0fe855a91c3))) (q (q (w 0x155a48cc53f0705 0x1b9431c491b8716 0x1354025491d8c46 0x1a4e36c8692923f) (w 0x156a30cc6d90c31 0x60402d49218412 0x164c47c85949247 0x2496472868291f3)) (q (w 0xae423049278b0a 0x24ae27f85909253 0xcb4297492d87c6 0x24c62a68912925f) (w 0x24ce1ea854d0b11 0x156249ac12108c5 0x105c22b493783de 0x24ee2e186669273)))) (q (q (q (w 0x186a49ec3d106d5 0x134c48f493f8b86 0x250649f856e923f 0x18224a1c8e50d21) (w 0x172430646098d9e 0x133e267804a8c1b 0x1a124a2c3b707e9 0x193a332c6650db2)) (q (w 0x178a4a3c69d0dca 0x12a2dfc04d0b7e 0x1b442fb45e389a6 0xab422949498bd6) (w 0x8e411b85e29297 0x231e46386908bc7 0x8344a6c39f0ab5 0x172c37188fe929f))) (q (q (w 0x254e106855c92a3 0x1bf44aac20d0ab1 0x19be372866e92af 0x19ca4acc38b0ab5) (w 0x92c2c446738d9e 0x1b94348495b8a9e 0x257e1ea895a92bb 0x1bf44b0c39f0aad)) (q (w 0x2596276859092c7 0x19ac2ab838b11c5 0x6940de861f0b8e 0x5c00a82050e12) (w 0x1c144b187170ab2 0x171e39486fd12ae 0x15ac335c8e50da9 0x238e0f7855a8e13)))))) (q (q (q (q (q (w 0x171e39489370b8d 0x161a4abc1150271 0x5bc02549638496 0x25a6277846292cf) (w 0x7a24b5c2ab08d1 0x1274221496d824e 0x25c6278846092df 0x79a32ac6bb0ca9)) (q (w 0x46c0f449738a8e 0x25d627784608237 0x16524bbc2b708c1 0xcfc29749798ac2) (w 0x11bc3dd433f89ea 0x11ec3e2497b88da 0x1f224bdc97b1042 0x111a4bec82508f6))) (q (q (w 0x25f4430497f883e 0x20ac23d886692fb 0x260e279852e9303 0x261623e84770f85) (w 0x26143dd8479103d 0xe5c420497d92fa 0x13cc0954985909e 0x3415f846108ca)) (q (w 0x13c404d805a930f 0x261c230838909e6 0xa9a04dc355057e 0xf1c26f4989862e) (w 0x25c24c5c31b0096 0xf1c47b49718582 0x10324c6c57b0afa 0x26324c7c0dd078e)))) (q (q (q (w 0x135c2bd498d9216 0x26364c68991878a 0x264e18a83110885 0x52247bc23511ed) (w 0x11411e49958242 0x239c21c423d847e 0xec417888a2847f 0x23c41af4997829e)) (q (w 0x266e14e8999886e 0xb9a4cec2ad06d5 0x23cc21b499f852e 0x268614e843691e7) (w 0x17722e7c5cf0085 0x17639986f900ba 0x9c237cc1a503b1 0x14ea399c15f02ba))) (q (q (w 0xf441b749a38352 0x269e14f88a2934b 0x1064254829f086d 0x26a6253856c8953) (w 0x147a4d5c4e908a9 0x72a4d6c5ad0676 0x1a524d7c1fd0356 0x6a40ec45c38b86)) (q (w 0xcec2d3851e9363 0x229e45386c09367 0x16124dac24703ad 0x190a4dbc54d07aa) (w 0x15842bd45c98b92 0x26e62b0857c8c87 0x119247fc24911fd 0xedc2b549bb824e))))) (q (q (q (q (w 0x26fe1a78360937b 0x1dda4e0c20303d1 0x250c21c47778402 0x257e2d2895e9287) (w 0xd7a4e1c4e50b09 0x169c4de49c5869e 0x272614e835e938f 0xd7a4e5c1910a2d)) (q (w 0xab414e836b0b6a 0x1b0a2dac551069e 0x1da4e6c6710db2 0x2d2054c0ab0152) (w 0xd7a055c09303fe 0x230a4e7c6ed11ea 0x274607f81b911ce 0x189a4e9c6cf0d41))) (q (q (w 0x275637486278d9e 0x92c4ad89d783ae 0x170436149d98b46 0x170608b853b08aa) (w 0xe4c4edc33b07e9 0x277e08b845493bb 0xbaa4f0c39b0ab9 0x1324f1c2b90736)) (q (w 0x257431145df8bbe 0x279607f88c092bb 0x164a4f3c6090d0d 0x115412289e989c2) (w 0x188e311869d03ae 0x1a7612289e90a2d 0x6e24f5c1a70371 0x106c22949ed834a)))) (q (q (q (w 0x81405a49ef89c6 0x27ce36b868493e3 0x172c37182490b11 0x19ac2c245cb8daa) (w 0x1b8c37286b293eb 0x1b8431081b88dc7 0x27e6273858493ef 0x15ba4fdc66f0d05)) (q (w 0x27ec1fc49fd8446 0x25064a081b893ff 0x1a2a500c4a10ad5 0x106421c468b8d1a) (w 0x2400683589407 0x280e24f8a02940b 0x111a503c2490b0d 0xb42504c41f020e))) (q (q (w 0x1aec35c4a0b8676 0x283e2b08590941b 0x1242508c2290add 0xe444ed4a1389c2) (w 0x161432586c493b7 0x1ddc140464b8a76 0x1ac0348245049a 0x2856506863e8eef)) (q (w 0x3414881b50a91 0x19d250bc2c50016 0xdac2298a198d46 0x28762778a0e9437) (w 0xe2250fc1ab0a91 0x288600582bf013a 0x194a316c6450c59 0x1b3c34a46538d9e))))))) (q (q (q (q (q (q (w 0x15ac2e184388d2b 0x199a511c5a708ee 0x24ec1af46678d9e 0x12c414e893b8ad6) (w 0x289e0c8851e944b 0x75a514c4a70ad5 0x154450d48ab9156 0xd7c478843a9437)) (q (w 0x178435885f09457 0x178a2f8c04d011a 0x190c2bf87d70e2a 0x27341b545e38ac2) (w 0x231c21b49cd8a76 0x239c0dc48c788a6 0x176e36885da945b 0x28be20b841910d1))) (q (q (w 0x177250bca170711 0x28c63be874d0e26 0x2792519c0cb0711 0x188a516c0ff145a) (w 0x5143cd81150aa6 0x1bfc3cb803b0406 0x18740dc80f90e72 0x1a4434b86e50d76)) (q (w 0x11b414e89d1086e 0x28bc10c85610f3e 0x148c24e84ef09da 0x1876321855903de) (w 0x188e12d83e50b29 0x12c2bd83130a59 0x9d402d86f7123e 0x158412a8233046a)))) (q (q (q (w 0xd1c189857a84eb 0x10dc2e286c693a3 0x154c51ac29d117a 0x1f143dd87bd146f) (w 0x16a51cc7b7145e 0x6dc10a82590e72 0x14bc26983468e73 0x9740bb8a3b8a52)) (q (w 0xe7c1cd87390406 0xf9413a85590aae 0x16442c983db07c6 0x274213ac05d0ac2) (w 0x5ac11d47398a42 0x27462bd85310186 0x1e9c277861d0f51 0x15e4266861d9462))) (q (q (w 0xe6c1cb873913a2 0x15642ab820f0426 0x9d427a81a7036e 0x18724e8c56100ba) (w 0x190c2668557073e 0x187602e8275034e 0x15842ca82730ab1 0x3fc14e8a2a947b)) (q (w 0xd442258759147f 0x106c18b874f0726 0x1d8408588f708ea 0x1d743a587550e7a) (w 0xf9402d80050dee 0x17411d8a3d07b6 0x13d427684ef036e 0xecc4e8827509ee))))) (q (q (q (q (w 0x1d5630e85790186 0x1d5402488cb0795 0x272230ec61d0186 0x27461c9875586a2) (w 0x64e0c984f70a5d 0x1d3c3a2846d146d 0x28f6517875d0e96 0x19a4520c35106bd)) (q (w 0x1a5e21b86970d76 0x1a5c521c29d0f3d 0x11b43d44697945e 0x1a5e51886970f3e) (w 0x1584522c3e31159 0x15fc1d98696948f 0x155c30e838b073e 0x26e234bc8d70ac2))) (q (q (w 0x235c34b849d0c3a 0x13b413a89b88d2f 0xc449142758982 0xf941bc84671247) (w 0x13bc50e85570b26 0x2926523805d0ac2 0x26e4525c4cd0f4d 0x235c2ab861d073e)) (q (w 0x9d652482750d2e 0x187608b88ab08a5 0x1f0c2a9841b08ea 0x1fd442e881f10be) (w 0x22ae4bd8a388d2f 0x1e6c3d485530c39 0x1a5c517897b1156 0x13342ac81ef0416)))) (q (q (q (w 0x156230ec4e1093a 0x68c30e89b90382 0xaac16282910a92 0x285c1c18389073e) (w 0x291c1228a4911ae 0x32c2b0896504b6 0x1c6a0e0c3e5141e 0x85411c891f076a)) (q (w 0x190c2bf85e30ab2 0x28da30ec5610766 0x1c8c388870b0352 0x156410a8239123e) (w 0x190c2bf85e3093a 0x178e4bd8a2f0ac2 0x1b942a986c11345 0xa7434888210fda))) (q (q (w 0x74407c8a2b0872 0x15e426983cb0182 0x66a2bcca2f093a 0x1a5e4dc8531046e) (w 0x25ec2ac82150af2 0x18742a3834d0e72 0x283c2b089650bc6 0x9d4523805b07ca)) (q (w 0x1e8402e88d71492 0xe2c465825b04ae 0xd541628387073e 0x292406588d70382) (w 0x291c02e805b07ca 0xd7c45389a28af3 0x1f5c14e8553076a 0x1f7c3ea87d10fb6)))))) (q (q (q (q (q (w 0x28bc2bc85590416 0x15844b2825b04ea 0xe1c1c5834d1196 0x29240e08355058a) (w 0x16c06583e511ae 0x11122bcca4700ba 0x1f7444784cd0206 0x150c2ac820b0e0e)) (q (w 0x85452586968bc7 0x9d42f1805d0ab2 0xb141c3839f0af2 0x232c39c81c106aa) (w 0x95c12d80cb141e 0x235c2b0805b07ca 0x70602e8a471492 0x26622bcc6c30a75))) (q (q (w 0x28ea2f1c3510726 0x13dc0bb859107b6 0x235c02e85610382 0x1742b088f9148e) (w 0x68c2a441c1948e 0x1d3c2668431117a 0x155c10483750d2e 0x14400380050ab2)) (q (w 0x291c2ca83db0e72 0x1a7c36c86c300ba 0x1d8420d811708aa 0x240439e847509da) (w 0x1d142a988d70e96 0xc413a8741119a 0x29240e0875d005e 0x10c62b0859309c2)))) (q (q (q (w 0x18760fa81a91369 0x28f2118c23104b9 0x1d6408681d10346 0x30426686f7000a) (w 0x127426084d5123e 0x10c4118857f1372 0x1bdc3a088cd1202 0xbc018804f00a2)) (q (w 0x235c52482750382 0x266a0e0c56100ba 0x16ac5084231882e 0x10c618a834684eb) (w 0x1a5e45c8021088d 0x2712361c21f101d 0x128428a46f7871a 0x1c1e19d84e308e2))) (q (q (w 0x8ea388c2050ab5 0x12a391c0470092 0x161a39cc3c5078e 0x1a8635086cf0dd2) (w 0x97a39ec42b1375 0x136a12fc26100aa 0x7b2130c047008a 0x15344214741824e)) (q (w 0x1534400474590e2 0x1554426474b8fe2 0x1faa3a5c74b0a9e 0x22742c3874f8492) (w 0x1d7609081e48eb3 0x105c2a584e708a9 0x133e26884ce8ec3 0x110a268c36903b5))))) (q (q (q (q (w 0x1b5c35a488f854a 0x22ae28b856d114f 0xe1245cc4a11069 0xe9405a48bd8562) (w 0xaac23048f9806e 0xe942af499989c2 0x268e23188329337 0x28024dac0790375)) (q (w 0x1a224dcc9c30cd6 0x14ba35cc6b90d76 0x14c24ddc529062a 0x12842b64a178812) (w 0x10c34085d6946f 0x28e61ed85948baf 0xcc22edc5db0099 0x1b3c30d43318582))) (q (q (w 0x28ee05e83ca8c37 0x1192355c6bb0d55 0xc8c2984a3d850a 0xc842974a478a52) (w 0xe943d04a49865e 0x292e1e889db1032 0x4042d786d10bf9 0x42a2d7c4170002)) (q (w 0x7c087410b803e 0x43600f810c821f 0xaa2088c01f0221 0xc409642a98042) (w 0x4c60188130825b 0x38a097c031025d 0x7c08940e380d2 0x67e035819e8227)))) (q (q (q (w 0x28a153c021054d 0xc409540a3805e 0x28601780a08257 0x27204fc02f013d) (w 0xcc45b409d805e 0xee016803a8bfb 0xe2073c06901cd 0x1a40724039805a)) (q (w 0x1a603480e081cb 0x66a070c06b0341 0x1ac0ce419b80d6 0x22600e808880d7) (w 0x21a042c01d0109 0x1b41a4401d803a 0x676036834a810f 0xf20d0c06d068d))) (q (q (w 0xcc162402d805a 0xb0e01982c2807b 0x2622162c033058d 0x15944b242c78042) (w 0x1b60368430868f 0xcf203dc01500f5 0x4c01a433d80ca 0xd26215888c806b)) (q (w 0xa821a5c5611159 0xac15742a18032 0x4660148118855f 0x402046c0270119) (w 0x5403e4101802e 0x35603080d480fb 0x23a069c06101a5 0x11bc4f2408f804e)))))))) (q (q (q (q (q (q (q (w 0x223610988f88863 0x1d823a0c1b10e81 0x84c4cd476188d6 0x1c1e2d38706915b) (w 0x28822d7c0170b5d 0x9c2ee48b7800e 0x2596003898691f3 0x8c204dc0070135)) (q (w 0x105c463423188da 0x261e2a789d8918f 0x28d24c4c4b11445 0x16dc00049d98832) (w 0x16ee2dd80008b6f 0x10a000c5bd0001 0x174c02145bd8baa 0x10e2ec80428ba7))) (q (q (w 0x58a026c5e10099 0x18540b145d58c26 0x1076347841c82c7 0x14ea2ecc6c70a75) (w 0x1b1429d45e18d82 0x1856364853a8c27 0x175229dc6cb0a75 0x1a3433b45d58d76)) (q (w 0x58e32281628cef 0x1782322c6e50cf5 0x1b6431945e18dca 0x19ee36c867c8c67) (w 0x184a2bcc6d90af1 0x1b442f546138d9e 0x180636886008bd7 0x1962307c6d30c1d)))) (q (q (q (w 0x1b4c20e46598da6 0x173636685cc883b 0x16da2f3c6cd0bcd 0x1ac432e45b78d9a) (w 0x16ee35885ba8cbb 0x1322dec6b10b79 0x1a042f9404d8d62 0x17ee34085fa8be7)) (q (w 0x17d22f4c6370bd1 0x18dc00045f58c6e 0x10e31b80428003 0x3a017c02f001d) (w 0x1bcc007405380a6 0x8e011800e8c6f 0x3a018c031001d 0x13c00740338066))) (q (q (w 0x146028800e809f 0x3a33ec735001d 0xc02d400f8ece 0x16002805a8007) (w 0xd2003c00700b5 0xea01ac05f004a 0x6c01c403b8036 0x6e00d802c8073)) (q (w 0x8a016c0110c6d 0x1bec33e40238dea 0x3e395800e80b7 0x226a31bc59d136d) (w 0xe3c2da467d8b52 0x1a061aa88b68b6b 0x26a346c42912c9 0x11bc516409b8852))))) (q (q (q (q (w 0xfec35c851e8d1f 0x1aee07e88c08d63 0x45c0eb891d04d1 0x1b060d4824703ea) (w 0x1b02362c1650215 0x59c24d46c18aa6 0x7d413441678922 0x3fc0dc46c7848e)) (q (w 0x432364c1a703ee 0x1b2e0e781cd02de 0x1b363fa82050f4d 0x1f42367c0ff1191) (w 0x1b12368c799040a 0xc423446c581d6 0xc40f546d38066 0x15b236cc1b5005e))) (q (q (w 0x88c25886cf127e 0x1bce04c81e68dcb 0x1cd625084b110bd 0x1d9e3cb81f50f35) (w 0x218a033c0670035 0x22cc429489b88f2 0x22de21484609167 0x27a48ec0cd0145)) (q (w 0x15c1f34965819a 0x6b42a443e787d6 0x153c126858887d7 0x21cc2538860936f) (w 0x106421b47358e6a 0x1fec4e187f893cb 0x129c4334a21936e 0x26dc3a74a2390f2)))) (q (q (q (w 0x9343f5474f8b12 0x152c3fb4a2d8492 0x214a526c74f136e 0x152c4d54a4f876e) (w 0x26dc3cd49ab8836 0xcc017838494a3 0x126c0b3815294a7 0x295e02c832714ab)) (q (w 0x29663fe89b71105 0x1fd252dc3b710b5 0x1eca52ec7f9094e 0xce44514a5194a2) (w 0x91c10f826894bf 0xc8419582ea94c3 0x29961db885694c7 0x299e42d83d11099))) (q (q (w 0x299c1e983d7107d 0x1b2610d86c894cf 0x1966448865905e5 0x92436489050b11) (w 0x1342fc80d2920b 0xed4535c3f914d3 0x16c42fb80d294db 0x29c611088a294df)) (q (w 0x1cdc3b68a6d0f49 0x1d9439485dc94e7 0x210a53bc78f14eb 0x214a53cc84509f2) (w 0xf4453dc85109f2 0x29f620b841914f2 0x29fe41783d11059 0x2a063ed83d10fb1)))))) (q (q (q (q (q (w 0x196a541c4170af1 0xd7a542c2f30b6e 0x173c1de8a87853e 0x18644f582210b62) (w 0x2a2e49b8a8991d6 0x2a363a887810e2e 0x2414546868514d9 0x21343c08751107e)) (q (w 0x1932547c0ff06a2 0xac326c2af0002 0xbcc32e85f89523 0x1a0c1fc865d81a6) (w 0xa7c548836b0cde 0xec420b8419053a 0x15e4467835f0d92 0x69c47586190cf6))) (q (q (w 0x17e2549c3b506a2 0xbec11080d30b7a 0x18841d886c913d6 0x69c309853b0cfe) (w 0x16f603280ff06a2 0xac1af829d0c99 0xbec538464d882e 0x191431083b113d6)) (q (w 0x16f432686630cda 0x19401580ff06a2 0x34c4a4808c8b7b 0x171c2de81f303ee) (w 0xdac1b783f507f2 0xed454986710d0a 0xecc54345bd86a2 0x8842db857f0ba6)))) (q (q (q (w 0x24dc336c9eb0432 0x15e420c88530ac6 0x1d4c0d388eb0c32 0x15ea4a4c7830e32) (w 0x22c414a8319062e 0x15fc51d827c94e3 0x6cc36c8a7111ee 0x15142a385410362)) (q (w 0x22c3f9820103ce 0xdac1b789b70556 0x20244a486710dce 0x216438d8785120a) (w 0x299c54785bd10b6 0x1b9a36cc0ff06a2 0x1e164db871b8af2 0x202451dc2110ab5))) (q (q (w 0xe343d2885b120a 0x28ec3d14a718716 0x21344828807150f 0x299c36c838b14e2) (w 0x1edc46f87b88db3 0x1b9c2c489b70492 0xd7c21a8a8a951f 0xe3454788eb0af2)) (q (w 0x1c0439d87bf076a 0x1b643e087cf0ede 0x10d60d38a6706a2 0x9243fa88df1015) (w 0x1b663738589136e 0x1a0c47289b70be1 0xdac1b782cb07ea 0x16241248a6c9517))))) (q (q (q (q (w 0x19dc33786ed0d06 0xa842d88646951f 0xbf45478a8b1527 0x23ac33d835f0762) (w 0xed41a9838d0db2 0x1e1c42788671082 0x299c21a871d0eae 0x15fc11a84ca886b)) (q (w 0x10fa36cc5630af6 0xbcc23d829b05fe 0x10d4518429b9522 0x28c620b8a90886b) (w 0x11bc17984ab0d75 0x16dc548865b0ba6 0x1dcc2ee44ab8d26 0x10d435dc7050e7e))) (q (q (w 0x2a2e1028558886b 0x176c2fb4a8f8f66 0x2a5e2a68a8e952b 0x1d2c54b8a8b0f45) (w 0x219c2a68840952f 0x20f42a6882c9533 0x10d654b84349537 0x191435389970915)) (q (w 0x127c21c86910d4f 0x21bc277887d08f2 0x3fc20c85bd0aa2 0xd441da83d1071a) (w 0x212c3e6886510ee 0x1f9c3b487930e5a 0x15842b2883b10b2 0x10d42cb859509c2)))) (q (q (q (w 0x3fc4a4443594ee 0x19324a4c8590f82 0x233c1b58949076a 0x1b9c33386730c26) (w 0x19360d3834f0dd2 0x162442d85bd0f9d 0xa7c255464d8c9a 0xd7c1b583b1053a)) (q (w 0x1b9c33386730cf6 0x1dcc2c483b50dd2 0x1ed43ed87050e7e 0x19361a7864d0fd2) (w 0xe343e08a710fb5 0xb2c549464d8c9a 0xdac1d883f505fa 0x19cc33d868b06be))) (q (q (w 0x1ba437386ed0cce 0xed41c685891293 0x1c743ab884f10ce 0x2a1a326c34f0c9a) (w 0x1b9c4038a8d0716 0x162407f890506a2 0x21343df87d9107e 0x1936533864d1082)) (q (w 0xe2c2ad82110f41 0x16dc32d829b06d6 0x20d436c83b30762 0x184c33d84170832) (w 0x1b9c40286950ce6 0x24141a981a70dd2 0x1f5c41d858901fe 0x1ef4389874d105a))))))) (q (q (q (q (q (q (w 0x1dfc41e87151062 0x15e214dca670c9a 0x28c43da864d834e 0xa74032802b0956) (w 0xec41af83f505fa 0x20e433d88cf076a 0x218c424835306d6 0x199c339868b10ae)) (q (w 0x162437486e70dda 0x299c14d88871106 0x105c20c8a7a8537 0x1fcc0f9866c8957) (w 0x1884364880904a6 0x12ac30a853b11ea 0x283c07f81a70957 0x1e0c3e087db0ac2))) (q (q (w 0xd3c3a988590e32 0x1c043b785dc8cb7 0x1aec2de866d8e76 0xe942ab465b8cb6) (w 0xa743d1881b0e03 0x106453c471386be 0x1c4c33185e1082e 0x283c1a881a7076a)) (q (w 0x196c42587d9107e 0x20cc27c88348cb7 0x20da467c4170832 0x156c50e83b31496) (w 0x86410888330afe 0x75c4f587a1022e 0x201412987ef03e6 0x1a0c30b86250d92)))) (q (q (q (w 0x283c46785e10af2 0x3fc1a981a70ac2 0x20bc41687d71076 0x196e122865b0f7a) (w 0xd7c16583011525 0x21844ee8a90919f 0x28c638e885d143a 0x28c4525c41b1509)) (q (w 0x198c32283b105f6 0xfd43ab871d119e 0x176c3234a31876a 0xd7c16583010542) (w 0xfd451885e10cc6 0x1d5c338868506d6 0xd3c0d383b50f0e 0x2a44166851494e3))) (q (q (w 0x13e4430885f0906 0x138438e885d143a 0x233c3448a0d1496 0xbf43ab871d1462) (w 0x2a4a166c3b506be 0x1c7450e886113ba 0x292c42e4a318eae 0xdac33786831462)) (q (w 0xd7c1d882fd059a 0x29c4475867b0af2 0x283c1da81a7069e 0x1d5c42787dd1082) (w 0x196c41888650e3a 0x196e0c886c0859b 0xb32518c6170d91 0x16f43e542cd9236))))) (q (q (q (q (w 0x20e442488570fca 0x233c1fa45bd910e 0xb342de88629497 0x283c07f84aa859b) (w 0x1c643c187c10ac2 0xf440d3875310b2 0x198c38944ab869e 0xd441da8a7d0bc2)) (q (w 0x12ac425883f141e 0x12ae54081a71236 0x16f642783d11081 0x12ac42b83d11091) (w 0xa6c1668a7f0b7a 0xff214dc435048a 0xaba166c06500c2 0x232157c02b0bbe))) (q (q (w 0x1e721fec5b30bda 0x10d62ad8201040a 0x12ae4db88df0fe1 0x110a14dc3e70535) (w 0x133422145b3883e 0x1c4e0c889ac8bbf 0x192a538c32d0585 0x762325c41b09d2)) (q (w 0x7dc1344a79849a 0x1cbc2ee4a7b8322 0x1bba53ec7950ed6 0x1d8c5364a7f8b92) (w 0x161416684e7106e 0x19dc33786ed0d06 0x199c3458a4a9503 0x2a02542c6e90dda)))) (q (q (q (w 0x19dc37685890492 0x2a1e46985849503 0x2a361c683911031 0x2a34417838f1039) (w 0x2a5e46f880c951b 0x16244db82490fee 0xac41983b5150a 0x340748696950b)) (q (w 0x81454fc12b153b 0x155c2ac8183074e 0x2a1420f890708ca 0x10cc1b582ab0b8e) (w 0x8143a74a8586a6 0x155c2ac83a70422 0x2a1654286770dda 0xd4c1b585c71521))) (q (q (w 0x1e7446f8a509543 0x19dc37685890492 0xb242ab83a51542 0xb42542ca67150a) (w 0x113c14b85270666 0x13342c2844309c2 0x2a0420a86550dda 0xdac4e686750cee)) (q (w 0x2a061a981a7055a 0xc5c550c0c30795 0x130c2bd857d0886 0x1eaa551c4210ac6) (w 0x208c552c557074a 0xd4c542864b1502 0x2a060d38aa314ce 0x2a1614b80f912fd)))))) (q (q (q (q (q (w 0x9243f988df1011 0x240a553c589136e 0x81410887f3145a 0x119408a87a503de) (w 0x189c339836b0556 0x107c2ac8aa70dd2 0x2a04429864b10a2 0x69c5518a6706a6)) (q (w 0x237c3e94a819236 0x16244db82490fa2 0x1ec2f48648954f 0xfd417882cb0542) (w 0xd841af836b0762 0x199c339867b0d16 0x2a9c37486e70dda 0x1f6c1a7838d076a))) (q (q (w 0x2a8c54087e10fae 0x2772165c43314ce 0x201a2f4c4e7124e 0x12ae2c484ab0492) (w 0x34c110818b0ba9 0x25fc2fc85cf01f2 0x16ec2d882f10906 0x265c1d883f9052e)) (q (w 0x184c33d868b06be 0x1b9c37586ed0cce 0x155c1c584ab0dd2 0x2a8c422864b1086) (w 0x20fc1a881a7076a 0x1c5c3c087510fb2 0x299c165882d0f7e 0x19fc4cb82168317)))) (q (q (q (w 0x2a144f542cb8c6a 0xb2c333861b06be 0x200440b82470436 0x1dac39782050422) (w 0xb2e0f781a70f2a 0x1eca241ca9106d5 0xe3443885590596 0x20f41a7885b076a)) (q (w 0xe943d942cb909a 0xccc14b82e50957 0x198c41583f506be 0x178415582ad0d0a) (w 0xb2c20d89cd0af2 0xd3c0d38aa310f2 0x20f43f4838d076a 0x299c0c5885b109a))) (q (q (w 0x15f44588aa08317 0x158c26184910af6 0xed452542cb8842 0xdac01585c71072) (w 0x1bb433386730d16 0x21d22ddc3530dd2 0x1a2c1fa45d58596 0x65c093810a8c93)) (q (w 0x13342948463088a 0x107c52c881310f6 0x249e332835e8e2f 0x21d44e1871710d9) (w 0x16242c2824909c2 0x1c5c32588748e2f 0x69c21983530b76 0x62c4438aa310ae))))) (q (q (q (q (w 0x21240c587e514ce 0x62e0c588830316 0x16ee1c6834f1291 0x1ffc40a88df1101) (w 0x16ec2c489b70492 0x1cb44258885076a 0x62c41d88590ed2 0x62e533829b0866)) (q (w 0xa6e00a80170379 0x16ee40182010fd9 0x79a325c1171355 0x64413447178126) (w 0x21b64c981a08fcb 0x111c22181710215 0x221e19a83f490eb 0x228a4a4c0930705))) (q (q (w 0x2c24d5c7890eb6 0xe7c3d040b18126 0x10642bc83510aae 0x20d2525c6e7034e) (w 0x10e41a8849d11b2 0x1ba434a86e70af2 0xfd419a85d291b3 0x206436c83b30b6e)) (q (w 0x1dfc38a874d106a 0x1cdc5444335859a 0xe6c166879d066a 0x14dc2ab838b073e) (w 0xa6c376868b0dce 0x186c4f58221034e 0xe6c40c43358dd2 0x23641a8847b0aae)))) (q (q (q (w 0x27ac10c83350af2 0x1ba430d86e7034e 0xed44e4433581fe 0x1e843cf83510b6f) (w 0x156c1c5839f0736 0x2414525833503de 0x265a19ac6e90cce 0x1e8439b8351076a)) (q (w 0xa6c0318557073e 0x86c0fb821704d2 0x1ba430d81a70492 0x1724373867b0c66) (w 0x1d342ee477f8dde 0x1a2c2ab838b059a 0x186c0d3829b0dda 0x1cdc53748d98dd2))) (q (q (w 0xa6c46c83b507f2 0x69c376868b0c36 0x236637485570716 0x2362482c9dd0f59) (w 0x1dfc2ab839f126e 0x1eac55187a68eff 0xcd43bf8557073e 0x1dfe1cf8a3a866b)) (q (w 0xcd21dec3bd110d 0xbec179433587a6 0x1772443c0d307f6 0x29da46cc7650f1e) (w 0x237c3f74335866a 0x9244db89c9900a 0x8443a74a4b8b12 0x29462ad843514a2))))))))) (q (q (q (q (q (q (q (q (w 0x2a0614e866706bd 0xe6c539879f0d0e 0x2946528838b073e 0x184c33d84870761) (w 0x1a1c34287ab150b 0xe7c3d38a730596 0xed452885570716 0x9240d38a4b06a2)) (q (w 0xb2e2c284e10b12 0xaec1f680550259 0xaee1c28383057e 0xa7424385d510c5) (w 0x184c33d835f0762 0x209c34386850cce 0xaec1c5839d14da 0x151c0d881b30062))) (q (q (w 0x24c0ff81e703d6 0x204c1a883b50f5e 0x1cac3b2878f14b2 0x9140d382cb1072) (w 0x161427085890492 0x1ec215dc33507a6 0xaee15d888112c2 0x6f429b835d0875)) (q (w 0x62c15d866c837b 0xb2e4b087b28577 0xaee0c582bb1106 0x1e9219ac9610f49) (w 0xcd40c5435d8efe 0x13ac230418b8576 0xaec0c58856866b 0xaee14e87d48317)))) (q (q (q (w 0x1aea21dc117130d 0x132c2be418b8316 0x215e07f843e8bab 0xc2525c41f0889) (w 0x9fa528c0070006 0xd3c1b74a598192 0x88407d89ea94db 0x1e9c3bf884094e7)) (q (w 0x844100879a9513 0x2a8e20c88449523 0x2a9e40784e51021 0x2aa643084e510bd) (w 0x23a555c4e71019 0x4f22dcc1d90b72 0xe1209ec05f00c6 0x1c42556c39d0572))) (q (q (w 0x1a4421c4aaf873e 0x91c4004ab18bc2 0xd3c4264ab3902e 0x2ade0778152956b) (w 0x107c48382bf0d2d 0x2aee21084449573 0x2af642a84e510a5 0x1f7a536c3d514d9)) (q (w 0x1f8255fc7e309ce 0x10d43cd4ac18832 0x1c643a985dc9587 0x1a8c2ec4ac58f06) (w 0xa5c20a8446958f 0x21341a786f70c26 0x3e443387b312c2 0x88c4f586cf1106))))) (q (q (q (q (w 0x1b6c30d8667034e 0x228a564c3bf13fa 0x3ec0df4acb94e6 0x1d2410289e0959b) (w 0x17dc2ed87430ea2 0xfec37b839301a6 0x10417d82fd07ea 0x10c398800081a7)) (q (w 0x2b0a398c2f30cbe 0xbec06983f50716 0xec430984870e62 0x29cc1e983510b0a) (w 0x1914472868b0536 0x1b5436f86670c36 0x69c1df89fd0db6 0x29dc4e48249049a))) (q (q (w 0x1b52069c24d0492 0xbee1db89fd12a2 0xa6c46c40d381a6 0x23661db89fc8e63) (w 0x10d2069c0d30315 0xeac4fe44358716 0x19b40698ac492a3 0x197c2fc888681a7)) (q (w 0x161424385bf009a 0x1914472868b0762 0x1b6c36a86df0c26 0x1e3c1a883d313fa) (w 0x69c41c8a650eca 0x17e65578a66809b 0xfe41fa83010cb9 0xec4243895906be)))) (q (q (q (w 0x199c0d383510c26 0x10d4535465d87a6 0x19743be874d0fde 0x239434583d30b0a) (w 0x1b6c36a86df0c8a 0x62c02683b713fa 0x34c0fb81f303de 0x18bc0fc404d958a)) (q (w 0xbec12682490bb6 0x1343e0876f0e76 0xfe2026c18b01a6 0x1ecc2fc843514de) (w 0x7cc0fb88011106 0x1dac397885b1592 0x296c4fe86df0d16 0x62c02687cf107a))) (q (q (w 0x34e0d48a78809b 0x8942b6815b042d 0x13602686ba82b7 0x25220c5c60f02a1) (w 0x18ea0fcc09312e6 0x48c0f244358c66 0x17e608a896a8247 0x183e33985f106dd)) (q (w 0xcde19b84a30a29 0x128e22486c50931 0x2b32317c4bf0885 0x29ea32ec1a70442) (w 0xe6c44b48838436 0x24c1cf89f0910f 0x1de43a385dc92b3 0xdaa4b9c70d12d7)))))) (q (q (q (q (q (w 0x19452f49f1869e 0x1c9c3c685dc94b7 0x93417d47278ec6 0xabc2f8837285f7) (w 0x5c0df42af936e 0x24fc4fe4a5f802a 0x299619d87ba927f 0x62a535c6d70c49)) (q (w 0x85c2c3889109ca 0x27f20c5c8e514e6 0x18440a84a6f8772 0x1b5c5374a738bae) (w 0x29e654a80d494df 0xa5c4bf4a7b84d6 0x2b0e2e685d2952b 0x15b2564c1171205))) (q (q (w 0x147a112c225096e 0x6c409144b7831a 0xe561ca88968247 0x204a44bc21b0fc9) (w 0x29fc2c44acd83ee 0x204c44bc249112e 0x24a253fcacd10f6 0x127c21b4acf883e)) (q (w 0x236c11a898c95a3 0x12cc42b4ad38ac6 0x12940b1429f853e 0x88407d818d029e) (w 0x53e20d857881f7 0x58e015802706e1 0x1ce20c6c5630ba9 0x63636c818d0466)))) (q (q (q (w 0x2ae06f83990155 0x130c00f80210891 0xb4200fcad30842 0xcdc45140218532) (w 0x1d9439488a28443 0x2ac3fe44b38f1e 0x1e1a055c1f30f5e 0x242a2eac13d01fe)) (q (w 0x18c28e490b89ae 0x17142ec4ad380ca 0xf741ec8a5095ab 0x1b641e3818c87b3) (w 0x2b5e1d08556831b 0x2b662ac82110f59 0x288200fc05d003d 0x23e40ec4adb91be))) (q (q (w 0x2b4c3cd824d11f3 0x1eac272879f08fa 0x2834313801f15ae 0xa6c2ab83a311be) (w 0x186c0d3855903de 0x1e243ad85dc95bb 0x1ba456e86ea95bf 0x1bfa00fc01f15b6)) (q (w 0x1c2c46e86ff8746 0x16244db8777031a 0xa7c0f98aca8eef 0x1a5446e87150e16) (w 0x1bec37a80110c36 0x63214fc71f0dfe 0x1ddc374829f00ba 0x23741d187aa853f))))) (q (q (q (q (w 0x280a37fc9c31442 0x1d5c110470b81fe 0x1c2c569871d103e 0xe8c3d584e501f6) (w 0x1bbc34a8a0d0aae 0xa7c37f86e90dd6 0x7e56b801f12fa 0x7c2ab83a30f61)) (q (w 0x7e53b804d15b2 0x1eb207dc7110f59 0x240c3fd80fb0746 0x17244f58269026a) (w 0x1ba4377861b0c4e 0x92410d81f70b12 0x7dc44b40fb9022 0x8861e3857e826b))) (q (q (w 0x7c07d813512e5 0x1c2a00fca77009a 0xf5c3d140fb88f2 0xa7e2ab83970746) (w 0x7a375c1730475 0x7e53b804d053e 0x76237fca3b0f2d 0xe8c3cb471591c6)) (q (w 0x261a37fc6ff0e3f 0x17dc3db86010232 0x1e5c06a85af0e22 0x5643de834f0c26) (w 0x1cec1f789eb04d6 0x1bbc2e486e90c36 0x16243738633042e 0x1ee410d8249034e)))) (q (q (q (w 0x762300c7c90dfe 0x17dc3db85eb011e 0x1efc3cb80d5155e 0xfbc471826b0c02) (w 0x1bbc2e486e90c4e 0x86c12481a70b12 0x17ae38f86ff0f72 0xd343e184190c25)) (q (w 0x1efc48c8383131a 0xf3c4c7808b07ae 0x1c0c3b8818d0f8e 0x18061eb87be8bef) (w 0x1ba431385f70e29 0x1edc272824d0b0e 0x69c0c688dd0f8e 0x29ea2fbc7030ee2))) (q (q (w 0x16e237fc2490c7a 0x2abc3db86ff0c4e 0x1cec3b781a70f2e 0xf5c3df821b0492) (w 0xfbc2fb87b911c6 0x17de47a86148b73 0x17ac2dc83970c01 0x29dc00f87cd0f92)) (q (w 0x7fc058401f809a 0x1d5c3c388a28163 0x17ae0d387308b73 0x15b411284b50965) (w 0x12ce11186210dc2 0x180636a86450761 0x228a259c4b30bd5 0x107430943bb8776))))))) (q (q (q (q (q (q (w 0xeea20ec9fd0db6 0x228a1ddc9fd044a 0x3fc20e85eb8786 0x88c0d3865d037e) (w 0x8942f5441d9122 0x19cc15745eb93fa 0x6c16485eb0db6 0x139c20e8079016e)) (q (w 0xabe1a785851386 0xabc37386d70bd5 0x1e4439481ef1072 0x12cc3d7878f0eca) (w 0x188437083ba855f 0x1d9439482af0777 0x21ec3d780df0f1e 0xc2157c04d003e))) (q (q (w 0x6c40d983850562 0x6c0f381eb0a8e 0x1ff43d780ab0126 0x7bc39587911092) (w 0x7ae122824d0966 0x88c52f878f14e5 0x85c25a84a1034e 0x1b5c319856d044a)) (q (w 0x162437486e70c36 0x21ec15781eb083b 0x7c11181a7009a 0x2c606f80b083d7) (w 0x183c36d42af8f5e 0x12ce1a7824d0bd6 0x1ebc1cc88491072 0x1e3c3b287290716)))) (q (q (q (w 0x29fc0f5887b083a 0x7c11181a7009a 0xf5c157884883d7 0x88c0d381bb00f2) (w 0x924409824d0ffa 0x1e3c3b287290776 0xf5c42442af90f6 0xabc0f787af03f2)) (q (w 0xf3c122824d0ffa 0x186c318818a855f 0x69c4a886db0daa 0x21ec3c787650446) (w 0xad4002418b855e 0xd5c1aa8387001e 0x24c00d8251049e 0x212405581f91292))) (q (q (w 0x2b343d787fd07ae 0xf3c0c581ef03e6 0xe643d7400f8f22 0x7ac00783d71092) (w 0x29ca007c01f009a 0x6e0d3822314be 0x272439b84b30f45 0x9343b681350dfa)) (q (w 0x12d4250801a8157 0x18cc2b68225042e 0x1ba4373861b0dae 0x1eb43b680ab0b12) (w 0x155c1c583a3072e 0x20b200dc223034e 0x1cdc2ee40ab87ae 0x3c14f801a826b))))) (q (q (q (q (w 0x3e336801f009a 0x6e06f81ff016d 0x19402f82d90ef5 0x62e23d89d8803f) (w 0x118a0f5c0f91191 0x37c05b41f989d6 0x14003802e81bf 0x15042a28a5483ff)) (q (w 0xabe20d88a4853f 0xb660908203028d 0xcd21ddc1fd03c9 0x2b5421b4335884e) (w 0x10e429c81b8883b 0x15b2259c6950c36 0x16a425884b5843e 0x106456a870a8a73))) (q (q (w 0x183e34986b48bd7 0x12ca29cc6d70a71 0x197611481f701fe 0x196a37fc1070889) (w 0x15e43124703843e 0x1c5614282c48e17 0x1c7e1b885790ce1 0x15ec22280c312cd)) (q (w 0x8e446247298afa 0x1cae2be857b046e 0x1cc611b82390095 0x115a3b8c94705ad) (w 0x1dde2a883711432 0x1e46023804509bd 0x1ebe26384c50095 0x26723fec4e31125)))) (q (q (q (w 0x16b44ed48398aa2 0x16941ea874e9093 0x101406385949127 0x1b52034c0e700d2) (w 0xcbc1f444058bc2 0x15140ee8464912f 0x20e44fd89dc83bb 0x442ee48a5869e)) (q (w 0x1ff2008c6fb0dea 0x1b1a37ac2ad0836 0x84c2ad46fb8322 0x67a462c39f0ffb) (w 0x24660a3814b02ea 0x251e23284f30255 0xe5c490495188c2 0x261e1ef834a92cf))) (q (q (w 0x27124c7c3d11091 0x276a181c3010606 0xf3c2cc499d87a2 0x138c20d85c0936f) (w 0x17ae23c85ea8b83 0x22fa4e4c53f0b21 0xe8c06f4a038422 0x262607f898881bf)) (q (w 0x284250cc4e50b0d 0x17b2510c63b0dae 0x2b0c01a45ed8ba2 0x16ac1df89fc94ab) (w 0x29ce0ac88a294bf 0x6e40aec15d04d1 0xcec28e4227844e 0x257a53dc19114ef)))))) (q (q (q (q (q (w 0xee41b04a7f8dd2 0xee42b74aaf86a2 0x2b3636b863a9587 0x8a44554ad58ada) (w 0x23945034ad98322 0x2b760c0812c95b7 0x67a570c54b0099 0xd3c1b84ae382ee)) (q (w 0x29b62a68a6c95cb 0x28424d2c3531349 0xf5c1b74ae793e6 0x69c3474ae986a6) (w 0x1484207468f8436 0x24fe49f88c895d7 0x157a576c2030abd 0x3f44514aef8742))) (q (q (w 0x15d6114857495e3 0x17720c6c0110319 0x8e011805b005a 0x7340e8820b0219) (w 0x16e0b28152805b 0xbd20b2c4b11181 0xf5c2c248c18616 0xa8632382a095e7)) (q (w 0x12a265c0110995 0x4445d404b8022 0x22ee00888f68c8f 0x247a47bc0111319) (w 0x444c5491f8022 0x1ce600887389317 0x1b4a267c011099d 0x4401946d38022)))) (q (q (q (w 0x26360088a528067 0x14a018c0110061 0x4401740538022 0x13e008804e805f) (w 0x1b62028c01100a1 0x4452846d98022 0x1ca6008872894a3 0x242a3d7c0110f5d)) (q (w 0x440ff490b8022 0xf6600883d883ff 0x1caa398c0110e61 0x63c45140118022) (w 0x210c2a98ac88e57 0x6442d686c094a7 0x1f8c3e987db0d83 0x2b263da87df0fa2))) (q (q (w 0x15540eb81170f51 0x138c3f04af594a6 0x11c41568a1b15ef 0x2be63ea87e30fb2) (w 0x259200ec0730039 0x1abc25e407380ea 0x49c01940438086 0x1abe23184610566)) (q (w 0x6600c8017087d 0x164a21fc1990a61 0x16524b2c50104aa 0x2bf61f28afb84ae) (w 0x158c26582390afd 0x1b962d386e48997 0x2bfe18d80c30095 0x22aa4d0c49f1341))))) (q (q (q (q (w 0x5cc02548ab8b52 0x111c05f83191603 0x10940e781cb088a 0x2fc5804b03835a) (w 0x85a0e7c1cf0396 0x91c0d486c7086a 0x7a456e81e6886b 0x1bbc2e482688d8f)) (q (w 0x2c06101855895bb 0x11ec07f823f0d91 0x6ac10f87ea847f 0x2d403780a2960b) (w 0x1c6c489406f816e 0x1b742b540b786a6 0x280238dc4370b8a 0x1c1c1df86b50dae))) (q (q (w 0x244e1dc856a8e0f 0xaa24d0c4771341 0xefc5004b078516 0x24ee250893a9613) (w 0x10e238dc4b10e35 0xa4401e4b0b894e 0x1a7634e82688523 0x25be2b5829712dd)) (q (w 0x1b9c33386d706be 0x22c4884b0d8dd2 0x2c461298594961f 0xf0e1e1829906bd) (w 0x256a53fc67314fd 0x1152589c5a507a6 0x105c23781170d42 0x432350c54f0496)))) (q (q (q (w 0xe345364b1581d2 0xeee0d583ba94db 0x185258bc3bf0ad5 0xefc38d4b19834e) (w 0x6940ed471b853a 0x2c7614782c49637 0x23ea4d8c2471361 0x3c409548fb822a)) (q (w 0xbee2ce82fa81e3 0x1bea4fbc22913ed 0x28142a44b1f843e 0x18de58686369643) (w 0x6ac04981fb03d1 0x2c9614982f49647 0x155a593c0e908c9 0xf4c4a24b2986ee))) (q (q (w 0x28f651e82a6928b 0x8a44f6c1f113d9 0x2cb61df86f69657 0x266a597c2450b0d) (w 0x86c4f64b31840a 0x29460028a509667 0x1b4a491c05d1245 0x1740018007000a)) (q (w 0x16a4bbc9770da7 0x5ec55b405b81d6 0x2ade2cf8a1081d7 0x2682574c54d15d1) (w 0x11c437a49a18832 0x295e1978a568deb 0x1a3a1dec3930779 0x16a458f468f83ee)))))))) (q (q (q (q (q (q (q (w 0x26ae39089aa963f 0x29a255ccacf1571 0x160c0264a6980c2 0x3e0db800e966b) (w 0x1772449c54d1125 0x16a456c4b378056 0x2bc600b8af095b3 0x170238dc4770e35)) (q (w 0x11c1e645c18aa6 0x16428243c98792 0x6cc37943cd8a06 0x59623581648a07) (w 0x3a282c1b71669 0x994449400f8b06 0x1c6e2d3871a8de7 0x233a2e0c4730b81))) (q (q (w 0x17452845378a6e 0x17f2467c1831127 0xc441544a518196 0x141a154c2e905d6) (w 0x13f42c94b35830a 0x2cee27d85909673 0x96459c4b3d87c6 0x27be56389ee967f)) (q (w 0x6725a0c3d11399 0x20ba5a1c31d0612 0x1f7a5a2c3b70772 0x7fa57bc7e315ee) (w 0x20920ffc05d0006 0x282a235c46d08d6 0x282e23b829d0726 0x1742ca8a510b21)))) (q (q (q (w 0x2d1e065825c94a3 0x2b263e9821f1591 0x2d260f881f70f6d 0x1f5a5a5c4050ad5) (w 0xf441fa4b4d86a2 0x6a43e84b4f871a 0xd3c1c7823096a3 0xab423688c696a7)) (q (w 0x13a435048c7853a 0x2d562e584b48d43 0x2d5e2bc86e70b19 0x1b525acc12908c5) (w 0xe5c1c04adb95b6 0x1b6c3338a4096b7 0x15ac335895a96bb 0x15ac2a789f496bf))) (q (q (w 0x102e043840a93eb 0x13a146c28d05e9 0x22ec2c04b61812e 0x149c0cb83430e72) (w 0x9a20cbc05d0a52 0x1f82115c22b031e 0x2640f64b638942 0xa36192828c96cb)) (q (w 0x115a5b3c20f0abd 0x15ea5b4c11708ea 0x54a265c05d0996 0x125c2178b6b82fa) (w 0x5fc0a9442f8922 0x8a5b6c4990922 0x2dbe02e8003000e 0x4aa47ec39711f9))))) (q (q (q (q (w 0x119445b8b718306 0x167458b4b738a8a 0xb941d28038962f 0x12d2172c05d05ce) (w 0x5c40e94b75959a 0xd5c04e41d382e6 0x1044189808696ef 0x92c4084411881a)) (q (w 0xc640e74b7990fe 0x17408386ff088e 0x164c46781ec96f7 0x2dfe0b7811096fb) (w 0x20e2585c4191615 0x119a5c0c35307a2 0xc00380050066 0x119a5c1c05d1126))) (q (q (w 0x1740254b85856e 0x17f602e85fc8097 0xe201dc05d0075 0x174323403980ba) (w 0x22ee02e88ba8c8f 0x247a47bc05d11ed 0x1744c5491f80ba 0x26e02e809a9317)) (q (w 0x133a39cc05d0e71 0x17400344cf80ba 0xe02e8002800f 0x1b62002c05d0009) (w 0x17439446d980ba 0x1ebe02e87ae8e53 0xf62485c05d1215 0x17439843d980ba)))) (q (q (q (w 0x4602e80108e63 0x2c0a0c6c05d0319 0x1740e74b0380ba 0x17602e8afe839f) (w 0x164a0aec15f02b9 0xfa42cc415f8a02 0x118c53884648a03 0x2bfe269873094e3)) (q (w 0x1b3a5c3c57f0af6 0x2d3a473c0fb11ce 0x249e1da829d124e 0x3aa46cc5ab11b1) (w 0x14fc2a1849b02ce 0x8bc116804a82cf 0x8be04181cc845b 0x2732010c3030041))) (q (q (w 0x4625c4c34f0a9a 0xc7c161445188a2 0x10ac214802e863f 0x159427d85989717) (w 0x51c0b4819e971b 0xc0194b8f8292 0x22aa5c8c2bf0582 0x133c29548ab8322)) (q (w 0x149c0b6819a9727 0xbbc1d84b958a5e 0x14b60bb852c972f 0xca444c41f1111) (w 0x13fc5c24b99857e 0x96c04a81ec970b 0x227e159889e9737 0x164a5cec0f9127d)))))) (q (q (q (q (q (w 0x2e862b08b9f89ee 0x2d925d1c1b1009d 0x2e960d980030252 0x2e9e0d981b10045) (w 0x2ea61f283e31125 0x118a5d5c1810255 0x40c34b4bad883e 0xd5c04b83888207)) (q (w 0x12c116822e975f 0x8dc26a857c9763 0x27be20d89ee9767 0xe141c1832b0521) (w 0x23da148c543083e 0x14f424a42218442 0x14f44ba4495892e 0x23de1dc886e892f))) (q (q (w 0xa9a4bac4190839 0x2ede1708bb58622 0x2ee63f885510fed 0x2ee42aa85531085) (w 0x1e841c687a49773 0x169c4044bbb8f46 0x15443a24bbd8b52 0x21fc2cf8810977f)) (q (w 0x2f0e2d3885a9783 0x216c41e838d1099 0x2f0e2cd8bc2978b 0x2f0c43f859d10a9) (w 0x217c20d885c978f 0x152c3a24a2f945e 0x21c41df88a48e8b 0x2f2642d882b107a)))) (q (q (q (w 0x21625e5c42b0a91 0x2f36442884b07aa 0x2f3e42f84e910b9 0x2efe5df87451099) (w 0x20ca5e4cbc91099 0x11525e8c8350836 0x2e404444558836 0x12044c0b3016a)) (q (w 0x1fda059c25b04b2 0x124a5e9c54b0a9e 0x21f25eac18502fa 0x2f025ebc877093e) (w 0x2f5c4324bd98b36 0xde416147358e6a 0x20042a9887097af 0x168c40a4bdb97a6))) (q (q (w 0x1ea25eec88510fa 0x2b4443e4bdf8a96 0x2162568c86510ee 0x2f1c442887d0b42) (w 0x20542d6885897c3 0xab45c44be390fa 0xabe08b82ae97cb 0x21525f3c393107d)) (q (w 0x2ef65de88110b56 0x16325f4c2850585 0x16412e4beb89d2 0x22142a5886e97db) (w 0x21e4250887e97df 0x2fce040807697e3 0x2fd6415838f1099 0x205a5fbc00f0fb1))))) (q (q (q (q (w 0x2f065e08bd90b52 0x294e3f88a530f7d 0x2f661858287054d 0x22145fcc00f0fcd) (w 0x2fd65fa883c97f7 0x1f325fec1a90839 0x2054437887d0d82 0x98a360c8590ffe)) (q (w 0x1674404426380b2 0x169440a4bff8b3e 0x14b2600cbff10b2 0x243c405452d830a) (w 0x88c10f87d29807 0x301e10d86c0980b 0x302641d821f1009 0x204a605c1a90b81))) (q (q (w 0x204e440887b0b52 0x21f2440c1850b21 0x20a4425886f0dea 0x15c1314c0d90ee) (w 0x30406181d084c7 0x1f8c50087e0981f 0x3c3eb4c1193fa 0x2f045ee4c13907a)) (q (w 0x6b40d7898c97bb 0x249649289dc982b 0x216c43f85ad102d 0x16842d28810982f) (w 0x21542d188089833 0x1f9a60bcc171832 0x138c56c4ac99592 0x1fe425087fa9837)))) (q (q (q (w 0x2a8e5518840983b 0x21ca60fc2090399 0x21a2610c86b09d2 0x308661084e709ca) (w 0x1fba611c249101d 0x308c4994c25849a 0x1ca611c84510a6 0x151c0f681e503f6)) (q (w 0x2d460d38b50984f 0x12625d1c1b31745 0x2142614c49102fe 0xefc4164c2b877e) (w 0xb343c14c2d907e 0x201c1238a52985f 0xa6c3824a538fe2 0x2aae55588109863))) (q (q (w 0x1f8a55acab51079 0x3c3f14b6396c6 0x30d603c81d09867 0x1b0c250890f1021) (w 0x15ba61bc56f0ad6 0x45c30e4c39980a 0x30ee2738a068c3b 0x243a61ec03d070d)) (q (w 0x151c60a4adb95b6 0x172e2e5890e982b 0x7440e5820d0109 0x30ae615886e987f) (w 0x212a603cc071029 0x2f9c4164c2d985a 0x2f8a546ca8d1036 0x170c21b4be3977a))))))) (q (q (q (q (q (q (w 0x203436487de8b87 0x20025f3c85d0f8a 0x21fc3e788170e06 0x196c3e34c4190e2) (w 0x196e40787f910d2 0x1e6244ec9d71139 0x2f8402649d7801e 0x4a609481e49887)) (q (w 0x1fba620cc411109 0x1ef440288350d42 0x8a451b46a19066 0x203412587f6988b) (w 0x2de65bc87fa988f 0x21c22f5c1a50bd5 0x1612624c86b0b36 0x256c3fc4c4b9842))) (q (q (w 0xd3c41c4c4d901e 0x31344e18b78989f 0x3fc3de49c38b12 0x170c4d44c4d8fae) (w 0x2f9442e45c38832 0x26a640f88311082 0x2f963d1838f0f3d 0x221442d85ab102d)) (q (w 0x215c3e34c019802 0x27943f0485793ca 0x2efc625485790ae 0x213c2d3886098a3) (w 0x3156197850898a7 0x200a32ec65d0db5 0x1eec41087ed0c3a 0x214c2d6880e98af)))) (q (q (q (w 0x316e20b894a98b3 0x31763de81170fdd 0x317e417833b1031 0x21143f8811708a9) (w 0x2aca22ac7bf1086 0x81c5d84a2d945a 0x1c263848586840f 0x16145bc84e7188d)) (q (w 0x12b45654ab38b12 0xb5c180833c9597 0x69c10b433d85aa 0x198419e4b798446) (w 0x139c3fb433d8b7e 0x198610f88aa8b7f 0x9ba455c4e9101d 0x20325d8c06100c6))) (q (q (w 0xab416b4c47921e 0x3186032805f0f02 0x318e032806107fd 0x1a4c30c81bd0af1) (w 0x31960d385e0837b 0x7cc32581bd0d3d 0x6f60d2841701fe 0x1ec252cc0cf14b1)) (q (w 0x732633c79d121e 0x205205cc0b90176 0x202261dc87d1876 0x313c4204c69921e) (w 0x31ae40f885d1062 0x31b63c48c610ef5 0x1fba637c1a90af1 0x311a638cc5d1206))))) (q (q (q (q (w 0x2042615c8331856 0x15ac2b784b1043e 0x1542834c039806 0x15c5f6450780ae) (w 0x210c271884697db 0x1fe430e87c6988f 0x1f22639c869101e 0x31d640887fb0c3a)) (q (w 0x172429d4c7790d6 0x31ee0d389ee98f3 0x31f641a84e91079 0x20aa5e7cbcf10cd) (w 0x16d263fc82309d2 0x3a401845b587aa 0x320e1d187109903 0x321641785a7106d))) (q (q (w 0x321e3de86611009 0x23325fec29d17f9 0x7fe12d88cf03fe 0x742644c5a90969) (w 0x20aa645c16902d6 0x1dc42294c8d853a 0x1fcc38188088ee3 0x138c43c4c8f8f82)) (q (w 0x10941f54c919842 0x21f4273888487d7 0x32560c081309927 0x107264bcc3310fd) (w 0x15444634c99853a 0x252e563894a918f 0x321a563cae10fd1 0x7cc3cd48b99172)))) (q (q (q (w 0x1c6038808495c3 0x289a57fcaff0afd 0x1c40e54a5b94b6 0x2012038c17103a6) (w 0x74e41e882f0b4a 0x20ac3e78ab5147d 0x16942824c878fd2 0x219c405884f1937)) (q (w 0x17dc1af4c9d8fba 0x328604c86c6993f 0x328e3e985ad0fb5 0x329642885ad1019) (w 0x1f743ec8b530fa9 0x1f0a653c7df0fae 0xc4c2984ca988ea 0x16d43fa4cab8636))) (q (q (w 0x16d640087ed0fe2 0xdaa656c29d193d 0xe943d44b37966e 0x7c43ce4caf9042) (w 0xa0c0b88a169963 0x52c0748b7f0222 0x85a088c1990292 0x18c410f824714e6)) (q (w 0x1e6a50bc4b50daa 0x266a539c79d048e 0x84c2ac4b7f841a 0x30a402d84989967) (w 0x1a5a5eccbd91853 0x63c52a4cb5820a 0xff41b84a55944e 0xab41a785510ce6)))))) (q (q (q (q (q (w 0x32c6658879887fb 0x1ff24a9c3a312a5 0x106c2f047fd8746 0x32e60c2850c996f) (w 0x13a40a786e70b0d 0x2c0e0828b029977 0x32f641284730f75 0x32f423a84710f91)) (q (w 0x20bc2ce883c8f93 0x22145f78bf8997b 0x2fe665187e297df 0x1f6c3e985a50fd1) (w 0x201c2d2883e9947 0x14c452381a0997f 0x330e14e8c569983 0x130c2218bd90889))) (q (q (w 0x130c55d4bd98842 0x1840318270998b 0xefc20289fc998f 0x5cc02e4405834e) (w 0x230614388c080bb 0x1d12039c37d00e5 0xcac5eb437d8b06 0x2f5e1328cb08e8b)) (q (w 0x2cf2069c54f01a5 0xe445c04b3d8aca 0x2c61cc80b09703 0x32421ccc5530c39) (w 0xf8457d461d889a 0x313e1c78c4e95f7 0x2d3a383c5a70e0d 0x16744a24b4f876a)))) (q (q (q (w 0x160028b6e928b 0x2da25b7c00d16e5 0x16a41154b698aa6 0xabe2a982ae8457) (w 0x316a4efc55313bd 0x6140ff4b738aa2 0x2d7e2cf8b5e83ff 0x172a5aac59f16a9)) (q (w 0x167c56d45cb8b3e 0x316e0d98ca095b7 0x2da452c3931149 0xe3c01040b78a9a) (w 0x11565dc84548043 0x30ea628c58318a1 0x152c65d4c3b8a96 0x14de01585369923))) (q (q (w 0x270a493c34f124d 0x154c0de49c38b06 0x252e2a8894a837b 0x275a5e1cbc31791) (w 0x4c52a49d797a6 0x285e0d48a168027 0xa3247cc55111f1 0x5f424d8bd5061e)) (q (w 0x33c49184690da6 0x164421383df0b26 0x22ea369c4f90aca 0x2e1a110c2211322) (w 0x2d924c8cbb30e72 0x158c2654a558366 0x2cfe2b28b3e8997 0x18725b2c1b31735))))) (q (q (q (q (w 0x11cc157461d8a1e 0x2dce2368b72855f 0x316a5cdc5a91889 0xe344934bb38012) (w 0x2f0e5fa8bc2924f 0xff2009c5ad0025 0x5c50b43fd871e 0x147c227851a942f)) (q (w 0x1e942d5879c889f 0x311618a819c9793 0x6d6005800d0369 0x1eca62dc6c90f2d) (w 0x2132650c7a50b4a 0x138c41a4cbb997e 0x332612a8b9e997f 0x2ce2665c2111335))) (q (q (w 0x1b42944b3984aa 0x4445b3406d8a5e 0x234c6274111841e 0x333e0c18592999b) (w 0x27725cfc259173d 0x179403d4cd193e6 0x23844df81630b62 0x243c36d86670ce6)) (q (w 0x1ee1c683bf069e 0xabe3dc82af0fd5 0x2da22f2c3a50f4d 0x108431749bf8d3e) (w 0x2bfe57f86428c5f 0x52c0a381750261 0x2cb20a3c1071606 0xefc47586d712de)))) (q (q (q (w 0x1e160d4878492df 0x289c28a84e30f8d 0xfd44f9857499a7 0xf062d683390782) (w 0x20a266ac72b0a39 0x335266bc7ff1662 0x23bc4f64cd58676 0x110c14b80f9165a)) (q (w 0x17c2477c229088a 0x58c536895b059a 0x1b7c33988e50d16 0xd3c55b86db0daa) (w 0x29b61ea83bf071a 0x33665468b311775 0x2dea53bc47114ed 0xab45b44cdb8416))) (q (q (w 0x114084864696d3 0x337610883a68c8f 0x46a66fc92303d1 0x5e40a4411b8126) (w 0x1be60f886f899c3 0xa2e174828b0551 0x21ac3e2847d1041 0x224c5c74ce38f92)) (q (w 0x20744d088529127 0x51a672c84f10aa 0x323c42c4ce78416 0x672647c5150676) (w 0xc4617582e90622 0x33a63cf83930f41 0x2764c6809d1179 0x14c429381790335)))))))))) (q (q (q (q (q (q (w 0x1a863508830917b 0x20543e683990ffd 0x1fcc1cc87c0931b 0x30ac4374ceb9012) (w 0x81466f87169857 0xc6c26e4cdf8126 0x16e638e85b899db 0x1c943af878b1145)) (q (w 0x33c60c1849a99df 0x33ce22381710885 0x21d267ac3a30aad 0x231c4054cf7801a) (w 0x201440688071006 0x203c0de87ea99f3 0x6f640687b90fa6 0xea654cca910b9))) (q (q (w 0x1f0a088c1110ffa 0x207c42e87f516d2 0x32a440f4b699082 0x139c44e497b92f6) (w 0x33ee08b889c9953 0x208267ec4731395 0x2f5c3cd4c7f98fe 0x118c196846499ff)) (q (w 0xca419284609a03 0x11944678460864b 0x321e20c8c869a07 0x20d255ecabd10b5) (w 0xacc5b74d0589ca 0x341e08f846496df 0x119423081830a11 0x1f740d287f48a13)))) (q (q (q (w 0x1f342f587e69a13 0x17ae432887d0ffe 0x1192685c2b705c9 0xdaa018c0310066) (w 0x212c40a87ff14fe 0xce3a58bcd10b2 0x20bc402895f0fdd 0x17f42314a7f905a)) (q (w 0x212a686cd031246 0x343e41d8859071a 0x208a554caa910cd 0x20da688c82509ca) (w 0x5fc2314d059a0a 0x100c2ab417b82f6 0x5e40ba846282ff 0xcac19784609a27))) (q (q (w 0xce68780329a2b 0x1be266eccdd0ab1 0x29401c4d178c4e 0xe6c14583850aba) (w 0x346620f85430572 0x1cd2071c0b901c5 0xa9a68dc49d0886 0x1a5c43a810b0092)) (q (w 0x347e1618d029a3b 0x3382690c1af0a91 0x1f12449c893119e 0x33864358ce3144e) (w 0x3382457c1b1115d 0x7dc3cb4ce18676 0x349612c85989a47 0x8fa38ac7150621))))) (q (q (q (q (w 0x4845c74d278832 0x34ae27785909a53 0x1f5208fc11f08cd 0x34b63ed87e3135a) (w 0x13e214842b009d 0x1baa431c47710c5 0x19c05646eb84c2 0x34be01d8144815b)) (q (w 0x8961128acd0455 0x142115c86d0a55 0xa52028c4290856 0x10644324d318566) (w 0xc041fa4d3390ee 0x88c3f14301860a 0x17543b7430590fa 0x4845c245d58ee6))) (q (q (w 0x14ae0b4852a9a6b 0x20fa672cce5105d 0x2144417881d189e 0x15fc375857a9a6f) (w 0x317e62f88368dd7 0x213c3ed80fb0f81 0x10542fc4d3990a6 0x19cc30981d713e2)) (q (w 0x17e62aa834f0c4e 0x34ee0d485550839 0x30e269ec60f1359 0x2bc45854d3f877e) (w 0x2ec1214af188f2 0x9ec140822d02e6 0x9ee01385f08487 0x27322f8c41f1a05)))) (q (q (q (w 0x87413449cd8832 0x8765d8872b0ba2 0x202a19bc33719a9 0x213a2e8c8031342) (w 0x209a44ac82f112a 0x226c3e5482790c6 0x17462e8880e8f97 0xac0138ae50ea1)) (q (w 0x226e0908bac90c7 0x145c28a83030e55 0x33b2181cad311c2 0x15e24d0c44319e6) (w 0x3a40984ae5882a 0x335608b813a9763 0x2242675cceb10a1 0x27f43ef421d843a))) (q (q (w 0x29ec3e2489190de 0x20ea676c80d1042 0xacc17248b99172 0x15c25d1cba3113e) (w 0x1ef410f8b1f159a 0x2b3641d87ef106e 0xd7c33386db0969 0x119a679c7a11776)) (q (w 0x220451c4d4185be 0x12a62548af09103 0x111251cc4fd1a49 0x22e441b4af18212) (w 0x20f464688669173 0x349608a8466991b 0x4145b6830d0095 0x10843d784490212)))))) (q (q (q (q (w 0x16402a8500861b 0x126c07a829f16d6 0x288413440f58aca 0xa7e11481910b52) (w 0xf6c47e8a5116b5 0x1cc2224c5410a8e 0x14062be857b078a 0x229247ec3b51079)) (q (w 0x28861f7884d14ce 0x14c4528c2e110d9 0x149a5b6c443148e 0x110c02c817914a2) (w 0x2c051417996da 0x4fe09f846494a3 0x8a18dc31b0795 0x151c14a407f80fe))) (q (q (w 0x242c44742958a8a 0xa8c17343cb8096 0x273443c488f8566 0x20f455a83629a87) (w 0x33c60758cf09a8b 0x351e4e586e30eb1 0x20ea6a4cce90f49 0x352e5a28859076a)) (q (w 0x215442889f910b5 0x11e425884b29a9b 0x9e40cd44b381fe 0x16042ac81690286) (w 0x330629e81791982 0x1eca6a7c0930111 0xd4441e4d519966 0x189c069879a9aa7)))) (q (q (w 0x1ecc61087590dd2 0xf4c3f940d397b6 0x92c68b86e89aab 0x25c03b495b92b6) (w 0x344c1154d1786ae 0x340c00182b909e6 0x4140e480311a2e 0x305420f8a4b12e2)) (q (w 0x305610687a48457 0x13cc0ea812b1606 0x241c20f890108ca 0x345c48a87f29a2f) (w 0x2ebc06789109a2f 0x2ebe04b845f0256 0xa9c02380e701a1 0x73c09706f2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447574532),(1,113261375897747),(2,13825851550),(3,113262785314974),(7,8855193830495250989109),(8,1139548160517513397),(9,500914421643819638196746900313631535267849),(12,1603340847951945733),(13,68010047216058077268836488),(14,116010557571221),(15,12101964889459450740753),(16,841898362468581613757310509126),(17,13020446866),(22,616563055272628431878146506900),(23,106663500767378),(24,1040455771756970130),(25,42208100588053021401211903950839234630),(26,17717067785),(28,11275534473),(29,13423018121),(30,1035941177416278210),(33,277331515939669825595971338244),(37,13691617436),(38,9371954894728305049718),(39,127008828022930),(40,127008828154002),(41,113812473921682),(45,11678343333),(46,15906611389),(51,13423149193),(52,77078245349856147724796056),(53,1080961229026328744),(54,8892402623398446432432),(55,534854781291855223646099546248),(56,71635791616700342242345112),(57,122609707712663),(61,316950433342788805929655083060),(62,18522734613),(63,873797844385079445),(66,85772108734610),(67,1080978823360118984),(68,65288783471741156182868104),(70,18656706583),(71,18656968727),(77,8892371097102147149992),(78,4381532852081675465720679040745618),(79,963857191877664914),(80,963870386017198226),(81,963870386419851410),(84,8006832785628465406099),(85,117656267776084),(86,60453080139243292447654036),(88,8302003213204337139860),(89,1148531167496429731),(91,4722938493904230006834),(92,828761849185181853),(105,42207857223901414070152894342668681238),(106,19328139297),(111,75263934175139728844816520),(112,1080969475564863656),(113,67706930276905387436548254),(114,1008911880453079192),(115,2497978863056976527838313464469337547511890067),(117,11544125607),(120,819753550150434983),(122,5172603779422606638722159625003180),(125,13134590746069744132137),(128,1315106069726691365),(129,8449626709238943654051),(133,810742502202319010),(134,1026915284316102818),(135,1026919682362613922),(136,616566985757479875799370072233),(137,1026919682631073957),(140,161635054714919),(141,64986552030362042941857945),(143,1071983718196175017),(145,855785096552505507),(148,8523251547150365376687),(149,819750800968704162),(150,1035923583082487970),(151,1035927981128999074),(152,1035927981531652258),(154,10200678404),(158,10920940896786378424337),(159,8523413684433129382053),(163,69521684065389335662633096),(167,15385116041060580737074),(173,114859537995197537136820269),(174,96718788228421268019716133),(175,1148555359436652719),(177,12618104419557713788935),(178,13134644792563942072356),(179,1071985918092066983),(188,72846488526432773200355503),(189,127008761045163),(191,136904298979537),(197,292186494216537481934262386729),(198,139103993340097),(201,1148550410090700969),(203,9335137999664952647873),(205,864788446912544936),(206,1080987069898670284),(207,1080969475564880044),(208,1008921229322191048),(218,107214598996147),(222,318542514637550526616345777508466964471872),(224,1148557009912471767),(231,8744675526429528965284),(233,1144037463540375636),(238,1040440377990373555),(245,1387199403328471093),(252,1085496718316552358),(255,77078208555454890702725301),(259,7527140876319328665753),(270,53171716259623323197391151287437934596),(272,1139548160047980737),(274,38690238422629057160478765),(275,6491133682920758913564140884082733),(277,40047780593684569883580104517807972533),(278,112163139592373),(279,6936804533563976556697),(280,267426182052153898518723575881),(286,138551351550132),(287,32644723813290777065725993),(289,76171071311253015941808304),(303,139650863194294),(304,1080994218402152605),(305,139651869827254),(314,14020088499305169035317),(317,3624067088),(325,8412737733487714943112),(326,13691871431),(328,8449631221636073586838),(330,909835989534924979),(333,1387139475112869893),(335,309519165370242859625922076713),(336,1747451636102004805),(339,112163609419970),(340,8412688185645275299976),(343,886423103283045288725422334016),(349,7379508332947789357108),(353,963883583378350274),(354,1035945575865442498),(355,121509458256066),(357,139654688596094),(358,12987084341976450662417),(364,9187518980837935972488),(370,9187415407944057520296),(381,4686036009553343471669),(384,106390194929471083827011653),(385,4103799921818587251576202434084612124529139718),(386,1135039059573211197),(390,75566534727074790765928604),(392,72543814291113555061686408),(397,130307162087580),(399,963885232645791938),(402,127008761307339),(408,71939609662749818444439754),(410,132506923622598),(411,4103511359879074949004807855857720501133688836),(414,54500619714577705414129178072508858374),(415,1148550410023805104),(419,140203907703006),(420,127006881947811),(421,1148557009375445199),(430,1121519466947551328),(446,126458199531639),(458,8523409194030192017609),(460,1396172513696210985),(477,1121500773102297254),(478,106390194929471083625685065),(480,2535581007549913520267569635270709),(481,102763306749625409194270793),(484,16913268957),(485,9335083949870005190812),(486,1144046262788374758),(492,8302039254095380144290),(499,139653010940118),(501,1126025815018348707),(510,1042376646128261583095898095620),(514,316950433342793315026840731701),(517,594279229125681134248801173704),(520,72543851211628798138712224),(526,292186494105857024639434784818),(535,75566645439072127398961324),(536,13134568225872584024105),(538,38688024574643933265870889),(541,2576145825245948775510752555843625),(543,1085497266528592041),(548,1148554809278390451),(551,911162558709718156508953968688),(552,1324119320389025831),(554,7261682063566814223793992525217878),(565,1080973868778971237),(577,6936876269129219419158338951774212),(586,1071986469458493610),(587,1148555909863891142),(593,5071186779644301834546367811715240),(596,59153181393436004284570718672458481670),(597,1144051209114034302),(601,1042383296179572205836602613801),(602,1711438235534458945),(603,911162558709718157057434427433),(613,139103993299125),(615,132507057823900),(616,6287839159696487450271156013514790),(640,1139548160517742773),(641,968378385838825619),(642,8264898020136545337397),(643,1080995317913796767),(644,76775645036653654744613062),(661,8892402629995650195621),(662,1085497266528575663),(667,6896266883173733652932181782749188),(668,1878069771674361921),(669,1945619916787433522),(698,114852675792881974466060341),(700,1878065922376876082),(727,3800475159739217780742),(728,26105397252),(729,129757876101316),(730,42207613785459501365754790177139236918),(731,102762421346443917250936905),(732,125351037075500),(733,9187379370342488735798),(734,1026943874704900191),(735,8486321998865147748406),(736,34156102471260893316792361),(737,316950432973898969798660358204),(738,3481957),(739,5),(740,3547457),(741,4686036009553142448193),(742,3252489),(743,1747438439814529028),(744,881484038544254334632626659392),(745,1783467236833492996),(746,89468923177520469366997009),(747,1823999633479827460),(748,1909591119768469554),(749,26105479174),(750,1073790980),(751,1139543212245663940),(752,1860051523867394098),(753,2190757759251544708891062984843332),(754,1121521666105090148),(755,3252501),(756,21270224090766322954824792447021391945),(757,41875550210085397077882080171066744914),(758,1256546080431144964),(759,16711688373),(760,1040457421830013086),(761,3318039),(762,3350807),(763,1535792350696718386),(764,573075055113204351490041394429361341784114),(765,3318049),(766,131404995747998),(768,1715923141249351754),(769,3252519),(772,3449129),(774,3547433),(775,3023205),(777,1896080320886358066),(778,1927605518277951538),(780,3416373),(781,3449141),(782,1144042955796766823),(784,3547445),(785,1148555358362853535),(787,3449143),(790,3547447),(791,132506923606212),(792,3383611),(793,3416379),(795,2553742961761676986173387221935310853104115794),(801,140204713017564),(802,3383643),(803,1085493419445756077),(804,129662016957052695708631120),(805,108203546810446375008264233),(806,1878065922376876085),(809,3449161),(810,3481929),(811,3514697),(812,477423346976423942),(813,4746653357707716867150254787346492),(814,943348092852287876447051620393),(816,37783101322573159686742057),(818,2892117),(819,3449173),(821,3137917),(822,1376296),(823,3383639),(825,3449175),(827,3514711),(829,3416411),(830,14020088508101866037301),(832,69823657405494696363671704),(837,3514721),(838,8892371093252514169000),(839,3984960646212582023209),(841,3416421),(842,3449189),(843,1031448572905144484),(846,4103772720333506744267717844506241708694372400),(848,4746653368588418241635777573281876),(849,3481959),(851,562164749229097570219685738810010436157444),(853,3481963),(855,8781690634857973473426),(856,21269940112270350741262677988163846176),(860,3023201),(861,1474612),(864,5111761500860577563344053617000508),(865,1053947874310438973),(866,98967523492005),(867,69520023853916902279889046),(868,1387164214929825833),(869,68915560935102388437794964),(870,1121521663956779062),(871,11363757354887600840745),(872,1121498024120860724),(873,140203505017057),(875,3416445),(876,139103993299137),(881,3137905),(882,37783101282034712505131049),(885,626473226597619456474856554676),(889,14094132197271777501249),(890,13208377722364716834889),(891,12544222869869724082244),(892,93696104744503220824875030),(893,96718788444595699669458985),(895,1062975421308903593),(896,16711753881),(897,38690238422649948082724905),(899,37783101309059611555962953),(900,316951038064047618514278383678),(901,1400684361875603506),(904,136903694672025),(905,911158025053409143213663985705),(906,4868347825002288032416453661073544),(907,7932955736791659724953),(909,37783101282035265012670537),(911,292183471200949118516110704662),(913,112712828297396),(915,1966192),(916,9335178530961617600716),(917,34154958601973392925048836),(920,139101912670389),(921,96718788228417968746569760),(922,1135039063198040173),(924,139103322218668),(926,127006882062499),(928,1040435979809480854),(930,1004422027338637506),(933,139652339515511),(935,115459500142646900101660766),(938,12544240884268300673097),(940,115459500142646900101660782),(942,8523251547150365376681),(944,13208440776058035019814),(947,819747501359243321),(952,19608344260406572436250161416688418824),(955,2109625644049796111800783270625302),(959,136903627645081),(962,38690312232141494225092663),(968,1135037413930598557),(983,130307900350620),(996,1080973873006846055),(997,1117018063188664425),(1010,792320314938127972792055300137),(1022,136904298537113),(1033,1135043461646909569),(1043,1117018065336148073),(1052,103366958029716727928602697),(1060,871543943390403566051168690241),(1067,881484036773222742188341633092),(1073,12618536781614682906631),(1078,8449626722434090123464),(1082,8449626707038980866210),(1088,9408965501208672002223),(1089,96718788444595699803660329),(1091,9187519002281500098761),(1092,1040457421293019305),(1093,7969961829224420925593),(1094,9187383865151929393302),(1095,8523427200731180458120),(1096,114857251058329800143585372),(1097,594283459775627856707971170440),(1098,1026943873765343301),(1099,1076483471210889374),(1100,14020102025498287677493),(1101,1071983720276615337),(1102,2596462901704762542436816211296294),(1103,8523301092793580413097),(1104,3383607),(1105,342297762009759748),(1106,2596428234849711257023324615254089),(1107,3121521),(1108,767558491468922935149192429609),(1109,8633940987450963583040),(1110,136902687924377),(1111,1126025815018365091),(1112,139104999809227),(1113,8634112177563251892320),(1114,14020097521898660306997),(1115,130857387475139),(1116,623994323982949546290525831252),(1117,139101912703165),(1118,8892393607402158915752),(1119,136904298659993),(1120,13826089157),(1121,107598235323386772274618404),(1122,136903627448473),(1123,33249445000048516363100233),(1124,1387177408465379364),(1125,16711950551),(1126,1121496924677259414),(1127,131405465313438),(1128,26575241222),(1129,3137879),(1130,2576158206761961917238938274676798),(1131,16711868617),(1132,1711436584387616821),(1133,139103993372860),(1134,136903694753975),(1135,16711688375),(1136,1531272257656758277),(1137,16711876665),(1138,3383679),(1139,37783101309058509292609577),(1140,136903694655657),(1141,3416405),(1142,16711688361),(1143,39216871107040934751104443815769333813),(1144,2924885),(1145,2190757759251544668354817846444052),(1146,3514709),(1147,1135033556780425301),(1148,6287802019076534844875420710600708),(1149,127008760520743),(1150,139646433239133),(1151,14093889002893308862529),(1152,16711590057),(1153,11437512784544570728486),(1154,7140002437648148920501009392509001),(1155,130857387729094),(1156,1148555360108077246),(1157,139104127590556),(1158,1391677162620862514),(1159,1711438235534327873),(1160,1121500773102297238),(1161,1711438235534458965),(1162,16711606453),(1163,136903694672053),(1164,72542633555358955729092744),(1165,2039897),(1166,1004420376862843026),(1167,139104396091548),(1168,136903694753973),(1169,113262516822174),(1170,948300759888230020211754573897),(1171,38689352906868021235679305),(1172,1071983720075550921),(1173,1148555359436914895),(1174,1148555359436857551),(1175,1085481873298743472),(1176,1720445434923245630),(1177,14093889002891899494462),(1178,1071983720075288745),(1179,2039865),(1180,108203214755541699464314918),(1181,2596457948433337581058570909794372),(1182,103367511445549738097262662),(1183,4722929483404359933988),(1184,316950432383391463865967853604),(1185,14130692406402655993892),(1186,12987079853770187407440),(1187,596759340776688951028031488162),(1188,8191327264458147291289),(1189,272378244514564320618258964530),(1190,136903627571353),(1191,136903627546777),(1192,72846304045465841240965282),(1193,136904298635417),(1194,16711590041),(1195,89466672332403930195853320),(1196,9187446923243293974664),(1197,316951037805685090348719054870),(1198,2924855),(1199,14093884482798926438455),(1200,16711868569),(1201,115457138711701987074252855),(1202,1148555359436677295),(1203,1121520016703365301),(1204,1148550411634622630),(1205,12885426180),(1206,8523224525002509672598),(1207,1032511212105684937581129293909),(1208,1085494518957662415),(1209,1572928),(1210,292186494216551001529841647666),(1211,8781690634857973399710),(1212,140204712902846),(1213,1035953272043929705),(1214,1080989268317634665),(1215,127008962543780),(1216,9371972920119112048681),(1217,1085494517749383343),(1218,9187505488726120464470),(1219,1148557009375469775),(1220,2535581005434330242943113635471401),(1221,8744810658610559033516),(1222,93701049043938105942311015),(1223,106389641527147772961693761),(1224,1139548160853287093),(1225,125909249695949),(1226,8523224525002375504008),(1227,7017978670445036369236735538806788),(1228,127008760520775),(1229,136902688047257),(1230,106390195001530327400898633),(1231,936859236700323909),(1232,76171182126845240645755076),(1233,1071980967269023828),(1234,12618104424505583263766),(1235,30528513202534481903271940),(1236,38219929798104751717888010639255470130),(1237,126450682921004),(1238,911158025053409143213663985712),(1239,1121499673590669476),(1240,11437512786193838170134),(1241,911161652015353446086694477872),(1242,11363865418738669363250),(1243,1148555359906414687),(1244,316951038064047620163478732892),(1245,132507124736176),(1246,1711438235534458977),(1247,125732085710593518691868713),(1248,9187302805307043135638),(1249,7748474750543039901385422208417886),(1250,12544200349672563974212),(1251,1711436585461710945),(1252,140203706269907),(1253,911162558709727166457323200553),(1254,2393589282928149510924449589280818),(1255,14130620340011451170884),(1256,12544240887017348177993),(1257,3449191),(1258,3137847),(1259,594280738807035956261507039359),(1260,292186494216551001530043015218),(1261,871548477452536443168008888393),(1262,871548477452536443168008872009),(1263,108202919607636519910039593),(1264,136903627710648),(1265,9187518998432739565704),(1266,13134568228071808999492),(1267,2892073),(1268,140204511314031),(1269,1387141674337476644),(1270,11363487116369903132708),(1271,292188005373825520915821674546),(1272,103367511432038939215175750),(1273,3121505),(1274,316951038064011588616808267831),(1275,115154796297076621940506660),(1276,115457138711701987275890782),(1277,2892119),(1278,1711438235534327861),(1279,103670111835338168452448288),(1280,14020102025498623565916),(1281,136904298733721),(1282,14363025571),(1283,14093889002893308969025),(1284,1040457421158785193),(1285,99136086627477145067790406),(1286,3481969),(1287,140204713033950),(1288,14020102025497213935669),(1289,9224435015574619766895),(1290,3023169),(1291,2596457946921036486792379346583558),(1292,115457138711701987275923518),(1293,2231322579063310946033274303692870),(1294,1148557009375518942),(1295,1126024165750923445),(1296,42207329618776995811969894821321678921),(1297,9371999957110039224429),(1298,2596457948433116220129686395174985),(1299,911162558709718157057434591273),(1300,14020102025498220863580),(1301,2109620692289786548737523050905636),(1302,139650863120447),(1303,128658297356387),(1304,1855538576176357417),(1305,8191322758108935610527),(1306,292186494105857024639636152370),(1307,14020102025498623565884),(1308,9408965506706229878959),(1309,136903694753945),(1310,8523413687733207998630),(1311,17282012711237931407257788833354653737),(1312,1531274456747122756),(1313,900803495136501829),(1314,1148555360107946191),(1315,132506990534832),(1316,132506118119600),(1317,129757876101284),(1318,115460902140262185182421086),(1319,1053965466496483421),(1320,963877534856102039),(1321,767592345487634866357978972216),(1322,968378385771577491),(1323,9224430507026988785826),(1324,1004408832393609375),(1325,500916914047733688568828554186770880708612),(1326,8634103147275058257974),(1327,14020088499304699273269),(1328,96718788498638894929469488),(1329,1004421478052601992),(1330,7379454296350136082472),(1331,139653010866271),(1332,4295237638),(1333,3121463),(1334,2596462903820678032310628021444661),(1335,1878071421746978869),(1336,8523413693230766112934),(1337,105565331324991),(1338,2031632),(1339,911162558709727163708074434608),(1340,52778772856838),(1341,7464243680950084929600145395818537),(1342,2080894),(1343,115460680878417993651970132),(1344,127243169171122159901884489),(1345,15385116038861423263794),(1346,8539926920797524593383826185142322),(1347,12655042965143963943006),(1348,1121521664493650006),(1349,16711606425),(1350,123159665246297),(1351,139654688333950),(1352,136902151184438),(1353,3689691127900639641604),(1354,127008962281541),(1355,1121522763334205504),(1356,1144039664039944292),(1357,139652338999380),(1358,1031448572904923299),(1359,69219342002078829679804583),(1360,123160135041213),(1361,1053967671492370518),(1362,136904902778986),(1363,8855491103255029473344),(1364,9372026982013183320164),(1365,8855473088856519991360),(1366,8523364151435908554902),(1367,1531292598688981012),(1368,292186494105857024639434637348),(1369,63475789125049799631424292673255555166),(1370,139652339056723),(1371,14020097521897586565173),(1372,1071983720276877476),(1373,129758144536740),(1374,9372026982012914884704),(1375,8855473082259450224692),(1376,1053941275630002228),(1377,1711438235534270524),(1378,1835104),(1379,76775054497614274967167028),(1380,5111761500860577563344054422667316),(1381,51177813408822986961761206062419066884),(1382,5111761486351401404361184868204609),(1383,1071983720276877513),(1384,7221161813223977782576908910477380),(1385,13577380161132323209233),(1386,1445725857519599676),(1387,16711950537),(1388,309519166034519324153791029289),(1389,4686036009554216190017),(1390,115759369887351677789863984),(1391,15435874308),(1392,819738698890780713),(1393,1080969476504428716),(1394,1878125847102767154),(1395,13023977845516898148405),(1396,1540300897455366166),(1397,72846599242925462586622112),(1398,136903694672041),(1399,136904298799288),(1400,1062975421308903597),(1401,14093889002893308969047),(1402,6288116494233228545185136960225321),(1403,8855491124149307170868),(1404,326709956503908519316756035667625572450356),(1405,1148555359034024095),(1406,1148555358362935455),(1407,9408979025752724570293),(1408,16711606441),(1409,125906430894243),(1410,7084364974251701674038),(1411,125359560949957),(1412,114852675792884724252024917),(1413,13134644789265474297892),(1414,7768729923045614214247655920017490),(1415,1121500773102297111),(1416,1148555358832697527),(1417,1720444883153985591),(1418,1026915284316119205),(1419,14020097521898660569173),(1420,1927605518277951541),(1421,93696104703966975753502742),(1422,1035945576201044167),(1423,11806479219254303842345),(1424,1126024166019317923),(1425,968374537346662553),(1426,116012302827723),(1427,1040455772025430179),(1428,136903627792583),(1429,11363757335096324431908),(1430,12544348973408069525572),(1431,14094172730220193169518),(1432,136902688039065),(1433,1387144423049437220),(1434,8855513644349823500479),(1435,846786653651262990050517975044),(1436,1148555359705112751),(1437,1148555359705350351),(1438,140203504885967),(1439,140203504623791),(1440,292183471532995018192094543922),(1441,131956429430987),(1442,15033409629),(1443,864796144030826647),(1444,819747495520706613),(1445,316950433342838351573340012594),(1446,12080275508),(1447,12987084341975980875856),(1448,12215287859),(1449,32644797613788317623165001),(1450,4686036009554081988673),(1451,314472437348890322047164989490),(1452,1071983720075288751),(1453,9187491980683735875782),(1454,1715922041469313092),(1455,38388006945223346661892151),(1456,968380583385489559),(1457,8855491096657825472564),(1458,1148518521434792083),(1459,136903694753961),(1460,7261672159442037112016972511215714),(1461,105014904578210),(1462,72846488526432773200355504),(1463,8523301092793513304232),(1464,1076460377775333538),(1465,13208364209366677250121),(1466,1445725857519599681),(1467,7933050311282644942999),(1468,1414199006632255530),(1469,8449626700441978290345),(1470,631424985500184197436768764054),(1471,136902688022681),(1472,1540287703919812681),(1473,1071983718733037726),(1474,1148544912465666214),(1475,1139548160853246133),(1476,314466392129451398698222796850),(1477,127008827957394),(1478,1148547112495603902),(1479,72542633555360055240736904),(1480,8523364145386782736542),(1481,8892402626147359522972),(1482,8892402614601413673128),(1483,1558357077809397842),(1484,1040449724778561682),(1485,14020088508102268690485),(1486,6088002073802106667061),(1487,1148555360107684015),(1488,1148557009375183023),(1489,616563962704952987687299997855),(1490,69823399110542519071654035),(1491,13020618931),(1492,1148540514955804839),(1493,860287595661549730),(1494,130857387729062),(1495,338960952825397771341966252884167255908499),(1496,1035927981531652261),(1497,8486470648993630453907),(1498,114912388489410),(1499,119311038980290),(1500,126458199982199),(1501,123159664853081),(1502,1080987068757188733),(1503,139653413519479),(1504,1144046259633397885),(1505,5152301559453337568281039991611486),(1506,1144037465016746073),(1507,1144046261780881533),(1508,1008911879848861821),(1509,1126026914529951907),(1510,9372081019710214209631),(1511,9371999958216395841636),(1512,128658296299604),(1513,126456052047991),(1514,9224435015574619676847),(1515,810731500172943415),(1516,1139548160450666696),(1517,139653413257335),(1518,1144052859924906113),(1519,126454038782071),(1520,1144052859925168257),(1521,1135039062526656641),(1522,963880281621340245),(1523,93095774639526633083830374),(1524,963883583378350277),(1525,115457101777675395225337918),(1526,113812339941558),(1527,628949711139081983548963422332),(1528,9372026982006338330733),(1529,7748447760357637931155),(1530,1144031966519083097),(1531,594275903029916456262531203158),(1532,8855446067262312685620),(1533,628949711138856796967840743542),(1534,2393591759715180745847899964383287),(1535,1008911878305341565),(1536,1144052858851164289),(1537,114856808327471428929560668),(1538,105565196886077),(1539,5111761500860577563344053617000501),(1540,138551350689853),(1541,4169446102448839516201),(1542,886441239310459122617369034876),(1543,995395035397914781),(1544,114856808354486429624016988),(1545,76775644793424633672941652),(1546,1121519464934187104),(1547,1144046261781397633),(1548,1080969472343269473),(1549,2535581007550282500193285631811625),(1550,8855491097757337100342),(1551,9187347846801680384148),(1552,1080992568865448047),(1553,945856920439583206733494870122),(1554,100064081641535),(1555,67405510600343111440179366),(1556,9224435015574619766949),(1557,114857251058353993694576742),(1558,1135030265761734742),(1559,12987516704583108460561),(1560,1387207645035118597),(1561,72542190761419400587165808),(1562,846776247694688277),(1563,114856808354493026693783644),(1564,14020390286112351821916),(1565,945862361195968168547245326439),(1566,569519521424225365398325313686),(1567,75262569062031781012930706),(1568,5152356033651359663284003149971582),(1569,76776087785529170160058486),(1570,1080994217730908366),(1571,8855473100950074122326),(1572,9372026979807516401766),(1573,945858734197319532561046618206),(1574,810740298682105893),(1575,12618036868861838139465),(1576,945858734197319579840113795166),(1577,8855464099249585627236),(1578,9372026984762365960366),(1579,767592344971126032294111789128),(1580,8634085138374375383146),(1581,11363951037712144277557),(1582,819747498071064615),(1583,1080987069293690961),(1584,99139812883294132015538193),(1585,12987084341976316444689),(1586,1860051523867394101),(1587,14020660508688674455644),(1588,114856217869496299064918108),(1589,846820508518507127098233831512),(1590,99140403674553777119756305),(1591,1878065922376876087),(1592,767577836680365726217831694392),(1593,767593555003750291345859592298),(1594,767595366990482119991485136999),(1595,767595368392479713289621651568),(1596,1445720358149308466),(1597,292188005373825520915821674549),(1598,1144042955662483540),(1599,9371999958214516793416),(1600,106663836426386),(1601,136904298651801),(1602,1080987064529297492),(1603,2832485955153824606637253303839085368800116821),(1604,1711436585461710913),(1605,815249400968618132),(1606,1144039663100477509),(1607,33617347857430687902074820304709794988844655632457),(1608,38690312182604646297616434),(1609,9372081028500267327591),(1610,1035932929870848162),(1611,76775644793424633672941680),(1612,2393591759715180745847899964383282),(1613,67706044576450030565072949),(1614,628942456993697348629369372772),(1615,292183471348527576355487383602),(1616,1144037460856021057),(1617,9371954901326180130868),(1618,8486511185784698970214),(1619,569521334739100242753012596788),(1620,21270224090766322954667145566859182118),(1621,132505983885488),(1622,2393574426740909934672784568950834),(1623,1121522765615906888),(1624,864790094702649399),(1625,16711491737),(1626,8449626709238943752355),(1627,15237542088470904324146),(1628,9372022478413690945727),(1629,9371954913421613342806),(1630,1144037459312484436),(1631,1053904442661593172),(1632,2821385952487622463518489997303728787819135141),(1633,51512250286108380828085156059334484037),(1634,139103993372836),(1635,11806492703664571351057),(1636,1148555360107765935),(1637,136902688120985),(1638,14130669882906021371977),(1639,1148555356685066407),(1640,943348999731088499112158077001),(1641,61149234305939927640020375529025306689),(1642,732891939128536614101915607048),(1643,9298280493577790881846),(1644,1121519466880360537),(1645,9187509997278986649769),(1646,9187487474335262245057),(1647,75263565298804501731590297),(1648,4103663825821240535691101677425721447314694209),(1649,1080990367829262441),(1650,107603253436825049297911904),(1651,75264118804708954893262984),(1652,109961364119641),(1653,93700237531319549295919200),(1654,500933863469457575034460376672090383499361),(1655,128649974612012),(1656,75566534713553545113993383),(1657,37222724694005288079933051872731496513),(1658,16711950489),(1659,8449626707039987597480),(1660,569521334739100249350216712256),(1661,21270224090765416260302434594978152489),(1662,911162558709727166457256091689),(1663,819754098429009977),(1664,127008761307302),(1665,1040455772562571422),(1666,1080992561953103956),(1667,1040455772025512105),(1668,1026920782679015475),(1669,75264155603635255375331496),(1670,1040455772562514078),(1671,1135030265761988697),(1672,8855491107653075984456),(1673,127008761061551),(1674,127008761438415),(1675,616566985868178367834611949664),(1676,9187519005030279094440),(1677,9298240005718211592301),(1678,69219342002085427152224418),(1679,69823804974949734934921374),(1680,1126024165750907027),(1681,756688304644497461),(1682,130857387474983),(1683,32644945187730460462456873),(1684,594281041407443764039315169416),(1685,1148555360108077278),(1686,61149356139068597086622279200909197360),(1687,7379490355938111815832),(1688,69823804956933137469309123),(1689,1135035764259651683),(1690,9408879922918737764521),(1691,103371644088248678528843870),(1692,881484038544362414430305001568),(1693,267426484283635823223824220215),(1694,883923344189130777165883252784),(1695,114855037223832386125176917),(1696,8781690629910708166822),(1697,345765767266425982106298190189265083220018),(1698,102768066577072519698219028),(1699,261367100328647748480853699220850537406505),(1700,123158725328985),(1701,16913268829),(1702,7748509414678930763155848817279070),(1703,534855083523314641897801269384),(1704,139654688219262),(1705,17046683731),(1706,1008906380612722742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1471775,get4 s1471775 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1471775 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc073822b0ab9 0x107c22182b9129e 0xf741cb838281cf 0xe0e0d78bf28457) (w 0xe0c267825f01cd 0x2e4404b88cd0456 0x118c23284ef09e6 0x107c01883570bde)) (q (w 0x2b3c4368b9281cf 0x66c5d7822b0706 0x191c2f78055012e 0x107c4b881af19b6) (w 0x232c036422b86ae 0xc46782b91a26 0x25c4073822b1a06 0x1d3a001c41f0062))) (q (q (w 0x1d2c01980e7961a 0x241a019c7a10f66 0x260a115c41f128e 0x352c01943839a26) (w 0xce600834d14ce 0x25a401985671a41 0xb7c31783830256 0xc2f783a705ba)) (q (w 0xaac2ab838b12aa 0x6bc66d89150456 0x3402019c41f0062 0xc7c16183830256) (w 0xb742ef803287bb 0x155c11583dd0742 0x6bc66d8003122a 0x240a001c41f0062)))) (q (q (q (w 0x1d2c3138031945a 0x1ec42cf879c8067 0x212c2cf880687bb 0x20541dc88048bbf) (w 0x101c20480c490db 0x7140e4812b0706 0xa144bf8443099e 0x1a341d3841f0ab2)) (q (w 0x8ac15989550aae 0x133e0018901122a 0x133c23184ef0acd 0x152422184cd0c5e) (w 0x1564142897f0386 0x240448a822b051e 0x33ca001c41f0006 0x216c41e8ab5077e))) (q (q (w 0x8ae14b8885102e 0x1ba458b8bcd0e9d 0x1d2c31286270dae 0x251e481879a899f) (w 0x1d2c3d08a2d099e 0x2c362788b94899f 0x342ab82dd0d2d 0x107c0018105088e)) (q (w 0x345c267822a962f 0x2c0c10681fd03de 0x119408a849d088e 0x292c2668c01083e) (w 0x241c2778003020a 0x1a5a115c5ef162e 0x41411584cf91ae 0x8ae001841f001a))))) (q (q (q (q (w 0x155c11583a10d2d 0x107c001800d020a 0x30fc0b982408007 0x8ae0d680090f22) (w 0x106414e847b11e5 0x1fd43fc87b70fda 0x163437486270062 0x1e843a58351145a)) (q (w 0x103c03c83cf0f66 0x1cc41e380d703a2 0x1484115891f09a6 0x254c00185ef093a) (w 0xe2c48089151196 0x15640f785570742 0xc627784e1035a 0x71c04280c10b01))) (q (q (w 0x1cc41a188bc810b 0x21604281d1046e 0x219206bc3b90e11 0xd8c0e3c829053a) (w 0xf5c2ef422b955e 0x2212120c5870b1a 0x159c5e543c79446 0x6b404288cb06b2)) (q (w 0x254c48085590012 0x29743ff43598bde 0x45401883588acf 0x119427784f1119e) (w 0xc619a842b08c2 0x11ec14e859f0b85 0x1edc3f687ff0ace 0x1fac3fa88010ff2)))) (q (q (q (w 0x167c3d843598fde 0x11ec0d489748b87 0x2ad443c8867078e 0xf1e4158c8d0f9e) (w 0x119c27085c30eb1 0x18b43748903022a 0x1e740d4853b0c26 0x20b22e1ca2d0e96)) (q (w 0x170c467c35306a2 0x15640f78951082a 0x17bc1ac83c712a6 0xe8419a89150e96) (w 0xc46589010aae 0x212c1a785c292eb 0x1e7410f87ff110a 0x17bc2e1c9751812))) (q (q (w 0x15640f788cb12a6 0x24040188951082a 0x60412e4975922a 0x16442c9846707c2) (w 0x26442f7897509de 0x240401889510a7a 0x234c1204031922a 0xc7c02c8b0c8483)) (q (w 0x5c4294425d8586 0x10ac0958b1502ea 0x170a469c46108ce 0x254420a853d1322) (w 0x13bc2ac81ef12a6 0xe8412e803111a6 0x24042f788cb0aae 0x2c9a2e1c003122a)))))) (q (q (q (q (q (w 0x97401885c30856 0xe8448088cb0bde 0x87c3ff40318aae 0x97c068425d8fd6) (w 0x1eac20c87a68b87 0x10242e1800691a7 0x14c427784f302fe 0x43464581710a52)) (q (w 0xc2f781c30392 0x2c05085590aae 0x254415e89531196 0x2454480800d0852) (w 0xee452040078062 0x43614e88eb0143 0x258a0e1c3d713e1 0x1b9c0e188070bbe))) (q (q (w 0x1c22086c10d0ce2 0x92c2cf83b9094e 0x43608688031046 0x202c0e1824b0481) (w 0x1d2c3d0810d130a 0x4361c587b10b06 0x23cc10c8b051869 0x159c1ac847b053a)) (q (w 0x1fbc3fa87b70fda 0xd6638589028483 0x5cc61f8a2d0346 0x26ec29484df0f22) (w 0x118c08a812b1a26 0x17bc120810d09c2 0x2c2ac81ef07de 0x1ec42c1874b000e)))) (q (q (q (w 0x10a44a882ab119e 0xe2c1d08031001a 0x232c48a89010aae 0x254c469800312a6) (w 0x5fc2cb410d8006 0x118c09581810706 0xf1c400417389de 0x155c1d08003021a)) (q (w 0x3421481730e96 0x232c48a89010062 0x1b6c1ee8912821b 0x1ecc3d887a10066) (w 0x1fc41eb8b548067 0x1ec43d980330fd6 0x4ac6898529093a 0x4342758463022a))) (q (q (w 0x15640f789530bde 0x3421481730e96 0x232c48a89010062 0x19e431689468067) (w 0x2a8c23d8bfc821b 0x21043df87f11036 0x118c08a810c8483 0x19cc374858d09c2)) (q (w 0x254415583d70386 0x6a420c85f6821b 0x200443c88671a8a 0x1e4120810d191a) (w 0x127426a8577005a 0x28b446780850f42 0xcc4c885630a82 0x10a400381730e96))))) (q (q (q (q (w 0x7bc018800b001a 0x155c2ac838b0742 0x254c46589151202 0x155a003c0030bde) (w 0xc64aa8007074e 0x10642fc84eb0f55 0x16944af80b70dd2 0x1e843d387a30352)) (q (w 0x1e6c3d987a50f3a 0xce5338bbb145a 0xc45bf855903de 0xc600380030bde) (w 0xd7a042ca810dd1 0x2de41788951a92 0x138405b8d191251 0x1b5433388e50b0e))) (q (q (w 0x352c1a88c690db6 0x2164001882f129e 0x20243f9824b0a9e 0xc442d85ef000e) (w 0x4362f780071802 0x1e6c2a783d30b95 0x25cc0038d4b129e 0x4343d887b30bde)) (q (w 0x212086c031129e 0x1e9c3cf8b1306a2 0x1e943cd87b30f42 0x253c00385ef0f3a) (w 0x155c1cd838b0006 0x30542ac40858062 0x158457f4173800e 0x1e820e1c3b31a96)))) (q (q (q (w 0x70c018894f076a 0x2542018c00702e6 0xc20b9c429050a 0x14c5c14031922a) (w 0x13e215804f00a2 0x7f42b485830219 0x319a029c5590416 0x8342b480310bde)) (q (w 0x5d429741c38ab2 0xaac1998467172a 0x19cc345836b07ea 0xd4c0e186db0dbe) (w 0x155c27785550716 0xc42f787b30f36 0x1564106820b03fa 0x1d543d0405380a6))) (q (q (w 0x235c1c586670f3e 0x1e8c0e185570db6 0x83401880030f4e 0x432029c0530ab2) (w 0x15a42ac820b03fa 0x684024819a821b 0x1545ca82df00da 0x14f424b8bed1a1a)) (q (w 0x155c2778d2b0b2e 0x82c0fe80070bde 0x14c1e7810d0ab2 0x156410680070f4a) (w 0x3a40a08d1c80a7 0xafc567841f1572 0x1924376410d920e 0x70e1d08b668343))))))) (q (q (q (q (q (q (w 0x1e5c3d4843b0f59 0xe417643c78352 0x11921eec1070882 0x107c483840996e2) (w 0x125e5ba8a608877 0x278c49483230a11 0x31c07144df8572 0x8340d589590e2e)) (q (w 0xc40fe808481c7 0x129425b40318ab2 0xc6e130831a810b 0x12961bf80cd1a05) (w 0x12de2ab839f0f3d 0xf622b3c1ab16f5 0x22dc23283950306 0xaa4145800d0512))) (q (q (w 0x2ec40a542898572 0xaa617e8a928517 0xbf61a889cf1625 0x153457483d7150d) (w 0xf662b28590872b 0x128a2bbc41f08c9 0x2202251c4c30842 0x12c44de45c387b6)) (q (w 0x2bf400245df8b4e 0x17e659c8b3d0bef 0x1e843cd829d1a75 0x2742324c7a70f46) (w 0x298c18846658cca 0x199633289dc8e17 0xdf61be89f91085 0xb602280c10059)))) (q (q (q (w 0x1652022c1fd0399 0x7365f68593065e 0x155a3aaccbf106d 0x316c3d34791880e) (w 0x178430b88818f3a 0x96c00248f3919e 0x251e18b87289207 0x130c2b1857b0886)) (q (w 0xc5c51e49518842 0x257e22284430282 0x9745168add0eb1 0x2bca12ec8010fd6) (w 0x258e40087f10e96 0x25ce00283df1675 0x252a4bacafb1672 0x2c6c3a1494b86a6))) (q (q (w 0x126a4c8c0270052 0x1314263828d16d6 0x12414649bb8aca 0x26ec249849116d6) (w 0x34d400249bb8aca 0x4aa4e7c25904b6 0x133437f49d181d2 0x7ee0fd871693f3)) (q (w 0xf9415c811f0009 0x14f42c9411f87c6 0x1238bc25916b2 0x1f2c0908d3516ca) (w 0x164a3e5c87b104e 0x1c5c29e800504b6 0x288e0ef8558904f 0x28f64be8b850b26))))) (q (q (q (q (w 0x34a40f480a70075 0x48469a82030aba 0x1f2c4138a3d11da 0x1514214804f083e) (w 0x1e5a0f4c7170a7a 0x8143d687a708f2 0x1f2c12d809503ce 0x25f435789770366)) (q (w 0x7a60f489350e2e 0x1e6c3d48bd70065 0x1ba4309879d082e 0x1e9c0d381b70e9e) (w 0xce467858314ce 0x1bf44b585831941 0x1db409a40338066 0x1b4c3d446af8dfa))) (q (q (w 0x1c5e20c84170f56 0x120fcc42703f1 0x1eca278c4f309e2 0x123423047cb8efe) (w 0x98403884da891b 0x136e0678a3280e3 0x248a413c3550045 0x11a65cc846909b6)) (q (w 0x1c7226dcc5f07e9 0xf4c427471d8032 0xf4c417496b90ce 0xc3c146848c9467) (w 0xe543d1430f884e 0x13943d543958f66 0xe0251ec7b3091b 0x224a252c385094a)))) (q (q (q (w 0x1252449cb8f00aa 0x18044de4a5d851a 0xd745ff4a63876e 0x17e21aec85b10b2) (w 0xc640e745f98aca 0x73e20f897f088a 0x154065812d0775 0xc660d581fd0d8e)) (q (w 0x20f44178c5f1289 0x105c2378438928b 0x2a063de88311066 0x205c40083990f9d) (w 0x29365268a8790e2 0x2ad63ea8c4f0fb1 0xcda56eccb30f49 0x154c238814f0d6a))) (q (q (w 0x1eac3b687370b5a 0x1e743cf87ad0f52 0xcde56e81a50dfa 0x20e235cc6b907e9) (w 0x233c546898f13f6 0x27ee40c882f105a 0x16540af83e50009 0x19943d643e5925a)) (q (w 0x2b7660b87a70f3e 0x1be411385ed011d 0xef46178799034a 0x189c34585c90dfa) (w 0x1ba437686ef0c36 0x1ecc2a7824b1626 0x1e743cd8ca10f3e 0x235c1b38b01158a)))))) (q (q (q (q (q (w 0x15640f781c1118a 0x23143d085570716 0x200c452880c844f 0xef640388091022) (w 0x21ac410866510b9 0x19964f0803a8bdb 0x27743ea88ad0f31 0x1be62a585ec8ddf)) (q (w 0x103c02e83c500e1 0x13ec191826100d2 0x2c44507859503fe 0x1a62b085010746) (w 0x207a038c4db105d 0x28820ffc8610bd2 0xd5c4134261876a 0xd660d48358878b))) (q (q (w 0x694218895d1151 0xee45af44db83e6 0x1f443ec87d707ae 0x15aa413c7d30fd2) (w 0x332c3d946018c02 0x288666e855692bb 0x25761f7836712ba 0x216c57dca030f65)) (q (w 0x3204222495d92ba 0x33da57ec00d0012 0x34042328a7117d2 0xb0c18f892e95ff) (w 0xc7e02d84948587 0x2f62497c3e10009 0xc5c2514b058ac6 0x158c264857b1162)))) (q (q (q (w 0x10842b18c288947 0x12c0b784448993 0x130c46d857b0186 0x2012586c5630842) (w 0x5dc0354b15959a 0xea141c27d0506 0x51c2ae844705c6 0x108425f8444828f)) (q (w 0x8be106822e85c7 0xacc0ce8323120d 0xa1421d488f911e 0x29ee23e8a7a962f) (w 0x10ec68e82bd17d1 0x21d42ac82150e02 0xf7c49742bd883e 0x16043c88530925f))) (q (q (w 0x49c085816f02d2 0x1c2ac821515fe 0x111467a8ad71196 0x2bfa3c8c41f099a) (w 0x232c56b84f313a2 0x237c2f788ed032e 0x65e20f84cd088a 0x2bc216dc2db1769)) (q (w 0x2040114af189b2 0x15fc26c87389637 0x30c1864b278afa 0x130c26588db0022) (w 0x2040e840118ac6 0x1ce43214081835e 0x16041a18730861b 0x2c9a1a1c739117a))))) (q (q (q (q (w 0x242c18644cb8ac2 0x8de26582370472 0xc360d681af0045 0xd0c5b681790335) (w 0x13342f785570c8e 0x5a40cd434393f2 0xb1c225417982f2 0x8ec394816f0846)) (q (w 0x13342bd80c30e46 0x42a0b7c4cd0afa 0x112c221843f084a 0x22ec11983170626) (w 0x13342bd857d02de 0x9e4163858082df 0x23b45108b6d0d1a 0x14f422188df032e))) (q (q (w 0x65e2ac8557099a 0x1e4414281410aed 0x16043918cc1054e 0x133429e8443088a) (w 0x5bc0cb85590aae 0x5a457e810a82df 0xb745b68465027e 0x292c2d9855715ae)) (q (w 0x2a842be413f883e 0x8e448541978af6 0x281a119c501164e 0x1d9c1e342a78b46) (w 0xfae50283ea878f 0x110c61483251181 0xc962b184c3198a 0x10fe00684251969)))) (q (q (q (w 0xae456783230621 0x2dda265c39b13c6 0xc441c0838700ae 0x41c48c43118e16) (w 0x41c37f814b02da 0x22920a5c41f0416 0x128c586416d87a2 0x2cfc31180048947)) (q (w 0xed40d04501967a 0x1a20d0c8ff07a6 0xf146134069925e 0x8722bbca1f1472) (w 0x1a0c31c8b4f0672 0x118210ec1f5048e 0x290c3d043398812 0x188e12b80048813))) (q (q (w 0x18e64b2892d07ca 0x104402380bd0815 0x1f5423e8d2c8817 0x1292208c1910a1e) (w 0xe6c15c8887065e 0x2db40bc8444865f 0x2db4203816e82f3 0xd0c2ab850d05c2)) (q (w 0x110c4c987290ac2 0x291c294853112a2 0x32ac0cb416f899a 0x14f42ab857b080e) (w 0x1334298816f05c3 0x1334170853082df 0xd7c1d5858c85c3 0x178447a87b317a2)))))))) (q (q (q (q (q (q (q (w 0x6e430b861f11ca 0x7b45168b510f32 0x2c10c88bb013e 0x2efc4678bb70b02) (w 0x2db446583a3080e 0x15642ab81ef0716 0x3e439485410686 0x110c2228993052e)) (q (w 0x13dc0c2818305c2 0x13840b7805509e6 0x13344a885310a52 0x22f40068bb682df) (w 0x15640a182790216 0x110c39c85810686 0x5bc266844502d2 0x1ea420d8c9e8373))) (q (q (w 0x1d2c46787a10f56 0xecc163839b027e 0x84413c8b510b02 0x42c0bc800d0402) (w 0x15841a185590286 0x5a4221829712a2 0xe2c0b784cd088a 0x251c2bd413f8372)) (q (w 0x5e409f855682f3 0x22f209fc4cd0886 0xc5c189844b0286 0x30c0b582790096) (w 0x14f42ac857b0afa 0x4fe266816f027e 0x9e445e89010475 0x30c0248cab0626)))) (q (q (q (w 0x101c0cb41438ab2 0x50c025816b0a62 0x15ec2be80c30aae 0x50e3fe8d2e8187) (w 0xe9a0b5c3d71085 0x9345f540ad815a 0x1e6c3d487ab0f66 0x16242d288aa82df)) (q (w 0x2f9c5438ceb0b1a 0x18b40b78ccb145a 0x178429d86e90c2e 0x5be5178b510c26) (w 0x1fe44078b1310a5 0xb40768b2082f3 0x1694675402d981e 0x1ba43168a4d0f3a))) (q (q (w 0xb40d186130a76 0x2f6c53388cf0f66 0x74c6568bce81db 0x1ba45168a4d0b1a) (w 0x14ec3168a870c26 0x315c1e98bdb145e 0x23d431680b7150e 0x2f6c51786150a76)) (q (w 0x7b60e986a08373 0x315a11dcd5306a2 0x28ac348829d1142 0x28bc0f687a70872) (w 0x200213cc97b17b6 0x303c07c82790352 0xe6c11d81b90346 0xecc0188a2f01da))))) (q (q (q (q (w 0xaac14a40ed8716 0x1e84520893d052e 0x23d433b8ceb14a6 0x68c29d86150c5a) (w 0x34c20dcca2f1772 0x6bc01181b902e6 0xbdc2a28547035a 0x73446783a7005a)) (q (w 0x24044aa80ed0382 0x134c24e85ef03fa 0x262c02e83b3123e 0x30c26a813f0982) (w 0x155c1c5855903de 0x11840c180f0805b 0x15140da82c314e2 0x1524502833881db))) (q (q (w 0x10ac054802281e3 0x3c616180f10a86 0x10a42a4828f0671 0x321a078c0f1001a) (w 0x219c41e88791302 0x235455141738f9e 0x1c0407680f0835b 0x3b62ab8559073e)) (q (w 0x2d443d988d316ad 0x13842778a670e96 0x2eaa078c8cf048a 0xb7c23084670856) (w 0x3c61d380f10a5e 0x25c4233842b0255 0x6be03680590582 0x1e7a0dcc54f0f65)))) (q (q (q (w 0x8ee3cb87ab0316 0x250c2c642799512 0x20641e9841908f6 0x20c441a87bd189a) (w 0x9e63d981b904f2 0x20744c2818b105d 0x6e413c88530f82 0x6bc2708b511522)) (q (w 0x3c41b3839b0382 0x3b410a827f048a 0x13044c5805d093a 0x247c05e84d5027e) (w 0xb42ac85570186 0x1a6c310888081db 0x3c623d80ff0872 0x14cc20c823b1069))) (q (q (w 0x62c07887988317 0xe6c25b87a70f2e 0x3c609f84c1093a 0x32720c5cd410a5d) (w 0x6b45ab41af9532 0x6b46a1884c835b 0x9e62a687a2835b 0x2c1c232428f8f66)) (q (w 0x14840d682ab05ca 0x9140ef818b09c2 0x78c232418b8716 0x13c417280d1160e) (w 0x78c03b41ad8a42 0x119c45b8543009e 0x6b60ee81ad08c2 0x3dc017c095005d)))))) (q (q (q (q (q (w 0x117c0aa80d11746 0x14bc4c184f108ba 0x6b415982df05ba 0xf9c0d7828f0316) (w 0xe9c467811314ce 0x140678592812b 0x2e7c2778a1d067e 0x3c41d3809501ef)) (q (w 0x2f409f898b09a6 0x237c01685570182 0x247c2ac80ed1516 0x25606184c109aa) (w 0x2a2c04a81a70f31 0x8ea04ac02d01da 0x13465181d3034e 0x8ec62640ed993a))) (q (q (w 0x3c62ec85c50872 0x3b60768bdf0f65 0x1bf43d185d5166d 0x1a4434d866f0c1a) (w 0x1e5c533843108de 0x1e9c5df88cf0f52 0x328c56387de82ab 0x2a2c076839b02aa)) (q (w 0x13544c5849d11be 0x155c1c5855903de 0x30c260813f005a 0x233c533816e81db) (w 0x155c26a898b0736 0x5565ed84c1027e 0x9fc1318cb900d9 0x31fa036c559042a)))) (q (q (q (w 0x2d5c4d48c9f053a 0x16d43f9416f945e 0x92c0de418b8fee 0x62c0d289a902de) (w 0x299c0b98ca703da 0x1b4108839f119e 0x3b45ed815512f6 0x262c02e83b3093a)) (q (w 0x156426a891f017a 0x28bc01685570716 0x30c260813f012a 0x13841238cf880db) (w 0x2f9a0aac2450b26 0x18841208c57189e 0x15e429d86250ce2 0xd2a0b7cbb9145e))) (q (q (w 0x1894661418b9492 0x5bc2bc8c9f0b7a 0x2ee44678a2f0766 0x20c426d87bc82df) (w 0x5540b781ad9066 0x4fc1d98ca7034a 0x1fb20aac1c11772 0x1fd43f787f116a6)) (q (w 0x84410281550fee 0x262c1d9849d074e 0x30c26a813f0982 0xb42ab838b0ab2) (w 0x55603681c1012a 0x185a0b7c25704fd 0x1d6c4348be70d4e 0x77651787210f12))))) (q (q (q (q (w 0x1f643df868f100d 0x7b60d388f283c7 0x1a44155899f13c9 0x1c1423786a71436) (w 0x1f843da87730e7e 0x233c0f1855103da 0x15440f641e38072 0x78c0f6c7dd1082)) (q (w 0xf3c270852103ba 0x85412d89790b26 0x1741d9849d02de 0x1304517891f017a) (w 0x13dc2c8405d919e 0x1740b7c00507d2 0x7040c581550e02 0x13544c5809500da))) (q (q (w 0x156409f80c30982 0x17601685570716 0x1b62c980cf141d 0x265c032806107ed) (w 0x1eac4d8848b004e 0xebc24440958f3a 0x1e943cd80950f56 0x1a14355867f0dfa)) (q (w 0x15e42ec86130c4a 0x13842778a2f1772 0x62c467816f00da 0x7bc1d9849d0382) (w 0x23b465985570716 0xb42ac820316a2 0x135409f898b00ba 0x1eca0aac0c30982)))) (q (q (q (w 0xce3a587990066 0x225420c8351193d 0x153c1e98853105e 0x77609f896b1aaa) (w 0xcc1cd82271aa2 0x80c4768b5102aa 0xe2c016805d1966 0x262c1d985590aae)) (q (w 0x30c26a813f0982 0x80c5a881dc80bb 0x14468941558766 0x1540bb80ed174a) (w 0x13540cd821500b2 0xb42ac805d0186 0x89a028c557073e 0x262c3d9805102aa))) (q (q (w 0x30c26a813f0982 0xe2c016855911ae 0x1182028c557073e 0x3441bd80971716) (w 0x26c17c8331000a 0xd4407887a6812f 0x6b204dc97b145e 0x2d4404d87d7184a)) (q (w 0x1184079812a8137 0x1a3404b874508ce 0x2a443d981b90136 0x804476819504ee) (w 0x155c016839f00a2 0x134c24e88d70ab2 0x247c05e813f0982 0x30c02e85250a46))))))) (q (q (q (q (q (q (w 0xd641558d2480a3 0x1eac1268419139a 0x2b043ee40978f4e 0x1ecc5a880968137) (w 0x8443a587a31522 0x7bc53388cf0402 0xa3c38f87a2812f 0x1340d38ca2817b)) (q (w 0x2a404580bd0a6a 0x10a402782ab00ee 0x119c20a85430a8a 0x25c0cd81751a26) (w 0x15642ab80311236 0x174291891f0182 0x13544c58051119e 0xc609f80c30982))) (q (q (w 0xe943dd404f81da 0x10c465740978f2e 0xe2c64f829d012e 0x2a0204bc5d90b8a) (w 0x17642e28097189a 0x25c2f28c6a812f 0x25e2bc86710716 0x1f7c3e8846f0c95)) (q (w 0x25c3ee87e10f6a 0x28bc46785790d3e 0x2a404b87e88153 0x2efc5178a67119e) (w 0xb41d98b510aae 0x14424e8031009e 0x30c26084d51316 0x32cc0194031827e)))) (q (q (q (w 0xc40cc8b01005a 0x4fc260898b00a2 0xb602e80c309aa 0xfa40cd8b010399) (w 0x1b42ac827702ee 0xb40e08593141e 0x4fc4c5805d0a46 0xb606184d50982)) (q (w 0x24f40ec83690129 0x1a1c33f87a30f36 0x19dc31686130d52 0x14ec3d286fd0c2a) (w 0x29cc3d283b516a2 0x13bc5178bb90f42 0x4fc0b7806d09c2 0xc60e088cf039a))) (q (q (w 0x13e5d0892f12f1 0x146497817f0325 0x1460288aeb0b21 0x1fc43f682ad1681) (w 0x1765dc87f70fe6 0x130424e80510061 0x247c2bf80bb046a 0xb45c38b010186)) (q (w 0xe2c2ac81ef1966 0x27ac15d40318aae 0x23d42db4051887a 0x1e943d0879f0c2a) (w 0x23a04acb5117b6 0x75c08c86050be6 0x14ec316879b03b2 0x2542268a2d16a2))))) (q (q (q (q (w 0x1e6c2a788d30f4e 0x4fc1d383670f66 0x7bc6598b870266 0x13042ab838b0ab2) (w 0x15fc11a8b010062 0x23e061891f005a 0x2565a888d30bc1 0x16943c283d50f45)) (q (w 0x1e743cd87a511a6 0x23c1cd8d510e96 0x13046598557027e 0x15fc11a8b010062) (w 0x23e061891f005a 0x1074468860308a1 0x1841e789a716ae 0x6242928267081e))) (q (q (w 0x12741ac81150286 0x1e6c309863d0266 0x218c02880f902b2 0x171410b87b30f42) (w 0x18542ec86350cee 0x30c43d388d30c26 0x1e743a58b51093a 0x25430b4051945a)) (q (w 0xe5c56b874b00a2 0x2ec10c813f011e 0x15640f78cb3170e 0xc426085570716) (w 0xb42bf82351602 0x233a028c0c3123e 0x23e0288557072e 0xca03bc0770045)))) (q (q (q (w 0xc4047813f044e 0x15fc11a8b011966 0xb45c380c3123e 0x2541d481dc812b) (w 0x4fc0198d5311ae 0xe2c6598b8716a2 0x2c0401884c10aae 0x247c016857f046a)) (q (w 0xc604780510186 0x1efc3dc85a51265 0x9243ce40338f82 0x15fc11a8a2d1516) (w 0x160c061891f005a 0x23e0d386ba80a3 0x1f643eb854d13b1 0x106423d879d047e))) (q (q (w 0x2432047c08f0f2e 0x16ec2a68c5b034e 0x106404787d51036 0x1b34467821503aa) (w 0x127410a87ab03aa 0x130409f891f046a 0x15fc5c380310186 0x3262047c559005a)) (q (w 0x1b9c0198a7f08f6 0xce2c1874b0af2 0x10644078c9b10a5 0x28c440140958136) (w 0xcc2f087d50f76 0x2d443a58095119e 0x23c1d18205035e 0x155c48f8235093a)))))) (q (q (q (q (q (w 0x30c260813f0b06 0xb42bf8b870062 0x1e62019c0510ab2 0x215c34d862118b6) (w 0x349c41a4051853a 0x1e5c23d80510fae 0xe7c3cf87a70f3a 0x130424e813f0066)) (q (w 0xb42bf8235170e 0x155c01880c3123e 0x1460e087b28067 0x261c0278b9f1205) (w 0x85402883a70f66 0x315c4638c70809f 0x91c5f3845516d2 0x17430b86a30c4a))) (q (q (w 0x33e42f085d90af2 0x13bc5178bb912f6 0x7340b7806d09c2 0x1f3a028cb51027e) (w 0x21e440b882b1a4e 0x233c02887e910ce 0x13c1d1839f040a 0x130424e813f0066)) (q (w 0xb42bf8235170e 0x7bc01880c3123e 0xce2ab838b0ab2 0x13e3cb868f0f51) (w 0x1f6c3ef83b503c5 0x13e517804f0fae 0x1e72028c1ed10b9 0x25e41e78051009e)))) (q (q (q (w 0x1b412d84e10a42 0x62c07b816f145e 0x4fc3d98b9f0336 0xe2c26a84c1093a) (w 0xe9410a8ad70736 0x15fc11a85570066 0x2e1c2ac80c3123e 0x252027c031005a)) (q (w 0x243462d40518a66 0x328c0e981a7069e 0x1e742c181af009a 0x1f6465d850480bb) (w 0x14413c858300ba 0xe940278583035e 0x155c019839b15ae 0x2e1c2bf82350062))) (q (q (w 0x30c260891f005a 0x3fc3cc402d827e 0xed423d829d1456 0x1e843d287970f3e) (w 0x28aa018c7a700a2 0x3fc20c83b508f6 0x1eac3d2879f0812 0xce3cc87a70f2e)) (q (w 0x138463e81151345 0xf4c20c8b5706b2 0x30944178831106a 0x2d4454881b90066) (w 0xc60f780310402 0xbf2019c3510f41 0x74c026404f876a 0x2d5c4cc8b8880bb))))) (q (q (q (q (w 0xed40b9408f80a2 0x2562b1856110b6 0x25ec0de86f319d5 0x193404786250dce) (w 0x2d440268ca31976 0x254028874b145a 0x6bc467874b00ba 0xe941028cb314ce)) (q (w 0xe8c1068211073e 0x158429e813f0d5e 0x155c1c585590ac6 0x1db42ee402d805a) (w 0x1763908ade80a3 0x1eec3df88390f89 0x2565178578811f 0x1ef204bcc251079))) (q (q (w 0xd44419409b86a2 0x2ee12383588153 0x2f62be8723032d 0x1e5c3ce86c90f31) (w 0x153440340c38f4e 0x300469f40d1902e 0x3b640a88051012 0x3152078c39f0f39)) (q (w 0x153c3cd40f79752 0x4663cf833b0342 0x4fe34b81410ab1 0x50e15c841f057e) (w 0x86c66386fd0269 0x1e6409ac6190c76 0x16b43d641558f3a 0x23142ab80f102b3)))) (q (q (q (w 0x2ccc3cc416f805a 0x5543ce81738f36 0x224c0f7820302de 0x50c16084630076) (w 0xafc34b80f9020e 0xb446282b9083e 0x50e46288cb0f4a 0x152402b85610a11)) (q (w 0x3dc09f81b50d02 0xcbc01d8b050296 0x341c4448349078a 0xb40a18465120e) (w 0x15e20f88ed118a 0x199207bc8c50f41 0x4fe4628ce70416 0x306407881190f59))) (q (q (w 0x178208cc02d1a92 0x1ea409a841b169a 0x4d65a881730c2e 0x16b409a85530f51) (w 0x9a209ac79d0f5a 0x16b410d855318f2 0x1eb401987a914e6 0x29dc50685d88287)) (q (w 0x1f8c57b87d50aa6 0x50c5a687df17f2 0x51420a81890f3a 0x1eac09a80f90d2e) (w 0x232c46b803b160a 0x4fc6588b51005a 0x1e6c46288ed00ae 0x29540114135918a))))))))) (q (q (q (q (q (q (q (q (w 0x5245c781770246 0xb410189e10076 0x4d43d24123918a 0x23b446288cb0246) (w 0x232c46287a48247 0x4c464a8cce826b 0x15640a08697084a 0x231446b87b30ac2)) (q (w 0x4fe02b8b010246 0xfb41c4808b01a5 0x4c402c8055007a 0x50434b8543084a) (w 0x23b446288cb03de 0x15c5808123005a 0x232c08c80f6807b 0xf42ae88c51602))) (q (q (w 0x4d4476802d1832 0x1094081403d8b06 0x4fc46b803c81a7 0x5044f08b04807b) (w 0xf601e8123198a 0x40e673820b0acd 0x138c58083370f35 0x1eac3d487990f5a)) (q (w 0xf4211803b0206 0x232c476802d00ae 0x23143d08351118a 0xe14066809c8077) (w 0xe6c15882030702 0xd54006800b13c2 0x110c14384c88017 0x2c01d84c3198a)))) (q (q (q (w 0x2e462803d0846 0x2c008c0110945 0xf62a5800e8077 0x14fc46e83751621) (w 0x1a7c4ef879680af 0x1eaa04ec5530af2 0x338c04e80cd8836 0xd343d48b5111da)) (q (w 0x2cf44e484f509c2 0x165412b8255000a 0x15c3cd853f00ae 0x2761ba855680af) (w 0x15e29f863900ae 0x40e1e28b290691 0x40c08cc2150ab1 0x14fc49680b300ae))) (q (q (w 0x40e29f83e5078a 0x48e3d687070f55 0x1b6c30d89ed0f35 0x1652098c2291422) (w 0x1eaa04ec53f013a 0x1b543cd8553196e 0x352c5a887b11872 0x1e7c09187b0826b)) (q (w 0x207a091c8b90f4a 0x11c43e4846b01a6 0x16bc2e4815c827f 0x27b450886130dc2) (w 0x264445487b10452 0x186c6a5879d034a 0x32c43cc85530c4e 0x30e43d841438f36))))) (q (q (q (q (w 0x9141a681430db6 0x50e5f187a91a96 0x4fc2708b010245 0x14041f187ad0b22) (w 0x2743d481430166 0xf141aa80570206 0x2f243d841238a7e 0x50c09a87a88287)) (q (w 0x2cc2ab8375068e 0x40c04e8123148a 0xd3429f83c500ae 0x1e7c51a87a68247) (w 0x4d65a8879b0aa6 0x155c59a83750b21 0x14fc081809d0076 0x4d43d44143805a))) (q (q (w 0x51620b87a6826b 0x4d20a4ccff0f39 0x50c3d087a9028a 0x1eb405e813f093a) (w 0xf141aa809d17da 0x48c01687a90a7e 0x1baa09ac0570206 0x7842ad413f8636)) (q (w 0x5643d24143870e 0x272c50a8882828b 0x1e5a0a5c7db0f82 0x299466941559106) (w 0x5543cc415999fa 0x52c0ac86bf0b92 0x50c07881450f5a 0xcb409f800b19c6)))) (q (q (q (w 0x2f42c8849d09c2 0x4d4059850107c6 0x914091802d0f52 0xf1402b8103013a) (w 0x2fb461e40bd8a7e 0x50a078c3db168e 0x164407880b3065a 0x2f41cb83db0b86)) (q (w 0x14fc02b8103013a 0x304a02bc355078a 0x27641e88330a96 0x2ce3cc83b9127d) (w 0x2f63ce8d230f31 0x21ba078cc3b10dd 0x166c3d641039892 0x16743d241238f66))) (q (q (w 0x1ec43d98bdb009a 0xd7c20487a6826b 0xcd4018413f99d2 0x150c09a87b30ab2) (w 0x15c2ab83770716 0x23b4465802d069a 0x16741ae403191be 0x23b4016804d0f96)) (q (w 0x320423288df17b6 0x133c2ab837706ae 0x232c01883550a86 0xc601687b100ae) (w 0x352c33386db1871 0x2e7209ac02d1802 0x4fc0698697017a 0x30043cc8d4b026a)))))) (q (q (q (q (q (w 0x1e8401687b1005a 0xd342a180310f4a 0x232c02b83c506aa 0x4d646587a48063) (w 0xed41e986b914f5 0x1e8419d8797147a 0x1ecc674879d0f5a 0x232c60b81350f3e)) (q (w 0xee01d80570062 0x2b720a1c0ff0f2d 0x1ecc3d083b507a6 0x20ec5738070828b) (w 0x52e6a588051466 0x1e745088cd10f59 0x305c0a583d30f62 0x52e3d98d4b19d2))) (q (q (w 0x1e7c0a5800b0075 0x15c4658031026a 0x232c02b8135028a 0xbca005c7990062) (w 0x284a01dc47d010a 0x8c42c28c4b093a 0xf4c1da85ed0df2 0xd241bb855c810b)) (q (w 0x139c4124135878a 0x1be40ff8585010a 0x2161e983b50bda 0x21ac20b854b1631) (w 0x4d404285a110c2 0x239432283b105de 0x34c09f866311ea 0x14fc1a68543041e)))) (q (q (q (w 0xed46748355078a 0xec2e7408587a6 0xa6400085b10cbe 0x19ec506835f0762) (w 0x1a1c34286890cce 0x1eb43cb89dd0676 0x1e7c39b876d0dfa 0x61e983b519d2)) (q (w 0x21400085a10f59 0xd3401887990016 0x145430784388003 0x23b40a184770832) (w 0x22ec24e84d71062 0x1b642bf857b106a 0x20dc2d083b31a96 0x80409381e48077))) (q (q (w 0x152c12287ef1066 0x23942c2858b0a9e 0x33a401d80710d06 0x16845198c5f1032) (w 0x59c231403b906e 0x1a1433d83b105de 0x28cc1a6854300e2 0xecc36c8d4a80e3)) (q (w 0x3414273883300e2 0x20dc2d0803b09c2 0x232c2a3853f0002 0xc43cc8ce90016) (w 0x1e9402b87b3078a 0x12cc36d40019196 0x2e0fb867d0452 0x353a018c9610001))))) (q (q (q (q (w 0xee1cf8357040a 0x81401d811b00cd 0x600083c50a8e 0x64424f8d3d01f5) (w 0x153c4ad403b88fa 0x1c650c8c2280af 0x216c3e787131055 0x23943ac4085902e)) (q (w 0x46e197892881a7 0x1eb209ac3a50f59 0x209409a855d0426 0xa7423d85e2826b) (w 0x15942804143876a 0x52e0678d0c828b 0x5565cc837f0e81 0x17f40d881b308d1))) (q (q (w 0xb044a480cf19be 0x5520acc39f1116 0x151466f41558a06 0xb040aa80cf02b2) (w 0x8141cf89491116 0x151c4b683c482ab 0x556102809302aa 0x21ac42387fb0f5a)) (q (w 0x21fc2a5854d0a9e 0x27dc508415990f6 0x5660ac8c3282bb 0x2ab408d80911715) (w 0xaf454e8afe8123 0x32cc20f870112aa 0x5be108855882cf 0x2ac20b3ca8b02cd)))) (q (q (q (w 0x4ba0b9c1a501fe 0xf7c043412f81d2 0x26fa0bac40d0826 0x5de2a9841b029e) (w 0x5fe1eb8ccd1261 0x19c5d980e30111 0x312044c093040a 0x6a46544093847a)) (q (w 0x20f404b87ef1066 0x15344254097906e 0x3c2071c88517f6 0x3c6437898d13aa) (w 0x139c3fb8b1f0f89 0x2aac31385c918ee 0x15ac38486db0dc2 0x64e47b88328317))) (q (q (w 0xee45ed8c5d012d 0x2f6c078818b0326 0x7f45ee8a2d1882 0x25e2ac81ef0412) (w 0x1e920caca671785 0xf4c3e0419987a6 0x41c45f81468337 0x240404b41078416)) (q (w 0x25e26184bf093a 0x20cc47b816b16bd 0x51e43787f7101a 0xf5c3f8824b100d) (w 0x1427d849a82d7 0x15da0d0c56502a6 0xa4c0d0825919e2 0xc6436380750046))))))) (q (q (q (q (q (q (w 0x336c26381fd1606 0x108404b85650a92 0x315c6478cec8343 0x189c50684e119d6) (w 0x32c36d86dd0b32 0x1b04051891d0ad6 0x8645dc8d4b00ea 0x15744a68ce3015a)) (q (w 0x2dfc1178be30172 0x20c3938207041a 0x130c25f849d12a6 0x336c26387af098a) (w 0x108404b85650a92 0x2fb45c640758342 0x1652041c19d0642 0x1b0205cc0970aca))) (q (q (w 0x20436d82190ada 0xa8c52080230cce 0x2065f18447052e 0x2040e281c90189) (w 0x352c44b83eb0192 0xe2c1cd87a10792 0x2e410485570b26 0x15943d784c3093a)) (q (w 0x15642108cdb00ea 0x2e625f80970342 0x1b6c615856b1319 0x352c33186671142) (w 0x1eb458f8796818b 0x1b842e4879b0f3a 0x74410c86c10ada 0x3143d0836500f2)))) (q (q (q (w 0xf7417682971a96 0x3265f18039093a 0x2042208b1d05cd 0xe6c1f587a11a96) (w 0x2e45f680c90716 0x130c25f849d0106 0x15241a687af098a 0xe40d080970aca)) (q (w 0x8242108cdb00ea 0x1e5a040cad70ab2 0x138467187ad0cc2 0x2dac3ce87b10936) (w 0x24ba041c2090aca 0x15942ca859309fa 0x10fc59280830173 0x130c25f849d039a))) (q (q (w 0x152466d84c7098a 0x68421080970aca 0x2042ac820900ea 0x1ea4156893c8107) (w 0x19cc6758c5714a6 0x1ec42b586db0c4e 0xf145dc8d4b1776 0x2f8c21f8549069a)) (q (w 0x7bc10480810106 0x130c25f849d0ab2 0x108404b856519b6 0x201a03ac0750342) (w 0x212c42187bf0e06 0x20e0c884968103 0x3263ce87b10ece 0x3243ff807b0fd5))))) (q (q (q (q (w 0x1ee3d28bb90f2e 0x1ec040c0810fe1 0x17bc5f187a10f5a 0x1d9c3ce407b836e) (w 0x1e5c04187b08193 0x1eb43cd879d0192 0x6762fc808397c6 0x25c25f849d00f6)) (q (w 0x1ee26180750356 0x68640483d10779 0x1ee480895500f5 0x12d40d6c5a90f59) (w 0x138418141af8f62 0x20e42d483cf0b22 0x31dc62b81630f42 0x19cc5068a530f52))) (q (q (w 0x1b6c36e86670c4e 0x338c3ce87b1035e 0x2ee4064838b0742 0x11242ab81af919e) (w 0x1ec083897512a6 0x25c2b280750356 0x130c25f849d0842 0x155c1cb81ae80eb)) (q (w 0x25d426184bf093a 0x294417a407b8aca 0x3040be849b015e 0xf6c49783e10b1e) (w 0x1c04033840b02ea 0x73403d80db0746 0x1ebc26284bf0842 0x1ee05c856512ea)))) (q (q (q (w 0x159459f825b12e5 0x1ee05c807b012f 0x2be3d488390f3d 0x315c67583911349) (w 0x15c2060c6730c4e 0x2b644044107980a 0x5d642a87db0f82 0x126c4dd8b4305d5)) (q (w 0x13ec52b81530b32 0x108443a871500b2 0x159403a84c7097e 0x2814457417d80f6) (w 0x15940a2817d035f 0x1e944c7879e82fb 0x1e642ba86df0d16 0x1eb40be87b10f3a))) (q (q (w 0x1d424e80390f46 0x130c46e8be31a96 0x51603d8145097e 0x26ca0bec1a11009) (w 0x26f40c881a1914e 0x20fc3df881b100e 0x6d60b68cd68363 0x20ea0a2c7110289)) (q (w 0x1a720dac86f036a 0x10440c881f70452 0x19cc50685c9011e 0x26f436d86dd0dc2) (w 0x6d4467838b07a2 0x34da047c3a71a96 0xa7c3398245136e 0x15ac0fb84e10db6)))))) (q (q (q (q (q (w 0x1f6c42c87c102ea 0x338c6a5817d011e 0x212a047cbe30e4e 0x338c5f1808f0362) (w 0x1ac121408f8e4e 0x8140478b3904a6 0x130c25f849d074e 0x159403a84c7098a)) (q (w 0x14040a281d500f6 0x394049408f8aca 0x7459f812d16ca 0xa8c01181b30a92) (w 0xe6c46f81af10ea 0x10840a2808f1662 0xf242b280750f5e 0x20a00ec4c300f6))) (q (q (w 0x130c03d84bf093a 0x1522041c3a5003a 0x295c1938a0501ea 0x2ce452c8005112e) (w 0x13ec311408f8aca 0x159459c85910b2a 0x1b6c2b687b08127 0x352c3d0835f0cce)) (q (w 0x1e942d387b081cb 0xb12072c7ad01ca 0xa5c43a82e7001a 0x164c27d8c4501ca) (w 0x24c047821904e6 0x20c59c855900d6 0xe941cd8039119e 0x130c25f849d0842)))) (q (q (q (w 0x1ec2b28075098e 0x2452b40838716 0x95c05680050146 0x1ac1418281017e) (w 0x2ce406c82110126 0xb5a035c3a70aca 0xcec01089ad0026 0x33ac4ed8c6d06d2)) (q (w 0x304506868b18ae 0x1b7436f86270ca6 0x301c5dc81070db6 0x2b2458a808102fa) (w 0x352c0358be3018a 0x4e3938ce30716 0x2164425816d1051 0x1084009406b90de))) (q (q (w 0x1ebc26184bf093a 0x7403d8075098e 0xe7c0ce40138106 0x1ec25f849d0026) (w 0x2ad2009c01d0986 0x199c33786db0aea 0x1ac52083bd0cc6 0x744fd8804803b)) (q (w 0x15d200eca8d1a96 0x20cc406807b96ba 0x201a040c86f0fbe 0x74040408382fa) (w 0x201200eca8d1a96 0x1bec406408186a2 0x155a047c7f70f8a 0x139c06940138026))))) (q (q (q (q (w 0x15b40c588f70daa 0x30145168bdb1826 0x325c5ee8c4101e2 0x1d40098bdd17b6) (w 0x24e24e84bf0986 0x28e0d281f319f5 0x155c1d08bdb1885 0x1d400984c3097e)) (q (w 0x2fc06f8c42815b 0x130c06c821104fa 0x4c5ed80750f5e 0x2b403382450126) (w 0x166c4eb40ad897e 0x24c3d687b115f6 0x130c03a8013015a 0xfe46a640ad897e))) (q (q (w 0x1b5436f88e50d16 0x12fc0568c42817f 0x4c5ed84c300ea 0x2f6c03a804c815b) (w 0x4c26184bf17c2 0x1f3464980a28183 0x22143f3886f0ffe 0x35c3eb40a397b6)) (q (w 0x28c5ed800f157e 0x15ac53588a8818b 0x20f41dc81a503e6 0x21c43f487cf1002) (w 0x28e5ed80a3018a 0x86414182110f65 0x22a431286d70ae6 0x20f41dc81a503e6)))) (q (q (q (w 0x3163f487cf1002 0x314069c59b0e4d 0x212c0188b5a818b 0x163415583d7079e) (w 0x189c35186e908b2 0x7cc08b88a90c52 0x1ffc3e68c93034a 0x40c06288850fce)) (q (w 0x338c06080dd0146 0x131c3d784bf093a 0x4c5ed84c300ea 0x2f82018c0ad0126) (w 0x2b5c026409395ae 0x2f6c01880930147 0x12fc03a84c30026 0x2b659887b28063))) (q (q (w 0x7dc0c88a7904e1 0xfbc46e88170452 0x21fc3e787950ed6 0x22142b586e10b92) (w 0xf3c4a487b28183 0x216c13089dd0002 0x15ac36f868b0182 0x20ac3f4887110fe)) (q (w 0x2f02000c8850772 0x6442800111ba 0x1ecc1cf83a30329 0x2214056883d0002) (w 0x1d425f849d10fe 0x601884c30026 0xdf405f8a6d14d1 0x2efc5338d3710c6)))))))) (q (q (q (q (q (w 0x1b6c339838b073e 0x1c4439386d511ca 0x66448240ad9a96 0x2b405fc79f0f4a) (w 0x352c2b586df0d16 0x22c1c78ae8815b 0x36c4ac80b51086 0x20843d482050746)) (q (w 0x244c36d8673007a 0x4c3d7849d015a 0x19c00080310986 0x1d425f809d097e) (w 0xf43d4409d8026 0xc425f809d1662 0x804121403d8002 0x33f428b87d30312))) (q (q (w 0x11cc36e8245141a 0xee4489854b0e12 0x1f7c55f87b50fae 0x12fc24e803d0fc6) (w 0xc42618075098a 0x1d425f8bef0002 0x2f72000c4c30026 0x130c25f800111be)) (q (w 0x1e72000c0310026 0x1b9c36b87991132 0x4e1eb8bb91566 0xc64ce83b70f61) (w 0x35244a280bf0f65 0x15ac36f868b11ae 0xf64628d4b17c2 0x1a2c4c88c630bb9)))) (q (q (q (w 0x26f436d86df0c4e 0x1e943cd85531a92 0x1bf45f18d4b0292 0x204ec7a90f32) (w 0xfcc22740ad81ee 0xa5c399818f06be 0x3e45a584470b5e 0x1e6c0988553034a)) (q (w 0x28342e487370066 0x1b6c36e86e10cce 0x4d43ce87a9137a 0xce0a487a50266) (w 0x27416480ad0f32 0x108401e85f917c6 0x231403a84bf093a 0x130c4658d4b0002))) (q (q (w 0x2764768be2807b 0x23143d88b010079 0x2a4a01ec0010986 0x1f5438787490782) (w 0x352c0418a8d003a 0x22b401986ee803b 0x352c21989dd003a 0x1e9200ec6df0d16)) (q (w 0x1c9a019cd37115a 0x1b6c3398033003a 0x2342fa865e803b 0x1e8c30089a505e6) (w 0x1b7c34583010ce6 0x23636d866706be 0x1f541b585370809 0x27740468b311036))))) (q (q (q (w 0x1a2c339843307ea 0xd8400a81d50dbe 0x233c36d866719b2 0x1c9c6a5801d0066) (w 0x7636d867311da 0xce3d485510f45 0x277440d85511041 0x2ee40198b311a6e)) (q (w 0x1b7c34586db0ce6 0x23645687b08067 0xcc00e806b80d6 0x1aa00ec7271a96) (w 0x1c9c6a5801d0ad6 0x21641e8884a803b 0x1e941e887a28067 0xf0c39589b280d7))) (q (q (w 0x1d4441f881b08e2 0xff2056c8430f02 0x1f6c428881d1656 0x3e405683d10ea6) (w 0xd7c00a8297088e 0x22b40418a8d06c2 0x199c30d8a0d00d6 0xcc2b586db0dba)) (q (w 0x1c9c6a588cf003a 0x22b43d0401d91da 0x20bc41683d113f6 0x352c00e8833100a) (w 0x7604e88ed0e4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187546031027096690856),(1,1121528813870424245),(2,13825851550),(3,1121528813870391477),(5,4612194980714980483113),(7,8855193830495250989109),(8,139103993372840),(9,23204014895147245812084422374159395621743675408471),(12,1603340847951945733),(13,68010047216058077268836488),(14,2810232856133817165344276661392022028793249898),(15,12101964889459450740753),(16,841898362468581613757310509126),(17,13020446866),(22,16980582641),(23,873798943896756375),(24,871585955591930156455914299465),(25,1135030265761988703),(26,17717067785),(28,11275534473),(29,279806791370849825647346753577),(30,9187546031027096690903),(33,277331515939669825595971338244),(34,9187325326054764462228),(37,13691617436),(38,9371954894728305049718),(39,38386973837478276966654007),(40,10200596484),(41,9187564043223293755517),(43,38690312124036958608859158),(45,11678343333),(46,1884262),(51,13423149193),(52,347130056145638202142319330822820839465134),(54,1148557009979555999),(55,534854781291855223646099546248),(56,63475383437238809637361991484521193534),(57,122609707712663),(58,9187546031027096690869),(59,7748506307153129291924),(61,2596457946921626886202024236949557),(62,18522734613),(63,873797844385079445),(64,12885581888),(66,61149640092803048653000300306948259944),(67,1080978823360118984),(68,41376886877676773955438832935243153561),(70,1135044008785289340),(71,6490940583621760523609718397911100),(72,9187518998432873783449),(73,9372081033455855018113),(74,126039150807004854073573426),(75,1148547112696799415),(77,11274969128),(79,963857191877664914),(80,1531292598688981060),(81,76775976929400152373854326),(84,15435874387),(85,117656267776084),(87,846820507485210177518680334418),(88,8302003213204337139860),(89,54407270269386198050340900),(91,841868143750818769311042863186),(92,140203504967870),(93,35666927609800915056779302),(94,864790095777169465),(97,11364221275685321506968),(100,864791195288797241),(102,128653061840995),(104,1144031965982154816),(105,131950053417085),(106,19328139297),(111,75263934175139728844816520),(112,1080969475564863656),(113,628949711139009925954925494396),(115,20920262429873082305852983301074888904473194438738),(117,11544125607),(118,114857324944409480335360064),(120,5111761500859396926679640666267772),(125,13134590746069744132137),(128,1315106069726691365),(133,810742502202319010),(134,71939609694275014292308135),(135,1026919682362613922),(136,616566985757479875799370072233),(137,1026919682631073957),(140,9187343339903450939544),(141,9187519004480523354313),(143,77077802691065819533222057),(145,1144046256949043325),(148,8523251547150365376687),(149,819750800968704162),(151,1035927981128999077),(158,10920940896786378424337),(159,841868142865158850754032345170),(161,32644723813303972547600425),(163,623991300930530754466929279078),(164,864791196094103609),(165,1040455773703487679),(167,15385116041060580737074),(170,1121523315238166681),(172,76775644793424633673015408),(173,114859537995197537136820269),(174,316950432383413981864104706084),(175,1148555359436652719),(177,12618104419557713788935),(178,13134644792563942072356),(179,9187519006129723539609),(181,7896071254740224958527),(182,316946806011927642579757867081),(183,16711688345),(185,2393591759715180745846248884838441),(187,264950301272521284877424148521),(188,115461049858335464116707434),(189,127008761045163),(191,38690312164581451896528958),(198,139103993340097),(201,138553900974173),(203,1139548160517734604),(205,1008898684031328296),(207,1080969475564880044),(208,943348093036773333234071707696),(214,1080947482110697537),(225,1121520015763841193),(227,9298185943824139460677),(230,1148555357826056374),(231,8523427187535698608292),(244,77077876509571710681800809),(245,1387199403328471093),(252,132506923622566),(253,7932955736241769693337),(270,4594127754246484937270401036409393950610210820),(272,1139548160047980737),(274,38690238422629057160478765),(277,841875397453310374490657144852),(278,112163139592373),(281,1139548160047980725),(283,1148557008570163381),(302,42208100508815185118919168162510848048),(303,139650863194294),(314,14020088499305169035317),(317,3624067088),(324,571997215223571449766154379400),(325,569508035374384771429182005384),(326,13691871431),(328,8449631221636073586838),(333,1387139475112869893),(335,309519165370242859625922076713),(336,1747451636102004805),(339,14093884494345543729217),(340,3689686624301012271108),(343,886423103283045288725422334016),(357,139654688596094),(358,12987084341976450662417),(364,9187518980837935972488),(365,114912321380546),(369,132506923606180),(370,9187415407944057520296),(381,4686036009553343471669),(384,106390194929471083827011653),(386,1135039059573211197),(390,13020602547),(391,130307900367051),(392,4868332967303928016584554625302664),(399,8781713157803979686053),(402,1139539913845022946),(410,132506923622598),(412,8523413684433464918178),(414,54500619714577705414129178072508858374),(419,140203907703006),(428,35666927609799265789337638),(449,1085494518957605039),(458,76774685436610019769122838),(460,1396172513696210985),(477,1121500773102297254),(482,14430134434),(483,4868347812306795759765156421705783),(485,9335083949870005190812),(486,1144046262788374758),(492,140203706376414),(516,109961364152389),(535,75566645439072127398961324),(538,38688024574643933265870889),(541,8523427195232347029666),(543,125907504636067),(565,1080973868778971237),(577,6936876269129219419158338951774212),(582,1053925884212158575),(586,1071986469458493610),(587,38690238400111058620964912),(596,59153181393436004284570718672458481670),(597,1144051209114034302),(613,616566683636723464178459287688),(616,6287839159696487450271156013514790),(623,5152348606011271700619521309614216),(643,1080995317913796767),(644,76775645036653654744613062),(661,8892402629995650195621),(662,1085497266528575663),(668,1878069771674361921),(669,1945619916787433522),(700,1878065922376876082),(729,129757876101316),(732,125351037075500),(734,1026943874704900191),(735,8486321998865147748406),(736,34156102471260893316792361),(738,3481957),(739,5),(740,3547457),(741,4686036009553142448193),(742,3252489),(744,881484038544254334632626659392),(745,1783467236833492996),(746,89468923177520469366997009),(747,1823999633479827460),(748,1909591119768469554),(749,26105479174),(750,1073790980),(751,1711436585461653601),(755,3252501),(756,21270224090766322954824792447021391945),(757,41875550210085397077882080171066744914),(759,16711688373),(760,1040457421830013086),(763,9408965495710039941294),(764,140203504885953),(765,3318049),(768,38690238400127003955707978),(772,3449129),(775,3023205),(778,1927605518277951538),(780,3416373),(781,3449141),(782,1144042955796766823),(787,3449143),(790,3547447),(791,132506923606212),(792,3383611),(793,3416379),(795,2553742961761676986173387221935310853104115794),(804,4624919282981128088527606209200201),(806,1878065922376876085),(809,3449161),(810,3481929),(811,3514697),(812,477423346976423942),(813,4746653357707716867150254787346492),(814,943348092852287876447051620393),(816,37783101322573159686742057),(819,3449173),(821,3137917),(822,1376296),(823,3383639),(825,3449175),(827,3514711),(829,3416411),(830,14020088508101866037301),(837,3514721),(841,3416421),(842,3449189),(843,1031448572905144484),(849,3481959),(856,21269940112270350741262677988163846176),(865,1053947874310438973),(866,98967523492005),(867,69520023853916902279889046),(868,1387164214929825833),(869,68915560935102388437794964),(871,11363757354887600840745),(872,1121498024120860724),(873,140203505017057),(875,3416445),(881,3137905),(882,37783101282034712505131049),(890,13208377722364716834889),(891,12544222869869724082244),(896,16711753881),(901,72543814322644250011418760),(907,1148541610238976099),(909,37783101282035265012670537),(910,1603406818918072325),(911,292183471200949118516110704662),(915,1966192),(922,1135039063198040173),(924,139103322218668),(926,127006882062499),(933,139652339515511),(935,115459500142646900101660766),(938,1080992560879296596),(940,115459500142646900101660782),(942,8523251547150365376681),(944,13208440776058035019814),(952,19608344260406572436250161416688418824),(955,2109625644049796111800783270625302),(959,136903627645081),(962,38690312232141494225092663),(983,130307900350620),(1010,792320314938127972792055300137),(1022,136904298537113),(1033,1135043461646909569),(1043,628938224572692040710687129652),(1060,871543943390403566051168690241),(1073,12618536781614682906631),(1078,138551350763584),(1082,8449626707038980866210),(1091,9187519002281500098761),(1094,9187383865151929393302),(1095,594281042772682981025601052808),(1096,114857251058329800143585372),(1098,1026943873765343301),(1100,14020102025498287677493),(1101,1071983720276615337),(1102,2596462901704762542436816211296294),(1103,8523301092793580413097),(1105,342297762009759748),(1110,136902687924377),(1112,139104999809227),(1113,8634112177563251892320),(1114,14020097521898660306997),(1115,130857387475139),(1120,13826089157),(1121,107598235323386772274618404),(1122,136903627448473),(1123,33249445000048516363100233),(1124,1387177408465379364),(1125,16711950551),(1126,1121496924677259414),(1127,1753171),(1128,26575241222),(1131,16711868617),(1132,1711436584387616821),(1134,136903694753975),(1135,16711688375),(1136,1531272257656758277),(1137,16711876665),(1138,3383679),(1139,37783101309058509292609577),(1140,136903694655657),(1141,3416405),(1142,16711688361),(1143,39216871107040934751104443815769333813),(1144,2924885),(1146,3514709),(1148,6287802019076534844875420710600708),(1149,127008760520743),(1150,139646433239133),(1152,16711590057),(1155,130857387729094),(1156,1148555360108077246),(1159,1711438235534327873),(1160,1121500773102297238),(1161,1711438235534458965),(1162,16711606453),(1163,136903694672053),(1165,2039897),(1168,136903694753973),(1169,113262516822174),(1170,948300759888230020211754573897),(1171,38689352906868021235679305),(1172,1071983720075550921),(1173,1148555359436914895),(1174,1148555359436857551),(1175,140202833862830),(1178,1071983720075288745),(1179,2039865),(1180,108203214755541699464314918),(1181,2596457948433337581058570909794372),(1183,4722929483404359933988),(1184,316950432383391463865967853604),(1189,33249297426094277419147314),(1190,136903627571353),(1191,136903627546777),(1192,16980467941),(1194,16711590041),(1195,89466672332403930195853320),(1198,1144051207502807127),(1199,584377522458408955371444445353),(1200,16711868569),(1201,115461787683056915042910262),(1203,1121520016703365301),(1204,1148550411634622630),(1207,1032511212105684937581129293909),(1210,1148555359705374913),(1211,8781690634857973399710),(1214,1080989268317634665),(1215,127008962543780),(1220,2535581005434330242943113635471401),(1223,106389641527147772961693761),(1224,11437801045707048001543),(1225,125909249695949),(1226,8523224525002375504008),(1229,136902688047257),(1230,106390195001530327400898633),(1232,76171182126845240645755076),(1234,12618104424505583263766),(1237,126450682921004),(1238,911158025053409143213663985712),(1239,1121499673590669476),(1242,11363865418738669363250),(1244,316951038064047620163478732892),(1246,1711438235534458977),(1248,9187302805307043135638),(1249,7748474750543039901385422208417886),(1250,12544200349672563974212),(1251,1711436585461710945),(1255,9408879919619531792553),(1256,819750800968704165),(1257,3449191),(1261,871548477452536443168008888393),(1262,871548477452536443168008872009),(1263,108202919607636519910039593),(1264,136903627710648),(1266,13134568228071808999492),(1267,2892073),(1268,140204511314031),(1269,1387141674337476644),(1271,292188005373825520915821674546),(1272,103367511432038939215175750),(1273,3121505),(1274,316951038064011588616808267831),(1278,1711438235534327861),(1279,103670111835338168452448288),(1280,14020102025498623565916),(1281,136904298733721),(1284,1040457421158785193),(1285,99136086627477145067790406),(1286,3481969),(1287,140204713033950),(1288,14020102025497213935669),(1291,2596457946921036486792379346583558),(1296,1121519466880499905),(1297,136902016950439),(1298,2596457948433116220129686395174985),(1299,911162558709718157057434591273),(1300,14020102025498220863580),(1302,139650863120447),(1307,14020102025498623565884),(1309,136903694753945),(1310,1144042958414028911),(1311,17282012711237931407257788833354653737),(1312,1531274456747122756),(1314,1148555360107946191),(1317,129757876101284),(1319,1053965466496483421),(1325,500916914047733688568828554186770880708612),(1326,8781713157804114108586),(1327,14020088499304699273269),(1328,96718788498638894929469488),(1329,38690238400128653357367370),(1331,139653010866271),(1335,1878071421746978869),(1338,2031632),(1342,2080894),(1345,15385116038861423263794),(1346,8539926920797524593383826185142322),(1349,16711606425),(1350,123159665246297),(1351,139654688333950),(1352,136902151184438),(1354,127008962281541),(1355,1121522763334205504),(1357,139652338999380),(1359,69219342002078829679804583),(1362,136904902778986),(1363,8855491103255029473344),(1364,9372026982013183320164),(1365,8855473088856519991360),(1367,1531292598688981012),(1371,14020097521897586565173),(1372,1071983720276877476),(1373,129758144536740),(1374,9372026982012914884704),(1377,1711438235534270524),(1378,1835104),(1381,51177813408822986961761206062419066884),(1382,5111761486351401404361184868204609),(1384,7221161813223977782576908910477380),(1385,13577380161132323209233),(1386,1445725857519599676),(1387,16711950537),(1389,4686036009554216190017),(1392,819738698890780713),(1393,1080969476504428716),(1394,1878125847102767154),(1398,136903694672041),(1399,136904298799288),(1400,1139536614974202029),(1401,14093889002893308969047),(1402,6288116494233228545185136960225321),(1403,8855491124149307170868),(1404,326709956503908519316756035667625572450356),(1407,571997517491910826123865686182),(1408,16711606441),(1409,125906430894243),(1412,114852675792884724252024917),(1413,13134644789265474297892),(1415,1121500773102297111),(1416,1148555358832697527),(1419,69823915578846935004807330),(1421,873797844385112213),(1423,11806479219254303842345),(1425,968374537346662553),(1429,11363757335096324431908),(1430,12544348973408069525572),(1431,14094172730220193169518),(1432,136902688039065),(1442,15033409629),(1444,819747495520706613),(1445,316950433342838351573340012594),(1447,12987084341975980875856),(1448,12215287859),(1452,1071983720075288751),(1456,968380583385489559),(1457,8855491096657825472564),(1459,136903694753961),(1461,105014904578210),(1463,8523301092793513304232),(1465,13208364209366677250121),(1468,1414199006632255530),(1470,631424985500184197436768764054),(1471,136902688022681),(1472,1540287703919812681),(1474,1148544912465666214),(1479,72542633555360055240736904),(1482,8892402614601413673128),(1483,1558357077809397842),(1485,14020088508102268690485),(1491,13020618931),(1494,130857387729062),(1500,126458199982199),(1501,123159664853081),(1502,1080987068757188733),(1503,139653413519479),(1506,1144037465016746073),(1507,1144046261780881533),(1508,1008911879848861821),(1513,126456052047991),(1514,9224435015574619676847),(1516,1139548160450666696),(1517,139653413257335),(1518,1144052859924906113),(1520,1144052859925168257),(1521,1135039062526656641),(1522,963880281621340245),(1524,963883583378350277),(1526,113812339941558),(1527,628949711139081983548963422332),(1528,9372026982006338330733),(1530,1144031966519083097),(1531,594275903029916456262531203158),(1536,1144052858851164289),(1537,114856808327471428929560668),(1538,105565196886077),(1541,4169446102448839516201),(1542,886441239310459122617369034876),(1544,114856808354486429624016988),(1545,76775644793424633672941652),(1547,1144046261781397633),(1549,2535581007550282500193285631811625),(1550,8855491097757337100342),(1551,9187347846801680384148),(1552,1080992568865448047),(1556,9224435015574619766949),(1558,1135030265761734742),(1563,114856808354493026693783644),(1571,8855473100950074122326),(1574,810740298682105893),(1575,12618036868861838139465),(1576,945858734197319579840113795166),(1577,8855464099249585627236),(1580,8634085138374375383146),(1584,99139812883294132015538193),(1585,12987084341976316444689),(1586,1860051523867394101),(1590,99140403674553777119756305),(1591,1878065922376876087),(1592,767577836680365726217831694392),(1593,767593555003750291345859592298),(1594,767595366990482119991485136999),(1595,767595368392479713289621651568),(1597,292188005373825520915821674549),(1601,136904298651801),(1602,1080987064529297492),(1604,1711436585461710913),(1608,38690312182604646297616434),(1609,9372081028500267327591),(1615,292183471348527576355487383602),(1618,8486511185784698970214),(1624,864790094702649399),(1625,16711491737),(1630,1144037459312484436),(1634,139103993372836),(1635,11806492703664571351057),(1636,1148555360107765935),(1637,136902688120985),(1642,732891939128536614101915607048),(1648,4103663825821240535691101677425721447314694209),(1649,1080990367829262441),(1650,107603253436825049297911904),(1655,128649974612012),(1658,16711950489),(1666,1080992561953103956),(1668,1026920782679015475),(1669,75264155603635255375331496),(1670,1040455772562514078),(1671,1135030265761988697),(1672,8855491107653075984456),(1674,127008761438415),(1677,9298240005718211592301),(1679,69823804974949734934921374),(1689,1135035764259651683),(1692,881484038544362414430305001568),(1699,261367100328647748480853699220850537406505),(1701,16913268829),(1704,139654688219262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1471775 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec2035c1230f61 0x15944ba879d035a 0xf400e87fd00d6 0x130c03a800108fe) (w 0x1ae210849d097e 0x54430885fb01a9 0x9ac13487ad031e 0x1b8431885c9042e)) (q (w 0x1ec4602856d0daa 0x5241228b510f3a 0x25d405c83a31602 0x741f785650aae) (w 0x1d4000847f007a 0x108424e84bf0986 0x5fc3d4408380d6 0x2763d987a30f3e))) (q (q (w 0x1b6c33983d7015d 0x37413e82190ada 0x9144678013041e 0x2f943d9809d0f46) (w 0x1e6a009cb010f42 0x1b5447285870496 0x51c273879d1132 0x2bb439388270f66)) (q (w 0x2efc00983a10386 0x67c1458b8e8027 0x572037c06f00aa 0x205c1dc81a503e2) (w 0x258a04ec801107a 0x1b5430d88e51656 0x27d2056c8990db6 0x201c43680b587ae)))) (q (q (q (w 0x139c05680bf8fd6 0x258a04ec09d028e 0x1b5447285870496 0x51c27380bf1132) (w 0xee403d40ad977e 0x2b45fa883d102e 0x27407c8447052e 0x36c413806f006e)) (q (w 0xe8c1098a031906 0x2232009c0130e4e 0x15c3d8808b01b6 0x70c57688150ffe) (w 0x19cc62788290742 0x324c1eb8af30dd2 0x21bc41d884b110a 0x20c5df80130fce))) (q (q (w 0x401e801d00d6 0x1274210847f00ea 0x1ebc26384c3097e 0xad41ce83868027) (w 0x30dc10f886c803b 0xf61dc87bc806f 0x27a02bc4a10cc1 0x26401140098012)) (q (w 0x1ae44f8ba68047 0x2bca037c1ab03f5 0x153c17d40758a9a 0x2662a7878480f7) (w 0x89204ec4731835 0x7dc14f409f8b52 0x2fe2a7889c815b 0x351a060c5a10bd1))))) (q (q (q (q (w 0x55404440c58b46 0x3562d6821c8113 0x35e42c833b10f9 0x165206cc5610b25) (w 0x49c01740db925e 0xba4144831081bb 0x23a401c82b9122e 0x197444c40e58736)) (q (w 0x2fe08b80be81eb 0xedc1e889ff1701 0x8e011829081ef 0x30204bc0970171) (w 0x3061da854b07a6 0x222081c3b502d9 0x11f45134089873e 0x23340658008820f))) (q (q (w 0x7f40d5812703ca 0x32e08684628013 0xe2091c41f12dd 0x4b64f084cb041e) (w 0x12098c92f0b2d 0x16e209ac24f04a2 0x33ba0a2c4af094e 0x51e0a2885f0976)) (q (w 0x217a0a8c92308cd 0x51e0a384b9095a 0x5766648a450bed 0x1eec40180f50fa9) (w 0x3d4368416d903e 0x3d6109820d0f6e 0x1d7c3c587250bb9 0x298c2438b4a82eb)))) (q (q (q (w 0x1d20bec3b706a6 0x344007417f8dc6 0x562068c5830fa6 0xe5c3d141598b06) (w 0x57c06d41898746 0x1e6c08b80ba81b7 0x2ee3ce841b0aa2 0x154408b84d108b5)) (q (w 0xf3c2cb84e11522 0x19dc351862d015e 0x2d4430a85d90a76 0x233c0f780bb0412) (w 0x156420d8551089a 0x6a448087b68177 0x58c028415f96a2 0x19dc37e855100a3))) (q (q (w 0xe2c05d815f0c2a 0x2ee20d8551119e 0x15640afc2030f2d 0x9ec38f418b8746) (w 0x1e7c20d8551055a 0x1e7a0c7c44d18da 0x3194327818f08ea 0x15640fe8799034e)) (q (w 0x106c05d81d50316 0xe841d1838b0aa2 0x2ee0c48397119e 0x165c29e84030705) (w 0x62e27789090262 0x62c0c7c3a30f51 0x2e41d187ab0176 0x290447889e48177)))))) (q (q (q (q (q (w 0x15ca0c5c29d094e 0x199c48086db060a 0xa740c58a4112fa 0x2094439814710c2) (w 0x1eb20cac3b90ad2 0xce205dc3a30176 0x1ec20ccc901087e 0x6761d180db0ac2)) (q (w 0x106c57c418f831e 0x106c4a5419f8fc2 0x68e0d187ab0f3e 0xdbc2a48ae50ce1) (w 0x69c5be808b00e6 0x2c04671819f0346 0x1544467838b0776 0x143c06c850709c2))) (q (q (w 0x1ce2b08595079e 0x2d44066c0cd0af1 0x1e9c463879e833f 0x1e84338819f0466) (w 0x15ec24e8073015e 0x24bc1ef84010306 0x3642ca84e1079e 0xe841d1838b0ac2)) (q (w 0x2ec05c8397119e 0x6240c78551033a 0x1f9c58787fe80e7 0x19dc0d381a906e2) (w 0x1a7c352814f055a 0x1cc60688771052 0xe2c0ce818f0aa2 0x2e41cb88cf0742)))) (q (q (q (w 0x1ce05d850f0312 0x1e720a7c3b90315 0x1e5c58f818f8bde 0x2ec31d879b1202) (w 0x6761d1891500e6 0x1b5c2508c89031d 0xe8c05d819d00e6 0x63e05c83a30f56)) (q (w 0x1eaa098cb590261 0x13843cf847d00ae 0x8043ce815f0262 0x2e41d083a30ab2) (w 0x36c29e80730176 0x4c654f8afe80af 0x57e1dc818b0f4d 0x57c41888e70fad))) (q (q (w 0x21d20afc79f08fa 0x49468f85f1050a 0x2bfc098805900aa 0x15609987ab02be) (w 0xee449d8299142d 0x1db439b80b30942 0x1e743d085a90f56 0x1543cd879711da)) (q (w 0x233c1c581ef0f3e 0x2ce570879880ab 0x14f402b80550ab1 0xe841d1839701b6) (w 0x63c03980bb0172 0x1eac15689ee80af 0x36e3cf87a900e7 0x1e7c06d84710f51))))) (q (q (q (q (w 0x36e4678bb916a2 0x4962878b0119c5 0xab43cc8c7b0f55 0x1e7c09287a90aa2) (w 0x1544092807282bf 0x1ce3cc81a70f3e 0x63c02b815f01b5 0x233c1d083a30176)) (q (w 0x15e0c480b9072e 0x19c41cb88cf18dd 0xb4428884368173 0x1fb414e82ad16e6) (w 0x195435180b90fde 0xe2c33886750d26 0x105c1cb8bb90742 0x13841ec87aa8177))) (q (q (w 0x1a7c3cf8b730dea 0x11ac05d80af079e 0xe8c1d088cf0f5a 0x6a42bc838b072e) (w 0x233c5dc84170f36 0xe8c3d483970746 0xd1c1e780ae8177 0x6a40bb803481b7)) (q (w 0x53c3ff4035855a 0xcf42e680350fde 0xab42368c6d11a2 0x1eac3cf8bb902c6) (w 0x19c405783cf068e 0xb428788cf0ca2 0x2be63787ec806b 0x6a405c80db0129)))) (q (q (q (w 0xd420b8bb9119e 0xe8c1d080bb0f52 0x2561f7838b072e 0x1fbc3ff829d0141) (w 0xd447580af012a 0x2ec01687a9082e 0xe841d1838b07de 0x1e9c1cb8bb9119e)) (q (w 0x27c45140358746 0x24045ec81490f62 0x11c41cc80210f2e 0x1db439b87270f3a) (w 0x19d433c86550c5a 0x1e8447082450742 0x23ac15683a312ea 0x2f5449783470716))) (q (q (w 0x15c01a84210106 0x1e8447080510aca 0x2ee446783a30716 0x332010c8eb072e) (w 0x1e7a01ac1a91772 0xe841d180350042 0x8602e8397119e 0xd61dc85a9121d)) (q (w 0x861d180210f35 0x1e5c0d4893715e9 0x1bf43b688f880a3 0x24044768cb10f52) (w 0x18943cd81a900a2 0x9141cb83a30042 0x1744402402180ae 0x14636b86931912))))))) (q (q (q (q (q (q (w 0x1ca02ec1c715a1 0x233c3d687a9122a 0xd0427a8b9480e7 0xe841d18b0100e6) (w 0x1404b8253072e 0x15c010825904b6 0x861cb83a30f46 0x257a039c993010d)) (q (w 0x1cc207873909b2 0x854686814b018e 0x1584016822117da 0x156402b83a10746) (w 0x4c2041c021083e 0x21e20f825511da 0x241c0a08be912fd 0x25620f84ef12d2))) (q (q (w 0x2543d880550f59 0x20c0438bed042a 0xe841d18559083e 0x843698057072e) (w 0x11dc24f864880ab 0x1e7c3d387170f56 0xe5c46783a10746 0x1eb4041c0210da6)) (q (w 0x25602a80878746 0x1e9c38b855506b1 0x7bc08a879b0f46 0x254277855908c6) (w 0x9141cb88cf0746 0x25602a802100ae 0x1eb41dc802d0f61 0x10240418555193e)))) (q (q (q (w 0x1e6c3d187a10f4e 0x233c1d083a30716 0x2d4404a8415072e 0x77c231405580aa) (w 0x13fc495853d0ab2 0x96412d892f000a 0x156010805700aa 0x2fa406389a1081d)) (q (w 0x2fb4686814b00e6 0x8dc0fe82090332 0xe841cb8559083e 0x15400386d300ae) (w 0x18ec3f240738042 0x6542d480510f2e 0x1cd43d087b1043e 0xe8c1c580c90f3a))) (q (q (w 0xe844808057048a 0x843698055000e 0xd40ca405180e6 0x254699805c812b) (w 0x19a433385c50db6 0x1764be87a10456 0x203c436818b1029 0x17440188051016)) (q (w 0x6ac00486cb00f2 0xe8c1c5805103fa 0x25f43698397119e 0x1c1d0890100e6) (w 0x652004c02100aa 0xe8c1c587b10106 0x1cc36980070742 0x15c004805504a6))))) (q (q (q (q (w 0x261d187a10042 0x1540398007010d 0x7f403440518042 0x154003805704b2) (w 0x14400480730042 0xd4c60540098aae 0x1ee43f58807101e 0x14625887268043)) (q (w 0x218202ac4a10139 0x15433640578b36 0x6a405f405582ea 0x1160d5804480bb) (w 0x1a649485430121 0x15a45ee80091779 0x21da041c81300e7 0x21e437887d09c6))) (q (q (w 0x24641084e31045 0x296a04ac61d10e1 0x3f40c889ad0e92 0x1c744d6881f1616) (w 0x1b6c36e8695141a 0x201204bc191138e 0x202c40184190286 0x50c41d4097812e)) (q (w 0x25c4328d331052 0x1ef204bcbe30e6a 0x1eec3e184190e36 0x25e04b809d8f9a) (w 0x5b404fc1a11401 0x20a401d87e68143 0x644050803b90ca 0x1f4c20c89888143)))) (q (q (q (w 0x28440588151006 0x2be1db88148143 0x28405783b70075 0x40c422403b813a) (w 0x276271875518b2 0x20ca050c0911049 0x138c3d540b98eaa 0x203c271880c8177)) (q (w 0x84451e40bf9022 0x3442063c5830ab2 0x5540348179124a 0x2a9c2d184e509c2) (w 0x2af41da83d3018e 0x160c610848d19ea 0x19641d840699a0a 0x13c33d868b0602))) (q (q (w 0x5e43fc86e70dda 0xf4c1a8878b0ebe 0x2114545838d076a 0x123467a8abd00d2) (w 0x168c27285831a0a 0x1a12027c0c7154e 0x13c39340698246 0x31e36b8ac2809f)) (q (w 0x3365088b9b149d 0x28206dc3b71165 0x17240478b3119c2 0x284436e86e1141a) (w 0x22cc2d380db0452 0x2fc02780950012 0x23e39388690942 0x1b7c050868b1091)))))) (q (q (q (q (q (w 0x210c4e383a507a2 0x2bdc106894f0aba 0x25400480db1166 0x1c9c43484a1009e) (w 0x26744a68c4681fb 0x2445985a701b6 0x13c393809510d2 0x48c45680908247)) (q (w 0x23c36f82130d16 0x169c06d80fd1422 0x13c04a80091166 0x23e3d48727017e) (w 0x208a05dc0bb0e4d 0x27207ec09d074a 0x3f448b4125918a 0x196c02a8af7129e))) (q (q (w 0x2445985a70176 0x1b0c05f804f012a 0x28202ac72709c6 0x2ec02a88ad024a) (w 0x1c9c04a80091166 0x15605d816f009e 0x48c2af83a50121 0x224436f868b0422)) (q (w 0x23c2f788b30b4e 0x13c04a800901b6 0x1ea402a85690e4e 0x2a14342405580aa) (w 0x6941da89dd0d0e 0x2ee405c80a90142 0xe946528af70fee 0x8444aa8a8b073e)))) (q (q (q (w 0x2445988690f52 0x283c1e785570ab2 0x2542708055010e 0x28202ac04f0e4e) (w 0x8441cf83a5013a 0x155c2ac80091166 0x1540278727012a 0x1c9c02a84e30f56)) (q (w 0x21e4b087aa80ab 0xb2a047c41f0195 0xde40a84091809e 0x283c06c806d125a) (w 0x1ecc036c5570ac2 0x258402a804f09c2 0x33944be8096812b 0x1c9c043805501ca))) (q (q (w 0x244004809512c2 0xde42ab409d8416 0x118c4e881810b2e 0x7f420f89071572) (w 0x15ac42c40a18416 0x25f42e280970dba 0x28439a80e5013a 0x21c02a84e10416)) (q (w 0x352c5f189610e4e 0x2760488009012a 0x1b74050c56b0f61 0x221a054cd4b0b8a) (w 0xec15c839b0e16 0xe410a81e91a72 0x21c02a872709c2 0x2f8c04e87350152))))) (q (q (q (q (w 0x258404a80910012 0x2e608f88868077 0x2f8c33386db0141 0x1e841a8813e8143) (w 0xec05c80a119ca 0x15427087350152 0x2546a58be312c2 0x27404780910012)) (q (w 0x2da01dc05509c2 0x1cd44be80970142 0x24a408e80e91572 0x150c1a683c508c6) (w 0x2440048d4b0076 0x13840438961012a 0xee2ac80550e4e 0x118c2ac85ef0219))) (q (q (w 0x138402a803b083e 0x13c00487b2810f 0x23e01d85590422 0x1e943d386e50f31) (w 0x1ecc03687b10f2e 0x7bc393804f09c2 0x844043820f0412 0x23c02a803b0ab2)) (q (w 0x111c07488748077 0x21e01d8a2080db 0x28341d884810109 0x267434286890cf6) (w 0x233c4268a6711fa 0x1c9c41587cf08fa 0x21c60b88790076 0x27c2042cabd009e)))) (q (q (q (w 0x241c44d82ab0e96 0x249c34388670ce6 0x21453388fd133a 0x305c02a84e1107a) (w 0xe44393833b010e 0x20ac55e803b109a 0x5a45714085809e 0x80c4ca854503ca)) (q (w 0x23e16c89350242 0x140ef832b08cd 0x36412c80cf0ab2 0x12a41504091941e) (w 0x1a2c5a785130bb6 0x1b6c36f82f10d2a 0xf442508b090c02 0x206c3dd88291276))) (q (q (w 0x208c3a4877b1032 0x25e250809e812b 0x28341d88481020d 0x263c34286890cf6) (w 0x11f404b884b0066 0x263a04bc33b0322 0x1efc3e68b0913e6 0x25e6a580970f7a)) (q (w 0x28944ce806910bd 0x25c41a8877108a 0x1a66a58a8d012a 0xe9c2a280a71381) (w 0x2bb449a8121011e 0x276c4f98a00811f 0x201c401881507a2 0x1a66a58069101e)))))))) (q (q (q (q (q (q (q (w 0x118c16780f912ad 0x283420f8107088e 0x1b7414b88950c12 0x24ec0c8847d0db6) (w 0x20bc3e084a11402 0x21644298809103a 0x1c9c5f18d4b00d2 0x21c0478a8d119e)) (q (w 0x24427080550076 0x23e042805509c2 0x36406781cd07d1 0x233a04aca0f0ac2) (w 0xc43d240978076 0x1eaa018c6df0d16 0x1e941db809d9402 0x2545f1879f0062))) (q (q (w 0xec0438085011e 0x2543d884e10e4e 0x214047803b09c2 0x241c4054031810e) (w 0x1b5c1b58a290556 0x155434386850ce6 0x1fac1e88391133a 0x20244018815015e)) (q (w 0x1fc03b409f901e 0x3cc3ee85430a8a 0x119c4838461116e 0x3342ef808b0556) (w 0x19cc36b836f06d6 0xedc4c786870d0a 0x26f203fc39107a2 0x1a142aa86d7183a)))) (q (q (q (w 0xc41db898f00fe 0x2545f18097013e 0x21c042808f0076 0xc6270872700aa) (w 0x26f436d86730905 0x2a3403fc3d10aaa 0x208c38787ed0942 0x2545f1844d0062)) (q (w 0x15401d8085011e 0x25c04384e10e4e 0x352c4c74031958a 0x28642c86730d0e) (w 0x29e43289271075 0x241c15580a106d5 0x35c1c88555014e 0x216441487ff0066))) (q (q (w 0x2545f1809f0062 0x15401d8085011e 0x25c04384e10e4e 0xa5c50488408063) (w 0x1a4416893b144a 0x20fc40d8845151a 0x16f2034cc2d1096 0xfd449d8a25152a)) (q (w 0x1a2c07c8a8d105a 0x7c40d286df1282 0x212c42280cd0452 0x206c19d8807185a) (w 0x1a43ec409f907e 0x25c01887f1013e 0x214047809517c6 0x138439380550076))))) (q (q (q (q (w 0x2342f54031810e 0x1a63ff8555036e 0x1a43f38b7f0f61 0xec2034c8770062) (w 0x23ac33d89c50552 0x20ec6a5836b0ce2 0x10cc48382ab1a1e 0x1ffc019855500d2)) (q (w 0xc4164872d0ed2 0xce27080550076 0x1a6507814b01b1 0x2163d98b7f0fd1) (w 0x2140db874b0099 0x1a46a8895d182e 0x138420f8907056e 0xc401d8055009e))) (q (q (w 0x11e40b9808480d3 0x2aa43e78419093e 0x21e4400874b1aa2 0xc401d8727009e) (w 0x23b40e6406980d2 0x34545c2842b0256 0x36406783e900b2 0xcc0348a0f0ac2)) (q (w 0x138402a803b0062 0x13c547803386a6 0x24454587b080d3 0x154270803300d2) (w 0xa5c03680c28067 0x1eac36d893b0c36 0x2d145dd8c110f42 0x16a4132803b119e)))) (q (q (q (w 0x15427084630e4e 0x49c01789110066 0x118c5ac89770566 0x2a2c4f4853d08c2) (w 0xbe02a803109c2 0x96c0028a231709 0xc402a802f04b2 0xbc2558556805f)) (q (w 0x1fa017c031009e 0x1e6a034c8cf178a 0x30dc37085c914c2 0x2160c885a904ca) (w 0x1eac25086fd00fd 0x2d1404240878b52 0xbc06480330e4e 0x15540be408584ca))) (q (q (w 0x16f468487f510be 0x1fe1c6807e811b 0x266c5bf80f50fae 0x113400584790032) (w 0x1b6c34a85a90592 0x1bdc566400b938e 0x107c5d6806d052e 0xec02a84e1011a)) (q (w 0x199c5a285a90ad2 0x1c9c01989c70db6 0x2dfc01987270016 0x21446780550062) (w 0x23ba005c03b005e 0x30745b18835083e 0x2c24e84a10e6a 0xbc01985690e4e)))))) (q (q (q (q (q (w 0x154018808516fe 0x2d2425084968017 0x2c3ed88530fe6 0x644017808516fe) (w 0xcc39385a90062 0x1ed40d2817c8017 0x16a42aa879716fe 0x1e5a00cc3d10942)) (q (w 0x1f0400c87b71516 0xc4393800b0f8e 0x1fc402400b8066 0x5f200cc3530e1a) (w 0xf442aa85a70352 0x1fac5488558805f 0x1fc0178aa480ff 0x1c9c019800b0062))) (q (q (w 0x237c545879c805f 0x79c06e800480ff 0x4d45d3812903ca 0x8041728d0b0566) (w 0x2c03f802e810b 0x16cc16e85568017 0x138424e8735120e 0x1e92017c56900aa)) (q (w 0xc4017800b0e02 0x1ac3ae400b8066 0x1e6a035c9cf0406 0x11344568bbb010e) (w 0x1fe467806b0592 0x113401780190fd5 0xcc56285a70592 0x2c03588ed0e4e)))) (q (q (q (w 0x1c9c03f80550062 0x2c56280330076 0x1a200cc0550062 0x169c164803b089a) (w 0x2fc43978727158a 0xcc0058b011002 0x6402780550062 0x2c38087a28017)) (q (w 0x1eca005c03b0062 0x2c004804f19ea 0x29468a801c8017 0x6615c84df0a12) (w 0xbd200ec17f0a39 0xbe24984990652 0xc6600802d182d 0xce0d58b6f0619))) (q (q (w 0xee30386190d91 0xa8c02c805b005d 0x30a422188c1054a 0x10842b18cc50986) (w 0x1e5c06a879a805f 0x218c53382cd0f46 0x1a2c37e87a10f3a 0x1ba437688e50ce6)) (q (w 0x2eec3a580710f4a 0x16651680558f5a 0xc402c83c50a91 0x1660828a7d0466) (w 0x61c0028b6100ed 0x132c15a812f079a 0x15401c839b0622 0x97c5168a7d0062))))) (q (q (q (q (w 0x38402c853f15ae 0xc3458d8c1f008a 0x55c1e5823916fe 0x156578802f020a) (w 0x843cb84730189 0xe6c5ed87a90f5a 0x2b5c48a8557111e 0x13c5bf80390bde)) (q (w 0x110c24e8a7d005e 0xf2c02380550546 0xd8c3d0402195e2 0x1eb403886e90cce) (w 0xe2c1cd88cf0e96 0x28b456b85570062 0x7440e580790412 0x111c14b82a3061a))) (q (q (w 0xf2c11c8021135e 0xbc53e8b7f15e2 0x299c1e3879a8043 0x1edc04d8098808f) (w 0xaac22984730336 0xabc023839b0622 0x189c4e98c7518e6 0x2f6c3ac87a90dd2)) (q (w 0xc453e804f0072 0xe6c0458394808f 0x245c0fe86c70716 0x17bc1198031008e) (w 0x14f42a2841f084a 0xbc0278021082a 0x62010ca7d16fe 0x2f4c3a5899b083e)))) (q (q (q (w 0x28ec01840199662 0xe9400c8ad7009a 0x132c3d4401994fa 0x1342a5854d0f46) (w 0xe456b8a7d0062 0xc6010802f0032 0x11e5e9812d0e95 0x1343d685a10f49)) (q (w 0x6401888df008e 0x2b5c0108a7d005e 0x86285831e8033 0x64421a85bf04b9) (w 0x139c56d402f97b6 0x87c01787c5007a 0x2aac02e402f97b6 0xc63dc87eb101a))) (q (q (w 0x31dc41b80c70c49 0x28b4018821f005e 0xeec0648bdb01e2 0x29f40a680eb16d6) (w 0x2b0c638402f97ba 0x2b6c31386d70326 0xc437486e7043e 0x2f6c0788a2d0eb2)) (q (w 0x60c0c283bb0192 0x84017849509c2 0x865ee8a7d1182 0x2b6c17583a11689) (w 0xf6270832d0646 0xe6c5a28a670b95 0x297418e82eb0742 0x28b4018803d092a))))))) (q (q (q (q (q (q (w 0x2f7453e802f01e2 0x41401082a50072 0x422284430212 0x1c0406480190842) (w 0x233c073400197b6 0x1e843a58d4b14ce 0x2b5c2658bbb0f62 0x2f7453e84210002)) (q (w 0x6448a87010072 0x8604e87ac8003 0x28da017c3b91069 0x1b5c010802f006e) (w 0x24543a589c30dce 0x29f400c8bdd0e02 0x2804422402f8002 0x1b9c36b83d70772))) (q (q (w 0xbc055816b0b0e 0x1d2c53e8001009e 0x2f7438089150f5a 0x6438087b10032) (w 0xbe20f84de8003 0x2b2000c8d70001 0x2a6c3ec87bf0772 0xf5c2e540318a9a)) (q (w 0xc46098bf70772 0x38c0ac80d10492 0x400c8bdd14fa 0xae439e83c48063) (w 0x235c01840378236 0x235c3a580a28063 0x11e01888df007b 0x8b40258b1b0089)))) (q (q (q (w 0x82458182a50546 0x29f40698046808b 0x38a023c0310bde 0x645f7803d006e) (w 0x11c01885ef0842 0x24a01bc0190126 0xee405a403d8032 0x1f5c5b187d90fa2)) (q (w 0x235c5ed87b1001e 0x29f4027803111be 0xf400c80370e02 0x1b9c36b8020808f) (w 0x8403a87a28043 0xf43d8804f0772 0xe4023802f14fa 0x12e00c80370e02))) (q (q (w 0x20dc41a8a9b1371 0x2b5c5338d4b0096 0xf4023802f0f62 0xdc380803914fa) (w 0xc5426e402f8032 0x42402285b3010a 0xce0198209039e 0x1b5c1b5856b1095)) (q (w 0x1ba43738d1b0ce6 0x10ec2c282ab05ba 0x352c5dd8a670e96 0x2b5c2ae803317c2) (w 0x1c0453e804f083e 0x233c5818019006e 0xc4017820913c2 0xe65778be08067))))) (q (q (q (q (w 0x314201ec3a11241 0x299c6a587b10042 0x27840198039007a 0xdc380802f0412) (w 0x6653e80190062 0x1ec4601866b0e9d 0x2f7400c8a7d16fe 0x2b5c5338d4b0bde)) (q (w 0x8646b89150e96 0x1db2017c5ff0201 0x1e5455b87791406 0xc636b83b90012) (w 0xce3b6816f0ef1 0x27f401887830b56 0xc63c786d70772 0xde15684e90ee1))) (q (q (w 0x1e0a01cc3ad0af1 0x166c01ec7950012 0xc43be40458b4e 0x175c33e802e8063) (w 0x6fc0fb80170e4e 0xd403e40178376 0x542e985e70e4e 0xc430c8223002e)) (q (w 0xc1c0d3859f02b6 0x2adc3198249116a 0x33d43e040158dae 0x7dc13281b7017a) (w 0xbe3fe8d4a802f 0x5c0178b010f35 0x7c436b856914be 0x1cdc37e88a2802f)))) (q (q (q (w 0x56c0188569005e 0x92418381a70b3e 0x1b5c55b88b50c66 0x2adc0fb80170f7a) (w 0x69c01c40178dae 0x20ca017c6d7156e 0x2de4242802f0a96 0x127446480f91496)) (q (w 0x1ab425e847f028e 0x186400b829b0bae 0x56c55b83070062 0x69c31982490b3e) (w 0x1b5c45a80150a1e 0xd6c6488192805f 0x11fc0a38a4b005e 0x175c07c86ad097a))) (q (q (w 0x5c14d88c90376 0xc430c82230ad2 0x12740d3859f02b6 0x18cc12488b5060e) (w 0x5428786d7156e 0x29741848526802f 0xbe2758335092a 0x20cc1d6854b1505)) (q (w 0x10cc0a38a6f005e 0x2de40a68015002e 0x22d41248ab7093a 0x18cc36b81a70b3e) (w 0x1fbc05887a0802b 0x27ac0df81f300f2 0xe5c5b38c4d0f7a 0xd441d689fd197a)))))) (q (q (q (q (q (w 0x1b5c11181a7036e 0x15e404088cf0c32 0x160c0d3854b082e 0xc44514017802a) (w 0x15cc017c4b90976 0x5c390875b0326 0x5e36b82230ad2 0x160c2a58a9717b5)) (q (w 0x27ac1c588e2806b 0x111414b80f906be 0x127430c88eb0886 0xe636b82230ae6) (w 0x1f0c06f81f31369 0x84466587fd00ce 0xe3c55740478f4e 0x1dfc00d884100f2))) (q (q (w 0x44403387a70746 0x1fd41008aef103e 0x186447581b7008e 0xe4427880b0037) (w 0x88c1a883b9034e 0x193420a87270073 0x2b0c2cd859d006a 0x5436b822306a2)) (q (w 0x20bc50187a0806b 0x201446f87ef00f6 0x5e00b8015006a 0x20c4561801b00ad) (w 0x1b3c3cb401b8dae 0x1a5c0068b16806b 0x6c20f897f15ae 0x80446480f9006a)))) (q (q (q (w 0x280c2ac81ef041e 0x5c30c8223034e 0x213c20f8038801b 0x2f1c3a98719005e) (w 0x15cc4fe859d197a 0x88c2b4800d1a96 0x5c00a85830dae 0x1c343a3802e801b)) (q (w 0x107c405401b802a 0xfbc039801b0072 0x3b4402857313fa 0x6dc00b800d10da) (w 0x160c36b82230ad2 0x2cc3cb400d802a 0x352c2b74015836e 0x21442d3886a802f))) (q (q (w 0x5e03980168037 0xbe40888d910a9 0x15ca01ac6d711b1 0x1ee4057880f1596) (w 0x88c2b480350e8e 0x69c14d80310dae 0x186446480f905c6 0x156454581ef0f4a)) (q (w 0x2436b802f1602 0x237c00b402f91be 0x15a4004802f0a1e 0x3453e86d70446) (w 0x23b46598bc8802f 0x27f40068a7d0012 0x2ee42bc402f8dae 0x321201ac39f119e))))) (q (q (q (q (w 0x6c2a9857906a2 0x2b2c422401b983a 0x15e41a987510f7e 0x46400d815d1772) (w 0x108401a80150536 0x6dc20a853d083e 0x5c0188619034e 0x342ab8a7d0012)) (q (w 0x1b5c4fe82230ae6 0x7bc0f54015805e 0x127400a8559088a 0x186411186d70ae6) (w 0x1c6401885dc802b 0x2400a83b70ea6 0x314a00ac00d14fa 0xc24296401780a2))) (q (q (w 0x10b4193800505ea 0x2de40a68493092a 0x13b42c98245019e 0x51c2b28017068e) (w 0x352c2b989fd093a 0x1b5c11185690012 0x3453e80150c66 0x164412a892e800b)) (q (w 0xc453a40158b26 0x13e400a4017800a 0x106c01b40158aca 0xbfc021401b88ea) (w 0xd600b8650805f 0x563ca80150f05 0xde3c183930ef9 0x1e3a01cc9af0ee9)))) (q (q (q (w 0x8443b64043805a 0xec2ea40478ab2 0x11e421981330ee6 0x11c3bc80430f1a) (w 0x91c01c403b8f1e 0x172409e826f01f2 0x147c35b86bf0c12 0x184032857d093a)) (q (w 0x23ec569403980c6 0x18fc3048a0d0276 0x109c031805f0c7a 0x331c10c80388097) (w 0x11e42b1803b0096 0x11c3bc80430f1a 0xe63c789370f1e 0x1e3a01dc0470f1d))) (q (q (w 0x1de42d685a3007a 0x10c3c680390076 0x1e1c21383248073 0xa3419a40398072) (w 0xee27584950616 0x24dc49f83b90ef9 0x11401c87930f1e 0x110401d878d0f1e)) (q (w 0xee07c80390f26 0x146c002c0050d69 0x138427c8a7d0b36 0x16cc036849d08c6) (w 0x109c03180650f1e 0x1b1401d80390f26 0x1e32021c7730266 0x1dcc01d80430c5e))))))))) (q (q (q (q (q (q (q (w 0x146201dc1330d8a 0x1e3c23184e1000a 0x18c03284b108f2 0x1601c8793084e) (w 0x1e342758a5d08cd 0x3a40248171000a 0xec2dc810f0226 0x4cc020803f0d8a)) (q (w 0x332c3bd40058ee6 0x11ec3bc878f0eda 0x17c09b813903ee 0x181a01dc0ff00c6) (w 0x7e408a803b0062 0xee3b980390f26 0x292a021c0170c0d 0x1401d8787097e))) (q (q (w 0x54c26384448077 0x109c0bd800501de 0x109c2478444809b 0x134231404f800a) (w 0x1dea026c427009e 0x147c3c0847d1252 0x5c00786b50a9a 0x126c2b287950b36)) (q (w 0x194222849d061e 0x1e4c213813300c6 0x1e3400287730072 0x244c3be40178076) (w 0x166c28d86b50dae 0x138427c849d0f2a 0x18c0328017088a 0x1401c8793084e)))) (q (q (q (w 0x16026803b0f1a 0x1e4c3b980310d69 0x5404140178072 0x5c28f859b0b4e) (w 0x142dc84b108f2 0x19401f803b0f1a 0xe43c980630082 0x562f7878e800b)) (q (w 0x16ac3c780070f05 0x1e4c00a87790106 0xc610f8cc6802f 0xe400b87930096) (w 0x14003878d0ef2 0x15741d1876c8077 0x43bd404b83de 0xec23c847d0f0e))) (q (q (w 0x24003878d0096 0x1db2000c0050266 0x11f43bd800796fe 0x1400b80530f1a) (w 0x1e0201dc0390f26 0x1db4342894f12de 0x1e0c21383bf18c6 0x4003877b006e)) (q (w 0xe43c98005002e 0x14e435a40018efa 0x42dc84b10a3e 0xfc029878d0076) (w 0x1e4c031804100ca 0x1de401c8005002e 0x5400240018f1e 0xa5c00f40018002))))) (q (q (q (q (w 0x1e4aa878e800b 0x127424f8a4b0f0d 0x2c03180650a36 0xfc0208cef0a1e) (w 0x168c2d6803c802b 0x1e003876c802f 0x10424e8a4b0289 0xee56a8cc68073)) (q (w 0xf62d5859f0079 0xee11481f70076 0x10467780390066 0xe60008773007e) (w 0xe2025c77f0ed9 0x246c00f4039800e 0xb43c6877b08fa 0xb32026c8d7052e))) (q (q (w 0x1343c083d11236 0x1a2c07d878712fe 0x1adc35e86950ca6 0xfc0208cef002a) (w 0x1e3400080070ee6 0x1e01c8793005a 0x1e3400385ad0065 0x1e01c8793005a)) (q (w 0x1c3c18cf50ed9 0x167431b40078f1e 0x107c27084ef0f2a 0x561df838d069e) (w 0x110416d852b0215 0x54231806d01d2 0xc3c187930efa 0x4cc3c78ad7005a)))) (q (q (q (w 0x1e041598007083e 0x16b43bc40158572 0x1dd424e88df0a36 0x27c414b85550b66) (w 0x199c3398a0d1482 0xe341fb86870d12 0x243c183b507a2 0x18403280190016)) (q (w 0x1df43c6878100c6 0xaac15c80150f1e 0x4da00ac0010266 0x2cc43b6403393ce) (w 0x241c232818313a2 0x5420f81330f1e 0xf43bc4015800e 0xcc1ff4039808e))) (q (q (w 0x7bc1c583b7022a 0x15642ab878308c6 0x184032800909de 0xe420f806300be) (w 0x181a019c02d0f26 0x1e540168793001a 0xe61cf876c801b 0x4dc08a8aff0aae)) (q (w 0x107c099806300be 0x1dcc00a800d0006 0x1c07c80330006 0x12001c78f126e) (w 0x12742ab84430716 0x182432b86b70a32 0x107c03180650c16 0x1449b813c800b)))))) (q (q (q (q (q (w 0xc3c6800b08fa 0x400a877b0f1e 0x1462001c00701f2 0xb43c6800b093e) (w 0x1a4c35b8b0b0f26 0x19409e86070c12 0xfc0208cef00c6 0x1dec380876c800b)) (q (w 0x3e449b800508f6 0x10400185b9000e 0x63c78001007e 0x1e02001cad71a95) (w 0xb4c1c582ad0046 0x108c2128297003e 0x45c222844b0eea 0x11d409e813b01f2))) (q (q (w 0x51450880030ef6 0x17c032803b093a 0x10400089ab00c6 0x194c3048569007e) (w 0x331c31d86d70c7a 0x1611481f7007a 0x11d43bd80031421 0x26ac17180f9027a)) (q (w 0x15a401f80410002 0x18ec36b863d0c12 0x8a40fb803d198e 0x1752001c0050f16) (w 0x182400185b908de 0x7dc1148cc70c7a 0x44d58133036e 0xe01e803f0082)))) (q (q (q (w 0x163c0838f18c1 0x266c591877b0efa 0x45c3ba81fd0eda 0x18c02f813b022a) (w 0xfc02080011356 0x1e32986090ee6 0x1941c58d4b07fd 0x155c3c1856900c2)) (q (w 0x1c23a877b15ae 0x26ac31e86410d16 0xf401f80410002 0x1e01e80310006) (w 0x9b4122806f0009 0x1b6c37086530b92 0x11d43be821f1586 0x1db43ba899b0ef6))) (q (q (w 0x1dcc00381ef03ea 0x18c030803d0006 0xfc02080011356 0xc2f787788007) (w 0x36665876c800f 0x18c02f81f319a9 0xfc02080011356 0x1c01a8772802b)) (q (w 0x1c0258c6c800f 0x246c006877b08ea 0xfc02080011356 0x37a001c0030ef2) (w 0x23d43c1836500f2 0x1db434c83930422 0xa744618a3f00ce 0x11bc07f81330592))))) (q (q (q (q (w 0x10400089ab082e 0x183c28f4007807e 0x19407f84b102ca 0x44d5847300c6) (w 0x4f200fc03f0082 0x26ac239804311c6 0x1e3401f80410002 0x2aec00540238006)) (q (w 0x19428f851d093a 0x331a018c78d00c6 0x7bc10087790452 0x172400a87750aba) (w 0xc435b86bf0c12 0x26ac239802301f2 0x1e1c01f80410002 0xc3c68045003e))) (q (q (w 0x7c1d2876c803f 0xe2c01c8c6c803f 0x72011c6530002 0x194004879509ce) (w 0x2374044401d80c6 0x1db43be80051196 0x194c00a87750046 0x44d584730c12)) (q (w 0xc3c6803f0082 0x16099801f0ef6 0x9d43c085f90ef1 0x243c183b7133a) (w 0x147400584e70f2a 0x1434386b70db6 0x18c032801f0ef6 0x10400089ab08e6)))) (q (q (q (w 0xc3c68045007e 0x1dcc4a7876c800b 0xdc3bd401f800a 0x10400e89aa8063) (w 0xc407b401d807e 0x1843bd801d0f06 0x10400089ab08e6 0xc3c68045007e)) (q (w 0x1df200ec01f0f02 0x1e2c3c3842112de 0xfec25084b10d0a 0x1941db83d10d62) (w 0x1e0c022806300c2 0x2401040318f1a 0x7c3c0801d0062 0x1e3423980050ee6))) (q (q (w 0x26ac09985690006 0xe01f80410002 0x1dca002cb2f0775 0x4543ba8005001e) (w 0x4cc20b876113be 0x239435b89d30a96 0x139c2398ad30d66 0xc3c9802d0f1a)) (q (w 0xfc02080011356 0x1400c8786800b 0x1e3409985830b42 0x1e0c0018793005a) (w 0x2d3c3c0400595ae 0x1a2c03288d70efa 0x1e342398ad30d7a 0x10400089ab005a))))))) (q (q (q (q (q (w 0x1e4c56b8783007e 0x22c4217400f8006 0x1ac424e81970092 0x283c1e7877d076a) (w 0x3c270800b01b2 0x11cc031806100ca 0x44d5802d0f1a 0x2b5c3c1803f0082)) (q (w 0x1e4c00287950ac2 0x343bc40058006 0x2b5c3c180050b5a 0xc3c9802d0f1a) (w 0x4420b85b8800b 0x1704303878b0af2 0x11cc09981a5002a 0xc3c9802d0f1a))) (q (q (w 0x26ac2a5877d06a2 0x2e000803f0082 0x1dd400589210ee5 0x6c3c0400d91ba) (w 0x1e0c0c6896719de 0x1e3402f80650182 0x1dec0018793005a 0x26ac2a5877d000a)) (q (w 0xe2c01f80410002 0x237c3ba400d801a 0x2e00687730016 0x8c1e7868707ed) (w 0x302c3ba88dd1622 0x1c3c3801119de 0x1e0c3b98393076a 0x19400485610bde)))) (q (q (q (w 0x1e34239813300c2 0xfc02089ab005a 0x41a880050ef6 0x1e00187930efa) (w 0x1e003800b0f29 0x2b4c35988e5054d 0x26ac239854b09ce 0x5c000803f0082)) (q (w 0xb43c680070ef2 0x1dca005c0030f26 0x253c3048775002a 0x1e043b686870112) (w 0xe4c1da810318c6 0x2c3ca80090f06 0x1df40038779002e 0x1e3423980050ef6))) (q (q (w 0x4cc0018793005a 0xfc02080011356 0x15643c740018f1e 0xc109876c8007) (w 0x63c780010ede 0xe1b3838f10c5 0x105c002c91b0eed 0x9c01589510eae)) (q (w 0x1e3b283530052 0x1c3af841b0009 0xd4c01480270056 0x243a940058eca) (w 0x1e1eb83d114fa 0x1d4c24883b7172d 0xba005c0090aca 0x26f42b783b102c2))))) (q (q (q (q (w 0x36000859d076e 0xccc1a282d30e91 0x1d8c00687530a4e 0xa5c005876b09ce) (w 0x13843af80130886 0x11643ab84150836 0x1954351893908ae 0x19c433a86d70cf6)) (q (w 0x143b4800706e6 0x9c378802b0eca 0x15442268029004a 0x264439f400586a6) (w 0x15640f78b011202 0x1d2438087368017 0x14005873b08ea 0x1c1b986790c5a))) (q (q (w 0x1544013802b0eca 0xe7c39b400586a6 0x1d443b2800b8aae 0x1a245a74005800a) (w 0x9940b3400d8caa 0x1cdc00580050eb6 0x140b78746800b 0xfc41b640058e6e)) (q (w 0x34475866f06be 0xcec50586510c9e 0xe3c1a780270056 0x1c1b6400d853a) (w 0x1da459686630cde 0xac0068763005a 0x1d441c7834f004e 0x143ab829d0016)))) (q (q (q (w 0x1ff439d40078e9a 0x19d432a82d508f6 0x243b5854d0006 0x1d5c14e80070ea6) (w 0x1d341c78737000a 0x2c3a880250056 0x1654587368007 0x1e0018ad70e91)) (q (w 0x1d32004c0271349 0x18ac33b8009071a 0x1cfc0d281f103b6 0x1c3a9873716fe) (w 0x9c00287430aaa 0x1d2400587510052 0x332c39b40058006 0x143a380030e92))) (w 0x171c00085dd0eca 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h13 h17 h23 h29 h33 h39 h45 h58 h60 h106 h116 h122 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1471775 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4076,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1408,Z2462,Z3498⟩,⟨⟨Z453,(R Z4165 u60 60),Z453,Z453⟩,(R Z1638 u128 128),Z2703,Z3756⟩,⟨(R Z868 u17 17),(R u6 Z1918 6),Z2850,Z3905⟩,⟨(R u71 Z1153 71),(R Z2217 u123 123),(R (R Z3210 u122 122) u128 128),Z3995⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4107,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u29 Z1486 29),(R u121 Z2519 121),Z3570⟩,⟨Z524,(R Z1716 u33 33),Z2755,Z3787⟩,⟨Z933,(R u71 Z1993 71),Z2888,Z3927⟩,⟨Z1215,Z2266,Z3272,(R (R Z4021 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4125,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1531 u93 93),Z2586,Z3618⟩,⟨(R u70 Z677 70),Z1789,Z2781,Z3833⟩,⟨Z979,Z2045,(R u121 Z2941 121),Z3948⟩,⟨Z1296,Z2343,Z3331,Z4040⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4149,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1583 u93 93),(R (R Z2641 u116 116) u123 123),Z3696⟩,⟨Z786,Z1836,Z2806,Z3879⟩,⟨(R u6 Z1077 6),(R Z2140 u58 58),(R u121 Z3132 121),Z3970⟩,⟨Z1354,Z2418,Z3386,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1414,Z2479,Z3510⟩,⟨(R Z472 u106 106),(R u65 Z1675 65),(R Z2721 u61 61),Z3761⟩,⟨Z889,(R u70 Z1935 70),Z2856,Z3909⟩,⟨Z1163,(R Z2222 u123 123),(R Z3234 u61 61),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4111,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1494,(R u121 Z2528 121),Z3577⟩,⟨Z563,(R Z1744 u106 106),Z2759,Z3805⟩,⟨Z942,(R u71 Z2000 71),(R (R Z2907 u116 116) u128 128),(R Z3933 u60 60)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u45 Z2277 45),Z3279,(R Z4026 u12 12)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4129 u60 60),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u29 Z1538 29),(R Z2592 u122 122),Z3641⟩,⟨(R u71 Z721 71),Z1799,Z2787,Z3840⟩,⟨(R Z1002 u116 116),Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3955⟩,⟨Z1309,(R (R Z2376 u106 106) u109 109),Z3339,Z4044⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4153,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1609,(R Z2646 u123 123),Z3712⟩,⟨(R u65 Z821 65),(R Z1849 u116 116),Z2817,Z3883⟩,⟨(R u70 Z1095 70),Z2188,Z3158,Z3975⟩,⟨(R Z1372 u123 123),(R Z2430 u109 109),Z3420,Z4062⟩⟩⟩,⟨⟨⟨⟨Z35,Z4098,Z35,Z35⟩,Z1420,(R Z2486 u128 128),Z3524⟩,⟨Z504,(R u65 Z1682 65),Z2747,Z3775⟩,⟨Z896,(R u70 Z1944 70),Z2862,Z3916⟩,⟨Z1181,Z2228,(R (R Z3258 u123 123) u128 128),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1520,Z2537,Z3589⟩,⟨Z576,Z1774,Z2764,Z3823⟩,⟨Z950,Z2005,(R (R Z2911 u116 116) u128 128),Z3939⟩,⟨(R u121 Z1257 121),(R (R u45 Z2297 45) u61 61),Z3318,(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4141,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1566,Z2601,Z3653⟩,⟨(R Z735 u77 77),Z1820,Z2792,Z3866⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R u57 (R u45 Z2070 45) 57),(R u57 Z3013 57),Z3959⟩,⟨(R Z1320 u122 122),(R u45 Z2383 45),Z3373,Z4048⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4157,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1613,Z2653,Z3718⟩,⟨(R u65 Z832 65),(R u45 Z1860 45),Z2838,Z3895⟩,⟨(R u70 Z1102 70),Z2194,(R Z3182 u61 61),Z3982⟩,⟨Z1376,Z2438,Z3427,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4102 u106 106),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1481,(R u57 Z2493 57),Z3564⟩,⟨Z516,Z1704,Z2751,Z3782⟩,⟨(R (R Z921 u17 17) u23 23),(R u70 Z1950 70),Z2882,Z3923⟩,⟨Z1207,Z2256,(R Z3263 u123 123),(R Z4016 u12 12)⟩⟩,⟨⟨⟨Z188,(R (R Z4120 u60 60) u106 106),Z188,Z188⟩,Z1526,(R Z2563 u58 58),Z3614⟩,⟨(R u70 Z670 70),Z1780,Z2770,Z3829⟩,⟨Z974,Z2025,(R u57 Z2927 57),(R Z3944 u12 12)⟩,⟨(R Z1291 u58 58),(R u45 Z2335 45),Z3322,Z4035⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4145,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1578,Z2619,Z3663⟩,⟨Z777,Z1825,Z2797,Z3875⟩,⟨(R u6 Z1063 6),(R (R Z2112 u106 106) u109 109),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z3966⟩,⟨Z1345,Z2413,Z3380,Z4053⟩⟩,⟨⟨⟨Z421,Z4161,Z421,Z421⟩,Z1624,Z2660,Z3724⟩,⟨Z845,(R (R Z1903 u69 69) u109 109),Z2843,Z3900⟩,⟨(R u71 Z1146 71),Z2201,Z3204,Z3989⟩,⟨(R (R Z1400 u12 12) u60 60),Z2458,Z3472,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1410,Z2466,Z3501⟩,⟨⟨Z459,(R Z4166 u60 60),Z459,Z459⟩,(R Z1639 u128 128),Z2706,Z3758⟩,⟨Z875,(R u6 Z1920 6),Z2853,Z3906⟩,⟨(R u71 Z1155 71),(R Z2219 u123 123),Z3211,Z3999⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u29 Z1488 29),(R u121 Z2522 121),Z3572⟩,⟨Z526,Z1722,Z2756,Z3789⟩,⟨Z935,(R u71 Z1994 71),Z2889,Z3928⟩,⟨Z1216,Z2268,Z3273,(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4126,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,(R Z1532 u93 93),(R (R Z2588 u116 116) u122 122),Z3619⟩,⟨(R u70 Z679 70),Z1794,Z2784,Z3835⟩,⟨Z988,Z2051,(R u121 Z2942 121),Z3949⟩,⟨Z1297,Z2346,Z3333,Z4041⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4150 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1586 u93 93),(R (R Z2642 u116 116) u123 123),Z3707⟩,⟨Z789,Z1840,Z2807,Z3880⟩,⟨Z1079,(R Z2141 u58 58),(R u121 Z3136 121),Z3971⟩,⟨Z1356,Z2425,Z3390,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4095,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1416,(R Z2482 u128 128),Z3514⟩,⟨Z474,(R u65 Z1676 65),(R Z2722 u61 61),Z3762⟩,⟨Z892,(R u70 Z1938 70),Z2857,Z3910⟩,⟨Z1174,Z2223,(R Z3235 u61 61),Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1496,(R u121 Z2529 121),Z3578⟩,⟨Z569,Z1746,Z2760,Z3806⟩,⟨Z945,(R u71 Z2002 71),(R Z2908 u116 116),(R Z3934 u60 60)⟩,⟨(R u121 Z1246 121),(R u45 (R u13 Z2280 13) 45),Z3280,(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4130,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1541,(R (R Z2593 u116 116) u122 122),Z3645⟩,⟨(R u71 Z729 71),Z1800,Z2788,Z3841⟩,⟨(R Z1003 u116 116),Z2061,(R u57 Z3010 57),Z3956⟩,⟨(R Z1317 u122 122),(R (R Z2377 u106 106) u109 109),Z3341,(R Z4045 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4154,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1610,Z2648,Z3713⟩,⟨(R u65 Z824 65),(R Z1850 u116 116),Z2833,Z3884⟩,⟨(R u70 Z1097 70),Z2191,(R (R Z3179 u58 58) u61 61),Z3977⟩,⟨(R Z1373 u123 123),(R Z2431 u109 109),Z3422,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4099 u60 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1421,(R Z2487 u128 128),Z3531⟩,⟨Z510,(R u65 Z1684 65),Z2748,Z3776⟩,⟨Z897,(R u70 Z1946 70),Z2865,(R Z3917 u106 106)⟩,⟨Z1196,Z2234,(R (R Z3259 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4117 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1522,Z2541,Z3591⟩,⟨Z577,Z1775,Z2765,Z3826⟩,⟨Z951,Z2011,(R u57 Z2920 57),Z3940⟩,⟨(R u121 Z1258 121),Z2329,Z3319,(R Z4031 u12 12)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4142,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1567,Z2615,Z3654⟩,⟨(R (R (R Z760 u12 12) u14 14) u15 15),Z1822,Z2793,Z3868⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 (R u45 Z2076 45) 57),(R u57 Z3014 57),Z3963⟩,⟨(R Z1321 u122 122),(R u45 Z2385 45),Z3375,Z4050⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4158,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1614,Z2654,Z3719⟩,⟨(R u65 Z834 65),(R (R (R Z1875 u5 5) u33 33) u39 39),Z2839,Z3896⟩,⟨(R u70 Z1103 70),Z2196,(R (R Z3183 u58 58) u61 61),Z3983⟩,⟨Z1377,Z2453,Z3428,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4103,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u29 Z1482 29),(R u57 Z2499 57),Z3566⟩,⟨Z519,Z1705,Z2752,Z3783⟩,⟨Z926,(R u70 Z1951 70),Z2883,Z3924⟩,⟨Z1210,Z2257,Z3266,(R Z4017 u12 12)⟩⟩,⟨⟨⟨Z189,(R Z4121 u106 106),Z189,Z189⟩,(R Z1528 u93 93),(R Z2565 u58 58),Z3615⟩,⟨(R u70 Z673 70),Z1783,Z2771,Z3830⟩,⟨Z976,Z2028,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3945⟩,⟨(R Z1292 u58 58),(R u45 Z2337 45),Z3323,Z4036⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4146,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1579,Z2620,Z3665⟩,⟨Z778,Z1826,Z2802,Z3876⟩,⟨(R u6 Z1067 6),Z2124,(R (R (R Z3101 u122 122) u123 123) u128 128),Z3967⟩,⟨Z1346,Z2414,Z3382,Z4055⟩⟩,⟨⟨⟨(R (R (R Z442 u9 9) u12 12) u14 14),(R Z4162 u60 60),(R (R (R Z442 u9 9) u12 12) u14 14),(R (R (R Z442 u9 9) u12 12) u14 14)⟩,(R Z1635 u128 128),Z2663,Z3733⟩,⟨Z856,(R u6 Z1909 6),Z2846,Z3901⟩,⟨(R u71 Z1148 71),Z2205,(R (R Z3205 u122 122) u128 128),Z3991⟩,⟨Z1404,Z2459,Z3473,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4091 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1411,Z2468,Z3505⟩,⟨⟨(R Z469 u106 106),Z4167,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u65 Z1670 65),Z2707,Z3759⟩,⟨Z880,(R u6 Z1923 6),Z2854,Z3907⟩,⟨(R u71 Z1156 71),(R Z2220 u123 123),(R Z3232 u61 61),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u29 Z1490 29),(R u121 Z2523 121),Z3574⟩,⟨Z561,Z1731,Z2757,Z3791⟩,⟨Z937,(R u71 Z1997 71),Z2901,Z3929⟩,⟨(R u57 Z1220 57),Z2269,Z3274,(R Z4024 u12 12)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4127,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1534,(R (R Z2589 u116 116) u122 122),Z3620⟩,⟨(R Z682 u77 77),Z1795,Z2785,Z3837⟩,⟨(R Z1000 u116 116),Z2054,(R u121 Z2943 121),Z3950⟩,⟨Z1306,Z2369,Z3335,Z4042⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4151,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1587,(R (R Z2644 u116 116) u123 123),Z3708⟩,⟨Z790,(R Z1846 u116 116),Z2808,Z3881⟩,⟨(R u70 Z1089 70),(R Z2142 u58 58),(R u121 Z3142 121),(R Z3973 u60 60)⟩,⟨(R Z1370 u123 123),Z2427,Z3412,(R Z4060 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1417,(R Z2484 u128 128),Z3515⟩,⟨(R (R (R Z495 u9 9) u12 12) u15 15),(R u65 Z1679 65),Z2729,Z3763⟩,⟨Z894,(R u70 Z1940 70),Z2858,Z3913⟩,⟨Z1176,Z2224,(R Z3237 u61 61),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4113 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1518,(R u121 Z2531 121),Z3579⟩,⟨Z574,Z1754,Z2761,Z3816⟩,⟨Z947,(R u71 Z2003 71),(R Z2909 u128 128),Z3935⟩,⟨(R u121 Z1251 121),(R u45 (R u13 Z2283 13) 45),Z3284,(R Z4028 u12 12)⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z4131,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,(R u29 Z1547 29),Z2594,Z3651⟩,⟨(R u71 Z730 71),Z1802,Z2790,Z3854⟩,⟨Z1004,Z2064,(R u57 Z3011 57),(R Z3957 u106 106)⟩,⟨(R Z1318 u122 122),(R (R Z2378 u106 106) u109 109),Z3353,Z4046⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4155 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1611,Z2650,Z3715⟩,⟨(R u65 Z828 65),(R Z1851 u116 116),Z2834,Z3885⟩,⟨(R u70 Z1099 70),Z2192,(R (R Z3180 u58 58) u61 61),(R Z3979 u12 12)⟩,⟨(R Z1374 u123 123),(R Z2432 u109 109),Z3424,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4100,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1422,Z2488,Z3534⟩,⟨Z512,Z1687,Z2749,Z3778⟩,⟨Z898,(R u70 Z1947 70),Z2880,(R Z3918 u106 106)⟩,⟨Z1198,Z2254,(R (R Z3260 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4118 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1523,Z2551,Z3593⟩,⟨Z578,Z1777,Z2767,Z3827⟩,⟨Z952,Z2022,(R u57 Z2922 57),Z3941⟩,⟨(R Z1263 u93 93),(R u45 Z2330 45),Z3320,Z4032⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4143,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1569,Z2616,Z3656⟩,⟨(R (R (R Z761 u12 12) u14 14) u15 15),Z1823,Z2794,Z3873⟩,⟨(R (R Z1054 u69 69) u93 93),(R u121 Z2104 121),(R u57 Z3015 57),Z3964⟩,⟨Z1322,Z2388,Z3376,Z4051⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z4159 u60 60),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1615,Z2657,Z3721⟩,⟨(R u65 Z835 65),(R (R Z1900 u69 69) u109 109),Z2840,Z3897⟩,⟨(R u71 Z1142 71),Z2197,(R Z3184 u58 58),Z3985⟩,⟨Z1380,Z2456,Z3430,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4105,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u29 Z1483 29),(R (R Z2511 u17 17) u33 33),Z3568⟩,⟨Z521,Z1707,Z2753,Z3784⟩,⟨Z928,(R u71 Z1988 71),Z2884,Z3925⟩,⟨Z1212,Z2258,Z3267,(R Z4019 u12 12)⟩⟩,⟨⟨⟨Z190,(R Z4122 u106 106),Z190,Z190⟩,(R Z1529 u93 93),(R Z2566 u58 58),Z3616⟩,⟨(R u70 Z674 70),Z1784,Z2776,Z3831⟩,⟨Z977,(R Z2035 u39 39),(R u121 Z2939 121),Z3946⟩,⟨(R Z1293 u58 58),Z2340,Z3327,(R Z4037 u106 106)⟩⟩,⟨⟨⟨Z315,Z4147,Z315,Z315⟩,(R Z1581 u93 93),Z2632,Z3666⟩,⟨Z781,Z1827,Z2803,Z3877⟩,⟨(R u6 Z1069 6),Z2126,(R (R (R Z3102 u116 116) u122 122) u123 123),Z3968⟩,⟨Z1350,Z2415,Z3384,Z4056⟩⟩,⟨⟨⟨(R (R (R Z443 u9 9) u12 12) u14 14),Z4163,(R (R (R Z443 u9 9) u12 12) u14 14),(R (R (R Z443 u9 9) u12 12) u14 14)⟩,(R Z1636 u128 128),Z2666,Z3735⟩,⟨Z858,(R u6 Z1912 6),Z2847,(R Z3903 u12 12)⟩,⟨(R u71 Z1150 71),Z2209,(R (R Z3206 u122 122) u128 128),(R Z3993 u106 106)⟩,⟨Z1405,Z2460,Z3488,(R Z4074 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1413,Z2472,Z3509⟩,⟨(R Z471 u106 106),(R u65 Z1673 65),Z2712,Z3760⟩,⟨Z886,(R u6 Z1925 6),Z2855,Z3908⟩,⟨Z1158,(R Z2221 u123 123),(R Z3233 u61 61),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4110 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1492,(R u121 Z2525 121),Z3575⟩,⟨Z562,(R Z1741 u106 106),Z2758,Z3801⟩,⟨Z939,(R u71 Z1999 71),(R (R Z2906 u116 116) u128 128),Z3931⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z2271 u106 106),Z3278,(R Z4025 u12 12)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4128,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u29 Z1535 29),(R (R Z2591 u116 116) u122 122),Z3632⟩,⟨(R u71 Z720 71),Z1798,Z2786,Z3839⟩,⟨(R Z1001 u116 116),Z2059,(R u121 Z2944 121),Z3953⟩,⟨Z1307,Z2371,Z3337,Z4043⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4152,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1608,(R (R Z2645 u116 116) u123 123),Z3710⟩,⟨Z791,(R Z1848 u116 116),Z2811,Z3882⟩,⟨(R u70 Z1093 70),Z2170,(R (R Z3155 u93 93) u109 109),(R Z3974 u60 60)⟩,⟨(R Z1371 u123 123),(R Z2429 u109 109),Z3415,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1419,(R Z2485 u128 128),Z3519⟩,⟨(R (R (R Z496 u9 9) u12 12) u15 15),(R u65 Z1681 65),Z2730,Z3767⟩,⟨Z895,(R u70 Z1941 70),Z2859,Z3915⟩,⟨Z1178,Z2225,Z3257,(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4115 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1519,(R u121 Z2532 121),Z3581⟩,⟨Z575,(R (R Z1769 u33 33) u39 39),Z2762,Z3817⟩,⟨Z948,(R u71 Z2004 71),(R (R Z2910 u116 116) u128 128),Z3937⟩,⟨(R u121 Z1252 121),(R u45 (R u13 Z2291 13) 45),Z3317,(R (R Z4029 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4140,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1565,Z2595,Z3652⟩,⟨(R u71 Z732 71),Z1812,Z2791,Z3861⟩,⟨(R u29 Z1013 29),(R u57 Z2067 57),(R u57 Z3012 57),(R Z3958 u106 106)⟩,⟨(R Z1319 u122 122),Z2382,Z3372,Z4047⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4156,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1612,Z2651,Z3716⟩,⟨(R u65 Z830 65),Z1852,Z2837,Z3886⟩,⟨(R u70 Z1100 70),Z2193,(R (R Z3181 u58 58) u61 61),Z3981⟩,⟨Z1375,Z2435,Z3425,(R Z4066 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4101,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R u29 Z1450 29) u61 61),(R u57 Z2490 57),Z3563⟩,⟨Z513,Z1693,Z2750,Z3780⟩,⟨Z907,(R u70 Z1949 70),Z2881,Z3919⟩,⟨Z1204,Z2255,(R (R Z3262 u123 123) u128 128),(R Z4015 u12 12)⟩⟩,⟨⟨⟨Z187,(R Z4119 u106 106),Z187,Z187⟩,Z1525,(R Z2562 u58 58),Z3613⟩,⟨Z579,Z1778,Z2768,Z3828⟩,⟨Z972,Z2023,(R u57 Z2926 57),(R Z3943 u12 12)⟩,⟨Z1269,(R u45 Z2332 45),Z3321,Z4033⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4144 u60 60),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1570,Z2618,Z3658⟩,⟨Z769,Z1824,Z2796,Z3874⟩,⟨(R (R Z1055 u69 69) u93 93),(R u121 Z2106 121),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z3965⟩,⟨Z1344,(R u45 Z2394 45),Z3378,(R Z4052 u106 106)⟩⟩,⟨⟨⟨(R Z417 u77 77),Z4160,(R Z417 u77 77),(R Z417 u77 77)⟩,Z1618,Z2659,Z3722⟩,⟨Z840,(R (R Z1902 u69 69) u109 109),Z2841,Z3898⟩,⟨(R u71 Z1144 71),Z2198,Z3193,Z3986⟩,⟨Z1386,Z2457,Z3469,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4106,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u29 Z1485 29),(R u121 Z2516 121),Z3569⟩,⟨Z522,Z1710,Z2754,Z3786⟩,⟨Z931,(R u71 Z1991 71),Z2885,Z3926⟩,⟨Z1213,Z2259,Z3268,(R Z4020 u12 12)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4124,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1530 u93 93),(R Z2567 u58 58),Z3617⟩,⟨(R u70 Z676 70),Z1786,Z2780,Z3832⟩,⟨Z978,Z2043,(R u121 Z2940 121),Z3947⟩,⟨(R Z1294 u58 58),Z2341,Z3328,Z4038⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4148,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1582 u93 93),Z2639,Z3670⟩,⟨Z784,Z1830,Z2804,Z3878⟩,⟨(R u6 Z1074 6),(R Z2138 u58 58),(R (R (R Z3103 u116 116) u123 123) u128 128),Z3969⟩,⟨Z1353,Z2416,Z3385,Z4057⟩⟩,⟨⟨⟨Z450,Z4164,Z450,Z450⟩,(R Z1637 u128 128),Z2700,Z3737⟩,⟨Z860,(R u6 Z1915 6),Z2849,(R Z3904 u12 12)⟩,⟨(R u71 Z1152 71),Z2214,(R (R Z3207 u122 122) u128 128),(R Z3994 u106 106)⟩,⟨Z1407,Z2461,Z3495,Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
