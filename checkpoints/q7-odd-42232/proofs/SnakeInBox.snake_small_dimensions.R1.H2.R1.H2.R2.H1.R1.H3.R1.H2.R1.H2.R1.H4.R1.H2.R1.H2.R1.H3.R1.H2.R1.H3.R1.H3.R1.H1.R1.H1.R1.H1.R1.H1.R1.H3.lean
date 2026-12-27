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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 125356405981236) (lf 17314136068) (lf 17314136068)) (lf 93696104730989123407855638) (lf 138553297830044) (lf 3162383)) (node (node (lf 702645114753925252) (lf 126459138850916) (lf 702645114753925252) (lf 702645114753925252)) (lf 864795044384964764) (lf 1892455) (lf 3227975)) (node (lf 8265006124671624773776) (lf 8486466157489704943750) (lf 139104127639725) (lf 3252619)) (node (lf 7315365933) (lf 12544200349672429731860) (lf 17114833147) (lf 15435874311))) (node (node (node (lf 1613957) (lf 16644489270) (lf 1613957) (lf 1613957)) (lf 35737953558553) (lf 1144037465621381278) (lf 3490073)) (node (node (lf 7896026205551422750854) (lf 138554572243056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200551833759) (lf 16712081637) (lf 3408215)) (node (lf 10773348923201055662084) (lf 128656686538946) (lf 140203907735783) (lf 3506559)) (node (lf 12819226795) (lf 122609976631447) (lf 2089087) (lf 14362001425))) (node (node (node (lf 1207006484530069508) (lf 15034024032) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 136902151184565) (lf 1013431976714698912) (lf 3244331)) (node (lf 7969714099905612644488) (lf 869299194305118384) (lf 13355938164705535475754) (lf 3195235)) (node (lf 100616656707747) (lf 15906480325) (lf 62129722499121) (lf 1638405)) (node (lf 1466419) (lf 136903762043081) (lf 1148555359906676926) (lf 105563317338136))) (node (node (node (lf 1187977) (lf 17046683732) (lf 1187977) (lf 1187977)) (lf 4362575917) (lf 15772442787) (lf 3522871)) (node (lf 14966579351) (lf 918844288368394372) (lf 68727060930661) (lf 3309933)) (node (lf 11879653543) (lf 123709085573325) (lf 1666396739890462770) (lf 2031749)) (node (lf 11363464594523139899412) (lf 1558297154291384394) (lf 3252619) (lf 11274977320)))) (node (node (node (node (lf 1335443) (lf 16644472884) (lf 1335443) (lf 1335443)) (lf 105015642841255) (lf 69825498701911) (lf 3293455)) (node (node (lf 47832447000599) (lf 138553766936676) (lf 47832447000599) (lf 47832447000599)) (lf 1135011022027194524) (lf 13208400242012120989734) (lf 3244363)) (node (lf 11476967587) (lf 14027399365) (lf 139104396091565) (lf 3375485)) (node (lf 12684992683) (lf 1761367) (lf 2072701) (lf 2031751))) (node (node (node (lf 319495) (lf 12885590080) (lf 319495) (lf 319495)) (lf 31339638497305) (lf 106390194929471084095537232) (lf 3277089)) (node (node (lf 18143619768329) (lf 139654889193596) (lf 18143619768329) (lf 18143619768329)) (lf 35738356162593) (lf 15369576617) (lf 3539287)) (node (lf 125906229436579) (lf 5436448837) (lf 140203773485287) (lf 1089543)) (node (lf 16040583343) (lf 999917878962176150) (lf 14093889002893308837950) (lf 15301640209))) (node (node (node (lf 918828892453732484) (lf 16107765872) (lf 918828892453732484) (lf 918828892453732484)) (lf 136902151184537) (lf 6913040483) (lf 3211569)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 8781713157805590528170) (lf 3457381)) (node (lf 127005875298467) (lf 14027448519) (lf 13577380161132323012656) (lf 14362001413)) (node (lf 12282405043) (lf 123709622395033) (lf 70927023743073) (lf 123155503644696))) (node (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 8389107757) (lf 59930162520101) (lf 3440955)) (node (lf 1297071879269580816) (lf 179226167271430) (lf 68727060930605) (lf 3408241)) (node (lf 1400875) (lf 132506252353737) (lf 1859795) (lf 1187847)) (node (lf 846777897163571348) (lf 6241820749) (lf 3449251) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 13423263798) (lf 1089541) (lf 1089541)) (lf 828762948696850582) (lf 123710025162911) (lf 3162391)) (node (node (lf 100615582834835) (lf 16644882534) (lf 100615582834835) (lf 100615582834835)) (lf 69823350956087) (lf 1071983720075411622) (lf 3342673)) (node (lf 12013887651) (lf 1663051) (lf 9298240007368015970476) (lf 3473789)) (node (lf 15906250925) (lf 103367511405016791359471638) (lf 14020102025498287898684) (lf 11274616849))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 101717107974313) (lf 106390194929469984315408416) (lf 3211559)) (node (lf 84628054252200188107210772) (lf 96718788228421268288241696) (lf 1080990369708572840) (lf 3318163)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 140203773452495) (lf 10200743941)) (node (lf 62126769446957) (lf 1777753) (lf 140204578824415) (lf 16107315312))) (node (node (node (lf 1695903) (lf 14362001492) (lf 1695903) (lf 1695903)) (lf 4228358187) (lf 15504023779) (lf 3473717)) (node (lf 12684861589) (lf 15235342531) (lf 1941613) (lf 3424615)) (node (lf 8486322024707362447494) (lf 14966972619) (lf 16175194289) (lf 15301640197)) (node (lf 12282388627) (lf 1117012018962432152) (lf 70926889525313) (lf 131951596797976))) (node (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 68723570810925) (lf 1603340847750348836) (lf 3440961)) (node (lf 123705863954585) (lf 127008023060679) (lf 132507057873125) (lf 3506545)) (node (lf 129204361715875) (lf 5839167571) (lf 8523800679) (lf 12080021511)) (node (lf 1499191) (lf 68725987057749) (lf 3383707) (lf 138549740404776)))) (node (node (node (node (lf 565253) (lf 125356540198966) (lf 565253) (lf 565253)) (lf 35737953558581) (lf 140202699579551) (lf 3375385)) (node (node (lf 118209782210711) (lf 16644915306) (lf 118209782210711) (lf 118209782210711)) (lf 140200686117047) (lf 16712081639) (lf 3473749)) (node (lf 55528357437477) (lf 129206509461699) (lf 69826572574823) (lf 3383707)) (node (lf 11879702695) (lf 122610110881991) (lf 139105000063196) (lf 12215001142))) (node (node (node (lf 7379454313395251101828) (lf 138551351017536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106115288719513) (lf 123710025179297) (lf 3424553)) (node (lf 119307817394327) (lf 106115691421881) (lf 59930565173291) (lf 3473761)) (node (lf 56628540153895) (lf 14027432133) (lf 1974385) (lf 12080021509)) (node (lf 132504104607919) (lf 53332287332377) (lf 140204511707358) (lf 17046683665))) (node (node (node (lf 139273) (lf 15704342612) (lf 139273) (lf 139273)) (lf 417835) (lf 15772475619) (lf 3408183)) (node (lf 10805829783) (lf 55531042086981) (lf 59930565189709) (lf 3359083)) (node (lf 10920724715757726105608) (lf 8781650092566125297862) (lf 974899) (lf 15704342533)) (node (lf 93089501971846011145191444) (lf 761939) (lf 3187075) (lf 98967321215016))) (node (node (node (lf 1243039678253408260) (lf 131956428636256) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 139101174472877) (lf 15906676933) (lf 3547567)) (node (lf 123708011454621) (lf 127008023109831) (lf 139104127639781) (lf 3424627)) (node (lf 7315234859) (lf 14430134419) (lf 7986798647) (lf 688135)) (node (lf 30239992635415) (lf 139103322218653) (lf 3244301) (lf 13423247412))))) (node (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 93696104703966975552176150) (lf 1826911) (lf 3211535)) (node (node (lf 810731505810817156) (lf 128658162139236) (lf 810731505810817156) (lf 810731505810817156)) (lf 1135012671898681516) (lf 13208400242012121219142) (lf 3342663)) (node (lf 8265006124671624741008) (lf 14027399367) (lf 132507057823949) (lf 3449251)) (node (lf 90673421238059478307651620) (lf 12544182333624451366932) (lf 16980599019) (lf 15704342535))) (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 31339772715033) (lf 1144036915261587614) (lf 3522841)) (node (node (lf 1253401) (lf 139654083887216) (lf 1253401) (lf 1253401)) (lf 864796144030826654) (lf 16175112393) (lf 3424599)) (node (lf 99517145063587) (lf 1679437) (lf 132507192058063) (lf 3539327)) (node (lf 16040452267) (lf 118211661586583) (lf 70927023726655) (lf 14362484822))) (node (node (node (lf 1417373) (lf 15302459492) (lf 1417373) (lf 1417373)) (lf 136901614280873) (lf 1013431976446263456) (lf 3309867)) (node (lf 7969822190145161576596) (lf 869299194305118368) (lf 131407546245291) (lf 3375461)) (node (lf 100617059377319) (lf 15906611405) (lf 13577380161132323242064) (lf 1638533)) (node (lf 3691421747) (lf 119311441666201) (lf 70927023841393) (lf 13423018008))) (node (node (node (lf 1319057) (lf 123159664394326) (lf 1319057) (lf 1319057)) (lf 8389140541) (lf 8634112179769926238370) (lf 3178809)) (node (lf 14966841503) (lf 1026930679425286276) (lf 62129722662989) (lf 3285391)) (node (lf 12416524455) (lf 123709085573321) (lf 2056419) (lf 16912449541)) (node (lf 11363464596172608667668) (lf 1810525) (lf 3326211) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 105015642742935) (lf 8523604055) (lf 3326223)) (node (node (lf 1252030384833748998) (lf 139653278580836) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 1564735) (lf 16040911047) (lf 3260747)) (node (lf 15235063971) (lf 14564270277) (lf 139104127590605) (lf 3391869)) (node (lf 15906218155) (lf 52232641470535) (lf 1711438235534458972) (lf 16912449543))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 35737953443865) (lf 106390194929471084095537184) (lf 3178789)) (node (lf 31338296188951) (lf 35738221944865) (lf 16712081609) (lf 3359067)) (node (lf 99517413531813) (lf 6241787981) (lf 131407411994799) (lf 139269)) (node (lf 1450033) (lf 972895731106496662) (lf 14093889002892771967038) (lf 15435874321))) (node (node (node (lf 18119524358) (lf 2031816) (lf 18119524358) (lf 18119524358)) (lf 136901614182553) (lf 7181475939) (lf 3375413)) (node (lf 10805813397) (lf 13356277955) (lf 9224444023324234301610) (lf 3539301)) (node (lf 127005875364007) (lf 14966989007) (lf 13577380161132188794928) (lf 14362386518)) (node (lf 12148170915) (lf 136904298930329) (lf 70927023743041) (lf 125354526933016))) (node (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 35738221977645) (lf 1603340847750594628) (lf 3350935)) (node (lf 1297089471455625232) (lf 179227241013254) (lf 68726792429645) (lf 3441009)) (node (lf 7181017131) (lf 8855378520966094717072) (lf 1859763) (lf 1105937)) (node (lf 828761849185206420) (lf 8389369941) (lf 3482023) (lf 128654135607336)))) (node (node (node (node (lf 73733) (lf 12214501430) (lf 73733) (lf 73733)) (lf 855785096552431766) (lf 140202833862863) (lf 3211543)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 8523341879) (lf 16175128805) (lf 3375445)) (node (lf 8338730055520019054755) (lf 7181279307) (lf 1957999) (lf 3506557)) (node (lf 12684992677) (lf 103367511432038389123694614) (lf 1711436585126035516) (lf 11275477032))) (node (node (node (lf 1630343) (lf 128655746220096) (lf 1630343) (lf 1630343)) (lf 101717107974297) (lf 123710025212121) (lf 3227943)) (node (lf 84628054252196339615170568) (lf 96718788228421268288176160) (lf 1117019166727536808) (lf 3375457)) (node (lf 8412490009117514285188) (lf 14027432139) (lf 140203773452463) (lf 10201636888)) (node (lf 62126769446953) (lf 53332287348821) (lf 140204578824383) (lf 2031633))) (node (node (node (lf 1695919) (lf 15033172052) (lf 1695919) (lf 1695919)) (lf 516157) (lf 15772459235) (lf 3506485)) (node (lf 14832345237) (lf 14161633475) (lf 62129722712165) (lf 3457383)) (node (lf 1384489) (lf 14966972615) (lf 1085498367919390896) (lf 15301910628)) (node (lf 819754100241744018) (lf 1117015867454455960) (lf 70926889394241) (lf 16644243480))) (node (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 106115557138605) (lf 15906676963) (lf 3473729)) (node (lf 123708011454623) (lf 118211393151171) (lf 139104396091627) (lf 3539313)) (node (lf 95669055742114) (lf 696403) (lf 8523800663) (lf 12214255623)) (node (lf 34638441930775) (lf 68725987057741) (lf 3227913) (lf 139649252048936)))) (node (node (node (node (lf 1122437) (lf 126456051843126) (lf 1122437) (lf 1122437)) (lf 31339772813353) (lf 1144037465621446862) (lf 3408153)) (node (node (lf 6715326495144419672198) (lf 138554169589866) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117039) (lf 16175128777) (lf 3490133)) (node (lf 55528894308389) (lf 113263389532354) (lf 69826438324327) (lf 3408255)) (node (lf 12819243183) (lf 122610110881943) (lf 139105000063164) (lf 12885426193))) (node (node (node (lf 368657) (lf 139650862661696) (lf 368657) (lf 368657)) (lf 136902151184567) (lf 1013431976714764496) (lf 3457321)) (node (lf 88520954912905) (lf 106115691421857) (lf 61030076801099) (lf 3490145)) (node (lf 1324114368224616454) (lf 14832771277) (lf 62129856946257) (lf 12214255621)) (node (lf 132504104607913) (lf 123709622509769) (lf 140204511707326) (lf 92369177608216))) (node (node (node (lf 270353) (lf 16107044948) (lf 270353) (lf 270353)) (lf 1414164371881738282) (lf 15504007363) (lf 3424567)) (node (lf 12819112095) (lf 1459212463857246212) (lf 59930565189677) (lf 3391851)) (node (lf 10920724719606218145800) (lf 1712209) (lf 811091) (lf 16107044869)) (node (lf 11363464596172608782372) (lf 761931) (lf 3195139) (lf 100066832859176))) (node (node (node (lf 99516071190675) (lf 16644833376) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472861) (lf 15906676901) (lf 3178821)) (node (lf 123708011454617) (lf 7896134315035445444742) (lf 130307900350669) (lf 3473779)) (node (lf 7315267629) (lf 117661905731730) (lf 7986667575) (lf 14362001415)) (node (lf 34638307581975) (lf 138553499295948) (lf 3260685) (lf 12080283700))))) (node (node (node (node (node (lf 1335431) (lf 128654940913716) (lf 1335431) (lf 1335431)) (lf 93696104730988573316399126) (lf 6510338135) (lf 3244303)) (node (node (lf 810733704834072708) (lf 131956697071716) (lf 810733704834072708) (lf 810733704834072708)) (lf 1135012671898681500) (lf 13208400242012121219110) (lf 3162443)) (node (lf 8265006124671490523280) (lf 14564270279) (lf 132507057823917) (lf 3187075)) (node (lf 11879686315) (lf 12544200348022960848916) (lf 17114816747) (lf 16107044871))) (node (node (node (lf 73735) (lf 139650191573046) (lf 73735) (lf 73735)) (lf 35737953542185) (lf 1843297) (lf 3178785)) (node (node (lf 18143619768341) (lf 16913465468) (lf 18143619768341) (lf 18143619768341)) (lf 1144019871287591070) (lf 16711983305) (lf 3473751)) (node (lf 125905424130211) (lf 5436448843) (lf 140203907735759) (lf 57349)) (node (lf 12819226791) (lf 122609976533143) (lf 14093889002893308969054) (lf 15033171985))) (node (node (node (lf 1679517) (lf 15436677222) (lf 1679517) (lf 1679517)) (lf 136901614280857) (lf 1013430876934635680) (lf 3457325)) (node (lf 7969822186296669536392) (lf 869299194305052832) (lf 9224444023324234498250) (lf 3391845)) (node (lf 100617059360931) (lf 8707854109071898132676) (lf 13577380161132323242032) (lf 688133)) (node (lf 434227) (lf 136903762043033) (lf 70927023841377) (lf 10201235480))) (node (node (node (lf 1450129) (lf 125358687682646) (lf 1450129) (lf 1450129)) (lf 4094074925) (lf 1876069) (lf 3359035)) (node (lf 1318945) (lf 1026932878448541828) (lf 62129722662957) (lf 3342703)) (node (lf 11342766217) (lf 132506252353743) (lf 2056403) (lf 17046683653)) (node (lf 103916265447589) (lf 6510321749) (lf 3350935) (lf 123156577386536)))) (node (node (node (node (lf 1597603) (lf 139650057355316) (lf 1597603) (lf 1597603)) (lf 855785096552530086) (lf 123710025162959) (lf 3178773)) (node (node (lf 1252047977019793414) (lf 128658296356966) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 4362592311) (lf 16040911015) (lf 3342667)) (node (lf 11476983971) (lf 14027399305) (lf 139104127590573) (lf 3416479)) (node (lf 11879686309) (lf 103367511432038939215151174) (lf 1711438235534458940) (lf 17046683655))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 11511056563710617518104) (lf 106390194929471084095471648) (lf 3309861)) (node (lf 48930482233367) (lf 96716463925156082222497824) (lf 16712081577) (lf 3391835)) (node (lf 125906229469349) (lf 6241755205) (lf 140203773485263) (lf 1187845)) (node (lf 35737416605737) (lf 999917878962077846) (lf 115457138711701987074490430) (lf 15704342545))) (node (node (node (lf 1302663) (lf 16913072252) (lf 1302663) (lf 1302663)) (lf 7084382990303170461848) (lf 7181492323) (lf 3391797)) (node (lf 12684894365) (lf 13624713411) (lf 9224435015574619766954) (lf 3359079)) (node (lf 6715398561535624495238) (lf 16040730831) (lf 16175194349) (lf 15033171973)) (node (lf 12148170899) (lf 136903761928345) (lf 70927023611969) (lf 126454038577176))) (node (node (node (lf 14161191059) (lf 16644751446) (lf 14161191059) (lf 14161191059)) (lf 68723839311925) (lf 1603340847750594596) (lf 3375425)) (node (lf 123705863954589) (lf 118210990497987) (lf 68726792429613) (lf 3457393)) (node (lf 163834346438699) (lf 8855446076609906966672) (lf 1728691) (lf 10200743943)) (node (lf 846776247694688404) (lf 8389369933) (lf 3514795) (lf 131952670539816)))) (node (node (node (node (lf 172037) (lf 117659958689846) (lf 172037) (lf 172037)) (lf 855784546461073558) (lf 140202833862815) (lf 3227927)) (node (node (lf 118209782161559) (lf 139653412798566) (lf 118209782161559) (lf 118209782161559)) (lf 106115691372719) (lf 16711999717) (lf 3391829)) (node (lf 1351717) (lf 181426532745291) (lf 62129856929895) (lf 3539325)) (node (lf 15906218149) (lf 122610110882003) (lf 14020102025498287898684) (lf 12080021521))) (node (node (node (lf 9740061023700435124228) (lf 131954281152576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 136901614297269) (lf 123710025212113) (lf 3375401)) (node (lf 84628054252200188107194376) (lf 96718788228421268019740704) (lf 1117024664419893416) (lf 3408225)) (node (lf 8412526040113757855876) (lf 14832738507) (lf 8855513644349823500462) (lf 11274616837)) (node (lf 11215908654132547092496) (lf 48934106603545) (lf 140204578693311) (lf 2031761))) (node (node (node (lf 927837191354318982) (lf 15301640276) (lf 927837191354318982) (lf 927837191354318982)) (lf 499763) (lf 15369789635) (lf 3522869)) (node (lf 14832607389) (lf 8338874188302428700867) (lf 68727060930667) (lf 3506535)) (node (lf 26940786663461) (lf 16040714439) (lf 974947) (lf 15435874309)) (node (lf 1482805) (lf 778333) (lf 70926084087873) (lf 138548666662936))) (node (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 106115557138589) (lf 15369789637) (lf 3506497)) (node (lf 106113677893785) (lf 127007486173379) (lf 132507057873101) (lf 3359091)) (node (lf 1417261) (lf 712787) (lf 8523800631) (lf 12885426183)) (node (lf 65424767508503) (lf 68725718556749) (lf 3178765) (lf 100067638165556)))) (node (node (node (node (lf 1220741) (lf 128655075131446) (lf 1220741) (lf 1220741)) (lf 31339772813337) (lf 1008928926440472734) (lf 3424537)) (node (node (lf 7895918115861830975622) (lf 139653681234026) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117023) (lf 16711999689) (lf 3539285)) (node (lf 55528894341157) (lf 128656686547147) (lf 1648386740300103782) (lf 3441023)) (node (lf 16040468655) (lf 119311441649815) (lf 139104999932092) (lf 1638417))) (node (node (node (lf 630801) (lf 1638484) (lf 630801) (lf 630801)) (lf 136901614297257) (lf 8302034753247350751392) (lf 3522857)) (node (lf 101715631349897) (lf 106115691389089) (lf 61030076801067) (lf 3514795)) (node (lf 1324114369164140550) (lf 15906513101) (lf 70926084202545) (lf 12214902838)) (node (lf 7084346957107568115856) (lf 136904298930391) (lf 140204511576254) (lf 98966247473176))) (node (node (node (lf 401425) (lf 2031700) (lf 401425) (lf 401425)) (lf 1548349) (lf 15504007331) (lf 3473719)) (node (lf 14966595743) (lf 1459221259950268420) (lf 68726792478797) (lf 3441003)) (node (lf 10920724719606218129416) (lf 62128917192781) (lf 811059) (lf 16107217008)) (node (lf 11363464596172608782356) (lf 6376022091) (lf 3219847) (lf 105564391079976))) (node (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971885) (lf 15369543845) (lf 3342661)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 130307900350637) (lf 3506547)) (node (lf 4094009381) (lf 51132995624981) (lf 16711884985) (lf 15033171975)) (node (lf 65424633159703) (lf 123160135041180) (lf 3293453) (lf 117659824472116))))) (node (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 105015777091735) (lf 8523620447) (lf 3260687)) (node (node (lf 1237015) (lf 16644866148) (lf 1237015) (lf 1237015)) (lf 1135012671898615964) (lf 13208400238163494748198) (lf 3195211)) (node (lf 11208532131) (lf 13490512009) (lf 139104396091597) (lf 3219847)) (node (lf 11611234469) (lf 12544200349672429617172) (lf 139654890217706) (lf 2031623))) (node (node (node (lf 188423) (lf 13423345728) (lf 188423) (lf 188423)) (lf 35737953542169) (lf 53332690051153) (lf 3211553)) (node (node (lf 13745439023113) (lf 17047683198) (lf 13745439023113) (lf 13745439023113)) (lf 1581121) (lf 16711983273) (lf 3490135)) (node (lf 99517413499043) (lf 5167996997) (lf 140203907735727) (lf 1105925)) (node (lf 16040452263) (lf 999917878962176198) (lf 14093889002893308969022) (lf 15033573472))) (node (node (node (lf 1679533) (lf 15705112682) (lf 1679533) (lf 1679533)) (lf 136902151184553) (lf 1859683) (lf 3178801)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 9224444023324234498218) (lf 3424613)) (node (lf 127005338427555) (lf 14027448523) (lf 13577312605488510795824) (lf 1089620)) (node (lf 450611) (lf 136904298930377) (lf 70927023841345) (lf 117657945423896))) (node (node (node (lf 1712273) (lf 126458199326806) (lf 1712273) (lf 1712273)) (lf 8389107765) (lf 59930162520133) (lf 3391803)) (node (lf 53330676293657) (lf 1630279) (lf 68727060930637) (lf 3375473)) (node (lf 12416524453) (lf 123709085556937) (lf 2056371) (lf 139271)) (node (lf 846777897163571364) (lf 8389402717) (lf 3416479) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 855785096552530070) (lf 140202833862871) (lf 3227925)) (node (node (lf 1252047979033059334) (lf 131956831289446) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 8523358271) (lf 131407143297191) (lf 3178833)) (node (lf 15235080355) (lf 7969930299079227113608) (lf 8855504637150434525356) (lf 3441021)) (node (lf 12685025453) (lf 103367511432038939215151126) (lf 1711438235534327868) (lf 10200743953))) (node (node (node (lf 1237127) (lf 125357211287616) (lf 1237127) (lf 1237127)) (lf 106115288719541) (lf 106390194929471083827036192) (lf 3162407)) (node (lf 48932092846103) (lf 96718788228421268288241712) (lf 16711753897) (lf 3440987)) (node (lf 125906229502117) (lf 7315497029) (lf 140203773485231) (lf 1089553)) (node (lf 62125695672361) (lf 999917328870719638) (lf 14093884494345342271550) (lf 16107044881))) (node (node (node (lf 1433759) (lf 17047289982) (lf 1433759) (lf 1433759)) (lf 9150449853405433495704) (lf 1594332549051351139) (lf 3424565)) (node (lf 14832378013) (lf 13624729795) (lf 9224444022773874507946) (lf 3408231)) (node (lf 8486285992611741450374) (lf 13893198023) (lf 16175194321) (lf 15033475168)) (node (lf 12282388643) (lf 1008925627905540248) (lf 70926889525345) (lf 128653061865496))) (node (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 68723839311917) (lf 1603336999258325028) (lf 3408193)) (node (lf 106113677910169) (lf 118211393167559) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 96218878664867) (lf 1728595) (lf 137454121795762) (lf 11274616839)) (node (lf 846777897163456660) (lf 53332555767885) (lf 3547567) (lf 16644374568)))) (node (node (node (node (lf 303109) (lf 123157516910646) (lf 303109) (lf 303109)) (lf 1515577) (lf 140202699579599) (lf 3277079)) (node (node (lf 118209782145171) (lf 131957099724906) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372703) (lf 15504023753) (lf 3424597)) (node (lf 29140078370853) (lf 113813212455107) (lf 69826572574827) (lf 3359103)) (node (lf 15906349229) (lf 119311441748119) (lf 139105067180221) (lf 12214255633))) (node (node (node (lf 6198790635083801870468) (lf 16644571200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106115288719529) (lf 123710025212065) (lf 3408169)) (node (lf 101715631349911) (lf 96718788228420168508112928) (lf 1925227) (lf 3440993)) (node (lf 1368103) (lf 15906480331) (lf 9372026984762097385646) (lf 11275378728)) (node (lf 11216124835161333661712) (lf 53332287348761) (lf 140203773386943) (lf 16912449553))) (node (node (node (lf 1187857) (lf 15435874388) (lf 1187857) (lf 1187857)) (lf 499755) (lf 15369789603) (lf 3359031)) (node (lf 990895282853224596) (lf 1613893) (lf 68726792478821) (lf 3539303)) (node (lf 10920724719606218145828) (lf 16040845519) (lf 974931) (lf 15436128358)) (node (lf 33538661834789) (lf 6241804363) (lf 3162371) (lf 139648178307096))) (node (node (node (lf 1243022086067363844) (lf 128657893703776) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 139101174472885) (lf 15369789605) (lf 3522881)) (node (lf 123705863938201) (lf 127008023044291) (lf 132507057873069) (lf 3391859)) (node (lf 3020251173) (lf 14430134467) (lf 7986798679) (lf 1638407)) (node (lf 34638307680295) (lf 139103322218701) (lf 3195149) (lf 105565196386356)))) (node (node (node (node (lf 1351813) (lf 131953610063926) (lf 1351813) (lf 1351813)) (lf 35737953558569) (lf 1144037465621446814) (lf 3473689)) (node (node (lf 7896026205551489900678) (lf 16644964464) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140200551833775) (lf 16711999657) (lf 3359063)) (node (lf 10773132750418941878276) (lf 128656552321218) (lf 140203907735787) (lf 3473791)) (node (lf 11745452199) (lf 122609976631495) (lf 139104060407996) (lf 688145))) (node (node (node (lf 368645) (lf 14362935382) (lf 368645) (lf 368645)) (lf 136901614297241) (lf 1013431976714764448) (lf 3195179)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 13355938164705535475786) (lf 3539297)) (node (lf 96218610196643) (lf 14832738501) (lf 70926084186161) (lf 12885426181)) (node (lf 8855234388183685070992) (lf 123709622509721) (lf 140203706269886) (lf 100065759117336))) (node (node (node (lf 663569) (lf 16912449620) (lf 663569) (lf 663569)) (lf 4362575925) (lf 15772442819) (lf 3506487)) (node (lf 12819095703) (lf 125907571876035) (lf 68726792478765) (lf 3457387)) (node (lf 11342766245) (lf 1513262256791060496) (lf 679987) (lf 2031621)) (node (lf 11363446580124630417428) (lf 778315) (lf 3227907) (lf 13423149096))) (node (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 139100905971869) (lf 1062975421309026468) (lf 3211591)) (node (lf 8264866511433774596240) (lf 8486466157489772093574) (lf 139104127639757) (lf 3539315)) (node (lf 7315234853) (lf 12544200349672429731908) (lf 16711876792) (lf 15301640199)) (node (lf 93696104730989123407855654) (lf 138553499295900) (lf 3326221) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217443683b310f5 0x22b604a83aa9157 0x12a457c5e90e1d 0x1c1c30148b18c06) (w 0x1632459c04b0bb6 0x22de27088b584da 0x22e62ba82930b4d 0x22ee28084ff0091)) (q (w 0xd7c30087050d1d 0x1c6432b48bd8096 0x175c38285f4917f 0x2460c0010082) (w 0x12122ecc5d90bae 0x17742fb48c38a2a 0x14b402a45f78082 0x129c09848c58a5e))) (q (q (w 0x17c434948c788fe 0x17742ed80009193 0x2336464869e9197 0x802467c13903fd) (w 0x17ac36448d18112 0x2356039838091a7 0x1b4a459c8b30001 0x235e32e86d38dde)) (q (w 0x16e246cc1ff090a 0x115c2b748db8a4a 0x237e19b859891bb 0x1632470c51510e9) (w 0x152471c26d0b8e 0x1c6436c48e58352 0x112c26984c091cf 0x23961aa88e491d3)))) (q (q (q (w 0x1a1634287050cf5 0x77415880a50401 0x17a4325866d0cb6 0x70c38b871d0be2) (w 0x237e19a88de91d7 0x11b2476c3cb0afd 0xcfc02448ef8892 0x23ce38c86cc91e3)) (q (w 0x77c24388f58c96 0x23de0e1821b0272 0x23e60e2826703b5 0x23ee0d984990eb5) (w 0x23f60e482350421 0x23fe3aa849d0e81 0x1d7a480c3730705 0x12a481c13911fe))) (q (q (w 0x1854482c5e10c0a 0x1c941c4808f120f 0x241431949098e56 0x4f63958725027a) (w 0x76439c88fd0ebd 0x76600b80150c96 0x18fc0b6844d0ac1 0x1bd402586030bba)) (q (w 0x4f42bb81d90be2 0x1cec484874906ea 0xfc39587251206 0x96409b80ab010e) (w 0x1c04340403f84ae 0x1c0c38e413d8c0a 0x166a12cc6a304af 0x180e27c85dd8b06))))) (q (q (q (q (w 0xb22319c1df0e71 0x974155873f0476 0x1cfa155c1ab01ca 0xa2c15482130476) (w 0x1cac392804a8553 0x1cae11d857e8d03 0x18542f086050d01 0x1c94481808f811e)) (q (w 0x18162f886648bc3 0x71415581d904b6 0x1cec15488fd0e72 0x7140ef41d9826e) (w 0x23f439c8017002a 0x57431b85e70c9a 0x22439d875f03b2 0x21c00b80130bc2))) (q (q (w 0xfe01f81370156 0x11ba0ecc3750705 0xf9c2c742a98892 0x178638c87168557) (w 0x1a5230ac8d30ca1 0x1af432946658e1a 0x77c481c69b0d03 0x1b243778698920b)) (q (w 0x17b62f6869a8d93 0x1d7c484c4af0e81 0xfe01f890b8e6a 0x1952486c2790091) (w 0x103c1d446558bde 0x724117820e921f 0x244e20183a89223 0x1b3a48ac4070b51)))) (q (q (q (w 0xf941c349178bce 0x246e45f864a9233 0x157c1c1c3830e89 0x195c34a891d83fe) (w 0x7fa48fc5f10bce 0x1a541c14921838e 0x14643ad49238bce 0x6400a8900924b)) (q (w 0xd2418182fc9203 0x110c1d483ad06ee 0x192a493c3bd081e 0x1c3438549298bc2) (w 0x24ae29085ba8e17 0x18f448085ef0d39 0x5c00981590e8a 0x2b405589090e6a))) (q (q (w 0x12201fc75f007e 0x1c6437a40ab8a1a 0x18ea056c5610c96 0x98c2c7492d8bd6) (w 0x72411a820e925f 0x24ce20585a89263 0x76600c801503b1 0x15fa49ac1590e69)) (q (w 0xf6c25f4937846a 0x10bc215854107b7 0x1d6c22685d5056a 0x1d6429985270eaa) (w 0x105c3a688c500aa 0x144c201840f0832 0x1c9c2c085bb0b7a 0x23ec3aa45418e5a)))))) (q (q (q (q (q (w 0x5c009813902ba 0x1cd41218632918b 0x5c00a857f118a 0x18ec30d85e70c9a) (w 0x2452319c61f0bd6 0x18cc1de874d0b9a 0x1b642a087650ebe 0x19c430c85f10e2e)) (q (w 0x23ee30e85e90d6e 0x17a433882630561 0x15941d449398c3a 0xef449ec5bd1277) (w 0x1d9449fc74d081e 0x24e42e385d30ebe 0x7f40fd88fb0ec6 0x15020fec08703f2))) (q (q (w 0xa444904541851a 0x15062a087650aea 0x1d7a47dc28d0561 0x98c47d85d3127e) (w 0x23ee30e85e90ce2 0x1d942ba82911239 0x7f42a0876311f6 0x195c0438019002a)) (q (w 0x1a5430c85f10db2 0x1adc338861b0bce 0x1d120fec61d0bd2 0x18cc1de874d1232) (w 0x1a5400c80150ebe 0x7e60fc861b0bce 0xe0a2a0c28b1241 0x6400a85410aae)))) (q (q (q (w 0x195c34a81fd03f2 0x186430d85f10bce 0xfc00a8013016a 0xac20fcc73b0442) (w 0x4e439a41fd84be 0x1d0424e8755095e 0x150639d83838ebe 0x187632b87190cd9)) (q (w 0x2482319c2f10759 0x17a638e85e90cb6 0xbc43aa84ab1249 0x16a42d38403075a) (w 0x12ac3ad42f18bd2 0x8843a082f10b96 0x24f2178c75f0762 0x1d141dc874d081e))) (q (q (w 0x23ee1d882f10eca 0x36c2b288e50b71 0x103c49383a9075a 0xee43a68741093a) (w 0xbc43b2875f0e8a 0xec4396872711f6 0x1d04207863285e3 0x18ce3a283b90e9a)) (q (w 0x15e42ba87550eca 0xec439d874905e2 0x21c0fc8541051a 0x186a0fcc73b0e92) (w 0x4c05a8619123e 0x1882178c019002a 0x22fc31a45418d7a 0x1cd40e1815903fe))))) (q (q (q (q (w 0x15fc12082470e72 0x12230cc0170026 0x18643af46218a12 0x1b1230cc3b1015e) (w 0x88c48546c58e1a 0xbc601f861905e2 0x186a30cc3b10c65 0x1d9430c80b51246)) (q (w 0x15e40fa85750eaa 0x6400a80130aae 0x17842d341f5810e 0x7d41c182f08c33) (w 0x1c3432641f5807e 0xe0e120857e85e3 0x5c00984af1269 0x15fc12389348c67))) (q (q (w 0x23ee1d880170026 0x179c326825303c5 0xe0c39c88fb0c6e 0x1cfc00b80150762) (w 0x18ce319874091f7 0x2d430f85eb0c76 0x1d7c00a801311f6 0x1cfc0fa81f303f6)) (q (w 0x1d2401f873b03f2 0x7d6178866e83e7 0x1c940f981f1011d 0x7ce4648716811f) (w 0x186a0fcc1a500a9 0x4c05a81e305e2 0x1aca0fdc017002a 0x14c42dc47258bc2)))) (q (q (q (w 0x18da47dc4171193 0x11240ae846f0d8a 0x1d6c3aa87510366 0x127425287350e7e) (w 0x15fc11e823b0956 0x11be00c80170026 0xec4057875f0e82 0x24ca057c0890e76)) (q (w 0x15cc2d4490b8ae6 0x4dc31949198812 0x9540ef463391fa 0x186c2f3864d002e) (w 0x18ec319873903f6 0x5405a861f0bd6 0x242439a42558026 0x20230dc22b0bd7))) (q (q (w 0x41c0f381eb04ea 0x44240814f0012 0xa5448488ff0e4e 0x187e0e488fd1262) (w 0x187c39c82290bd5 0x121a2f5c2170146 0x1124241461f8892 0x1cfa31dc5190c67)) (q (w 0x2bc12a861b0bd6 0xfc04780890e76 0x22bc34b403f810e 0x2be202838c811f) (w 0x244212ac8af0c9d 0x141c31045eb8532 0x6400b82a88c37 0xfe01f875e8c43))))))) (q (q (q (q (q (q (w 0x23fe07181a50549 0x18e2484c5e10d85 0x17bc31e46398e06 0x247613b859c8c7b) (w 0x10a2281c5030091 0xfc41c3491f87ce 0xb2e16582fc870f 0x1ad2491c4070855)) (q (w 0x169234ac6950e1a 0x179430549259212 0x541c345e58096 0x1c1431243878032) (w 0x18843a8460b8c22 0x23cc36149278eaa 0x24d61e2857e9267 0x1c5c48a4939848a))) (q (q (w 0x23140ac493d8be2 0x24fe122857e918b 0x15fc4a0c3cd0e81 0xfc39882451287) (w 0x251e0f985a4928b 0x15fa4a4c7190d3d 0x1c0c351494b8762 0x15d414885a88d47)) (q (w 0x253e38c86c2929b 0x18dc00b80131189 0x70c0ef864d0bce 0x92c39d873f0e6a) (w 0x5c00a823f0492 0x193628f85b88bcf 0x251439c85e71285 0x179e3af803f0e62)))) (q (q (q (w 0x2316252849d124d 0x162c493c5e10e11 0x251610b857e9287 0xfe01f87311282) (w 0x25062f887170b5d 0xfe3af803f0bcd 0x8422f3c2931231 0x15b410749518292)) (q (w 0x25560a0821092a7 0x16f24abc27703d1 0x15824acc2990b02 0x1b6437a84bf07ba) (w 0x164c38483dd8be2 0x256e19f82e48db3 0x25761e083c710c5 0x257442083bd107d))) (q (q (w 0x21cc1de886492bb 0x258619f82e092bf 0x24324b1c8df0635 0x25962cc859b07f2) (w 0x259e07c83f9087d 0x16624b2c0ab12c9 0x25944b4c3f70a16 0x25ae11b820c92cb)) (q (w 0xa0a486c27b1219 0x77a141c2850086 0xa1603a811b0452 0x1854236496d8ab2) (w 0x155408d896d12df 0x25ce18988c092e3 0x7724bac16b07c2 0x1d41c0497780ea))))) (q (q (q (q (w 0x1024bdc37112f3 0x15c45945f58bea 0x80202bc7690e5a 0x1c1c2ed472d8386) (w 0x15822edc0010c62 0x10141c74631838e 0x25f616c88c08ed3 0x112c26c82d908d5)) (q (w 0x25fe28d848489b3 0x260611a81c903cd 0x164c457c8af0d8d 0x261614681fe9307) (w 0xe044c3c08f0b25 0x120a4c4c37107e2 0x17bc33b498b8a36 0x118e231856e8bdf))) (q (q (w 0x245233bc5810b31 0x25d44744915851e 0x263e0a48490931b 0xe024c8c3e70b15) (w 0x8ec3cc499386e2 0x1724492846c8f33 0x249622584d30a2e 0x192a4cac5170b49)) (q (w 0x246c10049979292 0x266e1b8837e9333 0x76a4cec5cf1321 0x6cc2a2499f84ba) (w 0x265e4cb81dc9343 0x2242f8869f071d 0xe3a34fc6930af6 0x1bda4d1c57b0112)))) (q (q (q (w 0x197a4d2c6a10e1a 0x31a4d3c6a70d7a 0x1b424d4c0950472 0x26b638e89ab8e06) (w 0x1c7432dc7030cb5 0x25344d8c1ff135f 0x1bda4d9c5cb0522 0x15842428917922e)) (q (w 0x4e424249b58272 0x26e603a81de936f 0xee44ddc0e70855 0x4f609e804a937b) (w 0x195a4dfc1550a89 0x46c4774657929e 0x151428985ba929f 0x7140ed49c18516))) (q (q (w 0x145422684829387 0x271e11f80c6938b 0x163c4e4c70b0d69 0xa3c2d449cb8856) (w 0x1c242f88717139b 0x274649385a4939f 0x1c5e38b87190dcd 0x162a4e9c5190b49)) (q (w 0x17c636685f10e12 0x163a366c9490d65 0x9742c749d584ce 0x276611d82c693af) (w 0x39c4d186cd0855 0x276e08a846c8d9b 0x1aea4eec4d50b15 0x112c23646bb8d7a)))))) (q (q (q (q (q (w 0x278645f869293bf 0xdee004800d06f5 0x169a4efc4d313bd 0x1a040ee49e3851e) (w 0x1bbc37646818d36 0x27962c085b88d37 0x16924f3c26d0b1d 0x95c37c49e9935a)) (q (w 0xb1a12bc5610b4a 0x18c14582930f32 0x1a6c339479980ca 0x120c36986a48ce7) (w 0x14844f246a5871a 0x27b60e4856e93d7 0x19e433049ef88a2 0x13842f8863a8cc3))) (q (q (w 0x1b1e38186c68be3 0x16e2457c8af08d9 0x1c0c34b49f18a52 0x27ce0d9854a8d2f) (w 0x7fa4fac1c311a1 0x15dc35249f791ae 0x181c37186168d4b 0x11aa30bc04b0116)) (q (w 0x76a4fcc4831266 0x1c1430049fb8c2a 0x158448b84828c03 0x18c44d289a2922f) (w 0x112c44646318af6 0x1d1445949a58892 0xeba4fec79f0ef2 0x27ec4a749ff81be)))) (q (q (q (w 0x1e8445949fb8236 0x16f2500c7490ef6 0x209a501c2a10832 0x105c46d4a0584be) (w 0x7e601881f8940f 0x15e409c89f70905 0x236622688d89413 0x261237bc6f70ac1)) (q (w 0xa8a4c2c21f038e 0x174c4f34a0b84ee 0x283e1318832941b 0x7ac0f380d10101) (w 0x284e1d9899a9423 0x15fa50ac0e30549 0x11c1404a17847e 0xfe40244a19808a))) (q (q (w 0xa3c1574a1b87ee 0x1c742d34a1d8366 0x143a368c6d10e06 0x85250fc0450086) (w 0x15cc4334a218292 0x15cc4124a23912a 0x15ec4384a25902a 0x203a512ca250aea)) (q (w 0x22e42d38a27851e 0x15c428c84849453 0x14142814a2b8892 0x141638586e88a07) (w 0x28be2a28a2d8b1a 0x28c616b835b061d 0x2162519c2ed074d 0x112442a4a3589aa))))) (q (q (q (q (w 0x28b65168542946f 0x1ae251cc70b0d41 0x163235cc6ed0dde 0x1ac42fe46ed89aa) (w 0x103c2de45fd8082 0x1806300804a9477 0x13d627a84f70091 0x193a27bc70d0db5)) (q (w 0x33c1fe464f8e06 0x1b7e37786de8db7 0xac251ec7170b4d 0x1f1251fc0e7044e) (w 0xdd44d1883d079a 0x18aa520c3b1080a 0x409085d70e0a 0x7c09845d78892))) (q (q (w 0x4ce00f81328263 0x53a172c02105c9 0x18c080414f8062 0x4d600f81348203) (w 0x282170c02105c1 0xc40a640a1805e 0x5460188150829b 0x27204fc02f013d)) (q (w 0xbc04d409d805e 0x18ae01988e48137 0x41207fc06301fd 0xb401b410580c6) (w 0x40e0318102806f 0x6f2031c06301f9 0x1940df40fd80ca 0x21600e808480cb)))) (q (q (q (w 0x20a040c01d0101 0x19c1b5401d803a 0x19e033836c8107 0xb8a016c02d0071) (w 0xcc17e40398042 0x6fe01982fe837b 0xc02171c03305f5 0x844ad42fb8066)) (q (w 0xbfe010896085fb 0x1932165c0330595 0x5403b43018b0a 0xd6009803480ef) (w 0xd7a1b5c58111b5 0x6416d435f80be 0xb7600c82dc85b7 0xba2175c02b05d5))) (q (q (w 0xa409d42e98056 0x22e013808a8277 0x47a090c0170241 0x1740da411f802e) (w 0x1e600a8078836b 0x3a2075c05b01d5 0x1740db40e980b6 0x236013808c836f)) (q (w 0x18ea1b6c1cf1441 0x5c2eb463b8ae2 0x193601488b28baf 0x27e2472c0271165) (w 0x15d44d9495b8892 0x23ae10e88ea92c3 0x247bc57911ed 0x178c00045df8bbe)))))))) (q (q (q (q (q (q (q (w 0x178e2fd80408003 0x1022fcc5f90081 0x181c02540418bfe 0x12e304804a8bf7) (w 0x113a0c1c6450305 0x1bec2b0444f8d82 0x181e37a85608bff 0x1582304c6f90ac1)) (q (w 0x1bfc2b046458dfa 0x60e37781828ac3 0x188a353c6bd0d4d 0x1c6435546238cf2) (w 0x181e38c86068cf3 0x1ab2333c70d0ccd 0x1c3437b46ab8e1a 0x182638186088d5b))) (q (q (w 0x18ba308c7050c21 0x1c1c31f462f8e0a 0x1a1e38386868c7f 0x17ca227c707089d) (w 0x1c0430745f38e02 0x177e38085de8c1f 0x178a345c6e30d15 0x1b8c2fd45e38dc6)) (q (w 0x12e358804a8bf7 0x102000c66b0001 0xbc00740418cd6 0x19ae393800e805f) (w 0x3a011c023001d 0xcc00740318062 0x136026800e8067 0x3a358c76b001d)))) (q (q (q (w 0xc02a400f8f12 0x1600280548007 0xd2003c00700a9 0xda01ac059004a) (w 0x6c01640378036 0xb6008866a8037 0x1ac2011c7290045 0x1d8400740558e5e)) (q (w 0x19ae2e888b6801f 0x2452358c3b31311 0x170c2f846bd8b9a 0x10b435c854a8be3) (w 0x1b0608c88ee8d73 0x4e40ff861d055d 0x1b8e0e3828d043e 0xada098c1870261))) (q (q (w 0x1b8a377c0e70456 0x62c26746e38af2 0x87c157418b898a 0x46c0ed46f5851a) (w 0x1be60e282250def 0x7ac0f481930265 0x206411f87ca8df7 0x1bfe08d88f88dfb)) (q (w 0x1c063de823f0fe9 0x1242098c1090261 0x84a381c0330062 0x74e0e9802f0062) (w 0x138437f82550b19 0x1384400470584ce 0x83a383c9d50b16 0x1384441470d812e))))) (q (q (q (q (w 0x87c3df471989aa 0x8843dd47278456 0x6a393c7270fb6 0x72c099406180c2) (w 0x21da3b5c1e903de 0x384050478991c2 0x23864d38202916f 0x106a4c4c0e10139)) (q (w 0x15ba20dc41f00a2 0x26ce230841f8396 0x27e62ba82930b51 0x1c6444b84d71109) (w 0x288628a84be8e33 0x289e2d489f9144d 0x290e1478293101d 0x25fe226857112fd))) (q (q (w 0x1efa522c35305f5 0xbc1d54a4793f2 0x62c0b94a498066 0x14c1a8818b899e) (w 0x20844fc88a69497 0x293e0a38490949b 0x29460d181a70225 0x21fa529c0dd01fd)) (q (w 0x291c3eb4a5587ce 0x295e1ae88c0948f 0x29661468263055d 0x296e20b8419000d) (w 0x21c252ec3e710f5 0x218a52fc87f080a 0x297c530c4070816 0x1be612f86f894bf)))) (q (q (q (w 0xa3c37c89290b51 0xf8422583149253 0xc8c32586790c0e 0x1a1c12e890d1386) (w 0x10ac07288b10586 0x94c4e14a63838a 0x16a453186b70c9e 0x17ec31480e894c7)) (q (w 0x299e1f28a658856 0x29a62ec862501d1 0x1db43c78a670f91 0x1e1c3af88b294d7) (w 0x219a537c7b314db 0x21da538c8690a52 0x1014539c8750a52 0x29d6224844b14e2))) (q (q (w 0x29de429840510a1 0x29e63ff84050ff9 0x1a2253dc4490d59 0xdfa53ec3150bbe) (w 0x17d41f78a7f85b2 0xbc44e182650bb2 0x127441f4a818cca 0x1ab422488671507)) (q (w 0x8a45314a85838a 0x27e440a823b14ce 0x20ac54286b50e36 0x1dec431892907ca) (w 0x21c443787a30f42 0x1e8e08d83730e96 0xac17580010d05 0xc54345862894c7)))))) (q (q (q (q (q (w 0x1acc215868b81d2 0x1d4531838d1292 0xf84224844b05b2 0x24041bf89930df2) (w 0x199417886ab0d5a 0x2a1e1f28373038a 0x3a42f1c5e30c51 0xc9403a82651513)) (q (w 0xf844c986f91386 0x158435785ed0caa 0xdcc0e286090c8a 0x298a545c05f0236) (w 0x2a2e5458a8d8892 0x8a4074860b0115 0xfc545821b044a 0xe341c784290856))) (q (q (w 0xf9454386a10d6a 0xf8c53f460b86e6 0x9942ef859d0bf2 0x2102543c9c304ba) (w 0x2a2e2248875093a 0x1662547c1c50d5a 0x237c16a8341067e 0x167436d82c28683)) (q (w 0x7440e98341121a 0x15ac2b68567039e 0x21c40b823b041e 0xe341c789f905ce) (w 0x20b454786a10e36 0x21f43a787a71252 0x297c3d1860b10fe 0x1ab438d41d386e6)))) (q (q (q (w 0x9242bf46db93f2 0x21fc494882d0e9f 0xec41da83b30f92 0x20ac3a787c68f47) (w 0x21c443189290772 0x297c0e983b10f46 0x1e9e0e7814e83a7 0x83c1e78199093a)) (q (w 0x28c163857f0426 0x1f6c53387dd0476 0x27e404380e5051e 0x1c6c1c7842b0b52) (w 0x1e441b986a10d6a 0x1f8c1d983e50ede 0x12743ef4a8f8fca 0x1124549c7e91523))) (q (q (w 0x74c3f98a8f0d5a 0x74e0e28a5f06e6 0x84c0d5813702b5 0x8ec16382290152) (w 0xa3c40c882f14ce 0x16a44fc808701ca 0x1ad438d838f0856 0x1ea43bf86370d42)) (q (w 0x2a61d9837507ca 0x2a3e16e85d90cf5 0x1aac1bf83e1064e 0xecc0548665152b) (w 0x222c43283e506ea 0x1d443f3877f10e6 0x22ea054ca5f03a6 0x160c2cc859d04f6))))) (q (q (q (q (w 0x2a605489fc83a7 0x17e418a84db0d81 0x1b142ef8a630d12 0x1dc43ca88b2952f) (w 0x2a60548a998e72 0x60a54dc49d109d 0x1804312418389b6 0x2a6e54d889489b7)) (q (w 0x20fa54ec5730aee 0x2a0c5114a9f879a 0x2a7654e88710ae2 0x2a86445857310c9) (w 0x1302054ca9d0151 0x2a7633c88e712ea 0x2284269846d0d86 0x182c2bb88930a42))) (q (q (w 0x10141d9811b0896 0x222444d837307ca 0x1edc3b1886f0fe2 0x217c43e880b0f16) (w 0x16f428985810b0a 0x2a653780a90b7e 0x18244808a8d0719 0xdc438e86970d46)) (q (w 0x182c3f94aa3838a 0x2a8e55185a910fe 0xe341f082d9152d 0x1a5c35186ab06fe) (w 0x16a41f2871d0e36 0x1ffc39c87710f2a 0xdc4551880d0fb2 0x1f943d187fe9547)))) (q (q (q (w 0x2a523d1caa30766 0x2a5638e871b0d2e 0x222c1f283b30b52 0x1e8c3a8877f10e6) (w 0x2a1438d47a386e2 0x21c43fe85a906e6 0x1e8e52f87a310ca 0xedc2bf82490f89)) (q (w 0x1124531838d0762 0x1c7441486a30c12 0x16a44948375038a 0x1d1442988510ff6) (w 0x1e8c43088550fc2 0x71435647a394be 0xac54b8a8d0fb2 0xdfc214832700be))) (q (q (w 0x1aac48083e507c2 0x21b41ba838d10ba 0x1a8c35d887b110e 0x1c7438d87210d2e) (w 0x1e8c45588a70b52 0x112c53947a394be 0x86c54349018892 0x1be44168299102e)) (q (w 0x19142b085ed0caa 0x46c0e28a739202 0x1f943ff858113ca 0x1df443e874d0f4a) (w 0x1e444594a8786e2 0x182c54bc76f0e6a 0x7fa543ca871532 0x233c4334aa38cc2))))))) (q (q (q (q (q (q (w 0x85c11f849d102a 0x1f1c41f83cd0afe 0x29c2552c38100ea 0x1a4c30384490896) (w 0xf945428659154a 0x218c4f28373038a 0x2a1c43787e30ffa 0x14a442c4a718516)) (q (w 0x2a1e224844b10ae 0x1f141248a410afd 0x20a414c88131346 0x191432586a70df2) (w 0x7144f28a870c0e 0x21443fd885f06ea 0x290653887e110a6 0x29c61bf8329151d))) (q (q (w 0x29f2531c75114c5 0xf841928a63089a 0x1d4453886930cf2 0x298e1f284290efe) (w 0xca416e86010cf5 0x298c303869306fe 0x1a8435a838d0852 0x7141f287a90efe)) (q (w 0x1d445474a6386e2 0xdfc1f083270efe 0xdc453186650d56 0x21cc400886507ca) (w 0x233a520ca4110aa 0x1ab440b88750cb2 0x240410b823f093a 0x1f244f281c50afe)))) (q (q (q (w 0x210443e87e50ffe 0xec41b883b3076a 0x298e0d986e29203 0x20ac433886b04be) (w 0x92424e84ab102a 0x15fc41f87c7047e 0x1f8c3fe88630772 0x1be2480c3b11202)) (q (w 0x92430388290c96 0x27943e2857f150e 0x217c1db8375038a 0x1f8442988510ff6) (w 0x2192543c3b11202 0x2a1c42a88730766 0x1fba520c28b1482 0x21b443d88090c16))) (q (q (w 0x10a2305c8ab10ba 0x182c4434a8794e2 0x46c539460b9482 0x1e943f2858113ca) (w 0x7143be887d0e9a 0x2a92520c371080a 0x2a1430386590d26 0x27941b983e514ea)) (q (w 0x290443787e310c6 0x29e40e2828b1202 0x21cc20288649203 0x21ec202886c9483) (w 0x29dc520890114e7 0x2a414587a30c16 0x17c02d842e8153 0x4f609e82ea8c17))))) (q (q (q (q (w 0x5ac0c142eb8056 0x60e08c8261035a 0x15fc11d823f0f81 0x2a620d80a8835b) (w 0x95a3d1c9a3103d 0x80212bc44d0a36 0x129442249018526 0xaba542c49514eb)) (q (w 0x1fe2552c1b3044a 0x12944274aa7894a 0x1e343b288b29553 0x12944264aab8f72) (w 0x86c09c85e8955b 0x1c8a557c9f90526 0x1e145334ab18bde 0x1694305851910b6))) (q (q (w 0x1a9c4a487210d66 0x1a5c35d8a8694cf 0x14642d2871d0e42 0xac41e884907ca) (w 0xf941c04ab386ea 0x299c42d8075156b 0x16a42d2828f0a32 0x1a8435386650e42)) (q (w 0xe3c01f8ab294cf 0x11945428a67071a 0x299e1ba84a50942 0x1692559c4a51082) (w 0xecc41e4ab784b2 0x2acc3fc4ab99082 0xff2559c4a51572 0x297c5594abb81aa)))) (q (q (q (w 0x2af6252883e9567 0x25d412d4ab39566 0x2aa2334c6690d5e 0x237c55d4ab39566) (w 0x13e426285990b36 0x226255fc4530b06 0x2244249889f0a2e 0x2b062d28513157e)) (q (w 0xfc42e83e5150d 0x1aec1c6838f0056 0x1c7439086970d46 0x2afc44c4a8786ea) (w 0x1694560851304ae 0x7142328375150e 0x10a2543c80910f6 0x22ac5434ac18d76))) (q (q (w 0x2acc4368a5f1566 0x2a52455cab3114e 0x2292543c3b306e2 0x21bc45483b314ce) (w 0x22ac42f887d1016 0x77a054ca5f0152 0x2042455c015002e 0x25fa533c8270476)) (q (w 0x6cc3774a958272 0x2b0e04a820e9567 0xea2562c1b3055d 0x1e044604ac7812a) (w 0xee44bc4ac98f56 0x2b2e04a80c292f3 0x216c557849910ad 0x15fc11d89251026)))))) (q (q (q (q (q (w 0x249649488290236 0x2494566c3c11079 0x71422586ad06e6 0x177442c49258e36) (w 0x1ab4236837309a2 0x177638e86c70e36 0x215c567c49d1079 0x2b4e24e882695a3)) (q (w 0x1f0a56ac4491062 0x9243e68ad7893a 0x15fc568807515aa 0x1c7432781c503be) (w 0x1db45404ad58892 0xf04305883d00ea 0x156c56a83b1078a 0x22ac39086bb0e36))) (q (q (w 0x1c7432781c503be 0x7144e1825d0bba 0x177608d871d0c9e 0x2a061e283c10f85) (w 0x177410b82290afe 0x223a2eec929124a 0x15fc37e84950942 0xdcc1f28974924b)) (q (w 0x24941e287c50eda 0x6cc0aa897f03fe 0xabc4e188ab00ba 0x97c1128a3f04b6) (w 0x196c32781c5051e 0x1aac333871d1356 0x249639185ef0e36 0x8ec42b8aaf1025)))) (q (q (q (w 0x2b5642a8829092a 0x2b6641784951061 0x9243e584950f99 0xf9412b897915b2) (w 0x7142bf8ad506e6 0x182c3bc88b295ab 0x1aec34b8ad50762 0x193c0e288ab0e42)) (q (w 0x1db45344adb8e3a 0xdcc1f289790856 0x1aec32788ab15b6 0x2b541d881c50e42) (w 0x1f0a56dc71d0d2e 0xf141e08adb0452 0x1c7434b892515aa 0x1dfc2508784924b))) (q (q (w 0x6cc0b686410bbe 0x96c15788ab022e 0xa3c12f82251386 0x199c38e864f038a) (w 0x190639185ef0e36 0x2b5642a84a51079 0x2b6656c8aaf101d 0x1efc24a8aaf0f99)) (q (w 0x6b456c82490f96 0x25e45408ad98afe 0x190456a837307ca 0x1c7434b85dd124a) (w 0x19061e2874e8bbb 0xc522eec4070bb9 0x2496074842d064a 0x232c00086270d1a))))) (q (q (q (q (w 0x22ca494c9290896 0x29ba540c7870f66 0x2b342bf45dd8bba 0x27e441488130476) (w 0x25e2566c5a9051e 0x289a482c075120a 0x24140d68a470492 0x2412523c57f042e)) (q (w 0xf043e18ad58452 0x291e08d8a47078a 0x1a7432a825303b9 0x714114807512f2) (w 0xf8256dc3e506e6 0x1f3c30486ab0976 0x29ac55f86b70d6a 0x2b641d883c50f96))) (q (q (w 0xdcc1f28a4715b6 0x16a414781c5159a 0x53a523c5a50a26 0xbdc1798421009e) (w 0x212a210c3ab0752 0x74401884210786 0x83c109856d039e 0x2b6c3e980950472)) (q (w 0x21743b08a4d106e 0x16a4147828b148e 0x291e08b88c08843 0x10862ee84070841) (w 0x97c15781b31141 0x2b642508217051e 0xf1449488890afe 0x17bc4bc83e10faa)))) (q (q (q (w 0x1a5c30486ab0d76 0x1c7438d87210e46 0xdcc3b1878b038a 0x24d22eec40707ca) (w 0x208c41c87d50476 0x16a44fc828f15b6 0x217c45284070bba 0x10860548a970842)) (q (w 0x22540d984991145 0x181c3378449055e 0x1be412f864b05e2 0x924412883b051a) (w 0xf142bf8217047e 0x71408d8ad50fae 0x24a6554888a8bbb 0xf941b987f30bba))) (q (q (w 0x2a421088a710c2 0x177625288408843 0x8a42bf83c50f91 0x19043e44a4d842e) (w 0x77c37c8075105a 0x293608d8a4d038a 0x29343258a8b0c0d 0x21ca526c7e5038a)) (q (w 0xdcc0548a4d0bba 0x108443d842110a6 0x22ec2cd40a99532 0x177608d84708843) (w 0x2936271835d0a85 0xc2535c63f1161 0xb12545c0070006 0xdc41c74abf81ba))))))))) (q (q (q (q (q (q (q (q (w 0x28fc0fa81dc959b 0x1a6c34c4ad580ea 0x99408b89c295b7 0x1d2c320873295bb) (w 0x8ec3df474b80ea 0x145c4414adf8492 0x14644184ae1910a 0x21a432087ce95c7)) (q (w 0x804483808c95cb 0x16402e815c920f 0x52417c8a8a82bb 0x2ba61e28a1695cf) (w 0x2bae30386c308d9 0x2bb641d828d1049 0x11fa56ac25f15a9 0x21c4894aef85c2))) (q (q (w 0x196438d82010b52 0x4e42f485a69227 0x2bc607387bc8bd3 0x2bce1f1825d0b39) (w 0x2bd640385191005 0x22ca57bc44b1009 0x2be63d2874d0efa 0x17fa57dc4a5079d)) (q (w 0x24a44534afd8da6 0x2754387864f0dfe 0x2b74460492987e2 0x194c2a080b295ff) (w 0x22ac4cc873a9603 0x12943bb4999807e 0x1894300877f1607 0xf4192842d01d2)))) (q (q (q (w 0x1043b38000960b 0x1d9e18a868d0003 0xf8430484bb160a 0x1d420383730b4a) (w 0x22ac56e81dd0dfe 0x193c33c85e10d76 0x275438787090e26 0xa3c0e2826707e2)) (q (w 0x215c28c885a960b 0x169442a84950942 0x1c2432785e10dfe 0xf9c20389d50e1e) (w 0x1c22582ca6f160a 0x24f61f389d5127a 0x22ac5404b05960a 0x2c1658280a89503))) (q (q (w 0x23020d6c3b10359 0xf544ea4b078662 0x2a5c5828af887ab 0x1a343148924960b) (w 0x169425d85e50bf6 0x19e42f086bb07c2 0x1c3c38487130c12 0x1ecc1b9840713aa)) (q (w 0x71442e8a5d0f0e 0x18a65748a5e8bf7 0x10ac21483290d15 0xf8425d894b06fe) (w 0x1a5c0e283730c12 0x6b453244bb880e 0x12ec3cf87791026 0x178435d84070b4a))))) (q (q (q (q (w 0x1c3c38487130cf2 0x2a42fd83e713aa 0x8a4112821b042e 0x8b225dcaf9160a) (w 0xdcc4bc86010cc6 0xa3c38786970fc2 0xf9c49e89d50526 0x12ec3f287910ede)) (q (w 0x10aa116c0a9160a 0x1f5c31481ad14d2 0x8941148825114e 0x1d9443f89290436) (w 0x275438986bb0f1a 0x29421541ad94aa 0x1fcc0d68860814b 0xac2054c0a9045a))) (q (q (w 0x24020d6c26301ce 0x5e412d422d838e 0x2a620bcc2690b1a 0x71456a40a98152) (w 0x17ee31f816c8977 0x18a604a8953158d 0x10aa31fc1450419 0xe3a331c42f0656)) (q (w 0x28fa345c6a30c2e 0x1d96147868d84be 0x10a4074835d0bc5 0x4c426640e98856) (w 0x97c552413188fe 0x271a480c28f0bc7 0x22ca492c095078a 0x1cfc494c79b0eea)))) (q (q (q (w 0x252e1b8838c927b 0x295a25dc2270975 0x1ebc459495380be 0xe4a4e3c7850eb6) (w 0xbae4fc82eb0c2e 0x28fe00a801703c1 0x6be0d784e90a89 0x25da52ac25503b9)) (q (w 0x9544ea4a578452 0x11fc25282e084ab 0x2996385865894bb 0x169c45885170bf5) (w 0x29a62f08add04b6 0x5b2552c3eb13a9 0x2a9256ac5fd0c86 0x136c0754b058e16))) (q (q (w 0x1afa584c2b109b7 0x17cc2fc4b0b8bde 0x2c3635d842c8be7 0xad2587c1391241) (w 0x1632588c22b01ce 0x2945664b1384d2 0x1a5c35186bb1326 0x13844df88ee814b)) (q (w 0x13a42c649bf9456 0x18fa58bc269162b 0x139c2c5463f839e 0xfce58b85f507e6) (w 0x2c6641486f910a9 0x20da58dc25f1589 0x2ac42d44b1d844a 0x20dc58fc28f1636)))))) (q (q (q (q (q (w 0x2592590cb1d113e 0x2c8e2c1860304f6 0x177616c84e30bb9 0x2c961af80410d21) (w 0xe42593c44d0d59 0x1082594c02b004e 0x9e450d44218b06 0x26a2595c1d30842)) (q (w 0x216a4d4c0fb077e 0x2cbe3e88b2d80ea 0x13e400f802108fd 0x230200fcb2308a6) (w 0x863d987870ebe 0x86c3e989a91041 0x46c3d449a98452 0x142c0554b2382ba))) (q (q (w 0x17c02e85488157 0x1dfc08d81589663 0x17fa599c0250052 0xfe45954b3591a6) (w 0x1cac40f4b2b83a6 0xf1c24e888f155e 0x14644464b379092 0x206259cc5a5132a)) (q (w 0x1cf259dc881155e 0x207259ec757155e 0x11b4269888d155e 0x2ce44d2871d0d8e) (w 0x2cec08d8b3d1656 0x127402b84a50e56 0x15c00f4b3b878e 0x2cf64728200803f)))) (q (q (q (w 0x2cfe3d587811165 0xa4c10d8aaf1332 0x20f25a0c1c51022 0x211c422825706e2) (w 0x125400f8b3b038a 0x2d163cb88b29687 0x2d025a3c7730e76 0xdcc12b4b418e56)) (q (w 0xef4428886910ce 0x71424a8b431682 0x108a5a0c01f1676 0x1d0c5954b43877a) (w 0x2bfa3a1c5a90f32 0x1d1c39e85dd0436 0x4432786c70e56 0x26e23ccc72f0e52))) (q (q (w 0xf2c39987470452 0x7143a9811b0f32 0x15c59547338c9e 0x2cec3a1871d0e66) (w 0x1d0e4ca88468e67 0x15fc04482490f9d 0x2074149821b0402 0x277a3ccc72b038a)) (q (w 0x22456c49df8236 0x2064149821b0402 0xa9c0e2879913be 0x1d442c47998e56) (w 0x2b9408d821b03be 0x2b663958883103a 0x2b64572c9df1085 0x1ccc59d81c50f32))))) (q (q (q (q (w 0x1f3c14288588f33 0x1e641e58ae51106 0x1c74363864f0cb6 0x2cec5a087330e86) (w 0x1d442f4285838a 0x77c2bf82490faa 0x86c4fc871d0c9e 0x46c0e2872b1046)) (q (w 0x2132399caad1112 0x2cdc1428733078e 0x2cba142ca6f0152 0xf2c5974733942e) (w 0x554490881f0e66 0x17bc4e181dd055e 0x1c74391864f0cb6 0xa3c12f82250b52))) (q (q (w 0x2c7a399c1c5106a 0xfe42ce4743844a 0x1ccc3a1893c8f33 0xa1653780a9050a) (w 0xb9c226851b1411 0x21ac24a83a7111e 0x225c4b285650816 0x259c3ae87b11656)) (q (w 0x1cce395881f0806 0x28260e28b2d03bd 0xdbc1ba891310d5 0x282432582f10c0e) (w 0x7142bf82490fa2 0x112c395881f0526 0x86c39988850236 0x714395881f0526)))) (q (q (q (w 0x1d743d88b2b112e 0xef4205886a8e67 0x125444647338e66 0x1d7640e88b90a32) (w 0x1d7428b88b91021 0x7e00f84a50e56 0x1d7639587731689 0x1d5c433893b12c9)) (q (w 0x80449080870272 0x22ac205875d0526 0x7c38e864f0cb6 0x100c4b38057038a) (w 0x220a00fc945092a 0x270a3a9c7531656 0xf74361475784ba 0x145c22584d313be))) (q (q (w 0x1cf440c8b2b103a 0x1d2c3a343dd80ae 0x46c56c81df1656 0x22ca0efc0570ea6) (w 0x1944496815d1666 0x145c3a9811b03be 0x266420580571172 0x1cac00f83dd0526)) (q (w 0x1274421473d838a 0x277c3a5c8810e8f 0x196c0ef89210272 0x1cf438e86c70c9e) (w 0x7c1ee82930816 0xf7410d81c50e56 0x7e0e2872b003e 0x7c212840b12b9))))))) (q (q (q (q (q (q (w 0x77e20587c6803f 0x1b0c12888e711d1 0x194446989de84a3 0x7e00f873287bb) (w 0x1d8c3db878b1165 0xa0200fc01f0e67 0x18643364281832e 0x215c1478b1b0a32)) (q (w 0x129441346199052 0x1e043d58a6a8e7b 0x169c25e851902da 0x182433385e104b6) (w 0x2c6c338866f0cda 0xdcc39e828f04be 0x2b740e284950c32 0x7144558928897b))) (q (q (w 0x2ba448388188c33 0x219433887cb0cb6 0x2c6c52b877f0f52 0x1864147825f0df2) (w 0x102c0e284bd1632 0x18661478b1a897b 0x12f4178866f127a 0x295a25ec9c7128a)) (q (w 0x97c112861903ea 0x102c41588510f8e 0x271c25e83cb077a 0x2a4142801f038a) (w 0x2514100401f94de 0x112c24a87e6850b 0xdcc12b86090fd2 0x265438e81c50fc2)))) (q (q (q (w 0x1cdc3c98b2b0fd6 0x18bc09d8960897b 0x175c50b86250fb6 0x1d430487bb01d6) (w 0xac40bb87e106e2 0x1dbc21281dd1386 0x1c8c2f7871d0c9e 0x16a438d866704b6)) (q (w 0x1f7412f828f038a 0x8022ebc7ed097a 0x18943ed8611011a 0x1d43dd80eb15d2) (w 0xac42eb87e30fc2 0x193c212894503ba 0x1c8c2f7871d0cb6 0x97c14781c50b52))) (q (q (w 0x175e3f684bd0fba 0x1f84308c22712ed 0x193c2eb83cb0f76 0xa3c12f85a90e3a) (w 0x1fb40e284bd0fba 0x175e2258608897b 0xea44b2836f0fce 0x21c20587e31276)) (q (w 0x2cac3f5840312ce 0x1f8a312c7370f26 0x1894142462f8816 0xa4c2d3871d0cb6) (w 0x1cac3f587db0a2e 0x1cdc3c981c51656 0xa3c3388b08850b 0x1cde32d89068c4b))))) (q (q (q (q (w 0x1eec57487db0c4a 0x1e440e281dd00ea 0x1f8c12f828f0ede 0x145c0d885fa8c4b) (w 0x96c2d382af1162 0xbc430285e10cde 0x102c3f086250c96 0x1f74147825f128a)) (q (w 0x1e440e28425050a 0x17b432242858ede 0xa141de862e8bf7 0x7c3f887ed097a) (w 0x2b2a00fc0a914de 0x1ea446042398472 0x71454042858efe 0x2c5c2738020897b))) (q (q (w 0x99c32a87150b1a 0x1c2433c83e08043 0x18be1f5885c8c4b 0x2302010c0210979) (w 0x113c30444bd87da 0x275458b84bc889f 0x2c5c1fa88c08ea7 0x1a8c175475d93aa)) (q (w 0x169428c875d0e1e 0x1c2c3ae42eb86e2 0x1d7c42e82eb0e36 0x8411487b30f0e) (w 0x195438a875285d7 0x7c175889e8ea7 0xeac176803085d7 0x84c2b681cf03a2)))) (q (q (q (w 0x26a404a801b041e 0x1ed443688210fa6 0x8410b82290ec2 0x2b523b0c28b0526) (w 0x7141338a3f0f66 0x2c5c12d84e709aa 0x193c38586670b1a 0x1e4e2d4871d0e36)) (q (w 0x2a444f82eb0ec2 0xbae00f8267038a 0x1f4c11cc0fb0471 0x1d74345870e8ec3) (w 0x2174345c3710526 0x8a43e983bf10da 0x1e1c3af83b10042 0xbac44f87930f66))) (q (q (w 0x99c0e280a91642 0x295c3b04021803e 0x1cc205886d10ba 0x208413381c503ba) (w 0x1d4c14788370526 0x227c3d987870ebe 0x18a4205886c85d7 0xbac10b82290fa6)) (q (w 0x100c14582931042 0x193c3028a6885d7 0x7141ea870f0e12 0x227c3d9878704ce) (w 0xbbc00242eb85d6 0xde41bb83ad001e 0x25400d8297052a 0x21b44d48629158e)))))) (q (q (q (q (q (w 0x2c743e988210816 0xbac10b82290436 0x2172007c7b50806 0xefc32787d314ae) (w 0x102c1ea886d0e1e 0x840078267038a 0x20d2007c01f0152 0xa4c147881f0e56)) (q (w 0x16340bc8b068037 0x1c6c385866713aa 0x1d6c3d7801b0b52 0x6e13381c50f0a) (w 0x863ba872b0ee5 0xbae39d872b0e7d 0x18a63cd872b0f2d 0x1d4e01082eb1166))) (q (q (w 0x1d7e00d82930e86 0x7141338a3f15a9 0x2b223c9c64f0ec3 0x18a43d48aaf092a) (w 0x139c27084d50f26 0x28fc2c68b1704b6 0x1c6c327870b0cce 0x1d0c3af85a90e3a)) (q (w 0x6e13381c50036 0x1d0e3bc87451181 0x1cc23afc6230d51 0x4c01f88ab1602) (w 0x2a943a14793802a 0x99c2c684e7162e 0x215424a88568e87 0x1a2e34587c68f63)))) (q (q (q (w 0x14643d88a570eda 0x1c2432785e10b4a 0x1c143c987430e1e 0x1d0e0e282670f3a) (w 0x1db4398868b0f89 0x1a2e3ce87430452 0x96c27384d50ec1 0x1c2c333858d162e)) (q (w 0x16a438e871b0c9e 0xf1c424879d0d16 0x6c1d883cb077a 0x1d4a00dc267038a) (w 0x2142345c28f0526 0x1db445947438816 0x99c0e28a570ea7 0x1db403a80b28ec3))) (q (q (w 0x1c543ae8027004a 0x1d8432986550a82 0xec43ce87930e86 0x1cc4459475d838a) (w 0x1e743ae82290eda 0x1a2c1e583bd078e 0x82345c9c70036 0x190c02580270402)) (q (w 0x169c30c851702da 0x17842f78add04b6 0x1c54327865b0c0a 0x7141ea870f0e12) (w 0x28f4598404b84ce 0x12543d546198a32 0x12c38287a90c32 0x22c41b9844e8097))))) (q (q (q (q (w 0x17842d385170a32 0x841ea870f0e12 0x89410d89fd038a 0x12743bb40218096) (w 0x23bc45983d58f02 0x13842c6870f0d8e 0x18a413380210236 0x12c112821b05d6)) (q (w 0x193c52b81de8043 0x99c3a18aa50e1e 0x841e583bd038a 0x3c00d89c70d16) (w 0x5b2007c01f0152 0x3c54b401b82ee 0x7e07d80c8801f 0x860028007005d))) (q (q (w 0x12e2b3856b0315 0xe0207dc44d1185 0x5de0ee816d9206 0x47a0c5c26707d6) (w 0x192431681b511c6 0x5f419685f70bfa 0x162c2c68b310a8a 0x23bc2358621137e)) (q (w 0x1b1c4d5870b0d36 0x138438e871b0e3e 0x47e28c84490b86 0xca4174840906bd) (w 0xcac213835e836b 0x11ac46987110b16 0x17943478683036a 0x138459885430c02)))) (q (q (q (w 0x47c2d2802b0892 0x6d62e185190ae2 0x8320efc02b1181 0x1e5c3ca82eb846a) (w 0x1ecc0e081f703ae 0x19fc174838b0c12 0xcb40be81df1196 0x28ac2c5858d026e)) (q (w 0x1c2c477846b0c42 0x1bac37486c71356 0x1124270802b036a 0x47c2d3828b0b4a) (w 0x6d62e185190ae2 0x104213869106bd 0x1634598854302fa 0x1b1438586eb11de))) (q (q (w 0x1b3c4d58019065a 0x6d4241895b0be2 0x15c428c811f0b4a 0x1062e184e10892) (w 0xb6a08fcb3508d5 0x374031417d864e 0x11b42ae81da836b 0x16320efc6c70c9e)) (q (w 0x174427081f784c6 0x112c59a89de85b7 0x109e36286e88717 0x46c0ef444f9342) (w 0x298a2f8c26d044a 0x1ab432c461984c6 0x18a635686a08c43 0x166413e827f11e1)))))))) (q (q (q (q (q (q (q (w 0x9fc02446498b36 0x13ec024468b84fa 0x36c2de469189fa 0x41608280630872) (w 0x25e23a1c3e50855 0xecc1b889a3119a 0x1d8630387088ebb 0x12423d8c11d12f9)) (q (w 0xd5c20e42098412 0x1a5634a842a8f6b 0x22ca461c57b11a1 0x4639787290022) (w 0x6cc0ef8671055d 0x265c4d147298236 0x1cbe1b883b500ea 0x2ca478c1b30de9))) (q (q (w 0x146451740b38ebe 0x241e0d981568ebf 0xf14494c24b0afd 0x25861de857e92b7) (w 0x7fa4b3c3bd0705 0xa5410949778522 0xcac4cd49978286 0x674032432b8652)) (q (w 0x145422689b49333 0x26a603a818a9337 0x23b24dfc5650b71 0xaf421f4a098492) (w 0x26a61b989a8947f 0x7b2534c6610405 0x7a15cc1eb0572 0xfd42c5401f8796)))) (q (q (q (w 0x2a061388b1494d7 0x16320a6c14d0921 0x102c34f4aa594aa 0x1a7e1b983b512f6) (w 0x2abe2bf84a70499 0x1d41da868112f5 0x2b2e256824c8d03 0x774327870f1419)) (q (w 0x2b56136807507e2 0x7f256cc44d0c89 0xaba0fec219051a 0x554572c26d0b8e) (w 0x2c060cf84c682ab 0x2a8e2b081391545 0x2c26337870b13cd 0x28445b80df0b79))) (q (q (w 0x4ee2ed813a916f 0x45e135811703b5 0x176e1b983eb0701 0x268a58ac3eb0b1d) (w 0x2c6e1b98b19876a 0x19ba58ec2990b75 0x9b45174b1f8e16 0x17844f14b218366)) (q (w 0x6960d2814e965b 0x279a597c5710151 0xdd43b44b3587d6 0x2b542af89788ed3) (w 0x102c1c74ad587e2 0x2cee06c82c6966f 0x2c0259bc375166d 0x6641634b01834e))))) (q (q (q (q (w 0x2c06580814e9683 0x27ea5a2c0990429 0x2ba5a4c25f038a 0x14a42dd40af86ea) (w 0x95612a88f89697 0x17e25a6c2991475 0x23020c0c5df0302 0x1b044604b4f8232)) (q (w 0x2d4613685948d83 0x22ca595c0111655 0x8e0118055005a 0x3fa016c4590921) (w 0x159c0f44055819e 0x33c065859d16a7 0x5ca5aac277057a 0x13844774187830e))) (q (q (w 0x2d6620585a496af 0x12245dc0111175 0x4446340498022 0x2436008890c918f) (w 0x186a4b2c01112c9 0x44508461b8022 0x13d600884f49423 0x140a50dc0111435)) (q (w 0x4438145038022 0xce00880328e07 0xc2524c0111491 0x4401740318022) (w 0x136008804c805f 0x2a2a0e9c01103a5 0x445734a8b8022 0x1086008842095cf)))) (q (q (q (w 0x2aa348c0110d21 0x4401040ab8022 0x1a2e008868a8043 0x2302008c0110c91) (w 0x1b450841b18362 0x15e4587464983d6 0x17543714b0f90ce 0x1fdc3ff86e38366)) (q (w 0x1f6440187f5100e 0x4e404487cc96b7 0x2c3c2bd81ff0402 0x2d7e28a880496bb) (w 0x7fa00ec06d0039 0x26225b0c1c30432 0x5c238407180e2 0xa6c2dd44718032))) (q (q (w 0x2d962c08b638a66 0x10645b3c29d0b79 0x22ec13f859c96d3 0x3540244b6b8b06) (w 0x115c23f4b6d8686 0x2dc62e88a2e96df 0xda4bdc3b512f5 0x17d25b9c243048a)) (q (w 0x1b925bac58b09ce 0x65c02446e58bca 0x2dde0f581e701a2 0x169a5bcc00b0101) (w 0x6941074b7b8ae2 0x134c25f4b7d8422 0x2d2e2c28b4a96ff 0x25be08d896f0df1)))))) (q (q (q (q (q (w 0x2346356865911a1 0x11ac46987110b15 0x2e0e1f5858a9703 0x18ec369871f13c5) (w 0x2e1e1f889dc970b 0x11b25c0c4e11701 0x58c1074b8989ae 0xb440de4163842a)) (q (w 0x7ac0348a1085a3 0x27064e082ae9717 0x84a5c6c2990b79 0xe123d3c20f0f4e) (w 0xb3c0de4b8f85ae 0x1734203894c9723 0x145c51e89a09727 0x2e4e38e8b92947b))) (q (q (w 0x112409c86d10909 0x4ca368c5750522 0x7241754b95820e 0x2b561138ad4972f) (w 0x162a5ccc4490909 0x26b42d64b9b87e2 0x1cac320809a8b5b 0x2e7e0e28644973b)) (q (w 0x14725d0c3b70ed1 0x70c101451d8dca 0x2e8e0838a108dcb 0x2e8a48ec5811239) (w 0x240424ba38012 0x2e9e0a0820c974b 0x1b5a5d4c5750151 0xa445b04bab94d2)))) (q (q (q (w 0x2eb6133858c96c3 0x772478c26311e1 0x2a925d7c075043a 0xdec2b74aa584ce) (w 0x2ece2e2858a9763 0x29638780a50e25 0x2df25dac1c70405 0x7245088b8b0012)) (q (w 0x2541198210976f 0xb4c18d4bb98392 0x247e203891e85a7 0x2eee00481291421) (w 0x7a2509c3f11425 0x169a5dec25d00e6 0x188c34e4bbf8516 0x2a2e0028a8a8c47))) (q (q (w 0x1c0a0fcc05703f1 0x15c0018007000a 0x89c1da89a89783 0x61e08481869787) (w 0x265a5c8c34f1721 0x14a40164997846e 0x293e22e8a4e805b 0x22c25e2c5c713cd)) (q (w 0x15cc59b4bc780be 0x2dee28d8b7a966f 0x292a4c5c44d1315 0x17343b24a4b86ae) (w 0x45e11281168ecb 0x27d25a4c2251691 0x15d44bb49f58af6 0x2dfe2258b7e92ef))))) (q (q (q (q (w 0x2b22478c5d111e1 0x174c0d64ac98eaa 0x1cbe10e872e835b 0x2a24d4c1c51351) (w 0x7540074bc98b42 0x62e0e2818a801f 0x22ca3afc5c30ebd 0x5c3d84bcb8056)) (q (w 0x2c862e88b208f63 0x2dc25a7c017169d 0x8943944bcd89c2 0xfce2e783f28e53) (w 0x3a24cdc5791335 0x1141ff40e98c16 0x74438643fb87f6 0x182e2b8898a87ff))) (q (q (w 0x1cba386c21d13e9 0x15c412b472f8386 0x262e0ea8bc884af 0x62a007c5a1001d) (w 0x156c538418b86e6 0x29c602b8a8a93eb 0x29c2545c0990751 0x37c3154bc9834e)) (q (w 0x2f460d48534979f 0x16e25e9c52f0b75 0x2f5e20b8bd58a5a 0x25e25ecc29f17a5) (w 0x1a561dc80e70d2a 0x19a57ecafd1389 0x214a5edc3470666 0x200a5eec3e707d6)))) (q (q (q (w 0x11aa5afc80716be 0xc0104bdf8892 0xa340d6402180ae 0x2f3c2dc4be18442) (w 0xa8a5e7c0570b7a 0x98c5ad4be381be 0x1d842c54b5b8fee 0x1fea5f3c37117cb)) (q (w 0x10142144be986e6 0x71c3fa4beb8766 0x2fbe11d820c97db 0x2fc6356871b0b5d) (w 0xe9a596cb2d0e11 0x254c2144bf3877a 0x2fde020880697eb 0x2fe62c5857513a1))) (q (q (w 0x10ea5fdc2e70d49 0xb3c18d4bfd8106 0x236e20988da859f 0x18a5ffc4d51009) (w 0x2c04e4c018196 0x301604b82149807 0x15fa167c34f059d 0x2dac2cc434f848e)) (q (w 0x6840b94b6b80ae 0x13142658461180f 0x13140d181729813 0x1c0114173899a) (w 0x28aa605c0570006 0x16b62b885190b5a 0x150a487c3bd121d 0x17145cd4c0d8a0a))))))) (q (q (q (q (q (q (w 0x303e58f81f69737 0x30460cb819503dd 0x36c1d683030885 0x16e40d482a317c6) (w 0x802609c40f1476 0x27162bc89c511ae 0x10fc221833b0105 0x205c09c8874982b)) (q (w 0x228c1488834982f 0x306e20185bc9833 0x2e2260ec19503d9 0x15c45d4b898896) (w 0x12602b80489177 0xda315c0570c55 0x15c486403780ae 0x259602b8964921b))) (q (q (w 0x13d230dc0570c35 0x15c50d44f580ae 0x140e02b85029437 0x1a52dc05714b5) (w 0x15c001400780ae 0x1602b80048007 0x2b9a0e9c05703a5 0x15c2104ae780ae)) (q (w 0x1a4602b86908843 0x1a2a055c0570155 0x15c008468b80ae 0x2cae02b8b2a8023) (w 0x2dca5bbc05716ed 0x15c5b64b7380ae 0x5240a084b480af 0x2db629985ba896b)))) (q (q (q (w 0x1260fc41d0b81 0x16ec07184130536 0x12610c565137e 0x1124056417182e2) (w 0x141c3454c238df2 0x2c42612c59d0b32 0x27a44bf4c278366 0x1754613497f8a36)) (q (w 0x277c30a86fe93d3 0x11140da843a8c2b 0x309e2c08a3a836b 0x30a611f823d006d) (w 0x30ae15781f503b5 0x30b649f83cd0961 0x238c4f3817b160d 0x171c338870f15ca))) (q (q (w 0x9d4139804882f7 0x6660cc806484e7 0xeba13ac2ef0759 0x82572ca5b06ee) (w 0x832583c5310a66 0x7aa617c14b053e 0x6340324c318252 0x30ce0218132831b)) (q (w 0xba61aca110102 0x151261bc45d08b6 0x1c2c1554c398a0a 0x30ee13181ad0cde) (w 0x2b9e0a58ae7075d 0xca61ec0cd00c5 0x30fe17b82f90006 0x132620c1b316e1))))) (q (q (q (q (w 0x123c57283af06f2 0x264150804f06da 0x1461f404d8832 0x30fe0108210891f) (w 0x7e40e4822f052a 0xde41d74c43852e 0x6a40024c45812e 0x154a623c35701c6)) (q (w 0x20c2224c498336 0x111420680829897 0x313e17b8490989b 0xbe414b8295091d) (w 0x31461508b44891f 0x2c1c61b8c4f005d 0x30de6288215180a 0xca583c099160d))) (q (q (w 0x62c41c4c4f85ee 0xbcc5724c5380ea 0x104c4f24ae5800e 0xa7c150800698ab) (w 0x315e29385ba800f 0x301262cc3e512f1 0x30160e880030296 0x85461b83a5149d)) (q (w 0x313c2484c378296 0x52c61b856b039e 0x301620c8417180a 0x2c1c10a804d15cd) (w 0x2c7c2f14c378b7e 0x277c269844e98b7 0x317608d846c889f 0x317e0e881cf0045)))) (q (q (q (w 0x29c262ec55518b9 0x19941bf4c61882e 0x318620c8c6098c7 0x229a632c459098d) (w 0x166a633c8370b8e 0xb1a284c27d0a12 0x113457e4c69852a 0xce419f844495fb)) (q (w 0xea41a982d08673 0xb462b484510756 0x5623ccc79912c9 0x1820acc11b044a) (w 0xa224b2c0c9094e 0x1322635c045008e 0x224a264c4cb0ac6 0x15dc40d44cb87d6))) (q (q (w 0x15e44334c6d902a 0x1f1a636cc6d0af6 0x31be43188510772 0x31c61d983b50f91) (w 0x31c43e283b710a5 0x173c4164c6f98de 0x24242354c718ba2 0x31ce2bb8a229213)) (q (w 0x31d645185c71069 0x31de2e185cf10fd 0x31dc45185c510f1 0x220c226888098ef) (w 0x15c451149a5934a 0x223c4bf88969447 0x102443c497f9146 0x219a63cc8a310d6)))))) (q (q (q (q (q (w 0x2292204c8750812 0x288c4384c6798ce 0x305c3f24c7398e6 0x216c1b8886a982f) (w 0x21e425d87d098f7 0x121263ec835100e 0x32c0424485889a 0x12063c0c5018e)) (q (w 0x206a63fc2a1053e 0x131a640c5710aea 0x1022641c1a90342 0x16a42d38c790a32) (w 0x2dec4d68a948813 0x1f9c44088831032 0x226c26988a0990b 0x32262e18c74990f))) (q (q (w 0x1c6638c8c871111 0xb8a643c1b3105d 0x135451743998732 0x1f6c13181b30a2a) (w 0x2252517c80f103a 0x322e64088250af2 0x3236417826d1001 0x22a445085cb1071)) (q (w 0x1140238286991f 0x32462b88844850f 0x22a445085c910f9 0x175443e4c7798ee) (w 0x21b2649c8a11072 0x15c44534c958ae6 0x32544534c979122 0x255e0e48956992b)))) (q (q (q (w 0x53264cc13901f5 0x9b4394414d893e 0x201c2e887f68e53 0x20d42e988789937) (w 0x7240f54c7198e2 0x1b0c28d8940993b 0x327e02982a29283 0x328645485711125)) (q (w 0x31d464485d11075 0x205458787e298eb 0x3226007880a961f 0x26b45bd4ca39152) (w 0x2dee0238172935b 0x224c45086e30fe1 0x1b8e43e88231072 0x20ba624c1a91891))) (q (q (w 0x98c3fb4ca5925e 0x97c3714ca784ce 0x32a60e3899a8dc7 0x229444f85d1106d) (w 0x214c2ea88289957 0x175441b4cad90b6 0x110a657c87b113e 0x6a42dc4cb1857a)) (q (w 0x8c61188c9c9967 0x32d606980d503d9 0x275440389dd1009 0x218400787fa996f) (w 0x31d663a8c8e9973 0x29260e581cd1491 0x21fc45185d51075 0x17242e68834991f))))) (q (q (q (q (w 0x21e42e5882c9977 0x202a647cc8f1976 0x18744f44b5b96b6 0x2c8628a8b20997b) (w 0x21ea65fc0df0041 0x330645288370ba6 0x330e447851b112d 0x330c28c85171119)) (q (w 0x3316146882e9987 0x10ea663c11b1015 0x208a184c30b0612 0x159c0b14cc98526) (w 0x1f4c1dc885c82c7 0x46c3ed4ccb90f6 0x333e1498812999b 0x208a5f6c1c517d9))) (q (q (w 0x10441a4cd1851a 0x2064020881e99a7 0x4ae09581e699ab 0x201a66bc4e11759) (w 0x13c29b4cd993aa 0x336e4fc881a8a6f 0x336c28c89f9103d 0x337645c881899b7)) (q (w 0x337e26281a30999 0x20a2670c3f110e9 0x1a40174ce3851a 0x2f04527870299cb) (w 0x293e64387e68e07 0x207a643cce31025 0x2142671c835051a 0x852673c86307e2)))) (q (q (q (w 0x1ce2674c56d028a 0x2acc4144ceb9156 0xc2676c7c50fc2 0x15b410a8a7119d2) (w 0x33c64cd87ba99df 0x33ce43389a30f99 0x1692571cae31069 0xa3c4184cdb99b6)) (q (w 0x2ffe5ff880699eb 0x201a67bc00f1009 0x13542a24cf9801e 0x29c4010821299f7) (w 0x33fe147882699fb 0x34064e68ae30b49 0x20d2681cc5f0add 0x162c50784d5125e))) (q (q (w 0x24c0104a0f8b1e 0x341e653858e9a0b 0x278a4c2c1391309 0x6f41d64d098a32) (w 0x2cb6596892e9a17 0x224a4e7c9cf125d 0xfc443c4ce199c2 0x1b8c41c4d0d9142)) (q (w 0x339e673886e8dc7 0x20fa687cce110ad 0x31c46494d119572 0x344e0d98bcc9927) (w 0x3456418828d1035 0x345e4238c990fbd 0x32742b7810b0df5 0x200a68cc1c9046a)))))))))) (q (q (q (q (w 0x22043f488310df2 0x20ec30c88249a37 0x347644a88a30fe6 0x20744468a630fd5) (w 0x26dc3fa4d1f9066 0x26c445c4d218fb2 0x1f6c2f1880e9363 0x20641498c849a47)) (q (w 0x349663b80a8990b 0x832693cce516f9 0x3474454414b8296 0x208c28c86d09a3b) (w 0x222445087f11072 0x9b437646d19126 0x3436686885a9a53 0x34ae41882911035))) (q (q (w 0x1fc260ccc19103d 0x170c44a4cc7998e 0x70c4cd4d2d911e 0x228c3f988251a5f) (w 0x274666189d09a63 0x34ce1a983570921 0x2074434872f0f9d 0x207c3ae87d09a6b)) (q (w 0x21e4435885b1a1a 0xd5c2a94d0d900e 0x46c3f04d378696 0x173443d4d398ff6) (w 0x20da69dc8a7106e 0x34f6453889f0b96 0x221269fc3b50f85 0x1c3a6a0c8730b9e)))) (q (q (q (w 0x67c24845f18be2 0x2614413419f8346 0x68e3ef88451022 0x2154414844f0ff5) (w 0x25fa6a1c7e110b2 0x1fb4447881f0272 0x235c4c2497f9916 0x227441d88251932)) (q (w 0x351664588950fe6 0x351e43b85d51065 0x35263f081391025 0x352e44885791041) (w 0x21a440a81390909 0x2bb2242c7e310ce 0x36460a4a439486 0xba6a6c05115db))) (q (q (w 0x6da6a7c45508ae 0x169a0dbc6010c8e 0x235c4bb46479286 0x354609c8a950386) (w 0x34aa6a9c6d301f5 0x16a42d28c190a32 0x99c0e2825a9833 0x355603f81ee9a57)) (q (w 0x2dde23d84fb16ed 0x7ac22a84571a4d 0xba22ac1c908fe 0x98c62040918122) (w 0x1883 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,113261375897747),(2,113261375938718),(3,1148531167764930743),(7,8855193830495250989109),(8,1139548160517513397),(13,163834346430501),(14,116010557571221),(15,75263934175139728844816520),(16,113261375897751),(17,13020446866),(22,1148547113099509926),(23,106663500767378),(24,106663836401810),(25,109414427410578),(26,17717067785),(27,11275534473),(28,125357748953282),(31,188421),(32,572025879736934501),(36,13691617436),(37,8781708636060866953378),(38,77077839584549566758051999),(42,1008927823371681944),(43,130306960498860),(48,13423149193),(49,864779649745649816),(50,1080961229026328744),(51,1080987069898670284),(56,1004420378809008279),(59,151736094490645),(60,151738241974293),(64,85772108734610),(65,1080978823360118984),(66,98966516703378),(69,152835740336151),(70,152837887819799),(71,3121493),(72,873798943896707223),(77,819742003801809042),(78,963857191877664914),(79,963870386419859607),(80,963870386419851410),(82,63307079739869055051735741535160541209),(84,9371954894728305049718),(85,139104127590556),(86,1391677162620862514),(87,12618104424505583263814),(89,103668635911126749116792840),(99,65288783471741156182868104),(116,479138842564766389203809388061566649434116),(117,158336117121048),(125,13208400243661657137190),(126,864788446912544936),(127,1008894837821505688),(128,1008911880453079196),(129,1008911880453079192),(130,77078245349856147724796056),(139,11363487112521276825641),(143,35667296630268925854646322),(144,1315106069726691365),(149,6936804533563976687785),(152,5071186779644301834546367811715240),(153,1026915284316102818),(154,1026919682631073957),(157,459389154841640964),(158,56079857876998),(165,8523251547150365376687),(166,616566079173800131769123848354),(167,1035923583082487970),(168,1035927981531660455),(170,53171696006920955831858426019924205605),(172,89464237186548563846676488),(174,1333096278779002897),(177,1130507972356939926),(182,11400502217102437531668),(184,1058459173606678686),(185,75566571647587285130903714),(187,1866199586675567109017255218135060),(188,114859537995197537136820269),(189,69787045954232404243156014271750520836),(190,178126521458757),(192,4021732515176540848132),(193,15680214403342947164201),(195,11678343333),(197,4612082381927599218708),(198,1080961229026295973),(204,1080961228892078247),(207,1040455772025512107),(209,93700237423233158239027318),(210,1035932928931324066),(214,96718677692073663508447257),(215,111225898334040836928806953),(216,34154958601973392925048836),(218,68010194893607204887429272),(219,4132358929828079075334),(222,1035941177416278210),(223,1035945575865450695),(233,139103993299137),(236,1531272257656758277),(239,127243427466056193372758052),(249,3137877),(250,2629941),(251,1711438235534458945),(252,113262516822174),(253,26598581893041405328302085),(254,11806492703664235782176),(260,71939609680754869964038323),(278,11437553347727542640662),(280,824258248953856148),(284,68010047315142768642433172),(296,107900798860221101862543421),(298,4722929483404359933988),(299,38690312182604647103086642),(300,3137879),(313,112163139592373),(314,8191327264457946112150),(320,1067458677488124060),(321,138551351550132),(322,1026875695722496004),(323,138552223989949),(340,1603338098971279396),(341,1711438235534368828),(348,7121303499498463723668),(357,1035941177416278213),(359,13691871431),(360,8449631221636073586838),(361,116012302827723),(365,1711436585461653569),(366,178127595208773),(368,112163609419970),(369,963883583378350274),(370,125358017388738),(372,21878194247),(373,9187334333254019203238),(376,3416373),(381,1035945575865442498),(382,125359158239426),(383,121509458256066),(384,140203907703006),(388,1013431976714641605),(405,12544182334724164427853),(412,1013428677173092512),(416,76473782480591128341561539),(423,136903694753961),(431,184724396580940),(437,1148557009375445199),(438,1040435979809480854),(445,14363025571),(449,136903694753973),(451,12544348973408136634373),(453,292188005373811998570121150505),(460,8228225251256720482498),(490,16710942727),(493,13355938164705535475805),(494,11400596803141046280233),(505,117279824591127131543699460),(509,16913268957),(511,968378385838825619),(516,63475789125049800812160028578742714430),(525,139653010940118),(527,1126024165750907043),(528,139103993036956),(531,3023205),(551,316946806270227100554290962473),(554,4787218188098100620355368194998436),(561,619040750289666803339458134178),(567,9187451436740068704261),(568,195720318328837),(578,7261682063566814223793993062137942),(583,8523364145388058042551),(602,9150666034433951588515),(605,38689205278860139859189785),(606,4612104877383062962180),(612,1071986469458493610),(613,1135033556780425301),(620,1603340297994674253),(621,432363707780169734),(634,132507057873052),(635,3416427),(641,132507057823900),(642,3121521),(644,1139548160852926637),(654,4649079464414406639622),(667,9372026984762097385631),(672,3514649),(688,1945619916787433522),(726,316951037621258201802096492582),(747,15532689993650122932274),(748,26105397252),(749,1531292598688981012),(750,107598567364772951683932201),(751,26642268164),(752,3383679),(753,96718788444595699803660329),(754,27447656454),(755,14093889002891899494455),(756,2596462901704762727087699535519785),(757,1148524020133961878),(758,3514709),(759,3547457),(760,115154796490756145734393897),(761,1193495685647958020),(762,1747438439814529028),(763,1769956437951381508),(764,1783467236833492996),(765,1535792350696718386),(766,1823999633479827460),(767,1909591119768469554),(768,26105479174),(769,139103993372860),(770,3383611),(771,1860051523867394098),(772,1896080320886358066),(773,1612358492768493638),(775,3252501),(776,93090424349585941761245209),(778,37783101309058509292609577),(779,243207575561175046),(780,38690238422649948082724905),(781,139104396091548),(782,2629943),(783,13208400238163696074790),(784,1400684361875603506),(785,2793753),(786,1715923141249351754),(788,1544799549951459378),(789,131404995747998),(791,16644022365),(792,29622150964808873643794457),(793,13208400242012121243718),(796,3449129),(797,13208440776058035019846),(798,3547433),(799,855785096552505507),(800,136903627645081),(802,1927605518277951538),(803,316951038064047618514278383678),(804,7785354760954615988376),(806,2617376772),(807,3449141),(810,3547445),(811,2924855),(813,3449143),(816,3547447),(817,106390194929471083827011616),(818,3416405),(819,3416379),(820,571692156758394550364021927334929477189636),(821,14020088508101866037301),(825,3023169),(827,140204713017564),(828,3383643),(832,227807264501303328064137478169),(834,2711877),(835,3219787),(837,139101912670389),(838,96718788372538105765732377),(840,130307900350620),(842,2596388618048186522742979423543321),(843,3449173),(845,3481969),(847,38386789365533939371253785),(849,3449175),(850,272377942098623962375451721798),(851,3514711),(853,3416411),(854,1878065922376876082),(856,37782916796574081288208404),(860,2596428236360868531541610613571616),(861,3514721),(862,1720444884563533889),(864,7220805245082046752740302989082628),(866,3416421),(867,3449189),(868,2924885),(870,21269615559050744105013479224715436057),(872,41875550215051060324734101859911852156),(873,3481959),(876,20771581030851994999189903328359710770),(877,316951037805703120691959095346),(879,3481963),(881,5111761500860577563344053617000501),(882,93696104703966975753502742),(886,14020102025498623565884),(887,792320314347832161333032591385),(890,96718788228420168441004073),(891,93091014622876103306788905),(892,1387164214929825833),(893,68915560935102388437794964),(894,9187505471133934075928),(895,11363757354887600840745),(896,9187311813598091051032),(897,589329282504779927391449628818),(898,38690238422648847967100969),(899,114856365389405693213024348),(901,3416445),(902,11437373172956055117849),(907,3137905),(908,1135039063198040173),(914,3137889),(915,819747501359243321),(916,2596457948433374515066469047771177),(917,136903694753975),(918,93696104730989123407880214),(919,28412966877251568434323481),(921,2064508),(923,69953016815458855882245368082138791942),(926,136904567160896),(929,106390194929471083827077152),(931,136904701673572),(933,136904499314788),(935,136903694753945),(937,83564494454788),(939,1387212592837468196),(942,240188780772717486579110027289),(943,38388006967749042118295600),(944,1715936335791538226),(946,11806488217657465544729),(947,477423346976653316),(948,12618104424505583263766),(949,68915708522567426532245652),(964,8634112177563251892320),(969,5608206545964795052037),(972,9335178527113058197692),(977,6937178350677985554046799231729689),(979,69520245219352135603650710),(984,30528513202539431114964998),(986,1076483471210889374),(1109,1387139475112869893),(1110,7969961829224420925593),(1111,1715930838434856996),(1112,26306805766),(1113,1073790980),(1114,14020102025498287677493),(1115,9408965495158673170578),(1116,1720445434923434039),(1117,139104127639708),(1118,432390099548897286),(1119,3383607),(1120,342297762009759748),(1121,93694961032856553415655449),(1122,195729781497861),(1123,616565474637103347060052426914),(1124,1148555359436914895),(1125,26373832708),(1126,2810197),(1127,767558491468922935149192429609),(1128,2393566995775759166459895710367769),(1129,3481957),(1130,12544457057050414456914),(1131,2941239),(1132,2393596712382105876910734964047910),(1133,1148555360108028111),(1134,1126025815018324131),(1135,139104999809227),(1136,103669742715787666243502102),(1137,14020097521898660306997),(1138,1543634948),(1139,3383659),(1140,13355951676603929239594),(1141,7768479826514356864339480251113497),(1142,136904298659993),(1143,1603340847884836900),(1144,11806479219254303842345),(1145,3383655),(1146,2941237),(1147,255045269358160792482652389396),(1148,1387177408465379364),(1149,1148555359436857551),(1150,1121496924677259414),(1151,1144036913785069735),(1152,96718788507672483067240489),(1153,2793781),(1154,1967621538214139726163142689194009),(1155,89464679908407982143356964),(1156,1724938037689598020),(1157,1720445434923245630),(1158,139101912703165),(1159,9408960997608574828694),(1160,869299193969549462),(1161,566265752073565834223544982542906997268530),(1162,14093889002893308862529),(1163,35667370426252419947610162),(1164,14093889002891899494462),(1165,2548021),(1166,1148557007965921461),(1167,106390195064596115682426960),(1168,11437512784544570728486),(1169,106390195064580722184093728),(1170,9187446923243293974664),(1171,3137917),(1172,136903694557337),(1173,1148555360108077246),(1174,3481897),(1175,1711438235534327873),(1176,1121500773102297238),(1177,2941285),(1178,136903627571353),(1179,136903694672053),(1180,136903627546777),(1181,1130525566757953686),(1182,1572928),(1183,136903694655641),(1184,107901315405083962883424318),(1185,1724949034416570460),(1186,16711876665),(1187,12581255988849125736542),(1188,3383639),(1189,103367511432038939215175750),(1190,14093889002891697987639),(1191,13134568225872584024105),(1192,8523224525002509672598),(1193,4169401054355387367428),(1194,6789226075724801400982),(1195,9334921797192467783828),(1196,1148557008100139191),(1197,136903627448473),(1198,136903761068118),(1199,9187505488726120464470),(1200,136904298913976),(1201,1139548158504296642),(1202,616563358537186575353824616596),(1203,1121520016703365301),(1204,1139548160047980749),(1205,7121298996998348021926),(1206,93091678890326284491366425),(1207,3984951637364059840553),(1208,35969528085165434376364057),(1209,3947941025936226435076),(1210,7017978670445036369236735538806788),(1211,93696436785893249061896230),(1212,102762273749971679968665625),(1213,12544200349122673680409),(1214,30528513202534481903271940),(1215,5152326321277028039691766269345886),(1216,1121499673590669476),(1217,1607853793696514108),(1218,11437512807085163077673),(1219,1535796199658586172),(1220,1004420374849577106),(1221,8264898020136545337397),(1222,4036905850507438137919433958737858243126673412),(1223,8781690634857772146851),(1224,1711438235534458977),(1225,12544200349672563974164),(1226,115457138711701987275923550),(1227,869295345141883030),(1228,1080995314088116392),(1229,34156102471260893316792361),(1230,1711436585461710945),(1231,11364045560524539576356),(1232,111225898279995991998865449),(1233,103366625961301253300871193),(1234,128658297356387),(1235,2810167),(1236,4612082381927599218713),(1237,3449191),(1238,13245338775501931339838),(1239,3137847),(1240,2596462901704762542436816211296294),(1241,1126029113553232035),(1242,292187098531859824209815814185),(1243,108203214782563297027088425),(1244,93090424309049696622772249),(1245,871548476862227120910640881689),(1246,871548476862227120910439555097),(1247,140203706269907),(1248,500948818400086272493617900919262521262128),(1249,1387141674337476644),(1250,2292177235513468507785855307759638),(1251,1966192),(1252,3121505),(1253,316950432568012046783952158752),(1254,14093889002893308837953),(1255,38690312263677686733045825),(1256,943382854118748772011248369758),(1257,115457138711701987275890782),(1258,1711438235534327861),(1259,1711471770840571996),(1260,9187347847901326213280),(1261,1603372184301772898),(1262,14020102025498623565916),(1263,13134590746069744132137),(1264,2793783),(1265,14093889002893308969025),(1266,140204713033950),(1267,14020102025497213935669),(1268,96718234970215894479085593),(1269,1148557009375518942),(1270,1126024165750923445),(1271,9224412494276874133685),(1272,1148555359705424094),(1273,111225898279994890608189481),(1274,6896266883173733652932181782216708),(1275,108505446021268330798006310),(1276,1720445434923302967),(1277,267426182052009765736313929769),(1278,84),(1279,8191322758108935610527),(1280,1753174),(1281,1148555358362853535),(1282,109964048179253),(1283,1148555360107946191),(1284,136904298733721),(1285,76471605598141849628164254),(1286,14020088499305169035317),(1287,114856808354493026693783644),(1288,6789217068525211025554),(1289,12544348973408069525572),(1290,1144036913785069742),(1291,136903694672025),(1292,112712828297396),(1293,139103322218668),(1294,792320315454852981287303970857),(1295,1080994218402152605),(1296,109411956125732189210689610),(1297,1144040763551637623),(1298,139652339515511),(1299,115459500142646900101660766),(1300,115459500142646900101660782),(1301,13208440776058035019814),(1302,38690238422653799259308092),(1303,4746559271241899940233091287408694),(1304,7969898772228406386757),(1305,8191327264458147438787),(1306,1053911039865626708),(1307,125351238590548),(1308,3121495),(1309,1148555359034204350),(1310,2596462901704873430094879545344041),(1311,68010268698602296349024441),(1312,1026943874704900191),(1313,139650863120447),(1314,1035950524204638402),(1315,22971546112217694292983812),(1316,7969961829224152473779),(1317,9224430507026988785826),(1318,111225898279995991529365581),(1319,8412580081106571526193),(1320,8818561578617231671459),(1321,1008928922883293336),(1322,14056689230934203318292),(1323,93090424327064095132295193),(1324,96718788498638894929469488),(1325,1148540514955976878),(1326,75264340165662030207402148),(1327,139653010866271),(1328,123159664648287),(1329,38689795655735291723309097),(1330,3121463),(1331,1121506270793695286),(1332,130870573657116822674391062),(1333,14020102025498287841357),(1334,2031632),(1335,248),(1336,113261375971486),(1337,136354475982943),(1338,136904634572902),(1339,123159664386132),(1340,1008923976355536948),(1341,15385116038861423263794),(1342,477423346976342020),(1343,102762421323925919114084429),(1344,14020102025498623123501),(1345,136904701558870),(1346,16711983206),(1347,7768410495526366376346392127913988),(1348,22971951954095916298928132),(1349,8191327264458147291295),(1350,55531981561860),(1351,450401748809465860),(1352,136904701181992),(1353,136900472782888),(1354,13208440772759499759657),(1355,1376296),(1356,1474612),(1357,139654687866982),(1358,562164749229097570219685738810010436157444),(1359,1121515618589417558),(1360,1144039664039944292),(1361,2393579378500698024202874932052009),(1362,38690238400106110617272340),(1363,136904567062580),(1364,139654688710782),(1365,2080894),(1366,138555177083004),(1367,75264081852679509943681176),(1368,3137857),(1369,792320314938272089629398474777),(1370,12544222867670566584340),(1371,12655042965143963943006),(1372,123158724812887),(1373,123160135041213),(1374,136904567341142),(1375,8228117156068765073567),(1376,129662016957052695708631120),(1377,7932955736791659724953),(1378,792320314938127972792055300137),(1379,8191327264458147291289),(1380,126450682921004),(1381,75264524466447039625330840),(1382,103367511432038939215175702),(1383,16711999572),(1384,16710942804),(1385,136904701378624),(1386,102763306790157804699557913),(1387,136904701050904),(1388,15790944410682190872626),(1389,3023189),(1390,1387139475112828969),(1391,1121502422502916120),(1392,8855491123046238773348),(1393,8855473088856519991360),(1394,9408807858725817925782),(1395,571995401465880107155968999574),(1396,136903627563161),(1397,35667296630268925854498852),(1398,594279229125663114352330530967),(1399,71335072983974559677431972),(1400,6641512467009475346465),(1401,139104998891581),(1402,8855473082259450224692),(1403,1053941275630002228),(1404,1835104),(1405,9187509996181891235992),(1406,35667481124734009493471282),(1407,762594035856640976868962516996),(1408,619041354937053067384743846050),(1409,16711983111),(1410,1878071421746978869),(1411,9408915964910835785879),(1412,11843386224799486844981),(1413,2892097),(1414,129662016957052695708565536),(1415,767592345487589822659620749368),(1416,792320314347832162432544219161),(1417,1711438235534458925),(1418,1711438235534270524),(1419,1711438235534499885),(1420,103366625956796554161872921),(1421,12617996332616766644249),(1422,1148555359906439351),(1423,3121473),(1424,309519165960727843709569638441),(1425,10921499343140977713169),(1426,3542139695506445697028),(1427,15385116041060580737074),(1428,12618104419557713788935),(1429,139103993340097),(1430,38690312263677687806787649),(1431,76775054497614274967363687),(1432,1657395039200722961),(1433,10921499343140977713159),(1434,14020102025496744173621),(1435,1540300897455366166),(1436,945856920660556790315256520798),(1437,7121298997547969536151),(1438,767558489956262898957153337348),(1439,15435874308),(1440,7121298997547902492832),(1441,76775977037510186219716766),(1442,7932955736241568268447),(1443,1490998),(1444,3984960646212582023209),(1445,140203505017022),(1446,9408965501208202059959),(1447,3726584599003481112582),(1448,114852675792881974466060341),(1449,1130506872912519316),(1450,9334921801040624099485),(1451,13134644792563942072356),(1452,14093889002893308969047),(1453,5111761500860577563344054422667316),(1454,6288116494233228545185136960225321),(1455,8855491124149307170868),(1456,93696437024588977114882086),(1457,1148555359436677295),(1458,1148557008704118959),(1459,1148555358832697503),(1460,1148555358362935455),(1461,1139548160450592949),(1462,1148555359436652719),(1463,1062975419295498403),(1464,37783101322573157069455408),(1465,136901614280841),(1466,7870515799336943436144356192550916),(1467,8744815162757190426802),(1468,107212853936277),(1469,75566571647587285332476066),(1470,69520023853916902279889046),(1471,13355951676603929239626),(1472,38690238422648850785992772),(1473,1711438235534458965),(1474,2596462901704873439099882192814145),(1475,114852675792884724252024917),(1476,1603350194002108452),(1477,6789217068525211025559),(1478,1148555358832697527),(1479,12544673229832326889492),(1480,126457461932231),(1481,1891581668994064439),(1482,1026915284316119205),(1483,1121500773102297254),(1484,13208400242012121243686),(1485,14020097521898660569173),(1486,75263602232830542012932242),(1487,1927605518277951541),(1488,12618104424505515646998),(1489,6789217068525412442264),(1490,98966986522773),(1491,7010591510958326489251),(1492,76775054497614274967363639),(1493,108505445994246182942326806),(1494,1711438235534458933),(1495,93090424327065194845323289),(1496,1126024166019317923),(1497,14020097521898660569180),(1498,11437512781245968597014),(1499,69520023853918551547347096),(1500,968374537346662553),(1501,8449437547608159838360),(1502,828761849184362517),(1503,14094172730220193169518),(1504,8781690634858308944030),(1505,37782141979267693183123481),(1506,14020097521897586565173),(1507,26307338246),(1508,131405465313438),(1509,4764860420),(1510,37783101322569308778758192),(1511,1148555358832746647),(1512,8855513644349823500479),(1513,1148555359705088175),(1514,1148555359705350351),(1515,1148555359705293007),(1516,1148555359705030831),(1517,131956429430987),(1518,15033409629),(1519,1603340847884836932),(1520,11806479210458210820121),(1521,864796144030826647),(1522,316950433342838351573340012594),(1523,2596457949944531776088801719001138),(1524,12080275508),(1525,106390194929469984248340560),(1526,12215287859),(1527,9187347847901326229670),(1528,314472437348890322047164989490),(1529,9187491980683735875782),(1530,58488628242769334619605638189766721540),(1531,72542190576770164986781748),(1532,316951038064011588616808267831),(1533,492733384896091435342758600786),(1534,594279229125681134248801173704),(1535,8855491096657825472564),(1536,864779649745617045),(1537,963877533245440151),(1538,631421359645211193615417008303),(1539,105014904578210),(1540,75566645439072127398961324),(1541,113261375930526),(1542,14056995507048771584080),(1543,1445725857519599681),(1544,1067454278904684692),(1545,631424986201277583421773185206),(1546,72543851211628798138712224),(1547,8486511180289757937703),(1548,63475789125049799631424292673255555166),(1549,140204511314015),(1550,8744603467186022228116),(1551,631424986680928957585820205214),(1552,9408911458012405178531),(1553,292184982837816455373900890153),(1554,1139548160853246133),(1555,1148557008301646014),(1556,136901614297225),(1557,2596309380213084979247301951619108),(1558,75264487744119317479096473),(1559,9408879910273146044591),(1560,8449437547608159838356),(1561,1026913085091496093),(1562,4624845006277499011747154968617106),(1563,631419243692949443141791310002),(1564,14056995507048771584048),(1565,38690238350571463122550809),(1566,864795043109781656),(1567,62266468936229127634337950),(1568,4612194985665668587561),(1569,927847638929694901),(1570,999917328065290387),(1571,131406606360739),(1572,1085497266528575663),(1573,594279229051876138057761095840),(1574,4868335445299811306674784310984864),(1575,1040449724778561682),(1576,9408807852129016660127),(1577,623979811486182958878882701337),(1578,1148557009174143183),(1579,1148555360107741359),(1580,12544222866021097578521),(1581,115154907193718794717929513),(1582,13134617768217264169001),(1583,13020618931),(1584,1148540514955804839),(1585,15384998937023700680772),(1586,9224444023324234539178),(1587,1144052860461777025),(1588,7121271975400449630368),(1589,138552223965364),(1590,126458199982199),(1591,123159664853081),(1592,1080987068757188733),(1593,139653413519479),(1594,1144052859924906113),(1595,1144052859925168257),(1596,9372026976514685665375),(1597,131955757547603),(1598,4868332960049081606096750562156606),(1599,1148531167496429731),(1600,126456052047991),(1601,9224435015574619676847),(1602,579425460032720854941640417380),(1603,105565330767935),(1604,623994321990593077949745823862),(1605,139653413257335),(1606,8412580087704446599229),(1607,1144046261781397633),(1608,126457260007543),(1609,1135039062526656641),(1610,139654621479031),(1611,139654621610103),(1612,108203214796076295267999785),(1613,8855301945473744478260),(1614,828762948898160788),(1615,932350688801243294),(1616,1144052859253260407),(1617,628949711138856796967840743542),(1618,114856365443448888741363804),(1619,105565196886077),(1620,4169446102448839516201),(1621,1135043461646909569),(1622,1080987068757188692),(1623,1117024664017174657),(1624,68010268680583499793031353),(1625,1148555358832681135),(1626,995395035397914781),(1627,114856808354486429624016988),(1628,76775644793424633672941652),(1629,1080969472343269473),(1630,93998151876082978835996697),(1631,113262516879511),(1632,1135043460573167745),(1633,1080992568865448047),(1634,1026926274868142135),(1635,9297969753449839763493),(1636,1135007170179334207),(1637,136354475475033),(1638,6715371503096636547109),(1639,100064081641535),(1640,1135007169977524287),(1641,72542633298627934016020544),(1642,72543961711900321597153334),(1643,14020102025498623516725),(1644,114856808111263462242254940),(1645,945858734049529407189256421470),(1646,115460828308220207189311588),(1647,9224435015574619766959),(1648,9298194964216057405525),(1649,1080969475899916351),(1650,106663500767381),(1651,1135030265761734742),(1652,7785381783651690504342),(1653,1387207645035118597),(1654,6490846492924112932224395937218620),(1655,522472963416333114554352582802),(1656,3407821181341525858087600866607128),(1657,6937153601550082178916327031980087),(1658,1035933475935141951),(1659,594281947659014529408404734058),(1660,72542190761419400587165808),(1661,111225898334040836929314864),(1662,7600914343464887763102),(1663,109964048719935),(1664,945858734049574443185530126430),(1665,1126024165751013559),(1666,927842140230459543),(1667,14020390286112351821916),(1668,115457138711701987275890753),(1669,569519521424225365398325313686),(1670,5111761499046819854003538804736094),(1671,1135033564967780445),(1672,123159665246297),(1673,37783101322569308778758185),(1674,1035933479626129471),(1675,886435797668234031734482329655),(1676,619045283687622302266452934804),(1677,93095774639526633083830374),(1678,5152356033651359663284003149971582),(1679,4746653357707716867150254787346492),(1680,7261553302689458410345494594994228),(1681,6490846497155943596685954405285941),(1682,76776087785529170160058486),(1684,114852675792884724251762741),(1685,1414199006632255530),(1686,9372026979807516401766),(1687,34156102471260893316816937),(1688,5152326305558704736201331098402869),(1689,1040455773703495846),(1690,4746613740603038102058592031440949),(1691,1085497267535339696),(1692,810740298682105893),(1693,1144050659827908737),(1694,1144050660901650561),(1695,900803494331211861),(1696,8855464099249585627236),(1697,4746648405947485938652860352675924),(1698,628944270603787700557157744753),(1699,8634085138374375383146),(1700,819747498071064615),(1701,136354878374007),(1702,72543851211628797735723159),(1703,125909316329618),(1704,314469112544483325104764657705),(1705,15680263949538737053734),(1706,6936804533563037032601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca2fac3f50be9 0x2062019c09705da 0x2e22176c7e7136e 0x13ac2354d278236) (w 0xa42434d5785b2 0x24bc41844878056 0x110407b83d09ab3 0x13b458943d18876)) (q (w 0x2e9e0e78ba69627 0x2026adc1c50ffd 0xdc44094d5d8012 0x7fe32c81fe9abf) (w 0x264a551c1c71545 0x7143034d6180e6 0x2afe0718abe9ac7 0x3596435804110dd))) (q (q (w 0x359e42d804110bd 0x7a2519ca331491 0x20e2524c0cb019a 0x21e2684c8a11a12) (w 0x1ec42354d698082 0x16ea6b5c44911de 0xa8c2df4d6d853e 0x35be02880530a4a)) (q (w 0x204a6b8c1c70d59 0xa8a6b9cd491242 0x33846ac4d7581b6 0xa6c2df4ce190ae) (w 0x98c41a4d598a4e 0x32942c5858f09c2 0x35de2248606994b 0x2bfa510c44d1441)))) (q (q (q (w 0x13c29a4d7985e2 0x97c4034d7b80a2 0x11244014d7d906a 0x25e43df4d7f9002) (w 0x360640b88130fea 0x327a6c1c28d1185 0x14544354c9f80a2 0x4b41184d8590ce)) (q (w 0x20744c287ea9b0f 0x1fb26c4c88d1066 0x362e41a881f130a 0x26e43e04d8d911e) (w 0x2f9a6c7c8290fee 0xa3425d4be787e2 0x364e2f785609b23 0x11241b8897d023d))) (q (q (w 0x19840d1497d838e 0x2c04d4d958ac2 0x36660de80df1b2f 0x15bc5be845f19c9) (w 0x8d44d981c91a32 0x366e08380309a33 0x20426cec3cb142d 0x173c42d4d9f838e)) (q (w 0x320c1524da190a6 0x1f8462088289b47 0x3036606858a9b4b 0xa845e4802111f9) (w 0x369e2e881f68043 0x1bea6d4c3c7126d 0x3dc4b24dab99ca 0x36b612283cb00fe))))) (q (q (q (q (w 0x3ea5ddc1cb1775 0x24c409b828b135a 0x53c17549ad91fa 0xbae0e4804f052e) (w 0x115623b847308a9 0x11ce66185151139 0x107a23bccdd1115 0x1a043e84cdd88ae)) (q (w 0x23da6d7c86b10b6 0x14429b48f780ea 0x228428c88a88a6f 0x36ce00788009b63) (w 0x1be26daccf91145 0x2cbc406491b9236 0x228c2b88db49b6f 0x28d651a8da49b73))) (q (q (w 0x369610d82290f7d 0x31b424288d7161d 0x2060358080961f 0x129c11a845513d9) (w 0x36f64a989f29b77 0x654608808103cd 0x30462fd837e8103 0x2df26dfc3cd142d)) (q (w 0x6542cd4dc1812e 0x371611a8bb69b87 0x201263ecc7d10b5 0x36ba6e3c80109a6) (w 0x20d46be8225038a 0x1ffa6d7c7ed100e 0x20c26e4c7f70baa 0x362a6e5c8750baa)))) (q (q (q (w 0x221440388351236 0x30aa48dc7ed111e 0x17544394dcd8236 0x2f2c1c64dcf905e) (w 0x157c46a81e89ba3 0x8b43ed455f8382 0x359c42a48d58fe6 0x21d46b4887e9acf)) (q (w 0x26126b4c87d10e6 0x1f826e9c1c70c42 0x21543fd885b0e0a 0x1bfc47a89b68e0b) (w 0x207c3f684490af2 0x1f0237fc88f100e 0x347247ac219043a 0x8846c14dd598ea))) (q (q (w 0x36c45c24d83838e 0x20e445488a118ea 0x375e30e8d82970b 0x20a440987c5035a) (w 0x1f14110885310a2 0x6b664388131052 0x37663e0828d0f7d 0x1d963b28ab11231)) (q (w 0x13326edc7c5051e 0x1ef266fccdf030e 0x181a6eec8f50442 0x1c6c2d34ddf889a) (w 0xfca28dc51b164e 0x21821f9c70b0bb2 0x2a526f0c8530b8a 0x32846444de391ae)))))) (q (q (q (q (q (w 0x192c3084c899152 0x201a6f2c25f1ac6 0xcc1d34dc99b92 0x206a019c3c10752) (w 0x31e43d14cf399e6 0x31bc63d886b0fa2 0x31e64f487d88f47 0x1fe463dc4bb0f85)) (q (w 0x33fe67f8841104e 0x7141f8876113a9 0x15e0cb80569bcf 0x288a038c3a100e1) (w 0x72c6184a238b42 0xe661a983989863 0x3772117c22f12ad 0x15d41164957854e))) (q (q (w 0x2f5e2c28bd6845b 0x263a11cc3bf0471 0xdcc62c445d88ba 0x26162bc8984931f) (w 0x2d9a239c48108e5 0x15b45194b67882a 0x2a960e28aa49467 0x247a5f5c3e517d5)) (q (w 0x14605491f8b8a 0x32662bc8c989817 0x824dbc579136d 0x12944b240218352) (w 0x30162998c0492cb 0x2cb24e7c5c7139d 0x8946a84b2d8b8e 0x6de02e81b69aa3)))) (q (q (q (w 0x3702228c45108a9 0x31b4242445583a2 0x34262b88d08890b 0x146a4f7c9ef1b75) (w 0xac4fa451b8ae2 0x30ee2e98c3a93eb 0x26b2204cc730811 0xeec60949ad8ae2)) (q (w 0x244e2ba89129827 0x3a2238c4710d81 0x5445940e98766 0x25f62bd897c8d83) (w 0xb3a59ec5771679 0x6842678c83066e 0xb3e0fc84911782 0x116420985bb01c6))) (q (q (w 0x2f0629485850b72 0x1e663cc89691219 0x14262848a1b1849 0x23ec2dc8419059d) (w 0x14a422c85851696 0x25a62c18b6a859f 0x11ca5b5c58517b1 0x172c48044738a72)) (q (w 0x2f6614f8c049203 0x1142602c5d11a51 0x2422a445188ea 0x11d62698a3c88ab) (w 0x2dd2204c5a10811 0x4744774a3d962e 0x3c421f44e589ca 0x174c42948ef8792))))) (q (q (q (q (w 0x174c3e04b759052 0x33a42b74c258f92 0x1600281cf18fe 0x1eea033c33d00cd) (w 0x97c0e286110df2 0x114c2788c8299d3 0x7d60fa86f89a53 0x1d726ddc51510b1)) (q (w 0x315a579c72f15e6 0xa6c5e94dc18536 0x20bc30887ca97a7 0x37a628c85ae9bbb) (w 0x315a6f5c137172d 0x183403b4ded853e 0x10ac2ec80e71bdf 0x1aec0ec89931652))) (q (q (w 0x1c3c38986970d46 0xecc1f88371125e 0x1ab44eb855e9be3 0x360a2afc6650e16) (w 0x20644d1c9a3134e 0x175443549a78f96 0x1f7464c880e93af 0x10a41958a8e9be7)) (q (w 0x1aec50981d91652 0x1c3c38986970d46 0x155413183f10b1e 0x156e1d984490ab6) (w 0x2fbe0e08bef17d9 0x4e4111808911c1 0xfcc32c820291c3 0xfce09c82230112)))) (q (q (q (w 0x20ba36dc1c70db5 0x2d0467e4cd399a6 0x724621820d0872 0x218267ec2410e56) (w 0x33544114d679ace 0x35966b2886499ab 0x1d826e8c6a31ba1 0x19cc15b47618386)) (q (w 0x9b45594df58a8a 0x37e62528d109bef 0x144602280430a21 0x2dc26b3cd6710ad) (w 0x222444181b30a2a 0x2dc6440882f0fce 0xe026fdcb1f0ddd 0x23c5cd46c98d92))) (q (q (w 0x224c68784e11326 0xecc440888f112a 0x25e25cdcd671ad2 0x33407f4d0f8bf6) (w 0x37fe16382c11bfb 0x842700c69b1341 0x842017c02f0062 0x2544aa403183f2)) (q (w 0x380e0c9813492ab 0x21126a8cd51112d 0x134c40f4d179a2e 0x1cb2702c819103a) (w 0x371c403472d8432 0x86410f87d89b8f 0x382626989a09c0f 0x1ef2705c88f0fd2))))))) (q (q (q (q (q (q (w 0x1cb43fd4c7998f2 0x8844094e0d9052 0x1842707c8290f8a 0x20b43e487ff04be) (w 0x26143f34e1190a6 0x16b2709c82f1032 0x16b666788551a92 0x385641e83b90f85)) (q (w 0x20e43f889851045 0x338667088929c2f 0x25411f80311585 0x2fe65fc8cd48063) (w 0xa1270cc21d1371 0x1eb446042858ea2 0x2eca70dc7590f06 0xa546ff49d193a2))) (q (q (w 0x2fdc4004dff8372 0x2fde401880d1016 0xc46ff8a71187d 0x1c1c66c4a718476) (w 0x1c645b88884987f 0x209466a881a96e3 0x334e669883099ab 0x1f343e880410f95)) (q (w 0x2ebe0e18bae99b3 0x20326b2cd6510cd 0x2052698c89d1a62 0x172c4134d5f9abe) (w 0x24a42584e1d9092 0x32c1644e1f8796 0x26c2710c1e90092 0xd9c0da4e238a32)))) (q (q (q (w 0x203c2e5881e836b 0x389609c89b086cf 0x20e43f884751135 0x31d445488891142) (w 0x38a606d84429c4f 0x110a66cccd90fa9 0x9144764e2b8692 0x16544578b709c5b)) (q (w 0x20622cac719134a 0x222a5b8c8010386 0x2e244234ae195c2 0x21545b88ddc9c5f) (w 0x38ce17c8bf29c63 0xda71ac97b0f85 0x1c343e540bd817a 0x1c3640088651032))) (q (q (w 0x38de4298ced10b5 0x1fe271cca490201 0x38ee71787df0236 0x1bea718ce311001) (w 0x8ec3d34c35986a 0x39c6fa47a78532 0x375c5f04df58366 0x1f4440f887910d6)) (q (w 0x375e3638b5697c3 0x38f644789f30fd1 0x237271fc5790c65 0x8943dd48dd839e) (w 0x390e0e28c2a9c83 0x16e2722c44b12dd 0x2f8441a4e478a42 0xf7437c4be19142))))) (q (q (q (q (w 0x360c30e8b1087bb 0x21bc3f887d50366 0x229230ec87d1046 0x1be644c888709ae) (w 0x224a140ca1f0501 0x2fa724c80304ce 0x8cc1074e4b80c2 0xcb419484289c9b)) (q (w 0x228413388068653 0x39464d58c989c9f 0x3072035c06b0045 0xaa44444c1d80ae) (w 0x293c377882e8553 0x221443987cb0fce 0x1fc427087ec9ca7 0x395e27088069cab))) (q (q (w 0x2c8e3ca8b230f21 0xa7c0a281cf0429 0x396632c86e4828b 0x396e429899310c5) (w 0xa062ce82810b31 0x397611a81c9185d 0x1f6a72fc9df105d 0x217a730c7bb1346)) (q (w 0x2d3c5c441ad835a 0x65c0668288969f 0x65e16082c704e6 0x17da144c0270c2d) (w 0x15ec5f3426184c2 0x398e07387c297cf 0x3932662ccc51031 0x6c2049c1c90126)))) (q (q (q (w 0x7642a285430656 0xc01741b19662 0x361a001c2a1000e 0x17d451e400780f6) (w 0x3834409402f962e 0xcae225862080f7 0x230a2fac67313d1 0x20ac419857b0656)) (q (w 0x28d651a885e8657 0x164230eccd10c39 0x1f8413188f1163e 0x28f642f881310b6) (w 0xad258bccb31475 0x139c5354cd189b6 0x137426f85f894d7 0x136626c8b4e9c1b))) (q (q (w 0x21320ffcb2703fd 0x28d442d4b4f893a 0x393662087de946b 0x20bc3e081c70655) (w 0x24244ca432b901e 0x122484c44b09a6 0x4bc0948173066a 0x5ce229869108fe)) (q (w 0xcd629685290379 0x301c029804f183d 0x161426781110096 0x76c0aa89768097) (w 0x1c54327865b0bde 0x9b41488bc502f6 0x174458482ae8223 0x2fca0aac26d0366)))))) (q (q (q (q (q (w 0x15b4207890f179e 0xfdc345417b8ace 0x307e2cd85991613 0x110a732c2770b35) (w 0x1112733c34d06ae 0x282734c599067a 0x35944384e6b8016 0x21e43b4886a90e3)) (q (w 0x2ad61b98ab49acb 0xb52736c34307f9 0x2b32737c56b0ada 0x38420e46178c2e) (w 0x11de57084769ce3 0x1c5e4d087171451 0x18213ac40d04e9 0x38544204307860e))) (q (q (w 0x21f41f2885e95c3 0xf944394e7397ba 0x274c43f4e7590aa 0x184273bc87910ea) (w 0x193c4308e79838a 0x46c27081de9cf7 0x39f6097804883bf 0x218273fc095018d)) (q (w 0x15ec5d04e8186e6 0x4ac0244ba18112 0x205c148872c8257 0x1692396c7ff105a) (w 0x2d2741c8a91b62 0x26ec41540b58c46 0x191a311c7c710c6 0x176c42649bb87d6)))) (q (q (q (w 0xdd41b988509d0b 0x188631089209d0f 0x248639086bb1245 0x30d2491c407139d) (w 0x22a2034c6fb00d2 0x2e843e54c35880e 0x1ca627087289d13 0x1332560cac10e41)) (q (w 0x12420081890b06 0x117c23f833f059a 0x18a166c05701aa 0x10ec22184cd819e) (w 0x3a361da89a29d17 0x38e252ccc0f14b1 0x7244928ac301b6 0x97458a4925848a))) (q (q (w 0x72411781e9109a 0x1b063608380845f 0xf941b986b70d2e 0x1b02607c7770f3a) (w 0x1b061f283730cca 0x1e74360871b13f1 0x1b0620385c90eee 0x244471cc14900d1)) (q (w 0x24460e48241172e 0x46403986c908d9 0x14ec22e89530df6 0x16a42d585550a26) (w 0x8ba29dc1c90b92 0x1a5c385838100e6 0x123c29d871d0e36 0x1b0440889110516))))) (q (q (q (q (w 0x10a407388270482 0x17242038c0f0856 0x213c3a087770fbe 0xdcc49c8e150f86) (w 0x127c421849d07ca 0x287c736422f893a 0x160448e8e65091f 0x1b0624f87de8a77)) (q (w 0x1b0416783dd108d 0x33fa360c8270ff2 0x2302364c84f084a 0x30ac363826b0bba) (w 0xa444a681c30e3a 0x9ae11281b30236 0x2ba440885751315 0x1fe442786c9093e))) (q (q (w 0x21222eec4250d82 0x125442185dd0932 0x1b0606a84008bbb 0x268a488c5df1c19) (w 0x2ada4c5c3750816 0x2ade2b98b370816 0x16e2607c1c51845 0x14f45cc4c238b0a)) (q (w 0x14f631b86cf02ae 0x18de1f283731209 0x4c627c84530261 0x211a5ccc5151341) (w 0x166a67fc84309a6 0x103c58b4e0d84fa 0x59418383ac9d1f 0xf144928bb9012a)))) (q (q (q (w 0x173c270899082cb 0x3a462c18e64860f 0x2f4c5eb8b691815 0xb240c8806496d3) (w 0x3a4e14e829b00aa 0xb0c2de80cf14a5 0x11ec6aa4a539d26 0x90461680ab1aab)) (q (w 0x3a4e13b85811cca 0x294c3cc83c70961 0x9dc1c1891d1d26 0x294e2c082411cca) (w 0x1f0c41e8e8d1021 0x8d40f44e65907e 0x40e08180d69d1b 0x327c2dd83570b79))) (q (q (w 0x21944d3882e9d27 0x36ee6dd885a934f 0x13241fb845f0635 0x3a562c18677098e) (w 0x196c30484491c25 0x37766ee88549d2f 0x363a74cc4ab0ff1 0x46c1b88d8f815a)) (q (w 0x3a6e0ea882f1052 0x76c6ee8ce91a71 0x1f72674c1d504be 0x192c674882b1d36) (w 0x10826eece870c0e 0x3a762c1859d07f2 0x15fa74fc2a11815 0x12bc3ce4ea1849a)))))))) (q (q (q (q (q (q (q (w 0x3052751c7910f66 0x1e6464f8d759aea 0x1604613840f162e 0x3a962528810962f) (w 0x2f56605841317a9 0x16fa753cb6717a6 0x122c24f824d057a 0x38cc5f9857f182a)) (q (w 0x103c0ea8565077a 0x126424f800e9d53 0xa437287729d57 0x15dc05746e5804e) (w 0x106420b8c0a815f 0xb9c1b789169d5b 0x2cda48bc3ad0752 0x186a12cc90b04b2))) (q (q (w 0x133421d490b81ee 0x159c5248062899b 0x33042c08d3a9d5f 0x3ace1198ac29d63) (w 0x37da75ac1c71029 0x1ff43f18a0d163e 0x2c7e4378ce70f8e 0x20c440d8d830f99)) (q (w 0x1cc43c7875299cf 0x1f2c1da88648e63 0x2042874753934e 0x38c4ff4df7943e) (w 0x3ade1bb802293ff 0x313c24889ff03f1 0x176c1f5898693ff 0x213a4c3c8a110b6)))) (q (q (q (w 0x192275cc841080e 0x65409946498ada 0xbf421a830e832b 0x166419e850e9d77) (w 0x3af650d843b12d2 0x104449d80d90879 0xaee15d8c3c887b 0x302a46dc56511b5)) (q (w 0x264275fc29d0536 0x3882760c3e70c4a 0xc5c0c685870d16 0x72462182950632) (w 0xc5e52480fe852b 0x161e5cb8199058d 0xc5c2c382990529 0xe5c1ce82d513de))) (q (q (w 0x2df4011812f08fa 0x114422a8bb705d6 0x15f45dd84950392 0x16145b4412f878a) (w 0x37c0a78b96852b 0x72411a8b7d009e 0xe7604785da85d7 0x2ad441e45879706)) (q (w 0x27be34b8d111082 0x2b325b4ce831125 0x1c3a059c3b50166 0x1f5c1368b151cf6) (w 0x70c70c4c439076 0x38860e18d0e9c33 0x2b660e1857915b1 0x1f3a710c44d1c41))))) (q (q (q (q (w 0x2b663df87cd15b2 0x16f45b684191815 0x233458c4e7b91f6 0x1ffc43187c912f6) (w 0x2c6650f859a919b 0x2cf2741c6c51ad5 0x1a544134b3d8cb2 0x21242ea88269d87)) (q (w 0x2d6628c8b589d8b 0x213442180411089 0x2ef458a4ec79092 0x1ad434b870b1d0a) (w 0xfdc6fb4bbd8d6e 0x287c082844100ae 0x16f4010852d069a 0x307c1e58b8d13ca))) (q (q (w 0x20470640218b02 0x25a45848e9c8103 0x1a244c683149613 0x1a6c1f08b310bbe) (w 0x1c6c38f86ab09ee 0x15c428c84870b4a 0xb6400c89ab06e6 0x94c4f442d98892)) (q (w 0x14402982a484a7 0x1a262558ae08bbf 0xc6a6fbc3791d6d 0xcde26384cf066e) (w 0x1882706c56906ee 0x235c4db4621838e 0x253c32b88ce9d6f 0xea2764c21b0386)))) (q (q (q (w 0x852765c3c11bee 0x592766c0db01b2 0x8fc5618bb911fe 0x105460548ff8392) (w 0x237c19f81309587 0x4c62c184ff0b32 0x1240c982cd14b9 0x13e4301859901aa)) (q (w 0x1daa024c58308a6 0xb360698241095e 0x19219fca3d1051 0x28f616182c90336) (w 0x39f40f34ecf8196 0xf840c189729cfb 0x3b4631583ac8307 0xa842bf89e5040e))) (q (q (w 0x160451d83bd081e 0x2edc23d84b09da7 0x367411a8c1f1b52 0x16ec6bd87b49dab) (w 0x3b662c08ed78b7a 0x3ea352cbcb0d49 0x16043cc40fb8c9a 0x23ec7698d749db7)) (q (w 0x309c1de840f1d1e 0x2b0a6bac581093a 0x1f40114ac38826 0x16742868a1a80fb) (w 0x3540b94edd8b36 0x13e44b486030022 0x8cc0f440d58b06 0x180e50d867682e7)))))) (q (q (q (q (q (w 0x3b720b9c07f02e5 0x2ac3014edd8b02 0x3b7676e827d04fe 0x1674055847b1969) (w 0x196c5c94edf8b36 0x72c0e680229727 0x2e4e5c989769dc3 0x166a1fec04307f9)) (q (w 0x21aa55dc5991576 0x11444f64ee39346 0x27b62e589e288a3 0x3982772c0e30839) (w 0x3372730c7dd080a 0x17543664ee786f6 0x3ba61f288628d9b 0x1f92731ce63104d))) (q (q (w 0x4423f4eeb94c6 0x4676f827f0156 0x1226aacd550d21 0x129458b40498262) (w 0x302a098c3bd1da6 0x2f5c5b58a039406 0x2b0656089cc962f 0x25a474e8057183d)) (q (w 0x3bb656180209dbf 0x3a4421085010599 0x2c62166c27703a6 0x39b42cd442184fe) (w 0x28c0754b198b3a 0x39b61118e2481d7 0xa3c48a8ab11621 0x2ac60dc8c68922b)))) (q (q (q (w 0xc5a588c5810a11 0x13c6ff4c6981b2 0x3a4614e8c0a9bff 0x3a4473d4eef8b7a) (w 0x2ff2778cb6311f6 0x11660a8045019e 0x103c4df848b0759 0xf7c2d54bfd921e)) (q (w 0x13dc5bf86e70bc2 0x134c2e589a10dd2 0x206437b87da8b57 0x7743ec46f78fea) (w 0x2fb468d86f7119e 0x3bce20588668def 0x20b2725ce4b079d 0x1ffc3f2895f1c8a))) (q (q (w 0x20aa4afc38910ee 0x39163fe87e31692 0x21942bb81c51bb9 0x149c2dc4ddd9002) (w 0x279277acc0b083a 0x12fa77bc5bb01c6 0x2bdc40043df87be 0x3be60e287d895ef)) (q (w 0x3a6a6eecddd1101 0x1fdc3ee882b038a 0x1fec60788289d37 0x3bee42a87e110ae) (w 0x1f7c4138c0f1089 0x219a77ec8430ff2 0x1ff441587e3181e 0x303c44a4eff90ca))))) (q (q (q (q (w 0x2034445883b0fe6 0x2cfe3aa8b3e9e03 0x3c0e25584a11085 0x2182782c9a50d59) (w 0xdcc3f04ccf999e 0x3c261b988549e0f 0x215a785c3731079 0x13cc2634f0d86e6)) (q (w 0x1d043bb88b289e7 0x3c462558f0f8f3a 0xa789c28d0c41 0x286455d400398fe) (w 0x263c3fc4f158b36 0x3c6634b8f178f86 0x69c78dc009029d 0x3c6c4c44f1d813a))) (q (q (w 0x1ff24c4c20f041a 0x219278dc8030aee 0x117278fc8810aee 0x10747498a4b06a6) (w 0x2d2c29489f101c6 0x15cc4154f2188b2 0xf044134f239076 0x21d462c88029e4b)) (q (w 0x263c4024c598f9a 0x18dc4034f278f9e 0x23d43fb4f298fa2 0x15e42fd48f592ae) (w 0x1fdc418898f06e6 0xf9471045fb8f82 0x1f5c740889d101a 0x255e645882510c2)))) (q (q (q (w 0x129c06ac0d50091 0x1b26364883c9e57 0x3cb67888c8f1082 0x1f64402899b0fe9) (w 0x3cbe4828f291006 0x216442b899b1025 0x1f32798c85b0fc2 0x3cbc56f87cf19e2)) (q (w 0x2fb44208f311e52 0x11fc08a8f2d0476 0x15fc1f182ff042e 0x3cac2538f110b32) (w 0xddc1b78569092a 0x46094801095bf 0xfdc50d819314b9 0xddc56f85990b36))) (q (q (w 0x15a42b68df70022 0x334626843e94bb 0x2b7e7888a1b0b3a 0x21fc626c571001d) (w 0x21146478db70d92 0x129c788859d121a 0x15b46fb8011092a 0x2ac2858adf0ad2)) (q (w 0xe0243fca5d0a1a 0x2b8403a89a115b6 0x214c3c487ff0fca 0x1b2443c87c9105a) (w 0x25fa364c36f191e 0x345c6c0497f880e 0x169438e86971356 0x255c2038cc312fe))))))) (q (q (q (q (q (q (w 0x388440f497f9916 0x1f4442d8897100e 0x322c4ab897f0b92 0x17240f98b3892af) (w 0x215c62c8895080e 0x7ce6458957111e 0x1ffc3f28d2f102d 0x7cc43c887510ee)) (q (w 0x21fc1f186c90476 0x3cac2538f110afe 0x37dc008836f092a 0x2b7c26885690ada) (w 0x297428680ab0a16 0x1cac1ca8b8c8023 0x2e7476841f38aca 0x28ec1de840f1842))) (q (q (w 0xde46fb856516ce 0x34844c787ba8a17 0x181c3678693136e 0x233a286c5790d5a) (w 0x2014114898f13c2 0x143422687eb0f9e 0x2162364c5791e62 0x263c3e1487f9e4e)) (q (w 0x181c34987f9107a 0x15e436484a7134a 0x21041b7884517da 0x149414585130a16) (w 0xa6c6058bd7137e 0x15940f985bd053a 0x26e2364c1f31022 0x17b432a8ad917da)))) (q (q (q (w 0x70c28649578d3a 0x255c62c8d81089a 0x70c798450d87ca 0x266a286c50d1026) (w 0x201c3ec87f517da 0x18da286c50d1006 0x1f3c402881d0386 0x294408a850d10b2)) (q (w 0xa6c6e085bb0a26 0x302c10b824717a6 0xe5420c84170afe 0xdbc2b488410d92) (w 0x7cc6fb856d0aca 0x7ce2b28ef10a16 0x143642d8cad1a85 0x1b26140848f1e29))) (q (q (w 0x212441385d50bb9 0x127c24a84250a1a 0x21dc26988788a1b 0x144c286895f10e6) (w 0xb3c2b289bf1c8e 0x9342bf83bd092a 0x15fc1ca81f3093e 0x23ec63f849f049a)) (q (w 0x14360f98df70aca 0x177617c809b0759 0x255e63f82f908b9 0x14362b2850d1cf5) (w 0x257e296852f1815 0x33ba4bfc5650b79 0x25fc20c841700e2 0x38324bfc37906ee))))) (q (q (q (q (w 0x27866fb856502e2 0x1f9443b8d2f10f1 0x59c1264a5d902e 0x302c2dd857f14a2) (w 0x15942b483950832 0x25fc0f98df70ada 0x1f0462987f692ff 0x364442f4ad99052)) (q (w 0x1f54411880b10fa 0x25fc2de4adb9072 0x377c43f497f8aca 0x193c6c08e110af2) (w 0x341c38787090d2e 0x21fe7398bed15b6 0x15944bf84170b79 0x20b44bc87c092ff))) (q (q (w 0x341c4264adb9052 0x210256fcc930e1e 0x1a5c56d883d18f6 0xa2c64987f915be) (w 0x39cc1b781f312fe 0x2b2e565857e95b7 0x1c9c2e989a90ffd 0x21fc5ba8c25104e)) (q (w 0x2b2c1d8884d108a 0x215c4d4880290ff 0x12b443f4adf8f9a 0x31fc56583950602) (w 0x14344bf8adb140e 0xdbc2b28df703e6 0x2b2e25d884090ff 0x17ee41685fb101d)))) (q (q (q (w 0x2b2e3e18acb0ff1 0x2abc5e883950b71 0x7cc286897f1e56 0x17ea56dcf110aca) (w 0x210a2fdcbed1596 0x21142fd8acb8892 0x15e45658d928bf7 0x1f1440987fb0d1a)) (q (w 0x2b6c2fd882910a6 0x25fc1458bed193e 0x143443f884506de 0x3b1442045fb83e6) (w 0x7cc2fd8f1115b7 0x123e24782808bf7 0x97c03a816d0c21 0x5b641687c91ab6))) (q (q (w 0x240e4c789030c21 0x2ce62ea87d11afa 0x81e1d682070afd 0xf6a59cc1c51671) (w 0x113470886510dbe 0x2ce443b8d5b02da 0x5b66568dc915c2 0x1f944d086730bc5)) (q (w 0x178c3dd43db8ffe 0x26843ef45e38d1a 0x17bc2f18c788d1b 0x31f41ed868d0de6) (w 0x129c1038f2502da 0x13442898355091e 0x2c5c20b8f150b72 0x3c4442285fb18fe)))))) (q (q (q (q (q (w 0x14344bf828b10fe 0xdbc2b28df703e6 0x2f8c64f8d0a82db 0xd5410343db881e) (w 0x3a3c2dc83db18fe 0x25fc0b683bd081e 0x37dc2b281f30a1a 0x144745416d86ee)) (q (w 0x2ffa0f9c1bd0692 0x36e42398c0d04aa 0x11fc08a884518ea 0x81e63a8c890a22) (w 0x30344f985190fe5 0x13142688e3d1b72 0x341c388869b040e 0x209c103cc751912))) (q (q (w 0xd6c1b283470962 0xfe406784431cce 0x44200425587c6 0x110c1b2833b0962) (w 0x15a417f825500c6 0x85c0b683770aca 0x32e212ac3bd0afe 0xcee43088570ae2)) (q (w 0x3224413820707d6 0x12c4170859d18ea 0xd841a68c3d00c6 0x10fc1ad8365068e) (w 0x15942b482550876 0x15fc10b816d06ee 0x1140314207877a 0x15c477e4255982a)))) (q (q (q (w 0xb86250884f108a 0xeb404c820704aa 0x15fc11e837703e6 0x81e1b7816d077a) (w 0x1f5a1a3c57113d9 0xf6e3de87cd189a 0x14363fb822b0fb1 0x143411482270fb9)) (q (w 0x1f0472087bc8a1b 0x9b473c45118a1a 0x203457a83468bf7 0x17842fd8803100e) (w 0x341c38787090c9e 0xcec41383db07d6 0x9bc3af43479912 0x33643eb45fb89d2))) (q (q (w 0x1f6468988008de7 0x30523afc807194e 0x25fe12a887f81b6 0x27ce24c83bd0bbe) (w 0x1336733834d0999 0x26422e8b3984aa 0x37dc1de836d0746 0x16ac4004b678932)) (q (w 0x2e7640287f7100e 0x5b410389f316cd 0x177602885dc840f 0x3a824f9c3bd1d41) (w 0x2d9e1de8207093e 0x20e25f1cd091125 0x310c4544bff99a6 0x31d46b38bf71d8e))))) (q (q (q (q (w 0x353404d4c0d82da 0xddc25681f3075a 0x2d9c10383bd06f2 0x7ce1de82071d42) (w 0xd1e0b68c75068d 0x1c0c623836d13e5 0xde41bb8df70ad2 0x10342088071073e)) (q (w 0x441a349f383e6 0x5b42b289f30962 0xfac4e74011877a 0x4424c82e0868f) (w 0xa02008c16d06de 0x44c0b8816f1436 0x4fc606857f02ce 0x4424f84a7095a))) (q (q (w 0x37dc2b685650ad2 0x10342088c0b077a 0x1b04625401183e6 0x33da09fcc6b057e) (w 0x59e5f68d3104ae 0x59c401800f1129 0x34b444941679916 0x95e2e1884883e7)) (q (w 0x1fc4411899b1135 0x7cc69882571142 0x213a0b3cbed02ce 0x27ce42682e184ae) (w 0x1c6c4dc85a51019 0x2d9e35786ab0c9e 0x11ec1f0831119bd 0xcec1ed83eb16ce)))) (q (q (q (w 0x294408a89f31946 0x2fb40b389e10a26 0x15a4201840d1816 0x37dc2b6856506de) (w 0x22e20b3c4b11916 0x26e440687f515ea 0x1c3c384864f0bc2 0x27cc6518cb707b6)) (q (w 0x11fc66f81151e62 0xbfc200834317da 0x110c21d80f907c6 0xeb45c881bd0692) (w 0xdbc2b4809b02ce 0x85c1bc83770aca 0x30520b3c4b11916 0xbfe02880f30822))) (q (q (w 0x1b1c2f08e3b08ed 0x1c145c1870f0e12 0xd0e12b8719109a 0xeb42ee848b13c2) (w 0x213442783790136 0x1c0c295834287b7 0xf6c1cf840d1816 0x59c24a884f109a)) (q (w 0x5b41bc83770ad2 0x15fc12382170e56 0x59e1de801105fe 0x159409a8e031b85) (w 0x305415f859c826b 0x67c0b7839f1436 0x15a460581470226 0xbfc6fb856d0aca))))))))) (q (q (q (q (q (q (q (q (w 0x51c20685dc828f 0x59c3cc84b1026a 0x91c39583790aca 0x3c4400883bd0afe) (w 0x4d64bc87c28023 0x279a0a3c1c31209 0x21220b3cbdd073a 0x211464885a50a32)) (q (w 0x15c45cf416f880e 0x1724442888f0892 0x17b42f0849f02de 0xdbc25381350d26) (w 0x25b4054416f87ca 0x172442187c30fbe 0x4d434e86551092 0x2a42b88a84833f))) (q (q (w 0x2bfa15fc3e5033e 0x19e432a83e10626 0x263c11486930d3a 0x1ebc3e887ed112e) (w 0x1724795875b0f0a 0x5bc0cf82bf18ee 0x1fe400883e5080e 0x20f41b7816d1e22)) (q (w 0x67e24a888a82df 0x21040b6816f109d 0x5b632080118022 0x19ac13681df0e1d) (w 0x894088416f844a 0x2dc60a41118386 0x23b45fe88fb057f 0xf142b282ff881e)))) (q (q (q (w 0x8fc73f43138932 0x228a1a1c3c506f2 0x207c18983eb0222 0x1ebc42d888f1142) (w 0xe7641a875b0f0a 0x16f21edc4991089 0x22540aa840f0516 0x215c41888930996)) (q (w 0x5bc0cf44018aca 0x1004189883b1152 0x15d4007419f8436 0x67c2d08c750803) (w 0x1841a183db073a 0x290c0aa419f8022 0x206c1f582250626 0x67c409880f1046))) (q (q (w 0x1841a183db073a 0x33420cfca930022 0x341c14887150bde 0x1dc43ca87f5101a) (w 0xbfc3fd83eb0fee 0x126464d88070366 0x200c3ec880b043e 0x15940cf87f50fee)) (q (w 0x21040b683c50146 0x67e00880610686 0x46c12f8a431855 0x6cc0e184011116) (w 0x2254640800e85ff 0xbfe78882ff092a 0xd0c17f85cb109d 0xf142bf821700c2))))) (q (q (q (q (w 0x12c217fc7f90022 0x4c67888d750262 0x2a4c09882ff104d 0x4403083431022) (w 0x21040cf8f111092 0x441e2892902da 0x7c429c8d1c82db 0xa442f4419f801e)) (q (w 0x1fdc3ec880d15ea 0x67c17fc5790902 0x15e429c848118ea 0xc4e05b83ac833f) (w 0x103c5eb8335182a 0x399c1aa8312866b 0x16f42dc833517a2 0x15fc10b819f081e))) (q (q (w 0xf141bb85651252 0x210429c84810022 0x124258419f82da 0x12043ff8a5d0093) (w 0x3a189c1f10a72 0x15e429c839d8b96 0x1f744cd883288ef 0x172c23b82fe8a57)) (q (w 0x85c5f68d450a56 0xc4c098857f0092 0x120400883c506de 0x67c0f8853902da) (w 0x67e00883c51252 0xd0c40b8ea51c3d 0x14e40cf895b00c2 0x67e0b684810022)))) (q (q (q (w 0x8fc1a1895500c1 0xc4e0088df70ada 0x15e477e43439022 0x11de250836f0902) (w 0xa2c19a81ff112d 0x103c4768a3b0b72 0xfac08881391146 0x22843f681c30432)) (q (w 0x1d6c3c287af10b6 0x210423b8807106a 0xf141bb856506de 0xd0c2bc819f0022) (w 0x3544451411182da 0x20d43f681310092 0x4447888879100e 0xd0c0cf816d0902))) (q (q (w 0x190400883c51252 0x15d440840118022 0x1fdc0e1852a8223 0x1f644cd88048263) (w 0x67e2578e1e82db 0x7fe42d85c910a5 0xb2416080db00a9 0x216425d880480ab)) (q (w 0x20219ac8770f9e 0x28a2040c27d0afa 0x101440a427d8bc2 0x89c4074343902e) (w 0x11de47a87bf0fea 0x15c4295c49d111d 0x25c43e845dd913e 0x207c11a823f100e)))))) (q (q (q (q (q (w 0x127444785790afe 0x14aa2f4c89f0782 0x227c2f4886b0aee 0x12943f6888510b6) (w 0x2c5a295c89f095e 0x3b4c38c85e98b0a 0x1f4408d863710f2 0x85c3f68ae9110a)) (q (w 0x15fc257881f094a 0x156424e888f0af2 0x216c295889f0782 0x1c0e24e889e8a57) (w 0x201a3ccc5851a31 0x207c1e0852b126e 0x223c2bb857910d6 0x228a295c89f0e06))) (q (q (w 0xdb2295c52b0bba 0x2122381cc4f074a 0x7444ff489f8a56 0x38c018862b039e) (w 0xf1445682f9158e 0x18ae1ff870283a3 0x38c0e8856b0061 0x2b1c45682f90c56)) (q (w 0x37da018c23f078a 0x254018856d12a2 0x227c67c4031847e 0x18ae24e884883a3) (w 0xb4267810d0299 0x11642c2852917a6 0x16045e08f20805b 0x70c08d8aea821b)))) (q (q (q (w 0x9fe13f876a829b 0x20a22cc37310b5 0x1c0e21f84450826 0x18422a8925018d) (w 0x632063c095047e 0xeec13a419b8336 0x215c0e38e2284eb 0x216c4308ccf1026)) (q (w 0x328c2b9886e88ab 0x15d4411476b9152 0x2a92456c8a91946 0x1fcc406822900ea) (w 0x2f8a3ebc8610fae 0x22e64498e17135e 0x66e164819b0585 0x146440d88f10fd1))) (q (q (w 0x2b8c32d85ef1b1a 0x162c323870f0e2a 0x23d6265885691db 0x11566458d4908a9) (w 0x22e447688f507d6 0x31d45218d1d1916 0x23ee10b8241046a 0x208c0e38db11cd9)) (q (w 0x224c3f887d51992 0x2dda482cc8b1152 0x13c426884a711f6 0x3b3c0f748fb89f2) (w 0x1a4427884a708f6 0x13ec139824109fa 0xfac707845483df 0x23b473988f51b5a))))) (q (q (q (q (w 0x12942538d1d1172 0x322c0f78c751486 0x13c426888fb0392 0x24520f7c4f90d22) (w 0x1f3441888750366 0x2dda22ac88f0fd2 0x162c70b48fb846a 0x1a5c45f870f19c2)) (q (w 0x214a48ace730d26 0x217c3e288291876 0x16ec2978ac292a3 0x44a4aac5850b7a) (w 0x196c0d1496d8252 0x21342c589718e1e 0x39cc6498c6d135f 0x130c0a8896d1bee))) (q (q (w 0x13e427884d10a5e 0x54622985850ade 0x37dc6368e73135d 0x38c0b844c38ade) (w 0x130c2dd85b9099e 0x13c42688c9302a2 0x15bc74982d309f2 0x54627d84530b0a)) (q (w 0x1c0c06680cb03d9 0x15f465a824102a2 0x13c4252847b16ee 0x129c0f7869109f6) (w 0x1b3440840cb91f6 0x210441f87c3104e 0x186441541519092 0x5c643788670fc6)))) (q (q (q (w 0x21d441686190fc9 0xd0c0b8840510fa 0x1f244d1886283db 0x2962169c817105a) (w 0x1874393847b8366 0x1dd43cd83f28987 0x130c41888390f82 0x37c440744c398da)) (q (w 0x31b473084c31046 0x20520f6c1ed05a6 0x540f6817182e2 0x6b45f089150702) (w 0x6b66378e731926 0x3a1c0d68afb0705 0x338c61d41ad83aa 0x228443c87d1106a))) (q (q (w 0x1f74111880e83db 0x2132169c7270f82 0x6cc2528c9314b2 0x1eea261c2d303da) (w 0x1fc43f2828d1876 0x204441384c30c33 0x30ea261c2d3094a 0xa3465e461d851a)) (q (w 0x224c43e87d51c2e 0x1866169861908f6 0x13440d682950985 0x7240e081ef09e2) (w 0x35520d6c4f90196 0x1fc1e280c9019a 0x2fa064c2450d22 0x16146aa80cd116e))))))) (q (q (q (q (q (q (w 0x324122869100fe 0x7bc0d684a500c2 0x129c06581cd0392 0x1f44771881e8193) (w 0x6b642681f70ba2 0x11041f182630b25 0x25c442681ad0806 0xec41e38083104e)) (q (w 0x6b67438c6d1d26 0x73643585d102e1 0x11441384031cc9 0x3a4c74381ad094a) (w 0x130e732882683ef 0x14bc2dc8403094a 0x3a1c0fb80ed0546 0x3a9c716895502f6))) (q (q (w 0x32c0e480c9094e 0x13c426881ef0b0a 0x32634884fb09f2 0x3b42dc852f0545) (w 0x2abc1de81ad0872 0x13ec27c84f109a2 0x25542c28ea70d22 0x39ac18d40cb8192)) (q (w 0x34c0d084cf0182 0x103c56184150b6e 0x129403080450e06 0x3a4c06580f70796) (w 0x1a4427d84f108a6 0x32e4aa85851d4e 0x16145b582a117a9 0x32e4aa80cb02f7)))) (q (q (q (w 0x20441c780890f85 0x2c7c41541ad98da 0x16420f7c86b10c6 0x268441341f7994e) (w 0x1b361bd88dc8b23 0x1a5c2f78e351c6d 0x2d44136870f0e2a 0x129442688270ff2)) (q (w 0x39cc06484d103de 0x13c427c872b1926 0x3120f7c0cb0bd2 0x27bc3b48073010e) (w 0x1844c8870f0d46 0x259407282b6818b 0x89438a80730bde 0x162c13681670366))) (q (q (w 0x59e3ff87e510a6 0x59c06285771509 0x271c6498e73104e 0x8fc2528aad107e) (w 0x1cac2f48df903de 0x32c06484f109a2 0x9b44e040c589f2 0x1f7c3fc81b3044a)) (q (w 0x1c4438a869b0bde 0x209c4208aad1322 0x65a0b3cc93138e 0x59c5e9829900ca) (w 0x13c426883cf047e 0x32427e84fb09f2 0x2c5c06280cb0b0a 0x15ba062c4a50b0a))))) (q (q (q (q (w 0x292c1a8837b0096 0x2f4c55f8c0b0f6a 0x14b4748404b8b0a 0x16145e985b90b7a) (w 0x7be6d0885e82cf 0x302c05080091495 0xb1c068829d1c96 0x9240b38065147a)) (q (w 0xf3c2c28bd301ea 0x31b44b881f68143 0x2846498b5b0dc6 0x13c426884531ce6) (w 0x32427e869109f2 0x28625280c50196 0x7b441386191021 0xf1414a85111926))) (q (q (w 0x13c426884a50142 0x31427c80cb0192 0x7b652d83a68143 0x1fe43ef81171b79) (w 0x1ddc4088e0719d6 0x1c3c388864f0d36 0x271c25288271322 0xdcc414411795f2)) (q (w 0x2d6c08b86e283ef 0x164a08bcbed1926 0x213441f81ad1472 0x12c7438d1104ba) (w 0xa5403282490806 0x45c5e9857f02ce 0x13c42688453094a 0x39cc2c280c909fa)))) (q (q (q (w 0x28406284f90196 0x1c2428c827c8097 0x32e42c688ed0996 0x22e46538a431916) (w 0x322c6da8c751a3a 0x32402580a198ea 0x31626884f109f2 0x32e0e1821b1c49)) (q (w 0x349208bcc8b1a49 0x92416180d1003e 0x32434884f901ea 0xa2c062804b1916) (w 0x7e27884a500c2 0x45c2228b430881 0x194029804f0106 0x11141a5843e81eb))) (q (q (w 0xb1c2be8d25027e 0x322c36080cd01ea 0x1f5c4a18cda819b 0x332207acc8b120a) (w 0xb84454411784ae 0x100c1f180f5022e 0x14c0418045088a 0x28f4162857d00ca)) (q (w 0x322c0668d2501f2 0x13e427884d10516 0x32427e869109f6 0x7c25280c50096) (w 0x1aec2158e76803f 0x19638487130bc2 0x31dc64580c90151 0x31602584f909e2)))))) (q (q (q (q (q (w 0x208c3f88db10195 0x322c454880b1126 0x2bd44dd87fa8197 0x3360658c8b001e) (w 0x86c2c58a65119d 0x209443083eb0386 0x33444a880d0fe6 0x271a065cc8b0196)) (q (w 0x445f940cd8b86 0xb9c205840310de 0x1b4c38e84890b5e 0x4e4467865d0cb6) (w 0x1fc46d881c30436 0xb84454880b1046 0x31421280cb03e6 0x13e406484f109a2))) (q (q (w 0x129400f804b1916 0x3160258aa8803f 0x13c40628c4d1089 0x8ec0cb40cb894a) (w 0x26842a287f70356 0x191c388828b0d36 0x1fec1f58b830ae2 0x201c4018af50fb2)) (q (w 0x13ec27884d10196 0x31400f84f90192 0x12c06484f11912 0x1d44c340cb89f2) (w 0x170c40387d110b6 0xec451e825d109a 0x367407c823b094a 0x32c63b8c750e56)))) (q (q (q (w 0x1a4427c84f109a2 0x7c02580c909fa 0x30d45b4401f818a 0x129c00f404b9942) (w 0x20fc2bb8844818b 0xa940d489e08197 0x129418940f58bbe 0xf8c072843e81f3)) (q (w 0x263c1c080b110f6 0x77432985ed0a82 0x89c03a825f038a 0x62c11487ee8163) (w 0x256414c88a5174e 0x2c603a80b1106e 0x49401b847d061d 0x96c1b181690226))) (q (q (w 0x16f4145820b18fe 0x97c0ee864b0c0a 0x332c5a68837044e 0x1d40e280b11096) (w 0x15a43e9885d1012 0x21c2b6856506de 0x2eec07c83a300e2 0x1c61cb8df7012a)) (q (w 0x1f4a058c4cd13c9 0x32bc1d684bb0786 0x20dc13a82ef10f6 0x217440484b50227) (w 0x7ac141836b01f2 0xde41bb8d9b01a2 0x83c63f82990516 0x8446fb814518c2))))) (q (q (q (q (w 0x12d208bc56d00e2 0x44c4044125940e 0x40c1fd836b10ba 0xbbc1d683c3003a) (w 0x79c07c812504ea 0xddc6cd8565022e 0x318463f82990516 0xde41088df7028a)) (q (w 0x15b4038820f0542 0x97c0e28902803b 0x202441b887b0fa6 0x9d425a410390ba) (w 0x182089cdf711b6 0x40c05f80c30786 0x3e404281130202 0xa841bc82990282))) (q (q (w 0x8441078c7f003a 0x766fb856d00e2 0x2fe17783c30759 0x18409289611249) (w 0x318400e8649017e 0x5046cd829918fe 0x1c4108820f028a 0x15b41bc8df706ee)) (q (w 0xa1c577401d8aca 0x16040f3807f0a06 0x33740948c31096a 0x8a038c1c908ae) (w 0xf14038814f000e 0x31841d480bf15ce 0xa8414f8ae503f2 0x3acc04a8bb90532)))) (q (q (q (w 0x1102003c1c9003a 0xf4c76e82870d82 0x129c0e4812d03ce 0xd245be8d871802) (w 0x17ac1d483af15ce 0x1445dd81c9003a 0x30dc0a74071800e 0x1c45c5820b025a)) (q (w 0x1c5dd81c9003a 0x4b40a7407180a6 0xbbc62284971422 0x2eec0e4805300e2) (w 0xc1074071800e 0x72409681431716 0x2fe15081f88007 0x16fa07cc22b120d))) (q (q (w 0x2fc10780991792 0x2f6a038c1c900e2 0xb7c18782d50946 0x8c6a789371096) (w 0xffc01b839b074a 0x105c0fc8003041e 0x74038840f0832 0xe0038bbb0392)) (q (w 0x1e42b8dbb1469 0x26a00ec0090139 0x2c04240098012 0x1b603680228017) (w 0x8a037c06f0045 0x37dc0194023812e 0x1c60e481728067 0x233a042c5d10e51)))))))) (q (q (q (q (q (q (q (w 0x15e476440978af2 0x2761bb81ec8137 0x11d205fc57116b1 0x3b846d541018b96) (w 0x44e2ba86da8207 0x55208bcd5b1c21 0x145c2d54125844a 0x4fe2e9855a825b)) (q (w 0x38da0a0c5751361 0x3c4476c4143995a 0x5562e68ac0828b 0x6b20b9c5d50bc5) (w 0x764546418b8712 0x6ae2d08c18832f 0x33a20d6c5d31be1 0x259c09741ed854e))) (q (q (w 0x73615381cc825f 0x1a320f9c5cb0e2d 0xc406341f98baa 0x95e2e289d0818f) (w 0x3a6a12dc58917f1 0x3c44024427d8a22 0xa1e2c485948093 0x374215bc5111bb9)) (q (w 0x2d41c042c58af2 0xb7e2c085ba816b 0x1c241c0859310bd 0x2b0c2de42e18d26) (w 0xa6411b82c08627 0x62462a8e94846f 0x22d20c4ce9d0c06 0x4e40a0434b8be2)))) (q (q (q (w 0xdae11281c30522 0xc1a1bbc3cd0e9d 0x10141f585cf014a 0x1a5c16c837e814b) (w 0xdcc2e480bf0e3a 0xdaa05fc40707ca 0x25521b5c5190b96 0xf14063417b82f6)) (q (w 0x25c2ae89b6818f 0xe8e06f801c86f3 0x7240a4820d11fa 0xd4477243c3846a) (w 0x2d2c14c8f2087a7 0x2b0c2df43ff859e 0x11d60348b7c88af 0x11f626f84d70509))) (q (q (w 0x11f444184ed1c35 0x122617b8c5e88fb 0x1d443bf89111105 0x1d405a44978f52) (w 0x128e2b38b44816b 0x1242104c56b0411 0x1174011820b08b6 0x13ac26e88828417)) (q (w 0x2b45d7445b88fa 0x25a056c5790386 0x1b4c45f89b70b46 0x46c0ed86510c96) (w 0x1044545447d8386 0x180433d817c8823 0x2c741ab8e7082fb 0x154459d4357971a))))) (q (q (q (q (w 0x26240a785bf003a 0x1e9c1ab8567041a 0x126411d8dff0532 0x1eb43ac88b286af) (w 0x3c8c00744b58f06 0x36ca25dc5a10fee 0x317226ec5a11542 0x15cc38787e30d8e)) (q (w 0x137e270800f175a 0x1cac278c3c70ff1 0xacc28684da89f3 0x329c14781b3055e) (w 0x1c542f784f90976 0x137c3ec87950ee2 0xace21281d109ba 0xacc3fd8601005d))) (q (q (w 0x1e543fe85730152 0x137426f87390ee2 0xbe0e885a10ed6 0x329c3fb85111439) (w 0x2fdc3ec80310e56 0x1c542f788070b42 0x4410b89128567 0x2a4212849d0afe)) (q (w 0x2fb43fa85750526 0x1c2c2d08bf70566 0xf043fc42b39012 0x1c1a159c2b31012) (w 0x1ce41598b13097a 0x200440387950ee2 0x326c23d87f48567 0x201c14d829f0fee)))) (q (q (q (w 0x12ee24e87f888f7 0x11460a824700c5 0x1162bf84b11c3e 0x12bc25ecbe902d9) (w 0x25540278053008a 0x149c40387f517da 0x13c42df85331006 0x3ad44cd881489b7)) (q (w 0xef41e3883e89bb 0xc4e5b6831289bf 0x2112278c1391e25 0x3c4442444f9878e) (w 0x16045a744fb878e 0x140e27c84fd8626 0x84c23c8e6f00dd 0x1b3418e857d041a))) (q (q (w 0x2e5c4ec82811432 0x16742cc81bf0a72 0x113469a406f8b02 0x6fe5f687f90d5a) (w 0x1a840df891d0985 0x974037818b107a 0x10e40ce81a70b3a 0x100c56184130866)) (q (w 0xec42c082df0b7a 0xef474383c70796 0x15dc27e84fb12aa 0xf1c42684df0a06) (w 0x209c2e88b1480df 0xe3c00386a10e16 0x7a42018cfd04ba 0x14c0d38ce50b7e)))))) (q (q (q (q (q (w 0x41c175814f1806 0x24c40438b8b02be 0xec45cb82350392 0xef474383c70796) (w 0x162427d853912aa 0x137c2bb848100de 0x6fe6cf8b26833b 0x84e2bb86a1108e)) (q (w 0x129c134897d1085 0x32640e387df0db2 0x1e7441e881107d6 0x13540df86cf0e82) (w 0x16fc2898847089a 0x84c594818b0806 0xec42408577033a 0xef474383c70796))) (q (q (w 0x1bc27d84df12aa 0x22409e83908317 0x115a09ec79d1652 0x39745cb819d891a) (w 0x21143e1813d1022 0x3a1c1e383cb0762 0x4f60c584df077a 0x2d4a0dfc4951085)) (q (w 0x9042c9807304ba 0x20f441383eb0bb6 0x13546d386650626 0xec41e38955108e) (w 0x1bc09e86a10e16 0x62c1e3884509f6 0x62e0c584f8827b 0x24c41e1849500d1)))) (q (q (q (w 0x127c2b38811046a 0xf2c1de818b0626 0x137c09e857b078e 0x1fac11489a8827b) (w 0x62e42c87cf100a 0x159c1068c2f0339 0x26a43e1419d8626 0x672109c7f9107a)) (q (w 0x26a43dd419d8afa 0x1fd21c8c7d90fc2 0x10ce6d287bd0446 0x67424f82130fbe) (w 0x1bc1e383cb0762 0x181c170419d827a 0x113426a83eb00ea 0x99c423883d0f86))) (q (q (w 0x1fe42bb8589038a 0x1bc09e819d108a 0xf1c1e583b109f6 0x137c4aa83bd1d0e) (w 0x21242e886ec80df 0x1934102413d908e 0x1e743a087c30112 0x71c037828b0cb2)) (q (w 0xf2c1e38c6d1022 0x20440e386ad077a 0xf1c7438c6d0892 0x6761e38845077a) (w 0x2042102c2230fbd 0x67442142e19ae2 0x360c413419d878e 0x1ab422688468873))))) (q (q (q (q (w 0x213223cc1c718da 0x129c3ef88f101aa 0x196c18086711092 0x1f0c41384391586) (w 0x3142298ea71906 0xf1c1e584790b0a 0x67403783bd1d0e 0x174449740d5967e)) (q (w 0x354408443987d6 0x88c3e140d5878e 0x129c3ef81c716ba 0x67406a86591022) (w 0xa2c1de83c70796 0x1e7445940d580de 0x3a1c2bb8b290e82 0x209a0cec6a1108a))) (q (q (w 0x213423cc70b1b4e 0x12b40ce87191092 0x13545cc419d894e 0x13ee2e887df108e) (w 0x1f343f4822b1589 0x98c42485d109f6 0x13ee33786e9104e 0x1c2c41382630279)) (q (w 0x22ba09ec84d09f6 0x98c5db8593022a 0x209c1f58b490ff2 0x269442288430fbe) (w 0x15f4426883d08b6 0xec40ce813d0942 0xa2c1de83c70796 0x1bc06a817b0532)))) (q (q (q (w 0x11340e28de4827b 0x1f0c41388470ff2 0x3b5441e84f90aee 0xef474383c70796) (w 0x3c442c0817b0532 0x67603780d5027a 0x71412f82270d01 0x13e63e188270ff2)) (q (w 0x84140883d07c6 0x3c440ce84a7047a 0xa7c561813d0b02 0xf2c06a829902f6) (w 0xf1c41f806f078e 0x35624a8021877a 0x4f61e383cb0f85 0x291a0cec57b11a1))) (q (q (w 0x1f9c4bd8e1907d2 0x1e4c42a87a90efe 0x2bdc225866505e2 0x211c461819d0cb2) (w 0x8743ec43e9907e 0x4f440883e90446 0xf1c1e583b1093e 0x1bc14583bd1d0e)) (q (w 0x3545f680211782 0x1444109884c87d3 0x302c29889e5093e 0xa6414f82a11586) (w 0xf1c1e583b107d2 0x2de21f4c02100de 0x1bec324806d1866 0x19bc56244fb8ade))))))) (q (q (q (q (q (w 0x21242e884790fbe 0xcac38c884d04c6 0x126424f80d505a6 0x1bc14580211782) (w 0xef41e583c71d0e 0x11e60e388c28657 0x1c3c42684391091 0x209c41e8e850d2e)) (q (w 0x7241e186fb00e6 0xf2c1d8832b046a 0xf1c24f80d5077a 0xcae01083e90932) (w 0x45427ece2f1085 0xfac2c9825d03ce 0x159c12084990e32 0x2b0c14e8c0b1192))) (q (q (w 0x234c037832b0536 0x3a1434b870f0d32 0x845e083c707d2 0xf1c42680d50762) (w 0x1c3c36384fc8a07 0x11041f1884d0b26 0xaec139811506c2 0x1cc0f481eb04ba)) (q (w 0x1c641e383cb0a06 0x90406a8bc10932 0x302c464856707d2 0xcac14d8ac3053a) (w 0x67215dc02100de 0x215422581c70446 0x21643e288130fc2 0x137c19582990576)))) (q (q (q (w 0xa2c1de8e870796 0x8424f8bc100de 0x8140ce42bb81aa 0xcae2258846840b) (w 0x20fc40881c7040a 0x127c74383c7027a 0x1bc14580211782 0x8d4776413d877a)) (q (w 0xfa424c806f053e 0x8615d80d50042 0x354010813d1085 0x140429a4021878e) (w 0x27944bf8ebd093a 0x307c7888e2d1586 0xe0c49b85811d26 0x100c3a9406f8042))) (q (q (w 0x6a474789e501ab 0x8449b838300de 0x38b442a8f090b02 0x309c06a85bc827b) (w 0x16047848855027a 0x8449b8e2d0706 0x12ac478888481ab 0x360c32d88430ce2)) (q (w 0xe0c417840f10ca 0x24dc40c8e2d0f96 0x842bf82430fce 0x151209ec0d51112) (w 0x293c2e888f10ce6 0x384a102c7e7105e 0x126444089a51d6e 0x16fc2898205110a))))) (q (q (w 0xe0c4aa845b027a 0x90c3f389371032 0x35444480210afe 0x8162558842827b) (w 0x360c4bf840f10c9 0x19c4440865b093a 0x327c13188f114c6 0x24dc40c8e2d0f96)) (w 0x4f42bf82430fce 0x20bc10288850ba2 0x35444480210706 0x9ece3101ab))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224855228514308),(1,77077470577593456098975911),(2,631424986238126017978182123670),(3,76171182126845788119433300),(4,819744752983539863),(5,107214464581781),(7,8855193830495250989109),(8,9187446938639141339232),(13,163834346430501),(14,963859941059395735),(15,9187546031027096690856),(16,140204444491993),(17,968380584794800279),(22,631424684338825108086054199478),(23,41875732781496294787136772325757681791),(24,1121523315238166681),(25,9187478466035623321762),(26,17717067785),(27,11275534473),(28,125357748953282),(31,188421),(32,572025879736934501),(34,41377089716631718090060453455746105502),(36,76473745627646372349378728),(37,945862966101816062488135827553),(38,77077839584549566758051999),(42,67708000228597907930349720),(43,15906611389),(48,13423149193),(49,864779649745649816),(50,518632535044724214396188570652515240706080),(51,1080994217730908366),(52,564556275180358766082416378007),(53,106664641708181),(54,116011497177237),(55,631425893781140058624128098478),(56,846777347407585433),(59,151736094490645),(60,151738241974293),(61,767580859511702828277870084118),(62,873797844385112213),(64,626473226929584262766285521048),(65,1080978823360118984),(66,37783101282017120721739817),(69,152835740336151),(70,152837887819799),(71,3121493),(72,873798943896707223),(73,855784546662342809),(75,93695551328666912121307177),(77,32644797613771822801002537),(78,9408812373322172489902),(79,963870386419859607),(80,5152356033651359663284003955605612),(82,2535593388461611236051994324672537),(84,9371954894728305049718),(85,139104127590556),(86,255045269911684715733108301849),(87,12618036870511172706374),(88,5172640914601323041108598004629656),(89,2393557092255555536843496365391880),(90,1866199586675567091001206031720456),(94,101716101177481),(95,314470925933374899177315295317),(98,1121526615115612389),(99,616561847343018573319527268505),(100,9187546031027096690869),(101,126458200129655),(102,131950053417085),(106,9408960999258513121380),(116,3925105398290566260357606470201452433378574340),(117,158339942842401),(122,76775460483633527330955422),(124,89464679908399735604805657),(125,108203214796076295267680260),(126,864788446912544936),(127,1008894837821505688),(128,314472437459611322733218480169),(129,68915929883496310778380439),(130,77078245349856147724796056),(134,9408979017505716224192),(136,109963377631351),(137,4722938493904699932727),(139,11364203261286811893856),(143,35667296630268925854646322),(144,1315106069726691365),(146,37783101241484724075405353),(149,61662153604879651886669980),(150,38387564218865824484016169),(151,5050914271747132946340362386317480),(152,4746559270637436962859685580898359),(153,1026915284316102818),(154,841859678613286416544938213429),(157,459389154841640964),(158,51180450468731248920491713496106172476),(159,309516143314092372867261571137),(160,316951037510393065033488023590),(161,792354168956826382205434101820),(162,631425893781167082972886253758),(163,1967621538214139726164242402148377),(165,8523251547150365376687),(166,292186493995163040600390279209),(167,1035923583082487970),(168,326708294968913791801607193510714001784914),(170,314472436869256960633098338369),(172,89464237186548563846676488),(174,1333096278779002897),(177,1130507972356939926),(178,616561847601340544345871655065),(179,140203504943297),(182,4746529556447687467993549469286450),(183,4612194980714980483113),(184,5111736737222907940615625984843862),(185,792332405635386348857050251317),(187,1866199586675567109017255218135060),(188,114859537995197537136820269),(189,140203504967863),(190,378343605015805958),(192,4021732515176540848132),(193,4739379323264049196163527767257113248116293636),(195,11678343333),(196,9408979019155319382241),(197,70728802032010650830323800),(198,1080961229026295973),(202,1067478467288015010),(203,102762421355451116639920199),(204,1080961228892078247),(205,72542670466868098660343968),(206,242662544862056434120058617881),(207,75264487744119320431894681),(209,93700237423233158239027318),(210,1035932928931324066),(213,7748474749334114081770793033711710),(214,309520676712115436784521322548),(215,111225898334040836928806953),(216,500952138893870514108423076633825325359110),(218,557139516568416716589156761752),(219,504438345926279174),(222,1035941177416278210),(223,136904701444196),(230,5111761500860208583418883684876353),(232,8855247895681079173232),(233,139103993299137),(236,1531272257656758277),(239,1042383296179572205836602613801),(246,762639979170302874848474865714),(247,1135039062526140500),(249,3894673292463169313151045559918633),(250,1445711010085642281),(251,12885581888),(252,911184321403635589789181026369),(253,26598581893041405328302085),(254,11806492703664235782176),(255,1080987064529313876),(258,136905372762212),(259,41376785460676693160916335852420235416),(260,8781690619464139595955),(261,71939609631215274062962839),(265,7379508360988020375608),(278,1396185707231764502),(279,5152348603290967173475381256396885),(280,824258248953856148),(283,9408708775686329204905),(284,8302003213204337139860),(296,107900798860221101862543421),(297,96718234970215894411976729),(298,4868335444997432232774293924331672),(299,39881586526885536756258608958661181532),(300,4722938488406671867926),(301,326708958933696293929885410382732619137116),(304,14499483151245609402372),(309,11693429349791743298666908425190794248426285481988),(313,112163139592373),(314,1013428127551529110),(318,4624919286004475925474674144460864),(319,626466575439337518188859728020),(320,626473226597619456474856554676),(321,138551351550132),(322,125351037075500),(323,326709956828496401246558414444677229412388),(324,29688424751120),(330,140203504885953),(340,107603696131604037837029412),(341,1711438235534368828),(345,41875550210095370715893903061385453620),(347,4665518774182414040760489215819874),(348,7121303499498463723668),(351,4868335444997432232774293454528663),(354,8539149487198449816577431746772996),(357,1035941177416278213),(358,76473745627645272904966325),(359,140203505017047),(360,8449631221636073586838),(361,864791195288797241),(364,69953219741081391158752009323734016069),(365,1711436585461653569),(366,178127595208773),(367,140204713033918),(368,15385485377462717923410),(369,963883583378350274),(370,125358017388738),(372,21878194247),(373,75264118597542821405933727),(374,7261667193777535575138099901792354),(376,3416373),(381,1035945575865442498),(382,125359158239426),(383,42207857119899338311748831525655207988),(384,140203907703006),(387,1711436585461653601),(388,1013431976714641605),(393,1148555359436939454),(395,67706635115487758793293976),(404,106390194929471083827011653),(405,128656283050083),(410,579423644872968871941230829630),(411,75566645434563580237725866),(412,1013428677173092512),(413,76775645018611214795669588),(415,5111761489374232642386802957320276),(416,76473782480591128341561539),(417,1008923976489754678),(419,4686036009553142390849),(421,38690238400130850434228265),(423,136903694753961),(427,5172631015916785814486313908633752),(431,184724396580940),(435,8855301946573256122422),(437,38387564200831634094071849),(438,1040435979809480854),(443,136902688120985),(444,886458763938100011655152197673),(445,14363025571),(449,136903694753973),(451,12544348973408136634373),(453,292188005373811998570121150505),(456,54407860673282948014211112),(460,1004422027338637506),(462,72541747854908548337639477),(465,963875334557728919),(481,75264155630643657657573528),(488,614086269754247217547809718429),(489,1008928926440448191),(490,16710942727),(493,136905372532838),(494,4169446101348187021353),(495,13355938164705535475807),(505,11419297439439137981550704385905572480018787909636),(509,16913268957),(510,123160135041197),(511,9408965506706834194615),(512,8855193830495250473013),(516,945858734049718605652673159230),(520,8302007728900404600991),(525,139653010940118),(527,1126024165750907043),(528,76473782543654718807646365),(531,3023205),(537,819754098428944425),(540,1711436585461522497),(542,75868397206561829718458527),(551,316946806270227100554290962473),(552,75566313280557171493740712),(554,39881505382411488309294211318437298278),(555,1148548761964232878),(556,16107044947),(557,128658162294893),(558,1071983718196240547),(561,619040750289666803339458134178),(567,9187451436740068704261),(568,881445952768804535246619017222),(569,1144042955796766823),(570,4665518765115138356766541893353624),(571,864791196094103609),(572,11437373172956122243097),(573,42374010616896572975531955840222658601),(574,21436377553097609298283421378546147369),(578,886435798775245876927977603158),(579,1612353544697692167),(580,1040449724778733747),(583,5132068672287809294932465111531700),(587,1053967665519763556),(593,9261233903387966488735),(602,1917034),(605,136904701280308),(606,579410346246055599118494367794),(609,64684910911803338882007122),(612,1071986469458493610),(613,1135033556780425301),(614,591803349047092354351751217304),(620,881451090851111854958090256390),(621,42374193250204170897441293880964538420),(622,529893347108381325733382471721),(626,13134590743870720876589),(632,292184982727135990931844948009),(633,76473782548160517928403114),(634,132507057873052),(635,3416427),(636,60453375341187265188257877),(637,5071166969881929764687240672592024),(642,3121521),(644,1139548160853287093),(645,9408960997608574836929),(648,864790095777169465),(653,38690312182604646297616434),(654,4649079464414406639622),(661,131954885189744),(667,1144046262788341919),(669,631425893449125688546602524853),(670,69122472503842501682720688015981985828),(687,567621563939461498816280772805306570416210),(688,1945619916787433522),(707,4722929492202600701972),(712,911184322289146860971051810857),(726,4624840050586488097396613553307732),(747,15532689993650122932274),(748,26105397252),(749,1531292598688981012),(750,1080974420011311216),(751,139651869835455),(752,3383679),(754,27447656454),(755,14093889002891899494455),(757,1148524020133961878),(759,3547457),(761,1193495685647958020),(762,111527576260495101869236249),(763,1769956437951381508),(764,1783467236833492996),(765,38388006967746290788991021),(766,1823999633479827460),(767,1909591119768469554),(768,26105479174),(769,1148557009039925420),(771,1860051523867394098),(772,1896080320886358066),(773,1612358492768493638),(775,3252501),(776,93090424349585941761245209),(778,37783101309058509292609577),(779,56826890376897711427547095607728537606),(781,139104396091548),(782,4612122903329129291801),(783,13208400238163696074790),(784,35666927609799265789337638),(785,58490575604183887243813445537062649942),(786,1715923141249351754),(788,1544799549951459378),(789,136905305677936),(791,16644022365),(792,29622150964808873643794457),(793,13208400242012121243718),(795,29319587324378007657021465),(796,3449129),(797,13208440776058035019846),(798,3547433),(799,855785096552505507),(800,136903627645081),(802,1927605518277951538),(804,950360688592978072),(806,2617376772),(807,3449141),(810,3547445),(811,2924855),(813,3449143),(816,3547447),(817,106390194929471083827011616),(818,3416405),(819,3416379),(820,571692156758394550364021927334929477189636),(821,14020088508101866037301),(825,3023169),(827,140204713017564),(828,3383643),(834,2711877),(835,3219787),(836,1121528813400031321),(837,139101912670389),(842,2596388618048186522742979423543321),(843,3449173),(845,3481969),(847,38386789365533939371253785),(849,3449175),(850,2231320101671927499779700504526852),(851,3514711),(853,3416411),(854,1878065922376876082),(856,37782916796574081288208404),(860,2596428236360868531541610613571616),(861,3514721),(862,1720444884563533889),(866,3416421),(867,3449189),(868,626473226597619456475124990132),(872,41875550215051060324734101859911852156),(873,3481959),(879,3481963),(882,11437801045707048001543),(887,792320314347832161333032591385),(889,76776087785532471916036120),(890,96718788228420168441004073),(891,28320028851144482215976755106455488635810074787860),(892,1135043461244551277),(893,68915560935102388437794964),(894,9187505471133934075928),(895,39881505278420898231741818352213729336),(896,9187311813598091051032),(898,594280134270285107464508178488),(901,3416445),(902,767591741024680021946532659262),(908,1135039063198040173),(914,3137889),(917,136903694753975),(918,6288101632304772448849593203687446),(919,28412966877251568434323481),(920,1245208),(921,2064508),(923,69953016815458855882245368082138791942),(926,136904567160896),(929,106390194929471083827077152),(931,136904701673572),(933,136904499314788),(939,1387212592837468196),(942,240188780772717486579110027289),(943,4868342863569395961194894391255092),(944,14056950462804281188405),(946,316951037030890314055996055577),(947,477423346976653316),(948,12618104424505583263766),(964,8634112177563251892320),(969,5608206545964795052037),(972,5172631014103618509052995293323432),(977,846827762516191716340669808752),(979,631424684154186520116147323030),(984,30528513202539431114964998),(986,1076483471210889374),(1080,76776087785532471916544086),(1087,594279229125663114352330793119),(1103,16107102320),(1109,1387139475112869893),(1110,628949711138865810766849638524),(1112,26306805766),(1113,1073790980),(1117,139104127639708),(1118,432390099548897286),(1119,3383607),(1120,342297762009759748),(1122,195729781497861),(1123,616565474637103347060052426914),(1124,1148555359436914895),(1125,26373832708),(1126,37222724763337182764857828372394950711),(1129,3481957),(1130,767599597861852811832670355478),(1131,2941239),(1132,2393596712382105876910734964047910),(1135,139104999809227),(1136,849262534061870622733127458841),(1137,14020097521898660306997),(1138,1543634948),(1139,3383659),(1140,13355951676603929239594),(1141,7768479826514356864339480251113497),(1143,8302034753246343717017),(1145,3383655),(1146,138553900974173),(1147,2089330851116078446908755725811737),(1148,1387177408465379364),(1150,1121496924677259414),(1151,628948803854353914822043017369),(1152,11806488226453558566953),(1156,316951037805770681834470621252),(1157,9335137999114458112153),(1158,139101912703165),(1159,9408960997608574828694),(1163,4503229787092939477388713295364146),(1164,14093889002891899494462),(1165,4868347826210328264186060835045488),(1167,12987079853770187407440),(1168,115759370166594098288066592),(1169,4686036009553343774785),(1170,616561847342982539574571638920),(1171,3137917),(1172,136903694557337),(1173,1148555360108077246),(1174,3481897),(1175,1711438235534327873),(1176,1121500773102297238),(1177,2941285),(1178,136903627571353),(1179,136903694672053),(1180,136903627546777),(1181,1130525566757953686),(1182,1572928),(1183,136903694655641),(1184,107901315405083962883424318),(1186,16711876665),(1187,12581255988849125736542),(1188,3383639),(1189,103367511432038939215175750),(1190,14093889002891697987639),(1191,13134568225872584024105),(1192,76170591641841356862111800),(1193,4169401054355387367428),(1194,140203504967870),(1195,77077802691061419875950755),(1197,136903627448473),(1198,136903761068118),(1199,140203773485214),(1201,1139548158504296642),(1203,1121520016703365301),(1204,139103993299125),(1205,7121298996998348021926),(1207,3984951637364059840553),(1209,3947941025936226435076),(1210,7017978670445036369236735538806788),(1211,93696436785893249061896230),(1212,102762273749971679968665625),(1215,4868335444997432232774293924602008),(1216,1121499673590669476),(1217,1607853793696514108),(1218,1396172513696210985),(1220,38219828386053713248289521487857385624),(1221,4685869359322553049113),(1222,4036905850507438137919433958737858243126673412),(1223,1531277205324603417),(1224,1711438235534458977),(1225,12544200349672563974164),(1226,115457138711701987275923550),(1227,869295345141883030),(1228,1080995314088116392),(1229,34156102471260893316792361),(1230,1711436585461710945),(1231,11364045560524539576356),(1232,111225898279995991998865449),(1234,128658297356387),(1235,4624919286004549640364786031722578),(1236,4612082381927599218713),(1237,3449191),(1238,5050773132073072322058140546588775),(1241,1126029113553232035),(1242,292187098531859824209815814185),(1243,13208364209366475661353),(1244,93090424309049696622772249),(1246,871548476862227120910439555097),(1247,140203706269907),(1249,1387141674337476644),(1250,2292177235513468507785855307759638),(1251,1966192),(1252,3121505),(1253,316950432568012046783952158752),(1254,14093889002893308837953),(1255,4686036009553142448193),(1257,115457138711701987275890782),(1258,1711438235534327861),(1259,8855400996625852317761),(1260,9187347847901326213280),(1261,1603372184301772898),(1262,14020102025498623565916),(1263,13134590746069744132137),(1265,14093889002893308969025),(1266,140204713033950),(1268,96718234970215894479085593),(1269,1148557009375518942),(1270,14093884494345543729217),(1271,1896138602788225044),(1272,1148555359705424094),(1274,6896266883173733652932181782749188),(1275,108505446021268330798006310),(1276,1720445434923302967),(1277,267426182052009765736313929769),(1278,84),(1280,1753174),(1281,9408965495710039859374),(1282,109964048179253),(1283,1148555360107946191),(1284,136904298733721),(1285,76471605598141849628164254),(1286,14020088499305169035317),(1287,114856808354493026693783644),(1289,12544348973408069525572),(1290,1144036913785069742),(1291,136903694672025),(1293,139103322218668),(1295,1080994218402152605),(1296,13355951675504417628234),(1297,126458199531639),(1298,139652339515511),(1299,115459500142646900101660766),(1301,13208440776058035019814),(1302,38690238422653799259308092),(1303,4746559271241899940233091287408694),(1304,7969898772228406386757),(1305,8191327264457543295155),(1307,125351238590548),(1309,1148555359034204350),(1310,72542670466868098928804000),(1311,68010268698602296349024441),(1312,1026943874704900191),(1313,139650863120447),(1314,1035950524204638402),(1315,22971546112217694292983812),(1316,828761849185181853),(1317,9224430507026988785826),(1318,111225898279995991529365581),(1319,8412580081106571526193),(1321,631425893781194104568569831592),(1322,14056689230934203318292),(1323,93090424327064095132295193),(1327,139653010866271),(1328,123159664648287),(1329,38689795655735291723309097),(1330,3121463),(1331,1121506270793695286),(1332,130870573657116822674391062),(1333,14020102025498623385677),(1334,2031632),(1335,248),(1336,5050916746115980415073934231617694),(1337,136354475982943),(1338,136904634572902),(1339,123159664386132),(1340,1008923976355536948),(1341,15385116038861423263794),(1342,477423346976342020),(1343,102762421323925919114084429),(1344,14020102025498623123501),(1345,136904701558870),(1346,16711983206),(1347,7768410495526366376346392127913988),(1348,22971951954095916298928132),(1350,55531981561860),(1351,450401748809465860),(1352,136904701181992),(1354,13208440772759499759657),(1355,1376296),(1356,1474612),(1357,139654687866982),(1358,562164749229097570219685738810010436157444),(1359,1121515618589417558),(1361,292184982727135989282577506345),(1363,136904567062580),(1365,2080894),(1368,8892199939423438495904),(1369,792320314938272089629398474777),(1370,1531277205526192148),(1371,4722938500501367087126),(1372,123158724812887),(1373,1139548160517734604),(1374,136904567341142),(1377,140202833862830),(1378,792320314938127972792055300137),(1380,126450682921004),(1381,125357748183139),(1382,103367511432038939215175702),(1383,16711999572),(1384,16710942804),(1385,136904701378624),(1386,102763306790157804699557913),(1387,136904701050904),(1388,76169410996177444190814264),(1389,1080987069294575745),(1390,1387139475112828969),(1391,69519876140323582667063352),(1392,123158725328985),(1393,8855473088856519991360),(1396,136903627563161),(1398,594279229125663114352330530967),(1400,6641512467009475346465),(1401,5132068629063434812796619536637977),(1404,1835104),(1406,35667481124734009493471282),(1407,762594035856640976868962516996),(1408,619041354937053067384743846050),(1409,16711983111),(1410,1878071421746978869),(1411,9408915964910835785879),(1412,139103993340085),(1413,2892097),(1414,129662016957052695708565536),(1415,4746653364356808875020817831280696),(1416,1148557009375469749),(1418,1711438235534270524),(1419,1148555359705292983),(1420,1139548159712133276),(1421,12617996332616766644249),(1422,1148555359906439351),(1424,309519165960727843709569638441),(1425,10921499411318416277521),(1426,3542139695506445697028),(1427,15385116041060580737074),(1429,139103993340097),(1430,4686036009554216190017),(1431,76775054497614274967363687),(1432,1657395039200722961),(1433,10921499343140977713159),(1434,14020102025496744173621),(1435,1540300897455366166),(1436,4868370108225447994097843769163928),(1438,8437737437063611909813829346918404),(1439,1884262),(1440,7121298997547902492832),(1443,1490998),(1444,3984960646212582023209),(1445,140203505017022),(1450,9334921801040624099485),(1451,13134644792563942072356),(1454,6288116494233228545185136960225321),(1455,8855491124149307170868),(1456,93696437024588977114882086),(1457,1148555359436677295),(1458,1148557008704118959),(1461,140203504623791),(1462,1148555359436652719),(1463,1062975419295498403),(1464,1026920782679015475),(1465,136901614280841),(1466,1008911878305325140),(1468,107212853936277),(1469,75566571647587285332476066),(1470,69520023853916902279889046),(1471,13355951676603929239626),(1472,38690238422648850785992772),(1474,5152356033649957404454437828468806),(1475,114852675792884724252024917),(1476,1603350194002108452),(1477,6789217068525211025559),(1478,1148555358832697527),(1479,12544673229832326889492),(1481,38386973733879541745991718),(1482,1026915284316119205),(1483,1121500773102297254),(1485,5152356033651359825436675049971732),(1486,39881586521953423672868207185013145641),(1488,1540284404713578521),(1489,6789217068525412442264),(1490,98966986522773),(1492,76775054497614274967363639),(1493,108505445994246182942326806),(1496,1126024166019317923),(1497,14020097521898660569180),(1498,11437512781245968597014),(1499,69520023853918551547347096),(1502,58657296976461166093204769937543594069),(1503,14094172730220193169518),(1504,140203505017057),(1505,37782141979267693183123481),(1506,14020097521897586565173),(1507,26307338246),(1509,4764860420),(1510,37783101322569308778758192),(1511,1148555358832746647),(1512,8855513644349823500479),(1513,1148555359705112751),(1515,140203504885967),(1516,9408879931715770310831),(1518,15033409629),(1519,1603340847884836932),(1522,316950433342838351573340012594),(1523,2596457946921848287664406050299954),(1524,12080275508),(1525,12987084341975980875856),(1526,12215287859),(1527,9187347847901124804659),(1528,314472437348890322047164989490),(1529,9187491980683735875782),(1530,58488628242769334619605638189766721540),(1531,76776087785532471916265524),(1533,492733384896091435342758600786),(1534,77078208519436540722208918),(1535,76171182108830290097987648),(1538,14020088508102268690485),(1539,105014904578210),(1540,75566645439072127398961324),(1541,13825851550),(1543,35667112162819391525134377),(1544,292183471348527576355487383602),(1545,77078245385897591812128950),(1546,72543851211628798138712224),(1547,8486511180289757937703),(1548,63475789125049799631424292673255555166),(1549,140204511314015),(1550,8744752085973725454484),(1551,1139548160517742773),(1553,140203706376414),(1555,1148557008301646014),(1556,136901614297225),(1557,2596309380213084979247301951619108),(1558,75264487744119317479096473),(1560,1031425481885638804),(1564,14056995507048771584048),(1565,4612122903329531953177),(1567,114856808327464831859794012),(1568,4612194985665668587561),(1572,1085497266528575663),(1576,9408807852129016660127),(1578,1148557009174143183),(1579,1148555360107741359),(1580,841868748213638504633485402194),(1581,115154907193718794717929513),(1582,13134617768217264169001),(1583,13020618931),(1585,15384998937023700680772),(1586,9224444023324234539178),(1587,1144052860461777025),(1588,67706635115487758793244823),(1590,126458199982199),(1591,123159664853081),(1592,1080987068757188733),(1593,139653413519479),(1594,1144052859924906113),(1595,1144052859925168257),(1599,1148531167496429731),(1600,126456052047991),(1601,9224435015574619676847),(1602,579425460032720854941640417380),(1603,105565330767935),(1605,139653413257335),(1606,8412580087704446599229),(1607,1144046261781397633),(1609,1135039062526656641),(1610,139654621479031),(1611,139654621610103),(1612,13208377722364716572713),(1613,8855301945473744478260),(1614,828762948898160788),(1615,113812339941558),(1616,1144052859253260407),(1618,114856808327471428929560668),(1619,105565196886077),(1620,4169446102448839516201),(1621,1135043461646909569),(1622,1080987068757188692),(1623,1117024664017174657),(1624,68010268680583499793031353),(1625,1148555358832681135),(1628,76775644793424633672941652),(1629,1080969472343269473),(1630,93998151876082978835996697),(1631,113262516879511),(1632,1135043460573167745),(1633,1080992568865448047),(1634,1026926280371372095),(1635,9297969753449839763493),(1638,6715371503096636547109),(1642,76776087785532471916281910),(1643,14020102025498623516725),(1649,1080969475899916351),(1651,93700237387198861648117847),(1653,1387207645035118597),(1654,6490846492924112932224395937218620),(1657,6937153601551189208745129422815314),(1658,1035933475935141951),(1659,594281947659014529408404734058),(1661,111225898334040836929314864),(1663,1053967670552961133),(1664,945858734049574443185530126430),(1665,1126024165751013559),(1666,927842140230459543),(1667,14020390286112351821916),(1670,5111761499046819854003538804736094),(1671,2393566998798442753975027784630297),(1672,123159665246297),(1674,1035933479626129471),(1676,5071218966085360156933259036893352),(1677,93095774639526633083830374),(1679,4746653357707716867150254787346492),(1681,6490846497155943596685954405285941),(1683,13134644789265272578089),(1684,9224457533572957855919),(1685,1414199006632255530),(1689,1040455773703495846),(1691,1085497267535339696),(1692,810740298682105893),(1693,1144050659827908737),(1694,1144050660901650561),(1695,900803494331211861),(1696,8855464099249585627236),(1697,4746648405947485938652860352675924),(1698,628944270603787700557157744753),(1699,8634085138374375383146),(1701,136354878374007),(1705,15680263949538737053734),(1707,13134644785966536630349),(1708,1148550411030372527),(1709,123157382692915),(1710,89620667891861),(1711,117659958665270),(1712,12544457057050414473301),(1713,1860051523867394101),(1714,846823530685482166002322702358),(1715,9372081028507381825620),(1716,76776087785532471916626016),(1717,881445952768804540195226648582),(1718,1148555359906357423),(1719,9408924967161751404726),(1721,767577836680365726217831694392),(1723,15237542086271746850866),(1724,1032464964420853876796971597828),(1725,1080995317913796767),(1727,1035953270701187124),(1730,8855473100950074122326),(1732,767593555003750291345859592298),(1733,767595366990482119991485136999),(1734,767595368392479713289621651568),(1735,31905123108936077120733083886594441252),(1738,4665449442890753062632473269780530),(1739,878301993499820183),(1740,569514685130579030681337397399),(1742,136904298651801),(1745,628949106528620766933215076510),(1748,1121520015763759285),(1751,594275903472692379218999115868),(1752,9372081028500267327591),(1758,61147084234342491021976035603419021316),(1759,136902688039065),(1762,75264118597542821405950104),(1763,8855491123049795526708),(1764,8855446067262312685620),(1765,8486511185784698970214),(1766,21269696616879568456338713690652409897),(1767,8412724209489860763748),(1769,35667112149308592643039273),(1770,628949711139081990146973040766),(1771,15532721522146183782436),(1772,864791194214326296),(1773,376372462254893163423398895669),(1776,1144037459312484436),(1777,11474446829830801907753),(1779,316950433342793315026840731701),(1780,115457101777678693760221246),(1781,1121500773102297127),(1782,1148555360107684015),(1783,213308745646101),(1785,886423103283045288725422334016),(1786,21269940117223319824093191733944590361),(1787,14430134434),(1789,943348999140648554870725746713),(1790,1008910231185637528),(1792,128453091209504457738428457),(1794,8855491123049929744438),(1795,810740296265965623),(1796,911162558709727165907366060073),(1797,61149356153914204233037550651513282625),(1798,75566645434557533259415722),(1799,864791194214498361),(1801,93700163600222567883661412),(1802,109961364119641),(1803,93701049043938105942311015),(1805,128649974612012),(1806,1080973874617655423),(1807,75264487744119320432148633),(1811,42208100627673148615652777736834826302),(1812,8302034751047790485663),(1813,8302034751047723442336),(1814,136904298635417),(1817,75264155680204696317477071),(1820,38386083223296327902744487073223475351),(1823,13208364209366677110839),(1825,316932297389292600005774147620),(1826,529896371895068790510588829782),(1828,1135033562014990397),(1829,4543797081879934905770336326959252),(1830,60452489649752308355792961),(1831,1135039059573211197),(1832,15532667475652120076329),(1833,53173988174269876161392266952647147580),(1834,9298239969426475360296),(1835,8855247872040303894580),(1836,125732638923754648883216406),(1837,102766959772411604719304724),(1838,9408961000904961990831),(1839,881482223826967479481662873641),(1841,900825488791707681),(1843,1076484020496883872),(1844,76473782476093027010584736),(1845,963877534856102039),(1848,1008928926440472727),(1849,16913268829),(1850,125359358771293),(1853,1148555359436857534),(1854,69218530291297490912559260),(1856,17046683731),(1857,1032474637561620933732919803910),(1858,12544920987185661517844),(1859,1753171),(1860,103371569976950531444891703),(1861,68010268680583499725652120),(1862,9187325326054764462228),(1863,1148555359034204335),(1865,1148555357826056374),(1867,8539459001830422094901792951910450),(1868,136905372368948),(1870,139103993340092),(1871,1148531167496429742),(1873,327697),(1874,136904567078966),(1875,1148555359705374913),(1876,347129723838639256820045460583624421343285),(1877,9187518950598547259445),(1878,140202699579566),(1879,75867179559304133224939672),(1880,1130539860945797249),(1883,11474370266437777809449),(1884,139653010751583),(1885,4624946530056028155067867730559112),(1886,5132068672287477213003442621423788),(1887,140201558548671),(1888,38690238400128653357367370),(1889,33234594434208767919901843268779286553),(1890,1080973874617655393),(1891,9298240003519322587263),(1893,9187478466035623149718),(1894,824256599485063327),(1899,631424986754760978674233295038),(1901,1148557008570163393),(1902,1148557008570163381),(1903,1139548160450633909),(1907,1126025815286784163),(1908,1008923970516992085),(1909,4543675737760969718488884882931767),(1911,9408965499558330638510),(1913,1035945570563047519),(1914,77078245457960134524911774),(1915,1148557009979555999),(1916,98967321206824),(1917,569521333927353424920846172242),(1918,569521334222555379896152932434),(1919,4665518774182414040760486934003794),(1920,5152301560661451641107523209969746),(1921,16712081508),(1922,126039150807004854073573426),(1923,11274969128),(1925,1638483),(1926,15435874387),(1927,200),(1928,2040049),(1929,35666927609800915056779302),(1930,9335178530961281777844),(1931,12544686789014217039957),(1932,15533059328955164401749),(1933,1035945574119956532),(1934,591804859909002772684238684311),(1935,1035953272983052388),(1936,77078245430942385722540224),(1941,139104932946149),(1944,594281949503752009161489662002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f44948e130e95 0x2004417802104be 0x4f632d864f01aa 0xab215dc4af1085) (w 0xaec527824d01d6 0x1dfc21288cb0c4e 0x221440c82190ea2 0x97c33880210afe)) (q (w 0x4f406a8801198a 0xada075cf11105e 0x3ac0bd89a501aa 0x28ec1898843095e) (w 0xab61028884827b 0x8f422d87e71882 0x842c0857f1112 0x144c075817b105e))) (q (q (w 0xadc50b813c856f 0x215209ec0eb0042 0x842bf86fd1786 0x71416f888903e2) (w 0x20bc06a880101d6 0x4f42df840f10ca 0x33c6ce8062827b 0x84733834d0876)) (q (w 0xa7c1508c0b1586 0x301215bc0eb027a 0x3a2a1a6c5d118b6 0x1f9c1a6888506ca) (w 0x22242bf8d9d047a 0x2b0c60582b713ca 0x4f4145829f0542 0x20bc075817b1106)))) (q (q (q (w 0x3ae06a88010042 0x841b28cb10afd 0xa6c14e8c0b1586 0x164c532870c827b) (w 0x28fc1a483e3074e 0x99c2bf8a091962 0x27944df88890e32 0xa2c06a88010042)) (q (w 0x59c14e8c0b0532 0x3ac09e829b1586 0x399c15e857e827b 0xa6c14e8c0b027a) (w 0x1f9a09ec0eb0042 0x91c40c83751336 0x15fc39581c510ca 0x15944428bf31102))) (q (q (w 0x16f429283550a62 0x84029841308ae 0x220c07580d51002 0x12fa15bc13d12aa) (w 0x13dc593859307ae 0x15e44db86cf0e16 0xd364418881134a 0x14cc60a80f31815)) (q (w 0x99c1a68499093a 0x16042d88889092e 0xadc09e89551002 0x206406a8b710a26) (w 0x15fc12387e70e56 0x26da15bc0eb0042 0x269404481391756 0xc4c4328c6d1102))))) (q (q (q (q (w 0x20643f382b71476 0x85c12387cb16e2 0x842bf8a090e56 0x4f44aa80eb01aa) (w 0x4e472c42b78a26 0x15ec3a388811e0a 0x1f2c40c87e70112 0x1cac1ba8217048e)) (q (w 0x714432857f1412 0x255415b85bf081e 0x35440080eb027a 0xcac0a640d58042) (w 0x5bc41940eb8e32 0x2f041ba80ea827b 0x185443440eb81aa 0x3aa15bc86f10d6))) (q (q (w 0x85c25d82b70af6 0x103c2bf8499093a 0x35401085bf05be 0xe2c42340eb9782) (w 0x3c4424e862b1d0e 0x15ec1c48bc101aa 0x11ec605434d8976 0x37c4f28e331016)) (q (w 0x2ff420780111b8e 0x10943fe8499093a 0x3aa21b0cbc10042 0x442dc8e33057e) (w 0x15fc2128bfd081e 0xafe24e80210932 0xf746058b631055 0x21ac2c08c551dee)))) (q (q (q (w 0x126415f8869056e 0xd344a283611782 0x7c406a802101d6 0xafe24f8a9081d7) (w 0x127440840eb81d6 0x25bc25d40eb81d6 0x185441c434d8896 0x1c641a687f7106a)) (q (w 0x126406a82bf1782 0x3ac395857f042e 0x35b4605434d8042 0xd862c08c551dee) (w 0x201444d813d112d 0x3ac3958361069a 0x35401082bf0932 0x71425d40eb9782))) (q (q (w 0x2d7c3af40eb81d6 0x8f474c813d8fee 0x714405857f0e56 0xd84075802102f6) (w 0xd8c25842bf97da 0xa846058e8b06ca 0x3bf21a6cac308ae 0x25ba1e5c72b0aee)) (q (w 0x224c41887e908b6 0xdd439589a50796 0x21bc26b8e448797 0x1fe21f4c86710d2) (w 0x1cac11e83e90796 0x14ac607888e8797 0x1f7222bc8350fda 0x11b44a78cc70cd6)))))) (q (q (q (q (q (w 0x15dc30386c30e12 0x224c30a87e8892f 0xdd422b8497111a 0x4f609e880a89af) (w 0x12ac38c84d789ae 0x16fc20783e90796 0x85c11e834d053e 0x26942bf872b1b3a)) (q (w 0x354010817b06c2 0x135a1a6c2bf01d6 0x5b21b0c719134a 0x200c3fa880706ea) (w 0x1fb407d87ea8797 0x11b4591811b0fd2 0x1b0c31a86d30032 0xdd430385ff023e))) (q (q (w 0xe246368719134a 0x15fc10b80d50796 0x3ee25780210956 0x393c44d89c51045) (w 0x23e404382e71c92 0xa2c49d83a703b6 0x16fc2dc89bf0caa 0xadc236840f0d96)) (q (w 0xb9c4e241db8236 0x26fc043828b074e 0x145420789170b7e 0x1fb43f587e30af2) (w 0x201a26bc7e90fb6 0x76c40187f5097a 0x269438c80fb09ae 0xd3415f80eb01aa)))) (q (q (q (w 0x84255857f042e 0x138423d41db895e 0x13c223dc80b0fb2 0x20e4411844706ea) (w 0x1384263889310de 0x103c6368ea709a2 0x16142dc8ac30342 0x2d2441c44bd92aa)) (q (w 0x27ec41844d79126 0x12f426b826702de 0x125a25ec5851d4e 0x1f8c72a844906ea) (w 0x271c23d84bd0fd2 0x16e4753840f1586 0x3540ed89550b0a 0x85c1a682bf01d6))) (q (q (w 0x12bc01084ab0afe 0x80432b8d6a83b7 0x1f643ed87910ede 0x13c43fb42018fd2) (w 0x206a23dc9fb0fea 0x80423d8803029a 0x39ac4b184cf088e 0x3047438efb010e)) (q (w 0x3dc0688445061a 0x97426888bb00ae 0xafc06a8e9d0312 0x31b40d0828b042e) (w 0x93407589e5081e 0x3bdc62a8c0b0536 0xd340ed82df0b02 0x626010857f095e))))) (q (q (q (q (w 0x1b946f9825f0cd1 0x23145918d1b1b12 0x192c33086cf0796 0x3bfc30486c30c6a) (w 0x3a1c30385611e0a 0x6244d2828107c6 0x103c14d8c6d1236 0x3bdc1458c0b0806)) (q (w 0x160416f8c5513ca 0x3ac25584af03b6 0x15fc10b834d057e 0x3c4425841898042) (w 0x8060c480eb03b7 0x11ee2df8c9f12fd 0xa3441f819d0f85 0x209c010857f042e))) (q (q (w 0x103c74388110892 0x804256819f08f6 0x841a682bf01d6 0x76a0cfc0d50312) (w 0x15fc075819f048e 0x21120cfc1890042 0x3ae075819f0312 0x6cc3ed84790f75)) (q (w 0x17bc6c685d1055e 0x98c38787150cb6 0xdd422484f08313 0xb6c40f87ed111e) (w 0x31b42c481cd0312 0xdd422486208313 0x20c4407882b0272 0x62663681890fba)))) (q (q (q (w 0x20ac41983751951 0x28ba0cfc7dd101e 0x25540cf828d0ba2 0x6241458d1519c6) (w 0xc0c06f8e8a8313 0x16fc4df8bf31276 0x67e010840f1826 0x4e444d8d530cb9)) (q (w 0x228441185851c2e 0x27942dc88930fe2 0xdd458d8f3083b7 0x1a9c64c88690f9e) (w 0x2d7432e865f0da6 0xdd40ce4201838e 0x804157c7bb0fc6 0x38b415742bf838e))) (q (q (w 0x842bf8243042e 0x1f5458d885e85b7 0x197c3538edf10de 0x100c15f82db16ba) (w 0x6240ed85b50516 0x38b40cf8c6d042e 0x15fc12184ab093a 0x71c0108383126e)) (q (w 0xafe25589c70892 0xdd432c8edf1e09 0xafc4338ce71126 0x6240ed85b5038e) (w 0x67c63680d5042e 0x90c255849d1c5a 0x3ac1c189370afe 0x145435242bf8042))))))) (q (q (q (q (q (q (w 0x3b7c409881d076a 0x20544118d5f0892 0x1e5c39d881f0f7e 0x100c2da82bf1036) (w 0x35410b818903b6 0x1274716819f18da 0x24dc2bf82430956 0xafe01080eb0706)) (q (w 0x2284411828d0401 0xb7c41c88930fe2 0x76c20182bf12aa 0x12740cf8c6d0312) (w 0x38b41c180d50956 0x15fc1218217126e 0x20fa0cfc0eb0042 0x15e422484f106ea))) (q (q (w 0x1124413828d055e 0xcac0ce41db838e 0x2f043e1828d038e 0x90c10b81db108a) (w 0x67c1c180d50afe 0x3ac7168e870042 0xe0c413819f107e 0x2d1c0cf80eb0042)) (q (w 0x6760758021126e 0x3662100cd970379 0x11ec6b7893b0932 0x16fc2dc89bf17e6) (w 0x24dc0cf819d081e 0x8407583831c5a 0x36449d8a3a81d7 0x153c605844301b6)))) (q (q (q (w 0x67620785270a4a 0x2f3c02285851af5 0x444878bf306aa 0x103c21284b10486) (w 0x84075819d0afe 0x2ff45768c0a833f 0x103c0cf85330a62 0x67e01080eb033a)) (q (w 0xabe6bd80df12a9 0x208c40e8615103d 0x38fc3f442bf8fb6 0x164c38789ab03be) (w 0x217a16dc2670dfe 0x224c3f887d511ee 0x136c15f82db198e 0x2dc74589670e56))) (q (q (w 0xc0c21d844307c6 0x159438c8bf305ce 0x14bc7478c27134a 0x3541578c0b0352) (w 0x15fc10b840f0a26 0x127401080eb033a 0x304a0cec19f095e 0x3b2c2de850b18fe)) (q (w 0x840ce893b121e 0x3a2a0cec19f081e 0x399c1d380b70a16 0x144177836304ea) (w 0x103c2bf819f033a 0x15fa0cec0eb0042 0xd8c7338e8b016e 0x67e075802100a2))))) (q (q (q (q (w 0x4f213ac1a9197d 0xfa409ec361038a 0x38b449b809e857f 0x12bc10b82af057e) (w 0x16042bf84ab093a 0x67c13a89550b7a 0x67407580d50042 0x67e75b8984813f)) (q (w 0x20e441188930fe2 0xafc71689370312 0x12742578217134a 0x16f42c0857f0956) (w 0x144c06a802112aa 0x327a13ac19d01d6 0xabe5e882bf126e 0x224c3f88449033d))) (q (q (w 0x326a0cfc8391046 0x1cc516859314aa 0x3045f68ca709c2 0x67c0c48e2d138e) (w 0x10fc1ad830d07c6 0x5ec15180db0886 0x67428980d5055e 0x3ac13a81a9013e)) (q (w 0x85c257849d0956 0x2c2157c0210afe 0x2f446bd8c9f1b3a 0x192c37b40b18042) (w 0x2fb435686070cb2 0x1ac036856f088e 0x304039800b174a 0x110c1fc830d1d0e)))) (q (q (q (w 0x93412e80db11de 0x5ec74e82a318da 0x85c157806f0162 0x15fc255849d095e) (w 0xa2c04f819d0042 0x3ac13a85b30352 0x1b627089c680d7 0x1be658836317a1)) (q (w 0x3ec3fe82b70fc5 0x1bc2de8581013f 0x1274395821717da 0x59c257857f0956) (w 0x354010806b0706 0x27a035c19d01d6 0x149c2db80d517de 0x12bc1c1852f034e))) (q (q (w 0x84395857f042e 0x3ac0358ac30a66 0x1ec4236406f833a 0x27e2ff88d3023e) (w 0x13442cd82790c05 0x12141e586e5013e 0x24b436986591646 0x2fbc2ff86ad1e62)) (q (w 0x85c636806f1d0e 0x144c06a857f0e56 0x149c2d885b7033a 0x14bc29989a5034e) (w 0xe0c075806b1586 0x358a037c021095e 0x6743f487e30aee 0x2b0c2978533134a)))))) (q (q (q (q (q (w 0x1c2425780eb00d6 0x1c643ab859a813f 0x193c363846d09a2 0x1f8c1ba809e8163) (w 0x35438780b10236 0x269429385b1033a 0x1ac561852f0a66 0x15fc10b84af01d6)) (q (w 0x3be4304409f8042 0x1fa43f1857706ea 0x16c40ce80b10236 0x14bc29989a50a4e) (w 0x12bc075806b1586 0x754010857f042e 0xf8c4ba40b181aa 0x301447487f10502))) (q (q (w 0x1dbc3f587ed06ea 0x1f743f187350f22 0x16c4201819d0a26 0x1ac561852f0a4e) (w 0x754257806f01d6 0x1b74357809f01aa 0x19646c4409f8162 0x71463686ad0716)) (q (w 0x192c4dc87ce81f7 0x2694303838b1df6 0x223213ac11b03aa 0x15dc3c087ab12e6) (w 0x3ec6ce846f04ea 0xf8c50d83e102ea 0x71422b813d0502 0x16c4201819d01aa)))) (q (q (q (w 0x14bc29989a50a4e 0x1bc075806b1586 0x842bf8217095e 0x27c05886af03aa) (w 0x21a41ee886a8163 0x67406a80b11056 0x1ac56185270a5e 0x3a1c04f806f01d6)) (q (w 0xbec75d409f833a 0x1a2c02b8e688163 0x339c1738afc80af 0x12146c68d8905aa) (w 0x47c369865905ae 0x15b40e085ff0d5a 0x2c45bc8c1d0ad6 0x167450d83f7063a))) (q (q (w 0x1084268806300ae 0x624743819f183e 0x38b449b8b7318da 0x10540ce851301aa) (w 0x269429385b10826 0x1ac561852f0a66 0x85c257806f01d6 0xc3a02bc0210afe)) (q (w 0xb5c61483b517f6 0x13c423587f50e02 0x10d454e8efb0d86 0xafc1ba828107c6) (w 0x20146e38f1b0ffa 0x1e543fb88030fb2 0x27c02b87710e72 0x1bc2bf84af042e))))) (q (q (q (q (w 0x14bc2938533134a 0x1ac2018ac30b62 0x3ac28980d50042 0x3a1c2614057833a) (w 0x91c2018057033a 0x842bf84b1047a 0x3ac56185271c3e 0x144266406380ae)) (q (w 0x387c258824712fe 0x842bf805701d6 0x153c7148c0a80d7 0x16f40d4806b0a4a) (w 0x18e075802100c6 0x2b0c605805110fd 0x14cc298831300d7 0x3ac01080630a42))) (q (q (w 0x3cc126406380ae 0x30546058ecd01e2 0x14cc298848d093e 0x16c42b380570a42) (w 0x84031857f01d6 0x91c266804480df 0x15c70f84b11af6 0x15fc07585b10b0a)) (q (w 0x116037802100c6 0xf8c1f484f91079 0x10ec22180f101e6 0x1494256854f1816) (w 0x16c403780450a4e 0x8403185850b02 0x15c0ce80eb01aa 0x2d1c0ed8844808b)))) (q (q (q (w 0xe0c02b819d01aa 0x90c10b89371c5a 0x18e02280210afe 0x25fc2de85811099) (w 0x841c185310932 0x2b0c0228e2d00ae 0x1be07580630a66 0x27e4138e4d1091)) (q (w 0x16f42c0806f0e32 0x14cc2988ac312fe 0x90c0318bc10932 0x1141c18e2d0afe) (w 0x84075851300ae 0x2cfc22684b4808b 0x211a02bc045092a 0x2c82031c045094a))) (q (q (w 0x3944408406f89aa 0x1fe467d89370dd6 0x14540d9806f0ba2 0x158432a8a5680df) (w 0x1fe441e81c504be 0xdd4037884d1dba 0x15dc03187c31092 0x11401084a50942)) (q (w 0x2af4022405780ae 0x129c25287df00ae 0x1142528827008a 0x15c542804480af) (w 0x9541a48e8a80af 0x8d4103841117e6 0x84252857f0942 0x2ce2031c40f008a)))))))) (q (q (q (q (q (q (q (w 0x103c031847b1af6 0x129424a84a100ae 0x25fa02bc0450042 0x114c64f8c831586) (w 0x25540bd8585018a 0x129424a84a100ae 0x3a9a02bc0450042 0xdd424240638b0a)) (q (w 0x164c38789ab0c12 0x1be636844d09aa 0xdd43ef899b14cd 0xfb46bc86ce8163) (w 0x1d243bd87e3090a 0x99c03780b10f42 0xa9c10b88470ff2 0x16ec289884517da))) (q (q (w 0x2b0c42688490536 0x129424a84a1081e 0x18c76d857f094e 0x11402b872b0706) (w 0xaf473340d58042 0x12842dc85bd17a2 0x84022857f092a 0x35602b80d500c6)) (q (w 0x1f8a075cd3f0425 0x3ac434886709ba 0x3ae4248e87107a 0x2132058c0b1108d) (w 0x1254250840f01d6 0x3b6c10b84a7094a 0x15c395838300c6 0x3ae01080450afe)))) (q (q (q (w 0x271c5f680b11089 0x13dc1eb8a208163 0x99c367806f09ba 0x1f8c3fe848509aa) (w 0x2c4434886b10ce 0x802037c84d17da 0x1bc1d3893b06aa 0x3cc07585bf0a26)) (q (w 0x15fc24a84a1057a 0xe0c15384a7094a 0x84022872b1db6 0x3542b2805700c6) (w 0xe9c7158c1481d7 0x361443440f1881e 0x2c3a037c06f0162 0x1ba058c8691b0a))) (q (q (w 0x3542b280eb01e2 0xe0c76d872b00c6 0x12942538057054e 0x11425084950afe) (w 0x320c03540578042 0x161406284531d26 0x129424a84a112aa 0x3674010857f0492)) (q (w 0x18e25a804500ae 0x11346368e871b29 0x12540318b3f17da 0x15fc12484a5094e) (w 0x15c6ce80211c5a 0x2dc0784063808a 0x38b40318011121e 0x12842bf84a500ae))))) (q (q (q (q (w 0x862128021008a 0x3c40182ff0fe9 0x1166458c751baa 0x8b43fa83671a45) (w 0x1c74391865b0bde 0x1246a28cc30b5e 0x15fc10b8a43008a 0x271c0108c8b077a)) (q (w 0x36743208495094e 0xd245f94049810e 0x1242018c150886 0x15fc2128011016e) (w 0x11c4634049877a 0x2a02bc083067a 0x2e060844501a6 0x18e26880ab0141))) (q (q (w 0x231c0c9859f0089 0x3dc21b806308fe 0x6f400680570016 0xeac168840d0596) (w 0x367410b80490752 0x44010857f0c82 0xef42538061084a 0x381c17f400b892a)) (q (w 0x463fb88030fea 0x1f6c3fa84e10695 0xaca022c819101e 0x2143f940498802) (w 0x12441d888b101a 0x31d452188ad008a 0x12c401889c70042 0xef449440458016)))) (q (q (q (w 0x213a022c641008a 0x44475540498042 0x19c202bc8270b96 0x3a7412e86f50e6e) (w 0x6cc2ba810119ee 0x1dc43ca87f50b96 0x15c40087f70fb2 0x85c0248bed1486)) (q (w 0x36742bf8e1f12b6 0xe24010800b008a 0x19044e380a3077a 0x11628c8b3e8017) (w 0x2e00583bd127d 0x1fa2024c5c31109 0x172c008405782de 0x463fb85a1100e))) (q (q (w 0x3a32031c8d7012d 0x84638406b8392 0x1be655858918ea 0x20e13b819b03cd) (w 0x1aa042c51716fd 0xef45ee40a184ba 0x2de1c4895c8157 0xca416e86850629)) (q (w 0x602060c40707c2 0x1c3c2c7858b14d6 0x3c2c41e837f0d2e 0x1ddc42487410f3a) (w 0x277418380c081a7 0x2a72060c6af0e1e 0x29f428b89950aaa 0xf84188834509a2)))))) (q (q (q (q (q (w 0x2c5438485e10cf2 0x1cc035825d04e6 0x1a5c4c785db0ff2 0x1d043bb82d70182) (w 0x10a41ae835b0f3a 0x30621580e7104e 0x1fe406ac0730141 0x1c2c4c785db0b1e)) (q (w 0x30435b86b50d2e 0x3c2c41e87c301a6 0xfec4248eb9109e 0xf141e083b10b12) (w 0x2ae05b80ab077a 0x172c661844f1119 0x33d472140b7911e 0x46c05b8e9d04ba))) (q (q (w 0x129440185111102 0x6cc2e58d9d1b52 0x20c444784af0fd2 0x3066d88892816f) (w 0x34e45184731535 0x224c45085151135 0x1ac40be8ec081d7 0x1e043d5840506ea)) (q (w 0x7ac039898104ba 0x1f32078c1c9046a 0x20c40d986ef1b7e 0x3c443383c10706) (w 0x12bc3f4898104ba 0xc1c38a85ef0b9e 0x3c624e84a51102 0x1e043aa8dbd1061)))) (q (q (q (w 0x1f32079c5cf0fd2 0x215c6368d85014a 0xe0c1d883c1079a 0x45408c80f101e6) (w 0x1a6c6938b8916be 0x2e0438787110d8e 0x1e241f385cf060e 0x225444087e90042)) (q (w 0x269466184af0a2a 0x129438c849d01d6 0x1f3c0e383f281e3 0xe0c1e083cd10d2) (w 0x15e43d687590f06 0x196c40e85791b12 0x1c3c363894f100a 0x1fac2528883060e))) (q (q (w 0x3ce24e888d095e 0x6cc3778dbf0f9d 0x173c25787eb1066 0x2e2a07dc98104ba) (w 0x3ec39585eb079a 0x201407981c9046a 0x17bc236894f022a 0xc1c38787150d8e)) (q (w 0x22343f580210f12 0x12bc078889d1106 0x127407589a51986 0x39c2075c4a50e32) (w 0x159c4c4820f00a6 0xa641e085bb0b7e 0x3c6010872b0476 0x211a075c0eb138d))))) (q (q (q (q (w 0x271c079c8450a2a 0x213a088c0eb01f7 0x145c4e3411f81d6 0x136441e411f823e) (w 0x210c183870f0d8e 0x1ddc424879d1082 0x84088849501d6 0x112c421411f823e)) (q (w 0x3ac08f87de827b 0x3ac4268111093e 0x1b22075c0eb108e 0x160401083cf126e) (w 0xb7c75682990223 0x11944f285811ada 0x5be1ba8456823f 0x14543f483dd1061))) (q (q (w 0x30aa0b7cd8502de 0x351c08d81b304be 0x5bc44b87eb1066 0x5be5af8511038a) (w 0x4cc5ca801d11f9 0x24dc2108081176e 0x47c24e816f046a 0xa2c77b802108ca)) (q (w 0x16046b68ead0532 0x3ac28982df13ca 0x220c28a88848103 0x47e24e84a51102) (w 0x20408f81bf01f5 0x129c25781108103 0x279475682990102 0x3ac2c08d6d05be)))) (q (q (q (w 0x19e40c140818a26 0x1cc1c086930d32 0xf741f287f90df6 0x1f7c4218827107a) (w 0x1ddc3a0879d108e 0x210428989e50806 0x3444079849f092a 0x117410480eb0042)) (q (w 0x271c11f8e8701e6 0x302c1a980811b7e 0x27946b682991d5a 0x3ac2c08ef705be) (w 0x532040c51301a6 0x3a4a079c44b0af6 0x3ee2c080210a76 0x20443fc837501e5))) (q (q (w 0x1f7c421883f19fe 0x107407d8849108e 0x160477b89e50042 0x204075851301a6) (w 0x3ce24e8495093e 0x2b8407dc7431079 0x39c4f486750d76 0xf743fc89390f86)) (q (w 0x1f7c42188271d8a 0x2d9442488471082 0x125424e80f31d5a 0x27942018021093e) (w 0x144c06982df0516 0x145425a40d381d6 0x34e0698b3f138e 0x12744e38517108d))))))) (q (q (q (q (q (q (w 0x36ba069c0d31986 0x2132075c85b07ca 0x324c34b870f0b16 0x44651280a881e7) (w 0x3fa08fc70b1339 0xb0416480db16aa 0x108a06dc24104ee 0x11f2099c053009e)) (q (w 0x20bc3ee88310892 0x4400785cb06ce 0x5d67408f0082df 0x3a7441881f70261) (w 0x3c12e825f06ce 0x246c0ba801102de 0x71413a416f9916 0x5d641787dd0fee))) (q (q (w 0xa3c12f8b9d0fb1 0x5ec0fb817482f7 0x363a0bac25d1d3a 0x1fdc224811b038a) (w 0x2b120bdc82f0fba 0x3c39187d90bde 0x5f62e5828f13c6 0x5f20bdc1f702f5)) (q (w 0x15c40bd851902ea 0x201c22c845682eb 0x5d405b417b910a 0x5ec10b816f1b7e) (w 0x12ac252849d0042 0x7241e184fa816f 0x2842c7416f846a 0x5d67888c8e8143)))) (q (q (q (w 0x5ee1088ba316f9 0x1c3a0becba300d1 0x2f2c05741819bae 0x2be1db86b70d46) (w 0x2a1a0c0c181060d 0x1c7434b83b303b2 0x228405f88928307 0x39cc1d982571112)) (q (w 0x1c646b38d6910e2 0x21520c4ca5f1446 0xe0472d885f060e 0x1c6c385871d0d2e) (w 0x24c20c9ce731d0e 0x274a0becb9702fa 0x297c63b8b9b0326 0x359c4388d690766))) (q (q (w 0xc5c027818c8327 0x20e13b808303ce 0x20c2b384211631 0x9dc166837701b6) (w 0x101c6b440838482 0x1b7c33c898c81b7 0x1d543d587811102 0x17743888709111a)) (q (w 0x95c2c585570ae2 0x242416c871c8337 0x226c65088930096 0x1c640cd88891142) (w 0x35a46b38c7701a6 0x127404180db1ce6 0x1d9a0cdcaab094a 0xaa41f08a4d0232))))) (q (q (q (q (w 0x1b1c16c86ab0d36 0xdcc38e871b0e3e 0x228444980c10096 0x12e3b187f11112) (w 0x2302060c041167d 0x1c2c34d8a6b035e 0x14642d2871b0e3e 0x1f9c3bf87510ae2)) (q (w 0x271c06087a91102 0x36c0cd84b70096 0x31dc6b38d691ce6 0x1294555849d0106) (w 0x1384265858a8107 0xe0a060c5c30082 0x21c2041c083078e 0x3d45cb419b8816))) (q (q (w 0x25404c80f59746 0x389c17383a7075a 0x2224555828f170a 0x224c3688033046a) (w 0x20c5ff8c751942 0xf1c51984a51556 0xfac5968bfe8067 0x2aac04185710a32)) (q (w 0xcc59f84a51ace 0x100c2528aab0336 0xd1c4504033938e 0x359c5558bff113e) (w 0x138461c80c0812b 0x32843f488810366 0x2c942a4419b8ae2 0x22043a88a4f0bf6)))) (q (q (q (w 0x67653580c10f52 0x26842a484e31179 0x1edc3f888890366 0x1c2c34d819d0f16) (w 0x66c2d2871b0e3e 0x359c0198095008a 0x31d42528aab17fe 0xce24e84250106)) (q (w 0x1b446528927144d 0x12945558a25093a 0x297c739808318ea 0x28402540458066) (w 0x39c25b807300ca 0x62451180950326 0x1bcc5ff8d671ad2 0x24dc6df849d0762))) (q (q (w 0x12945558a5f008a 0xcc739808318ea 0xee40738920808b 0x36c64586f31832) (w 0x24dc5ff8d671ad2 0x1141e0849d1272 0x2aac63a80331ce6 0x83a019c083094a)) (q (w 0x482022c14b1a0a 0xcb42c9404b8c5a 0x12643d74065865e 0x275401087b90b86) (w 0x1ea204ac70b07d6 0x15c435684490942 0x170c3d780951592 0xec0e280210f72)))))) (q (q (q (q (q (w 0x1c2c1f589d5007a 0x12ac3ce409586e6 0x1e942e789c70143 0x1c2c1f589d5012a) (w 0xf6435640958f66 0x1ee401087a481b7 0x1e7a0a5c5cf0b86 0x19ac0254095812a)) (q (w 0x89400b89c70bfa 0x6a025c1dd03c2 0x7540a981d1180a 0x1e200dc1210b8e) (w 0x6c4e182270872 0x190c30789c70cd6 0x542fe85f90c5a 0x25417882670096))) (q (q (w 0x34ac0e285c702f2 0x199c14788e30662 0x1f9a00dc70b178a 0x6c25682250942) (w 0x2f140e280da8097 0x15c442b40798e16 0x124c69584b900f2 0x1b8427784b708b6)) (q (w 0xbc402588ab0bfa 0x5e45e28331012a 0x714333828f0b8e 0x1c2c471801b0a72) (w 0xdf428d88f480f3 0x12dc22d849300f2 0x7742fe86e109de 0x99c2c4804b1156)))) (q (q (q (w 0x171c0bc809505e2 0xa3c4718331038a 0x14e43858bc50cce 0x15c453d404b8036) (w 0x2c1424c885707b2 0x171c5e2801b0096 0x1f1200dc70b038a 0x8a403988130472)) (q (w 0x1f844e181e10436 0x27546f084ad1a72 0x7541b9885b07b2 0xbc43858267038a) (w 0x112435681f71d0e 0x16840e280410ae2 0x254460401b8036 0x12e2c984eb09da))) (q (q (w 0x6c3aa878111ea 0x6e38582670b12 0x2c542e18f03138d 0xcea03cc70b04ce) (w 0x168442d85c3094e 0x75403c88550942 0x814024401b8036 0x1263858855162a)) (q (w 0x1d6c3c283eb0095 0x12e385826710b6 0x12a03cc5c319ad 0x125402480790932) (w 0x6e385801b04ce 0x1261f885c513a9 0x10cc3ed821d0f75 0x173c447404b83aa))))) (q (q (q (q (w 0x15dc418407990ea 0x48625089c681b7 0x16ec3d3852d1ce1 0x21ac2e7886282f3) (w 0x1df43a688c08313 0x8427484e70b9e 0x99c2c98095138e 0x2aac250870b13aa)) (q (w 0x25445941938036 0x64c1f3877d0e9a 0x64e00d8aab0042 0x3122036c06d1a81) (w 0xd44605831b0666 0x5a426384c908be 0x16ec14580e31a56 0x161403683010a3e))) (q (q (w 0x164c4ea84d108b6 0x99c2c480211ce6 0x2aac0c986670e16 0x254536401b8036) (w 0x1124432401b8036 0x11242708be680db 0x1ecc24e879c812b 0x34c269854682d3)) (q (w 0x18e43758f110f5e 0x386c02e805f02ba 0x152a0aec03b007a 0x46c2708b57084e) (w 0x5a4564805d00be 0x1ea20c9c03b007a 0x52c0c9819b894a 0x64e3ce80a10f5e)))) (q (q (q (w 0x1e3c10f81650f2d 0x170414589e9056a 0x1e6c1f3842d0806 0x842c282950f4a) (w 0x144c06985190f72 0x19c435b86eb0a92 0x2b2402e805b00be 0x52c01d803d02d2)) (q (w 0x64c3ca80a10f5e 0x676270819a82cb 0x6742a5811f0dd1 0x52c02e805f0f3a) (w 0x47e05087af0f4a 0x8ac3cb8deb02b5 0x169c3c7828b0522 0x1b9c25285e10016))) (q (q (w 0x14640208b310f52 0x259c3dc879b0ae2 0x59431c811f0042 0x5a4564805d00b2) (w 0x1ebc0a5803b007a 0x2e0c987950142 0xf9c202819d0d71 0x52c02e805b00be)) (q (w 0xca08fc7af0f4a 0x1e843ce811f0042 0x2840c987950016 0x2da005c1530b12) (w 0x75408d815d1656 0xf414280210f72 0x12942bf82170076 0xf1c00587b702a6))))))))) (q (q (q (q (q (q (q (q (w 0x386c521812c8143 0xe0c5848da90f36 0x1ee414280a10f2a 0xec01084a5078e) (w 0x1edc78887af007a 0x2efc5cb40a18016 0x47c0078794823f 0x28ac4db81370f2e)) (q (w 0x26ac2b881530892 0x2cc437385e10dd6 0x2b2478887af0a32 0x66c01d803d02d2) (w 0x1e9478887af0b92 0xf94218411f8142 0x1e7c02d805f0772 0x26dc3cb8dbf0f1e))) (q (q (w 0x1aec25282850892 0x2cc437586f11356 0x5a45648f110f5e 0x2843d2803b007a) (w 0x11c46f8c088077 0xf9435c84d11576 0xb7c4f284030f3e 0x17c01d851301a6)) (q (w 0x3c443d7805d00b6 0x1ee42c080a10f4a 0xee00587b7023e 0xdcc1f283b90169) (w 0x8a402c805b0f3e 0xddc529878f0f2a 0x1ee401d85d50f36 0x54c05087a5023e)))) (q (q (q (w 0x2c3db8f110f5e 0x3a8c3d9879d02d2 0x4c2f980348017 0xfd453f40138016) (w 0xee2bd8810806b 0x214201ec1c51a1d 0x5bc23a40599dd2 0x8d42b685650ad2)) (q (w 0x201c0b6880280b7 0x17e255877680bb 0x8a43ba83770ed9 0x1dbc25881591666) (w 0x1dfc2408029004a 0x102c1c9402580be 0x1df4010878d06ea 0x286581878680bf))) (q (q (w 0x9c1ba84050725 0x1dfc30f86d50d4e 0xac01485770142 0x1a9c3c3802700be) (w 0x2843bf861f0daa 0xae01580290aee 0x2ed202fc9391b89 0x198401480270446)) (q (w 0x1dec3c389390eda 0xf043bb40278056 0x9c3b989370053 0x1b5c015877b0ede) (w 0x9e3c38771090e 0x9c05ac4af0eed 0x2d43c340278f0e 0x2840138025016b))))) (q (q (q (q (w 0x1e1c24386d70c7a 0x16e46418eac804b 0x1dfa013c5850b76 0x9601284490142) (w 0xac3bd80290afd 0x18dc3bc40298f0e 0x85c11a87710236 0x1dfc05a876f0052)) (q (w 0x1db4010877d0ab2 0x1e342bc877315d2 0xac3bd80250ae2 0x963c38b030f0e) (w 0xf52014c4af0065 0x28f2012c787004a 0x22ca015c2c90322 0x214a050c00b004a))) (q (q (w 0x2e2441940b5880a 0x2e2443b411f905e 0x47e08f85d310e6 0x4b62bf83c10961) (w 0x107209bc51f09e5 0x34cc2b78491073e 0x24ac4f5852101c6 0x1fbc6e988208297)) (q (w 0x5766a58159906e 0xdec1d08a07000a 0x15bc2dc8ef706de 0x4dc09489a50246) (w 0x34ec0a588910212 0x42c6578cc11d62 0x572002c1cb020e 0x14942938c0b18a2)))) (q (q (q (w 0x15bc002836f06f6 0x4dc0a589a51122 0x32bc6608eb11a76 0x4a408481230396) (w 0x11b2002c10b020e 0x71c36788190d8a 0xc3c17389170906 0x11b43f341378782)) (q (w 0x188430381390d86 0x37c09b8811038e 0x14bc7568c0b0b7a 0x19c50f8e0d0a26) (w 0x166c58c82fd09a2 0x3c4409681e50b3a 0xdbc2408175022a 0x19e49c82d3006e))) (q (q (w 0x4e442685d30fb9 0x37e2408621182e 0x208c4078c3b0f7d 0x324c25580df102e) (w 0x24e4169836f00ce 0x10840f28b1880cf 0x315c297857f1926 0x16f42dd8ead072a)) (q (w 0x3c4440f40df82ea 0x4de40b880f0baa 0x21cc44285d5105d 0x26942248e0d0a3e) (w 0x15e4033414b8902 0x37c09b814b0516 0x24da033c1751d26 0xdec03388fd072e)))))) (q (q (q (q (q (w 0x4a40848123001a 0x14085856f020e 0xa8400e40678396 0x116c4c1811e81bf) (w 0x47c1318826823f 0x4542558e73109a 0x160464985850252 0x19e002817500ce)) (q (w 0x3c4408fc49d15b5 0x372c4474137800a 0x19c0028f11026e 0x126424e8e1c800b) (w 0x19e00280211556 0x167c50f81b50a1d 0x3c44716857f03ca 0x12c41e38a1b1612))) (q (q (w 0x171c42641379e22 0x4dc63a84ab104e 0x48c0108aab00ce 0x19e00281270252) (w 0x20843e9898b114d 0x83209bc83710da 0x8320a5c2110746 0x2ec206fc21101be)) (q (w 0x72c6558d3d0b02 0x7a20aec0670216 0xc3c01b80bd0176 0x2f60ac88908177) (w 0x226437c89831711 0x107a0acc887114a 0x5620b2c37b0216 0x18bc41b88a504c6)))) (q (q (q (w 0x5942c28159914a 0x2c440338129022a 0x1a2a0b2c00502ba 0x15342a7859f068a) (w 0x3401c82e30922 0x126c08581070252 0x25a400683210073 0x19c63381271436)) (q (w 0x5a60ae8165000a 0x11042a9890b1d5d 0x34cc1b2852301fa 0x48c0b4805100a6) (w 0x49c50d810b020e 0x19c0b28c670a12 0xf420b4c15d000a 0xe469983650936))) (q (q (w 0x167c30d8507063e 0x41c006816903ca 0x49c50d89690216 0x14033816518ce) (w 0x1fc09b403982ba 0x108c07080d7042a 0x11041d88133142a 0x250423640d7888a)) (q (w 0x229c44888990816 0x854145888710da 0x2924076824f003a 0x186c2cb80d701ee) (w 0x48c08a81cb09a2 0x5742848c95020e 0x25a40948039134a 0x19c0b28c671436))))) (q (q (q (q (w 0x108a06bc005024e 0xc2c184833901ba 0x167c34584b3068a 0xe4094812301ae) (w 0x49c50d89690642 0x19c0b28c67001a 0xda442540d7800a 0x7410a813681c3)) (q (w 0x2ea00ec3b10792 0x34283859705ca 0x2ee09481230396 0x10ec2228a451a6e) (w 0x177c07e84b3003a 0x38406b805100a6 0x319c50d85090072 0x72c006815d02ca))) (q (q (w 0x49c08381290246 0x2f200ec067000a 0xe664b885d06e6 0x7941d280bb0b3d) (w 0x41c0e5820d042a 0x11b4499860a80a3 0x221c45388911132 0x134405d82e7134a)) (q (w 0x302c01c80511892 0x10f421d8445081a 0x19c09181150776 0x26945888509003a) (w 0x49c50d89690252 0x48c2598369000a 0xe603380050252 0x19c01c849b1095)))) (q (q (q (w 0xcf408284408073 0x3af42878a1f077e 0x34f420786770b02 0x4a450d89690072) (w 0x740338005024e 0x4a408a81588073 0xcda028c0670072 0x14428f858517ae)) (q (w 0x32ac00681090216 0x74033803918ce 0xe61d980be803b 0x14641684051055) (w 0x2392033c00b0c99 0x9454340bb8016 0x2fe00585f6817b 0x35e012800b0bc9))) (q (q (w 0x38600580250c01 0x3b6012800b1161 0x19a207bc0250bb1 0x232a07ec00b004a) (w 0x944a94105804a 0x2c01288c08213 0x2c0128afe8217 0x4ce0058bca824f)) (q (w 0x4de005802508e1 0x1ec20acc025178d 0x2a720aec0250016 0x6da0b2c0250016) (w 0x945474169804a 0x64600582c482df 0x6c20c9c00b0511 0x94135419b804a))))))) (q (q (q (q (q (q (w 0x9409d419d8016 0x9400586168277 0x2c012851c833f 0x2c0128a46835f) (w 0x6d60058b3c8363 0x3a0a0dbc02517e9 0x9820dfc0250016 0x944b941c18016)) (q (w 0x2c05741cb8016 0x960128182815f 0x1f9a005c00b1511 0x18820c1c7e90082) (w 0xdac40041db8516 0x786440882f0fce 0x20c43f485cb0339 0x6763aa8ef310ae))) (q (q (w 0x79647988bf06f1 0xf841bf832702dd 0x1b6036886683cf 0x21d20f4ca3710ad) (w 0xab2100c5190b92 0x816788888f0892 0xdac41f84af0fc5 0x219c415886b0ffa)) (q (w 0xa4403d42079556 0xe3c39683b31052 0x784224819c80f7 0x2aac25784a50022) (w 0x65c05e419d938e 0xe341f2871d0d2e 0x674688883d1082 0x81c03d803f0c12)))) (q (q (q (w 0x1c7432d86a31d0e 0x2aac52f81750356 0x6760998632832f 0x6ae17481050cfd) (w 0x3332103c2990b7d 0x116c2c542098386 0x87e14f8e9e842b 0x3b211cc0e10c19)) (q (w 0x70407642438d0e 0x302c65985bc81db 0x3a2440c41c1883a 0x93e2ea89c6848f) (w 0x93a12ac40510d5 0x8464942579e22 0x93c3e0426198ea 0x48c118424f8f92))) (q (q (w 0x9ae09c8b928247 0x1a3a129c2531565 0x150c192835f01c2 0x3bda070c69b0a32) (w 0x51478881c117a2 0x101443342738042 0x9de0b286e684eb 0x3262140c4051081)) (q (w 0x14dc152406380c6 0x146416f8aaa850b 0xa3c55542898a26 0x90e12183148523) (w 0x87a0a5c1cf0295 0x271a0e7c2850a5a 0x36410742859e22 0x5ae0b581ca8543))))) (q (q (q (q (w 0x223a152c269017d 0xa9e4488dcb1e22 0x1072154c37b1365 0x16f2027c053009e) (w 0x14e5b585b9039e 0x2f4c010829902f1 0x13120bcc2950b0a 0x73e2c285bb07a6)) (q (w 0x14e2c2830100a5 0x8844f481e50cd9 0x129425380c68443 0x144c61180d2855b) (w 0x2ae0558936855f 0x163206ac0d50b1d 0x2fc0ac42b39bf6 0x2c6205fc2b304de))) (q (q (w 0x21aa0acc59b143e 0x9be4378865060e 0xa02159c5910fbd 0x1f9215aca73093a) (w 0x12ac43c8c99095e 0x21d459386cf0502 0x101443b8375056a 0xd0c0e3857b02ce)) (q (w 0xad653984030532 0x8341078d7b1e39 0x36fc11d84af06ae 0x1f946548878856f) (w 0xadc1a184af0956 0x21dc1ba88750502 0x159c2df8167080a 0x29cc20182b50b7a)))) (q (q (q (w 0x10144208a73093a 0x16e42928ebe856b 0x12ac41f42bd8b7a 0x29cc15a8189057f) (w 0x1264037418994be 0x12ac42042b58b12 0x14403785d3058b 0x6262c48a730312)) (q (w 0x14c04081330905 0x26ac30481c70686 0x100c05a84390e1e 0x218c1ba85a10e9a) (w 0x14416288790902 0x6cc1578bcc816b 0x125443c87e51482 0x4ce2018499093e))) (q (q (w 0x129c43c8eeb0685 0x21dc439830100a6 0x144201844d0892 0x15dc05a42c590ea) (w 0x6240998875058a 0x297c028826310c6 0x14c0408c40816b 0x21943f181cd09c2)) (q (w 0x162424e84a5095e 0x100c12a883f0b42 0xafc02880b5080a 0x14652f80b5080a) (w 0x20643b840510d1 0x2d63f284050fc5 0x21aa099c27510e9 0x21e20e6c8630302)))))) (q (q (q (q (q (w 0x59c52f425584aa 0x20fa13ac0510806 0x1cc74242818502 0xe0c0f584ab0762) (w 0x2e2453c81150482 0x1c3c36386971a4e 0x2f742c48a41042a 0x12b405a82bd0ace)) (q (w 0x100c0c482750102 0x12845558a7700a2 0x1b7c1ef405194c2 0x6245ee89dd0e22) (w 0x13540698a410896 0x14413a808104aa 0x144252828080a3 0x6c37482b280a3))) (q (q (w 0x1f6462087f68037 0x97c0bb401b8036 0x246cb81028313 0x24c431f80688013) (w 0x53a081cae9046a 0x159c76b4107820e 0x7ae14c8021056e 0x7ac0bcc17902cd)) (q (w 0x6ac31940f181e2 0x35745bc84628357 0x8c44c080d10c92 0x14f2068c1c9047a) (w 0x4e44a281c30d5a 0x11244da41eb8892 0x7cc08987da84eb 0xbb42698df30b96)))) (q (q (q (w 0x26ac6738d8d1b12 0x102c2d7871d0cb6 0x3820f9c9a506ea 0x3214705808509a6) (w 0x20c2042c69b0b96 0x36346c480851be6 0x1c7c32d89ab09ee 0x2162d7871d0e36)) (q (w 0x20c43ee81c700c5 0x3864198835101e 0x4041d6808711a9 0x26ac31d8d8905ce) (w 0x172c38e8c850cb6 0xa065218c8b13da 0x362c3f68de3103d 0x3846458281112e))) (q (q (w 0x40444642819486 0xa0444087e9111e 0x2c4042840301c2 0x2c2452180d303e6) (w 0x2aac2128f11049a 0x15fc10b84af094a 0x8424e8c8b078e 0x70c786838a810b)) (q (w 0x1fa44478803111a 0x18a058c81b1102 0xe0c59580b117da 0x12bc2bf82171916) (w 0x12741e38021094a 0x1a0c17440e19e22 0x16bc319840b01ae 0x277c36185e111e6))))) (q (q (q (q (w 0x34c55580e10fea 0x322c1c18b2b0162 0xf1c01084a5095e 0x206206bcf11093a) (w 0x2c406b8b7100c6 0x85c64583831656 0x8425284af0afe 0x2a5c788849d078e)) (q (w 0x55a031c4af010a 0x70c31a81410a7e 0x79409c811b0136 0x1fac40e8883100a) (w 0x2c40698aab00c6 0x322c04283831656 0x1294257857f042e 0x3c4424e83c70042))) (q (q (w 0x4e40e189f680c7 0x1fb440f8807152a 0x2c45558063112e 0x322c04283831656) (w 0x1294257857f042e 0x3c4424e83c70042 0x253c12889fa80c7 0x38143fa88190fb6)) (q (w 0x2fb4149881f103a 0x2cac06980b100c6 0x3c4464580850706 0x1294010849d1556) (w 0xf1c2bf8217095e 0xdd447981aa80c7 0x2164ef838b0d86 0x15fc01080b71555)))) (q (q (q (w 0x18c3958da9095e 0x1f7204dc3c70e66 0x322c5558f11073a 0x3c441ce40b18042) (w 0x2de0108c8b1556 0x20cc178899f1d39 0x70c51580850d9e 0x203c57188310272)) (q (w 0x85c08d80b70e7e 0x440588c8b0afe 0x4678880211556 0x271c00881e10df9) (w 0x28c71682491b3a 0x15fc25284af0136 0x1ccc788849d078e 0x1302008c0211556))) (q (q (w 0x1b0c47384bf02d6 0x460088f0e8137 0x1942058c573107d 0x2de08b87e51c02) (w 0x5dc3258d771ce9 0x20f41b980750c22 0x97c23b8bed15c2 0x27a206bc7f90f86)) (q (w 0x29440040e19616 0x1ad40db88848203 0x161c332846902fe 0x25e468787930c6e) (w 0x1bcc02583b900ea 0xdcc64585c507e2 0x162466a81c3080e 0x2c0848b0c822f)))))))) (q (q (q (q (w 0x169427484e70e42 0x1464135825b0ea2 0x60c10d8b3f0082 0x70c08b80a3138e) (w 0x12940198cd517ee 0x322c2e2858907e2 0x12742558aab080e 0x51a005caf9095e)) (q (w 0x3c3a020c2230236 0x19f416e400b8016 0x3c6438740018002 0xc42538ec6822f) (w 0x210a08bcaab022e 0xc44e380c1094e 0x30600585891556 0x15c428c8947131d))) (q (q (w 0x211442487f90f86 0x45c060849f080e 0x2aac2e28589095e 0x30fa060c00b15f2) (w 0x2aac2e283f1092a 0x2cbc724411795f2 0x16241f8858f022e 0x30457c8aab0b8a)) (q (w 0x22042708c5c822f 0x1fa44018a850283 0x271c55580a90ae2 0x30457c8aab0b8a) (w 0x30608b870f0d8e 0x51e3fc80750f85 0x304018849d1e2d 0x2be408b870f0d2e)))) (q (q (w 0x171405540c18016 0x2c0608af91556 0x12bc2c48ec68183 0x211208bc4a71556) (w 0x55e51185a50a32 0x1c6c4f7870b01a9 0x2aac2e283f10e3a 0x271a06ac00b15f2)) (q (w 0x45c01980d502ae 0x2be455585c50b12 0x20fa06ac0c100a2 0x1a4498828b1232) (w 0x8d40e483c3092a 0x22f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,450401748809777156),(1,77077470577593456098975911),(2,8265006135667210870913),(3,76171182126845788119433300),(4,564556275217265765028449157271),(5,9372067508909184622677),(7,8855193830495250989109),(8,16711950460),(9,41784394973193),(13,4056957344113280236011570156388460),(14,864790645331746945),(15,9187546031027096690856),(16,17114800353),(17,968380584794800279),(18,115758337013816332464611413),(19,9408911464061330014423),(20,9372081033455855018165),(21,72544293802866783334760608),(22,631424684338825108086054199478),(23,41875732781496294787136772325757681791),(24,1121523315238166681),(25,76776087826070364308807848),(26,102763306808173853818896461),(27,11275534473),(28,38387564200851428122222677),(29,109963377565783),(30,292183471533013031491092258841),(31,188421),(32,2048763558144870243546414023254041),(34,69823066997088299727077529),(36,14020097521897922273333),(37,819747501359177781),(38,77077839584549566758051999),(39,123160269340847),(40,1121519466879885407),(41,9408897949963040325815),(42,67708000228597907930349720),(43,569503197567893722146087116853),(44,123159664369750),(45,5050884556652496768608234735157400),(46,4868357730334662672073527149363250),(47,75264118741659109865881764),(48,13423149193),(49,9335174021312796868760),(50,1711436583045472316),(51,319492),(52,564556275180358766082416378007),(53,1121499673590669460),(54,1035953272982888534),(55,1135039060378656893),(56,846777347407585433),(59,151736094490645),(60,8855473106448840368230),(61,31243054418378728048094647246271531478924432695318),(62,873797844385112213),(64,1053965472469172319),(65,76775977105052084391551144),(66,19608405122491872973031583873707089924),(69,152835740336151),(70,152837887819799),(71,3121493),(72,873798943896707223),(73,855784546662342809),(74,21270183513564692870294125086991900722),(75,93695551328666912121307177),(77,13171470723968439959556),(78,9408812373322172489902),(79,72542928739290730124394604),(80,4),(82,2535593388461611236051994324672537),(84,9371954894728305049718),(85,628948804444649720232811692157),(86,255045269911684715733108301849),(87,13023865240132715225092),(88,117661166985335),(89,2393557092255555536843496365391880),(90,1008923975550230568),(91,304924905884309423698537924517198947942465),(93,188420),(94,948292296817183395550096695300),(95,174245343241695054649315735605827223101444),(96,76775977105064730251206741),(98,1121526615115612389),(99,616561847343018573319527268505),(100,9187546031027096690869),(101,126458200129655),(102,131950053417085),(104,41543425767695390326904899190176120984),(105,136905305702511),(106,628948804444717296767210594389),(107,37887541634855371220852651896320352321),(109,1035933475398148160),(111,631414104356119398584000209048),(112,106691872982036585170411545),(116,3925105398290566260357606470201452433378574340),(117,594275903472692379218999115873),(118,41785804431364),(120,42374193279916242702466579229075374232),(121,844351277974711140780373540956),(122,23204115255306453077197344148880429790403623108760),(123,3186692),(124,89464679908399735604805657),(125,106392851400230936121114656),(126,8518876981115259980619280447586308),(127,1008894837821505688),(128,310367428797394427747201599203087028224025),(129,5050884556953953460260796898861224),(130,3219460),(131,1035923583082487973),(132,508960089642991620),(133,5100634116),(134,9408979017505716224192),(136,76775054650744362369351808),(137,4722938493904699932727),(139,4259781292542601583918889747630514902274138209),(143,9187559539626552590465),(144,16711983216),(145,824258248953847956),(146,37783101241484724075405353),(147,11363536653766646636548),(149,61662153604879651886669980),(150,75264487744119319760928936),(151,5050914271747132946340362386317480),(152,4746559270637436962859685580898359),(153,1035951073959657567),(154,841859678613286416544938213429),(155,13134568225872584212521),(157,56077777690628),(158,125357748215907),(159,309516143314092372867261571137),(160,7221107340231449885894450310717481),(161,792354168956826382205434101820),(162,631425893781167082972886253758),(163,900818891721842709),(165,7896035226495579611288),(166,292186493995163040600390279209),(167,1035923583082487970),(168,326708294968913791801607193510714001784914),(170,314472436869256960633098338369),(172,76473782543654718807998652),(174,454910296239546405),(177,1130507972356939926),(178,8376907545761727842981900853067780),(179,140203504943297),(180,61576946524204),(182,4746529556447687467993549469286450),(183,54980682227716),(184,5111736737222907940615625984843862),(185,792332405635386348857050251317),(186,1144051209583722625),(187,1866199586675567109017255218135060),(188,77078208537453686466994344),(189,569508035411300779773693984918),(190,5050884549397945726740480042270872),(192,4612194981816908390436),(193,69521647099813353877282856),(195,11678343333),(196,1866199586675567131535253354987540),(197,70728802032010650830323800),(198,1080961229026295973),(200,1042376646386529518625174773764),(201,3624075287),(202,1067478467288015010),(203,2832533601332347776102784028616287844873723954),(204,1080961228892078247),(205,61151384142318177991750863846902505537),(206,13208400242012121243652),(207,846786653651262990050719612952),(209,93700237423233158239027318),(210,1035932928931324066),(214,309520676712115436784521322548),(215,69276682502246),(216,342302711490060292),(218,1029997245735304188209695965188),(222,1035941177416278210),(223,15385071002865149583413),(224,9408965500658379243678),(229,58828905611268),(230,594278926598650421318100107300),(231,631421359829732683597636952278),(232,8855247895681079173232),(233,139103993299137),(236,1531272257656758277),(237,57730561759597785763995686),(239,1042383296179572205836602613801),(243,7018555552316805917903817047425028),(244,126459138826324),(245,2776736802618277308124211073252103805253001252),(246,762639979170302874848474865714),(247,1135039062526140500),(250,1445711010085642281),(251,12885581888),(252,911184321403635589789181026369),(253,26598581893041405328302085),(254,11806492703664235782176),(255,1080987064529313876),(256,8486511151149948477551),(258,1121522766354186339),(259,1148548761762930871),(260,6715371503096569421861),(261,71939609631215274062962839),(265,7379508360988020375608),(266,14020579463684980449372),(271,140201558532279),(272,2292184663154700357761582435213337),(278,1396185707231764502),(279,5152348603290967173475381256396885),(280,824258248953856148),(283,9408708775686329204905),(284,277),(289,7114162251),(291,103371570112087107769737303),(295,8855446067260433637400),(297,96718788444613292190933017),(298,1080987070233444447),(299,136897855496257),(300,4722938488406671867926),(304,1135044011402723457),(311,114857251103392190467678294),(313,631425893818128127314141823182),(314,292187098531873335008697925673),(315,7484481523201054344328221796483076),(318,4624919286004475925474674144460864),(319,626466575439337518188859728020),(321,138551351550132),(322,2039920),(323,326709956828496401246558414444677229412388),(324,1139515166913585255),(328,17046183999),(330,140203504885953),(336,7010591510958326423711),(338,1769983378134114308),(339,1035951072483483750),(340,1126029113821667491),(341,1711438235534368828),(342,75264081888720952017477785),(343,1148554810285080687),(345,911184322289327013202685182060),(346,1121523313694220413),(348,7121303499498463723668),(349,136904499863652),(358,76473745627645272904966325),(359,140203505017047),(361,864791195288797241),(367,140204713033918),(368,15385485377462717923410),(373,75264118597542821405933727),(384,140203907703006),(387,1711436585461653601),(395,67706635115487758793293976),(404,106390194929471083827011653),(410,579423644872968871941230829630),(415,5111761489374232642386802957320276),(416,76473782480591128341561539),(423,136903694753961),(438,1040435979809480854),(443,136902688120985),(445,14363025571),(449,136903694753973),(451,12544348973408136634373),(456,54407860673282948014211112),(460,1004422027338637506),(493,136905372532838),(510,123160135041197),(511,9408965506706834194615),(516,945858734049718605652673159230),(525,139653010940118),(537,819754098428944425),(540,1711436585461522497),(552,75566313280557171493740712),(554,39881505382411488309294211318437298278),(557,128658162294893),(580,1040449724778733747),(583,5132068672287809294932465111531700),(593,9261233903387966488735),(605,136904701280308),(612,1071986469458493610),(626,13134590743870720876589),(632,292184982727135990931844948009),(634,132507057873052),(642,3121521),(648,864790095777169465),(661,131954885189744),(687,567621563939461498816280772805306570416210),(688,1945619916787433522),(726,4624840050586488097396613553307732),(747,15532689993650122932274),(752,3383679),(755,14093889002891899494455),(757,1148524020133961878),(759,3547457),(762,111527576260495101869236249),(767,1909591119768469554),(771,1860051523867394098),(772,1896080320886358066),(782,4612122903329129291801),(784,35666927609799265789337638),(785,58490575604183887243813445537062649942),(786,1715923141249351754),(788,1544799549951459378),(792,29622150964808873643794457),(796,3449129),(800,136903627645081),(802,1927605518277951538),(807,3449141),(810,3547445),(813,3449143),(816,3547447),(817,106390194929471083827011616),(818,3416405),(825,3023169),(828,3383643),(836,1121528813400031321),(837,139101912670389),(842,2596388618048186522742979423543321),(843,3449173),(845,3481969),(847,38386789365533939371253785),(849,3449175),(851,3514711),(853,3416411),(854,1878065922376876082),(861,3514721),(862,1720444884563533889),(867,3449189),(868,626473226597619456475124990132),(873,3481959),(887,792320314347832161333032591385),(898,594280134270285107464508178488),(901,3416445),(914,3137889),(917,136903694753975),(919,28412966877251568434323481),(920,1245208),(921,2064508),(926,136904567160896),(942,240188780772717486579110027289),(944,14056950462804281188405),(946,316951037030890314055996055577),(948,12618104424505583263766),(969,5608206545964795052037),(972,5172631014103618509052995293323432),(977,846827762516191716340669808752),(979,631424684154186520116147323030),(986,1076483471210889374),(1080,76776087785532471916544086),(1117,139104127639708),(1122,195729781497861),(1124,1148555359436914895),(1126,37222724763337182764857828372394950711),(1129,3481957),(1132,2393596712382105876910734964047910),(1136,849262534061870622733127458841),(1139,3383659),(1141,7768479826514356864339480251113497),(1150,1121496924677259414),(1151,628948803854353914822043017369),(1152,11806488226453558566953),(1158,139101912703165),(1165,4868347826210328264186060835045488),(1167,12987079853770187407440),(1169,4686036009553343774785),(1170,616561847342982539574571638920),(1175,1711438235534327873),(1176,1121500773102297238),(1178,136903627571353),(1179,136903694672053),(1180,136903627546777),(1182,1572928),(1183,136903694655641),(1186,16711876665),(1188,3383639),(1189,103367511432038939215175750),(1190,14093889002891697987639),(1192,76170591641841356862111800),(1195,77077802691061419875950755),(1197,136903627448473),(1199,140203773485214),(1204,139103993299125),(1205,7121298996998348021926),(1211,93696436785893249061896230),(1216,1121499673590669476),(1223,1531277205324603417),(1224,1711438235534458977),(1225,12544200349672563974164),(1227,869295345141883030),(1228,1080995314088116392),(1229,34156102471260893316792361),(1230,1711436585461710945),(1232,111225898279995991998865449),(1234,128658297356387),(1235,4624919286004549640364786031722578),(1236,4612082381927599218713),(1238,5050773132073072322058140546588775),(1243,13208364209366475661353),(1246,871548476862227120910439555097),(1247,140203706269907),(1249,1387141674337476644),(1251,1966192),(1252,3121505),(1253,316950432568012046783952158752),(1254,14093889002893308837953),(1255,4686036009553142448193),(1259,8855400996625852317761),(1260,9187347847901326213280),(1261,1603372184301772898),(1263,13134590746069744132137),(1266,140204713033950),(1268,96718234970215894479085593),(1271,1896138602788225044),(1272,1148555359705424094),(1274,6896266883173733652932181782749188),(1276,1720445434923302967),(1278,84),(1280,1753174),(1281,9408965495710039859374),(1282,109964048179253),(1283,1148555360107946191),(1285,76471605598141849628164254),(1286,14020088499305169035317),(1287,114856808354493026693783644),(1289,12544348973408069525572),(1291,136903694672025),(1295,1080994218402152605),(1297,126458199531639),(1298,139652339515511),(1304,7969898772228406386757),(1313,139650863120447),(1317,9224430507026988785826),(1318,111225898279995991529365581),(1321,631425893781194104568569831592),(1327,139653010866271),(1329,38689795655735291723309097),(1332,130870573657116822674391062),(1333,14020102025498623385677),(1335,248),(1336,5050916746115980415073934231617694),(1338,136904634572902),(1340,1008923976355536948),(1344,14020102025498623123501),(1345,136904701558870),(1350,55531981561860),(1356,1474612),(1359,1121515618589417558),(1361,292184982727135989282577506345),(1363,136904567062580),(1365,2080894),(1368,8892199939423438495904),(1369,792320314938272089629398474777),(1370,1531277205526192148),(1371,4722938500501367087126),(1372,123158724812887),(1373,1139548160517734604),(1374,136904567341142),(1381,125357748183139),(1382,103367511432038939215175702),(1383,16711999572),(1384,16710942804),(1385,136904701378624),(1386,102763306790157804699557913),(1387,136904701050904),(1388,76169410996177444190814264),(1389,1080987069294575745),(1390,1387139475112828969),(1391,69519876140323582667063352),(1392,123158725328985),(1396,136903627563161),(1400,6641512467009475346465),(1401,5132068629063434812796619536637977),(1404,1835104),(1406,35667481124734009493471282),(1408,619041354937053067384743846050),(1411,9408915964910835785879),(1418,1711438235534270524),(1419,1148555359705292983),(1420,1139548159712133276),(1421,12617996332616766644249),(1422,1148555359906439351),(1427,15385116041060580737074),(1434,14020102025496744173621),(1435,1540300897455366166),(1439,1884262),(1440,7121298997547902492832),(1443,1490998),(1445,140203505017022),(1456,93696437024588977114882086),(1458,1148557008704118959),(1462,1148555359436652719),(1463,1062975419295498403),(1464,1026920782679015475),(1466,1008911878305325140),(1469,75566571647587285332476066),(1470,69520023853916902279889046),(1471,13355951676603929239626),(1475,114852675792884724252024917),(1477,6789217068525211025559),(1478,1148555358832697527),(1479,12544673229832326889492),(1483,1121500773102297254),(1488,1540284404713578521),(1489,6789217068525412442264),(1492,76775054497614274967363639),(1497,14020097521898660569180),(1499,69520023853918551547347096),(1502,58657296976461166093204769937543594069),(1516,9408879931715770310831),(1519,1603340847884836932),(1522,316950433342838351573340012594),(1523,2596457946921848287664406050299954),(1524,12080275508),(1525,12987084341975980875856),(1526,12215287859),(1528,314472437348890322047164989490),(1531,76776087785532471916265524),(1539,105014904578210),(1540,75566645439072127398961324),(1541,13825851550),(1543,35667112162819391525134377),(1544,292183471348527576355487383602),(1547,8486511180289757937703),(1549,140204511314015),(1558,75264487744119317479096473),(1560,1031425481885638804),(1565,4612122903329531953177),(1576,9408807852129016660127),(1580,841868748213638504633485402194),(1582,13134617768217264169001),(1583,13020618931),(1585,15384998937023700680772),(1586,9224444023324234539178),(1588,67706635115487758793244823),(1590,126458199982199),(1591,123159664853081),(1593,139653413519479),(1600,126456052047991),(1603,105565330767935),(1605,139653413257335),(1606,8412580087704446599229),(1614,828762948898160788),(1615,113812339941558),(1618,114856808327471428929560668),(1619,105565196886077),(1620,4169446102448839516201),(1622,1080987068757188692),(1628,76775644793424633672941652),(1629,1080969472343269473),(1630,93998151876082978835996697),(1653,1387207645035118597),(1654,6490846492924112932224395937218620),(1657,6937153601551189208745129422815314),(1658,1035933475935141951),(1663,1053967670552961133),(1664,945858734049574443185530126430),(1665,1126024165751013559),(1667,14020390286112351821916),(1670,5111761499046819854003538804736094),(1671,2393566998798442753975027784630297),(1672,123159665246297),(1674,1035933479626129471),(1676,5071218966085360156933259036893352),(1679,4746653357707716867150254787346492),(1684,9224457533572957855919),(1691,1085497267535339696),(1696,8855464099249585627236),(1697,4746648405947485938652860352675924),(1699,8634085138374375383146),(1707,13134644785966536630349),(1708,1148550411030372527),(1709,123157382692915),(1712,12544457057050414473301),(1713,1860051523867394101),(1714,846823530685482166002322702358),(1715,9372081028507381825620),(1721,767577836680365726217831694392),(1725,1080995317913796767),(1727,1035953270701187124),(1732,767593555003750291345859592298),(1734,767595368392479713289621651568),(1745,628949106528620766933215076510),(1759,136902688039065),(1764,8855446067262312685620),(1766,21269696616879568456338713690652409897),(1767,8412724209489860763748),(1772,864791194214326296),(1773,376372462254893163423398895669),(1779,316950433342793315026840731701),(1780,115457101777678693760221246),(1782,1148555360107684015),(1783,213308745646101),(1786,21269940117223319824093191733944590361),(1787,14430134434),(1790,1008910231185637528),(1795,810740296265965623),(1796,911162558709727165907366060073),(1797,61149356153914204233037550651513282625),(1799,864791194214498361),(1801,93700163600222567883661412),(1802,109961364119641),(1820,38386083223296327902744487073223475351),(1829,4543797081879934905770336326959252),(1830,60452489649752308355792961),(1831,1135039059573211197),(1833,53173988174269876161392266952647147580),(1835,8855247872040303894580),(1838,9408961000904961990831),(1839,881482223826967479481662873641),(1841,900825488791707681),(1849,16913268829),(1853,1148555359436857534),(1854,69218530291297490912559260),(1859,1753171),(1865,1148555357826056374),(1867,8539459001830422094901792951910450),(1868,136905372368948),(1874,136904567078966),(1878,140202699579566),(1887,140201558548671),(1889,33234594434208767919901843268779286553),(1907,1126025815286784163),(1911,9408965499558330638510),(1914,77078245457960134524911774),(1915,1148557009979555999),(1917,569521333927353424920846172242),(1919,4665518774182414040760486934003794),(1922,126039150807004854073573426),(1923,11274969128),(1925,1638483),(1927,200),(1928,2040049),(1929,35666927609800915056779302),(1930,9335178530961281777844),(1933,1035945574119956532),(1935,1035953272983052388),(1936,77078245430942385722540224),(1941,139104932946149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a058c0b11555 0xbd41ac835b177a 0x524048841b0632 0x34c4988b97008a) (w 0x16a42d2828b0a26 0x2aac2e281170162 0x8d40e4805115f2 0xcc68880d50016)) (q (w 0x2ad2048c0c10b12 0x163c12e806b00e6 0x1c7438d86970e16 0xfc40198d110122) (w 0x2be455585c50b12 0x35424f80c10016 0x162424a802e8067 0x2c0608033093e))) (q (q (w 0xbe57c8aab0b8a 0x2be42e284a70151 0xbc5558a230066 0x263c0cf406b8182) (w 0x12438786970d46 0x16245fb88710766 0x1ac5558a2303e2 0x3040288033005e)) (q (w 0x1da017c00b15f2 0x1a5c35d8381137a 0xce1b9870f0e26 0x2be41f889231279) (w 0x27bc38740499556 0x17c12e8073162a 0x8ec2e28981193a 0x2c24c84ab095a)))) (q (q (q (w 0x1ae57c8aab005e 0xdfc5d984671085 0x1c6c34b870b0abe 0x2e5c14585a90e3a) (w 0x394558806b020e 0xfc40e48bbd0856 0x128411d85c50b12 0x12ac39583b1095a)) (q (w 0x12424c840706e6 0x2be4555802f0016 0x2aac2e284ad0152 0xf6a005c02f15f2) (w 0x2c2b8802f0956 0x1a543e1400b9556 0x272a017c37307e2 0xbe1f8802f15e2))) (q (q (w 0x1f0a024c4a50425 0xc5cb828b1876 0x2be40058235094a 0x1242528ae080d7) (w 0x8ac3ef404980d6 0x12425284a70f86 0x1f7c11482128093 0x209c395812f0ff2)) (q (w 0x385402484a10f86 0x12625284a715f2 0x12602486410559 0x1c3c2c9899d1c9d) (w 0x16240ea81350d2e 0x1ae1b98af907e2 0x12c4756839b132d 0x210a03bc3c1171a))))) (q (q (q (q (w 0x1b1c08a809188da 0x1c3c11a8c9d0163 0xe0410a87f900e6 0x1ac03b80f300de) (w 0xdcc57c83f10b12 0x26941e083b115d2 0x1240058b1708b6 0x37b45038a0280ef)) (q (w 0x6f203bc00b00ee 0x2640a783af001a 0x159410f8c0b0946 0x35628882128183) (w 0x85438786c70121 0x41c47e8069003a 0x35411a805f022a 0xfc40608525040e))) (q (q (w 0x159c1d88ae915f2 0x1dc2c2845b134a 0x1241e0800b095a 0xa7c08180d4803b) (w 0x2ba4024801d1ab2 0x1dc2b383c10762 0x35200ec00b095a 0xe6c2da8a711262)) (q (w 0x12b400e84170832 0x159c1e083b115d2 0x8c200ec00b00ee 0x1cc387812d0162) (w 0x1fe41c08215046a 0xfc42c480f300de 0x26941d8837315f2 0x161422d801d00d6)))) (q (q (q (w 0x2ba41e0800b00ee 0x37f44ec405f8092 0x25ac04c8161046e 0x17c14c84b102c6) (w 0x2c03b8567003a 0x761e08ae90092 0x27202fc0490961 0x8c10f829f05e6)) (q (w 0x48c0af88fd172e 0x1a5c1c080730462 0xfc41318b150e1e 0x8e005837315f2) (w 0x1fe409a808f1669 0x3854413805f0046 0x2ba41b98af907e2 0x74395858900de))) (q (q (w 0x283472b8c8c8047 0x162403789910b1e 0xd405f843080bf 0xee407381b309c2) (w 0x1ef43ec87391002 0x77c3dd403587e2 0xd41368ad51ca6 0x1a5c35d85ef138e)) (q (w 0x17c38787130e2a 0x1bc1b98af907e2 0x60201ac5110b12 0x20c43fb87dd0236) (w 0x2be401a8835105e 0x20bc0c08830806b 0x24dc01a405f906a 0x2ba40248023095e)))))) (q (q (q (q (q (w 0x352011c01d0e56 0x12b42558689126e 0x2ba400e872b0046 0x209c2e9802e803b) (w 0x2be450b84ab18de 0x7449b8ca700a2 0x75c5f240238e56 0x20c402f84e10892)) (q (w 0x1624037826d191a 0x2fac54689f4805f 0x1b41d9894b03b2 0x1c3c35186971bce) (w 0x1bc58a87130d76 0xfc401185890e56 0x74028837315f2 0x2b3405281928093))) (q (q (w 0x1a8c3fe88010766 0xca035cb150e1e 0x327408a805f0472 0x1c3c34b838100e6) (w 0xfc42c4806f162a 0x464085403386e6 0x12bc0e68d570fc6 0x3444433874910ca)) (q (w 0x1ac11a80330766 0x12438786c703e2 0x1624395806f162a 0x740288af90046) (w 0xcc49b8d7e8067 0xce01189c70092 0x252c0ec89f517d5 0xca40b740498766)))) (q (q (q (w 0xecc0ec8a1300d7 0x11940288af9157a 0x1c4c34b86bb0066 0x1cac0378b150e1e) (w 0xce0118589003a 0x1de39582630e79 0x98c4c0811500bd 0x1dc653805f84ba)) (q (w 0x1de395802315f2 0x13845098bdf10cd 0x23c0ae846c811f 0x276c4c0408f89c2) (w 0xcc2aa808f1e36 0x138438786970d8e 0x1bc03b8b15138e 0x74011872b0b12))) (q (q (w 0x1cac141402395f2 0xcc78f80230b12 0x8e49b801d00ee 0x23e55e857714e9) (w 0x7403b80330046 0xe1c035837e8047 0x1c3c38986970d76 0xdcc1f885cf162a)) (q (w 0x1ae06d882a8067 0x32a03bc2671e35 0x8c00e8091879a 0xb0c63485ea813b) (w 0x8d4131806b0532 0x27403b825d0392 0x3c203bc01d0016 0x1f1a04ec4af0956))))) (q (q (q (q (w 0x39c058c7cd0aee 0x27403585d31396 0x14457c83f1079e 0x2c01183b1003a) (w 0x8c00e809100ee 0x147c58e882680ef 0x163c22d85d30b0a 0x3dc6f740918b26)) (q (w 0x1c3c4f78609038a 0x48442184490122 0xdcc57c83f1138e 0x211405180770016) (w 0x8c1e68741003a 0x1c3c351819e8123 0x2be404885cf162a 0x1dc1d8805103e2))) (q (q (w 0x8c1e6883f0146 0xa943094091803a 0x2b341f083270116 0x1a5c351867906fe) (w 0x2be41f8870f0e12 0xec402881f106e6 0x7441f80a300ee 0x24401183cd0e82)) (q (w 0x211c25381788117 0x22c1838b871086 0x98c4138af90b9e 0x2c01183cd0122) (w 0x6e405c87a68117 0x22c4e382c30376 0x98c41382990582 0x8fc1e6809104ba)))) (q (q (q (w 0x5f2045c0230016 0x129425580350392 0x8c1e7809d095e 0x246005801d0116) (w 0xa1c06f805b0f31 0x2edc02f8115020e 0x12ac01a806f0392 0xfc42c484af094a)) (q (w 0x8c1e7809d15f2 0x24414f801d0116 0x379c74c405f8016 0x3bfc56f85d3027e) (w 0x2be42c4803515b2 0x1dc1d8805106e6 0x7404583cf013a 0x8d401182170016))) (q (q (w 0xe1c0f34035847a 0x1c3c38486970cf2 0x341a03bc37307e2 0x2b62048c7f70ba6) (w 0x119403b8091141a 0x17c10b8235006a 0x14457c83f10b12 0x8c1e7809d0762)) (q (w 0x76005801d0116 0x2b4a011c3f11949 0x10ac00e8ad701ce 0x1c4c35d8c6f00a2) (w 0x271a01acaf907e2 0x12741e7405f8932 0xd4045c72b00ef 0x12641304035803a))))))) (q (q (q (q (q (q (w 0x740458589006a 0x24604582b4806b 0x7404580351a0e 0x319205ccaf907e2) (w 0x61c50785850a52 0x126405c8e5d1302 0x2c542c5825d09a2 0xfc404580350122)) (q (w 0xd600e800b15f2 0xeba045c4951949 0x255c17c8df70416 0xc71c4091843e) (w 0x72424f8931172e 0x14c40484003846a 0x39747568003043e 0x314424483ae8007))) (q (q (w 0x302c1b6804d1bee 0x14c42998b07043e 0x2e65ec8eac809b 0x2e402680910b7d) (w 0xd600e800b006a 0xaca026c5bf0015 0x3934413409188b6 0x34c22d809e8173)) (q (w 0x127424f85850932 0xa6410f84951192 0x13600e800b009a 0x87c02285670b79) (w 0x8fc005804d0a62 0x592022c01d006a 0x211c42187090896 0x116c4e3899d0e82)))) (q (q (q (w 0x125424e849901a6 0xdcc57c83f11696 0x7401a803100a2 0x34c05c40358016) (w 0x116c24c849f138e 0x16d424a849d07fe 0x7402280350532 0x34c00d401d8016)) (q (w 0xb3c49c849508b6 0x271c0718c9f083a 0x127c24e801d0016 0x6e57c89c70b9e) (w 0x116c5f2813d108d 0xd440e3857b005a 0x704408883f06a6 0x173c00d8641092a))) (q (q (w 0xdcc57c83f1138e 0x16d4071849d003a 0x24200dc4990016 0x12742c2802d892a) (w 0xb201ac5cf093e 0xd44f8802d8b9e 0xfc404587110d36 0x12644e385cf055e)) (q (w 0x2c24e849f0036 0x71c2eb403595f2 0x1c3c2bd88471086 0x125410a883f1022) (w 0x173c01a864102ce 0x127400d8499138e 0x2c1b98af907e2 0x1414016401b803a))))) (q (q (q (q (w 0x127c24a80d3042a 0xacc2708842805b 0xb0c0c78998806b 0xb4022c249058e) (w 0x39ec2de87b501ba 0xfc45a585bb093e 0x173c29c801b0016 0x112c5f3401b95f2)) (q (w 0x20440e388471086 0x7424a845b107e 0x6c2c28af90b9e 0x1904016404d8016) (w 0x1342c285cf0a72 0x2c57c83f10036 0xaca00dc49d00be 0x85438888490d36))) (q (q (w 0x162403783f108b6 0x1a6c0d78034805b 0x162403780230e22 0x2be424a8849096e) (w 0x127424c84810b42 0x125401640238016 0x2be424c802301a6 0x8741094023893a)) (q (w 0x7440887c30ff2 0x16fa016caf91c2a 0xbe417b83991d7e 0xebc14e8008806b) (w 0x2612089bf0b7e 0x159c24883171681 0x106414d8b6d0ac6 0x127401a80091d5a)))) (q (q (q (w 0xb1a004c2410706 0xebc5c580d9031a 0xa7473d85650ace 0x14cc2458ead1816) (w 0xb412080090a62 0x6c0118499093a 0x127c24a800b003a 0x126424e81508013)) (q (w 0x741b98af907e2 0x6c0048c6f00a2 0x8c03b83828047 0x402011c0090036) (w 0x204401d87c30eba 0x126424e8d0d107e 0x7457c83f10b12 0x6c0048c6f00a2))) (q (q (w 0xf2004c023092a 0x31bc6798c6d0892 0x741f883730012 0x263c349894900a2) (w 0x219200dc73115f2 0x74253801b048e 0x2be44c786931292 0x12c4d4401b8e62)) (q (w 0x1cc4637801d0036 0x8e6bf86308037 0x1fd43fe8c6f0012 0xdcc398801d0036) (w 0x11940b7402d80a2 0xdfc1f08327005a 0x2c6c35086650d56 0x6c3fa87390ffa)))))) (q (q (q (q (q (w 0x2be41f88c6f0e62 0x6e00e805106e6 0xb61d9826d0065 0x1ad407482710065) (w 0xce2e783b307e2 0xdfc5408a6b0001 0xfc401986650e16 0x62e783b306e6)) (q (w 0xb400084a50e81 0x48423280a315f2 0x2af4553801b00a2 0x9bc0368760805b) (w 0xce63688150ffa 0x283418387510001 0x2a34024400187e2 0xe1c6f383b31296))) (q (q (w 0x1c4c34b86a30d76 0xdcc1f880010e1e 0xcc54c83b30b9e 0x28c01682850a72) (w 0x16240288c6d0036 0x2400e837315f2 0xa5425588268003 0x2834133859308b6)) (q (w 0x2be41f886090e1e 0x189200dc00b06e6 0x134426785930622 0x9c2dd81a1194e) (w 0xc0428f84031d5a 0x111c4d28585052a 0x20442bc8844804f 0x740e2801b0956)))) (q (q (q (w 0x2be41f88373004e 0x2c00080091532 0x46c25787da8037 0x206440f81811022) (w 0x9e00e8af90af2 0x1b1c2578c5d0fd1 0xc1c270870f108a 0x2be40138881111e)) (q (w 0x15c41840278012 0x2f944d28295095e 0x1e40e184e1108a 0xfc440d8881111e) (w 0x74005837315f2 0x2a6400d80270012 0x8245f2402d8002 0x11242e784e10302))) (q (q (w 0xdcc57c83f1138e 0x298c4174033803a 0x266c4418295005e 0x2dc43f38d41110a) (w 0x2be41f880331032 0x2400e800b06e6 0x454c801b004e 0x2042017c4af005a)) (q (w 0xce1b986090386 0xcc38783071091 0xb401788430892 0x2a6400e8af9004e) (w 0x74752801b8036 0x2453a8579004f 0x2453a402d8036 0x33ac050402f8036))))) (q (q (q (q (w 0x341c0e1870f0c9e 0x86c3ee403387e2 0x129c01380330432 0x6c57c858904c2) (w 0x49a013c01b0942 0x3044384864b00ca 0xe440c5844d1ac6 0xfc40e2879304ce)) (q (w 0xa54017802d06e6 0x12c2528af91c2a 0x129c00e80010c82 0x2a6400d800b004e) (w 0x1eec30e87dc8003 0x9e00e88108037 0x56a016cc3b1061 0x88c10180a702d2))) (q (q (w 0x1f7c2bc81c70272 0x174c2c9838104d2 0x1c3c34986350cb2 0x181c3e18f0517ca) (w 0x71c42285790c12 0x12844d2845b1022 0x741b98af907e2 0x1a2425685390012)) (q (w 0x20ba017c0011272 0x1f0c3108c3b0892 0xce1b985790272 0x6c019802d0f99) (w 0x16ec1458d29004e 0xc0428f82d31d5a 0x24e40178585052a 0x12b4004801d15f2)))) (q (q (q (w 0x301a00dc00b0002 0x132469b8461030a 0x244224027898a 0x147c01385ba805b) (w 0x9e18083510b0a 0x65403e82b9193d 0xbe2b5846108be 0x13d401782a91495)) (q (w 0x16ec0718ef5004e 0x742c283010a3e 0x6c0058001095a 0x1f7c6ab8136804f) (w 0x71c30386c31086 0x2694408845b06e6 0x31b4256802d004e 0x128400d801d0012))) (q (q (w 0x394061401b8956 0xe04215808700e6 0x238412340278ed2 0x71c04a87cb0fce) (w 0x206405287be805b 0x1f340528880805f 0x2804016c02f005a 0x31b41e784af094a)) (q (w 0x74004801b138e 0x41c183b115f2 0x41c18a9f0067 0x16dc0778044806b) (w 0x31422981cf0f6a 0x32a4423403b82ce 0xf640888450fbe 0x271c1b984a70076)))))))) (q (q (q (q (q (q (q (w 0xf3400e80090036 0x400583830066 0x71c04a88428017 0xd400588451022) (w 0x271c1c18033079a 0x7400480010036 0x6b441f400b95f2 0x14463681d5104e)) (q (w 0x2be400e80090002 0x1aec01340338016 0x1c4c1d986970d46 0x12bc65281710e1e) (w 0xfc412283cd094a 0x1444e38c6d06e6 0x7400480010036 0xcc005858915f2))) (q (q (w 0x31b4252802c804f 0x74004801b138e 0x9c637803315f2 0xce2548032805b) (w 0x2940e380950f99 0xb401989a7005e 0x1444e38c6d06e6 0x2be400e80090036)) (q (w 0x260138c6f0016 0x20ac31189c90871 0x2c0138c6f0012 0x6c02889c707e2) (w 0x2be44e385cf15f2 0x541c240098036 0x1c3c34b80a10032 0x173c1f8858f06e6)))) (q (q (q (w 0xe0c49e8af904c6 0x600480010782 0x30c45b78073171d 0x478740098252) (w 0x400d89c68003 0x8424e8bf68003 0x60c36381408017 0x3c0e8870f0ae2)) (q (w 0x2c0668267162a 0x2aac01484af093a 0x12ac00085890042 0x2fa42784001894a) (w 0x10cc02587d88017 0x60008f0e801f 0xab4640401993fa 0x182407e401b9446))) (q (q (w 0x2dfc56e81ca803b 0x1b0c36588e70caa 0x3a4c139402793be 0xb6084842e8053) (w 0x16045b288c91ddd 0x1a2c0388e7c805f 0x4aa019c2330392 0xd60e4868b00e2)) (q (w 0x78a01dc1c902f5 0x20fa00ac015002e 0x1f0a00bc519156e 0xdcc20387f91d86) (w 0x1260558732808b 0x1a8c35d87690c45 0x3fa025c71d0e42 0x18a41c7404d81b2))))) (q (q (q (q (w 0x15d40cb405786ea 0x17e2408aab168e 0x19641483e51059 0x70c5b0805f0275) (w 0x1ec01f83e50ff6 0x253438e86a30cb6 0x3a1c2bd8aab00ca 0x17e0a98059168e)) (q (w 0x1ffc0e1849f032d 0x2d1c02c857b00be 0x1be731842a80bf 0x1c63dd8ba10fc5) (w 0x1de3ee8e5f1065 0x1ccc03cc0011079 0x1f62bc88d880f7 0x42014c5810051))) (q (q (w 0x69c16f40198032 0x2aac4c08733020e 0xa3c12e8263172e 0x6cc4f486ef0516) (w 0xec1cb84508117 0x8d42c0857f025a 0x249404587c28123 0x209c3ef80610032)) (q (w 0x98204acf11138e 0x249404a81750122 0x25678880610032 0x27e788801915b5) (w 0xdcc1f2814702ed 0x1fe40e2825f19da 0x209c04f8019018e 0x6478a4095812a)))) (q (q (q (w 0x7e433980948147 0x34c05184d1016e 0x1ec5708581162e 0x2567888019018e) (w 0x29600c80c70a21 0x2be2053c2cf1e41 0x5d405440ab8032 0x2e61f2883c816f)) (q (w 0x21c34b8d611c95 0x273412c883d0e3a 0x25a405383e31556 0x91405584050b06) (w 0x641c4849d1a22 0x9da05fc93f093e 0x1d0442189a10896 0xf9467f88470fbe))) (q (q (w 0x34c062c83d0183 0x29c14840cb880a 0x3940658583017e 0x127474380ab0032) (w 0x125424f8f11138e 0x160c05340bf8712 0x178435e80cb1556 0x101405f80fb0d66)) (q (w 0x3c444e38e870156 0x127c00c849d1a22 0x12744138389092a 0x3c4424e801915b6) (w 0x2b6c0628826817f 0x127c24a80a701a6 0x2fc2b98aab0b02 0x101400c849d138e)))))) (q (q (q (q (q (w 0x3c441c48e870156 0x1f7c1298826817f 0x1bc35f85ef0f86 0x101424f883d07ca) (w 0x6405f8c6f0156 0x3c444e3849d0712 0x2fe00c8f11023e 0x2fc3998001159d)) (q (w 0x646438950817f 0xcfa062c7330002 0xf9c4e3885509c2 0x98439980010156) (w 0x32e24f84950932 0x126406582610091 0x18406589250006 0x214424e8019093e))) (q (q (w 0x12605f87330002 0x20f2030c0bf1505 0x2ac16780bf845e 0x2fa065c061093a) (w 0x18424e80ab0b42 0x1f7c67f8df4817f 0x97456d88270f86 0x1604001815905a6)) (q (w 0x32c24f80bf1556 0x3c440558019093a 0x18449c80610092 0x1ba001cf11138e) (w 0x1c8435d883d07ca 0x2ac2038e150b4a 0xe24a800280c3 0x34c79580cb0509)))) (q (q (q (w 0xe02480031e22 0x10e021807f04fd 0x30a024c5ad10ad 0x21c03980e5079a) (w 0x9644c9842b0346 0x12403683b307ca 0x1a5c32d86bb0226 0x1c743908e8714be)) (q (w 0x2ac78889c70812 0x2aac00c8175048a 0x2d1c001893918e6 0x273c41440499486) (w 0x1fe3998e730002 0x368c5cb40bf8032 0x22ec2b48b0105d6 0x160c0218d190552))) (q (q (w 0x31cc0248a5f017e 0x91400180191272 0xe442240439556 0x271c41f883d1086) (w 0x23fc78880ab1556 0x12600184af0032 0x27f205fcacb1089 0x2d1c05f811306e6)) (q (w 0x10c25784070092 0x640ba80030156 0x2dec01940439556 0x241f081a30622) (w 0x1a5c2c1824507ca 0x1c6c355871d0cb6 0x3c2c00d84071a02 0x114c06484a71e22))))) (q (q (q (q (w 0x640ba8043094a 0x20f405580031556 0x101c03f8043094a 0x6455580430036) (w 0x3022004c0030156 0xd4401a804709fe 0x13c0e0801b8546 0x144c14482af1dee)) (q (w 0x24e44e38585048a 0x3cac0018f11185a 0x302a01ac0190012 0x13c07185b70036) (w 0x1b3c0ce401b8b0a 0x1d042bb805305c2 0x2ec02b40438892 0x257c0498b47038e))) (q (q (w 0xd4021801b05be 0x15dc3a088430892 0x3c446168b3f107e 0x34447438f2b0006) (w 0x1ec12280191272 0x101441f40098012 0x2605589390012 0x6e25284af1859)) (q (w 0x2600180090956 0x17bc25784ab0285 0x20a4131892f0e2a 0x1ccc739800116ea) (w 0x3d403440358032 0x24401d8d190132 0x3c440e484af094a 0xc11a80350b06)))) (q (q (q (w 0x16c68c40438012 0x10c25284af0552 0xc00480350b06 0x1c8435d806e806b) (w 0x385442285711a02 0x2aac203801902ea 0x1c942d440438156 0xa3c2b880e701f6)) (q (w 0xf9403288570f8a 0x5d402184071c2a 0x10e05580191556 0x16142bf8b17079d) (w 0x2400c80430093 0x3c4401a82350006 0x3140008e0e806b 0x13c43f6404f8e66))) (q (q (w 0x12bc1694053840a 0x16e7878009006a 0x16a422a8e970e39 0x2aac5218c8b080e) (w 0x2d1c0e380ab0032 0x10a4192824280df 0x3a5c35786b707c2 0xf945a381c70af2)) (q (w 0x26f203fc3730156 0x223c3e68d1501c2 0xf9403f88310fd2 0x293407640938156) (w 0x39c39a87e70562 0x9d43ee40998442 0x1eea05dc579105e 0x3162bc87cb04ea))))))) (q (q (q (q (q (q (w 0x2ec062809900a5 0x15e474b86710dd6 0x306c157828b167e 0x2ac03780930806) (w 0xdcc7888b47038e 0x3c442ea805280df 0x76c14440538af2 0x1f7405d84490272)) (q (w 0x15e40298835105e 0x64257806f054e 0x2d1c0e384b70156 0x13c25285831e22) (w 0x16c7878009006a 0x2a8a027c00306e6 0x37643dd85790892 0xee425787cd0f96))) (q (q (w 0x2d1c0558373009e 0x3c3c0048035094a 0x35ca027c05b0006 0x15e425787e1197a) (w 0x20a43e2885b190e 0x3c3c02d804f10ae 0x2401a8b471e22 0x26da004c0030156)) (q (w 0xd64d28f1101a6 0xc04b865d0da6 0xb4c5a381c70012 0x13e25787e1190e) (w 0x2684029c6730115 0x34c42d8cad09a6 0x1f1442a87e11e22 0x2ac00c88591052)))) (q (q (q (w 0x13c25780090006 0xb9c1e08a30809f 0x1754269854308d6 0x384c57e80bb00e2) (w 0xdc01a8d891b1a 0x1bac78880d30156 0x1b4c30386c30c12 0x198432286a70bfe)) (q (w 0xc4d281c70ac2 0xdcc0048b470af2 0x28201ac4af009e 0x340438e86c7118a) (w 0x24455584070ae2 0x1a40028ba30296 0x7242578bb70076 0x1ccc7888035046a))) (q (q (w 0x2ac00c804f0002 0x14c70540058006 0x3c4415380d3111e 0x223441880ab0032) (w 0x220400187e90012 0x143e684af0006 0x17d470440358006 0x2234069888f0baa)) (q (w 0x345425787e91e22 0x20c444087cd006a 0x2400180ab000a 0x15c40304005894a) (w 0x24459f8aab02ea 0xc00c8937079e 0x2478880d3000a 0x4e403e8846806b))))) (q (q (q (q (w 0x3c44069828d0fbe 0x266c41a4037838e 0xdc0fb88330fba 0x2d1c16981c7167e) (w 0x240018f11006a 0xc0034035800a 0xd439980010012 0xde25380359e22)) (q (w 0x1aca01dc4ad0069 0x1d0442389bd02ca 0x2122027c3730f86 0x2694027805399fe) (w 0x34c01b8003107a 0x2ac00480050076 0x1401d801915b6 0x13e00280ab0172))) (q (q (w 0x211c421809b08d9 0x34408a80530e82 0x5646bd81a91416 0x1ccc2c089e51836) (w 0x10c4d280d30002 0x14413804f0806 0xec01b80190006 0x1441e80350012)) (q (w 0x1b9c349819a800b 0x344441f840502ca 0x3c2c56d8cff1272 0x20f43a08827108e) (w 0xc4d280d30032 0x2ac0048005138e 0x21c00b4035894e 0x5bc6314017935a)))) (q (q (q (w 0x2df40438acd0d42 0x5c55585811dce 0x2af46888323080a 0x724063808f0066) (w 0x211c7858adb007a 0x64422883d0e82 0x144e382450156 0xd425884650012)) (q (w 0x400340178006 0xc01a80170e66 0x6c05580b90012 0xe78880050006) (w 0x2402002c5d51565 0x20ac3f1886503ea 0x19c07c40078ffa 0x18e435d86630362))) (q (q (w 0x140fd86710cea 0x97c20280e7076e 0x1f2a002c0ab0baa 0x263e680b1181e) (w 0x219c3e68cf50ec9 0x1fe200bc0ab1062 0x2bc4de401b895e 0x200c3fc8dbf0f7a)) (q (w 0x3c446e487390fee 0xf943fe801914f2 0x12ec00187fb0156 0x1d40c440338006) (w 0xd60e287c71056 0xde4148ddb10a1 0x20fc41384050181 0x3a1c24f849501a6)))))) (q (q (q (q (q (w 0x2ac00c8581014e 0x3c444e380010e66 0x15cc24a80068077 0x2aac00180190152) (w 0x271c04f803b093e 0x1e567849d1e22 0x21443e280050fc1 0x3c4407585111052)) (q (w 0x19ba002c0ab0006 0x7140b98335164e 0x20cc2268d0e8077 0x514145803b0f82) (w 0x71459f8f2b0aee 0xf9401a8f1101d6 0x31bc00185110156 0x43998e870032))) (q (q (w 0x112413e403b800a 0xf6418806b105e 0xf434a80090f75 0xf9401a84050076) (w 0xc0558511000a 0x1600c8c6f1d0e 0xf9434a84af0f85 0x1c0028e870156)) (q (w 0x139401640098066 0x17fc30488d30d6e 0x7a442a857701ce 0x216c3a288570f8a) (w 0x3c4405584050012 0x31bc0038e87038a 0xd2004c0330032 0x1f1c4288059044e)))) (q (q (q (w 0x31bc74380330012 0x112468740098032 0x20a4032806b105e 0x6400488310f82) (w 0x3a1c01981c50156 0xcc00284a7000e 0x2f43114005800e 0x182435d803f0892)) (q (w 0xf9438e87210096 0x297c01b8d01002e 0x2ac0028aab18e6 0x3a1c01981c51e22) (w 0x1600c8c6f000e 0x3ac6a3801f1b9d 0x5d42c080a30156 0xa9c224844d0006))) (q (q (w 0x2600c8f1104c2 0x129c25780491105 0x11342248009047a 0x1400382a702ea) (w 0x275c03540098032 0xf940048d0f0aee 0x14656824f054e 0x71478880ab0032)) (q (w 0x160038e870066 0x1754004cdbf104d 0x3c4400289c70156 0x260048004802f) (w 0xf9468080390049 0xa2c226801c803f 0x763a08145108e 0x234c5f584e50211))))) (q (q (q (q (w 0x11240df85ff0d6a 0x134400e8f2b1086 0x16046df80a30e82 0x2412f801f1556) (w 0x7140018019080a 0x144e38e870066 0x2ac1f280171e22 0x260008733000e)) (q (w 0x20fc55e84af1dfd 0x240038e870006 0x20fa004c007167e 0x2459f85771b7e) (w 0x3bea002c005000e 0x15dc41e84a5095e 0x3a1c002885110ae 0x1c12002c003000e))) (q (q (w 0x646568733094a 0x20a43f082251e22 0x350a003c0030ff6 0x16042528b1701a6) (w 0x12bc65c8007800e 0x6442d8cad107a 0x260028f110006 0x5e42480a50129)) (q (w 0x5a00ec4af1079 0xc00c882715b6 0x1a00bc0051e22 0x5c29580050006) (w 0x12042b88aab003a 0x6465680091e22 0x8f449a40079e22 0x28c024848e8013)))) (q (q (q (w 0x1c56840178b02 0xf945028176800f 0x2ac70a807506e6 0x1274018849f0a22) (w 0x7140028003000e 0x14018849d0f86 0x7624e80030ff2 0x14440f680771069)) (q (w 0x2c5c0e284af094a 0x1a6446981750b02 0x93c4c7869d0caa 0x4399800515d2) (w 0xc00c8dc90156 0x6456d80071e22 0x5c021401f9e22 0x7478880030032))) (q (q (w 0x439984a7047a 0x260028009000e 0x1145558095104d 0x2406380a5050a) (w 0xf9400280030032 0x7c00380ab003a 0x129458b86c88013 0x3c4400180190b02)) (q (w 0x1c0008733000a 0x6cc6e640058012 0x1fa467a825f044a 0x15c440188311102) (w 0x2a425281d10ab2 0x2425780051556 0xc00c801d003e 0x12bc05440059e22))))))))) (q (q (q (q (q (q (w 0x15d400c81750006 0x1e0028b471556 0x216c3fd81250fc1 0xc055800107ce) (w 0x145a3828d1e22 0x11240338f128013 0x298c39a87e71e0e 0x35fc005401784be)) (q (w 0x175459f80170fb2 0x381c78880ab1236 0x2e0018005168e 0x12940058579167d) (w 0x12bc0028b47093a 0x15e4224814c8017 0x28c418882f09a2 0x1ccc2c0849d094a))) (q (q (w 0x20a40fb87dd0002 0x2d1c001800b0fee 0x1e2578007000a 0x1254005c5810d91) (w 0x640ba8261059e 0x1ea00bcf110006 0x3c4400180190016 0x24414400b800e)) (q (w 0x7639980098002 0x2aaa005c2cf0015 0x2d1c00180191752 0x1254005401f800a) (w 0x2cfc24f8017003e 0x1c2bc80d68017 0xc002800b168e 0x256c00388270032)))) (q (q (q (w 0x12040038f110962 0x2c9c37440178016 0x17540fc825f1a3e 0x20f41b9813102da) (w 0x13444e385790902 0x160479580a301a6 0x3c4405580790e66 0xc0028bed168e)) (q (w 0x1e00b800b000e 0x2da00bc4a7002d 0x2c2bc8017000e 0x145a380030032) (w 0x640ba8110800f 0x2e00380050006 0x1c0028f2b0051 0x10141d9807e802f))) (q (q (w 0x5c25b8eff1df6 0x2ac240801d0052 0x1c7438003000a 0x434247401d8016) (w 0xc00c85810146 0x125400580071e22 0x2cfa00fc0090e66 0x1c00f8c6d003a)) (q (w 0x144c05d401d800a 0x7477b8257054e 0x7c00b8e930382 0x3a1c00487330b02) (w 0x2d1c05580190016 0x1c001800517da 0x2e0c8813a8013 0x6e001801b0011))))) (q (q (q (q (w 0x2a00ec4a70011 0x1c7401b8c6f06e2 0xaec004400b8bce 0x17c0aa401d803a) (w 0x6412580c30762 0x15d42d08009000e 0x8b404381dd00e6 0x2fb44e38109080a)) (q (w 0x270c08e865b0006 0x3943278015003a 0x179c39185ef03fa 0x2ac7888cbb04be) (w 0x145a3801b0432 0x1c00c84050016 0x3c4465d800902a6 0x2fb44bb80150156))) (q (q (w 0x97c327865b0006 0x6c0028b470432 0x23408286128017 0x2ac65d89f911d6) (w 0x193c1468575002a 0x86432d822d04be 0x2c0028b470036 0x2e05584071e22)) (q (w 0x15d4005871d0d79 0x2e0028b470156 0x1c00484af107d 0x15c01f81b4800f) (w 0x2ae459f80bf0d5a 0x8640048bed095e 0x1c1ba857b080a 0x1ccc00b8b47051a)))) (q (q (q (w 0x271c2ea870f0556 0x3c4400180050032 0x2aac055801b04be 0xe004849f0016) (w 0x97c32780150141 0x2d1c00d82190006 0x12bc4134003800a 0x2ca001c0090006)) (q (w 0x1d41f782650026 0x2242bd872f0eba 0x1fa4013888c800b 0x1d5444788811006) (w 0x46b3400781a6 0x1cac00140098e66 0x7ac43a400b8782 0x1ffc3f288730236))) (q (q (w 0x7fc1b989c70b92 0xd3c1c180630152 0x2d1c1e0800906ee 0x2c24e8aab1902) (w 0x18c2005c4ab0006 0x3a1c42887c503d2 0x1a8410087a28027 0x289408986ad17e2)) (q (w 0x2aac5a38293038e 0x1f3200aca5f1d0e 0x233434f87cb0072 0xb340e98d7f07c6) (w 0x540368205134a 0x18c6378a5f0026 0x3a1c255800906ee 0x2d1c0058aab0006)))))) (q (q (q (q (q (w 0x12ac0414015893a 0x15a00bc003095e 0x21440f487fb038a 0x31646f489c68033) (w 0x1a8435186650e3a 0x35942e488628037 0x21c00c801b166e 0x8ec10682110516)) (q (w 0x666378e870006 0x2c642ce80cf0055 0x317c1a0890d1576 0x8ec2b5856d0ace) (w 0x6e2c480110006 0x1540cc804707f9 0x3fc14b82a0803b 0x74c2cf802b143e))) (q (q (w 0x44001823b003a 0x1344ec401d8b12 0x7e001823b041e 0x7146ad85c9100d) (w 0x26940698bf0804b 0x43c0128d030b06 0xa2c0d2800d06f6 0x9e413d8199003e)) (q (w 0x2a400d8019003a 0x1cac008830514be 0x12ac004858906ee 0x5c7438aab0006) (w 0x12bc005849d18e6 0x4ca004c4a5002a 0x2d4040802f1336 0x84001840304aa)))) (q (q (q (w 0x2bcc398400b9e22 0x7bc382400d8b02 0x2162008c7330002 0x1f843fd885b010a) (w 0x31200ac74510aa 0x541b9805d015a 0x442c0815904ba 0x8410b80070af2)) (q (w 0xf041c184af038e 0xa54069849d134a 0x2425284ab0006 0xc32083c10afe) (w 0x3c1e68944800f 0x143f0400f83e2 0x1f8c05a87bb0fb2 0x305c53440058fca))) (q (q (w 0x2c6c0448af30d52 0x164020401583e2 0x2a00bc86510c6 0x71c001840302ce) (w 0x31b400a80168017 0x343e3401583e2 0x16040e380150f92 0x31bc743800b0026)) (q (w 0x8c3de400d8042 0x14005800d0ffa 0x3c008837718de 0x127425780030042) (w 0x1c74384a50956 0x14400940058012 0x30b439983b10002 0x1c0028a530706))))) (q (w 0x84257849d0956 0x625280030012 0x1cac24e83c10139 0x45a38dbf0006) (w 0x5378f0f0012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  intro h13 h17 h23 h29 h33 h36 h39 h45 h58 h60 h106 h116 h122 h123 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4056,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1345,(R (R Z2380 u106 106) u109 109),Z3382⟩,⟨⟨(R Z469 u106 106),Z4147,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1528 u93 93),Z2594,Z3645⟩,⟨Z789,Z1798,Z2788,Z3854⟩,⟨(R u6 Z1077 6),(R Z2140 u58 58),(R u121 Z3132 121),Z3967⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4074 u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1381,(R Z2432 u109 109),Z3437⟩,⟨⟨Z526,Z4163,Z526,Z526⟩,Z1579,(R u116 Z2684 116),Z3718⟩,⟨(R Z868 u17 17),(R (R Z1904 u69 69) u109 109),Z2837,Z3885⟩,⟨(R u71 Z1150 71),Z2209,Z3211,Z3995⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R Z4105 u36 36),(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,Z1414,(R Z2485 u128 128),Z3521⟩,⟨Z575,(R Z1635 u128 128),(R Z2722 u61 61),Z3767⟩,⟨Z926,(R u70 Z1950 70),Z2875,(R Z3915 u36 36)⟩,⟨Z1216,Z2257,(R Z3263 u123 123),Z4019⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4122 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u29 Z1483 29),(R u121 Z2532 121),Z3579⟩,⟨(R u71 Z730 71),(R Z1741 u106 106),Z2764,Z3816⟩,⟨(R u116 Z984 116),Z2039,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3934 u60 60)⟩,⟨(R Z1294 u58 58),(R (R u45 Z2297 45) u61 61),Z3322,(R Z4037 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4060 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1359,Z2388,Z3388⟩,⟨⟨Z484,Z4151,Z484,Z484⟩,(R Z1532 u93 93),(R Z2619 u52 52),Z3665⟩,⟨(R u65 Z824 65),(R u116 Z1837 116),Z2794,Z3873⟩,⟨(R u70 Z1091 70),Z2170,Z3158,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4091 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1389,Z2456,Z3472⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1595,(R u116 Z2689 116),Z3724⟩,⟨Z880,(R u6 Z1918 6),Z2843,Z3897⟩,⟨(R u71 Z1156 71),(R Z2219 u123 123),(R Z3234 u61 61),Z4001⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4109 u36 36),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1420,(R u57 Z2490 57),Z3546⟩,⟨Z579,(R Z1639 u128 128),Z2749,Z3780⟩,⟨Z939,(R u71 Z1991 71),(R Z2884 u52 52),Z3919⟩,⟨(R u121 Z1246 121),Z2267,Z3272,Z4024⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4127,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1490 29),Z2548,Z3593⟩,⟨(R (R Z760 u14 14) u15 15),(R (R (R Z1768 u33 33) u36 36) u39 39),Z2768,Z3827⟩,⟨Z1004,Z2054,(R u121 Z2942 121),Z3940⟩,⟨(R Z1318 u122 122),(R u45 Z2334 45),Z3333,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4065 u36 36),Z35,Z35⟩,(R Z1372 u123 123),Z2415,Z3422⟩,⟨⟨Z503,(R Z4155 u60 60),Z503,Z503⟩,Z1541,(R Z2646 u123 123),Z3696⟩,⟨(R u65 Z835 65),Z1852,Z2803,Z3877⟩,⟨(R u70 Z1099 70),Z2194,(R Z3182 u61 61),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1403,Z2461,Z3500⟩,⟨Z550,Z1610,(R u116 Z2696 116),Z3756⟩,⟨Z892,(R u6 Z1925 6),Z2849,Z3903⟩,⟨Z1178,Z2223,Z3251,Z4008⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4113 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u29 Z1430 29),(R u121 Z2516 121),Z3568⟩,⟨(R u70 Z676 70),(R u65 Z1682 65),Z2753,Z3787⟩,⟨Z949,(R u71 Z1999 71),(R u116 Z2892 116),Z3925⟩,⟨(R u121 Z1258 121),(R Z2273 u106 106),Z3279,Z4028⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4131,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1499,(R (R Z2567 u52 52) u58 58),Z3616⟩,⟨Z772,Z1780,Z2780,Z3831⟩,⟨Z1043,(R u57 Z2067 57),(R u57 Z3010 57),Z3947⟩,⟨Z1322,Z2341,Z3341,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4070,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1376,Z2427,Z3432⟩,⟨⟨Z519,(R Z4159 u60 60),Z519,Z519⟩,Z1567,(R u116 Z2678 116),Z3712⟩,⟨Z858,Z1890,Z2811,Z3881⟩,⟨(R u71 Z1142 71),Z2201,(R (R Z3205 u122 122) u128 128),Z3986⟩⟩,⟨⟨⟨Z190,Z4100,Z190,Z190⟩,Z1407,Z2468,Z3510⟩,⟨Z560,Z1614,Z2707,Z3761⟩,⟨Z907,(R u70 Z1944 70),Z2859,Z3907⟩,⟨Z1198,Z2236,(R (R Z3258 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4118 u106 106),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u29 (R u13 Z1445 13) 29),(R u121 Z2525 121),Z3574⟩,⟨(R u71 Z717 71),Z1710,Z2759,Z3801⟩,⟨(R Z975 u52 52),Z2005,(R u57 Z2922 57),Z3929⟩,⟨Z1290,(R u45 (R u13 Z2283 13) 45),Z3318,Z4032⟩⟩,⟨⟨⟨(R (R Z443 u9 9) u14 14),Z4143,(R (R Z443 u9 9) u14 14),(R (R Z443 u9 9) u14 14)⟩,Z1522,(R u116 Z2579 116),Z3620⟩,⟨Z781,Z1789,Z2784,Z3837⟩,⟨(R u6 Z1067 6),(R u121 Z2106 121),(R u57 Z3014 57),(R Z3957 u106 106)⟩,⟨Z1336,Z2371,Z3375,(R Z4051 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1346,Z2382,Z3384⟩,⟨⟨(R Z471 u106 106),Z4148,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1529 u93 93),(R Z2615 u52 52),Z3651⟩,⟨Z790,(R u116 Z1831 116),Z2791,Z3861⟩,⟨Z1079,(R Z2141 u58 58),(R u121 Z3136 121),Z3969⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,Z1383,(R Z2434 u109 109),Z3439⟩,⟨⟨Z527,Z4164,Z527,Z527⟩,(R Z1581 u93 93),(R u116 Z2685 116),Z3719⟩,⟨Z873,Z1905,Z2838,Z3886⟩,⟨(R u71 Z1152 71),Z2211,Z3220,Z3996⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4106 u36 36),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1416,(R Z2486 u128 128),Z3524⟩,⟨Z576,(R Z1636 u128 128),Z2730,Z3775⟩,⟨Z929,(R u70 Z1951 70),(R Z2880 u52 52),(R Z3916 u36 36)⟩,⟨(R u57 Z1220 57),Z2258,Z3266,(R Z4020 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4124,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u29 Z1485 29),Z2537,Z3581⟩,⟨(R u71 Z732 71),(R Z1743 u106 106),Z2765,Z3823⟩,⟨(R u116 Z986 116),Z2042,(R u121 Z2939 121),Z3935⟩,⟨(R Z1295 u58 58),Z2329,Z3327,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1365,(R u45 Z2394 45),Z3390⟩,⟨⟨(R (R Z495 u9 9) u15 15),Z4152,(R (R Z495 u9 9) u15 15),(R (R Z495 u9 9) u15 15)⟩,Z1534,(R u116 Z2626 116),Z3666⟩,⟨(R u65 Z828 65),(R u116 Z1839 116),Z2796,Z3874⟩,⟨(R u70 Z1093 70),Z2181,(R (R Z3179 u58 58) u61 61),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1392,Z2458,Z3488⟩,⟨Z533,Z1601,(R u116 Z2690 116),Z3733⟩,⟨Z882,(R u6 Z1920 6),Z2845,Z3899⟩,⟨Z1163,(R Z2220 u123 123),(R Z3235 u61 61),Z4003⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R Z4110 u36 36) u60 60),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1421,(R u57 Z2493 57),Z3563⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2750,Z3783⟩,⟨Z942,(R u71 Z1993 71),(R Z2885 u52 52),Z3920⟩,⟨(R u121 Z1251 121),Z2268,Z3273,Z4025⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4128,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1492,(R (R Z2562 u52 52) u58 58),Z3613⟩,⟨(R (R Z761 u14 14) u15 15),(R (R (R Z1769 u33 33) u36 36) u39 39),Z2770,Z3828⟩,⟨(R u29 Z1013 29),Z2060,(R u121 Z2943 121),Z3941⟩,⟨(R Z1319 u122 122),(R u45 Z2335 45),Z3335,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4066 u106 106),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1373 u123 123),Z2416,Z3424⟩,⟨⟨Z506,Z4156,Z506,Z506⟩,(R u29 Z1547 29),(R u116 Z2674 116),Z3707⟩,⟨Z840,(R u45 Z1860 45),Z2806,Z3878⟩,⟨(R u70 Z1100 70),Z2196,(R (R Z3183 u58 58) u61 61),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4097,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1404,Z2462,Z3501⟩,⟨Z551,Z1611,(R u116 Z2697 116),Z3758⟩,⟨Z894,(R u70 Z1935 70),Z2850,Z3904⟩,⟨Z1181,Z2224,Z3252,(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4115 u106 106),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u29 (R u13 Z1431 13) 29),(R u121 Z2519 121),Z3569⟩,⟨(R u70 Z677 70),(R u65 Z1684 65),Z2754,Z3789⟩,⟨Z951,(R u71 Z2002 71),(R Z2909 u128 128),Z3926⟩,⟨(R Z1263 u93 93),(R Z2275 u106 106),Z3280,(R Z4029 u60 60)⟩⟩,⟨⟨⟨Z421,Z4140,Z421,Z421⟩,Z1518,(R u116 Z2568 116),Z3617⟩,⟨Z775,Z1783,Z2781,Z3832⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 (R u45 Z2070 45) 57),(R u57 Z3011 57),Z3949⟩,⟨Z1328,Z2343,Z3353,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4071,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1377,(R Z2429 u109 109),Z3433⟩,⟨⟨Z521,Z4160,Z521,Z521⟩,Z1569,(R u116 Z2679 116),Z3713⟩,⟨Z860,(R (R Z1900 u69 69) u109 109),Z2817,Z3882⟩,⟨(R u71 Z1144 71),Z2203,(R (R Z3206 u122 122) u128 128),Z3989⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4101,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1408,(R Z2482 u128 128),Z3512⟩,⟨Z564,Z1616,Z2712,Z3762⟩,⟨(R (R Z921 u17 17) u23 23),(R u70 Z1946 70),Z2862,Z3909⟩,⟨Z1207,Z2254,(R (R Z3259 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4119 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u29 Z1450 29) u61 61),(R u121 Z2528 121),Z3575⟩,⟨(R u71 Z720 71),(R (R Z1715 u33 33) u36 36),Z2760,Z3803⟩,⟨(R Z976 u52 52),Z2011,(R u57 Z2926 57),Z3931⟩,⟨(R Z1291 u58 58),(R u45 (R u13 Z2285 13) 45),Z3319,Z4033⟩⟩,⟨⟨⟨Z450,(R Z4144 u60 60),Z450,Z450⟩,Z1523,(R u116 Z2580 116),Z3632⟩,⟨Z784,Z1794,Z2785,Z3839⟩,⟨(R u6 Z1073 6),(R (R Z2112 u106 106) u109 109),(R u57 Z3015 57),Z3959⟩,⟨Z1339,(R (R Z2376 u106 106) u109 109),Z3376,(R Z4052 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1348,(R u45 Z2383 45),Z3385⟩,⟨⟨(R Z472 u106 106),Z4149,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1530 u93 93),(R Z2616 u52 52),Z3661⟩,⟨Z791,(R u116 Z1833 116),Z2792,Z3866⟩,⟨(R u70 Z1086 70),(R Z2142 u58 58),(R u121 Z3142 121),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4076,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1386,Z2435,Z3469⟩,⟨⟨Z528,(R Z4165 u60 60),Z528,Z528⟩,(R Z1584 u93 93),(R u116 Z2687 116),Z3721⟩,⟨Z875,(R u6 Z1909 6),Z2840,Z3895⟩,⟨(R u71 Z1153 71),Z2214,(R Z3232 u61 61),Z3999⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4107 u36 36),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1417,(R Z2487 u128 128),Z3531⟩,⟨Z577,(R Z1637 u128 128),Z2747,Z3776⟩,⟨Z935,Z1952,(R Z2881 u52 52),(R Z3917 u106 106)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2259,Z3267,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4125,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u29 Z1486 29),Z2541,Z3589⟩,⟨Z739,(R Z1744 u106 106),Z2766,Z3825⟩,⟨(R u116 Z987 116),Z2045,(R u121 Z2940 121),Z3937⟩,⟨Z1306,(R u45 Z2330 45),Z3328,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1370 u123 123),Z2413,Z3412⟩,⟨⟨(R (R Z496 u9 9) u15 15),Z4153,(R (R Z496 u9 9) u15 15),(R (R Z496 u9 9) u15 15)⟩,(R u29 Z1535 29),(R u116 Z2627 116),Z3670⟩,⟨(R u65 Z830 65),(R u116 Z1844 116),Z2797,Z3875⟩,⟨(R u70 Z1095 70),Z2191,(R (R Z3180 u58 58) u61 61),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4094,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1400 u60 60),Z2459,Z3495⟩,⟨Z534,Z1608,(R u116 Z2691 116),Z3735⟩,⟨Z886,(R u6 Z1923 6),Z2846,Z3900⟩,⟨Z1174,(R Z2221 u123 123),Z3236,Z4005⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4111 u36 36),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1422,(R u57 Z2499 57),Z3564⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),Z2751,Z3784⟩,⟨Z945,(R u71 Z1994 71),(R u116 Z2886 116),Z3923⟩,⟨(R u121 Z1252 121),Z2269,Z3274,Z4026⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z4129 u60 60),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1494,(R (R Z2563 u52 52) u58 58),Z3614⟩,⟨Z769,Z1774,Z2771,Z3829⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),Z2061,(R u121 Z2944 121),Z3943⟩,⟨(R Z1320 u122 122),(R u45 Z2337 45),Z3337,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4067,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1374 u123 123),Z2418,Z3425⟩,⟨⟨Z510,Z4157,Z510,Z510⟩,Z1565,(R u116 Z2675 116),Z3708⟩,⟨Z845,(R (R (R Z1875 u5 5) u33 33) u39 39),Z2807,Z3879⟩,⟨(R u70 Z1102 70),Z2197,(R Z3184 u58 58),Z3983⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4098,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1405,Z2463,Z3508⟩,⟨Z553,Z1612,(R u116 Z2698 116),Z3759⟩,⟨Z897,(R u70 Z1940 70),Z2855,Z3905⟩,⟨(R Z1184 u23 23),Z2227,Z3253,(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4116 u106 106),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u29 (R u13 Z1434 13) 29),(R u121 Z2522 121),Z3570⟩,⟨(R u70 Z679 70),Z1687,Z2755,Z3791⟩,⟨Z952,(R u71 Z2003 71),(R u57 Z2920 57),Z3927⟩,⟨Z1269,(R u45 (R u13 Z2280 13) 45),Z3284,Z4030⟩⟩,⟨⟨⟨Z437,Z4141,Z437,Z437⟩,Z1519,(R u116 Z2570 116),Z3618⟩,⟨Z777,Z1784,Z2782,Z3833⟩,⟨Z1057,(R u57 (R u45 Z2076 45) 57),(R u57 Z3012 57),Z3953⟩,⟨Z1332,Z2346,Z3372,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4072,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1378,(R Z2430 u109 109),Z3434⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,Z1570,(R u116 Z2681 116),Z3715⟩,⟨Z863,(R (R Z1902 u69 69) u109 109),(R (R Z2832 u23 23) u39 39),Z3883⟩,⟨(R u71 Z1146 71),Z2205,(R (R Z3207 u122 122) u128 128),(R Z3991 u36 36)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z4102 u36 36) u106 106),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1410,Z2483,Z3515⟩,⟨Z570,Z1619,Z2713,Z3763⟩,⟨(R (R Z924 u17 17) u23 23),(R u70 Z1947 70),Z2868,Z3910⟩,⟨Z1210,Z2255,(R (R Z3260 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z4120 u60 60) u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1481,(R u121 Z2529 121),Z3577⟩,⟨(R u71 Z721 71),(R (R Z1716 u33 33) u36 36),Z2761,Z3805⟩,⟨(R Z977 u52 52),Z2025,(R u57 Z2927 57),Z3932⟩,⟨(R Z1292 u58 58),(R u45 Z2287 45),Z3320,Z4035⟩⟩,⟨⟨⟨Z453,Z4145,Z453,Z453⟩,Z1525,(R u116 Z2583 116),Z3641⟩,⟨Z786,Z1795,Z2786,Z3840⟩,⟨(R u6 Z1074 6),Z2124,(R u116 Z3098 116),Z3963⟩,⟨Z1342,(R (R Z2377 u106 106) u109 109),Z3378,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1354,(R u45 Z2385 45),Z3386⟩,⟨⟨Z474,(R Z4150 u60 60),Z474,Z474⟩,(R Z1531 u93 93),(R Z2618 u52 52),Z3663⟩,⟨(R u65 Z821 65),(R u116 Z1835 116),Z2793,Z3868⟩,⟨(R u70 Z1089 70),(R Z2143 u58 58),(R (R Z3155 u93 93) u109 109),(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4090 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1387,Z2437,Z3470⟩,⟨⟨Z529,(R Z4166 u60 60),Z529,Z529⟩,Z1587,(R u116 Z2688 116),Z3722⟩,⟨Z876,(R u6 Z1912 6),Z2841,Z3896⟩,⟨(R u71 Z1155 71),(R Z2217 u123 123),(R Z3233 u61 61),Z4000⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4108 u36 36),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1419,Z2488,Z3545⟩,⟨Z578,(R Z1638 u128 128),Z2748,Z3778⟩,⟨Z937,(R u71 Z1988 71),(R Z2882 u52 52),(R Z3918 u106 106)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2266,Z3268,Z4022⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4126,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u29 Z1488 29),Z2547,Z3591⟩,⟨Z758,Z1746,Z2767,Z3826⟩,⟨(R u116 Z992 116),Z2048,(R u121 Z2941 121),Z3939⟩,⟨(R Z1317 u122 122),(R u45 Z2332 45),Z3331,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4064,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1371 u123 123),Z2414,Z3415⟩,⟨⟨(R (R Z500 u9 9) u15 15),Z4154,(R (R Z500 u9 9) u15 15),(R (R Z500 u9 9) u15 15)⟩,(R u29 Z1538 29),Z2639,Z3689⟩,⟨(R u65 Z834 65),Z1847,Z2802,Z3876⟩,⟨(R u70 Z1097 70),Z2193,(R (R Z3181 u58 58) u61 61),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1402,Z2460,Z3498⟩,⟨Z537,Z1609,(R u116 Z2693 116),Z3737⟩,⟨Z889,(R u6 Z1924 6),Z2847,Z3901⟩,⟨Z1176,(R Z2222 u123 123),(R Z3237 u61 61),Z4007⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4112 u36 36),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1426,(R (R Z2511 u17 17) u33 33),Z3566⟩,⟨(R u70 Z674 70),(R u65 Z1679 65),Z2752,Z3786⟩,⟨Z947,(R u71 Z1997 71),(R u116 Z2891 116),Z3924⟩,⟨(R u121 Z1257 121),(R Z2271 u106 106),Z3278,Z4027⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4130,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1496,(R (R Z2565 u52 52) u58 58),Z3615⟩,⟨Z771,Z1777,Z2776,Z3830⟩,⟨Z1031,Z2064,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3945⟩,⟨(R Z1321 u122 122),Z2340,Z3339,(R Z4045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4069,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1375,Z2425,Z3427⟩,⟨⟨Z516,Z4158,Z516,Z516⟩,Z1566,(R u116 Z2676 116),Z3710⟩,⟨Z856,Z1879,Z2808,Z3880⟩,⟨(R u70 Z1103 70),Z2200,Z3193,Z3985⟩⟩,⟨⟨⟨Z188,(R Z4099 u60 60),Z188,Z188⟩,Z1406,Z2465,Z3509⟩,⟨Z559,Z1613,Z2700,Z3760⟩,⟨Z898,(R u70 Z1941 70),Z2857,Z3906⟩,⟨(R Z1187 u23 23),Z2230,Z3257,Z4011⟩⟩,⟨⟨⟨Z315,(R Z4117 u106 106),Z315,Z315⟩,(R u29 (R u13 Z1436 13) 29),(R u121 Z2523 121),Z3572⟩,⟨(R Z682 u77 77),Z1693,Z2758,Z3792⟩,⟨(R Z973 u52 52),(R u71 Z2004 71),(R u57 Z2921 57),Z3928⟩,⟨Z1274,(R u45 Z2281 45),Z3317,Z4031⟩⟩,⟨⟨⟨(R (R Z442 u9 9) u14 14),Z4142,(R (R Z442 u9 9) u14 14),(R (R Z442 u9 9) u14 14)⟩,Z1520,(R u116 Z2571 116),Z3619⟩,⟨Z778,Z1786,Z2783,Z3835⟩,⟨(R u6 Z1063 6),(R u121 Z2104 121),(R u57 Z3013 57),(R Z3955 u36 36)⟩,⟨Z1333,Z2369,Z3373,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4073,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1380,(R Z2431 u109 109),Z3436⟩,⟨⟨Z525,(R Z4162 u60 60),Z525,Z525⟩,Z1578,(R u116 Z2682 116),Z3716⟩,⟨(R Z866 u17 17),(R (R Z1903 u69 69) u109 109),Z2834,Z3884⟩,⟨(R u71 Z1148 71),Z2207,(R (R Z3210 u122 122) u128 128),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4103 u36 36),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1411,(R Z2484 u128 128),Z3519⟩,⟨Z574,Z1625,(R Z2721 u61 61),Z3764⟩,⟨Z925,(R u70 Z1949 70),Z2874,Z3913⟩,⟨Z1212,Z2256,(R (R Z3262 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4121 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u29 Z1482 29),(R u121 Z2531 121),Z3578⟩,⟨(R u71 Z729 71),Z1722,Z2762,Z3806⟩,⟨(R u116 Z981 116),(R (R Z2033 u36 36) u39 39),(R u57 Z2928 57),(R Z3933 u60 60)⟩,⟨(R Z1293 u58 58),(R u45 (R u13 Z2291 13) 45),Z3321,(R Z4036 u36 36)⟩⟩,⟨⟨⟨Z459,Z4146,Z459,Z459⟩,Z1526,(R Z2592 u122 122),Z3644⟩,⟨Z787,Z1797,Z2787,Z3841⟩,⟨(R u6 Z1076 6),(R Z2138 u58 58),(R (R (R Z3101 u122 122) u123 123) u128 128),Z3965⟩,⟨Z1344,(R (R Z2378 u106 106) u109 109),Z3380,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
