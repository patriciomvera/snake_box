import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 7315365933) (lf 131956831289446) (lf 7315365933) (lf 7315365933)) (lf 128106595147973) (lf 6913024067)) (node (node (lf 30238650327059) (lf 3391835) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136125460) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 999917878962077846) (lf 141303419314353)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 17248559281) (lf 121510733455565) (lf 3187075))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 819742003801809042) (lf 3195235) (lf 819742003801809042) (lf 819742003801809042)) (lf 12819292327) (lf 123709085556937) (lf 1135039063399415980)) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 119311307448473) (lf 25233924200)) (node (node (lf 100617059360931) (lf 131954281152576) (lf 100617059360931) (lf 100617059360931)) (lf 46734143692867) (lf 6510338127) (lf 3195149))) (node (node (node (lf 5570224147) (lf 3522881) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 7315529805) (lf 62129453998121)) (node (node (lf 50029725442067) (lf 3309933) (lf 50029725442067) (lf 50029725442067)) (lf 12953493657) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 106113677910173) (lf 138549740404776) (lf 106113677910173) (lf 106113677910173)) (lf 4228341815) (lf 12765570287955625001034) (lf 208915598770268)) (node (node (lf 11879653543) (lf 126458065109076) (lf 11879653543) (lf 11879653543)) (lf 56629748359235) (lf 1008928926708908190) (lf 3211543))) (node (node (node (lf 10182981046451145187346) (lf 3342667) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 864788446912544936) (lf 6376005711) (lf 1117020816129196200)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 52232641470487) (lf 13577312605488510992464)) (node (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 1581121) (lf 68725718605909) (lf 141304224751857)) (node (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 141302345490641) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 13060772241828601151522)) (node (node (lf 10256777031044749778962) (lf 3277149) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12685058197) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 6375612447) (lf 100065759117336) (lf 6375612447) (lf 6375612447)) (lf 68723839311917) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 56628003282983) (lf 128655343566906) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 139103322218709) (lf 3260675))) (node (node (node (lf 385055) (lf 3522875) (lf 385055) (lf 385055)) (lf 7449600047) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 18143619751945) (lf 3359079) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 1080978823360118984) (lf 62129856929895)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 136904298930329) (lf 17249018073)) (node (node (lf 819750800968704162) (lf 119860189937736) (lf 819750800968704162) (lf 819750800968704162)) (lf 1459212463857246274) (lf 6376087631) (lf 3326221))) (node (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 14027432139) (lf 132506789404873)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711590041) (lf 1531270608053633044) (lf 132507192058063)) (node (node (lf 123705863938201) (lf 109963242962996) (lf 123705863938201) (lf 123705863938201)) (lf 4228309023) (lf 12765570287405265141786) (lf 1711436585126035516)) (node (node (lf 11879653513) (lf 138552693194836) (lf 11879653513) (lf 11879653513)) (lf 56630687883331) (lf 53332690051153) (lf 3408153))) (node (node (node (lf 117108525703317) (lf 3375445) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 6375989319) (lf 61030211084363)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 12617996332616565440534) (lf 13577312604388730732592)) (node (node (lf 93469629776035) (lf 119858981978166) (lf 93469629776035) (lf 93469629776035)) (lf 1441187619047702560) (lf 53332555767885) (lf 141304224686273)) (node (node (lf 1053937981860438178) (lf 1835104) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 141302345474265) (lf 3211559)))) (node (node (node (node (lf 145138219417609) (lf 3506485) (lf 145138219417609) (lf 145138219417609)) (lf 15906218149) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 118207768879251) (lf 3277151) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680295) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (lf 95507501207548606221221916) (lf 123709622509721) (lf 811091)) (node (node (lf 10846928735012546469922) (lf 109964048269376) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 6644359235) (lf 139103053717709) (lf 3449251))) (node (node (node (lf 1433759) (lf 3211583) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1053962173398212802) (lf 1908841)) (node (node (lf 1261025489527685128) (lf 3506535) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711606453) (lf 6107603027) (lf 7584211023)) (node (node (lf 53328528793625) (lf 117659019165736) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808193998979228) (lf 9150593986187843141784) (lf 2072795)) (node (node (lf 26940786663433) (lf 128656283091016) (lf 26940786663433) (lf 26940786663433)) (lf 117111747322053) (lf 105784551419033653416149022) (lf 3260687))) (node (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 14832771277) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (lf 16711491737) (lf 119311307415701) (lf 1080995317913796814)) (node (node (lf 1008911880453062808) (lf 123157382692916) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115691372719) (lf 14967070875) (lf 1153060608667254972)) (node (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (lf 12027736550504854511682) (lf 12986944728738600452128) (lf 3195163))) (node (node (node (lf 954848893111279762) (lf 3539285) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691405331) (lf 14027448519) (lf 61030076801099)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 12617996332616565440534) (lf 141303419363561)) (node (node (lf 1315075283132653602) (lf 128655075131446) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 12953575585) (lf 68725987057693) (lf 141303956119745)) (node (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 123709622460577) (lf 3424553)))) (node (node (node (node (lf 13423149193) (lf 3424567) (lf 13423149193) (lf 13423149193)) (lf 3288719399) (lf 58829040083011) (lf 13208364209916567142438)) (node (node (lf 100615985488019) (lf 3408225) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036711958) (lf 114912858317001) (lf 132507057873069)) (node (node (lf 10805829783) (lf 1245208) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 123709622493385) (lf 2039929)) (node (node (lf 127004935774371) (lf 123158187999296) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 1826911) (lf 3383707))) (node (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 6241755211) (lf 66527500754985)) (node (node (lf 10268876937) (lf 3441003) (lf 10268876937) (lf 10268876937)) (lf 12282306713) (lf 5839151171) (lf 7449960527)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 52233044189211) (lf 1794235)) (node (node (lf 10920940888539839889416) (lf 117661971955796) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 116561924366530) (lf 123710025162959) (lf 3490067))) (node (node (node (lf 46731190542357) (lf 3457353) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 15906611405) (lf 136904835670185)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998272785121432) (lf 118761551593620) (lf 1974385)) (node (node (lf 6644080675) (lf 131953475846196) (lf 6644080675) (lf 6644080675)) (lf 864796144299327662) (lf 53332555817037) (lf 770110)) (node (node (lf 10994736874783114616866) (lf 138552827412566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 141302345490653) (lf 3211553))) (node (node (node (lf 47830433718291) (lf 3473751) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 122609976533143) (lf 141303419347177)) (node (node (lf 99517413499043) (lf 105565599039546) (lf 99517413499043) (lf 99517413499043)) (lf 12953559217) (lf 123709890978005) (lf 1157563659344150720)) (node (node (lf 7315234859) (lf 1966192) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077023240) (lf 9445746397716005126304) (lf 3195179))))) (node (node (node (node (node (lf 548883) (lf 3211569) (lf 548883) (lf 548883)) (node (lf 11879686315) (lf 138553901154406) (lf 11879686315) (lf 11879686315)) (lf 119311039013063) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3440987) (lf 47832446984211) (lf 47832446984211)) (lf 1387137825643986964) (lf 1712209) (lf 1941613)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 122060220711062) (lf 132506789224625)) (node (node (lf 30239321546787) (lf 123157785346106) (lf 30239321546787) (lf 30239321546787)) (lf 17248559265) (lf 139103053766869) (lf 3195139))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 963857191877664914) (lf 3260771) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819292311) (lf 132506252353741) (lf 1080994218401956012)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 136903762026649) (lf 25233924200)) (node (node (lf 127005338427555) (lf 136352327729216) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 6510338079) (lf 3244301))) (node (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (lf 62126769446959) (lf 6241755205) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 16711688373) (lf 51132995624981) (lf 132507192090855)) (node (node (lf 123705863954589) (lf 100067638165556) (lf 123705863954589) (lf 123705863954589)) (lf 4228341807) (lf 12765570287955625000986) (lf 208915598770236)) (node (node (lf 11342766217) (lf 128657088397396) (lf 11342766217) (lf 11342766217)) (lf 47834058006599) (lf 1008928926440472734) (lf 3227927))) (node (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (lf 1080969475564880040) (lf 7449747535) (lf 1117024664621220008)) (node (node (lf 4093878299) (lf 3375481) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 47834326425623) (lf 13577312605488510992432)) (node (node (lf 87650737709102135901454371) (lf 109963377180726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356260897) (lf 51133398294557) (lf 141304224751841)) (node (node (lf 129204227498147) (lf 131956025983066) (lf 129204227498147) (lf 129204227498147)) (lf 963883583378350274) (lf 123710025113761) (lf 3227941)))) (node (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 12685025453) (lf 136355548954736) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 10256777044239291965458) (lf 3342685) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12148056213) (lf 53331750395977) (lf 68726792478797)) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 56628540153895) (lf 131953878499386) (lf 56628540153895) (lf 56628540153895)) (lf 6644342851) (lf 123709890928797) (lf 3326211))) (node (node (node (lf 647199) (lf 3178813) (lf 647199) (lf 647199)) (lf 11879702695) (lf 1053955576194228418) (lf 127558852591782)) (node (node (lf 10330320810210796666888) (lf 3408231) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953510069) (lf 1080987069898670284) (lf 7584211051)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 136903761928345) (lf 16712016089)) (node (node (lf 1035923583082487970) (lf 123158724870216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 112713432342723) (lf 6376087583) (lf 3162383))) (node (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 13758980293) (lf 132506789404841)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953395353) (lf 1531274456545656852) (lf 132507192058031)) (node (node (lf 123708011454621) (lf 116560312827956) (lf 123708011454621) (lf 123708011454621)) (lf 96111964126363120197550110) (lf 14967087323) (lf 17249050845)) (node (node (lf 15637815465) (lf 119861129461846) (lf 15637815465) (lf 15637815465)) (lf 56630687948871) (lf 53332690051105) (lf 3424537))) (node (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 7449731143) (lf 61030211084331)) (node (node (lf 6241394717) (lf 3473785) (lf 6241394717) (lf 6241394717)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 141303419363565)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (lf 1441187619047604256) (lf 68725987057749) (lf 141304224555201)) (node (node (lf 1053944579064430763) (lf 126458870415456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 123709890961569) (lf 3227943)))) (node (node (node (node (lf 145140366901257) (lf 3522869) (lf 145140366901257) (lf 145140366901257)) (lf 15906349229) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (lf 34638307680279) (lf 12396644407632502292552) (lf 13429734148749316948012)) (node (node (lf 6375596055) (lf 117657945423896) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 136903762043081) (lf 811059)) (node (node (lf 10847144907794660253730) (lf 116561118134336) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 5570650179) (lf 139103053717661) (lf 3482023))) (node (node (node (lf 1695903) (lf 3244351) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 1679437) (lf 66528037642343)) (node (node (lf 1261025489527668744) (lf 3539303) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953510057) (lf 5704933443) (lf 7584210991)) (node (node (lf 35736342732825) (lf 119858042454056) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 9150593986187708924056) (lf 2072763)) (node (node (lf 26940786647049) (lf 131954818023496) (lf 26940786647049) (lf 26940786647049)) (lf 954875284611965122) (lf 123710025195735) (lf 3293455))) (node (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 15906513101) (lf 136905372803273)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (lf 864791196094234776) (lf 121510330671253) (lf 1080995317913796782)) (node (node (lf 1335331) (lf 1474612) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 999920078253801626) (lf 7449862207)) (node (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 1585320401457250336) (lf 3244315))) (node (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 14966989007) (lf 61030076801067)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 122610110881991) (lf 141303419363537)) (node (node (lf 1315079681447600162) (lf 131953610063926) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 17248559295) (lf 68725718556749) (lf 141303419248833)) (node (node (lf 3288703019) (lf 138553498501216) (lf 3288703019) (lf 3288703019)) (lf 57729259970569) (lf 9445746397716005191888) (lf 3457321)))) (node (node (node (node (lf 368669) (lf 3473719) (lf 368669) (lf 368669)) (lf 4228259887) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 118208171532435) (lf 3440993) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 123709085573321) (lf 139104396091597)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 136904298930389) (lf 25233924200)) (node (node (lf 100617059377319) (lf 1572928) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 53332690034775) (lf 3178761))) (node (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 7315497035) (lf 57731273269289)) (node (node (lf 14563877013) (lf 3457387) (lf 14563877013) (lf 14563877013)) (lf 16711606441) (lf 5839151123) (lf 7449960495)) (node (node (lf 10625612834976808796184) (lf 128654135607336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 4362592311) (lf 51133398278171) (lf 138554170359994)) (node (node (lf 10920940892388331929608) (lf 119860995244116) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 116561924391109) (lf 123710025162911) (lf 3195157))) (node (node (node (lf 46732801155093) (lf 3490121) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 8707854109071898132676) (lf 1117024664621465800)) (node (node (lf 981886983818403986) (lf 3473779) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 120960574849172) (lf 62129856946281)) (node (node (lf 2886000675) (lf 136351522422836) (lf 2886000675) (lf 2886000675)) (lf 864796144299327646) (lf 68725987057755) (lf 7382745150)) (node (node (lf 96218878664867) (lf 123159932829786) (lf 96218878664867) (lf 96218878664867)) (lf 118211393151171) (lf 123710025212065) (lf 3277089))) (node (node (node (lf 30238650343447) (lf 3490135) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 122060287959238) (lf 132507057856721)) (node (node (lf 99517413531813) (lf 109963645616186) (lf 99517413531813) (lf 99517413531813)) (lf 12953559201) (lf 123709890977997) (lf 1157563658807279808)) (node (node (lf 7315267629) (lf 2031736) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077006856) (lf 9445746397715736690848) (lf 3244331))))) (node (node (node (node (node (lf 141841429446674) (lf 3309873) (lf 141841429446674) (lf 141841429446674)) (node (lf 12684992683) (lf 131957099724906) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 47832447049751) (lf 3490139) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 53331750412361) (lf 68727060930667)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 35738221977645) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 56627600613411) (lf 1523770) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595480224) (lf 121510733455517) (lf 3219847))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 120410416455883) (lf 130857454854342)) (node (node (lf 1253401) (lf 3309923) (lf 1253401) (lf 1253401)) (lf 12282290327) (lf 132506252353737) (lf 1135037413930401964)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 136904298930377) (lf 141303956185305)) (node (node (lf 127005875298467) (lf 138551351017536) (lf 127005875298467) (lf 127005875298467)) (lf 46734412161093) (lf 52232909938767) (lf 3260685))) (node (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 7315497029) (lf 13282196226605860044872)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 12148088985) (lf 1531274456545771588) (lf 132507192090831)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 4228341791) (lf 12765570287955624935450) (lf 208915598639164)) (node (node (lf 15637749927) (lf 131955623329876) (lf 15637749927) (lf 15637749927)) (lf 56630151028807) (lf 1004422578034032798) (lf 3277079))) (node (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 6375989323) (lf 1925227)) (node (node (lf 6241361947) (lf 3408249) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051498) (lf 52232641372183) (lf 13577312605488510795824)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 35738221944865) (lf 68725718605901) (lf 141304224751809)) (node (node (lf 129204361715875) (lf 136354072559706) (lf 129204361715875) (lf 129204361715875)) (lf 1035941177416278210) (lf 141302345490593) (lf 3309861)))) (node (node (node (node (lf 13020446866) (lf 3424565) (lf 13020446866) (lf 13020446866)) (node (lf 15906250925) (lf 138554572243056) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 61029942616163)) (node (node (lf 87421443301523) (lf 3211615) (lf 87421443301523) (lf 87421443301523)) (lf 103366241058964) (lf 62127843418185) (lf 68726792478765)) (node (node (lf 4228112411) (lf 105563317338136) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 5033746499) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (lf 12819243183) (lf 1053962173398221003) (lf 1071984270166769830)) (node (node (lf 1261025489527685140) (lf 3424615) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282405033) (lf 1080987069898653896) (lf 7584211047)) (node (node (lf 1318945) (lf 109962437656616) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 8265118743802991411352) (lf 140754200363224)) (node (node (lf 1384489) (lf 1638472) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 6376054863) (lf 3211535))) (node (node (node (lf 84672462880915) (lf 3162439) (lf 84672462880915) (lf 84672462880915)) (lf 11215908654132681343016) (lf 14832738507) (lf 136904835915977)) (node (node (lf 87421711769747) (lf 3408241) (lf 87421711769747) (lf 87421711769747)) (lf 16711688361) (lf 121510599237829) (lf 131407411994831)) (node (node (lf 123708011454617) (lf 117659824472116) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 14832853147) (lf 17249050813)) (node (node (lf 8560081976655523119240) (lf 123159664394326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027664488512367419458) (lf 1585320401457348688) (lf 3490073))) (node (node (node (lf 117110136348821) (lf 3424597) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 7449862223) (lf 59930565173323)) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 132507192107217)) (node (node (lf 29139809902627) (lf 1490998) (lf 29139809902627) (lf 29139809902627)) (lf 1441187618913386528) (lf 53332555767837) (lf 141303956250849)) (node (node (lf 1053944578930204834) (lf 128657893703776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 40136939708425) (lf 123709890896033) (lf 3309863)))) (node (node (node (node (lf 11275534473) (lf 3359031) (lf 11275534473) (lf 11275534473)) (lf 8707709976289488486564) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 118208171548823) (lf 3342687) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 12396716465226540220488) (lf 139104396091627)) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 119311441666201) (lf 679987)) (node (node (lf 10847144912193109418018) (lf 117660629778496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6644392003) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 5436448843) (lf 62129454243881)) (node (node (lf 10268893333) (lf 3309929) (lf 10268893333) (lf 10268893333)) (lf 12953510041) (lf 5704933395) (lf 7449960551)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 1794139) (lf 1925339)) (node (node (lf 10920688686960707141640) (lf 136352864600136) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 112163609419970) (lf 123710025195727) (lf 3326223))) (node (node (node (lf 46732801122323) (lf 3375433) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 14832738501) (lf 136905372803241)) (node (node (lf 120409073901723) (lf 3359091) (lf 120409073901723) (lf 120409073901723)) (lf 1116998272919437480) (lf 120960776315076) (lf 1080995317913600174)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 1810525) (lf 901214)) (node (node (lf 58827831861283) (lf 131955757547606) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 1585320401323032608) (lf 3277083))) (node (node (node (lf 17044108140563) (lf 3408215) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 16040730831) (lf 58830516477995)) (node (node (lf 10537361557) (lf 3375485) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 122610110881943) (lf 141303419363505)) (node (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 106115691323553) (lf 68725718556701) (lf 1157563659344281824)) (node (node (lf 3020251173) (lf 1884262) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023300) (lf 8302034753247350751392) (lf 3522857)))) (node (node (node (node (lf 630813) (lf 3506487) (lf 630813) (lf 630813)) (lf 7449485359) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 118209782145171) (lf 3490145) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 132505178595529) (lf 139104396091565)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 123709622493337) (lf 25233924200)) (node (node (lf 127005338443943) (lf 126456722931776) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 6510338139) (lf 3227913))) (node (node (node (lf 3422724115) (lf 3408193) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 5436448837) (lf 66528037642313)) (node (node (lf 7969714099905612644488) (lf 3178861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711606425) (lf 6107586627) (lf 7449927759)) (node (node (lf 10625756950164884652056) (lf 131952670539816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4362592303) (lf 52232909905995) (lf 2072701)) (node (node (lf 10920940892388331913224) (lf 123159530176596) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1630279) (lf 122610245099727) (lf 3227925))) (node (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 1695823) (lf 1117024664621465768)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 1761367) (lf 62129856946257)) (node (node (lf 3422871587) (lf 138550545711156) (lf 3422871587) (lf 3422871587)) (lf 864796144299262110) (lf 53332555816989) (lf 7382745150)) (node (node (lf 102816082665643) (lf 1785946) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 123710025179345) (lf 3359011))) (node (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 122060287959190) (lf 132507057660081)) (node (node (lf 94569275629730) (lf 116560715481146) (lf 94569275629730) (lf 94569275629730)) (lf 17248559293) (lf 139103322218715) (lf 1157561459784024256)) (node (node (lf 4094009381) (lf 2064508) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 9445746396616225063072) (lf 3260715))))) (node (node (node (node (node (lf 1335443) (lf 3195187) (lf 1335443) (lf 1335443)) (node (lf 15906218155) (lf 136355146301546) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 10256632915856673923090) (lf 3178845) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1387141674136010772) (lf 62127843434569) (lf 62129722712141)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 68723839311925) (lf 119311441764553) (lf 9445818464107210014896)) (node (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 123709890928845) (lf 3227907))) (node (node (node (lf 13691617436) (lf 3506491) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 120410416439491) (lf 130857454854310)) (node (node (lf 18143619768341) (lf 3342691) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 1008921229322191048) (lf 1957999)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 123709622395033) (lf 17249018089)) (node (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (lf 1459208065542299714) (lf 6376087639) (lf 3293453))) (node (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 7315628109) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 16711590057) (lf 1531274456545771540) (lf 132507192090799)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 4228309039) (lf 12765561280206010400794) (lf 1711436585126035516)) (node (node (lf 15637749925) (lf 136353669906516) (lf 15637749925) (lf 15637749925)) (lf 56630687899719) (lf 1843297) (lf 3375385))) (node (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 7449731147) (lf 61030211084387)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 1540282755446358086) (lf 13577312605488242360368)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 1441187619047702576) (lf 68725718605853) (lf 141304224686305)) (node (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035945575865442498) (lf 123709890961617) (lf 3162407)))) (node (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 61029942616103)) (node (node (lf 100615582834835) (lf 3244383) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 6375596059) (lf 109961363914776) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (lf 5570617411) (lf 139103322218653) (lf 3416479))) (node (node (node (lf 148439304618014) (lf 3162431) (lf 148439304618014) (lf 148439304618014)) (lf 16040468655) (lf 1053962173263995074) (lf 130857387475110)) (node (node (lf 1261021641035644936) (lf 3457383) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12282405017) (lf 5839167571) (lf 62129856897103)) (node (node (lf 35736342749209) (lf 116559507521576) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 9150562459341049888920) (lf 2072811)) (node (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 6376054815) (lf 3244303))) (node (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (lf 11216124835161333678124) (lf 14027432133) (lf 136904835915945)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 16711688345) (lf 121510599237781) (lf 131407411994799)) (node (node (lf 864779649745649816) (lf 119858847760436) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405471) (lf 14967070923) (lf 16980484285)) (node (node (lf 32438613270563) (lf 1753174) (lf 32438613270563) (lf 32438613270563)) (lf 12027736546106405347394) (lf 1585320401457348640) (lf 3162395))) (node (node (node (lf 810733705035423890) (lf 3490133) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691405347) (lf 14027448523) (lf 59930565173291)) (node (node (lf 6241361941) (lf 3539321) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 1540282755446259734) (lf 132507192107185)) (node (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (lf 12953575601) (lf 68725987057741) (lf 141303956250817)) (node (node (lf 1053944579064422562) (lf 131956428636256) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729796874311) (lf 141302345474209) (lf 3408169)))) (node (node (node (node (lf 13423018121) (lf 3408183) (lf 13423018121) (lf 13423018121)) (lf 1433647) (lf 50032947060803) (lf 13208337187768711561254)) (node (node (lf 118209782161559) (lf 3375457) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711974) (lf 12396716473473078771788) (lf 132507057873101)) (node (node (lf 10805829787) (lf 123155503644696) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 136903762043033) (lf 203416228479026)) (node (node (lf 96218610196643) (lf 119859653066816) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 9298154428528259072156) (lf 3547567))) (node (node (node (lf 13825851550) (lf 3309887) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 5167996997) (lf 66527500755017)) (node (node (lf 10805780629) (lf 3391851) (lf 10805780629) (lf 10805780629)) (lf 16711688375) (lf 6107619411) (lf 61030076833839)) (node (node (lf 53330676293661) (lf 1376296) (lf 53330676293661) (lf 53330676293661)) (lf 4362592315) (lf 52233044189259) (lf 1925307)) (node (node (lf 10920940892388331929636) (lf 138551887888456) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 116561655931074) (lf 123710025195679) (lf 3391763))) (node (node (node (lf 29139004497941) (lf 3408201) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 15906480325) (lf 132506789159081)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998272919339160) (lf 120960776315028) (lf 1076488969238724782)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 53332555817045) (lf 901182)) (node (node (lf 10994520702001000833058) (lf 136353804124246) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 123710025212113) (lf 3178785))) (node (node (node (lf 30238247673875) (lf 3424599) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 12684861595) (lf 3391869) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 119311441649815) (lf 132507191877809)) (node (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744801) (lf 105180088500219139439820828) (lf 1157563659344281792)) (node (node (lf 4094009387) (lf 1917034) (lf 4094009387) (lf 4094009387)) (lf 12101532526851584983048) (lf 9445746397716005191840) (lf 3162411)))) (node (node (node (node (lf 147339658756124) (lf 3522871) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 118209782210711) (lf 3514795) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 132506252353743) (lf 1135039063399416012)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 136903762026697) (lf 3080313)) (node (node (lf 127005875314855) (lf 128655746220096) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 6510338135) (lf 3178765))) (node (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 6241787981) (lf 66528037642281)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (lf 12953493673) (lf 6107586579) (lf 7449927727)) (node (node (lf 10625756967207516225564) (lf 136350717116456) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362592287) (lf 52232909905947) (lf 68726792364093)) (node (node (lf 11342766245) (lf 1736788) (lf 11342766245) (lf 11342766245)) (lf 47833655337027) (lf 122610245099679) (lf 3277077))) (node (node (node (lf 10182836931263069331474) (lf 3195211) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132504104607913) (lf 5436465223) (lf 1080992019110232232)) (node (node (lf 2214830107) (lf 3539315) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 52232641470535) (lf 62129856946225)) (node (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 860289795624386718) (lf 51133398294605) (lf 7382745150)) (node (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 123710025179297) (lf 3457315))) (node (node (node (lf 47832447000599) (lf 3359067) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 118761685827734) (lf 141303419314385)) (node (node (lf 98967590600869) (lf 117660227125306) (lf 98967590600869) (lf 98967590600869)) (lf 12953460897) (lf 123709890977949) (lf 3162371)) (node (node (lf 7315234853) (lf 128658296356966) (lf 7315234853) (lf 7315234853)) (lf 119310502125765) (lf 7181492323) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ec4fa863313f1 0x284e319871a9423 0x238a50ac09709fd 0x23ea50bc8d51206) (w 0x286e3a08a198f22 0x1eb250ec7ad005d 0x14017878311e6 0x28860c6818f143f)) (q (w 0x1d0a511c3d909f5 0xd043ab4a25860e 0x28a64818814944f 0x28b614b8a2b91c6) (w 0x7c3bf88f10f3d 0x28c602e8a2f800a 0x1852519c77f0009 0x1e143d04a358d52))) (q (q (w 0x28de3d68785803e 0x4f43d088f30fb1 0x1e64434413d803e 0x1e3c40582809473) (w 0x28e651c88729477 0xa6251ec18b052d 0x234c4574a3f80fe 0x2392520c81b115f)) (q (w 0x8e401b4a4391f2 0x291e3648036948b 0x13f2524c47d1489 0xc7c0134a4b8a12) (w 0x293e48188a8949b 0x294613382ff04fd 0x202a3fec8c70ff9 0x141c27f4a439486)))) (q (q (q (w 0x16941e584e694a7 0x238442845a5896e 0x18aa52ac7af10a3 0x23ac3914a5787b2) (w 0x1e5442d4a598f26 0x296e47683f710b7 0x294a52cca590fe5 0x1e644104a5d87b2)) (q (w 0x1faa52fc2e51043 0x234c47547eb91c2 0xf143094a6190b2 0x29962ad874494c7) (w 0x299e47388e9119d 0x293e3098a4f11c5 0x215c534c8f910d5 0x29b644f881094d7))) (q (q (w 0x29c61418a6f90de 0x21ba539c3bd09fd 0xc9401347958f2a 0x29de472871e94eb) (w 0x29ee4358a798f1e 0x202a409c7971025 0x1a9c3134a7994f2 0x29fe2df850294fb)) (q (w 0x13f252cca590371 0x16743ac4a818b32 0x1e3e3c788aa9507 0x1cb2542ca291011) (w 0x2a262878a878ee2 0x2394545c8f911ed 0x1f02547c745151b 0x1352548c7d111e6))))) (q (q (q (q (w 0x1e4c3f94a93875e 0x1fce17c87448f27 0x1d5254ac6b10ea9 0x1f4254bc4e708d6) (w 0x32c3d687d191e6 0x11b43ab4a99805e 0x23a441f4a9b8eb2 0x23c43e74a9d91ce)) (q (w 0x2a7e3c888e68f9f 0x2a8640a89031075 0x186a551c3b109a9 0x194c396461b8d6a) (w 0x2a9e3568756954b 0x23b43e6c89f0f99 0x2aae34e80269553 0x202a556c5b309f9))) (q (q (w 0x118c3aa4aaf91f2 0x2ac62d085d308c7 0x1d7a559caaf1079 0x1cb255ac5a90d72) (w 0x20f41b44ab78c8e 0x1e463c8889a9573 0x1f2255dc235006d 0xf6431247c9955e)) (q (w 0x2afe23e870c957b 0x189a560c59f0eb1 0x28644364ac3833e 0x286650c880c958b) (w 0x9a555c69b1555 0x2b1e34d869d01f2 0x1fc2564ca190e89 0x1af43aa47f191d2)))) (q (q (q (w 0x1fd63cb87f49597 0x1322566c39707c9 0x23e444c4acf8e2a 0x240c42a486b90d6) (w 0xbfc17348559152 0xbc3c687b49153 0x118a3dac8950f1b 0xf1c309446388c2)) (q (w 0x1ec4463883495a3 0x6f241ac02f0696 0x240c4394ad38496 0x2b5e51c84e695ab) (w 0x1d6243bc8e910ed 0xc1c5324ad98676 0x2b762cf8ad895b7 0x139a3f7c8f90fdd))) (q (q (w 0x189a56fc79910e6 0xcec3ab4ae18302 0x2b9653488e495c7 0x18ba573c3411581) (w 0x1b243124ae98302 0x2166469885895d7 0x1c6a576ca9f0e35 0x8bc3824aef91ca)) (q (w 0x1b2c5234af18e1e 0x1fbe3f7880a948f 0x17ea405c3d70c49 0x4941c24af38a4e) (w 0x3c0594af58232 0x2be6365870c95ef 0x27e44d68641126d 0x2bf622a83b895f7)))))) (q (q (q (q (q (w 0x2bfe4f4850f139d 0x189431586cb0351 0x2c0e00583df1603 0x1a921d9c4550765) (w 0x2c1622c80270b1e 0x17da575c3e115d5 0x189a583c14b0b1e 0x29d2584c6cb0346)) (q (w 0x112c1dc4327864e 0x23c442e4a758732 0x1d6e19b875a90bb 0x2c2e20f841b145d) (w 0x1b043d988931191 0x16c14048c9805e 0x1d12587c267161b 0x1e542634b11860e))) (q (q (w 0xf1c2734b1391da 0xccc1788384962b 0x1e063c08a32962f 0x12bc519c05b098d) (w 0x286e50d88e69633 0x7a58dc5990bf1 0x67c1544b1d8f3e 0x2c863288624963f)) (q (w 0x2c8e13382f304fd 0x1082592c0570501 0x2c9e33f86790876 0xa6a594c2650531) (w 0xef42764b2b80fe 0x28de51b802e965b 0x1e0a597c13906d9 0x15c056478391e6)))) (q (q (q (w 0xfb40574b318266 0x240c3e343ed89da 0x12d451747c7902a 0x187c15448158966) (w 0x2cd619a82989667 0x1ad430a4b3780fe 0x2cee2cf87549673 0x210259ec6b50c25)) (q (w 0x21061b487978f2e 0x18ba59fc1a50c55 0x1a9c3aa4b41834a 0x1c5c50b87209687) (w 0x108442e879e942f 0x4c42e9479f803e 0x2d1625784c690bb 0x13125a3c6ab0ea9))) (q (q (w 0x1a9c3844b49895e 0x1e6443984ea9697 0x13aa5a6c86900fe 0x190c3904b4f80fe) (w 0x2d4e56a88e296a3 0x173a5aac1390b9d 0x13ac4398799112e 0x6ea3ccc07f0272)) (q (w 0x2b5c5a248738496 0x1e463c888e6912f 0x239e09c871f0b9e 0x2b5e43a88f911ad) (w 0x2d5e43d889f1039 0x2c4e02d8b130e41 0x16c53dca7b098d 0x22b647488ac96b3))))) (q (q (q (q (w 0x235a40cc8e91031 0x62c38b86150f1e 0x2d6e24885cc8f1f 0xa0a5aec18b0c29) (w 0x144c2084b5f80b6 0xba5b0c3d90c9a 0x1ac16b4a5594aa 0x1cc53942d585aa)) (q (w 0x1aa42ff861294e7 0x2d96545889896c7 0xc1c5b3c5cf0e8a 0x286e50d871c96d3) (w 0x1d125b5c6ad0ea9 0x12dc5a74b6d85fe 0x227644f889c96df 0x173c3c8c7910e45))) (q (q (w 0x293c38d4b718272 0x1ebe3d7802e949f 0xa6214ac2950c31 0xcdc3ab4b7396ae) (w 0x21bc536828096eb 0x29b657284c490df 0x234c4684b778e36 0x2de6353875691a3)) (q (w 0x189a5bdca8d0e39 0x22bc43c4b7d8332 0xf1c273861310f3 0xf7c050850296ff) (w 0x1cc2814b818012 0x210c40f4b83877a 0x2e162838a22903f 0x1f2a5c3c76f156d)))) (q (q (q (w 0x13941fc47cb91d2 0x21b6474886c89cb 0x2e263a08ac50989 0xa5a5c5c0a71689) (w 0x99c13f4b8d9482 0x1ec446387c4971f 0x23125c8c02f010e 0x2b5c27348c591e2)) (q (w 0xe642154ad78e2e 0x1eae47887aa9727 0x257a5cac50909ad 0xcb25cbc26704ca) (w 0x144c5524b998416 0x62c5c686129737 0x235e46b8716971b 0x2e761368335052d))) (q (q (w 0x267a5cfc453094d 0xcb25d0c98905f2 0x9a5d1c023004a 0x9a2c6c58d0b1e) (w 0x9fa2c9c5930b22 0x11f43844ba59486 0x26aa5d3c3e308e2 0x2b409c8935001e)) (q (w 0x1fc2764ba9815e 0x2eb62d787589757 0x3a42e74baf8692 0x23ec44d85710e8a) (w 0x2ece5a984ee9763 0x2ecc38d4bb58e3e 0xd625d9c637078e 0x292a1acc35b0062))))))) (q (q (q (q (q (q (w 0x1a8a092c1250252 0xaa21adc0230042 0xcdc4b046a3834a 0x2ee65138757176f) (w 0x2eee136834105cd 0x1a82426c8f11099 0x233234fc69f004a 0x1b8c3a186a19516)) (q (w 0x1dcc252870c977b 0x2f0638884ec977f 0xda5e1c4b71375 0xbc43a14bc5824e) (w 0x2f065e08612978f 0x1d525e4c59d0ea9 0x180c30a4bcb8d6a 0x23dc3a1418d831a))) (q (q (w 0x1fc48848f791f2 0x2f3e2ad8740979b 0x2122423c8f3108d 0x1e0c002484991c2) (w 0x2f4654588748f07 0x1fc14d8b5709dd 0x114c3864bd384ca 0x156c4dd44538e0e)) (q (w 0x2f5e342874297ab 0x139a068c0d10019 0x2f6e2d38bd9896e 0x1e9e00f88930f4d) (w 0xa025eec0ef0501 0x1d625efc057061e 0x2f8e1a48be18b46 0x2f961148227052d)))) (q (q (q (w 0xc3c186856f003d 0x1d125f3c7430e82 0x2fae2b88be9861e 0xfe41fd83870751) (w 0x2f061e38bc097db 0x1d123d5c7ab005d 0x1a640134bef81de 0x1b1401b4bf18d2e)) (q (w 0x14405646c58d8e 0x2fd625185f897e7 0x7a47bc8f711c9 0x1e845f3868d0d16) (w 0x1ae401787ad11e6 0x23e445b47a197d6 0x2036474880c8f5b 0x23ec45bca9f0e3d))) (q (q (w 0x23de47b871e97cf 0x1c3a45dc8d31175 0xcc223ac70708ea 0x4e41b44331804a) (w 0x1dfc47887e097ef 0x18b23bfc00502e2 0xa640c08715165a 0x112c5c9462d853a)) (q (w 0x2c1e3b58b068fc3 0x1230dc5ff0c35 0x1e2400247878f0e 0x163c580048f13) (w 0x7a3c5c7a5003d 0x1ea400f47a38f46 0x1e963d8802e803f 0x112017c7b3005d))))) (q (q (q (q (w 0x1edc02247a98f72 0x1ec63ee8162808b 0x9da0b1c7df02c5 0x22943044277900e) (w 0x1ede45186088f67 0x18223dcc8a70c11 0x236c38b46099142 0x1f7e46a87168fbb)) (q (w 0x1c5a403c8d90e2d 0x237c38b48a191ba 0x58e46981628e2f 0x221243dc89f10f5) (w 0x227c3d44885913e 0x20a642188288f53 0x1ec2421c90310fd 0x240c3ef47b19206))) (q (q (w 0x208e47c88228fbf 0x11243fc8f91101 0x23e446b404591f2 0x201e47488069103) (w 0x1fda3f3c8f10fcd 0x23c441747f791e2 0x1eee47987ba905f 0x217a3fcc8f30ff1)) (q (w 0x23cc45f485f91e6 0x9de4798276913f 0x1e72304c8f30c11 0x23843de479d91c2) (w 0x1f0e47087c28f7b 0x1e1a3f1c8e10fc5 0x231c3c4478791c2 0x1e2e463878a8f13)))) (q (q (q (w 0x1eda3d2c8c70f49 0x224c01747b7918e 0x1641c8004805f 0xd9a00fc839003d) (w 0xcd40c582971542 0xcd41b3483984da 0x25b415e89189127 0x229631f871c9147)) (q (w 0x35a453c4e30535 0x3fc26a48bf8046 0x1fc4b448c789b2 0x156c4ee48d3922a) (w 0x1a144fb48d593d2 0x236631f89fa91af 0x102a46dc3ad0815 0x49c05148dd8762))) (q (q (w 0x23861a0875891bf 0x257a46bc8d713f1 0x19da474c97915b2 0x2d1c4b848f18d52) (w 0x2eda479c8e112e6 0x258247cc75911c2 0x23a2481c3370682 0x17fc59c48e991f2)) (q (w 0x2ce63248624965b 0x135c26d83ad0a61 0x25d4470898c9727 0x2fe60d1862e976f) (w 0x2fee119823702d1 0x13ba5fec00f0379 0x122451b4bff80fe 0x4d40988489891e)))))) (q (q (q (q (q (w 0x282c49085cf0b9a 0x11ec2084c0193e2 0xe5c27f4c0388e6 0x9b414b4c0589b2) (w 0x16742cf89ca980f 0x302e2d389cc9813 0x266a604cc0913b6 0x15a451b4c0d866e)) (q (w 0x13aa558c5cf1562 0x217c2114c0f896e 0x1f4450e4c11943a 0x131c43688829827) (w 0x4ec06f80e70a86 0x173c23187a50fb6 0x305625885570b9a 0x1f6a60bc7d70275))) (q (q (w 0x266a60cc13b0f16 0xcdc4b68c1b856e 0x307e3ac88e1183b 0xf3a610c7c30f5d) (w 0x211442687810c06 0x304c064484d874e 0x308e13388809827 0x1541f5843d1099)) (q (w 0xe4422f84c7098a 0xe9c002884a87d7 0x20e61258838909b 0x1522612c64d0e59) (w 0xb845c74c27807e 0x2c7417d8b8e9853 0x150a615c55d0ab2 0x11ac3d58c2b1852)))) (q (q (q (w 0x30a608883430eaa 0x2432615c0c7145d 0x28da616c2b7057a 0x309a617c3450686) (w 0x5b44fb87870ce2 0xd0c3d78c290e5e 0x1d5423583910222 0x2b5427384eb0eb2)) (q (w 0x238c557887f1102 0x27a449b871f11ca 0x309e4e784b704ce 0x1b9a614c64713e9) (w 0xadc4b642418482 0x307e60f89fa9863 0x27f44a989dd184e 0xd0414c4c279812))) (q (q (w 0x1843de87d29867 0x92c1b34c358196 0x270c5a389c4986f 0x30ee44e85cc9873) (w 0x287a56fcadf11c5 0x30f625f84bd018a 0x2fb261fc18b1659 0x652620c5cd0ab2)) (q (w 0x310e0de81bb02aa 0xbec622c16f04fd 0x24fc61b8a0a988f 0x11fc09385c09893) (w 0x312e5c28a5d157a 0x1564626c48b0b99 0x2112628cb1d189f 0x174c62081310f56))))) (q (q (q (q (w 0x6240c28a1e9883 0x7540b6816298a7 0x185435b87af0f0e 0x220425f84bd18a6) (w 0x58e45782670bfe 0x220262ac13b0ba9 0x31663028c57897a 0x142c62dc09709f9)) (q (w 0x3c09c80b098bb 0xfdc24583a898bf 0x24621d4c00f1882 0x214c1e883a9056a) (w 0x25b44cd878d1096 0x31644d684c109ba 0x2274475885904ce 0x277438e88e511da))) (q (q (w 0xd0c19b86b50d72 0x1d644708755068a 0x310632189ac8753 0x192462543a98752) (w 0x2d1c35a89f913ea 0x27721d4c3a90eaa 0x307c1d48c618b3a 0x307e284872c8753)) (q (w 0x24dc6138c610751 0x309e39789f68753 0xea61d48c6393fa 0x1e1a632c3370eb1) (w 0xea44a94c67897e 0x16640398a4a8753 0xea61d489e898d3 0x266c635c2cf1231)))) (q (q (q (w 0x31be5ad891e98db 0x29c602d8a711465 0x204c2a182e10501 0x28cc43488711086) (w 0x155c258826700b6 0x31ce338854098e3 0xcdc4df8c7118d9 0x31d64ee89fb0eb2)) (q (w 0x20560b6816f1029 0x1e1263acc6118e9 0x31c460a4c778ab2 0x1d6419b8343068a) (w 0x1c7c476889d13ba 0x99c6234c79937e 0x15b42b48784988f 0x31d46308c7898f7))) (q (q (w 0x18921d4c9e90752 0x180c50f4c758d86 0xea44a94c798c02 0x30d601d8c348753) (w 0x8fc03087bd0f5d 0x2fdc1b4803b01be 0x37e14082e706ce 0x27f254cc2231531)) (q (w 0x37a1d4c3a90e62 0x1e5c133833705e6 0x23944778aaf1046 0x31f600783fa81bf) (w 0x764175803b0195 0x19fa63fc7d10ff2 0x6ea640c6790876 0x3841734c83801e)))))))) (q (q (q (q (q (q (q (w 0x4741c24c858502 0x32263f18170990f 0x99c17e805d0501 0x323625784ea9917) (w 0x16c5fb8ab30501 0x12cc3028806991f 0xb3c15b89089923 0x267c35589a09927)) (q (w 0x27e435589f6992b 0x3266356899c992f 0x247264dc5131849 0x118c2e64c9d859e) (w 0x1f643d58c7b193f 0x1c7c4fd4ca18fae 0xb9c54c82e49947 0x204c4778ca2994b))) (q (q (w 0x32964118ca4994f 0x32a6490871f11ca 0xa645f28c210111 0x308465288169843) (w 0x99c645828100aa 0x308401f82e6994b 0x28a441082991957 0x32961338ca51012)) (q (w 0x1312656ca9f1049 0x29ea1d1c4b30746 0x2642657c4b500aa 0x175427e848b0a2a) (w 0x16c486813b012e 0x32bc3c3816d0506 0x1f5c58e8c7b0746 0xd0c3d587af143a)))) (q (q (q (w 0x29a413387571772 0x311c64588ed113a 0x32c638f88e5155e 0x31ec1d18caf0f0d) (w 0x1eac3d78a1d163a 0x168c2d083431967 0x322c53487550eae 0x32d638f88e5155e)) (q (w 0x1ebc065822305d9 0x1e263c487870faa 0x12cc262838b1101 0x13223c4ccaf0f12) (w 0x1ecc1c582e504fa 0x220435d86bf0446 0x31ec40a87a7143a 0x5bc0b682670ad2))) (q (q (w 0x99c3c4882314d2 0x322c4118a6902da 0x168c3ab88e5155e 0x1e2638f87590b42) (w 0x1c7c4728a691965 0x13241c587b29967 0x88c51b47b39102 0x87411381b6996f)) (q (w 0x1f4c3ce80129973 0xbb40db80cb0c86 0x8741118227036a 0x4c12781b49977) (w 0xbb4245848f02b6 0x31ec09d80cb0baa 0x1f5c4008b1d0fa2 0x32cc3d58a1d0f36))))) (q (q (q (q (w 0x1d642d185a11976 0x23ac3c988230eae 0x311c64588ed113a 0x2abc141805b00aa) (w 0x6d6133871f11ca 0x2ac6650813b1561 0x13fa650c3e1006d 0x32ce04b851507b2)) (q (w 0x323a65dc86f1689 0x1d4c5584c8f85e6 0x1e2465a83450686 0x322c476889d02da) (w 0x1c7c4728aaf188e 0x32f63c48b22996b 0x2a0265fc351006d 0xa643ac8a8180e6))) (q (q (w 0x59c0f34cc1902e 0x330e01f808a83cf 0x331625984b50f05 0x27b2663cc7b1466) (w 0x27b2664c9ef0d56 0x167c6464ccb8d6a 0x2c741d18782999b 0x333e02c80530747)) (q (w 0x31ec6678cc514f5 0x2af2667c7ab143a 0x12242e64cd18c92 0x1eac1d18a1c99a7) (w 0x327e2d08c9e8747 0xa040b680550746 0xbfc5c78c8b188e 0x21b41a1834504ce)))) (q (q (q (w 0x23fc44e88fb101a 0xbaa66ac56b16da 0x18140658cd783b2 0x1e1c3ef87cf0fee) (w 0x1542618b1d0f46 0x322c140844702da 0x2db43a18c47171e 0x238c5458aaf1046)) (q (w 0x336613382ff11ca 0x15ac66dcbe716d9 0x335666a893699bb 0x2a5a66fc46b09cd) (w 0x22bc3ee4a978b5a 0xea466a89e899c3 0x12d402a84c699ab 0x131c0b68cc499c7))) (q (q (w 0x32c02e8ce5850a 0xbfc50e87d119c6 0x23ec406886d04ce 0x32a673c56b16da) (w 0x99c645828100aa 0x24dc29a8ce699d3 0x316a673c5a10b46 0x1741424ceb8a2e)) (q (w 0x33be33981d899db 0x339a678cceb1329 0xb943ab87590446 0x2db447a882105ce) (w 0x339e13382ff0ad6 0x20344108ce905cd 0x33ce13388fb11ea 0x311c0fc8a5f1011)))))) (q (q (q (q (q (w 0x15cc2ba8b1d14bf 0x1f546798b6d0e86 0x99c17f87a50f56 0xa1267aca9b19e7) (w 0x6c0b780cb00aa 0xb940b0867303b2 0x2034403882105ce 0xa1613388fb11ea)) (q (w 0xea466a8ce713d1 0x118c09d85d299ab 0x1e943eb85a119cf 0x33de44d87d50f9e) (w 0x287253cca79188d 0x339e44d87d919ce 0x1e2c01d87d50195 0x33e61338c470502))) (q (q (w 0x339a67dc6b10d25 0x311c3c28a1d0b42 0x33f638f88e5155e 0x33f267fc16d145d) (w 0x33f619b8343068a 0x16840ec87a10ea9 0x1e9c1758a1d0ffe 0x311c67c816d0f0a)) (q (w 0xd1413382ff171e 0x2db42b78beb0686 0x14d46538d01904a 0x328e54f8ca2994f) (w 0x6540dd4ca7994e 0x65635a824f0c8a 0x23ea322c6b903b1 0x329e6538d039946)))) (q (q (q (w 0x26e2680c8fb1a01 0x34164b2891119d6 0x1a3439a8c9d133d 0xd142d08a1d0f0a) (w 0x6da64ec3370686 0x1f7c304860d0c22 0x32c02180010006 0x5bc0fc81fb05d6)) (q (w 0xd1413387850f42 0xbfc3a18beb0686 0x339c3aa8b6d0ade 0xd0c1a28cf7193a) (w 0x1d0c5f58825066e 0x23ec5b6856f05fe 0x340440787931012 0x330c5f946098a6a))) (q (q (w 0x1e140fc82eb0196 0x1e9450e87d50f8a 0x99c2d0859f0b96 0x18361a18341068a) (w 0x18463d388c10d25 0x25c25f9c3371835 0xd143d08bf30e6a 0x18343aa83430682)) (q (w 0xbfc3a18beb0a6a 0x1f343048b6d0ade 0x209447d8d011022 0x30642e946098a6a) (w 0x168464f84630ade 0x1424291891297e7 0x246416789029833 0x33ea616c337185a))))) (q (q (q (q (w 0x16843aa8c9d8f42 0x2c743d387ab1182 0xd145b687430ade 0x20345ef8c470686) (w 0x19da661c2ff04ce 0x31fc20c868b0c0a 0x1ebc50e87870f0a 0x99c17f85a10ea6)) (q (w 0x31fa20cc343068a 0x1fb440288b5032a 0x287405484890916 0x327c2e785cd005e) (w 0xd1413382ff0ade 0x1d5419b83430682 0x1fdc32287aa8153 0x2a467c8b1d05d6))) (q (q (w 0x208444e84190eaa 0x23f447a88ff1176 0x1c641a183451986 0x2e3c0b68c470fe2) (w 0x2034140805117be 0x30b4054c2ff04ce 0x65665385350c12 0x1c3a304c4850ba5)) (q (w 0x2fcc50e464584ba 0x6541d448b58f0a 0x15bc0ff88b4832b 0x2db45f58743171e) (w 0x23b45458aaf113a 0x2fce17f871f11ca 0x1d5450e88c11939 0x7fc30687850f4e)))) (q (q (q (w 0x2fac3a18b8f0ade 0x2abc41187cd16da 0x1c7c47288ed1516 0xd0c1a282ff17e6) (w 0x104043460d866e 0x31325f9c4ef09ce 0x65449b4c2d8ade 0x297e1338a5e832b)) (q (w 0x1d5c35d86b30d25 0x1e143d38a1d1182 0x2db43a1856f14be 0x31362d085a305fe) (w 0xb943ab80511531 0x2034410828105ce 0xbfc62688fb11ea 0x32762d085a304ce))) (q (q (w 0x330e5f58a1917bd 0x2444673c5171981 0x313464e89b91516 0x1d6429a82670b3e) (w 0x20344108c8499ef 0x32165f588fb11ea 0x18267dcc4d0eb1 0x32c3e987bd193a)) (q (w 0xb9c3ac803b0b46 0x23d440688210502 0xbfc3e9ccfb11f6 0x3212683c53504ce) (w 0x3134642c26705fe 0x33ee6428cfa989b 0x99c17f8c850fa5 0x7fc65b47d38a6a))))))) (q (q (q (q (q (q (w 0x208c5c782e50eae 0x32de13388e5155e 0x24b4407885907e9 0xe7c1de84010502) (w 0x135427d804f0c62 0x24fc2848b95183e 0x15bc2e48cb70e3e 0xbfc5b687430aaa)) (q (w 0x168c2cc8c8504ce 0xfd62cf89310b42 0xb943ab803b1531 0x2034410828105ce) (w 0x16841fa88fb11ea 0x321413382ff0b46 0x2a6664487a287eb 0x1f4c49783f50eb1))) (q (q (w 0x335429a83a9032a 0x18e43db87de832b 0x1c7400080030086 0x204c17588ef0196) (w 0x311c0fc868d1012 0x222c44487cf003e 0x99c17f8577110e 0x1fbc0de43f5888e)) (q (w 0x1ede0b78c4703f6 0x15de2bb878b1111 0x3bc5ef87c90165 0x111c3db857701d6) (w 0x99c17f8b6d0e86 0xa0440688248f6f 0x15dc07280ef05ce 0x2db43a1844714be)))) (q (q (q (w 0x27a23e4c26705fe 0x43467c4195832a 0x44408380b08fa7 0x221e00780b08fdf) (w 0x42e085803f0195 0x222609d87ab0fad 0x273c4d68cb313e9 0x1502445c91912da)) (q (w 0x1e143c18435097a 0x167464f85cd143a 0x156c6818b6c886b 0x2a448a4a5f93ba) (w 0xd044b48d01057a 0x1eac0738c168153 0x227460bcc9f0b9e 0x10d266acb6d11fe))) (q (q (w 0x227466a8cc300a2 0x2db447a88ff1086 0x5b4054855b0b3a 0xbfc5c78c470502) (w 0xcdc1a1834504ce 0xadc4cb40a994be 0x24045b6855b12d2 0xcdc52f80a91026)) (q (w 0x2a0c4ee40a98682 0x2a60ca83a90152 0x208c17385390eb1 0x2a44f44a5f91ca) (w 0x1c7c15b893e8153 0x23ec493892b153e 0x2a0c5b68341066e 0x2a449a89330ab6))))) (q (q (q (q (w 0x2f52054c1950752 0x105c2a041958ad6 0x105e1368cc08753 0x129a5eac2f917ed) (w 0x28b438e4cd58892 0x32a516c6390316 0xba617282e904ea 0x327c1808441146d)) (q (w 0xd143a287410b9a 0x32680c7590686 0x2a44a94d0381a6 0x342619b8bd48153) (w 0xfe2619c26d1865 0x2872685c46308d6 0x902686c3450686 0x7e417242418d66))) (q (q (w 0xda0fcc3010e86 0x1cc44db4d0f88f6 0x344604b84fd0a2a 0x248c4868769123d) (w 0x12242458d111a27 0x1e143eb813b0baa 0x168c2cc8d0d0f56 0x344619b83430b42)) (q (w 0x168c2cc8cb11345 0x32c63a983370b42 0x122468ac7d718a9 0x34662448c549a2f) (w 0x1da43d58d1713a9 0x168c68889d9132a 0xcdc1a1859f0b42 0x268c15a89209a23)))) (q (q (q (w 0x344419b8a791a2f 0xad46584d119136 0x1c7c5218c8a9963 0x248465889d69a37) (w 0x345a658c59f1a36 0x344268bca9f0e3e 0x32c619b8d171962 0x34520daccb50369)) (q (w 0x282c35984910f56 0x283c4d189b50ed2 0x25c27e8515036a 0x16842d185990a6a) (w 0x32d40da89d6996b 0x338a65ac59f0a6a 0x1f440658ce914de 0xd9c173823f143a))) (q (q (w 0x14d41338cb505e6 0x20fc41285a10b46 0xbcc6544cb59136 0x32d44908caf036a) (w 0x16842d1853504ce 0x32d63988a0e9953 0x1d5c6518ca91a36 0x32a64df80a91962)) (q (w 0x1c7c476889d1561 0xd1453c8d1b1563 0x32c63ac83370686 0x282c5a38735140d) (w 0x32c450789a30ed2 0x30e2688c759066e 0x27244c987690e6a 0x32a43ac83371a22)))))) (q (q (q (q (q (w 0xad44954c398152 0x441fc4ca9866e 0x1eac475879b10b2 0x124431e86b30e36) (w 0x7d411183a28923 0x2c8c64582e502ae 0x23945348aaf1046 0x24ac1798caf0e3e)) (q (w 0x1d5c248893d0ed2 0x14541de892d1952 0x24c404b84fd0a06 0x16642d185a10b3e) (w 0x24ea1d1c90504ce 0x1da449e8b470e6a 0xe8c3ac83371256 0x30e44a0893f125e))) (q (q (w 0x5b466743a38152 0x23945348aaf0506 0x16c133871f14f2 0x16841a189fb0923) (w 0x1e241414c398b46 0x99c38f88e5155e 0x14d44fd878980b6 0x323e1338c8e9953)) (q (w 0x2c9261ccc391951 0x26fa592c26705fa 0x327a61cc9371872 0x1c7c24888ed113a) (w 0x34460b68282999f 0x226c436880d198e 0x300602d80a51802 0x73c175801b0195)))) (q (q (q (w 0x202425a8cc51042 0xbec0b78c4714e2 0x1ac468687d11802 0x283c4d187691416) (w 0xd143aa8267199e 0x6e3ac83370686 0x2abc44e8b2519a5 0x1da447288ed138a)) (q (w 0x271c4c9871f14f2 0xd0c1a2801b1392 0x1222538c759066e 0x322c14085cd05f6) (w 0x23b449e8aaf113a 0x1c7c02d876911ca 0x250449f892f1256 0xd141a1833714e2))) (q (q (w 0x2a41d18c390eb2 0x31521d1c53504ce 0x33f44b987d7091e 0x240c4bb87690f56) (w 0x168c1a08343066e 0x23b444e8a9f0b42 0x32f40da448f8e3e 0x6d638f88e5155e)) (q (w 0x3082247cd1b091e 0x226c436881919c6 0x12243eb813b0baa 0x1da450586b30f56) (w 0xbcc17e82fb1346 0x25d41a08a27194a 0x14d4133848f141e 0x26fc2cf85a10b46))))) (q (q (q (q (w 0x12441a18788891f 0x32a23c4c5a10b46 0x14d43c489750682 0x32c0ec82ec8faf) (w 0x27143e887f90d56 0x1da403b8183143a 0x2c9414c8c0717ca 0x2abc4118a291326)) (q (w 0x289c47288e301be 0x259438f8a790682 0x123c3eb89c9138e 0x16842d1853504ce) (w 0xa0c0aa8cc481bf 0x2f9402d8a33143a 0x2abc5148c21180e 0x32bc47288e314d2))) (q (q (w 0x249c38f8341144e 0x167c06f893f125e 0x37e13385a30b42 0x249c4b28a711961) (w 0xe8c06f88e1176e 0x37e29a80a905b6 0x29e463d8d0d0369 0xe8e65a85a10a6a)) (q (w 0x2874247c7f903b1 0xe8c39889c88faf 0x14d43c48cb48747 0x2ede223878494e3) (w 0x30063a98d0d0dc2 0xe8e1d18a71137d 0xe8e1d187311281 0xd0c1a28a791561)))) (q (q (q (w 0x15b44fd8759066e 0x4ec24485d294e3 0x30e617e8bdc9563 0x2abc44e8c471562) (w 0x1e9447288ed0fb6 0x271431f86b10e3a 0x27244e389930ed2 0xd143aa826714e2)) (q (w 0x29c63ac83370686 0x2b2c35c88150f65 0xa0c0b684910f4e 0x29e44728a69155e) (w 0xd143aa82670e3e 0x124602d87590686 0x26fc2b6856913f6 0x208c17547b394e2))) (q (q (w 0x2e3c67488e503ea 0x290c17d82670e3e 0x28743e88c7b0e3e 0x24ac3b4893d0d62) (w 0x1ecc4a0893f125e 0x1d541a28343066e 0x14d406f83a30eb2 0x12242ea40df8152)) (q (w 0x1f6c3b4813b13c6 0x22743d2899718f6 0x23b41a183371a1a 0x29e438f8d1b036a) (w 0x279c4dd89e50f12 0x16742d185a11266 0xe2c21b84228277 0x201c43f84c50a82))))))))) (q (q (q (q (q (q (q (q (w 0x305444d889910da 0x343442f81b58962 0x1da45058b470d62 0x32c450789e51346) (w 0xd0c1a2875504ce 0x33f21d1c759066e 0x15a44f2871f153e 0x1d641d185570ada)) (q (w 0x305c17e82808747 0x1f6c19b82671562 0xd143aa86b10f4a 0x31da3c4c7590686) (w 0x227462387890aba 0x343447288ed155e 0x271431f86b10e3a 0x271c4dd89930ed2))) (q (q (w 0xcdc3aa83a31392 0x15a424843a38eb2 0x31c400d89e50ada 0x15642e6401b8eb2) (w 0x2c9468687850912 0x2714557889d0d62 0x1da453c88e511da 0x271c4dd89930e3e)) (q (w 0x1d541d1801b1392 0x1d6419b8343068a 0x217c5ac81b48037 0x24f45a386b11a1a) (w 0x24ac25885570ed2 0x2504499893f125e 0xd141a183370036 0x37c09d87590eaa)))) (q (q (q (w 0x1e1200dc2670152 0x37e6868c01087e 0x266a00dc01b13d1 0x99c61c413b8ed2) (w 0x25843b48972836b 0x124639889dc8747 0x1ece4fe85698b3a 0x2ac240ac8231079)) (q (w 0x1e243d281b50fb6 0x1d6419b8343068a 0x1ba3c4c7550d62 0x27e249ec0f50092) (w 0x4ee3ac83370276 0xffc203862513e9 0x15644ee493f876a 0x122468685cd0f0a))) (q (q (w 0x1e222acc343068a 0x23b4557889d188e 0x1e2631f871d11ca 0x29426d8b93127d) (w 0x34343c284330b06 0x22041c884e6927f 0xe4603c87830972 0xa0c0b681b3015e)) (q (w 0x24fc26b49e5955e 0x99c4e789e5009e 0x2abc5928d0d0b06 0x6cc03980ae927f) (w 0x13c4fa828314ba 0x24fc4d6850709ae 0x110c2238c7d0dd2 0x343424487850b9a))))) (q (q (q (q (w 0x2c941a1834504ce 0x1ab42ac8583155e 0x1a9c3ac863f0d62 0x21644688a790eaa) (w 0x1f344718ad511d6 0x2abc59288ed113a 0x18ba2acc71f11ca 0x3c685493f834e)) (q (w 0x156409d49e58c86 0xe8c15a899a8277 0x1d6419b88e11a26 0x2a400d87b30276) (w 0x1ecc054813b0f12 0x6e4fe89370036 0x282c5a3872f140d 0x6c50789a30ed2))) (q (q (w 0x2a43d98759066e 0x150c21c85488037 0x1b3436780368277 0x2c4028808a8747) (w 0x1b822acc00f15ee 0x1c72343c48d0d0e 0x1b36409864311de 0x28fa00dc01b13d1)) (q (w 0xbcc5fb47898682 0x762538c3370f67 0xf7c0064ab18fee 0x2e4e1a88ca096b3) (w 0x2774600c55b19b5 0x341a60ac759194e 0x329c64284c1194e 0x6c60a859d13ba)))) (q (q (q (w 0x30e65468b6c982b 0x6c66e8c15137d 0x1d0c2b78cb6982b 0xbfc4728a8b16da) (w 0x2a6c2d1871f190a 0x183629a860d0eb2 0x30543068c011265 0x6e4fd89e90036)) (q (w 0x1cd4306c4770855 0x1bc1cb85530046 0x14245ca84d5127a 0xe5c20083b49803) (w 0x315623884aa982b 0xcdc61bc2f3186d 0x2c94623878498e3 0x31ee2898a2298ef))) (q (q (w 0x31f41fc83a107a1 0x1aac63f8a1c87a3 0x43c2ce86b3194b 0x1d5c54d80e102da) (w 0x2e3c62382e70eb2 0x20f440688230502 0xbcc1258367107e 0x1d844fc899b066e)) (q (w 0xf42653c2670eca 0x12bc27343d1801e 0x2a465389fc9953 0x27d2653c9370036) (w 0x2c72657c9f90d5a 0x1d0c3d5856f0d22 0x330c17f88fb16da 0x32c61a1834504ce)))))) (q (q (q (q (q (w 0x31fc2b78c3b104d 0x330c686848918ee 0x99c1408343068a 0x29440b68c4705fe) (w 0x2d1c39a89f6904f 0x76261dc76f13f2 0x2a265ac2eb02da 0x10d261dc01b1876)) (q (w 0x2944623805102da 0x2034421889d0502 0xd0c47d88f511fe 0x156c5418b6d068a) (w 0x99c66182ff13c6 0x2db45b285cc886b 0x311c24488270ab6 0x99c6618cb1101a))) (q (q (w 0x2d1c3588343068a 0x1dbc21a87590eaa 0xd045418914886b 0x2a421a8c93059e) (w 0x10d600d8ca71876 0x32741a082b712e5 0x12261338cc30b3a 0x292c5ca80471801)) (q (w 0x1440b68418904f 0x203c46886e493c7 0x30bc63b82470d22 0x15bc2e486e59a1a) (w 0x1d4c1338cc30b42 0x5b42ce841896cb 0xa045288c4700a2 0x23d440688bb1042)))) (q (q (q (w 0x2d945b688fb11fa 0x10661338cc305fe 0x1d5c35986ab03b1 0x5b406587d50ffa) (w 0x311c17382e500a2 0x2034410828114a2 0x106462688fb11ea 0xbfc1338cc30912)) (q (w 0x10662d1859d0ede 0x24644e78c5d12d9 0x12261a0859f0b32 0x42a3feca8b1981) (w 0xb9c01d80891522 0x206441082810532 0x321447d88f5101a 0x10642448c93189a))) (q (q (w 0x168c2ce82ff04ce 0x329c05484350b3e 0x12e427340898036 0x106660687588217) (w 0x99c661859d1939 0xa0461a82e6886b 0x23ec47a880d1042 0x303421a8c8519f6)) (q (w 0x22420c859d0b46 0x329c17f82670982 0x29443e98cb48113 0x1f4e54a8c2e8913) (w 0x15bc2b589c50d22 0x330c17f8b6d0e86 0x16c4df4a9184ce 0x2a4447d880d0502))))) (q (q (q (q (w 0xd0464982ff04ce 0x172437289c49523 0x1d4c2d0856f0ad6 0x278a2e4c2671986) (w 0x20845288281188e 0x23f447a880d1176 0xbfc2e48b6d11f6 0x17261338cc30b3a)) (q (w 0x3412372ca190501 0x33ac4ea49e38ad6 0x34625b2c973123e 0x1f6c47f889d066e) (w 0x1742d083430f4a 0x1312600cb6d068a 0x33143c388070716 0x32c1758c01039e))) (q (q (w 0x1f44672805500ba 0xd0c1a28d0d0f5e 0x23d4410886d0b42 0xbfc5b688fb101a) (w 0x16742cf8b6504ce 0x278c68283410b32 0x2a442cc859f0b92 0x33c20e7c3410ede)) (q (w 0x339460b85990b3e 0x2c344868c9f1a1a 0x23fc436880d113a 0x240c2b58b6d11f6) (w 0xd0c19b81cf1326 0x73e17f8267068a 0x1d621c5ca1916d9 0x321467b4435886a)))) (q (q (q (w 0x166454189bb1a0a 0x10d621a87590b3e 0x3314065816d19d9 0x1ffc3ea8285096a) (w 0x203401787a5143a 0xb9411182e711f6 0x1d5c13388f51042 0x168421a856b16da)) (q (w 0x2a0c17f87590b46 0x6c0548089039e 0x123a00dc937194e 0x88c044ca1d0d56) (w 0x2a6c3ab816d021e 0x6e00d89e88153 0x1ffc17f82670911 0x203414041cf8f4e))) (q (q (w 0x10d62c184d6850b 0x135a244c21b0375 0x31dc50e448f8a16 0x26ee28384d48b93) (w 0x1312085c3bf0215 0xcdc5fb43bf8962 0x2a4600d895293c7 0x2d961cc844b0769)) (q (w 0x61430a4c0189aa 0x62c60341858c06 0x30d61a98cbe982f 0x1d0a61dc13906d5) (w 0x232c18086c10d1a 0xd0c1a2878d185e 0x317604e800c989b 0x321610e82270375))))))) (q (q (q (q (q (q (w 0x21dc4368b8b1919 0x324e34887429717 0xc0c3a24c9d8602 0x1d02658c571194f) (w 0x32c458e856f0d1e 0x1dac4fe4cb5993a 0x32f619b899b196f 0x32fe50788a51419)) (q (w 0x31264d182f31891 0x288a65eccbd0eb1 0x16c2644a238a1a 0x331e61b899a9987) (w 0xb92667c8ef0f2e 0x311c5c782e70152 0x20fc41e880d1046 0x334e62482f30153))) (q (q (w 0x2364667871d1346 0x333e4fc8267181a 0xcdc2d38731132d 0x339645289fa99b7) (w 0x333a674c5a70921 0x32de5488cbd196e 0x5b4440815f0371 0x15641fc839109c6)) (q (w 0x31dc09f848d0162 0x18fc133800f164a 0x198c31244e3955e 0x32f615a89228ab3) (w 0x28743e287db09c6 0xd0c4bb86b10f4a 0x1d644708755068a 0x283450783610b8e)))) (q (q (q (w 0x21643c988e5136e 0x1f344718ad511d6 0x31f2667ccbf11da 0x30bc24686e1088a) (w 0x13940584ceb8ea6 0x1f6c63b813f091a 0x1d5c35987a5143a 0x311c2d785ad19d6)) (q (w 0xfe2272cb25001e 0x1722676c46308d2 0xfe4058848d0212 0x13ec27e83bd00e6) (w 0x172600785990a0a 0x4243d287db027d 0x2724678c05b15ee 0x33ac3ab86b30b92))) (q (q (w 0x2c9427289d919da 0x311c31f85c7001e 0xd0415a897699ef 0x1cd45044cfb9246) (w 0x279c67d87570d56 0x268267dca0d0b4e 0x1f6c2714cfd98ca 0x1ac468687a50f8a)) (q (w 0x23843aa83450686 0x216456a87cd0eb2 0x238c47689910f26 0x229463288e511d6) (w 0x13f42dd8ca089c7 0x144404b82a9034e 0x15641de8bf3132a 0x1ac44ce87a50f8a))))) (q (q (q (q (w 0xd141a186a70d5a 0x23843aa88e90666 0x238c4868ad50eb2 0x31944d188a509c6) (w 0x138e2e382db19fa 0x1f540ec8c590195 0x1e9450e87830ffe 0xec0708223005e)) (q (w 0x2a6c3ab816d021e 0x2c8c14082e705ca 0x23945578823188e 0xcdc17986430e3a) (w 0x99c50589a11366 0x3c6768cea8ab3 0x1f1631f83371322 0x26542e48cf11325))) (q (q (w 0x30dc359899109ca 0x2c943e28a9b0eae 0x21643e68797188e 0x23b44778aaf11a2) (w 0x18fc45288e511d6 0x43c04444e58b8e 0x1d5c0b682270113 0x311c17382e51536)) (q (w 0x203441181bd0376 0x312441f883d0fe2 0xbcc1258641001e 0x13944d189b5066e) (w 0x316a272c55904ce 0x336c4ca85c98a22 0x166419b8903121a 0xe942af84c48f8b)))) (q (q (q (w 0x22442d884b10f0a 0x331a3d2c7a5143a 0x229447787970f8a 0x268c19b8cd28f8b) (w 0x138c2ac84e50f8a 0x13965a38c2689c7 0x31c061855f145d 0x219a2acc5490a82)) (q (w 0x27f23e2c493003e 0x93a448c9f909ca 0x6e60de81b90432 0x1d5a009c79b0025) (w 0x16ac0b1479b8d56 0x124461389f50b52 0x16644df89cf170a 0x26d62c484d682c7))) (q (q (w 0x23ac472863f02c5 0x31c3d44163914a 0x2c8e258826700aa 0x289c06f8b131115) (w 0x27dc35585ff0eae 0x16a425888810e5e 0x18fc1f4873113ba 0x311c13388eb11a2)) (q (w 0x239455781631916 0x27ec4fe8ce9114a 0x30da06fc89113f2 0x269465f8337153a) (w 0x3e42fe4163941a 0x312635987569117 0xad44b64cc78686 0x3c66dc91919a7)))))) (q (q (q (q (q (w 0x171c64587a519da 0x1ba645c9bf188e 0x2c1c4da84fd013a 0x322c4d64ceb8a0a) (w 0x273c4b682b519d6 0x1aac3ab8a27068a 0x21646748cc7184e 0x23944758a69155e)) (q (w 0x27ec2cc863f114a 0x1402272ca9109ca 0xa64254807308e2 0x17ec4bb84510682) (w 0x276428882b50bee 0x33dc4918cfb029a 0x234442c8a290f9a 0x238c4768599155e))) (q (q (w 0x26dc66788e511d6 0x27e42728a0f197e 0x32dc1338a9106c2 0x2a461b44e581be) (w 0x58c13384e28153 0x37e54880df09ca 0x58e2dd85b9006d 0x27fa06fc0df126d)) (q (w 0x138e3aa8b470d5a 0x309a272c8e112d9 0x16c231fca270d56 0x18fc4b647b58f6a) (w 0x135a31fc9f9056e 0xe5c1da4c8b8af2 0x13642c38c14996f 0x18fc4fe4cbf972a)))) (q (q (q (w 0x5b40708ca48c7f 0x311c1738cc70eae 0x20344118b8f0502 0xbcc61b883f107a) (w 0x16b42d38997066e 0x26d2652c2670b5e 0x266c1798281009e 0x30844b64ccf84ce)) (q (w 0x246440c82bd0eae 0xa04586883f00aa 0x266c19b82f3186e 0x16a42d58ccf137e) (w 0x333e652826713ba 0x2abc41e8c711335 0x333e4fc8731199e 0xbcc6388ab31619))) (q (q (w 0x32944ca89b91226 0x14a428d850f0e62 0x329613389f9199e 0x269419b82f30151) (w 0x224431f8ca5141a 0x2a606f82671522 0x228206fc14d0bed 0x2a449b463f8f2a)) (q (w 0xf1c1e18c4c8153 0x139c3aa80ef0aca 0x238c5458ad516da 0x12dc321871d11ca) (w 0x204c4778ce48f2b 0x20a641489009123 0x313647a88430a81 0x32962b28567185d))))) (q (q (q (q (w 0x1d0c0da868f185d 0x22944728a8b16da 0x1d543588c4705fe 0x27e43ac889113f6) (w 0x33641fa48918152 0xd141a18c2f0b52 0x111c55781b51046 0x2a2c5b682ff0e86)) (q (w 0x19ac3ab43f591ca 0x14e466b4ccf85ca 0xbfc58e81cf0fee 0x33e20e7c1b504ce) (w 0x73c1738a5f021e 0x6d4347868502da 0x1d0c64e827f198e 0x2a2c557882316da))) (q (q (w 0xbfc13388a511ca 0x33ca0e7c9f913f6 0xb9c6638a9b021e 0x229617f82671042) (w 0x159c3c28cc71439 0x16a45b68c9d0aca 0x73c4484cd78b56 0x56c0db41cf8152)) (q (w 0x1b7c36d87d702da 0x208417587550d62 0x39440788090f26 0xd0c1a28267036a) (w 0x1a3c5b68c9d0fa6 0x1b6e17f87430d0a 0x1e0c2b28c3d0751 0x38401d878518fe)))) (q (q (q (w 0x28743fc81d905d6 0x1d545a3816d0d62 0x210c5288281188e 0x23ec47a880d1042) (w 0xd1417f82670db6 0xea63ac89f90686 0x307236dc825199d 0x335c3e446df8682)) (q (w 0x1d5c0b680888f93 0x311c17282e7198e 0x23d4406882114a2 0x2a6c3e4808991f6) (w 0x1f2617f82670b8e 0xac01685a919e9 0x99c5868c6c8fa7 0x22923ebc7c905fe))) (q (q (w 0x1f5a407cb6d0ac2 0x203c41d880918e2 0x99c3e980890f92 0x27e436f87c905fe) (w 0x2a454881cf0752 0x2a60ac81708113 0x5660ab81f503b1 0x1c7c0e7ca430501)) (q (w 0x22449b41d980b6 0x1f2602784d68753 0x30ba3e9c49113f9 0x15242a1846b0872) (w 0x318a3ebc4b709ce 0x20ee3aa880f8d72 0x106c33e84470a89 0x1ec4629867d8d82)))))))) (q (q (q (q (q (q (q (w 0x12fc25e878302da 0x1e34465813b0e22 0x1f4c41d8d0d185e 0xd1436c826711c6) (w 0xb8417d82fd0686 0x1d5445c888305be 0x232c388867c8f63 0x203c617878d0276)) (q (w 0x1ec438e86390fa6 0xbf41a183450db2 0x220c16f82e105f6 0x17f233ec7551172) (w 0x1ec607c83850dfa 0x343233ec8b70cf9 0x13ac273839108d6 0x9743854391896e))) (q (q (w 0x13c4da89fc8fa7 0x99c4728aaf0502 0x32f44d2480f8e3e 0x203c548483b92ee) (w 0x19f61d4867d137e 0x26d42fb8ac70ea1 0x16644fe87670b12 0xa02448c2f1101f)) (q (w 0xc9c02789910d9a 0x17cc25284a309ae 0x203c4fe87670b12 0x166419b82671122) (w 0xea4548867d137e 0x1d443d88aaa8cfb 0x11c03746cd8ece 0x203e1bd85fc8f63)))) (q (q (q (w 0x135c36683270946 0x271c4d187670b12 0xea4548867d141e 0x30ba33ec3370666) (w 0x27dc25886b90276 0x4ee398872f13ba 0x1d52366c4b10a85 0xbf4472887f0276)) (q (w 0x4ee38f82e105f6 0x220a448c25d0709 0x30bc20d8547116e 0x1d4425885a90aaa) (w 0x1cc45838aab13ba 0x4ec2cc899b184e 0xb8417d82fd066e 0x331426442fd8ece))) (q (q (w 0x22966178d0d0886 0x266a17ec2fd13f9 0xbf40ec8a4399b6 0xbf619b834104ce) (w 0x1634563c4a30bf9 0x24641928327029a 0x76419b87671336 0x76441d826705e2)) (q (w 0xd0413382fd05e2 0x2a4433e89fb066e 0x1f5c4e742fd8752 0x1d544df89dd0a0a) (w 0x238c56a887f14f2 0x1c7c4728aaf164a 0x1f5e2d389ce8cfb 0x20ee4df89dd0a0a))))) (q (q (q (q (w 0x273a170c2e10cfa 0x5b428287550722 0x9fc4df89dd1076 0x2abc4718ad505c2) (w 0x290c133871f11ca 0xb8619b83410e62 0x4ec30385a91149 0x16c0ec8881098e)) (q (w 0x27744fb8a430962 0x239453487310e5e 0x29e468d82670e3e 0x27ec1708341066e) (w 0xb861278c428277 0x1d5209dc13b13f9 0x4ec17e43918b52 0x1bec2fe413b9522))) (q (q (w 0x19f6586891885fb 0x2b3209dc6df0275 0x1bee27f86df88f6 0x20ee13387c90501) (w 0x1c744fd48a585fe 0x1a0c382863114f3 0x23bc3aa87430d4e 0x166445288131202)) (q (w 0x12943b982ff0be6 0x155447d8b6c914b 0x26fa452c8a51946 0x26b241dc2ff1076) (w 0x23bc4fd8c1d96a2 0x30e460e4c3d9026 0x30f441d89fb0aaa 0xea409d89bf114a)))) (q (q (q (w 0x343c46e483b9522 0x20ec4cd48a5804e 0x1b0c313483b866e 0x2a2c3ca87b6983b) (w 0x3c32188e507ea 0x27ec4d689cf0e3e 0x141461e8c470502 0x99c2e389bf0a32)) (q (w 0x14744df43f585fe 0x2a4441d83f51232 0xfd609d83a90db2 0xbfc13381d913f5) (w 0x4ec19b83411486 0x16a4565413b87ea 0x1e561d889ba87eb 0xa023dbc5ff1469))) (q (q (w 0xa6a41dc05104d6 0x287251ac299044a 0x30f62348c39822a 0x131a629c11f0141) (w 0x1584537c28114de 0x1ec5104c6385fe 0xa6414b860100ee 0x30f2636ca290fbe)) (q (w 0x4740a74c7f8f0a 0xc2c099836c9947 0x87c0ad81d6997b 0x1b84533871c83af) (w 0x28ee51d8816843f 0x10421f3c39707cd 0x21bc2644a67894a 0x330a667c4af00b6)))))) (q (q (q (q (q (w 0x155c5194cc3895e 0x1c5a66cc4b119af 0xcac0134cdb903e 0xf2c50f4ce58652) (w 0x194c20943c98792 0x185c42a83f88797 0x21561e3863b001e 0x13b443cc8790c2d)) (q (w 0x8c01086a499d3 0xa6c041878699d7 0x135a676c18b0c02 0x167c4744cf18a0a) (w 0x2d3c51c8a3299e7 0x1f7c47a4a39895e 0x33de43585ce99eb 0x31562078c550825))) (q (q (w 0x224a67cc87b1755 0x1c942fa4cfb8496 0x1ab45de4cfd8bf2 0x125409a85d49a0f) (w 0x343e3618cd09a17 0x2c42689c33b052d 0x1d5a68ac71f151a 0x23da68bc34717ca)) (q (w 0x1a9c3ae4d1985fe 0x3c40768b448ebb 0x10f421f8b489a37 0x347e25884c69a3b) (w 0x1e3a690c34517c1 0x318a3c7c6a90bfe 0x20b41884c6380b6 0x12c4631482d8f16)))) (q (q (q (w 0x33e667c881c98c7 0x348e03f8b73169d 0x1082692c81f0535 0x15cc3a043898712) (w 0x1c7c5a984ec9a4f 0xd2403d82989a53 0x324e1868c929a57 0x1d62696c03b0191)) (q (w 0x34be1a482990226 0x18ba698c6b90f55 0x1b943a14d338352 0x2f4e1e38bd29a6b) (w 0x12c458c85a71699 0x16c4378b18969b 0x34de32a82d290df 0x204456a87cd07d9))) (q (q (w 0x16c66782811012 0x2a6c3da43ed895e 0xf0c2734d398eb2 0x2a741b44d3b8b5a) (w 0x5bc67f4a9d8e3e 0xce4042829899ff 0xc1c1b3408584ca 0x34fe2d387589a7b)) (q (w 0x9fc14b81af1a79 0x6be40688190f2e 0x2db26a0c4690c25 0xc146224d438ad6) (w 0x31163b68ab6860b 0x35162588561098d 0x1d126a3c761156d 0x21dc3164d498ac2))))) (q (q (q (q (w 0x4b458d462d9032 0x28be1d08a2e9637 0xd9a6a5cb5709d9 0x55413f42198432) (w 0x89410c4d4d82ba 0x353e0a385f48433 0x2ef26a8ca8b1079 0x1d626a9c24b060e)) (q (w 0x13aa6aac1070212 0x28da6abc4b70b36 0x118c24b4d59867e 0x357624f87049ab7) (w 0x1c226afc5a709d5 0x1d5a6b0c483047a 0x12dc6af4d638d6a 0x35962d68aca9abf))) (q (q (w 0x139a6b3c09f0551 0x2b0a6b4c4b70b36 0x169c5a34ac38c96 0xe2e1c58a509ad7) (w 0x3092572cae50991 0x14943964c258a4a 0x1fc0564d6d8ca6 0x13ac58d80ac9adf)) (q (w 0x13b423484ea9637 0x1294324840c9ae3 0x35d62cf85cc9ae7 0x35de14682c702f9) (w 0x1c7261cc4611871 0xe125d2c265174a 0x3dc06b4d7981f2 0x35ee45b883e81ef)))) (q (q (q (w 0xed26bec5a70ea9 0x92451b4d7f88ae 0x360e20383b29b03 0x305e4e88c1712fd) (w 0x173a6c2c0fd00dd 0xa5a6c3c1370ada 0x21ac5a24d8984ca 0x2ba2435c05d1b0e)) (q (w 0xd0451382970d4e 0x362e222861095d3 0x363625287730bf9 0x2a6c6aa821d1439) (w 0x172c54e4d8f8eae 0x2a765f387450b97 0x1c3a6c8c57919e1 0x36563b48d9384be))) (q (q (w 0x2e1452e81270141 0x12140748a369b2f 0x121661685cd0b9e 0xc341a5882f1639) (w 0x674313482f85fe 0x17ca6cdc64b1b33 0x285a6cec4a50a32 0x3946094d9f8962)) (q (w 0x15262a48541021a 0x189427d86cb02c5 0x304e32483d90a1a 0x368636485b90901) (w 0x1ce408b80f301ad 0x12f46334da38aa6 0x11640808026897b 0x116628484d48203))))))) (q (q (q (q (q (q (w 0x319e16382c90029 0x1d1434783031639 0x86c6244da58e82 0x139c23583ce9893) (w 0x9a6d3c59f0eaa 0xb926d4c3190636 0xcd41368893102a 0xecc0048070902b)) (q (w 0x1e5c1b343b381fe 0x257c61f89889127 0x229e38a88a69b57 0x257a6d6c25f0e0d) (w 0xf9c2094daf85f2 0x1ac26b44138822 0x34461348d109b63 0xa1a5c4c6851711))) (q (q (w 0x2abc545830f17de 0x36ce0e282a897df 0x2b3a6dac1fb06cd 0x198a567c1d900b6) (w 0x36de3178625038a 0x28fa6dcc63d0e35 0x1aac5ba4dbb8676 0x118423686e09b7b)) (q (w 0x370618483669b7f 0x2b4a6e1c2f90e85 0x2a5a320c641001e 0x11b466f4a9795aa) (w 0x1acc1a3875695a7 0x99451d8dba99bf 0x1b8a6e2c05b060e 0x36026e3c6910492)))) (q (q (q (w 0xe9426242438486 0x15d43a24d818ae6 0x2dda6e5c30b1b93 0xbc447b4dcd895e) (w 0x374608884ea9b9f 0x3c4394dd38eb2 0x159c2b287849bab 0x376607785769baf)) (q (w 0x376e25b85a71629 0x2b626eec0eb06d1 0x5940be4ddf8b3a 0x18262d086089bc3) (w 0x378e22384410ba9 0xf9e1e583e70821 0x15ac2738bd10e81 0x1d026f2c59f095e))) (q (q (w 0x240374de78ad6 0xb3c161806e9bd3 0x37b600583e29bd7 0xa326f7c2650535) (w 0x34944594df180d6 0x29f60c08a7c9be7 0x36226fac8a7169d 0x11c5254df78676)) (q (w 0xbfc3a14df9972a 0x37f62d08aca9bf7 0x34d267dc2f919f5 0x2f9c3a04dff85fe) (w 0x35a701c56b1c03 0x1c0374e058012 0x38262cf8b469c0f 0x1732705c1650c55))))) (q (q (q (q (w 0x301a706c59d0ab6 0x2a3c3914e0f8682 0xda709c56b1c23 0x12c629480b9016) (w 0x79e11881e698a7 0x366a70ac5051369 0x17fc59e4d9b8d96 0x385e3218bfc967b)) (q (w 0xea2631c26718c5 0x6b409d43a984f2 0x20be187882e8277 0x1b4a2acc4b10ab1) (w 0x6a368c6d1006a 0xd84679401b84f2 0x2260d680888da7 0x4ea3c7c6350f1d))) (q (q (w 0xc1c417413b84f2 0xfae38883ea905f 0x13f2574c26d15d1 0x8dc01b4cf3813e) (w 0x104422783b89c33 0x28ec51f4e1b881e 0x131c2aa8b1a9477 0x207453487cd10f6)) (q (w 0x1fc02d8a3f102e 0x28ca58dc265095e 0x2d8a67bc13919ee 0x15844ed4b6399c2) (w 0x2f520cac195137a 0x241c4a28e1d866a 0x35a70fc9471286 0x33d43a04e218096)))) (q (q (q (w 0x2514136894299eb 0x10441cb8afc9c47 0xb3c16680150796 0x194c25285250be6) (w 0x8a423388c89c4b 0x210c3ac87550a82 0x38a62da80369c4f 0x13ea715c1a70c4d)) (q (w 0x2fc43854e2d8a1e 0x982717c5e30296 0x1a8c0064e318406 0x38d625485f29c67) (w 0xa7a046c08d0019 0x2dca14fc34104da 0x33525b9c34104da 0x72400a4cd588de))) (q (q (w 0x321f3c3e70393 0x195c3874e378136 0x15040878d2c9c73 0x56c558410f8a8e) (w 0x3943428b1d0432 0x301c17382e5088e 0x9b43f98dc3193a 0x23944118a8b05f2)) (q (w 0x23bc3cb88e31452 0xc2412483668433 0x2ac63b98dac8493 0x13ea696c6b512ad) (w 0x4a401b4e3b87aa 0x8b43844e3d8472 0x39062b087409c7f 0x3682721c0f9029d)))))) (q (q (q (q (q (w 0x38826d0c3e1093e 0x2741544e21823e 0x295e3288a569c8b 0x10a2723c64f0c4d) (w 0x185a724c4770736 0x1e12725c18b0c76 0x1d0450e8d1d0402 0x1afc2e68bb10e8a)) (q (w 0x2cec2b58be31aca 0x9a726c89b0b3e 0xed2727c5870b16 0x394626b84db0a32) (w 0x394e19d82c31349 0x13f472ac0470141 0x1a8635086e09caf 0x29c11482011169))) (q (q (w 0x2ec43ac8745088a 0x1d045bb84c70b9e 0x167c257856b1676 0x23945458a69153e) (w 0x2b5466688ed113a 0x2e6a370c71b11c6 0x86438e48b58eda 0x17ec22884a88433)) (q (w 0xcec4d04ccd8bee 0x11ec23f8b409cb3 0x3976108828c9cb7 0x9a72fc50b09b1) (w 0x18a22c0c5850b02 0x161632486c907ae 0x12ce25984b51441 0x27d2730c2011059)))) (q (q (q (w 0x36d2731c9370c72 0x2a6c4644db58402 0xb541464e658eae 0xc5c18a802685ab) (w 0xc5e37f85f6862b 0x8620f2c1e5006d 0x375c6d24219866a 0x2a6c2d587ab143a)) (q (w 0x23945458c9d0eb2 0x1eac6d246ff998e 0x32761a28c9d194a 0x3274652c6b10721) (w 0x23945458cc70dfe 0x99c52f8b6c8dff 0x297e4728a8b05fe 0x159c6da87851b1d))) (q (q (w 0x2db61b483670aca 0x2fc264eca8b0fe5 0x328c2f94da58b16 0x142427d4ca38bfa) (w 0xaf415d80149baf 0x39a63b78b9a9ccf 0x39ae1b38ab304fd 0x7ec6c780eb176d)) (q (w 0x34f41b48a251622 0x7ee183883f11f6 0x29325dbc069004d 0x1be410a43218642) (w 0x15842a346f98e02 0x1c063258d948a8f 0x2b5a526c6bb1a61 0x393c26b4d31895e))))) (q (q (w 0x11c41f14d958a3a 0x39be32886289cdb 0x39c631381a71015 0x2ba52cc00f14b1) (w 0x2aa600787231552 0x2ef2739ca8b179d 0x224c4804e758496 0x1fb63f68c429127)) (w 0x98273bc7e30f45 0x39e63868705041a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(9,213310087823369),(13,123156577083445),(15,224855228514332),(23,222656339492894),(34,126033542186047456325828627),(66,11437373174605322559519),(68,1080962870575276073),(70,873787398823288983),(84,1315105519970877477),(104,873801142920011931),(111,77379554490089514531823769),(123,851282594758877330),(128,130306960498860),(133,1540282755446284355),(135,7018411948854286449054533474811925),(146,1121514519010992287),(157,1116927346164015145),(158,29017023774026831604449304),(172,1342130966160039973),(177,123710025162926),(194,13208364209916566904867),(198,13208364209916567019555),(202,1008926177526521949),(215,71953004475806366127747356737088667689),(218,1387159816480661533),(220,6166585413867124914234221310279688),(228,11879514249),(231,1697890048424689684),(235,1342104577746755623),(236,4464494904794943995929),(242,1058459173606678686),(243,102266125508775),(252,114859537981652103437107245),(253,1891580567334928437),(268,37783396483986936281129015),(271,4464621033075992494160),(288,13577312602188096593961),(289,34155032438498081972142108),(292,11806479219254303899693),(315,118779101842672837326028818),(322,1896048432028991508),(330,886398317425758355710418542615),(335,1396148323769171990),(362,614082641869839596455638401188),(368,3390116213350489841147795270465873049312108552),(372,6369374840931900075437192479227932),(382,633898146639552635517456285856),(386,11363487112521276825641),(394,112163139592379),(395,596757527166580597898155270304),(400,112163139592373),(403,139101912703165),(408,9298082356639026282652),(428,105565935583414),(429,131957302050973),(452,12175256455500821782597),(453,563000534916046884),(456,7382720591),(465,131407411994782),(468,131952670105653),(473,8154415753665008828565),(479,1531274456948449348),(484,31133049908326391303356434),(485,75264524574546076341141640),(488,446504633550722663928597685292693794922521),(499,338961285152716275955341551987456782770328),(501,102762347536947974739910709),(502,215427259202817858582060670998),(506,6912958543),(521,574473699433001613256558190728),(523,15348663965047520190519),(524,12885671995),(538,1139531116745236628),(553,9445818464106941358256),(556,1121517267924459716),(561,663631),(570,9445818463007429746864),(578,58488567355925535639224927048329166878),(580,89464347858002508314361864),(583,990910129816936596),(584,2072666),(601,31132976175410885589000222),(606,218259165700130),(625,128658296414302),(626,12214583355),(675,104576695492558151838416922),(676,57491017589530227767376192838092308498),(684,7017946483097062294205434597572642),(692,16979337311),(699,29017651170518961221894172),(704,121510733455532),(706,1085494517682479270),(710,139103322218668),(713,139103053717676),(722,1540287703517159503),(740,1013431976378949785),(741,36573585139585928441348156),(772,1585320400450560032),(774,1053954476615459010),(776,4132561623149539852316),(781,1612347497383510054),(790,1042417452724886891449029156886),(799,187473309876274),(800,89464679944441726964629529),(802,77380144848956864553558189),(830,11363878943281715257394),(835,111225344864161332294426697),(847,138554573168874),(848,14056927951404959334480),(849,1040435979809480854),(866,132507192090782),(870,12765570287955625025562),(872,131957436268774),(873,837769592759312449),(877,126941232931663381042520114),(879,1035950523265114309),(880,309521583664748075587218178078),(882,1715904446934171668),(892,77682376290325531360313508),(893,69521462848593782441025686),(895,1697925786579460155),(896,76473450484245342916714665),(907,237501088940082),(941,60479448293435),(942,16039788606),(959,2435168398105980977170),(960,213859441066002),(961,216058464321554),(962,216059135492124),(963,218257487577106),(964,11437373171306787651609),(965,220457182003228),(966,224855362748446),(967,34156102471260893316792361),(968,23690420328),(969,3481897),(970,990910129817362633),(971,3547457),(972,240188780772717484930513690649),(973,7584178238),(974,3252489),(975,27203708975719462916685852),(976,940872212884411088938564173854),(977,217708402933788),(978,462799971675467593026881775148632824332316),(979,222656205258780),(980,129660319644891343849947155),(981,213860246470686),(982,3416427),(983,217708537167902),(984,810733705035440277),(985,96717644530288698228908057),(986,29017724957496355705962526),(987,13208377722364784074790),(988,15053020601789232726050),(989,3219733),(990,3252501),(993,3252503),(994,29017208394613598349262876),(995,2547993),(996,120960776314901),(997,3449113),(998,3514649),(999,3186971),(1000,3219739),(1001,77380144857966262831554733),(1003,14362075227),(1006,233103042428978),(1007,227055728476210),(1008,128656686538949),(1009,3252517),(1011,3186983),(1013,3252519),(1014,8194826371814366485389596336398344),(1015,1261042532360593416),(1016,3449129),(1017,1711436584052072507),(1018,3547433),(1019,3186987),(1020,3219755),(1022,14057391879887851544626),(1027,231453774987314),(1029,8781695141206379839646),(1030,3449141),(1031,77379554481080115716956349),(1033,3547445),(1034,2398346977999168340010),(1036,3449143),(1039,3547447),(1040,3383611),(1041,3416379),(1043,5050869703185709365504841402974360),(1044,3121467),(1046,22971952030670855738851356),(1047,309507981736482249234144673822),(1050,23576414949485369715179550),(1052,34155954726159423440871465),(1053,1387141674135920659),(1056,1950094376940568608),(1057,3383643),(1059,3219781),(1060,3252549),(1062,2804229396314603143186),(1064,3252551),(1066,255045269985462691974577700889),(1068,3481929),(1069,3514697),(1070,12986944728737794744345),(1071,3219787),(1077,240188780772717486579781115933),(1078,3449173),(1079,27808503967444253712728089),(1081,89464680084053315413131272),(1083,3449175),(1084,12654934865557425012774),(1085,3514711),(1087,3416411),(1088,229254751731762),(1090,3514715),(1091,10330505466592283009046),(1092,23576414872910430543773720),(1093,77379554481080115716661397),(1096,77380144655278989490102432),(1097,1715907196317302832),(1099,28413151353713250492006420),(1102,3514721),(1103,3219821),(1104,235302065684530),(1105,16710549528),(1106,37056611910404247012571990770710708360),(1107,11437373184502000967718),(1108,94905288805022433649508378),(1110,3449191),(1111,3481959),(1114,1121528813467656393),(1115,3448953),(1117,3481963),(1119,923340188796805266),(1122,3187055),(1123,118761551593629),(1124,33854018603831621241389086),(1128,3481969),(1129,8043600154838470156311),(1130,123159933067357),(1131,131957099831405),(1132,136347026006057),(1133,65289853509024612403929224),(1134,65289853509026811628535944),(1135,1004420374849577106),(1136,6308716599),(1139,4464548966684787482649),(1140,105565600006238),(1144,109411956125732189210689610),(1145,1080992565643952187),(1147,68727597793340),(1148,105565330849851),(1153,105565330595899),(1182,98966449619093),(1183,1071983718196240559),(1242,1139534415280119956),(1245,990910129817329860),(1265,11806353092076122890265),(1266,99136381820408424284102681),(1288,136355549855849),(1289,206716307120231),(1290,972895730301067417),(1291,544992736093814834),(1292,3121461),(1293,563016481123401820),(1294,215509513912350),(1295,2877989338365145890834),(1296,31132717844420014532444178),(1297,1040455223880638665),(1298,1711436585125814325),(1299,7382458423),(1300,3383607),(1301,3088695),(1302,4464575970687882510377),(1303,210472778962622732014591377426),(1304,210472778704296257388619669522),(1305,12544200348022960726041),(1306,1396146124410445846),(1307,2878034374362090684444),(1308,28413151353713248679927833),(1309,215420307399717210549720915988),(1310,11437445230550093021225),(1311,11437373172956055093273),(1312,2941239),(1313,4295409688),(1314,131405465510046),(1315,132507192058014),(1316,131404995747998),(1317,1121518367436087446),(1318,213862461562910),(1319,4464607518978239905862),(1320,1387177408666705956),(1321,968391031363518614),(1322,179775386009630),(1323,1040449724912836774),(1324,36573843294895179458445337),(1325,13909313446075121041416),(1326,1040449725718405270),(1327,13909408031562363527221),(1328,3088713),(1329,108202919607636519910236233),(1330,1711436584387829820),(1331,72846340934460285912662152),(1332,3416405),(1333,2793801),(1334,1697907642758479940),(1335,27808430166957159992410132),(1336,11806353092076055732249),(1337,118761684787223),(1338,14228742341),(1339,3407993),(1340,25234964584),(1341,544986138151632916),(1342,127558851878951),(1343,986406529182982294),(1344,118761684983831),(1345,6510305342),(1346,2548021),(1347,1121523865665339585),(1348,1121523865665331393),(1349,3416445),(1350,3121529),(1351,207266331197500),(1352,123157383282747),(1353,990910679573176515),(1354,7584071759),(1355,227054990278735),(1356,2804103279580172009500),(1357,647230),(1358,37783396411924394440900668),(1359,3449209),(1360,2629943),(1361,990910679573176521),(1362,1153058409979510985),(1363,7584145470),(1364,36573843294895178585915412),(1365,139104396091548),(1366,1013430327178879126),(1367,3416373),(1368,72846562344937564031951017),(1369,2629941),(1370,58829979639870),(1371,1153058409979633880),(1372,1873533183275270176),(1373,113262516822174),(1374,1071984270166909129),(1375,77380144830929271837483184),(1376,6510272574),(1377,1085498367583641769),(1378,3121493),(1379,77380144799410672119685280),(1380,169882935853116),(1381,6912983119),(1382,1035941177416278213),(1383,102763159162152673310318617),(1384,108202919607636519910301769),(1385,1540292101295194191),(1386,3383639),(1387,3615985224646304251954),(1388,6308765751),(1389,14020088499305101926453),(1390,53332152950839),(1391,1697908742404325446),(1392,130857454854183),(1393,7382507575),(1394,1697903794266341396),(1395,53332152901687),(1396,1396242891365900343),(1397,1085495069049020623),(1398,28253823080),(1399,27918278760),(1400,9445818463007429755055),(1401,77379554490082916455153817),(1402,9445602263833278406807),(1403,10330505466592283009044),(1404,77380144830941916288123055),(1405,131954818482281),(1406,121510263562434),(1407,136903761068118),(1408,72846340961471986796920994),(1409,72846340961481333518287016),(1410,1067481769648562348),(1411,9335065933273479258269),(1412,1085495069048692899),(1413,32342123319906909152313362),(1414,11363577188362316300313),(1415,11363577188362718978073),(1416,1711436584052072501),(1417,36573843380487764587225113),(1418,12618036868861838114889),(1419,9445602257235134111805),(1420,12544200349122673680409),(1421,5192853994419858785923800360198169),(1422,213310356422684),(1423,1040435979809530006),(1424,1071983718397690025),(1425,129660651843928801602093075),(1426,1387141124380139545),(1427,7343049350197241128486661276581930),(1428,1396149973036736534),(1429,11437373169107428753433),(1430,1612347497450889254),(1431,11806353092076122800153),(1432,10330469444392132485142),(1433,8818593132952688189590),(1434,11437274092114985500694),(1435,93694961046369001565208601),(1436,1085498367583789254),(1437,7382769751),(1438,1612347497450889286),(1439,1044962120432017571),(1440,1071983718196240547),(1441,1957982),(1442,1531274456680013844),(1443,7584178270),(1444,1531274456680013892),(1445,8892393620597372223599),(1446,27808651550417786673471513),(1447,12617996332616565317657),(1448,206716306792489),(1449,3088727),(1450,12986944728738600329241),(1451,2810167),(1452,1040449724778561682),(1453,12987016787982040137801),(1454,108202919607636519910039593),(1455,11363577184513824161817),(1456,9187518998432739565704),(1457,279806791481557325432404623410),(1458,13624737989),(1459,4612122919274463854624),(1460,37782510954696408232796192),(1461,7584145502),(1462,792319408096315425963318427708),(1463,12617996334815924117529),(1464,36573843403010711197589529),(1465,188570204037142),(1466,7382507579),(1467,4464580490782197825604),(1468,1957950),(1469,25569468520),(1470,1071984270166532259),(1471,272378244514564324466885279817),(1472,69823657405494696363671704),(1473,122060219670551),(1474,1040453574143418569),(1475,1121528813870317761),(1476,37783101309053563436679236),(1477,127242910916704578211946521),(1478,2231322579063310837932587447894057),(1479,1387141674538803236),(1480,23576045938027306682605586),(1481,69823399079018971484577950),(1482,1121517267924459668),(1483,102266795630643),(1484,7084401006900703273116),(1485,1153058409979502793),(1486,1396151622572630054),(1487,1067476271016558792),(1488,8633941019887496151101),(1489,923343489412317364),(1490,4464580473187998277668),(1491,596758434119163686108693807280),(1492,693314129225165643134317805588),(1493,12617964804669589348377),(1494,5838979103),(1495,5838921759),(1496,1891580569482674205),(1497,4464575988282216226838),(1498,544987237797380118),(1499,959378882359926933),(1500,105565330980923),(1501,1414163272303042586),(1502,37783101322573159686701104),(1503,72846562326919315621159088),(1504,886468435344661454830246109206),(1505,981901272838471763),(1506,122609372348567),(1507,208919893876844),(1508,7382769755),(1509,7181492318),(1510,7822104082230603603991),(1511,1711436585126076507),(1512,3121495),(1513,255044061059611542253212057625),(1514,96718677692073663508471833),(1515,1711436585461702716),(1516,1540282755714834502),(1517,188022595969094),(1518,11363613217159335264285),(1519,11363757328498918924313),(1520,6510067743),(1521,6510010399),(1522,1396176911071592495),(1523,3121273),(1524,1711436584051974173),(1525,1711436584387518493),(1526,812186592599899358982828531720),(1527,1878069767647297565),(1528,132507057873052),(1529,846835010684043062270151082008),(1530,77380144799411771899748512),(1531,11806353092076257116185),(1532,1071983718196175011),(1533,131403384914083),(1534,89464347903039054343864345),(1535,12617996332615760011289),(1536,990910679573160136),(1537,8560293671679284551816),(1538,7969961830873486770324),(1539,1396149973305188390),(1540,123159933796447),(1541,1008923970718392411),(1542,12885418043),(1543,1540282755714834454),(1544,32039412254177979615526942),(1545,1085494518890553545),(1546,128106796474565),(1547,767592345487607791976542822441),(1548,1121515618521759768),(1549,16711606336),(1550,1085496718383702182),(1551,1153058409375523029),(1552,51509836397080758508651464891606171666),(1553,1878054926186668085),(1554,1153058409308496073),(1555,2072682),(1556,136905372803174),(1557,225328059175747842285173440539),(1558,12987070831177568460873),(1559,2878034383708946268188),(1560,16711688246),(1561,170428262178838),(1562,113262651236535),(1563,96718234826099056934559785),(1564,1765463286167887918),(1565,11806353092076257017881),(1566,1765463285496799278),(1567,13208350699117684908073),(1568,109959283810345),(1569,6004321182859828938082193601011720),(1570,1121528813870391512),(1571,1387141124380270633),(1572,7583703087),(1573,70126220942336723674374345),(1574,14056842373115293614154),(1575,12986944728738533318729),(1576,960747859536672919386398752796),(1577,100065961246871),(1578,594281344819634415148780257416),(1579,1878054926790713394),(1580,1878059874593038386),(1581,999917878961954969),(1582,968380584794800279),(1583,84628386370172851560062998),(1584,14630527071),(1585,4612095892726682656793),(1586,6308765755),(1587,16711590025),(1588,1121514519010205719),(1589,16711688216),(1590,1022569605315196526715778514969),(1591,871582328814331690534245572632),(1592,11806425149670093660201),(1593,856688058825026596009967050834),(1594,1085496718383702214),(1595,118788325313792732328960025),(1596,3800475178431318048786),(1597,1121523315708190921),(1598,99135754491495030840434713),(1599,28714792440736857998065692),(1600,13355938164155175510058),(1601,89464347903039054343880729),(1602,10920972448372451778568),(1603,77379480572492335946268831),(1604,1787953244006555682),(1605,1013430327178862740),(1606,1540282755446382614),(1607,29319587364915352709799961),(1608,1896074272699867186),(1609,1711436585461260333),(1610,1080992566315180096),(1611,16108044399),(1612,1035933474995691584),(1613,1153058409308414153),(1614,1878069770264780859),(1615,193520556802127),(1616,1040449724778659998),(1617,633893310309008307953239031960),(1618,7584047183),(1619,1711436584052023325),(1620,1540282755446382662),(1621,28685426399224403712367090287527294349961951641623),(1622,3088699),(1623,16108011631),(1624,1711436584387567645),(1625,1040449724912951449),(1626,14316384837784073674811),(1627,112163609436357),(1628,10920972448372451778596),(1629,27808503967444253712728084),(1630,11806479192864883712025),(1631,616564567795119657949796556948),(1632,15348663965047520157746),(1633,12544177830023884349465),(1634,216059739791394),(1635,7583785007),(1636,1080992568462663776),(1637,1053965465556934752),(1638,633897843965326329546490314912),(1639,26297272829388478740840473),(1640,1085498367583903945),(1641,12953264182),(1642,123159329726664),(1643,102762273745468080341295129),(1644,12544222869319833788441),(1645,170980635459634),(1646,4612231007314318417973),(1647,7583752239),(1648,197368914526258),(1649,1531274456545533971),(1650,139101912670389),(1651,125737472686828178211528754),(1652,257522661627167870579594543126),(1653,138554371817629),(1654,8052884166607562796324199464247330),(1655,90069069184355891866329122),(1656,1013430876867567764),(1657,999917878961954975),(1658,4612172461069388365874),(1659,240188780772708477731258933273),(1660,11474266672099597148185),(1661,96718677764131257345040425),(1662,75264229467180991491211424),(1663,22972025781609006702493714),(1664,940940819941138015565172400156),(1665,986394981894971547),(1666,75263823580189798806503448),(1667,37783101313563761341595696),(1668,11806479210458210852889),(1669,58492846981491014014633025383424040985),(1670,215509514051643),(1671,1085496718316462281),(1672,1387137825039998996),(1673,1396151622304153638),(1674,563016480049340469),(1675,170427993702447),(1676,563016481123033141),(1677,1531271707766530077),(1678,1531271707766693965),(1679,1531274456948449300),(1680,6510043167),(1681,28412966863741869063815193),(1682,1950088878576943126),(1683,1711436585125978189),(1684,544983389171138582),(1685,1396146124410314777),(1686,1053941276301123636),(1687,170427993702431),(1688,3615985224646505578546),(1689,71939609554645283163668642),(1690,4612172440176049930260),(1691,75264524651098472638218392),(1692,3542180233401858375710),(1693,1540278906820091977),(1694,11806479192865823432752),(1695,6107619390),(1696,108202919607636519910367311),(1697,14020088499304699224117),(1698,1531292598890307604),(1699,1139547611097522392),(1700,1711436583985127484),(1701,1400667318371532822),(1702,1387141674136035363),(1703,68010268698602297355673759),(1704,3121473),(1705,309519166034519324153791029289),(1706,270367),(1707,1540284404982276118),(1708,23576857680353086241341468),(1709,1513271053890756684),(1710,77380144857966264442429647),(1711,188022595969046),(1712,8892402629997260054577),(1713,7181492286),(1714,6912925775),(1715,968378385771577503),(1716,1540284404982276166),(1717,62129588363351),(1718,1153058409979584713),(1719,10330568524683647590420),(1720,1540278906820091926),(1721,72846304040963891955007624),(1722,1585320401323090000),(1723,9187325324954648723604),(1724,77378373754336014173970581),(1725,2629753),(1726,7382720599),(1727,130305551278274),(1728,12544348966810664149065),(1729,8597178153177540239554),(1730,851279295821291666),(1731,12986944728738130567197),(1732,1396149973036736550),(1733,4132561623149070090268),(1734,72846082657525255842046112),(1735,215508440195105),(1736,1013430327111753876),(1737,77380144848956864553558185),(1738,1013427025690697876),(1739,69823399142073763710042258),(1740,1071984270166581417),(1741,132506654728361),(1742,77380144799411771899814089),(1743,4464580494081135386674),(1744,8892371098751414689994),(1745,8191345281055142977682),(1746,8892398125847408255189),(1747,846849518089071388343602315330),(1748,112162871140533),(1749,886435797151788240368145219625),(1750,77380144857966264442167465),(1751,6863008519275973943350),(1752,990910679572979865),(1753,1049443179064270998),(1754,1441211808504856621),(1755,9150666055327894012102),(1756,206716307120201),(1757,11437373174605322534937),(1758,62129588150331),(1759,13577312604388730855503),(1760,11806479192865823391789),(1761,1711436585125814331),(1762,37782141979267693317365785),(1763,111225787599531549473120301),(1764,1711436583582269469),(1765,1711436583582310429),(1766,4464580490782332067908),(1767,103912238424172),(1768,12617996332616565383199),(1769,1540282755446358047),(1770,732894659248600801855731449881),(1771,1121518367436087494),(1772,29017651170518961221894165),(1773,1540287703517159497),(1774,11806335077677747634205),(1775,53332421386295),(1776,94569275646117),(1777,1585326998728319008),(1778,4612172460519297032262),(1779,1711436585126076501),(1780,878300893853974677),(1781,1121502420557537426),(1782,963883583378350243),(1783,1396146124611698710),(1784,959370086870974617),(1785,1616822506151526422),(1786,846844682090599979853371719705),(1787,1396151622304178214),(1788,9187478468785342161043),(1789,1711436585125765173),(1790,6913007695),(1791,4612172439626294116372),(1792,68727597793372),(1793,563016481123344469),(1794,878304192523108507),(1795,810737553594581141),(1796,62129588412503),(1797,1044962120431870115),(1798,1585335794821455952),(1799,170428262178854),(1800,563016480854868028),(1801,4612231011163414634556),(1802,1139534415213011092),(1803,89464975092337560468619289),(1804,131405465313438),(1805,70125667485961969869537416),(1806,96718677692073663307112473),(1807,6490846498365386159343272775655476),(1808,102265051635863),(1809,837769598329061427),(1810,633900564638729786918658711745),(1811,8376912496917237589239450678476830),(1812,1013432526403125406),(1813,1071984270166646959),(1814,1121520017173307590),(1815,5192893617573520432040601749684385),(1816,864788446912536744),(1817,8523269564847409512594),(1818,5192891137763953309664745130393800),(1819,968380583385489559),(1820,77380144848943669944123561),(1821,999917878962151625),(1822,131406606483647),(1823,72846562344937562891083951),(1824,1711436585126027349),(1825,864779649745617045),(1826,968378385771577491),(1827,1121527164602491046),(1828,119860459299015),(1829,108202661326181395658629161),(1830,8519552970726865284252769884741687),(1831,123709890928812),(1832,8302025742198999892116),(1833,9298280508970953596983),(1834,819742003801809045),(1835,67103352950425747769720981),(1836,1080969471201894455),(1837,1040454123362115747),(1838,1067456477927940244),(1839,968391031027605652),(1840,32946032777861764011687964),(1841,126455112474729),(1842,4132548110150694977566),(1843,16711606409),(1844,1121528812796453057),(1845,19647332235247982129578020),(1846,963885232645791938),(1847,8781690621113876684966),(1848,8781695141206379913374),(1849,1878069771338784859),(1850,309519166034519324153791086633),(1851,161083554103324),(1852,633898146676441610717519790248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c73dca470c5d 0x38f623f8e3c854f 0x2e14283847311b5 0x17f42dc84a891b7) (w 0x39fe1ef862e9cfb 0x33da5c9c3531725 0x231c0374cf78aae 0x141c71d4e8189b2)) (q (w 0x37ec41482e69c77 0x69c722482985fe 0x15845884e45806e 0x310662089369d07) (w 0x3a161fb800f1245 0x39ba743c6851aa5 0x30c6154e6f87b2 0x397e0358e5e9857))) (q (q (w 0x36c2744c095006d 0x12945794e8b8a16 0x1034224839c95e7 0x205c6fa43ab8756) (w 0x17fc5b14df590ea 0x113c22a85fc96c7 0x2b1e3b98ac69d1b 0x1ade0c486b70c29)) (q (w 0x4c42e781130161 0x3a4631b87209d1f 0x2dd44bb82b31349 0x1aac39c898f144e) (w 0x3a4e39a8a09141a 0x398274ac5bf006d 0xd1c63c4e978882 0x17d2636cc6d0fbe)))) (q (q (q (w 0x12943b98c8b1c86 0x31e62bc8d9d0a32 0x3a664c9856b1331 0x27a25c4c56b1711) (w 0x380c4f74e9b8ad6 0x12bc4e74e9d9416 0x3a862cf89e89d3f 0x167c4f84ea3939e)) (q (w 0x2e244f84ea593ae 0x281e5058a07138e 0x282e4fb85ff13e9 0x2e264fb8bcb13e9) (w 0x3a9e4ea859f13dd 0x3aa64f5859f13a1 0x3aae4ec859f13e5 0x1c2a756c4e313f1))) (q (q (w 0x27d2757c2610ef2 0x1d5c758c9f70d6a 0x27b461d891c9d67 0x3aa43ac4eb5933e) (w 0x23bc3cb8eb51ac6 0xdcc1b7870a9d6b 0x3ade1e38b3c86df 0x27dc4e789f5135a)) (q (w 0x3aee2cc87589d73 0x3afe1998ebd8aa6 0xee4760c02301ae 0xcc53a80070016) (w 0x3a6c4df4ec38e72 0x101c20084fa9d37 0x25fc257897c9d8b 0x270c2ff89c09d8f))))) (q (q (q (q (w 0x2b96572871a9d93 0xdde2f983770be9 0x22a2765c00b0769 0x35c75e48a984ce) (w 0xccc1da80230896 0xcc39c800b000e 0x261c6b189889d7b 0x209c6eb4ecd9522)) (q (w 0x3b3e07a80d6904f 0x2d0472d84790aa5 0x3b343b98d9c9cb7 0x2612768c65d0cae) (w 0xadc7684ed39522 0x3b4a768c2ab0566 0xaac76885b50566 0x1c26b8ecf1cb6))) (q (q (w 0xd7c1ae83330066 0x100439a8033006a 0x1ce47618ebd080e 0x106620c89849cb7) (w 0x1c2a75ec3331d65 0xccc3ac4ec38ee6 0x3a9c3568ea89da3 0x254a76ac7590eae)) (q (w 0x235c3a1898505fe 0x27dc3558a269daf 0x3b664c289f912da 0x3b4276dc8d713f9) (w 0x3b041da4ed18b32 0x1f84018800b000e 0x10045fc4ec19cb6 0x254a760c2391d82)))) (q (q (q (w 0x3b0475e4edd84ce 0x3b7e125899a9d83 0x1f82760c7351d81 0x4a409085530e6a) (w 0x13ce27983e29dc3 0x396c7708ec1006d 0x3b060bc82149cb7 0x3b8e4cd830712a5)) (q (w 0xeda72dc7391cb5 0xcba772c401072e 0x17d2773c023004a 0x18bc7594ee99b46) (w 0x8e41998ee51dd7 0x113c1dd4eed846a 0x2445f4eef880a 0x3b3245fc3b70776))) (q (q (w 0xac47694ecd8cae 0x3bce46b87429de3 0x281a1b8c3710bf9 0x271c50789d7095e) (w 0x281e5cb8828938f 0x3bd613684af0f1d 0xdc2767c0491d9d 0x1da4385437186e6)) (q (w 0x3b363248ecc86e7 0x3afa698c3c71a61 0xaac7664ebf94ea 0xdc24086f10be6) (w 0x1bc61ae835f0666 0x235c4be8e031305 0xaac4fe89c71522 0x1bc4368865106e2)))))) (q (q (q (q (q (w 0x13ec090835d06be 0x193436843718aa2 0xdc24083710ca6 0x4842a888bf080e) (w 0x3b9453a839f1d7e 0xdc63988eed1dde 0xdc22a8c64f1a65 0x113c25343718e72)) (q (w 0x235c41446f1880a 0x254c5cb898513fa 0x1c2c39287789053 0xf8c77547258de2) (w 0xe5c7754d33806a 0xccc39285051a66 0x8b411a8239006a 0xc476784d7080e))) (q (q (w 0x1bc41b7472586e2 0x23ac4578eb886df 0x34ce4fd86f18e36 0x113c1da83970c5e) (w 0xdbc28d85051d86 0x8e401a86310e4a 0x135c203822d046a 0x8b61b880311d9e)) (q (w 0x27a44a983071539 0x27f43ac899b13f6 0x28a392c663055a 0xe5c1f14e038096) (w 0x1c9431785051d7f 0xccc1ac872b0cb6 0x34644a94725880e 0x281c4ad4d1991ae)))) (q (q (q (w 0x235c15f89851a32 0x101c05f86631d26 0x154c76784d70e56 0x3afc317495b8fc2) (w 0x1c941a8895a940f 0x154c76784d7045a 0xc411c82350fc2 0x8b61b88333006a)) (q (w 0x106211ac0331dc1 0x192450347258b32 0x281e768822c92b7 0x3afa1aec23506ba) (w 0x19c0064d198802 0x8b2766c4d71d27 0xa9c281422d9d76 0xf6c00642a79942))) (q (q (w 0x13f427d8037013a 0xd441538ebc87b7 0x135c15a8530854f 0x19245b285531d9e) (w 0xccc7598235054e 0xdc41998ebb056e 0x11c00642a786ba 0xd411c836e9dc3)) (q (w 0xd7411a82a706be 0xdbe24f8036854f 0xdd401b86c91d85 0x3acc3b9836f0bf2) (w 0xa9c1a882350666 0x8d41a88e2906ba 0x135a153c2a706ba 0x34b44aa436f9d9e))))) (q (q (q (q (w 0xa9c116835e9a5b 0x154a116c2350666 0xaac76942a786de 0x3bae5b2865106df) (w 0x3bde20382b30cc5 0xa9a775ceeb054e 0x19345b28ef98e56 0x196a775c2351dd6)) (q (w 0x3b541ed84070a12 0xd4411a83331dd6 0xf6e28283da9dd7 0xa9c3f0846f06ed) (w 0x3bac15b8ef7046a 0x2d6427f43779da2 0x36c426b8e5500ce 0xddc503835e9da3))) (q (q (w 0x8d472d835d045a 0x8b639c873106e2 0x8d64cf8d631339 0xd7613382f305cd) (w 0xd7e4bf83a91299 0xdc64b38c171261 0x263c4a0808912b9 0x2576710855286ef)) (q (w 0x281e4c386ad1315 0x305e4c38dab1251 0x252c4928ef512a9 0x25644a2894312ae) (w 0x24a43c7898a9b57 0x2624763895f130e 0x253272dcb970752 0x25026d5ce5b1b56)))) (q (q (q (w 0x28244bb8a03187e 0x296e0078a5a9cb7 0x2e54284804709fd 0x3bd627289849dd7) (w 0xa32116c7350459 0x1d044fe4ef79b52 0x192475e4efb9516 0x1ddc2fd89e89dfb)) (q (w 0xdc0d4811b06a6 0x167c35384810c5e 0x19444e787590eae 0x2c1998efd1d66) (w 0x193475e435389f6 0xeec2038eed06a6 0x29d47728eef15fa 0xccc75d822d08aa))) (q (q (w 0x26fc6e689fa86a7 0x9741b94ebb939e 0xd4e398835286e7 0x27ec5778edb1df5) (w 0x3bb667d89369d7b 0x3b4a77dc2c31da5 0x824105825b051a 0x1d6277ecb790e16)) (q (w 0x13ec2bc83331d46 0x115460a8353099a 0x1340064353845a 0x8b42a583529dff) (w 0xeec26684fa845b 0xd4e27d840708aa 0x3c064c287f31335 0x3c0e17f82f9128d))))))) (q (q (q (q (q (q (w 0x242a116c7350459 0x2702782c97f00fe 0x252a783c9c31ac6 0x2762784c97d0752) (w 0x9a785c9c9095e 0x13346c14f0d8afe 0x62c2cf8bd29b07 0x25ec4c3897f1216)) (q (w 0x260c4af8929128a 0x3c3e32b83b497a7 0x1202788c6530769 0x1ad45024f138b6a) (w 0x1aac4ff4a019402 0x2542500ca010d5a 0x240c4c24a059c3e 0x273c74d8dcc9c3f))) (q (q (w 0x37364fe89fb137e 0x254c1ae8cad0e35 0x32b64c289fb1336 0x2bf278ac0330fc1) (w 0x18841544f178af2 0x11542a98e210a06 0x2d941da86610046 0x11542a98e211b66)) (q (w 0x3b141da802316ca 0x240c30989869e33 0x22bc4748eb30ea6 0x27ec505871b11d6) (w 0x3c6428582d70c96 0x388427e8503077a 0xedc01184550aa6 0x8b47628b65076a)))) (q (q (q (w 0x69c7574f198c62 0x154c71082a90c3e 0x8c012844f08aa 0x8b45b283b50cc2) (w 0x3c761cf8dcc9e37 0x3c7e4c48337133d 0x22bc78f8b2d13e9 0x8f475ac8eb1d6a)) (q (w 0xaa436b81810e16 0xa9c71080330062 0x60475a4f218aa6 0x28c38582a9047a) (w 0x3c843f0803308f2 0x3c8635a8b749d6b 0x1b40338eb50e35 0x1de478e84d71b62))) (q (q (w 0xcdc4d24eb593f6 0x23945458f01131e 0x134c2c0871b1dfa 0x3b4c75a855515fa) (w 0x101c202864913f6 0x18c43bc822d1e36 0x38846d945819e32 0x8c22584550aa6)) (q (w 0x112e11685811e1e 0x3abc2c0ce1f16f1 0x256a757c2a70062 0x1c06b80330b02) (w 0x1344146817d02ca 0x154c76986611d5e 0x192c6994eaf96ca 0x11547738eaf1d6b))))) (q (q (q (q (w 0xedc0118025089e 0x112c78c8631076a 0x2b046b189ec9d5f 0x23a44818ea906e2) (w 0x238c4578a29182e 0x195c4fd871d11d6 0x3c642258eaf0c92 0x34c01b444b8c62)) (q (w 0x187c0d3800d0902 0x71433086a30c42 0x8c2278e210552 0x7165b283b50aa6) (w 0x36c46d18f1518f1 0x2612240c4d700ce 0x31e67598c0d981a 0x3bf60e28eaf8c92))) (q (q (w 0xa9a78cc5051559 0x3c6e2a985f5022e 0x3c6c28e8eb505ad 0x8c2278e211e32) (w 0x2d941da83b70aa6 0x3bf47578f170c62 0x112e116844b1e2e 0x26fc4e78e4d13d1)) (q (w 0x22bc72d896d13ea 0x23ac54f8a691516 0xaac4fd871b11ca 0x192432b8ec51da6) (w 0xdba726c631076e 0x25b272dc1c50cae 0x238c514898515d2 0x2b9c4ba4eaf8e36)))) (q (q (q (w 0x3abc4c689d713e2 0xa9c27e80331a32 0x26363308b650c62 0x2a6c1818be5146d) (w 0x2eec5138d2f03f2 0x25b44c2826d0682 0x26dc742894093e3 0x140c28583bd13e2)) (q (w 0x2a2c41188591452 0x1c6c47288eb11c6 0x3b4c160853113f6 0x2fc1cf8631131a) (w 0x27c24c6cb650aa6 0x1ad45134e858866 0x263c5018a0912ee 0x3ad405f8e849d6b))) (q (q (w 0x238c54588231452 0x192c4fd871b11ca 0x8c2198e21131a 0x18c45b283b50aa6) (w 0xdc24c6ce5b1c9a 0x2384619888109c2 0x305c4b6826d0682 0x23ac47188af1452)) (q (w 0x282c4fd871b11ca 0x263432486571d8a 0x17ca270c6311cb6 0x27c24c6c407080a) (w 0x238c54588231452 0x27c64fd871b11ca 0xd0438d8a2b147d 0x25dc4ec892304da)))))) (q (q (q (q (q (w 0x18c44f8898f141e 0x388478d8f190a3a 0x8c219844f017e 0xed41db81c50aa6) (w 0x13843b9898d16ca 0x3bd2270c44b045a 0x3b4c15589f19d46 0x3c5c60a8f0f09f6)) (q (w 0x112c27084551b06 0x1a8c27c8e7a8897 0x16fc722800d034a 0x237c71944e18b7a) (w 0x13847698db100ce 0x38ca270c54b09ae 0x16f42df84f51c8a 0x14c41578ed289eb))) (q (q (w 0x13861db84e109ea 0x13d64b683411309 0x166433084e11de9 0x283e2cc8b8889c3) (w 0x1664270864b1711 0x2b9674f8ae489c3 0x8b42708649141d 0x69c4ad44e18896)) (q (w 0x8ea4adc0370d96 0x1c0f68c179686 0x95c0cd82b911be 0x19842cc8db3006e) (w 0x16cc2da85b712b6 0x1b2c12c8ec292b7 0x944ad8ef49b07 0x13842cc822d076a)))) (q (q (q (w 0x96401b495b8896 0x38cc5a1870a9c67 0x16d42cc84190ee6 0x13844ad84050b6e) (w 0x2b02225c7310896 0x13864e989ed1e3e 0x388a4adc59f1795 0x3b3c1464b97972e)) (q (w 0x265459d89989c47 0x39365ba89849c8b 0x3b8427f4e5b9c8a 0x3a1617f82ea9cf7) (w 0x257a74fc1471b19 0x112a77ec9790676 0x373c4fe444b8e6a 0x154c2de828d138e))) (q (q (w 0x35c5fc803702ca 0x5963178edb001a 0x3bd26e7ceaf138d 0x373c7628f0f8b32) (w 0x5f41468ee70556 0x100432e839f0c62 0x3b1278cc0250cc6 0x6940b28dcf0b7e)) (q (w 0xe7c3188f19000e 0xee40118a7515fa 0x197433184010c5e 0x3c66479898482cb) (w 0x18c46e6cec51b99 0x6947878f1d873e 0x3c3e200862f001a 0x319475d82ab1d31))))) (q (q (q (q (w 0x27f46e78599130a 0x1c0248e7b0aa6 0xe7c31881651e1e 0x198c20084070cba) (w 0x203a0b2ca7515fa 0xdf61468ee706fa 0x3ba4407c5b71c51 0x3bd25fcc00d17f2)) (q (w 0x16dc2da8037034e 0x1242a98dcf8b32 0x101c0b2837d17f2 0x378453a8afd080a) (w 0x197433184010c5e 0x1dda0b2c3b9004a 0xdf64c685f50706 0x198c1c1c405080e))) (q (q (w 0x594769898d9b9e 0x198c200865d0c5e 0x3c74331416595fa 0x37862cc87549b9f) (w 0x373e0b286a71b9e 0x198c6e78de10705 0x5960b286a715fa 0x326e7ceaf13f5)) (q (w 0x3c542a94e299682 0x187c1548e210146 0x1b40338dcf1c52 0x3a6631884d71b62) (w 0x27c2757ce2913e1 0x18bc757804d054a 0x1a9c7518754809b 0x134c2a6804d1d5f)))) (q (q (q (w 0x101c32e8ec51d32 0x1360b286630802 0x1b54006828b17f5 0x19c6e78e2908fe) (w 0x18c4026854b09ae 0x198c20084070cba 0x153c1be404d82ca 0x1014200840717f2)) (q (w 0x153e23c87e08a9b 0x8cc006817902d1 0x153c78d85b50daa 0x19c013854d0c3e) (w 0x13478b8c8b00da 0xec420284070cba 0x136769866302ca 0x237a2a6c98d0cb9))) (q (q (w 0x3bd41548047016a 0x153c78d85990b66 0x3c5c645854d0c5e 0x1004203865d009a) (w 0x8b40b28663080a 0x1b844b5404d8896 0xcdc6d9896712ca 0x26147108341068a)) (q (w 0x154c76a89fd138e 0x3a720b2c63109f6 0x26fc4fe8edb09c6 0x5960b284e38b32) (w 0xdf62038eef06f9 0xdf42a6c5991d59 0x3b9453a839f02ca 0x194420383b90046)))))))) (q (q (q (q (q (q (q (w 0x6643174165876e 0xc468c800d0daa 0xa9c27e80490066 0xa321bec55309ae) (w 0x153e15f8ee7038e 0x5a230fcf031309 0x35c5ac803103d6 0x95470f882883d7)) (q (w 0x34c01b81ed0476 0x153c0e381eb000e 0x140c310861d07c2 0x388405f80250cb6) (w 0x37ec4a841eb8046 0x23cc2cf89f303db 0x3b6c4728a8b139e 0x7ac4c2854f14f2))) (q (q (w 0x154c710837d09a2 0x196c5b28165038a 0x7161da80230c62 0xab478188f71345) (w 0x1d6463284f50566 0x16644fe8edb130a 0xacc4b641c5838a 0x3b544c28341181a)) (q (w 0x1664159841883d7 0x76e0ed81688477 0x3954034802702ea 0x39ec01b81970476) (w 0x13ec52985bf0b7a 0x19441d884d703d6 0x5940e284070802 0x7165a1862e832f)))) (q (q (q (w 0xdc68c81eb833a 0x16642db85b50b66 0x8ee32d8b651e36 0x2a2c4fe854f1dad) (w 0x27ec318871b11ca 0xed4227823b09a2 0x19442a683828477 0x5960b281970476)) (q (w 0x1340b285551d79 0x136225822d0c62 0x66c15482b91c05 0x8644cd4165806e) (w 0x65e4c2896d13f2 0x5a20cdcc0d1959 0x23844b7421982ea 0x289c4b6423b930e))) (q (q (w 0x1321bec98504ab 0xcd44c9404d8e6a 0x73e0e7871c8707 0x2592225cedf126d) (w 0x206441243838706 0x136398804c89a3 0x153e4e6856b1371 0x245a370c0fd1af1)) (q (w 0x9b456b482580fe 0x101c20285f49053 0x258c58a896e91bf 0x265419a837091e7) (w 0x392a4c6c97f12ce 0xc1c4bc49c7878e 0x27445a7891a93e7 0xb9408680ca94eb))))) (q (q (q (q (w 0x2b5e64c89a094f3 0x2d664c1859f12fd 0x72c1c24bf9866e 0x154c08b85f88397) (w 0x1aac72d4c998b6e 0x47c2a94cad89c2 0x35e619d89789a33 0x267268cc1271a31)) (q (w 0x3262701c987066e 0x15ac4be4c998ee6 0x25fa710c98f1306 0x26244c1898712b6) (w 0x12e025800c9c53 0x255a74cc5990aa5 0x256274ec9890752 0x154a76ac98b0752))) (q (q (w 0x5963f081651bc2 0x1b8a6f0ce430bed 0x298463e4ed78d0a 0x3b7e23d83e494c3) (w 0x1d6478f86b51c05 0x3b9628e8db09c07 0x36d434581330aed 0xbe46e187f306d2)) (q (w 0x25ec19b89909dd3 0x3c5605a82a89e1f 0x27b44cf8d091239 0x266278ec9891412) (w 0x3c864f589831e42 0x2b5e6328ad70ea9 0x3c0c4a28b1112f1 0x62c5ce4f238e8a)))) (q (q (q (w 0x3c963568b74973b 0x3c9e14682c900e1 0x3ca6506856b13dd 0x13f2795c54f13b1) (w 0xaf4651495d92ba 0x11cc1534f2d8e4e 0x13fa153c4a90066 0x16fc2de8e5507ca)) (q (w 0x26243568e869e5f 0x261c4c5894512f2 0x20e44a149459252 0x25644aa8925128e) (w 0x20e64a283a91e06 0x154c2f9846f0fc1 0x24f4797855288df 0x250c3568a26924b))) (q (q (w 0x25161d4895912aa 0x1cd4743c4f51d65 0x1341db864d0562 0x3cb441c8eb49e5f) (w 0x2bf441cc7350c62 0x101c1dc80231dde 0xedc32686590ca6 0x261275acf2f009a)) (q (w 0x3cc615b8945928a 0x193432c86531d6a 0x3b4c797804d076e 0x1341db86591e5e) (w 0x10143938ca2876f 0x322c0368f171b62 0xb0c02683b70a36 0x3c5c41c4eb5809a)))))) (q (q (q (q (q (w 0x3ad420283b70a36 0x17f241cc04d0cb2 0x3c5c41c80f90e4e 0x10141db851b1916) (w 0x196475a8f31009a 0xb3420c4839809a 0x197c2278f1b0b32 0x3c5c41c8b65076a)) (q (w 0x20e602683b70a36 0x3b0c35384f50ebd 0x2dc65182b706fe 0x113c2f985fd0b32) (w 0x20e4788876d0046 0xedc28d8c8b1e2e 0xb0c4744839809a 0x146c78d85990562))) (q (q (w 0x3c6e1d489529d6b 0x191c3278f2f930a 0xed42278eb51e67 0x3c5c41c864d16ca) (w 0x3b1241cc04d076e 0x280472d88e90b32 0x20e402682b10e6a 0x13432c88391da6)) (q (w 0x3ad4161804c9d6b 0x20e402686591da6 0x3c5e163865e9d6b 0xb4449e8e990831) (w 0x106274cc65f09ae 0x3a642848f359d46 0x3cde7518eac9d33 0x3c5c74c82cd0cbd)))) (q (q (q (w 0x3ad45b283b508aa 0x3a6641c804d076e 0x138447486b51d51 0x3aa615884e19cb6) (w 0xac40504eb58e6a 0x16fc2de83e509fe 0x135c0338eb512ba 0x8c5b2872b0592)) (q (w 0x194c78882c308aa 0x1cd45488e289d6b 0x257c56e897e9c53 0x23a278bc98312f2) (w 0x13fc775806f012e 0x25742de859907ca 0x2f4a714c4d71c52 0xb3c4928bd39522))) (q (q (w 0x1cac26b8e29056e 0x2d9401184551d6a 0x3a6432986551e22 0xede41c804d076e) (w 0x3cd2051cd190145 0xac478c49258586 0x1cd4492895d0b32 0x8c22a86470e56)) (q (w 0x3b4c3268b65076a 0x13441c83b70c9e 0x2b944df43b78e62 0x16dc2a9483993f6) (w 0xabc05140d581aa 0x2b962b589c2924b 0x266a714c0bb0519 0x3ad64b68e998676))))) (q (q (q (q (w 0x25b44cd833b1d65 0x3ce639c83b69e23 0x19e279dc30717ad 0x3ca44e24f3d8f5a) (w 0x267419d896e9e53 0x396672c89729e7f 0x5a27a0c26512d9 0x9843854f4383c2)) (q (w 0x25b45ae89369e8b 0x267c56c89709e8f 0x11cc23f870a9e93 0x3d3674d87449e97) (w 0x25b27a7c4af1629 0x39627a8c99b15b2 0x3d4e3ac8f49168e 0x3a72701ce030ea9))) (q (q (w 0x3bd27aaced5168e 0x3d663308f578566 0x3bd21b7c36f1de9 0x16d401b86cb127e) (w 0x2cac48846cb8b32 0x1b2c7ac4b2b92ca 0x1ce42db8599072e 0x1b2e39c87251e72)) (q (w 0x166436586491711 0x1cd450746cb8e6a 0x192c2cc836e941f 0x1b2c39c8725141e) (w 0x69c49282a88d97 0x196c0f58662924b 0x16d401b8599072e 0x59477a41eb8b6e)))) (q (q (q (w 0x59639a865d1402 0x19447aa89251de9 0x16dc01b81eb02ca 0xe6400485b50b66) (w 0x10620b2c7350b32 0x166433181eb9eae 0x138e39a84e2924b 0x19442cc836f0831)) (q (w 0x59449283ad09c6 0x1ce479c822d0d96 0x1c0c2fc41658e62 0x138e3b9838506df) (w 0xdbe10a86f906dd 0xb62365c6311a65 0x1b2c325817d051a 0x138c6c880211b2a))) (q (q (w 0x3dc76780d7117e 0x138e2a987391b46 0x246218bc3170be9 0x216449b89ad18fa) (w 0x14744fd871b11d6 0x18c464c84831dde 0x247237cc317073e 0x24964d8893b14b2)) (q (w 0x27f44cd8ee91231 0x30344928a0f930a 0x23944778a8b0f2e 0xaa40c089fb0e36) (w 0x18c41b782d702d6 0x8741b3436f8b8e 0x3c7c4cf8e650eae 0x24946068a0e924b))))))) (q (q (q (q (q (q (w 0x23944778a8b0f2e 0xdbc17889fb0e36 0x13041d7851d004e 0xc5c2e386d90c62) (w 0x5f4714819a86df 0xeec29780251dce 0x182c32586f906de 0x34640f78a7f0d96)) (q (w 0x138c0188103019e 0xe5c11686310a6a 0x2fc00587350e72 0x368c18b87310aa6) (w 0x59479c80090732 0x5946d18317080e 0x33e79c80090732 0x66a0f7c0f71c45))) (q (q (w 0x284159819b855a 0x135c69985030a16 0xdbe05f8ecf117e 0xdbc68c8a7f0d95) (w 0xdbe31885530cc2 0x840be81ef1da5 0xaac6e741ef81ae 0x29fc203ced31e6a)) (q (w 0xdbc32581ef1a32 0x154c00483970c62 0xe6400587350e72 0xdbe1d68dcc83df) (w 0xe7c31880cf03de 0x33e79c81650e62 0x36cc1be86a71b6d 0x364426b851d0146)))) (q (q (q (w 0x196c3318ecf117e 0x1b546db865a8147 0xe5c05180330062 0x154c39a87390012) (w 0xe646d188df0732 0x2f1c4fe40a38012 0x23946568a8b0396 0x7ac7528ea70e36)) (q (w 0x18c43318edb0eea 0x142c0cd80a083d7 0x346407b88bf0396 0x198c0f5850309f6) (w 0x246d183970c62 0x154c05f87350e72 0xe6439880a30eea 0x1cc406780a306de))) (q (q (w 0x8b41cf863102ca 0x1ad47a440a39e72 0x34c44fa40bf8eaa 0x282c4d689bf139e) (w 0x5963708dea819f 0x1c0c0b286471c05 0x1db428d84d70bfa 0x33e5cb80ce82cb)) (q (w 0x594777872b0bf9 0x53a0b2c76d0b32 0x135c07c8deb016e 0xadc06740b78012) (w 0x3cb477a40cf8586 0x2dc1dd8023019e 0x240b285e30bbe 0x16cc2db86530b32))))) (q (q (q (q (w 0x8b405187390c8e 0x3d32067cf390e6a 0x195477d41659516 0x66c3238c788337) (w 0x28c39a80cf0e72 0x66e12c8384819f 0x3ab20e5cf2d1ea5 0x154475641eb8c9e)) (q (w 0x3cda0f7c3970016 0x2b944f6436f8c9e 0x25ac2b5896489c7 0x177e2db80368a17) (w 0x260a32dc47f0da9 0xd7c74e8ed51c12 0x3bc42a8435f9522 0x16f62de8e948d97))) (q (q (w 0x7ac0f7cef103dd 0x1b862cc880f0cb6 0x2de28d80b70bf9 0x197c799806d0395) (w 0x1dc40f5851b0b32 0x166428d84d7016e 0xeb41d784a90062 0x3cba05bc6e1006a)) (q (w 0x69c0e241cb9da2 0x1424018865f0396 0xb4415d80a08397 0x1c0e166877a8df3) (w 0x142427f86f90395 0x241d680b70b86 0xd42cc83970016 0x3cba05bc6e10062)))) (q (q (q (w 0x3c9c79941cb8586 0x5f401181cb1dce 0xeec0f580250cbe 0x72c326854c8397) (w 0x2dc2cc800b0012 0x72e7788e86816f 0x3ce439a80b70145 0xc5a05bc739019e)) (q (w 0x1cac26b40cf8a36 0x7ae16782c3127a 0x34640d582a909c1 0x33c0f58ef90062) (w 0x246d183971bae 0xe6400587390aa6 0x3a1a067c6470caa 0x34640d582a90c8e))) (q (q (w 0x191c06788bf0062 0x1ce42a986530caa 0x17d2067c3990016 0x1b2a0d5c51b054e) (w 0x3be401980310daa 0x846bb41eb8cbe 0x35e06b8ecf01ee 0xebc0d5836f03d5)) (q (w 0x368c1cb83ad1bae 0xe6400587390012 0x3bbc67e40f7819e 0xac42a841ab9b46) (w 0x27c20f5c65f06be 0x1b5453f81eb1b66 0x22fc01980311a32 0x35c01881ee83d7)))))) (q (q (q (q (q (w 0x3b143688ed31d46 0x6ac0f586590c9a 0x154c39c80cf01ee 0x28c39a8731016e) (w 0x240058399072e 0x152c051c22d1e72 0x258c5ce8990816f 0x33e4bd892d135e)) (q (w 0xeea06bc6530775 0xeb469940f78c9a 0x18c439a8739009a 0x13460a84fa809b) (w 0x28c26680b708aa 0x6ae5458f00809b 0xadc16782c317a5 0x7ac7548ed283d7))) (q (q (w 0x30546eb87350e72 0x2dc22a86530caa 0x7ae02680a30af2 0x30546eb87351e6d) (w 0x15e405b845503d6 0x9a026c04d0146 0x15fc2f585e91122 0x7be588895283d7)) (q (w 0xeec116cec51d75 0x28c2aa8455016e 0xa9e318839f009a 0x15541cf86310459) (w 0x8b622a83bb016e 0xc5e5008c0d0ead 0xc5c15b82c31b55 0x196406b87390e6a)))) (q (q (q (w 0x11541dd82a71d8a 0x13605b804d0146 0x35e27d85111701 0xa9e1cf86311d75) (w 0x15e475e864b080d 0xedc1cb8353054e 0x155431887350e72 0xa9e02680b70146)) (q (w 0x28c15385830459 0xa9e39c8f34845b 0x1ce415382c306bd 0x30542bc8dd70e6a) (w 0x8b4323864f01ee 0x28c22a80b7009a 0x28e0fd8a08809b 0x28c6b181fb1405))) (q (q (w 0x2a7c11a87571a5a 0x30fc4b540b78e3a 0x93a07bc93513da 0x1d12116c7ab1002) (w 0xd340cd4235861a 0x93e2bd8f0c8337 0x30fc1328a411a25 0x15ac4d542a78316)) (q (w 0x2f445884317934e 0xc5e18b89b686a7 0x1d5a1afc7ad0ced 0x1ab479f436f9402) (w 0xe663ac87551cb2 0x125a1d7c5791dc9 0xede1fb83f9087a 0x1222084c1090161))))) (q (q (q (q (w 0x99c17243f78312 0x44c084440785fe 0x1e3443383b68213 0xf1c14a8bc0876f) (w 0x233c4568b3c852b 0x3221ecdbf08d2 0xbe473a408f811e 0x25f45ba89928913)) (q (w 0x261c35a8988899b 0x254c13583c889c3 0x1ed426f888102ba 0x1d541128469022a) (w 0x14d435a8b2d167a 0x1c7447588af11ca 0x2dc50585c713ea 0x3a8a2a8c63113ee))) (q (q (w 0x154415482d9012e 0x1d5478880b70666 0x27d459681810d6a 0x1c744fb88eb115e) (w 0x141c27d40b78c62 0x282c35a8f468aa3 0x27d438e88eb115e 0x45409d88348aff)) (q (w 0x2cf435b8d6308d2 0x1c743aa88eb115e 0x170e35a893712a6 0x15461de85990aa1) (w 0x15fc1478a0b0b85 0x1544309457f93ea 0x15fc4fb45518eaa 0x2de05b83610c62)))) (q (q (q (w 0x2da2bfc1d70cfd 0x14342f940b78e62 0x3cc0a745c3894a 0x1d9c3a840f3822e) (w 0x20e42b983a6822f 0xf41e684dd168a 0x17a64df89fd0006 0xf2416e8e130f69)) (q (w 0x220442885e904ee 0x4544238cc50f5e 0x6146b18469187a 0x22bc59e86b7187e) (w 0x1d5447288eb14d2 0x27f435a8a0b0e3a 0x5345794277937e 0x9e41f4827685bb))) (q (q (w 0x17d424084d484ef 0x3a8c25285190af2 0x23ac2cc88af0aa2 0x14d413b871d0eaa) (w 0x2dc50586610c62 0x2de39889370d6a 0x11a426f838f0799 0x108442f884e84ef)) (q (w 0xe3e640838d079a 0x1d1205bc0b713e9 0x35621e6c5751a36 0x2dc4fb44219b96) (w 0x12061878dc8816f 0x370226fc4450e81 0x1cd405b4551848a 0xc2c6ee8744816f))))))))) (q (q (q (q (q (q (q (q (w 0x23bc3cb88e51516 0x17ae2bd845a8bd3 0x1e142b8830b0e89 0x1b2e2d085a3143a) (w 0x6da368c8631a15 0x32e43ab821b044a 0x18e031800c836f 0xda370c1e31d81)) (q (w 0x217237cc34d069e 0x1e144338a1d092a 0xcf4210472b803e 0x17466aa85d08843) (w 0x264205bc0b713f5 0x23da3bac97b0fe6 0xd040eb868d03ee 0x1fac593815b0322))) (q (q (w 0x4543d787f910be 0x8942348c3d0782 0x22bc5968b3d1ac6 0x1c6c47288eb0f5a) (w 0x3ac44d689f713fa 0x14d439a8a0b13ea 0x2dc32b81ad0c62 0x2de39a8b8913f6)) (q (w 0x56e4c1826712a1 0x2c9a05bc731016d 0x6463fc885f03ae 0x75e18a834d0709) (w 0xc9634e83250ea1 0xa723fcc4af12c9 0x1b1c7174801903e 0x99c3ef46c784b2)))) (q (q (q (w 0x211e0948c869073 0x17ca427c5211b61 0x248a42ec57b0942 0x2246485890d0fe6) (w 0x28344d28f25131d 0x266c7928984917f 0x27d405b873913f2 0x27d45b589f8919f)) (q (w 0x249639c837c91bf 0x27d44fc86ad0566 0x2de05b865d119e 0x260a467cb250f09) (w 0x324b1c9990fe6 0x2f544ca40918122 0x28264e689d912fe 0x25fa506ce9b1e01))) (q (q (w 0x3cac507c9950fe6 0xc5c3ba4a5993b2 0x6ac4fe4317936e 0x1dd678187428357) (w 0x25b2572c14b0bf1 0x2bce49b899b173a 0x2c9e4cd8dc31309 0x27d44df8f4f139d)) (q (w 0x7be0f7899a9703 0x22025c0cb811359 0xbcc0e74bc184da 0x23c62ff88f0978f) (w 0x24225e8cc890ff5 0x2f4e4b289431466 0x392a640c6010f0d 0x270a643c26d19c2))))) (q (q (q (q (w 0x1ad44d84c898d6a 0x32b635a89d29933 0xf1c49d8c8712e1 0x326427086b5095e) (w 0x9b44c24c879912 0x282c64387569913 0xadc05b44f589ea 0x2dc32a865309ea)) (q (w 0x135449e846e89eb 0x146c16784d70586 0x13d44fa446f8af2 0x282237c0b708de) (w 0xd045c644f58012 0x25b44c289371d62 0x38b45cb83bd1416 0x195431889cf0586))) (q (q (w 0x2dc15b846f016e 0x358a237cc7913ea 0x72a643c9f7181a 0x72e23780b70caa) (w 0x72c05b876f190d 0x200443e41cb93ea 0x72a237cbab00fe 0x38244e741cb8e6a)) (q (w 0x20064fc89f713d2 0x2652350c6a10e81 0x82c1464cb99b86 0x62c2374cc58412) (w 0x15e428d84d499fb 0x344e35689f89a17 0x2dc39a82b7190d 0x25b46898a269a33)))) (q (q (q (w 0x72e68c81cb130a 0x27d2670cce115a1 0x18fc26241cb8396 0x246419b8c8e9a33) (w 0x26144a989bf13d2 0x18ec49b4c8f9336 0xb0c1668ed29a37 0x34ce2cf8c649a63)) (q (w 0x28da6c8c2d1191d 0xbd417b821d0916 0x327c2ea8d211772 0x20fc44d89e306d6) (w 0x1c24f1c1391206 0x321a024c04901ea 0x3d64fa8d310e6a 0x9b444088171b75))) (q (q (w 0xa1614281fa9b47 0x206459a4dab80b6 0x2f544844b3583f6 0x26126d8c26d12c2) (w 0xe0c5ea4db39dba 0xf1c67e4db79326 0x1c3434c86d699fb 0xcc01883e70e1e)) (q (w 0x17cc07d824f029e 0xf9e3b684a50bf6 0x24641e38cf9147d 0x33e62928529135a) (w 0x13b41e383e71359 0x1fc51f881d10f6 0x273c2578cf91232 0x28fe40c81fa87cf)))))) (q (q (q (q (q (w 0xb444a98937173a 0xcd413683e70592 0x26fc0e5899b12da 0xf9e4c289f501ea) (w 0x254c1338c0d1b55 0xa3c4df899b1146 0x26141f382b11e06 0x33e6287872c87cf)) (q (w 0x3d43b681cb07ce 0x1fc17f83ec87cf 0x273c4a98919135a 0x2a245cb898512da) (w 0xadc71282c3059e 0x72c3b689bf07ce 0x120c20440f581ea 0x9b459b43e7877a))) (q (q (w 0xbe41338daa87db 0x3d46898b74966f 0x36ae4fa89851336 0x261416182cd1e35) (w 0x2cd207ac0f51b56 0xb344a24b3584da 0x3d607a89fc928b 0x24445ea8aa107d9)) (q (w 0x26f44dc899312ca 0xcdc59b43838706 0x28ee02d8a3a9543 0x2cde3f98d511a11) (w 0x26e2684ca41187d 0x1cc407a4bcd979a 0x24441f6896481eb 0x25ba6a8c9b91326)))) (q (q (q (w 0x282c4404a7594ea 0x40610981009b57 0xe221d9c4d30765 0x11ec2794389886e) (w 0xc963b48324886f 0x3a12279c1a71941 0x1a741b94dbf84ce 0x1b4e16d86d286e7)) (q (w 0x1ada6e0c2671bfd 0xf5446d46b78bfe 0x17962f286c691b7 0x21aa044c2790111) (w 0x190c554456d8ada 0x7ae2bd81ea8d8f 0x2cd206bc3df01ad 0x12c42a3457b8676))) (q (q (w 0x21ae2e3801a8a8f 0xa5251dc2651475 0x180c67642958c6e 0x1e8635d87a09553) (w 0x131a4f1c36113c5 0x3d44fd4b3580ba 0x372663289a499db 0x1c1a6e6c2bb1521)) (q (w 0x2a425cfc70d173e 0x261479a8279059a 0x377663289929b9f 0x2bc26f5cc651321) (w 0x2bc63b68653094a 0xdc3418deb15ae 0x21ec47a8f4f0eea 0x9e46e488a10fbe))))) (q (q (q (q (w 0x26526e4c4af04ce 0x37266ee8dc918ca 0xb346eec0150825 0x2e026f5c525094a) (w 0x37ac25788a110f6 0x2e0432989ac9703 0x12bc450887b1e9e 0x26fc13382cf139e)) (q (w 0xb341d448a19b92 0x16646e488a11703 0x37aa450c5b70b6a 0x373a6e4c2cf0ca6) (w 0x19f2450cced1142 0x1cc44504deb84ce 0x2e02450c9f5130a 0x2abc5864dc99b92))) (q (q (w 0x246417f8f4f10ea 0xb3c4fe89cf135a 0x1cc438989bf1b92 0x16d42cc872513ea) (w 0x33b46e788a1130a 0x2d3c5ab83ec8e4b 0x33b648c896d1143 0x4e41f687c71add)) (q (w 0x166415888f89adf 0x1cd47794dc981ea 0x26146e489529b9f 0x37fe1328cf49b93) (w 0x1e6209ac1350b9d 0x225a709c4af0ad6 0x1aa45de4897895e 0x27f44fb86350496)))) (q (q (q (w 0x1aa64fa899b126e 0x27f47518e131231 0x21025dec99b12da 0x1e1448081370616) (w 0x2f8c56c8a1d0d96 0x21b458c46cb8676 0x2c666898b3a9083 0x1d1231fc63f1465)) (q (w 0x196439646e58dca 0xa646198d789c27 0x388e57989849af3 0x1044207844f0955) (w 0x7c42583a69c4b 0x2fc79f87589c53 0x1c141178260817f 0x1cd47014e2f8e1e))) (q (q (w 0x396639c80f50b32 0x26644b58b9d1269 0x5fc5fd4b9d9306 0x1ce46988e5882ff) (w 0x3b6c35489f89cb3 0x39d613286e48d53 0x2c32742cd5506d1 0x1fe44b34e9584ca)) (q (w 0xb4432f872c8ff3 0x9440eb4e9d8a52 0x3a96161895284a3 0x1c6439c87251b92) (w 0x3726105870e8e4b 0x346e4d68d1b13e9 0x9741ba824f0bf1 0xdd624f85b50e1a))))))) (q (q (q (q (q (q (w 0x2434753c4af169d 0x249a754c99512c2 0x17fc33c4ebb8496 0xb341678ddc9d7b) (w 0x3a5448c4ddd8a4a 0x16cc39c80f49d83 0x26ba07ace590e4a 0x11dc31247259932)) (q (w 0x3864312447988f2 0x3d044a94c998c56 0x26fc5de89e89d8b 0x2aec5248626977b) (w 0x8c1984a499932 0x2aee1fe85f48663 0x38b2595cb2b1371 0x8cc3134ed187c2))) (q (q (w 0x178439642338462 0x8ac31345e18bba 0x11fc312422f845e 0xcec4bb4edd88f6) (w 0x2c2401b4ee7934a 0x3bbe0d386289dd3 0x1cb2754cea91325 0x1b3c6cc4ef18ec6)) (q (w 0x1fc6f98e4a9b33 0x2eaa77ac3c70316 0x3be677a83c70e22 0x273a709c51f1c25) (w 0x24644b689851ade 0x37d45ff4d6f93d2 0x37d647d8a8b10ee 0x39d2354cee30d51)))) (q (q (q (w 0x35bc4cd4e75860e 0x3bee18381ce9adf 0x260a781c4a70e11 0x18f44d641ed83da) (w 0x23945458ef29e1b 0x26c44e3893a9e37 0x26b24e3c9ff13a6 0x120c5a54f258c6e)) (q (w 0x37e28e80de9697 0xe7265ac7ab1969 0x40472e439d87a6 0x242c59789789cbb) (w 0x398c38e4b2f9306 0x3cb65468a0c9e57 0x27d21c1c3831391 0x29c44449c99e4a))) (q (q (w 0x370c4be4f35820a 0x173c22f8f349e6f 0x2d146548c8d0b9a 0x29a456a889d1762) (w 0x239447188ed153e 0x193c6cc445f8ad6 0xbd617a8784968b 0x3c364fc8f0d13f5)) (q (w 0x27e446cc8d9126d 0x1e040418d709e6b 0x91c3714d718f56 0x20c51a42478d12) (w 0x1e8c58e87871ae2 0x252c3d989108d13 0x6a23d9c9bd1326 0xe7c2654d7182ce))))) (q (q (q (q (w 0x2f346a58d508997 0x2f364dc897d12ca 0x349a570cae1052d 0x1a343d14d278d1e) (w 0x1ce44c24d4b8d16 0x266c24489369aa3 0x41c08282988913 0x3ce60c08628820b)) (q (w 0x367274cce990ead 0x28fc6dd4f3f8ece 0x6bc4804dbb8676 0xc1c19d8b1103f6) (w 0x3d061088026835f 0x2202744ce8909f9 0xf4c1d544bf897e 0x3d1e0ca89fc8757))) (q (q (w 0x12661eb84990819 0x3d2625884af1395 0x27d27a6cb531919 0xc1e74b199632) (w 0x12bc64684e71722 0xa121e7c78d10a6 0x181c4404285860e 0x323613486931723)) (q (w 0x33da7a7c6050d25 0x254c4ee89e90962 0x27742ab89e899ef 0x157409a4f55937e) (w 0x15763b78aa4826b 0x3d5e1e083c5143d 0x39ba7acc19f14ad 0x1704601847f0386)))) (q (q (q (w 0x2e14023809b086a 0x355a04dcd9714ba 0x3b7c27f443580fe 0x3a0402380091496) (w 0x1d8460f4e6f89b2 0x16441da4edf8caa 0x395405084d70012 0x49c5668dd69eb7)) (q (w 0x14247ad8f5d8066 0x1bee37d8a4a9ebf 0xaec7afce6f1ebe 0x307c168864f058e) (w 0x1bea709c5091c26 0xcec59446fb8a12 0x3d864a8899912d6 0x3d7a7b1c7271c25))) (q (q (w 0x29c44af4f5f8a12 0x3d964a1890912c2 0x1d5a7b0cf611af2 0x280477ecbb91dfa) (w 0x3b7c39787331ecf 0x3da615d8e130eca 0x25aa7b0cb971ec1 0x3d7472a4f659eca)) (q (w 0x13ec0938f5a9ebb 0x1e5c7b04f5b89fe 0x1cbc7a94f6b9032 0x8c0378df90b32) (w 0x2e547ad8397076a 0xb1c3b28edf08b2 0xaec3b18f690136 0x3d8c1688e130a12)))))) (q (q (q (q (q (w 0x23a46348d788137 0x26a3b2c83f1032 0x25e204dce130e96 0x2814140830705fe) (w 0xb347a8474b972e 0xe5c01183b4940b 0x292c0238e8100de 0x142450285991bae)) (q (w 0x28409384fa808f 0xed40048397180a 0x11c26b84d908aa 0x3dac48040478a12) (w 0x2a143a5406f91f6 0x16744b4474b9ec2 0x1d2c3b28a8592d6 0x15545ca8827009e))) (q (q (w 0x292c039806f1e46 0x1be5cb88e90b32 0x1d1421d80e31cc1 0x12dc2a185410e82) (w 0x23ec44188e10ab6 0x37044f98d348e97 0xf143578618904f 0xcc72a43c58316)) (q (w 0x13f2357c6fb159a 0x33e24f9c5bb0a1e 0xc6c1774c058eda 0x242459b895e8637) (w 0x33e64b5896112ee 0x2be23a3c2f90e8d 0x240c6034af9845e 0x25fc7638baa9a6b)))) (q (q (q (w 0x206443b8d351216 0x25fc763846e9a6b 0x15844c9446f9216 0x2d544ca4d79934a) (w 0x2f0a6fcc913139a 0x1b2473c4bc39e92 0x25a419d89969c27 0x3b7e2b089be9cc3)) (q (w 0x1d5c3aa87d71cc1 0x84c19787391ec3 0xcbe0038ceb1e4e 0x16644c289030ebd) (w 0x2aac2c781430bf2 0xb0c376832f0e66 0x1cb428d82b1180a 0xcbe35386470eda))) (q (q (w 0xa2403880ff0ea1 0x240e2518e2e81ff 0x3fc146832919ca 0x3bdc18c890281ff) (w 0x35144fe4319851a 0x3d8e46989ca9207 0xc6c7b4c3330ead 0x1cec18c804900e2)) (q (w 0xb24163800701fe 0x1db4396851b0586 0x3c1414e40498c8e 0x1ce477e4071980e) (w 0x59c197804901ff 0x18ac35386c91c32 0x31d415882c30c4a 0x3d244dc40498c8e))))) (q (q (q (q (w 0x12458043199786 0x12632382c70562 0xf8c73680351c25 0x1cb42928b010637) (w 0xac416382c3180a 0x12470586470eda 0xb1c60282c30636 0x191c3b6872d0a4a)) (q (w 0x25846d789768093 0x169c19d875e8637 0x25b457f899b13ba 0x1c1c3538efd0e72) (w 0xa2c0be8cc50422 0x2c39685c70586 0x191c3b682b1058e 0x84c793432f8092))) (q (q (w 0x114c38386a519d6 0x1a9c31381a9045e 0x24161896d1d32 0x146c024800b065e) (w 0x191c15882c70e5a 0x3904469432f8eda 0x207443d8cb909da 0x34d4038846f11f6)) (q (w 0xc6470f89fd179a 0x11be2d38c6488a7 0x25844b3896912be 0x1a0c39a873708a6) (w 0x6040d4822f0e0e 0xb0c19786c30c4e 0xef4396851b0592 0xb1c024800b1602)))) (q (q (q (w 0x191c602876d0562 0x207c038896c865f 0x169c654445390fa 0x189c0c084528d4b) (w 0x169c352875f0d4e 0x27744e78b01077a 0x1cc470f8319179a 0x2c041de832f0e66)) (q (w 0x1cb428d80490016 0xb2460282b1058e 0x12632382c30eda 0xcbe4ca8b3712fd) (w 0x16842d188191841 0x29645ba8c6511f6 0x1c5425784b5132a 0x114e3fc89bf1d8e))) (q (q (w 0x12d64e684af1379 0x12bc2b58b371329 0x12d422980a50706 0xc6476387311e16) (w 0x153c19743839c3e 0x27a2197cbbd13b2 0x34cc48944538092 0x114c197890b121a)) (q (w 0xcbe16180490592 0x1b4e4cd86d3139d 0x25e44c085570f31 0x1b4c4bf897d12be) (w 0x260a369c9191812 0x27344cc896b1142 0x1cc460489190da6 0xb0c1c182c9065e)))))))) (q (q (q (q (q (q (q (w 0xcec69f432f8092 0x26644b589db0707 0xcbc39c82c3139a 0x2945de46d38092) (w 0x234c56c896691a7 0x3aa443b874a91a7 0x26944b08995132e 0x9e405286d311a6)) (q (w 0x1ccc02482c31812 0x2462197c32f0e72 0x2442197c32f0592 0x592369c56b1b6e) (w 0x1b4c4c9883d05f2 0xb2471089fd0ad6 0xb0c39c84530092 0x44c54d8caa82cb))) (q (q (w 0x9b4619882118ca 0x33e459b8a2711ea 0x266c70f82f90fe6 0x27f44c2881909ba) (w 0x278c63d83168da7 0x25dc4c78ad90b32 0x23ec4488f01134a 0xb2439c81650da6)) (q (w 0x114c1618049065e 0xc5e6ef89e682cb 0x25b4197cddf13b9 0x59416186d39336) (w 0x16747a8416588a6 0xb0c36989e88e97 0x234e0b287310092 0x1240b287311ea9)))) (q (q (q (w 0x136c7658d76931f 0x1a74555869b00da 0x136a4edc7610ea2 0x1d3c6728e2f089e) (w 0x147c4ed83290512 0x191c1618d470ec2 0x296639c8d6e93c7 0x25dc7558e530eb1)) (q (w 0x142456e89ce95ff 0x319439c895e9603 0x2c044b389690b3e 0x23a2580c55b0a12) (w 0x26544cb859f0e72 0x27a42ad85091602 0x263c4f1850915fe 0x265e16180490aaa))) (q (q (w 0x2bfe39c85bf12b9 0x2d945758ee913ba 0x19c036800d1b2e 0x191c5818b9508b2) (w 0x265c229855b0592 0x2962580c555131e 0xb0c02484d7009e 0x263c4cb8b010592)) (q (w 0x39843ac4a598aaa 0x156c5808a591812 0x296622982c30092 0x2c0619d8ac113b1) (w 0x2bac01b8aff062d 0x346cb8b0916ca 0x2e5422c806700da 0x26944bb8b011606))))) (q (q (q (q (w 0x265c164845314b2 0x263c4f186470586 0x3aac56c40678aaa 0x19e1638066862f) (w 0x263e4cc8ba9122d 0x25da033c2b100cd 0x260a18bc9a5062e 0x26644b5891707da)) (q (w 0xbd617b82f4932f 0x330217bc59d18c9 0x2f5450489610a12 0x24224f1ce1f0e7a) (w 0x278c4898c191982 0x2a2c3cb8ac11b62 0x3c024f1ce1f1202 0x1b2a504c0670586))) (q (q (w 0x18243ab821d0916 0x4e461d85510baa 0x25ec4bc895f1252 0x278c44e87971216) (w 0x27a450488ff1202 0x19c02482c31c3e 0xac439e81650592 0x10d448c4067858e)) (q (w 0x19c39c86d28917 0x1244f482c30562 0x3bac2a585c080cf 0x29746cb849d024e) (w 0x1245b08b8507b2 0x5940338c670592 0x1652033c2b10e7a 0x2b744b641658042)))) (q (q (q (w 0x114c03389cf1336 0x273a033c2b10586 0x982229c9bf183e 0x322a2eac4a7004a) (w 0x32343c046098a36 0x29a4262844519c6 0x2204336854693c7 0x278c02f803d0076)) (q (w 0x111443f83a10d26 0x151e53484b1098a 0x22021d3c003074d 0x17c13d89e31e9e) (w 0x212c4618547074e 0x2c743c5801f0f7e 0x131410080ed088a 0x29a42588d490e82))) (q (q (w 0x36143a843a79516 0x10422a3c5891c2a 0x3ec0a7466d88fa 0x300c3dfc5f30bf6) (w 0x25fa209c4130066 0xac4469484b9582 0x326409384fe91a7 0x49c64c49e39dba)) (q (w 0x175473c4a0989f2 0x1b470a45d5973e 0x8dc0b14a599556 0xf64312862b1446) (w 0x14341ec850095ff 0x2c067a6871e8a03 0x2c0e25c86051101 0x2f2250c4a111b9)))))) (q (q (q (q (q (w 0x299a05ec0690292 0x99414248dd8ca6 0x149446e42858676 0x157628f855c91bb) (w 0x1fc77c8b571bdd 0x238259bc18b04ca 0x1ea44084ba98b32 0x31c03c80511076)) (q (w 0x2efa3d4c267096e 0x732408c25f0cae 0xe34211483b8406 0x12dc2d3854909ce) (w 0x1e0400983f6977b 0xa5403f80830792 0x18640c28ad50f26 0xa6c14b81110c02))) (q (q (w 0x22bc31c86150e26 0x238c514818b11d6 0x20e28c8a668027 0xeda0c2c18b1c1d) (w 0x349c3c24295801e 0xf2634587408537 0xfde346830d0e85 0x2e14533cc031c49)) (q (w 0x2f0e28483d90c9a 0x273c4cd8ced1309 0x2f5640c8e22979b 0x300e179867d137d) (w 0x259a60cc50f1de1 0xa244ed4c3b9afa 0x1d54114875893b7 0x30fc520818498cf)))) (q (q (q (w 0x323628e89b49483 0x2d5c6af4cab80d6 0x222e4458ca296af 0x30ca65cc0091d01) (w 0x107c2a44a819502 0x338e13782710f0e 0x16745f18c670909 0x33b60368026890b)) (q (w 0x33e626a84d70762 0x34ce4bf826d12cd 0x34d615882c31799 0x26744b783ed1235) (w 0x30245e643ed930e 0x1e8c0e887b89a8f 0x21340028787162a 0xb9c17280e502c2))) (q (q (w 0xf5c59c40058886 0x17dc252852e82c3 0x14a4622452f8bf2 0x67c3258c1c8f73) (w 0x79e0f38c1c909b 0xd3e18a834f0709 0x79e39b81e70d01 0x79a268c4d105c9)) (q (w 0x9434b87090892 0xf6429941e78d86 0x5a2224c50309fa 0x15844ee45338332) (w 0x318663089e88d2f 0x32626b7c59d1355 0x278c27d4d779dba 0x1b5423e84fa93c7))))) (q (q (q (q (w 0x135a32dcbfb0cb6 0x17d236ac06d0b16 0x16ec27e8d858232 0x13ea6d7c0371b2f) (w 0xbba6d8c4ff1412 0x78601281e11b52 0x36a627d85b91b61 0x2fec3134db787be)) (q (w 0x16ec6a741a38346 0xf4c1d6840897f7 0x5d441d82189a9f 0x8663008c5682eb) (w 0x180639a8e490d01 0x2f3a41dc77315c9 0x1d5a572c55b189a 0x28ba62bc6bf0686))) (q (q (w 0x13146c0805900a6 0x3512517c4b11a8a 0x382e7208ac5958a 0x2d7a65ac5a31969) (w 0x16744f44b5f84ca 0x246467b899a9c27 0x388e5ad89ac99ef 0x336e1368cdb180d)) (q (w 0x23ec1248dcb0535 0x464154429b907e 0x11ec5e2411b8236 0x13543f08552978b) (w 0xf8c7368abe9c4b 0x196032800c957f 0x24ca0b9c15502e5 0x299c27d4e2f947a)))) (q (q (q (w 0x1fc5b98b4e94cf 0x1036265840c96e7 0x45a265c76b0ea1 0x3ec71a41178b12) (w 0x3d4207dcccd0046 0x26fc1588a4b0b32 0x23344a98a8b1c82 0x27dc64b8ed71aa6)) (q (w 0x266c4fc824b1db6 0x12346ac4e358e7a 0x1ba465e8d3d02de 0x1fc44688797037a) (w 0x1ac447d88fd1202 0xac44a98d53144a 0x266c007824b1ea2 0x1fa44678952837b))) (q (q (w 0x23847a88c430562 0xd9c41f87f1101a 0x1cdc4c28c0d05f2 0x85c0de86910d1e) (w 0x13fc2cc847b006e 0x92c3058a4b13e6 0x224a0dec99b001e 0x26146068f0105f2)) (q (w 0x158439b848d9336 0x277471a81bd137e 0x266c4fc824b155a 0x203460141bd9232) (w 0x26146388267107e 0x3d44158873312a6 0x3a3460a46e99336 0x38542c48e4309aa))))))) (q (q (q (q (q (w 0x27cc27e85990dd2 0x6f44fe876313f2 0x198c57d865f135a 0x11fc6d841bd89fe) (w 0x144c32683d918f6 0x8dc11587068dd3 0x22862d388a0846f 0x2772038c0711ec9)) (q (w 0x38bc4ef48cf8fae 0x27a4474859d150a 0x282c70f8717103e 0x26604c800c903f) (w 0x2a166308cf7137d 0x24c2556c3191a8d 0x31ee49d892d1d6e 0x32f601980310dad))) (q (q (w 0x144c16682bb1559 0x1cc47698d6d0e5a 0x34d43b08d6d0e66 0x144c6b683191812) (w 0x1d8439687330e62 0x9b435a8ce0955b 0x244c48e890f1236 0x205c4c64ce19216)) (q (w 0x26141368da31102 0x282c68d899b19c2 0x124163896d0586 0x14b439787330562) (w 0xc6455687610e5a 0x143ef452d8e62 0x20241d0882115aa 0x300c65d8ccf0f52)))) (q (q (q (w 0x233c133805b05e6 0x273c606899b13ba 0x14b44c28953137e 0x26b439987310632) (w 0x357c4ee4005955a 0x1e2403f881d10f6 0x1415b8b9712da 0x14b44e78733130a)) (q (w 0x1d7a002c9190e62 0x18fc434884318e6 0x27dc7aa8c6119b2 0x26141a089e912a6) (w 0x25b44df89dd1232 0x14b654282b7172e 0x18fe4ee84b1137d 0x1cbc39987310a5a))) (q (q (w 0x1d8439680050a1e 0x12c4136881e8a5b 0x234c4ee898512da 0xac416382c3137e) (w 0x1cc4002850f0a5a 0x1d84396872f0e66 0xb241688ed2800b 0x1cb439980050a52)) (q (w 0x1ccc76940058ec2 0x1cb4002851b0a5b 0x12dc4ee47a98ec2 0x207e4e78bcd103b) (w 0x1ccc3d482b10586 0x142428d8c090a46 0x1cc43b0872d000a 0xb3415d881e8f53))))) (q (q (q (q (w 0x146c2918c090f52 0x1ccc39680050a12 0x282a002c7610e62 0xa9c61347a98e5e) (w 0x24dc4b6899b13ea 0x191c32a863112a6 0x30fc61342a7800a 0x195449b881b115e)) (q (w 0x14318864713ea 0x26363998984903f 0x62c40f82970682 0x191c4fa8655126e) (w 0x3b144b6881f800a 0x207e38a881e950b 0x207c4b384b712d1 0x194c32382791ebe))) (q (q (w 0x207e1678731000a 0x24544b48ef513bd 0x1c4425b89a91266 0xb0c7af49a98e2a) (w 0xb3c00286530c8e 0x2ab4161894c955b 0x1954167881f1352 0x1cc400286530c8e)) (q (w 0x49c72a84d8903f 0x309e27d84ff1eb6 0x3dc4998ddf1255 0x3de40d88af1c96) (w 0x28f4630cd631275 0x387c38a871101ee 0x16244ed8e14947b 0x2e324edc0050ca6)))) (q (w 0x1c4451e892d0e4a 0x1c464fa8e1f0e2a 0x1c444b78d6312e1 0x142461383bd13b6) (w 0x273c7af872f1c3e 0x1ccc40f87311352 0x194c32386310caa 0x711800a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139104932995304),(9,113945723106197227126054953),(13,123156577083445),(15,224855228514332),(23,222656339492894),(34,126033542186047456325828627),(35,616559127186137458611286515864),(36,1121528813870391477),(37,106663500800151),(38,129758010237125),(49,959373384130699413),(50,873797844385112213),(51,1121528813870030973),(55,41376765160935323795301450048488013949),(56,435612941787427546313285187809809055334438),(65,72846340934458636645220488),(66,11437373174605322559519),(68,131945355190313),(70,873787398823288983),(71,873798943896707223),(72,968380583385440407),(76,873798943896756375),(77,1139547609352544425),(81,126946509272449804241715253),(84,1315105519970877477),(91,136355080093915),(94,68010047306115776165101704),(95,1053968769528283230),(103,767592344971126034494074978376),(104,873801142920011931),(106,8302025745497400500383),(107,69823768117495332001464478),(111,77379554490089514330497177),(121,105563922063512),(122,136904634491092),(123,28410547567736879674210990689823338378450386337847),(125,633897843965326329546490314909),(127,120409409634414),(128,15906611389),(130,1396146124410331167),(132,1261060124546637832),(133,1540282755446284355),(135,7018411948854286449054533474811925),(139,9335137998564702724284),(141,100616455331999),(146,1121514519010992287),(154,12986944728738532925465),(157,1116927346164015145),(158,29017023774026831604449304),(172,1342130966160039973),(173,1008908583192756275),(176,1085498367583838409),(177,123710025162926),(178,9298167940976811278509),(185,1315079681447616549),(186,8560068465856640999560),(191,8818354411384903893155),(194,1396172513293557801),(198,13208364209916567019555),(200,534984030597854537199767943973984578928679),(202,1008926177526521949),(203,72542633564371649588830312),(205,77380144655277889911382176),(209,1044962118888358051),(213,1878139595965022300),(215,37782326356630940173090857),(218,1387159816480661533),(219,1333122667460763684),(220,6166585413867124914234221310279688),(222,326709790573555176505377442881315703799849),(226,127006881923166),(228,11879514249),(229,1049465171914481850),(231,4464580473187864035348),(235,77378779596215884910551200),(236,4464494904794943995929),(237,788225053687054499),(240,7010605020657361379482),(242,1058459173606678686),(243,8892389116999288594608),(245,596755109167353903600436232380),(246,114856217842503288603115616),(247,1711473423597674588),(252,114859537981652103437107245),(253,1891580567334928437),(268,1878057675569782834),(271,4464621033075992494160),(278,33852800929542432855785502),(279,127558852419759),(281,127558852403371),(282,1711436584051974189),(283,9445818463007429484711),(285,1035930181091246174),(288,13577312602188096593961),(289,34155032438498081972142108),(291,111225344864161332294164521),(292,11806479219254303899693),(295,123709890977964),(296,77378779596215884843425952),(298,12214714427),(315,1468225710895726663),(322,562985691240636436),(330,446469076701820559730231677749914520240153),(333,126951710763390080584785982),(335,1396148323769171990),(339,9335174030108285911220),(362,614082641869839596455638401188),(366,77380144799411770624581785),(368,3390116213350489841147795270465873049312108552),(372,6369374840931900075437192479227932),(378,1769956439361036347),(379,53332421386299),(382,633898146639552635517456285856),(386,11363487112521276825641),(394,112163139592379),(395,9298167937126775570556),(396,119861130461267),(397,9298023806544864845878),(400,112163139592373),(402,1139543211641413805),(403,139101912703165),(407,119853277519927),(408,1135019818925662388),(423,77378779596215884910428319),(425,1544803397839364149),(428,105565935583414),(429,131957302050973),(430,11584848046354197815322),(431,15385080012813586153546),(439,131957100691518),(440,767592345487607844760214749246),(441,9335137999663073337517),(442,5192893617573409751573961408782527),(443,9298239979326845288572),(446,12483739758),(449,50033618067511),(452,1486237360290619461),(453,563000534916046884),(455,492747146356921428730651661436357268004906),(456,7382720591),(460,1080990367292506206),(462,1040442578087477443),(465,131407411994782),(467,1032479775828355160137720332309),(468,131952670105653),(469,8560329694428586860680),(471,1013430326977274009),(473,995405482033348757),(475,54500619714577705045194296600331272200),(479,1531274456948449348),(482,886399224120123071630772985897),(484,1711436585058926669),(485,75264524574546076341141640),(486,14021056788617881100317),(487,465523227511552005697920345700783280603160),(488,446504633550722663928597685292693794922521),(493,557140120994469054656531415198),(499,8560262138234816569415),(501,102762347536947974739910709),(502,767592344675951105515920867415),(506,6912958543),(507,1711436585058607149),(515,11585118262331840045098),(518,6896593732291355463455466140114964),(521,348487696004430096294262829559210600235144),(523,15348663965047520190519),(524,12886425694),(528,940872211925049781172407099436),(538,12618009845614806229017),(539,1004422027338637506),(542,34156139382775537094877263),(548,614088083216772623535688581270),(549,105564391481393),(553,1153058409374466132),(556,1121517267924459716),(559,933444572132131420934735659054),(561,663631),(567,50033618067515),(570,9445818463007429746864),(572,127558852665547),(576,1711436583582212125),(578,7139717694815055070730179637076012),(580,475419754582204825652270268475),(581,12618257546893115187255),(582,864793391425880112),(583,990910129816936596),(584,2072666),(588,70126220865768382243831944),(592,68010047306142167665787016),(601,31132976175410885589000222),(602,1008923978503028819),(606,218259165700130),(607,1878054926790574099),(613,9335115474518916210876),(614,954868686601961556),(616,11474154070013546741802),(623,1711436584052170821),(624,1053968769125048378),(625,8634085149369223168093),(626,12214583355),(633,8523364145387386757278),(634,878301993499820183),(640,8523409194030191943830),(645,8265096208206829166646),(662,139103254773928),(663,42540326499454122751438858546780045464),(665,1040424983753687203),(675,5192923327529631391436915845824658),(676,57491017589530227767376192838092308498),(678,131957100691679),(679,8265105231898758324310),(680,11806479192865823367209),(684,7017946483097062294205434597572642),(686,1121528812662235329),(692,16979337311),(694,29319919505400516070252573),(699,29017651170518961221894172),(701,4611978784842451427350),(703,7342970122034726864140270297251879),(704,131404525945014),(706,1085494517682479270),(710,139103322218668),(713,139103053717676),(722,1540287703517159503),(734,122610245099694),(737,77380144799411771899830473),(740,1013431976378949785),(741,36573585139585928441348156),(744,12986944728738600452127),(746,42540184515161372647941853069813596328),(751,1013432526403387566),(752,1121523865665396945),(754,72846451614928575923609761),(756,1697925783357997085),(757,71334925378498971968291012),(768,8781713157804114108586),(772,1121520016971964564),(774,1053954476615459010),(776,4132561623149539852316),(781,1612347497383510054),(783,864793395117137981),(790,1042417452724886891449029156886),(799,14631469139),(800,89464679944441726964629529),(802,77380144848956864553558189),(813,72544367774506058138288291),(822,72241877984116177035141256),(830,11363878943281715257394),(835,111225344864161332294426697),(836,3813849393540736320832597240708246112265551900),(843,119855156797525),(847,138554573168874),(848,37783101322573159686963280),(849,1040435979809480854),(850,1540281106178940998),(852,623994323983120696275203588221),(855,41376886855392946000530453952975798421),(859,13208350699117684842537),(866,132507192090782),(867,4464440851152175808532),(869,309514329150505108290457157676),(870,12765570287955625025562),(872,64474697481076793869426940310706167833),(873,119859653820513),(874,1013428677709832349),(877,126941232931663381042520114),(879,1035950523265114309),(880,71335294173754012357468323),(882,4612100382582012002324),(884,1121527714358681801),(888,8634112172071532306536),(892,113262651236539),(893,75264118741675603815604374),(895,1697925786579460155),(896,76473450484245342916714665),(897,9482761497898112516265),(904,76473745654658623056576595),(907,237501088940082),(914,1053968770064572488),(917,479136183784248833237107495046275626401817),(931,14020088505352482988091),(933,105565330874459),(941,60479448293435),(942,16039788606),(946,6511270041899372307519081086902322),(954,14020390286112150356027),(959,2435168398105980977170),(960,213859441066002),(961,216058464321554),(962,216059135492124),(963,218257487577106),(964,11437373171306787651609),(965,220457182003228),(966,224855362748446),(967,34156102471260893316792361),(968,23690420328),(969,3481897),(970,990910129817362633),(971,3547457),(972,240188780772717484930513690649),(973,7584178238),(974,3252489),(975,27203708975719462916685852),(976,114852565049366588005195806),(977,217708402933788),(978,462799971675467593026881775148632824332316),(979,222656205258780),(980,16980426851),(981,213860246470686),(982,3416427),(983,217708537167902),(984,810733705035440277),(985,6490925734386287186057427394478139),(986,29017724957496355705962526),(987,13208377722364784074790),(988,1121528813870391449),(989,3219733),(990,3252501),(991,633893310382795284248077254808),(993,3252503),(994,29017208394613598349262876),(995,2547993),(996,120960776314901),(997,3449113),(998,3514649),(999,3186971),(1000,3219739),(1001,77380144857966262831554733),(1003,14362075227),(1006,233103042428978),(1007,227055728476210),(1008,128656686538949),(1009,3252517),(1011,3186983),(1013,3252519),(1014,8194826371814366485389596336398344),(1015,1261042532360593416),(1016,3449129),(1017,1711436584052072507),(1018,3547433),(1019,3186987),(1020,963886880704323638),(1022,14057391879887851544626),(1024,131957100642518),(1027,231453774987314),(1029,8781695141206379839646),(1030,3449141),(1031,123710025195694),(1032,8892402623947866644649),(1033,3547445),(1034,2398346977999168340010),(1036,3449143),(1038,14630445139),(1039,76473745654658623795019859),(1040,3383611),(1041,3416379),(1042,8264825944947636494359),(1043,58035302093306950945488916),(1044,29622150960302524432080951),(1046,22971952030670855738851356),(1047,309507981736482249234144673822),(1050,23576414949485369715179550),(1052,1860040527677186101),(1053,72846082666534654589804701),(1056,15532572889063621042201),(1057,3383643),(1059,9445737374571684036767),(1060,3252549),(1061,963872581348737082),(1062,1085496718316200105),(1063,990909029500231833),(1064,3252551),(1066,255045269985462691974577700889),(1068,3481929),(1069,3514697),(1070,77379554490088964776108233),(1071,3219787),(1077,92365486776373),(1078,3449173),(1079,27808503967444253712728089),(1081,89464680084053315413131272),(1083,3449175),(1084,12654934865557425012774),(1085,3514711),(1087,3416411),(1088,229254751731762),(1090,3514715),(1091,10330505466592283009046),(1092,23576414872910430543773720),(1093,633893310309008307953238999189),(1096,114857250887196314448920600),(1097,1715907196317302832),(1099,3468402264857574424596),(1102,3514721),(1103,3219821),(1104,27506272499032546718703641),(1105,16710549528),(1106,37056611910404247012571990770710708360),(1107,11437373184502000967718),(1108,11585118262331840045082),(1110,3449191),(1111,3481959),(1114,1121528813467656393),(1115,3448953),(1117,3481963),(1119,9298239982625782464615),(1122,3187055),(1123,118761551593629),(1124,33854018603831621241389086),(1127,14631485535),(1128,3481969),(1129,1121528813870284981),(1130,123159933067357),(1131,131957099831405),(1132,136350717059177),(1133,69823399142077063520346248),(1134,9187564039926101622920),(1135,16108011614),(1136,6308716599),(1139,4464548966684787482649),(1140,105565600006238),(1144,13355951675504417628234),(1145,846820507485345285507434299446),(1147,68727597793340),(1148,105565330849851),(1153,1531362417878671380),(1170,14698332270),(1182,98966449619093),(1183,1071983718196240559),(1186,75264487744100076361269428),(1197,58830785093719),(1198,549711876443434446675173130396),(1201,114856217869528184902123612),(1222,2072634),(1223,5679629346613442856212455095451668),(1227,767590531287221683572158758999),(1242,1139534415280119956),(1245,990910129817329860),(1251,7261682063566814304858785549402167),(1252,126457259958377),(1261,76473745654665222341435573),(1265,1044962121640239302),(1266,99136381820408424284102681),(1272,123159665131702),(1273,1121520016703086742),(1280,131957100691567),(1282,136901412855902),(1283,1080990366889271354),(1284,8560329704325131124887),(1285,15705358435),(1286,14020534418896909189245),(1287,114855848934646710711058518),(1288,136355549855849),(1289,206716307120231),(1290,972895730301067417),(1291,544992736093814834),(1292,3121461),(1293,563016481123401820),(1294,215509513912350),(1295,2877989338365145890834),(1296,31132717844420014532444178),(1297,1040455223880638665),(1298,1711436585125814325),(1299,7382458423),(1300,3383607),(1301,3088695),(1302,4464575970687882510377),(1303,6896328778060040830614779828912153),(1304,210472778704296257388619669522),(1305,12544200348022960726041),(1306,1396146124410445846),(1307,2878034374362090684444),(1308,28413151353713248679927833),(1309,26297272802366881110859801),(1311,1400688207951544373),(1312,3948071662763899281449),(1313,4295409688),(1314,131405465510046),(1315,132507192058014),(1316,1044962120968954014),(1317,1121518367436087446),(1318,213862461562910),(1319,4464607518978239905862),(1320,1387177408666705956),(1321,968391031363518614),(1322,179775386009630),(1323,1040449724912836774),(1324,76473450488745644479127733),(1325,113945095750247391571550233),(1326,1040449725718405270),(1327,13909408031562363527221),(1328,113945095781774238230585369),(1329,108202919607636519910236233),(1330,1711436584387829820),(1331,594281344819634421196094226568),(1332,3416405),(1333,2793801),(1334,1697907642758479940),(1335,27808430166957159992410132),(1336,11806353092076055732249),(1337,118761684787223),(1338,846820508001854151458145681490),(1339,3407993),(1340,52177918696913520918137652931048202258),(1341,544986138151632916),(1342,127558851878951),(1343,986406529182982294),(1344,11437954221423309840439),(1345,6510305342),(1346,1139547611097120948),(1347,1121523865665339585),(1348,1121523865665331393),(1349,3416445),(1350,3121529),(1351,207266331197500),(1352,123157383282747),(1353,990910679573176515),(1354,7584071759),(1355,227054990278735),(1356,2804103279580172009500),(1357,647230),(1358,37783396411924394440900668),(1359,3449209),(1360,4612068860133802156057),(1361,990910679573176521),(1362,1153058409979510985),(1363,7584145470),(1364,983018086744087255410668879913),(1365,139104396091548),(1366,76473745654659724648915126),(1367,3416373),(1368,72846562344937564031951017),(1369,2629941),(1370,58829979639870),(1371,1153058409979633880),(1372,1873533183275270176),(1373,557140121178950016089791701152),(1374,1071984270166909129),(1375,633898146454999612642135916720),(1376,6510272574),(1377,1085498367583641769),(1378,1715940183612497940),(1379,72846082657525256110481568),(1380,169882935853116),(1381,6912983119),(1382,1035941177416278213),(1383,102763159162152673310318617),(1384,108202919607636519910301769),(1385,1540292101295194191),(1386,3383639),(1387,1080990367291785275),(1388,6308765751),(1389,14020088499305101926453),(1390,53332152950839),(1391,1697908742404325446),(1392,93700532715274958090461234),(1393,7382507575),(1394,37782916796577929981739082),(1395,53332152901687),(1396,1396242891365900343),(1397,1085495069049020623),(1398,28253823080),(1399,27918278760),(1400,9187564045975026213039),(1401,11437846116895210397755),(1402,9445602263833278406807),(1403,10330505466592283009044),(1404,9445818460808339390639),(1405,131954818482281),(1406,121510263562434),(1407,1044962122244219081),(1408,544987237797502998),(1409,1878059874324602930),(1410,1067481769648562348),(1411,9335065933273479258269),(1412,1085495069048692899),(1413,32342123319906909152313362),(1414,11363577188362316300313),(1415,11363577188362718978073),(1416,1711436584052072501),(1417,36573843380487764587225113),(1418,12618036868861838114889),(1419,9445602257235134111805),(1420,131956831166551),(1421,5192853994419858785923800360198169),(1422,213310356422684),(1423,1040435979809530006),(1424,1071983718397690025),(1425,129660651843928801602093075),(1426,1387141124380139545),(1427,1711473424000327788),(1428,1396149973036736534),(1429,767587509710524379051856379942),(1430,1612347497450889254),(1431,792349332072929272571292500016),(1432,10330469444392132485142),(1433,8818593132952688189590),(1434,12544200348022960726045),(1435,31133049917338539635580953),(1436,1085498367583789254),(1437,7382769751),(1438,1612347497450889286),(1439,1044962120432017571),(1440,1071983718196240547),(1441,1957982),(1442,1121525515335098537),(1443,7584178270),(1444,1531274456680013892),(1445,8892393620595224207441),(1446,27808651550417786673471513),(1447,12617996332616565317657),(1448,206716306792489),(1449,3088727),(1450,12986944728738600329241),(1451,170980165738518),(1452,1008923976758190138),(1453,12987016787982040137801),(1454,108202919607636519910039593),(1455,11363577185613537116185),(1456,9187518998432739565704),(1457,34156102475776039628357682),(1458,13624737989),(1459,4612122919274463854624),(1460,37782510954696408232796192),(1461,7584145502),(1462,792319408096315425963318427708),(1463,12617996334815924117529),(1464,36573843403010711197589529),(1465,3468379744108913549337),(1466,7382507579),(1467,4464580490782197825604),(1468,1957950),(1469,25569468520),(1470,1071984270166532259),(1471,272378244514564324466885279817),(1472,1121528261563080757),(1473,122060219670551),(1474,1040453574143418569),(1475,1121528813870317761),(1476,15705358430),(1477,127242910916704578211946521),(1479,1387141674538803236),(1480,1878059873988919331),(1481,8523364145388058042551),(1482,1121517267924459668),(1483,102266796671027),(1484,7084401006900703273116),(1485,1153058409979502793),(1486,767590531287221683573232558176),(1487,633898146676441619514552549552),(1488,8633941019887496151101),(1489,923343489412317364),(1490,4464580473187998277668),(1491,596758434119163686108693807280),(1492,14965760055),(1493,12617964804669589348377),(1494,5838979103),(1495,5838921759),(1496,1891580569482674205),(1497,4464575988282216226838),(1498,544987237797380118),(1499,959378882359926933),(1500,105565330980923),(1501,1414163272303042586),(1502,3858494480456550634180848156528324769718059026),(1503,72846562326919315621159088),(1504,1878054926186668087),(1505,616566683636700941232385892488),(1506,122608902586519),(1507,36573843258876279050878996),(1508,7382769755),(1509,7181492318),(1510,64684615736876561764958290),(1511,1711436585126076507),(1512,1346600480524247074),(1513,841863306497923736609925775414),(1514,15533023303458694168679),(1515,1711436585461702716),(1516,1540282755714834502),(1517,188022595969094),(1518,11363613217159335264285),(1519,11363757328498918924313),(1520,6510067743),(1521,6510010399),(1522,1396176911071592495),(1523,3121273),(1524,1711436584051974173),(1525,1711436584387518493),(1526,812186592599899358982828531720),(1527,1878069767647297565),(1528,132507057873052),(1529,846835010684043062270151082008),(1530,77380144799411771899748512),(1531,11806353092076257116185),(1532,8265105217603093667903),(1533,68010194893611054252171423),(1534,89464347903039054343864345),(1535,12617996332615760011289),(1536,990910679573160136),(1537,93095110214396580750336050),(1538,1121528813937500375),(1539,1396149973305188390),(1540,123159933796447),(1541,1008923970718392411),(1542,12886425663),(1543,1540282755714834454),(1544,32039412254177979615526942),(1545,1085494518890553545),(1546,128106796474565),(1547,7010555477762724118622),(1548,1139547610493493463),(1549,16711606336),(1550,1085496718383702182),(1551,1153058409375523029),(1552,51509836397080758508651464891606171666),(1553,1878054926186668085),(1554,1153058409308496073),(1555,626462949805720937454579925144),(1556,136905372803174),(1557,27505866598602031528951835),(1558,12987070831177568460873),(1559,2878034383708946268188),(1560,16711688246),(1561,170428262178838),(1562,113262651236535),(1563,96718234826099056934559785),(1564,1765463286167887918),(1565,963870383198134326),(1566,1765463285496799278),(1567,13208350699117684908073),(1568,109962438058089),(1569,6004321182859828938082193601011720),(1570,1121528813870391512),(1571,1387141124380270633),(1572,7583703087),(1573,70126220942336723674374345),(1574,14056842373115293614154),(1575,12986944728738533318729),(1576,960747859536672919386398752796),(1577,100065961246871),(1578,594281344819634415148780257416),(1579,6912696367),(1580,1878059874593038386),(1581,999917878961954969),(1582,968380584794800279),(1583,84628386370172851560062998),(1584,1053934678694150184),(1585,4612095892726682656793),(1586,6308765755),(1587,770095),(1588,1121514519010205719),(1589,16711688216),(1590,8376890206742089915327710081785874),(1591,871582328814331690534245572632),(1592,11806425149670093660201),(1594,1085496718383702214),(1595,118788325313792732328960025),(1596,128658297061562),(1597,886435798184887008473612345384),(1598,99135754491495030840434713),(1599,28714792440736857998065692),(1600,1787985683558973458),(1601,89464347903039054343880729),(1602,10920972448372451778568),(1603,128655746875495),(1604,12482699315),(1605,1013430327178862740),(1606,1139534415078301844),(1607,8265096213708481659032),(1608,1896074272699867186),(1609,1711436585461260333),(1610,1080992566315180096),(1611,16108044399),(1612,1044962120969011358),(1613,1153058409308414153),(1614,1878069770264780859),(1615,193520556802127),(1616,1040449724778659998),(1617,633893310309008307953239031960),(1618,7584047183),(1619,1711436584052023325),(1620,1540282755446382662),(1621,1139534415078531225),(1622,1053959967998795862),(1623,16108011631),(1624,1711436584387567645),(1625,1040449724912951449),(1626,940872212958153028139294875694),(1627,112163609436357),(1628,7969952814328383439000),(1630,131407344877727),(1631,616564567795119657949796556948),(1632,15348663965047520157746),(1633,12544177830023884349465),(1634,99517682000020),(1635,7583785007),(1636,1080992568462663776),(1637,1053965465556934752),(1638,633897843965326329546490314912),(1640,1085498367583903945),(1641,12953264182),(1642,123159329726664),(1643,102762273745468080341295129),(1644,12544222869319833788441),(1645,3615931167705336832038),(1646,4612231007314318417973),(1647,7583752239),(1648,318542515083808105550895130550696677924888),(1649,4427168890484478487884139451902799893477351470),(1650,139101912670389),(1651,125737472686828178211528754),(1652,257522661627167870579594543126),(1653,138554371817629),(1654,959378882964062357),(1655,90069069184355891866329122),(1656,1013430876867567764),(1657,999917878961954975),(1658,4612172461069388365874),(1660,8117540287063193460908),(1661,96718677764131257345040425),(1662,255041945254959779763485745177),(1663,22972025781609006702493714),(1664,940940819941138015565172400156),(1665,986394981894971547),(1666,75263823580189798806503448),(1667,37783101313563761341595696),(1668,11474356756188987056169),(1669,1121520016971964612),(1670,215509514051643),(1671,1085496718316462281),(1672,1387137825039998996),(1673,16107036775),(1674,563016480049340469),(1675,170427993702447),(1676,3615976216347537866802),(1677,126457260343401),(1678,1531271707766693965),(1679,1531274456948449300),(1680,6510043167),(1681,28412966863741869063815193),(1682,1950088878576943126),(1683,1711436585461522509),(1684,544983389171138582),(1685,1396146124410314777),(1686,1053968768722395188),(1687,170427993702431),(1688,136904231624890),(1689,963872587053187123),(1691,75264524651098472638218392),(1692,3542180233401858375710),(1693,1540278906820091977),(1694,11806479192865823432752),(1695,6107619390),(1696,108202919607636519910367311),(1697,14020088499304699224117),(1698,1531292598890307604),(1700,1711436583985127484),(1701,1783494179231195164),(1702,1387141674136035363),(1703,70126220906305177406480579),(1704,1794106),(1706,270367),(1707,1540284404982276118),(1709,1513271053890756684),(1710,77380144857966264442429647),(1711,188022595969046),(1712,8892402629997260054577),(1713,7181492286),(1714,6912925775),(1715,968378385771577503),(1716,1540284404982276166),(1717,62129588363351),(1718,1153058409979584713),(1719,1008916274069856328),(1720,819750801170038951),(1721,72846304040963891955007624),(1722,1585320401323090000),(1723,1044962122109862046),(1724,9298113881829974696000),(1725,2629753),(1726,7382720599),(1727,130305551278274),(1728,12544348966810664149065),(1729,72846488535439421625344175),(1730,68010268698602297355395223),(1731,12986944728738130567197),(1732,1396149973036736550),(1733,4132561623149070090268),(1734,72846082657525255842046112),(1735,215508440195105),(1736,75263897367224374607118505),(1737,77380144848956864553558185),(1738,1013427025690697876),(1739,8302025743849005645983),(1740,1058473471284469929),(1741,132506654728361),(1742,77380144799411771899814089),(1743,4464580494081135386674),(1744,8892371098751414689994),(1746,8892398125847408255189),(1747,846849518089071388343602315330),(1748,8560329705424709935302),(1749,1878129702909657138),(1750,77380144857966264442167465),(1751,68010194893611054252277934),(1752,8560329700476840427718),(1753,12483723315),(1754,1441211808504856621),(1755,8560329705424709935299),(1756,206716307120201),(1757,37782141889190203077574681),(1758,62129588150331),(1759,11585118260682169860122),(1760,563009331009069076),(1761,1711436585125814331),(1762,37782141979267693317365785),(1763,111225787599531549473120301),(1764,77380144848956864553525421),(1765,1711436583582310429),(1766,1121519464799961147),(1767,1711499814493986876),(1768,12617996332616565383199),(1769,1540282755446358047),(1770,732894659248600801855731449881),(1771,1121518367436087494),(1772,29017651170518961221894165),(1773,1540287703517159497),(1774,5050894465009030978569448900337857),(1775,53332421386295),(1776,5192853998656006578541635566764181),(1777,1585326998728319008),(1778,4612172460519297032262),(1779,1711436585126076501),(1780,878300893853974677),(1781,11363878943281715306549),(1782,963883583378350243),(1783,1396146124611698710),(1784,959370086870974617),(1785,1616822506151526422),(1786,14056842370364098265113),(1787,1396151622304178214),(1788,871577495398877371008102924374),(1789,1711436585125765173),(1790,6913007695),(1791,37782916801080429493280821),(1792,68727597793372),(1793,1053968769528315998),(1794,878304192523108507),(1795,810737553594581141),(1796,62129588412503),(1797,563009333156814868),(1798,1585335794821455952),(1799,170428262178854),(1800,563016480854868028),(1801,15033163867),(1802,1139534415213011092),(1803,89464975092337560468619289),(1804,131405465313438),(1805,70125667485961969869537416),(1806,96718677692073663307112473),(1807,105565600006207),(1808,9298167936026860560442),(1809,12987408609945915736156),(1810,579423041886100380084134854810),(1811,8376912496917237589239450678476830),(1812,2804229396314603225116),(1813,1071984270166646959),(1814,1121520017173307590),(1816,864788446912536744),(1817,1085480772847411358),(1819,968380583385489559),(1820,77380144848943669944123561),(1821,999917329072120009),(1822,16040845503),(1823,72846562344937562891083951),(1824,1711436585126027349),(1825,864779649745617045),(1826,1008923977160966208),(1827,1121527164602491046),(1829,108202661326181395658629161),(1830,12483149889),(1831,123709890928812),(1832,8302025742198999892116),(1834,819742003801809045),(1835,67103352950425747769720981),(1836,1121522766086627540),(1837,1008923977161588846),(1838,1067474619869798548),(1839,968391031027835033),(1840,981890284097585215),(1841,126455112474729),(1842,4132548110150694977566),(1843,16711606409),(1844,1121528812796453057),(1845,19647332235247982129578020),(1846,963885232645791938),(1847,5050889509017264529007674656194712),(1848,8781695141206379913374),(1849,1878069771338784859),(1850,4612100385330925314068),(1851,161083554103324),(1852,633898146676441610717519790248),(1853,7969961822627082551445),(1854,42540164200562607744228500713282011296),(1855,1071983719337189542),(1857,14020088496006164389941),(1858,1441187619047702559),(1859,128658297012406),(1860,8191327264457878782105),(1861,990910129817165977),(1862,9445746394416463519904),(1863,106395802739668388193443848),(1864,206716307038281),(1865,959373385405841557),(1866,11363577188362450542617),(1867,32946217245302501107204124),(1869,123159530414173),(1870,77380440014875344045146265),(1871,72846082657525255842046111),(1872,15033163863),(1873,15034138719),(1874,16711688244),(1875,12617996332616766644249),(1878,131957100691550),(1879,16040853718),(1880,15705358447),(1881,15705358398),(1882,12886392895),(1884,13208922725547043782760),(1885,6715371509694444519473),(1886,13355938164705535516714),(1887,963883583378350277),(1888,11363878943281715273781),(1889,72846562344933714600403120),(1890,12215287859),(1892,1053968770869780564),(1894,8117540287062723698850),(1895,102265185853589),(1896,9187519003931237343439),(1897,123157786034344),(1898,1080966177231274096),(1899,111225787599531549674766384),(1900,131957100331190),(1901,138554573144173),(1902,127558852796623),(1903,116556621914203),(1904,106663500767381),(1905,105565196886077),(1906,1013430876733087897),(1907,1135012671428460607),(1908,8892375605648972603550),(1910,96720264238191180576677943),(1911,8781695141206178586799),(1912,1139547610493493464),(1913,1711499815500619836),(1914,255045269985431156882185461785),(1915,918837140468826260),(1917,37783396443433098352672788),(1918,105565600006254),(1919,873787398487720084),(1920,1711473424000327772),(1921,4888650045273936068615042003173552),(1923,1053968770869657662),(1924,8855392020768249675860),(1926,136355549610089),(1927,900825491073204287),(1928,128658297061558),(1929,71939388288306286689861830),(1930,855784545655660693),(1931,8265105220907736416314),(1932,1080992565913108574),(1933,1697989016618508348),(1934,792357796103364235951646900330),(1935,1053947878404079679),(1936,8486511185788524126304),(1937,14020390289414376366172),(1938,109959283810407),(1940,9298240000219713241181),(1941,206723622436985),(1942,13909853954454651879549),(1943,131953879056552),(1944,75264487744100076361253032),(1945,1121524415823560884),(1946,136355549347945),(1947,114855775120615281863065665),(1948,1071984270166769703),(1949,14020088508102268690485),(1950,15385080012813586153514),(1951,76473450434700800018784457),(1952,130305819451548),(1953,842268249215500451),(1954,5192893617573557248950511798157480),(1955,1135030266031145053),(1957,9445818463006825767088),(1960,12886392926),(1961,1080992566315761758),(1963,31132533399492327435911186),(1964,1040449724912951465),(1966,41376886855392946000521438505370574997),(1967,5132066193384604423805111000006808),(1968,981902379397333102),(1969,8043744286523381202967),(1971,8855491124150113091766),(1972,1564782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273a4d4c2c9054d 0x26a4388481d903a 0x1cc440e4711903e 0x27445e589d2903b) (w 0x1954158852c903f 0xbf2296c711000a 0x162470a85471c86 0x1bec04e809f0a5a)) (q (w 0x207428482b11cde 0xaf400286530c8e 0x1c4204ec7610e22 0x1cc431f809d056e) (w 0xbf61338c02813b 0xbf440487a90fbd 0x266c399898504ce 0x191c15382bd12a6))) (q (q (w 0xa9e260809d000a 0x9b440b872f1b55 0x27d44c2896d15e6 0x1432386550562) (w 0xa9e1538733013a 0xb0c15342fd856e 0xa9c17e8a84854f 0x3d7c59b89ce854f)) (q (w 0x27d44df896d1232 0x19544a98937135a 0xa9c00286530c8e 0xa9e15389be85fb) (w 0x301c4bc8ddf1301 0x3dc5ce8c610316 0x309c70f89db077a 0x19543188509155a)))) (q (q (q (w 0x282c39987310ca6 0x191c17e82a70e5e 0x169c41440f7800a 0x24cc4988929078e) (w 0x21ec5d58d32854f 0x392c45588b11b56 0xd0466d452d9416 0x338429683c712fe)) (q (w 0x282c153818b1416 0x194c32a863101ee 0x191c397809d0e62 0x26c204ec733000a) (w 0x274067892d1a12 0x1ccc32986550c62 0xb0c00286470e5e 0x1204ec96d05fa))) (q (q (w 0x26a404ec09d1852 0x33c167809c819f 0xf1c43c8b14813b 0x1ccc3978c86819f) (w 0x16002864713ea 0x3de4a68d2d16fd 0x1604e82b70009 0x255204ec19914ad)) (q (w 0x246c4ef89eb19ae 0x278466c8956854f 0x16745e542fd923a 0x27043c789648a5b) (w 0x151e4e2892f1386 0x270a388ce7d0bed 0x243217ec9ed05fa 0x1cb23b0c9931466))))) (q (q (q (q (w 0xcc3df478f9a6e 0x341a3d4c3e508e2 0x24da348c6910612 0x22fc50141bd837a) (w 0x51c2dd8ccc903b 0x28cc48c48298066 0x22fe1a08a8290f3 0x654498cac51621)) (q (w 0x26061ef8624832b 0x39324d4c7391da5 0x277e4cd89db992e 0x25fa4f0c2cd0e72) (w 0x209c40689d30db6 0xc1c02d8b0d1b8a 0x2e5c4cd891912da 0x24446dd89649407))) (q (q (w 0x27f450189931372 0xaec4a98e1f172e 0x280e16387390e62 0x27843278c05191d) (w 0x1ce407a82c71406 0x1ba455e4a03859a 0x6760ce8e468dd3 0x154a501c2d11405)) (q (w 0x15e449e8b65101e 0x254a304c6091a16 0x2e5c26c804f104e 0x2e9c39c86831afe) (w 0x32e21eec03707ba 0xf7401983e31d7e 0x1dec31386250382 0xb1c168860913fa)))) (q (q (q (w 0x1cb415d82cd0e62 0x11a1eeca030c9e 0xaec023c2c705a2 0x18240ce83dc8c13) (w 0x12743bd43dd9406 0x18a40e184110936 0xd6409541c387ae 0x3b840a887390a96)) (q (w 0x34c26a84d9118e 0x1e5c0384151801a 0x387c47d89011032 0x7b43ba884a80e3) (w 0x1a0c39c8e1f00e2 0x1dec0a883fd0e12 0x1c6396873113fa 0x1c42bc85b71c49))) (q (q (w 0x7041e9800d01a6 0x189c31281810332 0x6740e180370dd2 0x193c39682d107ba) (w 0xaec1668731058e 0xb3407f40719406 0x1c603886a70576 0x251c4a68add12a1)) (q (w 0x146c5718e4481a7 0x2b620a8c96d0a12 0x67628d85091d46 0x167c6fa8baf0f41) (w 0x267c4868999132a 0xc5c0a8896d033a 0x34c39885090a36 0x67c28d850912da)))))) (q (q (q (q (q (w 0x1c450182d10302 0x546757862681a7 0x5420ceca470c51 0x146c284864f01a6) (w 0x1d52038ca0300e2 0xb3403840d38f42 0xef46eb4071858e 0x1c0c60f41518b32)) (q (w 0x2f2c0a88b3c8387 0x19543b6872c82a3 0x280c28d89e103db 0xd6666589ea862f) (w 0x70a1eec9e10cbd 0x4a452441c38136 0x152e564827e8937 0x1b02304c64d0dd1))) (q (q (w 0x3622015c0290056 0x2f943d746e9947e 0x117e633845e8e07 0x203e2578a6d0e3d) (w 0x1c7a413c4af152d 0x32d2425c4af15be 0x23942d08a8b198e 0x28ca49eca1316d6)) (q (w 0x167448a49e18ad6 0x1ca42fc4915922e 0x33f44c84a3d8bea 0x2654486892b12c2) (w 0x1fc4874a3f933a 0x29d447984eb162a 0x295e0278d4491e7 0x243c48b891518dd)))) (q (q (q (w 0x1d5456b8a06921f 0x244c02d8e0a922b 0x1c424e5c94d1396 0x1c462c58cf101f2) (w 0x12c42af83a516ed 0x28600380a0940f 0x36a536c00701b1 0x2406c4007800e)) (q (w 0xe601c800c8013 0x3cfa006c0cd0019 0x18e452040cd8b12 0x36e136878881b3) (w 0x4ea1eec3dd016d 0x1cf435447898e32 0x23ce26e88f28d53 0x1d92520c7131551))) (q (q (w 0x3dc4aa4765851e 0x17642ed825081ef 0x1d02128c5871c9e 0x13ea2edc8f10a6e) (w 0x11c625484710b72 0x264006c00d1dfd 0x289c53e829e8133 0x351214fc8fb1032)) (q (w 0x173a1d3ca69074e 0x71253ac5a31aaa 0x1d5a0e2c59909f2 0x2a163598a7d867a) (w 0x29f2554c33f1759 0x137c4074aad8d7e 0x1c7c4728a8b0ae6 0x15ce02c8a7a89bf))))) (q (q (q (q (w 0x29141c24ac58aea 0x20ec0a5847f108e 0x1a5434e8aab160a 0x129432b88110e1e) (w 0x2bfc5334a4584be 0xb1c00a864d07b2 0x11cc6f04ac98a26 0x1ba254c4a90066)) (q (w 0xb1c1668655180a 0x1f41db406f85a2 0x215c43a84ed0b4a 0x98a1dbc3c7096e) (w 0x78c10a81690456 0x8ae35b83b6842b 0x2872131c5ad1529 0x113c238429b8536))) (q (q (w 0xb0c22c86d51946 0x78c0b443b78a36 0x342c727873b02f2 0x13b628d8a8683c7) (w 0x31122d2c5991709 0x14a477848578a36 0x299c1668014950f 0x144c64d83d90ee2)) (q (w 0x2a5602d819494cf 0x3c0256bc7631849 0xcfc3ac4adf8ac2 0x2f747084af38b56) (w 0x298a582c265061e 0x9946974a638d7a 0x2e362888a1496ff 0x2e7638d8a8d0901)))) (q (q (q (w 0x35025d3cd55027d 0xed25d6cacb0d7a 0xf8427d4bdd88aa 0x47c0044c038a0a) (w 0x47c53640098096 0x127438240098012 0x16bc6e9404b8c92 0x301e2938d8c823f)) (q (w 0x20ea614ca8313d1 0x1f4c41dc027049e 0x20ea2f5c7730bd6 0x3c4c2da87d3084a) (w 0x27a241dc773093e 0x1a3451b4c618ab6 0x24da639c9f718df 0xacc3f5880305c2))) (q (q (w 0x266c3468d4b0f0a 0x2ecc1f883ef13ee 0x4442e9896d09de 0x31cc6aa8aa90692) (w 0x23ac3c988d70db2 0x1d64476889d15aa 0xb8638f88e318ce 0xb841f7c6b913ed)) (q (w 0x3a8422387550ae2 0xfc464f82e087e3 0x2a7c44e8bb1185a 0x3a844f4871f11da) (w 0xfc66cd803685c3 0x13fc27d80951aed 0x2a3e547871e9767 0x28bc5c8c26f1721))))))) (q (q (q (q (q (q (w 0x1a344ee863f0ac2 0x321e4df8a6913ee 0xf8404f8ee918b9 0x30cc4c24c8f87be) (w 0x238c6438a290e72 0x32d6039871f11ca 0x291c01b82590e0d 0x246465a896c9973)) (q (w 0x16e42dd8cb8996b 0x260462e4cbb8ee6 0x27c59f8ccb948e 0x26b42888505196a) (w 0x27ec2818a2309f6 0x1a0c46b8cbb1c5a 0x2f9418187a4999f 0xd0436d88e108da))) (q (q (w 0x1ce44c2837d04da 0x2a7c5348c871452 0x1a3438f88e511c6 0x25b44df810313ee) (w 0x344681873a8f4b 0x1e945c9812b0d46 0x144428289fb1232 0x13742e384fd13e6)) (q (w 0x51c1ec89ad07be 0x1a9c1be47a58e7a 0x393c12e8707069e 0x323c2fb8095196a) (w 0x1e9427b85fb0946 0x51c65d83d9135a 0x1dcc66783e11972 0x27ea04ac8d70d06)))) (q (q (q (w 0x1e9427b80950e5a 0x32ec66783e11972 0x25646b87730d06 0x1e1454b8d0d0db5) (w 0x21bc404880d0aea 0x1a3417f8267161a 0x273c25789f70d16 0x15845a68c3089ef)) (q (w 0x13dc4c2873913ba 0x235c0248953139e 0xb3c2768919137e 0x8843ab486f812a) (w 0xe243898a4d0cfe 0x764567811f18e6 0x1eb456a882710c2 0x2c7439f856114d2))) (q (q (w 0x29ec47288e3003e 0x1a3402d871f158a 0xe2625789f70d16 0x3524430c73913b9) (w 0x2b14472882d1516 0x27dc345868d0e3e 0xe2416d84af06c2 0x357465c4389939e)) (q (w 0x5ca567c773148e 0x385c4c281bb09ee 0x27dc3468389001e 0x31ca0b9c9370c86) (w 0x290c69d82651a2e 0x5cc48c82c112a6 0x1e4c0818361095e 0x238c56a8a2911d6))))) (q (q (q (q (w 0x26b449b86430e42 0x1f8c4e788d7094a 0x27dc34580dd1a96 0x2f409380de82e7) (w 0x162c00789190a3a 0x21240b989bf17da 0x3744758d4b10b2 0x97432180270e42)) (q (w 0x1c1c49b8019047a 0x1dcc4fb868b1b5a 0x12944d684a30906 0x235c567886f13f6) (w 0x393a04ac0950d06 0x293459d417384ba 0x4c64fb85d30262 0x219c09884630929))) (q (q (w 0x1b645d8801f163a 0x27dc345868d11ae 0x23b444e82e10263 0xe2638f8a9f13d2) (w 0x234c39c8a031da5 0x15841d3449581ea 0x25b475a86e8874f 0xb3c16489531336)) (q (w 0x27ec4fa896d0316 0x1c6415e82d1126e 0x21430386888dd3 0x206443b8c91100e) (w 0x12bc588856d11f6 0x145c4f489cf0b3e 0x16c4fd89190a52 0x1a341328e751a2a)))) (q (q (q (w 0x1082042c9f70d16 0x1a2c3468d6307ea 0x306c47d89f7137e 0x43a294c9dd12da) (w 0x18543c586690faa 0x35140ae827300b2 0x23ac53488af145e 0x18dc38d8a1711ca)) (q (w 0x1a2c346852913f6 0x282c31f89dd13ee 0x43e44189bf13ea 0x5763188d931cc5) (w 0x2e52139c4f71309 0x1cc6f945298b0e 0x39bc31886fb187e 0x62c28d8c1f116a))) (q (q (w 0x377423e87048adb 0x26b432984a511ba 0x3b142b689cf166e 0x1dbc4fb868312a6) (w 0xadc4b6891913ea 0x235c1668015126e 0x351223ec2c30dd2 0xadc76287df10d2)) (q (w 0x18fc161895300b6 0x11f44df80f513ba 0x11f650586e91232 0x235c23e864710dd) (w 0x273c2cf8a3888fb 0x1dbc1678c9b1232 0x235c161895313d2 0x15b623e8e9b137e)))))) (q (q (q (q (q (w 0x18de46b84950c7d 0x261439c848513b9 0x204c44c828105fe 0x16c519887114d2) (w 0x3a6c4a989f70d1a 0x26b41618ec50c6e 0x27a44df896d0ada 0xadc242cc6b08fa)) (q (w 0x27743538d7c8adb 0x6a439c86270c6f 0x18fe01888d70c8e 0xf8c31286a71675) (w 0x191c019863f0016 0x1ba31fc8d7139e 0x318c4df86898576 0x235c16d82d11232))) (q (q (w 0x266c3b78dac8fc7 0x1a0c3aa8c650d4e 0x171c75088d70caa 0x27743448a028cab) (w 0xb6c32a89cf0fc6 0x246232ac86b11ae 0x11d436b46898dd2 0x321c08744758e0e)) (q (w 0x14444df89190ac2 0x27745e489e90a0a 0x43e38d8a9f11ca 0x8b4321800f0fd9) (w 0xd0c48c8937005e 0x26141b082b50566 0x233c2d68739181a 0x23ac3c987570eaa)))) (q (q (q (w 0x182c46b86d90e3e 0x1a3414789cf0206 0x12943bc422d93ee 0x291c12b87090e0e) (w 0x67c2c28649006e 0x235a12bc2b30576 0x1cc59845859586 0xcf42d68b1f18e6)) (q (w 0x1f343ab87550666 0x1c7c68a88ed088e 0xab44a982b91232 0xacc4cd82bb13f6) (w 0x1a9c34182570206 0x95e46b85850e7a 0x95e12b8f59139d 0x254c241805b0819))) (q (q (w 0x29a444e82ab0b9a 0x239c47288ed1336 0x27a44fd856b0e3e 0x26fc2cc850d0a26) (w 0x246452e850309fe 0x19241ec8cb3002a 0x332a206c8d704ae 0xf6459f840d013e)) (q (w 0x18aa206c8d70c92 0x1f8e46b8649054a 0x1cc4e78ea11769 0x93c6be89dc8fdb) (w 0x17e438786a704ba 0x1dcc0a381270e0a 0x27ec3f68acf094a 0x235c3248683056e))))) (q (q (q (q (w 0x1f8c1de840d139e 0x3ba47708c8a8fdb 0x14642bc85f50232 0x12bc25b89bf13ba) (w 0x212646b84a50c92 0x23e0498ee9011d 0x13bc2cc88491d41 0x1c7c69488e315aa)) (q (w 0xd4c274409380e6 0x27742cd84b70ab6 0x27a432a89850e72 0x17ca274c073139e) (w 0x2f142cdc3cb15fa 0x1494252876d10ae 0xac44a984e915e2 0x23c00a809313f6))) (q (q (w 0xf5c1e987ed1336 0x192434187e3077a 0x10344e7825711ae 0x1db442b859a811f) (w 0xaa2049c4a50a4a 0x1a9c274c6231ed2 0x29ea3f1c08f0b37 0xdac1b380a70e7e)) (q (w 0x16b426f8c73067a 0x34a44258ac500fa 0x1c7c4778797095e 0x4b42bc85f48fdb) (w 0x212669f836b13ba 0x69c7498cc504c1 0xccc35182a905b2 0x1fb44df85191092)))) (q (q (q (w 0x1c7c4cd88ef0f2e 0x1c143848773047a 0x1a0c04989fb0fc6 0x23c20689cf0c92) (w 0x95c00a8919077a 0x177a049c8d7094a 0x12dc15489dd034e 0x2b543ac84e70666)) (q (w 0x10344e7871f11c6 0xb662cc83bd011e 0xf2c08e8e8d0771 0x14943b68857006e) (w 0x24c16c89fb15e2 0x5446b8683094a 0x2b54352409384ae 0x12bc4f089dd10d2))) (q (q (w 0x19544c289bf0e72 0x156c1a984e6823b 0x3a8443082d9896e 0x261408e855d1336) (w 0x235c15889530caa 0x47620689cf13d2 0x2a7c44e8ea10261 0x4744fd871f11da)) (q (w 0x273c48c809313d2 0x24e1de89ad081a 0x1e0c4a980611a21 0x12e43e082af0f76) (w 0x139c0208111010e 0x2b044258bb109de 0x2a7c5578ad51d42 0x27ec38f88e511c6)))))))) (q (q (q (q (q (q (q (w 0xaf44f480a5051e 0x10344e78257126e 0x26143358406810f 0x1d5c47a882113ee) (w 0x4a42fa85551e46 0x4761998953028a 0x4c65238e3f006d 0x1a0c09883570239)) (q (w 0x235c29384a50c92 0x6d45818cfe823b 0x34f44068e6b107a 0x123434581fb04ce) (w 0xc1c4fb8985181a 0x34417741319336 0x984101820b0262 0x188c01b8709047a))) (q (q (w 0x1a8c1548039034e 0xabc15a8953023a 0xef40498087094a 0x24dc46b86490d06) (w 0x23c20689cf04ae 0xd5c0ce4087935a 0x18c70d40938542 0x34477f80bb0172)) (q (w 0x24c15481a7006e 0x3b4a049c649167e 0x2ee12b8c35023a 0x27740318d031dfd) (w 0x3454545855b141a 0x266c4f4871f11ca 0x17d40918efe823b 0x29dc39e81ab0aaa)))) (q (q (q (w 0x149c0a284110172 0x27ec01b811d094a 0xaa415a82bd034e 0x192459f89530176) (w 0xabc46b808f0126 0xd9c11f8c728127 0xcdc2d685e90173 0x1e5c4cd898518ca)) (q (w 0x3c04223873f11de 0x95c49b88e51516 0x2ee081840d139e 0x3bfc7498a57137d) (w 0x2ec068873913ba 0xaac38f88e514d2 0x2cfc04782b113f6 0x1892047c8d70c92))) (q (q (w 0x10344e787390c6e 0x27a208ec8d70c92 0x235c46e89850caa 0x273c2cf83888263) (w 0x26fa0d5c40d13d2 0x27ec0d5808304e6 0x23c4a9811d0262 0x246420688d70c92)) (q (w 0x23e12b8093002a 0x23c5238eef006d 0x235c4d68649010e 0x23e1558952810f) (w 0x26fc39c8cc30176 0x27a46b98083073e 0x27744728a691676 0x2946be871f002a))))) (q (q (q (q (w 0x273c3538c9904ae 0x192431289fb081a 0x3a7a041c8d707a6 0x1c7c40780bb0aaa) (w 0x10246a7839f137e 0x10344e784a50a4e 0x24e46b83d30c92 0x15542b080d513b9)) (q (w 0xe7c3f089bf101e 0x149c04984091a9e 0x246459d89e9094a 0x10344e789fb0106) (w 0x192431286a71932 0x52041c8d707a6 0x27a2049c8dd057a 0x20c04980bb9676))) (q (q (w 0x21c1e986250d4e 0x273c12b88d70c92 0x582041c9ad081a 0x26b404180878d92) (w 0x2f6c4ee408391ae 0x35646787548127 0x246427b89850e72 0x8b44fd411d937e)) (q (w 0x137452386a70106 0xaf408e413191ae 0x13743538857023b 0x235c09882b112a6) (w 0x4c435380ba8263 0x27742748a7e8177 0x273c04f86a71792 0x4c646b8a470176)))) (q (q (q (w 0x2ec4e7809f0b35 0x16ec28188d7148e 0x273c04f813113d2 0x2ee46b8a470176) (w 0x16e42ee8d83006d 0x313c63741318b76 0x27dc6338e8f02c3 0x2a7c3e6889d1762)) (q (w 0x24645a8800f11da 0x24dc15b82b513f6 0x1664041845d0566 0x24fc2de89dd0ab6) (w 0x140c27f813113d2 0x6ae34188d70176 0x27944fb8c6702c1 0x1d5442c889d1762))) (q (q (w 0x2d4447588ed153e 0x24dc48c82b713f6 0x40c04182b3056a 0x16f44ee81ab006e) (w 0x4c44f48599127e 0x235c05d850309fe 0x319c63941318d06 0x6ae152862e82c3)) (q (w 0x2462098c0bb0262 0x80e039809718be 0xcfc116c3ef18e5 0x1d546338c2d0eb2) (w 0x80c28185991762 0x23b454f87cd113a 0x4c44cd893716a2 0x67c31442038106)))))) (q (q (q (q (q (w 0x2ec10182578c96 0x191c312420391ae 0x235c05d820313f6 0x9ce3238c048407) (w 0x26fc2138d4913b9 0x6ec1ed8da106ca 0x24fc0c08163006e 0x27c62e80b10c5e)) (q (w 0x4c44cd800f00e6 0x2d045c689190c86 0x23ac3c988e51516 0x27ec5a888ed0f9a) (w 0x20c10189e904e6 0x235c05d8257126e 0x140c49f81628263 0x2ec10189e90262))) (q (q (w 0x261432a89528263 0x3a1463942038562 0x3c0454d873f088e 0x23bc2f48a8b0f2e) (w 0x266c0418b5111ca 0x191c4fd4257926e 0x95e46b864b04ae 0x85c0d383550c4e)) (q (w 0x4c45c983330176 0xd4e05d862684e7 0x2a6c3ac888f0b61 0x22c53487c31a8a) (w 0x26fc38f86c711ca 0x27cc282891913f6 0x137414785c70b92 0x22e04f84fd0206)))) (q (q (q (w 0x27a42ea82030ef1 0xe477f804f0116 0xd4c0cf81a5126e 0x2ec04183e911ae) (w 0x4a404f833307be 0x9cc01b812106ae 0x4c45c9873d07c2 0x3c0439f83668243)) (q (w 0x23944778a8b0f2e 0x24dc12b8b51047e 0x484323864b13f6 0x266c139803706ae) (w 0x20c46b83331726 0x2e2090c13107c2 0x3c042f4873f088e 0x1e5c4728a8b1336))) (q (q (w 0x1e9454840b991de 0x40c05c82ab130a 0x2d443ac85991536 0xaa40cf89370106) (w 0x27ec0988121013e 0x13c04589e88173 0x3444ee8eff0b3a 0x1d642cc80b90e72)) (q (w 0x24dc35180390106 0x48404f82a9033e 0x2b6a01cc13107be 0x1ce441e89dd1516) (w 0xc1c32a8bf7130a 0x24644a9899b13d2 0xaf415882b713e6 0x31ca01cc09f0072))))) (q (q (q (q (w 0x1104084808b81ce 0xfe454d87590162 0x23ac47688590f9a 0x24dc0078b510d8e) (w 0x191c325891913f6 0x1cc64780970c62 0x13cc01b82a9042e 0xef404188d70072)) (q (w 0xe6090813107c2 0x1fbc22084630115 0x21643e683f90162 0x2d4436388eb11da) (w 0x24644fd8937001e 0x25c31886470c96 0xaa410b8073191e 0x20c46b84f3006e))) (q (q (w 0x48409883e1077a 0x35841fc408b8072 0x2c6321800f0376 0x18c4ee8d49137d) (w 0x26140688eff0e72 0x254c4cd83070276 0x2c448c82af056a 0x23ac545879310b2)) (q (w 0x1a0c4fd8b5111ca 0x27c154818111ae 0x16642ad8b688163 0x261439c84fd13ba) (w 0x175432a81390e52 0x24644a9899b13d2 0xaf415882b713e6 0x20c1f488d70162)))) (q (q (q (w 0xe41f083bd0176 0x24dc31086a30062 0x22c04f82a9033e 0xe609883df0242) (w 0x2612045c0bb0b09 0x158444b40b190c2 0xaf44df891900b6 0x169c16c89e910ae)) (q (w 0x254c4cd873913ba 0x273c31283bd0562 0x235c32380bb0072 0x201c33389f68173) (w 0x12bc69e811d107e 0x215c38389bf047a 0xcdc54882670eda 0x191c4a980b9130a))) (q (q (w 0x2ec46b86830562 0x22c4cd8039139e 0x1d5c35d8c728173 0x1cf42f480a31536) (w 0x2a2c5888447153e 0x2a5c63940e791ca 0x47622384b70ace 0x356c1b681b317d9)) (q (w 0x218c6e58bef01d6 0x1b643d58c73108a 0x23bc3cb885911ae 0x111c32188eb060e) (w 0x2d444728a8b1622 0x3bec1828dd88243 0x4844138d3b0e2a 0x111c073833d023a))))))) (q (q (q (q (q (q (w 0xb842e386431622 0x2b544728aaf1516 0x39e5a888e31552 0x26fc00783af1231) (w 0xf0c413846307f2 0x2bdc48c41218c86 0x3bc4df83af0263 0x4846398dcb01d6)) (q (w 0xb84223811d13ba 0x23ac42c88e51516 0x238c55488ed0f9a 0x1a2c4fb411d96a2) (w 0xf0c0908092833f 0xc2c708409395aa 0x190c0cf811d18e6 0x23ac42c80931552))) (q (q (w 0x24e1708b5111c6 0x89c0dd800f0279 0xdac2f487570aa2 0x254c049823f067a) (w 0x1e4c3cb8aa901ce 0xb8447588ef0b8e 0x2e44fd864316a2 0x67c4cd808b126e)) (q (w 0x22e01c89cf0106 0x8940dd800f1485 0x27dc52687570436 0x1e4c0db81ff163a) (w 0x67c3218b5111d6 0x22a049c361051e 0x37c09840b9856e 0x26fc2aa80eb01de)))) (q (q (q (w 0x190c1878b9d1c22 0x23c073c8d70ee6 0x23b43e68c670b32 0x27ec0498b5105c2) (w 0x2b0c49b89cf0172 0x20c05d80390116 0xaac045409391ae 0x38440758af6823b)) (q (w 0x15e321830f00ae 0x31cc1e1846307f1 0x190c0cf800f00ae 0x23b43e688eb10b2) (w 0x1f0c41940eb96a2 0x2a6c5f9813b0696 0x48638c83c30b5a 0x16640da88350eb1))) (q (q (w 0x31cc18780e71c22 0x4744a980eb0242 0x23b45578ad50f9a 0x2d4417088e511c6) (w 0x273c147819f0c86 0x22c561893706c2 0x235c04180bb0072 0x24fc01b40938126)) (q (w 0x13bc4ee83bd1076 0x1d6408f8111096e 0x238c08185af15aa 0x27ec5a882e10126) (w 0x22c56189370172 0x20c05d8039139e 0x221a01cc8d70d06 0xb04096891900fe))))) (q (q (q (q (w 0x9c4a9831f070a 0x239455780dd160a 0x1dcc38e88ed0f9a 0x75a041c8d705c2) (w 0x1ae448c8989029a 0x964470875513ca 0x1dcc38e88eb10b2 0x31cc2d6808b91ae)) (q (w 0x2ebc6c184a30106 0x25b40cf868305c2 0x19244d689370072 0x192c3188259042e) (w 0x24944ee408391ae 0x2a6c04587530b52 0x26b449b803912da 0x128c32586310c92))) (q (q (w 0x22e46b86831b06 0x135c0598059137d 0x17b448c8e57001e 0xb0409685e30be2) (w 0x9c4a9831f070a 0x22c63980dd160a 0x1a0c3b98d830946 0x24dc01c896d033e)) (q (w 0x85c0188649135a 0x1f344728aaf04b2 0x192c318871d11da 0x22e04189cf11ae) (w 0x24e2d083ef0ea9 0x2ec4658859d0161 0x22c4f4809318e6 0x2a2c54f8217033e)))) (q (q (q (w 0x22e318871d11ca 0x17c42f6814b12b9 0xc8421583850e72 0x16ac25180d713ba) (w 0x254c3b98d830b32 0xd245bf89e90eb2 0x20c4e7808b17c6 0x1a0c38e88e31452)) (q (w 0xd4318803912da 0x20e46b82590062 0x168c6398cb11309 0x22e54d8759033e) (w 0x31cc18186db1cc9 0x2a6c4c2826d1a5e 0x1c744718a9f1452 0x85c0418333069a))) (q (q (w 0x25b4305819f0db2 0x20e46b86310072 0x27744f483e11075 0x2ebc2d58be3139e) (w 0xe44b688d70d06 0x20ec23b85ea8127 0x321c48c40b3893e 0x11342f985110a0a)) (q (w 0x273c06b8da1085e 0xe44b685990b4e 0x235c24f803313ba 0x12dc6d089ce8173) (w 0x38c2a28543082a 0xd2463985671c22 0x1dcc05c8c670eb2 0x21fc01c896d033e)))))) (q (q (q (q (q (w 0x19244d6871d11ca 0x235c22e89dd0c62 0x67c5f181608173 0xe44b68bb10177) (w 0x18c438e845d153e 0x27a42ce80b913d2 0x27da05cc9dd0172 0xd1c3ab80d78d76)) (q (w 0x3b4160813081cf 0x159c4a98e1101d2 0x16a40738c73160a 0x2abc01c896d033e) (w 0x1c7447687cd11ca 0x192c49b8649135a 0x40c4ee863111ae 0x3a604180b9006e))) (q (q (w 0xe4c23386691821 0x384407185450a86 0x1d5411680e38ace 0x239443f819f18ce) (w 0x40c4ee86310e3a 0x3a404180b9006e 0x2e44708d508173 0x3542074c03912da)) (q (w 0x2cc63989e91962 0x291c01b845d0126 0x1344728a8b033e 0x1c7405c80e70d06) (w 0x25b431888d70106 0x20e07485990072 0xd0413683030db5 0x2492049c739130a)))) (q (q (q (w 0x40c0498c730d72 0x39c54f819f0106 0x25b4318871d0172 0x2382041c9f70072) (w 0x3342049c96d1d42 0x261404989cf148e 0x235c0418acf0e72 0x22a059c0390d06)) (q (w 0x238c5458a291a2e 0x24dc5a8808b91ca 0x2614136834113d2 0x1c7a05cc03912da) (w 0x9b41a089e90116 0x22e01c896d130a 0x291c31283e107e1 0x2cc4d680b911ae))) (q (q (w 0x1ce44c28093139e 0x235c0418acf0072 0x22dc44d40938d06 0x96438484831c1a) (w 0x2b3c4f4809313ba 0x235c52386830106 0x235c0418aea8127 0x1c22059c093006e)) (q (w 0x26b424e804b0702 0xdc05989cf05c2 0x1a0c5238acf0126 0x2ea025c08311ae) (w 0x2a7c44e8bb1193e 0x24e2ce855b11da 0x2ce01c896d0e3e 0x27742e387390115))))) (q (q (q (q (w 0x254382408b8166 0x1a0c04589e90ee6 0xd3a04ac08311ae 0x51c3b986f70946) (w 0x16a40768c728167 0x93c4df89dd1a8a 0x155412e87451c9e 0xd1c05985f90e1e)) (q (w 0x1d543ab89850b32 0x23945348a8b144e 0x1a9c081819f0d06 0x1c7c0a388d70ee6) (w 0x25b4041804b012a 0x2fac4a9404b8072 0x27745138d508107 0xe44b6871f0126))) (q (q (w 0x12c4f480950d4e 0xfe41c383fa8097 0x64c6ad86430362 0x1e143f3878110ca) (w 0x288c4d64093963a 0xa74138826f0126 0x44c69789cf06d6 0x1b646398aa91aaa)) (q (w 0x27a4305819f11ae 0x166475a8a9b0116 0x28a4475885915b2 0x1c7c477879711c6) (w 0xe44b6804b1336 0xe475a875701ae 0x1e5c6da408b8096 0x266c38f808b11de)))) (q (q (q (w 0x22e02580391d6a 0x3ad404585e90e3d 0x12e025899b0072 0x1954045c06712a5) (w 0x24e46b804b13f6 0x25b451d8c05139d 0x215c4df86470072 0x235c024895305fe)) (q (w 0x246204ac04b13f6 0x24c4f480950f72 0x27ec01c896d0682 0x235a049c8d70096) (w 0x25602589fb0f72 0x23ec588847d1335 0x246402d8d4510da 0x254c4ee8561012a))) (q (q (w 0x215c02489bf0e72 0x27ec049898511ae 0x10d422940958096 0x226c436887719b2) (w 0x191c01c896d1c1a 0x218446b804b13f6 0x27ec045891913d2 0x2ada045c8d70096)) (q (w 0x2144cd40b38a46 0xe44b68ab7059e 0x2cc4df82c912a6 0x3d1c46b804b13f6) (w 0x25404580b3092a 0x1c142418093130a 0x12c4fd86470d06 0x2182042c73d11ae))))))))) (q (q (q (q (q (q (q (q (w 0xb2454889851bbe 0x1dbc4cd896d05a2 0x2143b689e90072 0x22e02589fb11ae) (w 0x22c038806705a5 0x27ec042876f0072 0x27a419788d70096 0x2143b7876d1336)) (q (w 0x27ec01c896d11ae 0x1a9c57140858096 0x22e01c896d010a 0x266c3b780b30909) (w 0x12c4fd88d70116 0x15b44fd40938072 0x10d44e740958096 0x25442b8c1f13d2))) (q (q (w 0x191c01c896d10ee 0x12c4fd88d70ede 0x307c24089be812b 0x16a41a389cf18e6) (w 0x23ec3aa87571afa 0x254c0498919012a 0x22c4cd82c30ede 0x27ec323819f13ba)) (q (w 0x291c08186a70096 0xe44b688d7010a 0x307c31f89848127 0xb0c3b7855d1522) (w 0xe40428a470c8e 0x12c4fd885713d2 0x24c038848511ae 0x12c4fd808b1336)))) (q (q (q (w 0x393c06f40398072 0x27dc3de8d4a8097 0x3b401e827b00be 0x35242588d45142e) (w 0x2a2c5348a0b13ba 0xe44e4871b11ca 0x17dc2888eb8807b 0x1c6c47588af049e)) (q (w 0x29401e80391392 0x261415a8254810b 0x11d438381d70d4e 0x2dc042802504ba) (w 0xe434182dd007a 0x29446b87730e32 0x2d0c383403d829a 0x16dc2da803704b2))) (q (q (w 0x1c6401c8683016e 0x2162cc88d70ee6 0x43423380e318e5 0x1d6463386cd0a82) (w 0x15840cf88430eaa 0x238c38e408b8962 0x166404289dd0116 0xb2c731403d807a)) (q (w 0xf601c803d010b 0x9c01b81270179 0x64383825d04b2 0x128c252849f0cc2) (w 0x393a00cc51d0ee6 0x1a9c00c85fd0fa6 0x147438c82cb0eaa 0x5342cc803d137e))))) (q (q (q (q (w 0x1a0c46b80390ee6 0xbc411c83848033 0x1984708870708ea 0x272438c88d70d06) (w 0x9742aa82cb0072 0x6416e804b01be 0x1dcc0a6803d137e 0xe4759401991ae)) (q (w 0x7fc6ec403d8666 0x297c7088ba5039e 0x26144e487230682 0x235c25184a5062a) (w 0x7642e38039033e 0x6448c82f104ca 0x17e42aa8e108097 0x254c4b6804b02ba))) (q (q (w 0xe1415f82f10566 0x1dcc01c8683007a 0x31ca01ec8d704be 0x25b44a98347061e) (w 0x15543a282b3057e 0x1d5c4e7810f0be6 0x2a2c2d48d7d0b56 0x23943aa89dd135a)) (q (w 0x1c7435380b70cae 0x1a0c0ae8ec30e1e 0x1dcc38c8039033e 0x27d2049c8d704be) (w 0x159c5f440958072 0x45463f87b50167 0x1ad46b18b3d15a2 0x22bc5d689f71796)))) (q (q (q (w 0x85c47288eb1516 0x7c44a989c90e46 0x9c15f89ad006e 0x24c25184a5093e) (w 0x25401c8a0b033e 0x52c0a388d70b8e 0x129471c403d807a 0x31cc02b808e8127)) (q (w 0x1d5c5ae811512da 0x11d435382170eaa 0x1dcc0cf86830e0e 0x2eb447687cd11ae) (w 0x22bc01c8a0b012a 0x6448c871d11d6 0x3740818a3680af 0x128c24f8027006e))) (q (q (w 0x9d425f408f83fe 0x4547ab87b5106a 0x1d543ab8ad10c26 0x62404787050d4e) (w 0x385c0dd81550316 0x15c11e825d04b2 0x1a0c1f4800f0cc2 0x171c38c8361033e)) (q (w 0x6448c88d70ee6 0x2eb43c988e5126e 0x23ac4578a0b012a 0x15e01c8e630e3a) (w 0x2172047ce4f1b39 0x35144e789dd0a1a 0x9c02c8ac5095e 0x235c04789bf01ba)))))) (q (q (q (q (q (w 0x31cc35b89f680b3 0x1c1205cc095033e 0x2ee4ee86a7016e 0x1a0c08a85ab0eae) (w 0x22c05d40bd8e32 0x16405c80bd0eaa 0x1c64341808f137e 0x24dc00c89190ee6)) (q (w 0x238c5d688e514d2 0x23ac4578a0b012a 0x129401c8e630e3a 0x235c01e8057135a) (w 0x159c653883480b3 0x277405e81890172 0x1d543ab861516ba 0x1f4c38786a7016e))) (q (q (w 0x26b4252805904ba 0x2a2c4578bad00ae 0x398c38e88e511d6 0x282c341803d126e) (w 0x1c641b080950072 0x24a01ec8d70ee6 0x25b202cc77304be 0xe144a982b30096)) (q (w 0x1a0c76185e3057e 0x1a9c02b88d70ee6 0x26b43ac83330eaa 0x15c12f803d0b32) (w 0x2292025c8d7135a 0x14642fe8e9f0296 0x277404589bf1c9e 0x1c143e98259016e)))) (q (q (q (w 0x1c643aa86a71d86 0x6400a803d0b32 0x57402c871d11c6 0xe43b9804b094a) (w 0x2cea00cc68311ae 0x27a401ec0391d62 0xa44440404b8032 0x32c4429883504ee)) (q (w 0x168c1128c7f0f1a 0x2f2c5968d63167a 0x22bc6fe89f70d1a 0x67c47288eb1516) (w 0xd8404a80391416 0x1c6c1f4801913d2 0x15c01c808480af 0x1eac2b886d080af))) (q (q (w 0x67c46b86d918e6 0x186c1c7867e810b 0x246404282250442 0x358c2ce85a300ae) (w 0x22bc44e8dfd1796 0x239447588ed0f5a 0x12c4fb8eb10e3e 0x25401c8a0b07d2)) (q (w 0x642025c01913d2 0xf0463f8c3d1962 0x2f2c6b18bc9044a 0x298c7588b2d167a) (w 0x25401c8a0b033e 0x22bc47287ad1516 0x27dc346871b11d6 0x3c9400c89e9135a))))) (q (q (q (q (w 0x1ba200cc0950096 0x11f44f4404b8072 0x2161618e6e80af 0x2e6c60f8509009a) (w 0x167c4ee89cf059e 0x1dbc01c86830b3a 0x15c00c89fb11ae 0x15a045c01913f6)) (q (w 0x22c07a89dd0b3a 0x6600c89fb0072 0x25402bcbcb13ed 0x2c4200cc0190117) (w 0x9fc1408cff01de 0x33c08587150976 0x644cd8307033e 0x21ec4558aaf1516))) (q (q (w 0xf1c50586171162 0xfa468d8937012a 0x1db475040938072 0x15c458840b791ae) (w 0x27dc11f8c6f052a 0x215408481bb08c2 0x67c46b86d9001e 0x22ac54580191336)) (q (w 0x1fd4458885b0f9a 0xf1c50586171166 0xfa468d8937012a 0xe404986890072) (w 0x216c6b282948127 0x2cf46b188b1067e 0x24644fb803d078e 0x346c04981890096)))) (q (q (q (w 0xe446b86d9126e 0x2541f480191336 0xac44a9403d8576 0x34fa01ec03d0127) (w 0xf400c80b99d6a 0x146c026872c8177 0x1d644f480b71a16 0xe407a868315ba)) (q (w 0x277475a80191336 0x6401e896d0176 0x392c539829c807b 0x142450589370316) (w 0xf44e7803901ea 0x25b44568819012a 0xfa402380191d6a 0xe407a803d139e))) (q (q (w 0x2f609c8af68177 0x3014067c04d1a15 0xaec15889a881af 0x1a0c46b80d701bf) (w 0x1b2a071c03901ea 0x1d5c41f86bf1b6a 0x38c4b68eb50176 0x266c04a8dfd033e)) (q (w 0x3d406b89e90032 0x235c01e89cf0072 0x158449840bb8d06 0x246473789bf00b6) (w 0xfa400c899b0072 0x2ec4ee803d139e 0x35e15e82b112a6 0x24a071c59d0b9d))))))) (q (q (q (q (q (q (w 0x143c4df8919152a 0x644cd85090a2e 0x2ec4ee803d139e 0x23fc44e80e281cf) (w 0x266c2ad81391622 0x254c05d89dd0032 0xe5c3d440e38562 0x115465140e99bae)) (q (w 0x305a075c0230946 0x3be013825303ba 0x13c0fd87cb0155 0x31cc5ca833f025e) (w 0x85c07780dd0b16 0xdc007873b1596 0x16642dc82a5126e 0xaec039809f0546))) (q (q (w 0x3ac1dd86fb01d2 0x246407189e90eda 0xe40cf88d70e7a 0xfa406b80bb012a) (w 0xac44a9803d139e 0x2ae00c899b01ce 0x2ac62d86df1429 0xfa401c80e701ae)) (q (w 0x3c4201ec03d139e 0xf601e80190072 0x1bc2055c33f1d09 0xe401e89fb1392) (w 0x1ed404540bb87d2 0xc2c3a285670ae2 0x2ec26e819f18e6 0x22bc53188e51516)))) (q (q (q (w 0xe44e48a0b11d6 0xf44fd8aad07d2 0x22e04a80191336 0x1c6c045833f1d65) (w 0x27ec4e480191336 0xf61f48039007a 0x38ea045c5bb19e5 0x159c43040bb8b72)) (q (w 0x358c606830b0e8a 0x27dc38f88e51516 0x35e00c899b012a 0x1fdc232857f0c35) (w 0x35c58e8c7318fe 0x358c5e58b75067e 0x67c4fb8eb10d1a 0x23943d680391416))) (q (q (w 0x1c7c55688eb115e 0x35e04a80191336 0x104a06ec33f17c1 0x1294292870f0392) (w 0xac44b640e38ca6 0x27a454a8add12a6 0x235c34180e301cf 0x2774052803d135a)) (q (w 0x27ec01c84c101ea 0x273c00c899b01ae 0x38c3b680e681c7 0x3d44ee88d7139e) (w 0x35c4fd80390982 0x2fa071c0191336 0x2a542ce89530562 0x130407a89dd13d2))))) (q (q (q (q (w 0x27ec00c899b0072 0x19b436b40e781ae 0x2bc438787050392 0x144c073876d094a) (w 0x194c01c868301c6 0x26b446b80d713f6 0x2a92071c0a5007a 0x235c01e89ad0a3e)) (q (w 0x15a01ec0d713f6 0xf404a89cf016e 0x35c4fd80e3137e 0x31cc158808280af) (w 0x319c05f80dd1bfa 0xe40cf88991516 0x266c04a80d713f6 0x37c05f40838032))) (q (q (w 0x20c2e7855b13ba 0x27ec4f480190072 0x1d9470e403981ae 0x25b439c898504da) (w 0x15c01c859d13ba 0x27a400c899b0272 0x38c4df803d0eda 0x37c06b89fb11ae)) (q (w 0x4e401c859d13ba 0x26fc01e876d13d2 0x27ec00c899b01c6 0x246200cc8d701ae) (w 0x35c4fd80190096 0x3c455822a8033 0x2b943388cf48073 0x1e8201ec55b096e)))) (q (q (q (w 0x3c42025c8fb17c6 0x158451740578562 0x25627a83e48107 0x393c2f9844f09a9) (w 0x159c3d140b7804e 0x37639b8eda81af 0x37e19d87fd1449 0x254c4cd89fd1d8a)) (q (w 0x99406f40e39146 0x3cbc06e80e281bf 0x2a2460c82bd05a2 0x254a06ec50f014a) (w 0x143c39b8edb01be 0xaf44fe896d1336 0x344c3ab40e39e5e 0xa3c70f89f501cf))) (q (q (w 0x3a415e896c81d3 0x37416780e30c9e 0x3be2cc839881d3 0x20643cd87370145) (w 0x3bc27e80731652 0xcec4a989f90a1e 0x266c07482bb12da 0xb3c06e80e30c9e)) (q (w 0x3a743998f328147 0x374051876301c7 0x37544a040a38592 0x206c3a38793136e) (w 0x370a06ec29d053e 0x3744bb831b1126 0x269414f8f0081d3 0x37475d40ef92c2)))))) (q (q (q (q (q (w 0xa7c6e140dd81d2 0x27e406e89091246 0x60410a868301de 0x261470f81e30e76) (w 0x3a4c72b812503c2 0x2426c82890516 0x393c52583b500e6 0x15542bc85d90b0e)) (q (w 0x1d8c36a82c30146 0x36dc1638afb0562 0x68c6d740098a1e 0xed41458e93089e) (w 0xf84004845919e2 0x2628787271b6e 0x37622c86af19e1 0x9b44cd8c9d1981))) (q (q (w 0x25b44c28e1f103a 0x1cdc161805681d3 0x2406e855501d2 0x143c16180a30562) (w 0xac472a40098ec6 0x13fc2dd85d919e2 0x143c05180091c5a 0x13d41da84d88013)) (q (w 0x13fc2dd80579caa 0x78a06ec50f1c5a 0x1364749828b1e86 0x37460a83df0c42) (w 0x161c72785890cbe 0x307c1db82b1058e 0x26051850f0012 0x1a0c1bb8dc112a5)))) (q (q (q (w 0x261439d81df0d02 0x20a4525803704a2 0x381c16984291dc2 0xf7c2c38e4f0b12) (w 0x231c32783e10c3a 0x28c7378d0b09aa 0x13c2878c1f0012 0x3be67f828281d3)) (q (w 0x1cdc084cc970ea9 0x44e2cc8f2f021f 0x8c012864f016e 0x28c0748c150d5e) (w 0x2de2878c1f0012 0x6f2074c50f197d 0x390c1f08ccd09f2 0xadc15d808b0cbe))) (q (q (w 0x307c05180e9016e 0x381c73d40b78a1e 0x71432f411d9bd2 0x13fc60f82bb054a) (w 0x48605b8e2d0a1e 0x48406e8e550a51 0x2dc71684ff0b76 0xd9a05bc0a30a1e)) (q (w 0xbcc19b82811566 0x1cdc4c282671336 0x24dc35489f90496 0xaec4a989fd1336) (w 0x16ec72a87271b62 0x143c71684ff0b72 0x13c05b87630ee2 0x376051800919e2))))) (q (q (q (q (w 0x381c77081131495 0x28c00483b50046 0x116406e839719e2 0xaec5a28f528227) (w 0x27cc2cc8ca10226 0x381c7708a4b0df6 0x3741cb83b50046 0x1dc4051845919e2)) (q (w 0x136206ec009016e 0x292c6eb87b1196e 0x3742ec85870b16 0x28c2878009016e) (w 0x2de0ef86808013 0x1c2206ec55b0469 0x2ffa089c2331c62 0x1bcc3144121878e))) (q (q (w 0x29741ec8411054a 0x1eac5268390824b 0xbfc74a413d95e6 0x4f409a8c5082bb) (w 0x4d644d859d048a 0x1b745c588fb1bcd 0x5862cf8d750b9e 0x13620c4ca8b1a91)) (q (w 0x1e450f419197ba 0x1db46b6407d80fa 0x68e1d48984833f 0x6c625185871945) (w 0x375c27f812700ad 0x2e1c04240578a12 0x29ac63e40858a12 0x2d605a86fa8367)))) (q (q (q (w 0x6de13080250c01 0x320ddc3bd081d 0xf9c654400d9c6e 0x6f65a4839f0b9a) (w 0x25b20e2c7711849 0x266c35682b115c6 0x7264fc89f50586 0x24644b68ea7139d)) (q (w 0x3d820ebc877119e 0xb0c15880ff81fe 0x7660e482c91592 0x25a47b1862d0535) (w 0x273c55480b91cc2 0x34fc4f341dd937e 0x266c0ee8ee713b2 0x2b24161864d0562))) (q (q (w 0x1acc35381c90592 0x325c39a81d90d62 0x325a0e4c9f903b2 0x14ac0de41d98e6a) (w 0x297409380a0837b 0xbe470840a1970a 0x77e3258dac83bb 0x1acc06585390eb5)) (q (w 0x3b5479d81590052 0x39413c82db035a 0x2e3c0ab81711622 0x2c743f287ff0f9e) (w 0xbfc140803b0f4e 0x101c13381f9155e 0x22a40728a25088e 0x2a2c5888823066e)))))))) (q (q (q (q (w 0x1a4c332801883c3 0x7e40f1c7a71182 0x394512844704ce 0x2c4441183371152) (w 0x7860f086d91516 0xb3c33e42039336 0x80c55782ff04ce 0x373c4ee4215937e)) (q (w 0x2a2c17f89e914ca 0x7e41a08c30842f 0x64332899b0c22 0x1b640f0882304ce) (w 0x37ec2238beb042e 0x27a454582ff0e8a 0x7d40ab877e83f3 0xd040288219080e))) (q (q (w 0x249c48289391266 0x99c1408a511046 0x15a0facaaf05fe 0x233c5448e6901d2) (w 0x146c64582b7059e 0x1a2c0ac82230ebe 0x10cc2b287fb0e92 0x13c5458cff0f0e)) (q (w 0xa0401d80e102da 0x8644fa40e9955e 0xd040748406842f 0x277410b896d1776) (w 0xa040278c8b03ea 0xadc16682cf14a2 0x208c55782ff04ce 0x7e410a88570a36)))) (w 0x80c5c081e11336 0x1d3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980582641),(3,981886984288174235),(4,9187559536327413899464),(6,7932973739093930516628),(9,113945723106197227126054953),(12,15704498285),(13,123156577083445),(15,224855228514332),(21,13503521126143666995231),(23,222656339492894),(28,566248469918857942277558134339094362529817),(30,2535576055790125327142042586505266),(34,126033542186047456325828627),(35,9187446939738652983465),(36,1121528813870391477),(37,126941823245512879752273973),(38,129758010237125),(43,616559127186155482906608713880),(44,8892393616748611903657),(49,959373384130699413),(50,873797844385112213),(51,1121528813870030973),(55,616566985277810478990073602173),(56,1121524965579645097),(62,26297014565956549695709207),(65,841837009003611811611706408985),(66,616566985277810486687594717336),(67,132506654990537),(68,131945355190313),(69,1013428677844066463),(70,873787398823288983),(71,77380144799411771429953708),(72,968380583385440407),(73,16711606324),(74,569514685130579025731924459671),(76,7158160948402228273300),(77,1139547609352544425),(78,1040449724912836771),(80,69823399142073763710132376),(81,9187559536327413792921),(84,1315105519970877477),(85,175926223011871),(88,737338),(89,1711436583984865309),(90,616563660731806546457431056533),(91,8781713157803979694253),(92,105565330825303),(93,1013428127954231497),(94,84628386370172851560062996),(95,1053968769528283230),(102,9335137992517187444937),(103,9187541526327622066389),(104,873801142920011931),(105,114852565031346691736248350),(106,14631485550),(107,14610384307464784412716),(108,4464594007626648838185),(109,1396163717200535577),(110,14020088499305101828141),(111,65289926922151001953067061),(113,5192923331459193788578063655010457),(115,16106971198),(116,1878137942200246325),(117,633898146196754205558101770392),(119,6247170344759917472093255894204434),(121,105563922063512),(122,136904634491092),(123,38884584360810371480023452128301883444),(125,633897843965326329546490314909),(127,117660630564974),(128,15906611389),(130,1396146124410331167),(132,16108044382),(133,1540282755446284355),(135,16107659358),(137,4888650045273936100141338100850856),(139,9335137998564702724284),(141,100616455331999),(142,65289927250953363277414549),(143,188022327492639),(144,103366958029716177233043481),(146,42706337999778904134067996360988614792),(152,10330861268555635359764),(154,69786640236723547433462634843256201241),(157,1116927346164015145),(158,1751959085026648110),(168,108208048302449043547422823),(172,1342130966160039973),(173,1008908583192756275),(174,93091900179183281451212825),(176,7139717699651459352495542168625177),(177,123710025162926),(178,9298167940976811278509),(185,8892344074954492879025),(186,8560068465856640999560),(191,8818354411384903893155),(194,1396172513293557801),(196,1878069770197835836),(198,13208364209916567019555),(200,8154433775210545561748),(202,4543799557152783136232113650966548),(203,72542633564371649588830312),(205,77380144655277889911382176),(206,8892375605648435757214),(207,136905372737737),(209,131953878958133),(213,1071983718196240535),(215,37782326356630940173090857),(216,5192893613643810487965164768559256),(217,103064763405242575658229785),(218,1387159816480661533),(219,4827797864399374831678445520765096),(220,6166585413867124914234221310279688),(221,8560262138234817019975),(222,3925396717716578232043470572789111282872279125),(225,75264487753124319992651945),(226,1121523315909402817),(228,9298280541412453327029),(229,1049465171914481850),(231,4464580473187864035348),(235,15533140412442168459349),(236,16107921519),(237,788225053687054499),(238,4612231011163078926395),(239,77380144857966264375058601),(241,4612190481514137747484),(242,1058459173606678686),(243,8892389116999288594608),(245,596755109167353903600436232380),(246,1121528813467664553),(247,1711473423597674588),(253,1891580567334928437),(268,1878057675569782834),(271,4464621033075992494160),(279,127558852419759),(281,127558852403371),(283,9445818463007429484711),(285,1035930181091246174),(288,13577312602188096593961),(289,34155032438498081972142108),(291,111225344864161332294164521),(292,11806479219254303899693),(298,12214714427),(305,7584014415),(322,562985691240636436),(330,446469076701820559730231677749914520240153),(339,6896588785367528708635392838639698),(362,614082641869839596455638401188),(372,6369374840931900075437192479227932),(378,1769956439361036347),(379,53332421386299),(382,841869957139629289039084060778),(395,1121524965176991913),(396,119861130461267),(397,9298023806544864845878),(402,1139543211641413805),(403,139101912703165),(408,1135019818925662388),(423,77378779596215884910428319),(428,1053968771675185248),(429,131957302050973),(430,11584848046354197815322),(431,15385080012813586153546),(439,131957100691518),(440,767592345487607844760214749246),(441,9335137999663073337517),(442,5192893617573409751573961408782527),(446,12483739758),(449,50033618067511),(453,563000534916046884),(462,1040442578087477443),(465,131407411994782),(467,15385147569005946118168),(468,131952670105653),(469,8560329694428586860680),(473,995405482033348757),(479,1531274456948449348),(482,886399224120123071630772985897),(484,1711436585058926669),(486,14021056788617881100317),(487,465523227511552005697920345700783280603160),(488,446504633550722663928597685292693794922521),(494,8855491125801930940616),(501,102762347536947974739910709),(502,767592344675951105515920867415),(506,6912958543),(507,1711436585058607149),(515,11585118262331840045098),(523,15348663965047520190519),(524,12886425694),(528,940872211925049781172407099436),(538,12618009845614806229017),(539,1004422027338637506),(542,34156139382775537094877263),(548,614088083216772623535688581270),(549,105564391481393),(556,1121517267924459716),(559,113945870621598073844572224),(567,50033618067515),(568,72543851184606650820034760),(572,127558852665547),(576,1711436583582212125),(580,475419754582204825652270268475),(581,12618257546893115187255),(583,990910129816936596),(584,2072666),(588,70126220865768382243831944),(589,1044962122109927615),(592,68010047306142167665787016),(596,348489025131001453791300041988100272095381),(601,31132976175410885589000222),(602,1008923978503028819),(606,218259165700130),(613,9335115474518916210876),(614,954868686601961556),(616,11474154070013546741802),(623,563016479713960013),(624,1053968769125048378),(625,8634085149369223168093),(626,12214583355),(630,1121523865665315009),(634,878301993499820183),(640,8523409194030191943830),(645,8265096208206829166646),(662,58830785093723),(663,42540326499454122751438858546780045464),(665,1040424983753687203),(675,4868357730335843326791920290250802),(676,57491017589530227767376192838092308498),(677,4612100382582012002340),(678,131957100691679),(679,8265105231898758324310),(684,7017946483097062294205434597572642),(686,1121528812662235329),(692,16979337311),(697,4464526443738176921625),(699,29017651170518961221894172),(701,4611978784842451427350),(704,131404525945014),(710,139103322218668),(713,139103053717676),(722,1040449725718405215),(737,77380144799411771899830473),(740,1013431976378949785),(741,36573585139585928441348156),(744,12986944728738600452127),(749,7708211955759178689984393063948379),(752,1121523865665396945),(754,72846451614928575923609761),(756,1697925783357997085),(768,8781713157804114108586),(772,136904701567177),(774,1053954476615459010),(776,4132561623149539852316),(783,864793395117137981),(800,89464679944441726964629529),(802,77380144848956864553558189),(813,72544367774506058138288291),(830,11363878943281715257394),(835,111225344864161332294426697),(840,37783101295548810526064685),(843,119855156797525),(847,138554573168874),(848,37783101322573159686963280),(849,1040435979809480854),(852,72544183289037726044979325),(859,13208350699117684842537),(866,132507192090782),(870,12765570287955625025562),(873,119859653820513),(874,1013428677709832349),(880,71335294173754012357468323),(882,4612100382582012002324),(892,113262651236539),(893,75264118741675603815604374),(895,1697925786579460155),(896,76473450484245342916714665),(897,119695093623116431500918814),(904,5192891137763731926216213077229725),(907,237501088940082),(914,1053968770064572488),(917,479136183784248833237107495046275626401817),(933,105565330874459),(942,16039788606),(944,841863306866732484308530364469),(946,794832768786544471132699287602),(954,14020390286112150356027),(960,213859441066002),(961,216058464321554),(962,216059135492124),(963,218257487577106),(964,544970193487962153),(965,220457182003228),(966,224855362748446),(967,633900564638689238027324522648),(968,23690420328),(969,3481897),(970,990910129817362633),(971,3547457),(972,240188780772717484930513690649),(973,7584178238),(974,3252489),(975,27203708975719462916685852),(977,217708402933788),(979,222656205258780),(981,213860246470686),(982,3416427),(983,217708537167902),(984,810733705035440277),(985,6490925734386287186057427394478139),(986,29017724957496355705962526),(987,13208377722364784074790),(988,1121528813870391449),(989,3219733),(990,3252501),(991,633893310382795284248077254808),(994,29017208394613598349262876),(995,2547993),(996,120960776314901),(997,3449113),(998,3514649),(1000,3219739),(1001,77380144857966262831554733),(1003,14362075227),(1006,233103042428978),(1007,227055728476210),(1008,128656686538949),(1013,3252519),(1016,3449129),(1017,1711436584052072507),(1020,963886880704323638),(1024,131957100642518),(1027,231453774987314),(1029,8781695141206379839646),(1030,3449141),(1032,8892402623947866644649),(1033,3547445),(1034,2398346977999168340010),(1036,3449143),(1039,1053968771003957334),(1040,3383611),(1041,3416379),(1042,8264825944947636494359),(1043,227054990303311),(1046,22971952030670855738851356),(1047,309507981736482249234144673822),(1050,23576414949485369715179550),(1052,1860040527677186101),(1056,15532572889063621042201),(1057,3383643),(1059,9445737374571684036767),(1061,544987237797503046),(1062,1085496718316200105),(1063,990909029500231833),(1064,3252551),(1067,1121528813870391509),(1068,3481929),(1071,3219787),(1072,1531994),(1077,92365486776373),(1078,3449173),(1081,89464680084053315413131272),(1083,3449175),(1084,12544470567849095217205),(1087,3416411),(1088,229254751731762),(1090,3514715),(1092,23576414872910430543773720),(1093,633893310309008307953238999189),(1096,114857250887196314448920600),(1102,3514721),(1103,3219821),(1104,27506272499032546718703641),(1107,11437373184502000967718),(1108,11585118262331840045082),(1110,3449191),(1111,3481959),(1114,1121528813467656393),(1117,3481963),(1119,53332421337143),(1122,3187055),(1123,118761551593629),(1124,33854018603831621241389086),(1127,14631485535),(1128,3481969),(1129,1121528813870284981),(1130,123159933067357),(1132,136350717059177),(1133,69823399142077063520346248),(1135,16108011614),(1136,6308716599),(1140,105565600006238),(1144,13355951675504417628234),(1145,846820507485345317393741307986),(1147,68727597793340),(1148,105565330849851),(1153,1531362417878671380),(1159,871582331471207830981475794968),(1162,1080990367292538974),(1182,4612231016111619711035),(1183,1071983718196240559),(1186,75264487744100076361269428),(1197,58830785093719),(1201,114856217869528184902123612),(1216,1071984270166909123),(1222,2072634),(1223,5679629346613442856212455095451668),(1227,767590531287221683572158758999),(1236,123160000626856),(1242,1139534415280119956),(1245,990910129817329860),(1251,7261682063566814304858785549402167),(1252,126457259958377),(1253,539806541301287664922389037141),(1261,131957100331073),(1263,131957100380346),(1265,1044962121640239302),(1272,123159665131702),(1280,131957100691567),(1281,1121524964774281385),(1282,136901412855902),(1283,4464580490232441970761),(1284,8560329704325131124887),(1285,15705358435),(1287,114855848934646710711058518),(1288,136355549855849),(1289,206716307120231),(1290,972895730301067417),(1291,544992736093814834),(1292,3121461),(1293,563016481123401820),(1294,215509513912350),(1295,2877989338365145890834),(1296,31132717844420014532444178),(1297,1040455223880638665),(1298,1711436585125814325),(1299,7382458423),(1300,3383607),(1301,3088695),(1302,4464575970687882510377),(1304,210472778704296257388619669522),(1306,1396146124410445846),(1307,2878034374362090684444),(1310,9187491980684071403680),(1311,38219645809705563672320320990932893758),(1312,119997325042002838795247657),(1314,633901773564549390001686151337),(1315,132507192058014),(1316,1044962120968954014),(1318,213862461562910),(1319,4464607518978239905862),(1321,968391031363518614),(1322,179775386009630),(1324,76473450488745644479127733),(1325,113945095750247391571550233),(1326,1040449725718405270),(1328,113945095781774238230585369),(1331,616566683673625954576391217304),(1332,3416405),(1334,981874339568910491),(1335,27808430166957159992410132),(1336,11806353092076055732249),(1338,193520556802079),(1339,3407993),(1340,52177918696913520918137652931048202258),(1342,7382507567),(1344,11437954221423309840439),(1345,6510305342),(1346,7583834159),(1347,1139547610493493401),(1348,1121523865665331393),(1349,3416445),(1350,3121529),(1351,68727597662268),(1352,123157383282747),(1353,990910679573176515),(1355,227054990278735),(1356,2804103279580172009500),(1357,647230),(1358,37783396411924394440900668),(1359,3449209),(1360,4612068860133802156057),(1361,990910679573176521),(1363,7584145470),(1365,139104396091548),(1366,6912745519),(1367,3416373),(1368,72846562344937564031951017),(1370,58829979639870),(1372,1873533183275270176),(1373,557140121178950016089791701152),(1374,1071984270166909129),(1375,633898146454999612642135916720),(1376,6510272574),(1377,1085498367583641769),(1379,72846082657525256110481568),(1382,1035941177416278213),(1383,72846488539946320928448670),(1385,1540292101295194191),(1386,3383639),(1387,1139547610426384585),(1390,53332152950839),(1391,14020390289410685100117),(1392,93700532715274958090461234),(1393,7382507575),(1394,37782916796577929981739082),(1395,53332152901687),(1396,1396242891365900343),(1397,1085495069049020623),(1398,28253823080),(1399,27918278760),(1401,6107439135),(1402,9445602263833278406807),(1403,10330505466592283009044),(1404,9445818460808339390639),(1405,131954818482281),(1407,1044962122244219081),(1408,544987237797502998),(1409,1878059874324602930),(1411,9335065933273479258269),(1412,1085495069048692899),(1413,32342123319906909152313362),(1415,11363577188362718978073),(1416,1711436584052072501),(1417,36573843380487764587225113),(1418,12618036868861838114889),(1419,9445602257235134111805),(1420,131956831166551),(1421,5192853994419858785923800360198169),(1422,213310356422684),(1424,1071983718397690025),(1425,129660651843928801602093075),(1426,1387141124380139545),(1427,1711473424000327788),(1428,1396149973036736534),(1429,767587509710524379051856379942),(1431,792349332072929272571292500016),(1433,8818593132952688189590),(1434,12544200348022960726045),(1435,31133049917338539635580953),(1436,1085498367583789254),(1437,7382769751),(1439,1044962120432017571),(1440,1071983718196240547),(1441,1957982),(1443,7584178270),(1445,8892393620595224207441),(1446,27808651550417786673471513),(1447,12617996332616565317657),(1448,206716306792489),(1449,3088727),(1450,12986944728738600329241),(1451,170980165738518),(1452,1008923976758190138),(1453,12987016787982040137801),(1454,108202919607636519910039593),(1455,11363577185613537116185),(1456,9187518998432739565704),(1457,34156102475776039628357682),(1458,13624737989),(1459,4612122919274463854624),(1461,7584145502),(1462,792319408096315425963318427708),(1463,12617996334815924117529),(1464,36573843403010711197589529),(1465,3468379744108913549337),(1466,7382507579),(1467,4464580490782197825604),(1468,1957950),(1469,25569468520),(1470,1071984270166532259),(1471,170427993727007),(1473,122060219670551),(1474,1040453574143418569),(1476,15705358430),(1478,1013428126947401881),(1479,1387141674538803236),(1480,1878059873988960291),(1482,1121517267924459668),(1483,102266796671027),(1484,7084401006900703273116),(1485,1153058409979502793),(1486,4612231011162609066013),(1487,633898146676441619514552549552),(1488,8633941019887496151101),(1489,923343489412317364),(1491,1297089473536073756),(1492,14965760055),(1493,12617964804669589348377),(1494,1612345848116297807),(1495,5838921759),(1496,1891580569482674205),(1497,8560329700476840362137),(1499,959378882359926933),(1500,105565330980923),(1501,1414163272303042586),(1502,3858494480456550634180848156528324769718059026),(1503,72846562326919315621159088),(1504,1878054926186668087),(1505,616566683636700941232385892488),(1507,36573843258876279050878996),(1508,7382769755),(1509,7181492318),(1510,64684615736876561764958290),(1511,1711436585126076507),(1512,1346600480524247074),(1513,841863306497923736609925775414),(1514,15533023303458694168679),(1515,1711436585461702716),(1516,1540282755714834502),(1517,188022595969094),(1519,11363757328498918924313),(1521,6510010399),(1523,3121273),(1525,1711436584387518493),(1528,132507057873052),(1530,77380144799411771899748512),(1532,8265105217603093667903),(1533,68010194893611054252171423),(1534,89464347903039054343864345),(1535,12617996332615760011289),(1536,990910679573160136),(1537,8523409194030192042191),(1539,72846082657517008967696537),(1540,123159933796447),(1541,1008923970718392411),(1542,12886425663),(1543,1540282755714834454),(1545,1085494518890553545),(1546,128106796474565),(1549,16711606336),(1550,1085496718383702182),(1551,1153058409375523029),(1552,51509836397080758508651464891606171666),(1553,1878054926186668085),(1555,626462949805720937454579925144),(1556,15033131070),(1557,27505866598602031528951835),(1559,2878034383708946268188),(1561,170428262178838),(1562,113262651236535),(1563,96718234826099056934559785),(1564,1765463286167887918),(1565,963870383198134326),(1566,1765463285496799278),(1567,13208350699117684908073),(1568,109962438058089),(1569,6004321182859828938082193601011720),(1570,1121528813870391512),(1571,1387141124380270633),(1572,7583703087),(1573,70126220942336723674374345),(1574,14056842373115293614154),(1577,100065961246871),(1578,594281344819634415148780257416),(1579,6912696367),(1580,1878059874593038386),(1582,968380584794800279),(1584,123153691680859),(1586,6308765755),(1587,770095),(1588,1121514519010205719),(1590,8376890206742089915327710081785874),(1592,11806425149670093660201),(1594,1085496718383702214),(1595,118788325313792732328960025),(1596,128658297061562),(1597,886435798184887008473612345384),(1600,1787985683558973458),(1601,89464347903039054343880729),(1602,10920972448372451778568),(1604,12482699315),(1606,1139534415078301844),(1609,1711436585461260333),(1610,1080992566315180096),(1611,16108044399),(1613,1153058409308414153),(1615,193520556802127),(1616,1040449724778659998),(1617,633893310309008307953239031960),(1618,7584047183),(1621,1139534415078531225),(1622,1053959967998795862),(1623,16108011631),(1624,1711436584387567645),(1625,1040449724912951449),(1630,131407344877727),(1632,15348663965047520157746),(1634,99517682000020),(1635,7583785007),(1636,1080992568462663776),(1638,633897843965326329546490314912),(1640,1085498367583903945),(1641,12953264182),(1642,123159329726664),(1644,12544222869319833788441),(1645,3615931167705336832038),(1646,4612231007314318417973),(1647,7583752239),(1649,4427168890484478487884139451902799893477351470),(1650,139101912670389),(1651,125737472686828178211528754),(1652,257522661627167870579594543126),(1653,138554371817629),(1654,959378882964062357),(1655,90069069184355891866329122),(1656,1013430876867567764),(1658,4612172461069388365874),(1660,8117540287063193460908),(1661,96718677764131257345040425),(1663,22972025781609006702493714),(1664,940940819941138015565172400156),(1666,75263823580189798806503448),(1670,215509514051643),(1671,1085496718316462281),(1673,16107036775),(1674,563016480049340469),(1675,170427993702447),(1676,3615976216347537866802),(1677,126457260343401),(1678,1531271707766693965),(1679,1531274456948449300),(1680,6510043167),(1681,28412966863741869063815193),(1682,1950088878576943126),(1683,1711436585461522509),(1685,1396146124410314777),(1686,1053968768722395188),(1687,170427993702431),(1688,136904231624890),(1692,3542180233401858375710),(1693,1540278906820091977),(1695,6107619390),(1697,14020088499304699224117),(1698,1531292598890307604),(1700,1711436583985127484),(1702,1387141674136035363),(1703,70126220906305177406480579),(1706,270367),(1707,1540284404982276118),(1711,188022595969046),(1712,8892402629997260054577),(1713,7181492286),(1715,968378385771577503),(1716,1540284404982276166),(1717,62129588363351),(1719,1008916274069856328),(1720,819750801170038951),(1721,72846304040963891955007624),(1723,1044962122109862046),(1724,9298113881829974696000),(1725,2629753),(1726,7382720599),(1727,130305551278274),(1728,12544348966810664149065),(1730,68010268698602297355395223),(1731,12986944728738130567197),(1733,4132561623149070090268),(1734,72846082657525255842046112),(1735,215508440195105),(1736,75263897367224374607118505),(1738,1013427025690697876),(1739,8302025743849005645983),(1740,1058473471284469929),(1741,132506654728361),(1742,77380144799411771899814089),(1743,4464580494081135386674),(1746,8892398125847408255189),(1747,846849518089071388343602315330),(1748,8560329705424709935302),(1752,8560329700476840427718),(1753,12483723315),(1754,1441211808504856621),(1755,8560329705424709935299),(1756,206716307120201),(1758,62129588150331),(1759,11585118260682169860122),(1761,1711436585125814331),(1762,37782141979267693317365785),(1763,111225787599531549473120301),(1764,77380144848956864553525421),(1766,1121519464799961147),(1768,12617996332616565383199),(1773,1540287703517159497),(1775,53332421386295),(1777,1585326998728319008),(1778,4612172460519297032262),(1779,1711436585126076501),(1780,878300893853974677),(1781,11363878943281715306549),(1782,963883583378350243),(1783,1396146124611698710),(1784,959370086870974617),(1787,1396151622304178214),(1788,871577495398877371008102924374),(1789,1711436585125765173),(1790,6913007695),(1791,37782916801080429493280821),(1792,68727597793372),(1793,1053968769528315998),(1794,878304192523108507),(1796,62129588412503),(1798,1585335794821455952),(1799,170428262178854),(1800,563016480854868028),(1801,15033163867),(1802,1139534415213011092),(1804,131405465313438),(1806,96718677692073663307112473),(1807,105565600006207),(1808,9298167936026860560442),(1809,12987408609945915736156),(1811,8376912496917237589239450678476830),(1812,2804229396314603225116),(1813,1071984270166646959),(1814,1121520017173307590),(1817,1085480772847411358),(1819,968380583385489559),(1822,16040845503),(1824,1711436585126027349),(1825,864779649745617045),(1827,1121527164602491046),(1831,123709890928812),(1832,8302025742198999892116),(1834,819742003801809045),(1835,67103352950425747769720981),(1836,1121522766086627540),(1837,1008923977161588846),(1838,1067474619869798548),(1839,968391031027835033),(1841,126455112474729),(1842,4132548110150694977566),(1843,16711606409),(1844,1121528812796453057),(1845,19647332235247982129578020),(1846,963885232645791938),(1847,5050889509017264529007674656194712),(1848,8781695141206379913374),(1849,1878069771338784859),(1850,4612100385330925314068),(1851,161083554103324),(1852,633898146676441610717519790248),(1855,1071983719337189542),(1857,14020088496006164389941),(1859,128658297012406),(1860,8191327264457878782105),(1861,990910129817165977),(1864,206716307038281),(1865,959373385405841557),(1866,11363577188362450542617),(1867,32946217245302501107204124),(1869,123159530414173),(1871,72846082657525255842046111),(1873,15034138719),(1874,16711688244),(1878,131957100691550),(1880,15705358447),(1881,15705358398),(1884,13208922725547043782760),(1886,13355938164705535516714),(1888,11363878943281715273781),(1890,12215287859),(1892,1053968770869780564),(1894,8117540287062723698850),(1895,102265185853589),(1896,9187519003931237343439),(1897,123157786034344),(1899,111225787599531549674766384),(1900,131957100331190),(1901,138554573144173),(1902,127558852796623),(1903,116556621914203),(1905,105565196886077),(1906,1013430876733087897),(1908,8892375605648972603550),(1910,96720264238191180576677943),(1912,1139547610493493464),(1913,1711499815500619836),(1914,255045269985431156882185461785),(1915,918837140468826260),(1918,105565600006254),(1919,873787398487720084),(1920,1711473424000327772),(1921,4888650045273936068615042003173552),(1923,1053968770869657662),(1924,8855392020768249675860),(1926,136355549610089),(1927,900825491073204287),(1928,128658297061558),(1930,855784545655660693),(1931,8265105220907736416314),(1932,1080992565913108574),(1933,1697989016618508348),(1934,792357796103364235951646900330),(1935,1053947878404079679),(1936,8486511185788524126304),(1937,14020390289414376366172),(1938,109959283810407),(1940,9298240000219713241181),(1941,206723622436985),(1942,13909853954454651879549),(1943,131953879056552),(1944,75264487744100076361253032),(1946,136355549347945),(1947,114855775120615281863065665),(1948,1071984270166769703),(1950,15385080012813586153514),(1952,130305819451548),(1953,842268249215500451),(1954,5192893617573557248950511798157480),(1957,9445818463006825767088),(1960,12886392926),(1961,1080992566315761758),(1963,31132533399492327435911186),(1964,1040449724912951465),(1966,41376886855392946000521438505370574997),(1968,981902379397333102),(1971,8855491124150113091766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a20f0cedd0935 0x36fa054c1ff1cee 0x7d629d84bd02ae 0x12941178ded0351) (w 0x1c1c3138625093e 0x1a5c4df41f98e0a 0x85607489fa8407 0x56210bc0a91101)) (q (w 0x99c1738dbf0442 0x7d410b415985fe 0x37ec223882304ce 0x2a2c17f87450ace) (w 0x1e8c0448b8f03eb 0x111c6498aaf0ace 0xbfc36c87451bf6 0x2abc5c742179516))) (q (q (w 0x55c53c421b85fe 0x22040b881590086 0x2a43ea87e50ffe 0x208c133878b0f4e) (w 0x1d142238c9317ae 0x10e5458dfb05fe 0x36fc0ac815717a1 0x86c044804301ca)) (q (w 0xbfc5eb87451046 0x85c54586d91926 0x4ec33784068087 0x3a441182671102) (w 0x15da044ca8b1bf6 0x7d406b413b8a76 0x7fc17f8745088e 0x35e10d8a8b1bf6)))) (q (q (q (w 0x184404484c30275 0x1e244548281036a 0x10c4118aaf04ce 0x7fc17f8745088e) (w 0x22610d8a8b1bf6 0xa0426180d70aed 0x22040ff85c7155e 0x1d146fd84470152)) (q (w 0x99c10d8a8b05fe 0x2f7c30840a9836a 0x7fc0218aaf04ce 0xbfc3a284470436) (w 0x199448c8a8b1bf6 0x10e5458dfb0032 0x171c04482cb126d 0x111c54c40438086))) (q (q (w 0x37ec0ff82ff0e8a 0x32a09dc21b1516 0x55c17282eb068a 0x32e06b813b0002) (w 0x1f54021801b035a 0x7fc41182670f16 0xbfc3a284470436 0x1d140da8a8b1bf6)) (q (w 0x8545578a8b05fe 0x1e2c3ea80ca8087 0x86c0ff882304ce 0x37ec17f8745088e) (w 0x303417340cb9516 0xb6c0d680cb01ca 0x10c3a2882304ce 0x2a2021ca8b05fe))))) (q (q (q (q (w 0x2abc435801b0112 0x85454582ff0e8a 0x29845a8401b8086 0x9c7278aa28087) (w 0x2a600d8aee8113 0x202a065c09f0745 0xeb426a40d795f2 0x4ee02d8af681cb)) (q (w 0x164522869b064d 0x5662c38ac682af 0x2a2c3a18b170ead 0xb1c4a9417191ca) (w 0x7d61668998836b 0x24620ffc20303dd 0x172210ac96d169a 0xb3c53342178b72))) (q (q (w 0x14545d9421b8c9a 0x39c2115c65107b2 0x1434208422d948e 0x211c2fd423587b2) (w 0x9160a68c068473 0x167c560829309d5 0x7dc677424f8e2a 0x1ffc4408bbb05da)) (q (w 0x30840178041007e 0x30cc68b8d2f08da 0x9b451388e10682 0x4610402f9046) (w 0x1062d38b72807f 0x33c2128c0eb0769 0x146467c42539c9e 0x94426a42579c9e)))) (q (q (q (w 0x393c6768e5084a3 0x9be25b88a084c3 0x9c6340844d0c01 0x266c49b81af13f9) (w 0x6be4a9896d1d8a 0xec422d42738aaa 0x26642cf899484eb 0x9ee56e89e884ef)) (q (w 0x9fe4ec82851299 0x33a443e87131a49 0xf1c0c5807f1756 0x80e10181ae8513) (w 0xcec6e28d3f129d 0x27e400289fc8517 0x269c31d82888523 0xa2649789111372))) (q (q (w 0xa4e4a684b7129d 0x273214dc3ed13a1 0x9ec4cd429f932e 0x4c520870284f7) (w 0x4e38988e31452 0x1d02151cf3d1199 0xf8466642a58032 0xa8c76b42d989f6)) (q (w 0x1ab43cd8c490442 0x10e43c242a38bfe 0x1d0c3a080f103ee 0x1ab44788ebd16f6) (w 0xa8c5538115143a 0x2bb445c41f78c66 0x7de3198b4703ee 0x7dc356843d0ea9)))))) (q (q (q (q (q (w 0x2c0be41f78c66 0x1e445ad417d8422 0x291c71580368423 0xbdc49442a395d6) (w 0x26ac31d89ea85bb 0x2774245896c85c3 0x596012816485cf 0x15a175c2f91029)) (q (w 0x395a02bc455182a 0x31a461942ff88f6 0x3d7437d430591c2 0xc5640c80da8617) (w 0xc7e2cc85531811 0x2822190ca59022d 0x2e1452e86490d92 0xc9c265432f99a2))) (q (q (w 0x116446385948693 0xc2c5ca434d8a12 0x1ac450e430b88b2 0xf5c24e841086a7) (w 0xf642df8d7686d7 0x1545184377970a 0x22e447d85da80ab 0x8c46b843818d0a)) (q (w 0x2d8432685e08463 0x1cb21c3cbc3170a 0x14243b7808500ae 0xe2639a8a02810b) (w 0xe3e5798c671439 0x86e10d877b1935 0x2b5c399872f1d0d 0x1439981a28723)))) (q (q (q (w 0x254c2928ef10cb2 0xe4e4fe83910562 0x1454382c901c5 0x1fc5ab40e38ec6) (w 0x24644e7896d01b6 0x1cc44ee80e31836 0xe664fe8393130a 0x1d7a1d7c4b7139d)) (q (w 0xee671683b78b32 0xa6614c87c7015d 0xa6403983b709f9 0xd044df800f00b6) (w 0x26b44b68009126e 0x2e5c16689531232 0xb0c1cc850f056e 0x26144cd872f192e))) (q (q (w 0x27f41c980e3000a 0x27f21ccc9fd0e66 0x14e47a843b78e66 0x124425882bb14de) (w 0x20f41ae8c71126e 0x16c4048aaf1042 0x38c48c89bf0cfa 0xbcc133833706c2)) (q (w 0x233c63240e3930a 0x1cc4004898506bb 0xe4c002829101c6 0x38e1cc83b713fa) (w 0x1464b8a271309 0x254c158896d0e5e 0x222c22784a88727 0xedc07183928733))))) (q (q (q (q (w 0x1cbc4ed40e393fa 0x266c4fe80050e66 0xeee19d896a8727 0xb1c4a18ddf128d) (w 0xf0616689dd13d2 0x26143048ea309c9 0x13041e080f50e72 0x2f4c0de89668783)) (q (w 0x15ac75188e10ff2 0x226443a82790cb2 0x23ec43684c101d2 0x6f64f483c11a86) (w 0x3d21e0c2cd11d1 0xf042ce89dd0c12 0x27a42608985037a 0x27742ce8a04837b))) (q (q (w 0x6f64f481bd0e72 0x13042b588d3035d 0x7240d743c18e7a 0x1cf4260856b0782) (w 0x272a1e0c1bd13d2 0x1cdc00c43cb9bca 0xf2e1de83cb07af 0xbf43aa824f0079)) (q (w 0x23ec436887717a6 0x31d400c82a51396 0x1ce44ee83190796 0x234c1678a91130a) (w 0x6f44f484c10ad6 0xf675183c10c9a 0x724127c7371da5 0x1cf4260803d1002)))) (q (q (q (w 0x39a410d403d837a 0xf639e83c1007a 0x237a17ecb6b13e9 0x130407a89dd0b3a) (w 0xb0c6ef899a8783 0xf2c73482028797 0x3d44ee873d12da 0x6f401e83c10982)) (q (w 0x1cdc15243c193d2 0xf2c0eb88fa8797 0xb0c1678a91130a 0xf044f481bd0ad6) (w 0x6f6260803d01ea 0xf426080f50da5 0x3c0201ec1bd13d2 0x339c48c41bd8e72))) (q (q (w 0x266c4e7826d1c3a 0x2a2c560879712da 0x6f44c28e1f1202 0x15ac3a589dd0e72) (w 0x1cd476c41bd93d2 0xf0639c80f511a6 0x2034168815d1231 0x254c5488d4311f6)) (q (w 0x1ce44c289e90782 0x27e20aec96d0982 0x15ac47f889d1c46 0x2fac51b43c18b3a) (w 0x349c4b6895317c6 0x1d143a082010d62 0x319c1e089f90ad6 0xf06161859d0eaa))))))) (q (q (q (q (q (q (w 0x33540d481670d01 0x1b0c60e8705046e 0x1d041528683059a 0x201a0b3c76f0c8e) (w 0x119c33887af19c6 0x2f243ac8c671c4e 0x15044b68be311c2 0x59c47d88f51086)) (q (w 0x15ac30583c10db2 0x167425881bd007a 0x59e4f4815d13ba 0x1a4c47f82010e89) (w 0x108c2a08ae5110a 0x28741d0885f113e 0x27d46c08dfd098a 0x319c25886d9135a))) (q (q (w 0x1d54758866517c6 0x32bc4f4856b0b3a 0x6f64f4859d0eaa 0x6f443688fb0795) (w 0x16742b588e1130a 0x27740b3896d13d2 0x32201ec03d02ba 0x25220aec03b01c2)) (q (w 0x243c2ce8cd916b6 0xf20b3c9dd13f2 0x93c15241bd8576 0x8de0de89e90ad6) (w 0x167415e8b6b054d 0x3d44ee89f90962 0x21b401e89e90982 0x59a127c23711f6)))) (q (q (q (w 0x93c15e821b1352 0x23ec47f886d113a 0x15ac39e81bd046e 0xf4158803d13d2) (w 0x6f6158803c82cf 0x47c5ad8161079d 0x23fc54b8877113a 0x1d5463388fb11ea)) (q (w 0xa3c4fc81ef139e 0x3cbc39c83190c16 0xf42b581bd0576 0x27a40b38ea30982) (w 0x26120b0c03d056e 0x2c644e741bd8e6e 0x5864f4816702c2 0x150c08684671069))) (q (q (w 0x652086cc670a82 0x119c50e87d102ba 0x319c57985410a86 0x2c4447a87551086) (w 0x1674258856b0982 0x1d64086875482cf 0xaf43b0410d9086 0x130443484b1007a)) (q (w 0x251a0cac9e90ad6 0x15ac08681950562 0x1674258803d051e 0xac4791419593d2) (w 0xf44f4856b11ea 0x389c30187828437 0x28743ef8671072a 0x150c23380c705c6))))) (q (q (q (q (w 0x1d546338d210a82 0xb6c10d88430eb2 0x15ac258859d032a 0x6560b086d913d2) (w 0x234c4c283891521 0x277410dc0f50e72 0x6560b084c1032a 0x5860b084c10435)) (q (w 0x1674632816712a5 0x27a40ca816113ba 0x361c01d805e82cf 0x2274263854316aa) (w 0x23d447f886d1086 0xf2a01dc4b111f6 0x86e2b5805f9516 0x1ebc6a487bd0075))) (q (q (w 0x22642e78c9f06c6 0x1d646338af30436 0x59c13c859d0ad6 0x27742ce8c65130a) (w 0xadc4f4819502c2 0x12244fc403b807a 0x58617389ce807b 0x5820b3c8430d99)) (q (w 0x22d40e4419590ee 0xadc6ff896c8437 0x18244a98a0b0d52 0x158425887370032) (w 0xec10d873913ba 0x25b211bc73d0982 0x93e15d82d11d82 0xa9e132833b1981)))) (q (q (q (w 0xc1c47d880d049d 0xb344a9899b1622 0x1ce44ee8561046e 0x1cf4260803b0436) (w 0x6ba10dc03b116a 0x43a11bc5610e7a 0x1ce44ee89cf0b4e 0x43e01d821b033e)) (q (w 0x27742b08215139d 0x43c1668f2e842b 0x86e39e84c10392 0xb4448c8aa11335) (w 0x43c10d89850346 0x1cf426081c912a6 0x2582087c03b033e 0x259a0e4c995169a))) (q (q (w 0x3a0c73a88fb1082 0x7262b0805b0392 0x244c48683831211 0xa2c4a141c98392) (w 0x7244a3894d120e 0x1db43c741c98a6a 0x266c153896c8437 0x7bc127ca8b0a1e)) (q (w 0x3cba145c9530076 0x15844ee87391406 0x1304287821b0516 0x280c169421b8076) (w 0x130410d81c913ba 0xb4407a82028437 0x80e39e84c10f72 0x3fa145c03b0436)))))) (q (q (q (q (q (w 0xec14580a3192e 0x391a07fc21b021e 0x72210dc6a70302 0xec4ee81ff049e) (w 0x86c1d441ff8982 0x205c4b68297144e 0x26145cb8e1f01d2 0x13040ff80f50e72)) (q (w 0x7fc16881a283ff 0xb4411b421b92a6 0x7fc10d873913ba 0xec10181ff92a6) (w 0x86e39a89dc8407 0x80c3c7850f0392 0xec07f81ff0eda 0xdfc0f58a3c81ff))) (q (q (w 0x39b455f837506f2 0x143c3b8843707c6 0x17842f385528393 0x6a40188af91c0a) (w 0x33ac0e4800b0736 0x1cd4312862703f2 0x1dc43238c450a1e 0x1ce44c282550d4e)) (q (w 0x3fc166873d01ea 0x2e08784c10076 0x191c361850f03f1 0x11040d941a9988a) (w 0x24dc3088083088a 0x120430189ad1232 0x6a44a98d1b13ea 0x43c16686d90ee2)))) (q (q (q (w 0x1584152866501fe 0x39046a482010d06 0x6a601d800b13ba 0x3b1430884451a31) (w 0x254c15286650902 0x39046a482010352 0x27742b084b10db2 0x21e44a941a98016)) (q (w 0x12c40d488fb10da 0x2e00589dd0ac2 0x24640af813b0325 0x218c3f584330926) (w 0x1eac3d785971bde 0xd1c2f98073025a 0x3b4427e82d901f6 0x120c67a87cb1032))) (q (q (w 0x16642d585a90eae 0x325c350826511f6 0x644b682a50212 0x27e432f860b0e6e) (w 0x12c42b0850f1512 0x261439c89dd042a 0x171c57d89530752 0x1dc4087873d0982)) (q (w 0xb34005803b01fe 0x2e07f82cf01fe 0x37ac4a940fb857a 0x643ba88fb101a) (w 0x261415b87350c3e 0x3fe00580fb0e72 0x21b447d8b111835 0x254c48c805b1206))))) (q (q (q (q (w 0x3ec07f89dd0ac2 0x3d42005c73d0016 0x130407a80fb919e 0x3fe01d800b0092) (w 0x23a20afc00b0562 0x13f205fc0bf0e6e 0x2fc2cc8e2d012a 0x43c0af850f0562)) (q (w 0x2c01d80490592 0x2c1618031006a 0xdc2dc87be8063 0x17ec08c84fc806b) (w 0x28fa01ac0350b76 0x35244c28e1f05f2 0x3c440eb88fb0e6e 0xb24163810f006a))) (q (q (w 0x130407a89dd0962 0xec024876d0562 0x3c0201ac0310016 0x23ec04ac2a50e6e) (w 0x130407a89dd0ac2 0x2fe005803b0092 0x1e344658bd50d81 0x2fc00582c70db2)) (q (w 0x25ba05fc0190cca 0x874111899d05d6 0xec02480bf0d7e 0x2a6c77e89850016) (w 0x2fe00c87371c3e 0x261470f841712d9 0x3fc05f8e411516 0xc424f80370206)))) (q (q (q (w 0x3d44ee82b1006a 0xec260800b0092 0xc439b8f108063 0x2c01d80490562) (w 0xec28780fe8063 0xb0c00580310562 0x2dd44cd40318016 0x1ce44c28735192e)) (q (w 0x2e44e740358062 0xac401a80fa8093 0x158404a40358016 0x1acc19d8c42812b) (w 0x1a446e382490fd2 0x21cc0aa80830f06 0x24dc225800f0c82 0x27e44cd89ad15f6))) (q (q (w 0x240c1d08053058e 0x1e5c4d68919098a 0x240443687f111a2 0x158404a88fb11fa) (w 0xd4051873d0962 0x2c08780310076 0x6457d803c806b 0xb1c4c28735192e)) (q (w 0x43c01a89dd0e72 0x2c16180310016 0x246406d896c8017 0xd600589be8063) (w 0x25b201dc7c90509 0x54475c403d8576 0x1aa2041cd1b13ee 0xd413c8083033e)))))))) (q (q (q (q (q (q (q (w 0x6451288fb115a 0xcec01e408393ea 0x146c04181ed06de 0xcec073403d806a) (w 0x146c0f682bb12da 0xea40de4083806a 0xea04ac03d0106 0x1cf44b682730a36)) (q (w 0xee01a82790106 0x13ec4c2859918c9 0x39bc0758c150e6e 0x1cb40cf803d04f2) (w 0xd401d82bd0a36 0x6f201dc0950eda 0xf439a803b06ba 0x3ab201dc99b13ea))) (q (q (w 0xf2201ec8ad0702 0x9ac06440838ade 0x12f42a1815d0dca 0xc1c1c787af0fa2) (w 0x210c3ac833f18ce 0x18204acb1111ea 0x4134828116aa 0x23ec4068307012a)) (q (w 0x1eec58888ff113a 0x60c0174001871e 0x238c51488e51c1e 0xc945db84d680c3) (w 0x5342c4851d02b2 0x36341b9858c8147 0x227453a40b9894a 0x157c2a040bf91da)))) (q (q (q (w 0x99451a40c98836 0x36dc62e84fe81cf 0x14341ec8649167e 0xd9c083836c81d7) (w 0xce4082836881f7 0x23bc3cb88e31452 0x4161008d8a81ff 0x572083c0031c51)) (q (w 0x340474b410f8fa2 0x2ec42e687410e8a 0x25208cc89b11f6 0x15043aa80e108ce) (w 0xa1c38a82690a86 0x2864183854b0716 0x21418540959622 0x3860938d84810b))) (q (q (w 0x1c420a8c6c30e11 0xe120aac0230a0a 0x8cc0f4415d86a2 0x137c51b415f85de) (w 0x64e38f88e3152e 0x20b20d4c0191449 0x2a4c76640ed81da 0x33c42dd8e548367)) (q (w 0x1e7a0e4cb8514ba 0x19ec302843908ca 0x7a611081d78cf2 0x358c5e581151069) (w 0x1adc2ff8bad187e 0x99468b41eb8c72 0x34ac03b8a2083db 0x2fd41a441f99866))))) (q (q (q (q (w 0x38f42fc41ff8ee6 0xc9c2c7814b070a 0x1bbc3b9869b1556 0x39476642038dda) (w 0x85603986a281cb 0x6720f4c22903d1 0x74349419d87c2 0x80441588bd0622)) (q (w 0x88603b8c6c803b 0x34e4728a8b01a5 0x3872111c26b0f0d 0x172c63242379af6) (w 0xfc0174249866e 0xba2017ca9b04da 0xd943e8878503e6 0x24aa01fc3371b1e))) (q (q (w 0xd44fe41f385ba 0x1af409b8000849f 0x956183875516ce 0x1e0a135c733049d) (w 0xe3c060841f02da 0x42a18541012a 0x23d43aa88430d72 0x182400440019622)) (q (w 0x1cdc4fb409590ae 0xadc01d80928183 0x2bec1c389ce8127 0x27dc64b8ed71ad6) (w 0x27e449b899b0496 0x23f446887371cce 0x27741358953144a 0xac415d899b07ae)))) (q (q (q (w 0x9ac15b809310ae 0x27a42ce81088127 0x24c4ee87370213 0x57e198815e82db) (w 0x9ac22c834d02ca 0xed4012815e82cb 0x189c0d280d102ca 0x142460f81250546)) (q (w 0x9ac15e82bb002a 0xda012c6471302 0xd5c1aa82a1033a 0x188c6d841258c8e) (w 0x9452386c91ace 0x9ac3238509024a 0x25441838998804b 0x2092cbcf0e86))) (q (q (w 0x24dc4e789f7096e 0x2d5448340018ab6 0x432000c55b0002 0x156c0008995096e) (w 0xb6c0128ea313d2 0xaf415d84c1051e 0x227447a826b02da 0xac439e812511fe)) (q (w 0x1cdc4ee809307ae 0x16745c44001856e 0x277439b802593d2 0x1ce41db80930002) (w 0x24e01d89528003 0x2732086c27f1329 0x37bc0afc195104a 0x156c3cc41659032)))))) (q (q (q (q (q (w 0xa4c4a8894d120e 0x3a8c0b289dd128e 0x277400c812511f6 0x1cdc000896d13fa) (w 0xef40af84f082cb 0x193c4e784b70c56 0x60447d88771d46 0x277400c812502ca)) (q (w 0xb4439989fd0e6e 0x1cdc038800112da 0x3d8439b8070824b 0x1cdc1358857192e) (w 0x11a038c001024a 0x1c4304826b0002 0x2732023c2c7059a 0x10d4486407196de))) (q (q (w 0x16747a94125932a 0x27f400080670e6e 0x2b8c4cc415f8e66 0x5940af886082cb) (w 0x1cdc4b68067192e 0xb0c39989fd0002 0x3d841c3800882bf 0x325c02382c9002a)) (q (w 0x9ac16188570e6e 0x218429a800102be 0x5965b7891882bf 0x215c64b809501a9) (w 0x25639c873704d6 0x35643087370212 0x1cdc39c810913b9 0x27f404a88d48213)))) (q (q (q (w 0x5b629a80d5000a 0x11c00082cf035d 0x57c06a800502da 0x65402382d2832b) (w 0x582023c00102be 0x4023876f183e 0x21dc29a864704d6 0x27f40b6874111f6)) (q (w 0x27a40ca80d5000a 0xeda023c861012a 0x11e02387370032 0x2566968bc912a1) (w 0x25b404a80df1335 0x11c00085090e6e 0xb3401d81b4812b 0x218206ac09b13fa))) (q (q (w 0x6416682c7012a 0x35439b809b13fa 0x27da04ac04704d6 0x27d45058b5d007a) (w 0x18c44ee89f9126e 0x25b408484ed019e 0x325c04a80470002 0x26fc39b869f13fa)) (q (w 0xf639989fd0016 0xf439b80011e21 0xb3c042403d808e 0xf45cd80470002) (w 0x256002824e810b 0x1dbc04240cf807a 0x478880cf007a 0x3aca01ec0470e6e))))) (q (q (q (q (w 0x25b419d80470e6e 0x3a944cd40858002 0x2144cd40cf810a 0x11c167803a81ab) (w 0x151a06fc0cf01c6 0xc644e08289033e 0x99401e87370e72 0x11c067800112da)) (q (w 0x37e06f80e30016 0x31ea084c8cf1d59 0x4242ae89c7187e 0x1cdc50587dd115e) (w 0x44b68265007a 0xec06f84ed0c62 0xebc02380e3019e 0x11c4fa89dd007a))) (q (q (w 0x38c01d82cd0e72 0x266a01dc0cf008e 0x3ab2042c085059a 0xec75180470e6e) (w 0x3bd448b40df807a 0x17fc2ae82cf1356 0x27ac4f689bd126a 0xf40238737139a)) (q (w 0x44b680cf04ca 0x27f400580850076 0x42606a80df0e66 0x1cdc59b87251675) (w 0x25b40678109008e 0x35406f855d0002 0x57c4ad891c82bf 0x42406a8737059e)))) (q (q (q (w 0x205c1678b2a82bf 0x1ce418c8ec91102 0xf439b818b02be 0x2c06a8265008e) (w 0x44b6873313fa 0x12c59d415f819e 0x39c0c18a1e8097 0x20641328def1a56)) (q (w 0x2ffc08580510786 0x12c3e58877015e 0x26bc48d800f00fe 0x27fc4e0855d059e) (w 0x439b896d02be 0x3a8c00580cf008e 0xf401d873313fa 0x1fe08480d501be))) (q (q (w 0x241409088770095 0x24bc2ae82cf125a 0x1cdc03f89391276 0x214000896d008e) (w 0x27f475180cf0016 0x37c01e803b0e66 0x3a8c40f810901aa 0x1cdc023803d0076)) (q (w 0x116405a830a8003 0x39ba01dc50909ae 0x3c0201ec03b00ae 0xec54585550002) (w 0xa3c13683411982 0x44c280e30a1e 0x38a01dc8b510ae 0x479740478126))))))) (q (q (q (q (q (q (w 0x246418a883e8097 0x15e4cd893719f6 0x38c3b28eed1335 0x12c158896d04da) (w 0x273a03fc001130a 0x2614071807f00ae 0x12c158896d0592 0x277202bc9f90002)) (q (w 0x1cd418b407f9a7e 0x415d8e1f00fe 0x29c55c407f80ae 0x244c08680e90af6) (w 0x1cf44c28995129a 0x21607180010c3e 0xf6455e86a70771 0x25b470f80850012))) (q (q (w 0x11c15d82d10c9e 0x15c03f82c70002 0x2442b80928013 0x72c467404781c6) (w 0x25b401d88f90b32 0x1db439680470562 0x261428d800910ae 0xd407140098002)) (q (w 0x476940098012 0xee00489e8806b 0x23a2023c06713f9 0xec4ee80578b3a) (w 0x7645dc40678002 0x11c0338001130a 0x1cf41c940478562 0x44744047808e)))) (q (q (q (w 0xac439a806680ff 0x24751807e810b 0xac429a806680ff 0x1d946b18f1c80cf) (w 0x25b470f807f04da 0x261472c87310562 0x21402380090002 0x21403389dc810b)) (q (w 0x11e164804713ea 0x1fa033c009006a 0x400289fd00de 0x145c153406f8576) (w 0x2b042cc8ea31a0a 0x20f43d98a7118ca 0x252c4c9801b066e 0x2614023803b00de))) (q (q (w 0x144fe800b0002 0x11c0048a910012 0x254a01dc001130a 0xaec033406f808e) (w 0x20fc40c830480ff 0x44c28335186e 0xec4fc807f12da 0x27f400d8cc08077)) (q (w 0x14240238b970136 0x25b40008985066a 0x1bc01d893700fe 0x246c8403b9336) (w 0x19c01d80470002 0x2413d89ce8077 0x2603f896d0076 0xadc00082c31289))))) (q (q (q (q (w 0x34c201dc0090aba 0x24000803b038a 0xadc004403b935a 0xb0c1c88a90808f) (w 0x44c2824f059a 0x26b401d8009008e 0x2c17e82908077 0x38c4f489dd0b3a)) (q (w 0x21d458a40478016 0x12dc4fe8ea30036 0x25444f589cd0e5e 0x277401d8001130a) (w 0xd04166837080cf 0x205c00482b712da 0x44c280e30036 0xb3c15b88f280df))) (q (q (w 0x21d403784b70b4e 0x2400089850036 0x38c4ee803b07d2 0x19e033895300df) (w 0xd8417081f51269 0x1fe01d83e90012 0x24d44fe801b0071 0x26144f781f5000a)) (q (w 0xec00483610002 0xf1c48b807f16c6 0x27344f682cf096e 0x44a889eb02b6) (w 0x2774033803b0012 0x17fc31880f6800b 0x255c14985a709da 0x1bc4a6894b12aa)))) (q (q (q (w 0xec0048067000a 0xf2002c04713ba 0xfa41678c1f056e 0x143c00487710076) (w 0xe402389be8073 0x2612002c00513d2 0x142e380011b9a 0xe445f896c8073)) (q (w 0x144ee8001130a 0x72c0e18f30800b 0x3d400085991d46 0x3ab400280090b8e) (w 0x241ee84ec8073 0x27a407a803b07d2 0x1201cc0050072 0x37a201cc0390e6a))) (q (q (w 0x1346bf873519d6 0xec1f484d709aa 0x3d400482cf0e62 0x146c548403b800a) (w 0x3d41668001130a 0x2a4201ec009000a 0x261401e803b0af2 0x1407a82cd0002)) (q (w 0xf439640058012 0xe4004876f000a 0x12c42b8a90800b 0xb340028001130a) (w 0xe604a80058012 0xd600482cd0069 0xe400482cd1e11 0xd407180050016)))))) (q (q (q (q (q (w 0x600482c30002 0xe62002cc010d01 0x27ea004c0010eee 0x644766400b8002) (w 0xb2c00b40359d26 0x45084039839a 0xf6000865c8077 0x2482023c0010cc5)) (q (w 0x44eb404b8002 0x19e0008530809b 0x25d2037c0010ef1 0x43be407f8002) (w 0x24e00089a2810b 0xb5a04ac0010eed 0x416a409b8002 0x2be00088d8814f))) (q (q (w 0x14ba05ac0011e19 0x422440cf8002 0x60008f3481ab 0x4e42e98d6106d9) (w 0x38e319861481bf 0x303a073c55313b9 0x16443ca40e980e6 0x3de28c84a081eb)) (q (w 0xdaa084c76b02ad 0x18d41e2410d8c92 0x10e32180428243 0x320a0abc63d0421) (w 0x12c4064415b8c86 0x22628c80888193 0x12b20afc1970015 0x8c0d8416188e2)))) (q (q (q (w 0x5b61bb8c4a8047 0x4d20c8c3b30731 0x1b6401d4135847e 0x65e21289dc832b) (w 0x27720cec57913b9 0x16cc4ee419f8afa 0x6c62db89dc835f 0x10c20dac58313b9)) (q (w 0x14d421441c38a6a 0x72e29a842c838b 0x1a0ecc53514d9 0x14d42e040078a6a) (w 0x84629a873a83eb 0x300a11fc5350b89 0x1a140fb424b8b72 0x93e2cf845e83ef))) (q (q (w 0x99637184410dcd 0x2872135c50709ad 0xb9417682f5018a 0x59e0b38868818b) (w 0xe2139c59d0231 0x8c672403984be 0x9fe1cd860c84f7 0x94460a82af1745)) (q (w 0xa8c0d3893f1cfe 0x13540458037148e 0x24fa140c505065e 0x1ec2142c037148e) (w 0x1d9c27f8b8d04f6 0x9ee70a80fd0a0a 0x22425284011b91 0x135407e827b159a))))) (q (q (q (q (w 0x1d9c3a885051c2a 0x155468f819e81fb 0x30c0b384c4833f 0x11cc25540c38ac6) (w 0x2e1400a840b08a2 0x141c4dd8e5f07b2 0x369c5698a5482cf 0x12dc6be8c67023e)) (q (w 0xa1e347878484f7 0xa263aa8b4b0b99 0xa2e4138baf1439 0x3a22148c21b0031) (w 0x22246f1429382c6 0x80400e86931962 0x1e3446187ab1bce 0xa5e3598352803b))) (q (q (w 0x934014802d0b61 0xa4a014c803111a 0x63c7ab424d8a22 0x32040c686150c26) (w 0x148426a418d831a 0x7560ea82ec831f 0xc4c17781d910c1 0xa4e1d6839c83b3)) (q (w 0xbfa150ca830921 0x4cc12140338066 0x90e08a8dd08267 0x98414682ad02f9) (w 0x1a74555869b00da 0x6cc01342a3822e 0x2a0c1ac8efc854f 0x15c4f442b19c3e)))) (q (q (q (w 0x3c6202bc7330922 0x113c6cb8e570b32 0x1ccc6138397076a 0x3854282832109aa) (w 0x273215bce8b00ae 0x1e6a15dca831a7e 0x259c4ea82bd8676 0x169c7a942c393a6)) (q (w 0xa6a164c2c3058f 0x28a477e8d3f195a 0x71c315871f11c6 0xa341cb809b037e) (w 0x1a74036826109b6 0xb2408b8aab0d36 0x387c248899b0016 0xadc02b8ee50e66))) (q (q (w 0x3c7c6b5898a837f 0x71e2d38d3f18ca 0x274c4ea8dbd12fd 0x35ac4d041c7838e) (w 0x71e0e3899f132a 0x1244399829b8546 0x2f448542b7837e 0x2f619b89831252)) (q (w 0x1ccc15b8c0d0575 0x113c0b042b78922 0x319464a875482c3 0x17d42cc82c9930a) (w 0x13540a78161059b 0x3854282806d0116 0x1ccc0df82af0546 0x33245ba42a3856e))))))))) (q (q (q (q (q (q (q (q (w 0x303415042cf9306 0x2f244cc42cf859e 0xa52167c2cf192a 0x2b0c49a898f1706) (w 0x2dd435383590d76 0x16a44f689171306 0x1b642cc859d1ade 0x23b43e688eb10b2)) (q (w 0xab405e42d195e6 0x1f3416887591e1e 0x4d45fe40bd91da 0x7cc4c4890b12f6) (w 0xa340b589e905ee 0xabc05e804f055a 0x2f64758793153e 0x266a168c2ad1881))) (q (q (w 0xb4439182d1017a 0xb462ce8e02817b 0x1ccc00580bd059d 0x6fc15182b70922) (w 0x5ec04d40bd8e5e 0x2b8c4b541bf851a 0x2a0a151c99906b2 0x1ccc15bc9e9181a)) (q (w 0x2f605e81b50b12 0x273c25b85a71799 0x124414d87330922 0x387c150429b8e66) (w 0x238c5148733053e 0xb1c1618994853f 0x1c7c14d829e8543 0x71c248429f8016)))) (q (q (q (w 0x70c1d581ca8587 0xc7c5a186268397 0xa4c7498007034a 0x21c15680150396) (w 0x9da003c06d0c92 0x21e70182bb17f2 0x2f41618491000e 0x1e14d8733053e)) (q (w 0x37e20e5c733038d 0x2f6a149c9cd0b3a 0x21c14986490376 0x238c4768ad5113a) (w 0x540e587330e3e 0x6d426984cf055a 0xa6c14f80070aaa 0x3d9a003c0bd0016))) (q (q (w 0xc8405e85890392 0xdc0d081da8377 0x1ccc0dd808b0176 0x141c2c480e502f2) (w 0x2f400380f5004e 0x28401241bb80da 0x1c28380e50922 0x2d020e5c1bb017a)) (q (w 0x9632d802507b2 0x76e1688f2113d9 0x5e40e58025065e 0x141c39980e50922) (w 0x1b400380f5004e 0x278a012c0bd0376 0x141c1ec81670ca2 0x28045e482a282cf))))) (q (q (q (q (w 0xac20e5c0bd02ce 0x1c0e5832f0e66 0x134c0da80bd0376 0xf462a41cb804a) (w 0x76a01ec50702ce 0x5401e832f0e66 0x6d426981cb055a 0x1c07a81bb004a)) (q (w 0x146426b4007817a 0xec47a040258b12 0x1d441ad84db051a 0x273201ec025010a) (w 0x2166be87550b3a 0xffc0ed8b390d4e 0x124439984d709b6 0x2f4003803d004a))) (q (q (w 0xf600380bd04d6 0x76c1de8b39038d 0xa4c3538bdb0e66 0x23b456a889d010a) (w 0x94005871f11c6 0x6d42aa80bd000e 0x48c0fa4167807a 0x294c27e8eff07aa)) (q (w 0xa340df817918ba 0x59c28384d9075a 0x9401e81b50b26 0x2f2003c0bd000e) (w 0x387a01ec007109e 0x297478841238e66 0xeb409182bb0122 0x6d42c9817909b2)))) (q (q (q (w 0x14840128df1007a 0x2f4003806b055e 0xc7416140078e5e 0x1d340c84025800e) (w 0x9470a850509aa 0x960038ce50b22 0xf619583290111 0xd9c11e8b790e15)) (q (w 0x266c38f88ef0f2e 0x943b3869b0946 0x3394178800b007a 0x96003831d1c3e) (w 0x15a01ec2bb0921 0x492012c72f004a 0x25844cc871f16a6 0x24669f89d480af))) (q (q (w 0x244a05ec12f0265 0x2f41b441239a7e 0x34fc4ca40bd86ce 0x48c65280bd024b) (w 0x23bc3cb84910122 0x10cc178800b0e46 0x2f60038ce5016a 0x22c227814f0599)) (q (w 0xc74282872f09aa 0x33942c880250656 0xcdc4c5412f800e 0x357c03c8bbc8267) (w 0xcdc50e897f10be 0x2b540a7c33f067a 0x244c237890a82cf 0x238c65281668323)))))) (q (q (q (q (q (w 0x64439188e510fe 0x19944cd80b50266 0x4bc05e8491038e 0x3394219831d0016) (w 0x49c59940bd800e 0x11fc11f8cbd0252 0x4b4387870b0bf2 0x4941b38369047a)) (q (w 0xab449f8f44824b 0x35f41de8e030d4e 0xcdc4bf8bdb0b4e 0x1e5c092899b15aa) (w 0x141438f88e311de 0x124434d84a30046 0x2c05e872f0ece 0x1644194831d05e2))) (q (q (w 0x224012800719ca 0x8e003832b0652 0x1d4c35180e912fd 0xccc0428087066e) (w 0x2f64718ad50576 0x21c6ab83330429 0x2f44cc89950576 0x25fa05ec8e315aa)) (q (w 0xcdc0a7846b17b6 0x21fc15d8191010a 0x3a64718ad511ca 0x355c54b810b00f9) (w 0x9dc15d8343096e 0x24344cc8979132a 0x2f433280e91322 0x124438f88e315aa)))) (q (q (q (w 0x2c03381b302a6 0x33942c88433063a 0x19e0118025000e 0x4e409b803f1215) (w 0x2a6c6aa821d0f6a 0xd9c1b487590eae 0x239447788230f2e 0x10cc1788c0d007f)) (q (w 0x19c005871f09ba 0x266c003831d19ca 0x2cbc09a81f280cf 0xcdc15689831216) (w 0xbc46148f0f1e3e 0x23bc3cb8a9f063a 0x1cbc011800b0e3e 0x266c003802500ce))) (q (q (w 0x260c34d80de804b 0x71c35387530c92 0x3d40428087066e 0x22743cb81910e5e) (w 0x1c7c47688ef0576 0x3d418e82f10016 0x8c0038ce5004a 0x32ac011c99b0922)) (q (w 0x16440118e8b007a 0x1c18e8e1f19ca 0x132003c023055e 0x1fc025898504de) (w 0x266c5cb8bc68047 0x1c4a98733130a 0x2d41508e15009e 0x96005872f0922))))) (q (q (q (q (w 0x1ebc03b8d4d0f0d 0x2ca46fb8c5905e6 0x259c4e9897f03da 0x48c2d5894d132a) (w 0x1d6454d84911a7e 0x23944718aaf1452 0x387c0038b970e3e 0x9441cb8c26807b)) (q (w 0x14142c484d50ece 0x24c01184908097 0x1cbc399804b007a 0xa842484023804a) (w 0x16941b7403d8e5e 0x12e3998e1f1ea6 0xf6011803d0e5e 0x328c2fe80f909ad))) (q (q (w 0xf43b3804d894a 0x8e2c480230a32 0x73c31885810e0d 0x2aac08b82f11732) (w 0x2e5c3b3804f00d2 0x254c26b8733000e 0x8c003851d0b12 0xb0a012c00b004a)) (q (w 0x9201ec72f0e66 0x12e397803d0096 0x1c2c0318e1902d1 0x83c1d68c8d1e96) (w 0x63c1968b99040a 0x5240a28aab022e 0x1ccc06684a50bfa 0x1474012804b0ece)))) (q (q (q (w 0x8e2c480070046 0x25344ab8d6b12b1 0x166439782c8804b 0x162426a81610bea) (w 0x14140458e430e66 0x12e011803d1c2a 0x297427e85991229 0x2740bf8b4080cf)) (q (w 0x2aec27d407d87b2 0x8403e891480ff 0x166403387b118ba 0x2ec1d6803700fe) (w 0x162426a87330096 0x14140458e43000e 0x1e01e8e150046 0x19c56680471491))) (q (q (w 0x68478a83550572 0x85c01b8e1500c6 0x135450a83970116 0x1c04b85890a0a) (w 0x1062003c023007a 0x8624887330fae 0x1d9c2c485190099 0x16641428e02807b)) (q (w 0xe5c2fe85f7093e 0x1d9c39782511c86 0x8c0458e150e66 0x8428284d5000e) (w 0xa0408b404b8b12 0x1a41cb83e51556 0x1ccc3b38a15042e 0x14142c484d51c2a))))))) (q (q (q (q (q (q (w 0x8401180070096 0x3f40348aaa8097 0x1624075803d0176 0x1c010804b1c2a) (w 0xe342a440078046 0x5446d40038006 0x2d0459081f518ba 0x2e141ec8cb3013e)) (q (w 0xadc248402394ba 0x88a003c0070e66 0x1dc056403d84d2 0x1d74384404b80a2) (w 0xbcc1338e6b047a 0x1bb4312404d866e 0x3e46bf85fd072e 0x2aac2c489b509aa))) (q (q (w 0x27e415e896c80a3 0x1e6a031c99b13ee 0x158c2b94067981a 0x1f63e286e680d3) (w 0x288a03fc73313bd 0x1cbc03f408782c6 0x1f6132807c80ff 0x18c401d83d91b51)) (q (w 0x24fc04340938a1a 0x32c280408787b2 0x1b3c0b14097810e 0x13ea043c087012e) (w 0x35f44ea4097835e 0x2b668e87c4813b 0x1ccc24887d711d1 0x1562af8054817b)))) (q (q (q (w 0x220425e853f03a9 0x25f435d826d0f5e 0x2202065c8231386 0x32e06584b11912) (w 0x26144d68a070189 0x18c47328673137e 0x32c3898ae11a2e 0x23a454d8af30d4e)) (q (w 0x238c4118a291dfa 0x1b6438f860b11ca 0x1c609899b12da 0x387c05e807f0922) (w 0x2f0427040bd8e66 0x23947838efd0962 0x1c248871f1c3e 0x25b405e8a0b0e66))) (q (q (w 0x140a05ec00b0e5e 0xa542cc83bd0356 0x319435386b90d76 0x269c49784cd1222) (w 0x21642e389c312fa 0x316620872111d6 0x23244d8800f1909 0xf42065c93b123a)) (q (w 0x26b448c8a07092e 0x1ebc4318851126e 0x2a6c06586bb149a 0x23ac42c87930eae) (w 0x3034620872115e6 0x182c2e38af3018a 0xab4157899b09ba 0x124439986d9000e))))) (q (q (q (q (w 0x2f403f802101d6 0x24641798b0e818b 0x2394557898512a6 0xb92065c2b90e3e) (w 0xbcc1338c230ce6 0x26144a98c0d16ea 0x1c74472882313ee 0x26fc25880cb1882)) (q (w 0x84062899b01d6 0x1fc00387330922 0x158c59a4021817a 0x3ac46be407f8962) (w 0x8463c40bd939e 0x86005872f0e66 0xe3a040c0810f55 0x352062c6cd021e))) (q (q (w 0x30cc0178073014a 0x32e47288e31452 0x3360108e130921 0x12c435c80c5098d) (w 0x27a44df89f70aae 0x29a40038af318ca 0x3343aa88e510fe 0x1c7c4cd84910042)) (q (w 0xdf2003c72f0016 0x1cbc76c40218d56 0xaac00340c58e66 0x9206ac0c5019b) (w 0x1cbc39982b30346 0x3540628491000e 0x5543d882a8804b 0xad41558e150ed6)))) (q (q (q (w 0x14140458037034e 0x356003824b186a 0x29741a4835b0f61 0xaac15a80d501ea) (w 0x38542c480070e5e 0x534566811c81ab 0x5842f985fd0b72 0x37e28284d502aa)) (q (w 0xad43d8854d09f9 0x37c07a834906b6 0x385428280d5019a 0x1cbc3b58589004a) (w 0x3b62062c0c5000e 0xacc0d140d58e66 0x11ac08888c881bf 0x34fc4258b010452))) (q (q (w 0x27542d389c5013a 0x3a606680d4813b 0x894123815b00f9 0x20d449b89191892) (w 0xd8416d82b3056a 0x2d1c3cd8115051e 0x12442d4807f01be 0x29a44688793168e)) (q (w 0x171c38d88e511d6 0x3144df80d5000e 0x254c4fc89f7192e 0x3d6405a40df81d2) (w 0x35401280df0002 0x1ed4258883881bf 0x1e6c1128115106a 0x238c23488af0f6e)))))) (q (q (q (q (q (w 0x1c6c5278b6b11d6 0x37c01d8a0b13ea 0x325c4fb80e912a6 0x1c1b089bf13f2) (w 0x9426e80c50b8e 0x9639780d5051e 0x107433a8d0d05d9 0x181c2ac87851856)) (q (w 0x2c0c03f8c470192 0x2abc411887f1846 0x31613385a714d2 0x31c03b80530089) (w 0x1a022c26d0962 0x23844c240538566 0x5b2063c96d1c26 0x166406540d58ca2))) (q (q (w 0x13744708a270682 0x25ac03889168197 0x27dc2b48b4680e3 0x27e401289e90e5e) (w 0x77a06fc00b004b 0x1c3b486c30d2a 0xe60b5803881d3 0x2d7c74a81fd1531)) (q (w 0x23942b1855f155e 0x3d625887211626 0xe65af81810071 0x21c451488131c1e) (w 0x134207cc64b10d2 0x2c7470782fb03a2 0x1dc31387810302 0xfcc0ff82990406)))) (q (q (q (w 0x132403f819f074a 0x424325834101f2 0x3f602d84b1000e 0x3f2085c2cb000d) (w 0x2bac07a8037028e 0x192c0d686071b36 0x16c25884c90742 0x1c06f810901f2)) (q (w 0x336c409803881eb 0x58a01cc64b0e2e 0x12c401c80f51b36 0xd0406f80070212) (w 0x26b439989850922 0x27dc48c8ec512a6 0x2c15980e912da 0x37c00381090216))) (q (q (w 0x128c1a44039937e 0x162428280510e02 0x1c3b481090072 0x124201cc0df0c96) (w 0xacc028c733018e 0x26b201cc039000e 0x220447289f51d22 0x36ca074c4b11416)) (q (w 0x2c08480e90e66 0x37c39789bf000e 0x2b32074c4910072 0x13540298c270066) (w 0x3a42c485051c2a 0x1c06f81090216 0x124439980c70072 0xafc003403380a6))))) (q (q (q (q (w 0x348a019c0330073 0x26144b689190682 0x12dc029810b172e 0xcc4e784910b4e) (w 0x3b4c019c7330072 0xe600382ab0e66 0x14e7318a0b142d 0x13242628c4700a9)) (q (w 0x29a45578b9118b2 0xe402840558962 0x1d409f813a8073 0x33fc3ec8b23020e) (w 0x1324623828318ee 0x29a45578c590f9a 0x158c2af88e511da 0x16c2588b130e42))) (q (q (w 0x1814077405184ce 0x210c41c88130192 0x1324061886910e2 0xef403c8d73073e) (w 0x31443a8bdb181e 0x310460989cf0b4e 0x16c133805300a2 0x254c4df89850962)) (q (w 0x542e3800706c2 0x246401c87330066 0x334c019893713ee 0x80c3224075800e) (w 0x129432480b90b1a 0x1c0a6876b048a 0x2c6c11a89ce8173 0x1443188c41094a)))) (q (q (q (w 0xcc1b080151232 0x1c01c876b0b8e 0x2e629380b880a3 0x2c740c380810f0d) (w 0x2ad47078c330f46 0x28a403f8c47074a 0x238c5348aaf00aa 0x18141a0872111ca)) (q (w 0x31044d68d9f0c0e 0x3644fa80510172 0x263401c80330682 0x254c4fb8ec5137e) (w 0xcc49b8075051e 0x129406b40518922 0x18c47318c41148e 0x1cbc028800a80ab))) (q (q (w 0xdec0ac405181be 0x14143b587510692 0x57203ac589000e 0x2c1c2fe81630dfa) (w 0x1d4555874f0296 0x1c2c4876b0a0a 0x398c57f8c4080eb 0x2ce44d6407f8c62)) (q (w 0x110c1a480430406 0x15043d18433087e 0xef403c8b0b0f0e 0x2c943038bd9181e) (w 0x31646118ad5188e 0x23944718aaf10fe 0x169c48c89f7126e 0x12444e784b700a6)))))))) (q (q (q (q (q (q (w 0x1ccc4c282670e5e 0x9405189530b12 0xcc02880070072 0x15428c8e9e8087) (w 0x16243b580331882 0x10c3904053800e 0xe4028802500a6 0x2d441de8a5a8087)) (q (w 0x27d419789ad184e 0x13544b6839f01b2 0x14c021850500ea 0x24dc4fb89851232) (w 0x1cbc01980250146 0xe402885890e66 0xa32021c00b000e 0x1a6c036826102fa))) (q (q (w 0x162408b83251556 0x14600383230066 0x383c69581870f5d 0x31645148787156a) (w 0x23944718b91008a 0x1044e7807f0e42 0x24dc258826d0682 0x104066896c8083)) (q (w 0x27dc4df89851232 0x9439982c100a2 0x1244003872f0066 0x1e00580390086) (w 0x6a44fe402593fa 0x288a019c0071336 0xe9c4304039835e 0x6c0de4041930a)))) (q (q (q (w 0x2b5408f81928087 0x5c2022c71f11c6 0x2fc435386c50282 0x16412f88110d06) (w 0x17940b140518ee6 0x143425285c30bfa 0x16c6a2886080a7 0x239400d898514d2)) (q (w 0x6c0de803280ab 0x15438f405b9516 0x15600389fd1232 0x1c7c472801b0081) (w 0x27f436c8055014a 0x1064df800712a6 0xc3c2ba805d0dc9 0x106020800a80ab))) (q (q (w 0x1c7c4c2805f11c9 0x27f474d89e919ba 0x2b4120804480bb 0x29a447184af104e) (w 0x1c7c47588d111ca 0x21c76d8e4080bf 0x402f89cf0072 0x120464982b3126e)) (q (w 0x171c38f88e51516 0x1c4fc89fd07d2 0x1d542d4803880eb 0xa2c51b8297139e) (w 0x349c66f8b7f0f0a 0x238c5458a291926 0x1c7c00389fd11ca 0x1d44b68ec500aa))))) (q (q (q (q (w 0x254c02089fd13f2 0x4ec48c4055800e 0x1d615982b5126e 0x121c6528291043d) (w 0x337c5bf8a37052e 0x1f34514807512da 0x1e143ec8ba711da 0x23945458c931a4e)) (q (w 0x2e744fc8db911c6 0x15405a8953135a 0x171c1b0804113fa 0x312403e4055800e) (w 0x62c0144075805a 0xa2c30c86e707ea 0xd2c61e8c39146e 0x1d5408a883100ea))) (q (q (w 0x349c6898aa70f0a 0x22bc00d84811926 0x27e44fa8a8b11a2 0x239447588e313fa) (w 0xd842e383e90e3a 0x10402a803b12a6 0x15842d84029800e 0x38c30c83c707d6)) (q (w 0xb462482250dce 0x42016c757022a 0x6341fc81210096 0xd2c61e8c39146e) (w 0x20dc3ed8ba7005a 0x1e1408a879d112a 0x1e8c00f87a70f16 0x1f346498d270eae)))) (q (q (q (w 0x6c4688859115e 0x23ac4768a691516 0x344c5b58b9d11ca 0x26b44fc89f51b72) (w 0x15401d802913fa 0xd842e3804112a6 0x16c4724011800e 0x7e00389fd0e3a)) (q (w 0x10840498263139d 0x2a2c0fd8c931a4e 0x27e44fe88e5153e 0x1c7c00380b51336) (w 0x1040088953003e 0x1c02e4011937e 0x2c4df801112a6 0x129432487048023))) (q (q (w 0x34ec11488c8803f 0x12dc69f8d7d023e 0x38cc5df402995aa 0x3a7c00a8a47021a) (w 0xb63248519048a 0x10625286490225 0x12e0148a4d1af9 0xb425286451c9d)) (q (w 0x29f202ac7730c92 0x16e579813d149a 0x6402ec0a90379 0x238a03cc00713fa) (w 0x156c38f80bf1c4e 0x169c25b89fd13d2 0x389a03ec007139e 0x23d46be88c50056)))))) (w 0x1a4c0598567117a 0xae2d384b70c22 0x24dc0b7804d0379 0x4d9336))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107503721),(1,57491017589530227767362684238569095214),(2,589330793994158899296353190058),(3,253),(4,41875550202669242965765866131136118933),(5,120),(6,7932973739093930516628),(8,1736884),(9,7646768033199679514113987288834078),(12,15704498285),(13,229256563482677),(14,284381912989070790652692477252286387857030728688844824),(15,77380144857966264375320777),(16,102266796122219),(17,589329282431033491740064931931),(18,124),(20,124825723423320614929883209),(21,20771459333917888363187821446858973228),(22,596756922703661779535015714984),(23,8458532361097968116098695065485336),(24,1396215950244241467),(25,208922914324533),(26,7969952816527339593890),(28,1040455223410761818),(29,16108011625),(30,218257487732787),(31,7646928980213795857930906325467196),(32,4888650045273899179627744626827432),(33,229263945998389),(34,309521583037504731134168498204),(35,131957033337000),(36,117660630564955),(37,1022656044618211719460466270238),(38,40047780603588996301823935093884231725),(40,933479636072791643755235319933),(41,633898146565729627676484378817),(42,596758434082319744704135569576),(43,554661822215569208823308312640),(44,8892393616748611903657),(45,213862192996417),(46,1058414640029827125),(47,170161290326075284342504877866368612245532),(48,13909232373584240123928),(49,131957100380342),(50,873797844385112213),(51,105565599441003),(52,4464521940138549551129),(55,141304157438144),(56,846818694613124729513980969051),(58,7464206541841990606509499367129116),(60,66527769198645),(62,67707741649879916148998235),(65,1711436585058967629),(66,123159664509019),(67,8671010169866900021431),(68,1013427027637010588),(69,1013428677844066463),(70,873787398823288983),(71,77380144799411771429953708),(72,1080981565830029374),(74,141304157569216),(75,1013428677844189274),(76,7158160948402228273300),(77,105565331456152),(78,594275904210296398999953653851),(80,69823399142073763710132376),(83,64382384290980105672786084),(84,563016480854597685),(85,175926223011871),(87,11275214953),(88,737338),(89,1711436583984865309),(90,16107765865),(91,8781713157803979694253),(93,1013428127954231497),(94,128658297241691),(95,207264452149279),(96,1532010),(99,123157786050651),(101,933476613352369207602735144990),(103,5192893613644031880424195819307160),(104,873801142920011931),(105,113945870666635719855218718),(106,8523404686582139658409),(109,1396163717200535577),(110,14020088499305101828141),(112,8302025743848535482519),(114,8117540287063193460898),(115,999920077112557658),(117,8892371098751414640823),(118,22971952030670855738851349),(121,105563922063512),(123,8301994212603360493704),(125,1441187618913386527),(127,13909137798541821231135),(128,15906611389),(130,4132561623149070229532),(134,8892371093803075444872),(140,126941823182455337808035892),(141,100616455331999),(143,188022327492639),(152,10330861268555635359764),(168,72846488553457669969150128),(171,4464621025928227291209),(172,72846082639509208333557920),(175,8855301948775836131432),(176,8855410051111624179909),(177,123710025162926),(178,12618257545243847745591),(185,8892344074954492879025),(186,8560068465856640999560),(194,1396172513293557801),(196,1878069770197835836),(201,2535600808243238757451108337303580),(202,15435964521),(203,113813212455002),(205,77380144655277889911382176),(206,123709890928730),(215,123710025162842),(216,123710024704090),(217,8117540287063461896354),(219,4827797864399374831678445520765096),(220,6166585413867124914234221310279688),(222,1925178),(225,1053955576127045723),(226,927853687049044059),(228,571996308344734793358038712472),(235,60149798141751235689260992635097923612),(236,477902286040486009566215258268),(238,4612231011163078926395),(240,127558852796607),(241,4612190481514137747484),(242,1058459173606678686),(243,8892389116999288594608),(244,60149757574452521456090038366347034652),(245,108203325449516938120609833),(246,170427993727023),(247,1711473423597674588),(251,563016481458970727),(252,6287802016356599338205893626224665),(264,138554170097755),(268,1878057675569782834),(269,1925210),(272,8376890206742089915327710081785879),(277,1040449724912836761),(278,8892375605648637223070),(279,127558852419759),(280,100067035119783),(281,127558852403371),(283,37783396411907901363773465),(284,5192853996842175023676933530714271),(285,1035930181091246174),(287,1004420378473513051),(289,1540278906819960863),(292,4464548966133219688507),(293,1040455223410860239),(294,1013428127484199065),(295,13909408034862576345152),(297,1013428127953944724),(298,20771276762517267408911152312297668661),(299,1013427027637084332),(305,7584014415),(312,8781713157805254959274),(313,126941823182454238229299252),(314,71334740884036637108551881),(315,1008923977160843328),(317,846781818058692019773199941698),(319,128656552321223),(322,8892371088304913178782),(323,14499703854018851078172),(324,871582634145447629604751392860),(328,8389501018),(331,215511863255070),(338,208922913775708),(339,66498890031610685111419036),(349,123159664353342),(379,53332421386299),(397,9298023806544864845878),(407,1085494518219448521),(423,77378779596215884910428319),(431,15385080012813586153546),(446,12483739758),(455,1765462737083285569),(465,131407411994782),(467,15385147569005946118168),(468,131952670105653),(477,1008906378532102207),(479,1531274456948449348),(485,208919759659100),(486,14021056788617881100317),(506,6912958543),(507,1711436585058607149),(549,105564391481393),(567,50033618067515),(572,127558852665547),(583,990910129816936596),(588,70126220865768382243831944),(601,31132976175410885589000222),(602,1008923978503028819),(614,954868686601961556),(625,8634085149369223168093),(634,878301993499820183),(645,8265096208206829166646),(662,58830785093723),(665,1040424983753687203),(679,8265105231898758324310),(744,12986944728738600452127),(756,1697925783357997085),(776,4132561623149539852316),(835,111225344864161332294426697),(847,138554573168874),(849,1040435979809480854),(866,132507192090782),(874,1013428677709832349),(880,71335294173754012357468323),(892,113262651236539),(895,1697925786579460155),(917,479136183784248833237107495046275626401817),(933,105565330874459),(961,216058464321554),(962,216059135492124),(969,3481897),(971,3547457),(973,7584178238),(979,222656205258780),(982,3416427),(983,217708537167902),(986,29017724957496355705962526),(998,3514649),(1001,77380144857966262831554733),(1007,227055728476210),(1008,128656686538949),(1017,1711436584052072507),(1032,8892402623947866644649),(1036,3449143),(1046,22971952030670855738851356),(1047,309507981736482249234144673822),(1050,23576414949485369715179550),(1062,1085496718316200105),(1072,1531994),(1087,3416411),(1088,229254751731762),(1096,114857250887196314448920600),(1102,3514721),(1107,11437373184502000967718),(1111,3481959),(1117,3481963),(1124,33854018603831621241389086),(1128,3481969),(1136,6308716599),(1140,105565600006238),(1147,68727597793340),(1182,4612231016111619711035),(1201,114856217869528184902123612),(1216,1071984270166909123),(1252,126457259958377),(1263,131957100380346),(1265,1044962121640239302),(1272,123159665131702),(1285,15705358435),(1287,114855848934646710711058518),(1289,206716307120231),(1293,563016481123401820),(1294,215509513912350),(1299,7382458423),(1300,3383607),(1301,3088695),(1302,4464575970687882510377),(1307,2878034374362090684444),(1315,132507192058014),(1318,213862461562910),(1326,1040449725718405270),(1332,3416405),(1339,3407993),(1344,11437954221423309840439),(1345,6510305342),(1346,7583834159),(1349,3416445),(1350,3121529),(1351,68727597662268),(1355,227054990278735),(1357,647230),(1358,37783396411924394440900668),(1359,3449209),(1363,7584145470),(1366,6912745519),(1368,72846562344937564031951017),(1383,72846488539946320928448670),(1386,3383639),(1391,14020390289410685100117),(1395,53332152901687),(1396,1396242891365900343),(1397,1085495069049020623),(1401,6107439135),(1402,9445602263833278406807),(1403,10330505466592283009044),(1412,1085495069048692899),(1416,1711436584052072501),(1422,213310356422684),(1427,1711473424000327788),(1443,7584178270),(1447,12617996332616565317657),(1449,3088727),(1452,1008923976758190138),(1458,13624737989),(1462,792319408096315425963318427708),(1463,12617996334815924117529),(1464,36573843403010711197589529),(1466,7382507579),(1467,4464580490782197825604),(1468,1957950),(1469,25569468520),(1470,1071984270166532259),(1471,170427993727007),(1474,1040453574143418569),(1487,633898146676441619514552549552),(1488,8633941019887496151101),(1491,1297089473536073756),(1492,14965760055),(1494,1612345848116297807),(1495,5838921759),(1503,72846562326919315621159088),(1508,7382769755),(1509,7181492318),(1511,1711436585126076507),(1521,6510010399),(1523,3121273),(1525,1711436584387518493),(1528,132507057873052),(1533,68010194893611054252171423),(1535,12617996332615760011289),(1541,1008923970718392411),(1542,12886425663),(1545,1085494518890553545),(1546,128106796474565),(1550,1085496718383702182),(1559,2878034383708946268188),(1561,170428262178838),(1565,963870383198134326),(1568,109962438058089),(1572,7583703087),(1574,14056842373115293614154),(1577,100065961246871),(1579,6912696367),(1580,1878059874593038386),(1584,123153691680859),(1586,6308765755),(1587,770095),(1594,1085496718383702214),(1609,1711436585461260333),(1611,16108044399),(1615,193520556802127),(1616,1040449724778659998),(1617,633893310309008307953239031960),(1618,7584047183),(1634,99517682000020),(1635,7583785007),(1653,138554371817629),(1656,1013430876867567764),(1671,1085496718316462281),(1674,563016480049340469),(1675,170427993702447),(1687,170427993702431),(1692,3542180233401858375710),(1695,6107619390),(1698,1531292598890307604),(1700,1711436583985127484),(1703,70126220906305177406480579),(1713,7181492286),(1716,1540284404982276166),(1724,9298113881829974696000),(1726,7382720599),(1738,1013427025690697876),(1739,8302025743849005645983),(1740,1058473471284469929),(1741,132506654728361),(1742,77380144799411771899814089),(1746,8892398125847408255189),(1752,8560329700476840427718),(1754,1441211808504856621),(1755,8560329705424709935299),(1761,1711436585125814331),(1773,1540287703517159497),(1779,1711436585126076501),(1790,6913007695),(1792,68727597793372),(1796,62129588412503),(1798,1585335794821455952),(1799,170428262178854),(1800,563016480854868028),(1807,105565600006207),(1808,9298167936026860560442),(1813,1071984270166646959),(1819,968380583385489559),(1824,1711436585126027349),(1831,123709890928812),(1837,1008923977161588846),(1838,1067474619869798548),(1841,126455112474729),(1842,4132548110150694977566),(1849,1878069771338784859),(1852,633898146676441610717519790248),(1855,1071983719337189542),(1861,990910129817165977),(1865,959373385405841557),(1869,123159530414173),(1871,72846082657525255842046111),(1880,15705358447),(1890,12215287859),(1895,102265185853589),(1899,111225787599531549674766384),(1900,131957100331190),(1901,138554573144173),(1903,116556621914203),(1905,105565196886077),(1906,1013430876733087897),(1908,8892375605648972603550),(1913,1711499815500619836),(1915,918837140468826260),(1918,105565600006254),(1920,1711473424000327772),(1921,4888650045273936068615042003173552),(1928,128658297061558),(1931,8265105220907736416314),(1933,1697989016618508348),(1938,109959283810407),(1940,9298240000219713241181),(1941,206723622436985),(1942,13909853954454651879549),(1947,114855775120615281863065665),(1948,1071984270166769703),(1953,842268249215500451),(1960,12886392926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x111c21d8c4d1621 0x12944cd804d0056 0x12dc2d3807d00aa 0x18c46208d0f139e) (w 0x1a0c00c866500f2 0x27e44fe860b0022 0x90c69f402b800e 0x12e56a84b70096)) (q (w 0x1dcc0a6819b0499 0x2bdc13e81b8809b 0x92c0268919001e 0x1f645d3804b139e) (w 0x1e9c3c28b1d100a 0xb4178830d135a 0x1e4c3e689e90e86 0x156c2b285671516))) (q (q (w 0x238c47689850aaa 0x2a450d88e511d6 0x27e44fe860b0e3a 0x3e0038361126e) (w 0x35f457a8a5d139d 0x9745df86a7148e 0xb402a8e4f0202 0x2f9c5e7404b8ee6)) (q (w 0x18c4620804b13d2 0x1c4fc89fd001e 0x3c77188f6801f 0x254c00889fd0056) (w 0xc13d400f800e 0x643618ab08007 0x2322015c64b0d06 0x35f454b811f18ce)))) (q (q (q (w 0x12e56a84b70b4e 0x2f3c2ad86830511 0x23b444e88e51516 0x58c71b84fc809b) (w 0x31d46cc8b7d1942 0x1e63258db70d86 0x238c56a82cb02c9 0xacc4b685a70e3e)) (q (w 0x16a435c875480fb 0x7b45bf8565146e 0x28a4059874107ee 0x27f447288e31516) (w 0x27dc38f807f800e 0x1f44e7850500f2 0x25b44fe80110056 0x1c7a015c0070566))) (q (q (w 0xac4f4859d009a 0x192c4fe895304be 0xae003800f13f2 0x2a2c019884d1ea1) (w 0x273c2d3871f11ca 0x6447b407d93f2 0x4403e850500f2 0x1c4fe8ee313f2)) (q (w 0x27a42ad8d1480fb 0x27f4015899b00fa 0x3e0038953001e 0x86c23c87e109a9) (w 0x6742fa80f301ce 0x1e628280788057 0x1f6472801b0161 0x1c4fe89530e3e))))) (q (q (q (q (w 0x16ac41a400f801e 0x2d1c3cd807f00ea 0x1b644fb8edb192e 0x1cdc00388eb11a2) (w 0x32941f485c706c2 0x23945458c930166 0x28da03ac9850e3a 0x3b8c07d8565150a)) (q (w 0x1d422581ef1336 0x1e5c01280b31926 0x329447288ef1516 0x254c05783a90e3a) (w 0x2dba03ac00f0db2 0xf646d840818b4e 0x2d4c04040938496 0x25b404989cf0e3e))) (q (q (w 0x146416589190566 0x28e00880750ca2 0x1d0c1318287071d 0x239454580b31926) (w 0x254c4e7871f0b4e 0x24c771899b001e 0x1d432880250146 0x1d6203ac0110a32)) (q (w 0x28e51483411502 0x3b5c2d58c49105d 0x1fc5a3879b0d0e 0x27dc76d8c971de6) (w 0x23444728a8b0db2 0x286a03fc00711d6 0x1fa054c68f0aca 0x6c4d689850e6e)))) (q (q (q (w 0x2d438e88e5004a 0x3c36c895300ea 0x12dc0018d6880eb 0x1742001ca830b3a) (w 0x2f2473982970dba 0x27a43c2855b0b3a 0x23b444e88e50152 0x2a2c0598c930e3a)) (q (w 0x1fe057871d11ca 0x1bfc43f8ad50005 0x1ac438f88e511c6 0x3544e780850d66) (w 0x156c2ce8157135a 0x1d4012807f13d2 0x3c4a9860b0022 0x254c1d480b08007))) (q (q (w 0x1d6001800f0db2 0x218460682b31db1 0x1d436c89f70f36 0x1c72007c00f0006) (w 0x944a9807580fa 0xc10d800e80fb 0x291c0a382388007 0x393c109820d0e1a)) (q (w 0x1924252802d00aa 0x3a7c362400f8a32 0x162016c5191022 0x14e3b980531b4a) (w 0x14b430884411c19 0x2fac03e8bcf01ba 0x23944768a8b113a 0xc4fa89530e3a)))))) (q (q (q (q (q (w 0x15600389fd0db2 0xfdc2d181e9146d 0x643aa87570106 0x1eb475889f7054a) (w 0x37f44728a8b17d6 0x1f600389fd13ea 0x27a438f89530436 0x1674026407f8006)) (q (w 0x398c12f871f00fe 0x27f400180550c62 0x6f2026c00713d2 0x1c7c68a807d0492) (w 0x266c4f4800312a6 0x1c4fe804d1dc6 0x156c17b825480ab 0x1344cd80550b3a))) (q (q (w 0x254c00884c113d2 0x1c4fe800313ea 0x1c03a89fc809b 0x27dc2cc8bca80ab) (w 0x398c792802d1b3a 0x254c008819d00aa 0x1343b9800313ea 0x27f402e895280ab)) (q (w 0x14c792405d800e 0x27d4008805d1cc6 0xd7a029c04d0006 0x1d5450d88e50a6e) (w 0x314c27e405d8e3a 0xdf4080820705de 0x16641598d9d011e 0xb2c6b18bcb0666)))) (q (q (q (w 0x1747318f2500b2 0x3ac450589f70032 0x27d4008850500a6 0x1343b989fd0006) (w 0x20d2029c00700aa 0x273c1b0828f023e 0x2ebc009888080eb 0x24dc03a896d1d8a)) (q (w 0x34fc6ed89ad00a2 0x238c35e86bf15aa 0xc4fa871d0eaa 0x273c25b85a7009a) (w 0x254c00d805500a6 0xb2009c00713fa 0x398c79280591b4a 0x1c7400988e4805b))) (q (q (w 0xc4fa8011005a 0x15402980bd009a 0x10c4a940118006 0x4e53b800713fa) (w 0x107c29e803d0fbd 0x2ac23287af0f6a 0x1e5c33b8aad1796 0x23f447a89011176)) (q (w 0x282c4fb80190066 0x254c26e80131d62 0x1342e3800313ea 0x27f40088ee31336) (w 0x2f4430402d800e 0x4c7588b75130a 0xc008899b005a 0x26140fb80c08023))))) (q (q (q (q (w 0x27e450988e50036 0x254c00189f50022 0x1a7a001c00713fa 0x1c0374011800e) (w 0x6e00380948027 0x3b6a016c00719d5 0x1c7104033800e 0x10e0038f28807b)) (q (w 0xc6a026c0071121 0x1c6bc4051800e 0x26003800880a7 0x1d62003c0070421) (w 0x30bc6b140558b56 0x2324069811880b3 0x1d5463380bf193e 0x23b444e8a9f0b3a))) (q (q (w 0x315c69c406f8ab6 0xd3a03ac33701fe 0x14140ac85f702e6 0x1f62dd81470ee6) (w 0x30ec6be8a2712fd 0x16bc1a2875880ff 0x32940548a368107 0x259c1278964810b)) (q (w 0x1161e68044811f 0x275448f808112e5 0x1561a28054812b 0x9e4001c0030015) (w 0x2ae15680028153 0x2622056cc611c21 0x261c49481eb0436 0x2eb42b780588163)))) (q (q (q (w 0x27a44fb83030602 0x282c152874313ea 0x398c545821b0032 0x2ce157800280b3) (w 0x9ca02cc0590161 0x2c605489e90ab6 0x23ac4578a9f00b2 0x1660558f2b11ca)) (q (w 0xbe426e8337007d 0x7745458dc3088e 0x3cac47280b3130a 0x2b402c80ab1cc6) (w 0x398c02c898505f2 0xa01fc0250156 0x2b64cd8059857e 0x27a44b682371231))) (q (q (w 0x2b44c28003058a 0x6144b640ad807e 0x238c51489f5126e 0x9405689851e56) (w 0x65c13f403f807e 0x3b3c073821b0fc2 0x25e0d7808b012e 0x86c4b68eb1144d)) (q (w 0x13544c28097015b 0xfc282819d09ae 0x370c19b8b6c8173 0xbc10c81f8817b) (w 0xdf413683411c1e 0xbe02a83f512da 0x261405c84dd13ea 0x23944718a290156))))))) (q (q (q (q (q (q (w 0x15940f140bf8e3a 0x3063f98dc30ace 0x2064707860f1df9 0x27d44b680c111f6) (w 0x7c415f81951336 0x1b5405f89c90112 0xfc28289850172 0xa9a05cc0030156)) (q (w 0xc0bd81771c9e 0x2e605c8024817f 0x67426b809709a9 0xaac00140978a0a) (w 0xbe405e81dc8183 0x2a2c06089851336 0x1c7447288ef0f2e 0xfc04b80b91cc6))) (q (q (w 0x25e0568984807f 0x1dc50e8c590f05 0x16a468b88c90306 0x9b45138e0f1866) (w 0x24e44b7823b00c2 0x261437f8055005e 0x238c51484dd012e 0x2e4731871d11ca)) (q (w 0x1c7a01fc025007e 0x158414840619e5a 0x26fc17c8a8f11ee 0xfc060899b130a) (w 0x34bc3da4077804a 0x742598220812f 0x383c61986b50e8a 0x2f8c49e8dfd04da)))) (q (q (q (w 0xdf44df8e9b18ae 0x27d44f4898512da 0x23b45458a29113a 0xfc38f88e511c6) (w 0x76054836100ee 0x2a46a480ed1a89 0x345c54d8096815b 0xd041368a2911c2)) (q (w 0x238c514802f012f 0x26144b6871f11ca 0x137400e85c713ea 0x2a747a8401d80ee) (w 0x62403a402f9336 0x9b4017871f11ca 0x26144b689bf05f2 0x7470f89f51336))) (q (q (w 0x1dc01f84dd004a 0x26f425a8044803b 0x1464072402f939a 0x28ac06d403f8006) (w 0xb2c48c40458e3e 0xd045168937008a 0x26144e7896d04da 0x7600e80c113ea)) (q (w 0x184203ac3370bd1 0x370c6b18db5088e 0x1d454587971e02 0x26144cd88e511de) (w 0x3034553871f181a 0x76012801d13ea 0x14a03ac6ff12e5 0x13203bca1b1b86))))) (q (q (q (q (w 0x3c02026c9170ab6 0x3c6c38e40b998c2 0x30e7728002817b 0x1a9c1de8f39114d) (w 0x25fc3aa8b4f17fe 0x3164858b5912be 0x245c4848ae71225 0x114060896c8193)) (q (w 0x2b5406280c9139e 0xcbc38f88e31452 0x7432480c10582 0x379c48840cd8006) (w 0x1ec06540d3922e 0xf42858c3301a6 0x2a2c00e82a50032 0x1c7c4718a2911ca))) (q (q (w 0x7406082c11a1e 0x25aa01ec003019a 0x1c7c4e78045011e 0x2b5401e80c50192) (w 0xb0438f88e31452 0x19241b080cd0182 0x136201ec003003a 0x39e4749840307fa)) (q (w 0x31d471581a507a6 0x1924361884d183a 0x1ae4395407b8006 0x9dc72d856f18ce) (w 0x26146e183011332 0x643a18ba101e2 0x2cc48c807b1e02 0x23944768a8b113a)))) (q (q (q (w 0x1b641f4832f0e3e 0x1ee01e8013003a 0x1ec030c03d00c1 0x23e197801c80f7) (w 0xaec13b82911b85 0x1c7c4728a8b11d2 0x1ec0478f171c3e 0x3a01ec061007a)) (q (w 0x2592007c003057e 0x1584067897d1752 0x2fc43a0814b0aaa 0x1b0c10d801f0d06) (w 0x7e6098773001e 0x1dcc0a381b1019d 0xdc22b849880c3 0xb412c825d004e))) (q (q (w 0x19245238acf177e 0x2c74526807e805b 0x1842b085651386 0x2614180802d0206) (w 0x15540788059002a 0x304c00c82a511ee 0x1c7c4728a8b003e 0x3041608773001e)) (q (w 0x7e001801d007a 0x393c5f88cc502a1 0x69401f8e930132 0x14646a78c1d045a) (w 0xb600184a50c92 0xac01f81b11dd1 0x14642528649033a 0x17f40a1823e8057)))))) (q (q (q (q (q (w 0x14642528d9d1946 0x17d40f086a280c3 0x694774811b01c2 0x14642528649007e) (w 0x434003802a80f7 0x1464059802d002a 0x1040db402b8156 0x3b7c3a0868302a2)) (q (w 0x1b0c63a8e2b0436 0xac05584a50c92 0x1aec0e981d6805b 0x20c257819318ce) (w 0x370c18089951326 0x23943d68a8b130a 0x1fe47b80f10e3e 0x3c0447b8edf1742))) (q (q (w 0x2a2c075802d0032 0xf4015871f11ca 0x26e2015c01f003a 0x14c2b0897d08de) (w 0x331472e8150805b 0x2df401f8e931c9e 0x192428c8d4f0d86 0xfa041c003094a)) (q (w 0x3a4a047c64916fa 0x1c241038e5d0a66 0x23c727817b04b6 0x353c015837d0d4e) (w 0xf425286490a32 0x2fc204cc003003a 0x31600185190daa 0x95c1058209014d)))) (q (q (q (w 0x129432480c502a2 0x3b9404d40a78006 0x3652062c003033a 0x326001806b198a) (w 0x19240648b790e11 0x1c06240cb894a 0x7c0158099014e 0x283a015c01d007a)) (q (w 0x2a2c10d804b005a 0x343c38f88e511c6 0x7436c860b0cca 0x1fa04cc02b003e) (w 0x74015803d0072 0x158479b403d803e 0x2a2c780803d00a6 0x1c7c47b88e51742))) (q (q (w 0xac00f80990032 0x10411781b6803f 0x1924361815118ea 0xb04001402b894a) (w 0x10637f8984807b 0x138c6638e09005d 0x2712017c0430a9e 0x1584021c9850dfe)) (q (w 0x27c1d1802280ff 0x24a011ca5d010e 0x28c03a40938a32 0x238c4f889850a0e) (w 0x2da04cc01f0e3a 0x22427a81c50d9e 0x3dc0b185bb0daa 0xf645c28a5d0176))))) (q (q (q (q (w 0x25fa044c0030a32 0x27e485895f0102 0x25604a80a38dfe 0x238c56a80990112) (w 0x16400a80010e3a 0x30401e801f003a 0x2ba403a40898436 0x238c514801d130a)) (q (w 0x7c00e83d900eb 0x2de020871e814f 0x28e4718ad50145 0x1c7c05380b70139) (w 0x1994060821b0112 0x22600f801d0c16 0x155404ec0011435 0x141c05080e5057e))) (q (q (w 0x1144b840a18006 0x27e4010891d13a6 0x7c06080a1130a 0x22400e8019007a) (w 0xe474d82a48043 0x274c02f893a8073 0xb7c0eb40459386 0x1143558b470f36)) (q (w 0x3c438f88e50f5a 0xbc2e389f90602 0x2ac00089850602 0xfa400c82a51de6) (w 0x2394545803914d2 0x7c04480210e3e 0x7c76c402f803a 0xa92017c089005e)))) (q (q (q (w 0x2a2c01780430ac2 0x224010871f11ca 0x86c0084021803e 0x252008c021003e) (w 0x238c2aa8ad50392 0x438e80991436 0x1a0c00f801d057e 0x30416080110042)) (q (w 0x1fc3a0402f8006 0xbc38f88e51516 0x440108683003e 0x2e8403389f88023) (w 0x2ac000821b017a 0x2752010c01f0022 0x182c020802f8096 0x2ac000871d11c6))) (q (q (w 0x840118665003e 0x8e0108007003a 0x3c0405c80870059 0x438e88e51516) (w 0x7c008801d0156 0x286a01cc0210046 0x2ac00080459dbe 0x8c01080390032)) (q (w 0x40af4021803e 0x278c318815e8047 0x8400f83d90a0e 0x24201cc01d0022) (w 0x387c00f871f0146 0x8a02fc0110042 0x86c01c805f058a 0xc0088021003e)))))))) (q (q (q (q (q (q (q (w 0x86c03a871e8047 0x74010801f07b2 0xe65458b268043 0x2a2c780802d0435) (w 0x8c010871f11ca 0x7c4ef40218022 0x3992008c0210022 0x9b41a08d171a5e)) (q (w 0x25ca010c96d003f 0x79c2534023803e 0x97c03c8aeb02a2 0x7c4c1402d8c96) (w 0x17e00e860b12d6 0x3a4c2278bfb03c9 0x30743178e7f182a 0x13545b286810462))) (q (q (w 0x1b0c282824b19e2 0x17a033c003005a 0x17e38e88e31452 0x19942aa855b00ce) (w 0xb462086d90436 0x17a03ac011003a 0x1c7400e860b00de 0xd41ef84fa80ff)) (q (w 0x9743e986e10bae 0x1dcc28280671c9e 0xbc406380030d86 0x4406080750e8a) (w 0x31045bd821b003a 0xb600e8011005a 0x3104155825300fd 0x2fc434c82bf00da)))) (q (q (q (w 0x86c3328011005a 0xb600186d906c2 0x2bac55881e71e05 0x19e361864b04be) (w 0x182c4be801f12c9 0x182c0104075803a 0x1c744718a290db2 0x31040608665130a)) (q (w 0x8600e801100ce 0x260401b80650019 0x192c6cd8aeb16fa 0x360018bf10d86) (w 0x238c2b08a2900e9 0x34620871d1436 0xb401086830182 0x1b6410d86650022))) (q (q (w 0x7c4b3400d803a 0x182c025809f0043 0xb0456a8a29003a 0x86c332871d11c6) (w 0x164620800d0db2 0x273a006c0030022 0xaac006402d8096 0x1bfc011400d8006)) (q (w 0x199400e860b130a 0x1c744718a290436 0x1c72011c011016a 0x10600880b50082) (w 0x3600680c10045 0x260c2ad859d16e1 0x774037402392f2 0x1340118c6112c6))))) (q (q (q (q (w 0x1b6410d801d0c16 0x310438e88e51516 0x12011c00d0022 0xf7c01a81e504e2) (w 0x1b540458bf1050a 0xc36185050496 0x7442682af0046 0x2e7a002c0030022)) (q (w 0x2bac60e80130382 0x4e361864b00f2 0x1b643328a8300bd 0x1441b340239c3e) (w 0x89c10e8073053a 0x2bcc2cc88c909fa 0x266c77e88e91536 0x28a43cb80230a0a))) (q (q (w 0x310438e88e311de 0x182c0028e1f0026 0x1b6410d86650022 0x1d2002c01d001a) (w 0x238c5458a2915be 0x1994426871f11ca 0x7400686d90436 0x8744644013800a)) (q (w 0xcdc632836708da 0x1584029873f099a 0x743058f0100aa 0x23bc3cb86d90cca) (w 0x2a2c002898500ee 0x4c620871d11ca 0x1610d800d0022 0x28a469f802112fd)))) (q (q (q (w 0x1c7a009c01d0c16 0x213470f801311c6 0x4e36c8665003a 0x199400e860b0059) (w 0x310438e88e30db2 0x4410d80050026 0x2426a4005801a 0xc2828e8b19e2)) (q (w 0x26cc01489d48013 0x158402180090082 0x3405c8f010aaa 0x182c332821b11c6) (w 0x2d438e88e51516 0x1600e80050022 0x28da006c01f12e1 0x2f8c35c86bb0ade))) (q (q (w 0x344b6837d012e 0x28a4078801d0c16 0xc04002871d11c6 0x1400c8a1b0062) (w 0x23dc4c280c1007a 0x6439088e31452 0x1640088c41000a 0x14003400d8db2)) (q (w 0xbe447b4007801a 0x1400c89851336 0x6401c4007800e 0x140608ed8801b) (w 0x1c74472800d000e 0x140088007016a 0x26b40988936800b 0x212003c4d7009e)))))) (q (q (q (q (q (w 0x1dcc007400d95e6 0x160028024801f 0x26fa008c2c50005 0x4e38d88e5074e) (w 0x1200ec8610009 0x2a2c056401f8e6e 0x2a34152402194d2 0x1d2c4f440238e3e)) (q (w 0x2940094029807a 0x2947318012805b 0xc62aa83ca8027 0xa600e80b30051) (w 0x26644b5833b0575 0x1a0c01580188073 0x2a2c01884d68057 0x1060028f2b11ca))) (q (q (w 0x34404683330255 0x291c2f785d90196 0x3bdc384870f02f2 0x30c72785871cba) (w 0x1432480c91a9e 0x1ac01484a50a4e 0x149c03580410006 0x10600180110052)) (q (w 0x4c76f802b1c01 0x74020803d0db2 0x30a009c0290022 0x2a2c01480050062) (w 0x4c620871d11ca 0xb400e40298022 0x440098c410db2 0xa009c0250052)))) (q (q (q (w 0xc4c001402982ee 0xb603580028057 0xa018c06d0005 0x2a441640419dee) (w 0x13636a80028087 0xa027c1b30005 0x7640014035806a 0xce39b80328007)) (q (w 0x272028c0050026 0x155401980538026 0x140168011091e 0xec02240118026) (w 0x7400880510026 0xce76f8052805b 0x286c00e80111dbd 0xb4009822b016a))) (q (q (w 0x74028803300a2 0xf402440118022 0x94059801d0022 0x27dc758805c8023) (w 0x2044b640139416 0x82016c919139e 0x2ddc4728201088a 0x1416d871b1c22)) (q (w 0x15843a084b10ac2 0x8638d88e51516 0xce0088c0b00e1 0x7400f80190025) (w 0x2a7c05888608027 0xee1b080050e36 0x155409687cd000d 0x1c7450d819b11da))))) (q (q (q (q (w 0x141403e824b006e 0x64002802b0022 0x4c007877300b2 0x238c56a802c800f) (w 0x74015c0110e36 0x7c01d80070182 0x7401089be800f 0x17ca003c361000e)) (q (w 0x58c72786f50dee 0x2df45848175039a 0x13401a80bf0332 0x8632585051b6e) (w 0x2c7402d804b13a5 0x16c4fb402d8612 0x3c44cd8309163a 0x1c744728a8b0e86))) (q (q (w 0x1c50d801d0aca 0x32003c01f0032 0x164031400d950a 0x7c00380358156) (w 0xf600689ee8077 0x13465184050125 0xf4282800909aa 0x159c2ad899b0612)) (q (w 0x6c50d80bd0aaa 0x6400380130022 0xa004c01d003e 0x365c02780370466) (w 0x1be40238161004e 0x92c0e484d5009a 0x10c0f889e90a0a 0x15542b3855b0aca)))) (q (q (q (w 0xd840608a1b017a 0x4400282db0012 0x7c00c80070026 0xba001c03b003a) (w 0xc2458e800d00b6 0x238c2b385651336 0x182c38e8a1b017a 0x7c00c80070026)) (q (w 0xaa003c003003a 0x7400180070182 0xa9476f801c8007 0x1c6c4728a8b003e) (w 0x1a2001c0250006 0xc402040078962 0xc02c8e628013 0x398c0558f10801b))) (q (q (w 0x3600f800d0006 0x352472080070209 0x21842b083a7077e 0x2a2c53480050cca) (w 0x2182003c71f11ca 0x15a009c0191c82 0x2ac04182bb0776 0x6e02c8011001a)) (q (w 0x1bac13a8009004d 0x1b240e18f4300c2 0x23c6a780290332 0xe428c84a5007e) (w 0x1419780ab0036 0x3400186310022 0x262ad855500b2 0x1c7c47b802d11c5))))))) (q (q (q (w 0x27a4010801f0032 0x159400480171336 0x182c00885670ab6 0x7402c86d9001a) (w 0x2400f80228013 0x238c56a80328013 0x34305871f00de 0x1b6400389be802f)) (q (w 0x158401140078012 0x2400e8007137e 0x4a003c01f006a 0x1438f88e51516) (w 0x2182004c9bf003e 0x3c060832f002e 0x4006800506c2 0x1c00180af1882))) (q (q (w 0x7c6308022800b 0x1554011400f803a 0x3c28c810d00f6 0x31040008015001a) (w 0x1c008801f0006 0x1c00880050136 0x580250012 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h50 h58 h59 h63 h64 h92 h114 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1077 6),Z4154,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1828,(R u57 Z2502 57)⟩,⟨⟨Z486,Z3735,Z486,Z486⟩,(R (R Z1292 u28 28) u58 58),Z2005,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,(R Z2221 u123 123),Z2903⟩,⟨⟨Z898,Z4081,Z898,Z898⟩,(R u92 Z1631 92),Z2360,Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R Z1874 u5 5),Z2630⟩,⟨⟨(R Z521 u67 67),Z3767,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u92 Z1353 92),Z2048,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z726 71),Z4029,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,Z2264,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z935,Z4098,Z935,Z935⟩,Z1695,(R u63 Z2390 63),Z3373⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3619,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1170,(R u6 Z1921 6),Z2666⟩,⟨⟨Z587,Z3816,Z587,Z587⟩,(R u92 Z1413 92),Z2117,Z2829⟩,⟨⟨Z768,Z4046,Z768,Z768⟩,(R u63 Z1547 63),(R Z2297 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u92 Z982 92),Z4117,(R u92 Z982 92),(R u92 Z982 92)⟩,Z1749,(R Z2432 u127 127),Z3424⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3670,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1210 u72 72),(R u7 Z1967 7),(R Z2697 u114 114)⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,Z2183,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z811 1),Z4064,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1587,Z2335,Z3301⟩,⟨⟨Z1035,Z4135,Z1035,Z1035⟩,Z1789,Z2469,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,(R Z2511 u50 50)⟩,⟨⟨(R Z496 u3 3),Z3746,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u92 Z1307 92),Z2019,Z2757⟩,⟨⟨(R u7 Z695 7),Z4017,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1496,Z2252,Z2908⟩,⟨⟨Z905,Z4085,Z905,Z905⟩,(R u1 Z1647 1),Z2367,Z3323⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3596,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R Z2643 u113 113)⟩,⟨⟨Z538,Z3784,Z538,Z538⟩,(R (R Z1374 u89 89) u123 123),(R Z2060 u72 72),Z2807⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2268,(R u92 Z3097 92)⟩,⟨⟨(R Z945 u67 67),Z4104,(R Z945 u67 67),(R Z945 u67 67)⟩,(R (R Z1718 u2 2) u50 50),(R u63 Z2396 63),Z3380⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,(R u70 Z1935 70),Z2679⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u92 Z1417 92),(R (R Z2141 u44 44) u58 58),Z2838⟩,⟨⟨Z778,Z4051,Z778,Z778⟩,(R u63 Z1553 63),(R Z2302 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u92 Z994 92),Z4121,(R u92 Z994 92),(R u92 Z994 92)⟩,Z1760,Z2437,Z3433⟩⟩,⟨⟨⟨Z460,Z3707,Z460,Z460⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2703⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),(R Z2192 u44 44),(R Z2885 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4068,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1610 u28 28) u64 64),Z2340,Z3305⟩,⟨⟨(R Z1053 u69 69),(R (R Z4140 u50 50) u114 114),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2473,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3569,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),Z1850,Z2607⟩,⟨⟨Z504,Z3754,Z504,Z504⟩,Z1333,Z2028,Z2768⟩,⟨⟨(R u7 Z703 7),Z4021,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1502,Z2256,(R u57 Z2926 57)⟩,⟨⟨(R Z919 u3 3),Z4090,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u1 Z1656 1),Z2372,Z3333⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3608,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R Z1904 u69 69),Z2647⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3791,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 Z1405 92),(R u57 Z2070 57),(R u63 Z2814 63)⟩,⟨⟨Z746,Z4038,Z746,Z746⟩,Z1533,Z2274,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z957,Z4108,Z957,Z957⟩,Z1730,Z2404,Z3386⟩⟩,⟨⟨⟨Z424,Z3645,Z424,Z424⟩,Z1191,(R u70 Z1946 70),Z2683⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,(R u92 Z1421 92),Z2158,(R Z2853 u127 127)⟩,⟨⟨(R Z791 u72 72),Z4055,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1565,(R u125 Z2318 125),(R Z3210 u122 122)⟩,⟨⟨Z1013,Z4126,Z1013,Z1013⟩,(R Z1772 u3 3),(R Z2459 u64 64),Z3443⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3715,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1232 57),(R u71 Z1991 71),Z2712⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R Z2196 u59 59),Z2890⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4072,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R u92 Z1619 92),Z2345,Z3309⟩,⟨⟨Z1057,Z4144,Z1057,Z1057⟩,Z1806,Z2479,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3575,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),Z1858,(R Z2619 u59 59)⟩,⟨⟨Z512,Z3759,Z512,Z512⟩,(R (R Z1345 u28 28) u59 59),Z2038,Z2783⟩,⟨⟨(R u71 Z717 71),(R (R Z4025 u50 50) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2260,Z3052⟩,⟨⟨Z928,Z4094,Z928,Z928⟩,(R u65 Z1673 65),Z2382,Z3341⟩⟩,⟨⟨⟨Z368,Z3613,Z368,Z368⟩,(R u71 Z1156 71),(R u6 Z1914 6),Z2656⟩,⟨⟨(R u92 Z567 92),Z3805,(R u92 Z567 92),(R u92 Z567 92)⟩,(R u92 Z1409 92),(R u57 Z2078 57),(R u63 Z2820 63)⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,Z1540,Z2280,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z975 u28 28),Z4113,(R Z975 u28 28),(R Z975 u28 28)⟩,(R (R Z1744 u66 66) u114 114),Z2413,Z3408⟩⟩,⟨⟨⟨Z434,Z3656,Z434,Z434⟩,Z1198,(R u70 Z1951 70),Z2693⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u92 Z1427 92),(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨(R u1 Z802 1),Z4059,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1582 u127 127),Z2331,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z1027 u5 5),Z4130,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,Z2464,Z3470⟩⟩,⟨⟨⟨Z478,Z3721,Z478,Z478⟩,Z1269,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2214,Z2896⟩,⟨⟨Z876,Z4077,Z876,Z876⟩,(R u92 Z1624 92),Z2356,(R Z3313 u127 127)⟩,⟨⟨(R u6 Z1067 6),(R (R Z4149 u50 50) u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1824 u44 44),Z2485,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1086 70),Z4156,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1830,(R u57 Z2503 57)⟩,⟨⟨Z490,Z3737,Z490,Z490⟩,(R (R Z1293 u28 28) u58 58),Z2011,Z2753⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1491,(R (R Z2222 u105 105) u123 123),Z2904⟩,⟨⟨Z900,Z4082,Z900,Z900⟩,(R u92 Z1632 92),Z2361,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R Z1875 u5 5),Z2639⟩,⟨⟨(R Z522 u67 67),Z3771,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u92 Z1354 92),Z2051,(R Z2802 u114 114)⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,Z2265,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z937,Z4099,Z937,Z937⟩,Z1698,(R u63 Z2392 63),Z3375⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3620,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1172,(R u6 Z1923 6),Z2667⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R u92 Z1414 92),Z2124,Z2833⟩,⟨⟨Z769,Z4048,Z769,Z769⟩,(R u63 Z1549 63),(R Z2299 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u92 Z985 92),Z4118,(R u92 Z985 92),(R u92 Z985 92)⟩,Z1751,(R Z2433 u127 127),Z3425⟩⟩,⟨⟨⟨Z451,Z3689,Z451,Z451⟩,(R Z1214 u72 72),(R u7 Z1968 7),(R Z2699 u114 114)⟩,⟨⟨(R u6 Z641 6),Z3858,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,Z2185,(R Z2881 u64 64)⟩,⟨⟨Z814,Z4065,Z814,Z814⟩,Z1590,Z2336,Z3302⟩,⟨⟨Z1037,Z4136,Z1037,Z1037⟩,(R Z1794 u67 67),Z2470,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1097 70),Z4162,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,Z2594⟩,⟨⟨(R Z500 u3 3),Z3749,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u92 Z1309 92),Z2022,Z2761⟩,⟨⟨(R u7 Z697 7),Z4018,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1497,Z2253,Z2909⟩,⟨⟨Z907,Z4086,Z907,Z907⟩,(R u1 Z1650 1),Z2368,Z3327⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3598,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z548 u28 28),Z3786,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u92 Z1402 92),(R Z2061 u72 72),(R u63 Z2808 63)⟩,⟨⟨Z735,Z4035,Z735,Z735⟩,Z1526,Z2269,(R u92 Z3098 92)⟩,⟨⟨(R Z947 u67 67),Z4105,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1720,(R u63 Z2398 63),Z3382⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,(R u70 Z1938 70),Z2680⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u92 Z1418 92),(R (R Z2143 u44 44) u58 58),Z2839⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,Z1555,(R u125 Z2305 125),(R u125 Z3187 125)⟩,⟨⟨(R u92 Z995 92),Z4123,(R u92 Z995 92),(R u92 Z995 92)⟩,Z1763,Z2439,Z3434⟩⟩,⟨⟨⟨Z463,Z3708,Z463,Z463⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2704⟩,⟨⟨(R u6 Z648 6),Z3862,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),Z2887⟩,⟨⟨Z845,Z4069,Z845,Z845⟩,(R (R Z1612 u28 28) u64 64),Z2341,Z3306⟩,⟨⟨(R Z1054 u69 69),Z4141,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,Z2474,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3570,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),Z1851,(R Z2615 u59 59)⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,Z1334,(R Z2033 u8 8),(R Z2776 u50 50)⟩,⟨⟨(R u7 Z704 7),Z4022,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,Z2257,(R u57 Z2927 57)⟩,⟨⟨(R Z921 u3 3),Z4091,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u1 Z1658 1),Z2374,Z3335⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3609,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z1905,Z2652⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3792,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u92 Z1406 92),(R u57 Z2072 57),(R u63 Z2815 63)⟩,⟨⟨Z751,Z4039,Z751,Z751⟩,Z1534,Z2275,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z963,Z4109,Z963,Z963⟩,(R Z1741 u66 66),Z2409,Z3388⟩⟩,⟨⟨⟨Z425,Z3651,Z425,Z425⟩,Z1193,(R u70 Z1947 70),Z2690⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,(R u92 Z1422 92),Z2161,(R Z2854 u127 127)⟩,⟨⟨Z792,(R (R Z4056 u50 50) u114 114),Z792,Z792⟩,Z1566,(R Z2324 u105 105),(R u63 Z3231 63)⟩,⟨⟨Z1019,Z4127,Z1019,Z1019⟩,Z1775,(R (R Z2460 u44 44) u64 64),Z3445⟩⟩,⟨⟨⟨Z474,Z3716,Z474,Z474⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2713⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,Z2201,Z2893⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4073,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,(R u92 Z1620 92),Z2346,Z3310⟩,⟨⟨(R u6 Z1060 6),Z4145,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1815,Z2482,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3577,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1118 7),Z1860,(R Z2620 u59 59)⟩,⟨⟨Z513,Z3760,Z513,Z513⟩,(R (R Z1346 u28 28) u59 59),Z2042,Z2793⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2261,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z929,(R (R Z4095 u50 50) u114 114),Z929,Z929⟩,(R u65 Z1679 65),Z2383,Z3351⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u6 Z1915 6),Z2657⟩,⟨⟨(R u92 Z569 92),Z3806,(R u92 Z569 92),(R u92 Z569 92)⟩,(R u92 Z1410 92),(R u57 Z2080 57),(R u63 Z2821 63)⟩,⟨⟨(R Z760 u8 8),Z4043,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u63 Z1541 63),Z2283,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R Z976 u28 28),Z4114,(R Z976 u28 28),(R Z976 u28 28)⟩,(R (R Z1745 u66 66) u114 114),Z2415,Z3413⟩⟩,⟨⟨⟨Z437,Z3658,Z437,Z437⟩,Z1202,Z1952,(R Z2694 u114 114)⟩,⟨⟨(R Z631 u69 69),Z3839,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R (R Z2168 u105 105) u122 122),Z2860⟩,⟨⟨(R u1 Z804 1),Z4060,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u127 127),Z2332,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z1031,Z4132,Z1031,Z1031⟩,Z1783,Z2465,Z3472⟩⟩,⟨⟨⟨Z480,Z3722,Z480,Z480⟩,Z1275,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R (R Z2217 u105 105) u123 123),Z2897⟩,⟨⟨Z882,Z4078,Z882,Z882⟩,(R u92 Z1625 92),Z2357,(R Z3314 u127 127)⟩,⟨⟨(R u6 Z1073 6),(R (R Z4150 u50 50) u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1825 u44 44),Z2486,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3550,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z1091 70),Z4158,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨Z493,Z3739,Z493,Z493⟩,(R Z1294 u58 58),Z2016,Z2755⟩,⟨⟨(R u7 Z691 7),Z4015,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1492,Z2250,Z2906⟩,⟨⟨Z902,(R (R Z4083 u50 50) u114 114),Z902,Z902⟩,Z1637,Z2362,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),Z1880,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z527,Z3773,Z527,Z527⟩,(R u92 Z1356 92),Z2054,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,Z2266,Z3095⟩,⟨⟨Z939,Z4100,Z939,Z939⟩,Z1704,Z2393,Z3376⟩⟩,⟨⟨⟨Z391,Z3632,Z391,Z391⟩,Z1174,(R u6 Z1924 6),(R Z2668 u50 50)⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,(R u92 Z1415 92),(R (R Z2138 u44 44) u58 58),Z2835⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,(R u63 Z1550 63),(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u92 Z986 92),Z4119,(R u92 Z986 92),(R u92 Z986 92)⟩,Z1752,(R Z2434 u127 127),Z3427⟩⟩,⟨⟨⟨Z453,Z3690,Z453,Z453⟩,(R u57 Z1220 57),(R u7 Z1973 7),Z2700⟩,⟨⟨(R u6 Z642 6),Z3859,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1450 u61 61),Z2188,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1601,Z2337,Z3303⟩,⟨⟨Z1043,Z4137,Z1043,Z1043⟩,(R Z1795 u67 67),Z2471,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3566,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1099 70),Z4163,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,Z2595⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,(R (R Z1320 u89 89) u122 122),Z2023,Z2762⟩,⟨⟨(R u7 Z700 7),Z4019,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2254,Z2910⟩,⟨⟨Z913,Z4087,Z913,Z913⟩,(R u1 Z1653 1),Z2369,Z3328⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1144 71),(R Z1902 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3787,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u92 Z1403 92),(R Z2063 u72 72),(R u63 Z2811 63)⟩,⟨⟨Z739,Z4036,Z739,Z739⟩,Z1528,Z2271,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z951,(R (R Z4106 u50 50) u114 114),Z951,Z951⟩,Z1721,(R u63 Z2399 63),Z3384⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3642,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1184 u8 8),(R u70 Z1940 70),Z2681⟩,⟨⟨Z607,Z3827,Z607,Z607⟩,(R u92 Z1419 92),Z2154,Z2844⟩,⟨⟨Z784,Z4053,Z784,Z784⟩,Z1562,(R u125 Z2312 125),(R u125 Z3188 125)⟩,⟨⟨Z1000,Z4124,Z1000,Z1000⟩,(R Z1768 u3 3),(R (R Z2456 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨Z466,Z3710,Z466,Z466⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z2706⟩,⟨⟨(R u6 Z650 6),Z3863,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),Z2888⟩,⟨⟨Z847,(R (R Z4070 u50 50) u114 114),Z847,Z847⟩,(R (R Z1613 u28 28) u64 64),Z2342,Z3307⟩,⟨⟨(R Z1055 u69 69),Z4142,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1803,Z2476,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3572,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1105,Z1852,(R Z2616 u59 59)⟩,⟨⟨Z507,Z3757,Z507,Z507⟩,Z1339,(R Z2034 u8 8),Z2781⟩,⟨⟨(R u7 Z706 7),Z4023,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,Z2258,(R u57 Z2928 57)⟩,⟨⟨(R Z924 u3 3),Z4092,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u1 Z1659 1),Z2379,Z3337⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u6 Z1909 6),Z2654⟩,⟨⟨(R u92 Z556 92),Z3799,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u92 Z1407 92),(R u57 Z2074 57),(R u63 Z2817 63)⟩,⟨⟨Z752,Z4040,Z752,Z752⟩,Z1535,Z2276,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z972 u28 28),Z4110,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1742 u66 66) u114 114),Z2410,Z3390⟩⟩,⟨⟨⟨Z431,Z3652,Z431,Z431⟩,Z1194,(R u70 Z1949 70),Z2691⟩,⟨⟨Z622,Z3833,Z622,Z622⟩,(R u92 Z1423 92),(R (R Z2164 u105 105) u122 122),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,Z2329,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z1022,Z4128,Z1022,Z1022⟩,Z1777,(R (R Z2461 u44 44) u64 64),Z3446⟩⟩,⟨⟨⟨Z475,Z3718,Z475,Z475⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z2719⟩,⟨⟨(R u70 Z664 70),Z3873,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,Z2203,Z2894⟩,⟨⟨Z872,Z4074,Z872,Z872⟩,Z1621,Z2348,(R Z3311 u127 127)⟩,⟨⟨(R u6 Z1063 6),(R (R Z4147 u50 50) u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1820 u44 44),Z2483,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3578,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1120 7),Z1866,Z2626⟩,⟨⟨Z516,Z3762,Z516,Z516⟩,(R (R Z1347 u28 28) u59 59),Z2043,Z2794⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2262,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z931,Z4096,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2385 63),Z3353⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3615,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u6 Z1918 6),Z2664⟩,⟨⟨Z575,Z3810,Z575,Z575⟩,(R u92 Z1411 92),(R u57 Z2081 57),(R u63 Z2823 63)⟩,⟨⟨(R Z761 u8 8),Z4044,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u63 Z1543 63),Z2287,Z3158⟩,⟨⟨(R Z977 u28 28),Z4115,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1746,Z2419,Z3415⟩⟩,⟨⟨⟨Z440,Z3661,Z440,Z440⟩,Z1204,Z1958,(R Z2695 u114 114)⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,Z1429,Z2170,Z2862⟩,⟨⟨(R u1 Z806 1),Z4061,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u127 127),Z2333,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z1032,(R (R Z4133 u50 50) u114 114),Z1032,Z1032⟩,Z1784,Z2466,Z3477⟩⟩,⟨⟨⟨Z481,Z3724,Z481,Z481⟩,Z1286,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R (R Z2219 u105 105) u123 123),Z2901⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4079,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u92 Z1626 92),Z2358,(R Z3315 u127 127)⟩,⟨⟨(R u6 Z1074 6),(R (R Z4151 u50 50) u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2487,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3555,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1093 70),Z4159,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨(R Z495 u3 3),Z3742,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1295 u28 28) u58 58),Z2017,Z2756⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1494,Z2251,Z2907⟩,⟨⟨Z903,Z4084,Z903,Z903⟩,(R u1 Z1644 1),Z2366,Z3321⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3595,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),Z1889,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z528,Z3774,Z528,Z528⟩,Z1365,(R Z2059 u72 72),Z2806⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,Z2267,(R u92 Z3096 92)⟩,⟨⟨Z942,Z4102,Z942,Z942⟩,(R (R Z1716 u2 2) u50 50),(R u63 Z2394 63),Z3378⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3633,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,(R u6 Z1925 6),Z2678⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R u92 Z1416 92),(R (R Z2140 u44 44) u58 58),Z2836⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,(R u63 Z1552 63),(R Z2301 u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u92 Z992 92),Z4120,(R u92 Z992 92),(R u92 Z992 92)⟩,Z1754,Z2435,Z3432⟩⟩,⟨⟨⟨Z457,Z3696,Z457,Z457⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2701⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R (R Z2191 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4067,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1609 u28 28) u64 64),Z2339,Z3304⟩,⟨⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1798 u67 67),Z2472,Z3498⟩⟩⟩,⟨⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,Z2601⟩,⟨⟨Z503,Z3753,Z503,Z503⟩,Z1322,Z2025,Z2767⟩,⟨⟨(R u7 Z701 7),Z4020,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2255,Z2911⟩,⟨⟨Z916,Z4088,Z916,Z916⟩,(R u1 Z1655 1),Z2371,Z3331⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3606,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1146 71),(R Z1903 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3789,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u92 Z1404 92),(R u57 Z2067 57),Z2812⟩,⟨⟨Z745,Z4037,Z745,Z745⟩,Z1531,Z2273,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z952,Z4107,Z952,Z952⟩,Z1724,(R u63 Z2401 63),Z3385⟩⟩,⟨⟨⟨Z421,Z3644,Z421,Z421⟩,(R Z1187 u8 8),(R u70 Z1944 70),Z2682⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,(R u92 Z1420 92),Z2156,Z2845⟩,⟨⟨(R Z786 u72 72),Z4054,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1563,(R u125 Z2316 125),(R u125 Z3193 125)⟩,⟨⟨Z1009,(R (R Z4125 u50 50) u114 114),Z1009,Z1009⟩,(R Z1769 u3 3),(R (R Z2458 u44 44) u64 64),Z3441⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3713,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1231 57),(R u71 Z1988 71),Z2707⟩,⟨⟨(R u6 Z651 6),Z3864,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1475 u89 89),(R (R Z2195 u44 44) u59 59),Z2889⟩,⟨⟨Z856,Z4071,Z856,Z856⟩,(R u92 Z1618 92),Z2343,Z3308⟩,⟨⟨(R Z1056 u69 69),Z4143,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1805,Z2477,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3574,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1110,Z1857,(R Z2618 u59 59)⟩,⟨⟨Z510,Z3758,Z510,Z510⟩,(R (R Z1344 u28 28) u59 59),(R Z2035 u8 8),Z2782⟩,⟨⟨(R u71 Z714 71),Z4024,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2259,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z925,Z4093,Z925,Z925⟩,(R u65 Z1670 65),Z2380,Z3339⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3611,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2655⟩,⟨⟨(R u92 Z565 92),Z3803,(R u92 Z565 92),(R u92 Z565 92)⟩,(R u92 Z1408 92),(R u57 Z2076 57),Z2819⟩,⟨⟨Z755,(R (R Z4041 u50 50) u114 114),Z755,Z755⟩,(R u63 Z1538 63),Z2278,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z973 u28 28),Z4111,(R Z973 u28 28),(R Z973 u28 28)⟩,(R (R Z1743 u66 66) u114 114),Z2412,Z3403⟩⟩,⟨⟨⟨Z433,Z3653,Z433,Z433⟩,Z1196,(R u70 Z1950 70),Z2692⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u92 Z1426 92),(R (R Z2166 u105 105) u122 122),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,Z2330,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z1025 u5 5),Z4129,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,Z2463,Z3469⟩⟩,⟨⟨⟨Z477,Z3719,Z477,Z477⟩,Z1237,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3874,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,Z2205,Z2895⟩,⟨⟨Z873,Z4075,Z873,Z873⟩,Z1623,Z2351,(R Z3312 u127 127)⟩,⟨⟨(R u6 Z1065 6),(R (R Z4148 u50 50) u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1823 u44 44),Z2484,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3579,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),Z1869,Z2627⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,(R Z1348 u59 59),Z2045,(R Z2800 u114 114)⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,Z2263,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z933,Z4097,Z933,Z933⟩,Z1693,(R u63 Z2388 63),Z3372⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3616,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1168,(R u6 Z1920 6),Z2665⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,(R u92 Z1412 92),(R u57 Z2083 57),(R u63 Z2824 63)⟩,⟨⟨(R Z763 u8 8),Z4045,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u63 Z1544 63),Z2289,Z3178⟩,⟨⟨(R u92 Z979 92),(R (R Z4116 u50 50) u114 114),(R u92 Z979 92),(R u92 Z979 92)⟩,Z1748,Z2421,Z3417⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3663,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1207,(R u7 Z1965 7),(R Z2696 u114 114)⟩,⟨⟨(R u6 Z635 6),Z3841,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2181,Z2863⟩,⟨⟨(R u1 Z808 1),Z4063,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1586 u127 127),Z2334,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z1034,Z4134,Z1034,Z1034⟩,Z1786,Z2468,Z3483⟩⟩,⟨⟨⟨Z484,Z3733,Z484,Z484⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R (R Z2220 u105 105) u123 123),Z2902⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4080,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u92 Z1630 92),Z2359,Z3317⟩,⟨⟨(R u6 Z1076 6),Z4153,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1827,(R u57 Z2499 57),Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
