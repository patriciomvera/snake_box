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
private def s1831404 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 35738356244535) (lf 68727060930605) (lf 141841429446674)) (node (lf 10805780629) (lf 8560262142083443769480) (lf 17249050817) (lf 10805780629)) (node (lf 98967590576290) (lf 52232641470487) (lf 126455112319016) (lf 98967590576290)) (node (lf 132504104607919) (lf 6376054815) (lf 1835104) (lf 132504104607919))) (node (node (lf 148439304618014) (lf 35738289143840) (lf 132507192058063) (lf 148439304618014)) (node (lf 6241394717) (lf 15906480325) (lf 3162383) (lf 6241394717)) (node (lf 26940786663461) (lf 14564384969) (lf 105565330604086) (lf 26940786663461)) (node (lf 12148056213) (lf 141302345490653) (lf 12148056213) (lf 12148056213))) (node (node (lf 46732801122323) (lf 46734143692867) (lf 132507057856721) (lf 46732801122323)) (node (lf 14966595743) (lf 62128917192781) (lf 3244331) (lf 14966595743)) (node (lf 7315234859) (lf 1810525) (lf 131953878499386) (lf 7315234859)) (node (lf 1482905) (lf 468430992672604198) (lf 1482905) (lf 1482905))) (node (node (lf 47832446984211) (lf 127008023060679) (lf 2072795) (lf 47832446984211)) (node (lf 2885984291) (lf 5839151171) (lf 105563317338136) (lf 2885984291)) (node (lf 12819243183) (lf 121510733455565) (lf 117661971955796) (lf 12819243183)) (node (lf 68723570860085) (lf 15638257833) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13020446866) (lf 4228341807) (lf 1135039063399416012) (lf 13020446866)) (node (lf 50031738707987) (lf 981897982156300482) (lf 141303419248833) (lf 50031738707987)) (node (lf 56627600613411) (lf 423386199232135190) (lf 105565196386356) (lf 56627600613411)) (node (lf 1080969475564880040) (lf 123710025195679) (lf 138553498501216) (lf 1080969475564880040))) (node (node (lf 13825851550) (lf 12953575601) (lf 1080995317913796782) (lf 13825851550)) (node (lf 10805813403) (lf 14966989007) (lf 3227925) (lf 10805813403)) (node (lf 11879653543) (lf 14564368537) (lf 119858981978166) (lf 11879653543)) (node (lf 34088551858198) (lf 8302034753247350751392) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 10182981046451145187346) (lf 117111747289283) (lf 9445818464107209818288) (lf 10182981046451145187346)) (node (lf 12819095703) (lf 123709085573321) (lf 3277149) (lf 12819095703)) (node (lf 4094009381) (lf 51133398294605) (lf 117660629778496) (lf 4094009381)) (node (lf 864791196094234776) (lf 130857454854342) (lf 864791196094234776) (lf 864791196094234776))) (node (node (lf 118209782210711) (lf 963883583378350274) (lf 1794235) (lf 118209782210711)) (node (lf 11208532131) (lf 1744981) (lf 1245208) (lf 11208532131)) (node (lf 16040452267) (lf 139103322218709) (lf 126458065109076) (lf 16040452267)) (node (lf 68723839311917) (lf 1080992019110232232) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 147339658756124) (lf 106115691372719) (lf 62129856929895) (lf 147339658756124)) (node (lf 981871590655615122) (lf 6241787981) (lf 3195139) (lf 981871590655615122)) (node (lf 10847144912193109418018) (lf 122060287959190) (lf 119858847760436) (lf 10847144912193109418018)) (node (lf 3691405347) (lf 122610245099679) (lf 2064508) (lf 3691405347))) (node (node (lf 5570207763) (lf 9445602264933595480224) (lf 62129722695761) (lf 5570207763)) (node (lf 12684861589) (lf 14966972615) (lf 3277083) (lf 12684861589)) (node (lf 58827831877675) (lf 1794139) (lf 105565599039546) (lf 58827831877675)) (node (lf 104465886920854) (lf 9445746396616225063072) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 117110136348821) (lf 116561924366530) (lf 811059) (lf 117110136348821)) (node (lf 1318945) (lf 1008921229322191048) (lf 3285391) (lf 1318945)) (node (lf 15906250925) (lf 53332555767885) (lf 126456722931776) (lf 15906250925)) (node (lf 270248416591036442) (lf 130857387475110) (lf 270248416591036442) (lf 270248416591036442))) (node (node (lf 18143619768341) (lf 468418346611163144) (lf 8389492828) (lf 18143619768341)) (node (lf 29139809902627) (lf 46734747664404) (lf 98967321215016) (lf 29139809902627)) (node (lf 1450033) (lf 53332690034775) (lf 119861129461846) (lf 1450033)) (node (lf 106115557187741) (lf 1071986469458493610) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13691617436) (lf 864796144030826654) (lf 7584210991) (lf 13691617436)) (node (lf 4093878299) (lf 13758980293) (lf 3195149) (lf 4093878299)) (node (lf 127005875364007) (lf 14564384981) (lf 128654940913716) (lf 127005875364007)) (node (lf 32988906012692) (lf 53332622934096) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 10403094675) (lf 6644392003) (lf 508967238280806448) (lf 10403094675)) (node (lf 4228112411) (lf 1712209) (lf 3227941) (lf 4228112411)) (node (lf 129204227498147) (lf 423388948615282714) (lf 123157785346106) (lf 129204227498147)) (node (lf 1499305) (lf 7181459523) (lf 1499305) (lf 1499305))) (node (node (lf 30238247673875) (lf 56630151028807) (lf 2105577) (lf 30238247673875)) (node (lf 123708011454623) (lf 6107603027) (lf 92369177608216) (lf 123708011454623)) (node (lf 4228243499) (lf 68725718556749) (lf 116561655005256) (lf 4228243499)) (node (lf 35738222026797) (lf 57731273269289) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 13745371906056) (lf 110514274869385) (lf 16980484285) (lf 13745371906056)) (node (lf 99517145063587) (lf 120960776315028) (lf 117659019165736) (lf 99517145063587)) (node (lf 62125695672361) (lf 6510338079) (lf 138552827412566) (lf 62125695672361)) (node (lf 139100905971869) (lf 62129722712109) (lf 139100905971869) (lf 139100905971869))))) (node (node (node (node (lf 1335443) (lf 4362592315) (lf 13429734148749316948012) (lf 1335443)) (node (lf 1269787) (lf 8560262142083443753096) (lf 17248952545) (lf 1269787)) (node (lf 98967590600869) (lf 51682885648454) (lf 138549740404776) (lf 98967590600869)) (node (lf 132504104607917) (lf 105784551419033653416149022) (lf 126458870415456) (lf 132504104607917))) (node (node (lf 1433759) (lf 35738289045536) (lf 132507192058031) (lf 1433759)) (node (lf 4093878293) (lf 6375989319) (lf 3211535) (lf 4093878293)) (node (lf 26940786663433) (lf 123709622493385) (lf 109963377180726) (lf 26940786663433)) (node (lf 103366241058964) (lf 123710025212065) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 29139004497941) (lf 46734412161093) (lf 9445818464107210014928) (lf 29139004497941)) (node (lf 10671579287) (lf 62128917192777) (lf 3309867) (lf 10671579287)) (node (lf 3288703013) (lf 53332555817045) (lf 138550948364346) (lf 3288703013)) (node (lf 1581225) (lf 131407277777095) (lf 1581225) (lf 1581225))) (node (node (lf 47832447049751) (lf 127007486173379) (lf 2072763) (lf 47832447049751)) (node (lf 3422871587) (lf 5839151123) (lf 109961363914776) (lf 3422871587)) (node (lf 16040468655) (lf 139103053766869) (lf 119860995244116) (lf 16040468655)) (node (lf 68723570860077) (lf 16175145161) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 40134926082057) (lf 4228341791) (lf 1135039063399415980) (lf 40134926082057)) (node (lf 10404368998033204142098) (lf 1053955576194228418) (lf 1157563658807279808) (lf 10404368998033204142098)) (node (lf 30239724216359) (lf 119311441649815) (lf 109963242962996) (lf 30239724216359)) (node (lf 3691421747) (lf 123710025162959) (lf 1884262) (lf 3691421747))) (node (node (lf 1204243) (lf 12953575585) (lf 1080995317913600174) (lf 1204243)) (node (lf 10537361557) (lf 16040730831) (lf 3277077) (lf 10537361557)) (node (lf 11342766217) (lf 15101272265) (lf 123157516910646) (lf 11342766217)) (node (lf 30239925518358) (lf 9445746397716005191840) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 10182981059645553180693) (lf 954875284611965122) (lf 9445818464106941382832) (lf 10182981059645553180693)) (node (lf 14966579351) (lf 132505178595529) (lf 3277151) (lf 14966579351)) (node (lf 7315365933) (lf 68725718605909) (lf 119859653066816) (lf 7315365933)) (node (lf 1531963) (lf 130857454854310) (lf 1531963) (lf 1531963))) (node (node (lf 819742003801809042) (lf 1035941177416278210) (lf 138554170359994) (lf 819742003801809042)) (node (lf 11476983971) (lf 51132995624981) (lf 126454038577176) (lf 11476983971)) (node (lf 12819226791) (lf 123709890928797) (lf 128657088397396) (lf 12819226791)) (node (lf 68723839311901) (lf 1925227) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1417373) (lf 864796144299327662) (lf 7584211051) (lf 1417373)) (node (lf 1286173) (lf 7315529805) (lf 3219847) (lf 1286173)) (node (lf 127004935774371) (lf 118761685827734) (lf 123157382692916) (lf 127004935774371)) (node (lf 3691405331) (lf 1008928926440472734) (lf 138553901154406) (lf 3691405331))) (node (node (lf 1812127763) (lf 4765294659) (lf 62129722499121) (lf 1812127763)) (node (lf 14832345237) (lf 16040714439) (lf 3178785) (lf 14832345237)) (node (lf 10994736874783114616866) (lf 52233044189211) (lf 109963645616186) (lf 10994736874783114616866)) (node (lf 12282405017) (lf 7181492323) (lf 12282405017) (lf 12282405017))) (node (node (lf 810733705035423890) (lf 116561924391109) (lf 679987) (lf 810733705035423890)) (node (lf 35736342749209) (lf 1080978823360118984) (lf 3252619) (lf 35736342749209)) (node (lf 8707709976289488486564) (lf 68725987057749) (lf 128655746220096) (lf 8707709976289488486564)) (node (lf 855787295844155546) (lf 1908841) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 13745439023113) (lf 468418346611146760) (lf 8389492796) (lf 13745439023113)) (node (lf 29140078370853) (lf 121510599237829) (lf 100066832859176) (lf 29140078370853)) (node (lf 35737416622121) (lf 6510338139) (lf 123159664394326) (lf 35737416622121)) (node (lf 103916399665325) (lf 1941613) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 385055) (lf 860289795624386718) (lf 7449960551) (lf 385055)) (node (lf 6241361947) (lf 14027432133) (lf 3244301) (lf 6241361947)) (node (lf 819750800968704162) (lf 119311441764505) (lf 131953475846196) (lf 819750800968704162)) (node (lf 29140413874196) (lf 53332622934048) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 10403111059) (lf 13356277955) (lf 508967238012370992) (lf 10403111059)) (node (lf 6375596055) (lf 62127843434569) (lf 3309861) (lf 6375596055)) (node (lf 1053937981860438178) (lf 14967087323) (lf 1523770) (lf 1053937981860438178)) (node (lf 1499289) (lf 7181459491) (lf 1499289) (lf 1499289))) (node (node (lf 47830433718291) (lf 56630687899719) (lf 1908953) (lf 47830433718291)) (node (lf 864779649745649816) (lf 5704933443) (lf 98966247473176) (lf 864779649745649816)) (node (lf 4228243495) (lf 68725718556701) (lf 123158724870216) (lf 4228243495)) (node (lf 68723839311931) (lf 62129453998121) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 17593863946248) (lf 128107132035269) (lf 1153060608667254972) (lf 17593863946248)) (node (lf 99517413499043) (lf 118761551593620) (lf 119858042454056) (lf 99517413499043)) (node (lf 62126769446957) (lf 6376087639) (lf 123159932829786) (lf 62126769446957)) (node (lf 9298023808194401632412) (lf 68726792478797) (lf 9298023808194401632412) (lf 9298023808194401632412))))) (node (node (node (node (lf 1597587) (lf 4362592311) (lf 139104396091597) (lf 1597587)) (node (lf 50031738724379) (lf 50033081278531) (lf 17248952513) (lf 50031738724379)) (node (lf 1368103) (lf 51682885648406) (lf 100067638165556) (lf 1368103)) (node (lf 864788446912544936) (lf 123710025195735) (lf 128657893703776) (lf 864788446912544936))) (node (node (lf 1695903) (lf 35738154827808) (lf 131407411994799) (lf 1695903)) (node (lf 6241361941) (lf 4058707078566841499718) (lf 3244303) (lf 6241361941)) (node (lf 468400752277372936) (lf 15101272277) (lf 116560447045686) (lf 468400752277372936)) (node (lf 1499191) (lf 123709890961569) (lf 1499191) (lf 1499191))) (node (node (lf 46732801155093) (lf 1459212463857246274) (lf 9445818464107210014896) (lf 46732801155093)) (node (lf 12819095707) (lf 12396644407632502292552) (lf 3227973) (lf 12819095707)) (node (lf 4094042157) (lf 53332555817037) (lf 109964048269376) (lf 4094042157)) (node (lf 1581209) (lf 128108608413863) (lf 1581209) (lf 1581209))) (node (node (lf 118209782161559) (lf 127008023044291) (lf 1925339) (lf 118209782161559)) (node (lf 6644097059) (lf 6107586627) (lf 116558433779736) (lf 6644097059)) (node (lf 11745452199) (lf 121510733455517) (lf 123159530176596) (lf 11745452199)) (node (lf 35738221977645) (lf 16175145129) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 11275534473) (lf 4228309023) (lf 1135037413930401964) (lf 11275534473)) (node (lf 120407194820755) (lf 1679437) (lf 3162371) (lf 120407194820755)) (node (lf 56628003282983) (lf 122609976533143) (lf 116560312827956) (lf 56628003282983)) (node (lf 3959857203) (lf 123710025162911) (lf 1917034) (lf 3959857203))) (node (node (lf 1543675923) (lf 17248559295) (lf 1076488969238724782) (lf 1543675923)) (node (lf 10805813397) (lf 13893198023) (lf 3293461) (lf 10805813397)) (node (lf 11879653513) (lf 15101272217) (lf 1490998) (lf 11879653513)) (node (lf 34088551759894) (lf 9445746397716005126304) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 117110136283283) (lf 112163609419970) (lf 9445818463007429755056) (lf 117110136283283)) (node (lf 14966841503) (lf 132506252353741) (lf 3318163) (lf 14966841503)) (node (lf 3984766962290204688420) (lf 51133398294557) (lf 123158187999296) (lf 3984766962290204688420)) (node (lf 279256166205636650) (lf 1071984270166769830) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 963870386017198226) (lf 1035945575865442498) (lf 2072701) (lf 963870386017198226)) (node (lf 93469629776035) (lf 50583239802948) (lf 131951596797976) (lf 93469629776035)) (node (lf 16040452263) (lf 139103053717709) (lf 131955623329876) (lf 16040452263)) (node (lf 68723570810909) (lf 59930565173291) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 1679517) (lf 864796144299327646) (lf 7584211047) (lf 1679517)) (node (lf 2214830107) (lf 7315497029) (lf 3227907) (lf 2214830107)) (node (lf 127005338443943) (lf 123709622509781) (lf 1474612) (lf 127005338443943)) (node (lf 1482805) (lf 1004422578034032798) (lf 138554169589866) (lf 1482805))) (node (node (lf 3025491222364862709779) (lf 6644342851) (lf 508967238281003088) (lf 3025491222364862709779)) (node (lf 2214846491) (lf 16040845519) (lf 3178789) (lf 2214846491)) (node (lf 129204361732267) (lf 51133398278171) (lf 116560715481146) (lf 129204361732267)) (node (lf 1499317) (lf 6913024067) (lf 1499317) (lf 1499317))) (node (node (lf 954848893111279762) (lf 1630279) (lf 6577340466) (lf 954848893111279762)) (node (lf 53330676293657) (lf 1080987069898670284) (lf 3187075) (lf 53330676293657)) (node (lf 1433647) (lf 68725987057741) (lf 131954281152576) (lf 1433647)) (node (lf 1548349) (lf 62129454243913) (lf 1548349) (lf 1548349))) (node (node (lf 144128933447761928) (lf 114912455614661) (lf 8389361724) (lf 144128933447761928)) (node (lf 1315075283132653602) (lf 121510330671253) (lf 102265856147496) (lf 1315075283132653602)) (node (lf 62125695688745) (lf 6510338135) (lf 1753174) (lf 62125695688745)) (node (lf 103916399665309) (lf 68727060930667) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 647199) (lf 1581121) (lf 7449927759) (lf 647199)) (node (lf 2214830101) (lf 14832771277) (lf 3260685) (lf 2214830101)) (node (lf 1035923583082487970) (lf 123709622509769) (lf 138550545711156) (lf 1035923583082487970)) (node (lf 270245118056103956) (lf 53332622835744) (lf 270245118056103956) (lf 270245118056103956))) (node (node (lf 1220629) (lf 13624713411) (lf 141303419363537) (lf 1220629)) (node (lf 10805829787) (lf 53331750395977) (lf 3227943) (lf 10805829787)) (node (lf 1053944579064422562) (lf 14967070875) (lf 126456320278586) (lf 1053944579064422562)) (node (lf 1581237) (lf 495453140528414790) (lf 1581237) (lf 1581237))) (node (node (lf 30238650343447) (lf 127007083520195) (lf 17181769944) (lf 30238650343447)) (node (lf 1008911880453062808) (lf 5704933395) (lf 100065759117336) (lf 1008911880453062808)) (node (lf 11879702699) (lf 105180088500219139439820828) (lf 1638472) (lf 11879702699)) (node (lf 33539064504365) (lf 16175145191) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 17593863929864) (lf 128107668906181) (lf 17249050865) (lf 17593863929864)) (node (lf 94569275629730) (lf 120960574849172) (lf 123156577386536) (lf 94569275629730)) (node (lf 62126769446953) (lf 6376087631) (lf 1785946) (lf 62126769446953)) (node (lf 9298023808193998979228) (lf 68726792478765) (lf 9298023808193998979228) (lf 9298023808193998979228))))) (node (node (node (node (lf 1597603) (lf 4228341815) (lf 139104396091565) (lf 1597603)) (node (lf 50031738740763) (lf 58829979607107) (lf 17248821441) (lf 50031738740763)) (node (lf 30239321546787) (lf 47834259308566) (lf 102266661453876) (lf 30239321546787)) (node (lf 1080969475564880044) (lf 123710025195727) (lf 131956428636256) (lf 1080969475564880044))) (node (node (lf 1695919) (lf 12953575613) (lf 1080995317913796814) (lf 1695919)) (node (lf 6241624093) (lf 14027448519) (lf 3260687) (lf 6241624093)) (node (lf 468400752277356552) (lf 14564368585) (lf 117659958689846) (lf 468400752277356552)) (node (lf 34088551858214) (lf 9445746397716005191888) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 46732801187861) (lf 117111478853827) (lf 8892402629997261095088) (lf 46732801187861)) (node (lf 14966579355) (lf 12396716465226540220488) (lf 3211601) (lf 14966579355)) (node (lf 7315267629) (lf 68725987057755) (lf 116561118134336) (lf 7315267629)) (node (lf 1384601) (lf 131407143297191) (lf 1384601) (lf 1384601))) (node (node (lf 118209782145171) (lf 127008023109831) (lf 1925307) (lf 118209782145171)) (node (lf 6644129827) (lf 6107586579) (lf 119856968712216) (lf 6644129827)) (node (lf 12819226795) (lf 123709890928845) (lf 1736788) (lf 12819226795)) (node (lf 68723839311925) (lf 15638012073) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 13423018121) (lf 106115691405487) (lf 1957999) (lf 13423018121)) (node (lf 837756402579759250) (lf 7315497035) (lf 3187075) (lf 837756402579759250)) (node (lf 56628540153895) (lf 122060287959238) (lf 117659824472116) (lf 56628540153895)) (node (lf 3959873587) (lf 122610245099727) (lf 1966192) (lf 3959873587))) (node (node (lf 1812111379) (lf 12953559201) (lf 1974385) (lf 1812111379)) (node (lf 14832378013) (lf 16040714443) (lf 3244315) (lf 14832378013)) (node (lf 8560081976655523119240) (lf 8265118743802991411352) (lf 138550679928886) (lf 8560081976655523119240)) (node (lf 12819292327) (lf 9445746397715736690848) (lf 12819292327) (lf 12819292327))) (node (node (lf 117110136316053) (lf 116561655931074) (lf 811091) (lf 117110136316053)) (node (lf 8191210140627843104918) (lf 132506252353737) (lf 3309933) (lf 8191210140627843104918)) (node (lf 11879686315) (lf 68725718605901) (lf 1572928) (lf 11879686315)) (node (lf 279256166205636634) (lf 127558852591782) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 1253401) (lf 1646665) (lf 68726792364093) (lf 1253401)) (node (lf 1351717) (lf 50583239802900) (lf 138548666662936) (lf 1351717)) (node (lf 16040583343) (lf 1826911) (lf 138552693194836) (lf 16040583343)) (node (lf 106115557187757) (lf 495455339820105802) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1679533) (lf 864796144299262110) (lf 7584211023) (lf 1679533)) (node (lf 1946378261) (lf 7315628109) (lf 3178765) (lf 1946378261)) (node (lf 127005338427555) (lf 119311441764553) (lf 126455917625396) (lf 127005338427555)) (node (lf 32988906012708) (lf 1843297) (lf 138554572243056) (lf 32988906012708))) (node (node (lf 10134659219) (lf 6644359235) (lf 508967238281003056) (lf 10134659219)) (node (lf 2080595991) (lf 8781650092566125297862) (lf 3195173) (lf 2080595991)) (node (lf 102815948431523) (lf 423388948615282762) (lf 117660227125306) (lf 102815948431523)) (node (lf 1581239) (lf 6913024035) (lf 1581239) (lf 1581239))) (node (node (lf 1237015) (lf 47833655337027) (lf 17248887001) (lf 1237015)) (node (lf 10625612834976808796184) (lf 5839167571) (lf 3219847) (lf 10625612834976808796184)) (node (lf 3154468903) (lf 68725987057693) (lf 138551351017536) (lf 3154468903)) (node (lf 35738222026805) (lf 62129454243881) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 17593863946260) (lf 128106595147973) (lf 68726725247036) (lf 17593863946260)) (node (lf 1315079681447600162) (lf 120960776315076) (lf 109962437656616) (lf 1315079681447600162)) (node (lf 35737416605737) (lf 6510338127) (lf 126458199326806) (lf 35737416605737)) (node (lf 139100905971885) (lf 62129722712141) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 647215) (lf 35738289143856) (lf 132507192090855) (lf 647215)) (node (lf 4093911069) (lf 14832738501) (lf 3293453) (lf 4093911069)) (node (lf 1384489) (lf 15101272279) (lf 102266795671606) (lf 1384489)) (node (lf 12685058197) (lf 53332488618016) (lf 12685058197) (lf 12685058197))) (node (node (lf 29138736029715) (lf 13624729795) (lf 141303419363505) (lf 29138736029715)) (node (lf 10805829783) (lf 62127843418185) (lf 3162411) (lf 10805829783)) (node (lf 3020251173) (lf 999920078253801626) (lf 128655343566906) (lf 3020251173)) (node (lf 1482921) (lf 495453140528414758) (lf 1482921) (lf 1482921))) (node (node (lf 47832447000599) (lf 127007486189767) (lf 2072811) (lf 47832447000599)) (node (lf 2617548835) (lf 6107619411) (lf 102264782405656) (lf 2617548835)) (node (lf 11879702695) (lf 123709890978005) (lf 138551887888456) (lf 11879702695)) (node (lf 33539064504349) (lf 15638257865) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 10268893333) (lf 8560262138234951729288) (lf 17249050849) (lf 10268893333)) (node (lf 98967322140834) (lf 1761367) (lf 1376296) (lf 98967322140834)) (node (lf 106114751783085) (lf 6376054863) (lf 138553095848026) (lf 106114751783085)) (node (lf 1564735) (lf 68727060930637) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x822ccc0650625 0x135c251459b8946 0x124600080210922 0x11ca2cec261061d) (w 0x1354246459f83ce 0x123426a84968b43 0x22d1c0010022 0x124c24c45a5891a)) (q (w 0x126625184938022 0x6a2251c10f034d 0x5bc01445a780be 0x16ae21080288b53) (w 0x6a22d4c2b30b51 0x62c0cc822100e2 0x16be18c83108b5b 0x16c60c681e1032d))) (q (q (w 0x9842d9c3170625 0x12f626984bc8b6b 0xc4a2dbc34708e9 0x121c22e45b984aa) (w 0x11d22dec31f0b77 0x33410c45bf83b6 0x170e1f1845c8b83 0xc422e2c4070031)) (q (w 0xf7422e45c7870a 0x172e0b580288b93 0x17122e6c2610791 0x8ec13545c5880a) (w 0x17460f081ce8b9f 0xf222e9c17d024d 0x58c22145d58842 0x108c2d545d7889a)))) (q (q (q (w 0x1f6005807c8b57 0x163c2ae83db09fd 0x176e14f82508bb3 0x17762c0831f0ae9) (w 0xf241e784230235 0x178600382650bbf 0x1752125c29f0495 0x45c1e545d584ce)) (q (w 0xa6412845e38846 0x1140cc45e5847a 0x17a60f384748bcf 0x16922f5c25b0605) (w 0x114177448f891e 0x422f6c2d70b4b 0x10c0cc4497892e 0x17c60c581a88bdf))) (q (q (w 0x89224cc4990041 0x8140d345f381aa 0x17c10081a88beb 0x17e6170848e8bef) (w 0x10d22fdc41b077d 0x63c0d445fd8586 0x180620d83bc8bff 0x10da301c2d705dd)) (q (w 0x17c182460582fa 0x182606a839a8c0f 0xefa305c2c30731 0x1140cd43bf821e) (w 0x16e602b85b88c1b 0x183e20883b30779 0x12ce00085a10965 0x181a2d0c1e108e9))))) (q (q (q (q (w 0xfd4238461185be 0x129625280208c27 0x65a18bc3170b39 0x8f41454615831a) (w 0x128626a84a08c2f 0x147a30cc31905f1 0x170a30dc18d0316 0x76c2a9461d8642)) (q (w 0xacc22345538a7e 0x156a30fc269054e 0x1dc06a84fd0016 0x17c183407780f2) (w 0x85401182128c43 0x32406685ae8427 0x63c10381ce8193 0x102400b840a842b))) (q (q (w 0x102e16f85628813 0x1392311c1d508e5 0xd1c238462580be 0x114e22986068c4f) (w 0x6aa262c4d30989 0x158a314c18b00be 0xfd4239462b868e 0x44266849e8c5b)) (q (w 0x18be0528198893f 0x10e02181ed0331 0x18c61ab81ed08e9 0x9c413982330489) (w 0x91625080208467 0x8820fec01703f9 0x53c0c3427381aa 0x123426a84b4829f)))) (q (q (q (w 0x185a246c00101ea 0x125400044a18532 0x125624e80108003 0x82008c49b0021) (w 0x135425f4021894e 0x127626b84b68937 0x12e2253c4d30951 0x134c00044a989a6)) (q (w 0x125626884948003 0x12b2010c4d10041 0x5740a744ad899a 0x63c10084a2829f) (w 0x128e100821e82bb 0x12d629681bb09d1 0x145225bc015011d 0x2cc17b44b98b42))) (q (q (w 0xd1c2b944bf85f6 0x17c29444cd8ae2 0xd1c2be44d189ce 0xfd42c644d38b02) (w 0x81c29044d58b1e 0xecc2fd44d78406 0x185e08b83d08bf7 0x18ce0b4816d01d9)) (q (w 0x18d615482b10501 0x18de17d823b0625 0x15c231cc18f034d 0x15ca31dc37306ea) (w 0x18ee31d857b06f6 0x153a31ec2030a9d 0x80c296863f836e 0x190e0c684548c83)))))) (q (q (q (q (q (w 0x1382322c3df08b9 0x1262323c1b70376 0x14b2324c20b0412 0x13a4303864b836e) (w 0x69c25a464d838a 0x9cc30a821f0242 0x153c327c20303ae 0x15f40c682df0c9a)) (q (w 0x13fc2c085150aea 0xacc134464d8c76 0x194e1d984548ca3 0x12ba32ac2070351) (w 0x2d40458049094e 0x9cc1108095005e 0x87a04ac199039e 0x43c31c44af82fa))) (q (q (w 0x124232cc2070caf 0x196e17382e5010e 0x17ca32ec10f0bf5 0x65a2f9c1d702fa) (w 0xe6232fc1dd01e6 0x77424b8345057a 0x129410581cf03be 0x964000865b091e)) (q (w 0x17ec1de810d0212 0xecc20d818d07b2 0x662084c2e505ce 0xb9422a410d83ae) (w 0xc42173c3b9057b 0xc6e18d84a580ca 0x17ee00580d500f5 0x194a32dc3730af9)))) (q (q (q (w 0x66a084c18d0212 0x6a4090839d00e2 0x14b427482070c72 0x5f42a781b7038a) (w 0x163c16184130876 0x634084858b0b92 0x6dc2f9854e8213 0x162c32c852d096a)) (q (w 0x15741f183df0b1e 0x15f418c845d0212 0x17ce18c845c8213 0x10d2084c10907a6) (w 0x422329c2c30826 0x42627f864d0cb6 0x1644326c45f0b19 0x4262c085150212))) (q (q (w 0x13a2327c18d0c9d 0x198e2a78661838a 0x22404384b301ad 0x16941cd83bb010a) (w 0xb641a184550672 0x193c0c682e70ace 0x115411c8000810f 0x1241a282d9066e)) (q (w 0x130c26084ad093e 0x3c407981730266 0x73410f80850112 0x9cc0e786150332) (w 0x35e0c6820303ae 0xb641a185a50cc5 0x15f404380d70ace 0x63432f40878cb6))))) (q (q (q (q (w 0x42404384fe81af 0x107c1e440878b02 0x21e04385148213 0x63410181d70129) (w 0x21c2308590812b 0x8e625480f4810f 0x6340ef80470331 0xd1602f84d8808f)) (q (w 0x115220fc2d70609 0x1632254c2db0772 0xa2256c58f0826 0xe3c01444b384ce) (w 0x196e0eb82728c9f 0x168232fc375083d 0x21c2c0866586a6 0xbc258808a8ccf))) (q (q (w 0x63406b8199092a 0xb8c01983048117 0x12c607885a28067 0x1522334c61501ae) (w 0x133c201466b836e 0xfb4099466d893e 0x13a40e284d687db 0x149a323c2030c8e)) (q (w 0x19ae2b386190cd6 0x3c41f6845505c2 0xd5424b849b0682 0x22c33481d10086) (w 0x82c2d0847306aa 0x18541018209040e 0xfc021803d01ae 0x191c0f0818d0332)))) (q (q (q (w 0xf430c40438662 0x199c02180868c8f 0x22c0e7404389fe 0x6340f085a106aa) (w 0x2c163466f86f2 0x4cc1fa839d00f6 0x7405b80b50092 0x131c24d84ab0036)) (q (w 0x1254078802f0116 0x73c0e68493092e 0x35c33786150332 0x7842d0847306aa) (w 0x18c4337401d831a 0xcc4318801c816b 0xd5411c8010803b 0x16840e6813f01c2))) (q (q (w 0x6340f086310c2a 0x199c0438043003a 0xd7424a84c8803b 0x10c04d81ce8087) (w 0x11cc14b80d7016f 0x8e60c681e10b42 0xfb200ec01d0b01 0xc40e8845502b2)) (q (w 0x2e40454031805e 0x56633285668173 0x15f4163c3470b41 0x762c0801d010e) (w 0x9ca043c3530c55 0x7428a427383b6 0xd761018272803b 0x166a24dc18f0ca9))))))) (q (q (q (q (q (q (w 0x732105c20b0412 0x13260f184730282 0x17be0c681df0bdd 0x77e0c681df0c5d) (w 0x18ae055803900a5 0xf42317c2370605 0xfdc21a46558232 0x81c2d342bf857e)) (q (w 0x1996101865a87ef 0xa2a333c2650011 0xcfc00a8465055a 0xbdc31580530476) (w 0x932145c3190c32 0x153a156c23b04ee 0x75c2574095812a 0x124a337c203095f))) (q (q (w 0x1672338c5ef01ae 0x19bc2a746738642 0x120423e86758b1e 0x19e616b83028cef) (w 0x13fc00e86770b21 0x19ee232858c8cef 0x7460e880f10265 0x78423983f50cf5)) (q (w 0x7424286770b1e 0xb843178454803b 0xd5430c84cd0cd2 0x168401e803f0682) (w 0x7840c686310332 0x71416384e6899b 0x7633b801d099a 0x16bc30c80370515)))) (q (q (q (w 0xd54338820a8517 0xdcc05a85a106ee 0x15d418d852c8417 0x81c1ba836f09d2) (w 0x741b9820b016a 0xb84181401d8cee 0x107412c83bc816b 0xba416380948417)) (q (w 0x74200ec677003a 0x56204ac5b10172 0x160427f8677003a 0x7840c68094803b) (w 0xfb204ac49f0986 0x95c05a40b981ce 0x39e12b8302816b 0x9320acc01d0a29))) (q (q (w 0x11ca0e8c23d0532 0x16720f1c1e30802 0xd241764257863a 0xe0c16c84930486) (w 0x86010859b0996 0x5e409883f90299 0xbe2098c1dd01e6 0x2b41d8414d86d2)) (q (w 0x35c023802082f3 0xe341c580288043 0x162c32c852c808f 0x121c1958645036e) (w 0x6a402f866283bb 0x8740c6852d040e 0xb9c2be4259836e 0x164083848f0b8e))))) (q (q (q (q (w 0x6a431c849700ae 0x14b415f85ef040e 0x4c42ae85750cc2 0x6dc12c858d0826) (w 0x96622f81dd031a 0x115402d83bb0001 0x15d425482d7083e 0x159c15f85ef0022)) (q (w 0x104c098855d09d2 0xcb4192831f0b1a 0x7742ec845f04b2 0x5642c78591031a) (w 0x8d402d84b08263 0x66c2f780d70486 0x63422a82f100f2 0x16e00582d7008a))) (q (q (w 0x14a203cc1310ce9 0xee424840d788c2 0x42c08384550c9a 0x6a431c830100c2) (w 0xdfc1bd80d7040e 0x8206bc18d0702 0x15742be856706fa 0x15d432284610b5e)) (q (w 0x121c1b783970b16 0x15c05d810b021e 0x81c06b81a90c72 0x860c681b70a5a) (w 0x13a42b3805b0ab9 0x841958325065a 0x861cb80210bba 0x93202dc35f05f1)))) (q (q (q (w 0xd9c15640bb8476 0x164206bc61905f6 0x56403c86750042 0x214024402189fe) (w 0xccc0e740798112 0x2160f0818d0b42 0x77c1ff82090129 0x168423981e307ea)) (q (w 0xc1c335408983c2 0x10c4219812500e6 0x8dc1da82a50222 0x124172828508aa) (w 0xf4018834b0002 0x16c40cc809501e2 0x105c25584bd0986 0x192424a8011093e))) (q (q (w 0x81c104818d03be 0x16841a081e30cde 0x78423983f507fe 0x126243854e8063) (w 0x1172018c0310b1d 0x2c16240498092 0x1241e9843b024a 0x55c045834b00f2)) (q (w 0x6c00f841902ea 0x12ac26184c70266 0xe5c24a849f0926 0x6642d880f10136) (w 0xffc1fa818d03c2 0x11cc0f181cd039e 0x163c33780310b42 0x15b200fc1e1031a)))))) (q (q (q (q (q (w 0x7840c684ed0bce 0x131415d82328063 0x4432483db0016 0x222024c4e50ab2) (w 0x77c02485a10696 0x11cc1ff81e30b42 0x39c2ac404983c2 0x41a583350ac2)) (q (w 0xbc099801b0116 0x442d8819901e2 0x78404d849f0986 0x73c1ff83f5031a) (w 0x168423981e3039a 0xc7c19580310092 0x63400f832d064a 0x81c320401b83c2))) (q (q (w 0xe5c0428238803f 0x6342f386628063 0x7c337803103c2 0x840ac801b0b1e) (w 0x38409f81328037 0x8600d84fe803f 0x14a018c1830891 0xdec2ba4049806e)) (q (w 0x1e622083b080e7 0x173a042c5e709d1 0x22e18980898562 0x2560d4815b0355) (w 0x36a073c1e10331 0x8ec13640c18182 0x4c616782808223 0x4ce16c83430b49)))) (q (q (q (w 0x56e0fb81f90031 0x4e00a80130819 0x181a0bac31505f1 0x96c30741cf85ae) (w 0x77e0be84a283bb 0x78e1d684570751 0x28e05380a30c05 0x884050809d0c05)) (q (w 0x27c10f409d8146 0x114073409f8446 0x83402e81a88143 0x28e08d83d080bb) (w 0x87a073c0f30961 0xd2c2f440f383ce 0x69c09080f283f3 0x79c102818b032e))) (q (q (w 0x4860a1821e81e7 0x17220a1c1e5032e 0xd2c17741e58906 0x11f42e4420985b2) (w 0x8ce1a58474841b 0x65a016c02d0b45 0x61a06fc0e301be 0xdc418240e382c2)) (q (w 0xdec182418785be 0xcac322419785be 0xf8c195845c846b 0xc1c15183048473) (w 0x9b61ba839884b3 0xa160d181bf01f9 0x14da14cc2a10499 0x13aa150c5770cae))))) (q (q (q (q (w 0x69c0d4810f00be 0x2c402942a38542 0xb041a8826c8163 0xa960c581a684db) (w 0xb0602680510121 0xc5c2da80cb00d5 0xb1e08a83ca858b 0x11a405e80a9011d)) (q (w 0xc6417b40a9867e 0x86c012842a85c3 0x7d400c42e582de 0x1402a430183e6) (w 0x14fa125c0b30496 0xa0a181c51f0cba 0xbe2088c2810222 0xb7c22a404f809e))) (q (q (w 0xc1610285a68507 0x11ca183c1e9043d 0x2c2e9431783b6 0xc761ad84748637) (w 0x5cc12241eb83d6 0x51c0a5822482e7 0x8960028052828f 0xcce0e281bd00a5)) (q (w 0x6aa19ac18b0b4d 0x8042ff43498316 0xdc60f0847286a3 0x14a1bec1db03bd) (w 0x3a41e7437f8006 0x2e60a080b881d3 0x7720a0c3150299 0xecc300414d87aa)))) (q (q (q (w 0xc560c680a083bb 0x10a2010c1950041 0x721c0c427004e 0x47c00d401d832a) (w 0xe0e03483108037 0x15ea1d6c16d0051 0x21e04385650696 0x141c1dcc20104e5)) (q (w 0xeee284850509b6 0x14121eac03b011d 0xa21f6c507031e 0xc7c18743ff870e) (w 0x103618b85068803 0x11c2096c12d0019 0x2b406d44178696 0xf5606183d48833))) (q (q (w 0xf0220ec3e10795 0x621e0c10f07b2 0x1aa20fc36706d6 0x10a61888427806e) (w 0xb4a218c4830c39 0xa761d583af053a 0xd861b283610031 0x41e0c881070be9)) (q (w 0x62090c1490241 0xf3a00cc1f103de 0xb20a4c3cb0ca2 0x66406f80a5052e) (w 0x6a42f4859f0286 0xb60f3818b034e 0x2961d880c1074d 0xb2060c319061d)))))))) (q (q (q (q (q (q (q (w 0x9a2016c205076a 0x5440c240df854e 0x49a0a1c44b0886 0x14a090c12102ee) (w 0x1812093c2fb097e 0xa7c1d8415187ea 0x51402141ef8536 0x5161a985808087)) (q (w 0x7c62ba83750b01 0xd962c683b30b15 0x15e42ca814d0b25 0x162c0a6855c8867) (w 0x11062c7858d0aea 0x10ce2af84330b2d 0x112e2c6841b0b15 0x8a611682290891))) (q (q (w 0x1574248c25b03b9 0x124e2c685750b16 0x11c40a2c1450acd 0x85a24ac59109aa) (w 0x94251c21b036e 0x14d2254c469004e 0x15a2255c53705ae 0x142a1d9c56b0766)) (q (w 0x145c2878519029a 0x12f6003824c8963 0x302262c18d0ba1 0x5642a1428b8516) (w 0x12c6258851a898f 0x14ea265c0ab011d 0x59c07644cd82b2 0xcfa0b3c0290b96)))) (q (q (q (w 0x59c275c0cd018a 0x13b6003824e82cf 0x153c2c783f5062d 0x142e29d858d0b22) (w 0x15b6108846107c6 0x84c1f381bd0205 0x142a2b6c0290ada 0x11942b6450b8422)) (q (w 0x17942758167002e 0x12a4276800704a2 0x163432e852c89d7 0x13aa276c4ff0b16) (w 0x78428a44eb88d2 0x164426a84730a76 0x194c2ae40f981f2 0x15b62c7858d0b02))) (q (q (w 0x15b42bbc4d50b21 0x185c134838507ba 0x54047833f08c2 0x1c00183d3049a) (w 0x12a4250816f0046 0x23c13b8616811f 0xd74274408f82de 0x40a2bdc54f0b02)) (q (w 0xf9407c41038342 0x124c23086190206 0x93400b816707a6 0x12a425084eb000e) (w 0x5f42a740f9811e 0x135421b82110207 0x112c2c784ff09da 0xf9c1f184610b22))))) (q (q (q (q (w 0x11941e9808f01f2 0xcfc23284a0811f 0xa207cc0cd018a 0x23e25480f9011e) (w 0x11cc2a781e70a29 0x112e2c884d502cf 0x93a047c469011d 0x7ea254c2770476)) (q (w 0xea20fdc015002e 0xa6c12944eb8152 0x1425b459784f6 0x112225bc24f04a6) (w 0x5842cb859d88b2 0x6e41f445b582de 0x13322e9c3d10ba3 0x135423945ef836a))) (q (q (w 0x84c230850a8bff 0xf4c0e184ec8a17 0x8ae11583b08c03 0x16d428582110c01) (w 0x5ac0b784a907a2 0x132e01c84ca8423 0x124a115c22d0455 0x334251422d87ba)) (q (w 0x128e10885e5067e 0xadc1f183df0701 0x31419e84b70052 0x165c25485e50946) (w 0xf8405140c58422 0x3fe07f81528147 0xb42062c4690189 0x1122108c27b0536)))) (q (q (q (w 0x8a215bc21108ae 0x8ec13442298422 0x132c22d82f885a3 0x8c250833d867e) (w 0x3e21c0c0c5004e 0x15ec29d40f9804a 0x155c03b84ee88af 0xc4c02b806508ae)) (q (w 0xf941ee803d0b9e 0xe4c15b861907c6 0x8b61f1822c80ef 0x84c1e98077070a) (w 0xe040b0816f004e 0x1de06280f9042e 0xb4215bc4570b21 0x13400444a384ee))) (q (q (w 0x142e0da844a8953 0x6dc03bc21300ee 0x16d601b80088af7 0x9de13b82470b66) (w 0x86c013816f0451 0x8a603b80f90af6 0xf42265c4cb05f1 0xe1413d84930946)) (q (w 0x5ac0b083810892 0x15ec10d802702de 0x3e41e982290912 0x132c19f422980ee) (w 0x13433383128893 0x132e02782f9084e 0x9dc2bb83d30ad9 0x86c01383930c32)))))) (q (q (q (q (q (w 0xfa213bc0f9036e 0xf440e1822b04f6 0x9dc1c284a3064a 0xb94013816b0702) (w 0x1dc11481b70436 0x118406280f9011e 0xa8427c407788d2 0x6c28e408f8a4e)) (q (w 0xcfa00dc5430a06 0xc0c27a40c587aa 0x197428140f98a7a 0x86e2ca852f0b26) (w 0x186418c80370625 0x1de23280768453 0x11c2115c3010345 0xf8c13bc5910aee))) (q (q (w 0x1dc14f82530682 0xdf427f42a188c2 0xdf60de84cc8607 0xe061f385ef0426) (w 0xa841af829f049a 0x16742e843d580ee 0x121401844f98426 0x15dc23884328063)) (q (w 0xf4427c80310867 0x58410883d5048e 0xd04013816f02d6 0xc3c1b1836106be) (w 0xa7c15682a105e6 0x17bc109403180ee 0x6f411380fe82c3 0x4f41f281610306)))) (q (q (q (w 0x10ac0d785d281ff 0x4f610b8213004a 0x10cc0db82e50145 0x93400380ff027a) (w 0xd8c1b0835f0682 0xab415082f3061e 0xe040188077053e 0xcec03b82a106be)) (q (w 0x16fc2a7403180ee 0x142207fc53b00ef 0xc209ec1e103b6 0x17c26f403188ca) (w 0x8428641618a6e 0x43c314416b8a6a 0x14bc19a84ee82df 0x9320c1c5790a3a))) (q (q (w 0x193c06041af87c6 0xc623480308423 0x13ba10bc3bb0a25 0x16242ab851d0cb6) (w 0x135c29d42278a86 0xb961af85da8543 0xbce2a182030aad 0x11221b0c63d0a75)) (q (w 0x2f619f83a9017a 0xfb21c0c2150a75 0xe241ff43bb8c36 0x2430b84eb07ab) (w 0xabe15784a087db 0x13fa1ffc2010a8d 0x10ce21b81038206 0x11521ffc3ff0a49))))) (q (q (q (q (w 0x80404744eb831e 0x23e29b85270a92 0x14c227cc0c3067d 0x32c27c450d840a) (w 0x14f4101855089f3 0x14e41a985348a4f 0xec004456d8a86 0x14fc01085188077)) (q (w 0x29c14880428a33 0x184c2098437086a 0x146a021c3f50c5a 0xeaa148c5410042) (w 0xfd421b43ab8832 0x104e158826a87eb 0x4f428385e90a61 0x70402a443588ea))) (q (q (w 0x31418845078346 0x11640dd80a4818b 0x9415484488a37 0x10540a8444985a6) (w 0x14f42a085310a7e 0x57428244f589ea 0x8428b84f10a12 0xe1405e44f589ea)) (q (w 0x43c10381a68a7b 0x8428b84f10a0a 0x6d423284ec89e3 0x15061f3853f87a6) (w 0x86a2bdc24f07be 0x11941e9851b09ea 0x542cb85db0437 0xf9c1f1827d04a2)))) (q (q (q (w 0x9462bd824f07be 0x9f61dd84f10a75 0xf8c12884f1836e 0x15ec12783df07ce) (w 0x93c1f3857b099a 0x9ec22c80a4849f 0x16c02882e5009e 0x9460de824f064a)) (q (w 0x93c19282e50435 0x86e1f3825104f6 0x86c05684590761 0x93c192805b05ca) (w 0xf9c12884f104f6 0x70c232844a8437 0x86c128c3e9037e 0x9ee23284928437))) (q (q (w 0x6bc0e8829b0a7a 0xb941e9821b07c6 0x163a10dc24f064a 0xfb420784338866) (w 0x11942bb804d037a 0x14521f6c32500b6 0x13d629d840f8042 0xfb428dc3dd07c2)) (q (w 0x2f429e83870946 0xf840e8824d0536 0xc9410d83df07ba 0x2f612783d305ca) (w 0xf9c05e85410999 0xf9429f421b84a2 0x1940ac80f884a3 0x9ac189822900a6))))))) (q (q (q (q (q (q (w 0x119413d80c5071e 0xa7c128845b05f2 0xf940d781d1002a 0x93c1e9821b07c6) (w 0x6f415b40f9817a 0x93414f845b009e 0x3e41f084cd07be 0x2f6230824f017a)) (q (w 0x3e629682050a9d 0x14b20d7c4690179 0x4dc076421b8316 0xac415a83d08453) (w 0x14b41df84fe849f 0x9ee16b85ea84a3 0x8b61c283d30459 0x2b4199808101b5))) (q (q (w 0x8b2040c00505f2 0xf941be40ad88ca 0x131c0328456845b 0x13b40da84930626) (w 0xf941f1823b07a6 0x2b4234822d07ba 0x124a172c1af08ca 0xf8c1e982e50632)) (q (w 0x1332172c46507ba 0x5c0fd80fd0a0e 0x8b41728253002a 0xf8c1f28007000a) (w 0x11840d78469015a 0x8b61f08492815b 0x10aa172c3e10881 0xe441084333856a)))) (q (q (q (w 0x14cc32985388423 0x15dc0ac85190522 0x28e2f780a286fb 0x844116833307d2) (w 0x8ec00383d3048e 0x8461ea849507aa 0x20619280810761 0x17fc2a980430b1d)) (q (w 0xba4198859107a6 0x8c0408487072e 0x9c123824905a6 0x132c27a40438422) (w 0x6d40db844a8103 0xc6401183e90102 0x71c0dc806a8103 0xefe0e1848a871f))) (q (q (w 0xc64189838f0101 0x1412380430726 0x8c013823b000e 0x6f427a40438422) (w 0x7ec283851a8103 0xfa407e80150102 0xf4c129822d002e 0x20428584ec81fb)) (q (w 0x3f41f383df07a6 0x10c0038005070a 0x3f62f784ec8103 0x119402180810929) (w 0x10e23480ad035e 0x13e408e81b109d9 0x11a41e9833d0046 0xf741f2823d000e))))) (q (q (q (q (w 0xf941ee84ec8103 0x13e408e81b107a6 0xf7404084b70046 0x11a419f83e307ca) (w 0xea2040c23d000e 0x28a056c3250892 0xcf401280230856 0x92405682e507d2)) (q (w 0x2a411d82470182 0x8f40038469000a 0x165c0f140a38102 0x20405184950152) (w 0x8f423284610086 0xc601881af000a 0xf8c12940438676 0x28e1ef82528103))) (q (q (w 0xf94232846901f9 0x2a6018835f07a6 0x11a405e82470881 0x2a415680c108ca) (w 0x10e0188043053e 0x2a62b282c30ab1 0x9da056c5e90a29 0xa7c04084650682)) (q (w 0x10e23080430062 0x11941be81c1056d 0x6f41be408188d2 0xd7c23284690102) (w 0xf741f080a306c6 0xc414f804307be 0xd7c17b403187a6 0x7840c681cc8087)))) (q (q (q (w 0x10e19180428103 0xc1a051c1ed0639 0x83c11840bd82ee 0x119426a40198032) (w 0x5de0a280fe823b 0x16420d7c13d08e5 0x57429641e382ee 0x15d20fdc4ff0a9e)) (q (w 0x83e2c5856704f6 0x1572056c0ad0a9d 0xc5c2aa420f841e 0x14ec0ed854e8423) (w 0x8c620d856a845b 0x163211ec00500d5 0x124c200825503ba 0x7762c583e307a6))) (q (q (w 0x7741f283d301f9 0x7760a2807681fb 0x153a07ec46501f9 0x11942bb8317037a) (w 0x91e2c880fd0a76 0x9261af832505ed 0x13d213bc4150b1d 0x125215bc0fd048e)) (q (w 0x15d2172c0fd08ca 0x16342c7855d029a 0xc1e0d7853a829b 0xf9c07e84650299) (w 0x9dc1de414d856e 0x1004232825506ca 0x3f41e9814d05ca 0xc4232840884ef)))))) (q (q (q (q (q (w 0x49a021c4cd0086 0xc417d8037038e 0x3f41f484650812 0x5342d78319048e) (w 0xf9c021414d84ee 0x9dc12380fd029a 0x199427440438b16 0x153c29d85150b02)) (q (w 0x10e230804281fb 0x13320a6c3d909fd 0x3f2123c1bd0386 0x2ac02a4277838e) (w 0x91c0f140398072 0xade16b86428157 0x9ce2a383ff04e5 0x13a205bc4c9016d))) (q (q (w 0x13fa172c5750b4e 0x63c17281c702ba 0x162c2a7852d0402 0x6342f342018a76) (w 0x159c25a851505cb 0x8040da813d034a 0xc7c22e413d8a76 0x120c021813d0403)) (q (w 0x28427440438156 0x7141dd853b0a2a 0x159c02181b7037a 0x2860c785f68087) (w 0xc5a055c1db05c9 0x153c021811d823a 0x70c207413d8a76 0x10c09e853b037a)))) (q (q (q (w 0x4f60e1827c8087 0x17e2021c0430b21 0x18942b0427d85c6 0x10e230804285c7) (w 0x151c27280a10a49 0xbd412542e58ac2 0x46608c84b28497 0x66200ec3970039)) (q (w 0x10624b848f0082 0x164218ec1b902b1 0x77629d846103ba 0x7740ca81c302b1) (w 0xa5c05b41dd8a76 0x75c2df8203062e 0x2de0c685470ade 0x120c1f182cf0bad))) (q (q (w 0x4407080008647 0xbac26481cd033a 0xd6c22a82dd05b6 0x16fc10181d706b2) (w 0x2dc15b85490af2 0x6760c683970662 0x70c0e6c00d0221 0x83c15bc32b059e)) (q (w 0xb6e1f1855c841f 0x7142ba827b041e 0x82107c19d0ace 0x67410782dd8386) (w 0xada0cec38706de 0x772107c1c507c6 0x14ec2308043033a 0xd64020419d8b16))))) (q (q (q (q (w 0x12e40f080a30992 0x11440ca859106c2 0xe5c05b83b7076a 0x9ec2ae40418662) (w 0x130c05c42b78aea 0xd6c2648081093e 0x149c2df831706b2 0xa42a8859302aa)) (q (w 0xe5c19880b70082 0x118422883870712 0x2de10782dc8083 0xada05cc1c309fd) (w 0x1042c58567016e 0x67429d838706de 0x14b2020c04303ba 0xd9205bc4e90c0e))) (q (q (w 0xc8c291419d88ca 0x14bc18b827b07e6 0xb5c27585210052 0xe1c1c4836f036a) (w 0x17fa0eec5670086 0x4742a7420f88ca 0x15d40ce81dd0b22 0x14ec2c5851508c2)) (q (w 0xb40c58454823b 0x13fc1eb84ec805b 0x20cec58b0b1e 0x104421b41dd8326) (w 0x13fc2c683d702fa 0x136a13dc58b0a9e 0xf9c22e42b78316 0x6a424d850c867b)))) (q (q (q (w 0x9fc14d82d486b3 0x58c0c2427f8502 0x78a0c2c44d0886 0x14ba0f1c46108d2) (w 0x150c2ab850302ba 0x8c6118856882bb 0x78e234824703c5 0x9ee2bb827b0b1d)) (q (w 0xcb40e383e908b9 0x660bf801885ab 0x4740bfc1bd0a29 0x1060f184690082) (w 0x162a08ec05f09c1 0x7320a6c55d029a 0x73619581c3038a 0x1041c284690085))) (q (q (w 0xacc1e7404183c6 0xeb41e440438796 0x5b421541e3879e 0x14521adc3cf0792) (w 0x16a41e5421b8436 0x7f21b1c1e30b96 0x4ac14041fd802a 0x5a41e5437d8656)) (q (w 0xad41e4416982ca 0x178c01442b18562 0xe3e081821e870f 0x10c12f82c906f9) (w 0xe4e23f845c86fb 0xf02163c425058d 0x113c31043ad84b6 0xcf21d6c3ad04b6))))))))) (q (q (q (q (q (q (q (q (w 0x2842ba433d864e 0x153c274852d0a76 0xc42308408876f 0xfb61b88514877b) (w 0xb1a1ffc49d0b35 0x35427142c787c2 0x123c03082588813 0xfe421b4245848a)) (q (w 0x18404a417b82f6 0x4424b8001048a 0x46e075811a812b 0x14ea122c2e50a69) (w 0xdc4282425988d2 0x21c2c842e58a3e 0xb6416b857087f3 0x10461cd8580881f))) (q (q (w 0x160220dc1e70331 0x10de28a857d0266 0x159c2be83430b01 0x112624285c28883) (w 0xc4a0c3c05f030d 0xdc00285af0826 0x93201bc2fb024e 0x1ac17c800506da)) (q (w 0x173c060436d884e 0xdb4209c0250196 0x22c2d7436d8632 0x6e401b836d0117) (w 0x17cc0e383e1037e 0x22a19ec319067a 0x8142f8408b8632 0xdb6289854d0a56)))) (q (q (q (w 0x137429086650a3d 0xeec1b683590a0a 0x11fc240846306b3 0x71c0df81b9067a) (w 0x32c213436d80ae 0x115e086854e889f 0x116e29d85150776 0x1c417c83410821)) (q (w 0xd64274845b007a 0xdb42d7836f08c6 0x6e419e847f0902 0x1c60e38319037e) (w 0x40219ec413084d 0x5400b80530006 0x79c0f0853080a7 0x4061dd82170332))) (q (q (w 0x40608082f3044d 0x17d2113c21b0331 0x3bc0b8812f020a 0x62c102819b0446) (w 0x1624277852f01aa 0x1454007822703ce 0x70c2a78071007a 0x1ac065830e82e3)) (q (w 0x934002823b0c6e 0x1ae17c82fb053e 0x10d20b8c31902e2 0xf417c82278682) (w 0x109a080c3190202 0xbce04585cf004a 0xd661c6831f0621 0x74a100c4830401))))) (q (q (q (q (w 0x135c31c41f583ea 0x14dc255862086db 0x102a208c36d09be 0x10840a1440b881e) (w 0x75423985908287 0xfcc00180130a0e 0x14ec1b6852c8827 0x6d40de841308c6)) (q (w 0xf74241845d064a 0x154059847a86db 0xb340c240b3833e 0x68c0fb815b0827) (w 0x7cc20940b38166 0x6b20d1c1a30456 0x15c20f9c52505c6 0x14b41a581ad09a2))) (q (q (w 0x7cc20782ef0b22 0xe402a81f503fe 0x6d423581a3007a 0x6fc00180b30402) (w 0x117419281bd0382 0x6b201cc3dd0906 0x33a02ac63902c2 0x2ce1c4833f074a)) (q (w 0x11a415080550a59 0x414075836d0072 0x8040e081bd079e 0xe61ee8109036a) (w 0x3ae205840f0ac1 0x6fc0da80390bbd 0x9c0a1403987ba 0x177c06fc26901be)))) (q (q (q (w 0x6f4100845d0656 0xf7424181b5037e 0x6f406f803901d2 0x117419581bf0402) (w 0x13a201cc3dd0906 0x14b42ee80df8c42 0x177c12a839701d6 0x11741928039000e)) (q (w 0x70410081b5037e 0x1042074c48307ba 0x177c12a83cb020a 0x20c11683808213) (w 0x42421180290166 0x98c11f800500da 0x70410085910426 0x1c2ef80e908d2))) (q (q (w 0x6f40da81bf0072 0xf74241845d064a 0x19e2036c1b50a5a 0x15d42ef825506f6) (w 0x118c23082450afa 0xc9401c800700da 0x8040da81bf08ba 0xf740de84830382)) (q (w 0x139201cc581000f 0x15b42c8835304e6 0x11a401c80070382 0x3fc2c8406d837a) (w 0x1b60de846900da 0x20e06a83730735 0x2ce27785570afe 0xde424b817309f5)))))) (q (q (q (q (q (w 0xa4c0a3837306ee 0x11c41cd839f0446 0x159c10280d503d6 0x13a400383f90a5a) (w 0x2cc0de854f0382 0x6f401c806d07f2 0x15f2036c1c1000e 0x1604059c4e90106)) (q (w 0x70400381bd0a9e 0x1102074c06d08c2 0x1b6003806d08c2 0x14417e84bd0509) (w 0x11ec20385c5080a 0xa6c17e410988fa 0x67c23c815b030a 0x11f4193810903ee))) (q (q (w 0x4261ee81bd041a 0x1ea0a1c469076d 0x157c06a800b00be 0x16242ab852f0af2) (w 0xc120a3c4ef0a06 0xcc01a415b88a6 0x9f4025819300c2 0x4424b84a70002)) (q (w 0x138c08380bd016a 0x8141ba815b09b2 0xca417481950aea 0xd541ab83270632) (w 0xd74234851e8067 0xca401984dd0a52 0x126c2984033868e 0x15242a5805f08d2)))) (q (q (q (w 0xca401984e10a42 0x51c2c083470632 0x4241948319064e 0x6f4003834100da) (w 0x11a41c880c48067 0x7442ea83870afa 0x1340288009058a 0xf742f0861905c2)) (q (w 0xcc01c83470382 0x50a019c34100da 0xd601981c1037a 0x15c4273815b0a95) (w 0xcc01a863b0a52 0x7040de8007068e 0x48c0d640338072 0x15e402f822300f6))) (q (q (w 0x157a01ac0d5040a 0xf402682c500fa 0x14bc06a80350c32 0xcc27785030aae) (w 0x4240de81c10072 0x56a019c34100da 0x6fc019403586ea 0x6f407f4033836a)) (q (w 0x2cc2a740398066 0xcc01c84690382 0xe60038581037a 0x11ea025c32500b5) (w 0x1361b481410162 0x36a030c2b30501 0x1b61d383af015e 0x1ee08880250c6a))))) (q (q (q (q (w 0xce01981b501d1 0x2be18680cb03c5 0xf3c12b816d008d 0x4c2023c2610792) (w 0x62c20d40b187c6 0x2c619580b08167 0x197a05ac3270891 0x18d413f40bd80be)) (q (w 0x2de05b8574818b 0x75c06dc0850acd 0x42618f839281d3 0x49a088c1790149) (w 0x6d405b4123800a 0x4c631d80b6824f 0x10e1e580430855 0x78a0a3c34b0af9))) (q (q (w 0x40c21d415b8562 0x1441b582f882c3 0xc4405f83a880a3 0xc3a05fc029071a) (w 0x74a057c313015e 0x4de00b81370602 0x994187838b015d 0x45c31983ca82db)) (q (w 0x5ce1da82bc822f 0x13a20bcc18b0c19 0x51c23a4185886e 0xbdc250833e8327) (w 0x7ae20485448347 0xffa062c0c5061d 0x41c09080f70216 0x3de005831b024a)))) (q (q (q (w 0x5f42c684ad07e9 0x87a085c54f0b1e 0x119c29d836103b6 0x3fa090c54f02fa) (w 0x484085412588ce 0xaec07b410b8b1e 0x14ec0c7827100ba 0x724102819508c6)) (q (w 0x153c005817d0a5a 0x19bc29d405d89d2 0x1740da84630a2a 0x163c12a854f0aba) (w 0xc4c2ec810b0b22 0x19cc15a80ae80bb 0x3de19083df04c2 0x1152039c0730af9))) (q (q (w 0x6142b3410b86ca 0x6e407581308243 0x133411c845d0642 0x11f411c846308c2) (w 0x8e4075863b024e 0x11f422e84610642 0xd94275853a824f 0x118c0da80070a5a)) (q (w 0x11f422e832f08be 0x3ae23080eb024e 0x153c074c18d01d1 0x118c075853b0a2a) (w 0xeec1fb852c824f 0x118c29d8127036e 0x3ae27480eb0aea 0x49e2be82d90acd))))))) (q (q (q (q (q (q (w 0x3ac18f84610241 0x42a075c47d08ba 0x14ec29682d9031e 0x6fc2b380330afa) (w 0x118c23080eb036a 0x71c26640eb88be 0x118c075832d0382 0x1332075c47d08ba)) (q (w 0x3ac192812188c6 0x15f2098c47d08ba 0x15d405b817d85be 0xca409881b5016f) (w 0x3ac18c83250c76 0x4c6230847d08ba 0x18ec09881b9016d 0x3ac18c83250652))) (q (q (w 0x3ae23e846108ba 0x14b42c5865d0c99 0xf94098c3d309fe 0x14ea0c2c0eb07ba) (w 0x43c0d3820708c6 0xf742c583e509fe 0x7ce10d852d01d6 0x5f6230817d0ae9)) (q (w 0x3ac1f281b50241 0x106403c4121830a 0x1361b48141009a 0x22c03380690242) (w 0x5f418c81b5006e 0x6ec07583e307ba 0x61203cc47d030a 0x11840938079036e)))) (q (q (q (w 0x118c074853a80f3 0x6140dd85150a9e 0x7ec29d40e985d2 0xf741f281b50b16) (w 0x3a6074846301d6 0x3a2090c2db01d5 0x6f40744141836e 0x3a40a081f281d3)) (q (w 0x15d41bd85ea81d3 0xf742c580790242 0x1e6230857d01d6 0x19c034804d01f9) (w 0x159c18c80370116 0x3a407583e307ba 0x11f40c280790376 0x1360c281b508c6))) (q (q (w 0x132033c5eb0a1d 0x1b2026c185036e 0x1b613582a7004a 0xa7202ec05d09fd) (w 0x1e601280d9071a 0x1332043c0870bd1 0x103428440d988d2 0x153c18b853a81d3)) (q (w 0x11842bb84690b22 0x79c2f340eb8386 0x4861dd854f09d2 0x158427283050a49) (w 0xeec2c881210a8e 0x11a423081b90a2a 0x80407e4121837e 0x6fc09080eb07c2))))) (q (q (q (q (w 0x3f60e184690082 0x107207bc0f70b99 0x71c07e4121822a 0x7441ea833e81fb) (w 0x12c124835f0c56 0x11a41f983068283 0x5f601482630c3e 0x9a4091c2d10245)) (q (w 0xf24094817d004a 0x5042c8848b0796 0x70c23081bf038e 0x50607e83e108ba) (w 0x5c41c2835f0515 0x6e40df81c707c2 0x5f4090814082fb 0xb2c245414181fa))) (q (q (w 0xf3409582810592 0x84c067418584be 0x16d406e84690676 0x23417b82fb097e) (w 0x15417240cf8012 0x111c1f984690542 0x164424580cf04ea 0x68a02ac45d08c2)) (q (w 0x23402a835f0712 0x44c094825d0012 0x3dc1e583c9020a 0x50409081850052) (w 0x6fc1f0845d038e 0x3f40dc81c308c2 0x66c074818280ab 0xb4413c812f01de)))) (q (q (q (w 0xa841dd811502c6 0xccc1c4838502b6 0xcfc2bb84690562 0x120c01e862b055e) (w 0x71c025824906be 0x6e40e18461037e 0x15407e83e108ba 0xeec0cd82168097)) (q (w 0xf4234812f01de 0x89c17b82f904f2 0x16440df83cf08d2 0x122c21f81b9038e) (w 0x117423081c30096 0x2361f080fd00aa 0x23409583c70501 0x70c025848b087a))) (q (q (w 0x1541f0845d08c2 0xeec0d3852c811b 0x33e08284690542 0x33c1e781230291) (w 0x122c210808d02fa 0x6fc0e384610096 0xf8422e81b90386 0x50a025c05501fa)) (q (w 0x71c02583190372 0x17ca025c1c301fa 0x120c22e4055877e 0xc94075808d87ca) (w 0x3ac1f440cf81fa 0x156038805481bb 0x191a066c0cd06c5 0x3a62f480b30682)))))) (q (q (q (q (q (w 0x164a077c3df01ed 0x18142a240f782ba 0xc04841218bfa 0x1600280908007) (w 0xca004c02b0011 0x63c1fb402b837e 0x246236827a8067 0x62033c0670a2d)) (q (w 0xd9c20f83a10746 0xa9c1c5830e8033 0x11c062412385a6 0x6fc00683df04c2) (w 0xaa41d540478642 0x402062c2d3004a 0x6fc0e183e50402 0x622080c04d038e))) (q (q (w 0x4e40a980ed02be 0x4ae19386448253 0x144052829b0245 0x50619281bd05c2) (w 0x50e19281e5008d 0x11ac07d813901d9 0x16ea076c249083e 0xc940f240fb864a)) (q (w 0x52619683928273 0x120a9c47f0469 0xa002c03b0186 0x1262001c0050186) (w 0x1112002c58d07fa 0xee2d580290302 0x1004244838b071a 0x1172061c3f309aa)))) (q (q (q (w 0x99c01d83590616 0x135424483f30186 0x15f41a585ec8077 0x15d418a853b08d2) (w 0x159c26a80070a2a 0xec0e280fb09d2 0x30e234857c8077 0x7142a780b30969)) (q (w 0xbe4027803d0a2a 0x13a41a081450652 0x11a407e84cc809f 0xa9207ec0410056) (w 0x70428a852d01f2 0x162c296810f038a 0x56e0dd81c709fe 0x19720aec3670c31))) (q (q (w 0x110a0afc5f307a6 0xb3c05881cd0566 0x15d41d6855d07c6 0x12142c683f302be) (w 0x6dc29684e90b16 0x13540e1800d09fe 0x114104400d82b6 0x1042be81bd0a2a)) (q (w 0x56c274800d0ace 0xee1ee803a801b 0x49a006c4d5001a 0x1452058c4d501fa) (w 0x6f405881450b4a 0x36330800d0ace 0x17c23481970af9 0x402058c5750a5a))))) (q (q (q (q (w 0x13a418a85670372 0x3f626a81cb038e 0x14b41038335009d 0x13e1cb85a10372) (w 0x7402780fd0ae9 0x13e0ad84e8803b 0x3f62a783470bd1 0xc5429d84690325)) (q (w 0x1352080c56709d2 0x6ec080403b8076 0x4e401d854f03ce 0xee26a81b50a2a) (w 0x6dc05683470185 0x14542c0801d0a76 0x13a200ec03b036a 0xee02b80650bf6))) (q (q (w 0x1722032c3fb0b19 0xe426a41018652 0x58e0e384e882bf 0x79c07985ad09fe) (w 0x14b4102815f0a2a 0x40400640f3803a 0x1354079854f090a 0x16040c385748203)) (q (w 0x14b400681390be6 0x135424283dd003a 0x3cc2a7810109d2 0x2c429d41018afa) (w 0x6f424281590be6 0x135409c801d07ba 0x153c080804b001a 0x3cc2a7866101e6)))) (q (q (q (w 0x56a058c58b003b 0x5bc27f40f3803a 0x13a40e185750a5a 0x2c40e2861d036e) (w 0x6f428a84d5090a 0x741d6804e8203 0x13fc080855d0162 0x56e0db852d0386)) (q (w 0xdc04580570691 0x43c0ad8575038a 0x70c0db84ff0a5a 0x145400680b1003a) (w 0x2e20adc101037a 0x15d419484e9075a 0x1574006815b0632 0x3632580b10202))) (q (q (w 0x740a684910b19 0x2e60dc80b104de 0x37a080c1b50a29 0x14b4058825b038e) (w 0x13fa06fc2df0172 0x741b280df0782 0x2e429680b104b6 0x160401a804e81bf)) (q (w 0x15f41e084ff019e 0x96c05c852d01be 0x153c058801d06ca 0x71c0b8404f801a) (w 0x6b205cc3e5037e 0x13fc08783c10b72 0x74020831906ca 0x14b4058804f0aea)))))))) (q (q (q (q (q (q (q (w 0x2e206fc00d01f2 0x9bc26a80df019e 0x74020804f0aea 0x13a406a807c819f) (w 0xf42f485150366 0x153c17082fb0682 0x33c0dc84ff0b02 0x15d400e80410632)) (q (w 0x22a03ec00d009e 0x6e427f807d0076 0x9bc006854f0b02 0x13c2ba801d0082) (w 0xc4124403b819e 0x362067c20100fb 0xea06cc1b9036a 0x15d400e8041019e))) (q (q (w 0xee1f984d5009e 0x7401b81f90acd 0x15d4137800d0a9e 0x145401d857d009e) (w 0x402067c1bb036a 0x153c18c831f010e 0xec0278575001a 0x15f400680fc81bf)) (q (w 0x3f60da85150076 0x1b6060823b00d9 0x54166829f0149 0x18641a0847482b7) (w 0xf403a415f844a 0xdac002861901a6 0x82c0aa815f0126 0xe2c27f80290016)))) (q (q (q (w 0x6e402b806907a6 0x94c04585f300da 0x1604241815b049a 0x19426a84e901fa) (w 0x33c058801d06ca 0x79c027857504de 0x153c06f81b50a2a 0x2242cc4005801a)) (q (w 0x37c0678005094a 0x13c2ba826f003a 0x1400e84ec800b 0x2e00e826f029a) (w 0xbcc045844f0801 0xd1c30c82e10b02 0x2a032c01d0682 0x74085400b837e))) (q (q (w 0x1a629685150316 0xb642b3806508e9 0x2c28a81e700d2 0xec2be800501e6) (w 0x342a7804f0aea 0xe341c1400584de 0x1134096807a8017 0xee1f182cf0656)) (q (w 0x2f428a81b50a59 0xec027c581010e 0x142ae84d507e6 0x74174804100de) (w 0xee2ba800d0a9e 0x15d401d8483009d 0x74174804109aa 0x160201dc00d0a9e))))) (q (q (q (q (w 0x1042be834b0106 0x342a7801d05d2 0x4b4030842c809f 0xb3c191844d0886) (w 0xec190804f0906 0x13541f1801d07e6 0x7603780050aba 0x142ae83270b85)) (q (w 0x3e4110400589aa 0x11bc1a3857d01b2 0x1604006854f0736 0x11a41dc853a8077) (w 0xec1b9857d0a5a 0x1604006854f01aa 0x742b380050906 0xdcc2be80d909aa))) (q (q (w 0x120c2c080d50076 0x153c00e8567000a 0x13a2002c4d5001a 0x672002c00501e6) (w 0x3610081bf036a 0x164200ec4670aed 0x7428a854f0b3e 0x4240e3801d89ea)) (q (w 0xbac2b3403b8b7a 0x17a401680e90166 0x153c29685910b16 0x741f081b90a2a) (w 0x146a00ec1c50076 0x11fc016c2d508c6 0x760e0803b003a 0xee0d683170a5d)))) (q (q (q (w 0xfcc01d80ff0aad 0x3b423581050252 0x32409b853b0542 0x67c0d084a90852) (w 0x93402b800305f6 0xe841b3841f0b5e 0x6f400e834106be 0x6fc0da847f00a2)) (q (w 0x2fa001c31f02da 0x684254829b022e 0xc1708175049a 0xc7c22c816d04ce) (w 0xb8417981748007 0x14ec03b80f68077 0x13c233800c809f 0x6fc001803b0682))) (q (q (w 0x6f400e8459036a 0x6d4213400388fe 0xc4c1c683a102ea 0xc7c00e80030802) (w 0x8f412682fa8007 0xc4c1c6800d884e 0x3b201dc31f0802 0xbec25481a10452)) (q (w 0xec1568265078a 0xd9c20f836907d2 0x17cc0a081b5037e 0xe00e831f0006) (w 0xfc41f983ed0035 0x6429d846b026a 0x16d403c85af0052 0xda41bf81c90512)))))) (q (q (q (q (q (w 0xf0c1328367083e 0xbdc25f83e104ce 0xc00e80370492 0x66a00cc31f0be6) (w 0x11cc0f682e701ce 0x145410d857d0b1a 0x119c2bb84ff0b22 0x8bc23d84f50037)) (q (w 0x1f41bf80a50012 0xa340f7829b07c2 0xab41798299002a 0xf400c823b0496) (w 0xc7c2f98003003a 0x13e18f80d68033 0x99c14e830d00b9 0x6e400583e90832))) (q (q (w 0x740278019036e 0x48a005c31f0be6 0x5d420c83b103de 0x6600e831f05c2) (w 0xda432a84250895 0x6dc0dc83e90032 0xe2c01485f30006 0x660058401071a)) (q (w 0x6401d842702b9 0x2c2008313071a 0x115a005c01d063e 0x244233853b031a) (w 0x2bc0dc85150b22 0xe2c1c6842708b2 0x121c18f84010626 0x5d401e800b08fe)))) (q (q (q (w 0x33200cc01d0006 0xe2c08c81b108b2 0x5d401e801a8077 0x171c23f803b09ea) (w 0xa342d78359063e 0x16d4045800b0012 0xc126801506fe 0x6411d8175003a)) (q (w 0x4342ab400985c2 0x14ec1dd81af0a3a 0x4bc071814f03a6 0x6e416381150aee) (w 0xd64259800907c2 0x7f41bf85b50116 0x93400a801700a6 0xf431580190476))) (q (q (w 0x7400782e102ea 0xc005847f090e 0x12405d82fa8013 0xd9c1b585af0182) (w 0xc00580090742 0x512001c01d063e 0xe52004c31f0632 0x8e2005c0270046)) (q (w 0x8429d400f8906 0xc4c065800c802b 0x22a006c3190182 0x121c11a401980fe) (w 0x17d422882508037 0xf5c0da852d021e 0x6f42a7841509fe 0x96200ec58f0b16))))) (q (q (q (q (w 0x17c0cb857f0142 0x155c277852f0af2 0x153c0ed838e8077 0xec234853b0542) (w 0x14b40e785748077 0x159c039804989d2 0x11c0de81b50076 0x762c7801d0382)) (q (w 0x72c08f84af0521 0x38407a8203032a 0x78424f84bb0c2a 0xa5c040818d0992) (w 0x80c262809b0b3e 0xfac002403b8bd2 0x132424f84cf0806 0x26c2cf8297031a))) (q (q (w 0x10bc2f48203098a 0x13e2a7803b8076 0x7840c681c50109 0x15f2028c567009e) (w 0x7842c085b7041e 0x1324103864a80a7 0x141f5854f0cda 0x14c217803b031a)) (q (w 0x11d41b882970c62 0x1232029c58103c2 0x5cc040813f01c2 0x140427d8207007e) (w 0x6642d884f309b2 0x69a01fc1e1031a 0x11dc1fd801f02ae 0x39c000834f0982)))) (q (q (q (w 0x664017809701e2 0x7e0b9858a8003 0x85410380010101 0xfc2be801f0a5a) (w 0x16c40cc803d00b6 0x6340db81c3038a 0x14409c832503c2 0xb7401d854f00a6)) (q (w 0xac40664001809e 0xbe0a38566803f 0x153201dc1bf0a29 0xbc056403f8386) (w 0x772017c00104b2 0x31c0e9404f8322 0x15d401a84e880a3 0x1602029c5810a9e))) (q (q (w 0x2cc2874035806a 0x1342c8405b8af2 0xb7c288405d8b1e 0xd42a740618a1e) (w 0x1960028470806b 0x161a034c3d90b05 0x1b62ad84fd07b6 0x32034c0690ab5)) (q (w 0x22a006c29f055a 0x1be1708619067a 0x1d609085fd09ed 0xce203cc1650235) (w 0x1ee1a682ef012e 0xcac1c983e70261 0x118c00a407d82a6 0xcac1c983e7009a))))))) (q (q (q (q (q (w 0x164403e81b50a2a 0x5240e0802c80ff 0x14b2016c47f009a 0x18fc27485750066) (w 0x164403f853b005a 0x20616f85748067 0xdbc03d80e702f1 0xbc418882410486)) (q (w 0x1140d4805700b2 0x13fc1038567024e 0x13a42ae852d0006 0x6dc1dd81c30a2a) (w 0x15f40de8033063e 0x13429d854f08c2 0x118c2c8807f005a 0x118c2c840338b22))) (q (q (w 0x63401680da808b 0x13fa02bc53b03ae 0x1cc05b866f0372 0x15c23080030a76) (w 0x1fc016804d00ba 0x15e01980450b22 0x40c072809f0b45 0x159c10e82d908aa)) (q (w 0x1634173817b057e 0xd442ec84e900b2 0x80c016818f034e 0x15f402684ad0a76) (w 0x14b40df845f08c2 0x1662ae8515036a 0xbe4088829b0189 0x1641b4832505ee)))) (q (q (q (w 0x874022805700ba 0x11fc03f802d0066 0x1422016c591009a 0x6fc1b984db0c12) (w 0x15f40e3858106a6 0x7c402440338386 0x71c019804101de 0x429d403385d2)) (q (w 0x58a02bc0330093 0x11a42be80330266 0x12019c58100ae 0x166313805788ce) (w 0x14ec03dc46700c9 0xd4c0de807f82b2 0x1ea019c5810066 0x1dc29d858106a6))) (q (q (w 0xce2c083530066 0x2642ae860b0cd9 0xdcc19b8339051e 0x11d4238814b05b2) (w 0x1de1a9806507d6 0x16041a9846500c9 0x15f403b85808107 0x6e4019c0330106)) (q (w 0x16041a9807e80ef 0xce01981b500ee 0x11a42be834b00f5 0x760df801c80ef) (w 0x7403b81c309e9 0x153a03dc46d05d2 0x540e384e90156 0x145403b807b0a76))))) (q (q (q (w 0x3c23682e9003a 0xba4017400f8066 0x141f640158a2a 0x76234853b08ca) (w 0x28c336829505d9 0x52c28a806507d6 0xb6421784170466 0x7600e857d0696)) (q (w 0x145401080770a75 0x5600a81c3003a 0xd2c00ec12500c9 0xba4020857d0043) (w 0x6f400a8033000e 0x5a40e94007802a 0x1764219402f86c6 0x6fc23284ad000a))) (q (q (w 0x5400780210afa 0x1e00a81bd000e 0x142cf400f8ace 0x542338048802b) (w 0x5a409d40158a9e 0x3c2c8402183a6 0xa03bc4630067 0x40203dc13901de)) (w 0x19203fc1b7002a 0x1532041c581068e 0x189c239851303ce 0x1fe03f8044810b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389091381),(1,1080987620057194696),(2,15704498285),(3,1024085),(4,119311441043549),(5,122610177982639),(6,576946859391580244745016230040),(7,1736829),(8,217708402933788),(9,138554371817629),(10,12885925941),(12,69521167687169557667192981),(13,127008694149313),(14,12885925980),(15,127558852796607),(16,4746658321255195987923600290365594),(21,132506655031477),(22,1843324),(23,574474001295404530302396383386),(24,129758010237125),(25,2064596),(26,1008911875486179353),(27,569517707998593444809085976728),(28,132506654777469),(29,1384500),(31,123156644495424),(32,15436832980),(33,8855491125252241866918),(34,1532028),(35,8855477605105497710744),(36,12483272757),(37,128658364391593),(38,2072817),(39,218257487749171),(40,8228103644170304176287),(41,1008923977161310263),(42,8855482113653867192489),(43,12550381677),(44,102812726599771),(45,76170222652880401983791124),(46,1015920),(48,981902378591215668),(50,15704498268),(51,69521130645004340710416436),(52,8486511190181134729257),(53,65289927318518354549080212),(54,8855446071659553693792),(55,69521352163624641044594840),(56,139102651064489),(57,14631485535),(58,495234050352108588164725932129),(59,1736891),(60,100067035119783),(61,127008694264021),(62,139103322054838),(63,1532087),(64,14362042451),(65,128657893859419),(66,8265006135114770251867),(70,132506252411049),(71,69521130699098120485404758),(74,14457017799935294831572160902160695324),(78,391859901187997725),(84,8265096218101628436561),(90,132505446981825),(91,981902378725998686),(92,72846045741517460951449769),(97,1531994),(110,8855491125801930940616),(117,131957100601513),(119,15503909065),(125,127558450061505),(127,105565599539292),(129,105564391481393),(131,35737819226147),(133,128658296160306),(142,7084234319280879362071),(149,140752992248009),(156,132506655138005),(158,8855473089410235809972),(161,69823768085969035500888216),(168,37783101322572609930928169),(172,123157383282747),(176,7084306391171655860304),(179,105565196886124),(181,8855392020768249675860),(187,1008922877649961085),(191,1581108),(206,1080992568865898664),(239,4169256927623446454313),(241,1044962120969011358),(245,7379562404181669642273),(256,132506722246871),(264,8855301915236033724475),(274,878300893853974677),(280,1053968770869878868),(291,15033966778),(295,127008559980710),(310,508960090045980749),(315,1008911882130981033),(321,53882177380402),(332,130305551278274),(336,105565600006207),(337,569517102465497685766309298217),(344,127558852796623),(347,810731499501805592),(352,8043739782374401204373),(368,120960709206212),(369,7896161310237211942935),(385,6198669020846600183863),(398,123157584707643),(409,1080995317913739438),(418,6198790603742216781847),(429,8855491125252242129094),(446,8560329705424105840809),(473,1053968770869780564),(478,1080992569067528389),(524,864779649745617045),(536,132506252402889),(589,3959873558),(593,1049456374747553989),(598,16108044399),(600,72544183289049822015160372),(614,123157786034344),(617,123159933067357),(629,53881573171255),(630,1053968768857079912),(632,8855473089410235793576),(634,131953879056552),(699,138554573144173),(719,68726725025845),(735,68725651284027),(736,1004408282839171246),(748,131954818482281),(761,140753059373269),(762,35737819299878),(773,508960090515800137),(775,508965588745117766),(776,423388398590812185),(785,12684599404),(789,98966449619093),(811,463904850439495721),(828,51682885673030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1831404,get4 s1831404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1831404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xea2043c0150a29 0x16c2a44089864a 0xad415583a880b7 0x6ac08e85488117) (w 0x1404240918bea 0x118c2c884670afa 0x12a042c4670096 0x5c126404b88ce)) (q (w 0x864089837d0042 0x119c03f80430052 0x5e03b813907c2 0xf8400b8027005d) (w 0x24402f82b6802f 0x10c12a81050612 0x86012802306b6 0x8ec1e4808b03c5))) (q (q (w 0xdec0108419002e 0xf4315805b05be 0xf8429682f905ee 0xd042be8325038e) (w 0x1423981d500ca 0x4e402584630b22 0x1fc042846700ee 0xe6c16181ea802f)) (q (w 0xc6403540218732 0x1fc05c848a8047 0x9603b83e10be6 0x1dc01281390005) (w 0x70c231801701de 0x1642c84017837e 0x1b40a8402588c6 0x16142c3854d09fa)))) (q (q (q (w 0x9c01280c2804f 0xe4256848b0256 0x164400b807708ce 0x222012c1bd08c6) (w 0x10e411182b901a2 0xd0425680278206 0x14b400b820500ca 0x940de813900fe)) (q (w 0x118c2c8846700ee 0x1dc01281390b1e 0xa403c8050805f 0x2c00f82b10086) (w 0x11cc0ea854f005e 0x7042c8814307be 0x4e403f8331002e 0x118c03b8025037a))) (q (q (w 0x93c251401f88ce 0x1e417b83cb07a2 0xc9400b807f03a6 0xbe2014c077004a) (w 0xc9401480c70582 0x2c2e084670666 0x1dc0de81390006 0x1644311807f004a)) (q (w 0xcc41a0802708c6 0x11c42a78205003e 0x1dc09c81bd095a 0x119c00b84630b22) (w 0x163c03f852d004a 0x30c03b80250272 0x119c2318591000a 0x15d430884e88007))))) (q (q (q (q (w 0x59a005c57d00e6 0x2c001802d038a 0x1dc03f852d00f6 0x20c2c8400388d2) (w 0x30c233800308c6 0x119c00280448007 0x5401d40038006 0x1dc03885910386)) (q (w 0x119c03f819c802b 0xca00bc003002a 0x11a4269401f809a 0x13b41e984710402) (w 0x5c0268591000a 0xc233807f002a 0x13a42418034800b 0x1fc2968575033a))) (q (q (w 0x704002800308ce 0x561e9845d037e 0x70400a832500a5 0x14b410e80050a2a) (w 0x4200ac59f00fe 0xd3c1438283009e 0x15ac2b083b307de 0x5423482310ac6)) (q (w 0x11c423980a703d2 0x14b4001800508ce 0x13b2008c00700fe 0x167c00880030076) (w 0x11402b846700fe 0x440bf854e8023 0x62c233810a8023 0xc008807f0a5a)))) (q (q (q (w 0x11a42be80050102 0xb8400c806e8007 0xda002c31905f2 0x232006c005001a) (w 0xd0400e4011864a 0x4e401681a5000a 0x21c01640058862 0x5e00184f4802b)) (q (w 0x14b401683030a9d 0xc29d8017036a 0x6fc00a40198b1e 0xd1404740198032) (w 0x14b40c782a30936 0xa8400280030a76 0x540da81c10a5a 0xc00c81390022))) (q (q (w 0x14007802c800b 0x3e00184cc800b 0x1642008c0050b01 0x6602680158072) (w 0x441ba82ff016d 0x84200ec1c1036a 0x122c09585d900ea 0x11842bb84ad0b22)) (q (w 0x44001853b01d6 0x6400e8465000a 0x8dc0ec80948033 0x13ac136810703be) (w 0x13842c784d9013a 0x17c03182d70cf2 0xa840c7849b05c6 0x6fc0e081b50a5a)))))) (q (q (q (q (q (w 0xdd417f80030a76 0x6600c802b0022 0xe741cd83430151 0x242df8546803b) (w 0x14ec245845d0be6 0x164400380050006 0xd1c07f4009802a 0x9600180110afa)) (q (w 0x5dc17084650779 0x1401280ff0682 0x2400a80030b22 0x15d2004c0190aea) (w 0xb0c0b040158032 0x11c00885d90aba 0x54038804d0382 0xd0c27240198012))) (q (q (w 0xdcc00e802101aa 0x6400880050a9e 0x15f400a804d008e 0x163c0e0800908c2) (w 0x12b2008c009009a 0x24008804d08be 0x14ec32b852c8013 0x13fc00182a10006)) (q (w 0x242c581b5037e 0x46002800f0013 0x9da00ac0010b21 0x440048003000a) (w 0xc0de813c800b 0x2600280b5036e 0xc004801b048d 0x12004c55d000a)))) (q (q (q (w 0x1f40ac4011836e 0x14ec01981c3037a 0x2400280110006 0x182c02e40098aba) (w 0xd0c1b980070012 0x1c01685810afa 0x144c22f80148023 0x12200cc0030a76)) (q (w 0x145400dc02d0006 0xfc27e40198032 0x9bc002821d00d2 0x13400a401d8012) (w 0x183c001853b0b0e 0x15cc2c2825b003a 0x6400485130b06 0x1841bd8066802b))) (q (q (w 0x2400a801b0a1e 0x6dc00640158afa 0x2413781c50be6 0x3618f8005090e) (w 0x3600680110acd 0xdc03782f50045 0x6618c800904de 0x3600a800d0b01)) (q (w 0x6dc00281c50031 0xc7429d4015800a 0x3600683970006 0x5400281c50015) (w 0x442b3800d0a5a 0xc02a84f08017 0x2c00283970082 0x2c004826f01ba))))) (q (q (q (w 0x3400084b0801b 0x2413780030a76 0x600584610b22 0x9bc00280dd01f5) (w 0x42c080410012 0x119400540018016 0x4c11240018002 0xbdc018829908ca)) (q (w 0x1184004826f05f2 0x2c0208005038a 0x14ec19281588013 0x2c02081c30006) (w 0xd7c0ac400d800a 0xc29d800d0012 0x1400580410386 0x24006845c8013))) (q (w 0x60008005090a 0x14ec00b813902b1 0x140e180010006 0x3a004c01f0003) (w 0x5aa005c0050386 0x1c00480050386 0xc005802d0002 0x5037a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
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
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1831404 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1535,Z2768,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u92 Z565 92),Z1850,(R u124 Z3303 124),(R u92 Z565 92)⟩,⟨(R (R Z896 u66 66) u114 114),Z2183,Z4042,(R (R Z896 u66 66) u114 114)⟩,⟨Z1198,(R u63 Z2401 63),(R (R Z4140 u50 50) u114 114),Z1198⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z1610 u28 28) u64 64) u160 160),Z2838,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z648 6),(R u70 Z1950 70),Z3382,(R u6 Z648 6)⟩,⟨Z952,(R u124 Z2257 124),Z4064,Z952⟩,⟨(R u92 Z1309 92),Z2464,(R u92 Z1309 92),(R u92 Z1309 92)⟩⟩,⟨⟨Z431,Z1695,Z2897,Z431⟩,⟨(R u71 Z721 71),Z2025,Z3521,(R u71 Z721 71)⟩,⟨(R u6 Z1067 6),Z2329,Z4086,(R u6 Z1067 6)⟩,⟨(R u124 (R u92 Z1417 92) 124),(R (R Z2618 u59 59) u179 179),(R u124 (R u92 Z1417 92) 124),(R u124 (R u92 Z1417 92) 124)⟩⟩,⟨⟨Z490,Z1780,(R u125 (R u121 Z3137 121) 125),Z490⟩,⟨(R u1 Z798 1),(R u57 Z2078 57),Z4019,(R u1 Z798 1)⟩,⟨(R u71 Z1144 71),Z2360,Z4113,(R u71 Z1144 71)⟩,⟨Z1488,(R u124 Z2682 124),Z1488,Z1488⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u63 Z1549 63),(R Z2800 u114 114),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z599,(R Z1900 u69 69),Z3310,Z599⟩,⟨Z902,(R (R Z2196 u59 59) u171 171),Z4050,Z902⟩,⟨(R Z1214 u72 72),Z2412,Z4145,(R Z1214 u72 72)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u92 Z1618 92),(R Z2854 u127 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z661 70),(R u71 Z1993 71),Z3415,(R u70 Z661 70)⟩,⟨(R u92 Z982 92),(R u124 Z2265 124),Z4068,(R u92 Z982 92)⟩,⟨(R (R (R Z1345 u28 28) u59 59) u155 155),Z2483,(R (R (R Z1345 u28 28) u59 59) u155 155),(R (R (R Z1345 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z443 u2 2),Z1724,Z2909,(R Z443 u2 2)⟩,⟨(R u71 Z729 71),Z2042,Z3746,(R u71 Z729 71)⟩,⟨(R u6 Z1074 6),Z2334,Z4092,(R u6 Z1074 6)⟩,⟨(R u92 Z1422 92),(R (R Z2641 u113 113) u123 123),(R u92 Z1422 92),(R u92 Z1422 92)⟩⟩,⟨⟨Z519,(R Z1794 u67 67),(R u125 (R u121 Z3150 121) 125),Z519⟩,⟨(R u65 Z821 65),Z2117,(R (R Z4025 u50 50) u114 114),(R u65 Z821 65)⟩,⟨(R u71 Z1152 71),Z2367,Z4117,(R u71 Z1152 71)⟩,⟨Z1496,(R Z2696 u114 114),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1565,Z2807,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z628 u69 69),(R u6 Z1920 6),Z3319,(R Z628 u69 69)⟩,⟨(R Z924 u3 3),(R (R Z2219 u105 105) u123 123),Z4054,(R Z924 u3 3)⟩,⟨(R u57 Z1231 57),Z2421,(R (R Z4151 u50 50) u114 114),(R u57 Z1231 57)⟩⟩,⟨⟨(R u1 Z377 1),Z1637,Z2871,(R u1 Z377 1)⟩,⟨(R u70 Z676 70),(R u71 Z2002 71),Z3446,(R u70 Z676 70)⟩,⟨Z1013,Z2276,Z4077,Z1013⟩,⟨(R (R Z1374 u89 89) u123 123),Z2487,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z466,(R (R Z1744 u66 66) u114 114),(R u57 Z2927 57),Z466⟩,⟨Z739,(R Z2059 u72 72),Z3823,Z739⟩,⟨(R u70 Z1099 70),Z2340,Z4096,(R u70 Z1099 70)⟩,⟨(R (R Z1453 u61 61) u157 157),(R (R Z2646 u113 113) u123 123),(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩⟩,⟨⟨Z528,(R (R Z1824 u44 44) u164 164),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z528⟩,⟨Z847,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4032,Z847⟩,⟨Z1163,Z2383,Z4123,Z1163⟩,⟨Z1510,(R Z2749 u113 113),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1585 u127 127),(R u63 Z2815 63),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z641 6),(R u70 Z1938 70),Z3373,(R u6 Z641 6)⟩,⟨Z942,(R u124 Z2252 124),Z4058,Z942⟩,⟨(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R (R Z1292 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z399 65),(R u1 Z1659 1),(R (R Z2883 u64 64) u184 184),(R u65 Z399 65)⟩,⟨(R u7 Z700 7),Z2011,Z3491,(R u7 Z700 7)⟩,⟨Z1037,(R (R Z2299 u61 61) u173 173),Z4082,Z1037⟩,⟨(R u124 (R u92 Z1410 92) 124),(R u57 Z2505 57),(R u124 (R u92 Z1410 92) 124),(R u124 (R u92 Z1410 92) 124)⟩⟩,⟨⟨Z477,Z1752,(R u124 (R u92 Z3096 92) 124),Z477⟩,⟨Z775,(R u57 Z2070 57),Z4015,Z775⟩,⟨(R u7 Z1124 7),Z2346,Z4102,(R u7 Z1124 7)⟩,⟨Z1483,Z2657,Z1483,Z1483⟩⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1829,(R u125 Z3193 125),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨Z873,(R (R Z2166 u105 105) u122 122),Z4038,Z873⟩,⟨Z1176,(R u63 Z2392 63),Z4130,Z1176⟩,⟨Z1526,Z2757,Z1526,Z1526⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z1538 63),(R Z2776 u50 50),(R u65 Z31 65)⟩,⟨Z580,Z1851,(R u124 Z3307 124),Z580⟩,⟨(R (R Z897 u66 66) u114 114),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4046,(R (R Z897 u66 66) u114 114)⟩,⟨Z1204,Z2404,Z4141,Z1204⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1612 u28 28) u64 64) u160 160),Z2839,(R u71 Z311 71)⟩,⟨(R u6 Z650 6),(R u7 Z1976 7),Z3384,(R u6 Z650 6)⟩,⟨Z957,Z2260,Z4065,Z957⟩,⟨(R (R Z1320 u89 89) u122 122),Z2465,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z433,Z1704,Z2906,Z433⟩,⟨(R u71 Z723 71),Z2028,Z3524,(R u71 Z723 71)⟩,⟨(R u6 Z1069 6),Z2330,Z4088,(R u6 Z1069 6)⟩,⟨(R u124 (R u92 Z1419 92) 124),Z2626,(R u124 (R u92 Z1419 92) 124),(R u124 (R u92 Z1419 92) 124)⟩⟩,⟨⟨Z493,Z1784,(R u125 (R u121 Z3138 121) 125),Z493⟩,⟨(R u1 Z806 1),(R u57 Z2080 57),Z4020,(R u1 Z806 1)⟩,⟨(R u71 Z1146 71),Z2361,Z4114,(R u71 Z1146 71)⟩,⟨Z1490,(R u124 Z2690 124),Z1490,Z1490⟩⟩⟩,⟨⟨⟨Z161,(R u63 Z1550 63),(R Z2801 u114 114),Z161⟩,⟨(R Z602 u5 5),(R Z1901 u69 69),(R Z3314 u127 127),(R Z602 u5 5)⟩,⟨Z903,Z2205,Z4051,Z903⟩,⟨(R u57 Z1220 57),Z2413,(R (R Z4147 u50 50) u114 114),(R u57 Z1220 57)⟩⟩,⟨⟨Z368,(R u92 Z1619 92),(R Z2856 u127 127),Z368⟩,⟨(R u70 Z664 70),(R u71 Z1994 71),Z3417,(R u70 Z664 70)⟩,⟨(R u92 Z985 92),(R u124 Z2266 124),Z4069,(R u92 Z985 92)⟩,⟨(R (R (R Z1346 u28 28) u59 59) u155 155),Z2484,(R (R (R Z1346 u28 28) u59 59) u155 155),(R (R (R Z1346 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z447 u2 2),(R Z1741 u66 66),Z2910,(R Z447 u2 2)⟩,⟨(R u71 Z730 71),Z2043,Z3754,(R u71 Z730 71)⟩,⟨(R u6 Z1077 6),Z2335,Z4093,(R u6 Z1077 6)⟩,⟨Z1428,(R (R Z2642 u113 113) u123 123),Z1428,Z1428⟩⟩,⟨⟨(R Z521 u67 67),(R Z1795 u67 67),(R (R u125 Z3155 125) u127 127),(R Z521 u67 67)⟩,⟨(R u65 Z830 65),Z2124,Z4026,(R u65 Z830 65)⟩,⟨(R u71 Z1153 71),Z2368,Z4118,(R u71 Z1153 71)⟩,⟨Z1497,Z2700,Z1497,Z1497⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1582 u127 127),(R u63 Z2808 63),(R u70 Z277 70)⟩,⟨Z633,(R u6 Z1921 6),Z3320,Z633⟩,⟨Z928,(R (R Z2220 u105 105) u123 123),Z4055,Z928⟩,⟨(R u57 Z1232 57),(R Z2433 u127 127),Z4156,(R u57 Z1232 57)⟩⟩,⟨⟨(R u1 Z379 1),(R u1 Z1644 1),Z2875,(R u1 Z379 1)⟩,⟨(R u70 Z677 70),(R u71 Z2003 71),Z3469,(R u70 Z677 70)⟩,⟨(R Z1027 u5 5),Z2280,Z4078,(R Z1027 u5 5)⟩,⟨(R u92 Z1404 92),(R u57 Z2499 57),(R u92 Z1404 92),(R u92 Z1404 92)⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1745 u66 66) u114 114),(R u57 Z2928 57),(R Z468 u66 66)⟩,⟨Z745,(R Z2060 u72 72),Z3854,Z745⟩,⟨Z1105,Z2341,Z4097,Z1105⟩,⟨(R Z1475 u89 89),Z2647,(R Z1475 u89 89),(R Z1475 u89 89)⟩⟩,⟨⟨Z529,(R (R Z1825 u44 44) u164 164),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z529⟩,⟨Z856,Z2154,Z4033,Z856⟩,⟨Z1168,(R u63 Z2385 63),Z4124,Z1168⟩,⟨Z1512,Z2753,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z1586 u127 127),(R u63 Z2817 63),(R u7 Z295 7)⟩,⟨(R u6 Z642 6),(R u70 Z1944 70),Z3375,(R u6 Z642 6)⟩,⟨(R Z945 u67 67),Z2253,Z4059,(R Z945 u67 67)⟩,⟨(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R (R Z1293 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z405 65),(R u65 Z1670 65),(R (R Z2884 u64 64) u184 184),(R u65 Z405 65)⟩,⟨(R u7 Z704 7),Z2017,Z3495,(R u7 Z704 7)⟩,⟨(R Z1053 u69 69),(R u125 Z2305 125),(R (R Z4083 u50 50) u114 114),(R Z1053 u69 69)⟩,⟨(R u124 (R u92 Z1411 92) 124),(R u57 Z2506 57),(R u124 (R u92 Z1411 92) 124),(R u124 (R u92 Z1411 92) 124)⟩⟩,⟨⟨Z478,Z1754,(R u124 (R u92 Z3098 92) 124),Z478⟩,⟨(R Z786 u72 72),(R u57 Z2072 57),Z4016,(R Z786 u72 72)⟩,⟨(R u7 Z1127 7),Z2348,Z4105,(R u7 Z1127 7)⟩,⟨Z1485,Z2666,Z1485,Z1485⟩⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1837,(R Z3210 u122 122),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,⟨Z876,(R (R Z2167 u105 105) u122 122),Z4039,Z876⟩,⟨Z1178,(R u63 Z2394 63),Z4132,Z1178⟩,⟨Z1531,Z2761,Z1531,Z1531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z1541 63),Z2793,(R u65 Z32 65)⟩,⟨Z590,Z1863,(R u124 Z3308 124),Z590⟩,⟨Z898,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4048,Z898⟩,⟨(R Z1210 u72 72),Z2409,Z4142,(R Z1210 u72 72)⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1613 u28 28) u64 64) u160 160),Z2845,(R u71 Z312 71)⟩,⟨(R u6 Z651 6),(R Z1979 u167 167),Z3385,(R u6 Z651 6)⟩,⟨(R (R Z976 u28 28) u148 148),(R u124 Z2261 124),Z4066,(R (R Z976 u28 28) u148 148)⟩,⟨Z1322,Z2474,Z1322,Z1322⟩⟩,⟨⟨Z437,(R (R Z1718 u2 2) u50 50),Z2907,Z437⟩,⟨(R u71 Z726 71),(R Z2033 u8 8),Z3635,(R u71 Z726 71)⟩,⟨(R u6 Z1071 6),Z2331,Z4090,(R u6 Z1071 6)⟩,⟨(R u124 (R u92 Z1420 92) 124),Z2630,(R u124 (R u92 Z1420 92) 124),(R u124 (R u92 Z1420 92) 124)⟩⟩,⟨⟨Z510,Z1786,(R u125 (R u121 Z3148 121) 125),Z510⟩,⟨(R u1 Z808 1),(R u57 Z2081 57),Z4021,(R u1 Z808 1)⟩,⟨(R u71 Z1148 71),Z2362,Z4115,(R u71 Z1148 71)⟩,⟨Z1492,(R u124 Z2691 124),Z1492,Z1492⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u63 Z1553 63),(R Z2804 u114 114),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z619,Z1905,Z3317,Z619⟩,⟨Z905,Z2214,Z4052,Z905⟩,⟨(R u57 Z1223 57),Z2415,(R (R Z4148 u50 50) u114 114),(R u57 Z1223 57)⟩⟩,⟨⟨(R u1 Z370 1),(R u92 Z1620 92),(R Z2858 u127 127),(R u1 Z370 1)⟩,⟨(R u70 Z670 70),(R u71 Z1997 71),Z3418,(R u70 Z670 70)⟩,⟨(R u92 Z994 92),(R u124 Z2268 124),(R (R Z4070 u50 50) u114 114),(R u92 Z994 92)⟩,⟨(R (R (R Z1347 u28 28) u59 59) u155 155),Z2485,(R (R (R Z1347 u28 28) u59 59) u155 155),(R (R (R Z1347 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z457,(R (R Z1742 u66 66) u114 114),Z2911,Z457⟩,⟨(R u71 Z732 71),Z2051,Z3756,(R u71 Z732 71)⟩,⟨(R Z1079 u150 150),Z2336,Z4094,(R Z1079 u150 150)⟩,⟨(R (R Z1450 u61 61) u157 157),(R Z2643 u113 113),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩,⟨⟨(R Z524 u67 67),(R Z1798 u67 67),Z3158,(R Z524 u67 67)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4028,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1155 71),Z2372,Z4119,(R u71 Z1155 71)⟩,⟨Z1500,Z2707,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1583 u127 127),(R u63 Z2811 63),(R u70 Z278 70)⟩,⟨(R u6 Z635 6),(R u6 Z1924 6),Z3321,(R u6 Z635 6)⟩,⟨Z931,Z2250,(R (R Z4056 u50 50) u114 114),Z931⟩,⟨Z1269,(R Z2434 u127 127),Z4160,Z1269⟩⟩,⟨⟨(R Z391 u137 137),(R u1 Z1650 1),(R (R Z2880 u64 64) u184 184),(R Z391 u137 137)⟩,⟨(R u7 Z688 7),(R u71 Z2004 71),Z3488,(R u7 Z688 7)⟩,⟨Z1034,Z2283,Z4079,Z1034⟩,⟨(R u124 (R u92 Z1405 92) 124),(R u57 Z2502 57),(R u124 (R u92 Z1405 92) 124),(R u124 (R u92 Z1405 92) 124)⟩⟩,⟨⟨(R Z469 u66 66),Z1746,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z469 u66 66)⟩,⟨Z758,(R Z2061 u72 72),Z3866,Z758⟩,⟨Z1110,Z2343,Z4098,Z1110⟩,⟨Z1481,Z2653,Z1481,Z1481⟩⟩,⟨⟨(R (R Z548 u28 28) u140 140),Z1826,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z548 u28 28) u140 140)⟩,⟨(R (R Z868 u2 2) u50 50),Z2161,Z4034,(R (R Z868 u2 2) u50 50)⟩,⟨Z1170,(R u63 Z2388 63),(R (R Z4125 u50 50) u114 114),Z1170⟩,⟨Z1513,Z2755,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1587,(R u63 Z2823 63),(R u7 Z296 7)⟩,⟨(R u6 Z644 6),(R u70 Z1946 70),Z3376,(R u6 Z644 6)⟩,⟨(R Z947 u67 67),Z2254,Z4061,(R Z947 u67 67)⟩,⟨(R (R Z1294 u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩⟩,⟨⟨Z421,(R u65 Z1673 65),Z2893,Z421⟩,⟨(R u71 Z714 71),Z2022,Z3501,(R u71 Z714 71)⟩,⟨(R Z1056 u69 69),(R u125 Z2318 125),Z4084,(R Z1056 u69 69)⟩,⟨(R u124 (R u92 Z1414 92) 124),(R (R Z2615 u59 59) u179 179),(R u124 (R u92 Z1414 92) 124),(R u124 (R u92 Z1414 92) 124)⟩⟩,⟨⟨Z480,Z1775,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z480⟩,⟨(R Z791 u72 72),(R u57 Z2074 57),Z4017,(R Z791 u72 72)⟩,⟨(R u71 Z1139 71),Z2351,(R (R Z4106 u50 50) u114 114),(R u71 Z1139 71)⟩,⟨Z1486,(R u124 Z2678 124),Z1486,Z1486⟩⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z1839,(R u124 Z3301 124),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z2168 u105 105) u122 122),Z4040,(R (R Z894 u66 66) u114 114)⟩,⟨Z1181,(R u63 Z2396 63),(R (R Z4133 u50 50) u114 114),Z1181⟩,⟨Z1533,Z2762,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z1547 63),Z2794,(R u65 Z33 65)⟩,⟨Z596,Z1869,(R u124 Z3309 124),Z596⟩,⟨Z900,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4049,Z900⟩,⟨(R Z1213 u72 72),Z2410,Z4143,(R Z1213 u72 72)⟩⟩,⟨⟨(R u71 Z313 71),(R u92 Z1614 92),(R Z2853 u127 127),(R u71 Z313 71)⟩,⟨(R u6 Z653 6),(R u71 Z1991 71),Z3386,(R u6 Z653 6)⟩,⟨(R (R Z977 u28 28) u148 148),(R u124 Z2263 124),Z4067,(R (R Z977 u28 28) u148 148)⟩,⟨(R (R (R Z1344 u28 28) u59 59) u155 155),Z2482,(R (R (R Z1344 u28 28) u59 59) u155 155),(R (R (R Z1344 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z440,Z1721,Z2908,Z440⟩,⟨(R u71 Z727 71),(R Z2034 u8 8),Z3690,(R u71 Z727 71)⟩,⟨(R u6 Z1073 6),Z2332,Z4091,(R u6 Z1073 6)⟩,⟨(R u124 (R u92 Z1421 92) 124),Z2639,(R u124 (R u92 Z1421 92) 124),(R u124 (R u92 Z1421 92) 124)⟩⟩,⟨⟨Z516,Z1789,(R u125 (R u121 Z3149 121) 125),Z516⟩,⟨(R u1 Z811 1),(R u57 Z2083 57),Z4023,(R u1 Z811 1)⟩,⟨(R u71 Z1150 71),Z2366,(R (R Z4116 u50 50) u114 114),(R u71 Z1150 71)⟩,⟨Z1494,(R u124 Z2693 124),Z1494,Z1494⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1562,Z2806,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z627 u69 69),(R u6 Z1915 6),Z3318,(R Z627 u69 69)⟩,⟨Z907,(R (R Z2217 u105 105) u123 123),Z4053,Z907⟩,⟨(R u57 Z1229 57),Z2419,(R (R Z4149 u50 50) u114 114),(R u57 Z1229 57)⟩⟩,⟨⟨(R u1 Z373 1),(R u92 Z1625 92),Z2859,(R u1 Z373 1)⟩,⟨(R u70 Z674 70),(R u71 Z2000 71),Z3445,(R u70 Z674 70)⟩,⟨Z1000,Z2271,Z4075,Z1000⟩,⟨(R u92 Z1353 92),Z2486,(R u92 Z1353 92),(R u92 Z1353 92)⟩⟩,⟨⟨Z463,(R (R Z1743 u66 66) u114 114),(R u57 Z2926 57),Z463⟩,⟨Z735,Z2054,Z3816,Z735⟩,⟨(R u70 Z1086 70),Z2337,(R (R Z4095 u50 50) u114 114),(R u70 Z1086 70)⟩,⟨(R (R Z1451 u61 61) u157 157),(R (R Z2644 u113 113) u123 123),(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨Z527,Z1799,Z3178,Z527⟩,⟨Z845,(R (R (R Z2140 u44 44) u58 58) u170 170),Z4030,Z845⟩,⟨(R u71 Z1156 71),Z2382,Z4121,(R u71 Z1156 71)⟩,⟨Z1509,(R (R Z2721 u61 61) u181 181),Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1584 u127 127),(R u63 Z2814 63),(R u70 Z279 70)⟩,⟨(R u6 Z638 6),(R u6 Z1925 6),Z3372,(R u6 Z638 6)⟩,⟨Z937,Z2251,Z4057,Z937⟩,⟨(R (R (R Z1291 u28 28) u58 58) u154 154),Z2435,Z4163,(R (R (R Z1291 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z396 65),(R u1 Z1656 1),(R (R Z2881 u64 64) u184 184),(R u65 Z396 65)⟩,⟨(R u7 Z697 7),Z2005,Z3489,(R u7 Z697 7)⟩,⟨Z1035,(R (R Z2297 u61 61) u173 173),Z4080,Z1035⟩,⟨(R u124 (R u92 Z1408 92) 124),(R u57 Z2503 57),(R u124 (R u92 Z1408 92) 124),(R u124 (R u92 Z1408 92) 124)⟩⟩,⟨⟨Z474,Z1748,(R u124 Z3095 124),Z474⟩,⟨(R Z760 u8 8),(R u57 Z2067 57),Z3868,(R Z760 u8 8)⟩,⟨(R u7 Z1122 7),Z2345,Z4100,(R u7 Z1122 7)⟩,⟨Z1482,Z2654,Z1482,Z1482⟩⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z1828,(R (R (R Z3183 u58 58) u61 61) u190 190),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨(R (R Z870 u2 2) u50 50),(R (R Z2164 u105 105) u122 122),Z4036,(R (R Z870 u2 2) u50 50)⟩,⟨Z1174,(R u63 Z2390 63),Z4126,Z1174⟩,⟨Z1525,Z2756,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z1609 u28 28) u64 64) u160 160),Z2833,(R u7 Z297 7)⟩,⟨(R u6 Z647 6),(R u70 Z1949 70),Z3378,(R u6 Z647 6)⟩,⟨Z951,(R u124 Z2255 124),Z4063,Z951⟩,⟨(R u92 Z1307 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u92 Z1307 92),(R u92 Z1307 92)⟩⟩,⟨⟨Z424,(R u65 Z1679 65),Z2894,Z424⟩,⟨(R u71 Z717 71),Z2023,Z3517,(R u71 Z717 71)⟩,⟨(R u6 Z1063 6),(R Z2324 u105 105),Z4085,(R u6 Z1063 6)⟩,⟨(R u124 (R u92 Z1416 92) 124),(R (R Z2616 u59 59) u179 179),(R u124 (R u92 Z1416 92) 124),(R u124 (R u92 Z1416 92) 124)⟩⟩,⟨⟨Z484,Z1778,(R u125 (R u121 Z3136 121) 125),Z484⟩,⟨(R u1 Z795 1),(R u57 Z2076 57),Z4018,(R u1 Z795 1)⟩,⟨(R u71 Z1142 71),Z2356,Z4111,(R u71 Z1142 71)⟩,⟨Z1487,(R u124 Z2681 124),Z1487,Z1487⟩⟩,⟨⟨(R u92 Z556 92),Z1849,(R u124 Z3302 124),(R u92 Z556 92)⟩,⟨(R (R Z895 u66 66) u114 114),Z2170,(R (R Z4041 u50 50) u114 114),(R (R Z895 u66 66) u114 114)⟩,⟨Z1191,(R u63 Z2399 63),Z4138,Z1191⟩,⟨Z1534,Z2767,Z1534,Z1534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
