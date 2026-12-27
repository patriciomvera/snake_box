import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (lf 286739) (lf 15906349229) (lf 1053962173398212802) (lf 131957436268750)) (node (lf 1252017190694215698) (lf 101167217803412) (lf 5704933443) (lf 3350935)) (node (lf 4228112411) (lf 106115557187765) (lf 53332555767837) (lf 3522871)) (node (lf 98967590576290) (lf 11880072519325024026691) (lf 24025874470) (lf 3285391))) (node (node (lf 1417373) (lf 11745452199) (lf 15906513101) (lf 132507057856721)) (node (lf 828750302635262088) (lf 35737953542185) (lf 14765695172) (lf 3260687)) (node (lf 8191210140627843104918) (lf 7084401006900703232156) (lf 139103322218709) (lf 3178821)) (node (lf 10920724719606218145828) (lf 117111747322053) (lf 131407411765419) (lf 3391869))) (node (node (lf 1812127763) (lf 97318524526761) (lf 14966989007) (lf 208915598770236)) (node (lf 120409073901723) (lf 32439015923739) (lf 51133398278219) (lf 3277089)) (node (lf 123705863938201) (lf 516127) (lf 6376087583) (lf 3211601)) (node (lf 10994520702001000833058) (lf 44535120453701) (lf 7584194605) (lf 102266661453876))) (node (node (lf 86321931657363) (lf 417811) (lf 62128917192777) (lf 210014103650366)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 999920078253801626) (lf 3244331)) (node (lf 93469629776035) (lf 141300197744825) (lf 12986944728738600452128) (lf 3408225)) (node (lf 3288703019) (lf 58829979639883) (lf 1957999) (lf 2064508)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 7315497035) (lf 1974385)) (node (lf 10671546515) (lf 1396149973103820838) (lf 12470404363979179180050) (lf 3547567)) (node (lf 6375858207) (lf 103916399665325) (lf 68725718556701) (lf 3440955)) (node (lf 2751782947) (lf 111063963566275) (lf 16108036296) (lf 3457393))) (node (node (lf 385055) (lf 16040452263) (lf 8707854109071898132676) (lf 141303419314353)) (node (lf 50031738724379) (lf 11511056563710483300376) (lf 120960574849172) (lf 3227925)) (node (lf 53330676293663) (lf 1564735) (lf 139103053717709) (lf 3162439)) (node (lf 128104984289445) (lf 116561924391109) (lf 129758144315562) (lf 3506557))) (node (node (lf 10403094675) (lf 132504104607919) (lf 16040714443) (lf 141304224653501)) (node (lf 981886983952629915) (lf 11584825526706189451290) (lf 52232909905947) (lf 3457315)) (node (lf 1008894837821505688) (lf 105565935583390) (lf 123710025195679) (lf 3424597)) (node (lf 129204361732267) (lf 12101424440460528091144) (lf 8389500973) (lf 1523770))) (node (node (lf 117108525670547) (lf 33538661834789) (lf 114912858317001) (lf 141304224555201)) (node (lf 14832345243) (lf 68723570860085) (lf 1810525) (lf 3211569)) (node (lf 29140078370853) (lf 141300197728417) (lf 1153045214564942032) (lf 3391845)) (node (lf 3288703013) (lf 12175328519692063703115) (lf 7584211023) (lf 3288703013)))) (node (node (node (lf 145138219417609) (lf 4228243499) (lf 7315628109) (lf 1657386792527724592)) (node (lf 3825410071) (lf 1396149972701069334) (lf 5704933397) (lf 3195149)) (node (lf 12819112095) (lf 139100906021021) (lf 139103322218715) (lf 3350935)) (node (lf 319523) (lf 5704818755) (lf 61030211084363) (lf 3424627))) (node (node (lf 1433759) (lf 62126769446959) (lf 6376005711) (lf 9445818464107209818288)) (node (lf 10404368998033204142098) (lf 106115288604825) (lf 6510256201) (lf 3277079)) (node (lf 53330676293657) (lf 4362592303) (lf 9298154428528259072156) (lf 3424585)) (node (lf 8560118005452542083208) (lf 5302198343) (lf 62129722712109) (lf 3408255))) (node (node (lf 29138736029715) (lf 132504104607913) (lf 8781650092566125297862) (lf 140754468700348)) (node (lf 4093878299) (lf 105015911211163) (lf 12765570287955624935450) (lf 3227941)) (node (lf 3422855203) (lf 35738356260913) (lf 14967070879) (lf 3391835)) (node (lf 102816082649251) (lf 1044949476249747652) (lf 139104127639757) (lf 1736788))) (node (node (lf 117110136316053) (lf 11363464596172608782356) (lf 123709085556937) (lf 141303352131776)) (node (lf 14832345237) (lf 35738221977629) (lf 53332555816989) (lf 3391797)) (node (lf 10773132750418941878306) (lf 9445602264933595480224) (lf 1153045214564843680) (lf 3359079)) (node (lf 7315234853) (lf 129206375243971) (lf 909419) (lf 7315234853)))) (node (node (node (lf 13423149193) (lf 7449600047) (lf 14832738507) (lf 141303419363561)) (node (lf 84122774184073) (lf 3825639449) (lf 6241820693) (lf 3326221)) (node (lf 14966579355) (lf 139101174472877) (lf 121510733455517) (lf 3522881)) (node (lf 11678318759) (lf 11953868503918762827842) (lf 1630363545496281130) (lf 3449251))) (node (node (lf 1543675923) (lf 11215908654132681343016) (lf 6375989319) (lf 24830951474)) (node (lf 120407060603027) (lf 1531963) (lf 189121637711896) (lf 3277083)) (node (lf 106113677910169) (lf 516155) (lf 53332690034719) (lf 3293515)) (node (lf 58827831877675) (lf 13893181639) (lf 68726792478797) (lf 3539327))) (node (node (lf 46731190542357) (lf 3557187619) (lf 62128917192783) (lf 7449862207)) (node (lf 6241394717) (lf 103366643761306) (lf 122610379350171) (lf 3457321)) (node (lf 10699336765825203077155) (lf 11806208975238511067168) (lf 53332690051153) (lf 3211615)) (node (lf 837765199746654370) (lf 1044949476249747592) (lf 1135039063399416012) (lf 1917034))) (node (node (lf 954862087519248530) (lf 103916265447573) (lf 1008921229322191048) (lf 3219847)) (node (lf 2214846491) (lf 68723570810925) (lf 68725718605901) (lf 3359031)) (node (lf 99517413531813) (lf 4765294659) (lf 23891312676) (lf 3359083)) (node (lf 15906218155) (lf 129207314768067) (lf 909391) (lf 15906218155))))) (node (node (node (node (lf 548899) (lf 8707709976289488486564) (lf 1679437) (lf 131957436268718)) (node (lf 87421443301523) (lf 103366241058964) (lf 5704933395) (lf 3416479)) (node (lf 6375596059) (lf 106115557187757) (lf 68725987057741) (lf 3211577)) (node (lf 98967590600869) (lf 13356277955) (lf 24025546790) (lf 3375473))) (node (node (lf 1679517) (lf 12819226795) (lf 14832738501) (lf 132507057856689)) (node (lf 1269787) (lf 35737953542169) (lf 120960574849172) (lf 3293455)) (node (lf 1318945) (lf 9298023808194401632412) (lf 123709890928797) (lf 3195205)) (node (lf 10920724719606218145800) (lf 112163609419970) (lf 130857723322570) (lf 3416479))) (node (node (lf 3422773267) (lf 106114751783085) (lf 16040730831) (lf 208915598639164)) (node (lf 120409073868947) (lf 11584834534455804051498) (lf 51133398278171) (lf 3359011)) (node (lf 123708011454621) (lf 106115691405487) (lf 12913153249393756454942) (lf 3244369)) (node (lf 10994736874783114616866) (lf 4899528773) (lf 68727060930637) (lf 1474612))) (node (node (lf 99516071190675) (lf 3959840803) (lf 12396644407632502292552) (lf 210014103650366)) (node (lf 10805813403) (lf 68723839311931) (lf 122060556427418) (lf 3260715)) (node (lf 1351717) (lf 141300197744801) (lf 123710025113761) (lf 3490145)) (node (lf 3020251173) (lf 58829979607107) (lf 7584211051) (lf 3020251173)))) (node (node (node (lf 1597603) (lf 4228259887) (lf 5436448837) (lf 1657386792662171728)) (node (lf 86871620378770) (lf 1396149973103820822) (lf 1744981) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 3154452519) (lf 1613893) (lf 16108036264) (lf 3482023))) (node (node (lf 647199) (lf 16040583343) (lf 1695823) (lf 9445818464107210014928)) (node (lf 50031738740763) (lf 106115288703145) (lf 14966907031) (lf 3277077)) (node (lf 35736342732825) (lf 4362592315) (lf 139103053717661) (lf 3211591)) (node (lf 6789194545579406164104) (lf 1630279) (lf 130857655943338) (lf 3539325))) (node (node (lf 10403111059) (lf 106114751766697) (lf 14966972615) (lf 141304224522429)) (node (lf 1286173) (lf 11584834533905444192282) (lf 50033349713947) (lf 3522851)) (node (lf 1335331) (lf 105565935485086) (lf 15101321423) (lf 3178841)) (node (lf 102815948431523) (lf 128106595147973) (lf 139104396091627) (lf 1572928))) (node (node (lf 117110136283283) (lf 29140480991253) (lf 123709085573325) (lf 141303419248833)) (node (lf 10805813397) (lf 68723570860077) (lf 53332555817045) (lf 3244337)) (node (lf 3020234789) (lf 7121298999747529801888) (lf 1013431976714698912) (lf 3424613)) (node (lf 4094042157) (lf 120410416455883) (lf 7584210991) (lf 4094042157)))) (node (node (node (lf 110512261243017) (lf 7449468971) (lf 100344827939109294114947140) (lf 132507192107241)) (node (lf 2214797333) (lf 1515577) (lf 51132995624981) (lf 3244301)) (node (lf 14966595743) (lf 106115557138605) (lf 123709890977949) (lf 3375425)) (node (lf 385063) (lf 5167980613) (lf 61030211084331) (lf 3473779))) (node (node (lf 1695903) (lf 62125695672361) (lf 7449747535) (lf 9445818464106941382832)) (node (lf 102815008792731) (lf 105565532881064) (lf 6510256153) (lf 3162395)) (node (lf 10625612834976808796184) (lf 532543) (lf 9298167940976408625308) (lf 3162443)) (node (lf 8560118009301034123400) (lf 5302181955) (lf 8389501035) (lf 3441023))) (node (node (lf 29139004465171) (lf 864788446912544936) (lf 1712209) (lf 1153060608667254972)) (node (lf 6241361947) (lf 104466222637226) (lf 12765561280206010400794) (lf 3309861)) (node (lf 2886000675) (lf 11806208975238779568176) (lf 1008928926708908190) (lf 3440987)) (node (lf 129204361715875) (lf 936859236700815496) (lf 139104127639725) (lf 1785946))) (node (node (lf 117110136348821) (lf 11363446580124630417428) (lf 132505178579145) (lf 3162371)) (node (lf 14832607389) (lf 68723839311925) (lf 51133398294605) (lf 3424565)) (node (lf 95119098552483) (lf 9445602264933327044768) (lf 1153045214430625952) (lf 3408231)) (node (lf 11879686315) (lf 129207314784459) (lf 7449960527) (lf 11879686315)))) (node (node (node (lf 368669) (lf 11879702699) (lf 15906480331) (lf 132507192074449)) (node (lf 828750302635278484) (lf 4362543145) (lf 5704818709) (lf 3162383)) (node (lf 12819095703) (lf 139101174472861) (lf 139103053766861) (lf 3547567)) (node (lf 11678310562) (lf 112713432342723) (lf 1630363545428901930) (lf 3187075))) (node (node (lf 1812111379) (lf 11216124826914795126824) (lf 7449731143) (lf 2072701)) (node (lf 120409073885339) (lf 34638710399019) (lf 189122443018264) (lf 3490077)) (node (lf 123705863954585) (lf 4228341807) (lf 6510338127) (lf 3342667)) (node (lf 58827026554915) (lf 13893165251) (lf 68726792478765) (lf 1245208))) (node (node (lf 46732801155093) (lf 3557187603) (lf 53331750395977) (lf 25636487262)) (node (lf 4093878293) (lf 104466155389082) (lf 121510733373595) (lf 3522857)) (node (lf 11208532131) (lf 11806208974138999439392) (lf 53332690051105) (lf 3318163)) (node (lf 1053937981860438178) (lf 1044949476249731208) (lf 1135039063399415980) (lf 138554169589866))) (node (node (lf 1237015) (lf 103915996881045) (lf 1080978823360118984) (lf 3227907)) (node (lf 4228128799) (lf 68723570810909) (lf 68725718605853) (lf 3408183)) (node (lf 810742502202319010) (lf 5033730115) (lf 195720318058532) (lf 3391851)) (node (lf 12685025453) (lf 981897982156300482) (lf 909359) (lf 12685025453))))) (node (node (node (node (lf 141841429446674) (lf 1433647) (lf 5436448843) (lf 131957436039342)) (node (lf 10268893331) (lf 846777897163456660) (lf 6107586627) (lf 3449251)) (node (lf 4228112407) (lf 106115557187741) (lf 68725987057693) (lf 3359035)) (node (lf 1368103) (lf 13624713411) (lf 196819963920422) (lf 3408241))) (node (node (lf 1679533) (lf 16040452267) (lf 15906480325) (lf 141303419347153)) (node (lf 32437673631771) (lf 31339638497305) (lf 14765695124) (lf 3326223)) (node (lf 53328528793629) (lf 9298010295745849426076) (lf 139103322218701) (lf 3227973)) (node (lf 97318121824421) (lf 116561655931074) (lf 130857723322538) (lf 3441021))) (node (node (lf 5570256915) (lf 106114751783081) (lf 13893198023) (lf 1711436585126035516)) (node (lf 837756402579759250) (lf 11584834534455804051482) (lf 51133398212635) (lf 3391779)) (node (lf 123708011454617) (lf 106115691405471) (lf 15101321435) (lf 3342673)) (node (lf 10994736881380318609451) (lf 5436416071) (lf 68727060930605) (lf 138550545711156))) (node (node (lf 117108257235091) (lf 3959840787) (lf 12396716465226540220488) (lf 141304224686305)) (node (lf 10537361557) (lf 33539064504365) (lf 120960977551514) (lf 3309867)) (node (lf 2751766563) (lf 106115557105825) (lf 141302345490593) (lf 3514795)) (node (lf 4094009387) (lf 12175256455500821782594) (lf 7584211051) (lf 4094009387)))) (node (node (node (lf 13020446866) (lf 7449485359) (lf 6241787981) (lf 1657386792662171696)) (node (lf 1253401) (lf 1396146674166186006) (lf 6241820755) (lf 3211529)) (node (lf 10805829787) (lf 139100906021045) (lf 123709890978005) (lf 3178813)) (node (lf 335911) (lf 4899512387) (lf 15638003880) (lf 3359091))) (node (node (lf 647215) (lf 8781505959783715651750) (lf 5436465227) (lf 9445818464107210014896)) (node (lf 50031738707987) (lf 106115288703129) (lf 1630359) (lf 3211543)) (node (lf 53328528777241) (lf 35738356244511) (lf 8265136760400524181660) (lf 3227975)) (node (lf 8560118009301034123428) (lf 43435608825923) (lf 1941613) (lf 3359103))) (node (node (lf 84672462880915) (lf 132503030833321) (lf 16040714439) (lf 140754468831452)) (node (lf 2214830107) (lf 105016045559963) (lf 12765570287955625001034) (lf 3178789)) (node (lf 2617548835) (lf 105015844126878) (lf 15101321375) (lf 3227993)) (node (lf 129204227498147) (lf 128107132035269) (lf 132507057873101) (lf 1638472))) (node (node (lf 99516339658901) (lf 33538930286629) (lf 132505178595529) (lf 141304157569248)) (node (lf 14832378013) (lf 68723570860061) (lf 53332555817037) (lf 3309873)) (node (lf 3557105701) (lf 9445602264933595545776) (lf 1153045214564941984) (lf 3457381)) (node (lf 7315267629) (lf 129206509478091) (lf 7584211023) (lf 7315267629)))) (node (node (node (lf 11275534473) (lf 4228243495) (lf 14027432139) (lf 132507192107217)) (node (lf 3825410069) (lf 4362543157) (lf 46734814781461) (lf 3260685)) (node (lf 10671579287) (lf 106115557138589) (lf 121510733455565) (lf 3408193)) (node (lf 96218610196643) (lf 5704851525) (lf 59930564976683) (lf 3539315))) (node (node (lf 1695919) (lf 62126769446957) (lf 5302214727) (lf 9445818463007429755056)) (node (lf 120407194837147) (lf 105565532881048) (lf 5704851481) (lf 3195163)) (node (lf 10625756950164884652056) (lf 4362592303) (lf 1826911) (lf 3195211)) (node (lf 8560118009301034107016) (lf 1468216364308684866) (lf 7315742797) (lf 3473791))) (node (node (lf 46732801122323) (lf 434227) (lf 53331750412361) (lf 139104060407996)) (node (lf 2214830101) (lf 104466222637210) (lf 12765570287405265141786) (lf 3326245)) (node (lf 3422871587) (lf 11806208975238779568160) (lf 1843297) (lf 3490139)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 139104396091597) (lf 1835104))) (node (node (lf 810733705035423890) (lf 11363464594523139899412) (lf 132506252353741) (lf 3187075)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 68725718605909) (lf 3473717)) (node (lf 99517145063587) (lf 9445602263833815416992) (lf 23891640388) (lf 3424615)) (node (lf 11611234469) (lf 129206509461699) (lf 7449960527) (lf 11611234469)))) (node (node (node (lf 630829) (lf 11879702695) (lf 14027432133) (lf 132507192074417)) (node (lf 828746454143238280) (lf 4362543129) (lf 12544200348022960848916) (lf 3211535)) (node (lf 14966579351) (lf 139100905971885) (lf 139103053766813) (lf 3391811)) (node (lf 1384489) (lf 117111478853827) (lf 131407546245323) (lf 3219847))) (node (node (lf 3422724115) (lf 11216124835161333678124) (lf 7449862223) (lf 68726792364093)) (node (lf 102815008776339) (lf 33539064422427) (lf 1794139) (lf 3522845)) (node (lf 123708011454623) (lf 4228341791) (lf 6510338079) (lf 3457357)) (node (lf 58827831894059) (lf 113263121064130) (lf 8389533805) (lf 1376296))) (node (node (lf 46732801187861) (lf 483379) (lf 62127843418185) (lf 25636487230)) (node (lf 6241361941) (lf 1548349) (lf 122610245001371) (lf 3162411)) (node (lf 11476967587) (lf 141300197744829) (lf 6510338081) (lf 3342687)) (node (lf 1053944578930204834) (lf 1663051) (lf 1080994218401956012) (lf 1966192))) (node (node (lf 1677910035) (lf 103366442524836) (lf 1080987069898670284) (lf 3293443)) (node (lf 6375612447) (lf 95507501207548606221221916) (lf 53332555767885) (lf 3424567)) (node (lf 94569275629730) (lf 5033746499) (lf 195720318058532) (lf 3441003)) (node (lf 12684992677) (lf 1053955576194228418) (lf 132507192090831) (lf 12684992677))))) (node (node (node (node (lf 1335443) (lf 3288719403) (lf 5167996997) (lf 131407344681134)) (node (lf 10671562903) (lf 4228325415) (lf 6107586579) (lf 3482023)) (node (lf 6375596055) (lf 139101174472891) (lf 68725718556749) (lf 3391803)) (node (lf 2751782947) (lf 13624729795) (lf 132506789159081) (lf 3441009))) (node (node (lf 13691617436) (lf 12819226791) (lf 15906611405) (lf 141303419314385)) (node (lf 50029859676187) (lf 35737953443865) (lf 14295793812) (lf 3195157)) (node (lf 35736342749209) (lf 9298023808193998979228) (lf 139103322218653) (lf 3342661)) (node (lf 128104447402149) (lf 116561924366530) (lf 1071986469458493610) (lf 3473789))) (node (node (lf 10134659219) (lf 132503030849705) (lf 14966972619) (lf 141304224653533)) (node (lf 981871590655615122) (lf 11584834534455803985946) (lf 52232909905995) (lf 3424547)) (node (lf 864779649745649816) (lf 105565935583406) (lf 123710025195727) (lf 3277139)) (node (lf 102816082665643) (lf 5436416069) (lf 8389501005) (lf 105565599039546))) (node (node (lf 99516339626131) (lf 1482805) (lf 12396716473473078771788) (lf 141304224686273)) (node (lf 12684861595) (lf 33539064504349) (lf 122060489179290) (lf 3178801)) (node (lf 3557072931) (lf 141300197728433) (lf 123709890896033) (lf 3375461)) (node (lf 7315234859) (lf 12175328513094859710530) (lf 925807) (lf 7315234859)))) (node (node (node (lf 40134926082057) (lf 3154468903) (lf 6241755205) (lf 1657386792661942320)) (node (lf 18143619768341) (lf 1396149973103722518) (lf 5704933445) (lf 3178765)) (node (lf 10805829783) (lf 139100906021037) (lf 123709890977997) (lf 3277117)) (node (lf 3154436131) (lf 5167947843) (lf 1925227) (lf 3391859))) (node (node (lf 148439304618014) (lf 1450033) (lf 5436465223) (lf 8892402629997261095088)) (node (lf 10404224882845128286226) (lf 101716973658265) (lf 14899789974) (lf 3227927)) (node (lf 53330676293661) (lf 4362592315) (lf 9298167940976811278492) (lf 3342663)) (node (lf 8560081976655523119240) (lf 4899528771) (lf 7584194667) (lf 3383707))) (node (node (lf 1220629) (lf 132504104607917) (lf 16040845519) (lf 140754468831420)) (node (lf 1946378261) (lf 103916399583387) (lf 12765570287955625000986) (lf 3195173)) (node (lf 2885984291) (lf 1581121) (lf 14967070927) (lf 3359067)) (node (lf 129205167038635) (lf 128106595131529) (lf 132507057873069) (lf 128657088397396))) (node (node (lf 117108525703317) (lf 11363464596172608782372) (lf 132506252353743) (lf 141304157438144)) (node (lf 12684861589) (lf 35738221977645) (lf 68725987057755) (lf 3375413)) (node (lf 3557138469) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3539301)) (node (lf 4094009381) (lf 120410282221763) (lf 7584210991) (lf 4094009381)))) (node (node (node (lf 13423018121) (lf 7449468967) (lf 13758980293) (lf 132507192107185)) (node (lf 88520954929301) (lf 3825639465) (lf 6241820741) (lf 3293453)) (node (lf 12819095707) (lf 139101174472885) (lf 139103053766869) (lf 3440961)) (node (lf 11275657378) (lf 5704884293) (lf 1630363545496281162) (lf 3252619))) (node (node (lf 13825851550) (lf 62126769446953) (lf 6375989323) (lf 679987)) (node (lf 102814874558611) (lf 105565532782744) (lf 6510157849) (lf 3244315)) (node (lf 123705863954589) (lf 4362592287) (lf 6510338139) (lf 3244363)) (node (lf 1400875) (lf 13490512067) (lf 7315742765) (lf 3506559))) (node (node (lf 29139004497941) (lf 3959857203) (lf 62127843434569) (lf 1153060608667254972)) (node (lf 4093911069) (lf 855787295844155546) (lf 122610379350219) (lf 3408169)) (node (lf 3422904355) (lf 11806208975238779502624) (lf 6510338141) (lf 3277149)) (node (lf 129205167022243) (lf 1044945627757707400) (lf 139104396091565) (lf 131957099724906))) (node (node (lf 954848893111279762) (lf 11363464596172608667668) (lf 132506252353737) (lf 3195139)) (node (lf 1302559) (lf 68723839311901) (lf 51133398294557) (lf 3522869)) (node (lf 99517413499043) (lf 1597507) (lf 23891640356) (lf 3457383)) (node (lf 12684992683) (lf 129207314800843) (lf 7449960495) (lf 12684992683)))) (node (node (node (lf 147339658756124) (lf 12819243183) (lf 14832771277) (lf 141303419347177)) (node (lf 828750302635278472) (lf 3825541145) (lf 121510330671253) (lf 3244303)) (node (lf 14966841503) (lf 139100905971869) (lf 123709890928845) (lf 3424579)) (node (lf 26940786663461) (lf 117111747289283) (lf 130307900137643) (lf 3375485))) (node (node (lf 5570207763) (lf 11216124835161333661736) (lf 14027448523) (lf 208915598770268)) (node (lf 120407194820755) (lf 34638576115755) (lf 52233044189267) (lf 3522847)) (node (lf 106113677893785) (lf 516143) (lf 6376087631) (lf 3178833)) (node (lf 58827831861283) (lf 1646665) (lf 7584194637) (lf 138549740404776))) (node (node (lf 10182981046451145187346) (lf 417827) (lf 62128917192781) (lf 25636356158)) (node (lf 6241624093) (lf 35738222026805) (lf 122060556427466) (lf 3195179)) (node (lf 11476983971) (lf 106115691389089) (lf 6510321697) (lf 3375457)) (node (lf 1417261) (lf 58829979623499) (lf 1135037413930401964) (lf 138554572243056))) (node (node (lf 2080579607) (lf 103366442524820) (lf 6107603027) (lf 3326211)) (node (lf 2080595991) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3473719)) (node (lf 98967322140834) (lf 5570617411) (lf 24025874502) (lf 3457387)) (node (lf 15906218149) (lf 1053962173398221003) (lf 132507192090799) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x168a3f1c071094d 0x1a143d247e5870a 0xba3f4c63f0fcf 0x1e7434e47eb8d3a) (w 0x1fb6002802f0cee 0x19023f7c1910326 0xce432e47f185e6 0x1fd618082d48fe7)) (q (w 0x1fde2e985d1004d 0x1a3a37cc7af0df1 0x1400f86730f36 0x1fee1fc85a88ff3) (w 0x1602339c6730009 0x19e434847fd8bc6 0x1a743ffc01f0cf3 0x80420d80269003))) (q (q (w 0x1fda401c5a50b56 0x146c01348058622 0x20260c68288900f 0x15d4405c6870ed9) (w 0x203e06184e2901b 0x204616a811f09c5 0x1bfc409c78b0eed 0x193240ac2890b02)) (q (w 0x1ebc3bc48178836 0x165c40cc79f0ef3 0x165a40dc5b30fe2 0x16bc2cc481d8b66) (w 0x20860eb85aa903f 0xa2a411c2070381 0x1bf41388355011e 0x1a2c34286ef0e26)))) (q (q (q (w 0x23e12a87ad0f66 0x18e240bc419102d 0xe542bc482588fe 0x20a63d78770904f) (w 0x20ae12b82e904dd 0x1ae4371c7810dc5 0x20be18b864e905b 0x15c2396c7970e59)) (q (w 0x1e643d948318a9a 0x1c1634587049067 0xec42bf48358586 0x20e63d787ac906f) (w 0x15e437ac80b0de9 0xc64013483b84e6 0x1bde34486f6907b 0x139a41fc50d09c5))) (q (q (w 0x9441ba484187f2 0x211629b865e9087 0x1bba423c6830ee5 0x1e8c3d048498df2) (w 0x2136294864c9097 0x139a427c39f0941 0x1e32428c54f07ee 0x214e31c86ef0f5e)) (q (w 0x190a36cc6870db1 0x1e0c306485585c6 0xb5242bc7ad0d16 0x9441b94859861a) (w 0x1a2c3d6865e90b7 0x1ad242fc6ef10bb 0x2c434e86b58f3a 0x10f432e4861805e))))) (q (q (q (q (w 0x47c1a548638cbe 0x1ace3cd86b290cb 0x1972433c3a10941 0x175c01348699066) (w 0x1da63d1876890d7 0xbfa378c7a30de1 0x10cc32d42ff8e1a 0x1c361d5857e8867)) (q (w 0x1d7a436c227006d 0x1602437c65b1072 0x179c2bf48718bce 0x21d63f386f290e7) (w 0x15e243bc5d510d5 0x21e63d6868b0ece 0x1d9a43dc8750c85 0x17e432d487d9072))) (q (q (w 0x1b6e34486da90ff 0xb12440c3170ca1 0x1a04352488385d2 0x9441b54681805e) (w 0xc0413e46a58556 0x210e1558842910b 0x10ca443c2ab10b5 0x16f432044338862)) (q (w 0x197434387b49113 0x20a43b346878eda 0x222e199865e8edb 0x18fc446c8390f3d) (w 0x2246199865c911f 0x21aa449c1950361 0x15a2435c0ed084e 0xc5c13f48958a96)))) (q (q (q (w 0xac40a2809e912f 0x201e28e88069133 0x226e087811b06e1 0x201a44ec5370fa5) (w 0x227e326864f0632 0x9c450c31b0ca1 0x227c2eb85d5100e 0x229621183a69147)) (q (w 0x109c01385270bbd 0x50c293856c914f 0x20f618d883c9153 0x1e7c34587ad0fe5) (w 0x14ac43b48ab8c86 0x22be328864f115b 0x22bc41e85d51099 0x105c1d3484d8cce))) (q (q (w 0x1e6c39948b1870a 0xf8c1ef87f88e67 0x22d605480ad1167 0x6e40df84cf099a) (w 0x1fa63f4876a916f 0x22ee1ca88b98aea 0x18fa45ec2f30c85 0xb741b848bf8b66)) (q (w 0x19ce33a86729183 0xf9233ac68f003d 0x10262cd85990812 0xba347c2550515) (w 0x1e7433b48019002 0x230e2d785748cef 0x15d2462c5b30c81 0x18fa463c5b5072e)))))) (q (q (q (q (q (w 0x16cc32248c989fe 0x233629a84de9197 0x1602467c3930ae9 0x118430848d18be2) (w 0x2356230860a91a7 0x18323f3c7e70ed5 0x97414548d7833e 0x236e3f388c491b3)) (q (w 0x2376342876b0aed 0x17c42bf48df8f4a 0x238e3b3857691c3 0x1c62472c7ad0d16) (w 0x1ee41aa86898d12 0x211619788448e33 0x196a473c51709bd 0x17842bf48e98bca))) (q (q (w 0x23b611b860c91d7 0x15e2477c16d04e5 0xb7432148f182da 0x1a2c3c6863891e7) (w 0x23d616f82c48f1b 0x1dd247bc1910b01 0x23ee3d988f98f32 0x1ecc37ec7990df9)) (q (w 0xccc445828911fb 0x1604423878e91ff 0x1602423c18d0c72 0x16b42ba4901831a) (w 0x24163d9865a9207 0x15da342c7750d0a 0xe2c253490782da 0xacc03882b69213)))) (q (q (q (w 0x242e03582828567 0x23aa484c04f1211 0x95413748eb8756 0x243e2f1857e921b) (w 0x9ba488c49f07a5 0x212c3b0491382da 0x245e446865a922b 0x223432149198c7e)) (q (w 0x24763d787829237 0x247e30587ad8f5a 0x1a0e34187a10c7d 0x1dc4345879f0c7d) (w 0x1e8617486428d17 0x166243dc87b04dd 0x13c25348199032 0x1d8e3b287629243))) (q (q (w 0x97432f88fd0515 0x1ddc2bf49238672 0x1a7c01747778f16 0x24962d785768d3f) (w 0x1e22493c32f0cb9 0x247c47447898f16 0x20cc3c849298bca 0x179c419c6390cb6)) (q (w 0x24b6194865c9257 0x1692497c2b106d5 0x16f430549318bc2 0x1c0638d87009267) (w 0x21ca398c7990e61 0x1ed2345c5bd0d16 0x1e643b547778eee 0x182c34187848ed7))))) (q (q (q (q (w 0x1d263cc87488d07 0x9ba49ac1630aed 0x3bc43b493784ae 0x15fc3b685749273) (w 0x24ee1c283fc8edb 0x1e4a37ac6f504dd 0x1e6c34d480d901a 0x5b437a89068d37)) (q (w 0x203640688248deb 0x1e3c31c4825872a 0x97419582888f1f 0x3bc03b493d8536) (w 0xc8249fc28104fa 0x9a4a0c023004a 0x9a4a1c5250a4e 0x1dd24a2c52b0a52))) (q (q (w 0x247c3f9477590d2 0xd24018834690d3 0x39c40b8026868f 0x138c26f82010693) (w 0x8c01085dc902f 0x97419c82c4923f 0x1ca63cd8728928f 0x17662ec80250bb5)) (q (w 0xb6c16980e71005 0x190442587848bb7 0x18ca4a5c60d1293 0xe224a6c66b08ee) (w 0x24743b8494f87ea 0x247622983d28ee3 0x254608680e30291 0x6aa48ec3ab1239)))) (q (q (q (w 0x16040b1822f030a 0x2824a9c5770c1a 0x14d432d4955827e 0x25660eb82d292af) (w 0x14dc4adc5f10cb5 0x257e0fa82d292bb 0x18fa4b0c88d0c81 0x4c04f496389de)) (q (w 0x259e0af82d292cb 0x1e24b4c15d0301 0x193a4b5c04901ca 0x1e74391496d860e) (w 0x25be0ea82d28e47 0x25c610582090511 0x1ba2392c7970e49 0x19e611c801f0cf2))) (q (q (w 0x182a33bc6770009 0x108431949499292 0x1d6c34b46338c5a 0x16f44694697803e) (w 0x25ce06e827091a7 0x25d602b82fb04e1 0xd044bbc53d0cbd 0x86410b828892f3)) (q (w 0xbe4281801e92f7 0x25f6320863f05f6 0x14144bfc2fb0c85 0x260e0fc81da9303) (w 0xba4c2c3ed0b45 0x73c169469b8d36 0x17342e78026930f 0x193c43586509313))))))) (q (q (q (q (q (q (w 0x262e23a856e90d7 0x25f42dd85b9003d 0xbc34e879d0d22 0x1dea2dcc9810bea) (w 0x1e6437945bb8f46 0x139234ec26f0d23 0x4c05046f38b3e 0x1dfe3c5877e8ef7)) (q (w 0x182a4bec3f708a1 0x110c31a43c18782 0x4fc1ba498d8c5a 0x26462e5864e931f) (w 0x19724c9c54b0ae1 0x5142b949958f5a 0xc1c4358374932f 0x266623483d290d7))) (q (q (w 0x137a4cdc3f70b51 0x199c435499d87ee 0x264e237899290d7 0x267e09882a306a9) (w 0x208a49dc4171275 0x7d44b4482383c2 0x22a633488a892d3 0x23a451c6671145)) (q (w 0x19ec002408f8532 0x19f633e80048cf7 0x7a002c67f0009 0x1a4c00f467f8d2a) (w 0x7e34c801e8d27 0xba34ac6a1005d 0x1aec070402f8d46 0x38635e80e08d33)))) (q (q (q (w 0x562085c6bf0215 0x1b2c0ac46a18d86 0x1aee36381588d47 0x56235ec6c502b1) (w 0x1c7c1c041598d92 0xe0638e83808d7f 0x1222209c73d0825 0x1e4c31c44898e8e)) (q (w 0x1b163c886388d87 0x56231cc7950c71 0x1e2c20941598f16 0x1b1e3b287548827) (w 0x1c2a34cc7650d31 0x1c6c07046c98e36 0x42e38d810a81c3 0x1d3a351c71b0d45))) (q (q (w 0x1ebc35046cb8f5e 0x1c1e3d187068d43 0x1af2385c7a30ea1 0x1e8c1c046bd8f46) (w 0x1c6e3d1878e8703 0x1afa35dc7990d75 0x1e6436246bf8f32 0x1b763cd86dc8d8b)) (q (w 0x1b3a353c79d0d4d 0x1e7436f46cf8f3a 0x1c763ce87348dbf 0x1aba354c7970d51) (w 0x1e5c36846af8f2e 0x1c7e3cb874c8da3 0x19fa33dc7970cf5 0x1e0434a467f8f02))))) (q (q (q (q (w 0x1cd63ad87388d2b 0xba33ec75b0cf9 0x1c4436a402f8eb6 0x1638880048dab) (w 0x15da00fc711003d 0x7d40bd471182d6 0x168c0fc85aa82f7 0x95c15089128e73)) (q (w 0x9fc0fe817c8e7b 0x5b441547478502 0x5ee0ae817a8e9b 0x1d343a7c8750c81) (w 0x16923a8c2e90b7a 0x1d443e141f383e6 0x1f323a8c7bd0f92 0x1d563ea87bb096e))) (q (q (w 0x1d6e30c861f0b45 0x1f5a3b2c3390cbd 0x1f1a3c0c5bd0b66 0x16cc2ba478b9116) (w 0x1e4608c80c48f1f 0x1e2a3c9c5e30b2d 0x4c42b0478b8eca 0x1e5e4c485a28f2b)) (q (w 0x1e660eb89890b49 0x5823cdc7650f91 0x9fa3cec2250452 0x176a3d1c073062a) (w 0x112c1ec45db83ae 0x13bc3e9444b8882 0x97414447af8faa 0x1cf616f873c9227)))) (q (q (q (w 0x23ba42fc32f10be 0x19fc36048ef80b6 0x1c6c3d849a18266 0x1a7a4d2c7651347) (w 0xc6c3fb49a78d5e 0x26ae32686511353 0x193a4d6c2570e35 0x14ac29487f7107a)) (q (w 0x1aa434949af9356 0x26ce05687f89363 0x20024dac9af0fb1 0x20ca4dbc33d0676) (w 0xce414548338be2 0x8dc15083529373 0x26ee34487b8846f 0x1fb24dec7330ce9))) (q (q (w 0x26fe24384850156 0x9ba4e0c18d11a1 0x1f720b4c2e502d2 0x1c6a11bc7bd046e) (w 0x242413942e5890a 0x24263b486f10af2 0x118449449c382da 0x121c33d49298b5e)) (q (w 0x12042418672938b 0x1cf6424873c938f 0x15e2424c5e70fe5 0x5a224ac273092a) (w 0x13f43ff416984ae 0x1b243dc44fd8a02 0x27262f287f28a03 0x24ea4e5c5170949)))))) (q (q (q (q (q (w 0x1fdc32749cd888e 0x194440b864c939f 0x21861098860902f 0x182a4e8c04f0949) (w 0xb124e9c5bf08be 0xdc24eac271019e 0x17413849d78226 0x276e12b82e713b3)) (q (w 0x277616f812906a9 0x1b124efc1cd0b49 0x20b40e149e18902 0x28c271482d8162) (w 0x279616e82c513c7 0x1c1c16288610585 0x25ec4d3808093cf 0x279c37d497b8516))) (q (q (w 0x276c138805512f6 0x10416249a784ae 0x1be4382828b12f6 0x25ee12b89a70dde) (w 0x682329c9e50ca5 0x1f7210bc20d042e 0x279645189a78bce 0x19da471c78d11c5)) (q (w 0x150a4f3c4810906 0x1d323aec6810eba 0x1e843d2874d8d22 0x27ae0b389e693d3) (w 0x2c24f6c8130d85 0x95c4ed827100aa 0xba43f586b5052e 0x1e843d28691097a)))) (q (q (q (w 0x14ec29e87bd09fe 0x27be02e82748d6b 0x197432f82130d69 0x1c1441c82c50586) (w 0x1ad627f87a10f3e 0x5a40f388350ddd 0xb0c3a6870883cf 0x20d612b82e90426)) (q (w 0x1d3632f874d0f65 0x27c600080030911 0x19fc01d86b90161 0x5a612b816904e2) (w 0x17a4f9c7e70c81 0x95c0f349b19362 0x1c1c0b482c483cf 0x19743d987b10d22))) (q (q (w 0x79c3ff87eb106a 0xba43d086410a06 0x5a629d853d04ae 0xb0c32e805110c1) (w 0x1c1441c8271058a 0x5a43d2879f0d22 0x14ec29e825705d2 0x1a4438289d482d3)) (q (w 0x79e4c087a50f3e 0x1d363a685570f41 0x1adc354816900bd 0x197c01d853d0162) (w 0x1c1441c8271058a 0x1d343d2879f0d22 0xee25e825705d2 0x5a612b82e903cd))))) (q (q (q (q (w 0x79e285867f0ead 0x3fe07f80410161 0x142e3e9847f0d89 0x197a35bc9bd07cd) (w 0x1e843cf8839113a 0x223432f474d89fe 0x13bc29b87a10eaf 0x21860988354906b)) (q (w 0x172432049d585c6 0x2752175c2eb13eb 0x9744dc49d5865e 0x27de2e487109373) (w 0x27e619e833b0fd5 0x1f2a4fdc4b30fa1 0x1fcc4bd82df13ca 0x12f43f08339052e))) (q (q (w 0x27ec3e8853b0a7a 0x1ffa4bdc7650f7a 0xb9c4b949e58822 0x25ec44e876492e7) (w 0x95c4b9489d8faa 0x25ee3fb865492e7 0x9c401982dd07fa 0x1240628385082e)) (q (w 0x138c26f804f01ca 0x27f628b84a1094a 0x27f437786f91011 0x14dc3e98535052e) (w 0xae43de87e10672 0x1d244ec89d04ae 0x1b024fec0e50092 0x4ce09986c18d2a)))) (q (q (q (w 0x1d924ffc11909c9 0x2a4267489d913a 0x227644e87d49403 0x280e19782df133d) (w 0x2022500c4f11401 0x1ef437e82570672 0x1ef414b889d0f66 0x122c19c803a913b)) (q (w 0x27a201dc33902d2 0x1f543de803b0f5e 0x1f4435a874c8077 0xba412b803b0672) (w 0x22743de82970faa 0x5a64ff84de8077 0x1ad61c183cb0745 0xed23a6c32f0cbd))) (q (q (w 0x13a4252489d8e56 0xba444449e9809e 0xec43bb887e9113 0x21d413847778bf2) (w 0x21d643a87a093ff 0x9c2502c84b0df5 0x1b0409a4a078d22 0x1b0648a8560826b)) (q (w 0xe8a430c32f10c1 0x128448ac385082e 0x282e0c485809413 0x21ca506c18d1225) (w 0x1f0a507c7b311f2 0x235c2bb403b8076 0x190246bc8710b7a 0xbb43214a118b8a)))))))) (q (q (q (q (q (q (q (w 0x275250ac5051427 0xb7c11b4a17854e 0x20e442442378f96 0x286e33487e09433) (w 0x19743dc8689046d 0x8de3ee83390bce 0x8da150c2a10f95 0x230a50dc03b1436)) (q (w 0x148425089b50716 0x287447787d0943b 0x197c3d9876b0d22 0x95c01d82a50672) (w 0x95c17389ee91df 0x14442a2856c93df 0x28743e8850b143f 0x5143cd87b30ed6))) (q (q (w 0xec15c88ef0f76 0x286c3ee87e104ae 0x23be2f2865c8a17 0x250a510c5210ca1) (w 0x26ac4e78a238632 0x205e2888816944b 0x1da422987850c15 0x28742b485e50b5e)) (q (w 0x238a50ec521136a 0x11fc51287d90b5e 0x205c3e98a1d0fa2 0x1f743f088a902da) (w 0x95c01d850b0a6a 0x129211bc2371436 0xe54461450b8a42 0x286e2f7865c91c7)))) (q (q (q (w 0x202c361433b8676 0x289e43e88e8943b 0x149c5124a299186 0x8dc3de49ab9356) (w 0x28962f3865a846f 0x11ea492c16d1249 0x11062b685730882 0x15b223dc50d0949)) (q (w 0x1b243d54a2b828a 0x1e7c36584cc945b 0x1f7415c8750945f 0x1a6211bc237052e) (w 0x78c0e146998152 0x19943284751829e 0x28ce12786309463 0x15ca51ac47f099d))) (q (q (w 0xe2c2504a3788ea 0x225623788949473 0x9c251dc53f10fd 0x1faa51ec05104b6) (w 0x290621c8a3f8212 0x2212521c1150115 0x1dc43064a45855a 0x16f410a820b10e2)) (q (w 0x1ffc52047718bce 0x7bc1c980df0ee2 0x15d431f86410cba 0x1dac42588390aee) (w 0x16f43c387850f06 0xf143054a478bce 0x291e2f385bd148e 0x1dac3c483c10ae9))))) (q (q (q (q (w 0x291c32d87b30f6a 0x5c21e0c5e70b7a 0x1ba436982390fe2 0x82406f87ff0d2e) (w 0x18340f7814d081e 0x21c446b863f0c82 0x212c3c485770aea 0x1ec43da876b11f2)) (q (w 0x235e2f385bd0f66 0x10e4523c3790769 0x10342ac84629493 0x15d440587a70c7e) (w 0x1a0439f872f1492 0x4242de860b0d36 0x10e41e0865d0ee2 0x10362f388d70cb6))) (q (q (w 0x103c39184970731 0x15d431f8379113a 0x1e1c3c2876b1096 0x16f41e08439081a) (w 0xde62f388d70cb6 0x15643a283c708c5 0x37c0f7801f0866 0x1e1c2bb86410c16)) (q (w 0x23e420787691096 0x15fc3b6868b0ee6 0x179c46b865b06f2 0xbe44fa43798b7a) (w 0x103612c86c48783 0xe622acca1d0ae9 0x44c0a3468b880e 0x1dc650e89248e47)))) (q (q (q (w 0x237246bc7690f09 0x88c4c149f582da 0x70250ec2d505b2 0x15aa524c20f02a6) (w 0x7dc16d4a4b821a 0x7e416c4a4d85aa 0x294638d86fa949f 0x294e3d2876b0ae9)) (q (w 0x193252ac0bb09c9 0x295e4a28027084a 0x29661958a510515 0x295e187831114ad) (w 0x296e18e831f004d 0x15da52ec07104fd 0x111c2724a5f82de 0x298e3c6879e94c3))) (q (q (w 0x29961cb83910ff1 0x9c2533c7a50c81 0x5b441d474f8e9e 0x271c36681709077) (w 0x47c08c82d694d3 0x29b6199828894d7 0x1942537c1d50b49 0xcf44bb4a718cd2)) (q (w 0x277619689dc92ef 0xb4a539c30105a5 0x1c3c17e4a75860e 0x23cc16a42fd8cfe) (w 0x29de1bd83e48e1f 0x133c19480a305a9 0xa2a53cc5370cbe 0x284253dc34100fe)))))) (q (q (q (q (q (w 0x41c32f4a1185f2 0x1a6a083c3410516 0x218c3ae4a7d8bea 0xbc44ec4a7f8cbe) (w 0x2a06179835293b3 0x16aa541c22b0695 0x10e42bf45ab83aa 0x2a1e25583d2950b)) (q (w 0x9bc544c1e906a5 0x118430742ef85de 0x2a3627a86429517 0x138a547c30d0505) (w 0x120c38d4a918182 0x212c38a4a9384c2 0x3ec07e865e952b 0x137c22785a281fb))) (q (q (w 0x119e2198466952f 0x197254cc38d0af1 0x15c13b4a9b8be2 0x150432f427785f6) (w 0x2a7e12b86f4953b 0x166095805901c1 0x3862e482f50c81 0x9ca415c8751055)) (q (w 0x1fe243ac16704b2 0x5ae0b58aa182ca 0x16024d5c6691355 0x2a8210bc18b042e) (w 0x28fa388c5770e22 0x3b40a44a3f8862 0x5262eb864e81db 0x762550c1ff04f9)))) (q (q (q (w 0x24442964aa383ea 0x1994326491181e2 0x39c0624aa58a42 0x2aa621283a2954f) (w 0xa22555c2351001 0x138a556c255052a 0x19ac2b94a6194c2 0x8343f54aaf88ee)) (q (w 0x2ac632e886301fa 0x2ace33382510c69 0x15a2467c5c7119d 0x1dac2bc4ab588ee) (w 0x1fdc18f8650956f 0x193418888769573 0xc3c3274abb8ca2 0x2aec293894310ee))) (q (q (w 0x271624289c4957b 0x2afe21380f3004d 0x2b062a880bf09c5 0x9a363c6c70f6d) (w 0xb5416d80f303ee 0x82e1058a1a9587 0xc2e184830b004d 0x165a50dc1d70b51)) (q (w 0xc341694ac58b5e 0x2b26128862c958f 0x22ea565c0710949 0x235c2ba48bb89fe) (w 0x2b3623083950c16 0xd52567c0c309c9 0x13d431f4ad1952a 0x2b563a0846495a7))))) (q (q (q (q (w 0x15da56bc5c70c7d 0x30c16c4ad98b66 0x2b76093835495b7 0x24fe1408047127d) (w 0x182a56fc3f909bd 0x1902218c431087a 0x17ec32e4ae185c6 0x17bc19f865c95c7)) (q (w 0x1fc44fa87a495cb 0xf742d685a293eb 0x2aaa573c4cd0c7e 0x142432142318462) (w 0x9c2574c2f71557 0x172c3264aeb84aa 0x2bbe1c383bc95db 0x602578c5371115))) (q (q (w 0x2bce0da81b302b6 0x2bd6277888f15e1 0x23b257bc66f0c61 0x16024cac5e5132a) (w 0xccc0c68af98eea 0x2bf62e0867495f7 0x15dc16e816304f9 0x197a57fc5b3118a)) (q (w 0x2c0e29e8b01866e 0x1972582c1eb0475 0x2403a4b079236 0x197410a85809613) (w 0x5342bb4b0b8bf6 0x2c3e1ce84a0961b 0x1e246cc32b11b1 0x1c41414b11800e)))) (q (q (q (w 0x2c560eb85a49627 0x1952386c70d07a5 0x5740be4b17861a 0x2c6e1998aac9633) (w 0xa0258ec2e90c81 0x2c860388b1f855e 0x9c2591c53b10fd 0x1d3a592c05b0532)) (q (w 0x1c03a474f85d2 0x243614a890c80eb 0x132593c3070ca1 0x12c5214b2980ca) (w 0x2a8e0ae8aa29487 0x1a2a577c44515dd 0xd4301437b86f6 0x39401346018c02))) (q (q (w 0x1a2e2db8a5e8c07 0xda11bc19d046d 0x4c0d94b2b8452 0x2cbe00981b4965b) (w 0xf5c1ec841d074d 0x27b64f6890e9663 0x137c07484230a65 0x11f2599c8b109ce)) (q (w 0x28259ac43f082a 0x275259bc08500f2 0x12c0624b39853a 0x2cf601085329677) (w 0x1f0259fca630c7d 0x17c457d47c184ba 0x2d0e446874c9683 0x55c0e14b4595c2))))))) (q (q (q (q (q (q (w 0x2d1e1ee881c82af 0x198a48bc917117d 0xce45a4c71b0f62 0x2d361ca876c9697) (w 0x2d3e493888d15c1 0x2ba5a8c1b70b31 0x26243184b538086 0x222a2b1c5630286)) (q (w 0xa425aac63f111a 0x182a5abc33904ba 0x1ec43f94b5988a6 0x2d760f0823a96b7) (w 0x18d25afc1850b01 0x5142b84b618b0e 0x2d96247857896c7 0xb62596c5871659))) (q (q (w 0x45c2714b678176 0x18942b54b69823e 0x45459d46258ada 0x2c1fa81da9677) (w 0x11141c383fa96d7 0x2ae655c864c888b 0x14745b6ca5b139d 0x1a9c3564b6f8a36)) (q (w 0x168c11281d88d4f 0x23ec2c041d98b52 0x9a5b9c66116e3 0xbfa5bac51f0a46) (w 0x7ac1a880db0d36 0x9bc139843b020a 0xa2414682170342 0x1b6c37b85810b06)))) (q (q (q (w 0x1d9c3b788290df2 0xa5c0c6816d0af2 0x7ae3fb85a4820b 0x85e03682ad04fd) (w 0xa364ea8a9515c1 0xbfe0fe80f30645 0x6021a8c1ff0505 0x1454013443b83fa)) (q (w 0x172c2d346db8a32 0x120424187ee8df3 0x2de62fe803696ef 0x2dee2d185a9044a) (w 0x17f45bec5ff006d 0x2e062f2868696ff 0x1ec45c1c707128d 0x2a260f78a88970b))) (q (q (w 0x206646285b31031 0xa0a55ec6651579 0x2002159c27d0566 0xc3c0134b8787be) (w 0x9a5c5c3111713 0x31a5c6c3050606 0x15b25c7c2d9022e 0x74c01b4b918c4e)) (q (w 0x2e562ea8a5a9727 0x26225cbc6510c9a 0x1a144684b998a46 0x14a452d46858be2) (w 0x15a25cdc64f0c9a 0x261a391c5730e46 0x3644f24987861e 0x1fc445e81ed1562))))) (q (q (q (q (w 0x1e943d98a8106aa 0x9a4f2c2f30e2e 0x138c26f80bb07e6 0xc5418980269563) (w 0x9fc03688768627 0x29f25cec30d162e 0x7e41694a7d8bee 0x21be437856083f3)) (q (w 0x2e7e15881450135 0x12925d0c3b9095d 0x212c4b14ba396ea 0x2e9e1fc81d8974b) (w 0x28c25d4c6d10d25 0x18c2518c64d172a 0xfe42d14b95843e 0x2eb612281aa9757))) (q (q (w 0x2c745d7ca2d0589 0x2a44d94bb185d2 0xa160bc82849367 0x1294211894514b6) (w 0xc4a5d9c7e300e2 0x106450d4bb58846 0xf5420a8388976f 0x24ec27243d58736)) (q (w 0xc740a44bb994c2 0x107421185728293 0x28de3358a369777 0xc925b1c66b16c5) (w 0xb6a5dec023004a 0x2d9a5dfc11b022a 0x17344c48b678616 0x109c2d14bc18b4a)))) (q (q (q (w 0x2f162a880369787 0x1952188c311004d 0x28a43ed4bc79716 0xabc03b4bc98fbe) (w 0x137a5e5c27d0506 0xc1c3384bcd8a9e 0x15d25e7c6550c9a 0x92c1014bd190fa)) (q (w 0x162c1a5817317a7 0x2ec01380350066 0xb441668bcd07d6 0x9540824bcd94c2) (w 0x1efe3df87c5020b 0x1f62129c25315ed 0x21f454d47c58be2 0x5840b187d90af2))) (q (q (w 0x2bde01a83290332 0x1f8454d887d0f1d 0x2a6c3ed487d8fb2 0x161c1c58af697ab) (w 0x137c1f583f70746 0x2f3453082d10016 0x29761568a5c95ef 0x139257bc54f15ed)) (q (w 0x22c40118bcd818a 0xcc0058007074e 0x20f432a4bd795ee 0x230e46187da97b3) (w 0x15d25edc2571105 0x230c3ef4bdd8f02 0x12925eecbdd1187 0x29845efc0c501ca)))))) (q (q (q (q (q (w 0x2f5c57b8033000e 0x2bde07280c494c3 0x13825e6c0071799 0x2f34270c11f022e) (w 0x15e442e8766979b 0x2f5e335863090bb 0xe9c45880231799 0x1c1c4414bcd8016)) (q (w 0x8de11b87c297c3 0x8ac5f1c2230b49 0x2f9e194887c97cb 0xb3432b4be99436) (w 0x161c2a284e50ce2 0x2fa458b81610306 0xdc1a181d110da 0x16bc3ef4183823e))) (q (q (w 0x2f723edc7810fb6 0x1f7e32f87b30ed6 0xe94012818309bd 0x2c1c583a71162) (w 0x5820c1cbcd14c2 0x2f7c5dc4bcd83a2 0x2f940188183000e 0x2f7652e87548307)) (q (w 0xda5efc9bb142d 0x60e5308b690306 0x2fa631885450cdd 0x2fae194838b10f9) (w 0x60c5dc82cd0caa 0x2fb60bb82028307 0x2da401b8be50305 0x10741d4418394c2)))) (q (q (q (w 0xde43ee4a61879a 0x1e063c0864097df 0x12c5218af70141 0x220c36486388097) (w 0x2bde0248af69107 0x18c2073c0e71675 0xd7432a4bf18cce 0xd765f58347113e)) (q (w 0xe2c5f485350fbd 0xa543e547df94c2 0xb3432a87de913f 0xd0c10f84e509be) (w 0xd7445883290456 0x1f7e2a7803686bb 0x2fa645884e109be 0x2fa25f9c7b10cbd))) (q (q (w 0x5fc101435d86ba 0x2fa657b84a482ff 0x2fd61ae8bb9022e 0x2fde1e6841d08f1) (w 0x1d325fcc2af04fd 0xe140064bdf97be 0x19bc318858897f7 0x2fde2a28bf717fb)) (q (w 0x2fda5ffc5f10cc5 0xd410f800d073a 0x19545b4834b1506 0x30c5fd84df059a) (w 0xd745fa81831772 0xb341a187de859b 0x2ee40618bfb09be 0xb360c18b6917ea))))) (q (q (q (q (w 0xb121aec25711e9 0x23d63e487c304ae 0x1ef25fac3130505 0x2ec211bc7c9046e) (w 0xc4c4854bf784ae 0xdc2238ace9217 0x203c5fd84de9803 0x300e47d8a9a97f7)) (q (w 0x1f82602c22b0b45 0x281c3d94bef97de 0x1f0c3a68257180f 0xb32604c7c90f96) (w 0x2fa42714c0b97ca 0x302c5b4834c981b 0x26764ce8036981f 0x304611587e50019))) (q (q (w 0x168c609c44f006d 0x138456784df1822 0x303c16681831162 0x3046407800c89c3) (w 0xb340c18c1595be 0xb442d44c17981e 0x3260cc91509ca 0x60c60c839d1802)) (q (w 0x303c60b8c0b059a 0xa0a0c1c4e116d2 0x45c06242cd8616 0x18fc46144e181d2) (w 0x2172461c7691096 0xd1c41e820302c6 0x14d410f82230652 0x93c5f8421f900e)))) (q (q (q (w 0x47c10f834c868f 0x242708beb09ce 0x108c1c588b1114a 0x24ec273421f8306) (w 0x230a270c033022e 0x2cec273485d8fb6 0xd41a648c3895e 0x2fae189827e96d3)) (q (w 0x21f25cac22b1729 0x60c10f8c0b8a2e 0xd3210fc38b0652 0x1ad4257811b17ca) (w 0x303e10f81830846 0x47c26b8c050699 0x87e10f8183181e 0x1bf43e48a0d0f79))) (q (q (w 0x7344cd8036941b 0x2da60198b689337 0x303e07880f30505 0x1f0a60bc513004d) (w 0xda60cc7c90f42 0xfdc3024c1b8236 0x2f940e785a50b52 0x307e4528182983b)) (q (w 0xd2c08d811f095d 0x145c286866f172a 0xe8c1e686b5183e 0x12ba610c1830846) (w 0xb6426c8c239486 0xc0c1668a5d03ea 0x266c0bf4c258db6 0x93c612887d039e))))))))) (q (q (q (q (q (q (q (q (w 0x30841a183450606 0x108c194838b0d6a 0x145c36d849f043e 0x320bfc183183e) (w 0x308616c899b8186 0x13820bfc17f0b15 0x161c1d144e1823e 0xca460e887c984b)) (q (w 0x2f5260ec5170db6 0x1f6c42e88b90f62 0x87c1c58c1c8fb7 0x307c211817f184a) (w 0x2de43f2417f8306 0xe2c08f8be717ca 0x114401b485d82fe 0xb443fd8be69173))) (q (q (w 0xe141c5885d09ce 0x1f2a42ec21f02fe 0x2de63ec87bd1682 0xea42c38bd59146) (w 0x21740c183a98846 0x30760e785a897cf 0x60c42e880717ce 0x21760bf8385043e)) (q (w 0x60c1c583291815 0x217436d8c1d10ba 0x5fc1c2821f0306 0xca41c587da90bb) (w 0x1f6e0c1885d09d2 0xc3c28886710c9d 0x153c2284be7900e 0x18045f38343006e)))) (q (q (q (w 0xe1410f84e10fb6 0x298442e817f0706 0x47c60941838306 0x1f9416884e709c3) (w 0x1f6e1c285a917ca 0x21740c1839d0b11 0x5fe10f817f0fb6 0x60e2f385f10fad)) (q (w 0x24ea10fc6290459 0x1f5e26f8c0d0066 0x18c23edc50d1149 0x145c45247e58492) (w 0x1f2419c887c90bb 0xe8c21184de97cf 0x1f5c4584c0b922a 0x17c43f947d789be))) (q (q (w 0x2f9e1c58be69827 0x307e3ea89fb0f75 0x1f842d98bd10ec9 0x272a5e8c7c90fb2) (w 0x139401187910092 0x1f5c48a83a3074a 0x2bda613cbe710ba 0x2ee44e58c298232)) (q (w 0x193430c821e9857 0x65c08c854f006e 0x1c0ee858702fe 0x22c427280230f22) (w 0x309c61583a7004a 0x4665f3885d0fae 0x1f020cbc2ad013d 0x277c006421f84aa))))) (q (q (q (q (w 0x309e00381d88f83 0x137c3c8c4e50f22 0xe9c4588023004a 0x137c61484e4985b) (w 0x30c63e08026985f 0x32619c07300d6 0xda034c02700d2 0x16945c980690392)) (q (w 0x30bc1fb83a116fa 0x4642c68c2d094a 0x30de01d87c8986b 0x12ba61cc8b10b45) (w 0x154427180e51676 0x30d40b488b1094a 0x30c21e5c58d0796 0x94a618c0b5017e))) (q (q (w 0x4742a4804d0f82 0xfcc0188c3109c6 0x1e4460547c182d2 0x161c0118025082e) (w 0xf2e08c83cb184a 0x2dfc0f9c1f30c61 0x19bc0f947918cde 0x30ee0e685a883e7)) (q (w 0x139c61ec11d0099 0x30ee61d800d017e 0x30fe0bb819902c1 0x1343a38083056d) (w 0x168461b8c3f001a 0xc40f98c3b09b6 0xe8c61283cd0f22 0x229424f86db0fb6)))) (q (q (q (w 0x20e08c83cb0846 0xb220f9cb930b49 0x140416143cb85d2 0x30ee61784a48f23) (w 0x30942c38417074a 0x30cc61b4c35986a 0x30c427184a50a92 0x5a41f98c251162)) (q (w 0x32619c119186a 0x1ac189802717da 0x4f45574c3f80e6 0x30dc61f84a49883) (w 0x30cc30e85a11882 0xfcc4588915184a 0x20c08c8c3502d2 0x16940fa8bf49867))) (q (q (w 0x108c45286db093e 0xdb415680ec97eb 0x5fc5fa861906e2 0x1b6c12787db0232) (w 0x3b62118313114a 0x277c00680890099 0x44c25740899862 0x22430c83711136)) (q (w 0x93c61b831301da 0x1b6c3ed86b5184a 0x30cc21188a5093e 0x20e08c817f0106) (w 0x1f1a044ca0d0f65 0x7dc0f540ed8666 0x272c52d80ef0642 0x195430c8c390742)))))) (q (q (q (q (q (w 0x20c42e8aed1146 0x272a089c1190b1a 0x161c20b83a5185e 0x20c42e8113184a) (w 0x44e0bc827c8107 0x181208cc1c90b49 0x5cc0b047db8062 0x272e0418bee9137)) (q (w 0x28362d182250b51 0x6140c18b710cb5 0x19543388367045a 0x14d42a780370c9a) (w 0x31400381dd0c02 0x22c4011802509ca 0x20c0bf8c2b074e 0x7764e5885d0fae))) (q (q (w 0x7723a3c2b70e8d 0x272c42e87d70a8a 0x1f5e42e8c2c83bb 0x19c2023c0470019) (w 0x1f5c1d0864d17b2 0x272c42e80830b12 0x309c06247d783ba 0x22c4011802509ca)) (q (w 0x7744e5885d074e 0x6ac1498c08818b 0x7dc2c581eb1656 0x296c1e781fb03fa) (w 0x3bc1f98915004e 0x151c23d804f185e 0x30344d582dd0a6a 0x7743eb80c50caa)))) (q (q (q (w 0x3164e5885d0106 0x19c42a48a4b09c5 0x195441e83cd0c9a 0x5a449d83f3122a) (w 0x217404180c50066 0x2ea40b840839396 0xdc41588950818b 0x8440e141dd86da)) (q (w 0x182a3ebc2c9058a 0x137a0f6c60f03da 0x12ba42ec3f70a8e 0x39e2a284e301ce) (w 0x80a0fdc1fb0649 0x2a5a121c1c90486 0x1bc5d1432587ee 0x272e03784a492a3))) (q (q (w 0x43430c861b0add 0x292e2a484e31862 0x2a5e18982ab04f9 0x137a5b8c8fb0fe5) (w 0x63449e4ba98a8a 0x21544468926927b 0x2d0e5a18854911b 0x2bda502ca0510a9)) (q (w 0x179c57d4bf58066 0x168c50686049813 0x2f365e68036981b 0x309e3e5833310f9) (w 0x2f343ce821d0c61 0x236c3c74c2d806e 0x30ce3ec87e111b7 0x7441698c3585ba))))) (q (q (q (q (w 0x137c0b4854f006e 0x2b3c1c5800d1436 0x20c58b817f1162 0x72c0064c39914a) (w 0x30fe185802705a6 0x129403580730742 0xb4c13c81aa9883 0xdc0e88195048e)) (q (w 0x24545d4427982ea 0x30e4041817f1882 0x30fc1d087549883 0x1294039806b1882) (w 0x20c61c817f1596 0xc2c4af82cc987f 0x30fc211849f0db6 0x257e041817f1872))) (q (q (w 0x166261cc1d705b5 0x69c1164c3f8b76 0x17c455b8904834f 0x179442b490582da) (w 0xc3c32a485791d2 0x105c05d80269883 0x32621c4df09c6 0x2fec4e68c45959e)) (q (w 0x236c3ec4bfb8106 0xc3c5f747bf8f7e 0x236e62181cb05a6 0x20e4623c1830cb5) (w 0x7443ef4c498f3e 0x1e0416e81d185a6 0x14d41c58bc91892 0x1e042a28bce8f03)))) (q (q (q (w 0x2fec46d89cd02d2 0x206a3c0c17f0106 0x1f643f087cb0be2 0xb4c18783030f86) (w 0x137c62183dd0396 0x20c5fd895f02fe 0x2f261c58c3491b7 0x259c0bd854f1799)) (q (w 0x2fec0bf8bc905a6 0x20c46d89cd02d2 0x58c616417b92be 0x186432d87b3156e) (w 0xdc0ca822d0bc2 0xb3c19382510a9e 0x14d45fd817f0716 0x273427280bb02d2))) (q (q (w 0x944af808311b6 0x1e040bd8c25083a 0x5a45fd817f03a2 0x5ee04188db139a) (w 0x1f0c3ec89050f79 0x236c4af85350716 0x8b60ca822c83a3 0xb3c30c86290fbe)) (q (w 0x161c1d2865514ae 0x13940b4817b03a2 0x20c0bf88db139a 0xda0bdc78117f6) (w 0x7f400685db0f3a 0xfdc0bf82d3101e 0x73c27180c109be 0x7460bd80831562))))))) (q (q (q (q (q (q (w 0xb3e27282cf0b51 0x30021d2c16916f5 0x9c077800d187a 0x30e416d81cf03aa) (w 0x2aba314c2cf09ba 0x137416a47818286 0x20c0bf83a50fbf 0x31121d2c1d102f6)) (q (w 0x300246dcc25082e 0xc14077800d0f82 0x73c0ea85a1004e 0x2e2c16784dd05b6) (w 0x30e22d0c2cf082e 0x168226eca1b09ba 0x74426e858d079a 0xe940bf808302f6))) (q (q (w 0x5ec0e884dd11b6 0x7421d2c17f0106 0x30340bf80830fbe 0xe961d2817b064a) (w 0xe9416784170c51 0x5ec041817f03a2 0xc94506803682f7 0x69c10141d182d2)) (q (w 0x1de42cc41a7838e 0x1e3c2d985f10ece 0x6dc1c587e10fb2 0xe2c61a817f05a6) (w 0xc9619987ca859f 0x5ec1c281d1059d 0x1f745138574859f 0x310401343a58fb2)))) (q (q (q (w 0xe1427280bb059e 0x12c43ea44dd82f6 0x18a63e687d10b43 0x13741cd839f157a) (w 0x2e22167c17b059e 0xe923e0c655073e 0xe963ec87dd0b5e 0x13741cd82cf0b11)) (q (w 0x92401b42cf82f6 0x1f7e29a8bd089bb 0x7445f348db8716 0x7460bd8385059e) (w 0x13940b48aa70ca9 0xe1400482cf03a2 0x2e442b5416982f6 0x746124837082f7))) (q (q (w 0xb3e169821b06d9 0x2834482c54f1789 0x29324b3c16909ae 0x5a436d84d902fe) (w 0x1f241748c32944f 0x236a52bc7c30fc2 0x289c0b4851712ce 0xe2c16a87de91b7)) (q (w 0x3cc4b384d902fe 0x108c46d85450a66 0x236c1d444d982d2 0xea64b3816909b2) (w 0xea41c585350749 0x2e3416b43a992ce 0x93c5c6820285af 0x16a426d8a4c89b3))))) (q (q (q (q (w 0x1f7e36d81cf0db6 0x72c16982dd0f7d 0x30c26d800d183a 0x257c61282b91586) (w 0x1b6c0bf838b0106 0x1efe0b484230a2e 0x18640e3c1c71171 0x2e340ee82d30c4e)) (q (w 0x16340608c27049a 0xe7427388c3183a 0xe2c35a87bf070a 0x14641d4842302fe) (w 0x5a428685170db6 0x72c0ca889a83bb 0x3040068451006e 0x180452680c309b6))) (q (q (w 0xf341ce80830fbe 0x77435a85890b16 0x1b6c1d4842302fe 0x159c1b8408382d2) (w 0x290c5b18c2683bb 0xe2c2578bef09ce 0x9c60e8a610d6a 0x22c41d48b330a26)) (q (w 0xf360b484230106 0x1efe3e582f30f85 0xf3446147df9866 0x2ccc28988b10d6a) (w 0x5a421180830752 0x22e60bc8bca879b 0x71e30c81c705a5 0x193a082c1050f79)))) (q (q (q (w 0x298435a817f038e 0x139c0608807061e 0x5a421183a9079a 0x69a0e3c0831162) (w 0x180422880370482 0x307406081c70b16 0x298435a817f061e 0xea41e684e7100e)) (q (w 0x20c45881690846 0xf3428e86b51186 0x22c40b484230752 0x30427340838106) (w 0x23843ec4169806e 0x69e0128b3c82ff 0x71e34d86e70479 0x190a11ec5fb0d35))) (q (q (w 0x1434250424185f2 0x7461a181d08753 0xf361fb85fd0b45 0x25ba228c50f182d) (w 0x17fc537460197ca 0x12bc5df8b7e8d6b 0xf343fd85a5077a 0x236e2288ab09187)) (q (w 0x15b24afc5e113bd 0x1064299496788a2 0x139c36d845101e6 0x30c4078a4d05aa) (w 0x2ec1f780268833 0xe221f7c4e309be 0x1b6c254496f876e 0xeac47c817e944f)))))) (q (q (q (q (q (w 0x223e447865c9487 0x2f94537c11f006d 0x2ade36d84e2954f 0x19720fcc30303f1) (w 0x167c16c4ac38306 0x2cf65c68b3389ca 0x9a5bdc71d13f1 0x95c1614b898806)) (q (w 0x6dc4984b9185d2 0x2efe05c84e29263 0x2382513c073144d 0x10c421c878711f2) (w 0x2f263bf87b4978b 0x12a25e8c3dd0b2d 0xedc0064bfb80d6 0x13a45a384de9803))) (q (q (w 0x2d1e2dd884b117e 0x15a260bc47716c5 0x11dc2a28a3308a2 0x20c2504c258cd6) (w 0x199455a4c278c3e 0x38c0a34c2d8a22 0xc1c32b4c33821a 0x10e41bf83b4986b)) (q (w 0x1da44258afe987b 0x10d44de8a7695ff 0x207420781ef01be 0x245c56c878f118a) (w 0x16ec42587b30ed6 0x29da620c65b0f62 0x19945184c45886e 0x171c2ba4a318a22)))) (q (q (q (w 0xed42c14c49872e 0x2c620c4c0030312 0x240c0414b1983ea 0x140c56b49038716) (w 0x15a42e7845095af 0x2aae17d8aaa9897 0x2ac2626c3f30851 0x143c2144c4f900e)) (q (w 0x9a628c5cd07e6 0x50c4b34c53839e 0x173c5194967804e 0x11dc335896718ab) (w 0x315e208857492cf 0x62e0c585fb0b01 0x1ffc28282f70c85 0x316629d853d0fd6))) (q (q (w 0x316e2e6808318a1 0xb5416980bb18a5 0xdc262fc30b18bb 0x17fc12483430ac6) (w 0x18c410d85a698c3 0x1424509421b84a6 0x284e39f846484a7 0x2bb2631ca15136d)) (q (w 0x1952632c5110cca 0x261c1884c6794b6 0x11cc214431198ba 0x11cc28d842898bb) (w 0x15fa634c5cb07e6 0x1940064c6b885e 0x51c0f984a300cb 0x19ac071810d0106))))) (q (q (q (q (w 0x217456f861f0c32 0x143441f8ab502f6 0x31b6513802681c7 0x31be36d80730949) (w 0x25ba59ec0bb1679 0x7345f64c7187f2 0x31ce36d8ab097db 0xb6400684db1435)) (q (w 0x11440e787fb15b6 0xb64060803698eb 0x341fb81d70d6a 0x31d44078adf09be) (w 0x1bf449e480f8616 0xb8c32187a518eb 0x55c1624c778f92 0x1b943f58103058e))) (q (q (w 0x1c1c4fb86970ffe 0x1f9c07041578ed2 0x1bec49e4c7993ee 0x218c32e85fb02ae) (w 0x55e171832f0b1e 0x55c63acc750f65 0x1f2463b85090a0e 0x232263dc535101e)) (q (w 0x171c6248c7d8fce 0x14cc4ef8c1098ff 0x1fac3ff80cb004e 0x3162608c5e10bf6) (w 0x1ec447c884b0316 0x24b2640cc790f66 0x320463b8c5f1822 0x14ec29e8c7118fe)))) (q (q (q (w 0x20c63d87d509fe 0x14d43f08c790fa2 0x304650d899a925b 0x1c142d381b7058d) (w 0x2154446879f0bc2 0x30443e4832f05c6 0x13a463884e70146 0x24b41f984730852)) (q (w 0x24b63f080830a6a 0x317c4078547154d 0x1582407c47718b6 0x2a9e3f584650252) (w 0x1d1455385f915f5 0x62c574801f0ffe 0x1edc47c884b0ec6 0xca432f87b30f62))) (q (q (w 0x19bc10d4c1189fe 0x304425870e8437 0x17fc32d80370f62 0x11cc10d85e10bfa) (w 0x304462f802507e6 0x203c3ea84ff18fe 0x1f2c63c83bf0c12 0x1d3210dc7bd0fc2)) (q (w 0x86c387c7c918ea 0x1f443de87cb125a 0x17845b889008437 0x24b623b8c5b12ce) (w 0x151c01b85ff0fc9 0x19ac3e4892d0a92 0x25f23f2c477101e 0x11b62fe846d0772)))))))) (q (q (q (q (q (q (q (w 0x203e1a18345006d 0xf3401b492d879a 0x1fd416980c103aa 0xb1a4bec301125a) (w 0x1c1405181890386 0x1e943cf84e311f2 0x32c50a82ed0a66 0xbb636f858f0ffe)) (q (w 0x14ce4fb85c918f9 0x1fac34f872d05d9 0x17ec3ba818a85db 0x45c01b42ed85da) (w 0x4344604b71980a 0x2df42f0861d1156 0x139c5b885a30eb6 0x11b419c82ed07e6))) (q (q (w 0xefc29a853b0a7a 0x25f43e48c7f09fe 0x86c3f287d50a66 0x1ef43f087d10b1a) (w 0x271c12e86c48c3b 0x19d439788f90312 0x1ec44258a15003e 0x14cc63f87650f66)) (q (w 0x23e448041898faa 0x17e443f875b8f66 0x1f2430e83bf0312 0x1f4410d87e512fa) (w 0x6263f087bd0b1a 0x277c0b085ff0331 0x1ac00681cd02ee 0x31c425084a70db6)))) (q (q (q (w 0x586041858d0312 0xc94486869113c9 0x1f843df82a10f96 0x15c20c4c7c302da) (w 0x6662ff8037027a 0x286c4ac83f31719 0x6260c487bc8437 0x1514612846d0331)) (q (w 0x16340c4866b08ee 0x3f42b0419982c2 0xda07ec7eb08ca 0x214416d855103aa) (w 0x34236c0c30832 0x1f24496821b18e2 0x16340c481990076 0x320b0c1610106))) (q (q (w 0x5fa0c4c5db1756 0x2d043ec41998756 0x18763f387f08437 0x22fc1c885090e21) (w 0x212c549878f1892 0x16cc4e087730ed2 0x1f443f087bd0fb2 0x196c47d817e8a13)) (q (w 0x1c463ec85f11882 0x17c45a387731381 0x12f438885350fb2 0x230647c89c08fcb) (w 0x128427488bf0f4a 0x58428488fb8fb2 0x58604187bd0fc2 0x277c16c80c11505))))) (q (q (q (q (w 0x73c56d800d12b2 0xed2496cc4f061e 0x1a7c24085830e5a 0x1bfc2fd871b1026) (w 0x24f457d825d0df6 0x1f2c49687c9031a 0x14f429d87bd077e 0x30b40418c710faa)) (q (w 0x24b63e888a30a6a 0x20c49685170941 0x277c3fd8c20925b 0x193c4038619039e) (w 0x9ca3fdca5b18ce 0x1bec378897d8936 0x4140c68255155a 0x5b43e587d1064a))) (q (q (w 0xae431d87bd0542 0x20c63487fb0f86 0x1f2c38781610b1a 0x16340b0892d0f7a) (w 0x1f22082c1611146 0x3bc42f8027061e 0x319c3e584a90f86 0x41428b884d0caa)) (q (w 0x1ef42c68c69125a 0x228c5bc81610106 0x1d04553410582c2 0x1c3e45187ca82c3) (w 0x1ffc47c818b0fd5 0x232463f85330f4a 0x236c3ea853b0a7a 0x16b429a8ab70fa2)))) (q (q (q (w 0x2cca3fdc0bb0196 0x151446d485f8616 0x3ee07d8560925b 0x1d040c5887f01f9) (w 0x1ffc47c88390ec6 0x14cc3d2879f0f52 0x1f5446484ff18fe 0x16b41df87d1125a)) (q (w 0x1ef43f087fb0196 0x18743e540fd8b1a 0x31bc3e18b3d120e 0x26242e680fd0db6) (w 0x16b43de86090b9e 0x1ef43f287e1020a 0x20e40ab40fd8fc2 0x2b8463b879f0a0e))) (q (q (w 0x14d43e489670f96 0x14cc4db82ec82af 0x1f5429d853d18fe 0x1f841df87d102ae) (w 0xea0abc5350f92 0x14d40ab8c6f01c6 0x38e06587c90f7a 0xa4c19480890ec9)) (q (w 0x1f2418a837506e2 0x1f2c22887808113 0x11920abc7c9168a 0x1d8c3a0856110fe) (w 0x1e7c3d487ff1072 0x232427f8c7f0a66 0xbb463787d085db 0x1f5401d80890246)))))) (q (q (q (q (q (w 0x38c5a287cb02ae 0x173c4c485cd0196 0x1ef42c683bf0c12 0x184c311861f0b5a) (w 0x3f43e487e1020a 0x14245f388fa8113 0x1ef43f080fd0112 0x4142e58bd48113)) (q (w 0x5e410140898112 0x38e184824d039e 0x2d7a07ec47518a1 0x4164ef889b0bc2) (w 0x5a20abcb67004d 0xbb61fc83cd0d6a 0x9a16dc32905b5 0x286a284c3f301e2))) (q (q (w 0x4f4421461d87e6 0x18c58f46238cd6 0xfe439c46b5801a 0xac40a283748e73) (w 0x159c5bf8bd68f03 0x2dfc08c4567827a 0x138c42e80bf006e 0x188c121899c817f)) (q (w 0x188e0bc80250626 0x1f9630c861b0ad1 0x5ce0b981cd0405 0x217647987fb801a) (w 0x20fc56f8a4b17d1 0x1d5241fc0250a1a 0x23ac3cb489b8fc6 0x210a3cbc3f90712)))) (q (q (q (w 0x210a47dc66b0ace 0x17fc0f949678cd6 0x7cc09b817a933b 0x2e9a09bc7e5079a) (w 0x267401b417b8016 0x245425443cd879a 0x14d42f88b468fcb 0x215447d87ca933b)) (q (w 0x3247dc4e911e6 0x3f40138137177e 0x73c56d87fa81fb 0x19d411e865c826f) (w 0x14ec29e8a1518c6 0x38e2e780e2847b 0x2242c381cf1185 0x188462547fb91b6))) (q (q (w 0x1f543fd861f8c3e 0x161c3e685350962 0x249a3fdc7d10112 0x1b4c2f0817110f2) (w 0x171c34b814b13be 0x2fc5708ae9001a 0x23ec56f86230f96 0x1f343e88395033a)) (q (w 0x77c13387c90b0e 0x257c3f940bf849a 0x12d43dd87970d6a 0x5e401087c90f9a) (w 0x1e943cf88f91072 0x161c3e88535017e 0x12ba05fc0830112 0x137c59d814b95de))))) (q (q (q (q (w 0x8405f81a709c6 0x1f8429a80890b0e 0x114407e40bf8ff6 0x14d405f817b0106) (w 0x1f443fd84b10faa 0x187c04485870f9a 0x1f3429a84b10faa 0x2fe3e880890b0e)) (q (w 0x1b1438489e30fad 0x163c29a8167138e 0x19d436e825705d2 0x124c13a40fd9556) (w 0x1d9c3b7878d0dee 0x13a428380fd0af2 0x95c17483950c86 0xec41e440fd8f92))) (q (q (w 0x29425a85430022 0x1b9434984670fae 0x19ec34687410eb2 0x12040b386770cfa) (w 0x1c1446788270906 0x1dac39886c51072 0x12f407e87a50f3e 0x95c17483950b1e)) (q (w 0x294a008c4b10f92 0x1f0c00883c10b92 0x1f441ca87fb017e 0x161c3e6819d0c12) (w 0x31ca008c7e10112 0x20c44d40bf81c6 0x2fc2c385cf107e 0x2fe04485350022)))) (q (q (q (w 0x137c60583f318d9 0x161c05f86db15be 0x2fe00885350112 0x2794348892104e1) (w 0x9543e58325113e 0xbb409b82dd0606 0x31cc2e7824d0106 0x3f63e187e10a6a)) (q (w 0x8f40518be10f61 0x13a428184e318c6 0x1f2412b85351832 0x2e420bdc53b0f86) (w 0xba419c88ab1262 0x5ec2ab879f0e0a 0x77c2e7883f0faa 0x5ee3e487c30a6a))) (q (q (w 0xf3419485ad1761 0x17fc12381d3045a 0x2d405c8037001a 0x28c1f983f7004e) (w 0x1b6c55b8adf09be 0x3f43e4825702f6 0x22400880bf0f86 0x2342008c7e10a6a)) (q (w 0x1d9c3ae8829042a 0x21f43c784390212 0x16cc1ca88bb169a 0x2fe3ec85f10fc2) (w 0x940bc8a970649 0x5c1f5827881fb 0x30400687e30c06 0xfbc62184df0952))))))) (q (q (q (q (q (q (w 0x106407e86db156e 0x26743d8865d0652 0x3f62f887e10a6a 0x1f2c1558aff16b5) (w 0x16cc07e87c9169e 0x233a07ec5f10fc2 0xbec3be86750ed6 0x16cc52488190b32)) (q (w 0x1a2c3f383c082f7 0x1a6c372817a83a7 0x10e410a8109005e 0x1ec40bf88d10cba) (w 0x1f3415c899d0ee6 0x5ee3ec81d30be2 0x197421c8b7b07c9 0x1dfc41c817f0b2e))) (q (q (w 0x1e943d3879f11f2 0x295c58e8393071a 0x3f43e1817b0f92 0x16cc2f880bf0fa2) (w 0x1f343f080110fb2 0x460448587097a 0xaac335831306d9 0xbac63140bf84a2)) (q (w 0x5ee0b387d681fb 0x1f34258892d0fa9 0x259a116c0e30b0e 0x2d0c47987cb028a) (w 0x1ec438d884b091a 0x1eec3ea876504ba 0x161c3e684b50962 0x1f843e8822d0f92)))) (q (q (q (w 0x19ec1d78380845b 0x271c1f4871b04b6 0x59c33a86930e66 0x209c62483c11556) (w 0x8f61ca87691096 0xc940c4862116c5 0x12d43dd846d0a8a 0x16843e887cd0652)) (q (w 0x17843cd87d10f9a 0x8f43d8865b0cbe 0x1f443bb822d0f86 0x161c25e87cd0fc2) (w 0x8b62c780110112 0xb44513885f0105 0x1b6c62f8157004e 0x9e648183a8847b))) (q (q (w 0x262211ec0e30479 0x1284041891514aa 0x2242c3850d05a3 0x1b6c16842ed845a) (w 0x2ec28c84e485a3 0x2f32181c3f90f2e 0x15dc2a8816310da 0xfdc01085ad18e6)) (q (w 0x75c41087990b4a 0x184c06083cc8703 0x1dac13c43c99872 0xbb43e487650f66) (w 0x295213cc011045a 0x173c4c483f90db6 0x6262ed8189001a 0x6240618a4d05a1))))) (q (q (q (q (w 0x196c32f85e10652 0x8b400880890b0e 0x93416e813685a3 0x13a436d86430b9e) (w 0x1f0c2d687f085db 0x91c11e87cb17fa 0xdc1f98479101e 0x30c5608acf10a2)) (q (w 0x9e42c38381001a 0x1dac481830305da 0x1ec442587b311f2 0x22411687e105a2) (w 0xdc08f8a908187 0xbb406185fd0bfe 0x23e43b589030606 0xb443d8884b0f66))) (q (q (w 0x30e044822d0fc2 0x11b400683c90311 0x1dac48183030186 0x8b416887b311f2) (w 0x5e4485885c8187 0x23e442587971832 0x20c3b287b30f62 0x2d0c2e7824d0f96)) (q (w 0x13a436d85150a32 0x233c07e41898f92 0x70a07ec7691096 0x2c424480290006) (w 0x2f6c5c886c5008a 0x412001c6b904ae 0x9c4c4800d039a 0x1cc617879707e6)))) (q (q (q (w 0xc3e184a917f6 0x285434b867f0dca 0x3f448188cf05d6 0x1dac47c884b0e0e) (w 0x6243b287b30f62 0x8b4245858f097a 0x1f3400887e10eee 0x9e43ea80890b0e)) (q (w 0x1f82001c0c30f92 0x12f400880030e22 0x30c41878af68007 0x12a41f986190c06) (w 0x137c32a8adf0c9a 0x172c041851709c6 0x1c6c4f585788023 0x14442d040c38ed2))) (q (q (w 0x44082c7d101fb 0x6262c387cd0a6a 0x3405c8119004d 0x186461883cd006e) (w 0x137c1f983f715da 0x2240c48adf09c6 0x46600185350b96 0x62640384d71839)) (q (w 0x1f342588c650fa9 0x161c00180110fa2 0x6245e340118112 0x189c32641c38b96) (w 0x20c0c481c3189a 0x145c08241898b96 0x1f243a6870e820b 0x15142d041c38312)))))) (q (q (q (q (q (w 0x2ae43138c4c845b 0x8f62e5808318ce 0x343dd80471651 0x9c3cb8a0313be) (w 0x199407780a30faa 0x12a4197835d0c32 0x19543e589410c9a 0x1f0c11687d1109a)) (q (w 0x23e43838689047a 0x70c3d987b10f72 0x440c487c9020a 0x172c04181190f9a) (w 0x4600180890b0e 0x2aea082ca490811 0x282426f41198cca 0x145c6138aba8313))) (q (q (w 0x1f4407e87cc8387 0x168408c800281fb 0xc07e87cd0fa2 0x194a08cc0890b0e) (w 0x5fc2d683b113f2 0x23e438380c30aea 0x304c3d987b10ed6 0x199451887c304ae)) (q (w 0x1f343e883950fb2 0x1f4408c87c90b42 0xc00880fd0f9a 0x1f4411680890b0e) (w 0x30e04485870f9a 0x145c04485870311 0x1282044c0030186 0x145c04481c31856)))) (q (q (q (w 0xe00180110186 0x4615581790355 0x1c6a044c00700ed 0x30e3b486f1092a) (w 0x158a07ec7790ecd 0x200a08cc2490bfe 0x95c3c6418983ee 0x8b611182d48387)) (q (w 0x270411ec0c30ee5 0x91e12a816d052e 0xb6213cc11f13ad 0x173430e42d1839e) (w 0xc0e01f805e85db 0x2fba1c0c9390c99 0x25a40d543c98006 0xfa60ca8bac879b))) (q (q (w 0x1f8c5658bb514b9 0xfbe0bc802687d7 0x2e414181750019 0x319c2e987f70c06) (w 0x2ea463883f314b6 0x11462a2851109c6 0x44a233cb6f1571 0xabc28d880714b6)) (q (w 0x11e62388c4c88db 0x144455c8a5b0c92 0x1b40a0877a892b 0x125432a44d7855e) (w 0x125628887f70106 0x88c2a38549006d 0x8418881571562 0x66a111c5110046))))) (q (q (q (q (w 0x92c008824302e6 0xc5c403864702f2 0x1b44aa424388ce 0x4c12186550fee) (w 0x201a121c2ab062e 0xc4615583170226 0x55e05d86f302ad 0x19c61783f90019)) (q (w 0x17443fb85d302ae 0x5d444b83170caa 0x135c24a40678556 0xf220abc4670ce2) (w 0x11b6001858b08da 0x1094414819907a5 0x15dc013876708e2 0x247c13e816302f2))) (q (q (w 0xabc32886550ce2 0x1f743ec85af0026 0x23e43c489528333 0x249c3d987b50ed6) (w 0x11b40cc830d0f92 0x1f2c0ab87d90b5e 0xabc3ee85e70792 0xc2c4858b0026)) (q (w 0x20e44668c4682af 0x15dc01387670836 0x9f42d6816302f2 0xc4432a8199923e) (w 0xabc0ab83170486 0xc1e485890b16 0x1dac481845082af 0x88c3e489270f66)))) (q (q (q (w 0x162c2338671092a 0x1f742f383c90b12 0x1f52111c7cb0006 0x11463e882438966) (w 0x5c453b87350da5 0x182c2058a89085e 0x15dc0bf88f70b2e 0x16ec3c486890aea)) (q (w 0x1ed43dc876b11f2 0xa7454d87b30f62 0x16bc3e585e7064a 0x67425e82230fb2) (w 0xc3ee82670b16 0x9f20abc1570f76 0x664155831700ce 0xc5c15583110caa))) (q (q (w 0xf24001858b02ae 0x15fc48e860a80cf 0x1d9c3b488290f0a 0x1f1a0abc5e70aee) (w 0x1c320bfc7f31122 0x114c0ccc5e71206 0xeac07342238c16 0x144432a40e790e6)) (q (w 0x75416c43118792 0x2ac42a38549006e 0x1e24111440b8176 0x1ecc3da876b11f2) (w 0x102c3e489270447 0xc442d687f70ba6 0x162c00983c90a22 0xc3ee85e70b12)))))))))) (w 0x102e32783c88623 0x102c3fb851d0ca1 0x1f2c1e483110ce2 0x3118006))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16175145179),(2,224854557343762),(8,58337349310489194053025928),(15,224855228514332),(23,222656339492894),(29,123157383282747),(35,106663500767381),(37,56221839734562193939816584),(44,1072083882451229714027357880345),(50,959373384130699413),(51,15638159541),(52,7859231816388424515733),(58,810737553594581141),(65,129758010237125),(68,954852741670437013),(71,14130498728526183047193),(95,72846082585455016682102953),(97,15384967394231975297060),(98,22971509232241996432949276),(112,208915598417965),(113,8892389092256921264297),(115,108207162881254807664279665),(118,105565599031354),(125,106389051217826614904086559),(126,2974053),(127,1270064574820999191),(130,492783704000775463913650723540852478935079),(131,1720545485716340767),(133,130869688240410236721250326),(137,846777897163530409),(140,633898146565729629324275212449),(153,23576414872910430543773720),(154,29017097570010325697396760),(155,4787230564476105156161846608502953),(164,1153060609002479789),(165,122059415421078),(171,7416473897932579242020),(172,15679957665726782013475),(176,533621239635716111398738916394992837074990),(180,8191340770308690239662),(181,2804202359321729925138),(185,71335294173751263377039523),(189,52178243255081260602010120081843200026),(191,210019607330926),(193,16108044399),(196,1071985916615434396),(197,24025358377),(203,7121258451955640090760),(204,886472671123447119854066270321),(211,1135030266232471725),(225,227054654545973),(227,33852800929542432855785502),(232,77380144655277889911382176),(233,68726657818669),(236,8707921659766498492578),(238,633893310345870262656795377840),(243,29017651170518961221894172),(245,1139541563380416668),(246,1657386792661942317),(249,8781713157804248031390),(252,1067459227311104173),(253,9298010295745849467036),(261,210014304608303),(267,869298094323507353),(269,15704006697),(271,12483723315),(273,948332498102173045306415759468),(278,846779546028302490),(280,34155032438498081972142108),(283,131953879056552),(286,13245145081681667309604),(288,1711436584051974189),(289,15033081881),(291,58829576773673),(297,1711436583582261277),(315,93091900048575592447320089),(316,9445737374571684036767),(322,6936804533563641110676),(326,37782916796561984915439641),(336,105556941905961),(345,7859177769894965215396),(358,918837140468826260),(359,77378373754336014912389295),(360,1058449279075852442),(363,7527140881267734954138),(365,102815746965567),(370,229254281846834),(373,208915598368813),(374,8892389109850718036131),(375,792374714829109685930913316909),(382,22971952030670855738851356),(383,9298154414233064259749),(385,10182981076687983411221),(389,112162871140533),(392,8671019173766076268697),(393,112163139592373),(402,1572927),(413,210014304690223),(419,76473450493255290950525101),(420,9445872488058130366619),(424,1067456477927940244),(430,11584848046354197815322),(444,1024113),(445,1459212463790161989),(448,9445872508950931808405),(466,131957099577412),(468,123709756711108),(480,208915598319661),(484,16913342683),(485,94905288791508336031121434),(486,55617229322867031479206024),(490,8560212598639050645640),(500,58337459986447837324140680),(501,117110941851801),(503,918833841128644764),(516,896368328881499156793367478314),(517,1153051262617084092),(518,231452701007907),(521,128452353245149422426865732),(524,9298158932676165722259),(536,1657386792527847503),(537,25636249679),(541,103915929772194),(544,77380107905922523895234720),(546,119860459299015),(549,1044957722989633672),(552,15034122265),(572,584378731236627594714002563268),(573,123709756711060),(580,14757800629119163580434),(619,8301940156211544694937),(620,596758433086051435240213528740),(622,1085480772847411358),(624,131406606360750),(638,1769967986112372780),(640,3137851),(644,8670965130571285889173),(645,139103322153108),(665,563003285439881257),(684,59379131383858),(691,596758434229893701691321483425),(720,15033081929),(725,1071985917487964335),(732,940872212884411088938564173854),(733,3416427),(748,138554573168874),(749,1071985916682657955),(768,1062978717293699247),(769,112161730027669),(786,8892398120349648781472),(788,15034122440),(793,9445818464106941358256),(796,28991701042),(825,213859441066002),(826,213310356422684),(827,216058464321554),(828,22971951976621062603735068),(829,218257487577106),(830,222655534088210),(831,220457182003228),(832,224855362748446),(833,4612194985665668808784),(834,7181418534),(835,23958765630),(836,3547457),(837,195720250826797),(839,1396149973103845398),(840,3449141),(841,217708402933788),(842,220457316237342),(843,222656205258780),(844,1062180362358285082164988190740),(845,213860246470686),(846,15532428756830967447588),(847,217708537167902),(848,15237235807957752774691),(849,15975105570906134839331),(850,72844901930781155104465056),(851,2285845),(852,3252501),(855,3252503),(857,3186971),(859,32039412254177979615510556),(861,15532383713137105600547),(862,15384809760547429187619),(863,15532527845919515246659),(864,14056855885013754445856),(865,28454830130),(866,28253503538),(867,3137883),(868,3547451),(869,3383643),(871,3219749),(872,3252517),(874,3350821),(876,3481897),(878,3186987),(879,3219755),(881,3285291),(888,3416373),(890,3984766966688788135977),(891,3547445),(892,9335137999664885350570),(894,3449143),(896,3547447),(898,3383611),(899,3416379),(901,3416411),(908,14130498728526183071776),(909,27985068082),(910,3219787),(911,3252569),(913,77379554481075716596400280),(914,3252549),(916,3187015),(918,3252551),(922,3318091),(924,1071985918628880557),(926,1400655222199984169),(931,7084364968206871494804),(932,3449173),(935,37782916625420250870333460),(936,1342130966160039973),(938,15034024088),(939,25569247294),(941,25703596073),(942,3542202753600092225566),(945,3514721),(946,25636356155),(948,3416421),(949,3449189),(950,60480387858500),(952,4169446090902021226537),(954,24092983358),(955,6308880457),(956,3383659),(957,7416419872882147139732),(959,3481963),(960,77379554359467530467483801),(964,3481969),(965,210019607330910),(966,27716632626),(967,195721459228740),(968,14130485216627722174506),(969,1630365194763722826),(970,106389051217826614904102937),(972,8892402629444485013660),(974,131403384914083),(976,1711436584052023349),(977,959372835851509917),(982,3137905),(983,123159933067357),(991,105565196886077),(992,626468994619286449688080244892),(994,1917039),(1003,6369414459848786694579663816376346),(1005,131957436039327),(1007,9298212961027615596612),(1009,117111143178393),(1010,990909029634605204),(1011,3121509),(1012,196271215050844),(1013,215509513912350),(1014,2877989338365145890834),(1015,351317057436106770),(1016,1711436585125814325),(1017,25636487227),(1018,869299194237984922),(1019,139104127639708),(1020,2804202360970796040210),(1022,196820165550118),(1023,216059135492124),(1024,2878034374362090684444),(1025,1071985916615409820),(1026,1139541013624758459),(1027,139103053766828),(1028,1396149973103820841),(1029,3481957),(1030,486438793239887922),(1031,113262651236539),(1032,8117553784117240520858),(1033,3481959),(1034,495430047629721638),(1035,1153060607929073883),(1036,563010433741979690),(1037,4612181473215237333045),(1038,1630371791967707210),(1039,1630365194897940522),(1041,1342104578082299938),(1042,486438793239928882),(1043,195718774595620),(1044,3383655),(1045,4612100382032457539620),(1046,17614096474918247351157474233877225490),(1047,1153060608667033781),(1048,1153045213624926367),(1049,58830180991026),(1050,4612122917623183138869),(1051,196819963994185),(1052,3383679),(1053,2509009424744045682708),(1054,139101912703165),(1056,1058467972921188506),(1057,77380144655277889508679840),(1058,1720428390076915771),(1059,60478642864169),(1060,25636511803),(1061,3416445),(1062,139104395894977),(1063,120960574922947),(1064,129207314800794),(1065,20737310770),(1066,1711436584052072507),(1067,508966138702184496),(1068,1139515171880214682),(1069,77380144655278989221634208),(1072,96717644530287598717304857),(1073,25636233278),(1074,122608432963758),(1075,120960574922953),(1076,508967238280806459),(1077,9335137974922652352688),(1078,113262516822174),(1079,4058720597063177469984),(1080,24025899046),(1081,24025899078),(1082,1387139475112747028),(1083,139104396091548),(1085,37782326334113491792052260),(1087,25636356175),(1088,1153060607593291957),(1089,37781957408240866123202586),(1090,869297544769216676),(1091,77380144655278989020307616),(1092,1711436585461309493),(1093,25636356161),(1094,563010432735387707),(1095,563010433809350718),(1097,70124486727690471777525896),(1098,1153054010859290831),(1099,1139516820946329748),(1100,8301904120816382165128),(1102,1765453939715137602),(1103,12885368885),(1104,1153060607593291933),(1105,139104395944129),(1106,121510263562434),(1107,1067481769648562348),(1108,1139534415682609309),(1110,1139543212782493909),(1111,1153060609002741948),(1112,14228742341),(1113,32342123319906909152313362),(1114,32342123319915156160659483),(1115,856686849419560108617013616683),(1116,64080005230593712703373458),(1118,1711436584052072501),(1119,208915598762076),(1120,28253708329),(1122,208915598762044),(1123,195720251088973),(1124,1711436585126076501),(1125,1711436585058926652),(1127,195721458982985),(1128,24025849894),(1129,13577366650332568428592),(1130,13577312605488510935113),(1131,3023205),(1132,1396151622572638230),(1134,28253716516),(1135,25569361956),(1136,24025849926),(1137,1603343596932210761),(1138,25703579684),(1139,1139532766214004938),(1140,210014305083486),(1141,24026931399),(1142,13577312605488510672937),(1143,210014305083454),(1144,195717633581097),(1146,11585393046780497068058),(1147,24025874467),(1148,3449191),(1150,3137847),(1151,423374102859235366),(1152,24025874473),(1154,14967070894),(1155,195720317935657),(1156,15385543854984278720548),(1158,1387144423384981540),(1159,196820165550150),(1160,4543806986609470246422481086881928),(1161,1396149973305196582),(1162,13624737989),(1163,563010433742258268),(1164,563010433809367132),(1165,210564866080828),(1167,131957302050973),(1169,51681006387222),(1170,1603343596931948585),(1171,210014103412795),(1172,508965588275281993),(1173,62128715874354),(1175,58337681405927365620793497),(1177,1657393389933281360),(1178,23892107372),(1179,11363464597822077575204),(1181,128656686538949),(1182,170428664864809),(1183,7822248249101095469207),(1184,923343489412317364),(1185,139103322218668),(1186,139103053717676),(1187,172627352576026),(1188,4612194985665668710460),(1189,4612194985665668546608),(1190,72846562326919315621159088),(1191,1058459725174702275),(1192,1013427025690730649),(1195,25637412974),(1196,1058450378654703779),(1197,25636462686),(1198,210013902348379),(1200,210564866211900),(1201,1711436585126076507),(1202,7416419872882147139734),(1203,72846082535912671397879968),(1205,116560313409685),(1206,1153060608667033787),(1207,111064164892867),(1208,1396146674166276143),(1209,11363613216609780801565),(1210,93091900048575593386844185),(1211,210013230948383),(1212,25636380703),(1213,1139539913106489500),(1214,93090424367598141247471652),(1215,1711436584051974173),(1216,1711436584387518493),(1217,1067481766225600674),(1218,1071986469458534605),(1219,1139539911093215405),(1220,132507057873052),(1221,77380144799411771899748512),(1222,9445818463007429746864),(1223,77378373745326615895974041),(1224,1153060609002922172),(1225,1153054010859184288),(1226,4169450608246349348905),(1227,9445746396615688069273),(1228,7637875394953573073032),(1229,986394983572717723),(1231,96717644530288698296016921),(1232,22971951954095916701679640),(1233,25703366706),(1234,51682549915698),(1235,1966191),(1236,1139541013624791229),(1237,139103993340097),(1238,229253677801525),(1239,1153060608600088769),(1240,25390246315180194898550802),(1241,27505866598602031528951835),(1242,1153060607123529834),(1243,2878034383708946268188),(1244,170428262187030),(1245,3137857),(1246,181974275031068),(1247,27506124907062259125338139),(1248,24025849897),(1249,15385543854984278720553),(1250,218259165700130),(1251,213860716535842),(1252,210014305083451),(1253,120960574529689),(1254,128657827389637),(1255,1153060608599883932),(1256,14765694997),(1257,1657386792662081613),(1258,96718677692073663307120665),(1260,93090424349583742737989661),(1261,11363577187812761837597),(1262,96717644530287048760139807),(1264,231452902449202),(1266,15495828007607733780533),(1267,216059739791394),(1268,14294949909),(1270,508965587268452402),(1271,11363577187812560371741),(1272,1801489334609272867),(1273,196271215050812),(1274,563009331411722281),(1275,195721458720809),(1276,215509514051643),(1277,14227873817),(1278,98966449619093),(1279,14056689230934203318292),(1280,104575662488404121520398365),(1281,11806353092076055732249),(1282,1400688209763508283),(1283,15532428756830967447572),(1284,120960574906568),(1285,196819963682851),(1286,129758144315567),(1287,25703620678),(1288,1711436585461260333),(1289,14315177848892333588552),(1290,1711436584387567645),(1291,96718677692073663306997785),(1292,27716886587),(1293,1062978718233223331),(1294,8744810636617775857818),(1295,1153060607929049248),(1296,1153060607929000124),(1297,1139534415615500477),(1298,25636511838),(1300,62129588387908),(1301,9445746397716005003417),(1302,3121467),(1303,14056842373115293614154),(1305,77380144857966262831554733),(1306,12765570287955625025562),(1307,8892344074404200194208),(1308,14765695045),(1309,25636331599),(1310,11363464596172608577555),(1311,1765463286167887918),(1312,1765463285496799278),(1313,28254748871),(1314,869297544567750809),(1315,1468216364308684869),(1316,1342104577746755623),(1318,104466155413658),(1319,1067456478330593434),(1320,20871528498),(1321,25569361988),(1324,3025558794503497072662),(1325,139101912670389),(1326,959372836119945369),(1327,195720317935661),(1328,128107333427397),(1329,25569148978),(1330,3136257265096450080786),(1331,230905831325756),(1332,25692736060538478311809058),(1333,1004406083547381919),(1334,1396151622371262502),(1335,122609372487854),(1336,1139534415548391612),(1337,869299194237984938),(1338,1139516821349032106),(1339,12175256455500821782597),(1340,945890769034245193624141389906),(1341,1396146674166128665),(1342,213862461562910),(1343,14093744867360509378590),(1344,96718677547956825762471984),(1345,131404525985950),(1346,196819964125263),(1347,8228184716111026249864),(1348,11806208975238511042597),(1349,13577312605487772540976),(1350,1711436583985127484),(1351,1139513522209980564),(1353,27985092627),(1354,3121473),(1356,195717969240100),(1357,25636462654),(1358,210012828319775),(1359,3984766968338256928809),(1360,1067456478129332397),(1361,102266259726501),(1362,1139543212715417813),(1364,130305551278274),(1366,1396151622773940262),(1367,8892344074403931758752),(1368,8670969634721742938284),(1369,76473450484245892672528553),(1370,9445818456959444811977),(1372,1153060608600146101),(1374,139104395993275),(1375,130306960498860),(1377,210022828949566),(1378,1630365194897940554),(1379,1139515171880214698),(1380,77380144857966264442167465),(1381,120960574726297),(1382,4169459615997507575881),(1384,14056711752231344865312),(1385,1711436585126027349),(1386,14462751801482010001480),(1387,208915598680141),(1388,195721459228708),(1390,96716463925156082222358553),(1392,1711436585125814331),(1393,25636093999),(1394,25636511791),(1395,7708172375834577044036901709504594),(1396,1711436583582310429),(1397,1387141674337476628),(1398,1153060609002922204),(1399,13624737991),(1400,210013231210561),(1401,70124486750212318741995656),(1402,563009333559517249),(1403,102265185853589),(1404,7382482982),(1405,7382507561),(1406,1747458785142210588),(1408,210013029670943),(1409,210013230997535),(1410,11216124833512066236456),(1411,563010432735363132),(1412,878300893853974677),(1413,25638518831),(1414,195720317820963),(1415,120960574890179),(1416,954862087989067925),(1417,959370086870974617),(1418,1071986469458370723),(1419,1139540462862295221),(1420,11476992165),(1421,170428664815654),(1422,1711436585125765173),(1424,959366237774971033),(1425,25636380751),(1426,11363577188362316300313),(1427,1153060607593291963),(1429,131405465313438),(1430,72845197051658138817970329),(1431,70125113957525223174865049),(1432,8560244123836442230920),(1434,131956429430987),(1435,524942193886252037747258876040),(1436,11806479210458210852889),(1437,102265051635863),(1439,563009333223899186),(1441,563001636642365499),(1444,495447641560694834),(1445,495447641560670258),(1446,495455338343505990),(1447,563010433809129531),(1448,1630397080735154283),(1449,10404224894390134603803),(1450,563009333358198849),(1451,170428262039574),(1452,1657439569421647980),(1453,27918188603),(1454,11216124826914795118632),(1456,77380144848943669944123561),(1457,8892344075503913148569),(1458,195718774677540),(1460,13893099706),(1461,7637866384454172639403),(1462,9445872505651323117724),(1465,60479448268838),(1466,123709890928812),(1467,382851603293855774),(1471,132507192090782),(1472,196270409736254),(1473,229252201406490),(1474,210560503734298),(1475,264946674347497482404600463388),(1476,11544002637),(1477,139101912670395),(1478,112163139592379),(1479,65893504672012992762839186),(1480,11585118262331840045098),(1481,1058459173606678686),(1482,9445818463005819003055),(1483,1153060609002799285),(1484,8892398125847408255189),(1485,1153060608667197621),(1486,76473450412163558012264601),(1487,8301904120816382165140),(1488,122059683864726),(1489,123709353722004),(1490,1878069771338784859),(1492,123709823869130),(1495,14056698240332883968026),(1497,9335011869184880877721),(1499,8707921670213134147747),(1500,1053963273782206618),(1501,1153045213423902880),(1502,1135019818724311220),(1504,72846562340426815028764842),(1505,1071985918763180234),(1506,508966138702192719),(1507,1139540462862434491),(1508,3137899),(1509,64080005230591513344573586),(1511,9335133494965008302267),(1512,1630414672921198699),(1513,71333744647247422305935524),(1515,72846562344933714600403120),(1516,1139540462862434497),(1517,11585118262331840045082),(1518,8265100721706625368245),(1519,37782510954681564423069721),(1521,1071986469458403503),(1522,129758144225455),(1525,918840439205175444),(1526,71335294173754012357468323),(1527,2064624),(1528,76473450493255290950525104),(1529,27918057534),(1530,113811936993429),(1531,4612172441275964235802),(1532,846776247090618516),(1535,210013902323774),(1536,110514274582674),(1537,24092958782),(1539,14130476207229041524756),(1540,7583834153),(1542,1080993668713267402),(1543,121508182917277),(1546,8670969634721742938274),(1547,8892344075503443386521),(1548,1711470125062791260),(1549,113262516879511),(1550,1062978718233223341),(1551,15034122392),(1553,122059079508120),(1556,122608030015637),(1559,990912328102264981),(1561,105563922063512),(1562,9445872506202152771771),(1563,123157786034344),(1564,1058450378587398298),(1565,990912328840593594),(1566,1468225710895726663),(1567,1878061525001658410),(1570,12175278980096028401733),(1571,210022828949598),(1572,195721459048525),(1575,9335110969269954240684),(1577,1058458075168858268),(1578,77380144857965713075740845),(1579,195719311499332),(1580,940872212367848200135101497388),(1582,72846488485888830205403332),(1583,8670956115124821647541),(1584,5192893616666457123424463413010607),(1587,1139540462862434485),(1589,196819964010575),(1592,1058466322445795523),(1596,68723839180841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249c3d988f901cd 0x20c23c8b8b0f92 0x21a2073c5110bce 0x5043e4857308a6) (w 0x16b432487f7100a 0x39e2f3851101ce 0x10be5c5851b0c99 0x19f437287511219)) (q (w 0xb0c0228153041e 0x21c4439837f11ea 0x1a4447c86c50e0e 0x95c49387b30f62) (w 0x179c3e187c9065e 0xdfc402842e86ff 0xc4416e80e70ce2 0x16242c787dd0f96))) (q (q (w 0x39e03383c90006 0x2a6a188c8f911a1 0x162c0098223064a 0x1f642d781830b12) (w 0x39e00187dd01ce 0x119e3348145143d 0x139427188b1150d 0x1bc072885108fa)) (q (w 0x11b609f80a1013e 0x13946178b3b0139 0xc1c41e831b07e6 0x1fdc28e846c892b) (w 0x283c3f9446d8ba2 0x214423e83d30756 0x1f24042809d12d6 0x92c0b98137001a)))) (q (q (q (w 0x145c28d8807107a 0x1f742f382b10026 0x125432a413798e2 0x4c0338083026e) (w 0xf2407384670562 0x11b400185890b16 0x39c23382b10026 0xc2c585890792)) (q (w 0x8840af819a826f 0x58c10181ab02e7 0x20c2d7801302ae 0x1dac49a81aa82af) (w 0x20f412581568443 0x39c158851b100e 0x1f642c585890792 0x55e00187dd026e))) (q (q (w 0x2b141e98a430ef9 0x14d426f83dd166a 0x119c009822312b6 0x162c2c483c901ce) (w 0x4dc3ec85af0bce 0x55c04180030fba 0x614117822082af 0x311c34288570f66)) (q (w 0x92c1b642218b5e 0x662236c8070c8e 0x2b143be876b11f2 0x11b426f83dd166a) (w 0x1fcc19487c9060e 0x14d40ab82231536 0x4dc3ec85af0442 0xac423387dd0bce))))) (q (q (q (q (w 0x16242c5801301ce 0x168a073c3c90006 0x4de59a847d0886 0x11ec1d489fd1771) (w 0x66639483b482af 0xb745c5837f0f95 0x11e42c786551356 0x1f7403385890106)) (q (w 0x8861e485110006 0x1f243e582df06fd 0x1f0c2a28c4f1152 0x8843fb85d30b1e) (w 0xc3ee80670792 0xb74217837e8443 0xf2433887cb0816 0x163c00187dd00ce))) (q (q (w 0x884228437f8442 0x30ba205c0e70f76 0x12a45e78bd907e6 0x20c1bf840b0a2e) (w 0xdfe11083c90006 0x138a205c8050ca1 0xf3c4fe822312ae 0x1f442f384a1094a)) (q (w 0x1fdc28e84b30447 0x8843ea837f0b5a 0x1eec03383c90b12 0x88600187dd01ce) (w 0x51c3c28b590ad5 0x138c56280c10b76 0x16bc5d4854507ba 0xdfc05d84e286ff)))) (q (q (q (w 0x14443ec85e70a8a 0xb7c6038926879f 0xa8c1e787c904ae 0x1f4402d85e70f96) (w 0x28fa1e7c7bb0752 0x197430581670cee 0x15dc241833b0cb6 0x1b144f087b50f0a)) (q (w 0x1df43bf85bb0ed6 0x1f241ee8257158a 0x20f418384710852 0x1f441e786690cae) (w 0x16bc2f385110752 0x145c4fd433b8fb2 0x90c25087d08753 0x20c19d87d50752))) (q (q (w 0x19c3e183c90b12 0x1f7411080e70f76 0x2f2449340838006 0xdfc1ee87c9158a) (w 0x2a6a19dc7cb1752 0x179c19d437f8e32 0x20c48f87dd0fb2 0xf2428880030442)) (q (w 0x14d440b408381ce 0xcee1e480830cd2 0x10b453b87350dd9 0x1a2c562860b0472) (w 0x8243b585bb0f12 0xe5c3d987b10f6a 0xe94342895b10ae 0x1f44041834f0676)))))) (q (q (q (q (q (w 0x1f0c2c5819d097a 0x1f642d785e700ce 0x55c00187dd0442 0x39c03383c90a22) (w 0xea43ea40838442 0x55c121822282af 0x8843ec85af0106 0x19c07387dd0f76)) (q (w 0xe1e480030b12 0x17ac2c082090c19 0x32033c8130f12 0x50c2b74083810a) (w 0x55e21284a081cf 0x2f0a104c24b06d5 0xaac5f5422187e6 0x44408d809e8447))) (q (q (w 0x200c0fb83228677 0xe961ee87928647 0x20b21d4c40f18ad 0xd4c1aa820701f2) (w 0x2b841958bae8793 0xb121e7c25d05c6 0xa5c3e1440f8e12 0x22e004808a8853)) (q (w 0x1a0a147c8fd051d 0xcc3ed442f8b7a 0x119e113819a88a3 0xf22236c0a31705) (w 0x16bc4ca447982ce 0x12562d788ec88f7 0x23a2a1c9bb1405 0x39403b456385be)))) (q (q (q (w 0xb411d40778092 0x281c4f2458b88ca 0x184e36289e48ba7 0x186612e8a511279) (w 0x18765068aa30b51 0x187e42a8a9513a9 0x70e13881c30ddd 0x1772310c5af1599)) (q (w 0x14041ae441b8836 0x1982280c32f124e 0x1602311c3350bf6 0x2cba0c7c5eb031e) (w 0x80455f46278562 0x194e2038a768c93 0x311233ec03516d5 0x95c1e5468d880e))) (q (q (w 0xd1e2eb83468797 0x272a008c24b0021 0x95c3a746b58a32 0x136601284d88da7) (w 0x12a08cc5650231 0xd0c167404b822a 0x5244a18b96859f 0xabc5d941498cca)) (q (w 0x85e18a82168acb 0x297a18ac5f70b71 0x1dfc36145b98b82 0x1bce210847c8db7) (w 0x6d40d8821d0335 0x87612e89a48363 0x95419982950c25 0xca42f085da8c27))))) (q (q (q (q (w 0x5a22edc65f0cb6 0x884013416987f2 0x17fc0ea8bc08443 0xb64176830a8e1b) (w 0x2f042fe80370182 0x19ea176c1d70e1a 0x27fc321470d84c2 0x1a3e14a868e8e1f)) (q (w 0x9c2388cc0311c1 0x107423e47198922 0x16aa20ec3d907ae 0x11f61fc89050bfe) (w 0x5a2116c22d05b1 0x320b4c0310066 0x5a406084191872 0x16ae12a8b248833))) (q (q (w 0x197a0c0c1ff0301 0x9544d145ff92c2 0x1cc62f08b068e53 0x1cce2cb8bc90cb9) (w 0xb623a6c5e50b5e 0x173c2d2474f8396 0x2c6416c4759839e 0x1e6e48d865a8f2f)) (q (w 0x182a3e3c6fd0d1d 0x1f6e230892511ae 0xb3418481f505b1 0x200e09783548ff7) (w 0x16ce3ec85b30fc1 0xdca403c139125d 0xb120fdc36f03f6 0x118449948178c6e)))) (q (q (q (w 0x20b615889649043 0xd4241fc89f0f85 0x1f7c3f043518c92 0x21761ca87cc8fbf) (w 0x183242fc1930b01 0x76a11ac2350b62 0x56c0cd41db83ea 0x17ac42f415b8c4e)) (q (w 0x2c40a782c88b63 0x1b8439b81048593 0x3e40668134820b 0x4d614e87ba81f3) (w 0x1d1214ec85d0fa1 0x118e23181710daa 0x12ba2f5c5e51589 0x1b4c3e140998132))) (q (q (w 0x1bf44f246d38f92 0x1d162928a5a8dab 0x1c6c34989c503cd 0x23141d4826905f6) (w 0x59c345884b117e 0x10720f3c76915b2 0xd41148633095a 0xda404e80130336)) (q (w 0x9fc1118013028a 0xac414081a502ea 0x1dea0d2c2b10ef6 0x9fc0d281b306ca) (w 0x9a0d2c2b10026 0xdaa111c313050a 0xc412281b310da 0x66c0d94365806a))))))) (q (q (q (q (q (q (w 0xc4c013824b06ca 0x2cc21b2c0470736 0x5d444980370772 0xedc1eb441d8016) (w 0x25c20e804706ca 0xac4009807100da 0x2f2a023c087034a 0x2fba0d2c175062e)) (q (w 0x12b602383658b0e 0x1f62319c011004d 0xffa42fc7dd0ffa 0x29841c48415087e) (w 0xffe09f877a8713 0x266221fc2b100da 0x75c013800d0736 0xee418082d9039e))) (q (q (w 0x25ba43cc037069a 0x9c006839b07e2 0x89c0d5801102ea 0xac40098879048a) (w 0x11c001843f018e 0xf4a113c087010a 0xdac1cd82270712 0x25c0bc81a9004e)) (q (w 0x341db889704fa 0x10fc2568317034a 0x11c00183eb010a 0x1952023c2b10026) (w 0x161c23486f3083e 0x6a61cd83d707a6 0xedc0d488b9004d 0x226418b81a5001a)))) (q (q (q (w 0x2740318071087e 0x69602380130562 0xc0d883d507dd 0x320d4c00b0aa6) (w 0x11c04e822780c6 0xda122c0130562 0x9121c4c17507d2 0xe2444c843f0352)) (q (w 0xac4023882d0272 0x18c1c48c010026 0x4e400982b1013a 0x112a0d4c047105a) (w 0x69400981a906ca 0x6940238ba0834b 0xe2460084ae8353 0x18c09c81a50352))) (q (q (w 0xac4009809d105a 0x56c0d94047808e 0x2e6a031c2b10026 0xbcc2e9415b8c92) (w 0x19341878942834b 0x152c5d041a98c9e 0x7a40cf80c48367 0x9162bb860d161a)) (q (w 0xd961d783b10fd9 0x9a1c4c5bf15f9 0x1f1c3d941138226 0x244a1cdc88b0666) (w 0xce407643d58672 0xb4c08b8a8281db 0x3a43cb43d785b2 0x107e41c8af087d3))))) (q (q (q (q (w 0x165a21fc8dd14cd 0x32225c3e10be6 0xabc0438085083a 0x199c4c840858026) (w 0x840e781ea883b 0x12b623b83d288d3 0xccc14a82550349 0x174e2908aec8b7f)) (q (w 0x17ce12885871299 0xf6623b858707b1 0x21fc2fc84390b09 0x161618e864e8873) (w 0x1bce41c86cb14f1 0x1f1e1868b8f158d 0x1f5a43cc0350695 0x21f636f8677015a))) (q (q (w 0x197a42dc2b110b5 0x26c210cc65b0432 0x443a826f01b6 0xedc04240db82ce) (w 0x21d623f8b3e810b 0xf62448c0710a15 0x1e6c3f043d98026 0x2e341a283708f37)) (q (w 0x226e21284a89133 0xaac3d183130225 0x109421384a09153 0x1f4425a87cc9157) (w 0xd1416944b58f76 0x1cc29184a49173 0x1f2c44687c89177 0x19ac073488d8fc2)))) (q (q (q (w 0x13bc517896281cf 0x23360eb82d89187 0x9a46bcb8d05a9 0x236e16a81f901d2) (w 0x193a476c5371231 0x45c1a548f3923e 0x31208bc2d905a6 0x91247dc15504aa)) (q (w 0x15e2122c5b90b82 0x13dc1228a6511f6 0x208a2e0c15509e6 0x16bc42b881f116e) (w 0x19ec370873707ce 0x28d42668043086a 0x5543d8870b0b76 0x179c43986c50cb6))) (q (q (w 0xe5c47c847f10e2 0x1ca444541558722 0x169422485a887cf 0x974528891291f7) (w 0x19dc1c787fe9207 0x21e601988789217 0x17a62f48c6b0c15 0x133a48cc07704fd)) (q (w 0xc7c47946c78d8e 0x246e334865691e7 0x1794434491d862e 0x21dc4a1891c90d3) (w 0xc5c1ba8217049e 0x24860a28667055a 0x236e213864911b5 0x109c0ff89890bbd)))))) (q (q (q (q (q (w 0x51433583748bbf 0x24be46e8786925b 0x1cd401785410d19 0x10de21b81c10dca) (w 0xb6402480e50f8d 0x2ffa072c30d151e 0x13400647358672 0x14841c0850a809b)) (q (w 0xcac4814381915e 0x24c61f08b86915f 0x20d249ac22b006d 0x9ec19048358672) (w 0x280249cc0ef03fa 0x7c4118539090e 0x1c9c36e869b0ce6 0xbcc34e401f8e42))) (q (q (w 0x14e60b682f393ca 0x273a34ec31f04fd 0x1932390c6510a56 0x1c841878805128a) (w 0xa6c12a85388e4f 0x1b5636a8aac8a73 0x71a402c0ab1001 0x684083818b0872)) (q (w 0x1b5c37d87730f62 0xa5c4e141a1831a 0x13bc47641c784aa 0x1ac0fa87c68873) (w 0x1b5e07889450a2e 0x110205cc0b90019 0x1eb446a44418286 0x1e00380c68f5b)))) (q (q (q (w 0x1e2063c009018d 0x12400640098012 0x186030800c8093 0x3203cc0bd0019) (w 0x1ac00640b7816e 0x1ae14a86d4801b 0x2e4200ec01d0489 0x42447a40bd945a)) (q (w 0x59c48542458206 0xdc214ac5770aea 0x50c2278279126a 0x175c43b88a701ce) (w 0x161c2f986350b96 0x1a6a13cc25108ee 0x2ae2106c43d041a 0x216a0adc72102b6))) (q (q (w 0x2c0236ac1450cd6 0x17e441b47218a82 0x208e0b385788f8f 0x2a122e9c6650ba5) (w 0x15f241bc87f0bf2 0x216e33a838902de 0x1c6a453c24d16c1 0x93c5ba48ed84be)) (q (w 0x152c2a680369217 0x95442985aa926b 0x25365ba8a2a90a7 0x25fa4a9ca3316e9) (w 0x11dc5b0495589f6 0x1bea4afc66b04a2 0x71c3b94961838e 0x25965688642838f))))) (q (q (q (q (w 0x4ec0ba8893006d 0x21404e809f044e 0x2161db83b90026 0x4ee1ad822f0c61) (w 0xc521adc63b0b65 0xc563d287b312f2 0x209205ec0bd0f41 0x4f401b47a184aa)) (q (w 0x25a61158c1a9127 0x2042120c4ef0481 0x111c01b48118182 0x204411684e309ca) (w 0x20461ca8574888f 0x21124b7c06f0945 0x89c02645438a86 0x1e763ce860492ff))) (q (q (w 0x16942d4844907f5 0x181630086048893 0x128403787f70f81 0xbdc4b247c1894a) (w 0x1fa462449918256 0xcd43ba47e98b8e 0x9a3bac18b0bf6 0x11220fec1fd01de)) (q (w 0x102c32649958016 0x2666041804c8817 0x1f5a4cec637099d 0x19245ca49a585ce) (w 0x19ac0a2892d06e6 0x19a44d742498492 0x26c637087d686e7 0x248a444c84b1111)))) (q (q (q (w 0x53c1e549238532 0x20124ddc4c3138a 0x2f6c0de88058152 0x2e424eac7071722) (w 0x26ec38d49d78ea2 0xba4321870704ae 0xf0433f49bb9096 0x190c58e84110d56)) (q (w 0x17a4efc84b05d2 0x124c01f89df012a 0x190c06e8937135a 0x95c17482751096) (w 0x17f41ad40dd8de2 0x212c58e85ad0c56 0x1a4a249c46f0cd6 0x1ef24efc4fb1376))) (q (q (w 0x2dfc0b6863104a2 0x13ec4db89d50fb2 0x10440f880030fa6 0xba458e86430b5a) (w 0x10ac01980dd1096 0x124e335846f0926 0x232a318c16d01b9 0x1b8434987d709f6)) (q (w 0x1c6c46789c51366 0x1f340b7816705ca 0x1f4c31887bd0b0e 0x1da417482570006) (w 0xe06e87071096 0xba4321841113bd 0x3744258b1d03e2 0x1c6c24280b08c63)))))))) (q (q (q (q (q (q (q (w 0x19fc34986b90cf6 0x6bc59580f70b8e 0x16b4564895f002e 0x1ef4128866b02c6) (w 0x6bc4f48644835f 0xce45c8814f03c6 0x16c3e88707128e 0x1eec4ba8a3d04e2)) (q (w 0x37424980030de2 0xa6442582e904ae 0xe06e816d0f76 0x2c407f82451245) (w 0x99c15c8947008a 0x7c433f86b90e0e 0x2c7417486430822 0x260438d80dd1096))) (q (q (w 0x1eec3d787d5097a 0xc174864304ae 0xe44487dd1096 0x2c4014810113ad) (w 0x95c46287d7008a 0x1b9433f86b90e0e 0xba432184110d2e 0x3744258b1d03e2)) (q (w 0x51419481fa808b 0x1f5416282930cd6 0x32c28280d312e6 0x18ec12b82670572) (w 0x1f7438386f105d2 0x11438d40b19112 0x7c434982571376 0xba4321841101ba)))) (q (q (q (w 0x2e440a7884b163a 0xba432180b10672 0xc06e87071096 0x53c26180448007) (w 0x3743838b9117b6 0x2c642582e90c86 0x18c402280010591 0x1ae438d80b1067a)) (q (w 0x7c438382570cfe 0xba4321841101ba 0x25ca022c84b163a 0x190c3788045113e) (w 0xe42582e90006 0x1165ba8867004d 0x1a5a058c0bb088d 0x190c31f82f70b8e))) (q (q (w 0x13ec27c869681a7 0xaac44240d381a6 0x3600684a481bb 0x2e8a07fc20b0471) (w 0x6be0388b2102f2 0x9a0fdc1710af1 0x236c32740b7816e 0x2cb2122c307164e)) (q (w 0x175441e42c98562 0xb2213cc95f04f2 0x147c51b42c984a2 0x111e2c38ac8867b) (w 0x1e34377829704dd 0xc1c3e4825705ba 0x1f4445187d308fe 0x124e0b68667135e))))) (q (q (q (q (w 0x124c3de85871565 0x11ce41e85cb08e6 0x26cc43e89f90589 0x15e41d7814d02de) (w 0x1b243e3857f0b02 0x1e3431c87730ece 0x163c5f885e1135a 0x95c20182dd072a)) (q (w 0x11fc2e5882f0f86 0x1f4c33389af0fa2 0xc1c3e4883d1146 0x1f4423a85a0829b) (w 0x124e41e8667135e 0x1e343de876711e1 0x11fc249814d04a2 0x1f2445182570fa6))) (q (q (w 0x172c41787c3060e 0x199c4d787d1072a 0x172c33387cd0c9e 0x534239864e829b) (w 0x172c333882f0f86 0xe560188116829b 0x1e405983f1004d 0x1cca03cc1d7039e)) (q (w 0x2ce2f8871106fa 0x2a3a1f8c25f0e19 0x15d2239cac71632 0x92449a44939472) (w 0x1686557847716c6 0x18c618b821712f5 0x18ee09c80870135 0x2dca2d0c1450b41)))) (q (q (q (w 0x1ef42f3818d0672 0x8743e446458fba 0xf462c383d08e1b 0x1ef23d7c25d0f91) (w 0x18663e487cb0c32 0x55e5ba8157004d 0x1692401c2f11005 0x10a43de487d9632)) (q (w 0x271427886928853 0x1e32444c4d509a2 0x23143f048a38f5e 0x232e1ad863e918b) (w 0x37246dc30b0459 0x10d43c940dd82ea 0x1ec447c85bb0afe 0x179c5e2865b0f66))) (q (q (w 0x248e094823091e3 0x29b207cc0f906a9 0x58247ecaf111fa 0x101421684b70ffe) (w 0x239c3e944058f2a 0x239e3ea85350a6e 0x14a42ea83a118b9 0x25d618b8a7092e7)) (q (w 0x26b632a82031289 0x26de32389cb0fed 0x23f2142c2af0509 0x192c14249bb831a) (w 0x25724e5c071128a 0x29ac2a947ad8f5a 0xef4005819a92bb 0x1a7a019c0330062)))))) (q (q (q (q (q (w 0x6e4498419b8e5a 0x20f45e941b9837a 0x1cb641e891a877b 0x273a48dc29f1011) (w 0x1a723a2cab90e8a 0x16bc3ed469d81e2 0xe1c1dd8c0c8fb7 0x30e06181a0870f)) (q (w 0x682498c5ed0fd5 0x9bc37a86f10b92 0x6860b68255052e 0x274c306801f06f5) (w 0xa5e2f187930b32 0x27a37ac19b0769 0xffa08ac10d022a 0x7344ca43ff8562))) (q (q (w 0x265629489450a2e 0x20f24eac1f51289 0x1ad461d897b07e6 0x1bc1ff46b58a2e) (w 0xee1b9803a87ff 0x244603283b71221 0x129c04e839d0105 0x14a44ca81371222)) (q (w 0x25ec433883c813b 0x4c1ff87f7013a 0x1ad41b9803b0562 0x5cc0d6403b8572) (w 0xe142d4861d0b12 0x129c31d80c91332 0x253a04ec24b0562 0xe1c25740c98776)))) (q (q (q (w 0xe160438807023e 0x8242228097095d 0xdc2a98be5141a 0x127c03280c9070a) (w 0x2654325824b013a 0x26bc29589450a52 0x25e15886b506e6 0x18740af85890359)) (q (w 0xe7c20b80650b52 0x12842528367107a 0xac44d780970caa 0xdcc5e78c37012f) (w 0x1f2204ec9af136e 0x2641e9403b8076 0x324253813712ba 0x26a04cc39d076e))) (q (q (w 0x20c169836306c2 0x26540e7809900ca 0xc1c4a285290a2e 0x26dc1b9803b179e) (w 0xfd4302403b935e 0x73c60e84690892 0x26404b82368133 0x251429485170c96)) (q (w 0x26bc4db803b013a 0xdcc42687550077 0x145c058897a812f 0x22a41b084728133) (w 0x1fdc2e887a300e6 0x1b5c44b409d935e 0x73c4c380e506c2 0x26404e8bcf128a))))) (q (q (q (q (w 0xc5c1b989af109a 0x27632287c88133 0x25c18b837317b9 0x1e9426486c4812f) (w 0x1fe2058cae1079e 0x1faa02ac05500ba 0x19dc44e40c98dbe 0x1e142bf88f70bd2)) (q (w 0x258440440e58ee6 0x2dd4251413784aa 0x71e0e3890082bf 0x826219869b1425) (w 0x1faa11bc67b0dc1 0xafc33b86630a82 0x17ac3e742bf84ca 0x1b142dd847f0996))) (q (q (w 0x249c28087b30f62 0x298c45e436784ae 0x260048082870b 0x1cda1c3c0390515) (w 0x28ec34d439f8cf6 0xccc03543bb8e42 0xfd64e885be80d7 0x10ce093833706fd)) (q (w 0x1e02222c25b015d 0xd1c4a1444984a2 0x11ce23b8aaf068f 0x263a24fc667105d) (w 0x13cc26644a78562 0xbb460a44c987be 0x14ae01786ec89e7 0x18ca2a9c6af0101)))) (q (q (q (w 0x210c088814310da 0x11d433580bf0626 0xcc4144411188de 0x11fc38d43318326) (w 0x1cf449e45d18fa2 0x212c3858ae68bd3 0x112c1f182968c0b 0xe8403442978f26)) (q (w 0x8ea034c4a1094a 0x97c14446338dce 0x9444964289961a 0x9b613686408c8b) (w 0xc4c52e46b58aee 0x129239ec145067a 0x213c006427b84f6 0x128420b85a88f47))) (q (q (w 0x55e28f802502ae 0xdb23e7c5c70ffd 0x20021b6c2510556 0x19f405b47f98b86) (w 0x73c03c803707da 0x1fba03cc5a303aa 0x1f64dc8a7b00fa 0x1cb205bc8370eb9)) (q (w 0x13821f6c66b1316 0x50c1b8856f0456 0x175443b883d0a4e 0xdc630a86170cd6) (w 0x192270c32911dd 0x2c3c006456f8f82 0x1a65878068801b 0x1bc25187c10745))))))) (q (q (q (q (q (q (w 0x155c31f45d58046 0x107618b841c8aaf 0x5f230aca7d0fe5 0xc04141827f0556) (w 0x19f619f8ae28c2f 0x195416981cf1289 0x1f061cf83e48e5b 0xe1a403c07117f1)) (q (w 0x171c33a403d807a 0x20263ff8ad4870f 0x80a417c9d30ce9 0x180408b4843849a) (w 0x15be2b784a48c03 0xd52034c94500d1 0x103a427c129066e 0x103e12b80ab0d8a))) (q (q (w 0x19d244ec985004d 0x3cc19349118d66 0x113c221856a81e7 0x110e3538080864f) (w 0x70214bc8f7052d 0x5740ed40c98192 0x76e29d877682bb 0x6e62cc81b90b2d)) (q (w 0x113e44484ed09a1 0x113a353c12f1245 0x24bc46a48899366 0x24be12e8a589247) (w 0x2c842b2830b05fd 0xbfe3f18423100e 0x201e3e488b50fb1 0x46c27385090099)))) (q (q (q (w 0x1ce41104509823e 0x1e603c85a48443 0x1baa39cc25b1165 0x1f2a45ac23b0cf6) (w 0xbfc5654135826a 0x253e1ee84d085ff 0x2d4a488c911015d 0x134e26684d30206)) (q (w 0x257658182190d35 0x106406081690a11 0x2104284803682d3 0x266a20cc851045a) (w 0x1062110c0bb0442 0x139c1f98c5f0616 0x13cc17681a70442 0x69c07984188a13))) (q (q (w 0x2ac220ccc150442 0x1d6405d82d90c92 0x210658a879903ae 0x10640d380f305a9) (w 0x14244208c150442 0x2dfc0d3816881e7 0x5a617680f309e6 0x11f44cd82271331)) (q (w 0xb6a0b4c2ed02d2 0x176c32f81d51336 0x69e29a890508fa 0x69c07983250e61) (w 0x1efc321879f1072 0x1f843e884ff02d2 0x3dc1a540f38faa 0x8b43598043015e))))) (q (q (q (q (w 0x28c16a86750d8a 0x133c16e82f515ae 0x212c385864315d2 0x13fc1a787b30f62) (w 0x2bc429b847f0572 0x1f841a780f30fa6 0x10e3e887d5183e 0x24f41ab8b5d0585)) (q (w 0x1c1434486e70f5e 0x1e7c3d5869b0dfa 0x17ec2ae853d0f4a 0xcbc1718855087a) (w 0x10c3e4888d1686 0x1f543f087d109fe 0x1e42021c34f0c12 0x54c1e440f385be))) (q (q (w 0x200c1a9804103c2 0x1c1c34488f50586 0xe6c47f87b10f72 0x1f0c3e5876505be) (w 0x87c41f87c90faa 0x256c5e4881e8083 0x5a60c187dd0fb2 0x177a0d3c4e70fa5)) (q (w 0x14a4433421f90ee 0x88e15582228443 0x1fea13cc66904f1 0x22e41ca42db804a) (w 0xe5601283bc85db 0x2a821dec47f0991 0x19941c043c98402 0x106601184408703)))) (q (q (q (w 0x21221ec29b1375 0x178c3d64085855e 0x6861bc81a08883 0x1f4a00fc1e1003d) (w 0xfe43e9437987e6 0xfe62a787d287e7 0x1f4a1fbc3f70fa5 0x143c3e9447d8a1a)) (q (w 0x139e28887d28993 0x1f4a279c5130fa5 0x151c3e945098a8a 0x143e2a487d28a1b) (w 0x1f4a288c5510fa5 0x145c3e945138a36 0x30606087d28a2f 0x1f4a05dc0bb0fa5))) (q (q (w 0x136c3e940b5816a 0x146e28e87d289b7 0x1f4a28cc5190fa5 0x2e43e945158a2a) (w 0x14764cd87d28173 0x1f4a271c4e30fa5 0x13943e944df89be 0x100625e840089cb)) (q (w 0x31a1fdc4bd07f5 0x12f400340c7897a 0x14b625e852c800f 0x14ba298c4bd0a61) (w 0x2c5403c44bd897a 0x134e31b84d280f3 0x7206dc25901b5 0x3fc11f401d8036)))))) (q (q (q (q (q (w 0x7e103801e81ff 0x1ef20e1c2570385 0x298c546423f8536 0x53c00f429b88fe) (w 0x274c30683e306f6 0x15dc2cb881f0896 0x1da438585bb0f0e 0x243c3b6877311f2)) (q (w 0x13d423f86048a5f 0x19dc0c786808a8b 0x63e1da872b0e5e 0x151e3ec85af0fb9) (w 0x1c6c51a82631365 0xf8c26645498e16 0x201a2a4c70b0a92 0x26ca2a7c7c904c6))) (q (q (w 0xd7445b81bf090a 0x95c383870b0586 0x177e3d888448aa3 0x1f522a8c32f0aa2) (w 0x18163e587c90bbe 0xd742c984c31691 0x154430287070586 0x16d43ea87c304ae)) (q (w 0x1f2c3e4832f0b6e 0xe341d686be86bb 0x2ac4d989c50fd6 0xb142ca81bd037e) (w 0x16dc34987ff0586 0x2a440b438d8b6a 0xeb638587071402 0x15461ab81bd0475)))) (q (q (q (w 0x17dc2c8880509a1 0x121444446058bea 0x1ace2cd84cd037e 0x132e31b84cb0595) (w 0x153e267854f1691 0x2ac26a86370595 0x181427887ff0fd6 0x17d42fb85930b22)) (q (w 0x135638587070a6e 0x296c3e6840112e5 0x1fac1ae838d0856 0xddc05582c1057a) (w 0x222422786550ffe 0x6f40df84e909e2 0x151c2d6859b0d66 0x1c2c38382b90b66))) (q (q (w 0x135433087b30b76 0x14dc3ec85b50b6e 0xaf63e5832f0faa 0x131432a82dd058d) (w 0x1654265854f09d2 0x1c1c38584d5057a 0x1f642db85b50b5a 0xae43ea85370b66)) (q (w 0x1f2c2ef87cb065e 0xa8411d42bd8faa 0xcdc094884f06ae 0xb743e186ed0fd6) (w 0x195458b86970ffe 0xa863e584e909e2 0x2002160c3c50afd 0x42a094c12f0252))))) (q (q (q (q (w 0x29c25c833700fe 0x1cfc3a1869b0e3e 0x21bc160880908ca 0x23e434482a10252) (w 0x16b44ad87b30f72 0x1f642db85b50b5e 0x1f5429b87cb0b66 0x1f143e882bd0f92)) (q (w 0x8845c582d88217 0x13442cd80a3036e 0x115438585bb0f9a 0x14dc32d886f0f62) (w 0x2442150c7d907c2 0x13441508487025e 0xf8401587c9099a 0x14dc32d87b10e16))) (q (q (w 0xa8c02f402b8fb2 0x9640a7826f04ea 0x1aac37281c10002 0x19fc34b82dd0f86) (w 0x13a42788655162e 0x1a442dd859b0056 0xf8432d87b30f62 0x16dc2da85ad0216)) (q (w 0x1f5429b87cb0fb2 0x16cc3e882bd0f92 0x111436240018f8a 0x166c0dd89c5089e) (w 0x1ce4362402b8052 0x13c401584c1081a 0x19fc34987c30d72 0x1f6427484f1162e)))) (q (q (q (w 0x16ec38587b30f92 0x14dc19a86610f62 0x3444ce89708057 0x202409a835506b2) (w 0x2340988795096e 0xb43e587d50217 0x9be4e286928377 0x20fc1f380db1006)) (q (w 0xa8629b87cb0f86 0xc3458989d5158d 0x1f4443c82a1162e 0x1a443e481bb0f76) (w 0x1edc3b187b30dfa 0x1ec438587b90d12 0x14dc3e583350cc2 0x7d417641bb8faa))) (q (q (w 0x2c5c1868b13128a 0x1a443e487bb0542 0x1f443dc86890f66 0x14dc3e583350cc2) (w 0x6ec0858205006e 0x1c2c3b186890056 0x1ec43db87b90dfa 0xb419a86610f66)) (q (w 0x14dc15e87c50002 0x16d42d787d50b5a 0x16cc3e887d90b6e 0x4a41aa40018f96) (w 0x1ddc192883f0d12 0xdc102895b0f72 0x137c47383f90a22 0x88425087cd122a))))))))) (q (q (q (q (q (q (q (q (w 0xae28b87cb0faa 0xb63e1883f15d5 0x1f6458b802b1715 0x42e28b865505ba) (w 0x239c0518b850cbd 0x12920ddc51709ca 0x2fd427142a38a2e 0x139215ec9cd1276)) (q (w 0x1282160c4df1852 0xa8c15ec2c1057a 0xaf425242c78a2e 0x428b810b057b) (w 0x1f642db85b50b5a 0x2d2a000c5b30fa2 0x2134000410b8f5e 0x62a385b30fa2))) (q (q (w 0x1a8a1abc4b10f99 0x6fc0b3835d8322 0x1f34164802c871b 0x2dcc2bf818506ca) (w 0xb0c05287bb037a 0x19d417389470b56 0x1ef41c689c700aa 0x16dc2da87c3048e)) (q (w 0x1a4419c8b490f72 0x1c1c3d989e111f2 0x29639a87b11526 0xd72173c8f714d1) (w 0x1544161435d837e 0x1ba433a82e1025e 0xb9c1ae89e7138e 0x99c24f87cb15f6)))) (q (q (q (w 0x23e43838689014a 0x1ecc3d887b91692 0x1f543e287350672 0x16cc2a3800104ba) (w 0x1f642d785b50b6e 0x3cc3c540a58b5a 0x3ce19c82b90f96 0x193c32685131079)) (q (w 0xda1aec66705cf 0x26f21c6c51107f2 0xf16161840905c2 0x6fe0de81bf0fd9) (w 0x1c1c2dd8483078a 0x1ecc3d886c513c2 0x1f2c19787c51536 0x14dc12e87d9093e))) (q (q (w 0xf163ea853b0a7a 0x1c1c24181bf0585 0x1ecc3d886c513c2 0x1f2c493832f05be) (w 0x1ffc0b389ee837f 0x6fa200c7eb0fda 0x14f43ec87c506ba 0x1f0c3ea85370a76)) (q (w 0x16b412e80a5078a 0x151c2d985b70b6a 0x30d2052c0010fb2 0x11fc41941bf8cce) (w 0x9121e2c7d50a6e 0xdf447042458cce 0x1fac38e859b0812 0x7040a988d08813))))) (q (q (q (q (w 0xcd43f586df0812 0xf1419482450f96 0x1c6c3b986c50efa 0x1f14419853b0a7a) (w 0x2a6c3ea87d90f92 0x151c2db86c50f66 0x16cc05280010fb2 0x2ddc60188d082a7)) (q (w 0x1f5429e8b72848b 0x64433d81048813 0x198c3d885bb0812 0x16dc3ea82450a7a) (w 0x4162408483078a 0x29242cd843511c1 0x1f640c8867b0dc2 0x2dcc24084830f8a))) (q (q (w 0x1ecc3d888f90b76 0x1f54082853b0cc6 0x1f1405287d90b6e 0xc92082c00102a6) (w 0x16b41e2810506ba 0x16cc00087d90a8e 0xc40ae82ec820b 0x2c0c43187ea82a7)) (q (w 0x91446087b2848b 0x89c10283770cee 0x7d40bb87bd022e 0x9f43e587d502f2) (w 0x45e130825f04fe 0x57616c822d02b9 0x144c0638007044d 0x57403b8117004e)))) (q (q (q (w 0x9f413f869d02a6 0x408283250916 0x16b458b830d0fb2 0x45e05287c90b66) (w 0x2a6a0a9c513004d 0xabc3de88c10f66 0x122c3e18117183e 0x9543ec8001064a)) (q (w 0x199c4b64001820a 0x151c05287c90002 0x196a000c5ad0b66 0x29631b85370d8e) (w 0x54a082c3dd09bd 0x84406441178a36 0x7d60db8a728193 0x16b42d98aa50a8d))) (q (q (w 0x28c27142118002 0x16cc0a4854686bb 0xecc34d43c58002 0x16d402a86750afe) (w 0x243416181f10b26 0x17438481930322 0x1b1448187730dde 0x1744451840f0386)) (q (w 0x8443e887d908fe 0xb7c41f832b0f5e 0x1f243e583c50f86 0x154273864c80ab) (w 0x16cc00085ad0cca 0x164c3f940558a8e 0x19d20e1c6c50f66 0xb0c06880ab0c2a)))))) (q (q (q (q (q (w 0x16dc2da81c30596 0x1b143d986390d92 0x16b4173833908fe 0x1f2410887d10fb2) (w 0x42a3866b0f5e 0xa643dd405580aa 0xc4c23a8b628387 0x15602a85b283e3)) (q (w 0x3563a480d50939 0xd6c3f08abd0001 0x70202ac54700aa 0x203c0ee4211840a) (w 0x776335898d0c6a 0x3e007829f0345 0x68e26484f3004d 0xa6601280210a61))) (q (q (w 0x28d43e480a305b1 0xb2e23f870b0a92 0x137a195c2d30f91 0x24743e1435b88fe) (w 0xa9615382a50f96 0x13921d9c4e709bd 0x250c2b943c58176 0x8a403144098cd2)) (q (w 0x8a6164858704a2 0x13944588b3507a5 0x22050c0a112d6 0x144409040099622) (w 0x21c09c833b022a 0x7ae2f081ea822b 0x168a19dc6730711 0x12c43e843898bc2)))) (q (q (q (w 0x2e5453783ec881b 0x21dc511847516d2 0x19ac41e831b060e 0x10ae1bc84de87db) (w 0x7b4105852b01fd 0x14f429d86590c1e 0xfdc28684de83db 0x115605d84e2888b)) (q (w 0xce41b58b8d0f91 0xc6c25344658652 0x129e0108950893f 0x131612582010f01) (w 0x102420c8421004d 0x19a426289430cd2 0xfcc2724419828a 0x2ec46680f500c2))) (q (q (w 0x1774210840880c3 0x1ad207ac669098a 0x138a210c7691096 0x20b4050804b0956) (w 0xffc09f801300c2 0x28629b892a8097 0x1f5412a84ab88fe 0x132c28d804a8997)) (q (w 0x1fdc4d483ff0fa2 0x2fbc3ee87c30526 0x10da025c83f0852 0x17ac10583ff82ce) (w 0x1fcc2bb868b0b32 0x1d9c3bf860d11d2 0x1b0c2ac87850f62 0x82e12a871b0f1a))))) (q (q (q (q (w 0x17ac0b3839f0ca5 0x1da42dd85750aee 0x120c24088f101ca 0x20a443840e5877e) (w 0x15d40d58767030a 0x9c1c5824b03fe 0x1f4428b88670942 0xe7e00985ad01ca)) (q (w 0x1e2403381e1052d 0x5a447c870b0b76 0x215c3d987b10f6a 0x11fc29b8a2911d2) (w 0x60c48f820b073e 0x1f545f7804b0fb2 0x16b4214883f0526 0x12e1df87dd0f86))) (q (q (w 0x19e0a280f50bb1 0x12c03389ab17dd 0x20f2025c429107e 0x26a43ec40f59156) (w 0x81c334881f0f02 0x235430687d5045e 0x1ec43da85bb0f12 0x5a62d685ef15ca)) (q (w 0x16642f5843711d1 0x1dac2dd88390aea 0x1e143c1816702de 0x21a446a89230f0e) (w 0x2b5c4c08678852f 0x1f4401d87e10782 0xd3c23084b10c22 0x2fba265c7dd0f86)))) (q (q (q (w 0x2b9426587d50832 0x1da441c87a70f0a 0x20fc2ba87671016 0x1f742d68429033a) (w 0x15f220cc04b0f9a 0x1ec43b5884b04da 0xec5f7426d8f66 0x20fc0258419053a)) (q (w 0x1f5423082968833 0x17640c1806702d2 0x12c3e684190fb2 0x10a441f87c30fba) (w 0x70c3e1404b8b5a 0x70e45684a082d3 0x16b4210877311c1 0x70c3f087d90f86))) (q (q (w 0xa741e181690096 0x6d214bc38b0f9a 0x4c2c38af303fe 0x18fc29b8756836b) (w 0x119425184e90a32 0x17344c4813f00de 0x1f843ea85ad052e 0x9440da829d0386)) (q (w 0xe2c1498429107e 0x127a0e1c1690096 0x7fe12888770cce 0xcf4324896f004d) (w 0x19ac0a2892d098a 0x6d41c5829d0386 0x5a4025883f04a2 0x9a0e1c2930852))))))) (q (q (q (q (q (q (w 0xa5e0a2833d094e 0x16b4312880d0a11 0x9444968649028a 0x19ac26282970fa2) (w 0x12c3e182550526 0x70c41f842902d2 0xc542ab865a852f 0x202c3b588390f4e)) (q (w 0x16b43ec85750ece 0x1f540e187e10f86 0x5a402581ff052e 0x137a0e1c83f0852) (w 0x14d429b85190fca 0x2e9428c8060862b 0xb7417487b10f92 0x119418a85ff0cbe))) (q (q (w 0x17344c4813f00de 0x9440da85ad0386 0x1f543f087c30526 0x5a402581ff052e) (w 0x1f34206883f0852 0x12c1498251036a 0x1f5441f842902d2 0xd744a3404b852e)) (q (w 0x70e114844680c3 0xa5e41c89570ad5 0x1d6418ac379004d 0xa1c32e435d8b46) (w 0x92c4a142878b02 0xf0e33487810cae 0x2a2a18ac3150b45 0x1ed41ba8789045e)))) (q (q (q (w 0x179c3cd865b05ba 0x1f343ee81230abe 0x268220cc66d0faa 0xcfc44785c30b8a) (w 0x14f429d81330bde 0x2341a784190ab6 0x4ce3ea87e10fba 0xbc37680ff11a5)) (q (w 0x20e457287cd0a76 0x13441bc44198fba 0xdbc2d18b8d07ba 0x197c2f081830652) (w 0x251c3e484190f36 0x1e2441c87050d96 0x36406687a70f3e 0x6c17d8981024a))) (q (q (w 0x6741a781230266 0x33633687d50fc2 0x3664c085050d81 0x284431f89790ff1) (w 0x17bc2f6884b1072 0x158443787610ebe 0x24c432d412581b2 0x24c2099cae512f2)) (q (w 0x179c49944198bde 0x1f8409987b50f12 0x1f743e687d508c2 0x1e7c41c8a248267) (w 0x140c09987ff1422 0x11843f080d9024a 0x4963ee87cd0faa 0x1e42e28bf70f91))))) (q (q (q (q (w 0x140c27187ff0146 0x235a099c4e90a0a 0x2f43e48079101e 0xfdc1bc81b70266) (w 0x196420c85a30b4a 0x14d43ee85e10306 0x7b2099c53d0a6e 0x1e9c3cf87891072)) (q (w 0x1ffc17d8981160e 0x67434185c30b8a 0x4cc3ee87cd08c2 0xd3c14980cd024a) (w 0x1f843ea842902d2 0x7b641f804b0f86 0x1ffc17c85c51291 0x11840f685050a06))) (q (q (w 0x49409987dd0f9a 0x10a40b48293019a 0x12c3e187e10faa 0x20843e641ed907e) (w 0x2b943da87890fba 0x14ec09981ed0fd6 0x1f5406681250a7a 0x5a441f84290526)) (q (w 0x1f843ee87c30096 0x1f8421787dc819b 0xa74027815e824b 0x7a442d82750716) (w 0x8e400d81df05f2 0xbc34d860d0dda 0xd043b586910f12 0x223c3d287a7067e)))) (q (q (q (w 0x115c22e85bd0c7e 0x67441f834f024a 0x1f743e182550852 0x49606687e10f9a) (w 0x1f8450882970f3d 0x3fc1a0852a8267 0x1e7c41c8ae50cba 0x197207fc6411296)) (q (w 0x57e572865b147e 0x1ffc0af83c704d9 0x117409980ff05f6 0x13a43e6845308ae) (w 0x1e1207fc7e10b7a 0x16f407f860b0842 0x1f0c214819d069e 0x3340a287e10fba))) (q (q (w 0x179c0928169107e 0x64c1b240cd8fba 0x3fe47b85810afe 0x1f0a092c3570fa9) (w 0x4ce02a87cd0f42 0x3fa0afcbbb0941 0x11b427241e98a7a 0x203c26d82d683db)) (q (w 0x1f6211cc1cf183a 0x145c29b89290076 0x1f743e68169107e 0x9b606683570fa2) (w 0xec3ec805510d1 0x1f342308169107e 0x9b45e787c90fba 0x33402583570fa2)))))) (q (q (q (q (q (w 0x19a4173426d8aaa 0x26a14bc83f0096 0x76401b8b11023a 0x10542358133141a) (w 0xc6c149856d0812 0x57c3e883070632 0x10a41e18a23107a 0x12c41f81450cd2)) (q (w 0x9b43ea829702d2 0x11c441e409b819a 0x19a41e18a23132e 0x476025864c819b) (w 0x1f743e182550141 0x12c04d80cd0faa 0x11fc41f842902d2 0x28629487d10a26))) (q (q (w 0x2cdc416411d823a 0x5cc1e641338026 0x4cc1b4865482bf 0x12c14980230442) (w 0x4740b484290136 0x23a2011c0a1107e 0x1f0c12a87d91346 0x4fc078877a8143)) (q (w 0xd411c40f18a5a 0x8e201ac51b004e 0x23ec01b411d91f6 0x20fc050870d006a) (w 0x1dac5b240358096 0x45401a865b0f66 0xe540b187dd0bce 0x26c009824b02be)))) (q (q (q (w 0x12c41f829302d2 0x10a4011851b004e 0x1b145bb8870806b 0x1f243f987b311f2) (w 0x14ec327836314ea 0x57c2f380350a7a 0x146c013824b0266 0x1f0c12a829301e2)) (q (w 0x3343ea80130fba 0x10a40b4804b0136 0x1f4441f8023107a 0x1544728a24806b) (w 0x145c29b87dd0076 0x26c06687d5006a 0x20fc21481690096 0xd44a2839502c6))) (q (q (w 0x57c41f84290096 0xa4c01a89450496 0x10a404d8013107e 0x8c41e865502d2) (w 0x8e5f7804b107e 0xcac01ac00316b5 0x1f8421d85a50f8a 0x5cc0ca84670cce)) (q (w 0xb2422380630c4e 0x12c0b485870452 0x20fc01182510f86 0x1ec414340638852) (w 0x1543e184210ee6 0x21ac3f0409b8f8a 0x10a412882930136 0x1cd204dc023107e))))) (q (q (q (q (w 0x1d9c41c882903d2 0xa742ac85750906 0x1f0c12a884d0fa2 0x1f643e280550f9a) (w 0x1f54011883f0fc2 0xfb436a40a18f92 0x2840a280f18786 0x5a4214883f0fc2)) (q (w 0x1f2401a80230096 0x18c3e187c50136 0x1444277879a8137 0x2863ea87e10a6a) (w 0x30427785370f35 0xdac16e80a10242 0x4e404387c9101e 0x17845bf85fd006a))) (q (q (w 0x2860a687d50fc2 0x171c36288f704dd 0x10e432d87b311f2 0x1f9c46741158a6e) (w 0x64435d412195ae 0x27142fd81c502ce 0x1a5c34981150dca 0x45612a86c5106a)) (q (w 0x1dac08a85c914bd 0x86440041158242 0x1e943d9824112f2 0x14dc09081db022a) (w 0x1a8436f81c4822b 0x1fb43f587ef02ce 0x20e4243848512f2 0x1e943cf85fb0d8a)))) (q (q (q (w 0x6c17d89550f36 0x13bc29b8835022a 0x6e0ed87e104aa 0xd743e483390179) (w 0x2f636f858f0ea2 0x9d441380530911 0x1fac34a80bd1532 0x141417d80cb03b6)) (q (w 0x1e9436286910ed6 0x1e7c41c897904aa 0x1e7c41c867d1302 0x64c57c40539302) (w 0x168a05ec33f0bf6 0x19420640cb87e6 0x2c54041851d009a 0x5a43d880030f92))) (q (q (w 0x1f8403187cd0f86 0x32c41f8023029a 0x5bc46f404d8096 0x1fac3ff83c10b92) (w 0x14c05e804d12f2 0x2840ed81210036 0x1f3412887c30faa 0x26c0a687e10b1e)) (q (w 0x5a4025802300c6 0x136149883f0852 0x7f4019861b0359 0x18ec2578b63177a) (w 0x17f44b4854d068a 0x1b54322825116fe 0x121c05688828067 0x1fbc0408b5680a7)))))))) (q (q (q (q (q (q (w 0xfec34f83770d5e 0x6dc07f85a70bf6 0x1bec47a8b910156 0x1f2400187730f8e) (w 0x154c5ab40a18f86 0xda08ac7ef0d3e 0x23408a80f717c6 0x17ec07f4115890a)) (q (w 0x1c2436281150052 0x95404680530142 0x1dcc3e386fb0652 0x1f343e187c90006) (w 0x68c279818880a7 0x2e3402985090ada 0xcc5eb847508de 0x191433586d505ba))) (q (q (w 0x5343f0804d028a 0x12c0b482930136 0x10a441f802304a2 0x1e6428e402380c6) (w 0x1fd2019c0bb0196 0x13d443a404b80f2 0x6b42c38016809b 0x159c1ba40538356)) (q (w 0x68c189824f0b9e 0xdf437a40638992 0x165c2cc853d041e 0x256c2c088e1106e) (w 0x1e602a87d90f8a 0xa0c13f82ab0f2d 0xfdc26f409b8602 0x137c1a484e28143)))) (q (q (q (w 0x3fe32686510402 0x28da08aca0909bd 0x1f0a090c1450a4a 0x21343e88921048e) (w 0x48441e84490f7a 0x20a44e041218cca 0xe2c2ba81338ece 0x163c02a844d07a6)) (q (w 0xafc53a87c88273 0x165c2cc844b06fa 0x1de43c688e11416 0x15dc3b388391052) (w 0x8ac112820302c6 0x11fc09c8607040a 0xd1c3e8824f0bae 0x139c29089431446))) (q (q (w 0x11dc2f8858f00aa 0x48413c80150f7a 0xb7454f87c88273 0x195c0df82a50f86) (w 0x9e43de8665123a 0xdc40a18472827f 0x15409c813f10ee 0x4e609087bb0b1e)) (q (w 0x15641c584a10539 0xd6a09fc58f00aa 0x1d9c284877917a2 0x1f4414e88250aea) (w 0x163c02a813f109a 0x1eba0b4c7cd0be2 0x5a63328169164e 0x4e40b485210969))))) (q (q (q (q (w 0x16143e141218242 0x250c09cc7c904ae 0x250c2eb86650352 0x163c02a87cd104a) (w 0x5a627385210fa2 0x1d9c0a489070f85 0x11fc2c780550f1a 0x1ef427385210fa2)) (q (w 0x175c3328477114e 0x8da0b9c1691286 0x165c2cc81c106fa 0x20a43bc818b11c2) (w 0x96412d89070ece 0x15415c81490f86 0x5cc09c85f10b1e 0x5a423b88a70f7a))) (q (q (w 0x250c2eb81df0cca 0x1cd429a8ab48273 0x4e609c8665027e 0x1952085c10b0f91) (w 0x9c4a284a501de 0x1542f1852e827f 0x4fa0b4c7d50fb2 0xf402f41738bba)) (q (w 0x100c0958230807b 0xb745c5835306aa 0x6260a2833c80bf 0xa120c5c23f0f95) (w 0x15940c54195863a 0x1e8c01341a9826a 0x6b643b86708357 0x2dfc37c41bf8ca2)))) (q (q (q (w 0x7661c585748383 0x195443b80730952 0x1eec098835505ba 0x1ecc3b580551596) (w 0x1f6454d87b90d12 0x1f2c0d487d50666 0x1ef40bc89ac83b7 0x1f142cc8afb036e)) (q (w 0x8bc18e87d900aa 0x6a43dd813106b2 0x16ec4a288ad0666 0x2bc43dc86890f62) (w 0x1f2c3ea81db0a2e 0x7a40ec87e283d3 0x2bc43d9876b00aa 0x1f540ed85170f96))) (q (q (w 0x6e40dd41d98292 0xd5442787c9025e 0x1f5419982dd061a 0xa2400f8398825f) (w 0x4c425b83590aea 0x7e1f183e107be 0x7c3dd80710509 0x4bc3288517128a)) (q (w 0x6a424587d50ce2 0x1ef43a683dd00aa 0x1ecc37e876b08f6 0x207c3dc86890e16) (w 0xccc47787b10b76 0x60c3ee87d90f96 0x154249401f83b2 0x1dac00f8521025f)))))) (q (q (q (q (q (w 0x7643ee88ef0f66 0x7e3ec87cb0666 0x2bc4051837909c9 0x1c4c3838839058a) (w 0x1f2416e88610e2a 0x2c5c63386550f5e 0xacc36b87468373 0x56c325894501c6)) (q (w 0x22d20ddc5cb132a 0x25c421e84870322 0x1ebc38688fd05ca 0x1bf434483590376) (w 0x77c3d987b10f72 0x145c4a28af10a6e 0x6a43dd81310372 0x1f542e586090f96))) (q (q (w 0x6a6192801f0ba6 0xf5c051894f0df1 0x1f220dcc1cf05b6 0x1bf438581b9127a) (w 0x14dc3de87b30f62 0x251432589cb15e2 0x1c456584e90a2e 0x1f2c2e987d50352)) (q (w 0x56a0d4c01f02b6 0x56e0d4801f0ce2 0x1e742288147064d 0x12843d189150b46) (w 0x1fdc1868a5b1272 0x6a4285807312f6 0x51e00f815b0a42 0xa0c13f8175056d)))) (q (q (q (w 0x1120d4c97b00e6 0x340d4831d063e 0x7c0ad8521028e 0xbb200fc15b1122) (w 0x287406380311306 0x5e43a340318016 0x31e14181770506 0x1a0a3c1bf162d)) (q (w 0x1e0e5874f05da 0x56e32881ad0ca9 0x6a627289cd09c5 0x138a0d6c0c9103d) (w 0x1484285850913fa 0x28a4263820a8373 0x1f6402a81830e9a 0x6c43de41bb8fba))) (q (q (w 0x2c0c08589026e 0x1f0c00b80231552 0x1c5402f89408017 0x1c8443186f10746) (w 0x3bc047802d1612 0x8c005865505ba 0x1f743dd87cb056a 0x1284027801f0f86)) (q (w 0x7c192850b0372 0x6a2005c3810a42 0x84034405f93fa 0x1a209bc97b119a) (w 0x4dc077830f00ea 0x293c32a406993fa 0x1f2203acb8b02e6 0x88403a8ac30ac6))))) (q (q (q (q (w 0xb7c0478848826f 0x27f409b80690f92 0x1eec3ee87c30a16 0x7c29087cb064a) (w 0x3ac252408f8016 0x199423b87230ae6 0x2e290800b011e 0x2e2c2b781d702ad)) (q (w 0x14842ea852112f6 0x3ae2848114811f 0x7dc09bc9150b51 0x1dac09741578642) (w 0x1f743ec88ef0f66 0x25ec3fb8156825f 0x23c25284a100de 0x7c2908325025e))) (q (q (w 0x2f1a047c3810016 0x4be3938867136e 0x142443c83fd09bd 0x2e2c0e5800705a6) (w 0x114457b4157804e 0x23ec1fd850909c6 0x1fdc0e685a90b4a 0x1bc1108027025e)) (q (w 0x1294250839d00ca 0x6ec15e412f8a42 0x4bc3e1815701da 0x1bc1c5839d00ca) (w 0x7c25282210942 0x196047800b0a42 0x15cc0a088771549 0x23c032866508ee)))) (q (q (w 0x1d2005c5210016 0x12841d0806913fa 0xcc0608b7e80cb 0x1a61bc84e50067) (w 0x1f2c016841f0ddd 0x172c1bc8bc680eb 0x1c9c0ea86710382 0x1f1432d408f8a2e)) (q (w 0x5bc201802a81db 0x56c2bd82dd1716 0x1294250806f0716 0x1d5400f87c30a2e) (w 0x1f6407687b30ed6 0xe34047853500aa 0x2c28b81150a22 0x57))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15705309293),(1,229256563482677),(2,224854557343762),(3,6936818039963805515867),(4,7822230220957952434325),(5,139103322153152),(6,990909029500231842),(7,10920801280799883444249),(8,7121258459103539544200),(13,9297636448042536738869),(14,13578406981847363199015),(15,139102516674741),(17,1474617),(21,9335011877981712244826),(22,1387214250426466324),(23,222656339492894),(24,71637488766698568652390491),(25,8892393622245230207066),(26,68726859194421),(29,76473413586243699258851481),(30,767606243337821438198818209813),(32,554655172902191366988498681918),(33,9298244509867460689985),(34,1013427027637010588),(35,905329640121639065),(36,106663500800149),(37,71939794188725254859743413),(38,563009333156814898),(41,72844569826326987182211224),(42,1917037),(44,1072083882451229714027357880345),(47,70730277902156331763277914),(48,11585555198359194009659),(49,5192893616666457114417263889784922),(50,5132043907441508896896952552325269),(51,72544293987534709626052761),(52,72846488553451071154380890),(53,68723839246374),(58,7084360425569815855124),(59,116558635663509),(60,14094942972207491194952),(62,767546400845654216603720802329),(65,106663500783767),(66,574472188128094590635777269913),(68,954852741670437013),(69,107212988154007),(75,1139539912636825793),(76,9335110964320407085237),(77,869297544567668884),(78,131953878958174),(80,1058467972988395610),(82,4058720595963598495770),(88,37782916787569079714537522),(89,59380809097278),(90,87421711769690),(91,115465624074351659293458462),(92,873787398689087578),(93,102814874558554),(94,47),(95,72846082585455016682102953),(96,102815008776282),(97,2271840344760544990017418254688292),(98,22971509232241996432949276),(99,7084396500551826866324),(100,23576378033471526839533598),(101,1071986469458436186),(102,76473265967248516238876825),(105,14943574136288721772588),(106,127242837098200336062226461),(108,37782510954689810357551133),(109,762596454446163486473525157912),(110,869297544567791779),(112,208915598417965),(113,8892389092256921264297),(114,4077044138032309269212392134959157),(115,72846082666534654589804701),(117,1013430876733243482),(120,626470506366910819328014418073),(121,7083973095108590845994),(122,1139541012148396221),(124,53171067135856878937267553862729031704),(125,106389051217826614904086559),(126,2974053),(127,1153060607727730778),(130,122060555370571),(131,1720545485716340767),(133,102261964128338),(136,72846082607973014214877320),(137,7527118359970660556956),(138,999920077851131994),(139,139103053381722),(140,72846451614928575923609761),(142,4787230565080937023368633322389594),(144,1139543211976958059),(146,15034024021),(148,29319329160039565072105505),(153,23958741033),(154,12886147129),(155,1062978718099087530),(156,945862663464465167591768809522),(157,53174312725014208473401163096372215840),(159,1139540462392672428),(163,626465367841733025260042100892),(164,139104395993269),(165,122059415421078),(166,139104396075201),(169,1139532213303607386),(170,127243611901989327611797573),(172,15679957665726782013475),(173,9335061428572729606300),(174,1053945679448416410),(175,6789212563826541928584),(176,533621239635716111398738916394992837074990),(180,70730425097757619909099590),(181,2804202359321729925138),(185,9335133493864758345900),(189,52178243255081260602010120081843200026),(191,210019607330926),(193,16108044399),(196,8892344070555909496985),(197,12886278201),(199,886399223160752763810911338514),(202,9334867747948685631636),(203,7121258451955640090760),(204,1751943140833026114),(205,179775386009630),(208,562985141820366889),(209,123709890592858),(210,37781330218940710731005972),(211,122059347935322),(213,8117526758670178992284),(214,60149858993931806174089361489316298782),(215,1013427026294808729),(217,123708951306390),(218,596758735206785338210514182297),(225,77380144848939821116498073),(227,117105370767401),(232,77380144655277889911382176),(233,68726657818669),(238,4888645092304594839544334516707504),(243,15385147566257502584885),(245,1139539909750784111),(246,15385575460448502251579),(248,72846082666519809907663001),(249,8781713157804248031390),(250,869299194237984811),(252,1067459227311104173),(253,107605171150514407843627042),(255,9335137999112310694041),(260,115456548208702953215082526),(261,4169459615998178639925),(262,1751961284318208030),(264,10995047629754472947746),(267,106115020071065),(269,15704006697),(270,6308905019),(271,1085497817156591772),(272,139102516781257),(273,7527140876318724554900),(275,873797844385079445),(276,8892407114352817414297),(278,103366643802266),(282,13577312605488443564077),(286,13245145081681667309604),(287,11274821689),(289,15033081881),(290,14463967782176620527662),(291,58829576773673),(292,596755109167304350809791520921),(297,1711436583582261277),(315,93091900048575592447320089),(316,9335137992515777994921),(317,990909028694925477),(326,37782916796561984915439641),(327,1724912745901768726),(330,118790096345335697382801426),(332,1135028616360730715),(333,562999986905120818),(334,14228717637),(336,435612608831307284129298563801646962671640),(337,139102516314202),(350,1053963273379463258),(352,990902981179383898),(355,1139539362880897114),(357,69289822794226181980256896953078087724),(358,918837140468826260),(359,9445602263834016809135),(360,1058449279075852442),(370,229254281846834),(371,1153060608667033690),(373,208915598368813),(375,792374714829109685930913316909),(377,37781330218940710731005988),(382,22971952030670855738851356),(383,959372285894271129),(385,10182981076687983411221),(389,112162871140533),(392,28253708326),(393,112163139592373),(394,8781713157801966272602),(401,76171108344352201986490524),(402,1572927),(408,1396151622371262511),(413,4169455089303907696658),(414,8892344070555909496992),(424,1067474619869798548),(427,13422567509),(435,579420015623457150648560607285),(438,77380144655278989490167977),(441,1139539913442238657),(444,129206375243866),(445,1459212463790161989),(447,3947895999838510579744),(450,4612100394677445238834),(451,1747465382211715100),(452,129758144315503),(454,14966702170),(458,76473265823117933456728228),(461,51681409015830),(463,189338726827786425427171017350074506962207441454522421),(466,1630414673122525291),(468,23891517517),(470,1032471312683530551535730122781),(473,1139534415682682970),(477,1752110267875467310),(478,12765628835850292469837),(480,208915598319661),(482,990902981246558298),(484,130304477405357),(485,11585118260682169860122),(487,563009331411771418),(488,8892267502764704694441),(490,170428262187046),(492,8892344063958369771673),(499,51682549964853),(500,8154307660125180305565),(501,117110941851801),(503,918833841128644764),(504,26642759731),(505,129206240960602),(506,990909024399007797),(507,129206509461594),(508,14966972506),(511,1927014624208911946697199283691557),(512,419242000676267537638281768333775263219730),(514,479136183784248837468310938684132927176729),(517,1153060608600146107),(519,27506087941517068296691743),(521,128452353245149422426865732),(525,1080994218401947820),(526,1139543212648046773),(533,1058467972988379226),(536,1657386792527847503),(537,3947895998738730311705),(539,235231277369251942769885536290),(540,563010433809391707),(542,436899195996487721),(543,68726724984868),(544,4169450608248497070153),(545,1247513591066845202),(546,1058469622255837274),(548,77380144799395826833367193),(549,1630362445917413455),(551,856683827105006559096050303002),(554,999920076105949274),(561,15952379017738504635807383276040265762),(564,1139541563380555949),(572,239462111712264469002336358348481760792121526676840466),(573,508965586127536169),(574,123709890928730),(586,13577312605488443564073),(597,508960090314416178),(598,8892344063958369992840),(602,14228717720),(606,9298167940975871361115),(612,123709890863194),(617,856739739850376759401481920540),(619,8301940156211544694937),(620,72846488364281742715338916),(622,1085480772847411358),(623,122060556288090),(624,210019539624043),(625,122060555894874),(626,120959836307546),(627,139103322218586),(638,1769967986112372780),(640,495431697098514458),(644,15101321306),(646,123710025097306),(647,123710024704090),(649,139103053652058),(650,121510330736730),(651,139103053717594),(652,121510330343514),(653,139103053258842),(654,873801142919979098),(662,8265136757101452034139),(665,563003285439881257),(668,562985691710398505),(673,3579078213603831488537),(674,126039298403418815427469397),(684,59379131383858),(691,596758434229893701691321483425),(709,6815642328223758437716130326216744),(720,8892344063958034350233),(728,24025899055),(732,195720653479981),(733,3416427),(735,68723839246356),(736,500954797045618507106596179415814493233170),(744,229262402215986),(749,1720504262822486110),(756,35738087759913),(757,199019188805706),(761,8892402623947866644649),(768,8707921654269074694314),(769,112161730027669),(777,68724980195381),(779,7121285485099551572116),(780,105565599891538),(782,1062978718233215141),(783,37782510945674365168451609),(784,4169459615447751761993),(785,210013029670959),(786,8892398120349648781472),(787,70125113998057619821199513),(788,15034122440),(792,9335110968168697733273),(793,14315177831297999798312),(796,28991701042),(802,72846082535912671599206553),(809,1486237360290619461),(825,213859441066002),(826,213310356422684),(827,216058464321554),(829,218257487577106),(831,220457182003228),(832,224855362748446),(834,7181418534),(835,23958765630),(836,3547457),(838,1486240109874995269),(839,1396151622773940246),(840,3449141),(841,217708402933788),(843,222656205258780),(844,1062180362358285082164988190740),(845,213860246470686),(847,217708537167902),(850,72844901930781155104465056),(851,34155733423786130577694753),(852,3252501),(859,32039412254177979615510556),(862,15384809760547429187619),(865,28454830130),(866,28253503538),(869,3383643),(871,3219749),(872,3252517),(873,6862999512079604842516),(874,8892344059559786389657),(876,3481897),(877,24361189426),(878,3186987),(879,3219755),(881,3285291),(888,3416373),(889,124828527693208639886811218),(891,3547445),(894,3449143),(896,3547447),(898,3383611),(899,3416379),(901,3416411),(902,12483018834),(903,37782326334113491792052244),(904,7181221950),(908,93090424430650735255265330),(909,27985068082),(910,3219787),(911,3252569),(914,3252549),(915,1153060608600088763),(916,25703366709),(918,76473266012291109381177531),(921,495455339819909182),(926,8892344070555104092313),(930,9445872505652732403868),(932,3449173),(934,62129588224062),(936,1342130966160039973),(938,15034024088),(940,1085498367852109997),(941,25703596073),(942,3542202753600092225566),(945,3514721),(946,25636356155),(948,3416421),(949,3449189),(950,60480387858500),(952,4169446090902021226537),(954,4362461225),(955,6308880457),(956,3383659),(959,3481963),(964,3481969),(965,210019607330910),(966,27716632626),(967,195721459228740),(969,1630365194763722826),(970,106389051217826614904102937),(977,990909029768667298),(983,1523763),(991,105565196886077),(992,27203708975719462916603922),(994,1917039),(999,1769983380348567580),(1003,6369414459848786694579663816376346),(1005,34156213169747981628776489),(1007,1135035761844191300),(1009,117111143178393),(1012,68725651447885),(1013,215509513912350),(1014,2877989338365145890834),(1015,351317057436106770),(1016,1711436585125814325),(1017,25636487227),(1018,869299194237984922),(1019,139104127639708),(1022,196820165550118),(1023,216059135492124),(1024,2878034374362090684444),(1025,96717644530288698027581469),(1028,33852911673072115048087580),(1031,113262651236539),(1032,195720318197833),(1033,3481959),(1034,495430047629721638),(1036,563010433741979690),(1037,4612181473215237333045),(1038,1630371791967707210),(1039,1630365194897940522),(1041,195717633581091),(1042,486438793239928882),(1043,195718774595620),(1044,3383655),(1045,4612100382032457539620),(1047,117279381815224517718802460),(1048,1153045213624926367),(1051,25638518863),(1052,3383679),(1053,2509009424744045682708),(1054,139101912703165),(1057,72846488341756047795757220),(1059,60478642864169),(1060,25636511803),(1061,3416445),(1062,139104395894977),(1065,382851052330197017),(1066,1711436584052072507),(1067,508966138702184496),(1068,1139515171880214682),(1070,13422469189),(1071,196828689416230),(1073,25636233278),(1074,122608432963758),(1075,120960574922953),(1076,508966138702069819),(1078,113262516822174),(1080,24025899046),(1081,24025899078),(1083,139104396091548),(1085,37782326334113491792052260),(1086,1071986469458215077),(1087,25636356175),(1088,1153060607593291957),(1090,869297544769216676),(1091,77380144655278989020307616),(1093,25636356161),(1094,1135012671696781404),(1095,563010433809350718),(1097,1013423178809458849),(1098,1153054010859290831),(1099,1139516820946329748),(1100,77378779596215884910428319),(1101,1067474072261730452),(1102,8781713157804315213980),(1103,12885368885),(1104,1153060607593291933),(1106,121510263562434),(1108,959378883769442473),(1109,15906545869),(1111,369330907532165158),(1112,14228742341),(1113,32342123319906909152313362),(1115,856686849419560108617013616683),(1117,123709353795741),(1118,1711436584052072501),(1119,208915598762076),(1121,37782916796577929981739082),(1122,208924121587772),(1123,195720251088973),(1124,1711436585126076501),(1125,208922913775708),(1126,1058449279075770522),(1128,24025849894),(1130,13577312605488510935113),(1131,918840439607877786),(1132,1396151622572638230),(1133,918837140468916378),(1134,28253716516),(1136,24025849926),(1137,1603343596932210761),(1138,25703579684),(1139,1139533865322889311),(1140,210014305083486),(1141,24026931399),(1142,27985068067),(1143,210014305083454),(1144,62129655603279),(1145,9445872508402115453085),(1146,11585393046780497068058),(1147,24025874467),(1148,3449191),(1152,24025874473),(1153,369329258264723494),(1156,15385543854984278720548),(1157,8892344074954492879025),(1158,1387144423384981540),(1159,196820165550150),(1161,1396149973305196582),(1162,13624737989),(1163,563010433742258268),(1164,7822266265150013268120),(1165,1396149972701093913),(1170,1603343596931948585),(1171,210014103412795),(1172,508965588275281993),(1173,62128715874354),(1175,369330907532165142),(1178,15101321390),(1179,11363464597822077575204),(1182,170428664864809),(1183,7822248249101095469207),(1185,139103322218668),(1186,139103053717676),(1187,172627352576026),(1190,77379554490085664697450649),(1193,5192893617573557325527650999599297),(1194,1711436583984865309),(1196,1058450378654703779),(1197,25636462686),(1198,14353287317736309506113),(1199,8892393616748611903657),(1201,1711436585126076507),(1202,37782326356634788933599264),(1203,72846082535912671397879968),(1205,116560313409685),(1210,1139534415548391605),(1211,210013230948383),(1212,25636380703),(1213,1139539913106489500),(1214,93090424367598141247471652),(1215,7158151941202637955222),(1216,1711436584387518493),(1219,1139539911093215405),(1220,132507057873052),(1224,37782326356634788664942617),(1225,1153054010859184288),(1231,96717644530288698296016921),(1233,25703366706),(1234,52178243255080958149180773441946755098),(1235,1966191),(1237,139103993340097),(1240,8032611661429480801512135193804826),(1241,27505866598602031528951835),(1242,1153060607123529834),(1244,170428262187030),(1247,27506124907062259125338139),(1248,24025849897),(1249,15385543854984278720553),(1250,218259165700130),(1251,213860716535842),(1252,210014305083451),(1255,1153060608599883932),(1257,1657386792662081613),(1260,93090424349583742737989661),(1261,11363577187812761837597),(1262,96717644530287048760139807),(1264,231452902449202),(1267,216059739791394),(1270,508965587268452402),(1272,1801489334609272867),(1273,196271215050812),(1274,563009331411722281),(1275,195721458720809),(1280,104575662488404121520398365),(1282,1400688209763508283),(1290,1711436584387567645),(1291,96718677692073663306997785),(1292,27716886587),(1293,1062978718233223331),(1294,8744810636617775857818),(1296,1153060607929000124),(1300,62129588387908),(1301,9445746397716005003417),(1306,12765570287955625025562),(1307,8892344074404200194208),(1309,25636331599),(1312,1765463285496799278),(1314,869297544567750809),(1315,1468216364308684869),(1316,1342104577746755623),(1318,104466155413658),(1321,25569361988),(1325,139101912670389),(1330,3136257265096450080786),(1332,25692736060538478311809058),(1337,869299194237984938),(1338,1139516821349032106),(1341,1396146674166128665),(1343,14093744867360509378590),(1344,96718677547956825762471984),(1348,11806208975238511042597),(1350,1711436583985127484),(1353,27985092627),(1357,25636462654),(1358,210012828319775),(1366,1396151622773940262),(1370,9445818456959444811977),(1372,1153060608600146101),(1374,139104395993275),(1379,1139515171880214698),(1381,120960574726297),(1385,1711436585126027349),(1387,208915598680141),(1388,195721459228708),(1390,96716463925156082222358553),(1396,1711436583582310429),(1398,1153060609002922204),(1399,13624737991),(1400,210013231210561),(1402,563009333559517249),(1403,102265185853589),(1405,7382507561),(1409,210013230997535),(1410,11216124833512066236456),(1413,25638518831),(1418,1071986469458370723),(1419,1139540462862295221),(1420,11476992165),(1421,170428664815654),(1422,1711436585125765173),(1425,25636380751),(1427,1153060607593291963),(1429,131405465313438),(1436,11806479210458210852889),(1439,563009333223899186),(1441,563001636642365499),(1444,495447641560694834),(1446,495455338343505990),(1447,563010433809129531),(1448,1630397080735154283),(1450,563009333358198849),(1451,170428262039574),(1457,8892344075503913148569),(1460,13893099706),(1462,9445872505651323117724),(1466,123709890928812),(1467,382851603293855774),(1471,132507192090782),(1472,196270409736254),(1476,11544002637),(1477,139101912670395),(1478,112163139592379),(1481,1058459173606678686),(1483,1153060609002799285),(1484,8892398125847408255189),(1486,76473450412163558012264601),(1487,8301904120816382165140),(1489,123709353722004),(1490,1878069771338784859),(1499,8707921670213134147747),(1515,72846562344933714600403120),(1519,37782510954681564423069721),(1522,129758144225455),(1526,71335294173754012357468323),(1527,2064624),(1529,27918057534),(1532,846776247090618516),(1540,7583834153),(1543,121508182917277),(1547,8892344075503443386521),(1548,1711470125062791260),(1551,15034122392),(1553,122059079508120),(1561,105563922063512),(1566,1468225710895726663),(1567,1878061525001658410),(1577,1058458075168858268),(1578,77380144857965713075740845),(1580,940872212367848200135101497388),(1584,5192893616666457123424463413010607),(1587,1139540462862434485),(1596,68723839180841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a047c00b0ea9 0xe4c1ef845b09da 0x1a4434482ef0542 0x9543d987b50f72) (w 0x1f2c011832515e2 0x1f54047808d0f86 0x122c3e680550fb2 0x3b6015801f0016)) (q (w 0x1a44177848b0541 0x1ee434482550f66 0x8c3e587c315e2 0x1ef40b18842825f) (w 0x73c0a0c9c31212 0x4bc2018b8b027e 0xc9457882550f62 0x1c9c33885cb0046))) (q (q (w 0x2c3ea87c30f96 0xac076808f011a 0x2454160402b803e 0xac28b84a50942) (w 0xf44ee8442811f 0x1bf41d686890072 0x1ecc3d887b90736 0xb7c3c580750a86)) (q (w 0x1f2c3e4832f0f86 0x1f5424580398a6e 0x23c011801f0016 0x2e2a015c02b003e) (w 0x19c42e5865500d2 0x56a03ac5170e4e 0x219c2528b8b00de 0x128402f84a480df)))) (q (q (q (w 0x17e00f851700de 0x1f140c888b30e65 0x2c6c1f382ef090e 0x8c192880304aa) (w 0x1f6402a87c30f96 0x1a4437e86890a6e 0x14dc44587b30f72 0x1f5400f87cb00be)) (q (w 0x1cb202fc02b0016 0x502037c65f0652 0x1ec43e1802304aa 0x172c09f81cf00de) (w 0x1c9c03a86710a6e 0x1f541108b8b00be 0x17e015801f0016 0x2d428081cd03d5))) (q (q (w 0x28c57b80490c06 0x129415e822109c6 0x1be28b84a1073a 0x197c3d986910059) (w 0x1294027806f0a6a 0x1f2416f832f0a2e 0x7c3e187cb00be 0x8c01c402b8056)) (q (w 0x7c24587d50056 0x1a4a005c05f0016 0x27144d986e1134a 0x1b7433a401f84ae) (w 0x22403b8a1c8057 0x10c408481ac8073 0x17e47488ef0bca 0x6dc41c84e1158d))))) (q (q (q (q (w 0x15d43b38779103e 0x15400587d110ba 0x1be3ec87dd0306 0x17a03ac5090765) (w 0x1de441c855904b2 0x15d43b487850ece 0x1bc3e1807508fe 0x1e142f5823507ba)) (q (w 0x15d43b387690ef2 0x1543e582b910ba 0x2c3e887dd0fb2 0x2e042ba405f8306) (w 0x1f243e8885d065e 0x2c3ee87cb00aa 0xf7403a405f80be 0x16ec2e8879300df))) (q (q (w 0x17e02f87d88113 0xde405d8b8b12f5 0x1424273807509c6 0x3b63fb8314811f) (w 0x42601b80c109c5 0xda097c0b909c5 0x2ec013413f8a1e 0x142403a84e306f2)) (q (w 0xde463341419286 0x15d20abc4e700ea 0x56e2f385ad0d0e 0x2c5c4a181cf0c01) (w 0x1b120c0c30d02b6 0x16b40ab847f0f5e 0x19743d9876b0aea 0x1f4442e805f0302)))) (q (q (q (w 0x6063ee85e70016 0x1474169822b03e5 0xc3c0e780c1006e 0x142427180a107e6) (w 0x50627380750282 0x9ac0b685c10939 0x1e24413858104b6 0x1dac3a488f90d8a)) (q (w 0x11fc32e87b30f6a 0x56c0a041a98bce 0x138c05185010f92 0x1f0c0d484e70a12) (w 0x1f2c02f85e70302 0x1f4442e87dd0f9a 0xe202fc3250016 0xd440038031044e))) (q (q (w 0x1e186894309ce 0x166411a86df1491 0x16ec3c4872b10be 0x1ec43da83b511f2) (w 0x23bc38880b30f66 0x1f2c3ec88f1064a 0x60c3ee82b9077e 0x1972018c05500be)) (q (w 0x5060c180b3864a 0x8d4216814f08c5 0x231c2bb881f0c16 0x1ed43b585bb0f12) (w 0x1d3423d87b30f62 0x1554133832f124e 0x1f743ec8055077e 0x1f2c3e481830fa2)))))) (q (q (q (q (q (w 0x56e005805f0062 0xcbc3a6836700dd 0x60c3e4815b0f86 0xc43e587d90fba) (w 0x135c11f40318016 0x5e44a1406f826a 0xd64582835482b7 0x2c5c0ad827c8303)) (q (w 0x10d4266415b861a 0xe440fd41a98a7e 0x63e34d818f0d9a 0xdf4053833b0ae9) (w 0x15042668a3502aa 0x7412a81a9031e 0x23dc3628a930b82 0x302405e887310e2))) (q (q (w 0x1dac47c870b0f12 0x19743d987b10f6a 0xefc047847f0bce 0x1f743e5805f0062) (w 0x23e192800b0fa2 0x1ec1d58509095d 0x1b1446c887308fe 0x21243d986fd11f2)) (q (w 0x1f2c04787c90f5e 0x23e00587d10fba 0x11fc3d789a302fd 0x1fdc0ab815b0bce) (w 0x17c011823f00de 0x1f443ee87cb0062 0xc604782930016 0x17e060850f09c5)))) (q (q (q (w 0x2bb2037cabd0061 0x3fa047c66509ce 0x1994053c4e70a12 0x17443d881388183) (w 0x1f243d780c108fe 0x2c3e8803100de 0x1b8c358406f8fb2 0x24dc05680810ea2)) (q (w 0x1bdc0c988f50586 0x24bc429840f0e12 0x11fc3628639115e 0x2af43e482df011e) (w 0x163c00587d10f96 0x5243e182550046 0xc6018832500de 0x1be37887190e35))) (q (q (w 0x23e018830d028d 0x1a62060c30d0c9d 0x2924329805d05e2 0x1c743ff84fd02e2) (w 0x1a9c39586cf0dbe 0x183411a814f148e 0x1ff42cc8793092a 0x15d44638577121e)) (q (w 0x1dac47c85bb0f12 0x1ecc3d887b50f6e 0x1f2c31088f10282 0x2c3e887dd0faa) (w 0x1f64018818300aa 0x146c2898b6c80bb 0x146c20540ff9572 0x1002076c46901da))))) (q (q (q (q (w 0x21c416189d3041e 0x1e2424084830b72 0x1dac34888f90e0e 0x1ecc3d887b50d8a) (w 0xcbc493825705be 0x506289842a8273 0x1740188671139d 0x146c22a41479716)) (q (w 0x4e43e48141028e 0x14ec29e80ff0f86 0x17433885350a6e 0x1f7401887d50f96) (w 0x4e64d3800b0fa2 0x195a0a4c5130815 0x51c28d83c50b3a 0x19c407681491716))) (q (q (w 0x102076c05d0062 0x3fc07687c9065e 0x1f2c02e858f0ce2 0x1ada020c1390062) (w 0x740d480cf06fa 0x21cc24e84cd13a6 0x554385878910e2 0x2943b5874911f2)) (q (w 0x24ac3d987b10f6a 0x104275847f0cb6 0x1f5402e858f0272 0x2c3e887dd0062) (w 0x1bb40c0401d934e 0xfba020c02f0252 0x2e7413e806d0a26 0x17618682af17f2)))) (q (q (q (w 0x1dc04780c702a5 0x1740db82d90176 0x16ec3d78599061a 0x1ecc3d887bd0d8a) (w 0x7400580b315f6 0x1ca4059405d8f96 0x292202ec05d0f86 0x1a3c556808113ba)) (q (w 0x29a435686e1113e 0x53c0f189e70cf6 0x16ec344857b0b32 0x120c247876b0dfa) (w 0x1ecc3d887b90902 0xc94059805d15f6 0x1f543e587c50966 0xc400580010fa2))) (q (q (w 0x17dc2cc405d8fb2 0xb6433b81b702c2 0x133405183e307c2 0x1d8c18683bd146a) (w 0x1c2c2dd8a9311da 0x1ec43db87c90f86 0xc9432f821d07ce 0x14dc3e5801d0c12)) (q (w 0x2c3e884eb08fe 0x17425880310faa 0x1f543e880010fb2 0x314a000c0310016) (w 0x2c5c16c851b0a26 0x1762e58033061a 0x10629d853d0081 0x504271851b004d))))))) (q (q (q (q (q (q (w 0x206289806880db 0x1bf43628b7707a9 0x65443e8282811f 0x17845f680cb044e) (w 0xd644938027045e 0x319c38b87b30a36 0x14f40a0808f14b6 0x172c29a855d0a76)) (q (w 0x1f243d783250f96 0x307c00e800100ba 0xc43ea800b0fa2 0x27c0918180814b) (w 0x279c15780130dd2 0xcc40c8807b0f7a 0x1a241ea89b9127a 0x8743d987b90dfa))) (q (q (w 0x12c43e680a50cbe 0x1f543e58609183e 0xc9400587d10062 0x402e87c90f5e) (w 0x146c089409f803a 0x2962e58a5b18ce 0x1ec2063c5350281 0xb74063865f03da)) (q (w 0x29428983790caa 0x1f2404f82930316 0x7400085cb00ba 0xb44036405d864a) (w 0x1b62e580331716 0x84c0f0820d0c65 0x1ecc1618353124e 0xb7c04787090e2e)))) (q (q (q (w 0x31c03687c90bd2 0x182429a853b0a7a 0x1f543e58001003a 0xc9400587d10062) (w 0x1743e182550046 0x27e5c582d4811f 0x1b404f8be510c9 0x400e85cb0066)) (q (w 0x7400085cb0102 0x251c5498478803b 0x1a2448689d905de 0x1ec43dc86910e0e) (w 0xb7c32f80f30f66 0x954047801d0f92 0xc9402e87c30046 0x1f443e580010b1e))) (q (q (w 0xedc4bf401d8016 0x21941a5811b095e 0x1eec42c88cd045a 0x133c12187cd0146) (w 0xc343d8870b0962 0x14dc275847f15e2 0x1f2c3ea87d10f92 0x7400080310016)) (q (w 0x14dc23f83e68003 0x1f2c3ea87d10f86 0x14dc23f821c80bb 0x17400087d50fa2) (w 0x600e80310016 0x2e3a285271571 0x21dc60780e902b9 0x765cb830d0182))))) (q (q (q (q (w 0xc60c881c50d79 0x226a02ec6db0b31 0x80420d883d0582 0x2c9c1b982e71442) (w 0x1b600086690a42 0x20629089750001 0x26ac33480070181 0x106a003c5270002)) (q (w 0x14d419484df03f2 0x25d2047c8e911de 0x2c9a04fc00109ce 0x1e0008669000e) (w 0x19a451080f50c99 0x19a052c5210002 0x19e00080cd1356 0x31e00082211151))) (q (q (w 0xfdc2cf880f14e9 0xc1c32a897b078a 0x73c08e40cd8002 0x146c28987f7004e) (w 0x308a074c0cd0002 0x3b626f84e315de 0x185a050c0a10211 0x43fa898700ee)) (q (w 0xb641b0891881e7 0x144c01381cf130e 0xc1c07f80cd0a36 0x256407940f58002) (w 0x207a079c001060e 0x23bc2f2832903ea 0x11fc27586f28213 0x2861c680a08227)))) (q (q (q (w 0xc5c039851712f5 0x14b41f9411b8002 0x89c0be80250b52 0x28643b340259632) (w 0x1942d685750f92 0x128425286550716 0x4110883d0fba 0x7c0e787c880cb)) (q (w 0x23dc0b189d3072a 0x23e438389090f12 0x1ecc3d887b5090a 0x14dc0ef865b1256) (w 0x19428b8647128a 0x8c12a80970bce 0x1f7400089b50076 0xee2c787d50f86))) (q (q (w 0x16e44ed89c7105d 0x1dac34886c50f12 0x20543d987b50322 0x3a43e483391092) (w 0x179c12a87d50956 0x1f443e180230fba 0x179c0e3403b8076 0x3a63de87c30fba)) (q (w 0x1f440c6823d10e1 0x1f74011825501d2 0x1f0c01d87bd02da 0x45429a89288077) (w 0x145c3ea87dd0f9a 0x1f543ee87cd0882 0x1cac0c8867681d3 0x121c24283b50d0a)))))) (q (q (q (q (q (w 0x23c43ea81690a6e 0xe7a08ac0550fb2 0x19432a80210562 0x20f408a851702e6) (w 0x82c07483bf0442 0x1543e187dd0002 0x122c01d87d90306 0x12ac072820a8043)) (q (w 0x1f3402a87c304aa 0x1f5401087d10c42 0x1f7401d81830fb2 0xe92032c0a50043) (w 0x20943b380750ef2 0x19a4053407591c6 0x3245a440a78002 0x112c3c9807d086e))) (q (q (w 0x214c3be839103ca 0x11fc02e86c50ab2 0x19c3dd8a7b014e 0x21c447b80750f9a) (w 0x22437d87730b62 0x1f0c3ee802304aa 0x843ec818300aa 0x44d580650fa2)) (q (w 0x1ebc41240218042 0x66a032c7d10f9a 0x14fc2a08a47037a 0x42c2ac805d13da) (w 0x1f2403283bf0f5e 0x1f743e8800708fe 0x27c0c187d900aa 0x433480078016)))) (q (q (q (w 0x494005c0a50042 0x11c60f40658fa2 0x4010800b00ca 0x194063809680cb) (w 0x1f32033c0210002 0x17aa03ac7dd1252 0x239c3c283dd0b76 0x1f743e6807511aa)) (q (w 0x60c03280c70faa 0x2c03380550fb2 0x9e425a400b8042 0x45c45040218002) (w 0x19617385d710ee 0x19e00081210fb1 0x3c2010c0210015 0x1d6000814503fe))) (q (q (w 0x2c03a884d0041 0x1d660f80218002 0x18a203ec3570fa1 0x199c0ff81c30042) (w 0x213403a80010016 0x2005c0010016 0x199c0324021909a 0x91c3ec40658002)) (q (w 0x1f443e1800b0f7a 0xee0a6803a80eb 0x1e2044c00100ea 0x23943b388290ef2) (w 0x1f740c189250fb6 0x1f5402a87d90042 0x2c3de816d0112 0xee000803b0f86))))) (q (q (q (q (w 0x420e86670039 0x5ac0c38158803b 0xf8c05680ab0fda 0x280445b84cd099e) (w 0x17dc2fa8753077a 0x1f2408586c50d86 0x13ac23f85370f5e 0x1ef401d8065003a)) (q (w 0x763e887d50016 0xe5c2dd8b510595 0x215c51487b10466 0xc5c275853711d2) (w 0x2c3de80010076 0x743ee87d10faa 0x15dc07e810880f3 0xe4060408991ca))) (q (q (w 0x1dc42c836111e6 0x58c522827d0506 0xe600083170112 0x278454981650f81) (w 0x117c3d987b111ca 0x21a44e4874d08b2 0xe43d787c90672 0x743ee818300f2)) (q (w 0x1f5400587bd0076 0x763ec80550fa2 0x3cc385832917e5 0x225c05182ad146a) (w 0x14dc3e884eb0136 0x2edc01240398002 0x85c52287f70a5a 0x2c01c8c1f0c62)))) (q (q (q (w 0xec000801d0faa 0x5dc01288968073 0x45c28d82ad148a 0x3fc06680f50c8e) (w 0xec00580010072 0x1d6c4244025803a 0x2c3ee87bd0bce 0x943e48001029a)) (q (w 0x4426801d803a 0x23e40cf885e804b 0x23a442b87b311ca 0x1ef429b80250fba) (w 0x1f6402a87d50016 0xd840fa8598804b 0x58c3d888850b76 0xb1c2f28089011e))) (q (q (w 0x220432a80550fb2 0x9403285170fba 0xec00e8001062e 0x264005809c804b) (w 0x740008025109a 0x46c15140398076 0x943ea80390a6e 0xdba00ec03b003a)) (q (w 0x964078037027a 0x7201cc0670039 0xe601c80011356 0x400e89ab00e9) (w 0x9d415d86628077 0x17ac027881f098e 0x1de437b84a50306 0x1dc43b3876f1072)))))))) (q (q (q (q (q (q (q (w 0x843ee806d124a 0x26d43e4816d04ae 0xdcc59387bd0f86 0x19a4005803b0a42) (w 0x1c005c001003a 0xe4000801d0cd2 0x600e800b0102 0x1e19285390f95)) (q (w 0x1d9c377897d0af5 0x1c3f0400b8f1a 0x46449a40078002 0x7623b8ab50ae6) (w 0x15ac271866b1865 0x862848477156a 0xce05d89890065 0xe617c816f087d))) (q (q (w 0x6d201dc5070fd1 0x1f0a032c2510562 0x43c045406784aa 0x12bc2b48571114a) (w 0x11fc1d5850907a2 0x16b42f085590eda 0x11dc335895f0be6 0x1f2c19281a480db)) (q (w 0x16c41d87bd00da 0x1f443e187e10f76 0x1e3202dc00100ce 0x15e441d87670922) (w 0x1944af406d82da 0x10941c4857e80eb 0x1f7c03783a70ee6 0xeac3df88b10706)))) (q (q (q (w 0x4c1ec807507b6 0x16c03687bd0b0e 0x11dc3e887c30fc2 0xf4202dc00100ce) (w 0x5b43de85f311d6 0x1bbc45e82730f96 0x1c6c3c687730f3e 0xe2c247849b092e)) (q (w 0x1f443e187e100b6 0x16e000806708ee 0x19e24c84910709 0x1c3c377848d0f19) (w 0x1f2c3df806704e2 0x19e00087c30fc2 0x1d65cf807b0515 0x11fc284814b034d))) (q (q (w 0x9c400486ef0f1a 0x1d4027896b01de 0xca416e806f0df6 0x1b43de86d50892) (w 0x12d43e1866b04aa 0x95403340098fa2 0x1f0c02d829d0012 0x27cc2bd40098fa2)) (q (w 0x22027c0010fc2 0x5b406140098046 0x1a44139405b8a66 0x232c00587a50922) (w 0x57c0b185a500aa 0x19400982b10c4e 0x1ef42c382510452 0x1f5427f860900b6))))) (q (q (q (q (w 0x307c12a834f0fc2 0x43e180090fa2 0x1f4400487d506ae 0x10c3e280b28017) (w 0x13fc45e879f1072 0x1f543f087c30fa2 0x2c00087cb0012 0x59c3f640098046)) (q (w 0x16e0b788dc8017 0x26000800917dd 0x1fcc2cc81e505f9 0x19ac630893480cb) (w 0x11dc4a9801c80cf 0x1be00e8b9900db 0x1b42b3889916fd 0x2dd428f85cf049e))) (q (q (w 0x19ac037406d803a 0x18b423784dc80df 0x16343358b7f0c56 0x28ac55a80ec80eb) (w 0x2e3203cc47d0a12 0x20633584490312 0x50c18280670c49 0x15da044c9890a46)) (q (w 0x22e2e4864103de 0x69a00fc485003d 0x203c1c6808f87ee 0x25e01982d5045a) (w 0x1a628a85cd00d1 0xc204cc03311ae 0x1a5c4e286e502ce 0x1e2018c2550d26)))) (q (q (q (w 0x15c38740798cd6 0x15e17482570a0a 0xa5204dc5c90f9d 0x1e94028816f0ed6) (w 0x26c32086d3087e 0x1f0c3e482e900ae 0x5ea028c0010fc2 0x1c3c43d8705019e)) (q (w 0x26c4c085050f3e 0x15e17482570b92 0x1c141e580cf0605 0x1e943cf87510d8a) (w 0x15c32086d3087e 0x1fac35486e500a2 0x2c2c4bb869f005e 0xba43b987b1106e))) (q (q (w 0x1f843e482570006 0x23a028c0010f86 0x264019880f07f2 0x9a41bd857880af) (w 0x23e385876909a6 0x1c6c1cc88231389 0x1c943b4808f05ca 0x202407d87ea811f)) (q (w 0x1ec441b8b0b0cbe 0x14dc04787610ee6 0x6c33f86b90d26 0x18244c086430136) (w 0x1f5427782b90b1e 0x43f085c70b92 0x2664bc87ea811f 0x12e204ec8390136)))))) (q (q (q (q (q (w 0x13bc1048561025a 0x6c00085370fc2 0x6e4bc869b0e96 0x1d8c41b8b0b013a) (w 0x1e7c3d488f91072 0x1f842e3808f0f4a 0x43ea858f0c12 0x2663ff8098811f)) (q (w 0x113c24381010fd9 0x1b2c203838f1186 0x43f089630f3e 0x27400d8098813b) (w 0x16c2bb857502ce 0x17e42fd865f0ed6 0x10e43b087b10f4a 0x14dc0478ba512c6))) (q (q (w 0x122c2c7805100ae 0x18243ea87c30fc2 0x292461f401b8002 0x15e4ad86850f62) (w 0x207410a83110ef9 0x137c3f583dd0e66 0x15c29a853b0a7a 0x13a434b87ff0dca)) (q (w 0x74c56b88bf1302 0xffc32d405b8872 0x15dc40e85991616 0x23e43bf88390f1e) (w 0x1e943d3879f0ed6 0x1f140e9803500b6 0x1f8400d80550fb2 0x6e00087d50f86)))) (q (q (q (w 0x19ba02dc0010fc1 0x45f7408f8002 0x27600083228133 0x231204fc0011119) (w 0x43ef40a58002 0x10e0008042814f 0xa62056c0010979 0x6c00440018002)) (q (w 0x17c401a401b8132 0x1f0c02d87c900a2 0x2b5c4c087fe806b 0x1a2409d40518782) (w 0x14406c87ab08a6 0x4a43f585e10cea 0x2c8c311865b12ba 0x171c2e485ad1606))) (q (q (w 0x2c2c003804080a3 0x293447c86890652 0x22f401387a50f56 0xcc27184e90a32) (w 0x14429a853700d2 0x1f2c02d85c90b8e 0xc9454040418c12 0x2c2c34d86e70476)) (q (w 0x1eac0b788f90d12 0x27d43f8843f0f4a 0x16c5918b030082 0xf2020c6090f96) (w 0x1aac192802d133e 0xf0456b89810cfe 0x1a4437e884b0d12 0x1043d987b10f72))))) (q (q (q (q (w 0x1efc3e587c30916 0x10dc4ad402d80b6 0x59c47c88391616 0x206c40c87a50f3e) (w 0x29c3f8843f03a6 0xb402a87d90f8a 0x2424580350572 0x16c3df87cb0f86)) (q (w 0x2643ea801b011e 0x27144df89b08037 0x1faa016c257167e 0x20dc5858339153a) (w 0xd600187730f62 0x1ec453d88370d35 0x1c6c3808813007b 0x1faa020c6390d86))) (q (q (w 0x1bec3d8887f14f6 0x1eec0208031097e 0x2f40d087bd0102 0x19d401a87c904aa) (w 0xd3c31e84fb0136 0x1f742e385c90b1e 0x7a01ac05b0b7a 0x1e7c0b386c50e0a)) (q (w 0x306412b882b0f4a 0x1463e1805b0f92 0xc437d87730079 0x19d405e82550082) (w 0x163412781dc8063 0x1eec0408a2b129a 0x190c16e80670062 0xae42c7805b12aa)))) (q (q (q (w 0x36a01ec66b00da 0x1fb433a816704ee 0x121c24281070d36 0x23e43628839106e) (w 0x1e943cf86910dfa 0x14412a80bd007a 0x163c3e1848b006a 0x1e42e385c90b5a)) (q (w 0x6c02d85bd0fba 0xea400f40358012 0x1dac3628705005a 0x20dc585816f02ce) (w 0x1ec421f87a50f3e 0xc1748b1d0ee6 0x2e34033400384ae 0x7e33581891456))) (q (q (w 0xe2c7800300b5 0x13ec00f80310f75 0x163c02d84e909f2 0x20dc005401f8f92) (w 0x23e441c8577020e 0x121c242876b0dfa 0x18fc59f87a50f3e 0xe412a80bd003e)) (q (w 0x1f0c03c800300b6 0x26401a80090036 0x29244e2805c8007 0x1b7c12a833911ee) (w 0x256c2a08a410d3e 0x234441b88e11616 0x15403c87c51536 0x1f640f387b10ee6))))))) (q (q (q (q (q (q (w 0x122c3e1855500b6 0x6c02d80550072 0xc04c80090f86 0x2e23e83f48007) (w 0x212c3208955070d 0x1bac11d8a810e2a 0x2c24289c50ce6 0xbcc0c8803f02de)) (q (w 0x2f403585bf0c26 0x16c192800704aa 0x182400d80090f96 0x16c3e180030f7e) (w 0x1e3ac889c8007 0x9a001c0030131 0x13a408240098a32 0x212c2dd863f0b2e))) (q (q (w 0x19ac23b88308017 0x74449a401b827a 0x7e3358c17028a 0xcf42b6890b1131) (w 0xb62a6813d0cd6 0xda001c0230005 0x68a011c05f088a 0x1f5a018c023039e)) (q (w 0x13ec33a89b30dba 0x99c001403589f2 0x2f5c59580528073 0x22ac13d813d112a) (w 0xdb444384750a3e 0x94439e82ab017e 0x2dd40d5403d8006 0xfe001817902ea)))) (q (q (q (w 0x51415680630ad9 0x10600185090cd6 0xde4160861d0501 0xa028c0030a2a) (w 0x994339400d801a 0xc0a2819680bb 0x68c097802680bf 0x3dc01b8b930392)) (q (w 0x168c3ae837907ee 0x17842fd80cb0b4a 0x15540bf878b10c6 0xcb456e406b8a12) (w 0xa2c03f87ee8103 0xa047c25d1226 0xb8402c40a79596 0x88a02cc0a909ee))) (q (q (w 0x137c03b80b506f2 0xa03bc00309c6 0x7cc05c40b3842e 0xa0a05ac0cb016a) (w 0x9c04e81cd0092 0x168c1bc85a5016a 0xd2024c0030196 0x13ec27c867500ba)) (q (w 0xc0f88644806b 0x11d41248a3680bb 0x17408f834d0626 0xc0a286d50c8a) (w 0x4f419e88a880bb 0xf40298b6910da 0x94433588bb007e 0x224a01ec00300ba))))) (q (q (q (q (w 0x2fc4b38b690456 0x4fa01fc0030626 0xbfc00140538a1a 0x2d60d78002813b) (w 0xc1ec85870109 0x2e64548002810b 0x25a05dc3eb0005 0x137a04bc0030602)) (q (w 0xde446d40bf8a12 0x8e01984e50046 0xcc116803105b1 0x68c01180028063) (w 0x30615680028047 0xa061c2ab0005 0xc0400140c782ea 0x32e18480028193))) (q (q (w 0x5c2066c27f0005 0xe415440cf8072 0x36e13e800281b3 0xa038c0710005) (w 0x1a94001407380e6 0x3a649f800281cb 0xa076c30b0005 0xc4c00140ef8fc6)) (q (w 0x3ce166800281e3 0xa07ac9670005 0x4400140e381c6 0x3de01c82fc8023) (w 0x31207dc3510005 0xf2400140c58072 0x11e023800281fb 0xa07fc8bb0005)))) (q (q (q (w 0x29cc00141018fea 0x37606e8002820b 0xa083c73d0005 0x44400141098c2e) (w 0x4461b68002821f 0xa08ac7a30005 0x18c001404b8096 0xe601c80648007)) (q (w 0x19fc4f881510e35 0x15dc04583a9018a 0x212c32080df0ed2 0x19628a811480c7) (w 0x22e1a181d50209 0x3401381cf026d 0x19ac036400d822a 0xb6044802d00ea))) (q (q (w 0xb6405081cf0011 0x1a401980ed045a 0x8601080ea8013 0x203c0848073000d) (w 0x1e3ac804b162a 0x37405c851f0229 0x37403280b88067 0x42403989888097)) (q (w 0xc2032c759000e 0x142011c0230196 0xc606180b90b9a 0x2a6c44780630f61) (w 0xc43ec80550f8a 0x67424587c90672 0x25dc400403180b6 0x1ecc4fb8ad7142a)))))) (q (q (q (q (q (w 0x1bf42fc87691096 0xa7c48d88150df6 0x16c05e818d0672 0x14405d87ba80a3) (w 0x1f243ea80310f7a 0xbac33a40318f5e 0x160a031c05b04a6 0x23e43628b77187a)) (q (w 0x1a0439780630f4a 0x25dc591865f0d36 0x16c01d80bd0672 0x16c56b806280d3) (w 0x11e0238c1e80c7 0x120403185f90331 0x1b1442589010b06 0x1a43d987b111f2))) (q (q (w 0xefc02387bd031a 0x1ebc01887d100fa 0x12c018c7d50f92 0x2942828038808f) (w 0x1f6402a87c51196 0x16c3d28ad70efa 0x1f644e088f90f66 0xd3c02387bd0012)) (q (w 0xb4a01cc0310faa 0x1e9c194877f16a2 0x1543e288cb1536 0x32404b805b0fb2) (w 0x212c04b88ca808f 0x1f4427f80470f62 0x16c3ea80310072 0x33201cc0790063)))) (q (q (q (w 0x10ac03b8af701e2 0xc02e850909c6 0xe4018866b0186 0x2ad4264803e8007) (w 0x11e284866b0be6 0x68c1f280e71711 0x61433d80110e6e 0x1de446888f70b2e)) (q (w 0xebc24187671052 0x43c2ac878f0762 0x1f3414e8017169a 0xc402e8509008e) (w 0x30c3d780390fa2 0xc3e280550fb2 0x31540d1400380b6 0x12d43358477003a))) (q (q (w 0x1bfc40989010bc2 0xce402087bb1236 0x20442d087cc8083 0xa4c14f87690f76) (w 0x1f144e088150ee6 0x1f4402087d900aa 0xc3de818d0672 0xe401887c90f5e)) (q (w 0x2ad407e81a28007 0x106061866b12be 0xf7400881a3017d 0x1de44688597030a) (w 0x5c3c787671052 0x14c02d8041053a 0x19ac0618449059e 0x1f1402a87d90192))))) (q (q (q (q (w 0x1a3433140118046 0x14082873b0652 0x16640b28391036e 0x1ed456c878f0b2e) (w 0x204c3b485bb1526 0x443de89c10ee6 0x8c3ec80550f8a 0xc401c87d10006)) (q (w 0x1f1448b400380b6 0x362002c05b0fb2 0x64448982910122 0x26c33a87030ce6) (w 0x2e9456b8a1505d6 0x1ecc3d886fd1096 0xce43b28487090a 0xd3c0ce87af0e1a))) (q (q (w 0x1f2400187d50a6e 0x108c056401180b6 0x1eec07780a70166 0x443de87af00a2) (w 0x463e480030faa 0x443e8847f0e19 0x4600187d50a6e 0xd14080810d01c9)) (q (w 0x32406e806516fe 0x1ec42ed8108802f 0x26242e78ba500e6 0xc602d85370b5a) (w 0x1a01cc75b0cb5 0x1ef401c85e10062 0x1e3ea8537002e 0x2f43d889790411)))) (q (q (q (w 0x3442b08a350e16 0x2a342e480f701ae 0x1e7c3af88c915ae 0x1c3e884b10226) (w 0x1400882b90192 0x18243ea84ef0a6e 0x1e02d8003069e 0x18b2008c0c30079)) (q (w 0x1f342c6800f045e 0x1f642f0898900de 0x1b6440989c11202 0x1ef40c6891b0dfe) (w 0x1ebc07f83390022 0x41c3dd87c90cd6 0x26c412400f800e 0x2ac2f987eb0f9a))) (q (q (w 0x17842fc85fb0152 0x13d43e4810b146a 0x11fc3d786c50ea6 0x109c01f401180b6) (w 0x12d42f9895f156a 0x19ac02e80110a6a 0x3c00380c30fa2 0x6402f40118006)) (q (w 0x2d5c3dd807b0b42 0x240c37d8293053e 0x1ebc19c818d0e36 0x1f4423f87c9000e) (w 0x443de8003001e 0x2ad410f80e8801f 0x30c335895f0366 0x203c01984b50a96))))))))) (q (q (q (q (q (q (w 0x3d422481110286 0x264a008c0c90cd6 0x13640fc880f06be 0x6dc06d84a116ea) (w 0x1e3c2cc81630716 0x1dcc3b485bb15b2 0x1f6402a87c51382 0x1ef4064866b005a)) (q (w 0x1c007801100b6 0x9c21184ac802f 0x15c400083b90286 0x22c033801d006e) (w 0x6c23b80c90cd6 0x1b8410880368003 0xe441e983f10772 0x27dc3c785990716))) (q (q (w 0x1dcc12f87690b76 0x1543e289c1108e 0x7c00a80010fb2 0x32415c84770036) (w 0x16c3e8847f0f7a 0x2d8c23780248003 0x19c045866b0182 0x204200ac4b50192)) (q (w 0x543ec80550266 0x443de80010f9a 0x5c3e88007001e 0xcc412240018006) (w 0x141437e88390ffe 0x1c5c38984110b92 0x4d459c828d0c3e 0x1f2c3e4832f0f5e)))) (q (q (q (w 0x1f5404e805b0f76 0x1543e28b4e8007 0x13a4502400780b6 0x16c3de80a7127a) (w 0xea462c400f8f92 0x1c544b2876b1096 0x2f7c09882a70e2e 0x1dd400787bb142e)) (q (w 0x10c00187bd18f2 0x1c19782e30faa 0x16c00087cb0f92 0x2d423e80208007) (w 0xb9401a400f8006 0x20543d881910e0e 0x18bc2f0809f02fe 0x161c02281df049a))) (q (q (w 0x1f2419782e308ee 0x4602d87af0f96 0x121c24286fd011d 0x1e2c38687770f66) (w 0x563e587c9065e 0x26c27d812b12c9 0x2c42a0853f0fd6 0x443e680bd002a)) (q (w 0x3fc4c487af026a 0x1eec2c7832f05c6 0x1f240038003016a 0x16c00780010f96) (w 0x22c445284de801f 0xf6400983db0706 0x182008c4770b0e 0x2d0c3d884e90e0e))))) (q (q (q (q (w 0x1f2c3e482e30f16 0x2dfc024401380b6 0xf3c04380c70b5a 0xfcc05184af0106) (w 0x111405f84e315de 0x16c28487c90f96 0x1c140818946802b 0x21542fc879f0eba)) (q (w 0x4c00a84e9013e 0xa6c2848011017a 0x1f2400382e30f5e 0xc2aa80010f96) (w 0x4602d800f0fa2 0x127406780951511 0x1b4404d8391009e 0x16434f87eb0fda))) (q (q (w 0x17ec2a087490d12 0x2d0c3d287ab0bf2 0x2a341328263013e 0xb8c14d84f508fe) (w 0x1f443e587c9065e 0x1ec4035401580b6 0xf3c4a385ad0e0e 0xcbc17184e30146)) (q (w 0x14243e587c9000e 0x49c3ae400780b6 0x13a404f89650bf2 0x142400980bd000e) (w 0xc2aa832f05c6 0x67400787bb002a 0x4409a87cb0f92 0x251a003c05b0002)))) (q (q (q (w 0x17e4383871701f2 0x24f457d86fb0dfa 0x1dd419782e30316 0x23402d87cb0f7a) (w 0xc2aa87c90002 0x130c53f400f800e 0x1ecc42a89470102 0x1bf442587070e2e)) (q (w 0xb8c49e86190df6 0xc2aa87c9065e 0x3c3dd82a70eea 0x1c3de80010f96) (w 0x1f14447400380b6 0x1f4402184ff00aa 0x43e58325013a 0x86a003c05b0faa))) (q (q (w 0x86a007c7bd0012 0x1c3de800f0086 0x1e00180010f96 0x3b405683e901e5) (w 0x29c077809d0846 0x14dc002804300e2 0x1f2c3ea800709de 0x1e02d80030002)) (q (w 0x1f1454d800b0f61 0x142401187d900aa 0x29942bc400f80b6 0x2a4c12f8ae9018a) (w 0x171c3b586c51096 0x2d543d987b10b92 0x13d423f819d1116 0x209a008c05b0fa2)))))) (q (q (q (q (q (w 0xa6c3b5825f019e 0x26c57482f70f4a 0x2b4a009c05b0b92 0x1fac368801314a6) (w 0x1f3414e80bd0d3e 0x14fc042805b0fa2 0xc9400780110a82 0x43e5819d016a)) (q (w 0x1f12008c0070006 0x3cc57d8b190c02 0x2e8c28f80cb01f6 0x1ef43e58071014e) (w 0x4192800e8027 0x1ec200ac0070006 0x5e02d888b0a8a 0x150434f871f0975))) (q (q (w 0x6604683bf002e 0xbdc3d280d512c9 0x15043f587ff15d2 0x17e400c829d002e) (w 0xc9457d85e10f8a 0x5423f84f50316 0x1dd400987d10076 0x155400887bd18f2)) (q (w 0xc00087cb000e 0x81c0c0400780b6 0x1a24376859906b2 0x1ee428186970b76) (w 0x223c06f82f50f62 0x1543e2837f1536 0x10a008c05b0fb2 0xc9400880098012)))) (q (q (q (w 0x4c40018609026a 0x1f2c00387bb0faa 0x162a008c19d0002 0xd643748741096e) (w 0x1d8c34487ff0f2a 0x1ee42e485c705ee 0x2bc457a89650f6e 0x13bc29b8135064a)) (q (w 0x4c4304819d0022 0x1f2c00387bb0faa 0x15a008c05b0002 0x1ffc37287eb0a76) (w 0x16c28285030d2e 0x165c38e86528027 0x1dac3bf87eb0f1e 0x143d287a70a76))) (q (q (w 0x1543ec80131196 0xaa002c05b0f8a 0x223c06f80570a06 0x1419b84330a7a) (w 0x16c3ec80550f8a 0x1f5400182b90012 0x1ef4153877518f2 0x1eec00087cb0022)) (q (w 0x1332002c05b000e 0xbdc3858763080a 0x259431b87b10f6e 0x14dc192843d15e2) (w 0x1dd4153800509de 0x4c400887bd18f2 0x43e586090faa 0x1602d80070f76))))) (q (q (q (q (w 0x1dcc3d880b712b5 0x1f1419b83350016 0x8c00787d900aa 0xc00087cb0a12) (w 0x2602d80050aaa 0x9c20b8a1b0019 0x2dd407f84a11312 0x2bc01481808017)) (q (w 0x19fc24e86b90126 0x2ba451a86ed14ca 0x2a4c344825f01a6 0x1d24362884b0e16) (w 0x1ec43dc85c90b8e 0x11fc4458b550f66 0x16a006c05b09ea 0x24c0c0400f9322))) (q (q (w 0xe443a48689093a 0x2b4c1f887a50f56 0x1fac376809b009a 0x3c23f869f005e) (w 0x14fc05e805b09ea 0x4d4192800d0a82 0x1eec15c87cb0fa2 0x38c005400d833a)) (q (w 0x98407088b28023 0x1304362884b11da 0x1ccc3d987b109f6 0x1543e28a9b111e) (w 0x3419280110fb2 0xc00087cb0c12 0x16c0048005000e 0x1f143ac800a801b)))) (q (q (w 0x140018afb0bc2 0x43e5800d0f7a 0x1c2c0d4857e8007 0x17e43d987b111f2) (w 0x1fc14740059476 0x1ffc33a87eb0776 0x14199818d001e 0x1f4423f84f50076)) (q (w 0x31e43ba82a70006 0x1eec004800d0f7a 0x16c00087cb000e 0x132) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h60 h61 h64 h107 h114 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u27 := (R (R (R Z4074 u60 60) u91 91) u124 124)
  have u51 := (R (R (R Z4155 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1103 70),(R Z1904 u69 69),(R (R Z2853 u115 115) u127 127)⟩,⟨(R (R Z496 u3 3) u43 43),(R (R Z1319 u89 89) u122 122),(R u57 Z2072 57),Z3328⟩,⟨(R u7 Z700 7),Z1508,Z2342,Z3579⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1661 u49 49),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3823⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1148 71),(R u70 Z1947 70),Z2897⟩,⟨(R Z579 u108 108),Z1386,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3386⟩,⟨Z735,Z1528,Z2367,Z3632⟩,⟨(R Z973 u52 52),Z1730,Z2742,Z3874⟩⟩,⟨⟨(R u1 Z379 1),Z1190,(R u71 Z1993 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z622,Z1445,Z2281,Z3472⟩,⟨Z778,(R u63 (R u27 Z1553 27) 63),(R u63 Z2398 63),Z3690⟩,⟨(R Z1025 u5 5),Z1800,(R u50 Z2766 50),Z4049⟩⟩,⟨⟨Z448,(R u57 (R u27 Z1232 27) 57),Z2028,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z656,Z1484,(R Z2324 u105 105),Z3521⟩,⟨(R (R Z840 u89 89) u113 113),Z1620,(R Z2459 u64 64),Z3759⟩,⟨(R u6 Z1060 6),Z1866,Z2806,(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1116 7),(R u6 Z1915 6),Z2859⟩,⟨(R u107 Z513 107),(R (R u27 Z1344 27) u59 59),(R Z2086 u43 43),Z3339⟩,⟨(R u7 Z706 7),Z1512,Z2348,Z3593⟩,⟨(R u51 Z902 51),(R (R Z1687 u105 105) u113 113),(R (R (R Z2694 u114 114) u115 115) u124 124),Z3829⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1155 71),Z1952,Z2903⟩,⟨Z590,(R Z1401 u60 60),(R (R Z2168 u105 105) u122 122),Z3415⟩,⟨Z749,Z1534,Z2372,Z3642⟩,⟨Z990,(R (R Z1745 u66 66) u114 114),(R (R Z2751 u113 113) u125 125),Z3878⟩⟩,⟨⟨(R u65 Z399 65),Z1198,(R u71 Z2000 71),Z3199⟩,⟨(R Z630 u69 69),(R Z1453 u61 61),Z2289,Z3483⟩,⟨(R Z787 u72 72),(R (R Z1583 u91 91) u127 127),Z2412,Z3710⟩,⟨Z1034,(R Z1822 u52 52),(R u50 Z2771 50),(R (R Z4087 u60 60) u124 124)⟩⟩,⟨⟨Z454,Z1274,Z2038,Z3306⟩,⟨(R u70 Z668 70),Z1488,Z2329,Z3546⟩,⟨Z856,Z1629,(R Z2482 u108 108),Z3776⟩,⟨(R u6 Z1069 6),(R Z1876 u5 5),(R u51 Z2812 51),(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u7 Z1124 7),(R u6 Z1925 6),(R (R Z2885 u52 52) u64 64)⟩,⟨(R u44 Z537 44),(R (R u27 Z1348 27) u59 59),(R u44 Z2121 44),Z3373⟩,⟨(R u71 Z720 71),Z1517,Z2358,Z3613⟩,⟨(R u51 (R u27 Z913 27) 51),(R u50 Z1701 50),Z2703,Z3837⟩⟩,⟨⟨(R u71 Z311 71),Z1172,(R u7 Z1967 7),Z2909⟩,⟨(R Z602 u5 5),Z1418,(R u44 Z2234 44),Z3427⟩,⟨Z758,(R u27 Z1539 27),Z2380,Z3654⟩,⟨Z1001,(R u51 Z1752 51),Z2757,Z3882⟩⟩,⟨⟨Z424,Z1207,Z2005,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u6 Z641 6),Z1468,(R Z2300 u61 61),Z3491⟩,⟨(R u1 Z800 1),Z1589,(R u107 Z2421 107),Z3735⟩,⟨Z1041,(R Z1846 u108 108),Z2787,(R (R Z4120 u60 60) u124 124)⟩⟩,⟨⟨Z463,(R Z1292 u58 58),Z2048,(R (R Z3315 u124 124) u127 127)⟩,⟨(R u70 Z677 70),Z1493,Z2333,Z3564⟩,⟨(R Z866 u2 2),Z1637,(R Z2486 u108 108),Z3784⟩,⟨(R u6 Z1076 6),Z1884,(R u63 (R u51 Z2817 51) 63),(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1130 7),(R u70 Z1940 70),Z2890⟩,⟨Z555,(R u27 Z1378 27),(R u44 Z2130 44),Z3380⟩,⟨(R u71 Z727 71),Z1522,Z2362,Z3619⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R Z1715 u2 2),(R (R Z2722 u49 49) u61 61),Z3861⟩⟩,⟨⟨(R u1 Z370 1),(R Z1184 u8 8),(R u7 Z1976 7),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨Z613,Z1428,(R (R u44 (R Z2247 u43 43) 44) u60 60),Z3446⟩,⟨Z771,(R u63 (R u27 Z1547 27) 63),Z2386,Z3668⟩,⟨Z1013,(R u107 Z1777 107),Z2761,Z3886⟩⟩,⟨⟨Z434,(R u57 Z1225 57),Z2019,(R u63 Z3231 63)⟩,⟨(R u6 Z648 6),(R (R Z1479 u89 89) u125 125),Z2306,Z3512⟩,⟨(R Z814 u49 49),(R Z1612 u64 64),Z2437,Z3752⟩,⟨(R Z1051 u69 69),(R Z1850 u108 108),(R Z2800 u114 114),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R Z472 u66 66),Z1307,(R Z2059 u72 72),Z3320⟩,⟨(R u7 Z688 7),Z1499,Z2337,Z3572⟩,⟨Z882,(R u1 Z1644 1),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3801⟩,⟨(R u70 Z1093 70),Z1895,(R u63 (R u51 Z2823 51) 63),(R u70 Z1093 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1105,Z1905,(R (R Z2854 u115 115) u127 127)⟩,⟨Z501,(R (R Z1320 u89 89) u122 122),(R u57 Z2074 57),Z3331⟩,⟨(R u7 Z701 7),Z1509,Z2343,Z3582⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1670 65),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3826⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1150 71),(R u70 Z1949 70),Z2898⟩,⟨Z580,Z1387,(R (R Z2165 u105 105) u108 108),Z3388⟩,⟨Z739,Z1531,Z2368,Z3633⟩,⟨(R Z976 u52 52),(R (R Z1742 u66 66) u114 114),(R (R Z2747 u113 113) u125 125),Z3875⟩⟩,⟨⟨(R u1 Z385 1),Z1191,(R u71 Z1994 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z625,(R Z1450 u61 61),Z2283,Z3477⟩,⟨Z781,Z1562,(R Z2404 u43 43),Z3691⟩,⟨(R Z1027 u5 5),(R u44 Z1801 44),Z2767,(R (R Z4060 u60 60) u124 124)⟩⟩,⟨⟨Z450,(R u57 Z1234 57),(R Z2033 u8 8),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u70 Z661 70),Z1485,(R (R Z2325 u105 105) u125 125),Z3522⟩,⟨Z845,Z1623,Z2470,Z3762⟩,⟨(R u6 Z1063 6),Z1869,(R u51 Z2807 51),(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1118 7),(R u6 Z1918 6),(R (R Z2880 u52 52) u64 64)⟩,⟨(R (R Z521 u67 67) u91 91),(R (R u27 Z1345 27) u59 59),Z2117,Z3341⟩,⟨Z709,Z1513,Z2351,Z3596⟩,⟨(R u51 Z905 51),Z1693,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3830⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1156 71),Z1958,Z2906⟩,⟨Z596,Z1412,(R u107 Z2214 107),Z3417⟩,⟨Z751,(R u27 Z1535 27),Z2374,Z3644⟩,⟨Z998,Z1746,(R (R Z2752 u113 113) u125 125),Z3879⟩⟩,⟨⟨(R u65 Z405 65),Z1200,(R u71 Z2002 71),Z3200⟩,⟨Z633,(R Z1454 u61 61),Z2294,Z3486⟩,⟨Z792,(R (R Z1585 u91 91) u127 127),(R u107 Z2413 107),Z3725⟩,⟨Z1035,Z1828,Z2781,(R (R Z4099 u60 60) u124 124)⟩⟩,⟨⟨Z457,Z1277,Z2039,Z3310⟩,⟨(R u70 Z670 70),Z1490,Z2330,Z3547⟩,⟨(R u50 Z858 50),Z1634,(R Z2483 u108 108),Z3778⟩,⟨(R u6 Z1071 6),Z1880,(R u51 Z2813 51),(R u6 Z1071 6)⟩⟩⟩,⟨⟨⟨Z187,(R u7 Z1126 7),Z1926,Z2886⟩,⟨(R u44 Z540 44),Z1375,Z2124,Z3375⟩,⟨(R u71 Z721 71),Z1518,Z2359,Z3614⟩,⟨(R u51 (R u27 Z916 27) 51),(R u50 Z1705 50),Z2704,Z3839⟩⟩,⟨⟨(R u71 Z312 71),Z1176,(R u7 Z1968 7),Z2910⟩,⟨Z609,(R (R Z1423 u91 91) u124 124),(R u44 Z2236 44),Z3441⟩,⟨(R Z760 u8 8),(R u63 (R u27 Z1541 27) 63),Z2381,Z3661⟩,⟨Z1002,(R u51 Z1758 51),(R u50 Z2758 50),Z3883⟩⟩,⟨⟨Z427,(R Z1210 u72 72),Z2011,(R Z3208 u125 125)⟩,⟨(R u6 Z642 6),(R (R Z1476 u89 89) u125 125),(R Z2301 u61 61),Z3495⟩,⟨(R u1 Z804 1),(R Z1609 u64 64),(R Z2432 u127 127),Z3737⟩,⟨Z1043,(R Z1847 u108 108),Z2788,(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z466,(R Z1293 u58 58),Z2049,Z3317⟩,⟨(R u70 Z679 70),Z1494,Z2334,Z3566⟩,⟨Z872,Z1638,(R Z2487 u108 108),Z3786⟩,⟨(R u70 Z1086 70),Z1886,(R u51 Z2818 51),(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u71 Z1139 71),(R u70 Z1941 70),Z2891⟩,⟨(R Z576 u108 108),(R u27 Z1380 27),(R u44 Z2132 44),Z3382⟩,⟨(R u71 Z729 71),Z1523,Z2363,Z3620⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1720,(R (R Z2726 u49 49) u61 61),Z3866⟩⟩,⟨⟨(R u1 Z373 1),(R Z1186 u8 8),(R u7 Z1977 7),Z3158⟩,⟨Z616,Z1430,(R (R u44 (R Z2248 u43 43) 44) u60 60),Z3456⟩,⟨Z772,(R u63 Z1549 63),(R u63 Z2390 63),Z3670⟩,⟨Z1017,(R u107 Z1783 107),Z2762,(R (R Z4029 u60 60) u124 124)⟩⟩,⟨⟨Z437,(R u57 Z1226 57),Z2022,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z650 6),(R (R Z1480 u89 89) u125 125),Z2311,Z3515⟩,⟨(R u65 Z821 65),(R Z1613 u64 64),Z2439,Z3756⟩,⟨(R Z1053 u69 69),(R Z1851 u108 108),(R Z2801 u114 114),Z4160⟩⟩,⟨⟨Z474,Z1312,(R Z2060 u72 72),Z3321⟩,⟨(R u7 Z694 7),Z1500,Z2339,Z3574⟩,⟨(R Z892 u66 66),(R u1 Z1647 1),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3803⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),(R u63 (R u51 Z2824 51) 63),(R u70 Z1097 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1110,(R u6 Z1909 6),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u107 Z504 107),(R Z1321 u122 122),(R u57 Z2081 57),Z3333⟩,⟨(R u7 Z703 7),Z1510,Z2345,Z3589⟩,⟨Z898,(R u65 Z1673 65),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3827⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1152 71),(R u70 Z1950 70),Z2899⟩,⟨Z583,Z1389,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3390⟩,⟨Z743,Z1532,Z2369,Z3635⟩,⟨Z978,(R (R Z1743 u66 66) u114 114),(R (R Z2748 u113 113) u125 125),Z3876⟩⟩,⟨⟨(R u1 Z386 1),Z1194,(R u71 Z1997 71),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z627 u69 69),(R Z1451 u61 61),Z2285,Z3479⟩,⟨Z784,Z1563,(R u107 Z2409 107),Z3696⟩,⟨(R Z1028 u5 5),(R u44 Z1804 44),Z2768,Z4061⟩⟩,⟨⟨Z451,(R u57 Z1235 57),(R Z2034 u8 8),Z3304⟩,⟨(R u70 Z664 70),Z1486,(R (R Z2327 u105 105) u125 125),Z3524⟩,⟨(R u50 Z849 50),Z1627,Z2471,Z3763⟩,⟨(R u6 Z1065 6),(R Z1874 u5 5),(R u63 Z2808 63),(R u6 Z1065 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1120 7),(R u6 Z1920 6),(R (R Z2881 u52 52) u64 64)⟩,⟨Z527,(R (R u27 Z1346 27) u59 59),(R u44 Z2118 44),Z3352⟩,⟨(R u71 Z714 71),Z1514,Z2356,Z3598⟩,⟨(R u51 (R u27 Z907 27) 51),(R u50 Z1696 50),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3833⟩⟩,⟨⟨(R u7 Z297 7),Z1158,(R u7 Z1962 7),Z2907⟩,⟨Z599,Z1413,(R u123 (R u107 Z2216 107) 123),Z3424⟩,⟨Z752,Z1537,Z2377,Z3645⟩,⟨Z999,Z1747,Z2753,Z3880⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1202,(R u71 Z2003 71),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u6 Z635 6),Z1457,(R Z2297 u61 61),Z3488⟩,⟨(R u1 Z795 1),(R (R Z1586 u91 91) u127 127),(R u107 Z2415 107),Z3727⟩,⟨Z1037,Z1837,Z2782,(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨Z459,Z1280,Z2043,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u70 Z674 70),Z1491,Z2331,Z3550⟩,⟨(R u50 Z860 50),Z1635,(R Z2484 u108 108),Z3780⟩,⟨(R u6 Z1073 6),Z1881,(R u63 Z2814 63),(R u6 Z1073 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u7 Z1127 7),(R u70 Z1935 70),Z2888⟩,⟨(R u44 Z543 44),(R u27 Z1376 27),Z2126,Z3376⟩,⟨(R u71 Z723 71),Z1519,Z2360,Z3615⟩,⟨Z925,(R u50 Z1707 50),Z2710,Z3841⟩⟩,⟨⟨(R u71 Z313 71),Z1178,(R u7 Z1971 7),Z2911⟩,⟨Z610,(R (R Z1424 u91 91) u124 124),(R u44 Z2238 44),Z3443⟩,⟨(R Z761 u8 8),(R u63 Z1543 63),Z2382,Z3663⟩,⟨Z1003,(R (R Z1768 u3 3) u43 43),(R u50 Z2759 50),Z3884⟩⟩,⟨⟨Z431,(R u57 (R u27 Z1220 27) 57),Z2016,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z644 6),(R (R Z1477 u89 89) u125 125),(R Z2302 u61 61),Z3496⟩,⟨(R u1 Z806 1),(R Z1610 u64 64),Z2435,Z3739⟩,⟨Z1045,Z1848,Z2793,(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1294 u58 58),Z2051,Z3318⟩,⟨Z682,Z1496,Z2335,Z3568⟩,⟨Z873,Z1639,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3787⟩,⟨(R u70 Z1089 70),Z1890,(R u63 Z2820 63),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u71 Z1142 71),(R u70 Z1944 70),Z2892⟩,⟨(R Z577 u108 108),(R u27 Z1381 27),(R Z2142 u58 58),Z3384⟩,⟨(R u71 Z730 71),Z1525,Z2365,Z3623⟩,⟨Z951,Z1721,Z2729,Z3868⟩⟩,⟨⟨(R u1 Z376 1),(R Z1187 u8 8),(R u7 Z1978 7),Z3178⟩,⟨Z618,Z1436,Z2276,Z3458⟩,⟨Z775,(R u63 Z1550 63),(R u63 Z2392 63),Z3675⟩,⟨Z1019,(R (R Z1795 u67 67) u115 115),(R u50 Z2764 50),(R (R Z4045 u60 60) u124 124)⟩⟩,⟨⟨Z440,(R u57 (R u27 Z1229 27) 57),Z2023,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z651 6),Z1481,Z2317,Z3517⟩,⟨(R u65 Z824 65),Z1617,(R u44 Z2442 44),Z3757⟩,⟨(R Z1055 u69 69),Z1852,(R Z2802 u114 114),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u27 Z477 27),(R (R Z1317 u89 89) u122 122),(R Z2061 u72 72),Z3325⟩,⟨(R u7 Z695 7),Z1502,Z2340,Z3575⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1653 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3805⟩,⟨(R u70 Z1100 70),(R Z1901 u69 69),Z2835,(R u70 Z1100 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1113 7),(R u6 Z1912 6),(R (R Z2858 u115 115) u127 127)⟩,⟨(R u107 Z507 107),(R u27 Z1327 27),(R u57 Z2083 57),Z3335⟩,⟨(R u7 Z704 7),Z1511,Z2346,Z3591⟩,⟨(R u27 Z900 27),(R u65 Z1679 65),Z2692,Z3828⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1153 71),(R u70 Z1951 70),Z2902⟩,⟨Z584,Z1392,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3413⟩,⟨Z745,Z1533,Z2371,Z3641⟩,⟨Z981,(R (R Z1744 u66 66) u114 114),(R Z2750 u125 125),Z3877⟩⟩,⟨⟨(R u65 Z396 65),Z1196,(R u71 Z1999 71),Z3198⟩,⟨(R Z628 u69 69),(R Z1452 u61 61),Z2287,Z3481⟩,⟨(R Z786 u72 72),(R (R Z1582 u91 91) u127 127),Z2410,Z3703⟩,⟨Z1032,(R u44 Z1810 44),(R u50 Z2770 50),Z4077⟩⟩,⟨⟨Z453,Z1269,(R Z2035 u8 8),Z3305⟩,⟨(R u70 Z667 70),Z1487,(R (R Z2328 u105 105) u125 125),Z3545⟩,⟨(R u50 Z854 50),Z1628,Z2476,Z3775⟩,⟨(R u6 Z1067 6),(R Z1875 u5 5),(R u63 (R u51 Z2811 51) 63),(R u6 Z1067 6)⟩⟩⟩,⟨⟨⟨Z161,(R u7 Z1122 7),(R u6 Z1923 6),(R (R Z2884 u52 52) u64 64)⟩,⟨Z528,(R (R u27 Z1347 27) u59 59),(R u44 Z2119 44),Z3372⟩,⟨(R u71 Z717 71),Z1516,Z2357,Z3602⟩,⟨(R u51 Z911 51),(R u50 Z1699 50),Z2700,Z3835⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1163,(R u7 Z1965 7),Z2908⟩,⟨(R Z601 u5 5),Z1415,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3425⟩,⟨Z755,(R u63 Z1538 63),Z2379,Z3651⟩,⟨Z1000,(R u51 Z1749 51),(R u50 Z2754 50),Z3881⟩⟩,⟨⟨Z421,Z1204,(R u71 Z2004 71),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u6 Z638 6),Z1462,(R Z2299 u61 61),Z3489⟩,⟨(R u1 Z798 1),Z1587,(R u107 Z2419 107),Z3733⟩,⟨Z1039,Z1841,Z2783,Z4118⟩⟩,⟨⟨Z460,(R Z1291 u58 58),Z2045,(R (R Z3313 u124 124) u127 127)⟩,⟨(R u70 Z676 70),Z1492,Z2332,Z3563⟩,⟨(R u50 Z863 50),Z1636,Z2485,Z3783⟩,⟨(R u6 Z1074 6),Z1883,(R u63 Z2815 63),(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u7 Z1129 7),(R u70 Z1938 70),Z2889⟩,⟨Z554,(R u27 Z1377 27),(R u44 Z2128 44),Z3378⟩,⟨(R u71 Z726 71),Z1520,Z2361,Z3616⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u50 Z1710 50),(R (R Z2721 u49 49) u61 61),Z3854⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1181,(R u7 Z1973 7),(R u57 Z2928 57)⟩,⟨Z612,(R (R Z1426 u91 91) u124 124),(R u44 Z2241 44),Z3445⟩,⟨Z769,(R u63 Z1544 63),(R u63 Z2385 63),Z3665⟩,⟨Z1004,(R u107 Z1774 107),(R u50 Z2760 50),Z3885⟩⟩,⟨⟨Z433,(R u57 Z1223 57),Z2017,(R Z3210 u122 122)⟩,⟨(R u6 Z647 6),(R Z1478 u125 125),Z2304,Z3509⟩,⟨(R u1 Z809 1),(R Z1611 u64 64),(R u44 Z2436 44),Z3746⟩,⟨Z1048,(R Z1849 u108 108),Z2794,Z4158⟩⟩,⟨⟨(R Z469 u66 66),(R Z1295 u58 58),Z2054,Z3319⟩,⟨Z686,Z1497,Z2336,Z3570⟩,⟨Z876,Z1640,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨(R u70 Z1091 70),Z1892,(R u63 Z2821 63),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1144 71),(R u70 Z1946 70),Z2896⟩,⟨(R Z578 u108 108),(R u27 Z1383 27),Z2161,Z3385⟩,⟨(R u71 Z732 71),Z1526,Z2366,Z3625⟩,⟨Z952,Z1724,Z2736,Z3873⟩⟩,⟨⟨(R u1 Z377 1),(R Z1189 u8 8),(R u71 Z1988 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z619,Z1439,Z2277,Z3467⟩,⟨Z777,(R u63 (R u27 Z1552 27) 63),(R u63 Z2396 63),Z3689⟩,⟨Z1022,Z1799,(R u50 Z2765 50),Z4046⟩⟩,⟨⟨(R Z443 u2 2),(R u57 (R u27 Z1231 27) 57),Z2025,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z653 6),Z1482,(R (R Z2323 u105 105) u125 125),Z3519⟩,⟨(R u65 Z830 65),Z1619,(R u44 Z2448 44),Z3758⟩,⟨Z1057,Z1860,(R Z2804 u114 114),Z4163⟩⟩,⟨⟨(R u27 Z480 27),(R (R Z1318 u89 89) u122 122),(R u57 Z2070 57),Z3327⟩,⟨(R u7 Z697 7),Z1505,Z2341,Z3577⟩,⟨(R (R Z895 u66 66) u114 114),(R u1 Z1655 1),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3806⟩,⟨(R u70 Z1102 70),(R Z1902 u69 69),Z2836,(R u70 Z1102 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
