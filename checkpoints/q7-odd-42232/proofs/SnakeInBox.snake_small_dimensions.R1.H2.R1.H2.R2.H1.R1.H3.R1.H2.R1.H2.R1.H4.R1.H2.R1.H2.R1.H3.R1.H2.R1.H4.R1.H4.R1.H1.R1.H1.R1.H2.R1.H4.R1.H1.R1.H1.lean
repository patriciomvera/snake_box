import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2440245 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 7315497035) (lf 843817)) (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 1744981) (lf 140203907735787)) (node (node (lf 10805813397) (lf 131955623329876) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 52233044189211) (lf 1720444884026638398)) (node (lf 3557105701) (lf 5704884293) (lf 69825364451359) (lf 3260715))) (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 16040452263) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 84628054252200188107210772) (lf 1638472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 864792845361676440) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (lf 140200686117051) (lf 53332555817037) (lf 9482770506747171700960)) (node (lf 3288670245) (lf 127007083520195) (lf 53332690051153) (lf 3277117))) (node (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 14966972619) (lf 68726792478797)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (lf 103366643761306) (lf 66526426882073) (lf 2089209)) (node (node (lf 53328528777241) (lf 138554169589866) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744825) (lf 123709890978005) (lf 3178765)) (node (lf 58827831877675) (lf 119311039013001) (lf 8302034753247350751392) (lf 3195211))) (node (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 123709085556937) (lf 1080994218401956012)) (node (node (lf 981886983818403986) (lf 138551351017536) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810909) (lf 119311441666201) (lf 208915598639164)) (node (lf 1008894837821505688) (lf 4765294659) (lf 9298167940976811344076) (lf 3162391)) (node (lf 3020251173) (lf 129206509478091) (lf 892997) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 6241755205) (lf 925769)) (node (node (lf 1252047977422446610) (lf 109963242962996) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 66524279021593) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 14832345237) (lf 119861129461846) (lf 14832345237) (lf 14832345237)) (lf 9298010295745849426076) (lf 12765570287955625000986) (lf 141304358969585)) (node (lf 99517413499043) (lf 117111747289283) (lf 123710025195735) (lf 3227955))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (lf 35737416622121) (lf 5436465227) (lf 131407411765419)) (node (node (lf 119307817394327) (lf 1835104) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 14430036119) (lf 141303419347121)) (node (node (lf 14966595743) (lf 128657893703776) (lf 14966595743) (lf 14966595743)) (lf 1144019871287591070) (lf 68725718605909) (lf 3187075)) (node (lf 101716705222823) (lf 127008023044291) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 3422740499) (lf 98966247473176) (lf 3422740499) (lf 3422740499)) (lf 1080969475564880044) (lf 16040845519) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 136351925076026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026797) (lf 66526426865737) (lf 1892567)) (node (node (lf 10625756950164884652056) (lf 139654083887216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 141300197728441) (lf 121510733455565) (lf 3293453)) (node (lf 102816082665643) (lf 972891882211819656) (lf 9445746396616225063072) (lf 3178833))) (node (node (node (lf 99516071190675) (lf 102265856147496) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 1008921229322191048) (lf 62129856929895)) (node (node (lf 4093878299) (lf 123158724870216) (lf 4093878299) (lf 4093878299)) (lf 106115557187741) (lf 136903762026697) (lf 139104127525053)) (node (lf 1335331) (lf 6644359235) (lf 9298167940976408625308) (lf 3424537)) (node (lf 7315234853) (lf 120410416439491) (lf 1603340847549022244) (lf 3440987)))) (node (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 14027432139) (lf 598057)) (node (node (lf 117657945956498) (lf 126455917625396) (lf 117657945956498) (lf 117657945956498)) (lf 136902151184565) (lf 12544200349672429617172) (lf 9372026984762366017742)) (node (node (lf 2214846491) (lf 131955757547606) (lf 2214846491) (lf 2214846491)) (lf 69823350956079) (lf 121510733373595) (lf 141304224751809)) (node (lf 1368103) (lf 116561924391109) (lf 122610245099727) (lf 3473717))) (node (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (lf 11216124826914795126824) (lf 5302214727) (lf 129758144315562)) (node (node (lf 119309428007061) (lf 2031736) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455804051498) (lf 48934106603593) (lf 1085498367919390896)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 35738356260897) (lf 53332555767885) (lf 3326211)) (node (lf 6789194545579406164104) (lf 44535120453701) (lf 12986944728738332016672) (lf 3522881))) (node (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 120407060603027) (lf 116561118134336) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 66526963769369) (lf 17249018073)) (node (lf 106113677910169) (lf 106115288670369) (lf 139103053766813) (lf 3244303)) (node (lf 129205167038635) (lf 58829040083011) (lf 811043) (lf 3375445))) (node (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 101167217803412) (lf 6107603027) (lf 69826572574767)) (node (node (lf 6241394717) (lf 136352864600136) (lf 6241394717) (lf 6241394717)) (lf 139100906021045) (lf 123709622395033) (lf 139104060407996)) (node (lf 11208532131) (lf 13624713411) (lf 53332690034719) (lf 3244315)) (node (lf 12684992683) (lf 981897982156300482) (lf 16040911047) (lf 3342687)))) (node (node (node (node (lf 13423018121) (lf 3539315) (lf 13423018121) (lf 13423018121)) (lf 11745452199) (lf 14027432133) (lf 13355938164705535475786)) (node (node (lf 18143619768341) (lf 138550545711156) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 120960776315076) (lf 1974385)) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (lf 11732417495893935505438) (lf 120960977551514) (lf 141303956250849)) (node (lf 127005338427555) (lf 56630687948871) (lf 9371954918370892693662) (lf 3359035))) (node (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 7449862223) (lf 68727060930667)) (node (node (lf 7969822186296669536392) (lf 109963645616186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559979) (lf 66526963769431) (lf 811091)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 11806208975238779568160) (lf 68725987057693) (lf 3514795)) (node (lf 828759099802173576) (lf 119311039013063) (lf 141302345490641) (lf 3162439))) (node (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 132505178595533) (lf 139104396091597)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 119311441764553) (lf 140754200232120)) (node (lf 123705863938201) (lf 9445602264933595545760) (lf 139103322218701) (lf 3178773)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 811045) (lf 3539285))) (node (node (node (lf 117110136348821) (lf 128654135607336) (lf 117110136348821) (lf 117110136348821)) (lf 35737953542185) (lf 5839151171) (lf 69826438291535)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 106115557138589) (lf 9150593986187843240088) (lf 210015244632158)) (node (lf 1351717) (lf 46734412128323) (lf 69825498701903) (lf 3277089)) (node (lf 15906250925) (lf 1679437) (lf 130857387475110) (lf 3490145))))) (node (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (lf 1433647) (lf 5436448837) (lf 7584145449)) (node (node (lf 47830433718291) (lf 1474612) (lf 47830433718291) (lf 47830433718291)) (lf 66524279119897) (lf 48933972369429) (lf 132507192090831)) (node (node (lf 12684894365) (lf 136353669906516) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 51133398278171) (lf 1720444884026638398)) (node (lf 3557138469) (lf 11953868503918762827842) (lf 69825364418639) (lf 3309867))) (node (node (node (lf 147339658756124) (lf 3449251) (lf 147339658756124) (lf 147339658756124)) (lf 16040583343) (lf 15906611405) (lf 131407546245323)) (node (node (lf 84628054252200188107210760) (lf 1736788) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116998273120764072) (lf 12617996333166656897094) (lf 132507192107185)) (node (node (lf 10805829787) (lf 138553095848026) (lf 10805829787) (lf 10805829787)) (lf 140200686117023) (lf 68725987057755) (lf 9482770506747171569856)) (node (lf 97318121824421) (lf 118211393167559) (lf 53332690051105) (lf 3162431))) (node (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 16040714443) (lf 68726792478765)) (node (node (lf 50031738740763) (lf 126456320278586) (lf 50031738740763) (lf 50031738740763)) (lf 104466155389082) (lf 53332287332425) (lf 2040039)) (node (node (lf 53330676293661) (lf 139653681234026) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744801) (lf 123709890977997) (lf 3195149)) (node (lf 58827831894059) (lf 972891882211819716) (lf 9445746397716005191840) (lf 3260747))) (node (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 132505178579145) (lf 1135037413930401964)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 123709622493385) (lf 1711436585126035516)) (node (lf 1008911880453079196) (lf 5033730115) (lf 8265136760400524181660) (lf 3211543)) (node (lf 7315234859) (lf 120410282221763) (lf 892965) (lf 3178841)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 7315497029) (lf 925737)) (node (node (lf 87421443301523) (lf 116560312827956) (lf 87421443301523) (lf 87421443301523)) (lf 11511308769138242289688) (lf 12544200349672429731908) (lf 140203907735727)) (node (node (lf 14832607389) (lf 123159664394326) (lf 14832607389) (lf 14832607389)) (lf 9298023808193998979228) (lf 12765570287405265141786) (lf 141304358904001)) (node (lf 99517413531813) (lf 117111747322053) (lf 123710025195727) (lf 3375413))) (node (node (node (lf 13691617436) (lf 3219847) (lf 13691617436) (lf 13691617436)) (lf 35737416605737) (lf 5436465223) (lf 130857723322570)) (node (node (lf 101715094462601) (lf 1884262) (lf 101715094462601) (lf 101715094462601)) (lf 34638710399027) (lf 999917878962077846) (lf 141303419117745)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 1144019321196232862) (lf 51133398294557) (lf 3195139)) (node (lf 101716705222821) (lf 1035945575865450695) (lf 12986944728738600517712) (lf 3375425))) (node (node (node (lf 3422773267) (lf 1245208) (lf 3422773267) (lf 3422773267)) (lf 3959857203) (lf 8781650092566125297862) (lf 8389501005)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 66526426865689) (lf 139654621610198)) (node (node (lf 10625756967207516225564) (lf 138555109113976) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115557105825) (lf 139103053766869) (lf 3326221)) (node (lf 129204361732267) (lf 972891882211803272) (lf 843875) (lf 3211601))) (node (node (node (lf 117108257235091) (lf 105564391079976) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 1080978823360118984) (lf 69826572574827)) (node (node (lf 6241361947) (lf 126457259802696) (lf 6241361947) (lf 6241361947)) (lf 139101174472891) (lf 119311307448473) (lf 140754468831452)) (node (lf 2885984291) (lf 6644392003) (lf 1826911) (lf 3490073)) (node (lf 7315365933) (lf 129206509461699) (lf 1892455) (lf 3490139)))) (node (node (node (node (lf 145140367032329) (lf 3391859) (lf 145140367032329) (lf 145140367032329)) (lf 11879702695) (lf 13758980293) (lf 1925227)) (node (node (lf 117658348617879) (lf 128654940913716) (lf 117658348617879) (lf 117658348617879)) (lf 101716973658265) (lf 121510599237829) (lf 9372026984762366017710)) (node (node (lf 2214846487) (lf 136353804124246) (lf 2214846487) (lf 2214846487)) (lf 69823350956063) (lf 122060556427466) (lf 141304224686305)) (node (lf 96218610196643) (lf 1630279) (lf 122610245099679) (lf 3506485))) (node (node (node (lf 148439304618014) (lf 3441021) (lf 148439304618014) (lf 148439304618014)) (lf 106114751783085) (lf 6375989323) (lf 130857655943338)) (node (node (lf 101715631349897) (lf 2064508) (lf 101715631349897) (lf 101715631349897)) (lf 11584834534455804051482) (lf 66526426882133) (lf 9445818464107209818288)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (lf 35738356228129) (lf 68725987057749) (lf 3350935)) (node (lf 828759099802173604) (lf 5436416069) (lf 12986944727638820388896) (lf 3547567))) (node (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 120409073885339) (lf 117660629778496) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 66526426767385) (lf 17249018041)) (node (lf 123705863954585) (lf 141300197630113) (lf 123709890928845) (lf 3260687)) (node (lf 102816082649251) (lf 58829979623499) (lf 7181492323) (lf 3391829))) (node (node (node (lf 99516339658901) (lf 119858042454056) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 5704933443) (lf 69826438324327)) (node (node (lf 4093878293) (lf 138551887888456) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 136904298930329) (lf 1153060608667254972)) (node (lf 11476967587) (lf 111063963566275) (lf 53332690001999) (lf 3277083)) (node (lf 15906218155) (lf 1053955576194228418) (lf 16040911015) (lf 3375457)))) (node (node (node (node (lf 13423149193) (lf 3252619) (lf 13423149193) (lf 13423149193)) (lf 12819226795) (lf 14832771277) (lf 13355938164705535475754)) (node (node (lf 31338296188949) (lf 139650057355316) (lf 31338296188949) (lf 31338296188949)) (lf 136902151184553) (lf 990910679573102740) (lf 7584211025)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (lf 11732696719620923834398) (lf 122060489179290) (lf 141303956250817)) (node (lf 126455515512999) (lf 12027736546106405347394) (lf 9371950412022486253726) (lf 3391803))) (node (node (node (lf 13825851550) (lf 3359103) (lf 13825851550) (lf 13825851550)) (lf 132504104607919) (lf 14027448523) (lf 8389501035)) (node (node (lf 7969822190145161576584) (lf 116560715481146) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 53332287348761) (lf 811059)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 11806208974138999439392) (lf 68725718556749) (lf 3547567)) (node (lf 828759099802157192) (lf 119310502125705) (lf 123710025113761) (lf 3227975))) (node (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 123709085573321) (lf 139104396091565)) (node (node (lf 837756402579759250) (lf 128655746220096) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311917) (lf 136903762043093) (lf 2072701)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 139103322218653) (lf 3227925)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 7315677253) (lf 3359063))) (node (node (node (lf 810733705035423890) (lf 131952670539816) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737953542169) (lf 5839151123) (lf 69826438291503)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (lf 139101174472885) (lf 9150562459341049888920) (lf 210015244632126)) (node (lf 29139809902627) (lf 5704818755) (lf 69825498701855) (lf 3293473)) (node (lf 12684992677) (lf 5436448843) (lf 925799) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3457387) (lf 141841429446674) (lf 141841429446674)) (lf 3288719403) (lf 6241787981) (lf 6912811049)) (node (node (lf 47830836387863) (lf 102266661453876) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023593) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 14832378013) (lf 138552693194836) (lf 14832378013) (lf 14832378013)) (lf 7084401006900703232156) (lf 52232909905947) (lf 141304359002361)) (node (lf 95119098552483) (lf 112713432342723) (lf 69825364418591) (lf 3178801))) (node (node (node (lf 1417373) (lf 3506553) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 1753174) (lf 88520954929301) (lf 88520954929301)) (lf 1116998273120764056) (lf 12617996333166656897046) (lf 141303419363505)) (node (node (lf 10805829783) (lf 139652607492186) (lf 10805829783) (lf 10805829783)) (lf 1144019871287689390) (lf 53332555816989) (lf 9482770504547611443392)) (node (lf 101716168335525) (lf 127007486189767) (lf 53332690018385) (lf 3277119))) (node (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (lf 864788446912544936) (lf 14966972615) (lf 8389533805)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 66526963769429) (lf 2040023)) (node (node (lf 53330676293657) (lf 136355548954736) (lf 53330676293657) (lf 53330676293657)) (lf 106115557171377) (lf 139103322218715) (lf 3244301)) (node (lf 10994520702001000833058) (lf 936859236700815496) (lf 9445746397716005126304) (lf 3342667))) (node (node (node (lf 10182836931263069331474) (lf 98967321215016) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11363464594523139899412) (lf 132506252353741) (lf 1135039063399170220)) (node (node (lf 2214830107) (lf 116561655005256) (lf 2214830107) (lf 2214830107)) (lf 106115557187765) (lf 136904298930389) (lf 141304224653533)) (node (lf 1008911880453079192) (lf 6644342851) (lf 9298167940976811344028) (lf 3277079)) (node (lf 3288703013) (lf 129206375243971) (lf 565285) (lf 3359067)))) (node (node (node (node (lf 13020446866) (lf 3457393) (lf 13020446866) (lf 13020446866)) (lf 7449468971) (lf 7315628109) (lf 991305)) (node (node (lf 118207768879251) (lf 117659824472116) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703145) (lf 12544200349672429731860) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 122610379350219) (lf 141304224751857)) (node (lf 94569275629730) (lf 112163609419970) (lf 140202833862875) (lf 3391797))) (node (node (node (lf 385055) (lf 3375485) (lf 385055) (lf 385055)) (lf 62125695672361) (lf 6376005711) (lf 130857723322538)) (node (node (lf 119307817394325) (lf 1917034) (lf 119307817394325) (lf 119307817394325)) (lf 34638710399003) (lf 1777753) (lf 1153054011731837136)) (node (node (lf 12819095707) (lf 136354475212896) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 68725718605901) (lf 3219847)) (node (lf 97318121808009) (lf 1035945575865442498) (lf 12986944728738600517664) (lf 3408193))) (node (node (node (lf 5570256915) (lf 102264782405656) (lf 5570256915) (lf 5570256915)) (lf 3557187619) (lf 1712209) (lf 8389500973)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 66526963769417) (lf 2039929)) (node (node (lf 106113677910173) (lf 139654620758136) (lf 106113677910173) (lf 106113677910173)) (lf 141300197728433) (lf 121510733455517) (lf 3162383)) (node (lf 102815948431523) (lf 1663051) (lf 876643) (lf 3244369))) (node (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524836) (lf 1080987069898670284) (lf 69826572574823)) (node (node (lf 2214830101) (lf 128656283091016) (lf 2214830101) (lf 2214830101)) (lf 103916399665325) (lf 136903762026649) (lf 140754468831420)) (node (lf 3422904355) (lf 97322144410151951708749891) (lf 53332690034775) (lf 3162395)) (node (lf 11879686315) (lf 129207314800843) (lf 7449927751) (lf 3277149)))) (node (node (node (node (lf 110512261243017) (lf 3424627) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 14832738507) (lf 59930565173291)) (node (node (lf 117658348609682) (lf 131953475846196) (lf 117658348609682) (lf 117658348609682)) (lf 136901614280873) (lf 121510599237781) (lf 9372026984762097385646)) (node (node (lf 4228128799) (lf 138552827412566) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 999920078253801626) (lf 141304224686273)) (node (lf 127004935774371) (lf 56630687899719) (lf 9371954918371161194702) (lf 3522869))) (node (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 7449731147) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 2080894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455803985946) (lf 48934106603545) (lf 1153054011731607728)) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (lf 35738222010401) (lf 53332555767837) (lf 3416479)) (node (lf 792726454291169416) (lf 119310502125765) (lf 141302345490653) (lf 3391811))) (node (node (node (lf 84672462880915) (lf 117657945423896) (lf 84672462880915) (lf 84672462880915)) (lf 11289668610479358230546) (lf 12396716465226540220488) (lf 139104127639757)) (node (node (lf 102815008776339) (lf 119859653066816) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860061) (lf 103971162662587912732344344) (lf 16711884985)) (node (lf 123708011454623) (lf 7121298999747529801888) (lf 139103322218709) (lf 3293455)) (node (lf 129204361715875) (lf 58829979639883) (lf 7181459523) (lf 3424597))) (node (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 5704933395) (lf 69826438324303)) (node (node (lf 6241361941) (lf 139651399532616) (lf 6241361941) (lf 6241361941)) (lf 139100906021021) (lf 136903761928345) (lf 2089087)) (node (lf 11476983971) (lf 1613893) (lf 69825498701911) (lf 3178785)) (node (lf 11879686309) (lf 1053962173398221003) (lf 131407143297191) (lf 3408225)))) (node (node (node (node (lf 368669) (lf 3375481) (lf 368669) (lf 368669)) (lf 16040452267) (lf 15906513101) (lf 13355938164705535279146)) (node (node (lf 48930482233365) (lf 1523770) (lf 48930482233365) (lf 48930482233365)) (lf 136902151184537) (lf 120960776315028) (lf 13577312605488510795824)) (node (node (lf 6375596059) (lf 128657491050586) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 1810525) (lf 141303956119745)) (node (lf 126455515504802) (lf 113812943986883) (lf 1843297) (lf 3440955))) (node (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 14966989007) (lf 7315742797)) (node (node (lf 7969822190145161560200) (lf 117660227125306) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466222637226) (lf 66526426882121) (lf 679987)) (node (node (lf 53330676293663) (lf 131957099724906) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421857) (lf 68725718556701) (lf 3383707)) (node (lf 1400875) (lf 119311039013061) (lf 123709622460577) (lf 3342663))) (node (node (node (lf 29139004497941) (lf 131951596797976) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286613) (lf 132505178595529) (lf 1135039063399416012)) (node (node (lf 981871590655615122) (lf 131954281152576) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311901) (lf 119311441764505) (lf 208915598770268)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 139103053717709) (lf 3277077)) (node (lf 1053937981860438178) (lf 12175328519692063703115) (lf 7315677221) (lf 3408215))) (node (node (node (lf 954848893111279762) (lf 136350717116456) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524816023605) (lf 6107586627) (lf 110620845065368920025317422)) (node (node (lf 12684861595) (lf 126458065109076) (lf 12684861595) (lf 12684861595)) (lf 139101174472877) (lf 9150593986187843141784) (lf 210015244501054)) (node (lf 3557072931) (lf 46734412161093) (lf 69825364451415) (lf 3162411)) (node (lf 15906218149) (lf 5167996997) (lf 991335) (lf 3391845))))) (node (node (node (node (node (lf 1335443) (lf 3539307) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 7315529805) (lf 991345)) (node (node (lf 1252017190694215698) (lf 105565196386356) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 66524816023577) (lf 46734814781461) (lf 132507192058063)) (node (node (lf 12684861589) (lf 139652204838996) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 12765570287955625001034) (lf 141304359002353)) (node (lf 99517145063587) (lf 117111478853827) (lf 105784551419033653416149022) (lf 3260721))) (node (node (node (lf 1679517) (lf 3539321) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 1695823) (lf 130307900137643)) (node (node (lf 119307280507029) (lf 1785946) (lf 119307280507029) (lf 119307280507029)) (lf 1116998273120665752) (lf 14564384919) (lf 141303419347153)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (lf 1144019871287689374) (lf 51133398294605) (lf 3162371)) (node (lf 92919941079177) (lf 127007486173379) (lf 53332690018337) (lf 3309887))) (node (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328744) (lf 16040714439) (lf 7584194637)) (node (node (lf 10404224882845128286226) (lf 131953878499386) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026805) (lf 53332287332377) (lf 2089191)) (node (node (lf 10625612834976808796184) (lf 138554572243056) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557171361) (lf 123709890977949) (lf 3260685)) (node (lf 10994736874783114616866) (lf 972888033719779464) (lf 9445746397715736690848) (lf 3391821))) (node (node (node (lf 10182981046451145187346) (lf 1376296) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608667668) (lf 132506252353737) (lf 1957999)) (node (node (lf 1946378261) (lf 117661166649416) (lf 1946378261) (lf 1946378261)) (lf 106115557187757) (lf 123709622493337) (lf 141304224522429)) (node (lf 1008911880453062808) (lf 5033746499) (lf 9298154428528259072156) (lf 3408153)) (node (lf 7315267629) (lf 129207314784459) (lf 7315431461) (lf 3391835)))) (node (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 100344827939109294114947140) (lf 991273)) (node (node (lf 118208171548823) (lf 123157382692916) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 12544182333624451366932) (lf 131407411994799)) (node (node (lf 1302559) (lf 128657222615126) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 122610379350171) (lf 141304224751841)) (node (lf 98967590576290) (lf 116561924366530) (lf 123710025195679) (lf 3424565))) (node (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (lf 62126769446953) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 101715094446217) (lf 1966192) (lf 101715094446217) (lf 101715094446217)) (lf 34638576115739) (lf 53332287348821) (lf 1153054011731837104)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 35738356260921) (lf 68725718605853) (lf 3227907)) (node (lf 101716705222793) (lf 1646665) (lf 12986944728738600452128) (lf 3440961))) (node (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 53332287234073) (lf 206716306915384)) (node (node (lf 123705863954589) (lf 139654889193596) (lf 123705863954589) (lf 123705863954589)) (lf 141300197728417) (lf 139103053766861) (lf 3211535)) (node (lf 129204227498147) (lf 43435877294147) (lf 811075) (lf 3342673))) (node (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 103366442524820) (lf 5839167571) (lf 69826572574799)) (node (node (lf 4093911069) (lf 131954818023496) (lf 4093911069) (lf 4093911069)) (lf 103916399665309) (lf 136904298930377) (lf 140754468700348)) (node (lf 6644129827) (lf 13356277955) (lf 69825498701915) (lf 3195163)) (node (lf 11611234469) (lf 129207314768067) (lf 13208364209366475784230) (lf 3318163)))) (node (node (node (node (lf 11275534473) (lf 3506547) (lf 11275534473) (lf 11275534473)) (lf 16040468655) (lf 15906480331) (lf 61030076801067)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 121510330671253) (lf 9372022478413690945710)) (node (node (lf 6375612447) (lf 139652339056726) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 122060556427418) (lf 141304224555201)) (node (lf 127005338443943) (lf 56630687883331) (lf 9371954918371161194654) (lf 3277113))) (node (node (node (lf 1695903) (lf 3506557) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 7449731143) (lf 7584194667)) (node (node (lf 7969714099905612644488) (lf 105565599039546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584825526706189451290) (lf 53332287348809) (lf 1153054011597390000)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806208975238779568176) (lf 68725987057741) (lf 3449251)) (node (lf 828755251310133384) (lf 110514274869385) (lf 141302345490649) (lf 3227973))) (node (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 114912858317001) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 123158187999296) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 123709622509781) (lf 141303956054201)) (node (lf 106113677893785) (lf 9445602264933595545776) (lf 123709890928797) (lf 3326223)) (node (lf 129205167055019) (lf 58829979607107) (lf 811077) (lf 3490133))) (node (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 6107619411) (lf 69826438324271)) (node (node (lf 6241624093) (lf 117661971955796) (lf 6241624093) (lf 6241624093)) (lf 106115557138605) (lf 8265118743802991411352) (lf 69826438225983)) (node (lf 93469629776035) (lf 46734143692867) (lf 53332690001951) (lf 3211553)) (node (lf 12685025453) (lf 1053962173398212802) (lf 15503777959) (lf 3440993)))) (node (node (node (node (lf 630813) (lf 3408249) (lf 630813) (lf 630813)) (lf 12819226791) (lf 14832738501) (lf 13355929156955920744490)) (node (node (lf 84628054144109948558278664) (lf 1572928) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136901614182553) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 4228112407) (lf 131956025983066) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 53332555817045) (lf 141303419248833)) (node (lf 1384489) (lf 118210990497987) (lf 53332690051161) (lf 3522875))) (node (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 16040730831) (lf 7315742765)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 48934106505241) (lf 203416228479026)) (node (node (lf 35736342732825) (lf 136355146301546) (lf 35736342732825) (lf 35736342732825)) (lf 106115691389089) (lf 105180088500219139439820828) (lf 3227913)) (node (lf 32438613270563) (lf 114912455598217) (lf 9445746397716005191888) (lf 3162443))) (node (node (node (lf 46731190542357) (lf 136349643374616) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 132506252353743) (lf 1135039063399415980)) (node (node (lf 981886983952629915) (lf 136352327729216) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810925) (lf 136904298930391) (lf 208915598770236)) (node (lf 864779649745649816) (lf 9445602263833815416992) (lf 139103053717661) (lf 3326229)) (node (lf 1417261) (lf 120410416455883) (lf 6644342821) (lf 3424599))) (node (node (node (lf 954862087519248530) (lf 138549740404776) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339638497305) (lf 6107586579) (lf 132507192090855)) (node (node (lf 14832345243) (lf 128657088397396) (lf 14832345243) (lf 14832345243)) (lf 139101174472861) (lf 1794139) (lf 1720444884026638398)) (node (lf 29140078370853) (lf 5704851525) (lf 69825364451407) (lf 3195179)) (node (lf 15906349229) (lf 6241755211) (lf 843849) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24b24a8c0fb0055 0x254e4818913095e 0x255626284b31215 0x255447b84b911f5) (w 0x181c49a495392a6 0x17ec4a249558bfa 0x220a4aac955126e 0x9b44abc89f04fa)) (q (w 0x12f4452495984ee 0x12f4474495b9142 0x1334473495d8972 0x219a4aec95d1216) (w 0x258644f895f850a 0x20ca4b1c27d113d 0x1d3c01949658e6e 0x1cac415874e92cf))) (q (q (w 0x1b7a4b4c0050066 0x25b6322896b85b2 0xaa4b7c2e5057d 0x1f224b8c6570caa) (w 0x1d024b9c7bf1052 0x25d601187271052 0xfbc3184977800a 0x1c9e393800492f3)) (q (w 0x25ee011872d0e85 0x1c144aa497d8e9e 0x7fc20b802a92ff 0x25c24c0c62d0c66) (w 0x153c015498385ea 0x140c18974930b 0x261e39e87d092eb 0x262649585fb124d)))) (q (q (q (w 0x25524c5c72b0009 0x25fa4c6c6c10d8e 0x1bc437786c70c9e 0x263e211862a92ff) (w 0x145a4c8c9870fb5 0x15c246499381b2 0x265e418881e932b 0x14624ccc4170dd5)) (q (w 0x18ec30c499b882e 0x764319499d8b9a 0x1cac2e78004933f 0x10544cc49a18e5a) (w 0x268e20f802a9333 0x269612582d104bd 0x1dcc3c0c8090f01 0x265e4cb878c934f))) (q (q (w 0x1d443ddc81b0f75 0x1f7c41188409353 0x1e6639e87989357 0x148c37049ad8562) (w 0x26c641e883a935f 0x20c43e949b3903a 0x26de3fd8792936b 0x1f5a4dcc2630fae)) (q (w 0x26cc36749bb8e72 0x26fe17e802a937b 0x1cd44e0c81f0d9d 0x6e24e1c7d30e6b) (w 0x1cec3ca49c58486 0x1cd639a878c8f2b 0x271e39e883b0df5 0x1bf24e4c24306bd))))) (q (q (q (q (w 0x26c43c549cb8ade 0x273e418882e939b 0x157437549d1903e 0xe261c4849893a7) (w 0x1afc3c5883d1021 0x275e16586e093ab 0xafa4ecc46f091d 0x90c1ae49db85e2)) (q (w 0x1cf441d86fc93bb 0x128c21b86f893bf 0x278e4ef878a93c3 0x1d3c3b7c82b0edd) (w 0x1bea4f2c0330192 0xca24f3c6fd0872 0x208c3d749e9826a 0x20a43b649eb9042))) (q (q (w 0x20824f6c7850edb 0xe2c24c49ef8e6e 0x1daa4f9c55313e3 0x196c015476b8ff6) (w 0x1ff641887fc93eb 0x1be23c6c8310f19 0x15e42d889f7885e 0x261e4c3883a93f3)) (q (w 0x1f5c3708739106d 0x1cde39b87f68e73 0x1fca4fdc21f0075 0x15d437e49fd9362) (w 0x28064b287d493ff 0x27d24b2c9650f1d 0x196435b4a038cb2 0x281e33c86f8940b)))) (q (q (q (w 0x1bc2504c2fb0ddd 0x1af42474a0b85e2 0x1f4c41887f4941b 0x283e16882b28fa7) (w 0x1cce01987330ead 0x1d5e146824306a9 0x2722508c2e504d9 0x10b44fb49c9851a)) (q (w 0x1d84414877493ef 0x284e32286de8ec3 0xc643a988090f49 0x7ec13847a58066) (w 0x285e14b86d8942b 0x128a3edc83d0fb5 0x208c3ef4a199322 0x286e4d584a28fbf))) (q (q (w 0x1cf639e883b13fd 0x1b7441dc9b11059 0x287e4da881e943b 0x1ab2510c193036d) (w 0x1ad2511c6b7042e 0x9f43674a258472 0x41421189f4944f 0x28a617d826e93eb)) (q (w 0x2ea515c4f10b8d 0x1ad2516c29902ba 0x2612517c4430876 0x180443649858aa2) (w 0x184443b4a318bfe 0x28d65188a3391d6 0x28de477861110f5 0x1bac37682fd1309)))))) (q (q (q (q (q (w 0x28e617f86ee85fb 0x196c32c89850056 0x17ec4864a3b85fa 0x28fe34486b4947b) (w 0x28dc304860b10d9 0x290620f838e946f 0x108c015855b0cc5 0x26fe17f89be9487)) (q (w 0x1bb4522c55f1405 0x19644e94a478dde 0x274e38a8a47137e 0x29261b88413071d) (w 0x1bfa3dfc8290f7d 0x1fbc40546ff861e 0x292e019867d0eaa 0x1b82526c06104c1))) (q (q (w 0x26ec2464a4f85b2 0x18ec36e4a51906e 0x29561ca84a294a7 0x1232393c7290e4d) (w 0x295e237872980c2 0x8a52cc2830d9d 0x15ac28b47418e82 0x92c163825e94b7)) (q (w 0x1844ec4a5d84fa 0x297e02e826093b3 0x188430d840107b1 0x18864be80328803) (w 0x1cb6396837b1315 0x1b7a395c82b0e55 0x11e4393497d8c76 0x298613b86ce9317)))) (q (q (q (w 0x14cc2468a010dc5 0x15d437c46e388de 0x1cee39d87b094c7 0x1bba3d8c73504cd) (w 0x4ec2d84a658a8a 0x299e237848c8277 0x1be2534c30d0df9 0x15b42d54a6b8cd6)) (q (w 0x29be237848a94db 0x122a538c6670d61 0x5142d64a7386fe 0x29de0c0826294eb) (w 0x1b8250cca1914cd 0x1cdc4104a79858a 0xa1c0a286cf0b5a 0x128c4c8848a8e6f))) (q (q (w 0x2086237839506fe 0x26463ee88311025 0x29ee26582870d9d 0x122a4e1c9c30919) (w 0x200253ec8451376 0x114c2d548019046 0xca53fc4c308a7 0x1dc15349a99352)) (q (w 0x134439b42a38546 0xcc619885ac8e6f 0x97a540c07104e5 0x273c3fa4a838302) (w 0x2a1e41d86f8950b 0x20ec3704a898dba 0x2a3634a862a9517 0x1b82547c7db0fe5))))) (q (q (q (q (w 0x1fec3fc4a9185a2 0x2a4e4fe85ac8ff3 0x9823a8c7510065 0x1bea54ac2c70496) (w 0x26dc1304a97861e 0xfc431847d78fae 0x287e50f848a936f 0x114a406c80f1019)) (q (w 0xc341ad4453896e 0x1da641187689533 0x1f523ffc8230ffd 0x280424547d59046) (w 0x2645334a9b8dba 0x2a7e125825e953b 0x21c3a988090ec9 0x26442514aa18066))) (q (q (w 0x41c50149918d7e 0xfce1b883f29547 0x14623a6c8290e99 0x17344994aa581fa) (w 0x17fc4734aa78b96 0x2aae26d849c9553 0xc12556c24b1139 0x11c45394aaf83ee)) (q (w 0x230445f8a738986 0x1ad2558c8bb1172 0x23f2345c2390d16 0x1afa559c8e50bfe) (w 0x107423448139026 0x231416588da956b 0x2ae62578a6e956f 0x2aee01380290609)))) (q (q (q (w 0x15cc2d8842b0945 0x1cde2b787368ae7 0x156c0154abd8a3e 0x15740154abf8ab2) (w 0xc3c19b4ac18abe 0x24ac49888c1045e 0x161437e4ac390ea 0x1b8407785ac958b)) (q (w 0x3be41987f70a72 0xc9619380350649 0xc9e07e89990055 0x2b1e28b851303fe) (w 0x1982564c54b0dde 0x227a565c027004a 0x2b3e37d8acd861e 0x197a3dcc8290f71))) (q (q (w 0x260232ec65d0052 0x197e16182bd01fa 0x1ad24c0c5fd11f9 0x23e2568c71f08ce) (w 0x19144804ad388ee 0x2b5e2fd890095ab 0x2b6609180f902c1 0x170256dc6730df1)) (q (w 0x20bc36f4add88c2 0x148c36e482f9062 0x5427a80ba95bf 0x2b8e0ba82bc95c3) (w 0x63a572c0150169 0x13d436c4ae782e6 0x2bae17586ec95d3 0x123dbc81b0f6d))))))) (q (q (q (q (q (q (w 0x273c3ee472b8e56 0x2bbe094835c95db 0x2bc6357841d0d69 0x23e2579c5bd0d6d) (w 0x11dc2514af58a46 0x1fbc3a44af78afa 0x3d413047498046 0x174170826095f3)) (q (w 0x2bee2bd86fc80bb 0xb8416f85370045 0x1b8257ec6df0dba 0x2c0629c8aff85c2) (w 0xca581c1f303b9 0x74415e474d8e9a 0x1944329802a960b 0x1bb44fa86ee960f))) (q (q (w 0x2c2602c80a093eb 0x207a585c12f057d 0x1904011482f905e 0x20ac3a18afd0c86) (w 0x2c0433a80330e9e 0x1d3e30688e48e87 0x1e3a401c8311005 0x189c28c478f9046)) (q (w 0x24042fd88fc95fb 0x2c3e00a80bc961b 0x2012417c82f0d9d 0x541e44805901e) (w 0x1abc21f86b6901f 0x112421e86b49623 0x2c5632786ec9627 0x17142df815d09f5)))) (q (q (q (w 0xbac4fa835e962f 0x2c6600a80ba93eb 0xc2a4fac71513e9 0x9ec19c4b1b8052) (w 0x7b41244b1d828a 0x61c0c581dc8493 0xfce20983f2963f 0x2baa590c2911421)) (q (w 0x7bc5734aeb8e22 0x289e25c8a2695cf 0x2ba2570c29f15c1 0x1c5451d4ae9853e) (w 0x1cbe39780049477 0x8a002c7310009 0x1d1401147318e8e 0x8e3a580228e8b))) (q (q (w 0xca3a3c7530065 0x1e2412a40338eaa 0xdb63da836c84ab 0x1afa207c7c7081d) (w 0x205435f474b9022 0x1d5640b86be8ea7 0x1f8235fc8190d7d 0x1fec3f547898ff6)) (q (w 0x1e7e3d9879e8f6b 0x1d2a3d9c83d0fc9 0x20c43cd474b907a 0x1f1e41887e68f37) (w 0x103a1b6c83106d9 0x20c4409440f9062 0x1d4e41187528fc3 0x1e8a3bec8290ef9))))) (q (q (q (q (w 0x20ac3bf47a39052 0x1f0641587c08eff 0x1d6a39fc81b0e7d 0x206c397475b9036) (w 0x95640d82548e5f 0x1f0a3c3c8090f0d 0x202439847c39012 0x1d1e40487468e63)) (q (w 0xca3bdc7ef0ef5 0x1ea43af40338fde 0x163d480048ebf 0x922011c7a90045) (w 0x12c441042498422 0x1b8e25786e28f53 0x1f9631581f30c65 0x2a0a3f3c3ef06e5))) (q (q (w 0x12623f5c24b04f2 0xfbc1f3850d071a 0x9bc0fd818c8fdf 0x6044d247fb84e2) (w 0x244c25d885e9013 0x134442a4811925a 0x7b431648138972 0x127c0848498902b)) (q (w 0x242c2608858902f 0x23c2408c8111026 0x133e496885f099e 0x204e47484d110a1) (w 0x204c26684d310b1 0xdc2ca44cf899e 0xd42cc45958b2e 0x204e22486950b2f)))) (q (q (q (w 0x2066322863b1279 0x22b240dc12f01b5 0x250a410c8af14d6 0x2b3437e48238c76) (w 0xeb2415c89d1053 0x4cc0494831888a 0x11142208372907b 0x18cc3f281da9647)) (q (w 0x18aa592c0390882 0x2c1c3164b27960e 0x183c4404b2983b2 0x2cb631d88ac9657) (w 0xa2643382891095 0x2cbe03c82f904dd 0x2432598c3bd0d61 0x113c3104b338bfa))) (q (q (w 0x12e4438444f88a2 0x2cd6367860f10ea 0x237259bc1d90cbd 0x2cee4358b398c16) (w 0x2cf621e84450791 0x24c448b856d1249 0x15bc2ba8908967f 0x24642be890a9683)) (q (w 0x1faa59fcb3f1682 0xab428447eb858e 0x207c3c687c704be 0x92c0c0851f0d9e) (w 0x220c453846f0502 0x228c45288a910ce 0xa044414b418dfa 0x27bc59a8b4390ce)))))) (q (q (q (q (q (w 0x221a5a0cb411082 0x21925a2c86b0502 0xa165a2828504fa 0x16b44fc85310c41) (w 0x104214896893f3 0x141c2e785d10b56 0x1f843fc848d0a12 0x207c41289b50f8e)) (q (w 0xbfc5014b458a3e 0x4e43568359168f 0x2d262d585ad089a 0x1f543a985d70915) (w 0x181c43d8b490fee 0x175e28f86f90cce 0x21a25a4c76f12cd 0x278c3f54b4b8c1e))) (q (q (w 0x1dd40a349e3861e 0x2d3e1668976969b 0x29da5a8cb2b1299 0x254c5a04a7780c2) (w 0x22c45a58b51167e 0x2d4e30788729683 0x1f825aac60f10e1 0x1b3c43b881f0b96)) (q (w 0x92c30786c71686 0x21925a9cb5308e2 0x2d4e5a98b578c1e 0x1b1c3f085cb11f9) (w 0x11dc12586cf103e 0x23e447b888b0502 0x254c5a58b5310de 0x180449b4b539682)))) (q (q (q (w 0x2d045a9887d0d8e 0x2d4e1c0848a9683 0x1c9c3a08b598a62 0x1744031805b059a) (w 0x1f841318a9f0b9e 0x2d6e12589b50f1a 0x2d761cd80050f79 0x1f0c3bc44318862)) (q (w 0x16b4214814707b6 0x128c3ed87f30b56 0x18402d80c30862 0x17341bf838100c6) (w 0x141c2e585cf0ba2 0x122c53387eb0a12 0x26d43c687c70fc2 0x2d7e28f84710496))) (q (q (w 0x2d860a387310ef1 0x3041fd8061059a 0x141c53387eb153e 0x1fa44dd87950a12) (w 0x92c3a987550d7e 0x2d725b1c18108e2 0x122c533837f00b6 0x2d762e885cf0b96)) (q (w 0x30406283fb169d 0x1e542848507153e 0x2d743e887d90f66 0x11c45b185cf0ba2) (w 0x21a3ecc42b0302 0x30406281470ec2 0x2d743a947618226 0x1d8428487e90faa))))) (q (q (q (q (w 0x44c3ec827904fe 0x12942d585ad0856 0x2d7c3ee87f50946 0x1d86238824b0a3e) (w 0x1baa3ecc6c3124d 0x26641b98421083e 0x22943b088a8969f 0x1f8441f4761967e)) (q (w 0x229425788a896bb 0x1b0c43b47618ec2 0x1d844334b5f8b96 0xc545504761914e) (w 0x1bbc17f897096c7 0x18442184b658dd6 0x1d863b088a296cf 0x2da62e585d10861))) (q (q (w 0xe6a3b0c7611105 0x2ac424583af06f6 0x22fc23888c10a3e 0x3940634b6b9176) (w 0x11525b6c113008e 0x2dac1d783810cda 0x1fa43ea8ab10916 0x1f3c3b98b6d0a12)) (q (w 0x83c39987470f7a 0x1bf437c842b0226 0x128c25285ab0b5a 0x147c3ee87f5107e) (w 0x230425788bf08e2 0x1cbc3b84b6b9176 0x1f84063824d16db 0x128c2528b690232)))) (q (q (q (w 0x2dbe5a480c696d3 0x16b408a8435041e 0x21143f986fd0df2 0x16c5b487890fb6) (w 0x141c1d7837b00c6 0x2ac42458a670a12 0x12bc5b589b50f8e 0x22fc45e851f08e2)) (q (w 0x230445d88cd110a 0x2d043608b3f0ec2 0x22fe307892c8ec3 0x2ac6439860f1241) (w 0x244a5a0c24b0fc1 0x183c4814b6996aa 0x183c43b4b6b90de 0x225a49bc93716e3))) (q (q (w 0x2dd64328b738c1e 0x2dde4b889bf0dd9 0x2de65b2855f0aba 0xaa44158b7b915a) (w 0x2df641f85cd116a 0x2cea5bfcb79154d 0x9fc54f4b3b8c9e 0x2b32156c2ad028e)) (q (w 0x2de44714b7b96f6 0x1fac5bd8b819286 0x2df62e68b7d0f1a 0x2df45c1c6c31271) (w 0x9fc0334b7d8b96 0xb341328a9f007e 0x92c29285210e82 0x16b406082ac8a43)))))))) (q (q (q (q (q (q (q (w 0x1d743bc85210a12 0x1be421b87470e9a 0x22d4156c11f062a 0x1ed441f87eb094a) (w 0x26443f9878b0f12 0x2df43a587550fc2 0x60412584770902 0x2df63618b7e8a43)) (q (w 0x30c3958763010d 0x2a7c159803f04fe 0x129437782c504ca 0x20fc3c787df0f36) (w 0x92c23b89ff1082 0xfe2e885cf0302 0x193c19b822f1291 0xb1c3c686eb0f5a))) (q (q (w 0x2e044a187eb04f2 0x2e0c01fc5cd007e 0x22d2043c51d0b96 0x1f8441f87638dfa) (w 0x92c23b808716ff 0x141c0628b66810f 0x1f7c3e384a30a12 0x172c23b8841107e)) (q (w 0x18c25b3c5d10b9e 0x1ecc0f88507079a 0x1fac4b8878b0dda 0x1bf45c089431582) (w 0x173401f855f16ce 0x92c23b8b7f08ee 0x21045b38752807f 0x21c01f894f13fe)))) (q (q (q (w 0xfe12584770a42 0x219a043ca6b10f5 0xfe4548883007e 0x20fc37c86730fb1) (w 0x2de449485cd0fc2 0x24c443a89e311ae 0x1b0c45545218496 0x2dec5b3c6730fb3)) (q (w 0x23625bdc6fd0df2 0x1d4c2e58b7d0d86 0x92c4f18b7b1082 0x2dfe14e86d896fb) (w 0x1b0c49d4b8390c6 0x1fac3c5874b0b96 0x92c5be8b8311c6 0x1f8441f8b7a96fb))) (q (q (w 0x12ec5be888116be 0x12b423b824b0a42 0x229c01f88b31106 0x1f8201fcb3f114a) (w 0x2de440f89290b9a 0x11dc14088d7166a 0x21d448c892d13c6 0x14861258b3f1262)) (q (w 0x1fe425182ad0949 0x20943c687c70fb6 0xa0459a881f103a 0x12045bc86fd127e) (w 0x278c0c085cd0d72 0x2dee5bc893e96bf 0x12e459a89b316bd 0x2d7e2e68b7b0502))))) (q (q (q (q (w 0x128c25282ad0df9 0x1f1c3ed89b10ff2 0x207c40e88250f1a 0xa0425c8b35055b) (w 0x6044f18b5f11be 0x20725afc6b90902 0x21ac59a830f0e7a 0x21f443c8b79050a)) (q (w 0x289a39ec5cd16be 0x22045c087eb132e 0x278c46a4a27929a 0x1cf4439891d16f2) (w 0x148459f85cd144e 0x1cf61408b348a43 0x29ac48ec9d31289 0x207439e88df16f6))) (q (q (w 0x20fc37e830f0e96 0x219c12584770fc2 0x253439e8880944f 0x11dc3a5881d144e) (w 0xc543104a278496 0x289c5584b35862e 0x2da45ba8b3f0a42 0x6044f182ac8a43)) (q (w 0x253c23b84b90e7a 0x22644a5891510fe 0xfc2908923125e 0xaa43b08481167e) (w 0xab641f86f8807f 0x14862e986730fc2 0x324033875b0ee1 0x39402081110ba7)))) (q (q (q (w 0x9841598b1d0672 0x8bc13c83368e7b 0x289e39d88468ec3 0x2ac625784b711c9) (w 0x2ac447d84b111d1 0x2d7e3fc85aa9563 0x2da6166817f04bd 0x1f825bec1470b65)) (q (w 0x25325c0c5d508fa 0x2cae01f8b2b0d8a 0x182c4f1891d11bd 0x248248ec60f0d8a) (w 0x183c48e856f0d8a 0x183c362894a923b 0x2476595803f123a 0x21f42fe86c910ed))) (q (q (w 0x247601f891d0d8a 0x2dca23fc47f0e5d 0x2474490c8650d8a 0x1b1445f491d807e) (w 0x247601f891d10ea 0x1cba394c4c70e51 0x2d0c3674b2b8ba2 0x2dce262884113de)) (q (w 0x11c45a28a610bad 0xc5418b830d098a 0x15bc37e830f10d6 0x21cc362887d16e6) (w 0x175e125887f10de 0x298623984750e4d 0x16bc1fd842907b5 0x143bb87c5028e)))))) (q (q (q (q (q (w 0x278c2e685d10e56 0x30406280c306d6 0x1639485090a0e 0x30e03089b90e51) (w 0x1b14458436b84fe 0x1f1c3fc800487f7 0x20fc42287d50ea6 0x183c2eb40059082)) (q (w 0x26e61258b688baf 0x2d1629a853112f5 0x247401f85d707f5 0x207c0c08b5a8baf) (w 0x253414084c50d9e 0x241c49284710d8a 0x247401f85d71102 0x24763cf88468baf))) (q (q (w 0x21d445f86c5007d 0xfe01f89210bae 0xe3401583711549 0x127425084e90842) (w 0x206a2ebc1ff0a96 0x266428c881b80a2 0x2b242eb81070056 0x152c37786eb03fe)) (q (w 0x22fe48e82b28baf 0x11041f9491d93fe 0x249615485d69243 0x2dda552c9710dd9) (w 0x2d965b2854f0aa2 0x234451d860b1201 0x1042e94b6993c6 0x1bbc56386ea8ba7)))) (q (q (q (w 0x15d436288f6958f 0x8344f24b6996d2 0x24945b4886e96e7 0x24942eb8906924b) (w 0xb1c39e49258552 0x21043c7824b061e 0x211c39d883f0f36 0x15d436289148e7b)) (q (w 0xfc49288b296d3 0x15c256849c924b 0x1e3c4f782610d9e 0x28ec043887896ef) (w 0x1bf4187886b16f2 0x21e2a58ac70ad6 0x108428c881b0941 0xa1417f89bf1332))) (q (q (w 0x2b1c043884116ee 0x1bac12582a910fa 0x21e2a586ef058a 0x1e3c142c181153d) (w 0x152c37782c51082 0x110459d83f29037 0x3f408385190942 0x1bac0ff8305158e)) (q (w 0x251259dc54b0dde 0x183c5bd8a3b14d6 0xaa437e830f1676 0x15ac5644b3b810e) (w 0x152c375881b1676 0x182c4a2481b810e 0xa0413c88df1476 0x21ba043c0871036))))) (q (q (q (q (w 0x51c2d7481b8c1e 0x2d440438b6a9593 0x2d46307894a810f 0x71c15b80410191) (w 0x21fa5b5c76f0efe 0x39c1594b5196a2 0x4a41ad4b7984c2 0x24940438b5096f7)) (q (w 0x8145a44087807e 0x98419b80410192 0xc3c16382b30562 0x1e6c420878f0496) (w 0x2496423873b107e 0x92c167806304c1 0x21e65b288789693 0xf3c3238451081d))) (q (q (w 0x1cc41bd82310a62 0x1dc43b9872f0f0e 0xc4020816b0192 0xacc1588a9f04c2) (w 0xc3c1638925066e 0x1cec41f879b0496 0x21043c78b49108e 0xb1c09e83388063)) (q (w 0x103e23784a4879f 0x28ec43d866b10f1 0xf3c0c180308c8f 0xb1c18784ff153e) (w 0x211c39d88410f1e 0x1e1e0e7862c8063 0x17543a9487992e2 0x280c59c492588e6)))) (q (q (q (w 0x1b0c49a4b518aa2 0x182c3008a3b1707 0x1bb45c3cb51170b 0x2e2643389e30dde) (w 0x1e3c5c482c50509 0xa1643386f91082 0x1bba5c4c18110cd 0xb1437682c7170e)) (q (w 0x2e1e420878f153e 0x26125c5c29d1095 0x1bbc5c5835703f2 0x2a7c13182c500c2) (w 0x1d940444b8d8496 0xdac050874708ea 0x2e2c09c84c700c2 0x26140fc835706b6))) (q (q (w 0x243a050c51d0dd2 0x284563436b8b9a 0x2e343c9876b05fa 0xc54567824b05fa) (w 0x2e245c386fb061a 0x15ac2bd85790aea 0x2372050c867050a 0x2442142c8db0cd6)) (q (w 0x269c0e34b878d8a 0x19b446c49a78192 0x1e2c4d8882a9713 0xaa437682c5153e) (w 0xb1c5a886ee9717 0x2d463c78a9f058a 0xa1650189710509 0x219c5a888411051))))))) (q (q (q (q (q (q (w 0x2e2e43381811716 0x2e3619b822f170d 0x2374335862d11b5 0x1eb43578667171a) (w 0xc143c681f703e2 0x1bac1628551153e 0x2e3e15486670dda 0xa141638a031719)) (q (w 0x2fc28b42858aa2 0x1bbc16282b3171b 0x2d443ce87af050a 0x15ac2ba86f7171e) (w 0x2840c0824b1716 0x2e1443340a190ce 0x18043058b82850b 0x28614280a096a3))) (q (q (w 0x28413c8285113d 0x16c5b940a190ce 0x2d2413082b30562 0x15ec2bc878d0f36) (w 0x1b3c37d86fd103e 0x131418782c70062 0x92c27f887d10d6 0x1e0449281c68063)) (q (w 0xa163b887730e5e 0xb1c19b81a1153d 0x1e3c423873b061e 0x131436747819082) (w 0x27bc3c088df124b 0x27dc2d547819082 0x1ddc3a68b451707 0x29dc0a34b858eea)))) (q (q (q (w 0x2d244dc89f9170a 0x207c412878d0ff2 0xc3c46f84c50d9e 0x92c37e8317062a) (w 0x60401847818f02 0x1b3c45849f98142 0x209c3d683390b4e 0x27e454f87950f1a)) (q (w 0xb1c05080310f02 0xde424545a7861e 0x16c4e1437988e6 0x183c46f478188ea) (w 0xc605080310b4e 0x2d141bc87810e5d 0x1d343a889670e82 0x1bec2bd8579062a))) (q (q (w 0x20744d889b50df2 0x1b3c40f878d1692 0x60c0be8647098a 0x17a431a82fc86f3) (w 0x98c5ad86b9090e 0x207c3fe878d06f2 0x92c43e84c50d9e 0x121e30788b086f3)) (q (w 0xc6050803106f2 0x2841bcc2811161 0x181c43d45a78062 0x1e06306886c8c8f) (w 0xc42d38b4310f9 0x11bc48b40318142 0xfc01888b48143 0xc5c5b14031810e))))) (q (q (q (q (w 0x169e0ba81da810f 0x1caa044c0470111 0x22ca436c47308ea 0x182c49540318062) (w 0x1024247487b9476 0x18425a847b14ce 0x1fc40a480c90b0e 0x1ccc3ba87410ede)) (q (w 0x394115874d12ce 0xcdc08e820d0872 0xac437d86fd0672 0x26c44dd87ad0566) (w 0x1e2c3c9878d0f32 0x9e4163830f0496 0x161e33989288457 0x235c115c22b0fd5))) (q (q (w 0x24c443a84ff10f6 0x2cec5bb88408fe3 0x24b4162856b0502 0x152c2eb86ef158e) (w 0x24bc43a87f111f6 0xaa412580311262 0x15d42074031807e 0x175e2e889a0807f)) (q (w 0x1fc630086c31121 0x21ee44a866d1121 0x21945ab87f1112d 0x2e0a018c0311343) (w 0x249445849f98af2 0x14cc548883313de 0x29de43388a906f2 0x202259dc6c51149)))) (q (q (q (w 0x2d5e4198b458f1e 0x12925adc5331522 0x2cec2ba846f010e 0x92c0c0826500b6) (w 0x27e441987df0f1e 0x20b44d888370ff2 0x9fc2998a9105a2 0x12bc59d408796b6)) (q (w 0x281a043c867010e 0x128a50dc5831436 0x160c4f04b63886e 0x29dc04388a88b07) (w 0x16c24640878062 0x5ec43649e188ea 0x3240318265091a 0xb444b3876f13c2))) (q (q (w 0x20cc3c787d50496 0x32253bc5331522 0x92c5a4826100b6 0x29dc26288b096ef) (w 0x2d0c4924a7789fe 0x20cc4f78a7710fa 0x15e42bd85331522 0x2e0e031826494ef)) (q (w 0x2cec53b4b858302 0x1bec37e89ff041a 0x1e644d882b30562 0xb442998a91105a) (w 0x2ddc1594a778496 0x20cc416878f0f32 0x26b43c54b8b8496 0x1d044d6c9b903c6)))))) (q (q (q (q (q (w 0x2a4436f853b0a7a 0x1d1c3a687731716 0x9925c5c24b05a2 0x740bf80c900b6) (w 0xac40b78617038e 0x1e3c3a987990566 0x185e1258833105a 0x8341588b450f39)) (q (w 0x22a25c7c24b05a2 0x21e018808714ee 0x1dec01981470ae5 0x1dc218dc31b0f4e) (w 0x82c15b80c91656 0x2784237824b0636 0x299c0318ab906ca 0x4542d6431b895e))) (q (q (w 0xc6e257831b0242 0x3242bb81110b59 0xac40b7872f0ee2 0xd94031831b0566) (w 0x2ae453389e10ea6 0x1b1448b84af08de 0xa0413c827f129a 0x1f7c3cc87f916b6)) (q (w 0x20cc41688370faa 0x24c444085331522 0x92c01882d1010e 0x51c2d8408789fe) (w 0x1fdc3bb896713ee 0x19344bd431b9082 0x1043b980c88ae7 0x92c4dc82610e62)))) (q (q (q (w 0x11ec02384a48ef7 0x71c3a186f88f4f 0xadc4b387830af2 0x1dec0bd897b0e92) (w 0x92c1688a9f1372 0x14dc5808315062e 0x29de420879d1522 0x25ec0f18b8d056d)) (q (w 0xb442b5857912ce 0x2cae18a83170496 0x15ca53bc83314ed 0x14dc16886df1602) (w 0x2cac18d85739522 0x1e741878315062e 0x147416886df1602 0xc6e4198a910a6e))) (q (q (w 0xadc06480891611 0x1dcc3b2897b03c6 0x15d42d1874712ce 0xc5418b824b0af2) (w 0xc5c2b989668113 0x281c3ec4573862a 0x13fc04485738ae6 0x14dc16886df1602)) (q (w 0x1e4c3b5831b1522 0x1e74419884114ee 0x18540e3408989fe 0x14dc5b085b08637) (w 0x168e2bc89f913ee 0x185626d84ed10a9 0xf4432085d50c31 0x259c397897b16d6))))) (q (q (q (q (w 0xb442bc86f70ea2 0xf4618a83170496 0x15ca044cb450111 0x20cc4208a910b3e) (w 0x2262438089168a 0x1ada0bfc17f04c9 0x60413245738482 0x99402b849c8b3f)) (q (w 0xde404447658302 0x13b436c47938062 0x228c13f82771096 0x21c01880890f26) (w 0x20dc3fc85ac8113 0x22604488668f27 0xaca4d6c24b1359 0x20fc3c7879b0ef6))) (q (q (w 0x259c5c786fb1082 0x1b7c29b89ad12f6 0x15ec12582d11522 0x1645b94a778af2) (w 0x98415982b10df6 0x20b43c787991362 0x92c1688a771066 0x172584c5790af6)) (q (w 0x2de2595cb0112ca 0x20cc416878f0f32 0x4422a4b459602 0x2962008c5b10146) (w 0xb445a24b5b89a2 0x29de53b8b458496 0x19c0e386390021 0xb401781190222)))) (q (q (q (w 0x1dec3e5875b0f06 0x12b44bd87450e92 0x5ec02b8041093a 0x2a7c13082b30562) (w 0x1da43c7879b0ff2 0x1bf4420883f108a 0x147429b89ad14ee 0x92c1688a910dbe)) (q (w 0x13fc5ab8011968a 0x2cec45847699146 0x1040334a778aea 0x1d143ad818104ca) (w 0x2c0436f853703c6 0x273c12582d11522 0x1e3c3cd82b30562 0x29dc37e8841107e))) (q (q (w 0xb443b4828104fe 0xc404488670496 0x1cc43f64087810e 0x1e3c3ce40898a7e) (w 0x3d4159828184c2 0x10344d6808901d6 0x92c1688a910dbe 0x2e3c08e89e48a7f)) (q (w 0x1bf44f380e70082 0x26c413082b30df6 0x20cc416878f0f32 0x14fe12582d10a7e) (w 0x1dea043c0871151 0x45405147698236 0x21c45a40a3823e 0x46402380c8810f))))))))) (q (q (q (q (q (q (q (q (w 0x2a4441d86fc808f 0x2f23f6c5230ade 0x3b45a649ad820a 0x27964fc85ad0e9a) (w 0x2a4453bc523114d 0xc440487951072 0x2c0643388a9010e 0x2c0257ac53315e9)) (q (w 0x172c455437986f2 0x11dc36187531603 0x148c54888331676 0x92c0188379114e) (w 0xc643388a9010e 0xce2043c6c91121 0x10442344379828a 0x2d3632686de9677))) (q (q (w 0x27e416984070c41 0xc5c37086dd0b56 0x1b3a5b9c6fd062a 0xc44414b7989a2) (w 0xc5c18a89668063 0x1b7c0f182b09723 0x113c5be4b9385a6 0x92c1678a5e96fb)) (q (w 0x2e563bf81c694bf 0x2be25cbc40d12f5 0x1eb2167c24b059e 0xb1c58e82b30f36) (w 0x14403d4af98496 0xf343154b9981f6 0x16c420285ac9737 0x2e763a38778880b)))) (q (q (q (w 0x113c5644b9f828e 0x2b260978518889f 0x2c7239ec2790e79 0x2e861878b1d858e) (w 0x21f25d1c60f10cd 0x1d6c0334487890e 0x121e5d18486974b 0x2ce2564cac90a25)) (q (w 0x2e9e18787110e1a 0x22ca5d4c2c504c1 0x2e9e0188487174e 0x5fe12582cd02fd) (w 0x2be437e80bf14b5 0x152c27f84810e7a 0x121c38687111672 0x21e41f942cd8062))) (q (q (w 0x254406d8037001a 0xdc45cc807500d6 0x145c24e84990826 0x27fc2b586150a26) (w 0x227a30ac54b0dfa 0x199c16686150e7a 0x1c4427f84810552 0x2ce2166c031090e)) (q (w 0x1c3416686fb0e7a 0x121c24080310e22 0xb364598ba709fe 0x297c13080590191) (w 0x1ebc3a3878f0ee6 0xb1c5d08af90ce2 0x15bc2bd88d5123e 0x92c37e86fb13ce))))) (q (q (q (q (w 0x9fc3868711159a 0x1cec5d08b388c2b 0x1c343888615108e 0x1bf230ac031090e) (w 0x15bc4154879861e 0x121c38882a911aa 0x1b1459f4a5b8062 0x296c18786fd15f3)) (q (w 0x2e040e34a5b890e 0x19c3ac877d0e4e 0x8a4020817b1673 0xacc15889b90286) (w 0xce419b8261153e 0x237418782c704f2 0x2e9e3cd824b123e 0x227a5d5c5cb0ea5))) (q (q (w 0xb1c3b04bad8e22 0x2e9c5d68761861e 0x20fc423878f0e76 0x1c3430a8a5b1082) (w 0x120424380310e22 0x297c4dc897a8c2b 0x1ecc3f94a5b84fe 0x1b0c301893894bf)) (q (w 0xc45d3c71b128e 0x2ebe24382cd0c2a 0x30406282291671 0xacc5d0833702f6) (w 0x2a7c13089b90562 0x211c3c7879b0e76 0x9e437e8841107e 0x2ebc470830f058e)))) (q (q (q (w 0xb3430a89230ade 0x2432166c24b0902 0x27fc5c346158d8a 0x234a59cc8dd061e) (w 0x5ec4d34b878d8a 0xacc158804101ce 0x1e6c4dc8261153e 0x19ac3d787ad0f1e)) (q (w 0x8bc37d83370ce2 0x2e1c18782c704f2 0x2ce4414857b0aea 0x2dda4d3c4ff0496) (w 0x8a4020817b050a 0x2a7c15982b11372 0x9e41e7833704c2 0x240446e830f058e))) (q (q (w 0xe6a114c78f0496 0x1d8444f428586d2 0x211c3cd873b0452 0x13fc4d38841107e) (w 0x23742b789e28453 0x15bc41443cf923e 0x15bc238851f000a 0x1612588d111aa)) (q (w 0x19c43358b6b12cd 0x39c0bd811d0ade 0xacc37e86fb13ce 0x26c41308a9f1372) (w 0x1eb43d5878f0f36 0x9e411783370f5e 0xf3c002830f058e 0x92c388870d0452)))))) (q (q (q (q (q (w 0x8a623784a2800b 0x2e9c4708b6913c5 0x121c01882cd000a 0x5ec0e3400590ce) (w 0x394132822f856e 0xb3600e824b01da 0xf3e5488a850b55 0x19c602c817b07a1)) (q (w 0x19243c8880d0d39 0x2e4459a8a5b045a 0x1e4630187d88ec3 0x121c018871b16a1) (w 0x11e623c84a29053 0x1bf441f89cf0021 0x120413f8acd0fda 0x13b428e8764934f))) (q (q (w 0x1e3c4e7884f1522 0x1bf4420883f0e7a 0x92c4d38acd0fda 0x2c2239ec48105a2) (w 0x92c13f8b2b0ade 0x269e13c889e8ecb 0x1e6413085d30565 0x44419882d0f1e)) (q (w 0x2b343b289a7168a 0x20a439e856f0af6 0xb44243824b0902 0x1da41174011800a) (w 0x20fc3c7879b134a 0x19bc3c186f91082 0x18e43248b350e92 0x14dc29985231202)))) (q (q (q (w 0xc541688a910dbe 0x2d5c125827f1656 0x14cc56a422f84fe 0x174e1688a910dbe) (w 0x14cc59a866f1201 0x16ba39ec5390a6e 0x1de422782cd0d36 0x19bc5c887470efe)) (q (w 0xc5418b890114d6 0x16b2166c6f9061e 0x16ba227c5a3173e 0x1ddc5c88147085e) (w 0x16c24187530bae 0xc5c227818104ca 0xb443c7830f062a 0xb345c286f90496))) (q (q (w 0x20cc3c787990e7a 0x26c437c824b05a2 0x174c41b87f9105a 0xb3629988a2828f) (w 0x1152217c66f115d 0x2e7c3e785af0d36 0x228c261842f0e66 0x840bf82cd13ca)) (q (w 0xc5418b8147003a 0x1be4419878f061e 0x20dc3fc882d1362 0x240200ec22f0ba6) (w 0x14dc29985a10ec2 0x9fc59586f70af2 0x26e433840218496 0x20143cc89a504c2))))) (q (q (q (q (w 0x20cc41a882d0f1e 0x15bc16880211522 0x86125827f1656 0x1d4a0a3c96504c1) (w 0xf445be816f0906 0x1fe441a8805061e 0x1d1c3bc8833106e 0x16c06482b7062a)) (q (w 0x15e45c8876f0ade 0x1e64168831700c6 0x5fe1258a91105a 0x16943a983650915) (w 0x6fc34e886d0e5e 0xadc0bf8649045a 0x167c02d80630192 0xc5c5c887510ede))) (q (q (w 0x1f5437b8579062a 0x20b43cc8835101a 0xb4454888330f1e 0x228c2b788af0496) (w 0x1c6c00e8021059a 0x8613f8a4c803b 0x2e0a00ec01d1599 0x11d443680c902f6)) (q (w 0x259c3c187730c2e 0x20cc3c780330e8e 0x1e64158820d0566 0x1bec08e824b105a) (w 0x26c415986fd13ce 0x14cc548882d0f32 0x4400e87ed1146 0xb44243824b0062)))) (q (q (q (w 0x2e52002c867000a 0x47410689670cd6 0x1bf44f386fb02f6 0x26e454f82b30562) (w 0x1eac3c7879b1362 0x9e456187af0f5a 0x235c495830f058e 0x92c15487110e1a)) (q (w 0xb44509401190ea 0x5ee3c78260803b 0x2aac15980570501 0x5fe125851d0a02) (w 0x2e2a0dfc16f0635 0xacc548811d0a52 0x1e2c3ca87991072 0xb44125827f0042))) (q (q (w 0x21d43c8892a841b 0x8be002822d890e 0x2a44419878f0fd5 0x14fc27f8b3f02fe) (w 0xc3c168848113c6 0x4443bd417f84f2 0xacc19c85290a76 0x1e6c39d8b491522)) (q (w 0x20fc423878f139e 0x9e4168824b1082 0x2a44294822a8503 0xc565ce81488457) (w 0x2d241598339023a 0x20e43c787990e76 0x8341158833105a 0x1bf44f386fb171e))))))) (q (q (q (q (q (q (w 0x9e40bf88fb0502 0x8bc38d88d7061e 0x21d4008892f05a2 0x92c0188487000a) (w 0x4626c8498800b 0x1d12018c4710915 0x1e4c548411d8e7e 0x1600288b482ff)) (q (w 0x2dd2106cb990941 0x104c1c6422b800a 0x9e624c822f86e2 0x1f7c3ea8a9d081d) (w 0xc6e32486de8503 0xb5629c82d50dc1 0x1411587f110c9 0x8ae030848e800b))) (q (q (w 0xd96305860f1289 0x1f3a1e8c5270915 0x155424e442f8046 0xd94323887c889f) (w 0x150424e436596a2 0x121e13d8a4c8907 0x219a280c15d0b85 0x304033436586ca)) (q (w 0x1e7c41c40c1818a 0x20b43d985068a7f 0x167e07580888af3 0x7860b581e1038d) (w 0x9822d0c4b3081d 0x132c0308a59132e 0x169623885088b47 0x1be22e9c4650b91)))) (q (q (q (w 0x12fc48946178afe 0x15fc50344d389a6 0x191e1c580108aff 0x982324c015078d) (w 0x1f82338c059049e 0x2d3234dc5d1049a 0x5f44ba469d85be 0x174412687528e7b)) (q (w 0xff61fe83828e7f 0x14623b0c12902bd 0x15045cc85170fde 0x1aec12f47658906) (w 0xb0410d8b028ed3 0x17ec49d4779857e 0xafc0f882c28ef7 0x1e4e25a8a568f23))) (q (q (w 0x24ec3ccc6011101 0x1fc62fd89488fdb 0xeb2406c4670b91 0x119c1e4482986de) (w 0x11bc25a822a90db 0x11c428f87288457 0xc0418189a290fb 0xaa4b2c6ed0dd6)) (q (w 0x25a24bac3010606 0x198a4b4c3970732 0x9ba4cbc027004a 0x15d441549a380ee) (w 0x269e2208518934b 0x20b24dcc1390b59 0xdec4bb49e38e96 0x1f4c2d649e58702))))) (q (q (q (q (w 0x12bc0a28a571427 0x296e327862a949b 0x11bc52a8a8f14fd 0x2e40928162951f) (w 0x17443934a9d817a 0x90c0dd4ac38b9e 0x98c2f3849095ab 0x1f842ed848a8923)) (q (w 0x122413145db936a 0x273c2ed86dc8913 0x2c0e0eb862c8bb7 0x168a229c56d08a5) (w 0xc5c57d4b098506 0x2ce63a5881c9657 0xb8e39887a105c5 0x249209cc13902fd))) (q (q (w 0x12cc367417f93a2 0xc3405f82be8f43 0x15bc37e8b458a12 0x2d362ec82629693) (w 0x1e5424785e504c5 0x17963aa86bf1376 0x1d3218dc2df0635 0x51c36f4b518cea)) (q (w 0x2d5e38d86d8828f 0x18425a87d714ad 0x295e1bd872e8faf 0xce25b4c66b0df5) (w 0xcda4f5c6cf13d6 0x88c1944b6b85b2 0x2dde2998a4e96eb 0xcda5bec5331521)))) (q (q (q (w 0x79616b825f03ca 0x2e0e23885290919 0x9ca5c2c5290dc1 0x10b422a4b87858a) (w 0x45c37e442d8b66 0x11243154115822a 0x1bf25c5c513022f 0xc4c3104b8f8afa)) (q (w 0x2e56333862c9723 0x12925cec45f0d59 0x128a5d3c4770afa 0x2ebe1ca84770ada) (w 0xb5e16b818304cd 0x29aa5d8c6a10b89 0x1a3c5814bb38afa 0x5f412682629607))) (q (q (w 0xe041bd873c84c7 0x2ed62ba85aa8e7b 0x6325dbc10904dd 0x2ee61378273052a) (w 0x3fc06e4bbb8212 0x5860828160977b 0x2efe17d81050ddd 0x76a5e0c4230cc1)) (q (w 0x1c4c3754bc383de 0x5144f54bc58aaa 0x104c1f849eb850e 0x2f2627580b6978f) (w 0xe325e5c57d0df1 0xd8423c4bcd8842 0x50c29a85ac86c3 0x11442988bb48287)))))) (q (q (q (q (q (w 0xf6c3e1877288a3 0x50c3e98a6688f3 0x145a3e1c4af00c6 0x1e406e47d3934e) (w 0x1c7c2e449a780e2 0x8244b34bcf88ce 0x2f4637d89e7022a 0x187c15a879f100d)) (q (w 0x7062e6863f0382 0xad638a82430d6d 0xb7c18c87a30e81 0x138c2df431985a2) (w 0xc0c377479f88ce 0xbd450147a392e2 0x2dba403c6ef0dd6 0x142c283811b01d6))) (q (q (w 0x280c17986ec97a7 0x156e403855b157e 0x175c06382510fc1 0x1d444b387730e5e) (w 0x104073820f0e8e 0x169437e84350236 0x11fa2ebc7c70a0e 0x42c015447d88fa)) (q (w 0x5c1e2447f8846 0x1f825eac4f70e8f 0xa5c00b4bd78bba 0x7c40154bd9852a) (w 0x2f6e15f82c30216 0x1be425184370735 0x7fc01544378aea 0xbb4177802a97bb)))) (q (q (q (w 0x2f725f0c26d17bf 0x2f76138826d020e 0xaf25f1c1d90c61 0x90c3574be585e2) (w 0x2fa6165889c97cf 0x2fae1e488290795 0x12725f6c1950369 0x13c04a4bef80ee)) (q (w 0x2e3a05ec0bd0176 0x14625aec47716ba 0x18e454d4bf181b2 0x10be21784548c73) (w 0xb023adc75b00c9 0x1845064a9b81b2 0x144a2d1c2830b46 0x19ac54b4a0d87de))) (q (q (w 0x2fd616586de97e7 0x160e3ed89b10b05 0x129221cc43916c5 0x122a5b1c0850b0a) (w 0x1b821bec53b06fa 0xb7616e8bf78a7a 0x1bf408fc11f0949 0x2fee00380da97f3)) (q (w 0x63a5fec64f0dd5 0x2ffe0dd81b902e2 0x1b7201fc4af007d 0x11bc29984a315da) (w 0x2a1436e4aed8aea 0x30061b7838e950b 0x8c2601ca8b0df5 0x81e19c833b040e))))) (q (q (q (q (w 0xa4c2758077161d 0x301e03b8272980b 0x632604c1d90c59 0xb4436f4c0b82e6) (w 0x1dc1498270981b 0x51e1688146981f 0x5fe299817f0db9 0x29aa03dc00700f5)) (q (w 0x148c2d54a6b8aea 0x14cc55c4c118ade 0x305617586ee9827 0x169a5e1c1731785) (w 0x78c0df45a78432 0x78e36088b4837f 0x113a1fec36307f9 0x11245924c1789ae))) (q (q (w 0x10c61b38430964b 0x168a140c4b50501 0xb8418c45a38996 0x158401385648633) (w 0x1a4401c86928ac3 0x1a4619689a48acb 0x21da18cc2d90631 0x88401d46938c16)) (q (w 0x306600a81b8934b 0x21c260dc0150375 0x10641c74c1d8c02 0xeb460fc3c70792) (w 0x308e300887e9843 0x23ca612c5fb128d 0x13bc1e14c278bfe 0x30ae61289389853)))) (q (q (q (w 0x131c0a28a130e51 0x3fc20f85689427 0x30b6524851b0a26 0x30be21d841108d9) (w 0x30c62fd860911d5 0x2bd447d85291231 0x17fc2fd88ee95eb 0x14e02980da9867)) (q (w 0x21a261ac0250ad1 0x278c36e4c378302 0x191461dc46f1873 0x234446985cb0a66) (w 0x30f646c88d711ba 0x2222536c4af14d9 0xdbc5204c3f8bfe 0xa6c00b83cb0792))) (q (q (w 0x13bc5ab85bf053a 0x10d45254c4188ce 0x1bf437c8507041e 0x21e2621c9b10f66) (w 0x311e5fa8c459076 0x294a624c23b0d5d 0x6540db4a87950e 0x2a5c41d8bf49897)) (q (w 0x313e0f68244989b 0x2cea628c08b0019 0xa7c587443b8876 0x314e0d780169677) (w 0x2a142d54c5597d6 0x1ad4357844d0c6a 0xe64326842e950b 0x1b845da838101e6)))))))) (q (q (q (q (q (q (q (w 0x29bc53384a30dba 0x1f543ef89cf0ff2 0x11bc420883f108a 0x14cc2ba87a9095e) (w 0x315e0988054976b 0x171262cc60d1111 0x181c44a4c5b826a 0x1c7c5f34c5d912e)) (q (w 0x3186339889298bf 0x145a631c0d30581 0x14a436e4c65825a 0x319609a8c6498cf) (w 0x31a62e186a70b81 0x772029c12b00a5 0x2d5a095c00b07d6 0x1c445b24c6b8536))) (q (q (w 0x1e8e3d186ea96cb 0x153c2a889751549 0x31be10d81da98db 0x18c4315821d03b5) (w 0x31ce2a4851898e3 0x31d62a985570055 0x127425084e30719 0x31e6014818e98ef)) (q (w 0x31ee0048007071e 0x14a585c1351615 0x1a7c5d8405381fe 0x31f64b8862c9763) (w 0x9ca63fc53314a5 0x25d43768c8183fa 0x321613d86709907 0xaa643c1fb031d)))) (q (q (q (w 0x17e2644c54d0a92 0x1e82645c687074a 0x2ef259cc46f1672 0x2ef616082bd025a) (w 0x2dc2171c1eb05c5 0x1a1401d4b718bfa 0x73415e4c8d8d06 0x374015812d05e6)) (q (w 0x1bec4f38a4a991f 0x156e389855a9923 0xa8e13682a304e5 0x239a649c2f31581) (w 0xbcc0154c958c1a 0xb9c0154c9785ea 0x4b406e42e985d2 0x75401d4c998582))) (q (q (w 0x326e305887083ab 0x27563f585cb13a9 0x1bac64ec65912e9 0x61c1364c9f8dde) (w 0x28240fe8bc09943 0x282617d826d0dda 0x1bb4375855d12e9 0x32765238c9d1783)) (q (w 0x1d862e487610b7d 0x328e4258287113d 0x2e5a582c2f31609 0x293c0f38bd101e2) (w 0x21045b5833912d6 0x3c616c87af1066 0x144c06983e70055 0xbdc01541e78a2e))))) (q (q (q (q (w 0xccc2d642f785f2 0x26c43fc87a113fe 0x20cc416883713de 0x27fa3d7c5330aea) (w 0x15d419783351526 0x1fe419889fe865f 0x1e8440e88251362 0x14cc3d786e1065e)) (q (w 0x280a197c4b90aea 0xbc4505826f00e6 0x1ebe33b8b508663 0xd6411e81050055) (w 0xafa549c29b06ae 0x108c0fc802b01fe 0xac0f982bc81ff 0x1c4407f835b020a))) (q (q (w 0x11bc4c840ff8846 0x2e5e11c86b096a3 0xe8c2554bd18d0a 0x139c63a849c994b) (w 0x91e0fa8246994f 0x2e32654c9cf15bd 0x2e364eb82b30a3a 0x912638c3ef18e1)) (q (w 0x32ae35a86ad03f2 0xce2359c2150d65 0xea40064cad85b2 0x32be11b81b08753) (w 0x16d62db85b50931 0x16de3a0876d018d 0xb44606853f0565 0x1e0630787808a7f)))) (q (q (q (w 0xf12383c7071939 0x62c13a4c9d9492 0x137626e8bee84eb 0x11dc2b684b90945) (w 0x28ae2338a2a9963 0xdca625c1871895 0x32ce1c283c50822 0x15c256873504c1)) (q (w 0x146239ac4a10932 0x1bb23e9c7d307e6 0x174a65ac3010cb6 0x2f7c63145d38e3e) (w 0x18b43288b0718c7 0x32e63038946996f 0x18e265dc53311ad 0x131c42a46398a66))) (q (q (w 0x216265ec90b11ee 0x23ea65fc4af096a 0x32f465f88530976 0x244c2ba892c997b) (w 0x240c31c892c997f 0x304c4834639927e 0x18e44a2493f9262 0x24fe49f89168c73)) (q (w 0x330649a839511dd 0x252448885751255 0x249c2ba890c9987 0x24542ba892e998b) (w 0x308c49c4cc7929e 0x332614a826c9847 0x268a650c2951941 0x11bc45d428f851e)))))) (q (q (q (q (q (w 0x11bc4884ccb917a 0x2c7442d4ccd9202 0x249c46188d91122 0x283e1258a0e963b) (w 0x23c448984b71259 0x3ec06d495d92ba 0x33462fd88c6999f 0x145609a812d0a29)) (q (w 0x334e111821b0c59 0x232445d8b091099 0x330c3368cc49613 0x21ba66ac6fd0df6) (w 0x336647e8cd78c02 0x251a66dc6071291 0x206640c89410c6e 0xc1a0e9c1d302ed))) (q (q (w 0x18e2183c0270052 0x240c4a5891308de 0x144667463992a6 0x337600288ba999f) (w 0x242a4b1c9631161 0xa4c1374cdf8986 0x2504339893899c3 0x3186630889099c7)) (q (w 0xaca61bcc371109 0x245a672c24b058e 0x9ca673c8f50962 0x339c4834ce985ee) (w 0x12f425988e499cf 0x14fe125853e99d7 0x225443286031121 0x2204301893a99db)))) (q (q (q (w 0x2fc2677c9490c07 0x2522678c03b0882 0x2f7c139477b8ef6 0x33d601c832a99e7) (w 0x9ba359c2230d65 0xb2c4434cf785ee 0x12cc42a4cf985a2 0xd042e34cfb8996)) (q (w 0xdc67a433f867e 0x42408582728683 0x33f62a3802a99eb 0x226c4718a1310c5) (w 0x1a5267fc931120e 0x3406286862b0892 0x18b431883ed0d29 0x112a669ccd303a2))) (q (q (w 0x19cc49e444b8b16 0x19ac499493d926a 0x2ada49ec93d0cda 0x2902529c6e114a6) (w 0x152c5204d038a82 0x231418788da9a0b 0x34263398a969a0f 0x8bc1c6841f0a25)) (q (w 0x217c26389029a17 0x12f442844c7925a 0x4bc66744bd90aa 0x2ab655688829a1b) (w 0xada687c1d50c59 0x5545e74d1185a2 0x345622183f29a27 0x9b268bc5fb115d))))) (q (q (q (q (w 0x17f449c4d198316 0x34760c281769a37 0x22ba68fcc0d112d 0x212a690c8ab0cda) (w 0x8743184d238506 0x14cc4934d258c56 0x34a630388ae9a4f 0xa9c3fd4d2b9162)) (q (w 0x13e027800c9a5b 0x23da584cb091109 0x22aa697c90b0a66 0x22da698c8a114aa) (w 0x82c0e34d3385b2 0x214a0e3c2b70566 0x33ee67d88f70982 0x244c48184b510bd))) (q (q (w 0x276442c4cfb99f6 0x276647d890b111e 0x34d61f6858b0a25 0x237269bc1f70611) (w 0x15d445e4b899712 0xfb408b4d399182 0x34ee1198200822f 0x12725c5c3ed1715)) (q (w 0x348437c4d3d80ea 0x28605089069a43 0x236265fccbf1299 0x22ea69fc8c3061e) (w 0x350646588c10a66 0x34fa6a1cc0d1121 0x351637e8d070ce6 0x233a6a3c4e717dd)))) (q (q (q (w 0x239a6a4c8b9061e 0x12f625e84d30982 0x249c4608d0911ad 0x21e45c486f889a7) (w 0x33e469988849713 0x221452788b69a13 0x2a5a699c6e119f2 0x275a6a5c9d71076)) (q (w 0x26d45374c45988a 0x9b414b807c94df 0x349c49c4d4d84e6 0x251c299892a9a4f) (w 0x34be69789149a9f 0x23da6a8cd2711f9 0x2ac655888e719be 0x21dc46c87eb1121))) (q (q (w 0x34945c58a8c90ef 0x337e01b8cce951b 0x22722cbc0390b2d 0x349434a4d53800a) (w 0x74c01d4d558c56 0x355e29988fe83a7 0x2c613980b104d9 0x22926acc1d90585)) (q (w 0x1c7c58b4d5b9a62 0x35760e68176962f 0x74e0e981990075 0x1be26afc0d70585) (w 0xaec3184d61927a 0x349401d42bb8a32 0x29525c5cac91716 0x13244744a5588de))))))) (q (q (q (q (q (q (w 0xb9c0e48d3a9ac7 0x34ee5ef82bc8393 0x3596445818110dd 0x23ea6a2cd450df1) (w 0x22b2266c8e5099a 0x35a637c8d678ce6 0xa4415e821106ad 0x355c4944d6b85ca)) (q (w 0xb3616688a89aaf 0xe4217ec71105f9 0xb2c4664391883e 0x33cc0f78d3a9adb) (w 0x35be5ef8d4c9a77 0x146a6b8cacd1169 0x1fea6b9c03b01ae 0x86c0ee4d758522))) (q (q (w 0x358a6bbc2bf0582 0x30d2266c4cd098a 0xfa401d4c358052 0x128403b84fc9ac7) (w 0x1a0c3154d798932 0x150c67e4d7b87da 0xb9c5718d5c99fb 0x42c20a856895c7)) (q (w 0xafc28d8c8919fa 0x35f606c89930f22 0x1a5250eca1d0df5 0x5dc1f6862d0442) (w 0x35526bfcbe303b2 0xfbc1b9862b088e 0x239429988e89b03 0x24f437d4d8391e6)))) (q (q (q (w 0x361e31382c09b0b 0x3626168824b0561 0xac437d81bd1729 0x210a3cec79d1082) (w 0x1c42504843900a 0x362e1cf800c972b 0x57a6c6c5410f3d 0x1bca6c7c12301f2)) (q (w 0xb745c84d918e26 0x302e0f78c0a9723 0xaa5fbc2e117ed 0xb6c36f4d9383a2) (w 0x34c6c94d958c9a 0x11526c9c2bf057a 0xb5459a4d978f92 0x281c59a86fc9b33))) (q (q (w 0x366e4ba86f0940f 0x10926cec4630849 0xf9c231838b0a92 0x2f7c6c94d9f8ca2) (w 0x368e64481e69b43 0x259c22a813d0b5d 0x259c22a813a8b5f 0x8e011897b0f9e)) (q (w 0x3c409dc3111721 0x1f2c2d74b919066 0x16ac4bd842b0b5f 0x25d437747cb8286) (w 0x7440c582009b4b 0xaa6d3c2ed047e 0x34c28d4c6398c6 0x318c1f386309b53))))) (q (q (q (q (w 0x35f462b803a9b57 0x36b6084802a98af 0x27225f1c3e717c5 0x23626d7c71f02aa) (w 0xd7a6d8c8c313ae 0x223a6d9c29902ba 0x27226dac8c11522 0x1a146874db78e3e)) (q (w 0x31c60058c709a1f 0x343e6bd8d0f0075 0x1b7a6dcc69d0e81 0x34626ddc64d05a6) (w 0x194c6d34dbd85da 0x14dc32586dc9b4f 0x1c7c17b83569b7f 0x36626e0c243051a))) (q (q (w 0xba46c94d999b76 0x221443c88869b27 0x2304125888e9b87 0x22f4125888c9b8b) (w 0xb1c13e83369b8f 0x372e05f8ce49b93 0x6c6146818b0361 0x3736174831d06b5)) (q (w 0x12826e7c46f1145 0x280c55180fd0fa6 0x152c5238bfd0dd6 0x374e125874a9ba3) (w 0x2dea6eac21b057d 0x75c54d4b7b826a 0x343e687803b001a 0x375e0c681731b55)))) (q (q (q (w 0x2fba5f1c65117c5 0x55c5014dd989d6 0x376e38a86f306be 0x1baa6eec04500cd) (w 0x17ec4884ddf9546 0x150c23085be9bc3 0x404081826e9bc7 0x64e0c98cae9bcb)) (q (w 0x1e8a657c18b0055 0x5645874c6d98da 0x379e278829300e6 0x318a6f4c71714c9) (w 0x1e7257ec0d315fa 0x37ae18782c70496 0xab26f6c4eb0931 0x5d40ce42ad9682))) (q (q (w 0x74454d41758432 0x223c26888489bdf 0x11b421f862a9093 0x132c47d4df1985e) (w 0x11bc15644d189a2 0x260e4c186ee9be7 0x7446f789790019 0x236046800c9beb)) (q (w 0x37de46989d71179 0x36d26fcc07319c1 0xfbc5c54dfb8b56 0x3244f682309717) (w 0x37f667c86de93db 0x17126ffc29906b9 0x31fc46b4e0182b6 0x355c31d8bf511a2)))))) (q (q (q (q (q (w 0x2502701ca531a82 0x2c1c6bd4d579aae 0x381e11e83549c0b 0x33da4c7c3e7131d) (w 0x4c405d4cf7851a 0xfb43f240bb824e 0x38262e588908fcb 0x228c44187291095)) (q (w 0x3f401547299152 0x3e40b14e0b83f6 0x30ee2998c3a81f3 0x14e28980530a35) (w 0x2396472860510dd 0x383647f8673120d 0x383e476867311e9 0x3132630cc611135))) (q (q (w 0x23fc4838e0d0c76 0x384648288d11176 0x21d2709c5750f51 0x5c400646058c0a) (w 0x184630888709c2b 0x385e0fa81f704e5 0xd62049c09300a9 0x19a44a14e199bca)) (q (w 0x1f5c4314669927a 0x19924a1c907122e 0x19b44a74e1b8846 0x17ec6664947928e) (w 0x387e2ff88b89c3b 0x327a710c27f1095 0x388e3868cb5130a 0x21a2712c60110e9)))) (q (q (q (w 0xa445044e278c02 0x230a504ce230e22 0x3f428b4e29800a 0x181630288e89c57) (w 0xf1217cc2f9176d 0x38146388463075a 0x5c17c8b070ad2 0x1b646168a3509ea)) (q (w 0x354c61a82910d8a 0x213471080c2976f 0x332c4348885186e 0x31c65568cdd000a) (w 0x21641688e210fad 0x230444788751216 0x13d4638892f11f6 0x21323ebcaad0db2))) (q (q (w 0x332c4428c370186 0x30e5568cdd000a 0x15a461bc41b0d6d 0x4141af4c71960e) (w 0xa6c6388d538216 0x35d25dbcbb70486 0xdc66780db000e 0x1ab435b82170d2e)) (q (w 0x108c20a841b0a36 0x36e5db82f90ad2 0x147406d87d71469 0x108c61b40db8d8a) (w 0xbe46a9856885f3 0x36e06d8243176f 0x38a471286c50185 0x9dc148829b053a))))) (q (q (q (q (w 0x229206dc51d01b6 0x30de45a88a11c26 0x24ec6628c4511b1 0x31126a9c8c31272) (w 0x241c47b88d10aea 0x2ed43484d75920a 0x384e4528691913e 0x354c45a8d751166)) (q (w 0x1b1444e88a91c5b 0x36e28e869901b6 0x38b26bacd751175 0x2ed44154e2d8a3a) (w 0x233434888ca9c5f 0x14746ba8e2d117a 0x1a4634c80db0e36 0x2784716c9690945))) (q (q (w 0xc4c3ea87df0e7e 0x1be44ff88330cf6 0x12bc2ba8bb51a66 0x23344658ccb116e) (w 0x9ba718cd75117a 0x1a424cac6bd132a 0x1b146a946918d8a 0x1a444544d538a3a)) (q (w 0x36e06d871b1aa6 0x2b4667812d06b1 0x3ec03e469184de 0x85c34b4d5380a2) (w 0xf7e1ef86ad0d6e 0xbdc1f3841708c6 0x38ce27b8d5304de 0xf9c20b841107bd)))) (q (q (q (w 0x144c719869105ee 0xa4436286d90a2e 0xc344e343df8e36 0x2a141ae882d0cce) (w 0xb442ba82430dc2 0x22ec48388f719ba 0x17fc6c14691920a 0xd74186891c9c67)) (q (w 0xb444838cdd0486 0x24766a0824b0a66 0x222c34885750271 0x30dc45d890711ee) (w 0x7ec0d941399166 0x3f4096830913f6 0x2b64517835f06ba 0x4e43eb84f50486))) (q (q (w 0x4e638d86d9095a 0x22cc299891d1115 0x34bc71984f515b2 0x145c28980bf0272) (w 0x1c6c36c80db07be 0x20fc3338a628273 0x11bc12185db150a 0x38a44868cc50496)) (q (w 0x23f449d8d511122 0xf7c09c88c31272 0x1b1438d86d9095a 0x52c04f413981b6) (w 0x25ec041800f0eee 0x60c39e82430376 0x84132887502f2 0x21644ec806116c6)))))))))) (q (q (q (q (w 0x14ec2ff8d8309ea 0x1f443c58db50a7a 0x1d2c3b387dd1066 0x172c2378b410ea6) (w 0x223c4858dc505a2 0x23ec46089271262 0x12b43628139125e 0xf7c38d832d0db2)) (q (w 0x14cc061400f81b6 0x22a43628cdd1166 0x3c13b829b053a 0x22d2007c0db07be) (w 0x3c34c8d751c26 0x382a010c8b3059a 0x354c1378271060e 0x8636280208107))) (q (q (w 0x20b44d889ff0c29 0x24ec6a88d3f1b62 0x3e00780211272 0x21e4010cb41107d) (w 0x295a061c46f013f 0x1d44245825104a6 0x19ec2c287d50ea6 0x352c62288330cf2)) (q (w 0x36e23785cb13ae 0x22a209cc5ff11d1 0x5ec078400f801e 0x345a078c27b00c2) (w 0x331c6f9400f801e 0x22aa0a5c94f122a 0x267447f400f801e 0x3e360800e82f7)))) (q (q (w 0xaca183ce1f1185 0x3c2184cb930b3e 0x22d4425889f159a 0x2ab4360888319f2) (w 0x3c638c86d909e6 0x22d445280db113d 0x1b0404185170a3a 0x13cc26f84ad01e2)) (w 0x2acc45587190db2 0x3c38c86d909de 0x107 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1144037462735388731),(7,623997043918613871498698064058),(8,990910129817329860),(14,1711436585461309493),(16,1724932538856071221),(17,3925083617560566466637789995727550024626962457),(24,12544200351321898524740),(25,222656339492894),(31,12618144956902162472982),(35,1270064574820999191),(39,106663500767381),(41,999919527357005975),(46,93091900048575593386844185),(61,810737553594581141),(65,2810232856299970647484114532504414800395083835),(67,118209580417076),(68,29017651170518961221894172),(70,968380583385440407),(73,7895918116961409728659),(79,38387010757986372681162805),(80,1144031967324389459),(81,84628054283738580041015304),(88,977384485380456601),(93,7969853728537095381128),(94,65289890294403826093072520),(96,83419239239165634297397269),(97,314466392129446893997741531189),(119,15495828025202067570717),(124,1008911880453079195),(127,626472924255425522336682967227),(138,210015244001311),(139,1062978719642771663),(142,145690391314460),(143,103366625961301253300936735),(149,7637866384454172639403),(156,123158724927584),(157,7707630123939681408462028938928172),(161,106389051217824416216391709),(163,37782916625420250870333460),(165,42208100588053018892130434807633502261),(176,1008927823371681944),(186,15436439719),(189,109416420706182284243009610),(191,4612231013362437890104),(201,58337459986447837324140680),(216,58337349310489194053025928),(223,1342132618984276011),(224,32341496072070405642625050),(227,6369414459848786694579663816376346),(228,8707732500335073534116),(233,8523323606392395554974),(234,1058459173606678686),(240,1342130966160039973),(241,2039934),(242,792374714829109685930913316909),(243,8670969634721742938284),(259,6491123774564741343056225133461536),(262,8117526766917053014168),(276,12617996333166656921670),(277,12544177830023884349465),(278,131956429095008),(279,13624737989),(291,1080961229026295973),(292,131954281685163),(298,14646976031894496624658),(305,1387139475112747028),(314,6936804533563641110676),(316,990910679573160136),(320,127242910916704578211946521),(322,12027736557651680100423),(324,92369178271801),(327,959372836119945369),(337,74961259993876903796998308),(342,38387453497865138430500917),(346,9335137998563561709737),(349,71335294317890092899213499),(358,123159530414173),(359,11363613216609780801565),(362,1711436584387567645),(363,11363487114170745593876),(366,1711436583582310429),(369,32946032777861764011687964),(372,112163139592379),(379,112163139592373),(380,1153054010590732464),(382,1139547610761879745),(387,126457260490810),(388,4237569003144805871347208782210179571454009394),(394,29017097570010325697396760),(396,37781736051816680747548702),(397,1711436585461260333),(402,139650863194298),(403,9445872488058130366619),(407,38388007003771790749769793),(408,76473450412163558012264601),(415,68010268680583499793031353),(416,139651869827258),(432,12617996333166656790595),(434,1966248),(437,128657222557782),(438,126034132625999394608021571),(444,96717644530288698296041497),(446,102763306749625409194270793),(452,990910679573176515),(456,121510263587013),(468,1040449724778561682),(487,309514329740872988889262284853),(488,102762052371028396944760900),(505,128656686538949),(509,1761400),(510,1459212463790161989),(512,7343049350197241128486661276581930),(514,12986944728738331992096),(519,12617996333166656921622),(534,58492846981491014125376546817803092000),(535,33852911673072115048087580),(536,3763473600595984924690),(539,520008287764393775717213547592142184579138),(540,12618072894360322195535),(541,123159329726664),(549,71939388288306286689861830),(551,1139534415280119956),(552,871548175221081536211844767821),(553,106389641527147773230243913),(572,10441334570166161858626),(574,218259165700130),(575,130306960498860),(577,1013430327178862740),(579,93090424349585941761245209),(580,762599174861357561160967536676),(584,56498437072915586417976205945428394004),(606,9150548940841559203929),(611,9150593983434902667353),(614,1008922878186299481),(615,1117015866313211993),(616,1008922872884437017),(617,945855711513664509613915856992),(622,990910129817165977),(640,77379554490089514531823769),(650,990912328102305951),(656,4685954936513512489010),(671,4612172441275964235802),(685,139104395993275),(688,1135030266232520916),(690,1144046262788374758),(697,9445818463005819019437),(700,14056842373115293614154),(703,1720444883556851791),(705,15237582610421116452943),(707,8634085102639039438944),(714,1144037465621479638),(715,1144037465621446831),(720,12618117933655130808342),(721,102763159162152673310318617),(722,12765570287955625025562),(723,102266125508775),(727,533621239635716111398738916394992837074990),(730,1157548814259364036),(731,22971730593165382785392658),(745,72846082657525256110481568),(747,567654461237064957555474871973295283519509),(749,126035128795223068785655858),(754,242662847204281874212022796308),(769,1144040760464621681),(770,1008916278968901728),(776,117659019165769),(779,1720444884026613839),(784,2878034374362090684444),(796,5111781310923889757479282345443396),(803,990910129817362633),(804,7969898772232433639577),(814,138554573168874),(815,1071985916682657962),(820,76775645036653097404719207),(824,11363464596172608577555),(837,9445881516149381128361),(841,126455112409190),(845,229253677752355),(846,208915598319661),(857,9445818463005819003055),(863,237501088940082),(881,37782916796574081288208404),(895,14093884489946221781051),(899,1148557009375371445),(915,213859441066002),(916,102766959763450588979494994),(917,216058464321554),(918,1769961387431575570),(919,218257487577106),(920,220457182003228),(921,224855362748446),(922,544757999817130445397331189810),(923,38387859321730061505667097),(924,187475121897532),(925,3547457),(926,3136257270044453732370),(927,231452701007907),(928,213310356422684),(929,7707630123940640769769795096002590),(930,217708402933788),(931,7674750867053080805528),(932,222656205258780),(933,227055728476210),(934,213860246470686),(935,116561655308372),(936,217708537167902),(937,231453774987314),(938,235302065684530),(939,72844901930781155104465056),(941,14646948997100780822546),(943,3350805),(944,633893310309008307953239031960),(945,210023767326782),(946,581899828622128851009372848280),(948,11363640238757300838436),(949,3514649),(950,3186971),(951,3219739),(956,8744810636617775857818),(957,139654084739198),(958,3186987),(959,3219755),(960,13423149177),(963,1071986469458256035),(964,3514711),(966,3416373),(967,3449141),(968,104466155413658),(969,12544200349122673680409),(970,3547445),(972,139649252048999),(973,3416379),(974,1039940968293618399921624801330),(975,77380144799411771899814089),(976,1693419986183954488),(977,1153060608600146101),(978,2877980340513350729758),(979,12617996333166656446483),(980,3800452668132514504777),(983,1751970081485447198),(984,36573252940546272940818452),(985,3383643),(986,3514715),(987,3252549),(988,3187015),(989,3252551),(991,3187019),(992,3219787),(993,240188780772717486579781115933),(995,3416411),(997,32154284995056160575851175580623264296972585386028),(1001,1053963273782206618),(1002,3449173),(1004,2039910),(1005,3383639),(1007,3449175),(1008,229254751731762),(1010,1071985918628978861),(1011,1058466322244468931),(1013,1387144423317872681),(1014,139653413142654),(1015,71032620136623418419798216),(1016,139654083887207),(1020,3514721),(1021,828761848514101396),(1022,3416421),(1023,3449189),(1024,3449191),(1025,3416427),(1026,3481963),(1027,1153060609002799291),(1028,11363757331797856657449),(1030,77380144799410672119652512),(1031,7969930299079226892441),(1032,1117015867252736089),(1033,76775645059171102991573206),(1034,1071986469458288813),(1035,118761551593629),(1036,138554573144173),(1037,116559507824724),(1040,1720507014755377246),(1041,1144042956669296749),(1044,1035945575865442501),(1045,1720480623255085150),(1047,4612231013361833705528),(1048,1035950524204638402),(1053,3137917),(1054,122609909039255),(1057,3137899),(1060,8264952076525810425908),(1078,8892344072204908544136),(1083,93095774477390448622878779),(1084,1720444882952659003),(1085,8855473082259450224692),(1086,12544222869319833788441),(1119,14130485216627722174490),(1138,954873083440455764),(1168,128657827389637),(1170,1693419986855043128),(1179,136354878259302),(1182,1080992568865448047),(1183,841876001768709347782824009796),(1185,42207329826758780909307062071176110130),(1187,9372081028500267327591),(1192,112161730027669),(1193,1117015867253227609),(1194,16644964582),(1195,105565196853305),(1196,864794493554991161),(1197,117661166936153),(1198,1117015867253129305),(1199,92367097438265),(1200,105564391546937),(1201,136352327213109),(1202,1153060608667066549),(1203,215509513912350),(1204,31133049908326391303356434),(1205,1711436585125814325),(1206,1711436585461358645),(1207,869299194237984922),(1208,139104127639708),(1209,2761035),(1210,139101912670389),(1211,2804202360970796040210),(1212,1062978719374139562),(1214,208915598762044),(1215,1148557008972775612),(1216,126458065264724),(1217,9445872506752915439803),(1218,139103053766828),(1219,3137877),(1220,131956832206944),(1221,1751948089373245458),(1222,2089200),(1223,1071985918763294925),(1224,29622150964808873643917362),(1225,999920078253678739),(1226,841856053016797495743725871155),(1227,138554371817629),(1228,140754468577483),(1229,1067474072664383642),(1230,1630371791967707210),(1231,1071985917487964323),(1232,12080971828),(1233,959370087072440473),(1234,131405465313438),(1235,8043739782374401204373),(1236,179775386009630),(1237,3137879),(1238,66801121355896757796634760),(1239,1711436584387829820),(1240,3383679),(1241,3137913),(1242,3416405),(1243,71335294308875746953150634),(1244,12987232960764153921624),(1245,3514709),(1246,210564597612600),(1247,139101912703165),(1248,228706539470904),(1249,36573400640615597048528916),(1250,8892199939422498898056),(1251,227057674862654),(1252,77380144655277889508679840),(1253,1720444883154198590),(1254,3137845),(1255,3416445),(1256,3121529),(1257,139104395894977),(1258,31132865413871204544430121),(1261,1139515171880214682),(1262,77380144655278989221634208),(1263,227057674731582),(1264,12544200349672429494291),(1265,209463542431794),(1266,3136257265096450080786),(1267,210015244378174),(1268,1144036913785069742),(1269,36573585108045337685622809),(1270,18611017479185178991377928238252908562),(1271,3449209),(1272,990910679573176521),(1273,1013428677710029001),(1274,9335137974922652352688),(1275,210015244394575),(1276,115465402853035462873514063),(1277,113262516822174),(1278,3137889),(1279,1720444883154165822),(1280,3121493),(1281,139104396091548),(1282,9445872508950126633136),(1283,945824577209255953833769926684),(1284,9335174026261807243445),(1285,1139540462862295221),(1286,1058467972988494019),(1287,11585118262331840045082),(1288,869297544769216676),(1289,240188780772708477731258933273),(1290,851281496790900884),(1291,1153058408301502617),(1292,232760535926521445027263594516),(1293,38387195198408261932539974),(1294,4686036005156035461182),(1295,13909259411126936551492),(1296,6789190041979644567688),(1297,1153054011597389999),(1298,9445818464105330499753),(1299,3137857),(1300,1139516820946329748),(1301,77380144799411770624311449),(1302,68010047216050380687458440),(1304,13423149159),(1305,126457260343398),(1306,15436677288),(1307,16107765928),(1308,1153060607593291933),(1309,139104395944129),(1310,126458199416918),(1311,9445818460257039810735),(1312,121510263562434),(1313,1067481769648562348),(1314,1139543212782493909),(1315,1153060609002741948),(1316,14228742341),(1317,33854018603831621241389086),(1318,240188780772717486579781115929),(1319,1711436584052072501),(1320,14056833363716612964372),(1321,14020579443897663463516),(1322,103366958029716727928627273),(1324,1693419986250801177),(1325,1139543212849717450),(1326,11363739320698083385380),(1327,2892123),(1328,213860716535842),(1329,1720444884026662999),(1330,1153060607929049276),(1331,12544200349672563974164),(1332,210019539738718),(1333,14093884491596361900119),(1334,106389051208818866363474000),(1335,15384998937023834923076),(1336,1085497266528452719),(1337,12544222869869992517705),(1338,106389051217826615440973849),(1339,119855156830301),(1340,208919893876828),(1341,1693419986049572889),(1342,14130620340011451170884),(1343,106389641527148872808964169),(1344,959370086870974611),(1345,11363464596172608782377),(1347,4686036005155968368732),(1348,4686036005156035477596),(1349,210564866080828),(1350,628946084214071732561180844234),(1351,2292167330180651074162833566113865),(1352,1711436584052023349),(1353,633900563900765432433706762409),(1354,11363487115820214427668),(1355,1720444884026400827),(1356,9445602263833278414911),(1357,986391685037899923),(1358,554662426678488025538321612936),(1359,11363464597822077575204),(1360,2877899257575834312722),(1361,1139543212782231701),(1362,1153060608599883932),(1363,15705358435),(1364,117661166788694),(1365,1121517267924459668),(1366,12483723315),(1367,7084401006900703273116),(1368,1008923978503880793),(1370,1067476271016558792),(1371,8633941019887496151101),(1372,12544222869869724082244),(1373,923343489412317364),(1374,38387859321729511347200025),(1375,139103322218668),(1376,139103053717676),(1377,26106159122),(1378,1720444882482872351),(1379,1153060607727730907),(1380,120960977551519),(1381,131957302050973),(1383,1720480619295522875),(1384,8892402623947866644656),(1385,981901272838471763),(1386,8892199939422498881672),(1387,131955623256148),(1388,123156108107928),(1389,1720444883825385566),(1390,68010268698602297154412704),(1391,1711436585126076507),(1392,9187383865151929393302),(1393,7121298999197035692195),(1394,60755311598650549368701076),(1395,12080996517),(1396,1153058407294771353),(1397,1139547610761666747),(1398,314474552895283164455555997766),(1399,77379480572492335677833375),(1400,1153054011731583152),(1401,77380144848953016866701473),(1402,1008926177526521949),(1403,12618144953603694714950),(1404,1144051209583935583),(1405,1720444883153960991),(1406,4807512974382910690750731004510365),(1407,1711436584051974173),(1408,1884259),(1409,1062978720179380399),(1410,1139539911093215405),(1411,132507057873052),(1412,614082339416987718616015650866),(1413,122608164495519),(1414,131956832108628),(1415,65289410679062857581273236),(1416,1153054011597381808),(1417,1153054010724966576),(1418,1153060609002922172),(1419,41210956487186993291531205094705529025),(1420,65289410679062857581273238),(1421,9298082356639026282652),(1422,6490940593293536096501609198829630),(1423,8633891473697612832933),(1424,1121502422638174372),(1425,122609439637699),(1426,1058468521871622306),(1427,1085498367852232860),(1428,8892402629444485013660),(1429,1720444883153936415),(1430,15704498285),(1431,959372835851509917),(1432,72846562344929316084162736),(1433,126458199482454),(1434,38386272807148185243189276),(1435,1071985916682657955),(1436,4464553466435654320178),(1437,75263602169766953224446100),(1438,1004421478052601992),(1439,1144037465285902431),(1440,1878054926186668085),(1441,98967321780281),(1442,856711333598510710317392740415),(1443,1139543212782264509),(1444,7748737179928536761279703933476946),(1445,102265856663610),(1446,11363640236558076231700),(1447,1153060606586699971),(1448,29622150964808873845243954),(1449,12544200349672429731917),(1450,117659019452502),(1451,1121528812863496376),(1452,12544222867670566584397),(1453,1693419986854780953),(1454,4685914397519326462002),(1455,15827743316089871466576),(1456,22971951954095916701679640),(1458,1139547610694770881),(1459,136897721393259),(1460,1720444884228071486),(1461,96718677547956825762471984),(1462,155585324793874),(1463,23576193511979896627486738),(1464,15436415097),(1465,520014602124716410713876761506771750051868),(1466,1144045709878091934),(1467,14020088499304699273269),(1468,1693419986854805529),(1469,9445737374571684036767),(1470,14020088499304699224117),(1471,1153058408301600921),(1472,1878059874593038386),(1473,12544348970109601751060),(1474,1711436583985127484),(1475,99516809379901),(1476,115461271246285942704291899),(1477,1062978719441445059),(1478,63144699026110621330755484294800957490),(1479,1720444882751512638),(1480,69787045954238449462639976368631619628),(1481,114859537981652103437107245),(1482,990909029164687507),(1483,8892402629995650212009),(1484,98966449619093),(1485,130857723322443),(1486,9445818464107209957583),(1487,23576414872910430543773720),(1488,96718751479049958145302553),(1489,1376377),(1490,14647093112288856678418),(1491,12618144953603694714902),(1492,11364045560524539576340),(1493,231454110531634),(1494,141304224751680),(1495,103366958043229176145305673),(1496,72846599242925462586622112),(1497,14093884491596361850967),(1498,948300458099564533266038579285),(1499,5192920853160673228727553977942192),(1500,9187325324954648723604),(1501,75263786578667493039292573),(1502,8154442768665032343698),(1503,9445872482560035266717),(1504,1153060608667197621),(1505,102266259726501),(1506,1139543212715417813),(1507,981897982089142466),(1508,64382716206256697879199880),(1509,1720444884026613847),(1510,130305551278274),(1511,72846082657525255842046112),(1512,8892393622246639657129),(1513,57491017589530227767376192838092308498),(1514,4543797081880377735730991503573144),(1515,1878060973500547109),(1516,136901614280841),(1517,995407680587128986),(1518,1067465274222354596),(1519,112162871140533),(1520,918837140670292132),(1521,8892389109850718036131),(1522,1139515171880214698),(1523,9445818464107209695401),(1524,102262970523709),(1525,69521204585165703364550792),(1526,8523188488507969790088),(1527,990910679572979865),(1528,990912328102273171),(1529,14093884491596361637947),(1530,1711436585125814331),(1531,1711436583582212125),(1532,945889557857503962288917987359),(1533,837759151493054619),(1534,1153060609002922204),(1535,6789212563826609037448),(1536,116561924382917),(1537,4686036005154961473596),(1538,7859218298442515480729),(1539,959370086870974617),(1540,1071986469458370723),(1541,11476992165),(1542,1711436585125765173),(1543,959366237774971033),(1544,106390158162085375443140688),(1545,12544348973408069525572),(1546,1153060607593291963),(1547,1139534415213011092),(1548,7416419876731041923225),(1549,7416419876731041906841),(1550,117659019305046),(1551,7969948313477736579208),(1552,569517707961695456360910045320),(1553,138553901514876),(1554,138554572243047),(1555,138551887888487),(1556,9187491972986214858948),(1557,138554573111420),(1558,9298167941526634266821),(1559,131956429430987),(1560,15436677233),(1561,16107765863),(1562,1135030266232471725),(1563,76774685652769057115177045),(1564,4612172461069388365874),(1565,37782916801083178608140338),(1566,4868347825002214236425257885368370),(1567,109963243216948),(1568,633900564638729786918658711745),(1569,68623971425746554798507030023783464990),(1570,4686035996358868475963),(1571,4686036004055584088123),(1572,9445818464107209695407),(1573,8523224523902394065032),(1574,4686036005156035239995),(1575,864788446912536744),(1576,873787398823288983),(1577,101716705083529),(1578,4665489063622061604555984811204760),(1579,5111716931693953180404876351537299),(1580,109963243364404),(1581,77379554481075716529324191),(1582,136355549446196),(1583,8892402629996791210153),(1584,9371999958213174616116),(1585,8080592741425252499626),(1586,120960977461407),(1587,1711436585126027349),(1588,72846525401904322818277536),(1589,1121528812863496361),(1590,1153060608600137909),(1591,860289794953273506),(1592,5192920853161079070612923547517084),(1593,986405430141468826),(1594,123709890928812),(1595,8302025742198999892116),(1596,112712022794402),(1597,954871434978828435),(1598,1139541563380416668),(1599,1711436585058967637),(1600,1067456477927940244),(1601,9445872488607349317780),(1602,11363487116369768685587),(1603,103915929772194),(1604,121510733455532),(1605,1085494517682479270),(1606,132507192090782),(1607,626463553862685261213461602450),(1608,945824577541351404649922805790),(1609,1139532216055341243),(1610,117661166936150),(1611,139101912670395),(1612,65893504672012992762839186),(1613,117659019386966),(1614,7822356347589263671432),(1615,1153060609002799285),(1616,1121499673456353443),(1617,105563317805113),(1618,8191327264457946112150),(1619,1013427025690697876),(1620,1878069771338784859),(1621,77380144857950868594868392),(1622,96718677547956825762471968),(1623,918833841128644764),(1624,12618117935304666701894),(1625,923348437818695816),(1626,1153060609002479789),(1627,72846562340426815028764842),(1628,138554572243065),(1629,8265006104876052815936),(1630,1008923978503487577),(1631,9372063005311704694879),(1632,8855473093253559672903),(1633,9372026976514685665375),(1634,8486511197879192567903),(1635,9372081019710214209631),(1636,1121499673456353444),(1637,963886880972759098),(1638,1080981572541087827),(1639,102265185853589),(1640,131953878425658),(1641,5152326321881675633140641840980141),(1642,945862965659049165430069387326),(1643,116559507677268),(1644,126458065649748),(1645,139654083887225),(1647,113811936993429),(1648,846776247090618516),(1649,9298212981914779746415),(1650,11584848046354197815322),(1651,9371909876326364856409),(1652,918840439003709588),(1653,954873080286224471),(1654,1080990366487085108),(1655,1144046262183854206),(1656,67405731997299143102152851),(1657,918837140468826260),(1658,121508182917277),(1659,918840439003750548),(1661,1117010369560379481),(1662,123709890977964),(1663,42207532650866908676726060060144009298),(1664,5152326321881675633142842877763758),(1665,1013431426891686082),(1666,1139532216458059970),(1667,8633941019887630368831),(1668,864793395117137981),(1669,999919527222878402),(1670,122608030015637),(1671,4888645093211067775772977228374174),(1672,94905288791508336031121434),(1673,72846082657525255842046111),(1674,131407344656581),(1675,1966183),(1676,846777897163530409),(1677,138553901154425),(1678,779216205366214819),(1679,114857103259166991992062011),(1680,1720507014486941790),(1681,83571004350517),(1682,129758144315567),(1683,9298194964216057405525),(1684,1966201),(1685,2031856),(1686,74960485181075215703277716),(1687,9298167937128117018710),(1688,103371643980096309258018898),(1689,14020390289414376366172),(1690,1058469622255935695),(1691,9298010295745849467036),(1692,8265105217605241397306),(1693,7527127368819182772372),(1694,990910679572783257),(1695,8486367067297953923135),(1696,9298167936026860560442),(1697,114856439176380337642848315),(1698,115461049885357062149365854),(1699,1013430876733087897),(1700,7379562422875380580415),(1702,75263454537274165730443410),(1703,9298240000213002199125),(1704,9298194964223439454301),(1705,116558635663509),(1706,76775645045663053291045066),(1707,9298212978621948969053),(1708,1058450378587398298),(1709,103371644043204978560139346),(1710,842268249215500451),(1711,986392784549527711),(1712,14094393464882962882654),(1713,986399931912011934),(1714,954862088324022309),(1715,128651384184935),(1716,1720503709039648862),(1717,77380439803184168775884975),(1718,9371783728252764823613),(1719,616558220159672806966648078482),(1720,139650862145595),(1721,8191340770308690239662),(1723,8633923006041897058458),(1724,614085967448978315447620894901),(1725,1085497268340744399),(1726,9298158932676165722259),(1727,5152326321881675633140641572356259),(1728,628946084214071732561113546947),(1730,14094393464882962882622),(1731,8744815148463807750298),(1732,11585118262331840045098),(1733,968384434159239314),(1734,77380144799411771832705225),(1735,105563922063512),(1736,9335137998564702781628),(1737,8670956115125022998715),(1738,208915598417965),(1739,14315177848892333588552),(1740,940872817863784683876928446523),(1741,1139540462862434485),(1742,72846488485888830205403332),(1743,8892389109851255054537),(1744,8670956115124821647541),(1745,8670969634171584471212),(1746,1153060607593382069),(1747,8892389092256921264297),(1748,999919527357014173),(1749,71335294313368899676373162),(1750,121509726486677),(1751,72846082535912671397879967),(1753,77379554359467530467483801),(1755,72846082535912671397879968),(1756,14316384837781590286364),(1757,208915598368813),(1758,842274297536159913),(1759,208915598680141),(1760,72846082585455016682102953),(1761,115459500160689885913268276),(1763,963872586918969395),(1764,96718529974004236287385648),(1765,11585253371970129977397),(1766,77378779596215884910551200),(1767,14227791955),(1768,1153060609002791125),(1769,1860040527677186101),(1770,846779546028302490),(1771,584378731015118026148848926885),(1772,990909029500231833),(1773,626470505776470891033460605081),(1774,10182981076687983411221),(1775,9445872508950931808405),(1776,131955757473878),(1777,77379554490088964776108233),(1778,101167217778845),(1779,8301940156211544694937),(1780,1139534415481282748),(1781,126945918981154590035501109),(1782,990909029500354713),(1783,8670956106328527184019),(1784,8855500134100294574284),(1786,71335294313369449834848418),(1787,114855848934646710711058518),(1788,846776247090651289),(1789,63145469762617348642773376379281670224),(1790,14020390286112150356027),(1791,77378373754329416634466457),(1792,77379554490089513994952861),(1793,940910600817609879935061016701),(1794,1085496717511090332),(1795,58337681405931763935813792),(1796,126455917600820),(1798,9371999948312939389012),(1799,9371999941715869622344),(1800,628949710917639996469433655380),(1802,106663836426386),(1803,99517682000020),(1804,77378373754336014711038109),(1805,1135039063399309484),(1806,1080981572541014099),(1807,109963645870138),(1808,83566709350441),(1809,1139547611097424053),(1810,123156577443936),(1811,102265856516154),(1812,76775276056711442180931686),(1813,999920078253695133),(1814,56826586140753656652477221202701828114),(1815,31905244741498813203274367226736205909),(1816,23204148677840033205894167216683261594331330854965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440245,get4 s2440245 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440245 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c35a85bd06b9 0x6ec0b8819d0442 0x28c406dc2430372 0x1b6427984ef0032) (w 0x36c519800f0e32 0x1b6427984ef0032 0x2bca06dc00f0e32 0x321c0c7835f03fa)) (q (w 0x90c0dc81bb02e2 0xc1c06d808281e3 0x3c38c86d909de 0x36e2ff88a08107) (w 0x1a5a183c00f09de 0xf7e35b86b50ca6 0x57c01b803518aa 0x171c2df810519fa))) (q (q (w 0x36c2cfc71908ce 0xdbc68145bd8d82 0x16fc05983cb0792 0x185638c84671456) (w 0x20c18385bd01b6 0xc1e36288ab001e 0xc1c620829b1469 0x345c00787190106)) (q (w 0xc1e51e89108107 0x2dfa041c0830fb1 0x167a2dec71d09e6 0x1c6427786d90c2a) (w 0x309449c8c270c2b 0x20c49c800f0d82 0x1c746208c248cf3 0x24e40078679184e)))) (q (q (q (w 0x592007c6c50106 0x27fa041c10d024e 0x214c1878ba1144e 0x23dc46889071116) (w 0x2f0c318416591f6 0xa7c36c46799a4a 0x1d9e2798a168d23 0x1482348c4f30d21)) (q (w 0x2cea3bbc8c50aea 0x28043c947d789ea 0x1e4e6a8885b1522 0x2152462c47b1315) (w 0x1d4c130846f00c2 0x250c37d88410f1e 0x6cc13b8883123b 0x7ec33386970442))) (q (q (w 0x1bb43578b11058a 0x15444c28a03047e 0x2b1a4bdcaa70a3a 0x25ec0b2498b8e1a) (w 0x1c344c580051476 0x28ec44e8d711c46 0x3c7118aad0d82 0x1adc588846882cb)) (q (w 0x596362816492f7 0x124ebce25124d 0x7dc4bd49d995d2 0x15444c28a030dda) (w 0x276444e4a178a9e 0x5944c58a1713b3 0x3c711870d0d82 0x1bac7158a0282cb))))) (q (q (q (q (w 0x1c340b2854514ca 0xf040dd4165801e 0x1ae439443c18db2 0x250c3ce891d0faa) (w 0xf0413b88a31106 0x1435786670d6e 0x147451d889d1ae2 0x1b140fb81fb058a)) (q (w 0x388c5568545142e 0x2ff432786ed130a 0x15400643c18e1a 0x18c40bb85110f3b) (w 0x1b641e380ab015e 0xf0457484f50336 0x1abc34281fb1a0a 0x1b140fb8b11075a))) (q (q (w 0x7c44bc8545142e 0x1c343768bfd130a 0x1b0400781650c9e 0x2ae68b88aa801f) (w 0x11bc51e400f801e 0xf0620b866082cb 0x230445e8ccb0eed 0x2e8442847779186)) (q (w 0x247647488cf1112 0x237a4a1c041038d 0x15d456d49798bfa 0x285e2fe893a9317) (w 0x19ee188867b0e01 0x15dc513c13d0b59 0x4f42d48e2c8aef 0x28ae14c8c1a8b53)))) (q (q (q (w 0x92c29989e31521 0x11fe0ff847e93c7 0x4aa1b8c371178d 0x1b3425e412b8072) (w 0x28be2a58498897b 0x30a21a1c343177d 0x12dc5d74a3388ce 0x295e6788992947b)) (q (w 0x19a2532c24b1a21 0x8f40d846698bd6 0x29562588a548363 0x29b20a3c24b028d) (w 0xa469d4a6d8a3e 0x2ace18e8d6a950b 0x1f0a228c4af08a1 0xa464147c38a6a))) (q (q (w 0x2b3638d8c40958f 0x27aa07fc6e901fd 0xe6450d46e98972 0x130e2618a8e93d7) (w 0x315a50dcc8f01c1 0x2bf40154a8f81b2 0x3c638f80f095e7 0x327a21bc4b9086d)) (q (w 0x2bf63898cb5157e 0x2baa334c6990cd1 0x1c50d40ff81fe 0x2cee37a8cd49437) (w 0x175a3a1c6770e85 0x19b415645d788e2 0x18c29a848c96c7 0x28162318a048a6b)))))) (q (q (q (q (q (w 0x203a5bfc00f1161 0x1ada407c4f108ce 0x43c2cc435186a2 0x14643b684410192) (w 0x283c5c980bf0e82 0x1d4c4e7879b08f6 0x103429c8841107e 0x21e4623830f0a3a)) (q (w 0x241c47b88fb188a 0x92c2b584ff11a2 0x245c62288d28883 0x24c23b6c6db1a5e) (w 0x278c42088d710f2 0x11043b6846f0ea6 0x11062b5824b0d82 0x1ea445c8ae91c4d))) (q (q (w 0x15ac526884d0e12 0x22dc6a08e311182 0x110445e88bb1182 0x110636d82570d32) (w 0x20b44b6470995ae 0x92c4f1874b1256 0x1db40b28ccc8edb 0x1104384824b187a)) (q (w 0x22920b2c44119a2 0x20ac420875308de 0x253a220c24b116a 0x30e47089150186) (w 0x228c2b586c10881 0x2ab43bb444196fe 0x95c526851d17fa 0x22ec45e88cd0e1a)))) (q (q (q (w 0x276470f47099182 0x1c343608709109a 0x95c22088cb116e 0x5965bf81650ad6) (w 0x219a13dc27b1095 0x845c444418c02 0x4cc0948ae08043 0x13d400a8b3d0b32)) (q (w 0x11bc01087f08e13 0x2b5c2b586c1060e 0x5946688b7f02ca 0x1db623789e282cb) (w 0x228c45288a91166 0x13d45ab47779476 0x1ddc44e429d853a 0x52a3f8cad70eef))) (q (q (w 0x2d8c498414b928e 0x11bc0a5876d1256 0x19a415688b48297 0x11bc0a58b65115e) (w 0x1fc436087770ad6 0x1ddc183877719a2 0x23aa0a5cb7f02ca 0x27c49d416595d2)) (q (w 0x230c2b588d90d82 0x27e48688fd08de 0x28ec4998a6b1269 0x2dcc49c430796ca) (w 0x26ec29a83071a4e 0x1d543fa883f1066 0x1b0449d8b410ea6 0x12bc237824b013e))))) (q (q (q (q (w 0x249c47e890d1186 0x27e5bf856b0296 0x52e35a8ab50d5d 0x2bba183cb65154d) (w 0x90c5898599026a 0x128a29ac71b0536 0x1f543ef8c130762 0x2a44384883311d6)) (q (w 0x1b047148793079e 0x15ac12b8d271272 0x249c25788c30d72 0xec62e5890d11fa) (w 0x1e9c023816f16d9 0x128c15982b106d2 0x20fc3ef879b007e 0x34fc43c87c31082))) (q (q (w 0x236416386c11276 0x230c25783b1060e 0x172c49388fd121a 0x13fc04f86b90d76) (w 0xc22023cb7f0ad6 0x103441f89cf0f36 0x31141878c4710f2 0x23444838905058e)) (q (w 0x8e4357409f8496 0x233c43c88f482df 0x1c642338a22860f 0x8432289488613) (w 0xec31a83070612 0x20b441f8a551bfa 0x1d543a587e10f12 0x11bc12582570186)))) (q (q (q (w 0x1d140b5872e8043 0x12145c982b104ca 0x273c3cd847508e6 0x210441f878f0ea6) (w 0xb1c29d853d10f2 0x234c48a8c45061e 0x13fc04f8021122e 0x335a010c24b0b3a)) (q (w 0x31aa04fc4ef18d6 0x28c4061c29b01e2 0x2b5c04f85bd0032 0x2f3c1a88b56813f) (w 0x3c638e84ef08ce 0x18d40788a0711e9 0x303434e851d0a76 0x20b441f8a9117ee))) (q (q (w 0x11bc2ff874b0fc2 0x31ac60e40f18496 0x30c308430789de 0x3c418388e70032) (w 0x5c5f540c384ae 0x13bc2338c6b01e3 0x27c2de80c2860f 0x2522061c2570042)) (q (w 0x1a7429d8645140e 0x20fc5488bf7181a 0x38743a587e1105a 0x2d8c47a43518496) (w 0x11bc4c883951982 0x2d8c47743698496 0x11bc1b484b119ce 0x27c061835086d3))))))) (q (q (q (q (q (q (w 0x162c2c6856b0042 0xc1a010c2570b1e 0x84459409f8b7a 0x2032010cb7f008e) (w 0x383c37f40c389de 0x20fc52a88cf11ea 0x11bc3aa87e10f12 0x193c45180c31552)) (q (w 0x7fc18281030496 0x151437782570dd6 0x19b438143518e1e 0x1b621d8cd71115e) (w 0xec445a42a18542 0xec612587e1107e 0x1f5c3c7848710a9 0x19b437f83651082))) (q (q (w 0x2842378ccd11a6 0x286451824b0762 0x19b424389cd0dfd 0x245c469891110aa) (w 0x172427983690496 0xd4445180a108d6 0x2aec1828103020e 0x1bbc0ff82c504ae)) (q (w 0x28638785450dd6 0x13bc2e483470db1 0x26fc20e8c33068f 0x1bac37780a11476) (w 0x15ac01085450e1e 0x2dfc023858d0b16 0x28655687528043 0xc2431a896b1066)))) (q (q (q (w 0x334445b88cb04ae 0xf741bb836c86a3 0x1ccc4b387c50e56 0xdf437e8adb0626) (w 0x93412789b51082 0x2d444f587dd0fbe 0x22e41ca84b114aa 0x22dc10188cb06a2)) (q (w 0x1c3c0618cd08407 0x7fc18281031c3e 0x151438786eb0dde 0x22ec12b84ff0406) (w 0x27c6684203919a 0x12c45568b5086a3 0x95c1a888b9072a 0xec10188bb117a))) (q (q (w 0x15ac01088bd1996 0x11c2c6858b0b1e 0x21e446c402196fe 0x10343378b348407) (w 0x1b845fb831b0dfa 0x20fc49a8c0d055a 0x92c3a5882d1682 0xab646182d11276)) (q (w 0x216c475837f0455 0x26ec15685bd013e 0x11bc461824b0eaa 0x23aa115c8fd121a) (w 0x26fc304841d068e 0xbf451d8de9126a 0x1c7411589390a8a 0x11bc5a0883f0406))))) (q (q (q (q (w 0x23f448688c31276 0x16342c5856b0042 0x1b62010cb7f008e 0x2c0401040478536) (w 0x2b5a101c8b10043 0x32ec36e422b9c46 0xb3462242ad97ea 0x15ac459889f116a)) (q (w 0x286050884085fb 0x226c4468dc308de 0x15ac36082fd1c46 0x29e44ca42fd801e) (w 0xc6e4da89cf0fc2 0xbf468b43478fba 0x233217ec2031146 0x388c46586c11c5e))) (q (q (w 0x2304007856b0d32 0x221466888bd1176 0x172c455820305fa 0x14d400242fd9156) (w 0x28437c43518d82 0x2254360889b0cda 0x2234445846f06a2 0xd46007856b110a)) (q (w 0x335a1b4cb651411 0xdb6360800f0a6a 0x103c2d680991095 0x1f543ef87f914ce) (w 0x14cc3708833106e 0x15c52843779152 0x6c29980b50dc2 0x11bc1bb829d0c0a)))) (q (q (q (w 0x15ac38d86d9095a 0x22944598243001e 0x4a41ac835d058a 0xa4400781350266) (w 0x4a61b6871b06d2 0x10841628e190055 0xdde2568bd506ee 0x9041bb829d1461)) (q (w 0x14d436c8b130d5a 0x111438d82910ad6 0xcac2cc8449087a 0x4a400786c10b2e) (w 0x22941b488b306da 0x172c45583511a2e 0x4a645582fd0406 0x6ec0db82130339))) (q (q (w 0x4a609488b08407 0x210444487df14a9 0x18d444a8dc30612 0xbf64438c470bf6) (w 0x226c6308bfd10f5 0xd44050870286a3 0xbf444c85450e1e 0x162c01d88910ad6)) (q (w 0xc3c445846f0b1e 0x221c007858d1136 0x2392050ce09111a 0x1a1431a816f0612) (w 0x384456b8c470e32 0x241c468856b120a 0x163c2c5803b0b1a 0x22820b7c22b001e)))))) (q (q (q (q (q (w 0x311c52a86350612 0x227c01d88b30fbe 0x35c445a86fd1082 0x16342c5858f0ad6) (w 0x229468b816f001e 0x5bc7118d1682df 0x2faa050c8ab0142 0x13bc23386d917b2)) (q (w 0x334470f816f8e32 0x2214007858b1186 0x27c61f40a18142 0x11c676409f9122) (w 0x2254304888909de 0x28438e858b013e 0x5bc06d409f801e 0x2ac455800f0b16))) (q (q (w 0x304c39685ae801f 0x20dc3ea87f916b2 0x14cc2378a4f1066 0x3812050c575095e) (w 0x16b2115c3ed1b52 0x278433d85ab0b52 0x1f7c39f89b10ff2 0x20cc41688370faa)) (q (w 0x12bc299846f149e 0x2cda17ec89f0aea 0x1bf437c830d0cce 0xbf617e88a886a3) (w 0x27fc1bf83110141 0x26c42c18c1313c2 0x20cc41687d50e7e 0x23646a884af149e)))) (q (q (q (w 0x11bc34c82fd124e 0x229445186c1116a 0x1bb2050c8831166 0x153c2a88c971406) (w 0x4a4050870d100e 0xfbc6b940a18d9a 0x17ec05088ae85fb 0x4f609e85b08143)) (q (w 0x16b2050c0a10fb1 0x1e440ee41418282 0xac0698d7686d3 0x1954579436d97be) (w 0x62c1bbc9851416 0x7f46698b0486fb 0x9b21bec37d031a 0x31b41be837f8da6))) (q (q (w 0x3404616437d85e2 0xfbc5468d811a4a 0xec65918598872b 0x386c2108a0d1592) (w 0xe561f783950cca 0xae41f38dad04dd 0x3640f38d7d0a36 0x199470d899a8573)) (q (w 0x2c2c1f38bde879f 0xae408b85991aaa 0x3406c83cf1b56 0x4a414a818b072a) (w 0x334c15e43dd8d9a 0x63460581fd03f6 0xf76366812907ba 0xf3c28d81171aa9))))) (q (q (q (q (w 0xf9c1ca800d01b2 0xaa08bcbdf05da 0x319434a806d131e 0xca41ca8037001a) (w 0xb0415f81d103ae 0x9b413982971aa6 0x2841be83dd022e 0x375a08bc6cd0252)) (q (w 0x34c4b88d4d19a6 0xbc45f28ca10582 0x79a1bec1d9000e 0x386c20b899f1026) (w 0x61c0c48dd718c6 0x28408b837d03b2 0x30aa1cac6cd0252 0x9c402b89890dc6))) (q (q (w 0x18d46648295058a 0x88432f43cf961a 0x5dc1e7819b043e 0x7641be83951afe) (w 0x1b3409480a1022e 0xddc6f7800c822f 0x7ec54d421f85e2 0x146a1bbcc0b031a)) (q (w 0x9a41f38055107a 0x45a1bec0d917be 0x9c6d041178d82 0xe5601d83291c0a) (w 0xf3e471814510c5 0x273c1eec6e11165 0x1c2465e84a30fba 0x107c3f383930756)))) (q (q (q (w 0x15ac58582c517be 0xdc5648d730a3a 0x388c3668129072a 0xeae1f780a1022e) (w 0x10f634281d7196d 0x10f40068dcf0755 0x1b3409480a1022e 0x1a404580548757)) (q (w 0x15441e8a8e88d7 0x2c2c15c405581b2 0x11ac02a826b1536 0x35ea15cc0d9006e) (w 0xec52b82bf08fe 0xf72239c0d90652 0xf7653387d51066 0xf9c15d851d1146))) (q (q (w 0x2f8402b82c50ca2 0xae465e80551992 0x364239803708d6 0x388c14a8da70756) (w 0x4a40508117087a 0x11bc50c42b98d9a 0xaec25789d68577 0x1b4c3fd805719b2)) (q (w 0x107c3f3839318e2 0x15ac5858cf517be 0x30d46b9818d048a 0xe5456480370a3a) (w 0x10f4711800d07de 0x1b3409480a1022e 0xf7466c43958572 0xf9c1628bf10a3a)))))))) (q (q (q (q (q (q (q (w 0x15c65e8be104da 0xdc06c846b00aa 0x31921d5c43d08e6 0x37bc15f824518e2) (w 0x1b41d586d306fa 0xddc01b846b00aa 0xae41ca80d908e6 0x388c3668129087a)) (q (w 0x2f7a02ac0a1022e 0xec06b82c117c6 0x76421e8cb70d06 0xae436080548573) (w 0x1b3409480a1022e 0x144c1d8800c80ab 0x282c210841701ae 0x62c4c2836d1aee))) (q (q (w 0x1b3409482f11992 0x946058d6e822f 0xdb66bb82c10052 0x1fb41bbc93d0e01) (w 0xdf653387d11362 0xdf42ba86031985 0x12bc36987fb00ae 0x282c376851d13ae)) (q (w 0x6345f281fd061a 0xdb40698d4d1816 0xbc402a811719b2 0x45e36681290142) (w 0x1de40f7837f0dd9 0x45c06c8a9b1aee 0x4a405082f100aa 0x30c466041178d9a)))) (q (q (q (w 0xdda1b6c46f0946 0x17ec6a743778aea 0x22ca1becb0d1a4e 0x11bc257883f0636) (w 0x15d46904395852a 0xdf41ca877b0757 0xdf65868989154e 0x20b44d883ab19dd)) (q (w 0xdf461185330dba 0xdf640c8989161a 0x45e02a80a1022e 0xdb41e184f517a9) (w 0xe442083ad0fbe 0xc3428a832906ee 0xf045f28421083a 0x35340c4817318c6))) (q (q (w 0x2c0038a0b1596 0x15d402a8cd9095e 0x4a41788ca113ae 0xdb608b80a10d9a) (w 0x15444c281891a99 0xdb43bd4377800e 0x4a405082f106ee 0x2841be81170d9a)) (q (w 0x100208bc6c100aa 0x1d0412a87bf02da 0x50c02483970e8a 0x200c3fc803f0946) (w 0x210441f88450fbe 0x1be4290863f0c7a 0x331c4a08ce313d6 0x5b623788e1129e))))) (q (q (q (q (w 0x1fd433d87cb0945 0xc6c3d48bb50fba 0x1934299857511b6 0x5b4411863b0c96) (w 0x5b62378aa704ae 0x5b4494863b125d 0x2bb42f68a6282db 0x5b6257816c84ab)) (q (w 0xc6c41f82551169 0x12bc0b688b30a66 0x13fc454846f154e 0x1a6436681290552) (w 0x45c7118055052a 0x17a20b6c8ab0142 0x33243db817907fa 0x36540bd82c50e8a))) (q (q (w 0x273c40185ff0dbe 0x20fc29b85390ffe 0x298c31d8a871082 0x383447f89050aea) (w 0x23f447d88d1120e 0x15455386c102da 0x5b605081171c46 0x26c43cc898b1159)) (q (w 0x14cc59686dd105a 0x1544558c231c4a 0x5b405081171c46 0x22940b68cd90d82) (w 0x2864c38a6680ab 0x45e29985750dfa 0x194c17380d71a1d 0x283411581e70a2e)))) (q (q (q (w 0x90c14d8535176e 0x30da0b6ca3b0e36 0x1f54394417b8a66 0x8ae531884103cf) (w 0x1b34094816d0881 0x95645580ab00aa 0x5ec14e8d670455 0x22cc45a853308de)) (q (w 0x2ac51d88a31152 0x1b043ec825500aa 0xb040b68c0a82f7 0x9bc590829d1aa6) (w 0x37d2115c29105ca 0xae40b6818d0ca6 0x302a12ac2e51642 0x45c47a42b9963e))) (q (q (w 0xc3414e8c270bfe 0xae416082bd1aa6 0x2c8451d84af04aa 0x15c055871b1566) (w 0x1b3409482e504de 0x9560bd80550522 0x2ac0b6822b1469 0x1b34094805502f6)) (q (w 0x17fc14e88e882db 0x5b415c82c11aa6 0x1c6c5598b2104aa 0x4a4172826f0156) (w 0x5ec02a82910d9a 0x26e41ac416d9146 0x45c4da830d0fea 0x354466284af14ce)))))) (q (q (q (q (q (w 0x23f4493893b1272 0x2ac51d871b02da 0x4a4172826f00ae 0x5ec02a82910d9a) (w 0xc2a02ac8a50d82 0x35a4455411783fe 0xf1c20c846c8253 0x63c101416d8792)) (q (w 0x8ae11c81b882f7 0x1b8436f863b1aad 0x1ab410b824484ab 0x375416042b98d6e) (w 0x152185c0d305cf 0x3fc60a40558d8a 0x6740dc40ff8e22 0xd401b82fc86db))) (q (q (w 0x35f46ac800c85fb 0x229217ec2fd01ae 0x640dd43779b9e 0x8ce1198dcc86fb) (w 0x3e010800f013d 0x22aa010c2150d69 0x45c15e409f81b6 0x8565ed8516822f)) (q (w 0x9140f681f70579 0x1bf441d86de872b 0xbf21d5c2c5072f 0x358c22542fd8b1e) (w 0x1ad21d8c45b073a 0xf060d7803b0d0a 0x30c2a1850f17b5 0xf04150c2a10166)))) (q (q (q (w 0xbf430a858b17d6 0x1c6436c855b08ce 0x15404f84ef0156 0x2dd4010832885fb) (w 0xbf430a858f0043 0x27c055871908ce 0x265c08b42fd80aa 0xec35a86b7043a)) (q (w 0x163c5f582a1035e 0x156c23386150b16 0x13bc05587190db2 0x45e17e8055013e) (w 0x842c781270b8d 0x1d9c2c5859e8043 0x1b64010811702de 0x13bc055871908ce))) (q (q (w 0x2faa010c055013e 0x364c2a184611a6a 0x13bc02385bd002e 0x15404f80210e3a) (w 0x341d8803a822f 0x2b9c0158ae30392 0x85415e80d701a6 0x15946be8de305d2)) (q (w 0x13bc07f81170cba 0x8402a871d013e 0x8cc185802a81ff 0x45e23085bb05d2) (w 0x13bc02385bd01e1 0xec08b80f18e3a 0x27c07f858b0b1e 0x3fe02a80210e3a))))) (q (q (q (q (w 0x162c22d833f0db1 0x3fc18f831d0076 0x8438e809f09de 0x354c16040ff80aa) (w 0xd7c1378c0b02ba 0xb941488ab3048e 0x13bc02380ff1642 0x154010871d013e)) (q (w 0xc1c2c58acc81ff 0x27c01080ff053a 0x154366800f00aa 0x1a42010c6c5001f) (w 0x1b0401040ff8e32 0x186442186fa8043 0x19ac31b85cd022f 0x6be0e682c082df))) (q (q (w 0x18b20e4c0271635 0x5a10ac1d10ca6 0x1c7427783c9008e 0x1b0c010421d8b7a) (w 0x91e1b482c28467 0x11b2150ca8b0df1 0x37940b142fd8836 0xc2e43b88c2860f)) (q (w 0x18ca19fc2951b79 0x17ec3494369845e 0x404082849c8763 0x20a40b6416382c6) (w 0xf760b180bc8783 0x33cc17681ef0581 0x10060cb85f887fb 0xff221ec60f10d5)))) (q (q (q (w 0x694100444b80e2 0x228222dc23d06aa 0x328c36744618c1a 0xd6469b835c88d7) (w 0x6ec0fe86b088db 0x18344754473847e 0x12c636384758bfa 0x6d200dc01b0169)) (q (w 0x113453844f38032 0x14862fe88aa8a1f 0x14d611f818b0375 0x6d2280c4e70a01) (w 0x84435845378316 0x8bc1c6862f0832 0x163646287e08acb 0x368a106c20d0a2d))) (q (q (w 0xd3c05e459f842a 0x13ac24d45a98692 0x16ee1d083728b5f 0x180e20484030b55) (w 0x18166cd89751901 0x2c62106cded0419 0x348c44146118532 0x258c4ab88968c2b)) (q (w 0x18de23f8c808c33 0x1b0436385211161 0x65c00a81b48c7b 0x192627586488c8b) (w 0x18b2332c0151791 0x1482334c6a90422 0x1834477466b8d8e 0x44c04c8b9e8cdf))))))) (q (q (q (q (q (q (w 0x44e5fa88ba8133 0x26233dc5fd124d 0x16842d585ad0856 0x1fe40778a670452) (w 0x20944f789b50fb6 0x266299881f103a 0x2e322d0cc2f1939 0x131433d42cb8596)) (q (w 0x181c30488f08d27 0x182433789448c13 0x19be0f781dc8c13 0x28ac371c1710339) (w 0x214c26288588dff 0x33d46a644d189a2 0x1c260a88dfe8e03 0xc52395c635105d))) (q (q (w 0x1aba18ac11101ca 0x2342396c653102a 0x34ca39fc8d30966 0x1bc23a5c82b1076) (w 0x123a3b6ca470d3e 0x7f4015473d8e7a 0x1dde1378be100f2 0x1dee17d87110dd9)) (q (w 0x171a3c8c291165d 0x32ca21fc43f0892 0x54457247938742 0x271466d47a78116) (w 0x14cc39c47c5929a 0xdd44988907127e 0xf1427884eb09c2 0xec22b83a50792)))) (q (q (q (w 0x253c16287c5032e 0x1e9c514826f19ee 0x1ce63618299002a 0x341d08cb319ed) (w 0xa6400a8c4b0e72 0xd3457489548e73 0x1f1614c826f0486 0x129c3e5c63d0d95)) (q (w 0x543eb80b5161e 0x2404a44a78532 0x2bc40b684a9075a 0xeb60ce80390442) (w 0x17dc01d84570791 0x5405483ad032e 0x17cc5788d2a8153 0x68c137834f15d2))) (q (q (w 0x1f2c14c8cf704e2 0x2ba405480b909c2 0x540ae8151069e 0x68c0c3826f19ee) (w 0x2cc2054c29904e2 0x115c39083c50842 0x1e9c195803b06ba 0x17cc2fb8cb3001a)) (q (w 0x13c425386c7032e 0x68c05487d7161e 0xb9467b8a29002a 0xa64138818704de) (w 0x32e457a82a08153 0xdd40298639167e 0xf14333868d0892 0xe9422b85a10bf2))))) (q (q (q (q (w 0x22c3c9800c80a7 0x1b1c39c80530076 0xb941628cf71452 0x8dc1218271030e) (w 0x2d4602834d15d2 0xd2c58784e109e2 0x9bc00a80a90372 0x2a40dc87c50532)) (q (w 0x2552029c0150532 0x9d401540a98486 0x55c20c81a385ee 0x5458783c9078e) (w 0x27ec1aa434f8532 0xe401a82370372 0x147c491435586da 0x29c029435d95ea))) (q (q (w 0xe9422b83c4814f 0x65c11b81b8875b 0xbdc703802a894f 0x1cc1e483c70832) (w 0x5440068b0f0742 0x312c053808b0262 0x252045c299002a 0xe941a780690d92)) (q (w 0x54253808b0076 0xd52045c0a70532 0xe1417b802b047a 0xe8c60f434f809e) (w 0x61c510803b012a 0xe7c04a43558016 0xd54027834f078e 0x1dc0348073014a)))) (q (q (q (w 0x22c0538299002a 0x1d5c05540a580a6 0x54098820304d6 0x2940a88b0f0116) (w 0x30821a7c0a70532 0x544602834f0016 0x540528037011e 0x2422045c08b014e)) (q (w 0x1232047c47108de 0xaa052c08f06ba 0x55c58740a78362 0xd3e14c80730363) (w 0xd560c5823d1455 0x18f42cc435d8056 0x80c6598cae8747 0x12a61d1800b0d92))) (q (q (w 0x22c05c8077183d 0xea2ccc0150532 0x16620c9c1870326 0x544516834f0952) (w 0x5414c808b0c22 0x28b41d181931b16 0x5414c80b900d2 0x2cf4045861102a2)) (q (w 0xe7400644a9802a 0x6e451583c902e2 0xa6400a824308ba 0xa6405c806912aa) (w 0xdb20b8c08b002a 0x2ba42d483531942 0x54414c801502e2 0x5c601c808b0c22)))))) (q (q (q (q (q (w 0xe941e4845706b9 0x32940b8834f002a 0x12aa0b8c4a90116 0x118c05543539b16) (w 0x2fac101818b0056 0x64c1a9800d0742 0xd3c254817102a2 0x5414c80b900d2)) (q (w 0xaa101c08b0c22 0xf1c0b684190a6a 0x129c01d416d97d6 0x18440a880150532) (w 0x80c0b681710116 0x12a40b8819306a6 0xd3c308806902a2 0xa6400a80b9145a))) (q (q (w 0xe1400640b98116 0x5423183c502db 0xa6400a85350056 0x2e427a895502e3) (w 0x64e00a82990326 0x118c35884210789 0x8dc0dc89a512aa 0x64c034803b0346)) (q (w 0x2e427a8299002a 0x5437f81b88327 0x13d405481a38532 0x80e01a80b90153) (w 0xa64039815715c9 0xe405441578116 0x2e40ab82030326 0x12342fe8d508153)))) (q (q (q (w 0x15d449d4193936a 0x1f72101c2290bfa 0x19ec23782030326 0x14cc15d41939302) (w 0x240c4a5892d197e 0x2ccc48941938326 0x1a2c0d141938326 0x255412181930e16)) (q (w 0x12b405483930772 0x138427584f109ea 0x15c02940a98172 0x13d44aa40a98152) (w 0x106c2b141938172 0x28ec5018ddb056a 0x13ac27882990486 0x64c17d81570172))) (q (q (w 0x16842dd40a98152 0x5405484eb09e2 0x54625800d0172 0x3205cc0a90532) (w 0x312c0b680b90742 0xac0548299002a 0x14a05cc15706aa 0x1ac2029c0b900d2)) (q (w 0x118c1d686870842 0x5c41d08e148173 0xec0a880b500d2 0x90c4e28a2b0172) (w 0x312c1aa802b00a6 0x22c0ab80a9094e 0x63a029c299002a 0xa644e28a2b032a))))) (q (q (q (q (w 0x22e00a80530486 0x24ba054caf51bf5 0x1fe40548905014a 0x20fc42287d5139e) (w 0x22d459f86fd1082 0xf14226830d18ca 0xee423940a58ad2 0x1fc63d80a50bea)) (q (w 0x13ac27080b500ae 0xc8c38a871f095a 0xd7c05d8131063e 0x7f40f781fb08b6) (w 0x54463c808b004a 0x271451581950076 0xa6425380530486 0xc1cd407f802a))) (q (q (w 0x11bc20784a31542 0xe8a045c7330f7a 0x11fc5e040a58266 0x24bc28f89048153) (w 0x50205ccaf51246 0x346401540bb8a4a 0x227c5d0889c8283 0x22720a8c8831096)) (q (w 0x5444544157959e 0x238429488d082a3 0x242c53a88d282db 0x23c569417190aa) (w 0x80e6b8889c8327 0x23e0c9808f11ed 0xb0415e812d16e9 0x227c5f488b28327)))) (q (q (q (w 0x27fc4d58228846f 0x35b447142b58aea 0x70616481c08647 0x120a164c2c50541) (w 0x105424c434f89ca 0x15bc37c43538056 0xd5645588b50cda 0x22d21aecb5f1089)) (q (w 0xe162ba836d8c7a 0x1f821cec0430bb5 0xe74032825b1586 0x102c3a087310eba) (w 0x1b7424581eb01e6 0x273c4da8471170a 0x171c082815e83d7 0x2fac01b8b3d0b7e))) (q (q (w 0x96e420870282bf 0x305a1cec5d70df1 0x2b721dcca0300f2 0x42c2b343c58aa6) (w 0x103e37181ba878f 0xd45f586ab1832 0x2ba414f83dd006e 0x2c521eec4ed002a)) (q (w 0x56405b44578e2a 0x15545fe445b80ea 0x12a6277886c8907 0x2752255c6c307b9) (w 0x90c56844e18496 0x15a64b886f08a4b 0x27022ccc1ed0369 0x138c43645a18fc2))))))))) (q (q (q (q (q (q (q (q (w 0x16fe301848a8b53 0x175e29d86410db9 0x2d222edc56f10f1 0x1fd43f987c71362) (w 0x26c43d98b488beb 0x4b40ee8be48c73 0x19543bc80dd006a 0x9bc3bb807100f2)) (q (w 0xbc414a8ca11a32 0xbc464c8be48cdb 0xb9c19482be8d17 0x1b0c34a46ab81ba) (w 0xdc38683e50c56 0x7744b8800d0056 0x1c4438286ab006a 0x1a2c136817303de))) (q (q (w 0x1cc4d1823300d2 0x1a56178829704de 0x1a5437684230ddd 0x1a434581ef0056) (w 0x9b4137823300e6 0x1a5617882971346 0x1c0408481731771 0x2ef40f98ac10056)) (q (w 0xbc437686ef0846 0x1b8e0128bba8d57 0xac3bc8051158d 0x108c00386e3154a) (w 0x1bfe17886ed0dde 0x1aac385c54b0465 0x1aae17886ef0dfe 0x7bc371807d1771)))) (q (q (q (w 0xdfa03ec70102e6 0x2ef403e8ac103de 0x1aac34a82f10e16 0xa4369877680fb) (w 0x1f450586ab05e2 0x1274210895086ff 0x1b4451746e38932 0x9bc3bb89a70842)) (q (w 0x2f94160812d0da6 0x1aac03e8a0b05e2 0x77410c81b88da3 0x640b98c0b0caa) (w 0x1b5c274826d0eee 0x1c44124869505e2 0x127210cc6ab0e1a 0x28da124c97100f2))) (q (q (w 0x19842108a2f0cda 0x1aac505870d0492 0x19b400b83ca8493 0x1a54210841d145e) (w 0x1e40ec8bb88cdb 0x924336802b0cc2 0x1c3417886d10432 0xdfc03e8a0b0d56)) (q (w 0x86636986aa80fb 0x229c28f80a1171d 0x32f445488b51146 0x1b144558de10143) (w 0xafc18682330d86 0x86413780571aa6 0x1c3c34a82f100fa 0x1f6355870d0e0a))))) (q (q (q (q (w 0x21743dd84530735 0x31c1b381450ee2 0x142428385ad0856 0x50c28f8a6d0aee) (w 0x1f1c3fc84a31146 0x210441f88450fbe 0x11dc2844219971e 0x20fc3e3860b10e6)) (q (w 0x8b445688af14d6 0xca401c83f10c5e 0x64c05f80d50a3a 0x7f40f783fd093a) (w 0x2ee414a86d70052 0x1c0388a8104de 0x86445341938012 0x64c65e88a9011e))) (q (q (w 0x64e59f803d0552 0x276c0288a851771 0x86603e800705e2 0x2fc45ca821f1241) (w 0x1c119870b1326 0x22d210fc07d0012 0x2eb410c830d0326 0x1c34388869505e2)) (q (w 0x1c3c382821f00fa 0x277c3f941938d56 0x32f447b851f02e2 0x245c484890b167e) (w 0x9bc14a8c9a845b 0x864186822d00e2 0x1a5417881931222 0x1c3438287110e1e)))) (q (q (q (w 0x64e10f807d0d56 0xa401285630c09 0x1aac38782f11772 0x92610f807d000e) (w 0x8b20c9c6c50325 0x92402b86c50142 0x1c14388870f0d2a 0x86418686ab043e)) (q (w 0x87e01c83288143 0x112c1c680d50782 0x2f6436b8029093e 0x1c4362826f1772) (w 0x64c2f582190142 0x1c3403e80070012 0x1aac38787110e0a 0x37c049407d85e2))) (q (q (w 0x17fc4554093806e 0x23543f588728143 0x64e243889e81bf 0x866148871d0db1) (w 0x8b645a8bcb1149 0x1bf2124c29913b9 0x1bba1bfc6f9041e 0x18f4471439b8aaa)) (q (w 0xff66448dd88783 0x1dc215c4e7089d 0x114e30688ce8897 0x13ea302c0790055) (w 0x170e2e285c308ce 0x182e34486870075 0x13b400c840f0371 0x5742788610881f)))))) (q (q (q (q (q (w 0x18be30688f48c23 0x19b632884650d59 0x194435884110c55 0x25d46fc46898cfe) (w 0x10842504695804e 0xa341378cf708fe 0x2cbc17b81408d57 0x36bc27e4141851a)) (q (w 0xe9c01d86090d86 0xdcc1d48019094e 0x9bc038826d030e 0x105c2dd84230932) (w 0x504210828d1346 0x1c40c3800d0d86 0x1b46146826f04da 0x643618ad50c11))) (q (q (w 0x16ec355807704d6 0x108420b828d001a 0x6ca135c6d10282 0xeec2fc46ab8486) (w 0x1b0c24c8609036e 0x5dc355865d0c4a 0xa341358195030e 0x5042108423172a)) (q (w 0x55462d8358836f 0x1b0c6bc426b8e2e 0xea4253803b04d6 0x16ec1b98019074e) (w 0x9b44d18187001a 0x108c5ca81b705f6 0x5042108417083a 0x1b0c69541b7851a)))) (q (q (q (w 0xd6618f803a84d7 0xaf210dcc6f0436 0x6540bb43a7863e 0xeee0fe818c8753) (w 0x33ea20bc4d1098d 0x155c24e441d8d92 0x4942e044a780f2 0x217c25f88f0824b)) (q (w 0x89225ec4bd1226 0xec0cc81d50d1e 0x2174260891083ab 0xf0e1c383c2844b) (w 0x166468e44bf8742 0x1c7c70044c7830a 0x148c2bc8ade89a3 0x19760ec82c08b33))) (q (q (w 0x1a3e6338a011705 0x2a22037c06f0019 0x59442d46d18ade 0x1f543fc887d14fe) (w 0x15bc37e8841108a 0x246c448893b126a 0x1f7c6ad4165924e 0x1bf448b46d788e2)) (q (w 0x1ea437e88f48dff 0x2cfc36b88410dfe 0x59457486c51562 0x158c082835f0486) (w 0x2a4c18683210536 0x1b0c575842305d6 0x14742b0807d0e22 0x41642588a30466))))) (q (q (q (q (w 0x59604b847103cd 0xc840b288410ec5 0x108c1758a93061a 0x158403e871115d6) (w 0x228c08282330a3a 0xbac549832115f2 0x15843888aeb0846 0x41611988a70466)) (q (w 0x596360823315f1 0x284a0f3ca7f1221 0x229c441884b08e2 0x1b0461b87d885d7) (w 0x228c28e86c515d2 0xbae175889e8643 0x1f408281650642 0x228c119851d0ac2))) (q (q (w 0x10a423c41659152 0x15dc2d580c70643 0xd842d2850708a2 0x1f1c3fc8ab913c2) (w 0x20fc42287d50fbe 0x114625787c31082 0x22d422886c306a9 0x22bc44f88a7114a)) (q (w 0x41428e82a91152 0x1c140478b3f0e1a 0x228c119856102ca 0x35844fe81e686ab) (w 0x2cfc485891711ce 0xbf45f541e78c26 0x2f407c82be85fb 0xbf401b80390652)))) (q (q (q (w 0x3e614f801509ea 0xb0415e812d0651 0x22ac26188ae853f 0x3e459f81e71142) (w 0x41428e88a31152 0x59437387050e1a 0x1b0c1aa82330ac2 0x8cc2b0807d1106)) (q (w 0x5142fa85ac81f3 0x2cfc17588a883cf 0x23e40f3885285d7 0x33fc17588d111f6) (w 0x2cfc04780f9197a 0x1c14082807d0a3a 0x8cc2b081650dce 0x1b1465e40f98d8a))) (q (q (w 0x29dc60188b4820b 0x59618688a91166 0x26c437d8a171299 0xb140b241e7905a) (w 0x199c23f85151762 0xc920b2c127026a 0x271c41642eb8582 0x230c31a8d4285fb)) (q (w 0x2724148893686ab 0xc7c1af82fd06aa 0x1a7c333830d05d6 0xd56093812d0d46) (w 0x14545d880790171 0x4d4096851d021a 0x18d41868a1d024e 0xa6c71344518cce))))))) (q (q (q (q (q (q (w 0x219223cc5fd1192 0x130e3008635181a 0x17f4261829b1a3d 0x114423c82fd0c6a) (w 0x199c186831f06be 0xbac09386a30d3e 0x594096862506aa 0x188c34286830076)) (q (w 0x1a0433f864f160e 0xc7e1af82ea85fb 0x4b431181650581 0x189434086830076) (w 0x30321aac64f0d0a 0x1804440829b03ce 0xc9449d830d1136 0x27243cc41e7919a))) (q (q (w 0xc7c1aa832503ce 0x199c31a82fd1276 0x4b4351869f0c4a 0x1a0c01d8165024e) (w 0x19fc32786230d0a 0xa6c4a541e78d02 0xd7c300887f1a36 0x79c1758939024e)) (q (w 0x1a0401d812d02ca 0x19fc34f86a30c46 0x193c34286250d06 0x59601b821e825b) (w 0xea0f3c5790db9 0x3210fc4450266 0x1cc4d6406d80da 0xbf6387869085d7)))) (q (q (q (w 0x22342ba863d1135 0xd561ae8878863f 0x21e21aec5551b21 0x1c7c1af44518afa) (w 0x84c357447982ba 0x374402a42138442 0x219a02ac6c30e1a 0x2ab4261c8831506)) (q (w 0x13d4255815089eb 0x2104423878f0e76 0x1b6413b81e30e06 0x1542b18b3f09d2) (w 0x1b0410186c512f6 0x15638686af0cce 0x67434b800b136d 0x3fc27942138426))) (q (q (w 0x1e3c5d5830a8957 0x15f448d430b955a 0x210438180db121a 0x78c10984ab0616) (w 0x15542a28467011e 0x1abc588866700aa 0x7ec0fb82030d6e 0x25d44df8c9703e2)) (q (w 0x1bb408582c50056 0x1b0c360870d0dd6 0x3e418240558d8a 0x13da06dc10b0572) (w 0xa743a3401b8036 0x12941c980810036 0x229425686c50452 0x1e24451848d00ae))))) (q (q (q (q (w 0x1b142e587551376 0x1b643ec84ad155a 0x2bac1a282430696 0x1b0459f851d01b6) (w 0x6e38686c5011e 0x1a5c00680b50125 0x9c433c8187035a 0x299c4514093842e)) (q (w 0xe4c5a7809300ae 0x147425284a30102 0x2cfc4cc86ed0216 0x15742a7808f0ab2) (w 0x1f5414a807d0dd6 0x1c0c42088a50fbe 0x2cfc3bd82030cce 0x1c34375854f0ab2))) (q (q (w 0x1b0436286c300fa 0x1a5c33c82708103 0xc1c0b38037015a 0x1b6425688b50102) (w 0x1dec03e82b9052a 0x106c35682170036 0xbe42ac854f0aba 0x42c02a80291332)) (q (w 0x1b0438686eb0dda 0x119c2b1401b8d86 0x15620f8391001e 0x6d4420878f0985) (w 0x9dc0f183bf0e06 0x2cfc10986d912f6 0x1546e884930aaa 0x1adc3578b110cce)))) (q (q (q (w 0x7ec0fb8aad0406 0xac4df8c9703e2 0x1b1400d8965083e 0xb1408586c10d86) (w 0x6e38686eb0dda 0x1ca202ac29504dd 0x15455687551376 0x15628e80f915d2)) (q (w 0x22b203ec2030ec5 0x1b1459f870316ce 0x11043ec40818d82 0x11fc38680550127) (w 0x1b0c5538a030212 0x1b14047864f1486 0x6c32d8ac1130a 0x22d202ac6c3013e))) (q (q (w 0x64c425409f8102 0x2b655688a31106 0x2d63058a250075 0x645e6800b02f5) (w 0x13a425086d509da 0x2b206dc6c3093a 0x1e5450182ff058a 0x1b14007808f0d7e)) (q (w 0x2a8c06d86c3154e 0x327c556865b0dde 0x1c3402a88070d82 0x27a056c01b0c9e) (w 0xbfc10180ad05fa 0x23c3a988411406 0x1b0c55386c5001e 0x196c3778aa301b6)))))) (q (q (q (q (q (w 0x201c3608c9f155a 0x6c327870d00aa 0x2040618a34813f 0x23c3a98841116a) (w 0x1b0410186c5001e 0x3e55686c3154e 0x3c24e84e91469 0x327c403864f0d86)) (q (w 0x1bbc0818aa305fe 0x6c501870d00aa 0x377c227400f813e 0x24ea00dca470aaa) (w 0x2334471888109c2 0x11dc45340559136 0x11c44374081914a 0x14434409f90e6))) (q (q (w 0x36e28f8a72815b 0x58207cc0cb0585 0x5861af8357024e 0x5ee45483851149) (w 0x52a0c9c60b0bf1 0x90c274840f0072 0x52e14d8c6b0e36 0x6b649385871261)) (q (w 0x2542109c0771539 0x126424e87d30716 0xbc33e42719912 0xc0c137402f805a) (w 0x1bbc2af8aa485fb 0xc1629186d085ff 0x207404c89b106fd 0x18f466140998972)))) (q (q (q (w 0x1af4262848c860f 0x1c40f7868a868b 0xd2e0848ac10a96 0x12cc2378a1f0f41) (w 0x11bc259858286bf 0xb0418683aa870b 0xb0e31a86270586 0x216a068c0d10019)) (q (w 0x23421c8c92716b6 0xab66a08bf5055a 0xeae46a847111a1 0x21ba1dfc51f144d) (w 0x218220fc8730a52 0x11064298857170a 0x37204ac0070129 0x240484007800e))) (q (q (w 0x2600480e08123 0x3201ec03d0019 0x364006405180a2 0x1a6034800c81b3) (w 0x32035c06b0019 0x33c00640d581aa 0x36038800c819f 0x19a2038c67f164d)) (q (w 0x120408240dd842e 0x416342856481c3 0x2ed210bc4af0569 0x1b6c70142b58bf6) (w 0xab636d82ac889f 0x2e0a1eec29d07b9 0x16b20f5c9b503d6 0x1bea08ac57b022a))))) (q (q (q (q (w 0xc4c56244938622 0x4ec3d786fa8947 0x4ee16e85d70e82 0x14ec1af840b0db9) (w 0xb763d0881f139e 0x17e29e805f1385 0x2dec1ad82230075 0x290c268815b0892)) (q (w 0x1adc327865b1406 0xd6e12184670a4a 0x3cc19a825d05c5 0x97625988bc81e7) (w 0x2a617f80a90f45 0x122209ec57b0279 0x1c7c12443358bbe 0xc4c37e424982ba))) (q (q (w 0x26cc5c7435f8b02 0x120e38984828817 0x2fe2244c45d0d59 0x13c45e744a58b0a) (w 0x130e30586b08957 0x1aaa20dc41b08d1 0x312401d4469830e 0x1c7c3058b9d0c16)) (q (w 0x7ae29481ea89c3 0xea279c5290575 0x31d428044f588ba 0x14062978afe89ef) (w 0x1c7c12184670d6d 0x14f621785b08a2b 0x15661cf83870c91 0x2bea1e1c39f0785)))) (q (q (q (w 0xa4c10943138626 0x1b64629815e8427 0x158623384ef0d6e 0x28645086c30141) (w 0x15f40bd8d8d114d 0x1b0c45281290ad6 0x20b44d886d30d8a 0x2cb436088b512d6)) (q (w 0x24c14a8883113e 0xcfc44145658142 0x273c453896b04e2 0x2a1c44e883f0a46) (w 0x22a40bd8c4d14c6 0x22ac45287190ce6 0x1b0c36288b50db2 0x2cb405086c109d2))) (q (q (w 0x24c2b2889f115a 0x1c6427286d884e3 0x219c2748046867f 0x22ac2ff86011142) (w 0x9c613886c30e36 0xea2b2ce211105 0x44a1457782aa 0x15d41e0457980ce)) (q (w 0x1d343d786168783 0x1b43ce457b86be 0x161e33f862c8b03 0x136e26f84db0599) (w 0xd1e2948347174d 0x137e1148a6f0fb9 0x1c6418483950d6d 0x1b140af430988ce)))))))) (q (q (q (q (q (q (w 0x1c6427780170d86 0x111c655415f88ce 0x18c22ebc8290072 0xf7c34b86a303da) (w 0xf7e655843f07e2 0x10fe01c80350b35 0xd3c65385c707be 0x175c25480af0166)) (q (w 0x119c36083870716 0x1b0c0af84ef0db2 0xf2a1a7c7190d8a 0x119c1a7849f015e) (w 0x57c27787190db2 0x80c185825a815f 0xc243288bda84b7 0x32ac333869704b6))) (q (q (w 0x166c01a8135025e 0x1b1401081e3011e 0x2bc3b386c10d86 0x171c222856b0b92) (w 0x1b640af83cb0166 0x28cc38c846709de 0x154333825a8613 0x166c01a8b0b1956)) (q (w 0xe5202ac56b011e 0x2c9401c8b1302ca 0xe3c4cb80550016 0x5642e380250572) (w 0x1b1401083c70ace 0x119c00786c10d86 0x13bc38c815f0ece 0x12a202ac309015e)))) (q (q (q (w 0x15406180b31802 0x57c27787190db2 0xae202ac309015e 0xc2402a80290842) (w 0x22ba02ac71908ce 0x2be36180550762 0x18b4318844307e1 0x11942a987608167)) (q (w 0x1dc50a89a282bf 0x59614b802107fa 0x2ca10cc4ef0431 0x260c37540b38016) (w 0x96c64982fe84b7 0xa5e2b883be84b7 0xae656483a30a25 0x7217fc5030fc1))) (q (q (w 0x13a41be4309939e 0x31ac14d824309da 0x273c4b688ae8617 0x246407f8440869f) (w 0x273c16886db01be 0x161c01040df8f1a 0x2df42438b8501be 0x273c168824b0902)) (q (w 0x247206fc32d0f1a 0x9821becb1d0bfe 0x13b402b827b84f6 0x1a0c1b884990942) (w 0x1e34168862d0c62 0x6f41a78b2d0a3a 0x18d43cd830f1b12 0x92c4e78a4f12d6))))) (q (q (q (q (w 0x13a4276837c872b 0xf7413d437d8552 0xdf424e87ef00ae 0x3234423858f0e76) (w 0x95c362862d10f2 0xc3c19682d10496 0xd3c361878d0ad6 0x146431a8d89037a)) (q (w 0x283c05f8a4f0a3a 0x2cb41ca824b0596 0xc3c3cd89cf12d6 0x2242ce80ac84f7) (w 0xaa41ca84ff04f6 0x10345c986f504ae 0x1e343f58a0f01d6 0x6f41a78b2d01be))) (q (q (w 0x18d43cd830f1b12 0x92c4e78a4f12d6 0x172c17f88f8815b 0x1b0c05688fd0042) (w 0x6f41a78b2d01be 0x293c31a8d89141e 0x273c125896b061e 0x9fc42940ad8f36)) (q (w 0x359420f85bd153e 0x95c05c84db18d6 0x23c3c682d10db6 0x11c44808a9108e2) (w 0x136c54840df939e 0x247c300809f18d6 0x1f8404783ab01be 0x273c12585fb0b96)))) (q (q (q (w 0x2e1448d409f815a 0x273c168809f11fa 0x32204fc2330d86 0x7445740df805a) (w 0xc2c433401d939e 0x5e40c081bd913e 0xda20bcc09f015a 0x2b242248bfb03b6)) (q (w 0x9c01482b918e6 0xe3411781051a16 0x1284555849d09d2 0x2e2c0bc826500ae) (w 0x27c3c6824b0552 0x1b8428e8635003a 0x273c6068b2d05a2 0x273c16889af114e))) (q (q (w 0x159443340299152 0x2024433410584ae 0x1e3463585bd020a 0x227c014809f09ca) (w 0x1b0c0554029815a 0xa60f18029013f 0x140c23e816b14c9 0x4160f08d88815b)) (q (w 0x1e6c12580ad17ad 0x273c16886e1181a 0x283c06f81be815b 0x1f84064811b1b12) (w 0x1e6c125848500b6 0x2fdc16886e1181a 0x15e40e38529139e 0x1d243b9875d0f06)))))) (q (q (q (q (w 0x92c34e869b0e62 0x3d4606840d0f36 0x9944e782d10dc2 0x2cb4309878d05a2) (w 0x37e12589cf181a 0x37c02c8ac31b71 0x3d4606840d0fc2 0xb4413289cf0dc2)) (q (w 0x1cc202cc78d0496 0x3034206875d0d3a 0x37e4e782d10dc2 0x37c03382831161) (w 0xa402c8485008a 0x273c37080f5153e 0x1e3412582d104ca 0x227c1248d2280b3))) (q (q (w 0x19e12b8b431152 0x103429780ad0e89 0x30340f482d10dc2 0x224056c059139e) (w 0x16743c68261090a 0x10342ee87e103d2 0x273c16886e1181a 0x348c167824b00b2)) (q (w 0x1e344e782d10dc2 0x22c206fc0291162 0x26c459540f58052 0x5f40e3881d0192) (w 0x2243b9878316b6 0xa0c02e87310e92 0x7a43cd878d0496 0xb44370840d00b2)))) (q (q (w 0x11402ec9cf181a 0x1d743c187e10af2 0xb3c39887490bba 0x92c2408d2304c2) (w 0x1640f4879b0f1a 0x3d416886e1081a 0x3034596861309fe 0x19c402e4045939e)) (q (w 0x1e3416888530506 0x14cc2d1885882f3 0x184c02285e702f2 0x303402c89b5165a) (w 0x273c16880df0dc2 0x22c4ff01ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1144037462735388731),(3,981874339568910491),(4,981891933634003099),(6,959373385405841557),(7,16980582641),(8,990910129817329860),(13,9445872508951267573973),(14,1878132994397921333),(16,136904634491092),(17,3925083617560566466637789995727550024626962457),(20,1878137942200246325),(23,13503521126143666995231),(24,12544200351321898524740),(25,222656339492894),(30,13020446739),(31,12618144956902162472982),(34,126038597053346346984497205),(35,1153058408301600937),(39,106663500767381),(40,106663500800149),(41,905329640121639065),(42,9187564039926101573800),(44,1878069768050090020),(46,567612092054159256582212070208952024113170),(47,309521583074398219282258567193),(51,72844790939517753171058741),(52,873797844385079445),(53,959373384130699413),(54,873797844385112213),(55,959373384130732181),(56,1085496718316355740),(61,810737553594581141),(62,1720514708518682718),(63,72846303955395498699202713),(64,14631485523),(65,4543804502870746586786549281783956),(67,118209580417076),(68,29017651170518961221894172),(69,465523227511554482182720107717172968800280),(70,968380583385440407),(71,119861130461267),(72,117660831645847),(73,2039976),(74,117658684211351),(76,7646782895130054648341784274051136),(79,2040048),(80,2040008),(81,84628054283738580041015304),(82,1008928926440472727),(83,61662338058802992224895112),(84,1153060608600088757),(85,1966310),(86,1878069770197622837),(87,1121520015763833000),(88,977384485380456601),(89,8707921668563799457955),(90,77380144826425672142758046),(92,1135030266031145053),(93,106389051217826065684865049),(94,65289890294403826093072520),(96,83419239239165634297397269),(97,77380440019376194557911200),(103,873801142919995547),(104,986394981894955163),(106,873801142920011931),(108,986394983572717723),(109,1531277205727518793),(110,1157557611157397679),(111,15385597950961197211701),(112,1121519462718840917),(119,15495828025202067570717),(120,616563661100745935929900343489),(121,32946032764349315794870293),(122,1878069772143779893),(124,855786744947400861),(127,1121528813467279513),(130,6369414465592881451719680963493925),(137,114855775120615281863065665),(138,115465402853035462873514015),(139,38387453542908282603651134),(142,145690391314460),(143,103366625961301253300936735),(146,68010268698602297355395223),(148,1720503715952058462),(149,932356736383549611),(150,1085498917742534847),(156,123158724927584),(157,63478344428853673424253514697448718366),(158,106390158035979637336055839),(160,959378883769442473),(161,106389051217824416216391709),(163,4612172439626495467540),(165,616566986126437288467179774121),(168,96722330575308750972977279),(171,1720480623255085166),(175,5192893613643810487965164768559256),(176,633893008114343298656281952408),(177,8265114239652265730206),(178,9187514497031665524889),(182,9298113881829974696000),(183,572019282264277054),(184,7139962842307603423298379156488278),(186,15436439719),(189,15034138719),(191,4612231013362437890104),(201,1085494517078212766),(209,69520651088250305569431705),(214,9371999958216127406176),(215,846779545894019226),(216,534850852614991881575043637396),(219,8744797139563191902377),(222,9187564033326547730472),(224,32341496085582304036364314),(227,6369414459848786694579663816376346),(228,1135019818925662388),(233,8523323606392395554974),(234,71032915225967506482290846),(240,1342130966160039973),(242,792374714829109685930913316909),(243,37782916783066031587999818),(245,15385147557460872699928),(257,139650863153215),(259,6491123774564741343056225133461536),(262,67103500542409781271888052),(265,4543794605697329718690700487499912),(266,1085498367852109997),(267,4685909891720541683774),(268,1121520015763841205),(269,7600927858111322349730),(270,9187491972986214858945),(271,122608902586519),(274,8855401009271846862937),(276,12617996333166656921670),(277,8892159402078050238600),(278,1720514709994455131),(279,13624737989),(283,138551351525437),(291,8633932013241286017178),(292,8892344059559786389657),(298,114857251076368393546211388),(301,1153060608600088763),(302,7896044199604805869626),(305,1387139475112747028),(309,1966311),(312,1121528814071619709),(314,6936804533563641110676),(316,990910679573160136),(320,127242910916704578211946521),(322,12027736557651680100423),(324,92369178271801),(327,959372836119945369),(331,106389051204313617334280223),(334,1121528811856863385),(335,9371810783939551150250),(336,4686036005155095937084),(337,74961259993876903796998308),(342,940902137525071708801393852509),(346,115759333264102050484641877),(348,8265132257350786859210),(349,28413151358217949832331284),(353,586854610503392961493514297438),(356,6973441285741746045020),(358,123159530414173),(359,11363613216609780801565),(362,1711436584387567645),(363,11363487114170745593876),(366,4612231001816760426552),(369,32946032777861764011687964),(371,103366643802266),(372,112163139592379),(373,66801121355909952204644488),(379,112163139592373),(380,1153054010590732464),(382,1139511872942481556),(386,4686036005156035502171),(387,1080987070233444447),(388,1878069771674017845),(393,1720444883153985567),(394,3542126168214151061528),(396,37781736051816680747548702),(397,8458220421365709051710911130804306),(399,963869282814124084),(400,10441334571815429300290),(401,9371810782835945480253),(402,139650863194298),(403,9445872488058130366619),(407,38388007003771790749769793),(408,76473450412163558012264601),(410,762600988545306953025147281458),(415,1121528813467639992),(416,139651869827258),(417,9334921801040624099485),(418,102763159216209064656003092),(419,250477898413390877126291932958977528840214),(421,76472712510875412037148821),(424,14094370921041806483550),(425,7969952818176741179548),(426,314466089898014509988858830907),(428,927847638929727662),(429,633901773564549390001686151337),(430,9335137998564702724284),(431,1720444882751332383),(432,12617996333166656790595),(434,1966248),(436,1071985917353828522),(437,128657222557782),(438,126),(440,119860593516741),(443,14363033683),(444,96717644530288698296041497),(447,210015244501039),(450,15237582628563058335823),(452,990910679573176515),(456,113647513554938936351834165),(459,4686036004055584063548),(461,1153060607929000124),(462,8458710629299623772347559611744277),(465,1008928926440472734),(467,869298094726267039),(468,1040424983753687203),(470,8523328119890110873736),(476,76473450488745644479127733),(477,130303403532450),(480,864744461145137216),(481,7969961830874359603395),(482,68010268680586249377489056),(487,9371810764144247578657),(488,102762052371028396944760900),(505,128656686538949),(509,1761400),(512,1071983718196175017),(514,12986944728738331992096),(517,1697926884614660158),(519,5050889509319422138379444520599721),(523,1117015867118518361),(525,1008927826593300680),(526,1117019715409215577),(533,1139534415078301844),(534,58492846981491014125376546817803092000),(535,33852911673072115048087580),(536,3763473600595984924690),(539,520008287764393781459795698734764506284098),(540,12618072894360322195535),(541,123159329726664),(542,105564391546944),(543,1144036915530088623),(549,1139534415078531225),(551,114856586948539145317204093),(552,14093884479500391555131),(553,109964048670784),(555,1139543212648046780),(557,68010047306115776165101704),(560,1638521),(564,72844901903755708244213923),(565,1693459023209111640),(566,5192920838652308857113610638590108),(569,72846562218810382696652936),(570,15436677241),(572,72846082535912671599263897),(575,15906611389),(577,1139543212648308949),(580,9445818464107209810121),(584,56498437072915586417976205945428394004),(585,1720444884026400815),(593,1720444882482896927),(594,115465033918149040544563231),(595,1013428677709832349),(597,72846082657517008967696537),(600,17114398841),(606,1117010368755073113),(607,8523368656685273522371),(609,8892393620047616409758),(611,779215655409049736),(614,1008922878186299481),(615,1117015866313211993),(616,72846082666534654589804701),(617,945855711513664509613915856992),(622,990910129817165977),(623,28413151358217949832331332),(624,8892393620048757399710),(633,309513422935809798527194284052),(634,1085482422651699358),(635,77379554490085664697450649),(640,1711436583984865309),(647,1085497264380436561),(650,8892393616748611903657),(656,1884281),(658,8892402623947866644649),(666,8892159405376853581960),(667,6678514083336373452936),(670,479136183784248836259495849087835562049564),(671,4612172441275964235802),(684,7933059328929743315097),(685,139104395993275),(688,42540346781867051244283645901013516440),(692,1139539913106489500),(697,9445818463005819019437),(699,1013423178809458849),(701,117582129842010983993188398),(703,1720444883556851791),(704,7158151941202839290006),(705,15237582610421116452943),(707,1085497268340842666),(710,15386336511610721812514),(714,1144037465621479638),(715,1144037465621446831),(716,37782916796577929981739082),(719,72846562340428466443952315),(720,4464553466985208807474),(722,12765570287955625025562),(723,102266125508775),(724,8892344070555641102472),(727,8117526769666905809044),(730,1157548814259364036),(731,22971730593165382785392658),(733,1040442578087477443),(735,7140250009032021575736528674111565),(737,42540326499454122751438858546780045464),(745,72846082657525256110481568),(749,14093884482799194873915),(754,242662847204281874212022796308),(769,12986944728738331992133),(770,959378882964062357),(772,16644964552),(773,132507192058014),(776,8301940162808614428822),(778,98966248038457),(780,136352328220729),(784,2878034374362090684444),(791,139651399532665),(795,1067474619869798548),(796,1022595298862900288690424864850),(798,255),(802,69822882466592219106410649),(803,990910129817362633),(814,1058449279075770522),(815,1071985916682657962),(818,64382716246792943017574548),(821,2089081),(822,9445818464107142848717),(823,1053937981793280162),(824,11363464596172608577555),(829,126458870571104),(836,1085496718316380336),(839,4612172457220829257748),(841,1035951067718426709),(842,1139510222869733529),(845,229253677752355),(846,208915598319661),(857,9445818463005819003055),(881,8744747601617900372123),(884,36573585103541738058252313),(899,1148557009375371445),(900,77378373754329416634458265),(915,213859441066002),(917,8744319707418108330040),(918,1153054011731828909),(919,218257487577106),(920,220457182003228),(922,544757999817130445397331189810),(923,38387859321730061505667097),(925,3547457),(926,6896237168381181342620529107042322),(927,7896161332229927804992),(928,213310356422684),(929,940872817863847750216039440414),(930,217708402933788),(932,222656205258780),(933,58035302341015380643528796),(934,213860246470686),(935,116561655308372),(936,217708537167902),(937,231453774987314),(939,72844901930781155104465056),(941,14646948997100780822546),(943,3350805),(944,633893310309008307953239031960),(945,210023767326782),(946,581899828622128851009372848280),(947,1153058408905482393),(948,11363640238757300838436),(949,3514649),(950,9335138000213634621628),(951,3219739),(958,3186987),(959,3219755),(960,13423149177),(963,1071986469458256035),(966,3416373),(967,3449141),(968,1121513418157105309),(973,3416379),(974,873787398487720084),(975,77380144799411771899814089),(976,1693419986183954488),(978,2877980340513350729758),(980,3800452668132514504777),(983,1751970081485447198),(984,36573252940546272940818452),(985,3383643),(986,3514715),(987,3252549),(988,3187015),(989,3252551),(991,3187019),(992,3219787),(995,3416411),(1002,3449173),(1004,2039910),(1005,3383639),(1007,3449175),(1008,229254751731762),(1010,1071985918628978861),(1020,3514721),(1022,3416421),(1023,3449189),(1024,3449191),(1025,3416427),(1026,3481963),(1031,8892344063958369771673),(1032,1117015867252736089),(1035,118761551593629),(1037,116559507824724),(1040,1720507014755377246),(1045,1720480623255085150),(1047,4612231013361833705528),(1048,1035950524204638402),(1053,3137917),(1060,8264952076525810425908),(1084,1720444882952659003),(1119,14130485216627722174490),(1122,213860850753570),(1168,128657827389637),(1170,1693419986855043128),(1182,1080992568865448047),(1192,112161730027669),(1193,1117015867253227609),(1194,16644964582),(1196,864794493554991161),(1197,117661166936153),(1198,1117015867253129305),(1199,92367097438265),(1200,105564391546937),(1201,136352327213109),(1203,215509513912350),(1204,31133049908326391303356434),(1205,1711436585125814325),(1207,869299194237984922),(1208,139104127639708),(1209,2761035),(1210,139101912670389),(1211,2804202360970796040210),(1212,136352327589952),(1214,208915598762044),(1215,1148557008972775612),(1222,2089200),(1227,138554371817629),(1230,1630371791967707210),(1232,12080971828),(1236,179775386009630),(1240,3383679),(1242,3416405),(1246,210564597612600),(1247,139101912703165),(1250,8892199939422498898056),(1252,77380144655277889508679840),(1253,1720444883154198590),(1255,3416445),(1256,3121529),(1257,139104395894977),(1266,3136257265096450080786),(1267,210015244378174),(1268,1144036913785069742),(1269,4685936913868196036687),(1270,18611017479185178991377928238252908562),(1271,3449209),(1272,990910679573176521),(1273,1013428677710029001),(1274,9335137974922652352688),(1275,210015244394575),(1276,115465402853035462873514063),(1277,113262516822174),(1279,1720444883154165822),(1281,139104396091548),(1282,9445872508949925273776),(1285,1139540462862295221),(1288,869297544769216676),(1291,139653412798585),(1293,9335034398176925941915),(1294,4686036005156035461182),(1308,1153060607593291933),(1310,12618036870511374032969),(1311,9445818460257039810735),(1312,121510263562434),(1314,1139543212782493909),(1316,14228742341),(1317,33854018603831621241389086),(1319,1711436584052072501),(1321,14020579443897663463516),(1324,1693419986250801177),(1325,1139543212849717450),(1326,11363739320698083385380),(1327,2892123),(1328,213860716535842),(1329,1720444884026662999),(1332,210019539738718),(1341,1693419986049572889),(1342,14130620340011451170884),(1354,11363487115820214427668),(1355,1720444884026400827),(1356,9445602263833278414911),(1360,2877899257575834312722),(1366,12483723315),(1367,7084401006900703273116),(1371,8633941019887496151101),(1374,38387859321729511347200025),(1375,139103322218668),(1376,139103053717676),(1383,1720480619295522875),(1384,8892402623947866644656),(1388,123156108107928),(1391,1711436585126076507),(1400,1153054011731583152),(1403,12618144953603694714950),(1406,139104395993269),(1409,1062978720179380399),(1411,132507057873052),(1412,614082339416987718616015650866),(1413,122608164495519),(1417,1153054010724966576),(1419,41210956487186993291531205094705529025),(1426,1058468521871622306),(1427,1085498367852232860),(1428,8892402629444485013660),(1430,15704498285),(1432,72846562344929316084162736),(1435,1071985916682657955),(1436,4464553466435654320178),(1437,115461271246303540729077822),(1439,1144037465285902431),(1441,98967321780281),(1442,856711333598510710317392740415),(1443,1139543212782264509),(1444,7748737179928536761279703933476946),(1445,102265856663610),(1446,11363640236558076231700),(1449,12544200349672429731917),(1450,117659019452502),(1451,1121528812863496376),(1452,12544222867670566584397),(1454,4685914397519326462002),(1456,22971951954095916701679640),(1460,1720444884228071486),(1461,96718677547956825762471984),(1463,23576193511979896627486738),(1464,15436415097),(1465,520014602124716410713876761506771750051868),(1467,14020088499304699273269),(1468,1693419986854805529),(1469,9445737374571684036767),(1472,1878059874593038386),(1473,12544348970109601751060),(1474,1711436583985127484),(1475,99516809379901),(1479,1720444882751512638),(1480,69787045954238449462639976368631619628),(1483,8892402629995650212009),(1484,98966449619093),(1485,130857723322443),(1489,1376377),(1490,14647093112288856678418),(1492,11364045560524539576340),(1497,14093884491596361850967),(1500,9187325324954648723604),(1504,1153060608667197621),(1506,1139543212715417813),(1509,1720444884026613847),(1510,130305551278274),(1511,72846082657525255842046112),(1512,8892393622246639657129),(1513,57491017589530227767376192838092308498),(1518,1067465274222354596),(1519,112162871140533),(1522,1139515171880214698),(1523,9445818464107209695401),(1525,69521204585165703364550792),(1526,8523188488507969790088),(1527,990910679572979865),(1529,14093884491596361637947),(1530,1711436585125814331),(1531,1711436583582212125),(1533,837759151493054619),(1534,1153060609002922204),(1535,6789212563826609037448),(1539,959370086870974617),(1540,1071986469458370723),(1541,11476992165),(1542,1711436585125765173),(1543,959366237774971033),(1544,106390158162085375443140688),(1548,7416419876731041923225),(1564,4612172461069388365874),(1565,37782916801083178608140338),(1569,68623971425746554798507030023783464990),(1570,4686035996358868475963),(1571,4686036004055584088123),(1573,8523224523902394065032),(1575,864788446912536744),(1576,873787398823288983),(1580,109963243364404),(1582,136355549446196),(1583,8892402629996791210153),(1586,120960977461407),(1587,1711436585126027349),(1588,72846525401904322818277536),(1589,1121528812863496361),(1594,123709890928812),(1595,8302025742198999892116),(1598,1139541563380416668),(1599,1711436585058967637),(1602,11363487116369768685587),(1603,103915929772194),(1604,121510733455532),(1605,1085494517682479270),(1606,132507192090782),(1608,945824577541351404649922805790),(1610,117661166936150),(1611,139101912670395),(1617,105563317805113),(1619,1013427025690697876),(1620,1878069771338784859),(1622,96718677547956825762471968),(1624,12618117935304666701894),(1639,102265185853589),(1645,139654083887225),(1647,113811936993429),(1648,846776247090618516),(1650,11584848046354197815322),(1652,918840439003709588),(1653,954873080286224471),(1657,918837140468826260),(1659,918840439003750548),(1661,1117010369560379481),(1667,8633941019887630368831),(1668,864793395117137981),(1670,122608030015637),(1673,72846082657525255842046111),(1674,131407344656581),(1675,1966183),(1677,138553901154425),(1683,9298194964216057405525),(1684,1966201),(1685,2031856),(1686,74960485181075215703277716),(1687,9298167937128117018710),(1688,103371643980096309258018898),(1692,8265105217605241397306),(1694,990910679572783257),(1698,115461049885357062149365854),(1699,1013430876733087897),(1700,7379562422875380580415),(1705,116558635663509),(1710,842268249215500451),(1711,986392784549527711),(1716,1720503709039648862),(1723,8633923006041897058458),(1724,614085967448978315447620894901),(1725,1085497268340744399),(1730,14094393464882962882622),(1731,8744815148463807750298),(1735,105563922063512),(1738,208915598417965),(1739,14315177848892333588552),(1740,940872817863784683876928446523),(1741,1139540462862434485),(1742,72846488485888830205403332),(1743,8892389109851255054537),(1746,1153060607593382069),(1747,8892389092256921264297),(1753,77379554359467530467483801),(1755,72846082535912671397879968),(1757,208915598368813),(1759,208915598680141),(1760,72846082585455016682102953),(1761,115459500160689885913268276),(1763,963872586918969395),(1764,96718529974004236287385648),(1765,11585253371970129977397),(1769,1860040527677186101),(1772,990909029500231833),(1774,10182981076687983411221),(1779,8301940156211544694937),(1781,126945918981154590035501109),(1784,8855500134100294574284),(1787,114855848934646710711058518),(1794,1085496717511090332),(1795,58337681405931763935813792),(1803,99517682000020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440245 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c338897d00b9 0x2e4240878d10ae 0x273c16886db0dc2 0x37c07a8045015a) (w 0xb408d8104808b 0x25f40e3804d0192 0x1cc43b9879b0496 0x1b8420687490f06)) (q (w 0x273c60681e905a2 0xc5c064402d80b2 0x40b582b1056e 0x17743f080ad005a) (w 0x1e6c12587310ee6 0x1b84206805903d2 0x64e78c0d05a2 0xb3c159830d00cd))) (q (q (w 0x74000853901d6 0x273c168824b0dc2 0x76196879b0f1a 0x1c7c0ae830d08d9) (w 0xb3c49682b304ee 0xaa4071853901d6 0xb4436d824b04ae 0xc244a2879b0f1a)) (q (w 0x12146ee402d8052 0x177414582610fc2 0xcb43c6824b0302 0x1cc43cb875d012e) (w 0x7a4022801d005a 0x303416886e1081a 0xb3a00ec059139e 0x1b843c6800112c6)))) (q (q (q (w 0x273c1688029003a 0x2f3a000c63d116a 0xdd424d401d89c6 0xac63a89f0805b) (w 0x13627189f2808b 0x16b202cc1d10581 0x26fc22b405d885a 0x1cb41088411048a)) (q (w 0x18b431586af0d5a 0x1262033c67f0c9e 0x62c65340ad870e 0xaa05cc077181e) (w 0x37e15f80c9819e 0xd6a075c2991831 0x1c2207ac515168e 0x4cc09884f7047a))) (q (q (w 0xa640ae8611017a 0x90c0754105802a 0x5e62a985d281d7 0x2d4a009c11d0025) (w 0x15f4279411d8a76 0x228c4538061096a 0x321a0c0c8a51096 0xd340dc81bb032a)) (q (w 0x71e0bd86f8837f 0xaa0f1c035053d 0x74406a80cb07ca 0xc7c44741e983b2) (w 0x239c26488f68423 0x3443ce423399d6 0x228c25988a4847b 0x95e3418b36848b))))) (q (q (q (q (w 0x2dc2132cb7b0b8d 0x574255427b8d92 0x183c029886684ff 0x31d43028c768507) (w 0xade30688f28517 0x1d9a156c2ad0db9 0x1ea43ec42cb8e32 0x229c2be88a30a52)) (q (w 0x1b0445a86c30042 0x2dca167c6c5114a 0x16b43d282811066 0xdfc3fa80850176) (w 0xad418d83470dfa 0x22a407089eb0b96 0xa7410c82911096 0x14a404787d9065a))) (q (q (w 0x2294453857d1146 0x1b0445a86c30042 0x21616788a10d8a 0x137c3ee837b0739) (w 0x2f2c2f682bb0452 0x15205dc57d0a52 0xad418d88a9052a 0x23c45280bb107e)) (q (w 0x228445188a70a52 0x22d43618021059e 0x172c04286c50d82 0xb2c42540558fb2) (w 0x15425784b51152 0x15636288a51146 0x21607f829d015d 0x12bc25a88a91096)))) (q (q (q (w 0x87431a8560811f 0x60403083930d1e 0x1c6423380851096 0x228c0478021114e) (w 0xad405d40af914a 0x220c04780af1152 0x229c45187d900aa 0x8416788a1114a)) (q (w 0x1b1436088b50d86 0x1f62010c7d91a2e 0xa5404940558bf6 0x1544578021067e) (w 0x1ab434180f0811f 0x119c042856104e2 0x8436286c30142 0x21602a88af0e32))) (q (q (w 0x2c21f8b0b03b5 0x2f343b2859b06d2 0x1724061845f0d42 0x1d4083810118d2) (w 0x194c2ab8817093a 0x1b043628271160e 0x22bc38c802109ca 0x216042808f00aa)) (q (w 0x227410a825701bd 0x1b841868d99058a 0x192c41f883713fe 0x141c0f387c70f6a) (w 0x22941e683eb07c2 0x109c36088b502f6 0x15445782710d06 0x148c36280810042)))))) (q (q (q (q (q (w 0x23e04288a9114e 0xabc025811b16dd 0x1ecc4ff837f0a12 0x1b7461c882d1362) (w 0x2c9c31580e30c6a 0x229c0408523011e 0x22a4362817b114a 0x172c36088b5010a)) (q (w 0x9c434184270fb2 0x23e0108055115e 0x2c94274800b1799 0x254406986e30942) (w 0x19442a685190a26 0x35ec70287e507da 0x22bc1388683011e 0x12047c02100aa))) (q (q (w 0x311c44f814b0f22 0x15445780210d86 0x22d404286c502f6 0x34c16140938d82) (w 0xae43118093113a 0x5ec31a8b070a9a 0x1b0445a80850d8a 0x8402a88af04e2)) (q (w 0x1bc11e40a1811e 0x2be2cf81d9014a 0x76c06885970a2d 0x8ba05dc54d004a) (w 0x30e250849d09d2 0x1d4c0cf8deb0379 0x1e44418aad000a 0x5a40b988c50186)))) (q (q (q (w 0x192c32687410176 0x1534057889d0126 0x21436288a501c6 0x1f642e586c1116a) (w 0x18ac1f7862d011e 0x15445782710142 0x1eb40a840938042 0x220c00280290296)) (q (w 0x227445a800d00d6 0x140a5874a8053 0xa406182730a3a 0x7bc0f881d1113a) (w 0xfbc049802b0f0e 0x1b0c316862b07ce 0x22d404286c502f6 0x15445782710d82))) (q (q (w 0x220a014c0a10042 0x8dc0008b570522 0x1b8416282c1113a 0x273c36d851d0a22) (w 0x17fc45084e9107e 0x22a436088b514c6 0x229433387d9010a 0x9c401486290d8a)) (q (w 0x24e0108055115e 0x6f40a284050a79 0x66c2f7819f0732 0x62425d81770322) (w 0x1e40b2802b1096 0x36ec16a8883001a 0x172c0bd86c30002 0x1fe441f89cf0d0a))))) (q (q (q (q (w 0x17fc4508d9f108a 0x22d453188411002 0x1f6404288a90d82 0xfbc36288a50cce) (w 0x22bc13880290c52 0x8404980c300aa 0x2bc6af889c815f 0x3234314809318ca)) (q (w 0xa402a88af04e2 0xa4400240938042 0x227438d804716ae 0x322437081d1046e) (w 0x24c15c86310a3a 0x273c2ff88a109d2 0xa43338a63107e 0x1b1445287d90142))) (q (q (w 0x22d404288a90db6 0x15445782710d82 0xb22014c08f0042 0xa44593826d0cce) (w 0x22d40028c0b0f22 0x13a420740478d82 0x31ac14d82430d0a 0x2c1c31840938296)) (q (w 0x24c00280470f22 0x5ec3618c45113e 0x9c436088b50d8a 0x148c0108055115e) (w 0x2144548029114e 0x4b407c8c8c808f 0x24e3188633160e 0x42c08384e90939)))) (q (q (q (w 0x1ecc51e8b491142 0x20cc41687df1362 0x22d401088a50fb2 0x148c36280810d82) (w 0x2144548029114e 0x220c03c8bb88143 0xafc10d889f05b2 0x32c05086e1058a)) (q (w 0x22a401488a70a46 0xec0ec81d1010a 0x11c44e809303ae 0x8402a88af04e2) (w 0x3a42db40a1811e 0x2b7c284864d0096 0x20fc3a989cf0f8e 0xfe453182a11082))) (q (q (w 0x284593802b0cce 0x7440eb803b021e 0x2294023889d0126 0x9c436088b502f6) (w 0x172c0108055115e 0x1b14040808f0fb2 0x22a401488a70a46 0x205c1a94047810a)) (q (w 0x199c274889d042a 0x298c37088a10556 0x20fc41b8a3d13fe 0x1f1c3da87df0ea6) (w 0xf341b885070fd2 0x229c0408523008e 0x9c42e5808f0052 0x22bc04288a902f6))))))) (q (q (q (q (q (q (w 0x1b0445a802100aa 0x8636288a50fb2 0x27a014c38b0849 0x3e01088b3001e) (w 0x234a010c139124d 0x2f72023c8d70782 0x2d0c458404b83fa 0x190c320874080ab)) (q (w 0x21659686dc8103 0x1e02047c0f70111 0x2f7c17340938a6e 0x28603a810c813f) (w 0x259a057cdc31135 0xe2c6ce40bb8f82 0x2b02061c55d0cb2 0x25c2065c6f10402))) (q (q (w 0x127206fc6e51a7a 0xa4c13a40e1801a 0x3a664b86f081c7 0x34c2078c4d90785) (w 0x1efc3a040f98976 0x2ee05d83da81ff 0x3e469884b710a1 0x42e32d835c81f3)) (q (w 0x2da086c3b906b9 0xbf205bc15318a2 0xd41d141098212 0x11741e440358072) (w 0xbac109411b874a 0x22a2096c0150526 0x18b209cc8a50972 0x52e0ce81750d0a)))) (q (q (q (w 0x2ca0a8c2990361 0x1574560854b039e 0x325c50d81ae8167 0x5962ae8ac10a96) (w 0x4e20b4c6070449 0x545f641818736 0x7f44aa819186ca 0x5a4330806b03f2)) (q (w 0x4e40c087130d9a 0x5a20cdc3870842 0x1c4c0cd897100ea 0x12b424c81390302) (w 0x1bc20b4c1390aaa 0x18220c0c1390aaa 0x5a425e80751406 0x5420b4c6cd0302))) (q (q (w 0x18c4bb415180ea 0x1dfc4b3405b80b6 0x27dc3a68d9680c7 0x66e3d787408303) (w 0x6761af837f12cd 0x14ac24680e70a11 0x20fc3e388410faa 0x35606a82be8363)) (q (w 0x31a0dec10102cd 0x36ca073c04101ce 0x26c408a41e78486 0x45641287f9103a) (w 0x7c61e985270a0d 0x49c0ad89fb014d 0x1c7c6e082f71392 0xb8a053c45f08ca))))) (q (q (q (q (w 0x1b743708b73080e 0x20cc42080ef0b56 0x17f445840ef8fee 0x22c2100c8ab001e) (w 0x34aa109c00f0c1a 0x49c3054219801e 0x90c1ab89c917ce 0x90c34481408437)) (q (w 0x4544fc87a4843b 0x2da114c8250ff2 0x19140ca803b00d6 0xaa11ec015036a) (w 0x126424e838b00de 0x496099812484af 0x832138c67f0d61 0x8362b58b3f1912))) (q (q (w 0x20742c182dd0c41 0x1044f642758d9e 0x68407682050222 0x339419c81e5066e) (w 0x1cec52e82610562 0x20fc423878f0f36 0xb1c125827d1082 0x3b612184788083)) (q (w 0x446275812d1bb1 0xbdc147412d80a6 0x5e60ae84e702f2 0xd5a0d0c38901c1) (w 0xd620f2c243051a 0x3fc1ec4281863a 0x18742ea83ff0866 0x4ac06440ff8c36)))) (q (q (q (w 0x7440f4803b07c2 0x11ec3f040c983ae 0x1abc2dc86b08257 0xa3e11c863503d3) (w 0x95a070c0ad01c1 0x1b2409c40ad815a 0x5962af816484af 0x1be2148c43b0d61)) (q (w 0x20744e789b10e86 0x7445604295903e 0x180c1c141d1857a 0xa7603b8ce08537) (w 0x4ae4b4824f0255 0x19943ce812302c5 0x2362ac806b011a 0x672091cac10159))) (q (q (w 0xb6446b41638afe 0xaae56f86df111e 0xabe468851f11ad 0x19ba031c0630389) (w 0x584379417382e6 0x2364007897882c3 0x32431541c58d92 0x2cb415540c98c5a)) (q (w 0xae600788b0856b 0xaee0078ca31161 0x127425084d91799 0xb0e1438b78857b) (w 0x13ea164c00f0d95 0x3c4a942cb801e 0xb460078912859f 0x1c8a171c00f09f9)))))) (q (q (q (q (q (w 0x3c15242eb801e 0xbf600784f8854b 0x237a17fc00f0e49 0x3c1534309801e) (w 0xc2e0078810854f 0x317218dc00f099d 0x3c4ae431d801e 0xa8e00782a2863f)) (q (w 0x33ea19cc00f1611 0x3c58b433f801e 0xd360078d78868f 0x10721a7c00f082d) (w 0x3c25e4353801e 0xd66007860886af 0x34b21adc00f0b85 0x3c02a435d801e))) (q (q (w 0x3e007861880ab 0x1b46748cf70319 0xe44424406d8056 0x229a1b4c6cf0bfa) (w 0x256c15c43718a36 0xdf639f830886eb 0x191a122c2450571 0x139c22d43838aba)) (q (w 0xe4627183c48713 0x122207ac71701e9 0x13ac0a843938d0e 0xb465aa82d082a3) (w 0x7c20f1c3a703c5 0x138c02241f188e2 0x6e389801a808b 0x57a02fc4cb00bd)))) (q (q (q (w 0x11c40d84027804e 0x6c636d825482bf 0x4120dfc349037d 0xa3410d410589d6) (w 0x9561f388a68437 0x229a1a4c3ef114d 0xfb445343958b22 0xe6e2a088a68733)) (q (w 0x229a1cec543114d 0x151c45343a78a8a 0xec62c488a68757 0x229a1dcc58b114d) (w 0x164c45343bf8b1e 0xf0e2a788a68783 0x229a1e2c3e3114d 0x35c45343c78a96))) (q (q (w 0x34e06988a681af 0x229a066c0cd114d 0x154445343d98a22 0xf7e2a688a687bb) (w 0x229a1f0c549114d 0x143445343e387d2 0x34606888a687cf 0x229a06cc0d9114d)) (q (w 0x144c45343e98a2e 0xfbe28c88a687db 0xfda1fec4ff0b29 0x13fc1f843f789fe) (w 0xfd627f83f487e3 0x22003c4ff000d 0x13fc2b1400989fe 0x101627f859a87ff))))) (q (q (q (q (w 0x322203c0b90259 0xc2c0b840c99812 0xcd635d833482e3 0x6a04cc5750131) (w 0xeac2e0440d89ce 0x2dc305440f82b2 0x7f40c286b100d6 0x119c25f823f047a)) (q (w 0x61640783a5002a 0x25411c818f0c89 0xe242e08133043e 0x61463a802b02b2) (w 0x5420383cb0716 0x1304233884f101e 0xc24256837d0272 0x257c15c409591a6))) (q (q (w 0x21e2fe8086831f 0xfa210fc4d90939 0x27c211ec247006a 0x3f4557424789d6) (w 0x34541f48d9b1662 0x3f64908413045e 0x24841f98cdf07d1 0xfb468683ee8713)) (q (w 0x1bac1e189be8823 0xe5401d44138dda 0xb9c0b943958782 0xf0c01541738582) (w 0x105e22a85aa8783 0xf020b9cd5302e5 0x82c03143c187ba 0x141c52f85ac80c7)))) (q (q (q (w 0x107618682488417 0x7b60f68235053d 0x8d622f83b90b89 0x107e06b83bf07d1) (w 0x2faa216c1550c15 0xaa219c3c9088e 0x1ab21cec39d0756 0x3641f4443b88ce)) (q (w 0x110639787cc887f 0x26a2221c281057d 0xdfc25284370872 0x111e23b84b91796) (w 0x68a224c0d307dd 0x90c01c845d0986 0x117403f820088af 0x1fa22dc01508e6))) (q (q (w 0x90c11081a30d0e 0x116c5ff40eb81d6 0x3ac13b80150486 0x3c02a82b90c2a) (w 0x228202ac2b91a52 0x15602a81a38426 0xe64109c3b907d9 0x116e1cc862a8443)) (q (w 0x117e0128075194d 0x6ea236c0cd07d1 0x6ee00a8bff03fa 0x16aa22fc45f0055) (w 0x2f9a239c6f90a1e 0x6fc70340eb81d6 0x4c41c8802b020a 0xaa05ec0bd0266)))))))) (q (q (q (q (q (q (q (w 0x18ac10a810584aa 0x1fc01b84568267 0x416082862a806f 0x116a0dfc56b07d9) (w 0xba406a43918d1a 0xd2412a82810076 0x2c0c604862b0732 0xba636480aa81ab)) (q (w 0x540ae80bd0c21 0x2f627581510d92 0xcac379841b0d65 0x54638a833d0682) (w 0x3620aec3490c55 0xcae069815d1652 0x128219ec2550c61 0xc9c1f4441b845e))) (q (q (w 0x1bac37781ff07da 0xc9c2b586fc864f 0x115e1e386f505fe 0x1b24183816f121d) (w 0x17e20b7c3cd1b0a 0xaf41da8b3b0332 0x344371803b0942 0xd2431180cd01f6)) (q (w 0x5bc2b486570732 0xf1c37883e907da 0x15a407d841a81a3 0x2da448740fb878e) (w 0x1b246c2416f860e 0xfa406880fb02de 0xf1c2b5857507da 0xe1c2dd40d19396)))) (q (q (q (w 0x34606886fc81f7 0x95449e86c902dd 0x1bec4ff856b07da 0x115c06889bf0dfa) (w 0x22f2068c9cb078e 0x1bc20b7cdc70566 0xac560849d020e 0x48408f41998cc2)) (q (w 0x2f042108da4823f 0x112c6ec82ff069a 0x25841844121878e 0x101c230418f831e) (w 0x38a159c2bb031e 0x1c1c1ac40e38602 0xace15982b8857b 0x16ba183c3c50019))) (q (q (w 0xb8c24e43098716 0xf3650182fe869b 0x63405844078dde 0x12845e6800b0d2a) (w 0xd72058c07717de 0x2b046d382a30696 0x193c05980a90dce 0x106e12a8410831b)) (q (w 0x112e18083030089 0xaa22bc2ff0ddd 0x2bf41ac41a18342 0xc2603b830888b7) (w 0x126403c84d70799 0x26f409444798942 0x6fa23dc4490ade 0x20744d88d451396))))) (q (q (q (q (w 0x285c23d82030d9e 0x280c11786c90cf6 0x1bbc37882ff08f2 0xae426e831b0566) (w 0x272c0d6815688f3 0x20744d8862f0406 0x23a20d6c31b0d9e 0x4341ac447b8c1a)) (q (w 0x196c058447988f2 0xbfc5018079069a 0x2c623c86f10dde 0xd364e58b8f1215) (w 0x2c223cc57d1041 0xf8c10940b188b6 0x341c5d988c68427 0xf8e2be8b8f10f2))) (q (q (w 0x243c4888bf31179 0x2ecc46e43e387c6 0xf8e1f188db11a6 0x2c223ec56f1a89) (w 0x193c1ac40b1857a 0xdca058c0b10de2 0x6d42fb85f30522 0x7b41a5800d0546)) (q (w 0x2914560855502ca 0xa461a6862e836b 0x1216367881d1362 0x245a243c31b0406) (w 0x3e2244c56d0ade 0x84244817108ee 0x207441287db0ff2 0x121a010c31b0d9e)))) (q (q (q (w 0xb8c00c849f036a 0x15541e3802106b2 0xacc15c80b10a3a 0x3e60c5835c8043) (w 0x3e4139417199e6 0x125c1c6800b01f3 0x2c42ae8ac10042 0x862b78a168017)) (q (w 0x6d406581750125 0x6456081ed0696 0x2c415c8359148a 0x32c36481ac8197) (w 0x2c42aa83c70016 0x5c2005c2b30572 0x32e2ae8ac102ca 0x3e6139818901f1))) (q (q (w 0x2e0588ac10016 0x2b04005849701f1 0x38c3c0400b8162 0xae400580e380ee) (w 0x2e15e80b11582 0x31f41f581cb0075 0x4da0b8cc8d164e 0x63404883250012)) (q (w 0x2a417f817102ce 0xf1c1fe8ac10abe 0x2cc00680098aaa 0x16b2048cac10cae) (w 0x844e58167879e 0x20944d887f91152 0x1b2410186cf103a 0x147415c82b3031a)))))) (q (q (q (q (q (w 0xc6c05482ff078e 0x2c400580910aaa 0x26c44e5862e8017 0x80c23d86cf103a) (w 0xf1c15c82b30196 0x2c400585550636 0x2c456082b901c6 0xe2424c400b857a)) (q (w 0x42c10c40218822 0x2460058079008a 0xfd2058c4071415 0x32e25f80fb08ba) (w 0x1bc2068c0d11169 0x22a410180d11406 0x20744d880790162 0x22d423c88a48163))) (q (q (w 0x3406582c881a3 0x12542ae800b02ca 0x20744d883c701a2 0x59a065c0910162) (w 0x22a41018489069a 0x2c428e83c70196 0x207441289b10ff2 0xae423580910616)) (q (w 0x2d12048c0910616 0x2c623b834d0afa 0x7340d781e3000d 0x24408682e8800f) (w 0x1bbc1e686f08197 0x11f4269892881a3 0x32c03c80d081c7 0x11741fa83728217)))) (q (q (q (w 0x594006839f01e2 0x3c624b83c70706 0x17f442d82c3124d 0x38c42089ef038a) (w 0xae407888b50d92 0x24408583c705d2 0x1272048c00b0196 0xfa2065c55509c6)) (q (w 0x115a071c3ef1242 0x17e416440f18196 0x9cc13782a7034a 0x1db424e84a1076a) (w 0x3c6005809101e2 0x2f2c37c856f1215 0x2c10f80f08217 0xd3445a40f18122))) (q (q (w 0x1b3c101881d1362 0x3c407c8ac0821b 0x376400540918122 0x2f9410140f18122) (w 0x26f41a64167861a 0x9ec09c8171916a 0x302c07883c702ce 0x1dc065829d180e)) (q (w 0x2c15c82b30122 0x244383898c8123 0x2c06582fe8123 0x1e4378864f0152) (w 0x242065c0910ad2 0x216a065c0cb12fe 0x17f446c89270e6e 0xae400486c9116a))))) (q (q (q (q (w 0x341e385550a3a 0x32c05486e50166 0x12fc05540098122 0x3400487071be2) (w 0x15542ae800b092a 0x32c05486e50166 0x32c56080f90122 0xbfc2c38b708013)) (q (w 0xae406585550dca 0x1dc1398c0b0152 0x2e004829d0122 0xa74005870706c9) (w 0x112c22d40098012 0x8424e400b8012 0x20744d882910043 0xc6c10182e30d9e))) (q (q (w 0x24436484748123 0xbc44ba855d0016 0x24615982b90012 0x27fc023837910a9) (w 0x1ba448b40b39056 0x22a405988e310c6 0x207441389b10e76 0x2441c1830b0d9e)) (q (w 0xb1415c82b30016 0x24178820312ea 0x24424183588123 0x241818301008a) (w 0xe545e8835c8167 0x4bc20c82e317f6 0xfb41f784a1093a 0x157418182550822)))) (q (q (q (w 0x244ba865505e2 0x2cc04880a905fe 0x26c44e588a88197 0xc6c101846b103a) (w 0xbc415c80cb116a 0x952065c0b30012 0xe0c061830b021a 0x2a405982ff0196)) (q (w 0xbc415c82b30122 0x24631e800912ea 0x1574010841b0939 0x20744d8807c8167) (w 0x3f41f6856b0d9e 0x48405984a10cb2 0xc7c03b82f10566 0xc2415c84dd0016))) (q (q (w 0x244ba855d0122 0x2c18f82b3090a 0x24418482b909ba 0xbc410189750aba) (w 0x3234315407d8012 0x9541f683ef025e 0xbfc0b886550aba 0xacc101807d0152)) (q (w 0x1374005831f05e2 0x157404883090572 0x2302005c00912ea 0x2a03ec931061e) (w 0x15740488309057a 0x2292004c00912ea 0x15ac193800b971e 0x20744d888b50dfa))))))) (q (q (q (q (q (q (w 0x80c00480550d9e 0x135c00d409186ae 0x6c04882b88037 0x15541ac87130ab6) (w 0x2465cc80e28037 0x15a432e80250245 0xbcc03d8122804b 0x12745cc8025020e)) (q (w 0x1724080849c804b 0x86438984670ec2 0x6e2aa801b09c6 0x6a054c27907d9) (w 0x4a2059c359081a 0x26c40e983f3037e 0xa7c003881d0072 0x7cc03586cf03c6))) (q (q (w 0xe1c378816903fa 0x126403a8c970332 0x1542aa842b048e 0x24059801b09ce) (w 0x15c5d48168800f 0x1e3c4f786cf093a 0x2ab401083e31082 0x1542aa831d000e)) (q (w 0x1e00d84e70012 0x96c12380df01d1 0x2abc0c880aa8073 0xe1c2b481fb00d6) (w 0x91c24c80750056 0x139c2aa80090856 0x139c2aa80070072 0xae466d80b30036)))) (q (q (q (w 0x280c5e2400785d2 0x1c4c23385c902b2 0x6c27380b3000e 0x1e15c866b0aaa) (w 0x225442e822514b1 0x15f4057401b8c0e 0x14140b74039911a 0xdac163830f1ba6)) (q (w 0x1ae2be88d3117a 0x3232057c1950bf1 0xfbc059c32b01ae 0xf9431540c384aa) (w 0x1f603e88d68197 0x83206fc6c90251 0x3441798c970716 0x242b583e901a6))) (q (q (w 0x30c64b40e3878e 0x96c17f864f0de2 0x34c15f40e9878e 0x8f2078c3c701a2) (w 0x91c2508b9900f6 0x3c464b82f50716 0x1ee07483c70012 0x127464b807501a1)) (q (w 0x1ea03ac4eb048e 0x1b3c40e89b114d2 0x24007813901c6 0x127203dc0070346) (w 0x1ec26c80110122 0x241e380e900ea 0x2f4a03dc1a3000e 0x172c095409187ae))))) (q (q (q (q (w 0x111c001809081c7 0x2466b488ad08ee 0xbfc34c80e30cf9 0x202c048861304b6) (w 0x47c34d85830066 0x220c452847715ee 0x1f1c15481a3075e 0x83c37b87db103e)) (q (w 0x20744d8834d0216 0x2400781390d9e 0xd9c5e94033800e 0xcc45440038006) (w 0x19ea019c07b000e 0x1c01980918d92 0x74403a802481d3 0x244e5830d01be))) (q (q (w 0xe0c64b84d9000e 0x3a42b781a30066 0x594046402580f6 0x2dc41b484d900ea) (w 0x24003800f0346 0x9442089ef0d92 0x9645a82b90066 0x34e41f4830f1b95)) (q (w 0xce2b58211008e 0x20aa023c34901f5 0x26c43cd83c70066 0x1b3c40f8025103a) (w 0x24003800f0272 0xc07184468067 0x32c423b84390d36 0x1f1c43c835f117a)))) (q (q (q (w 0xa12001c20f0dee 0x1f843a885cb0f76 0xc5c65884770872 0xc45b88d30496) (w 0xd34085807d041e 0x26c43ed80330072 0x4e4367881f103a 0x3c01281a3075e)) (q (w 0x2b3a001c009000e 0xb14333889d117e 0x344556820318fa 0x1444a880cd039e) (w 0x1c1f480bf199e 0x9401083830012 0x441c384d9093a 0x460d18003078e))) (q (q (w 0x230a010c56b1055 0x2a54019c5fd0d92 0x3c02b8025010e 0x1b2446c40398012) (w 0x1e3c01c80518bfa 0x127401280211082 0x68c00184d9078e 0x15bc04840118022)) (q (w 0x9400180111056 0x2e040f04021800e 0x3043ac877d0e4e 0xac40b580c5040a) (w 0x29746728dc904c2 0xcc125830f058e 0x27bc3cd873b0586 0x210441f88470f1e)))))) (q (q (q (q (q (w 0x3c24080910042 0x940018011010e 0xc0288009000e 0xe31e88b50572) (w 0x2292003c9710209 0xe041e840098946 0xefc01d401188e2 0x9620587a08043)) (q (w 0x862019cafd0431 0xe9c19340398ab6 0x1ae035888280a3 0x1ac2b5871300a1) (w 0xe44d882191056 0x1b3c40e881f0f36 0xcc00180550466 0x29042e440518c5e))) (q (q (w 0x203c0a983cb0742 0x119c256833f002a 0x17141df80b480eb 0x1bac5018103046a) (w 0x1ee38983a70dde 0x1e6c4d8806b1055 0xe3a035c81f103a 0xf2c1d086ad0cb2)) (q (w 0x1d400a880f0c16 0x119c38984ad067e 0x1b3c035807a80eb 0x154233800300ea) (w 0xe402882190066 0x2684020833880f7 0x17242b584f11056 0xb1450181030b8a)))) (q (q (q (w 0x1a6400186ef0dd6 0xe9c55684670e26 0x2d742e688fe8083 0x10403582d10f42) (w 0xe41018aad00f6 0x227c02a80510432 0x2292019c0030066 0xcc29040418afa)) (q (w 0x19b464b4033916a 0x1c4c10a8abf0de6 0x2272028c67f0c9e 0x82419b8883058e) (w 0x227c02a80091496 0x26c439d815713ce 0x19a004c81d104e 0x1c4c367823300ea))) (q (q (w 0x19c004836c80cf 0xc2f580510406 0x2bf402a86130d32 0x1ab2028c2190066) (w 0x8cc23380150866 0x1b3c5b884ad067e 0x1c4c1d38bfc80cf 0x80c40e89b10016)) (q (w 0x19c01c88b50432 0x193c389800300a2 0x8640198afd00aa 0xce15c85210d92) (w 0x184642873d0f61 0x14617886ec8073 0x5ea033c0331151 0x1ae29086c90066))))) (q (q (q (q (w 0x228a03ac6c9059d 0x6042d8407b8006 0x124550860d028a 0xddc01f87e116b2) (w 0xdfc18988a50cea 0x1f6c4d885cd0df2 0x1fe440f89b5103a 0x12645684c5104a)) (q (w 0x35dc1e1895104dd 0x10ba03ec33105e2 0x22c09e81190382 0xfe01f86750cee) (w 0x17843a2875b091d 0x10c401f81170c7e 0x2d6412982510286 0x1f543ef87530ff2))) (q (q (w 0x20ac10b8841108a 0x312c03e8203113a 0xddc00a85cd0a6a 0x3c13e88ad114a) (w 0x11ac450886704ee 0xb0c306860f124a 0x86434c80030092 0x1ac36484c50bd6)) (q (w 0x148444f807b00ce 0x131406d8416807f 0x1fe440f89b50a3e 0x1ec0f88067104a) (w 0x1a642bd86750f92 0x1be440f87c70432 0x12640e89b106fe 0x11c428f85fd1885)))) (q (q (q (w 0xc02488ff1252 0xd7c03582190d32 0x20744d8803f0066 0x16ac08a81808093) (w 0xabc0f884c501b6 0x12446888d711b6 0x1f1c4d887f906fe 0x207c40e8825136a)) (q (w 0x86434c80330006 0x1692024c03f00d6 0x1f63e3848d01ce 0x1dbc3fb87f50faa) (w 0x19d4199819d0b5a 0x1be437e835f10f2 0x1f3a043c51f08e2 0xf5422a80650ebe))) (q (q (w 0x4428385ab0086 0x1d4c3e387f9091a 0x20fc422815f0faa 0x183413e80871082) (w 0x19c28f84c5124a 0x29ec23886990b9a 0x864035803f1146 0x227c45680490006)) (q (w 0x29f2008c2b9116a 0xfe23889cb0a3e 0x10e23889b500f9 0x207c2d683330d9d) (w 0xd7c3b780430fea 0x147c2b789cb02c6 0x12629885be8087 0x1a402781bd026d))))))))) (q (q (q (q (q (q (q (q (w 0x72c19282730076 0x1c09981cf03de 0x366c1ee83e707b2 0x574316825512ea) (w 0xcc33f839114b6 0x148410c80110c9e 0x27a41ee843e800f 0x30240998c97057e)) (q (w 0x9540ae80b31606 0x864327867f0c56 0x1b24004404f8022 0x1a642f5804f0406) (w 0x1b3c10c80110c26 0x22d42908007001e 0x1b24349807a800f 0xcc0018007059e))) (q (q (w 0x228c26288a8800f 0x1e00382b88013 0x207c45287c70161 0x3e16786cf137a) (w 0x3c027c6c90a41 0xbc400380330006 0x443278a0b0a3a 0x306423a400f8432)) (q (w 0x32c038814b0d4a 0x61c1ff8069082a 0xaec4ac826f0212 0xc0078277031e) (w 0x282c17880070066 0x864008864f00a2 0x3e15c889d116a 0x310a028c56f1151)))) (q (q (q (w 0x11c42fe851f022a 0x1b3c40e88a31152 0x1a64028800900cb 0x14645a80550c26) (w 0xae2033cb9b0a0d 0x1f1c033405180a2 0x176c455883f0cfe 0x22a42fe856f0a3e)) (q (w 0x22d4451889f08e2 0xc028800f0572 0x864008864f0066 0x10d41054003800e) (w 0x1be402183331496 0x11c41af89cb06fe 0x39a003c51f0ade 0xa5c2d583630642))) (q (q (w 0x123424585070b4a 0x1f543e387f90092 0x1c420883f108a 0x1e28f856f08e2) (w 0x10a41ed897308a9 0xecc3e3850706c6 0xd5401f883f0806 0x147c003830f0bb6)) (q (w 0x2ea003c4710ade 0x141c1bf857f06c6 0x310c3fc80490916 0x4544da87c71362) (w 0x11c440f881d104a 0x18f4001400f8ade 0x4602d8b4c8007 0x2232019c0c70a15))))) (q (q (q (q (w 0x18e201fc88b08de 0xf2a021c4710a3e 0x193c5f3405189c6 0x16e00187150cfe) (w 0x196c50183c11471 0x100427a40678826 0x13c1fd406b8d6a 0xc38a806680e3)) (q (w 0x3ac4df816080cf 0xc1218715140a 0x86402d820080f7 0x280c03d815080b7) (w 0x7941a189f5024e 0x1c5417d828d1392 0x86203dc0030486 0x17342d0406780ce))) (q (q (w 0x2ab402d8477115a 0xae4038813900ce 0x86437a807b00aa 0x8a202dc071114a) (w 0x1e8401289bd06fe 0x22a4452857d0a3e 0x16c15489d31146 0x4e403d805500ce)) (q (w 0x8640388003065a 0x68a012c2b90dea 0x864001802501ea 0x1332001c63d116a) (w 0x2e8a012c34f0506 0x1792001c2b90006 0x279202dc4cb00c2 0x16c02f824d049e)))) (q (q (q (w 0x17e1c2813a80b7 0x22ca01cc2d90071 0xcd402d40678006 0x1841318a61091e) (w 0x1b3c40f878d136a 0x21429d87411096 0xb7c170881f139e 0x2cb402a882f0d9e)) (q (w 0x220c451833f00ce 0x134411a802080b7 0x8ec015839d02b6 0x119c568866d0e5a) (w 0x1184010c71f0cfe 0x1b3c40f89b51706 0xe2038c33f00aa 0x1e344da889f06ee))) (q (q (w 0x1b3c40f89cf17ee 0x19c425806100e2 0x220c02d8055067e 0xada01cc2b91146) (w 0x1834428405b8006 0xe6364803880e3 0x9fc4438d950275 0x21425288890a3a)) (q (w 0x26c43ed83850c1a 0x224c40f881d139e 0x1b3a03dc0031132 0xfc03d407d80aa) (w 0xe403e86c9111a 0x12cc364888c807f 0x10f201fc89b007e 0x273c042851d04fe)))))) (q (q (q (q (q (w 0x1b3c417881f05b2 0xb6444f407b965a 0x203c1d2807f105e 0x1ee596803900f6) (w 0xb6444f829901d9 0x1e04596882f058a 0x19c01f803900f6 0x1b3c0f5881e807f)) (q (w 0xfe02a803e80f7 0xfe01f86c90489 0xb741c28b91113d 0x1fe45a807d914a) (w 0x27bc01089cf0d3a 0x1b3c03d881f103a 0xfc01c809700aa 0x1caa03dc0671106))) (q (q (w 0x1e040f38be7058a 0x27bc40e807d0e3e 0x1b3c40f89cf0d3a 0xfc33f8039116a) (w 0x1ec033888300aa 0x228c36482450d92 0x346a01cc2b90d8e 0xe4290403f8006)) (q (w 0x34c58380b28073 0xe601c82b880f7 0x1f612182990375 0x2fdc4f282cd0915) (w 0x93412780670d3a 0x273c4da88830d7a 0x21e01c86cf103e 0x462e7811d0021)))) (q (q (q (w 0x18d4045c67f01a9 0x11c436e8085011b 0x2ce43f08d2f117a 0x4204bc003139e) (w 0x25a008c6b90ba2 0x434e80110d92 0x273c3c6808700ce 0x220c367881f136a)) (q (w 0x4601c80750072 0x27942fe8d270915 0x26d435e824d049e 0x207c4e78bf70d3a) (w 0x16ca03ac0030d9e 0x1244217806116c2 0x5fc6df811513f2 0x17f44938d271276))) (q (q (w 0xfc34e8bf700ea 0x273c3c689b10ff2 0x207c40e8825136a 0x18f4001832d0d9e) (w 0xebc00886930d32 0x2072008c0391106 0x273c34e89ef00fe 0x19c367881f0d92)) (q (w 0x2362030c0111106 0xfc2fe892716ee 0x207c4e7888300c2 0x18f401c80110d9e) (w 0xb3c26280908023 0x15445180390022 0xfe00182b70023 0x21436e800f0119))))) (q (q (q (q (w 0x14cc63f88f51172 0xfc000847b0c1a 0x207c4e78c590d32 0xe400884cd0d9e) (w 0x14cc52788ce801f 0x273c02d847b0c1a 0x11d201fc6cf103e 0x133462c803f001e)) (q (w 0x4425880390022 0x443a7400f80aa 0x1f401b400f801e 0x3e00782b88023) (w 0x3e00780ab04d6 0x46c568823b0075 0x9fc68980170c16 0x10b4292403789c6))) (q (q (w 0xe2c22f401d803a 0x119c00a81850796 0x119c028403989c6 0x119c2b98c74807f) (w 0x124a028c71f006e 0x16e1af857b0f5e 0x135423b857d0a11 0x81c297813f01ca)) (q (w 0x1863c287e30e82 0x1da402b802d0bd1 0x77c0c182d718ea 0x2cb433f8c5e805b) (w 0xdfc52540578c6a 0x15f45e58583094a 0x1d63ed89b108ee 0x1b7428e801d1141)))) (q (q (q (w 0x1834135800f00ae 0x11ca03ec81f139e 0x273c56f85230c6a 0x1fe440e89b1103e) (w 0xd3437b88a9104a 0x20744d8810b0272 0x22bc03e86c90486 0xca03ec0671746)) (q (w 0x19f423b803d086a 0x20ac4528351005e 0x1dcc02086f906fe 0x192c3a487311016) (w 0x1d2017c5eb165a 0xbc4b588d3012a 0x17ac23384e3097e 0xbe34e85011362))) (q (q (w 0x47c0cd40338c76 0xbc23b8bcb171e 0x1b7446980950a5a 0x1f6c4d8803312d6) (w 0x1834450869d0a02 0x43e389cf001e 0x3044454402f8d92 0x1ab422686c90272)) (q (w 0xaac15a86350cfe 0x1f4457802f05d6 0x207441289cf0ff2 0x19c5d18883103e) (w 0x79c1ab402f8006 0x1b7c28e82c5003a 0x2a62019c71f0dba 0x182c23f86fb02aa))))))) (q (q (q (q (q (q (w 0x149428a801d0cce 0x2e3a01ec71f0486 0xf44738357083a 0x1b24019882d1362) (w 0x2f2019c00f00ae 0x6a01ec00f0532 0xcc1ac803d0d92 0x2e8c12b86cf0c1a)) (q (w 0x6e01786cf00ce 0x18ac21381c907e1 0x3241168a4b057e 0x17ac18682030622) (w 0x26c41af800b0006 0x93c04e8ba48017 0xcec12f82670e8a 0x20b43d5878b0a02))) (q (q (w 0x19fc13882270016 0x18ec326864b0bc6 0x12fc2408635165a 0x25416c84ad001e) (w 0xbc00d8ba30d9e 0x2daa019c0671106 0x51c131823100c6 0x187c04e86770cea)) (q (w 0x7c1e98149133a 0x1dd43c28061040e 0x20d440285cd00b6 0x1e3c41c873b0f66) (w 0x26c41af82d91066 0xea00fc96b105a 0x1e7421381d7024a 0x33c525865f00de)))) (q (q (q (w 0xc341018311166e 0x824648403d8bd6 0x8b42f5803d16d6 0x2c3298b0718ea) (w 0xd7c00f88ad0cfe 0x1e3c4d8873b005a 0x20cc41688390ffe 0x12fc16c803312d6)) (q (w 0x3c2408467012a 0x19c5d1819f1106 0xbc36784ad0c1a 0x1b3c1ba859d0036) (w 0x95c45786c9005e 0x2e45a802f0d9e 0x3c1cd80370f01 0x2d2a00dc00b06ca))) (q (q (w 0x18d4596867f01aa 0x1edc1b0829a803f 0x102404787450aea 0x9642c6402d81ee) (w 0x10da017c17d0bb2 0xbc2f486b90b9e 0xb46df87410f72 0x1ff4307887110ea)) (q (w 0x1fe440e87db1362 0x1b7407b869d104a 0x1b3c40f89cf0dbe 0x19c00f860d0272) (w 0x220c2f5800f0902 0x1b2400d80050016 0x22c596400586ca 0x74230401b8c6a))))) (q (q (q (q (w 0x76457800f0736 0x22a200fc01b1139 0x28c18c4033803a 0x5ec42586fd06fe) (w 0x67c1d780110026 0x20943b5881d1362 0x400f86df05c2 0x4e4367881f139e)) (q (w 0x1a740198dbf08c2 0x4e4367881f139e 0x19c45786c9003a 0x16002800b1106) (w 0x10ec35880dd189d 0x4633f862d08ce 0xe6c2e08d8f07d1 0x18d45e88b2c8027))) (q (q (w 0xefc1dc83970076 0x119c10180130ad6 0xc5200ec03909c6 0x32b44f38677013a) (w 0x23b40a3853f152e 0x183445c88cf1a92 0x20b441c89b10e76 0x7e59686df105e)) (q (w 0xe6c1f6822f0e69 0xe5c147803a8067 0xcc2b583bf0772 0x7c33f8203155a) (w 0x3c4418d09003a 0xedc2da401d8b3a 0x100451f82a50372 0xee401d81970472)))) (q (q (q (w 0xe427184670026 0x3c1cd841f0c16 0x20aa00ec01d08c2 0xbc3a0401f9a72) (w 0xb46df85cd0bd2 0xb8446988d711b6 0x2cb4042882f12d6 0x1fe440e87db0ffa)) (q (w 0x207c4e7869d104a 0x1e72016c1390d9e 0xf7c1f4806f014a 0xe4c09980c91812) (w 0x361a017c0470cfe 0xf7c22480d3058a 0xbc31a8b07105e 0x44d8801f005a))) (q (q (w 0x4e4367881f103a 0x118424083af0d92 0x3c033801d05d6 0x2e8c002800b1106) (w 0x181c1b688af0006 0x55413240018d8e 0x7fc0fc86b50c16 0x119c01b805118ea)) (q (w 0x4455400589c6 0x194406140018bfa 0xc331400b87c2 0x7600182ea801f) (w 0x8da00fc003132d 0xc0b6402d8006 0x600082b88007 0x1ec1b883990885)))))) (q (q (q (q (q (w 0x292c14a80ee805f 0x1be41bf811513f2 0x20744d889ef0ade 0xce29188250ff2) (w 0x2043a0852d0db9 0xe60cb822a806f 0x1bf2000c0550001 0xea01ec585062e)) (q (w 0x228a020c41f0442 0x682023c8a50132 0x40c5818718ea 0x427180e080a3) (w 0x109418384a080ab 0x213426088bc80c3 0x22b410e8ba280c7 0xb541bf80230cea))) (q (q (w 0x5ec6dd81c71b7e 0x1a641d788b51152 0x212c3fc881f139e 0x209440e89b1113a) (w 0x1b2414181390d9e 0x22a2011c0010a42 0x13c36788b5008e 0x41968023004a)) (q (w 0x22a44ff88a48047 0x20744d8820306da 0x8c02781390d9e 0x6dc28a40238c7a) (w 0x228a002c001000a 0x10ec31a86dd0a52 0x1c7c002867f0042 0x14942168db68043)))) (q (q (q (w 0xefc1ad40258002 0xeb2023c71f02aa 0x904015803b0842 0x1384568801f0476) (w 0x1ebc116406f8c16 0x14b447f8741120e 0x1bc08780470a52 0x9400b8b4b05a6)) (q (w 0x20bc28e80f7058a 0x843648b2d010a 0x207c4e7881d1362 0x1c7c00283530d9e) (w 0x429080230506 0x1012010c5210d8e 0x1e7c3b085c9029e 0x22d2037c4e308ce))) (q (q (w 0x14a440d407d943a 0x128c6ca805e80ff 0x26c445b88bb117a 0x19dc0e180fe80bf) (w 0xf4237827506fe 0x2fd416988d311a2 0x26c440189cf00be 0x3dc367881f103a)) (q (w 0x114447b403d905e 0xc29489071176 0x5dc0e7828a80bf 0x40ca8187009a) (w 0x385c31b82708103 0x20402a800d18ea 0x423384e3097e 0x8fc0f981e88103))))) (q (q (q (q (w 0x1140ca860b02ee 0x129c02a83bf00a2 0x138c05c839b0026 0xea009c00108ce) (w 0x252043c60b172e 0x273c367806317ea 0x1484420883f13de 0xedc26340638042)) (q (w 0x2bc02684990516 0x138c25f8055032a 0x32026c00108ce 0x1ac40f986370752) (w 0x13463a818b047e 0x4c031822d0cce 0x2e43648081165a 0x119c27184bf0042))) (q (q (w 0x18e00085210046 0x138c2538b070021 0x7d4151408b8002 0x385c653408d83ee) (w 0x22d203bc00100ee 0x284047c2c5072e 0x1704015856b025e 0x54c2718c750612)) (q (w 0x23c60340918002 0x1542e081890ad6 0x1f2047c00109c6 0x54c048808f0a3a) (w 0x1dc35886670c16 0x12fc145407788ce 0x234000846709c6 0x17c4358407d8002)))) (q (q (q (w 0xfc2d4838b00fa 0x119c1018077002e 0x84031808b165a 0xaa03bc5210046) (w 0x1f60008c750612 0x1f40fe81ff180d 0x12c007407d8002 0x5c153803f0716)) (q (w 0x22c03b801f00fa 0x84011852100c6 0x76c2c340178002 0x2f4414980151896) (w 0x42338271047e 0x954236802a803f 0x19fc1c8862b010e 0x37da01fc271047e))) (q (q (w 0x12e4d8807500be 0x15ac025839d007d 0x20744e789b11056 0x7c1a986cf103e) (w 0x1b241b68271047e 0x148434c85eb0c26 0x5c010802308ce 0x21c03480b6803f)) (q (w 0x203c625811b0742 0x119c2788293002a 0xf445a403f8002 0x148400b83530d92) (w 0x14a4089404b8042 0x273c529804b0006 0x1b3c417881f156e 0x2cb401f804b86a6)))))))) (q (q (q (q (q (q (w 0x840118521003e 0xb4417401f802e 0x2c1c6f3802d86a6 0x5c01080230a42) (w 0x18e000801f0c6a 0x14d41e58421001d 0x119c2788293002a 0x18c025800f8002)) (q (w 0x8c290801f0c6a 0x22ea00fc0170042 0xf4191404b84ba 0x207c55b89cf0dba) (w 0xb4201ec6cf105e 0x20b445a89b1171e 0x1a603f8a5300c7 0xf61228b2d0079))) (q (q (w 0x5c10186c900d2 0x8c010801f0022 0x311c45a40118a42 0x20ba025c37d0096) (w 0x7541dd804b170e 0xefc1dc85c90d52 0x148420783ab0ad6 0x1cc0ac8635064a)) (q (w 0x1b72025c001160e 0x80c025807f00c6 0x1b24278803d0c6a 0x5c00f85210022) (w 0x7e01184670042 0x273c4d8805f0db9 0x914367881f103a 0x5c01086c9003e)))) (q (q (q (w 0xb400886350a42 0x4431a8521002e 0x4629086c70042 0x34a200bc18b00d9) (w 0x351a008c4610022 0x409c83570736 0x861868762803f 0x172008c01100cd)) (q (w 0x122c04d837b0882 0x94c128834516b2 0x88c2bb40238d7a 0xbdc6e08db70682) (w 0x654234402d8002 0x1164358403d8002 0xa0c3c0404b8d0e 0xf84030405d8512))) (q (q (w 0xe2c3588667060a 0x2cb40a0800108c6 0xf412181b7043a 0x1604000405f8002) (w 0xf24353858680c3 0xe3c35383ca80c7 0x272403183a10c5a 0x169c01d802b029a)) (q (w 0x271401c85350236 0x4121868905ee 0xbdc00b826c80c7 0x90c344803d0002) (w 0x17e40d3826c802f 0xbdc03180170742 0x5e00082430d12 0x17340118c3b1149))))) (q (q (q (q (w 0x1fe444e88ad1096 0x21441988370faa 0x14cc09c8699165a 0x4445480671146) (w 0x8c33f80168047 0x19c454805f05fa 0x9dc1d78283116a 0x4290804f0022)) (q (w 0x8e41d822c802f 0x118201ec1410001 0x4d41a34017802e 0x119457882f90c16) (w 0x5e412480ed05ee 0x438f824300a6 0x1b7c011804680bf 0xbdc21186670c16))) (q (q (w 0x14542928005058a 0x402b871f004a 0x55416585d2800b 0x182c01681b70846) (w 0x6405386b50d6e 0x1c7c02f8067000a 0x4413b8243002e 0x16000804f0a42)) (q (w 0x4002805d0021 0x113c31a8586800b 0x76c41f89cf055a 0xe462585351056) (w 0x1b24096801502f6 0x258403382bb04ee 0x148423080010022 0x3a00bc005116a)))) (q (q (q (w 0x46f3803f160e 0x258415d8461001f 0x440028521002e 0x1182002c63d1a52) (w 0x2008c00100a6 0x4600887810506 0x1474333856b0541 0x95406186ad06e2)) (q (w 0x118c002807b0ca2 0x400282c517be 0x2f7c328833c802f 0x228a011c1d90cba) (w 0xb600080110222 0xd2431380610265 0xca41b881310c52 0xb0417382bf13d2))) (q (q (w 0x8c002807b002e 0x5e000800500f6 0xe14252832f0f49 0x22a437e837f08de) (w 0x5ec3ef89b1114a 0xb140d88833105a 0xe462581dd053e 0xb400b85210d92)) (q (w 0x7400282a90012 0x5429a80110222 0x2645a80010526 0x8e36789d10109) (w 0xfb2004c00908c1 0x20c41f640398762 0xdbc1ce8a490072 0x119c40785350796)))))) (q (q (q (w 0xa4c00a800f09e2 0x2600080090172 0xfbc0208255013d 0x369c03d839d002b) (w 0x2423040398002 0x1c44f400980ce 0x184c09c856f00ca 0x111c45240078d32)) (q (w 0x22b43ee883f07ae 0x1c5968ca90b32 0x148436488a90ade 0xebc01684710bfa) (w 0x22d400080110222 0x1482003c4610012 0xda003c007001e 0x1c230400980b6))) (w 0x1ec00a400780ce 0x128c09d400f8002 0x26c445688a5070a 0x23)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,954868680360681536),(2,1523833),(3,1144046807845904505),(4,7748821341412801931674869280636956),(5,8892389106552183152730),(6,959373385405841557),(7,8892389113150259552346),(8,68629103177466290176363501957904080940),(9,596756922703630247739950178394),(11,42540448193914766201121039083262386266),(13,72846303896841002398097498),(14,141304291655872),(15,7896165840227601694809),(16,210023768121438),(17,8633639242976119685176),(18,72846304040963891619397801),(19,633898146196754209956685152408),(20,71334740884036637108551881),(23,72846451601401284031635546),(24,12544200351321898524740),(25,7646782895129722629468105174876224),(26,123160269340847),(28,8892389113148044812378),(30,117111680147625),(33,124828527693225132896772181),(34,1013427027637010588),(36,871612549930666694057675866189),(37,8892393620047549538480),(38,596759038545229555867818991785),(39,1761401),(40,8302007727798141362332),(42,1013430876733251746),(44,1058449279075852442),(45,14353287334229856444481),(51,124),(53,5192893617573372749987875980124318),(55,2854841152344268895535165700730247825526554715),(56,109961364316184),(58,1022576859977044981695615008855),(61,1085496715363180634),(64,72846451641951274541850793),(65,4543804502870746586786549281783956),(68,29017651170518961221894172),(73,60452969494814794907189369),(84,8191345279406614052954),(86,8117540287063193387170),(87,1071983718196125859),(105,102814874558554),(107,102815008776282),(108,873801142919979098),(112,8117540287063193460898),(121,32946032764349315794870293),(125,1040448625468580035),(156,123159664599129),(185,70729982713722604927254677),(201,1085494517078212766),(219,8744797139563191902377),(233,8523323606392395554974),(265,1013430876330549338),(269,633898146602650122576448626857),(299,127008626384985),(320,113262651236539),(335,9371810783939551150250),(337,7859177769894965215396),(348,120),(349,12886147129),(358,123159530414173),(369,1008925627905540248),(371,103366643802266),(425,127007821332569),(427,117661167190105),(438,126),(462,123709890592858),(465,1008928926440472734),(482,112713566543962),(495,121510330343514),(500,122060555894874),(507,1053955576127045723),(553,109964048670784),(560,1638521),(565,1693459023209111640),(607,8523368656685273522371),(656,1884281),(773,132507192058014),(791,139651399532665),(798,255),(923,38387859321730061505667097),(928,213310356422684),(939,72844901930781155104465056),(1047,4612231013361833705528),(1207,869299194237984922),(1240,3383679),(1242,3416405),(1255,3416445),(1268,1144036913785069742),(1288,869297544769216676),(1374,38387859321729511347200025),(1388,123156108107928),(1417,1153054010724966576),(1430,15704498285),(1473,12544348970109601751060),(1474,1711436583985127484),(1489,1376377),(1519,112162871140533),(1541,11476992165),(1587,1711436585126027349),(1594,123709890928812),(1605,1085494517682479270),(1610,117661166936150),(1657,918837140468826260),(1684,1966201),(1710,842268249215500451),(1747,8892389092256921264297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440245 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3a003c0071745 0x18f4003400f873a 0x561468000800f 0x2016c1870001) (w 0xb9400040378316 0x1061778000807f 0x2023c2ed0001 0x9cc000405384de)) (q (w 0x176134800080af 0x202fc96f0001 0x1d5c000406180f2 0x196508800080c7) (w 0x2034cbdf0001 0xa8c000406d84da 0x1de679800080e7 0x203ccda70001))) (q (q (w 0x34000407d836e 0x1fe0498000801b 0x2042c21b0001 0x1c694400181c2) (w 0x1841ef8082800f 0x1a401e802b057e 0xe403c800b00f6 0x18a01cc005000e)) (q (w 0x15ac010406395b2 0xfc03d802f00be 0x302c0394021800a 0x2c03d80690582) (w 0x1c7c03182be8017 0x1f402580850502 0xfc003803d0486 0xe8406c402f800a)))) (q (q (q (w 0x35c645819303a6 0x1401c800a807b 0x65c109803a8017 0x184022403981b2) (w 0x243a01dc0571aba 0x1164d8805b00ea 0x11c03d8059001d 0x148c39b400f801e)) (q (w 0x16603080768097 0x14a401885e118cd 0x273c4da8005001e 0x1482018c6cf103e) (w 0x27a41f4402f805e 0x1aa02dc2e7057e 0x1b401e85f70352 0x148400280d70c16))) (q (q (w 0x3641e280fa807b 0xf401b802d0056 0xde290800500c2 0x12841de81ab0d69) (w 0xdc24e805300ae 0xb1402d80d70c16 0x4c00e8139105e 0x1c15d8521000a)) (q (w 0x8fc0ee4037805e 0x1114589829f015e 0xb8c05480350746 0x182c3648007003a) (w 0xbc005805b01ae 0xe201ac521000a 0xac11f807f032a 0xd42ce808907f2))))) (q (q (q (q (w 0xb6c02d80d701a6 0x7c41782c501ee 0x147401b801908a6 0xaec59686c90902) (w 0x1c00285210016 0x4c1ab4019805e 0xaec00c80230272 0x1484003800b0d92)) (q (w 0x204454400b805e 0x16401540138a42 0x3574037869f0052 0xb40ca868707ee) (w 0x119c02a804d097e 0x1b2400988a909c6 0xbc2908007000a 0x325200cc5230a3a))) (q (q (w 0xdb4235881d00ea 0x1a6429085eb0c26 0x7e0038357005e 0xb6c3a080450c5d) (w 0xaec235882f103a 0x1b241ab801f165a 0x14bc296801908a6 0x1a6429085eb000e)) (q (w 0x212a00cc00b005e 0xdb4009889f0096 0x1482009c02f000e 0x1a940d9402984ae) (w 0x2b4026805d032a 0x9c2a980510936 0x1a402380410716 0xbc2908007000a)))) (q (q (q (w 0xb40ca803a804f 0x9c29080050002 0x340ca8d5c8003 0x155c63a805100ae) (w 0x119c25f80270002 0x4c01184ad0052 0x148400380050576 0x600c800b005e)) (q (w 0x3629086c9003d 0xd5a009c00700e1 0x4c14380230d92 0x640008453001a) (w 0x1484003802f0016 0x1940b980528003 0x84002803f000e 0xb3436e882d1362))) (q (q (w 0x9400a80010036 0x2e002803f0a42 0x17ac36780331151 0x3cc36e400d8a42) (w 0x16b40248b83170a 0x15bc3e8882d0fe6 0xdb400688a90086 0x11c434c80050552)) (q (w 0xd4c012800b0a52 0x228c01f832d000e 0x118400285210002 0x118400e80168017) (w 0x2c002836d001e 0xb6c00888b4800b 0x273c02788a3113e 0x11ac417881f103a)))))) (q (q (q (w 0x148400083530576 0x14596800b000e 0x2af401888a8800b 0xaec44f88a310aa) (w 0xd4c235881d00ea 0x1a6429085eb000e 0x41b686c90c26 0x36002800b0a42)) (q (w 0x26c4483800911fd 0xc29782db139e 0x20bc40f881d0a52 0xd4c15d846b0046) (w 0x3459680070a42 0x1b1c000800b000a 0x19c5d18d290a42 0x572))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h50 h52 h58 h59 h61 h64 h91 h114 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2440245 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R u6 Z1915 6),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z474,Z4047,Z474,Z474⟩,Z1390,Z2117,Z2834⟩,⟨⟨(R u70 Z670 70),Z4119,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,Z2280,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u50 Z860 50),(R u50 Z1710 50),Z2398,Z3522⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨Z550,(R (R Z4065 u27 27) u91 91),Z550,Z550⟩,(R Z1422 u91 91),(R (R Z2168 u105 105) u122 122),Z2888⟩,⟨⟨(R u7 Z706 7),Z4137,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1564,Z2331,Z3311⟩,⟨(R u52 Z964 52),Z1775,Z2437,Z3602⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3883,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1204,(R u71 Z1999 71),Z2761⟩,⟨⟨Z590,Z4082,Z590,Z590⟩,(R (R Z1479 u89 89) u125 125),Z2233,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z752,Z4160,Z752,Z752⟩,Z1620,Z2356,Z3372⟩,⟨Z1013,Z1843,Z2483,Z3663⟩⟩,⟨⟨⟨Z437,Z4030,Z437,Z437⟩,(R Z1292 u58 58),Z2048,(R Z2802 u114 114)⟩,⟨⟨(R Z631 u69 69),Z4100,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1500,Z2258,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z787 u72 72),(R u1 Z1644 1),Z2376,Z3422⟩,⟨(R u6 Z1063 6),Z1881,(R u52 (R u50 Z2553 50) 52),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u6 Z1923 6),(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z4051,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1395,Z2135,Z2839⟩,⟨⟨(R u70 Z677 70),Z4123,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1532,(R Z2299 u61 61),Z3295⟩,⟨Z876,Z1724,Z2409,Z3557⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3866,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1168,(R u7 Z1962 7),Z2742⟩,⟨⟨Z560,(R (R Z4069 u27 27) u91 91),Z560,Z560⟩,Z1428,(R u123 Z2216 123),Z2900⟩,⟨⟨(R u71 Z721 71),Z4142,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1585 u91 91),Z2335,Z3318⟩,⟨Z982,Z1786,Z2444,Z3613⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4016,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1213 u72 72),(R u71 Z2004 71),Z2768⟩,⟨⟨(R Z602 u5 5),Z4087,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1483,Z2237,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z761 u8 8),Z4164,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1626,Z2360,Z3378⟩,⟨Z1032,(R Z1850 u116 116),Z2487,Z3689⟩⟩,⟨⟨⟨Z450,Z4034,Z450,Z450⟩,Z1307,(R Z2059 u72 72),Z2807⟩,⟨⟨(R u6 Z641 6),Z4105,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1510,Z2263,Z3204⟩,⟨Z792,(R u1 Z1656 1),Z2381,Z3434⟩,⟨(R u6 Z1076 6),Z1889,(R (R u50 Z2566 50) u58 58),Z3737⟩⟩⟩,⟨⟨⟨⟨Z161,Z3833,Z161,Z161⟩,(R u71 Z1139 71),(R u70 Z1935 70),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4057,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1414,(R Z2143 u58 58),Z2853⟩,⟨⟨(R u7 Z688 7),Z4128,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1543,Z2311,Z3303⟩,⟨Z898,(R (R Z1745 u66 66) u114 114),Z2419,Z3568⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3875,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1186 u8 8),(R u7 Z1971 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z569,(R (R Z4074 u27 27) u91 91),Z569,Z569⟩,(R Z1450 u61 61),Z2225,(R Z2908 u116 116)⟩,⟨⟨(R u71 Z729 71),Z4146,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1590,Z2340,Z3327⟩,⟨Z998,Z1800,(R Z2460 u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4020,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),Z2025,Z2782⟩,⟨⟨Z613,Z4091,Z613,Z613⟩,Z1488,Z2242,(R u123 Z3084 123)⟩,⟨Z771,Z1630,Z2365,Z3385⟩,⟨Z1039,Z1858,(R u57 (R u50 Z2497 50) 57),Z3707⟩⟩,⟨⟨⟨Z457,Z4038,Z457,Z457⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2070 57),Z2815⟩,⟨⟨(R u6 Z648 6),Z4110,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1514,Z2267,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),Z2386,Z3445⟩,⟨(R u70 Z1091 70),(R Z1900 u69 69),(R u123 Z2637 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3841,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R Z2721 u61 61)⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,Z1418,(R (R Z2164 u105 105) u122 122),Z2859⟩,⟨⟨(R u7 Z697 7),Z4132,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1555 u27 27),(R (R Z2327 u105 105) u125 125),Z3307⟩,⟨Z937,Z1763,Z2433,Z3589⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3879,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R u7 Z1978 7),Z2755⟩,⟨⟨Z577,Z4078,Z577,Z577⟩,Z1456,Z2229,(R u57 Z2926 57)⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,(R Z1610 u64 64),Z2345,Z3337⟩,⟨(R Z1002 u116 116),Z1830,Z2469,Z3642⟩⟩,⟨⟨⟨Z424,Z4024,Z424,Z424⟩,Z1274,Z2040,Z2793⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,Z1494,Z2251,(R (R Z3104 u116 116) u122 122)⟩,⟨Z778,Z1636,Z2369,Z3412⟩,⟨Z1048,(R Z1874 u5 5),(R u52 (R u50 Z2545 50) 52),Z3715⟩⟩,⟨⟨⟨Z466,Z4043,Z466,Z466⟩,Z1386,(R u57 Z2078 57),Z2823⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1519,Z2272,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z845,Z1698,Z2390,Z3472⟩,⟨(R u70 Z1099 70),Z1905,(R (R Z2643 u113 113) u116 116),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1110,(R u6 Z1918 6),(R u52 Z2654 52)⟩,⟨⟨Z478,(R (R Z4048 u27 27) u91 91),Z478,Z478⟩,Z1391,Z2121,Z2835⟩,⟨⟨(R u70 Z673 70),Z4120,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,Z2283,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u50 Z863 50),(R Z1715 u2 2),Z2399,Z3524⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3861,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2729⟩,⟨⟨Z552,(R (R Z4066 u27 27) u91 91),Z552,Z552⟩,(R Z1423 u91 91),(R Z2191 u59 59),Z2889⟩,⟨⟨(R u71 Z714 71),Z4138,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1570,Z2332,Z3313⟩,⟨Z978,Z1777,Z2439,Z3606⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3884,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1207,(R u71 Z2000 71),Z2762⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,(R (R Z1480 u89 89) u125 125),Z2234,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z755,Z4161,Z755,Z755⟩,Z1623,Z2357,Z3373⟩,⟨Z1019,(R Z1846 u116 116),Z2484,Z3666⟩⟩,⟨⟨⟨Z440,Z4031,Z440,Z440⟩,(R Z1293 u58 58),Z2049,(R Z2804 u114 114)⟩,⟨⟨Z633,Z4101,Z633,Z633⟩,Z1502,Z2260,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z789 u72 72),(R u1 Z1647 1),Z2377,Z3424⟩,⟨(R u6 Z1067 6),Z1883,(R u52 (R u50 Z2554 50) 52),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z501,Z4052,Z501,Z501⟩,(R Z1400 u27 27),(R Z2138 u58 58),Z2841⟩,⟨⟨(R u70 Z679 70),Z4124,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1533,(R Z2302 u61 61),Z3299⟩,⟨Z882,Z1730,Z2410,Z3563⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3868,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1174,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z561,(R (R Z4071 u27 27) u91 91),Z561,Z561⟩,Z1429,(R Z2218 u105 105),Z2905⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1586 u91 91),Z2336,Z3319⟩,⟨Z988,(R Z1797 u67 67),(R Z2456 u64 64),Z3614⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z4017 u27 27) u91 91),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1223 57),Z2005,(R u50 Z2770 50)⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1485,Z2239,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R Z763 u8 8),Z4165,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1627,Z2361,Z3380⟩,⟨Z1034,(R Z1851 u116 116),(R u57 (R u50 Z2490 50) 57),Z3690⟩⟩,⟨⟨⟨Z451,Z4035,Z451,Z451⟩,Z1312,(R Z2060 u72 72),Z2808⟩,⟨⟨(R u6 Z642 6),Z4107,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1511,Z2264,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),Z2382,Z3437⟩,⟨(R u6 Z1077 6),Z1890,Z2594,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3835,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2700⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4058,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1415,Z2154,Z2854⟩,⟨⟨(R u7 Z691 7),Z4129,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1544,(R (R Z2323 u105 105) u125 125),Z3304⟩,⟨Z925,Z1746,Z2421,Z3569⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3876,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1191,(R u7 Z1973 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z570,(R (R Z4075 u27 27) u91 91),Z570,Z570⟩,(R Z1451 u61 61),Z2226,Z2909⟩,⟨⟨(R u71 Z730 71),Z4153,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1593,Z2341,Z3328⟩,⟨(R Z999 u116 116),(R u52 Z1811 52),(R Z2461 u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4021,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),Z2028,Z2783⟩,⟨⟨Z616,Z4092,Z616,Z616⟩,Z1490,Z2243,(R u123 Z3085 123)⟩,⟨Z772,Z1633,Z2366,Z3386⟩,⟨Z1041,Z1860,(R u57 Z2499 57),Z3708⟩⟩,⟨⟨⟨Z459,Z4039,Z459,Z459⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2072 57),Z2817⟩,⟨⟨(R u6 Z650 6),Z4111,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,Z2268,(R Z3210 u122 122)⟩,⟨(R u65 Z824 65),(R (R Z1687 u105 105) u113 113),Z2387,Z3446⟩,⟨(R u70 Z1093 70),(R Z1901 u69 69),(R u123 Z2638 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3854,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u70 Z1946 70),(R Z2722 u61 61)⟩,⟨⟨Z539,Z4062,Z539,Z539⟩,Z1419,(R Z2165 u105 105),(R u52 Z2865 52)⟩,⟨⟨(R u7 Z700 7),Z4134,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1559 u27 27),(R (R Z2328 u105 105) u125 125),Z3308⟩,⟨(R (R Z949 u67 67) u91 91),(R Z1769 u3 3),Z2434,Z3591⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3880,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1198,(R u71 Z1988 71),(R u50 Z2758 50)⟩,⟨⟨Z578,Z4079,Z578,Z578⟩,Z1462,Z2230,(R u57 Z2927 57)⟩,⟨⟨Z746,Z4157,Z746,Z746⟩,(R Z1613 u64 64),Z2346,Z3339⟩,⟨(R Z1003 u116 116),Z1834,Z2470,Z3645⟩⟩,⟨⟨⟨Z431,Z4026,Z431,Z431⟩,Z1275,Z2042,Z2794⟩,⟨⟨(R Z627 u69 69),Z4097,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1496,Z2252,Z3158⟩,⟨Z781,Z1637,Z2371,Z3415⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),(R u50 Z2547 50),Z3716⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4044,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1387,(R u57 Z2080 57),Z2824⟩,⟨⟨(R u70 Z664 70),Z4115,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1520,Z2273,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z847,(R u50 Z1701 50),Z2392,Z3473⟩,⟨(R u70 Z1100 70),(R u6 Z1909 6),(R u52 (R u50 Z2648 50) 52),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3806,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R u52 Z2657 52)⟩,⟨⟨Z481,Z4049,Z481,Z481⟩,Z1393,Z2124,Z2836⟩,⟨⟨(R u70 Z674 70),Z4121,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1528,Z2289,Z3291⟩,⟨Z872,Z1720,Z2401,Z3545⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3863,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,Z1952,Z2730⟩,⟨⟨Z554,(R (R Z4067 u27 27) u91 91),Z554,Z554⟩,(R Z1424 u91 91),(R Z2193 u59 59),Z2894⟩,⟨⟨(R u71 Z717 71),Z4139,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1582 u91 91),Z2333,Z3315⟩,⟨Z979,Z1778,Z2440,Z3610⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3885,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1210 u72 72),(R u71 Z2002 71),(R u50 Z2764 50)⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,Z1481,Z2235,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z758,Z4162,Z758,Z758⟩,Z1624,Z2358,Z3375⟩,⟨(R Z1025 u5 5),(R Z1848 u116 116),Z2485,Z3670⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4032,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1294 u58 58),Z2051,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z635 6),Z4102,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1508,Z2261,Z3198⟩,⟨(R Z790 u72 72),(R u1 Z1650 1),Z2378,Z3427⟩,⟨(R u6 Z1069 6),Z1884,(R u52 (R u50 Z2557 50) 52),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3829,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1126 7),(R u6 Z1925 6),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z504,Z4053,Z504,Z504⟩,Z1412,(R Z2140 u58 58),Z2844⟩,⟨⟨Z682,Z4126,Z682,Z682⟩,Z1534,Z2304,Z3301⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z1742 u66 66) u114 114),Z2411,Z3564⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3873,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1176,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z566,(R (R Z4072 u27 27) u91 91),Z566,Z566⟩,Z1431,Z2223,(R Z2906 u116 116)⟩,⟨⟨(R u71 Z726 71),Z4144,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1587,Z2337,Z3320⟩,⟨Z989,(R Z1798 u67 67),(R Z2458 u64 64),Z3615⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4018,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1225 57),Z2011,(R u50 Z2771 50)⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,Z1486,Z2240,Z3052⟩,⟨⟨Z768,Z4166,Z768,Z768⟩,Z1628,Z2362,Z3382⟩,⟨Z1035,Z1852,(R u57 (R u50 Z2493 50) 57),Z3691⟩⟩,⟨⟨⟨Z453,Z4036,Z453,Z453⟩,(R (R Z1317 u89 89) u122 122),(R Z2061 u72 72),Z2811⟩,⟨⟨(R u6 Z644 6),Z4108,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1512,Z2265,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z809 1),Z1661,Z2383,Z3441⟩,⟨(R u70 Z1086 70),Z1892,(R u52 Z2600 52),Z3746⟩⟩⟩,⟨⟨⟨⟨Z187,Z3837,Z187,Z187⟩,(R u71 Z1144 71),(R u70 Z1940 70),Z2707⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4059,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1416,Z2156,Z2857⟩,⟨⟨(R u7 Z694 7),Z4130,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,(R Z2324 u105 105),Z3305⟩,⟨Z928,Z1754,Z2429,Z3570⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3877,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1193,(R u7 Z1974 7),Z2753⟩,⟨⟨Z574,(R (R Z4076 u27 27) u91 91),Z574,Z574⟩,(R Z1452 u61 61),Z2227,(R Z2910 u116 116)⟩,⟨⟨(R u71 Z732 71),Z4154,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1599,Z2342,Z3331⟩,⟨(R Z1000 u116 116),Z1827,Z2464,Z3623⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4022,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1237 u27 27),(R Z2034 u8 8),Z2787⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,Z1491,Z2245,(R u123 Z3088 123)⟩,⟨Z775,Z1634,Z2367,Z3388⟩,⟨Z1043,Z1866,(R u57 Z2505 57),Z3710⟩⟩,⟨⟨⟨Z460,Z4040,Z460,Z460⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2820⟩,⟨⟨(R u6 Z651 6),Z4112,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1517,Z2269,Z3211⟩,⟨(R u65 Z830 65),Z1693,Z2388,Z3469⟩,⟨(R u70 Z1095 70),(R Z1902 u69 69),Z2639,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3858,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),(R u70 Z1947 70),(R Z2724 u61 61)⟩,⟨⟨Z540,(R (R Z4063 u27 27) u91 91),Z540,Z540⟩,Z1420,(R (R Z2166 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z701 7),Z4135,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1562,Z2329,Z3309⟩,⟨(R (R Z950 u67 67) u91 91),Z1773,Z2435,Z3593⟩⟩,⟨⟨⟨Z368,Z3881,Z368,Z368⟩,Z1200,(R u71 Z1993 71),(R u50 Z2759 50)⟩,⟨⟨Z579,Z4080,Z579,Z579⟩,(R (R Z1476 u89 89) u125 125),Z2231,(R u57 Z2928 57)⟩,⟨⟨Z749,Z4158,Z749,Z749⟩,Z1616,Z2348,Z3341⟩,⟨Z1004,Z1836,Z2479,Z3651⟩⟩,⟨⟨⟨Z433,Z4028,Z433,Z433⟩,Z1281,Z2043,(R Z2800 u114 114)⟩,⟨⟨(R Z628 u69 69),Z4098,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1497,Z2253,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z784,Z1638,Z2372,Z3417⟩,⟨(R Z1053 u69 69),(R Z1876 u5 5),(R u50 Z2548 50),Z3718⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4045,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1388,(R u57 Z2081 57),Z2829⟩,⟨⟨(R u70 Z667 70),Z4117,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1522,Z2274,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u50 Z854 50),Z1704,Z2394,Z3517⟩,⟨(R u70 Z1102 70),(R u6 Z1912 6),(R u52 (R u50 Z2649 50) 52),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3809,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R u6 Z1921 6),(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4050,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1394,Z2126,Z2838⟩,⟨⟨(R u70 Z676 70),Z4122,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,(R Z2297 u61 61),Z3292⟩,⟨Z873,Z1721,Z2404,Z3548⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3864,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z1958,Z2736⟩,⟨⟨Z557,(R (R Z4068 u27 27) u91 91),Z557,Z557⟩,(R Z1426 u91 91),(R u123 Z2206 123),Z2899⟩,⟨⟨(R u71 Z720 71),Z4141,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1583 u91 91),Z2334,Z3317⟩,⟨Z980,Z1784,Z2442,Z3611⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1212 u72 72),(R u71 Z2003 71),(R u50 Z2765 50)⟩,⟨⟨(R Z601 u5 5),Z4086,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1482,Z2236,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z760 u8 8),Z4163,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1625,Z2359,Z3376⟩,⟨(R Z1027 u5 5),(R Z1849 u116 116),Z2486,Z3672⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4033 u27 27) u91 91),(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1295 u58 58),Z2054,Z2806⟩,⟨⟨(R u6 Z638 6),Z4103,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1509,Z2262,Z3200⟩,⟨(R Z791 u72 72),(R u1 Z1653 1),Z2380,Z3433⟩,⟨(R u6 Z1073 6),Z1886,(R u50 Z2560 50),Z3735⟩⟩⟩,⟨⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u7 Z1130 7),Z1926,(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z507,Z4055,Z507,Z507⟩,Z1413,(R Z2141 u58 58),Z2845⟩,⟨⟨Z686,Z4127,Z686,Z686⟩,Z1538,Z2306,Z3302⟩,⟨(R (R Z896 u66 66) u114 114),(R (R Z1744 u66 66) u114 114),Z2412,Z3566⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3874,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1181,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z567,(R (R Z4073 u27 27) u91 91),Z567,Z567⟩,Z1440,Z2224,(R Z2907 u116 116)⟩,⟨⟨(R u71 Z727 71),Z4145,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1588,Z2339,Z3321⟩,⟨Z994,Z1799,(R Z2459 u64 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4019,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),Z2019,Z2781⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,Z1487,Z2241,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z769,Z4167,Z769,Z769⟩,Z1629,Z2363,Z3384⟩,⟨Z1037,Z1853,(R u57 (R u50 Z2496 50) 57),Z3696⟩⟩,⟨⟨⟨Z454,Z4037,Z454,Z454⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2067 57),Z2814⟩,⟨⟨(R u6 Z647 6),Z4109,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1513,Z2266,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z811 1),(R u65 Z1670 65),Z2385,Z3443⟩,⟨(R u70 Z1089 70),Z1895,(R Z2620 u59 59),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3840,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),(R u70 Z1941 70),Z2713⟩,⟨⟨Z527,Z4060,Z527,Z527⟩,Z1417,Z2161,Z2858⟩,⟨⟨(R u7 Z695 7),Z4131,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,(R (R Z2325 u105 105) u125 125),Z3306⟩,⟨Z931,Z1760,Z2431,Z3585⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3878,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1194,(R u7 Z1977 7),(R u50 Z2754 50)⟩,⟨⟨Z575,Z4077,Z575,Z575⟩,(R Z1453 u61 61),Z2228,(R Z2911 u116 116)⟩,⟨⟨Z735,Z4155,Z735,Z735⟩,(R Z1609 u64 64),Z2343,Z3333⟩,⟨(R Z1001 u116 116),Z1829,Z2467,Z3635⟩⟩,⟨⟨⟨Z421,Z4023,Z421,Z421⟩,Z1269,Z2038,Z2788⟩,⟨⟨Z622,Z4094,Z622,Z622⟩,Z1492,Z2250,Z3097⟩,⟨Z777,Z1635,Z2368,Z3390⟩,⟨Z1045,Z1869,(R u52 (R u50 Z2544 50) 52),Z3713⟩⟩,⟨⟨⟨Z463,Z4042,Z463,Z463⟩,Z1375,(R u57 Z2076 57),Z2821⟩,⟨⟨(R u6 Z653 6),Z4113,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1518,Z2271,Z3231⟩,⟨(R (R Z840 u89 89) u113 113),Z1695,Z2389,Z3470⟩,⟨(R u70 Z1097 70),(R Z1904 u69 69),(R u123 Z2640 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3859,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R Z2725 u61 61)⟩,⟨⟨Z549,(R (R Z4064 u27 27) u91 91),Z549,Z549⟩,Z1421,(R (R Z2167 u105 105) u122 122),Z2887⟩,⟨⟨(R u7 Z703 7),Z4136,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1563,Z2330,Z3310⟩,⟨Z951,Z1774,Z2436,Z3596⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3882,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1202,(R u71 Z1994 71),(R u50 Z2760 50)⟩,⟨⟨Z580,Z4081,Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),Z2232,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z751,Z4159,Z751,Z751⟩,Z1619,Z2351,Z3353⟩,⟨Z1009,Z1838,Z2482,Z3661⟩⟩,⟨⟨⟨Z434,Z4029,Z434,Z434⟩,(R Z1291 u58 58),Z2045,(R Z2801 u114 114)⟩,⟨⟨(R Z630 u69 69),Z4099,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1499,Z2255,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z786 u72 72),Z1639,Z2374,Z3420⟩,⟨Z1057,Z1880,(R u50 Z2551 50),Z3719⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4046,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1389,(R u57 Z2083 57),Z2833⟩,⟨⟨(R u70 Z668 70),Z4118,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1523,Z2276,(R (R Z3235 u61 61) u64 64)⟩,⟨Z856,(R u50 Z1707 50),Z2396,Z3519⟩,⟨(R u70 Z1103 70),(R u6 Z1914 6),(R u52 (R u50 Z2650 50) 52),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
