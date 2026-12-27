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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885426181) (lf 286725) (lf 286725)) (lf 1400875) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 139273) (lf 128654135607336) (lf 139273) (lf 139273)) (lf 1482805) (lf 5704933395) (lf 140754468831420)) (node (node (lf 119307280507029) (lf 14630715482) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026797) (lf 12765570287955625000986) (lf 3277083)) (node (lf 14966579355) (lf 141300197728417) (lf 123160269373598) (lf 3539285))) (node (node (node (lf 1597603) (lf 12482723847) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 7315529805) (lf 8389501005)) (node (node (lf 3422773267) (lf 105565599039546) (lf 3422773267) (lf 3422773267)) (lf 103366442524820) (lf 121510599237781) (lf 141304157569248)) (node (node (lf 102814874558611) (lf 16107110512) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 68725718605901) (lf 3178801)) (node (lf 123708011454623) (lf 111063963566275) (lf 9445746397716005191888) (lf 3490145))) (node (node (node (lf 1237127) (lf 14227767313) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 5436465227) (lf 69826438324303)) (node (node (lf 117108257235091) (lf 12885737536) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023593) (lf 53332287348821) (lf 3547567)) (node (lf 4093878293) (lf 7084401006900703232156) (lf 139103053766869) (lf 3277117)) (node (lf 11476967587) (lf 47833655337027) (lf 7315677253) (lf 3391859))) (node (node (node (lf 1679517) (lf 119856968712216) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 16040714439) (lf 1153054011731607728)) (node (node (lf 10671562903) (lf 128657088397396) (lf 10671562903) (lf 10671562903)) (lf 34638710399003) (lf 53332287234073) (lf 3195157)) (node (lf 2214846491) (lf 12953575583) (lf 53332690034719) (lf 3162443)) (node (lf 810742502000967812) (lf 972891882211819716) (lf 925737) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 15033475168) (lf 286739) (lf 286739)) (lf 58827831894059) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 1187977) (lf 11275321384) (lf 1187977) (lf 1187977)) (lf 33538661834789) (lf 6107586627) (lf 1153060608667254972)) (node (node (lf 7969822190145161576584) (lf 128657893703776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 999920078253801626) (lf 3178785)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 53332690051105) (lf 3490135))) (node (node (node (lf 172037) (lf 835591) (lf 172037) (lf 172037)) (lf 4094009381) (lf 100344827939109294114947140) (lf 132507057873069)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 1564857) (lf 990910679573102740) (lf 3187075)) (node (node (lf 120409073901723) (lf 16912466044) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665325) (lf 53332555767837) (lf 3375413)) (node (lf 123708011454617) (lf 5704818755) (lf 9445746396616225063072) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 835601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 5302214727) (lf 110620845065368920025317422)) (node (node (lf 99516339658901) (lf 12885934144) (lf 99516339658901) (lf 99516339658901)) (lf 12953526453) (lf 53332287348809) (lf 3178765)) (node (lf 10805813403) (lf 35738356244527) (lf 123709890928845) (lf 3375425)) (node (lf 29139809902627) (lf 56630687948871) (lf 565285) (lf 3539315))) (node (node (node (lf 385041) (lf 131951596797976) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 62128917192781) (lf 679987)) (node (node (lf 18143619768341) (lf 14228111444) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455804051498) (lf 123709622493337) (lf 3326229)) (node (lf 2080595991) (lf 1581121) (lf 69825498701903) (lf 3342667)) (node (lf 11342766243) (lf 972891882211803272) (lf 7583899689) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 983045) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 1053962173398212802) (lf 7315742797)) (node (node (lf 1204243) (lf 12080300084) (lf 1204243) (lf 1204243)) (lf 11363464596172608782372) (lf 51132995625029) (lf 210015244501054)) (node (node (lf 50031738724379) (lf 15033417824) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977645) (lf 1810525) (lf 3309861)) (node (lf 53330676293663) (lf 5033730115) (lf 12986944728738600517664) (lf 3490139))) (node (node (node (lf 1220741) (lf 1106040) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 14027432133) (lf 139104396091565)) (node (node (lf 46732801122323) (lf 131953878499386) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 990910679573102740) (lf 3260675)) (node (lf 981886983952629915) (lf 139100906021021) (lf 68725718556701) (lf 3506485)) (node (lf 8265006124671624741008) (lf 112713432342723) (lf 811043) (lf 3391851))) (node (node (node (lf 7379454313395251101828) (lf 1187966) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 7449862223) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 13422608456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953526425) (lf 48934106505241) (lf 3293453)) (node (lf 10805813397) (lf 69823350956063) (lf 139103322218653) (lf 3547567)) (node (lf 3020234789) (lf 113263121064070) (lf 61029808365639) (lf 3424633))) (node (node (node (lf 647199) (lf 102265856147496) (lf 647199) (lf 647199)) (lf 132503030833321) (lf 132506252353743) (lf 2072701)) (node (node (lf 48932092846103) (lf 15704342614) (lf 48932092846103) (lf 48932092846103)) (lf 11584834533905444192282) (lf 123159866572952) (lf 3277079)) (node (lf 6375858207) (lf 35738356162593) (lf 69825364451407) (lf 3342673)) (node (lf 97318121824421) (lf 58829979623499) (lf 59930565173291) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 1089662) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 6241755211) (lf 8389533805)) (node (node (lf 5570207763) (lf 128654940913716) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608667668) (lf 12544200349672429731860) (lf 141304224686305)) (node (node (lf 10404368998033204142098) (lf 16912449638) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311901) (lf 53332555816989) (lf 3244331)) (node (lf 87045020344130017658339344) (lf 97322144410151951708749891) (lf 123710025212113) (lf 3342687))) (node (node (node (lf 188423) (lf 12080021521) (lf 188423) (lf 188423)) (lf 12685025453) (lf 15906480325) (lf 69826572574799)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 31339638497305) (lf 12617969311018801217558) (lf 3416479)) (node (lf 6241361947) (lf 139101174472877) (lf 123709890977997) (lf 3359035)) (node (lf 2886000675) (lf 918844288368394372) (lf 7181459523) (lf 3309935))) (node (node (node (lf 630813) (lf 105563317338136) (lf 630813) (lf 630813)) (lf 16040452267) (lf 13893198023) (lf 1153054011731837136)) (node (node (lf 47830836387863) (lf 14227783764) (lf 47830836387863) (lf 47830836387863)) (lf 101716973658265) (lf 53332287332377) (lf 3244303)) (node (lf 14832345237) (lf 12953575611) (lf 9298167940976408625308) (lf 3227973)) (node (lf 99517145063587) (lf 5436416071) (lf 843849) (lf 3187075))) (node (node (node (lf 1433759) (lf 11274993704) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 8855446076609906966672) (lf 208915598639164)) (node (node (lf 84628054252196339615170568) (lf 1032278) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103366643761306) (lf 51133398212635) (lf 3522841)) (node (lf 12819112095) (lf 11806208975238779502624) (lf 105784551419033653416149022) (lf 3391829)) (node (lf 828759099802173604) (lf 12175256455500821782594) (lf 13355938164705535475786) (lf 11274616837))))) (node (node (node (node (node (lf 155655) (lf 704517) (lf 155655) (lf 155655)) (lf 58827026571307) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 270353) (lf 131952670539816) (lf 270353) (lf 270353)) (lf 33538930286643) (lf 6107619411) (lf 140754468700348)) (node (node (lf 119307817394325) (lf 138553095848026) (lf 119307817394325) (lf 119307817394325)) (lf 35738222026781) (lf 12765570287955624935450) (lf 3440925)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 123160269275294) (lf 3359063))) (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 6241755205) (lf 8389500973)) (node (node (lf 5570256915) (lf 109963645616186) (lf 5570256915) (lf 5570256915)) (lf 101167217803412) (lf 119311307415701) (lf 141304157438144)) (node (node (lf 120409073885339) (lf 16107159664) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 68725718605853) (lf 3211569)) (node (lf 106113677893785) (lf 1613893) (lf 8302034753247350751392) (lf 3514795))) (node (node (node (lf 1368199) (lf 14630920282) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 5436465223) (lf 69826438324271)) (node (node (lf 99516339626131) (lf 128655746220096) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 48934106603593) (lf 3383707)) (node (lf 6241361941) (lf 9298010295745849426076) (lf 121510733455517) (lf 3244351)) (node (lf 11476983971) (lf 47834058006599) (lf 7315677221) (lf 3424627))) (node (node (node (lf 1679533) (lf 123155503644696) (lf 1679533) (lf 1679533)) (lf 35737416605737) (lf 16040845519) (lf 1153054011597390000)) (node (node (lf 10671546515) (lf 131955623329876) (lf 10671546515) (lf 10671546515)) (lf 33539064422427) (lf 66526963769369) (lf 3227925)) (node (lf 2214846487) (lf 12819325103) (lf 53332690001999) (lf 3195211)) (node (lf 1368103) (lf 936859236700815496) (lf 991305) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 835589) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 981897982156300482) (lf 1941613)) (node (node (lf 1319057) (lf 102266661453876) (lf 1319057) (lf 1319057)) (lf 33538661834773) (lf 6107586579) (lf 69826438225983)) (node (node (lf 7969822190145161560200) (lf 131956428636256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 122060556427418) (lf 3211553)) (node (lf 1318945) (lf 9445602264933327044768) (lf 53332690018337) (lf 3359067))) (node (node (node (lf 303109) (lf 1106022) (lf 303109) (lf 303109)) (lf 7315234853) (lf 13758980293) (lf 139104127639757)) (node (node (lf 84672462880915) (lf 123157785346106) (lf 84672462880915) (lf 84672462880915)) (lf 12819161239) (lf 120960776315028) (lf 3195139)) (node (lf 120409073868947) (lf 103916399665309) (lf 68725987057741) (lf 3391797)) (node (lf 7084274890716363292816) (lf 5704851525) (lf 843875) (lf 3408231))) (node (node (node (lf 110512261243017) (lf 1187942) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 6375989323) (lf 132507192090831)) (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (lf 12416622761) (lf 66526963769431) (lf 3195149)) (node (lf 10537361557) (lf 35738356244511) (lf 139103322218709) (lf 3408193)) (node (lf 29140078338083) (lf 98530627489893313900199942) (lf 7315431461) (lf 3252619))) (node (node (node (lf 647185) (lf 10201530392) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 101553901283135817486237712) (lf 203416228479026)) (node (node (lf 31337759301653) (lf 14630469718) (lf 31337759301653) (lf 31337759301653)) (lf 11584834534455804051482) (lf 119311307448473) (lf 3162391)) (node (lf 4228112411) (lf 35738356260921) (lf 69825498701855) (lf 3391821)) (node (lf 11745435815) (lf 1663051) (lf 1925227) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 1089656) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 1679437) (lf 7315742765)) (node (node (lf 1543675923) (lf 119858847760436) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782356) (lf 51132995624981) (lf 1720444884026638398)) (node (node (lf 50031738740763) (lf 15704342630) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977629) (lf 53332555817045) (lf 3227943)) (node (lf 35736342732825) (lf 5033746499) (lf 12986944728738600452128) (lf 3539291))) (node (node (node (lf 1351813) (lf 10200743953) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 14832771277) (lf 1957999)) (node (node (lf 29139004497941) (lf 12483231802) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542185) (lf 52232641372183) (lf 3293443)) (node (lf 1286173) (lf 106115557138605) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 8265006124671490523280) (lf 117111478853827) (lf 7181492323) (lf 3441003))) (node (node (node (lf 237585) (lf 92369177608216) (lf 237585) (lf 237585)) (lf 7449600047) (lf 14027448519) (lf 7584211025)) (node (node (lf 7822122132367603810436) (lf 131954818023496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416524441) (lf 66526426882073) (lf 3326221)) (node (lf 12684894365) (lf 69823216705583) (lf 139103053717709) (lf 3424579)) (node (lf 3557105701) (lf 113263053914246) (lf 13208364209366475784230) (lf 3449251))) (node (node (node (lf 647215) (lf 105564391079976) (lf 647215) (lf 647215)) (lf 132504104607917) (lf 132505178579145) (lf 68726792364093)) (node (node (lf 48932092846101) (lf 16107044950) (lf 48932092846101) (lf 48932092846101)) (lf 103916399583387) (lf 1794139) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 35738222010401) (lf 69825364451359) (lf 3162451)) (node (lf 92919941079177) (lf 58829174300739) (lf 59930564976683) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 10200743943) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 7315497035) (lf 7584194637)) (node (node (lf 1812127763) (lf 12080578612) (lf 1812127763) (lf 1812127763)) (lf 103916265447573) (lf 12544182333624451366932) (lf 141304224686273)) (node (node (lf 10404369013426501148690) (lf 1032294) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570810925) (lf 51133398294605) (lf 3260715)) (node (lf 87046200935750735069642768) (lf 13356277955) (lf 123710025212065) (lf 3375457))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 15906250925) (lf 15906611405) (lf 69826572574767)) (node (node (lf 83417800140907063963435012) (lf 12885606464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279119913) (lf 12617996333166656798742) (lf 3449251)) (node (lf 2214830101) (lf 139101174472861) (lf 139103322218715) (lf 3391803)) (node (lf 3422904355) (lf 954875284410613892) (lf 893027) (lf 3342703))) (node (node (node (lf 630829) (lf 109961363914776) (lf 630829) (lf 630829)) (lf 12819226791) (lf 14966972619) (lf 1153054011731837104)) (node (node (lf 10256524826167014998022) (lf 119860995244116) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115288604825) (lf 66526426865737) (lf 3260687)) (node (lf 14832607389) (lf 106115691405487) (lf 1826911) (lf 3342661)) (node (lf 99517413499043) (lf 5436416069) (lf 843817) (lf 3219847))) (node (node (node (lf 1695903) (lf 119858042454056) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 5839167571) (lf 1711436585126035516)) (node (node (lf 84628054252200188107210760) (lf 123159932829786) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104466155389082) (lf 52232909905947) (lf 3162395)) (node (lf 14966595743) (lf 11806208974138999439392) (lf 123710025195727) (lf 3424597)) (node (lf 828755251310133384) (lf 12175328513094859710530) (lf 13355938164705535475754) (lf 11275378728))))) (node (node (node (node (node (lf 286727) (lf 14630821978) (lf 286727) (lf 286727)) (lf 58827831877675) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 401425) (lf 11275272232) (lf 401425) (lf 401425)) (lf 31339638579237) (lf 5839151171) (lf 1153060608667254972)) (node (node (lf 6789122479188201341064) (lf 14630764634) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311931) (lf 12765570287405265141786) (lf 3522845)) (node (lf 14966579351) (lf 9445602264933595545776) (lf 1843297) (lf 3408215))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 7315497029) (lf 139104396091627)) (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 121510330671253) (lf 141303352131776)) (node (node (lf 102815008776339) (lf 16912449656) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 53332555767885) (lf 3260721)) (node (lf 123705863938201) (lf 4899512387) (lf 9445746397716005126304) (lf 3391845))) (node (node (node (lf 1630343) (lf 15033171985) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 6376005711) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 131954281152576) (lf 117108525670547) (lf 117108525670547)) (lf 66524279021593) (lf 66526426882133) (lf 3178761)) (node (lf 6241624093) (lf 9298023808193998979228) (lf 139103053766861) (lf 3277119)) (node (lf 93469629776035) (lf 56630687899719) (lf 892997) (lf 3473779))) (node (node (node (lf 918828892453732484) (lf 10201382936) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494582086001678942224) (lf 8781650092566125297862) (lf 811091)) (node (node (lf 711652314142883974) (lf 14228062292) (lf 711652314142883974) (lf 711652314142883974)) (lf 34638576115739) (lf 66526426767385) (lf 3277077)) (node (lf 4228128799) (lf 12819325087) (lf 69825498701911) (lf 3244363)) (node (lf 10846892702916925472774) (lf 972888033719779464) (lf 991273) (lf 3473789)))) (node (node (node (node (lf 548899) (lf 1089638) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 1053955576194228418) (lf 7584194667)) (node (node (lf 1450129) (lf 105565196386356) (lf 1450129) (lf 1450129)) (lf 29140480991253) (lf 102157552558725185994768402) (lf 210015244632158)) (node (node (lf 1269787) (lf 15033368672) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 120960977551514) (lf 3277089)) (node (lf 35736342749209) (lf 9445602263833815416992) (lf 53332555800609) (lf 3391835))) (node (node (node (lf 565253) (lf 16107044871) (lf 565253) (lf 565253)) (lf 7315365933) (lf 14832738507) (lf 139104127639725)) (node (node (lf 1220629) (lf 12483084346) (lf 1220629) (lf 1220629)) (lf 1368215) (lf 118761551593620) (lf 3219847)) (node (lf 837756402579759250) (lf 139100906021045) (lf 68725987057693) (lf 3424565)) (node (lf 8264866511433774596240) (lf 5704884293) (lf 876643) (lf 3424615))) (node (node (node (lf 6198790635083801870468) (lf 983057) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 7449731147) (lf 132507192090799)) (node (node (lf 117110136316053) (lf 13422477384) (lf 117110136316053) (lf 117110136316053)) (lf 12416622745) (lf 53332287348761) (lf 3244301)) (node (lf 12684861595) (lf 69823350956091) (lf 123709890928797) (lf 3440961)) (node (lf 3557072931) (lf 98531217785703672605851654) (lf 1603340847549022244) (lf 3375481))) (node (node (node (lf 253959) (lf 10201579544) (lf 253959) (lf 253959)) (lf 132504104607919) (lf 114912858317001) (lf 8120901689)) (node (node (lf 31338296188951) (lf 15033172054) (lf 31338296188951) (lf 31338296188951)) (lf 11584834534455803985946) (lf 123709622395033) (lf 3211543)) (node (lf 6375596059) (lf 35738356260897) (lf 69825364451415) (lf 3178833)) (node (lf 1384489) (lf 43435877294147) (lf 61030211084363) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 16912449541) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 5436448843) (lf 68726792478797)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 11363446580124630417428) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 50031738707987) (lf 16107044966) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311925) (lf 53332555817037) (lf 3162411)) (node (lf 53330676293661) (lf 6644359235) (lf 12986944728738332016672) (lf 3277149))) (node (node (node (lf 1613957) (lf 11274616849) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 15906513101) (lf 69826572574827)) (node (node (lf 46731190542357) (lf 12483280954) (lf 46731190542357) (lf 46731190542357)) (lf 35737953542169) (lf 12617996333166656897094) (lf 3326211)) (node (lf 2214830107) (lf 106115557138589) (lf 105181121517887267174711324) (lf 3178809)) (node (lf 1335331) (lf 117111747289283) (lf 6913024067) (lf 3457387))) (node (node (node (lf 368657) (lf 98966247473176) (lf 368657) (lf 368657)) (lf 11745452199) (lf 14966989007) (lf 141303419363565)) (node (node (lf 1237015) (lf 13422755912) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 53332287332425) (lf 3162383)) (node (lf 14832378013) (lf 69823216705567) (lf 139103053717661) (lf 3178821)) (node (lf 3557138469) (lf 1646665) (lf 925799) (lf 3506553))) (node (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 132506252353741) (lf 208915598770268)) (node (node (lf 84628054144109948558278664) (lf 983126) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104466222637226) (lf 51133398278219) (lf 3424537)) (node (lf 10805829787) (lf 11806208975238779568176) (lf 69825364418639) (lf 3227987)) (node (lf 97318121808009) (lf 58829979639883) (lf 61030076801099) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 5436448837) (lf 68727060930637)) (node (node (lf 3422740499) (lf 138550545711156) (lf 3422740499) (lf 3422740499)) (lf 103915996881045) (lf 12544200348022960848916) (lf 141304224555201)) (node (node (lf 87421711769747) (lf 15704457322) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 68725718605909) (lf 3309867)) (node (lf 106113677910173) (lf 13624713411) (lf 123709890896033) (lf 3408225))) (node (node (node (lf 581639) (lf 12885426193) (lf 581639) (lf 581639)) (lf 12684992677) (lf 8707854109071898132676) (lf 69826438324327)) (node (node (lf 83418980732527781374738436) (lf 119859653066816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279119897) (lf 12617996332616565440534) (lf 3482023)) (node (lf 4093911069) (lf 139100905971885) (lf 123709890977949) (lf 3440955)) (node (lf 6644129827) (lf 1630279) (lf 811077) (lf 3482023))) (node (node (node (lf 9887797121271134814212) (lf 116558433779736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 16040714443) (lf 1085498367919390896)) (node (node (lf 10256777031044682629126) (lf 123159530176596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1531963) (lf 66526426865689) (lf 3293455)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 53332690034775) (lf 3227975)) (node (lf 99517413531813) (lf 119310502125705) (lf 991345) (lf 3375485))) (node (node (node (lf 1695919) (lf 123156577386536) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 6107603027) (lf 141304224522429)) (node (node (lf 84628054252200188107194376) (lf 14630568026) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1548349) (lf 50033349713947) (lf 3195163)) (node (lf 10671579287) (lf 106115691421857) (lf 123710025195679) (lf 3473749)) (node (lf 828759099802173576) (lf 129206509478091) (lf 13355929156955920744490) (lf 12080021509))))) (node (node (node (node (node (lf 548871) (lf 15033171973) (lf 548871) (lf 548871)) (lf 58827026554915) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 663569) (lf 138549740404776) (lf 663569) (lf 663569)) (lf 31339638579221) (lf 5839151123) (lf 139104060407996)) (node (node (lf 7969822186296669536392) (lf 15033221216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504365) (lf 122060556427466) (lf 3522847)) (node (lf 14966841503) (lf 9445602264933595545760) (lf 53332690051161) (lf 3424599))) (node (node (node (lf 73733) (lf 15033171975) (lf 73733) (lf 73733)) (lf 7315267629) (lf 7315628109) (lf 132507057873101)) (node (node (lf 10403094675) (lf 12482953274) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 120960776315076) (lf 3162371)) (node (node (lf 120407194820755) (lf 1032312) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 68725987057749) (lf 3309873)) (node (lf 123708011454621) (lf 46734412128323) (lf 9445746397715736690848) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 15033573472) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 7449747535) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 12885884992) (lf 117110136283283) (lf 117110136283283)) (lf 11511308769138242289688) (lf 48934106603545) (lf 3227913)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 139103053766813) (lf 3350935)) (node (lf 1351717) (lf 56630687883331) (lf 892965) (lf 3506547))) (node (node (node (lf 253969) (lf 128653061865496) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 1712209) (lf 811059)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 32439015923739) (lf 123709622493385) (lf 3293461)) (node (lf 6375612447) (lf 864796144299262110) (lf 53332690001951) (lf 3260747)) (node (lf 96218610196643) (lf 972891882211819656) (lf 598057) (lf 3506557)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 1053962173263995074) (lf 8389501035)) (node (node (lf 1712273) (lf 116560312827956) (lf 1712273) (lf 1712273)) (lf 33538930286629) (lf 1744981) (lf 210015244632126)) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860061) (lf 122060489179290) (lf 3227941)) (node (lf 53328528793625) (lf 1597507) (lf 12986944728738600517712) (lf 3440987))) (node (node (node (lf 1122437) (lf 983047) (lf 1122437) (lf 1122437)) (lf 90673421238059478307651620) (lf 15906480331) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 128655343566906) (lf 29138736029715) (lf 29138736029715)) (lf 104465954029718) (lf 120960574849172) (lf 3227907)) (node (lf 981871590655615122) (lf 139100906021037) (lf 68725718556749) (lf 3473717)) (node (lf 8265006124671624773776) (lf 97926090784102505085681668) (lf 811075) (lf 3359083))) (node (node (node (lf 7379382255801213173892) (lf 1187960) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 7449731143) (lf 131407344681134)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (lf 12953526441) (lf 66526426882121) (lf 3260685)) (node (lf 14832345243) (lf 69823350956079) (lf 139103322218701) (lf 3522881)) (node (lf 29140078370853) (lf 113812943986883) (lf 7449927751) (lf 3408249))) (node (node (node (lf 385055) (lf 98967321215016) (lf 385055) (lf 385055)) (lf 106114751766697) (lf 132505178595529) (lf 206716306915384)) (node (node (lf 48930482233367) (lf 835670) (lf 48930482233367) (lf 48930482233367)) (lf 11584825526706189451290) (lf 123159866671256) (lf 3227927)) (node (lf 4228112407) (lf 35738356228129) (lf 52232909938719) (lf 3211601)) (node (lf 3288670245) (lf 50032947060803) (lf 61030211084331) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 1032197) (lf 1204359) (lf 1204359)) (lf 129205167022243) (lf 5167996997) (lf 68726792478765)) (node (node (lf 3422724115) (lf 12080431156) (lf 3422724115) (lf 3422724115)) (lf 11363464594523139899412) (lf 12544200349672429731908) (lf 1720444884026638398)) (node (node (lf 10404224882845128286226) (lf 983142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311917) (lf 68725987057755) (lf 3195179)) (node (lf 53330676293657) (lf 6644392003) (lf 12986944727638820388896) (lf 3318163))) (node (node (node (lf 73735) (lf 11275477032) (lf 73735) (lf 73735)) (lf 11879686309) (lf 14832738501) (lf 69826572574823)) (node (node (lf 46732801155093) (lf 109964048269376) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023605) (lf 12617996333166656897046) (lf 3350935)) (node (lf 1946378261) (lf 139101174472885) (lf 123709890978005) (lf 3277113)) (node (lf 2885984291) (lf 117111747322053) (lf 6913024035) (lf 3285391))) (node (node (node (lf 630801) (lf 102264782405656) (lf 630801) (lf 630801)) (lf 12819226795) (lf 16040730831) (lf 141303419347153)) (node (node (lf 47830433718291) (lf 13422805064) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703129) (lf 66526963769429) (lf 3211535)) (node (lf 12684861589) (lf 11732417495893935505438) (lf 8265136760400524181660) (lf 3195205)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 991335) (lf 3539321))) (node (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 132506252353737) (lf 208915598770236)) (node (node (lf 84628054252200188107210772) (lf 16912449622) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104466222637210) (lf 51133398278171) (lf 3490073)) (node (lf 10805829783) (lf 11806208975238779568160) (lf 69825364418591) (lf 3375445)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 61030076801067) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 12080021511) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 6241787981) (lf 68727060930605)) (node (node (lf 5570224147) (lf 12080627764) (lf 5570224147) (lf 5570224147)) (lf 103366442524836) (lf 12544200349672429617172) (lf 141303419248833)) (node (node (lf 102815008792731) (lf 15704506474) (lf 102815008792731) (lf 102815008792731)) (lf 95507501207548606221221916) (lf 51133398294557) (lf 3457325)) (node (lf 106113677910169) (lf 13624729795) (lf 141302345441441) (lf 3440993))) (node (node (node (lf 1122439) (lf 12886089792) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 1695823) (lf 61030076833871)) (node (node (lf 99516071190675) (lf 123158187999296) (lf 99516071190675) (lf 99516071190675)) (lf 35737953443865) (lf 1777753) (lf 3514795)) (node (lf 6241394717) (lf 139100905971869) (lf 121510733455565) (lf 3522875)) (node (lf 11208532131) (lf 43435608825923) (lf 811045) (lf 3359091))) (node (node (node (lf 1417373) (lf 10201251864) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 10268893331) (lf 14227914836) (lf 10268893331) (lf 10268893331)) (lf 34638710399027) (lf 66526963769417) (lf 3326223)) (node (lf 1302559) (lf 12953575599) (lf 69825498701915) (lf 3342663)) (node (lf 774711505958748292) (lf 119311039013061) (lf 925769) (lf 3391869))) (node (node (node (lf 927837191354318982) (lf 11275124776) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 5704933443) (lf 140754468831452)) (node (node (lf 88520954929301) (lf 128657491050586) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026805) (lf 12765570287955625001034) (lf 3244315)) (node (lf 12819095707) (lf 106115557105825) (lf 123160269373646) (lf 3490133)) (node (lf 828759099802157192) (lf 120410282221763) (lf 13355938164155175485482) (lf 12482723845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239447a84c11219 0x135c26288ec9257 0x236426588dc925b 0x2452495c92b125a) (w 0x2482497c5d70bba 0x24be49789170baa 0x24c626584cf119d 0x24c447684df1199)) (q (w 0x24ce495866e9263 0x1f8a49ac2d30211 0x1b5c03a49378d76 0x1aac3ed86d69273) (w 0x19da49dc00f00ea 0xc8417b493d862a 0x18b43158064927f 0x1d843ec876c8c5b))) (q (q (w 0x1a9c3ec86c89283 0x3a4a1c00f00ba 0x1ab436546a78d4e 0x251e36b894580ba) (w 0x1824120842f00c9 0xcc431646098c06 0x252e2a280649293 0x1e0c4a6c6c30eed)) (q (w 0x1af635e87a8929f 0x1262232c3bd08c9 0x1f843e74951815a 0x2556217867e92a7) (w 0x1eba4abc5ad0bfd 0x25663ee87af8fda 0x16b4307893d0bf2 0x16b430785f892b7)))) (q (q (q (w 0x1d843ec875492bb 0x257e123820c8ec3 0x1ab435585af001d 0x10b621689548d5b) (w 0x255613b830b0521 0x1a0238dc7b70e35 0x254c3954961866e 0x258e23e849a92a7)) (q (w 0x1b643aec7cb0eb9 0x1e1c3e987f092cb 0xac014829492cf 0x1ce24b5c27712d3) (w 0x25b617487398d86 0x19e2389c7cb0e25 0x1fb43f5496f8a2e 0x1de24b9c7cd12e3))) (q (q (w 0x1e8c39849758fc2 0x1ef43be49778efe 0x1dfa3bec49b0f52 0x25cc33747a98d7e) (w 0x25ee19c806492f3 0x1ae635c87cf0cdd 0x175c405497d8ef2 0x1cce360873292ff)) (q (w 0x1a4235cc6b90e55 0xa44b149818abe 0x1f843ef4963805a 0x19fa4c2c7cf1307) (w 0x149c24f49878aa6 0x262e1da84a69313 0xbda4c6c3050cf1 0x9d41c5498f865a))))) (q (q (q (q (w 0x1b0c3f586909323 0x12d4227868c9327 0x264e4c98728932b 0x1b5c37ec7db0df9) (w 0x1a3a4cbc0750232 0x1d324ccc69108a2 0x1bea4cdc7d10fa6 0x267639086fb8fb2)) (q (w 0x129a35dc6bb0fa1 0x267e2a487d1876e 0x1bda4d0c63d0ba5 0x18c403246f78f46) (w 0x1e963f087a49347 0x1a32395c7e10e55 0x15a42ca89a5888e 0x25364a687ea934f))) (q (q (w 0x1dfc33c86bf0fcd 0x96e12d807e8d7f 0x3f414c872b0de5 0x1dfe0158029004e) (w 0x1a344d4c9710f35 0x26b62b286909357 0x1cb24d7c9370ef5 0x18bc4d149b1926e)) (q (w 0x26d6322868c9367 0x1a1a4dbc3370d05 0x19a424d49b9865a 0x1de43f0879c9377) (w 0x120c2ae85008ef3 0x26fe18582ea937b 0x1ade03a86b70dbd 0x1b7e16a82750705)))) (q (q (q (w 0x26224e0c321053d 0x26924c4c02d0052 0x186433b4445888a 0x25fe4bf8810934b) (w 0xd5c36d87b70e89 0x2534346474580ea 0x270e3f68782929b 0x1e1a4e2c94f0969)) (q (w 0x259c25a47878fa6 0xf142b289ad138f 0x1b0c3f589ac9393 0x272e4b887dc8fd7) (w 0x25d43e749cd8cea 0x274615b866e939f 0x268e0aa843b1345 0x4224e9c4ed0b4d))) (q (q (w 0x252a4eac2db0352 0x157c480494b8a8e 0x1a0419c894a93af 0xcec34149d98cfe) (w 0x18bc4a5806513b7 0xeea4a5c9d90c62 0xcec4bd4437886e 0x1a042aa89b292f7)) (q (w 0x18bc4c349dd8d06 0x261e34d89dd12f6 0x277e1ce842b0775 0x250a349c34d0d25) (w 0x44408a83f707e2 0x814105850109fe 0x1b743cb87b893c3 0x19e236ec0750c92)))))) (q (q (q (q (q (w 0x183c33a47b9862a 0x27961e284b493c7 0x279e1a382fd0711 0x1262353c6a90d4d) (w 0xaf433746a9816e 0x27ae2e4849a93d3 0xa42364c6c900b9 0x27b615b827705fe)) (q (w 0x17fc2fd841b07f1 0x251e4a380748837 0x1f6c35549ef832a 0x27c630786768d57) (w 0x27ce23f84811285 0x1a9a4fac5e5109d 0xb241c649f7890a 0x24de49b87a693f3))) (q (q (w 0x17324fdc9af0cf5 0x1594346477d8efa 0x1b06360874e93fb 0x16523a7c7f706ee) (w 0x11ec24c49ff831e 0x280e1a386909403 0x1a32502c5410a0d 0x11ec24b4a078c6a)) (q (w 0x282e17e82909413 0x125a506c6330cb9 0x270c3e64a0f8756 0x284e4a784b69423) (w 0xa5250ac1970b21 0x1e6c2c84a1783a6 0x2802361c7830d86 0x253c24b4783938a)))) (q (q (q (w 0x11ec1e283ab096a 0x1e143f087c0929f 0x1374161866e938b 0x25f64be84989433) (w 0x286e3fa87a9092d 0xa523d6c7d30f59 0x136450a4a1d816e 0x25964b28074943f)) (q (w 0x14021b6c36d0b21 0x74c1484a21821a 0x28964c1879c9447 0x1a32513c5910cf2) (w 0x28ae33a8a299396 0x19e2516c9cb0cf1 0x25642fd4a2f8616 0x1e863d187a092b3))) (q (q (w 0x1d2518c9a90b21 0xd3434746d98db2 0x273e4e784969467 0x1a3237ac7d30de9) (w 0x28d63c487a30fea 0x1dea3d3c7d30f4d 0x3a4500477b8fa6 0x28e613b8290946f)) (q (w 0x36c36d87b70de1 0xd42574a3b80ea 0x271425a4a3d8062 0x55c4d949c58cd6) (w 0xe742064a3f8062 0x1b563ec86d49483 0x290e2d585ad1225 0x283a522c2390681))))) (q (q (q (q (w 0x22a426ac4d508fa 0x283e45288a31156 0x19aa12dc04304b5 0x130450447c18f82) (w 0x29260c38366948f 0x158c2ca84430969 0x153c2a880648ac7 0x15542a980649497)) (q (w 0x293e2bb8690949b 0x14b433c813d0b21 0x12ea09ec7e30f3e 0x192508c66f1422) (w 0x141c120814d085a 0x15043418a518a16 0xbd40a6860894a7 0x175c46f460985f6))) (q (q (w 0x1a7c23b866094ab 0x296610082fa94af 0x5260ba81490359 0x3ea52dca5511c9) (w 0x18f43464a5d89c6 0x1f843ef867694bf 0x298602583e88fbf 0x412531c5170ce9)) (q (w 0x7040f04a658096 0x29a6193868094cf 0x1d623abc7db0ead 0x1aac00747598f96) (w 0x196c21a86608d57 0x29ae28b88da886b 0x15b4536c4830969 0x1743cb86d094df)))) (q (q (q (w 0x29c60a182928da3 0x29ce059831d0525 0x17253ac56b0d21 0x19d418e831b0a56) (w 0xc7433c4a778cee 0x180253dc52d14f3 0x1b5403a4a7d87fa 0x29fe10982f48dab)) (q (w 0x2a06313862900c9 0x268e34089a30d05 0x169207bc0af01ed 0x120c46c4a8388ea) (w 0x2a1e0c082f6950b 0x1723efc7df0f9d 0x1b2c53b86170c2a 0x190403a86d70fb6))) (q (q (w 0x1f843d8461794f6 0x1b5e3e9872c8d97 0x25e44fe472d8522 0x29de025810a8f63) (w 0x2a263f186bb0cdd 0x1ed23efc7df0cdd 0x12c1f347b58f7a 0x196c22b86629517)) (q (w 0x118c22a866088af 0x2a3602581088cc3 0x2a3e0cb82b506ed 0x29024efc03513bd) (w 0x22c0a44a418856 0x77e01981de8293 0xee20f0c03303c1 0xd41dd43b9806a))))))) (q (q (q (q (q (q (w 0x6be04581ae8777 0x6b2072c04101c9 0x87c4af41ad8116 0x13e01f804e843f) (w 0x1320d9c08b0365 0x22c0d8404d807e 0x6ae04581aa8363 0x342069c03101a5)) (q (w 0x23c23c40318062 0xfe01f8050811f 0xf4a028c04507a1 0xd421b40d1808a) (w 0xf461188a66806b 0x12205dc0290175 0x21c2354049804e 0xebe01683ae87a7))) (q (q (w 0xf2a1e6c03d0799 0xec0f243cb807a 0x36e01c80da8077 0x75a06ec03901b9) (w 0xa405e41d78056 0x66e041819a817b 0x9920ccc0830331 0x132c4e841e5810a)) (q (w 0x10de2d989a084cb 0x268a235c69b1295 0x24cc48644798116 0x1abe357800e9267) (w 0x3a358c6b1001d 0x1ad400746b38d66 0x1ad6367805c801f 0x172366c6cd00b9)))) (q (q (q (w 0x1b6c03a405d8da6 0x1b3e381814680eb 0x5ca0a3c705028d 0x1c7c11741738e0e) (w 0xe663a98398845f 0x1232214c76b0851 0x1dcc24646d38eea 0x1b6e3e2866a891b)) (q (w 0x19aa381c7bf0cd5 0x1f1c33547058f86 0x19ae3e4866a8e0f 0x1e22117c7bd045d) (w 0x1e8c3c8471f8f46 0x1be63a886f88ea7 0x51a39fc7510e7d 0x1d440b941478ea2))) (q (q (w 0x1d463f6878a82e7 0x1cea381c7ed0e05 0x1f843c6473b8fc2 0x10a63f084288ed7) (w 0xe623b9c7e10f81 0x1f4c38243998fa6 0x1bae3ec86ea8e0b 0x123238ac7d90e29)) (q (w 0x1f6c370448d8fb2 0x1c5e3ed87168dc3 0x1b1a3b1c7db0ec5 0x1f2c37146c78f96) (w 0x1bbe3e586ee8dc7 0x1aba387c7cb0e1d 0x1f2c36946af8f96 0x1c963db87248da7))))) (q (q (q (q (w 0x1ac23b3c7b70ecd 0x1edc35a46b18f6e 0x1d63db80748d6b 0x1aca373c7970dcd) (w 0x1d1c37446b38f2e 0x3e3a3800e8dd3 0x8a02ec74700b9 0x10c01140418082)) (q (w 0x11602280228087 0x8a03bc0770045 0x20c401147479056 0x5e00b807e8047) (w 0x1fa00cc01900fd 0xdc024401b8036 0xbc02740498102 0x136017804c809f))) (q (q (w 0xf42017c02f007d 0x20343a340338066 0x8e4098022807f 0x288a03fc4c3129d) (w 0x25521e8c2770566 0x1334435474783a6 0x217a3bac90d11ea 0x218a3c4c4cb09c6)) (q (w 0x1e263c488ed09a6 0x1e2e409884f00c9 0x1dd2017c089005d 0x138446a40898f12) (w 0x216a3bac90d10d6 0x218a3c4c8cf09c6 0x1dd43c484df09ca 0x160403d857e89bf)))) (q (q (q (w 0x16060c0812c8aff 0xe823bac1970b25 0x180a3c4c45f08b6 0x22223c6c2171502) (w 0x145c48247918bca 0xcd415047979222 0xf7c32e47a3819e 0x1ede2eb88ee87bf)) (q (w 0x21f43dec4cb10f1 0x18223dfc66f0bca 0x17844624609842e 0x117c1f347c190e6) (w 0x145c48047c388aa 0x157448247c5921a 0x23aa3e3c91111f2 0x23b23e4c55f0aca))) (q (q (w 0x1f1c3e488fb0ada 0xf4617f83d08f8f 0x144c3e4c2e10a01 0x11ec13b81d30522) (w 0x223445f88bb117a 0x1a441a688b910e6 0x1f34395876b12e2 0x22323e5c66f0f9e)) (q (w 0x21ba3e9c8730576 0x1f4e3e982c1056e 0x14944a347cb8f96 0x12da3ecc591134e) (w 0x1b8405d47db8906 0x4ec04a80e91272 0x164428084b7089e 0x144c23e84b50932)))))) (q (q (q (q (q (w 0x207c41c88931122 0x24ea3f0c88f112a 0x110449d47ed8b62 0x16bc2d8858f012a) (w 0x1e8424c850109fe 0x1f544ba876b0ee6 0x26ca406c5130f9e 0x62c32c83870676)) (q (w 0x207e2c7859108ce 0x1dec38285bd092d 0x220c40f879f1057 0x20dc34686330bba) (w 0x1fc240fc5130ff6 0x120c289881f1056 0x21bc43c887b04ee 0x179443e888710ee))) (q (q (w 0x1bf449c481f8f96 0x20c62f288709057 0x264c1e8481f903e 0x16b41fd4839869a) (w 0x1d4438184ff0b5e 0x25ec51c84130e52 0x24e41c3876305fa 0x163c2c884450316)) (q (w 0x1a441a9835504ee 0x1dac3e48a389127 0x224c3cf879d0dae 0x1dec3c747c98d22) (w 0x4d409d85010932 0x111403a870d0332 0x11f4289858f0b22 0x254227893a9127)))) (q (q (q (w 0x12d42d785b10a02 0x1e1c382876b0932 0x224c3cf879d0ef6 0xd541a987c90572) (w 0x144c0e986910d1a 0x1f2641c827708fa 0x44c467c7090331 0x25409b80b70d4e)) (q (w 0x16bc2d885010b22 0x1dac3d0849911d7 0x1fbc3fa877b0e0a 0x20e446387c90fe2) (w 0x226c289847d04ee 0x2404459892511ea 0x2434442882f109a 0x23944088813109e))) (q (q (w 0x249a40fc92b103e 0x224c43049058f22 0x20ce40d883310c6 0x20cc449c0b7142d) (w 0x1fb62d787ec9067 0xa543b9844f015e 0x21740e98483096a 0x210441288db11b2)) (q (w 0x2096346872b1066 0x21e443d84831019 0x21f443b8835103a 0x1f8413b896b104a) (w 0x1a44346835506a6 0x1dac4e189710f42 0x1f343ea89750e56 0xac4168866f0f9e))))) (q (q (q (q (w 0x24ac3e58369103e 0x1f2e41889050f8e 0x2dc14a89771401 0x1f2415882d110d6) (w 0x20bc42788131022 0x9dc28981d3109a 0x1f264598839118e 0x1dac3d088eb1401)) (q (w 0x1fbc3fa877b0e0a 0x9dc41c87c90fe2 0x23d444d851308fa 0x20bc48088b3124a) (w 0x2394408890d110a 0x24ac3e389050f96 0x1f2e2f288788f93 0x125a3f0c5db122d))) (q (q (w 0x207e292880d875a 0x2c418386a70d92 0x28e42d785b10172 0x25d43958773052a) (w 0x3c3af482584ee 0x112601e8449079a 0x20ce0cc86b50e19 0x28ea420c7730fdd)) (q (w 0x16dc1e648db86a6 0x1a0c19d862c8b6f 0x16c422448eb8cfe 0x176c224494b8b56) (w 0x11264a5877304fa 0xf32117c613045d 0x283c24b83d50752 0x22a423e88ab0a26)))) (q (q (q (w 0x4d408b494f914a 0xf4a4afc1630136 0x253c1ea83ad0c6e 0x1e3c3bd8a0f092e) (w 0x1dc4380895f0a02 0x94c35b80750ebe 0x1a44346844302c6 0x12d425b858f0b22)) (q (w 0x20843c2879d0fde 0x22a423e85131076 0x20ee45288ab0982 0x45c13c86af0dfd) (w 0x12dc4a581690ee6 0x20ac08b4169896a 0x1ebc4f085fa929f 0x2c40b447af8ea2))) (q (q (w 0x13fc1ea83a90172 0x283c5238a010a02 0x1fc44ba876b0f0e 0x1304348883b08fa) (w 0x222c45488a70a26 0x229445a87ff1042 0x24320b4c7c71156 0x20ee43e88218bca)) (q (w 0x21ec454c5e51201 0x25de13b877292bf 0x1126224894b10de 0x11224a5c7cb11e9) (w 0x125c04983930756 0x258c289849909fe 0x179447244498ed6 0x11244c9c87712c7)))))))) (q (q (q (q (q (q (q (w 0x252c24184b5096e 0x1dec3c3883b12be 0x241434887f10fde 0x5a63e381691256) (w 0x226a224c5e510fd 0x5a24d0c86f0bca 0x1a020b4c7c9068e 0x154c3e4c62d12f6)) (q (w 0x16524d1c8eb0aaa 0xf32043c0870106 0xd4c346844f12ca 0x18943e04965807a) (w 0x66415c8a388f83 0x268c46442e185c2 0x206640c8851123e 0x28e404982b90179))) (q (q (w 0x14543648307052e 0xb82428c2770a32 0x214428085910222 0x1d436a86e50e1a) (w 0xf41a9868d089e 0x1b32170c16f010e 0x281c44148518dc6 0x283e08a894293a3)) (q (w 0xc041318205045d 0x16b43b941d183a2 0x1efc4d187cf1212 0x20e424182bb117e) (w 0x211c43e88fb121a 0x9dc3e389111012 0x12d417084b6845f 0x1dac50bc9c30f42)))) (q (q (q (w 0x1f3c3e687d50e56 0x247440782bb0f7e 0x179c4b24a238d22 0x1e143ce84b5010e) (w 0xd542d785ab0cca 0x285c3ea49658d22 0x204c15d87bf0f9a 0x282a012c691004a)) (q (w 0x23442783890576 0x1dac01289a30116 0x123c51189650e56 0x74c2d6866504ee) (w 0x9634883471072 0x204c42789a31239 0x1efc4b980248117 0x16b404582bb0996))) (q (q (w 0x12dc1708690804b 0x270c4b887a1096a 0x1f343ea872b0ed6 0x132c3df808d8f9e) (w 0x9446388010576 0x199424781d31072 0xd343f587cc804b 0x268c3e988730f7e)) (q (w 0x20dc3fd88851102 0x992012c5ad004a 0x222440c83d112a6 0x20e445e42e1924e) (w 0x21ec42188ff1346 0x16b41708025100a 0x1efa012c22f0f8e 0x261c490422f8576))))) (q (q (q (q (w 0x213c409808b140e 0x1c0c3e6822f118e 0x1dcc3f78691069a 0x21fa170c2770906) (w 0xb843dfc8850bae 0x249c117888885c3 0x120c38187cd05c2 0xd4c4a342e184ee)) (q (w 0xb844af47eb86aa 0x252c4d087c7004a 0x74c41c808c804b 0x24a424184cb045e) (w 0x249440a88f7110e 0x94481890f113a 0xb740b4848f0f8e 0x1dcc3f7868c804b))) (q (q (w 0x1bfa046c5b30c7a 0x58408c80bd0dc6 0x2a3c1bb8135012a 0x1fda0b4c29305d6) (w 0x26b4547822f8d82 0x2016289849885c3 0x1cf43c789e105d1 0x20663d0858e902b)) (q (w 0x73e18381cf0521 0x21fc183c2bb0cdd 0x20a44a34843922e 0x122c35748499092) (w 0x1aa626c86a88917 0x22f623f84810d4d 0xaec0e7c277039d 0x14a4292894491ef)))) (q (q (q (w 0x24a60e9882491ff 0x29022c0c0a70b01 0x18b4340494b88b6 0x15142a387c892bf) (w 0x294433f47c991d6 0x93c4cb48eb8d06 0xd3417f816892cb 0x1cec3f886d704ee)) (q (w 0x5a63fb86c10fde 0x19bc05684bf0955 0x265e36b86bb0526 0x268c23589d11101) (w 0x156c348834d10e6 0x150451e883711d6 0x14342c084ae9347 0xcec4bd842d0872))) (q (q (w 0x268c3f889970fa6 0xb7441b888511d6 0xbf433f8a3d04ee 0x28e219dc5410d06) (w 0xbf43f886d703a6 0x29022c0c5410d06 0x1434257845b0f82 0xd04475814d02ae)) (q (w 0x19fc1208a3d107e 0x24823e0c5410d06 0x213c045846b140e 0x1f042f28541147a) (w 0xcec16e8691069a 0x156c4fa8a528117 0x19fc51e85810116 0x24822c0c33b0a82)))))) (q (q (q (q (q (w 0x213c463846b0bc2 0xcec2c082bb0566 0x24144c98541147a 0x16062f289248677) (w 0x83c17780950231 0x221a3e0c6fd0e2e 0x4dc17545818b02 0x5c021483f8526)) (q (w 0xcec2c049938036 0x91c415433b804a 0xa4c1ba80950232 0xd3417f82eb05d2) (w 0x1cec3f886d704ee 0x20ae3fb86c10fde 0x9dc18480b90525 0x1f263e488809347))) (q (q (w 0x10a24e8c47b0e09 0x14941f6861b08d2 0x1c9435a83a903ca 0x46437f87010d5e) (w 0xa4c0398095036e 0xdd417582e91472 0x9dc1a682ff1056 0x1fdc36087ef0e76)) (q (w 0x1ce3f886d71346 0xfb617f819106ed 0x1f22214c47b096d 0x20dc23588830c6a) (w 0x75403944698ff6 0x20d42798a3907da 0xbfc1a6881d0ff2 0x1fdc36087f10dae)))) (q (q (q (w 0xfb62a389da80e7 0x142a30dc5ad11e1 0x2c44b24725821a 0x268c14982eb05d2) (w 0x15ac2b4872b0e76 0x19bc34786910f9e 0x135c1a682ff00e6 0x20d440e888510e6)) (q (w 0x28e2039c27709e6 0xd3417f837503de 0x1fc436b87f70d82 0x20ae26b866e8f93) (w 0x1fc435d87c9118e 0x27d6222858e8f93 0x1c2438586d511fe 0x282c44981989417))) (q (q (w 0x1e844d181cf0fb2 0x19bc3e787d50e56 0x20f4411880109ae 0xd541a9834d118e) (w 0x1f663e482770d22 0x23d241ec1d300e5 0x1d2c1bb858b0cde 0x28e4399872b0fae)) (q (w 0x1cc3ec8565107a 0x125a2c5c34d05fe 0x25f21d3c47f074e 0x231a3ecc4810162) (w 0x1ce039858b0bca 0x23fc1d387d90d5d 0x1b5436c89390d92 0x1a3c2b5856906a6))))) (q (q (q (q (w 0x1f344b889750d1a 0x19bc3e7872b1346 0x7540e6846909ae 0x11a640e87f9106a) (w 0x12542e6860b13b1 0xa5441284958cca 0x1f3c3d2872b08d2 0x207444284d70cde)) (q (w 0x20d441b87f90ff6 0x125414a446984ee 0x1fbc3d386d71252 0x204c40882770fe2) (w 0x1256426882f109e 0x18ec48e86251241 0xbf449c86850c86 0x20440e78a3911fe))) (q (q (w 0x162e288884d105e 0x74c24a89ad11e9 0x23d2342c48f1256 0x284c52347d98aca) (w 0x23d41d680db08f6 0x162c36480b1016e 0x9dc4d181cf052a 0x24722c5c84d1022)) (q (w 0x17841e947fb8b5a 0x126c2de8702904b 0x16c42d786af0162 0x1ea447a847b0e06) (w 0x1bbc2c587290e62 0x204413b86d50db2 0x1f64346884d105e 0x24822c5c1d3092a)))) (q (q (q (w 0x1a342c5863908d6 0x204c0e984950fb2 0xd541a9892b109e 0x11a42f2848f0d0a) (w 0x16ac48b407380e6 0x11ec24ac77308d3 0x24aa2c5c7ef11ea 0x18d448e45bd891e)) (q (w 0x11ac4ec89210c5a 0x1a34427881307da 0x231c13b87d90b16 0x1ce03982bb0566) (w 0x21d21f6c5dd1105 0x159443c458b8bc6 0x241403987be8c73 0x236a039c33b004a))) (q (q (w 0x70c10c433b86aa 0x1a1604d80dc8387 0x11fe23f84810d55 0x242a039c0730b01) (w 0x211c404846b0bc2 0x2804211849a906f 0x15e405b84c7090e 0x1bf43cc819b0232)) (q (w 0x24e435b87090d92 0x114409a82630daa 0xddc1ba816d049e 0xbac174868f0d22) (w 0x1ce44b887a90e96 0x9dc39487310e56 0xf4415982ff069a 0x209c2798837117e))))))) (q (q (q (q (q (q (w 0x244443e8845100e 0x22c4cb87f0826b 0x243417e855b0576 0x23742a0868311d6) (w 0x2024423887d026a 0x9dc0398911121e 0x15942144025804a 0x22e2d886ac80e7)) (q (w 0x4d636483a70d55 0x24e2012c0251341 0x27d209ac6d5026a 0x4d609a819b8ad2) (w 0x20ac417884d0b7a 0x25a414981c90162 0xc2c51c89a3039e 0x1dec1a9835504ee))) (q (q (w 0x25c43f186bb0dae 0x28bc3f387a10fba 0x4cc0cc42638a4e 0x1b5411c87090686) (w 0x62c22383870716 0xe9e2c8868d0b1e 0x213446385bd0fb2 0xac415d82b9105e)) (q (w 0x1f9c4b887a104c6 0xb742938a2f0fba 0xd4c1aa83470ce2 0x83c1774263869a) (w 0x1c542dc811907a3 0x1b3435787030df6 0x72405884930d92 0x28e44d18293084e)))) (q (q (q (w 0x1cec517867711ee 0x1f3c3e689830e56 0x24cc15d82770616 0x201c422890d0576) (w 0x123c2798263104e 0xe9a131c35306aa 0x19bc4f482b10c72 0x1f9c35d89710f42)) (q (w 0x135c51787e30fba 0x207444288730a4e 0xb74131887d106a 0xd4c1aa83470ce2) (w 0x1b5c3a34263869a 0x28bc2bcc7e3088f 0x26d2356c5270b73 0x12d23a3c575138e))) (q (q (w 0x15d44ca4799889e 0x98e13180248aeb 0x21340e480b10269 0x268c0e78293105e) (w 0x9dc185882b1472 0x1f744b886bb0dae 0x1dec4c487e70f42 0x4d62938a2f0fc6)) (q (w 0x120624080b10931 0x126423fc1c908fd 0x120408c80b9052e 0x20bc42689390dfa) (w 0xc2c4c481350576 0x1f8c36b877b04ee 0x13cc4958527145e 0x15ac31c8809891e))))) (q (q (q (q (w 0x1a3c348824f0ad2 0x1ce44b882eb05d2 0x20de2938a2f0fba 0x1ca241ec2770616) (w 0x21160e7822312da 0x93c17484470e79 0x1fc2423c2770616 0x20ea43ac691088e)) (q (w 0x98e0128263107a 0x1ab441ec2bb124d 0x9413189111112 0x11140cc859484c7) (w 0x1d438485690d5b 0x1fc43cf87010df6 0x1c2c35689389127 0x2512356c7f10f3e))) (q (q (w 0x1c0408c48db8c46 0x73c14986b5012a 0x179447a48eb84ee 0x121c04d84b691ef) (w 0xbbc4e181190137 0x25140e782230e52 0xd5413b88930d5a 0x159439e834d06a6)) (q (w 0x242e4da89169127 0x188c494c9451272 0xd5427988930996 0xc2c33b8a7b06a6) (w 0x1fc42b28a2f0a56 0x20bc2658a109127 0x1ae2499c03d0072 0x224c40889690996)))) (q (q (q (w 0x23dc13b85651266 0x83c30b868c8d73 0xbbc49c871d0ad2 0x23ac0e489450da2) (w 0x9dc1858a39039e 0x14ac53d835306aa 0x224e3f8873d145e 0x2514111872505dd)) (q (w 0xc2c2ad85691272 0x1c961a9835504ee 0x4642dd80a30e05 0x1c04301820105de) (w 0xd5427982770d6a 0x1a34319873d0c16 0x185c48e86230fe2 0xd5433787250d1a))) (q (q (w 0x14ac2888a7b06a6 0x1cf41858677145e 0x1ccc3eb87290fe2 0x2222ddc4f31126) (w 0x16ee35c85bb01ce 0x1c7434685ef041d 0x3ec36882ef0b12 0x1cac37b81cf11d6)) (q (w 0x138c33787cf0faa 0xe40028037105e 0xd5427982770b76 0xc2c33b8a7b06a6) (w 0x1fc439e8a2f0a56 0x1bdc07c40fb8d72 0x25fc07d45bb8e62 0x1ae62f2884c81f7)))))) (q (q (q (q (q (w 0x3ee35c844701f5 0x25438285f705dd 0x1b943e080bd0132 0x3ea223c0751272) (w 0x1a1407b40fb8af2 0x251411182ef0232 0x24e43bf87010de2 0x15a42b2858900ea)) (q (w 0x3de1a9835504ee 0x16522bcc5f1041d 0x66c222852b1066 0x14ac46d45f18ad2) (w 0x4f43568a2f0cee 0xd4c1aa830b0fc6 0x21344178811069a 0x24c25d46858fb2))) (q (q (w 0x24e4372844f017a 0x188c14b89450d6a 0xd5413b88f503a6 0x2134417881106a6) (w 0x1a143c386d70fb2 0x19dc517852b14f6 0x121c2b147258616 0x24e43728199017a)) (q (w 0xa5c4a286b50e16 0x204447a81d30c46 0xaec15c884d105e 0x25c4392868c8e63) (w 0x19dc29587310f36 0x9dc1858a2f14f6 0x1f641a6835306aa 0xae434287870dae)))) (q (q (q (w 0x176c42147258576 0xae4342c6850d76 0x1cc601280fb0576 0x2f4004809507a1) (w 0x1fbc36b873b052e 0x1b9438a890b0fe2 0x251435a86c91272 0x14ac0e989f10c46)) (q (w 0xc2c5178a7b0cee 0x20441a9835504ee 0xf463ec884d105e 0x2f23bfc63d122d) (w 0x1d422386e50012 0x1f060e98296888f 0x13cc13b890b088e 0x2134417835306aa))) (q (q (w 0xae43ec868d0dae 0x24a2421c05b0576 0x14fc2a18065043a 0x20bc42788131022) (w 0x12aa449c7d9109a 0x12fc0e98297015a 0xd54421889291ef 0x210e15d88e506a6)) (q (w 0xa5c09d88250b25 0x242c35b877103a6 0x210c47a80590992 0x25c43d088f70a22) (w 0x1f743f386d70e72 0x1f6439883d10fc6 0xc2c472882f109a 0xaec1a9835504ee))))) (q (q (q (q (w 0x9413180fb0572 0x121c06d84ba87a3 0x1cc62ca85630886 0x17c64a285f11271) (w 0x24e0498487096d 0x2f2412c9370ced 0x17c2421c2970126 0x19dc51c852b0456)) (q (w 0x25c43d08a2f14f6 0x1f343ea89830e56 0x1ef4185866f0f9e 0x17c640e87f9106a) (w 0x46417781cd041d 0x1a3438087150c2e 0x2bc07b86b50d92 0x28e4149852b0456))) (q (q (w 0x1bdc5178a7b0cee 0x260c395873b12e2 0x19bc3e787cd0faa 0x9dc18585f109c6) (w 0x20d41a6835306aa 0x36a07bc81d0ff2 0x113c25d84b5013e 0x1bb435689390f0e)) (q (w 0x1fe441a887911b6 0x185e53d8639103a 0x1c2c49c81990e61 0x8ac42146ad8dda) (w 0x21e435686e1128a 0x1fd436b87870f42 0x14ac30b868d0fe2 0xc2c5178a7b0cee)))) (q (q (q (w 0x20743fc883504ee 0x27c19d46178c72 0xf4c1ec84bb096a 0x1dc40cc85950ca6) (w 0xd5403a86b70e1a 0x36a04fc34d06a6 0x12d438484870dd6 0x269c22781990976)) (q (w 0x14b443c809f813e 0x1e8434683a70a56 0x1f743f3878712e2 0x19c416e86170fc6) (w 0x20d41a98355068e 0x18e41a68873103a 0x3dc15882bd0f7a 0x941e8888509e6))) (q (q (w 0x15ac47543d184c6 0x29ec17586910a56 0x1cac39d8971145e 0xc2c3e787cd1306) (w 0x214405e43d984ee 0x1ab613b88448ca7 0x1b5c39d88eb05d5 0x211c34787f10fde)) (q (w 0x14ac35689451272 0x9dc1858a2f0cee 0x2592356c5690ad6 0xbac174868f015e) (w 0x1b5c39c89710526 0xc2c35687e30fba 0x1bae2b4856b04ee 0x1f7436b8739107d))))))))) (q (q (q (q (q (q (q (q (w 0x20ba376ca7b0fc6 0x161c1ec86ad0cde 0x21d42b28803145e 0x21321ecc4f30d72) (w 0x1bac041808114ba 0x17dc38286d3000e 0x1c6c05e80dd041e 0x1bfc38086e30dde)) (q (w 0x254127856b0232 0x26b434786910392 0x73c14982eb05d2 0x1ce44b889691472) (w 0x1f8c3ee86f50dae 0x13cc13b830b07b2 0x20627189e8800f 0x37613b830b0dd9))) (q (q (w 0x6401141cf800e 0xa5c04a80bc87b3 0x213436686e303a6 0x14ac11185f79022) (w 0xc2c5178a7b0cee 0xbac174898304ee 0x1fc43f786d70e76 0xaec15c87d90d22)) (q (w 0x73e13b830b039e 0x4644f8806f041d 0x1b4435a871d0e02 0x8840db80950a56) (w 0xa4c51782eb05d2 0x1b5c4c1873b1472 0x18e434887f10fde 0x20d413b830b01ba)))) (q (q (q (w 0x171c14b46ad8ff2 0x1ae2369c0950d73 0x1ae615e86d3017a 0x88c36686e3110a) (w 0x19dc17582e90a56 0x260c39d8a2f14f6 0x1a443f887ef0dae 0x20d43fc86ad0c72)) (q (w 0x9418583d1039e 0x73e13184f304ee 0x98e29986b50f29 0x73e48281cf1075) (w 0x2c422683971275 0x1a3427f87050392 0x157c23e8a390526 0x213436b875112e2))) (q (q (w 0x1f744808811105e 0x4d451784d70fc6 0xd5413b830b0a4e 0x16e209ac96306a6) (w 0x275c34841c98a2e 0x1f7435d89711056 0xf462938a2f0fc6 0x157c51789cb0d21)) (q (w 0x55408545338a2e 0x7260e488a88d5b 0x164436a813b119d 0x92369c0870336) (w 0x72641081cf0392 0x21f433784e30be1 0x1f8c35d88850be3 0x28bc1aa8353069a))))) (q (q (q (q (w 0x21f443d85170a66 0x7260e780250392 0xfec0cc84150b25 0x1adc03a87690e1a) (w 0x11342fa83970222 0x1e8427f85010d1a 0x1f9c382875112e2 0x157c51787e30fba)) (q (w 0x1f14417884d08fa 0xd5413b88e51202 0x149c53545f586a6 0x1d742db84bc8dd7) (w 0x24e436c833b0d56 0x14042268397022a 0x120c264870509fe 0x1e8434683a711ea))) (q (q (w 0x1f9c3c3875112e2 0x231c51787e30fba 0x1f14408882f109a 0x9dc16e86711202) (w 0x1f641a98355068e 0xaec15c8025039e 0x24340e482b10566 0x240219dc1c90576)) (q (w 0xaec19d890d0a66 0xcee0e481cf004a 0xac415e87bd074d 0x21ec2af881d106a) (w 0x1e84442887310fa 0xd343ee87e712e2 0x28bc1a3835506a6 0x21f443d85170a66)))) (q (q (q (w 0x9433881c90676 0x16e20e4c1cf05ba 0x222441e88890f2e 0x9601281cf0392) (w 0xc140e4c19706ed 0x11343f68704839f 0x140427f811505ca 0xcee3f187dd0ea2)) (q (w 0x251a1cbc6230ced 0x163c0cd830d0842 0xd4c1aa86790cea 0x944d043a78d22) (w 0x73e1a681ce804b 0x16de1aa83531271 0xc3433b822305d1 0x248431b89168ddb))) (q (q (w 0x251231bc8c70d36 0x18dc49246ef884e 0xc261848a708c6f 0xba4058816d12c9) (w 0x5b613b829305d6 0x1f2a37bc5e510f9 0x9dc18446ff8aca 0x1bfe37f87d88613)) (q (w 0x1c2e0a580a70061 0x107e2ca841f0b21 0x1c360cc80750e19 0xfb238dc1810a19) (w 0x1e5e43987318d36 0x1a441a680250bca 0x179444347cb8dfe 0xd3431b87cb0fdb)))))) (q (q (q (q (q (w 0x9437f86910d1a 0x9943cb46379076 0x1fc435d85e510f2 0x24842f0888484cb) (w 0x231c3cbc69b0dff 0x1f2c15981688f97 0x99424784f3110a 0x5a62c080250c6e)) (q (w 0x79405e86e70e4d 0x8940888115048e 0xbac17483750526 0x1f4c1a682ff13da) (w 0x9dc441869b10e6 0x1fbc39d87f10dae 0x21ec2ee87f70d82 0x20424780250bca))) (q (q (w 0x18dc3f886bb02d2 0x20e446341698fda 0x221401286ff0d36 0x1f62132c169124a) (w 0x1f4a0b4c26502d2 0x21dc26b866f0e62 0x9963f886bb0bca 0x221c47384d7060d)) (q (w 0x9963f886bb04ca 0x221447287970f91 0x18dc0b48265124a 0xacc3e54307804a) (w 0x9944428925060e 0x20ec31b802502d2 0x123c07d800682d3 0x4d2003c0fb01ba)))) (q (q (q (w 0x26b443c40dd81f6 0x17c207bc4f301ee 0xd541a987e30d76 0x21ec28b8533145e) (w 0x1a8c1b485e501ee 0x3de01281690ce2 0x260c4aa85c70ced 0x3dc3f887ef0dae)) (q (w 0x27a07bc1690616 0x1f8c3f387870f42 0x14b443c84cb0c2e 0x123c40e88350a56) (w 0x1a441a983550d1a 0x1642f183d2813f 0x1b54384876d0332 0xd540cd858f0b22))) (q (q (w 0x19b407dc69106a6 0x27c51787e70f42 0xaf440e88350ca2 0x185a04fc2bb0c72) (w 0x123c1aa83530f7a 0x1b3437186b8826b 0x14ac09a86ed05d6 0x1cec5178a7b0cee)) (q (w 0x1fc43f786d71306 0xaf41858277013e 0x123c15d87f9106a 0x19c435086a306d2) (w 0x27e07b802502d2 0x25c43d0863901f5 0x135c51787dd0fce 0x207404f88770a4e))))) (q (q (q (q (w 0x3dc15d82bd106a 0x1a8432886a306d2 0x1bdc01281690ce2 0x1c3e285b8813f) (w 0xf42003c90d110a 0x1c06e88e5106e 0x2434442830b04ee 0x1f643428690800f)) (q (w 0x221400382b9121a 0x16da06ec09f02d2 0x19dc31189451216 0x3de426882f1022) (w 0x3dc3f186d711ed 0x1444295852d01ba 0x1f64348830b04ee 0x27c4428169121a))) (q (q (w 0x9dc36987c081bb 0x1a441a98355105e 0xe0c119860281ef 0x164c48e818b1502) (w 0x213c40984450c82 0x1a343198691068e 0xf4c2c940fb84e6 0x111c3b680590276)) (q (w 0x74c14b80fb0daa 0x1e2c47a821d0992 0x3dc47b853f0a86 0x1f9c36b87390f42) (w 0x37451787e30fba 0x1a44346835506a6 0x19441b4830b04ee 0xac4426882f0d42)))) (q (q (q (w 0x243415c87d9091e 0x9433886a3000e 0x13cc04f888502d2 0x9dc47b872481bb) (w 0xc2c3f886d7091e 0x260c5178511121a 0x221400380dd0fde 0xbaa07bc09f02d2)) (q (w 0x14ac07b86ed0bee 0x260c39d8a2f14f6 0x3743f887ef0dae 0xae4247830b04ee) (w 0x22140b48007121a 0x120c19d40dd813e 0x1f744b888f50d1a 0x14cc517835506a6))) (q (q (w 0x1f6406e89010f8a 0x21344178811121a 0x16da06ec09f02d2 0x66c14b849908fe) (w 0xd4c3ec85bd0da6 0x2044486827706aa 0x202207bc84d105e 0xba44cc856b049e)) (q (w 0x3dc348868f05d6 0x1b5c3bd830b04ee 0x1f744b887390fc6 0x149c51787e70f42) (w 0x17d429940f7921a 0x37447280f71202 0x221448680070572 0x19c43518369013e))))))) (q (q (q (q (q (q (w 0x141a003c02502d2 0x116420640258e36 0x3761a68690813f 0xf3207bc7510f35) (w 0x11ec25a40fb872a 0x5a624284b4826b 0x26920ccc9b10525 0x6f42bc424f8616)) (q (w 0x5a61e08168837b 0x2f2132c47d092d 0x1b1c3664307832e 0xe5651285928677) (w 0x7221e0c0071209 0x1c2c25741c9869a 0xf061e089a087a3 0xe761ce842b0771))) (q (q (w 0x1e1c3bd8a370851 0xc3430f86768773 0x111e1878678881b 0x2dc24d447f8a5a) (w 0x17842f289208a67 0xaec15988c68af3 0x160628d84968567 0x12e22dcc05d0ee1)) (q (w 0x12aa2dec03d0072 0x18ec34745f18a96 0xfb444245f586a6 0x1ea438343ed8af2) (w 0x13fa2fbc49b0af3 0x3e230bc7dd0ea2 0x1e1c25c40f9816e 0x6dc110820e8c3f)))) (q (q (q (w 0x18e626284288c6f 0x2dc4f489530525 0x1a64341463b89ba 0x1a1605280308cdb) (w 0x16a235cc47d0a01 0x134447a46c788ea 0x15c44da44e589ca 0x6400d80408ae3)) (q (w 0x2bc13d82928da7 0x16c413c87728dcf 0xe5e18d83968ddb 0x1bde2d882790e09) (w 0x6aa37fc417075d 0x199c148470982f6 0xbdc11982fa8ccf 0x1c6e1cd80d08467))) (q (q (w 0x14ce23d84c70a65 0x1c9623e85130d51 0x1cc619e833f00c9 0x1ce61e383c91275) (w 0x14323c5c0cd0541 0x1c0c3ee479788b6 0xeb41d489428f7b 0x1de63bc85908f83)) (q (w 0x42c0838177035d 0x16ee2dd82948217 0x16be2d785b10d4d 0x1f2614a85cb093d) (w 0x25d43b985c1092d 0xaba2e0c9830cea 0x18ea3e5c1eb06be 0xd5453a47d3857a))))) (q (q (q (q (w 0x1ad43a0831e8fb3 0x1d064c2882a863f 0x19ba3f6c39107f1 0x43417b47f9898a) (w 0x157c3488501068e 0x126c2e482949007 0x1c1c33587a90e66 0x1ea632086d48cd7)) (q (w 0x2026337899b06ed 0x8a409c31506e9 0x85417d40238bae 0x208629387b8903b) (w 0xa4241ac527145d 0x8941ba4837839a 0x20e61888291044b 0x20ee23e851d0931))) (q (q (w 0xa9241ec51d0cf1 0x260c3a5483f865a 0x5940b386909087 0x141c231860082cb) (w 0x120c2ae84b682cf 0x211e2b68690908b 0x12da428c351128d 0x98432e48758ada)) (q (w 0x18f4347487988ce 0x21d6241887490f7 0x4c011c023007d 0x51a008c0150022) (w 0x5ca009c193016a 0x12d200ac1130696 0x5ce1e284830aba 0x64e18881d50531)))) (q (q (q (w 0x3921e2c56d140d 0xb3c157487d82fa 0x73413c82949107 0x221e2b2858e852b) (w 0xa7a444c1550359 0x8c410c4893847e 0x152c34c867e9153 0x236e2b6868c919f)) (q (w 0x18b2475c0111291 0x44032462d8022 0x11ae008846a80cb 0x261a47bc01112f5) (w 0x444d949058022 0x24a600889dc9217 0x292a499c0111501 0x4452649378022))) (q (q (w 0x11e600884789287 0x10a022c0110089 0x4402040438022 0x1de00880768083) (w 0x1e32304c0110c11 0x444c9478d8022 0x254e008895e9293 0x1cc2369c0110da5)) (q (w 0x14a42c840118022 0x1d9c3804731832a 0x1e5c285476787f6 0x257e2e186668f2f) (w 0x258e23b869f0b51 0x26640b2824b1271 0x161c40449658d1e 0x9d433145878b12)))))) (q (q (q (q (q (w 0xcfc34145898d36 0xcc4485496d8c5a 0x253a4bdc6830cfe 0x141427f816b0272) (w 0x242c1978680929f 0x15464bd8551126e 0x22c08b827d0ee5 0x1b6449c87010d5e)) (q (w 0x25409b825300ea 0x1ae4348844d02d6 0x122a4c2c76b09fe 0x56c032448b8912) (w 0x1d4c3fa49878876 0x26562e187729327 0x19e430e830f0d91 0x113c1e6461d8cea))) (q (q (w 0x265e2b2868d096a 0x266e194832b00c9 0xbd24d0c2170c0d 0xb2415049a5865a) (w 0xf9c38d83e8934f 0x26c606684aa8e37 0x21062418841108d 0xf4a4d9c76f07a5)) (q (w 0x1a6c4db45b98b72 0x18ec05b89ba936f 0x18d4519463b857a 0x275e18286769377) (w 0x15d64e189710ae9 0x12da3ccc4510f31 0x19e24ecc0d90aee 0x27a618c89dd8a62)))) (q (q (q (w 0x1a440b7c16f096d 0x281e09f837693eb 0x782505c6250cfd 0x28460ff81fd037e) (w 0x284e3f887870851 0x212a039c4c100e5 0x19d2425c84f0bae 0x28b4347484f8a4e)) (q (w 0xdec12481e4942f 0x33453b424986ee 0x180a511c2d909d6 0x7040ef4a25842e) (w 0x21162658844945f 0xa8a51bc30b0ced 0x26d251ec0cd05b2 0x1d0433a4a4b8ad2))) (q (q (w 0x7401847418a4e 0x27be0c889ee8063 0x1a0a526c527148d 0x1be43c04a51864e) (w 0x252600c89488df3 0x21f212dc84b04b5 0x6c01f487d8152 0xfe4258019002e)) (q (w 0x114e1f2845307d1 0x70a454c1c11151 0x88c0de41c384aa 0x88e1c886fe837b) (w 0x212212ac2cf0f95 0x20c38646ff9016 0xee626383b88107 0x18ea01ec03d0e71))))) (q (q (q (q (w 0xa04003463b89ba 0x1c364258948800f 0x12c0fe425d84ba 0x1f2e02581fe8e73) (w 0x1aa21a2c1570689 0x1de626c81970ef2 0x1bac46e851d11f5 0x212c00b86d28dd7)) (q (w 0x2a6054812c8da7 0x11ec424c7bd0ce9 0x94c22686dc91f7 0x1d44348868d09fe) (w 0x272c06e494992e2 0x96a52ec9d714a7 0x28a44f1425b88be 0x1dcc3f7869688bf))) (q (q (w 0x28cc4e589d693c7 0xf2431185b893af 0x19e444383ad0282 0x282450084b50cea) (w 0x1dec3c389830f42 0x11ec3f887ef0fea 0x149c2b2807f0982 0x28a62eb88968b73)) (q (w 0x19d2533c2730719 0x5f40544a6b8a3a 0x84202821a8153 0x212c4b6867e82fb) (w 0x180412c8218880b 0x13244f242198c0e 0x15242a6806492db 0x61c5434a719096)))) (q (q (q (w 0x266e425899a9503 0x2a1e42384d312f1 0xf66425801b07b1 0x782548c2b50dcd) (w 0x14fc03241e1847a 0xc7a549c84b0a86 0x212c4754a95845a 0x18b6425862c91d7)) (q (w 0x13a032c84b00c9 0x212c026404f9096 0x11ae425846a809b 0x241247bc84b11ed) (w 0x212c48549059096 0x24a642589289217 0x24ca51fc84b147d 0x212c49b49339096))) (q (q (w 0x250e4258942926f 0x5a00dc84b0035 0x212c00c40179096 0x182642586088033) (w 0x254a3c6c84b0f19 0x212c00849539096 0x25ee425897a8023 0x261a2a8c84b0aa1)) (q (w 0x175c224484b9096 0x89611482248893 0x21fc4328a2311a1 0x1b72114c89711be) (w 0x256236ec68f1332 0x25662d689f10c1e 0x250a2a8c6990aa1 0xfc44a34987865e)))))))) (q (q (q (q (q (q (q (w 0xcc419780649333 0xc9419180649447 0xbe40bf812e864b 0x19fc3178010952f) (w 0x76414f4a998d06 0x2a762a689329537 0x1a0433f85530021 0x16a438485a0953f)) (q (w 0x29fe1978a7e8e13 0x89c4b2813f0ddd 0x204c1bb893d0f72 0xc543a687e30fe2) (w 0xcd41998064827f 0x26b41b78590844f 0x1aec4b887a10ff2 0x15943f187dd0fce))) (q (q (w 0x28c44d643338a4e 0xcd62b2836b06e6 0x25c43d0836d1359 0xcd43fc87cd0faa) (w 0x159429383330cf2 0x190c3d443338996 0x8d611a82f4866b 0x19721b5c9ab0b25)) (q (w 0x12aa1b9c64d04d6 0x298a377c4e914e2 0x54c0d5474d9306 0x1ea61ac82f68357) (w 0x7da4d5c1971221 0x17942c541f784d2 0x283e0888a0e8b17 0x120c2ae84cb0969)))) (q (q (q (w 0x274e23b89d29463 0x2a8619e86310d01 0x1b1a551c35f0715 0x18c1a146c78d3e) (w 0x15944864aa580c2 0x15944774aa791ea 0x1dfc48e4aa9920e 0x2aae16b878a8eff)) (q (w 0x238e471847b11e5 0x24324dfc277137d 0x24c446a88f50992 0x4b60a5812c9263) (w 0x248a556c69f0cbd 0x176448d49238bba 0x29c0964aaf91ae 0x248e4918926825b))) (q (q (w 0x1ffa558c69b0cbd 0xbfc17547ff92d6 0x9dc175496b84ee 0xa92559c8b31136) (w 0x13144654ab5844e 0x266c15248cb899e 0x2ac61398ab0956f 0x1da55cc2270541)) (q (w 0x60e0c1817f0156 0x217a55dc2cd0545 0xa8a55ec4dd098a 0x21ec5544abf8596) (w 0x22bc1a688c29583 0x21ac26c88e49587 0x133c42d44d9921a 0x60409644cf90be))))) (q (q (q (q (w 0x2b1611781c88303 0x258a563c30b05dd 0x11745204ac98342 0x2b360ee829e9597) (w 0x1da567c5d71231 0x175c01f4077824e 0x180412c8606807f 0x9662938906824f)) (q (w 0x2362052c0a50081 0x1ff2568c8ed0a4e 0x93410747fd92d2 0x2172107c2ef05d6) (w 0x25a655e88d909a6 0x23d447284c710d5 0x8e41a1496992d2 0x2af6165829e8473))) (q (q (w 0x2b4e4558565114d 0x99c1214ad5869a 0x59e203816684cf 0x2302553caa7124d) (w 0x18f456bc8ad069a 0x22da56cc6911586 0x2332451c8a3069a 0x133e26784e509a6)) (q (w 0x13964c689cb1465 0x2822529ca531319 0x96448c4adb92ea 0x4b248cc8df04b3) (w 0x1cc4774add80f6 0x2b8623d808c95bf 0x940b381270035 0x1154231865e804b)))) (q (q (q (w 0x11562ec891682cf 0x11ec4f24ae391aa 0x97e0f5825e93cb 0xbd2108c21104cd) (w 0x2b6434642679336 0x130c263885a95b3 0xc941088064898f 0x2adc11882668423)) (q (w 0x231c18a889a84cf 0x2b962ba86fe90b7 0x129c25780cd09e1 0x5e00b83d895cf) (w 0x8d21ecc9cd0d1d 0xc943d442358646 0xaec16288548647 0xc2c13b82e890ab))) (q (q (w 0x37e06f804095d3 0x2bae298852f0d91 0x22e2576c7b50fe5 0x22ba577c8a51466) (w 0x214a457c8ad0c7a 0x1a22578c2c10586 0x6a44e94af3864e 0x112c3f649d38d3e)) (q (w 0x21464f4885095eb 0x2772517c231145d 0x281c33c49dd863a 0x1b043e789830632) (w 0x84c0324a078fae 0x188c18b867695ef 0xbd40918af695f3 0x1db41e94af785ee)))))) (q (q (q (q (q (w 0x11fe23f87ea95f7 0x10f257ec0110d0d 0x266c57b4aff88e6 0xf4c0c8859295ef) (w 0xd8c00b4b019272 0xf4c4ff4b0386ca 0x1744a287711272 0x21461a7885093ff)) (q (w 0x2c02582c7e3027e 0x44341476f8ede 0x84c0ee82429603 0x1b22121c32904e2) (w 0xc3433b4b07872e 0xca45664b098c46 0x90e31482429617 0x127c24b80b913e5))) (q (q (w 0x14ac3108674893f 0x11fe584847e93e7 0x2232146c28d0935 0x2242446c88b01ba) (w 0xdd2586c8a704ee 0x25aa587c2ff056e 0x9dc3814b11821a 0x95e12b82f69627)) (q (w 0x242a4d8c4eb1361 0x1a6c344838d0346 0x2c5e04c80bc962b 0x2c661678359055d) (w 0xa8258dca3f0cfd 0x71258ec15102a6 0x79c0fb41c5842e 0x3240d28a7683cf)))) (q (q (q (w 0x225a0fbc4ed05b2 0x129a58fc8c1056e 0xaf442b4b2189d6 0x137446e488b9116) (w 0x23ac34144e389c6 0x1d3e3a7887a91d7 0x792012c4090049 0x16924cec119133a)) (q (w 0xb5455c4b23834e 0x6960d285a29573 0x192592c1dd1579 0x65c4334b27829a) (w 0x274447a48679212 0x23ee29388fa93a3 0x6243f180d50c3d 0x238431e88e88c3f))) (q (q (w 0x23e431e88f091c3 0x2ca62bc849691d3 0x2cae21d84330cc5 0x254633489510541) (w 0x34e053814b01a5 0x2cb61de846707c1 0x5760ae81790361 0x181a0d8c22f1359)) (q (w 0x27da093c1271152 0x210c0e7422f890e 0x25410741cf931a 0x22a62eb88c09087) (w 0x297a4fbc5d71225 0x175c48d4b2f8aca 0xd3c32386949663 0x2cd60c885909667))))) (q (q (q (q (w 0x64440445678ace 0xb6c3e5434b8696 0x212e120884a8f97 0x5f23f6c4170fd9) (w 0x105c57a417d80fa 0x5ce2648172882f 0x2ac2563c277158d 0x130c4f24ab18c62)) (q (w 0x99e031826693cb 0x27223a3c3c90e8d 0x2144b249c98992 0x25962658996810b) (w 0x5b24cbc08713fd 0xa44c2416d88a2 0x21e04383a6930b 0x1a6455089371531))) (q (q (w 0xd2e265834a874f 0x261230ec40d0c39 0x14a424c498588fa 0x11dc54549ff8172) (w 0xdfc3314a8b89da 0x12141e389c486ff 0x2bd63f780dc938b 0x182259bc9cb13e1)) (q (w 0x1a4434683470c66 0x2cee0c885949673 0x86a59ec7a1110d 0x11ec3c14b3f8466) (w 0x2d0611185cc8f07 0x26b2509ca1314bd 0x66433c4b43868e 0x16544d48a5e8333)))) (q (q (q (w 0x1a1c21e8a22968b 0xf94218808e968f 0x95c17c408f87ce 0x2d260f581fc84af) (w 0x238446f4b4b84d6 0x2d360b2837691c3 0x2d3e34889cb0ced 0xe1a5a8c5b30bf5)) (q (w 0x2bb43474b53864a 0x18a43014aed8bf2 0x131c5044b558426 0xbee59f82fa898f) (w 0xbe2516ca2d0d19 0x2cfe55b83290462 0x24925abc19506ed 0xe2a5acc91d0c1e))) (q (q (w 0x197211cc3870472 0x2d6e13881ff047e 0x23462eb85e311a1 0x7fa5aec4671419) (w 0x23525afc27103ba 0x16d44e24b618bb2 0x271611787728b6b 0x12a25b1c3d10a15)) (q (w 0x10742c74b6589d6 0x1d843f644238846 0x2c845b147618446 0x2a3616d8a8c9643) (w 0x97a5b1c04b0e35 0x12c5a5425f84d6 0x1f844424b6785a6 0x2c7a5b4c4490fc3))))))) (q (q (q (q (q (q (w 0x2dae3378b1f8bae 0xdea00bc03f002d 0x178c469403f84c2 0x58c074808291a7) (w 0x9040a983428107 0xe141c58325044e 0x58e2eb890681d3 0x163c2c884430105)) (q (w 0x280409a86390b7a 0x25d44e187a1027a 0x1f3c3e687d50d76 0x28ea041c52708f6) (w 0xc044a240398072 0xd0e2ef88d48603 0xd0a1d5c3ab11a9 0x234c49043438bba))) (q (q (w 0x8c410d43438686 0x1034575861c8437 0x4640db82ee881b 0x217426b88628b7b) (w 0x1c7c25c44e389c6 0x21cc16288588bbb 0x177e08c820e858b 0x17f21d5c3ab11c9)) (q (w 0x195434345fd841a 0x9d4497461d9252 0x10e4331892e8c73 0x118421a892e8cab) (w 0x1c34236865507c6 0x12c0cf838103d6 0xa8c0f882a11572 0xab408242a385b6)))) (q (q (q (w 0xa8e16d804b0546 0xb6c151863903f9 0x7a40fd42a38096 0xe0602082ad83b2) (w 0xaae0fe82ab0705 0xaaa080c1010545 0xec4113806504de 0x841c0426f814a)) (q (w 0x1b4c1348b488557 0x29413783e5079e 0x2fc06480ff0556 0xa8c08082db0096) (w 0x68c53b40a581c2 0x40616d80c901ff 0x660ec81e70031 0xf9c0df83cf0085))) (q (q (w 0x9d423781fd0f96 0x2fc49782db0096 0x29402582db020e 0x11412a801a83cf) (w 0x2fc0f3819f0032 0x2a3402582db020e 0x2d7c0324019814a 0x1c6c1f2808f0862)) (q (w 0x275408081e70032 0x6605282db0096 0x1ce41f183b10085 0xb6c025827508e6) (w 0xb6c0258b5f00ca 0x3240d18a648037 0x27e2021c0a505b6 0x6fc14e801b0d42))))) (q (q (q (q (w 0x12c31c81fd0f96 0x2fc02184ed05b6 0x6e00c82a30206 0x25d424c85d71231) (w 0x175c2b2891a808b 0x1143c2408f826a 0x29540b1847b011e 0x2a9c2938782808b)) (q (w 0x1144728925121a 0x1143db88f4808b 0x13b425f801b077a 0xa8a00dc01909d6) (w 0x155a00dc01b015a 0x242c58a85890866 0x13b416d827508d6 0xcdc021801909d6))) (q (q (w 0xf3200cc01b125e 0x10a425a8a3b0016 0x6e35b875f08f6 0x12c2021c1850b05) (w 0x212c54f4045876e 0x19fc1978936811f 0x144c47340a58d02 0x4063758903121e)) (q (w 0x6ba0d1cacd00c9 0xbda0a9c15302ea 0x3f20d7c233068a 0x285445d41bf8df2) (w 0x4d20f3c85f11da 0x9a62b289ad12ce 0xc02137c8671185 0x20643fa42a38606)))) (q (q (q (w 0xc0604b85c08557 0x2ec14585af0ee5 0x1b2435a86e50602 0x125c1168141084a) (w 0x25d423e883d0cea 0x18fc2fc422d9306 0x2614346430187ea 0xe064b98b2e868b)) (q (w 0x28d21d8c54b1415 0x295a214c8750ada 0x18b4343443184ea 0x12d41c983fa886b) (w 0x11ae241856d129e 0x19d2258c423092d 0x37225ac52f0c2a 0x1d4440146158abe))) (q (q (w 0x2a5c4d2462d92e2 0x33c2554639865a 0x195621c84a68c7f 0x1642350c4d30cdd) (w 0xb6c4c846d38996 0x1a3412986908dd7 0x2c2c4a189b88df3 0x504329470d8596)) (q (w 0x73400482950522 0x15b44e38846852b 0x211c4b388748ca7 0x33427485f08e3f) (w 0x1f2e2f188b68ebf 0x200e4928a2d124d 0x68a40cc5e311ad 0x219e16a87a3044e)))))) (q (q (q (q (q (w 0x2482329c4830ca5 0x10a448046358c6a 0x5a439c92711ea 0x14744fd48d386ba) (w 0x138c26c48e79076 0x33c2a684aa89b3 0x5de0bb85a289c7 0x23d443584d111a9)) (q (w 0x139445944cf899e 0x13464928927118e 0x298a272c69f1645 0xbe230bc5170c2e) (w 0x2c740d64903842e 0x243e19382f4835b 0x8a192c32505ed 0x53c03240c5818a))) (q (q (w 0x28aa11ac2f7046a 0x11043b349198abe 0x1ec03e83668ecf 0x20761b1881c86cf) (w 0x1936325864d002d 0x8a2eec5dd0e0d 0xb3415040c38186 0x14024c8c0c9130b)) (q (w 0x32435649939326 0x22442b2889e8193 0xaae15580dc8d5b 0x3724e3c69d0d11) (w 0x9b455149d58ada 0x24dc19c8a6684db 0x10ec42582348673 0x6a434f838c846b)))) (q (q (q (w 0x106071804093f7 0x21ba055c0ab0045 0x17c2071c87104ee 0x17c6494854b1636) (w 0x23da438c4790719 0x9dc38349298a9e 0x26661fa89989403 0x297a26ac51309a9)) (q (w 0x11f42bc4a158abe 0xa741a045798e4a 0x2222392c157047a 0x5e61c6838502f2) (w 0x1cb2085c0cd0215 0xa8209fc13f062a 0x15544a9472d867e 0x145c48c45558d06))) (q (q (w 0x24660668aba9113 0x1f3404189710df1 0x8ec03240838996 0x10ec1c3838502aa) (w 0x19a426b84988477 0x31c118863892a7 0x8c60ac89430a82 0x131423d89cf0ff1)) (q (w 0x1a4428889cc8c73 0x273e29386a8939b 0x2cd249ac04b1269 0x740724a2b8a26) (w 0x7e00f812e803b 0x8a048c0910045 0x4ac01140a7814e 0x2fe05f802281cb))))) (q (q (q (q (w 0x8a060c0c10045 0x4740114125824a 0x4860908022823b 0xc02011c0c70045) (w 0x130413440c78b66 0x4be2ea85b88257 0x12620b6c9a302d9 0x47405541bf837e)) (q (w 0x175c456411d8082 0x25d4116883a84d3 0x15ac0b28590845b 0x16e61a88a4e8603) (w 0x1b2442883350d1d 0x19d225ac9e9096a 0x260c2978639084a 0x25f2212c7f90f9e))) (q (q (w 0x1b5205ac531016a 0xe2a228c4510496 0x12622eac1a905a2 0x23c20246398eee) (w 0x1b0c0b9408f8aaa 0x2cea202c5170aba 0x1a7c37546c38ad6 0xd4434849a38352)) (q (w 0x25cc42349e98ae6 0xec634c83b092e7 0x163c2c8842113dd 0x69c139806493df) (w 0x1a7c1138387070a 0xd7c1b08016870f 0x27d62bb89f486bf 0x29c24b1c4ed12c5)))) (q (q (q (w 0x14741164a3584e6 0x28ee3078912845b 0x115e32d84570c9d 0x219c55c81590ab1) (w 0x1ec626587b08ab3 0x198a527c52314f1 0x1a7c13a8a6788ee 0x28ee2eb8a3a94f3)) (q (w 0x1e2a060c0c1020d 0xd445a6478b859a 0x2fc06f8106951b 0x13b454583e90736) (w 0x2a5e02582ad08ee 0x42a53ac35114e9 0x98432f410b85b2 0x36425b4aa386f6))) (q (q (w 0x2d6255dc4830ade 0x210a51dc6711476 0x2322421c0bd0012 0x1c2c0d74acd8aca) (w 0x5606c801495d7 0x259e2dc896713b1 0x2b6e09a8adb0f09 0x36606c80d71275)) (q (w 0xbd41b28363002d 0x14742b68a2c962b 0xf961de83e49637 0xe8c2c78b2d0269) (w 0x29aa260ca470982 0x23ac33f49cb9396 0x23ac4c3855491d7 0x16c413e87028aab)))))))))) (q (q (q (w 0x15862b08a2a8b63 0x14c02a85d70dfd 0x1ac034806700ae 0x1564c1824e80a7) (w 0x23ca029c0531099 0x170c30c882d138a 0x19e2f58a3a80af 0x2b1a034c06f0231)) (q (w 0x1ae27b848b036e 0x93e41788111275 0x18661c28aa501d1 0x19e4c18067146d) (w 0x265231bc63715d1 0x28dc39d827700d6 0x1ae4c1830b0cf2 0x2ba44df80690379))) (q (q (w 0x2c43b9811902d6 0x28dc39d82770926 0x260c4ee830b0cf2 0x1c74421820f0a3a) (w 0x1ad436887010dca 0x1cec13b83970dda 0x28dc213802900a6 0x260c18586790286)) (w 0x17ac395830b052e 0x9dc4c18a371476 0xd3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1008898684031033397),(7,15089733908562725355524),(8,139101912670389),(9,1072083882451229714027357880345),(10,8782516118614831367528893548584985),(11,13825851550),(12,905329640121639065),(13,31240734963913968173390586858857111227694233812998),(14,89620802109591),(15,981891931754954907),(17,959373385405841557),(18,1062978719441445059),(23,13423149193),(24,810737553594581141),(25,12080996517),(26,121510263562434),(28,23575750718061234689818640),(29,1324083581899038754),(30,2089303612203088261587729672962052),(31,11806713380046312505376),(32,106663500832919),(33,123160269275287),(34,8117540287063462060180),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13826064583),(41,17),(42,1878069771674017845),(43,8458727994613471946455902832574468),(46,15089778950057228369924),(50,13691617436),(51,1878069771271364661),(52,126035128750171127445487640),(53,8458747766896228594844368094937092),(57,12618144956902162472982),(58,14794640053176776130566),(59,986394981894971547),(63,3800452668132514504777),(64,1693419986854780953),(65,7646782895130054648341784274051136),(66,118488824206697214043758598),(67,34897589212001704645165698500718380453272802607108),(68,15033630809),(69,1769969080590188548),(70,4685954936513512489010),(71,1153060608600088757),(72,13020446739),(73,12617996333166656397331),(77,12617996333166656446483),(79,1053954476615459010),(82,1153060608667295931),(83,106663500800149),(84,102265051635863),(85,873787398487720084),(90,309521583074398219282258567193),(93,10182836931263069331474),(94,10182981046451145187346),(95,873797844385079445),(96,534854479429344209761427701896),(97,873797844385112213),(98,959373384130732181),(99,13355929156956256428111),(100,66801121355909952204644488),(104,13826056386),(105,116558635663509),(108,14456936645532034035208933836733857796),(109,1252017190694215698),(110,1720444882952659003),(111,106663500783767),(113,837768498012119080),(114,986394983572717723),(116,633901471185425953764293410992),(123,2892123),(124,693273021504043199033845661704),(125,12027736557651680100423),(127,534850852614991881575043637396),(128,1135030266031145053),(133,4543794605697329718690700487499912),(142,873787398823321748),(144,873801142919995547),(146,873801142920011931),(147,1062978718233215141),(149,4685909891720541683774),(150,102265185853589),(151,7768477352751300588094965812428804),(154,12617996333166656921670),(158,15495828025202067570717),(159,172884212901781024479055441947709266771972),(163,130869614444426742494085140),(164,123156108107928),(169,1008911882332151963),(174,4543804502870746586786549281783956),(177,15033376864),(178,210015244001311),(179,9445818463006825767088),(180,12617996333166656823363),(182,28685404098480700806685067872293032377716230455302),(183,103366625961301253300936735),(185,12618036870511374032969),(187,68010268698602297355395223),(188,633893008114343298656281952408),(190,932356736383549611),(192,122608030015637),(193,873803341943267476),(201,11363487114170745593876),(204,37782326334113491792052244),(205,115465402853035462873514063),(209,7527118359970660556956),(210,68010268698602297355378841),(213,864795043109781656),(214,8264970106869923430552),(215,76169411041232688092758165),(216,1445725305884565566),(217,1008911880453062808),(223,1866199586675567090989660689825800),(225,102266125508775),(226,1058448727910678691),(228,792320012116377257676477235225),(231,314474552489432264189546004505),(232,15680214383551335211049),(235,10773132750418941878306),(239,94569275629730),(240,103915929772194),(242,11216124826914795126824),(243,871577494587040455893816377430),(251,8301940156211544694937),(263,6369414459848786694579663816376346),(264,71334150498142738969821340),(268,8707921659766498492578),(269,1053937981793280162),(271,1342104578082299938),(273,1459212463790161989),(274,11806208975238511042597),(275,112163139592373),(276,48360796298718158344486936),(278,8458074317238877317863678712791044),(279,14351958748145626693636),(280,76472712510875412037148821),(281,104466155413658),(282,1067474620675244219),(284,5192920838652308857113610638590108),(285,77379997207428838781845688),(289,8892389092256921264297),(292,6491123774564741343056225133461536),(295,297129185917151153250927525904),(298,106114617516182),(299,103366643802266),(300,1135030258245541973),(301,1004412131129745566),(302,131405465313438),(303,8892402604704668139689),(305,1947341606001797778061369811271684),(306,12544200351321898524740),(307,855786745685713044),(308,12483239994),(310,9445818439364708262048),(311,8634085138375918829601),(326,841825826218405933860268695589),(330,419241834482153723785581903619685368332292),(337,118779765975004035110010884),(341,314466089898014509988858830907),(342,828761848581218440),(345,105556941905961),(354,7084306412612870471737),(368,314466089639638481471992668185),(381,8633932013241286017178),(384,115465402853035462873514015),(387,683372221236001323004608028690),(388,11363613216609780801565),(399,1541621604640814286542195166150660),(401,112163139575962),(402,918840439607877786),(409,38388007003771790749769793),(410,117572721930475793989894150),(412,633901773564549400996802396320),(413,9777116656828877504516),(417,1966280),(418,567654461237022866989639338716439488102406),(421,299610809168213917073624465439),(431,13826007231),(435,113812339941562),(437,38387453493361539474391072),(438,871539107576435633692458082365),(441,8892393622246639657129),(447,77380144848943669407359137),(448,13909417047560463065175),(451,72846082585455016682127541),(458,14056855885013754445856),(459,208915598319661),(460,127243058445614023782727747),(462,13624737989),(467,139104395993269),(469,116561655300165),(471,11953868503918762827842),(472,1139543212648308949),(476,127242910916704578211946521),(477,116561924366530),(480,123157383282747),(482,14093884491596361850967),(485,12027664488512367419458),(486,12027736546106405347394),(488,8117526766917053014168),(489,12396716465226540220488),(492,4686036005156035461182),(495,72846562344929316084162736),(498,972888033585070151),(502,1966248),(514,309516143240278371676124160032),(518,960756323050513455011801989124),(523,1486240109874995269),(525,7343049350197241128486661276581930),(527,12986944728738331992096),(529,12986944728738331992133),(530,4612231001816760426552),(532,4685968440714922221590),(534,140754468577483),(536,8892402623947866644649),(538,1139539913106489500),(539,13208440772759499882534),(546,210015244394575),(547,1711436584052023325),(548,1376377),(552,117572131562575955409108998),(553,972891332455989384),(554,983113),(555,9445818463007563710638),(559,4686036005155968368732),(562,8781650092566125297735),(564,983139),(565,17377114304397155384994743370734757860141452522148067866181638),(572,1153060609002537121),(575,517250301749800934404749589343792422502404),(576,12544200349672429494291),(581,14647124667723489001476),(582,117571356758811707972272146),(586,229256228126770),(591,3791251922284464986053451287997968896386711556),(600,7140250009032021575736528674111565),(602,34897588905747241744209046891340490242443897257988),(608,58492969240485263403398295997429506133),(611,102766074049470690405032004),(615,13423018073),(616,9298023806540704497756),(618,1531277205727518793),(620,123159530635353),(623,123158725328985),(625,1013428677709832349),(626,72846082666534654589804701),(665,12544177830023884349465),(680,139104395993275),(682,1153060608600088763),(684,76170591772474340674019497),(688,106389051204313617334280223),(689,871613154393549479224541831200),(691,106389051208817217095868447),(696,1720444883556851791),(698,15237582610421116452943),(700,29622261658783013325389849),(703,15034212570),(704,102762052371028396944760900),(707,299610809463487925791524094008),(708,9335137998563561709737),(709,13423149177),(727,1751954682080706564),(728,227054654545955),(730,3800452665933491101746),(731,118479416146543790858043398),(732,1720444882482896927),(733,1784990710425858906342686292344840),(734,427441509965115563361383630296997228150802),(736,126035128795223068785655858),(746,9445746381771072995481),(750,29621929599373639917387798),(751,28685292827509674815923575552947507181664432521234),(760,9445872508951267573973),(762,1720444884227678255),(763,29621929590366440528429076),(766,60153611234756722313895573175625154594),(772,1071985916682657955),(778,14093884482799194873915),(779,37782916796577929981739082),(780,5192920851950603571354472107376816),(781,15704285270),(782,9335138000213634621628),(783,63308986464654206945865235330895593542),(790,1022595298862900288690424864850),(794,1080933737611255915),(795,6369414465592881451719680963493925),(796,15200531496286605164564),(797,102763159162152673310318617),(799,990910679572979869),(806,132507192090782),(809,4685882870672667492414),(810,1067474072463122637),(816,1153054010724966576),(819,11363640238757300838436),(821,242662847204281874212022796308),(822,1139543211977179324),(834,810733705035440277),(841,14093884489946221781051),(848,1693419986183716889),(851,14351864145614343290884),(852,102762273749971679968665625),(853,14499438098204019703812),(854,98962556837940),(855,14647012050793696116740),(856,14794586003383372529668),(857,14942159955973048942596),(858,14794631044877875544068),(859,15089787958356128956422),(860,12765570287955625025562),(861,3449209),(862,3481957),(863,187475121897532),(864,3547457),(865,106390158035979637336055839),(867,72846082657525256110481568),(868,14315015698961427202052),(869,3416427),(870,14610163604140780027908),(871,126940605530679197676290068),(872,14942204997467551956996),(873,106389936675054052161806368),(874,14351918195407746891782),(875,3449141),(876,14610172612439680614406),(877,233103042428978),(878,63473212942080005790860637184259653638),(879,72844901930781155104465056),(880,3219733),(881,3252501),(883,11363464596172608577555),(884,3350805),(885,77380144655278988214927513),(886,229253677752355),(887,1013427025690697876),(890,3449113),(891,231452701007907),(892,210015244501039),(893,3186971),(894,3219739),(895,30830486434547406045691932),(897,227055728476210),(898,231453774987314),(899,235302065684530),(900,633893310309008307953239031960),(901,98966449619093),(902,9335115467919631753385),(903,3252517),(905,3252519),(906,3186987),(907,3219755),(909,972891882547388552),(911,4685882870672667426838),(914,864795044787560597),(917,3416373),(918,1139511872942481556),(920,106389051217824416216391709),(921,3547445),(924,7416419876731041923225),(925,3416379),(927,3547451),(928,4612231013362437890104),(930,193137991266184144307630505990),(931,4685936913868196036687),(934,1878069771338784859),(935,314469112544483328403635109920),(936,3383643),(937,3514715),(939,3219781),(940,3252549),(942,3252551),(943,1139534415078531225),(944,3320792278522405650501),(945,3219787),(947,10441334571815429300290),(949,3416411),(951,35810715198224682062466819711858944584239661842438),(953,229254751731762),(954,106389051217826614904102937),(956,240188780772708477731258933273),(957,3449173),(958,267424670415232505818739146772),(959,128651384258671),(961,28413151358217949832331284),(963,3449175),(964,122609439637699),(965,117110606307481),(966,8892402629444485013660),(968,11275321465),(971,120960977592474),(972,12618072894360322195535),(976,3514721),(977,959372835851509917),(978,3416421),(979,3449189),(980,106115490078874),(982,3449191),(983,37726237701609613682603340368872850858710633857028),(984,4686017990756787740728),(986,3481963),(987,991318),(988,1711436584052072501),(990,209463542431794),(991,1376296),(992,1724175665335251888982071854546948),(993,1004421478052601992),(994,1008926171688009821),(995,15034171487),(996,56498437072915586417976205945428394004),(997,109964048670784),(1000,990910679573176521),(1001,4464494904794943995929),(1004,1720444883153936415),(1005,12617996334815991488534),(1007,4612231013361833705528),(1008,1376376),(1013,21103076649220553042591711637287256068),(1014,1486237360290619461),(1020,1693419986183954488),(1021,15704457315),(1022,1387207645035118597),(1023,1387210943570026501),(1025,9297699505584346988604),(1026,102762273745469729810300948),(1028,36573252963067570082480160),(1030,12544200349672429731917),(1033,96718677547956825762471984),(1034,38365611197765780921311502653806152128594427559940),(1036,13422805113),(1038,129205167055002),(1039,12544222867670566584397),(1040,14020088499304699273269),(1042,196271215050812),(1045,1693419986855043128),(1048,102265856663610),(1049,1541621599501957116888347532460036),(1050,14020088499304699224117),(1051,11363464596172608782371),(1052,792374714829109685930913316909),(1053,12544348970109601751060),(1054,1711436583985127484),(1055,1139513522209980564),(1056,4685914397519326462002),(1058,12618117935304666701846),(1059,1720444882751512638),(1060,4612172461069388365874),(1061,15906611389),(1063,1711436585126076501),(1064,4237314471934125865728464889664266245305843716),(1066,810731503931039785),(1069,864790092891226173),(1075,959378883769442473),(1080,77380587593311189900656816),(1081,981850696847130646),(1082,12618144953603694714902),(1084,1085498367918350385),(1085,1720444883825385534),(1086,10403119255),(1089,869299193029902486),(1091,106390158035981836896362576),(1092,4686036005156035502171),(1093,6862999526923884249145),(1094,115459500160689885913268276),(1097,1067456478129332397),(1105,7379562422875380580415),(1108,12885893184),(1111,1053944575909814330),(1118,14351949740946371952644),(1125,954873080286224471),(1127,1139543212715417813),(1128,1638521),(1129,927847638929727662),(1133,1720444884026613847),(1136,128657088438356),(1137,131955623329875),(1139,37782916769553033279799316),(1140,128650310377558),(1147,139101912703165),(1149,37782916801083178608140338),(1151,118780540864369113610452996),(1153,1058449279075770522),(1154,139104395894977),(1157,139104396091548),(1159,1139516821349032106),(1164,117110136406169),(1169,1966206),(1172,1139534415615500477),(1173,15034122329),(1174,123153423212629),(1175,240),(1176,15034024025),(1177,132507057873052),(1178,7969898756287098986646),(1179,139103322218668),(1180,14462598659850004201478),(1182,1711436585125814325),(1183,869299194237984922),(1184,2761035),(1185,139103053717676),(1186,14499483139698522718212),(1187,1582216129875072045039775274549252),(1188,4605276765550311644441555680910001317462802438),(1189,128657827389637),(1190,187475256262750),(1191,3858156880637391879129872562009310750438457350),(1192,841856053016797495743725871155),(1193,102763159216209064656003092),(1194,11363757331797856657444),(1195,1630363545428901930),(1196,563010433741979690),(1197,4612181473215237333045),(1198,1630371791967707210),(1199,11363685296194319745077),(1200,1153060608667033781),(1201,72846082657517008967696537),(1202,520008287764393781459795698734764506284098),(1203,38386641791579701098307609),(1204,14228324441),(1205,11584848046354197815322),(1206,103366958043230825345597513),(1207,1711436584387829820),(1208,3383679),(1209,1697926884614660158),(1210,3416405),(1211,1878054926186668085),(1212,210564597612600),(1213,1153060609002799291),(1214,36573400640615597048528916),(1215,5),(1216,1720444883154198590),(1217,3416445),(1218,103366240968852),(1220,12544348973408136634373),(1221,990910679573176515),(1222,1711436584052072507),(1223,1139515171880214682),(1224,103366241001625),(1225,14130629349410131820570),(1227,263407902679500066772555986083840735655887474259968004),(1228,17780270328602092265278209970992627716),(1229,112162871140533),(1230,18611017479185178991377928238252908562),(1231,1013428677710029001),(1232,1062978718233223331),(1233,8892344059559786389657),(1234,1139515171880214698),(1235,106115490029716),(1236,3137889),(1237,1008875590125887513),(1238,1720444883154165822),(1239,3121493),(1240,990909029500231833),(1241,14462751801482010001480),(1242,1720444883556876367),(1243,1139543211641413813),(1244,1139540462862295221),(1245,14093884491596361637947),(1246,12765583798754507153434),(1247,11585118262331840045082),(1248,869297544769216676),(1249,3383639),(1251,9335115474518916210876),(1252,38387195238940658578825278),(1253,1724947384008138837),(1254,8154032906459023130686),(1255,102763306790157805840408601),(1256,1896081420398010418),(1257,8892344075503443386521),(1258,14093884479500391555131),(1259,4686036005156035239995),(1260,103367843446410118131081241),(1261,1153060607593291933),(1262,1711436583582212125),(1263,14228742341),(1264,470968576149796767899684002923542193684484),(1265,38387453497865138430525490),(1266,12618036868861838139465),(1267,9445602257235134111805),(1268,1720444882751332383),(1269,12544182333624451112980),(1270,11363739320698083385380),(1271,32154251543938362779916461161019725520770653274116),(1272,208915598762044),(1273,208915598680141),(1274,115465033918149040544563231),(1275,15704465514),(1276,9445602263833614090400),(1277,72846082535912671599263897),(1278,1720444884026662999),(1279,102762273731957281459183645),(1280,1927594522087743541),(1281,210019539738718),(1282,1139532766214004938),(1283,13909408017268712341533),(1284,12544200349672563974212),(1285,1153060609002922204),(1286,1085497266528452719),(1287,15121510078609214046209153087049875460),(1288,6789212563826609037448),(1289,314469112544613947088292192278),(1290,14093884488297558581339),(1291,4686036005154961473596),(1292,1693419986049572889),(1293,14130620340011451170884),(1294,93090424309049696622772249),(1295,106389051217826615239647257),(1296,12765845008632473411666),(1297,139101912670395),(1298,1071986469458370723),(1299,37782510954696409776357408),(1300,12080586804),(1302,4686036005155095937084),(1303,11476992165),(1304,12618117935304666701894),(1305,1720444884026400827),(1306,8892344074954492879025),(1307,1711436585125765173),(1308,11363464597822077575204),(1309,15704498285),(1310,959366237774971033),(1311,1139543212782231701),(1312,128656686538949),(1313,1917027),(1314,7084401006900703273116),(1316,1004408282839204014),(1317,1720444883556900943),(1318,12544348973408069525572),(1319,1711436583984865309),(1320,1153060607593291963),(1321,4686035996358868475963),(1322,14228070484),(1323,8892402623947866644656),(1324,104466155257899),(1325,1736788),(1326,4686036004055584088123),(1327,1720444883825385566),(1328,7969930299079092674713),(1329,1711436585126076507),(1330,60755311598650549368701076),(1331,9445818463006959935664),(1332,1153060608667033787),(1333,1711436585126027349),(1334,12617996334815991488582),(1335,12618144953603694714950),(1336,123709890928812),(1337,93091900048575593386844185),(1338,1720444883153985567),(1339,65289410679062857581273236),(1340,8892393616748611903657),(1341,1711436584387518493),(1342,1071986469458534605),(1343,1139539911093215405),(1344,122608164495519),(1345,77380144799411771899748512),(1346,116554340139091),(1347,38387859294705713016143897),(1348,209465085984824),(1349,8892344063958369771673),(1350,115464222261397151128420383),(1351,96717644530288698296016921),(1352,11363487116369768685587),(1353,121510733455532),(1354,2210970833029067331860461986643972),(1355,72846082571939269393588377),(1356,1153060609002799285),(1357,846777897163497635),(1358,8892398125847408255189),(1359,1153060608667197621),(1360,1153060609002479789),(1361,53174312725014208473401163096372215840),(1363,15033368671),(1364,123153825972319),(1365,959372836119945369),(1366,72846562344933714600403120),(1367,1638526),(1368,9335137999663073337517),(1369,94907539839257717953232922),(1370,918840439003709588),(1371,918837140468826260),(1372,918840439003750548),(1373,12617982822367774367769),(1374,103366241099940),(1375,99517145055380),(1376,14094321348456798216254),(1377,8633941019887630368831),(1378,948300457066335172313766887449),(1379,11585118260682169860122),(1380,72846082657525255842046111),(1381,131407344656581),(1382,864744461145137216),(1383,16912449657),(1384,1008922873152905302),(1385,1008908579635978298),(1386,8264979084377934274623),(1387,864793391560179775),(1388,14094366420192501686366),(1389,28413151358217949832331332),(1390,113811936993429),(1391,12618144959651612631062),(1392,38387342839918694645801010),(1393,1638520),(1394,562167573716847110497523994530501229789212),(1395,8265132254051312369845),(1396,11585118262331840045098),(1397,76169411041232688092741781),(1398,38387453542908282603651134),(1399,115460238057477730594570324),(1400,756688308402659385),(1401,9445872506202152771771),(1402,1873567270283255867),(1403,8670956115124821647541),(1404,208915598417965),(1405,14315177848892333588552),(1406,1139540462862434485),(1407,72846488485888830205403332),(1408,1153060607593382069),(1409,113262516985976),(1410,38365834247411616387556796457662162761443849584644),(1411,960756323050346804231322861572),(1412,208915598368813),(1413,842274297536159913),(1414,102266661683251),(1415,96718529974004236287385648),(1416,11585253371970129977397),(1417,1860040527677186101),(1418,113262315659434),(1419,10182981076687983411221),(1420,869297543762460822),(1421,38388006954228896313811004),(1423,105565196853305),(1424,67103500542409781271888052),(1426,103366241132713),(1427,112162871017627),(1428,29622077177831479294066738),(1429,1153054010590732464),(1431,14093884488297558581335),(1432,1032313),(1433,14093884486097931083823),(1435,210564866203708),(1436,14094370921041806483550),(1438,129661980063563448509456464),(1439,7527113854721228750996),(1440,881511234947517659560595226660),(1441,1720480069539602519),(1442,314469112544627461185776255008),(1443,76473265944734366996922555),(1445,1085468677011480712),(1447,4686036004055584063548),(1448,13355938164705535516714),(1449,77378779596217534916264096),(1450,1085498367852109997),(1451,96717644530288698296041501),(1452,138554169557101),(1453,72846562218810382696652936),(1454,1085497264380436561),(1456,13422755943),(1457,7969930301828207288473),(1458,8117526769666905809044),(1459,1085478022860316825),(1460,168),(1461,1693459025088159832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc41785af160d 0x14c3b98069057a 0x28dc21380291472 0xa5c4c186790286) (w 0x1a639582770616 0x14c37283970d69 0xc2c33c8a37084e 0x1e5c2c141bd9306)) (q (w 0x24042c2815f0a16 0x43427b82630232 0x16be35a87010a22 0xf243f887ad0ba5) (w 0x1994131848d1496 0x21ca1e4c6450d92 0x6e432283c909e6 0x2b1c10787eb001a))) (q (q (w 0x245c38e85af05d6 0x20bc49383970da2 0x2f415e80f301d6 0x1a42498099037a) (w 0x14c39d8a3b0bd6 0x28dc21380291472 0xa5c4c186790286 0xa639582770616)) (q (w 0x2d2a034c69f0ba9 0x68453c8017009e 0x9d41af838b0c32 0x19643258a3a8133) (w 0x1a7c4c18a370c16 0x1ac366414388e2 0x109c01580530a46 0x28dc115830b0cf2)))) (q (q (q (w 0x83a035c0291306 0x1ac27b800500ce 0x1cac149849304c6 0x1b4438e85850e76) (w 0x109c2e187730456 0x260c1858679146e 0x9dc02980290056 0xac404c844880cf)) (q (w 0x19a0dec69f0502 0xb7433c81bd0612 0x1cac4c1830b0ce2 0xb3c04c40678286) (w 0xa0416e88850d3e 0x74c03381430ce2 0x2442d740678052 0x7344f88025041e))) (q (q (w 0xb3c0fc81e916b2 0x22142e182750ee6 0x29ec368871d03a6 0x9dc3e2890d106a) (w 0xac0e380530e76 0x1444014822b0c16 0x28dc1858679084e 0x2664c1867100ce)) (q (w 0x1f3408c89710fb1 0x1c7404081cd041e 0x1ad436882630e02 0x1cac13b82bd14e6) (w 0x8ac01580530e76 0xc2c33c84270052 0x217a040c983146e 0x1b343578773090a))))) (q (q (q (q (w 0x218c53d81cd0b86 0x7a404880811036 0x14c13b82cf03f2 0xa4115802b038e) (w 0x1c2798275084e 0x28ec01285eb0132 0x182c18586790a22 0x123c4c18067146e)) (q (w 0xaf43738080800f 0x96395830b10ba 0x94293863b10c5 0x28ec2f580070b96) (w 0x19e451b802912ea 0x2644c1830b00ce 0x27c4040400789e6 0x218415e80258dce))) (q (q (w 0x19e4080848f0e56 0x2064c1830b0ce2 0x2044b7882700d5 0xc2c0338099000e) (w 0x1f4c01240079306 0x20b4434806b057a 0xc2c13b80071242 0x1e02a872b1306)) (q (w 0x29ec36481cd00ad 0x8ac015805304ee 0xc2c33c84270052 0x1aca012c983146e) (w 0x1dcc38e8487090a 0x260c4f885c3041e 0x15e115802b0e76 0x4e456388f3036e)))) (q (q (q (w 0x14c39d827704c6 0x109c014822b0056 0x260c51b830b0cf2 0x1dca033c055105a) (w 0x19c24785c311c6 0x9dc416806b004a 0x260c51b802900aa 0x46403688bc804b)) (q (w 0x6dc05184f704c6 0x1bac1a38ae9137e 0x6a42e187730892 0x1cec13b85850d3e) (w 0x1c043648025000e 0x109c11580530d6a 0x260c51b830b0cf2 0x177a033c0290056))) (q (q (w 0x14413896f13e2 0x18da001c00300da 0x28c08c806f02d6 0x1cec13b89f1041e) (w 0x1b4438e86b50e02 0x19e421380530056 0x260c51b822b0616 0xd5408c40058052)) (q (w 0x240db82e905de 0x1dcc001806b000a 0x1c0438e80670b86 0x1cec13b86b50da2) (w 0xa4115802b00a6 0x28dc1858679084e 0x15c47640039306 0x6dc13a8069104e)))))) (q (q (q (q (q (w 0xbac5638449068e 0x94001852d0272 0xc2c13b8a370cf2 0x1c014873b1306) (w 0x6a41a382388007 0x243417582b10d3e 0x4cc29681390612 0x19c413b828105ba)) (q (w 0x248439d872b0616 0x124c58b402580aa 0x170c16382930ee6 0xda4395827703a6) (w 0x1ad439b86e501ce 0x14c0038003004a 0xc2c33c84270456 0xa40158983146e))) (q (q (w 0x1e27b80048007 0x6dc09c85c30ee6 0x231c1a68ae9137e 0x19e4014873b04ee) (w 0x260c0018a370616 0x26fc0db8006804b 0x19e4014873b15d2 0x16f2003c9830616)) (q (w 0x208c03580050012 0x1dcc0038355069a 0x9dc35a85c30e02 0x8ac01580530e76) (w 0xc2c33c84270052 0x164c18003146e 0x6dc41180571175 0x4e41848ac7056e)))) (q (q (q (w 0x1cec3958277000a 0xc33c8a370052 0xe01289830616 0x249a002c3a30951) (w 0xe00180079662 0x960328a710fa1 0x1b42014c4e7133d 0x19e433a83190c42)) (q (w 0x148c29086d08057 0xb544e0402b8056 0x15e10982f880ab 0x2ab2033c2d713f5) (w 0x1a60d0859d0c9a 0x1bba035c3b3094d 0x1b60668a3d03ba 0x1a02040c12100c9))) (q (q (w 0x2461938a51046a 0x26613a82db0e71 0x1682051c5490d8d 0x1a3a080c4710cc2) (w 0x260c4b8867713ce 0x101208cc7cf0f9a 0xdc4a341218992 0x12201bc053004e)) (q (w 0x9e02980270676 0x221209cc52f1019 0x11cc48b85db0b12 0x2b8c34088f70c4a) (w 0x2c520a1c6250d36 0x100403241bd80f6 0x85c1098125023e 0x85e3568894823f))))) (q (q (q (q (w 0x232c46684db11b1 0x20a42eb882e8457 0x8e60d48962846b 0xd1216bc4630cb1) (w 0x4d456d87850752 0x147446d85cf0f06 0xbbe02982350ada 0xc2645f8acd1175)) (q (w 0xc9e11a805313c1 0x251219dc0530d91 0x14c36643c980a6 0x176029805c880b) (w 0x1ad2213c0530da1 0x14c03a448d80a6 0x14c35b4075846a 0x8d436a4493846a))) (q (q (w 0x14c36c44c980a6 0x14c49c44db846a 0x8d43534589846a 0x16be11a86ae8b3b) (w 0x16f602982351029 0x1ac22e1c2350d55 0x8d400745df846a 0x21e11a8086801f)) (q (w 0x1faa131c05304c5 0x16da30cc053046a 0x5b22dbc23500a6 0x22a0b6c053046a) (w 0x14c47f408b846a 0xf6029803c8c6f 0x122a042c2350109 0x14c3d7448b846a)))) (q (q (q (w 0x14c4a7463b846a 0x14c4a44661846a 0x14c54a46a7846a 0x4be029812e8d57) (w 0xcd611a80530669 0x1ab611a8053141d 0x1abe02982350db9 0x127e0298235093d)) (q (w 0x1ac611a805310a1 0x1dba359c235132d 0x2c1235ac23500a6 0xc7a35bc23500a6) (w 0x8d423f431f80a6 0x8d4117447f80a6 0xe60298038845f 0x1f02206c0530819))) (q (q (w 0x6a364c23500a6 0x11aa00dc23500a6 0xd12235c053046a 0xa521a2c23500a6) (w 0x14c151429580a6 0x8d402984b48547 0x14c11a813e896b 0x8d40298744827f)) (q (w 0x14c11a84508d9b 0x14c11a899888a3 0x8d402989ee8da3 0x8d402980d88dab) (w 0x8d4029822c81b3 0x8d60298832845b 0xaa127c053049d 0x132419d402b80a6))))))) (q (q (q (q (q (q (w 0x1b662ce833a80a7 0x1c0236ec31316ad 0xa6c0ff46e78bbe 0x146420246eb853a) (w 0x1bbe28285030916 0x76c16680bf0541 0x27c449240bf847a 0x18d631a891c8e6f)) (q (w 0xbea39cca3b0ce9 0x514131474586ca 0x1e0e4cd82568edf 0x1e5e43284d311dd) (w 0x203a3d7c1d900a9 0x18f640b880b0c7a 0x227a3a2c745002d 0xf2435a47c1911a))) (q (q (w 0x164420a844109c2 0x1622270c1970eea 0x281448046b58ec6 0x1dd6486855b0abe) (w 0x1a244a1827302f1 0xedc57f41799216 0x12aa3e2c5530c5e 0x76455f47d38046)) (q (w 0x1ad635a83fa8fb3 0x136a0c3c18704b5 0x814368425b8eba 0x23dc4e346d18412) (w 0x136c389803a8fd7 0x5660ac872c8077 0x1f603e80790b05 0x10c2c1817b0211)))) (q (q (q (w 0x11b41f441098f86 0x8dc0fe446d876e 0x37c06041fb83f6 0x114c1d981fb03d2) (w 0x12c169846d00ca 0x7f607089348183 0xedc1f48433094d 0x5c0f581fb00ca)) (q (w 0x7ee02582d30182 0x12c16c80c90215 0x32c0aa8a768193 0x1edc26581628217) (w 0x32c16d80fe82ab 0x8de38b858881ff 0x111416cc4c915f5 0x7160f481c48867))) (q (q (w 0x11164f486f90b11 0x147c24c81370a01 0x1fbc3b587f10ef6 0x12641d4834488a7) (w 0x1e1c4ba87f11412 0x81436c43458f0a 0x8b2236c3f707e2 0x1622389c591032e)) (q (w 0x4dc08b472d8dfa 0x5ac3664137812a 0x1a4437c8a4b0a02 0x1b362af89710ea2) (w 0x1dec3d089890e25 0x149c3f887ef0fea 0x20362d787648e27 0x203e4f485710991))))) (q (q (q (q (w 0x66440ac27b022d 0x1bf42458501026e 0x1be418a844509b6 0x1f743a8869106a2) (w 0x190448948178f72 0x72c270481b9496 0xa4c1488503017a 0x205c0048279022e)) (q (w 0x1a441a886f9062a 0x1f743a887e30dae 0x1bf43dc87e70f42 0x24da0e5c4450dc2) (w 0xd7c1c344e19562 0x1b86164847508e2 0x1e843e689710601 0x146c27f43018faa))) (q (q (w 0x2d9c00b451b87e2 0x16341bb48178182 0x1fdc35d86c10cde 0x193432c458d8fe2) (w 0x2bc416248239266 0x16f638285bc858b 0x19e404384210d55 0x1fc409e858f0cea)) (q (w 0x16ea043c79f0fc6 0x2be13d80d7015e 0x12ac1db80c500c9 0x6140bb40c5894e) (w 0x1f1c5498b2082ef 0x109402941858ab6 0x108633787cd0aea 0x16ee48085d711f9)))) (q (q (q (w 0x2672355c72103c9 0x4ec1238161012a 0xddc41c837503de 0x27b414982e912d6) (w 0x1fdc36b873b0d82 0x9dc15b87f10fde 0x67c0fe413b85fe 0x67e275881682c3)) (q (w 0x13ac07f816103f5 0x13ac06489b081ff 0x10320b0c0190193 0x2aaa0f7c5f50992) (w 0x6a427480a3044e 0xd7c32a816683f7 0x7f64338275070a 0xaba123c98b0fa5))) (q (q (w 0xdf412381e9003a 0x1b1c2d081a103fa 0x152437081fb0d3e 0x34c3d441fb90ce) (w 0xdf631083c883fb 0x103613a82d50709 0x2021adc35b11a5 0x47c00b83fd02fa)) (q (w 0x1faa040c2150426 0x1dca08fc69f1506 0x1ac3e9417d890e 0x1ae03580c48a93) (w 0xf3201dc5db0075 0xb540ef40c584b6 0xf3619082a50542 0x16ba2fac4eb00d5)))))) (q (q (q (q (q (w 0x84c4a1465584f6 0x1f1e34386c785ea 0xeba1fcc80d07f1 0x161c06e47d38846) (w 0x68a2c3c34d0b1a 0x5f20d1c0111322 0x26ca0bec03d04f6 0x65419d458d8792)) (q (w 0xbf4511837b0826 0x180c22e8b14901b 0x250c03548178c0e 0xfdc1f886d8904f) (w 0x6441a8837687e3 0x72c1b786909053 0x1f74322819512e2 0xc543dc8a2d144e))) (q (q (w 0x20b62b884448397 0x20be4838adf11bd 0x1732419ca7d00c9 0x144c45f47618ec2) (w 0x8dc10648359172 0x40e08181ac846f 0xbb20d6c1c10435 0x1b442fc421b8226)) (q (w 0x145428146d18bf6 0xc57a45158dde 0x20e635685148ddf 0x247408a811107e1) (w 0x97a08ac8111166 0x1eea10ac21506c6 0x204300425f8926 0x9ec1f840818c06)))) (q (q (q (w 0x24944ac891c86c7 0xb4c02581088927 0x180e2eb8b608213 0x1c6a3ddc1110675) (w 0x2192421c04b09da 0x177c378484d8bae 0x14022efc0db078e 0x27404d87070ea6)) (q (w 0x163a04dc7db0906 0x1d3430b879d082a 0x65451344158c42 0x58449846178632) (w 0x1c4c17747078112 0xdb433c47db924e 0x1f6c35387dd0f36 0x19443898a750d22))) (q (q (w 0x11ec29389270bd6 0xf5c221858c86db 0x1e8452684230b1e 0x4ac3f887f50ef6) (w 0xc5c57b83470d22 0x149c408836910b6 0x24c37c803887af 0x25c42ba8499096e)) (q (w 0x65c0c8877b0f0e 0x19e451387e30fba 0x1322049c47b0a4e 0x4bc211ca750df2) (w 0x104c19d89170e8e 0x16ec049831707ae 0x185c52988b306da 0x24ac47a8aa708f6))))) (q (q (q (q (w 0x149c49388110ca2 0x24e486892511ca 0x30c55a8ab903bd 0x21e41bd40c380ca) (w 0xdb60cb82c30b2a 0x16ea1bdc1e9055d 0x14242dd43d78a1e 0x142644588b28887)) (q (w 0x24aa287c797122d 0x212c11d47078e0e 0xab616582ac8477 0x2cfa0d1c2cd0345) (w 0xb4364471380c6 0xce634e8338805b 0x36234ec2cd152d 0x11f428d40d992fe))) (q (q (w 0x9627380248a37 0x17c2364c2411125 0x137405a45f18d32 0x562b78014816b) (w 0x7ea060c4eb0181 0x11f422941fb85aa 0x11fe4f9847e88a7 0xd12000c0010529)) (q (w 0x14ac20a42958906 0x100e20185ba868b 0x16ea204c4090b75 0x14dc2dd4407880e) (w 0x14de29c85ba882b 0x16ea29cc53b0b75 0x15ec2dd453b8a7a 0x15be2be85ba8a7b)))) (q (q (q (w 0x16ea2a2c5450b75 0x15042dd43ff87fe 0x4a609485ba8a83 0x16ea091c1230b75) (w 0x150c2dd45478a8e 0x14fe29f85ba8a87 0x16ea072c0e50b75 0x142c2dd407780ee)) (q (w 0x141e28385ba8a17 0x15fa286c50d0b75 0x13cc098457b89e6 0x104627984108263) (w 0x103a205c4f30815 0x13cc00f440f89e6 0x13ce2798556803f 0x2022abc06d02c1))) (q (q (w 0x63400a4081944a 0x63604481e6802b 0x185a041c5650105 0x9e400041e78a5a) (w 0xa562b682948003 0x20f22bec4e90be1 0x24822bfc47d0f7a 0x1ab22ddc91d0c1a)) (q (w 0x1dac3b986b904fa 0xf1c1d48ada8be3 0x17c41fb84fe8c2f 0x9f408a45f18ed6) (w 0x176c44241159166 0x1ef62e28b288f2f 0xc9c10584890d59 0x1cec3b582e912d6)))))))) (q (q (q (q (q (q (q (w 0x1fbc30a47db84ee 0x1f6e1a687db1097 0x231c459884b1219 0x13dc4f14851924e) (w 0x1cec174896b0bde 0x226c13b87db10a2 0x18442d6890d1022 0x231c459834d0c26)) (q (w 0xefc1cc44f7924e 0x1ab42458589074a 0x17cc104820b0226 0xf242d682e905d6) (w 0xba63088613080a 0x86e2f7821b0669 0x140c089811100a5 0xcd632086430bda))) (q (q (w 0x13fc10584891071 0x13f417843998bfe 0x4544f143a58cd2 0x19a417841158a02) (w 0xf242c481130a0a 0x17bc2f683350a32 0x1cec2af86410c86 0x10443e242f18ed6)) (q (w 0xba421f801111aa 0xb9c171858909ee 0x1a1c1e4838f0226 0x144428c88390a2a) (w 0x17fc1cc82090416 0x2d642dd85ad0c16 0x1b2c3b5873b05ba 0x184c17886950fe2)))) (q (q (q (w 0x157c408891d0c22 0x249c463834d121a 0x1a1c17e82ec85c7 0xe9408a851109f2) (w 0x1dac17882e30be6 0x16b4408860b0e76 0x2d6448e86130c22 0xd3416e890d0abe)) (q (w 0x231c4258927118e 0x249a08ac90d124e 0xacc0f242e38efe 0xd440c8882906f2) (w 0xbf444d87270b12 0x1a1c4dc84270792 0x231c40885110a32 0xb9e24188f483cb))) (q (q (w 0x1db4264810f0a02 0xdac2ec858d07a6 0x297c3f7876b1022 0x644029410f8abe) (w 0x20440878053832a 0x297c3fb86c103ca 0x1844306860b122e 0x231c5ac891d0c26)) (q (w 0x22cc48689270abe 0x43e17188e5022a 0x1fbc3b582e709fd 0x24741fa855f0d1a) (w 0xa5c15a80bc8323 0x2413c81b70522 0x226c372871d041a 0x26e4246842705fa))))) (q (q (q (q (w 0x64428885190d0e 0x1fbc36b86cb0bfe 0x43c1fa868d0fe2 0x18442d688110c16) (w 0x157c463891d0c26 0x454459890d124e 0x261718b5911ca 0x122c28a88150e09)) (q (w 0x1be03785ff040e 0x1bdc087c3630e09 0x14642d6806f09ea 0x1234202889b0e02) (w 0x204428885191372 0x1dac3f888b3123a 0xd3c34a87ef0d96 0x16420c8c9270abe))) (q (q (w 0x65607381970112 0x1e2a0dbc8c7121a 0x43c03741e5865a 0x123420287010916) (w 0x1b5c2d680010dba 0xcc4085868680df 0x176446a84eb033e 0xac41598885122e)) (q (w 0x21ac0f2889b00de 0x2394408807b036e 0x1e8436587f11166 0x1dac3fb86c10fea) (w 0x231c1a786950fde 0x42e48689270abe 0x7a42418a210e89 0xacc157888511ea)))) (q (q (q (w 0x38444d806f0562 0x24744088b0303ca 0x5c45988c711ca 0x1b2c3f8886b048a) (w 0x1dac0c887f70d82 0x231c1a786950fde 0x42c0ca89270abe 0x1a543fa87a10322)) (q (w 0x4541718009069e 0x1844486860b0abe 0x247449385bb0c26 0x264638b5911ca) (w 0x1dd4285842b07a1 0x1d244b886910ab6 0x39c2a08927151e 0x2962037c89b121a))) (q (q (w 0xfac25785ff0e16 0x235436587c5076e 0x1dfc59785d90fde 0x38648e85ad122e) (w 0x42e17d807d0a15 0x150448680e111e9 0x249c037834701ce 0x13ac3e8406f918e)) (q (w 0x1bc4358ae301c3 0x1a1c17e89b91446 0x534522406f8a82 0x2b2c2858afd07be) (w 0x43e4a5842b073a 0x252c5208add0a15 0x141c0c0850c822b 0x10dc01e88f48303)))))) (q (q (q (q (q (w 0x9fc14d82af03c6 0xbac559815f02fe 0x2044086812d0152 0x4b60ab88b305fa) (w 0x65c1bc88791689 0x193c46a84eb10d6 0x1b04486807d08aa 0x247448b887b0fee)) (q (w 0x156c25f8927069a 0x82c096850b08b6 0x4542ff84a70412 0xbf42d6818107d6) (w 0x1cec3f887ad0efe 0x245c43d87ef0d96 0x231c459834d123a 0xedc571412d924e))) (q (q (w 0x434559801102bf 0x12bc255810f0a1a 0x21ec3f7873b025a 0x1bc459834d122e) (w 0x242a0868705fa 0x249c2dd860b118e 0x24145ac88e5123a 0x262dd8b5911ca)) (q (w 0x4ac39883c70db1 0x243440888f51256 0x231c1a68917091e 0x1fd43d08aa7124e) (w 0x9f413f88c71466 0x2582037c9270efe 0x226c03781918d36 0x11ec47a406f84ee)))) (q (q (q (w 0x67e493808d032b 0x245a0dbc9d10fe1 0x18442dd806f033e 0x247430980090c16) (w 0x179c46a406f96b2 0x19fc2a288f6833f 0x2a9c03741e38d02 0x81e34d8af280df)) (q (w 0x24342af847d0119 0x84413984568413 0x151c2a2803300ca 0x1a6c4b08207121e) (w 0x247449389170412 0xe4c01d84368067 0x16b44ab841b001a 0xf2a01dc5890ec6))) (q (q (w 0x6e400684370bb2 0x1c5c3ae803b041a 0x231c1a7858909b6 0x1ecc10483470066) (w 0x16b43b987ab0e0a 0x2342b4856b0aca 0x247445989170efe 0x1fc443d8927121a)) (q (w 0x184c2d6860b0e0a 0x1bc004891d0b76 0x654493891716b2 0xb2c517400d8012) (w 0x263c06982a1054a 0x51a019c32d134a 0x15a43c080370626 0xd3c3bc86a9037e))))) (q (q (q (q (w 0x2dc15a819706a2 0x15a4396811a806f 0xd3c3bc80370abe 0x253424d403786a2) (w 0x162401686410ad2 0x9ec01b86370a52 0xcc44d80b704f2 0x2434408886b09b2)) (q (w 0xd1c24786691166 0xde4638351069e 0x167410683f312ad 0x27fc213833b0e3a) (w 0x1fc43f7877b0d96 0xee32085690d1a 0x1e7408d855f0e61 0xc4c4ba877b0d9e))) (q (q (w 0x1c0431b89ff0172 0x132403a85890676 0xd441a7803b00a6 0x204413c827b1256) (w 0x231c2478669121a 0x29c00f85448077 0x6b40e081a300f2 0x53c14f82a1145e)) (q (w 0xcb416689a5131e 0xdc01d889b1372 0x22cc493891d068e 0x1e40d681bc806f) (w 0x1d643d89168077 0x24ac4a8877712e2 0x1e61968511091e 0x6b2053c5c50939)))) (q (q (q (w 0x249a08dc2f904ae 0x24006803700f2 0x26e448e86110c26 0x1bc4598b590c16) (w 0x51e2a2806480f3 0x123c16682a90065 0x226c03c88b31136 0xce5ac800900de)) (q (w 0x1e6247892b0931 0x14a4016892b0935 0x1e6247890d00f2 0x1bc406d807311e9) (w 0x2e405b8829091a 0x1b0403c828b050e 0x1fc43fb877b0f0e 0xcc13c827b00ea))) (q (q (w 0x204430588c7006e 0x2d643098611121a 0x1bc004891d124e 0x29a2004c00d0cd2) (w 0x1bc45980090d36 0x263058b590b76 0x19a42af89930d19 0xce1f58506801b)) (q (w 0x108a01bc55f010d 0x51a037c9710aea 0x1a1c49240758a8e 0x8da03cc2fd062a) (w 0x2a9c57040db849a 0x3dc2c8414791ea 0x287c46340f789fe 0x156c285414f921a))))))) (q (q (q (q (q (q (w 0x27e1cf809e835b 0x16920dcc5510011 0x142a0dec4710a7a 0xb5a0dfc1290ade) (w 0xd7c1c441c188e2 0x1664270827308c6 0x1a7c34489370b36 0x23dc2a7867e840f)) (q (w 0x1a7c3058b59040e 0x152c5ac42078012 0x82e4948b588413 0x47c106c47506fd) (w 0x1a7c3058b5911ee 0x2410582070012 0xf9c230871a8417 0x14dc29d80648423))) (q (q (w 0x16cc5898638846f 0x169c48b80b7097e 0xb44459847110d6 0xe341ac835f1136) (w 0x1a7c48e838913f2 0x11f4288820b040e 0x2d6449b82730a72 0x1a7c23c424d8012)) (q (w 0x82c0048b59049a 0x9343448b58849b 0x82c30580090d3e 0x182c08f8b588417) (w 0x1a2208fc2070012 0x182c5ac87eb041a 0x824004811f0d3e 0x47e004820b11ca)))) (q (q (q (w 0x22ca103c2090011 0x278c1a3834d0466 0x140427f810d0bda 0x2ea104c7050f1e) (w 0x1624371849d002a 0xc0c1518405005a 0x86c3dd401588f6 0x1dec39f801505da)) (q (w 0x190419a878f0f26 0x1fbc34b85ef0c86 0x17c413b827f04fa 0x8240dc88b3069a) (w 0x184430989270ada 0x2d643fd8539126e 0x231c004891d1022 0x23d423d8511023e))) (q (q (w 0x279200ac20711ca 0x43417c41b98ada 0x1dac28d85f0840f 0x11f41a686970fde) (w 0x82e2a888b28413 0x221446a826b14cd 0x182c34c85db0bb2 0x8360048b59122e)) (q (w 0x2d8410dc4770cb1 0x2d6434c820d0c9e 0x83648b860b0012 0x16840d584ed16c1) (w 0x11c403d86990b4a 0x1a64344820d0382 0x47c004860b16b2 0x142a00ac917002a))))) (q (q (q (q (w 0x15b4104411f81ca 0x7061e3859c8357 0x1efa00ac0150b75 0x1e6412d420d8576) (w 0x236c37c89f512ca 0x1432126c4830996 0x14f428342578246 0x1732135c40704b7)) (q (w 0x174147875b075e 0x19dc4f98a7b090a 0x1e944c18773072e 0x8fc0ff428b91f6) (w 0x163a0ffc04b1422 0x19211fc68d16ba 0xa3e3008b550806 0xe5214dc55b0a0d))) (q (q (w 0xd6a151ca7b0a5a 0x102430042bb880e 0xb5c3c680e485af 0x20449f42d78246) (w 0xb8e20186068103 0xa9e0938181054d 0xe32173ca9b0045 0x89c139862900d2)) (q (w 0x141a034c537046e 0xe7425742e9880e 0x142c2168b2685db 0x19fc34182410a0e) (w 0x14d424687948483 0x2c3417588a685e3 0x434352833705d7 0x156c2b2850b0482)))) (q (q (q (w 0xbee2a082fd0b0a 0x24dc31886990149 0xc4e23b819e814b 0x231c40881ab11e9) (w 0x198c32c82730c66 0x239429c85110d32 0x24dc318821d0a96 0x17ac3fd80a51166)) (q (w 0x18ec3bb84968357 0x196c2b684c30c66 0xeac442827111ea 0x6ac23b831311aa) (w 0x144434c80151022 0x239423e89370c62 0x29445985390a96 0x2d42052c5eb0ff6))) (q (q (w 0x8243f782050d96 0xc9a0d5c34d0d2e 0xd542fd86d10a3e 0x1c144f187b50f1e) (w 0x17ac00a88110db6 0x17ea102c8e508fa 0x5440885f908da 0xb9428042098bd6)) (q (w 0x5c40b743138cd2 0x8e451a85d482df 0x6a427480a282e3 0x2a7c21c8b008147) (w 0x1d7c4d886a515ce 0x10d43bf43278a82 0xa8414f814b0462 0xd34459832d05ee)))))) (q (q (q (q (q (w 0x52e214871f068e 0x42118c33d1649 0xcd615084af076e 0x1a0c216832d0301) (w 0x1c34201812c86c7 0x1a9431787c50d0e 0x194044814b06c6 0xcd447a80cf004a)) (q (w 0x8c44a189b1124e 0x4b657188c70562 0x8f400889430089 0x2464066878b09d6) (w 0x4b444282bf10d6 0x193a022c8c715c6 0x7a422e80230802 0x1a940fc865d03d6))) (q (q (w 0x119c130843d0cfe 0x1e84360859506f2 0x2a9c4d687f50fee 0xd3447a8025121a) (w 0x3b4078892715c6 0x221402282311286 0xac4463886b057e 0x22cc39282fd00c2)) (q (w 0x28fc4974045865a 0x3b40af804481db 0x184485892e808b 0x8c44a180450d0e) (w 0x231c43582bf110a 0x11419a8ae2808b 0xafc44282311286 0x11615888c710d6)))) (q (q (q (w 0x4403280cf0541 0xafc4428231008a 0x11646382b110d6 0x8f44a189b115c5) (w 0x116022878b1232 0x33c03281dd0589 0x443c582a1053e 0xd0a076c0450562)) (q (w 0x3b40318061004a 0xedc5b240f1874e 0x4b42c58044825b 0x52e0768553019a) (w 0xd9c09885830a0d 0x4140f982af0306 0xed406f80ab02a6 0x52c0ec84af0856))) (q (q (w 0x246406681e50f16 0x154c07880610562 0xab412340df81da 0x4c62a9804f09e2) (w 0x22a20a5c5d70451 0xb140f6814b0586 0x1840d98281091e 0x3c4076813107aa)) (q (w 0x11602280df058a 0x60206fc90b0d49 0xcfc01240ed8806 0x18fc48540f1867a) (w 0x245a098c4f10d0e 0xcb4459834d0e9e 0x65c022813105fa 0x249c48688c710d6))))) (q (q (q (q (w 0x11943294131923a 0x48c1a3840f0af6 0x52e58a82f9134a 0xcec2c6822f0ac5) (w 0x7443d0841f0b2a 0x1fc43f987f50f0e 0x195c0a5415f81ba 0x57c459897b0c3a)) (q (w 0x6d447a8aa70112 0x22140ef8a2f0042 0x33c15282a10596 0x18c4485862f0266) (w 0x65c48e88110d0e 0x194448688c710d6 0x8609883d5124e 0xd340e481b111e9))) (q (q (w 0x8417e832d1166 0x24344638045124e 0x157c17d402190d6 0x1d2439d89710d26) (w 0x18d41a681c90e96 0x1a0a098c8b305fa 0x249a0a5c0210d4a 0x840a5832d0262)) (q (w 0x114463890d10d6 0x440968ae28043 0x8601080cd0f16 0x91c0324131874e) (w 0x57e0ec8abc8297 0x139c2a485e1110a 0xd0a0c1c9210686 0xcf419f80250262)))) (q (q (q (w 0x8601081310306 0x312098c3a70685 0x25c45378a150df2 0x1e6c1fb83f50f0e) (w 0x259c2c880f70f3e 0xf5447a80890906 0x1444493855f033e 0x2c94442891d0a82)) (q (w 0xcf43c5886b032e 0x152c48688c71286 0xd1c13340218042 0x185434880ad1166) (w 0x11c37a897101fa 0x1644442879f0f36 0x15044a1855f164a 0x249c34381970a22))) (q (q (w 0xec4312890d09be 0x11e46a878b10d6 0x2212062c6a5011d 0x33c15082cb0bd2) (w 0x2484062854b086a 0x231c02288d5008e 0x2c943f040478042 0x1a9431286871286)) (q (w 0xfb2062c021011e 0x10d42a480cf0fb2 0x3142a583b109ce 0x4b2023c021008e) (w 0x2b144d640c5819a 0x94486412d869a 0xcf417e8927025a 0x23d419688b3067e))))))))) (q (q (q (q (q (q (q (q (w 0x23c33e80c510d6 0x840238ae30022 0x23b2010c045118e 0x22c2023c981108e) (w 0x211c06e8ac3078a 0x26ec453412d8ada 0x4b609688f111e6 0x230c45d83c51189)) (q (w 0x178c451412d825a 0x6c62af8ad88307 0x20620e4c8d10041 0x7463e68971008e) (w 0x77e2ae855f11f1 0x4560c08115094d 0x15241d3815f07d9 0x57e0e4854b09ce))) (q (q (w 0x1a1a0f2c1df0b1d 0x2b5418441eb9216 0x24ba114cad9008e 0x6320f5c0cf03d6) (w 0x29ba0c6c8ed03be 0x270c3d0818d07ca 0x19bc04487cd0faa 0x1284592804d0f22)) (q (w 0x14442a08943094a 0x1140af808903d6 0x1a1a026c1c90042 0x142a06fc68301be) (w 0x11220afc50d1296 0x13401082a10596 0x1a342af88ec809b 0x1e2c026418d91b6)))) (q (q (q (w 0x1340788130809b 0x45608a84aa81e3 0x1d8c43a80d708d5 0xd3c1a68589114e) (w 0x2754436413186a2 0x198a0e4c85f10ae 0x3b425541eb84c2 0xdda076c553022a)) (q (w 0x1b040e480471356 0x8c63e687d712e2 0x21140b483c301b1 0x24441a4855d1462) (w 0x8f645a88d711f2 0x137c11881c90452 0x1f344e18971036a 0x98411488c884c3))) (q (q (w 0x229a114c7cd12e2 0xd34098844f14de 0x72411e8131831a 0x1f3c3b584df0462) (w 0x8f63e689c312e2 0x21142ba816901b1 0xc2402383530906 0x216445f88a11176)) (q (w 0x17ac11e88b71192 0x1f344b889c30452 0x91c0da80ed0cde 0xbf4010804509e2) (w 0x442a98413065a 0x6d607884df009a 0x2b62114c9ab10d9 0xddc13782291582))))) (q (q (q (q (w 0x1f343eb89710d82 0xd345698ad88453 0x1f3411489711662 0x19ba114c0890cde) (w 0x22fc45d88c10702 0x100c11488c91186 0x8402284af0302 0xedc2a9832d05fa)) (q (w 0x13400881b50112 0x18bc1b6422981e2 0x4b4319868b1156 0x1412096c18d069a) (w 0x1c0c1f5823d85ca 0x16b424187c503be 0x23e448f89231222 0x4b64b8812d116a))) (q (q (w 0x65c2b182d90b29 0xd241a5848303be 0x22d447c89110ca2 0x17ac04781310d4a) (w 0x1e8436081c9025a 0x8c43b589711386 0x1f3c3e687d50fae 0xbf401080450cde)) (q (w 0x2241ea8413065a 0x3c40268011036a 0x8f4381408f8452 0x35c06c808b0726) (w 0x270c2c48a31108a 0x1f342d885750ed6 0xd541a984830f9e 0x22ec184866f150e)))) (q (q (q (w 0x232442c88bf1142 0x224114808f1002 0xcb4010804501e2 0x7cc017408b809a) (w 0x1f45248105055e 0x57c28381530152 0x3b4257862f021e 0x33419f832d064e)) (q (w 0x1340088553018a 0x22c166891901e2 0x24441a688aa805f 0x1f40d88aae80fb) (w 0x25c4196802f03a2 0x3c4498866f0f9a 0x442a9808b018a 0xbe0228021009a))) (q (q (w 0xbc31582ed024d 0x314066832d1232 0x13400885530116 0x8404580c50f96) (w 0x8602680110aa6 0x10d4481805f104d 0xcbc0188826805f 0x12ac385802f02ae)) (q (w 0x16a40a884aa805f 0x622022c4770e12 0x2d1c1fe801706ca 0x1c2c2518685103a) (w 0x13634383311446 0x25c442381ad0d21 0x1c2c15a82930e52 0x17e44d80ad10d6)))))) (q (q (q (q (q (w 0x152c3368a3f119d 0x22e497854b095e 0x233c0a686310681 0x152c010850d0cda) (w 0x15b43e0408f8aa2 0x13ec17540a99122 0x186c17f834d1626 0x3162b688bb114e)) (q (w 0x2a406281830d21 0x1cec49785510762 0x19bc3e689710f9e 0xe7404788190042) (w 0x844978b1f0116 0xe74047408b899e 0xd3402f8841095e 0x22cc3fd827705fe))) (q (q (w 0x231c493889b11ea 0x15441d8854b0116 0x11202fc021125e 0x17c34c854b09ce) (w 0x116497857d125e 0x193202fc8d115c5 0x1434045c2d70252 0x1004300408f8806)) (q (w 0x11c1a386c6818b 0x1140108b1f12f2 0x35e2a08943065e 0xbc203ec07d117d) (w 0x1a32076c591083e 0xe740c040f18efe 0x288c1db8184820b 0x142c09180df065e)))) (q (q (q (w 0x43e2a080210ab6 0x1894343808f1445 0x4b62a085550d4a 0x150406f812305ed) (w 0x1c2c018810a8263 0xcc41db80e1095e 0x150401081311446 0x32c06f4031825a)) (q (w 0x13ac07084ab1446 0x37e18880ec8197 0x1f344b88a030061 0x2c7c0aa810f0cde) (w 0x386022805f0042 0x5f2076c3f70cc1 0x1bb4483810b8b56 0x22544f4848314de))) (q (q (w 0x270c40388bf11da 0x43e4b8818d04a6 0x120c126800b01d9 0x224444c8b2f0c82) (w 0x1982076c2530d16 0x5f2005c00b0726 0x25942e8863d0dda 0x15d426d875d0016)) (q (w 0x1dac2418a6f02de 0x94c34589c312e2 0x4c447488ee8263 0x1f3c3b582dd01da) (w 0x19bc3e689c312e2 0x6cc02684ae81db 0xcc4026c3b708e6 0xbc31286871446))))) (q (q (q (q (w 0x155406b86a50196 0x11c0c6810f01da 0x19bc3e787cd12e2 0x17c1ea81550af6) (w 0x3840108045163e 0x11455380f0805f 0x2a3c36e80de81af 0xad40cb8031068e)) (q (w 0x1504065886b0112 0x231c408848f0ce2 0x2a9c48680211136 0x1b043fa87a1008a) (w 0xa141ba40318fee 0x87c11185cd0512 0x16bc2ce87190eaa 0x1dfc2fd85f907ee))) (q (q (w 0x204416e83d5091e 0x1fbc36587a7002a 0x231c37b87f70d82 0xc4241870504f6) (w 0x35c3f8891d11ea 0x17e206fc0211136 0x93a070c6610c82 0xd4407083f707ea)) (q (w 0x1c1413d80df069e 0x1b2c01884830dee 0x35c3f887ef0ed6 0x17c00a891d0ff6) (w 0x8444d88c705ba 0xbc0228aa711ea 0x17d402688268063 0x29fc51183310cfa)))) (q (q (q (w 0x1a4459c83470f8e 0x155435286250042 0x84c103404d808a 0x14444a1867d0a02) (w 0xd3c0be40d78aaa 0x22455d8a8f14de 0x35c065807910d6 0x1dac36089170b56)) (q (w 0x1fbc3fb87870dee 0x120c312804d0fe2 0x155409686a50af6 0x17c47a8aa70062) (w 0x8444d88c71022 0x1c022802f121a 0x142c1a68b10805f 0x156c10b830915a6))) (q (q (w 0x1a442eb8ad68063 0x25c439d85410062 0x19bc3e7802f0f9a 0x840228b1f02aa) (w 0x2c085824c8063 0x28c424187990dda 0x1dac06e89e9114e 0x3ea005c2530d16)) (q (w 0x1dcc26d85ab0eba 0xd5451884830f32 0x2c45088bb04ee 0x6343ff807d04a6) (w 0x270c01880a9008e 0x1f3c3e6872b12e2 0x17c1ea81550cde 0x840228b1f005e))))))) (q (q (q (q (q (q (w 0x10c0bd89348017 0x143428584070b06 0xc62758541022a 0x43401884691081) (w 0x1fbc435873b1566 0x23d41e080dd05c2 0x114486805f154e 0x22cc17f834d04ee)) (q (w 0x2c44d88c7005e 0x1952005c0070042 0x1164221402184f2 0xc64ec886a805f) (w 0x1602021c25f0c91 0x142a022c47d075a 0x5a026c0170252 0x207400b405f8ade))) (q (q (w 0x2a60b68a3280f3 0xc2065c9730ff1 0x239447a847b12d2 0x35e1d3892e8063) (w 0x196206fc551125d 0x8ac23b804b0422 0x19bc22484bf12d2 0x1a6429c8a0a81c3)) (q (w 0x2354319821a81db 0x3c62b681b90d2e 0x23841a6813b15dd 0x90207dc8a5111e) (w 0x1f344b88ad90ab6 0x42e49786990a72 0x2dac087c4c50f6d 0x194400580fb0216)))) (q (q (q (w 0x22a406f892f074e 0x1f3c4bb826881f7 0x43c23e8a4316d6 0x2c06b8a551452) (w 0x35e59880df01f6 0x2c3a07dc00b14a9 0x225c357868f0496 0x382085cad7115a)) (q (w 0x175c08540e1963e 0x1f5c4b886c113d2 0xe9c2f586510f9a 0x24bc06b80df01da) (w 0x189434c800b01c2 0x22a449780d7074e 0xa342e640d7800e 0x3863d289750ee6))) (q (q (w 0x156c08683eb0885 0x1ecc4f1896b0bf2 0x23d44e8847b0e7a 0x9dc48b85b3069a) (w 0x29400a83a71136 0x822085c91d0efe 0x9f413f87ef0d96 0x6ac4f186970a3e)) (q (w 0x16cc1a680151022 0x23d2087c47d123a 0x1dfc085810f0ada 0x231c06f88b3122e) (w 0x249c497800b11ca 0x3c4076410b81ae 0x11ec3f889770f0a 0x189434c88f513a2))))) (q (q (q (q (w 0x9dc1a689170b56 0x37c1d3889b1166 0x231c49388e50216 0x35e005892f01ae) (w 0x37e54c8aa100e9 0x3b606b85d71551 0x178c0cb84330b29 0x1dcc40f809d0072)) (q (w 0x242452f890681e3 0x20bc23d80f08217 0x135c4e1897511de 0x190452f8a750df2) (w 0x1f343e789710d1a 0x290c4fb87d50f42 0x25c4085892f0ca2 0x35c0768a550f9a))) (q (q (w 0x54c53240f18016 0x277c0af80d50302 0xef43c383e3105e 0x2b5c56c812b0fe2) (w 0x151423989b90d0e 0x68c02588ef0c5e 0x24bc06b800b10ca 0xac422488d10bae)) (q (w 0x58c26b882b16d6 0x2c52a80f11432 0x42e45480ed01ae 0x13542c783010865) (w 0x230c41a851b09ae 0x1be407888b9117e 0x25d43b589710f42 0x2c3e787cd0faa)))) (q (q (q (w 0x3b4497865101ae 0x35c0b140f18216 0x126409b86b8821f 0x1e743bd81158ed6) (w 0x11142c886fd0f3e 0x27a406e864106de 0x144c23e868d0d22 0x2ec37487708253)) (q (w 0x163c04b83f507a6 0x1e8424c804509fe 0x114c3bd87050ed6 0x4a43f887ef0fea) (w 0x135c41585e3056e 0x19442d6810f0a26 0x42c52a8a1908fa 0x3c4005892f01da))) (q (q (w 0x25e59888a913ee 0x25d450e80b713d5 0x6ec1fc40ed8e56 0x4d45a885f9078e) (w 0x1dec3c386cb103e 0x1d1c04e87f10fde 0x2a9c0a38a13165e 0x276486881111ea)) (q (w 0x24743fd89170efe 0x25c49388e50012 0x51a078c00b01ae 0x245c47280f10cd2) (w 0x249c48e80d70016 0x35c005892b012e 0x6ec101824e81e3 0x15842c783a90b1a)))))) (q (q (q (q (q (w 0x207c24b80c716a2 0x2843bd86cb0f42 0x1fc43f787f508a6 0x285404685d9001a) (w 0x247440889170efe 0x1944289847d0abe 0x249c4978009118e 0x243400588e501e2)) (q (w 0x2c49580d7012e 0x2cbc460400981ae 0x286a006c8bf1176 0x25e23e89810a26) (w 0x31e23e89750229 0x1f3c2c8836f0cdd 0x27a437e80c70f3a 0x144c2af8981105a))) (q (q (w 0x42e29284b081e3 0x95a08ac7a10ac1 0x5c03284070a8e 0xbdc17c83650426) (w 0x23a094c81d1446 0x189404581290a8a 0x25c455480dc8253 0x862096c66f0f9a)) (q (w 0x100c468804b055a 0x21fc43281a300c6 0x22b409682c10586 0x24094862501ae) (w 0x3ec08784d7125e 0xbfc05480dc825b 0x1cec4b88897115a 0x19bc3e787cd0e56)))) (q (q (q (w 0x24094812d163e 0x3ec08784d7125e 0xd3413440a98bae 0x24bc00481290152) (w 0x49a054c8a9000e 0xb3414f80bf0812 0x151c0a7806510d6 0x18940088afd0a22)) (q (w 0x1fd43d0800b11ca 0x35c463834d0d22 0x24bc00481291166 0x177a008c0a9124e) (w 0x4ac25b827f04fa 0x24ac47a89d108f6 0x245c472890d1022 0x65c34887f10f0e))) (q (q (w 0x1dc41e986c30b2a 0x9fc13e83c7001e 0x11ec09589c90e8e 0x204449588f513a2) (w 0x1fc448b88e5121a 0xd3434887f50f42 0x16ac55380110826 0x194406b800b122e)) (q (w 0x4a44598927118e 0x3e054892f0012 0x4605480d7154d 0x245c34885ab036d) (w 0x3c44d82770022 0x239409488b3069a 0x2c05488c7124e 0x160a007c009125e))))) (q (q (q (q (w 0x3c43534011823a 0x1a9c30a80f08153 0x236205fc55f0a26 0x263c288810d137a) (w 0x18541a388a51372 0x1f3c3b588dd1302 0x205a07dc7cd12e2 0xa8441f82cb145e)) (q (w 0x26e4288897d015a 0x24bc0048625065a 0x11a08ec00f08fa 0x1f344b8811d00fa) (w 0x24bc004862501f6 0x2c00780d70cde 0x27a407d847d017e 0x2c33787cd12e2))) (q (q (w 0x18942f5865101ae 0x24ac007892f0012 0x2a203ec0d70016 0x11f43e6830112e2) (w 0x3da054c5130abe 0x3c41b78043089a 0x27a44c086f90d1a 0x2fe289855f08fa)) (q (w 0x163c1c88767026d 0x125c27f86b90ac2 0x1dac3d0810b0932 0x1fc43f787f50ef6) (w 0x144c2af847d017e 0xfec4a083d2817f 0x1dac27f83910882 0x25c3f7841d07b6)))) (q (q (q (w 0x2fc1a686150556 0x43c23e855f0a26 0x24bc328800b14aa 0x1f400780090bd6) (w 0x1f606b800b1256 0x1be42b883910d69 0x1e84085849709fe 0x25d43b589710d4e)) (q (w 0x1f3c3e687d50602 0x22a204bc55f08fa 0x21aa03ec00700fa 0x12640a780ad130a) (w 0xcb431687770f36 0x243428989270abe 0x1f4472847d01ae 0x1da205fc00f0016))) (q (q (w 0x11041fd80bb0dd2 0x13fc0a783a9012a 0x126424b881f0d72 0x114c3bd876b0f42) (w 0xaac3f887ef0fea 0x17ac05f88b30c2a 0x157c46382810012 0x249c06b890d0a26)) (q (w 0x2c03e88e508fa 0x35c005892b001e 0x17ac0548a5480fb 0x1f344b886150ca2) (w 0x20d404b40958cde 0x19440b180951172 0x2458f866f0bd6 0x1f406b800f125e)))))))) (q (q (q (q (q (q (w 0x1b9c06340958016 0x11f424b83a90dda 0x254003409792ea 0x1e06b800b1256) (w 0x25c44f485d90d4d 0x11f42af84d50eee 0x120404b40958a26 0xdbc406409792ea)) (q (w 0x16c02287770c5a 0x163c21183710866 0x1d2c3ce819b0b22 0x27a437c8691012e) (w 0xb74289847d0abe 0x1fd408a8096808b 0x157c16e80450fde 0x12543f740458a26))) (q (q (w 0x114459861504ee 0x20442f58651012a 0x11f4493889b121a 0x1c463892b11ca) (w 0x24bc004800f00fa 0x2a12003c00b01ae 0x21543df400988fa 0x3e174804c8017)) (q (w 0x11623e85130c59 0x18c4485807513b5 0xd841c5404d83c6 0x1a6c026405b8342) (w 0x1a6c438404d800e 0x2cac33f4075800e 0x1a6c03a88f70c5e 0x1c1678275000e)))) (q (q (q (w 0x1344974075925e 0x25603a83ec80fb 0x2434472892b1009 0xe204bc8f50906) (w 0x190405889bd0226 0x144c2bc80730c86 0x24144728205012e 0x28043c287770ea6)) (q (w 0x247413b89771626 0x157c04a80070286 0x1f447a8483121a 0x1f61ac809080e7) (w 0x1c34d80731166 0x226c3fd8927012a 0x1ce00380950286 0x1cc03a83c11061))) (q (q (w 0x1c04a869b00fa 0x1dfc2d9820480e7 0x1e8c0bc407d922e 0x1c19b869b1556) (w 0x56421d84f28123 0x1a6c06f89b70322 0x1cc1648091000e 0x2472039c007012a)) (q (w 0x2414497407d80fa 0x15440714091800e 0x11f426e80b70cd6 0x21bc43b88530b5a) (w 0x1d400585e51102 0x8e42c5400b80e6 0x2c0d482d10672 0x1340398075000e))))) (q (q (q (q (w 0x235411c886a8017 0x2c4c39485e7143a 0x29410581d304ee 0x1d4442800700e6) (w 0x67a04bc91d08fa 0x25c15c886b0472 0x1cc0038927014a 0x239444d8075110a)) (q (w 0x2c3fd804d123a 0x50c03a84488017 0x24404a800b000e 0x1e04a8073074e) (w 0x2d413c827b0059 0x136298802c8017 0x1ce2838409023d 0x108203acaf90969))) (q (q (w 0x1f344e1897113ea 0x67408c40918cde 0x182c49986330c9a 0x1a7c53c82750862) (w 0x25e0038ace812b 0x3b429983970015 0x11ec3e789751306 0x219447782bd0d42)) (q (w 0x28a44b480970bae 0x2640c389a28017 0x2c7c10689d31516 0x62c360803e8133) (w 0x1f5c32e8315007f 0x19bc21c88c10b46 0x13141dd8431006a 0xfa410887c3079e)))) (q (q (q (w 0x12c5458b6311de 0x11dc04b84490bae 0x28a4005809909da 0x24cc045400b91a2) (w 0x22c3d440998246 0x2952052c60b05fa 0x172c33d400b8016 0x1dec39987e30532)) (q (w 0x26bc24f40a98f02 0x14c405484988163 0x2e40cc40a9863a 0x3f205ac31d0a62) (w 0x62c37980b7004e 0xe2c070886b0826 0xb3c30585d501d2 0x1a7c53c827506b2))) (q (q (w 0x22cc334888507aa 0x9e413d802d04ee 0x1e1c35b40bb800e 0x3541dd84b90826) (w 0x41c1f483bd079e 0x12c5458b6305a6 0x2b405b886b09da 0x11dc47289251022)) (q (w 0x1c47a8669124e 0x1adc29787b8817f 0x2fc24d877b0fc6 0x204401680bb118e) (w 0x245c2d588e5124a 0x9e43348885124e 0x2c205dc00704f6 0x277429880b90152)))))) (q (w 0x16613c866900b2 0x245c47a87470175 0x239402c8669124e 0x176c0038811124a) (w 0x166005889b122e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,229256563482677),(2,990910679572709445),(3,253),(4,14227824723),(5,1085491219482968185),(6,14094321384192268394560),(7,8670969634719595348058),(8,67708074074124294982705300),(9,1072083882451229714027357880345),(10,15704457325),(11,13825851550),(12,905329640121639065),(13,465523227511554482182720107717172968800280),(14,89620802109591),(15,878288799226093659),(16,1787965339506991108),(17,959373385405841557),(18,1013427027637010588),(19,2804229382568962916361),(20,123709353992393),(21,122417759324477208761040900),(22,3136257265096450080786),(23,8191345274457871827034),(24,12618527793109743370271),(25,122060555370571),(26,121510263562434),(27,69787045954242076756675220959354322948),(28,2877899257575834312722),(29,1053945679448416415),(30,255041944849009797557095907332),(31,15975677593481564880952),(32,106663500832919),(33,33854018603831621241389086),(34,124828527693225132896772181),(35,1720498211481411646),(36,145140367032329),(38,37782363340198776116887570),(39,13423018121),(40,13826064583),(41,240183944479044117070688296964),(42,869297544567791780),(43,1058449279075852442),(44,4888617851578215834684284861833260),(45,9445746381770670342303),(46,1842014031989407748),(47,1013432525530710106),(50,13691617436),(51,72846082535912671397937305),(52,5192893616666457114417263889784922),(53,8117540287063193387170),(54,1013427026294808729),(55,8377598322045677775445611573297217),(57,8670969634719595249754),(58,63478344428853673424253514697448603652),(59,873787398823305306),(60,1058459174680379546),(62,579420016140011022359714029618),(63,3800452668132514504777),(64,71939794188725254859743413),(65,933445177628180499064689434688),(66,14463967798669093511201),(67,69787045954242076830466700853819899908),(68,15033630809),(69,8892393622245230207066),(70,4685954936513512489010),(71,72846488553451071154380890),(72,1416267481396513542438483257125509646218657796),(73,76171219024834237972807745),(74,7647065178708309145642887740907645),(75,1015929),(76,1085496715363180634),(77,846780609022182933502580416531),(78,2497856345618476897848970669928444068981547090),(79,128656552321223),(81,8892344070555909496985),(82,72846451470793591000612925),(83,12544276913065118285844),(85,873787398487720084),(87,217903743117077593395403317256),(90,4612068855185597153309),(94,10182981046451145187346),(96,7859245331035395948697),(97,7527145386516227129506),(98,1071986469458518211),(100,67707705116723724418359449),(101,38387859294705714559696952),(104,13826056386),(105,116558635663509),(108,26297014565956549695709207),(109,23576378033471526839533598),(110,1720444882952659003),(114,873801142919979098),(116,633901471185425953764293410992),(124,693273021504043199033845661704),(127,959377234501902489),(128,77380144799410672119701680),(129,67707852614109071773253781),(130,8117468220672055615578),(132,8265145766499528810649),(141,1053945679448416410),(144,37782732329135543350272032),(146,873801142920011931),(147,1062978718233215141),(151,948300458099523997570186256388),(154,12617996333166656921670),(156,12544348968460132958285),(158,15495828025202067570717),(159,2576175524320915706143609314377732),(164,123156108107928),(165,66498890031610685111419036),(170,15033376857),(174,4543804502870746586786549281783956),(176,8265100722255575720089),(177,15033376864),(178,210015244001311),(179,9445818463006825767088),(180,12617996333166656823363),(184,633898146196740692559927951513),(185,12618036870511374032969),(187,8302025743848535482519),(192,990902981179383898),(198,1720498211481567323),(201,11363487114170745593876),(202,8053760083),(205,115465402853035462873514063),(210,68010268698602297355378841),(215,76169411041232688092758165),(217,1008911880453062808),(222,77380144799410671515336794),(223,1013430874988077146),(224,117571836378654073933676548),(225,102266125508775),(226,1058448728112005283),(229,95044101696328222604007414626568070527778674769829892),(231,314474552489432264189546004505),(235,10773132750418941878306),(239,6510338139),(240,103915929772194),(242,12986944727639021781072),(243,4612122919274195460125),(245,1153054011597389873),(247,63478344428853673645614443581560569860),(251,8301940156211544694937),(253,72846082639509207528153257),(254,7822288785347576004757),(255,71636271232045709136306329),(262,92367097372725),(263,6369414459848786694579663816376346),(264,1076479072157638792),(266,8892402629444485111977),(274,11806208975238511042597),(275,112163139592373),(278,126035128790719469157810180),(279,1751948089373245444),(281,104466155413658),(282,188186230407953749620159610884),(283,123709890592858),(284,8892344074403931758745),(285,9445800440359965671608),(287,63477776803668650371882496614585827416),(289,8892389092256921264297),(291,8117540287063461896354),(292,6491123774564741343056225133461536),(295,36270652577777240387076114),(298,106114617516182),(300,1135030258245541973),(301,1013430876330606682),(302,131405465313438),(305,237712598388891330329757057028),(306,12544200351321898524740),(308,12483239994),(309,1058469622255837274),(310,9445818439364708262048),(325,567611759402302399129164490915785382182916),(327,72846562344939210748952666),(330,103670074919330373360607317),(333,120959835824218),(337,37782510954689810357551133),(339,4787230564778631758970134036127834),(345,105556941905961),(349,8670884051483536875610),(369,1062978718434410586),(371,64382458077957500022628501),(375,945824578020953233721920249941),(384,13909417042062166655007),(387,683372221236001323004608028690),(393,104575551798932478733279283),(399,188186231035255650212670308356),(401,112163139575962),(402,918840439607877786),(409,38388007003771790749769793),(413,1747438439814627332),(418,37782510954695860020723789),(429,113262651236539),(431,13826007231),(441,8892393622246639657129),(445,855785095612883094),(446,14499703851815465615364),(451,72846082585455016682127541),(459,208915598319661),(469,116561655300165),(471,11953868503918762827842),(476,127242910916704578211946521),(484,1769956437951479812),(486,7121285485099551572116),(489,12396716465226540220488),(491,122059347935322),(492,4686036005156035461182),(504,264946674236677399775751061508),(511,112713566543962),(513,129206375243866),(514,1783467236833591300),(515,129206509461594),(516,129206240960602),(517,927853687049044059),(518,77380144655278989490167977),(522,123709890928730),(523,1486240109874995269),(529,117582129842005486636482625),(530,4612231001816760426552),(536,8892402623947866644649),(537,945824577541238800366258470942),(545,999920077112557658),(547,1711436584052023325),(548,1376377),(552,1751961284318208030),(554,983113),(559,4686036005155968368732),(575,940872817863784683876055998468),(582,1805985234970443780),(585,9298212921440498843690),(608,58492969240485263403398295997429506133),(611,102766074049470690405032004),(612,213860246470686),(615,13423018073),(616,9298023806540704497756),(621,217708537167902),(625,1013428677709832349),(626,72846082666534654589804701),(643,122060556288090),(644,837768496938434617),(645,122060555894874),(646,120959836307546),(647,10201383001),(667,123709890863194),(669,123709890469978),(670,123710025097306),(671,121510330736730),(673,121510330343514),(676,8117540287063193460898),(683,959377233696596121),(684,76170591772474340674019497),(691,106389051208817217095868447),(698,15237582610421116452943),(701,15034212443),(703,4612127421224354021426),(707,314473343563617153160065802296),(708,215509513912350),(710,277323052425806766473933455364),(718,1751936541212688388),(727,1787965338231652356),(730,3800452665933491101746),(731,1765480878152605755),(732,1720444882482896927),(734,145657137991884338798340874955976585134084),(736,126035128795223068785655858),(737,1769950939722170372),(746,9445746381771072995481),(750,29621929599373639917387798),(763,29621929590366440528429076),(766,60153611234756722313895573175625154594),(769,1638503),(772,1071985916682657955),(779,31133308257342108713263171),(780,314460346836157933512206548996),(783,63308986464654206945865235330895593542),(797,562164749229097570219685738814962668101636),(806,132507192090782),(816,57491017589530227767376192838092308498),(819,11363640238757300838436),(846,8892344063957228920985),(848,1693419986183716889),(853,14315177831297999798312),(854,225328059175747842285173432324),(856,63140905975313870098120941067699585028),(857,32154284995056160494696775645000089801744076447748),(859,571695480457121377997946686411830227992580),(860,12765570287955625025562),(861,3449209),(862,3481957),(863,187475121897532),(864,3547457),(868,130304477405357),(869,3416427),(870,8376949634211537309488239060975674),(873,106389936675054052161806368),(874,479135685323750418125338273659642421018628),(875,3449141),(879,72844901930781155104465056),(880,1085491219281748149),(885,6973684508163130433672),(886,229253677752355),(887,4686035996357056487477),(890,3449113),(891,231452701007907),(892,210015244501039),(893,3186971),(895,30830486434547406045691932),(897,227055728476210),(898,231453774987314),(899,123157450399833),(903,3252517),(905,842272647731691668),(906,3186987),(917,3416373),(923,1711506404919828540),(924,208922913775708),(925,3416379),(928,4612231013362437890104),(931,4685936913868196036687),(934,1878069771338784859),(936,3383643),(939,3219781),(940,3252549),(944,7220805243570483685901536854605860),(945,3219787),(949,3416411),(951,237712598388891330330898038788),(953,229254751731762),(957,3449173),(958,267424670415232505818739146772),(959,128651384258671),(961,918837140468916378),(963,3449175),(964,122609439637699),(971,11275272295),(972,12618072894360322195535),(976,3514721),(977,959372835851509917),(978,3416421),(979,3449189),(980,106115490078874),(983,869297544567791779),(984,4686017990756787740728),(986,3481963),(987,991318),(988,1711436584052072501),(990,32946844560716642017493042),(991,1376296),(993,1004421478052601992),(996,56498437072915586417976205945428394004),(1001,7140210394950764425551133496877122),(1007,4612231013361833705528),(1008,1376376),(1014,1486237360290619461),(1020,1693419986183954488),(1022,1387207645035118597),(1025,9297699505584346988604),(1028,36573252963067570082480160),(1031,117582129842008784969932846),(1033,96718677547956825762471984),(1037,14094366384453340373071),(1040,14020088499304699273269),(1041,9445818462456062918812),(1042,196271215050812),(1045,1693419986855043128),(1049,8781713157804315213980),(1051,11363464596172608782371),(1053,12544348970109601751060),(1054,1711436583985127484),(1056,4685914397519326462002),(1057,8301971695154979217561),(1059,1720444882751512638),(1060,4612172461069388365874),(1062,10201538584),(1063,1711436585126076501),(1069,864790092891226173),(1075,959378883769442473),(1082,12618144953603694714902),(1085,1720444883825385534),(1086,10403119255),(1089,869299193029902486),(1091,106390158035981836896362576),(1092,4686036005156035502171),(1108,12885893184),(1111,1053944575909814330),(1128,1638521),(1133,1720444884026613847),(1136,128657088438356),(1139,37782916769553033279799316),(1149,37782916801083178608140338),(1173,15034122329),(1174,123153423212629),(1175,240),(1177,132507057873052),(1182,1711436585125814325),(1183,869299194237984922),(1193,102763159216209064656003092),(1194,11363757331797856657444),(1197,4612181473215237333045),(1198,1630371791967707210),(1199,11363685296194319745077),(1203,38386641791579701098307609),(1204,14228324441),(1206,103366958043230825345597513),(1208,3383679),(1210,3416405),(1215,5),(1217,3416445),(1222,1711436584052072507),(1229,112162871140533),(1232,1062978718233223331),(1235,106115490029716),(1236,3137889),(1238,1720444883154165822),(1239,3121493),(1240,990909029500231833),(1242,1720444883556876367),(1246,12765583798754507153434),(1249,3383639),(1252,38387195238940658578825278),(1253,1724947384008138837),(1254,8154032906459023130686),(1255,102763306790157805840408601),(1256,1896081420398010418),(1257,8892344075503443386521),(1259,4686036005156035239995),(1262,1711436583582212125),(1263,14228742341),(1272,208915598762044),(1273,208915598680141),(1274,115465033918149040544563231),(1278,1720444884026662999),(1279,102762273731957281459183645),(1283,13909408017268712341533),(1284,12544200349672563974212),(1286,1085497266528452719),(1288,6789212563826609037448),(1291,4686036005154961473596),(1298,1071986469458370723),(1299,37782510954696409776357408),(1300,12080586804),(1302,4686036005155095937084),(1303,11476992165),(1309,15704498285),(1313,1917027),(1317,1720444883556900943),(1319,1711436583984865309),(1321,4686035996358868475963),(1322,14228070484),(1323,8892402623947866644656),(1325,1736788),(1326,4686036004055584088123),(1327,1720444883825385566),(1328,7969930299079092674713),(1329,1711436585126076507),(1333,1711436585126027349),(1334,12617996334815991488582),(1335,12618144953603694714950),(1336,123709890928812),(1338,1720444883153985567),(1340,8892393616748611903657),(1341,1711436584387518493),(1344,122608164495519),(1347,38387859294705713016143897),(1348,209465085984824),(1349,8892344063958369771673),(1350,115464222261397151128420383),(1352,11363487116369768685587),(1358,8892398125847408255189),(1361,53174312725014208473401163096372215840),(1363,15033368671),(1364,123153825972319),(1369,94907539839257717953232922),(1371,918837140468826260),(1374,103366241099940),(1380,72846082657525255842046111),(1384,1008922873152905302),(1387,864793391560179775),(1393,1638520),(1394,562167573716847110497523994530501229789212),(1395,8265132254051312369845),(1397,76169411041232688092741781),(1398,38387453542908282603651134),(1404,208915598417965),(1412,208915598368813),(1413,842274297536159913),(1420,869297543762460822),(1421,38388006954228896313811004),(1423,105565196853305),(1426,103366241132713),(1431,14093884488297558581335),(1432,1032313),(1433,14093884486097931083823),(1435,210564866203708),(1436,14094370921041806483550),(1438,129661980063563448509456464),(1440,881511234947517659560595226660),(1441,1720480069539602519),(1442,314469112544627461185776255008),(1445,1085468677011480712),(1447,4686036004055584063548),(1448,13355938164705535516714),(1449,77378779596217534916264096),(1450,1085498367852109997),(1453,72846562218810382696652936),(1456,13422755943),(1457,7969930301828207288473),(1459,1085478022860316825),(1460,168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2a643584ed14c1 0x173414c83a3016e 0xe5c3f187a70dae 0x164311831b03aa) (w 0x11dc2d5889b124a 0x245c47285db110a 0x3e202cc0070016 0x274c2e9886b0966)) (q (w 0x1be4347855b04a2 0x1adc2c488c70c8e 0x27d409c83c9004e 0x1bcc3c287ab0eee) (w 0x1d1c3f887730e06 0x204447a89d108f6 0x249c1ea89170b56 0x226c0038925016a))) (q (q (w 0x2c648b85db11ca 0x2d613a82db03fd 0x2c602c800b0161 0x1f8c2e684910cf5) (w 0x1ca436b86bd0e06 0xc6c0ea82910e5e 0x249402c80b10c46 0x245c2d588e51136)) (q (w 0x126202cc0070016 0x1e9c3bd85cd009a 0x14c4016877c809b 0x13602687e30cf6) (w 0x22c288855b005d 0x1a442768a8b16c6 0x1ac443582ef0f72 0x1d1c15a89710fc6)))) (q (q (q (w 0x231c47a87770ef6 0x18842e28a790936 0x2044026860b002a 0x249c23b85ab124a) (w 0x1c48b85db110a 0x1c41ab8696805f 0x2d443f684170406 0x188c3d987f112ba)) (q (w 0x9742318506809b 0x1bd407a80d51632 0x24743198369009a 0xe2c326842f0316) (w 0x9d40df82c701d2 0x1a7c1ac8a790862 0x22cc158892506d2 0x1c10e8237110a))) (q (q (w 0x231c15a80a8809b 0x239c1d18049009a 0x1d0c3b286c50e6a 0x1df41d480210b3a) (w 0x176c442802f0c46 0xa1414382831166 0x19a413b827904f6 0x16ac47289251022)) (q (w 0x249c23b83d5122e 0x3542ee402f800e 0x2a2c08383bd11ea 0x2dc43584ed0096) (w 0xd644594049815a 0xc2c34f8275070a 0x24f414b88c705fa 0x1242fb85c50b92))))) (q (q (q (q (w 0x1f7449285db110a 0x1c2d587030e52 0x65415888e51136 0x239444d8059005e) (w 0x245c5b0800b122e 0x1164300402f8016 0x12c5458b630422 0x12fc305801512d2)) (q (w 0x245c2ed888508ee 0x168c01f87e88093 0x231c42d86771422 0xf3c2188b5b006a) (w 0x2d8c1f482110f86 0x25a40258a8b05a6 0x11dc25f89250092 0x245c01785db110a))) (q (q (w 0x29e201fc0070016 0xfc5b0404d816a 0x25a201fc00b122e 0x2c01787e1009a) (w 0x249441285cc80b3 0xe8c02480a9800e 0x2214435804b07d2 0x16446382b3056a)) (q (w 0x16ac44d82850506 0xbc25f800b122e 0x2aca024c477007e 0x182c086808b0d62) (w 0xd4221891d0a5e 0x1cdc1cb87b9127a 0x1f0c1e784590afe 0xfa439e87e3087e)))) (q (q (q (w 0x2a2c4e88b63124e 0xad4442886b0096 0x164463885b0566 0x249440884770092) (w 0x245c2d588e51136 0xfc01784bf0016 0x2c48b8b61000e 0x227c04188908017)) (q (w 0x2242017c007113a 0x227c415802f0666 0xbe003889d112a 0xb42eb8259092d) (w 0x25d4334827904f6 0x1f3c4c189dd072e 0x165a01fc0070cde 0x1f242c680b7046a))) (q (q (w 0x1d044f983010336 0x175c48382591236 0xe5c4ee803f0ffa 0x1cac4b887a1012e) (w 0x1f343ea89751306 0x1c1b4866f0f9e 0xbc1ea892d0ca2 0x2084460403f8016)) (q (w 0xbc04b85d7120e 0xfc33787cf1306 0x296c005892b0016 0xa0c35f8952805f) (w 0x8fa01fc527050e 0x11ec2e0879d0fde 0x21944778aa9016a 0xfc2eb852704ea)))))) (q (q (q (q (q (w 0x2c7c10682bd02c6 0x2cc4017800b1452 0x2954005892b012e 0x29433a402f91a2) (w 0x1b343f187390cf2 0xfe1b487770ef6 0xb4025821d1421 0x273c24b89ff10d6)) (q (w 0x9e413d88b3007e 0x149c44d866904ee 0x1c1678275124a 0x11ec3de88fa805b) (w 0x16ac293802d11ea 0x245c49385db110a 0x24ac0038925121a 0x2b8c017800b11ca))) (q (q (w 0x2cbc47a402d805e 0x24c48e8927122e 0x149c3dc87dd12e2 0x2434492889b11ca) (w 0x1c01788c70016 0x1732005c92f005a 0x29c433380ad000a 0x1610e81d50326)) (q (w 0x15d44fa86f90085 0x25c4241856d11b6 0x8bc3b9402d9386 0xbe0e685bf0512) (w 0xd7c314827302cd 0x274c11c817114e2 0xfc438a85fc807f 0x2b2432640438676)))) (q (q (q (w 0x10a024c4e70862 0x1ce4527827b0a42 0xc3768773072e 0x10e51d89830d96) (w 0x236c468863314ad 0x290c24180430fde 0x1064319895c8087 0x19dc468876f14ae)) (q (w 0x260c36583970e72 0x143a02cca3b0b0a 0x13633788d1009a 0x25c42b686f90085) (w 0x1343e787cd00b2 0x225c48d891311de 0x25c005848f1016 0x10e2eb844904ea))) (q (q (w 0x112446880950099 0x175c04b891b0086 0x1a8401687cc8087 0x171c14c80bd09a6) (w 0x27c4241877304f6 0x1b94395831512be 0x24f43108a4f091a 0x123c4778983072e)) (q (w 0x230440586510016 0x1934147402d912e 0xb413181bf0266 0x244c30586210a22) (w 0xe5c49e87b9115a 0x123c4c1800313e2 0xc5440585850016 0x692016c8971182))))) (q (q (q (q (w 0x2d8c06087c30a9a 0x11dc25f850f0096 0x234433784490016 0x25c48d802d0f9e) (w 0xb649785d70086 0x270c4b889f515c9 0x66c33985cc8087 0xa442f186b3075e)) (q (w 0x121411781cd0002 0x1d6402186650cd2 0xe5c37c84050676 0x25c43d0813d13e6) (w 0x1aec3d289830e56 0x19bc3e787cd0faa 0x241c554815511de 0xb432888971016))) (q (q (w 0x25c48d800b091e 0xb628b86cc8003 0x10e29f8627011d 0x122428b83fb0a05) (w 0x24bc2eb8000809b 0x10c04c83228003 0x10c04c832480b3 0x22c15d850c8117)) (q (w 0x2a7402440958132 0x188c1be404994f2 0x5ac02686cc814b 0x17405287690b12) (w 0x1d4431086230a2e 0x1362af89710d22 0x1a8a056c0071249 0x1c12c40b1800e)))) (q (q (q (w 0x2de00380e8816b 0x200a05cc007035d 0x1c26840bb800e 0x2fe0038558817b) (w 0x2baa063c0070e6d 0x1c24940d5800e 0x1e003809281af 0x1624049c1650b25)) (q (w 0x1fc452586f90b1a 0x1e6c04940df8f3e 0x1be42c6804d0b12 0x145c31086231496) (w 0x164a026c0a50abe 0x1c6038818f0b1a 0x59404581210099 0xda452586f90992))) (q (q (w 0xcec30782dd0ca2 0x252026c6210c46 0x24e33a8a630a22 0x22c28b84830d99) (w 0x1f744b88691068e 0x24e16e83690126 0x1b5c06c81cd12a9 0x2243f184bb0b6a)) (q (w 0x3fc23f85cf10d6 0x292c34886f90d1a 0x9dc00187850fde 0x249c48680ad1022) (w 0x176446a88f5154e 0x1f7204ac5db110a 0x29ec29684830d9a 0x1a441a3804d0116))))))) (q (q (q (q (q (q (w 0x45c4de404d86d2 0x22428b8071015e 0x2b407f805910d6 0x194447a8aa7121a) (w 0xcec37d88b311aa 0x1e8453d80271022 0x1fbc3fa89830ed6 0x188c31085c7009a)) (q (w 0x243405688110126 0x176447a8aa7124e 0x25445985db110a 0xbc3ad8b40804f) (w 0xe5c4ae833b00ba 0x1e9c4c186cb018e 0x1fc43f7852b0a5a 0x24743bf8b2f08be))) (q (q (w 0x16ac2ec8027002a 0x2b4408848f122e 0x23d45538927121a 0x9e000800b1136) (w 0xe5c4f98a7b0791 0x9e013892e805f 0x1fa423386c11545 0x18cc19d802f0546)) (q (w 0x1a3421180530b12 0x182c53a8a4b1666 0x42026c6210c46 0x3c2868409080e) (w 0x8cc17b806502b6 0x4602180990172 0x12f405084cd0071 0x120c4de81cb0e0a)))) (q (q (q (w 0x1e1c3a880110a2e 0x182410a87e30fba 0x18cc3bf85cf127a 0x1a3402688b3068e) (w 0x23d406e86910df2 0x123c5258a75154e 0x231c486889b1022 0x16ac32880ad10b6)) (q (w 0xe648b85db110a 0xa64124827b060d 0x171c39186e50522 0x29ec33b802f091a) (w 0x260c360839713e6 0x1fc43f787f70dae 0x123c48b85db0072 0x231c486889b1022))) (q (q (w 0x2c432880ad10b6 0x2c0008927004e 0x740f04027925e 0x7e4157838500b6) (w 0x9d4167835f0baa 0x28c1688b52803b 0x1aaa01cc3590352 0x114412581d303aa)) (q (w 0x204c347813f151a 0xd343a587ef0d22 0x1e2026c2770006 0x14e0df809904d6) (w 0x1f0c0d24071882a 0x11dc0258b630182 0x22e5aa883280f3 0x289432e827100d5))))) (q (q (q (q (w 0x1ae23b860b0c9a 0x268404ac1250155 0x12a41d983b70816 0x1ec1b2817701aa) (w 0x11dc038860b00d6 0x9ec330869080d7 0x1c144b8875107d6 0x18cc32286470c0a)) (q (w 0x18a410987e30fba 0x144453886790176 0x1ee4598927015a 0x156c1a3823b0b41) (w 0xb3c319868d0d1e 0x231c34f843114f2 0xc18587ef009a 0x11dc32880ad1022))) (q (q (w 0xd6401480b6809b 0x1a7c53c8275059e 0x12f40778a6e8053 0x2a44390803d0492) (w 0x25c4360880f000a 0x1e9c36b87870dee 0x1f743f4834f06a2 0x1ac49e8b4f0fc6)) (q (w 0x15b403d807910d6 0x204403888f50906 0x22cc48b85ab0ca2 0x249c44284e7009a) (w 0x2b442d88c71136 0x36c13c8836807b 0x2a34346887b0896 0x1b5c4b886c1000a)))) (q (q (q (w 0x1f8c3ee87e90f4e 0x1dfc06b893d12b6 0x216c01e8015123a 0x1344598029118e) (w 0x2214493889b015a 0x176446a84e70bb6 0x9c0058001122e 0x1612e801c8003)) (q (w 0x192006c00d1185 0x11dc421401d8a86 0x17e42888032804f 0xce4c186cb0cea) (w 0x19e201ec9cb0d19 0x3fc426404d9512 0xaf458f800b11a2 0x1ae5148001041a))) (q (q (w 0x19e406f82830e09 0x188c3ee8a7b005e 0x145c241802d0c42 0x16ac32880590126) (w 0x176c3df402d86d2 0x10ca02cc00b01fe 0x8427f859307de 0x1f9c38287510f42)) (q (w 0x145c24187e30fba 0xd1c1b78011005e 0x26d459c858909b6 0x194453a8b330d22) (w 0x3a008c5ab0002 0x260c3dc85110a2e 0x2cba007c0110fde 0x22cc007891d166e)))))) (q (q (q (q (q (w 0x22145b381090dde 0x16415988c710b6 0x2b400083d509d6 0x2434493889b1022) (w 0x2d840058aa711ea 0x292007c06b122e 0x7342e682970166 0x1b5c38284870b86)) (q (w 0x1d5c3f187d30f4e 0x1a444da85b708fe 0xc2c2da879d0fde 0x462d582770006) (w 0x260c1458283018d 0x247400a8b2f0fde 0x2b400888b3005a 0x123c15a88c71022))) (q (q (w 0x245c00585d90b56 0x21ac044889b0002 0x243447a8aa7001e 0xfa007c06b124e) (w 0x153403c40118d3e 0x8627480270182 0xd1c2ad877f0d2d 0x1a7c0b889d30022)) (q (w 0x22cc00187ef15c6 0x226c056800b0072 0x3c34f806b124e 0x2c0108b608007) (w 0xacc4428917001e 0x1ac44d80010006 0x9d402d80048007 0x1600082b10d3e)))) (q (q (q (w 0x120c2b683470b79 0x40428884150476 0x142413b830b000a 0x29e42738029123a) (w 0x2b415880490862 0x221413a88f51022 0xad4463869f0572 0x2c44d800110d6)) (q (w 0x245c49385ab16c2 0x24bc007806b0006 0x15dc1aa86908003 0x6fc13580168007) (w 0x2e1a383d8800b 0xcec3568715041d 0x2007c5210a46 0x145c01b40118502))) (q (q (w 0x21942c381ce8043 0x52a014c305120e 0x40ee81d914e2 0x28ec326865e805b) (w 0x1a7c164805b0c16 0x111a017c0010dc2 0x189c40d40378a62 0xc37c865d0dfe)) (q (w 0x260c4b886331612 0x1f3435d87b1027a 0x1a844838aa90f9e 0x104c432850f004a) (w 0x219c2ab847300c6 0x24bc22488d104ea 0x416487a311de 0x13940d088228073))))) (q (q (q (q (w 0x1a7c37080690b4a 0x190c48a855b1226 0x7bc06586910d1e 0xdc00186190122) (w 0x260c4b885751612 0x11ec3e787cd120e 0x1fe42128083098a 0x246c477803911be)) (q (w 0xda413485d71016 0x7ea001c0010592 0x139c2a4403789ce 0xc04b40398002) (w 0xfe1a68a068007 0xfc311862104c5 0x1a84543804d0fbe 0xa4432850f0b0a))) (q (q (w 0x23bc405848f0aae 0xdd2014c001060a 0x2944b886c1010a 0x1f7c3e687d7007e) (w 0x237c26287f91012 0xc1422488d10052 0x22b44608ad711de 0xe00185d71016)) (q (w 0x2cc2014c27f0b39 0x82001c0970006 0x6f41af40218022 0x1840d3853b070e) (w 0xfe000869f0592 0x1260008409054d 0x13646f84dd10c9 0x4a02cc30f0cf5)))) (q (q (q (w 0x4e088851f0606 0x1240ec81dd0185 0x416a8227053e 0xcec014800e8093) (w 0x162007c5230a42 0x192c32e40298a46 0x64468405988de 0xffc0c040618002)) (q (w 0x14fc1db84af05ce 0xe82034c00110ce 0xf740f4802307fe 0x1a414e86eb03f2) (w 0x9d41db84af094e 0x1a600088670a7e 0x13c457381050955 0x4433853f00d2))) (q (q (w 0x165c2b28ad080d7 0x602038c18b0b2a 0x411382a1017e 0x195c05f804880f3) (w 0x3441af83e1081a 0x1e4204840713be 0x4113806b09de 0x28ec4278a548093)) (q (w 0xd7c038838280f7 0x277c1f0846708de 0x1f9c3d08079013e 0x554113804900f6) (w 0xac403584ef04ea 0x12600080610006 0xb8c09381c303f1 0x18e03182750c4e)))))))) (q (q (q (q (q (q (q (w 0x27f447085270981 0x1dec3c389710f42 0x1ec3f187dd0fce 0x100c03140718aca) (w 0x13bc02487b700e2 0x18400182b100d6 0x11240b18b3111a2 0x1b7c0c586d28093)) (q (w 0x28b43fa82fd0f42 0xd7c32e8633031a 0x145c13a893300b2 0xc4c02340598002) (w 0x1f7445787ef0ea2 0x1ce442488890e9a 0x11cc02c8a431476 0x145c3db88d10906))) (q (q (w 0xac43d1804903be 0x16600088670006 0x21d4075883b14a9 0x1edc426877b0f0e) (w 0x145c02c897f010e 0xda4001816303be 0x44024806102aa 0x192024c4491662)) (q (w 0xfc0008227164a 0x25c414d868c807f 0x16617e86770fba 0x164206825b06bd) (w 0x29e434f803f085e 0x16600084310c66 0x164288800b0475 0x1a7c2188a790c66)))) (q (q (q (w 0xac413a802f11a2 0x2e0248b310006 0x40fd84e711a1 0x23bc2b6803c80b3) (w 0x295c31985d711be 0x9d4017805911a2 0x2e024800b1662 0x19a024c53d00bd)) (q (w 0x14dc11b822704e6 0x6a413680490b4a 0x16600086e10d3e 0x2005c00b0891) (w 0x2c04b4037806e 0x406488d08017 0x22a4161884c80bf 0x2c001805f00c7))) (q (q (w 0x23bc19988c080bf 0x2cc42eb890711be 0x112404b800b00be 0x9413881f880bf) (w 0x152427181e903b2 0x2342012c00109ce 0x402f80678d3a 0x1124005800300c6)) (q (w 0x2e43380008007 0x2001c003125d 0x184224405f80da 0x18cc2ad8a2c80c3) (w 0x23c32c83d70a22 0xc04c86270806 0xc17e899b08e6 0x156c4e6406b8002))))) (q (q (q (q (w 0x19641eb850d0c16 0x5c326846f080e 0x1ac17b834706ca 0x32035c0030132) (w 0x1f744b881630666 0x1c62eb80b480db 0x2c4035806d0e71 0x29543db80711662)) (q (w 0x403080c916ce 0x40ec81c480d7 0x19c03588d080db 0x100c3c140678002) (w 0x26411b850d000a 0x25a002c0010486 0x175c00d406780ce 0x15b44fa879904a6))) (q (q (w 0x2cc40048047031a 0x8b43db87850fde 0x39c4958a5512fe 0x19c03080c907aa) (w 0x2004c8d10002 0x2344004801b8d3a 0x3943894009812e 0xecc0328ab703b6)) (q (w 0x26c425685430a7e 0x11e00080cd09d6 0x1122030c4410b19 0x8dc02940098012) (w 0x11ec2ba807480a7 0x25c447788df1226 0x1ae165800080cf 0x203ac2d50001)))) (q (q (q (w 0xc84000407983b2 0x20e195800080f7 0x2042c3290001 0x440eb408f8542) (w 0x24e49f80008123 0x204fc0cf0001 0x1b7c00040a38592 0x2be3d180008157)) (q (w 0x2059c99b0001 0x2af400040b5853e 0x2e65858000816f 0xc7a05dc2430001) (w 0x7dc00040bf8022 0x30e36480008183 0x200cc0190001 0x15400040238046))) (q (q (w 0x31e4d3800080ab 0x2064cb250001 0x4404340cb8f5e 0x21e1e680008023) (w 0x2066c1610001 0x91c00040cf881a 0x356081800081a3 0x206cc7070001)) (q (w 0x20400040db85ce 0x26004892e8003 0xbdc04f854302b9 0x264059800b00ca) (w 0x2400280bb0086 0x29c401240058006 0x5242cf802c8103 0x220c0f883850706)))))) (q (q (q (q (q (w 0x241ac87a910fa 0x1d4057805500f6 0xe4028402d8006 0x10043c483a10b06) (w 0x36c5408065076a 0x3240478073013e 0x2d2028c06b00da 0xbe417b8a2f0552)) (q (w 0x1ce02180990166 0x22a026c0090099 0x28941ad8087013e 0x1ca000cb550002) (w 0x17e2002c003000a 0x27c49940738fda 0x65aa8001010e 0x21404c805700a5))) (q (q (w 0x7f4063405380a6 0x15e001807b0012 0x21629f83ff0a0d 0x19e2016c02d0891) (w 0xef428882f30c3e 0x10041d0843d0c0e 0x21e00180b305fa 0x21c01180410129)) (q (w 0x6cc32c864d06ca 0x20c1db862708e6 0x10600480030166 0x198c25081f50421) (w 0x3142008473087a 0x8c49980650766 0x10405b808f013e 0x20405881550af6)))) (q (q (q (w 0xc05d806b00da 0x234401687b70906 0x1649780050892 0x1bfa004c00900c5) (w 0x1be42eb843f15f2 0x156c2c1800d0b72 0xec00f80851662 0x1f344b887b70236)) (q (w 0x51405b80790046 0x19bc3e789830e72 0x23c04f80650826 0x2040aa87df05fa) (w 0x1451d802d0012 0xc224806b0172 0x15c002c8d1125e 0x175c026400d812e))) (q (q (w 0x282200fc097000a 0x1c433a87b70b8a 0x260c4ba800514aa 0x2404b866f0f9e) (w 0x29aa011c01f001a 0x14c28e82650b8a 0x1f3c4c189750006 0x19c46040038cde)) (q (w 0x11ec4e189f512fe 0x1f3c4c180030f6e 0x1452a8023125e 0x19bc3e689711662) (w 0x7c04b800d0012 0x1605680038bae 0xc5b080a300d1 0x2600189170f2e))))) (q (q (q (q (w 0x1a441dc82df144d 0x11ec09780110e0a 0x24ac43588f5154e 0x245c2d589270032) (w 0x2434472852706d2 0x2d84001897f000a 0xc00488b3122e 0x2600189170f2e)) (q (w 0x1fc43d385d90ec1 0xd6c3488aed087e 0x214055855b068e 0x543bf803b01aa) (w 0x10c06880db123a 0x2c04781c70a7e 0x249c03a80cb00aa 0x123c03d89170b56))) (q (q (w 0x245c3cb80030012 0x8045a8400d8006 0x1f941a387b505ea 0x543bf873910f6) (w 0xc0028917123a 0x24c5a188f48023 0xc03d80110132 0x4409788f48023)) (q (w 0x2400688e50a4e 0x144938917121a 0x8da004c97f0006 0x3653c80a30186) (w 0x1432008c0490a0d 0x10bc008825510fa 0x235453c800d007e 0xc05180590bb2)))) (q (q (q (w 0xc00489170f2e 0x26b44d481e48013 0x170c3b685b707a6 0x25b413e83c70b3a) (w 0x1e1c3828a6d0136 0x36424180210e8e 0x157c28b85ab11ea 0x144bf8927121a)) (q (w 0x1dfc22f400d8006 0xc0028927123a 0x2c209800c8023 0xc45983690ca2) (w 0x1e5c0018009122e 0x32005c003122e 0x157c328892b068a 0xda448688e508fa))) (q (q (w 0x1e5c0018005124e 0x2448b88b30016 0x5d4055400b8006 0x4326835d0126) (w 0xc3cb807b0196 0x2fc0a080a68003 0x213c4f9883d0c46 0x11f402287770fba)) (q (w 0xb7403d800111ca 0x145c2af80110016 0xda44938917121a 0x144bf80030012) (w 0xc01b8b608003 0x2da40018001122e 0xa418684048017 0x1f742d781390cf6))))))) (q (q (q (q (q (q (w 0x18ec13f827d0eee 0x193430b891d00fa 0x6c21889690c66 0x1fc46a802f00b6) (w 0x1d413a88f50ada 0x1a7c48b85ab124e 0x11f428e88b30002 0x14004800b11ca)) (q (w 0x245c3cb800312fe 0xd6406740098006 0x243cb807b0d3e 0x600189170002) (w 0x2600180cd16c1 0x16541bc846703d5 0x1fdc30587a10d82 0x2244d68a5d0fea))) (q (q (w 0x21ac0cb88f5154e 0x2c41a683050012 0x22cc4638927121a 0x275a004c003000a) (w 0x1449380150efe 0x243cb400b8006 0x22cc0058917000e 0x260018001118e)) (q (w 0x1054301806b0049 0xc0048917001b 0x235426781688033 0x1e1c39d8025001e) (w 0x1fbc311851100d6 0x2974529827d0fe2 0x23d42b68841108e 0x245c2d5805f0032)))) (q (q (q (w 0x17ac493834d060a 0x446388b30016 0x25fc00280030012 0x277c01a8506801f) (w 0x2a2c02583e90736 0x6c5b0401988ee 0xc00489170006 0x2440798224803f)) (q (w 0xea40548497093a 0x1624127870f014a 0x1dec360801309b6 0x1fa432286470ae6) (w 0x9f405e8a530fc6 0x147423e883d04fe 0xd3418285ab0afe 0x239449388c71166))) (q (q (w 0x4e002897f0006 0x4d413f827d0381 0x14c43c389d10676 0x294c3f886230c42) (w 0x16ac49380dd14ba 0xc4bf88f5122e 0xdec03b4021800a 0x23a011c06b02fe)) (q (w 0x5c1b98933029a 0x1024069887d0046 0x1ac13585070a16 0x9c4506402588ee) (w 0x144411b80bd0c52 0x960018477004a 0x21f40118b4b002d 0x9ac283850b0812))))) (q (q (q (q (w 0x26bc263401780d6 0x13c00b8511131a 0x842ad80250756 0x22cc00588f512d2) (w 0x4c4728009118e 0x7b4007801f10d6 0xc00289170002 0x2600189170f2e)) (q (w 0x2e43d80330fdd 0x3e001804715c5 0x4e02180b300a1 0x1b2c57c80610bf1) (w 0x2cbc5a287ef1306 0x247400a877f08aa 0x1944288852b0026 0x25fc47a89170b56))) (q (q (w 0x4a00bc003000a 0x5c0088043003a 0x65c0f3806b0172 0x231c4868aa70112) (w 0x4004800f10d6 0x340028003124e 0x245c3cb8003122e 0x14c003400d8006)) (q (w 0x24ac04e400f8006 0x23d4472847b0b56 0x14f400c40138006 0x2474009802709da) (w 0x249c3bf85d911aa 0x24006800f002a 0xc48b8001118e 0xd3c024800a802f)))) (q (q (q (w 0x2a2005c005048a 0x8842fc8a5f082e 0x1f7406b87b512e2 0x16ac57c83170fca) (w 0xc00a891d118e 0x14c41e44019800a 0x76002897f0a5e 0x1dec3da80731411)) (q (w 0x7439c87e30fca 0x24742d587630032 0x239423d8747002a 0x162200cc003000a) (w 0x259c3a380190016 0x16ac00b886b12d2 0x4c47a88e508f6 0x3c48e80150efe))) (q (q (w 0x400688c70012 0x1e5c0018917124e 0x1e6a005c003122e 0x188c36a833b00de) (w 0x221a006c00512fe 0x1fbc0b985670866 0x343a687850f3a 0x1d1c28b856d068a)) (q (w 0x2cf2006c0050906 0x27243fa83170b1a 0xd3c3238b33142e 0x145c3a381e7001a) (w 0x120c48680d9068a 0x144bf88f50ada 0x1b401c400d8006 0x3453885d911aa)))))) (q (q (q (q (w 0x231c49386510176 0x3600187970006 0xebc2ed80910b99 0x1c440dd83f70eb6) (w 0xac2fd85f900ba 0x260c365845515f2 0x14843f887ef0f4e 0x4452f808d0a46)) (q (w 0x3448e80150efe 0x231c48b85ab091e 0x15b424180090002 0x25fc47a89270016) (w 0x22a006c003000a 0x2401380c11266 0x44638011000e 0x239428e807f11aa))) (q (q (w 0x2c2b68917001a 0x1400188f5124e 0xa542e78a6e801f 0x245c319800f12d2) (w 0x2c00688e50a3a 0xc00288f5124e 0x45c00d8030801f 0x1dac38086b90142)) (q (w 0x1884246878713a2 0xc5c18c87f10fde 0x3c58d88db007a 0x235400482dd0b56) (w 0x44003891700fe 0x2c2b688e50a3a 0x231c00688f5124e 0x144bf80030002)))) (q (w 0x24bc00189170f2e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4043,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,(R u57 Z2074 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z557,(R Z4137 u124 124),Z557,Z557⟩,Z1483,(R Z2299 u61 61),Z3446⟩,⟨(R u71 Z727 71),Z1629,(R (R Z2431 u107 107) u127 127),Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u6 Z1921 6),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z385 1),Z4077,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1318 u89 89) u122 122),Z2156,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z612,(R Z4162 u124 124),Z612,Z612⟩,Z1508,Z2337,Z3545⟩,⟨Z775,(R (R Z1687 u105 105) u113 113),Z2482,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u7 Z1962 7),Z2820⟩,⟨⟨Z451,(R Z4096 u115 115),Z451,Z451⟩,Z1393,Z2224,Z3339⟩,⟨(R u6 Z650 6),Z1528,Z2361,Z3602⟩,⟨(R u65 Z824 65),Z1748,(R u50 Z2547 50),Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4023,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u71 Z2003 71),(R Z2910 u116 116)⟩,⟨⟨(R u91 Z506 91),Z4118,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1431,Z2241,Z3413⟩,⟨(R u7 Z688 7),(R u91 Z1566 91),Z2386,Z3661⟩,⟨(R Z896 u114 114),(R Z1846 u116 116),(R u52 (R u50 Z2660 50) 52),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3924,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4047 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1274,(R u57 Z2081 57),(R Z3210 u122 122)⟩,⟨⟨Z578,Z4142,Z578,Z578⟩,Z1487,(R Z2324 u105 105),Z3469⟩,⟨Z735,Z1637,Z2439,Z3722⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3967 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),Z1926,Z2783⟩,⟨⟨(R u65 Z405 65),Z4081,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u123 (R u91 Z1355 91) 123),(R Z2165 u105 105),Z3318⟩,⟨⟨Z622,(R Z4167 u127 127),Z622,Z622⟩,Z1512,Z2342,Z3563⟩,⟨Z784,(R u50 Z1701 50),Z2487,Z3780⟩⟩,⟨⟨⟨Z164,(R Z4003 u115 115),Z164,Z164⟩,(R u7 Z1118 7),(R u7 Z1971 7),Z2829⟩,⟨⟨Z459,(R Z4101 u127 127),Z459,Z459⟩,(R u91 Z1402 91),Z2228,Z3372⟩,⟨(R u70 Z661 70),Z1536,Z2366,Z3614⟩,⟨Z847,Z1763,(R u52 (R u50 Z2557 50) 52),Z3841⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4028,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,Z2025,(R u57 Z2928 57)⟩,⟨⟨Z528,(R Z4122 u127 127),Z528,Z528⟩,(R Z1450 u61 61),Z2262,Z3420⟩,⟨(R u7 Z697 7),Z1587,Z2390,Z3670⟩,⟨(R u91 Z926 91),(R Z1851 u116 116),(R u52 Z2666 52),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3933 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,(R Z1904 u69 69),(R u50 Z2759 50)⟩,⟨⟨Z368,(R Z4053 u107 107),Z368,Z368⟩,(R Z1291 u58 58),Z2122,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z590,(R Z4146 u127 127),Z590,Z590⟩,Z1492,Z2329,Z3495⟩,⟨Z749,(R u1 Z1647 1),(R Z2458 u64 64),Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3974 u124 124),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u70 Z1944 70),Z2794⟩,⟨⟨Z431,Z4086,Z431,Z431⟩,Z1375,(R Z2169 u122 122),Z3323⟩,⟨(R Z630 u69 69),Z1517,Z2348,Z3569⟩,⟨Z790,Z1720,(R u57 (R u50 Z2497 50) 57),Z3803⟩⟩,⟨⟨⟨Z190,(R Z4014 u127 127),Z190,Z190⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2859⟩,⟨⟨Z468,(R Z4107 u115 115),Z468,Z468⟩,(R u91 Z1407 91),Z2232,Z3378⟩,⟨(R u70 Z670 70),Z1544,Z2371,Z3620⟩,⟨(R u50 Z858 50),(R (R Z1797 u107 107) u115 115),Z2606,Z3860⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4034,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1202,Z2045,Z3158⟩,⟨⟨Z537,(R Z4127 u107 107),Z537,Z537⟩,(R Z1454 u61 61),(R (R Z2274 u107 107) u124 124),Z3427⟩,⟨(R u7 Z706 7),Z1595,Z2396,Z3696⟩,⟨Z978,Z1860,Z2707,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3938 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R u6 Z1914 6),(R u50 Z2764 50)⟩,⟨⟨(R u1 Z377 1),Z4058,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1295 u58 58),(R Z2140 u58 58),Z3304⟩,⟨⟨(R Z602 u5 5),(R Z4156 u115 115),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1497,Z2333,Z3521⟩,⟨Z760,Z1661,Z2463,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2814⟩,⟨⟨Z440,Z4091,Z440,Z440⟩,Z1389,(R Z2194 u59 59),Z3331⟩,⟨(R u6 Z642 6),Z1522,Z2357,Z3589⟩,⟨(R u1 Z804 1),(R Z1742 u114 114),(R u57 Z2505 57),Z3824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4019,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1152 71),(R u71 Z1997 71),(R Z2906 u116 116)⟩,⟨⟨Z481,(R Z4113 u107 107),Z481,Z481⟩,Z1415,Z2236,Z3385⟩,⟨(R u70 Z677 70),(R u91 Z1561 91),Z2381,Z3635⟩,⟨Z873,(R u52 Z1805 52),(R u52 (R u50 Z2650 50) 52),Z3866⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4038 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),Z2061,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z551,(R (R Z4131 u107 107) u127 127),Z551,Z551⟩,(R (R Z1479 u89 89) u125 125),Z2285,Z3439⟩,⟨(R u71 Z720 71),(R Z1611 u64 64),Z2404,Z3708⟩,⟨(R Z999 u116 116),(R Z1874 u5 5),(R Z2721 u61 61),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3919 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1008,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4044,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1270,(R u57 Z2076 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z566,Z4138,Z566,Z566⟩,Z1484,(R Z2300 u61 61),Z3454⟩,⟨(R u71 Z729 71),Z1634,(R (R Z2433 u107 107) u127 127),Z3716⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u6 Z1923 6),(R u50 Z2771 50)⟩,⟨⟨(R u1 Z386 1),Z4078,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1319 u89 89) u122 122),Z2158,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z616,(R Z4164 u127 127),Z616,Z616⟩,Z1509,Z2339,Z3546⟩,⟨Z777,Z1693,Z2483,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R u7 Z1965 7),Z2821⟩,⟨⟨Z453,Z4097,Z453,Z453⟩,Z1394,Z2225,Z3341⟩,⟨(R u6 Z651 6),Z1532,Z2362,Z3609⟩,⟨(R u65 Z830 65),Z1751,(R u50 Z2548 50),Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4024,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1174,(R u71 Z2004 71),(R Z2911 u116 116)⟩,⟨⟨(R u91 Z512 91),Z4119,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1436,Z2242,Z3415⟩,⟨(R u7 Z691 7),(R u91 Z1571 91),Z2387,Z3663⟩,⟨Z898,(R Z1848 u116 116),(R u52 (R u50 Z2661 50) 52),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3927 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,(R Z1900 u69 69),Z2753⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4049,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1275,(R u57 Z2083 57),Z3231⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,Z1488,(R (R Z2325 u105 105) u125 125),Z3470⟩,⟨Z739,Z1638,Z2442,Z3733⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3968 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1938 70),Z2787⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4082,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u91 Z1365 91),(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨Z625,Z1513,Z2343,Z3564⟩,⟨Z786,(R u50 Z1707 50),(R u57 (R u50 Z2490 50) 57),Z3786⟩⟩,⟨⟨⟨Z187,(R Z4004 u115 115),Z187,Z187⟩,(R u7 Z1120 7),(R u7 Z1973 7),Z2835⟩,⟨⟨Z460,Z4102,Z460,Z460⟩,(R u91 Z1403 91),Z2229,Z3373⟩,⟨(R u70 Z664 70),Z1537,Z2367,Z3615⟩,⟨Z850,Z1768,(R u50 Z2560 50),Z3854⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4029 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z530,(R Z4123 u107 107),Z530,Z530⟩,(R Z1451 u61 61),Z2264,Z3422⟩,⟨(R u7 Z700 7),Z1588,Z2392,Z3672⟩,⟨(R u91 Z929 91),Z1852,Z2700,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3934 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,Z1905,(R u50 Z2760 50)⟩,⟨⟨(R u1 Z370 1),Z4054,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1292 u58 58),Z2124,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z596,(R Z4153 u115 115),Z596,Z596⟩,Z1493,Z2330,Z3501⟩,⟨Z751,(R u1 Z1653 1),(R Z2459 u64 64),Z3741⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3979,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2806⟩,⟨⟨Z433,(R Z4087 u124 124),Z433,Z433⟩,Z1386,Z2188,Z3325⟩,⟨Z633,Z1518,Z2351,Z3570⟩,⟨Z791,Z1721,(R u57 Z2499 57),Z3805⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4015,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u71 Z1991 71),(R u52 Z2865 52)⟩,⟨⟨Z469,Z4109,Z469,Z469⟩,(R u91 Z1409 91),Z2233,Z3380⟩,⟨(R u70 Z673 70),Z1549,Z2372,Z3625⟩,⟨(R u50 Z860 50),(R (R Z1798 u107 107) u115 115),(R Z2620 u59 59),Z3861⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4035,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1204,Z2049,Z3178⟩,⟨⟨Z543,(R Z4128 u107 107),Z543,Z543⟩,Z1462,Z2276,Z3433⟩,⟨Z709,Z1599,Z2398,Z3697⟩,⟨Z980,Z1864,Z2710,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R u6 Z1915 6),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z379 1),(R Z4060 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1307,(R Z2141 u58 58),Z3305⟩,⟨⟨(R Z606 u5 5),(R (R Z4157 u115 115) u127 127),(R Z606 u5 5),(R Z606 u5 5)⟩,Z1499,Z2334,Z3522⟩,⟨Z761,(R u65 Z1670 65),Z2465,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z2815⟩,⟨⟨Z442,(R Z4092 u107 107),Z442,Z442⟩,Z1390,(R Z2195 u59 59),Z3333⟩,⟨(R u6 Z644 6),Z1523,Z2358,Z3591⟩,⟨(R u1 Z809 1),(R Z1744 u114 114),(R u52 (R u50 Z2542 50) 52),Z3825⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4020,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1153 71),(R u71 Z1999 71),(R Z2907 u116 116)⟩,⟨⟨(R Z495 u27 27),Z4114,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1418,Z2237,Z3386⟩,⟨(R u70 Z679 70),Z1562,Z2382,Z3641⟩,⟨Z876,(R u52 Z1811 52),(R u52 (R u50 Z2651 50) 52),Z3868⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4039,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u57 Z2067 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z552,Z4132,Z552,Z552⟩,(R (R Z1480 u89 89) u125 125),Z2289,Z3441⟩,⟨(R u71 Z721 71),(R Z1613 u64 64),Z2410,Z3710⟩,⟨(R Z1001 u116 116),(R Z1875 u5 5),(R Z2722 u61 61),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3922,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1013,Z1890,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4045 u124 124),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1271,(R u57 Z2078 57),(R Z3208 u125 125)⟩,⟨⟨Z574,(R Z4139 u127 127),Z574,Z574⟩,Z1485,(R Z2302 u61 61),Z3458⟩,⟨(R u71 Z730 71),Z1635,Z2435,Z3718⟩⟩,⟨⟨⟨Z35,Z3957,Z35,Z35⟩,(R u6 Z1069 6),(R u6 Z1924 6),Z2781⟩,⟨⟨(R u65 Z396 65),Z4079,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),Z2161,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z618,(R Z4165 u124 124),Z618,Z618⟩,Z1510,Z2340,Z3548⟩,⟨Z778,(R u50 Z1696 50),Z2485,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u7 Z1967 7),Z2823⟩,⟨⟨Z454,Z4098,Z454,Z454⟩,Z1395,Z2226,Z3351⟩,⟨(R u6 Z653 6),Z1533,Z2363,Z3610⟩,⟨(R (R Z840 u89 89) u113 113),Z1754,(R u52 (R u50 Z2553 50) 52),Z3839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4026 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1186,Z2005,(R u57 Z2926 57)⟩,⟨⟨(R Z522 u107 107),(R Z4120 u124 124),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1440,Z2243,Z3417⟩,⟨(R u7 Z694 7),(R u91 Z1572 91),Z2388,Z3665⟩,⟨(R Z919 u27 27),(R Z1849 u116 116),(R u52 (R u50 Z2662 50) 52),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3928 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R Z1901 u69 69),(R u50 Z2754 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4050,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1277,Z2086,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z580,(R Z4144 u124 124),Z580,Z580⟩,Z1490,(R (R Z2327 u105 105) u125 125),Z3472⟩,⟨Z745,Z1639,Z2448,Z3735⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3971,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1940 70),Z2788⟩,⟨⟨Z421,(R Z4084 u115 115),Z421,Z421⟩,(R u123 (R u91 Z1368 91) 123),(R (R Z2167 u105 105) u122 122),Z3320⟩,⟨(R Z627 u69 69),Z1514,Z2345,Z3566⟩,⟨Z787,(R u50 Z1710 50),(R u57 (R u50 Z2493 50) 57),Z3787⟩⟩,⟨⟨⟨Z188,(R Z4009 u124 124),Z188,Z188⟩,(R u7 Z1124 7),(R u7 Z1974 7),Z2836⟩,⟨⟨Z463,(R Z4103 u107 107),Z463,Z463⟩,(R u91 Z1404 91),Z2230,Z3375⟩,⟨(R u70 Z667 70),Z1538,Z2368,Z3616⟩,⟨(R u50 Z854 50),Z1769,(R (R u50 Z2566 50) u58 58),Z3858⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4031 u127 127),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1198,Z2038,(R u52 Z3072 52)⟩,⟨⟨Z533,(R Z4124 u107 107),Z533,Z533⟩,(R Z1452 u61 61),Z2267,Z3424⟩,⟨(R u7 Z701 7),Z1590,Z2394,Z3689⟩,⟨Z951,Z1853,Z2703,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1045,(R u6 Z1909 6),Z2761⟩,⟨⟨(R u1 Z373 1),Z4055,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1293 u58 58),Z2126,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z599,(R Z4154 u115 115),Z599,Z599⟩,Z1494,Z2331,Z3517⟩,⟨Z755,(R u1 Z1656 1),(R Z2460 u64 64),Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3981,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2808⟩,⟨⟨Z434,(R Z4089 u127 127),Z434,Z434⟩,Z1387,(R Z2191 u59 59),Z3327⟩,⟨(R u6 Z635 6),Z1519,Z2354,Z3581⟩,⟨Z792,Z1724,(R u57 Z2502 57),Z3806⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4016,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2887⟩,⟨⟨Z474,(R Z4110 u124 124),Z474,Z474⟩,Z1412,Z2234,Z3382⟩,⟨(R u70 Z674 70),Z1550,Z2374,Z3632⟩,⟨(R u50 Z863 50),Z1799,(R u52 (R u50 Z2648 50) 52),Z3863⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4036,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1207,Z2051,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z549,(R (R Z4129 u107 107) u124 124),Z549,Z549⟩,(R (R Z1476 u89 89) u125 125),Z2281,Z3434⟩,⟨(R u71 Z714 71),(R Z1609 u64 64),Z2399,Z3701⟩,⟨Z989,Z1866,Z2712,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u6 Z1918 6),Z2767⟩,⟨⟨(R u1 Z382 1),Z4061,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1312,(R Z2142 u58 58),Z3306⟩,⟨⟨Z607,(R Z4159 u124 124),Z607,Z607⟩,Z1500,Z2335,Z3524⟩,⟨Z768,(R u65 Z1673 65),Z2476,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),Z1952,Z2817⟩,⟨⟨Z443,Z4093,Z443,Z443⟩,Z1391,(R Z2196 u59 59),Z3335⟩,⟨(R u6 Z647 6),Z1525,Z2359,Z3593⟩,⟨(R u1 Z811 1),Z1746,(R u52 (R u50 Z2544 50) 52),Z3830⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4021,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R Z2908 u116 116)⟩,⟨⟨(R Z500 u27 27),Z4115,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1428,Z2239,Z3388⟩,⟨Z682,Z1563,Z2383,Z3645⟩,⟨Z882,Z1834,(R u52 (R u50 Z2658 50) 52),Z3873⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4040,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1234 57),(R u57 Z2070 57),Z3200⟩,⟨⟨Z553,(R Z4134 u115 115),Z553,Z553⟩,Z1481,Z2294,Z3443⟩,⟨(R u71 Z723 71),Z1616,Z2412,Z3712⟩,⟨(R Z1002 u116 116),Z1881,(R Z2725 u61 61),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3923,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1017,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4046,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1272,(R u57 Z2080 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z577,(R Z4141 u115 115),Z577,Z577⟩,Z1486,(R (R Z2323 u105 105) u125 125),Z3467⟩,⟨(R u71 Z732 71),Z1636,Z2436,Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3963,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),(R u6 Z1925 6),Z2782⟩,⟨⟨(R u65 Z399 65),(R Z4080 u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨⟨Z619,(R (R Z4166 u124 124) u127 127),Z619,Z619⟩,Z1511,Z2341,Z3550⟩,⟨Z781,Z1698,Z2486,Z3778⟩⟩,⟨⟨⟨Z161,Z4000,Z161,Z161⟩,(R u7 Z1113 7),(R u7 Z1968 7),Z2824⟩,⟨⟨Z457,(R Z4099 u124 124),Z457,Z457⟩,(R Z1400 u27 27),Z2227,Z3353⟩,⟨Z656,Z1534,Z2365,Z3613⟩,⟨Z845,Z1760,(R u52 (R u50 Z2554 50) 52),Z3840⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4027,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1191,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z527,Z4121,Z527,Z527⟩,Z1445,Z2260,Z3418⟩,⟨(R u7 Z695 7),(R Z1584 u127 127),Z2389,Z3666⟩,⟨Z925,(R Z1850 u116 116),(R u52 (R u50 Z2663 50) 52),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),(R Z1903 u69 69),(R u50 Z2758 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4052,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1280,Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z584,Z4145,Z584,Z584⟩,Z1491,(R (R Z2328 u105 105) u125 125),Z3491⟩,⟨Z746,Z1640,(R Z2456 u64 64),Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3973 u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1079,(R u70 Z1941 70),Z2793⟩,⟨⟨Z424,Z4085,Z424,Z424⟩,(R u91 (R Z1369 u89 89) 91),(R (R Z2168 u105 105) u122 122),Z3321⟩,⟨(R Z628 u69 69),Z1516,Z2346,Z3568⟩,⟨Z789,Z1715,(R u57 (R u50 Z2496 50) 57),Z3801⟩⟩,⟨⟨⟨Z189,(R Z4010 u124 124),Z189,Z189⟩,(R u7 Z1126 7),(R u7 Z1977 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z466,Z4105,Z466,Z466⟩,(R u91 Z1406 91),Z2231,Z3376⟩,⟨(R u70 Z668 70),Z1543,Z2369,Z3619⟩,⟨Z856,Z1773,(R u52 Z2600 52),Z3859⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4032,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1200,Z2043,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z534,(R (R Z4126 u107 107) u115 115),Z534,Z534⟩,(R Z1453 u61 61),(R (R Z2272 u107 107) u124 124),Z3425⟩,⟨(R u7 Z703 7),Z1593,Z2395,Z3690⟩,⟨(R u52 Z964 52),Z1857,Z2704,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u6 Z1912 6),Z2762⟩,⟨⟨(R u1 Z376 1),(R Z4057 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1294 u58 58),(R Z2138 u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),(R (R Z4155 u115 115) u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1496,Z2332,Z3519⟩,⟨Z758,(R u1 Z1659 1),(R Z2461 u64 64),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),(R u70 Z1949 70),Z2811⟩,⟨⟨Z437,Z4090,Z437,Z437⟩,Z1388,(R Z2193 u59 59),Z3328⟩,⟨(R u6 Z638 6),Z1520,Z2356,Z3585⟩,⟨(R u1 Z798 1),Z1730,(R u57 Z2503 57),Z3823⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4018,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2899⟩,⟨⟨Z478,(R Z4112 u127 127),Z478,Z478⟩,Z1413,Z2235,Z3384⟩,⟨(R u70 Z676 70),(R Z1555 u27 27),Z2377,Z3633⟩,⟨Z866,Z1800,(R u52 (R u50 Z2649 50) 52),Z3864⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4037,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1223 57),Z2054,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z550,(R Z4130 u107 107),Z550,Z550⟩,(R (R Z1477 u89 89) u125 125),Z2283,Z3437⟩,⟨(R u71 Z717 71),(R Z1610 u64 64),Z2401,Z3707⟩,⟨Z998,Z1869,Z2713,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R u6 Z1920 6),Z2768⟩,⟨⟨(R u1 Z383 1),(R Z4062 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1317 u89 89) u122 122),(R Z2143 u58 58),Z3310⟩,⟨⟨Z609,(R Z4161 u127 127),Z609,Z609⟩,Z1502,Z2336,Z3531⟩,⟨Z771,(R u65 Z1679 65),Z2480,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),Z1958,Z2818⟩,⟨⟨Z450,Z4094,Z450,Z450⟩,Z1392,Z2223,Z3337⟩,⟨(R u6 Z648 6),Z1526,Z2360,Z3596⟩,⟨(R u65 Z821 65),Z1747,(R u52 (R u50 Z2545 50) 52),Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4022 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u71 Z2002 71),Z2909⟩,⟨⟨(R u91 Z503 91),(R Z4117 u115 115),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1429,Z2240,Z3390⟩,⟨Z686,(R u91 Z1565 91),Z2385,Z3651⟩,⟨(R Z894 u114 114),Z1836,(R u52 (R u50 Z2659 50) 52),Z3874⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4042 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1235 57),(R u57 Z2072 57),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z554,Z4135,Z554,Z554⟩,Z1482,(R Z2297 u61 61),Z3445⟩,⟨(R u71 Z726 71),Z1627,(R (R Z2429 u107 107) u127 127),Z3713⟩,⟨(R Z1003 u116 116),Z1883,(R Z2726 u61 61),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
