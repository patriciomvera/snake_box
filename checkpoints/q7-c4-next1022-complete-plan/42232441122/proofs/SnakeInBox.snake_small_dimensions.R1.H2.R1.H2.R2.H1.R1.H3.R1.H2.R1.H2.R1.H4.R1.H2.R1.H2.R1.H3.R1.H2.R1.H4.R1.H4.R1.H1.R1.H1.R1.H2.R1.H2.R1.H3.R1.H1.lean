import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419248833) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 14630469649) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 8265136760400524181660)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (lf 8486466154191170060422) (lf 1892455)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 16644784218) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 62129856929895)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 999917878962077846) (lf 1144050660230742198))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 69825364418591)) (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 138554169589866) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 140203907735759)) (node (node (lf 123705863954589) (lf 1187847) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 123709622395033) (lf 1040491))) (node (node (node (lf 1122313) (lf 3391763) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 98967321215016) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 117110136283283) (lf 3408201) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 139650862661696) (lf 132503030849705) (lf 132503030849705)) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 981886983818403986) (lf 3473789) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 132505178579145) (lf 1657386792662171728)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 122060489179290) (lf 1153060608667254972))) (node (node (node (lf 1286277) (lf 3375401) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 954875284611965060) (lf 123709890961617)) (node (node (lf 100615582834835) (lf 3359063) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608667668) (lf 131955623329876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 8389501005)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 120960776315076) (lf 9445818464107210014928)) (node (node (lf 810740302977712260) (lf 11274616849) (lf 810740302977712260) (lf 810740302977712260)) (lf 105015911309471) (lf 123709890977997) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 9482770504547611443392) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 15435874321) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11806208975238511067168) (lf 53332690034775)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (lf 40136939708425) (lf 196819494158374)) (node (node (lf 88520954912905) (lf 3506533) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552431766) (lf 128657893703776) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 62129856897071)) (node (node (lf 14966579351) (lf 15435874309) (lf 14966579351) (lf 14966579351)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 16712016089))) (node (node (node (lf 1220741) (lf 3227913) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 105563317338136) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595545776) (lf 140202833862875)) (node (node (lf 29138736029715) (lf 3440961) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622121) (lf 138550948364346) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013001) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719529) (lf 139654083887216) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 140203773485263)) (node (node (lf 106113677893785) (lf 11275395112) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 9150593986187843240088) (lf 876603))) (node (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 5167980613) (lf 53332690051153)) (node (node (lf 117110136348821) (lf 3539273) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 7084382990303170461848) (lf 8855378520966094717072) (lf 132507192107241)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 68725987057755) (lf 1720444884026638398))) (node (node (node (lf 918828892453732484) (lf 3506473) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 141302345375905)) (node (node (lf 118209782161559) (lf 3490135) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366442524820) (lf 119861129461846) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 132507057873101)) (node (node (lf 1302559) (lf 12214255621) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 30239321546787) (lf 12214255633) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 139103053766869) (lf 141304358904033)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 16107044881) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744829) (lf 53332690001999)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 138550679928886) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 16040911015)) (node (node (lf 119309428007061) (lf 3424615) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 139653010145376) (lf 31339772813337) (lf 31339772813337)) (lf 14027448523) (lf 61030076833839)) (node (node (lf 35736342749209) (lf 16107044869) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 136903762043033) (lf 141303956185273))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 119856968712216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 123710025162911)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 117660629778496) (lf 62126769446957) (lf 62126769446957)) (lf 8560262138234951729288) (lf 1117020816129196200)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 62128917192777) (lf 9372026984762366017710)) (node (node (lf 8264866511433774596240) (lf 12482723847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401632412) (lf 122610379350219) (lf 1711436585126035516))) (node (node (node (lf 7379454313395251101828) (lf 3522841) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022243) (lf 123156577386536) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 1585320401457250336)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 16644636744) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 6241624093) (lf 3506559) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 51132995510293) (lf 141303419363537)) (node (node (lf 3020234789) (lf 2031623) (lf 3020234789) (lf 3020234789)) (lf 106115691405487) (lf 53332555767885) (lf 141304358887647))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 7896026205551422750854) (lf 3162463) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 139104396091597)) (node (node (lf 4228112411) (lf 12885426181) (lf 4228112411) (lf 4228112411)) (lf 35738222026781) (lf 188022797295638) (lf 2040023)) (node (node (lf 56628540153895) (lf 12885426193) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 123709890928845) (lf 141304224751841)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 16912449553) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744801) (lf 69825498701855)) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 136905372803303)) (node (node (lf 7969822190145161576596) (lf 3391851) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953542185) (lf 138553901154406) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 140203907735787)) (node (node (lf 53328528777241) (lf 16912449541) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 136903762026697) (lf 1040509))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 3490115) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 128655746220096) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3309947) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 123709085573321) (lf 1974385)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 35738356244527) (lf 122060556427466) (lf 139104127525053))) (node (node (node (lf 630813) (lf 3391779) (lf 630813) (lf 630813)) (node (lf 3020251173) (lf 16644374568) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 123710025179345)) (node (node (lf 47832446984211) (lf 3424597) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387141674337476644) (lf 119860995244116) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5167996997) (lf 7315742765)) (node (node (lf 14832345243) (lf 1089553) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 1531274456545656852) (lf 141303419314385)) (node (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372703) (lf 68725987057693) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 3244337) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 23891640388)) (node (node (lf 10330428900450345598996) (lf 3440993) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1396146674501730326) (lf 123159932829786) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 10805829787) (lf 14227767301) (lf 10805829787) (lf 10805829787)) (lf 35738221977645) (lf 14967054551) (lf 2089143)) (node (node (lf 88858040197222780681601030) (lf 14227767313) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1581121) (lf 139103322218653) (lf 141304224555201))))) (node (node (node (node (node (lf 548883) (lf 9482770506747171700960) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 96716463925156082222497824) (lf 9298167940976811344028)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 117659958689846) (lf 7449485359) (lf 7449485359)) (lf 8486466157489772093574) (lf 61029808136231)) (node (node (lf 119307280507029) (lf 3391845) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292327) (lf 138553095848026) (lf 12819292327) (lf 12819292327)) (lf 7449747535) (lf 69826572574827)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 123709622509781) (lf 17249018089))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728417) (lf 105785658228184424664121374)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 128655343566906) (lf 16040583343) (lf 16040583343)) (lf 119310502109321) (lf 136905372803273)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107974313) (lf 139653681234026) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 106113677910169) (lf 1105937) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472877) (lf 136904298930329) (lf 1040475))) (node (node (node (lf 40134926082057) (lf 3522835) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (lf 4899512387) (lf 9371954918370892693662)) (node (node (lf 99516339658901) (lf 3424585) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 116561655005256) (lf 132504104607919) (lf 132504104607919)) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 132506252353741) (lf 1657386792662171696)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 1810525) (lf 139104060407996))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 141302345474265)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 16644735060) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 8389500973)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 990910679573102740) (lf 9445818464107210014896)) (node (node (lf 810742502000967812) (lf 11275477032) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866551) (lf 139103322218715) (lf 141304359002305)))) (node (node (node (node (lf 1335429) (lf 9482761497348356702400) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15436226662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208974138999439392) (lf 53332690034767)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 1612349146650951718)) (node (node (lf 101715631349909) (lf 3539301) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 69826572574799)) (node (node (lf 14966841503) (lf 15436128358) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 136904298930391) (lf 16712016057))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 128105521160329) (lf 109961363914776) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933595545760) (lf 123710025195679)) (node (node (lf 46730922074131) (lf 3473729) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443769540) (lf 1117024664621465800)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719513) (lf 16913465468) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 123708011454621) (lf 12080021511) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 9150593986187843141784) (lf 745531))) (node (node (node (lf 110512261243017) (lf 3424537) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 5704851525) (lf 53332689952801)) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 126457259802696) (lf 132504104607913) (lf 132504104607913)) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 9150449853405433594024) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 2751766563) (lf 15704580202) (lf 2751766563) (lf 2751766563)) (lf 69823216672815) (lf 53332555816989) (lf 17249067247))) (node (node (node (lf 253969) (lf 3522857) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 9445746397716005191888)) (node (node (lf 118208171532435) (lf 3539287) (lf 118208171532435) (lf 118208171532435)) (node (lf 101167217803412) (lf 123159664394326) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 132507057873069)) (node (node (lf 2214846487) (lf 12214902838) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 56627600613411) (lf 12215001142) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833759) (lf 121510733455517) (lf 141304358904001)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 16107315312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691389105) (lf 69825498701911)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 139650191573046) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 101715631349897) (lf 3457383) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953558569) (lf 128658296356966) (lf 35737953558569) (lf 35737953558569)) (lf 14966989007) (lf 69826438291535)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 123709622493385) (lf 141303956054201))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 123155503644696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 46732801155093) (lf 3391811) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 119859653066816) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769480) (lf 1117024664621220008)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 8265006124671624773776) (lf 12483354682) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808193998979228) (lf 122610379350171) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3162395) (lf 237585) (lf 237585)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 1585320401323032608)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497287824) (lf 138551887888456) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 4094124075) (lf 186923151433796) (lf 141303419347177)) (node (node (lf 3557105701) (lf 2031751) (lf 3557105701) (lf 3557105701)) (lf 106115691405471) (lf 68725987057749) (lf 141304358756543))) (node (node (node (lf 1302673) (lf 3457327) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 16644751446) (lf 31339772698647) (lf 31339772698647)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 4228112407) (lf 12885991488) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 188022327394326) (lf 2039991)) (node (node (lf 56628003266595) (lf 12886089792) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588751483038) (lf 139103322218709) (lf 141304224751809)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402149) (lf 16912621692) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171361) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3195197) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 132506789404873)) (node (node (lf 7969822186296669536392) (lf 3441003) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 139653412798566) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 132507192090831)) (node (node (lf 53330676293661) (lf 16912523388) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 119311307448473) (lf 1024107))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 16644243480) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 9371954918371161194702)) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 131954281152576) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 132505178595529) (lf 62129856946257)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 122060556427418) (lf 140754468831452))) (node (node (node (lf 630829) (lf 3522851) (lf 630829) (lf 630829)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 918844288368394372) (lf 141302345490649)) (node (node (lf 47832447049751) (lf 3473749) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387141674337476628) (lf 123159530176596) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5436448837) (lf 8389533805)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 121510599237829) (lf 141303419314353)) (node (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 68725718556701) (lf 1153061708313116862))) (node (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 23891640356)) (node (node (lf 10330428896601853558792) (lf 3473761) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579666835849238) (lf 126458467762266) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 1135037413930401964)) (node (node (lf 10805829783) (lf 14228168788) (lf 10805829783) (lf 10805829783)) (lf 35738221977629) (lf 14564384919) (lf 1892567)) (node (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 139103053717709) (lf 141303956250849))))) (node (node (node (node (node (lf 548899) (lf 9482770506747171569856) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 15033171985) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568176) (lf 9298167940976408625308)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 119858981978166) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 196819964190790)) (node (node (lf 119307817394327) (lf 3424613) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819292311) (lf 139652607492186) (lf 12819292311) (lf 12819292311)) (lf 5302214727) (lf 69826572574823)) (node (node (lf 14966579355) (lf 15033171973) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 119311441764553) (lf 17249018073))) (node (node (node (lf 565253) (lf 3178761) (lf 565253) (lf 565253)) (node (lf 101716705222793) (lf 100065759117336) (lf 101716705222793) (lf 101716705222793)) (lf 141300197630113) (lf 123710025195735)) (node (node (lf 84672462880915) (lf 3375425) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595131529) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107974297) (lf 16644964464) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 131407411994831)) (node (node (lf 123705863954585) (lf 1187975) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472861) (lf 136903761928345) (lf 1040443))) (node (node (node (lf 79790579942186610048679940) (lf 3227927) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 102265856147496) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 9371950412022486253726)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 117661166649416) (lf 106114751766697) (lf 106114751766697)) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (lf 136902151184537) (lf 132506252353737) (lf 1657386792661942320)) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (lf 69823350956079) (lf 53332555817045) (lf 2089087))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 109963242962996) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 141302345474257)) (node (node (lf 100615985504407) (lf 3424599) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 138552693194836) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 110016824881924623630434348)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 810742502202318980) (lf 12080021521) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866543) (lf 123709890977949) (lf 141304358969569)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 15704342545) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 69825498701915)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 131953610063926) (lf 7449600047) (lf 7449600047)) (lf 1477220814650114056) (lf 16040927463)) (node (node (lf 119307817394325) (lf 3359079) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953558581) (lf 16644833376) (lf 35737953558581) (lf 35737953558581)) (lf 7449731143) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 15704342533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 136903762043081) (lf 16711884985))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 123710025162959)) (node (node (lf 46732801122323) (lf 3506497) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 109964048269376) (lf 35737416605737) (lf 35737416605737)) (lf 7969930299079227113608) (lf 1117024664621465768)) (node (node (lf 102814874558611) (lf 3506545) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184567) (lf 17047683198) (lf 136902151184567) (lf 136902151184567)) (lf 62127843418185) (lf 140203773452495)) (node (node (lf 123708011454617) (lf 12080701492) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697964) (lf 1794139) (lf 13946306041454304903226))) (node (node (node (lf 6198790635083801870468) (lf 3473689) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 5704884293) (lf 1585320401457348688)) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084346957107568115856) (lf 128656283091016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314800843) (lf 1941613)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 9150449853405433594008) (lf 8855446076609772716176) (lf 141303419363561)) (node (node (lf 3557072931) (lf 16107044871) (lf 3557072931) (lf 3557072931)) (lf 96114251527134608856825886) (lf 51133398294605) (lf 17249067231))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 123157382692916) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 7896026202252887867526) (lf 3391835) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241058964) (lf 126458199326806) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 139104127639757)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 1761367) (lf 2089209)) (node (node (lf 30239724216359) (lf 12482723857) (lf 30239724216359) (lf 30239724216359)) (lf 7084410014100092207262) (lf 139103053766861) (lf 141304358772929)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218129416) (lf 2031633) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691323553) (lf 53332690001951)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 105565599039546) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 15503777959)) (node (node (lf 6789122479188201341064) (lf 3506535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558553) (lf 131956831289446) (lf 35737953558553) (lf 35737953558553)) (lf 16040730831) (lf 69826438291503)) (node (node (lf 53330676293663) (lf 2031621) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 136904298930389) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 126454038577176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 140202699612375)) (node (node (lf 46732801187861) (lf 3424579) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 123158187999296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 120407194820755) (lf 3195259) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703145) (lf 101553901283135817486237712) (lf 9372026984762097385646)) (node (node (lf 8265006124671624741008) (lf 12885426183) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 121510733373595) (lf 141304224653501))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 47832447000599) (lf 3375445) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 8389501035)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 186923151433748) (lf 132507057856721)) (node (node (lf 3557138469) (lf 16912449543) (lf 3557138469) (lf 3557138469)) (lf 140200686117051) (lf 53332555767837) (lf 17114718399))) (node (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 16644472884) (lf 12684992677) (lf 12684992677)) (lf 113812943986883) (lf 9445746396616225063072)) (node (node (lf 18143619768341) (lf 3375457) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396149973103861798) (lf 138552827412566) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14832738501) (lf 1135039063399416012)) (node (node (lf 6375596055) (lf 13422362629) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 1540282755446259734) (lf 2089191)) (node (node (lf 56628540137507) (lf 13422362641) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588483047582) (lf 123709890928797) (lf 141304224686305)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 17046683665) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 69825364451415)) (node (node (lf 1234000593027235859) (lf 3277117) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 7969822190145161576584) (lf 3506539) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638497305) (lf 131957099724906) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 132507192090799)) (node (node (lf 53330676293657) (lf 17046683653) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138605) (lf 136903762026649) (lf 1024091))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 99516339626131) (lf 3227975) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 16644571200) (lf 132503030849709) (lf 132503030849709)) (lf 12175328519692063703115) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 999920078253801626) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3227943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 954873085387358340) (lf 123710025179297)) (node (node (lf 84022336846697872777953286) (lf 3490133) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112755220) (lf 126458065109076) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 6241787981) (lf 7584194637)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 119311307415701) (lf 132506789224625)) (node (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 105181121531399715726917660) (lf 141304359002361))) (node (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 23891312676)) (node (node (lf 10330428900450345598984) (lf 3490145) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 68723839311925) (lf 122609976533143) (lf 1892535)) (node (node (lf 100616656707747) (lf 14362001425) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260897) (lf 139103053717661) (lf 141303956250817))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9482770506746634698944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 15033573472) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 1826911)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 196819964190758)) (node (node (lf 101715094462601) (lf 3457381) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282290327) (lf 126458870415456) (lf 12282290327) (lf 12282290327)) (lf 6375989323) (lf 62129856897103)) (node (node (lf 12819095703) (lf 15033475168) (lf 12819095703) (lf 12819095703)) (lf 95509714830349899919622172) (lf 136903762043093) (lf 17249018041))) (node (node (node (lf 1122437) (lf 3211529) (lf 1122437) (lf 1122437)) (node (lf 128105521225897) (lf 102264782405656) (lf 128105521225897) (lf 128105521225897)) (lf 7121298999747529801888) (lf 123710025195727)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 16644522042) (lf 1450033) (lf 1450033)) (lf 128107668971721) (lf 132506789159081)) (node (node (lf 10404369013426501156891) (lf 3441009) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 136901614297269) (lf 138554572243056) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 131407411994799)) (node (node (lf 123708011454623) (lf 10201653272) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 8265118743802991411352) (lf 876635))) (node (node (node (lf 79791760533807327459983364) (lf 3375385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 105564391079976) (lf 129204227498147) (lf 129204227498147)) (lf 5704818755) (lf 1843297)) (node (node (lf 117110136316053) (lf 3490121) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 119860189937736) (lf 132503030833321) (lf 132503030833321)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 8265082710607389065360) (lf 1657386792527724592)) (node (node (lf 93469629776035) (lf 15435874311) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956063) (lf 53332555817037) (lf 8523604031))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 118208171548823) (lf 3473751) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524836) (lf 139652204838996) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 139104396091627)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 121510733455565) (lf 141304358969537)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 15704662122) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691421857) (lf 53332690034719)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 91277957943850287122169894) (lf 16644489270) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142154248) (lf 15638257831)) (node (node (lf 101715094446217) (lf 3408231) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 138553498501216) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 69826438324327)) (node (node (lf 1318945) (lf 15704563818) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 119311441666201) (lf 141303956185305))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 117657945423896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 140202833862871)) (node (node (lf 29139004497941) (lf 3522881) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 116561118134336) (lf 62125695672361) (lf 62125695672361)) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107875993) (lf 139654889193596) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 7084274890716363292816) (lf 12214919222) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401697948) (lf 12765570287955624935450) (lf 2072701))) (node (node (node (lf 7379382255801213173892) (lf 3490073) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 1585320401457348640)) (node (node (lf 7822230220957683957892) (lf 3342667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855234388183685070992) (lf 131954818023496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314768067) (lf 7584194667)) (node (node (lf 6241361941) (lf 3473791) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433495704) (lf 1744981) (lf 132507192074449)) (node (node (lf 29140078370853) (lf 16107233392) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 68725718605909) (lf 17249067199))) (node (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 7896026205551489900678) (lf 3342685) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 128657222615126) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 139104127639725)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 188022797295686) (lf 2040039)) (node (node (lf 56628003282983) (lf 12483436602) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 139103053766813) (lf 141304224751857)))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 2031761) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744817) (lf 69825498701903)) (node (node (lf 1712273) (lf 3473723) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 109963645616186) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3539303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772715033) (lf 16644882534) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 132507192090855)) (node (node (lf 35736342732825) (lf 2031749) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 123709622493337) (lf 1153058409375531192))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1450199766641705027) (lf 140202699612367)) (node (node (lf 86321931657363) (lf 3457347) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494582086001678942224) (lf 126456722931776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1663051) (lf 7449976939)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 114912858317001) (lf 9372022478413690945710)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 122610245001371) (lf 141304224522429))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 131952670539816) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 123710025212065)) (node (node (lf 47830836371475) (lf 3391829) (lf 47830836371475) (lf 47830836371475)) (node (lf 33538661720085) (lf 117661971955796) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 7315742797)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 186922681532436) (lf 132507057856689)) (node (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 68725987057741) (lf 17114587327))) (node (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 7315431461)) (node (node (lf 18143619751945) (lf 3408225) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396149973103861782) (lf 139652339056726) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480325) (lf 1135039063399415980)) (node (node (lf 6375858207) (lf 13422862408) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 1540282755446259734) (lf 2089175)) (node (node (lf 56628540203047) (lf 13422960712) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 139103322218701) (lf 141304224686273)))) (node (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 17046839422) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 69825364418639)) (node (node (lf 10134659219) (lf 3309885) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 114912455598217) (lf 136904835915977)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953443865) (lf 16644915306) (lf 35737953443865) (lf 35737953443865)) (lf 16040714439) (lf 132507192058063)) (node (node (lf 87046200935750735069642768) (lf 17046741118) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557138589) (lf 136904298930377) (lf 1024059))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 111063963566275) (lf 9371954918371161194654)) (node (node (lf 117108525670547) (lf 3375433) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 138551351017536) (lf 106114751783081) (lf 106114751783081)) (lf 113813212455107) (lf 130307900137643)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 123709085556937) (lf 62129722499121)) (node (node (lf 1306066984232058915) (lf 14362001415) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356211759) (lf 120960977551514) (lf 140754468700348))) (node (node (node (lf 1679505) (lf 3309863) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 100067638165556) (lf 7315267629) (lf 7315267629)) (lf 954875284410613892) (lf 123710025113761)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387141674136010772) (lf 128657088397396) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7315529805) (lf 7584194605)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 121510330671253) (lf 141303419117745)) (node (node (lf 774711505958748292) (lf 10201735192) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911309487) (lf 123709890978005) (lf 141304359002353))) (node (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 195720318058532)) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819308727) (lf 131956025983066) (lf 12819308727) (lf 12819308727)) (lf 5436465223) (lf 1957999)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 68723839311917) (lf 14430036119) (lf 1761463)) (node (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 35738356228145) (lf 9298167940976811344076) (lf 141303956119745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0a598c0c70acd 0x206c49f4b338876 0x2cde41c8070966b 0x1c440889371071) (w 0x7d40fb8b39800e 0x2cf6264843e9677 0xe2c1b14b3f88ea 0x2d0e31b85b89683)) (q (w 0x1bb40344b45899a 0x24343424b478dde 0x2d2e13683609693 0x22225a6c76d1619) (w 0x24cc4154b4f9292 0x1c5a8c05d101a 0x2d5626786c896a7 0x1a1a406c80d000d))) (q (q (w 0x204c4164b578e02 0x20e4416c05d1027 0x1cac39480849073 0xe64263806896b3) (w 0x1e643d18b0f15f2 0x2c425adca07130e 0x2d763d18b4d969a 0x4c45a34b5f95f2)) (q (w 0x1e643d18b0f15f2 0x1ca428d8b110d92 0x27144c382a3010a 0x2c425b0c183140e) (w 0x2be404287a307ca 0x281c4e284cf0996 0x2c3c3ee87be8997 0x1e8c3ce81591622)))) (q (q (q (w 0x71a5b1caf9027a 0x21413b8b65853e 0x2d8c09884cd00d2 0x1b2c27684cb0036) (w 0xd840c18b610d8a 0x2c344c389c5140e 0x2c3c5a386c48997 0x2be41b0879d16c2)) (q (w 0x261c2658139025a 0x13b403444cb940e 0x2d8636286cb04f2 0x2d6c5878b470d91) (w 0x2d845ac8b110f32 0x132c0ab8b5f026e 0x132e50389c5130e 0x1b245a3839b06cd))) (q (q (w 0x2c3c1cd8b5a96c7 0x2d8c1b38b5b8f32 0x281c4c38799161e 0xe6c5a34b638996) (w 0x132c1f3836896cf 0xda25b4cb631622 0x13340428b6b87ca 0x2d9c587879d15f2)) (q (w 0x1b2c36284cb130e 0x2d8c5888b6916b2 0x132c1b389c5140e 0x2d8e2f680688997) (w 0x1a45b4c5ed0b7d 0x1e8c5878af90736 0x92450389870f32 0x2d425b6c4cb06b6))))) (q (q (q (q (w 0x2d225a8c00703aa 0x208c46a4b499046 0x206443f82da96df 0x2db65b68b4c96e3) (w 0x2dce31c86370109 0x2c3c5b485ef00d1 0x16fc5b98b110f32 0x2da650389c5130e)) (q (w 0x1e8c58887d706c5 0x93c1248b6915f2 0x2d7a5b4cb6d0996 0x1b0a5b4cb690b82) (w 0x281c4c38159168e 0x2dde3e587bc96eb 0x261c0ac8b4716ea 0x2dd65b48b6d140e))) (q (q (w 0x2dd43df87dd1619 0x13e43614b6d96da 0x2d6403485b916eb 0x2be409b813116e6) (w 0x261c5b68b0f0f3a 0x93c1248a07138a 0x16e25accb690996 0x1a436185ed0a42)) (q (w 0x4dc0988085168e 0x1e643d18b0f15f2 0x261c5b48b591622 0x93c1248a07138a) (w 0x2dbc4704b598996 0x2db60f882f496d3 0xbda5b7c44b0aa5 0x20744834b7981aa)))) (q (q (q (w 0x2df61e9836296f7 0x6c5bfc1390b75 0x2c4457c84cf16e6 0x27144c387990f3a) (w 0x132c1278251140e 0x62c2dd4b7396b2 0x5941b14b8186c6 0x1a45b9813907ce)) (q (w 0x1334263801b010a 0x1e745888af9099e 0x281c4e289870f32 0x132c12782510492) (w 0x17bc5c04b7396b2 0x6c04280690272 0x2be426784cd098e 0x27144c387a316b6))) (q (q (w 0x93c1288249140e 0x2dcc5878b590996 0x29c2aa44cb969a 0x2d6e1ae85c096b3) (w 0x223c5b9c92b1225 0x36c06c8b3a9707 0x2c243d08b4c970b 0x110433e44cb8996)) (q (w 0x9041b24b4d887e 0x2e2627687ba970f 0x25244304b8b8b72 0x1a1c5c6c20f121a) (w 0xc3415981f103a6 0x2e4627685be971f 0x2e4e276826d00d1 0x2e225cac2510d95)))))) (q (q (q (q (q (w 0x112c33e4b8989d6 0x2e6627a8068972f 0x15942b382e902ca 0x2e764a4890c9737) (w 0xb743448b9f90fa 0xb625d0c30f03e2 0xe842184ba386ee 0x186c238856e974b)) (q (w 0x22f649788bc8c37 0x2e9e47289311299 0x11c42b7850f0d09 0x2eae40f88c69753) (w 0x1eea5d6c9030cf9 0x208c44a4baf8fc6 0x2176497885c912b 0x2ec64ce87991331))) (q (q (w 0x2eb25d9c7e50fe2 0x25244a34bad9032 0x2ede5bd8882976b 0x24f446b4bb98cfa) (w 0x22125dec8c11777 0x2f0646e8bbf91fe 0x1fcc5d84bc385ba 0x24ac46d4bb18fce)) (q (w 0x2f1e2ab8bc5920e 0x1a25e4c81f11b9 0xb2c11a4bcb8746 0x20844434bcd8686) (w 0x2f3e2ef85ba910f 0x240c3438819121d 0x2f465a7887c9033 0x222441188610421)))) (q (q (q (w 0x94010855697a7 0x24ee49e893a97ab 0x17025ebc5fb0f75 0x219a5ecc633099a) (w 0x155c4bc4867903a 0x2f765b9868697b7 0x10fa5efc39706c5 0x1b6c33d4be1897e)) (q (w 0x2f961c8836297c7 0x214a5f3c18b07e9 0x252445248539266 0x115c2b04be99112) (w 0x213e47f884e97d7 0x240a5f6c6f300d1 0x24f443f4903927a 0x226644c838697df))) (q (q (w 0x1a125f8cbef114d 0xa7c0424bf388c6 0x2fde5da88f497eb 0x1a1a5fcc90310c5) (w 0x11b43444bfb8e0a 0x2ffe382868497fb 0x2cd44404c0188da 0x300e3788bec966b)) (q (w 0x301601280230cf9 0x2e5a603c6170f91 0x24c44324c09978e 0x21ae410886a90cb) (w 0xda2605c3a10f7d 0x1dc44be4c0d8272 0x30461cb87c2981f 0x235e46b893d11ed))))) (q (q (q (q (w 0x304e40e89071809 0x252445f4c159106 0x14c43284c17921a 0x3543b989689833) (w 0xe2c1734c0f981e 0x23c649988f09837 0x1a1260ec55f05d9 0x24dc44d4c1f88da)) (q (w 0x20f449088a09137 0x22866078994907b 0x852607cb9d1201 0x9d41754c218566) (w 0x31c5cd82e91847 0x23825cdc957003a 0x2da42b74c259292 0x2f5460988da984f))) (q (q (w 0x30a649888e49827 0x2402615cba70add 0x24f44314c2d9292 0x208c470856e985f) (w 0x2074483867c9863 0x2e6c5ed4c3391b6 0x21f446a82dd12ca 0x1c143e489471046)) (q (w 0x184c4cc87ef1322 0x26244ce87990786 0x1e143c3896912fa 0x1dcc3b8876f0eda) (w 0x2ec44b88bb3130a 0x257401280230042 0x2d1a5cdc9951142 0x1efc3de82e902c6)))) (q (q (q (w 0x7419f83971767 0x305416e4bdb92ae 0x26644c68bdb12ca 0x1e943cc87a112da) (w 0x845cd876d133a 0x2654450895d0046 0x1a42f687c29737 0xb9c06181dd168e)) (q (w 0x26044c6839705d2 0x25944b0896d1332 0x1e943cc87a30f42 0x25a44ce830d0626) (w 0x2ec44b887730eda 0x22844ae8957003a 0x25865cd830b132a 0x1efc3de85ef168d))) (q (q (w 0x259418689710722 0x26644c0898d17b6 0x1e643d187a112da 0x1db44b4899d0f4a) (w 0x26545cd89610ee6 0x22844ae8957003a 0x255e14184089143 0x8ca462c92b1189)) (q (w 0xa5c3b0496183f6 0x13e45f649698ed6 0x30bc43f4b9b82be 0x2ec61d082e890ff) (w 0x4725edc5a10ce5 0x2d8a5f6c341035a 0x161c5734b638bde 0xe8c5b14c1595ee))))))) (q (q (q (q (q (q (w 0x1efa617c7bb0f7a 0x2d8c0348c35874a 0x30de61786f30de2 0x116261cc4f508bd) (w 0xe945e54c3b89ea 0x1ef42fe8c029797 0x1bc45eb4c3d8f7e 0x2f5e3fb8c3d1796)) (q (w 0xeb61d780630759 0xebe21d84e908bd 0x19ea465c9331195 0x2f142a94c3f976e) (w 0x27da620c44b0cf2 0x2cc16d4c43895e 0x311e236856e988b 0x19e2406c80f1019))) (q (q (w 0x112c33c480f978e 0x312e05985549893 0x287a626c5a513be 0x74c5cb4c4f8f42) (w 0x20ae415805c98a3 0x283a629c6cf1891 0xdb42034c558f42 0x3166059855698af)) (q (w 0x316e0ca83c10811 0x31761e080db05ed 0x14c43a08b491245 0x96c2054b4988da) (w 0x3542b9426184c2 0x20e641c807098bf 0x3e2408c9371021 0x3ea630c197015e)))) (q (q (q (w 0x19e2631c5730912 0x25244234c658d9e 0x31a607e8c679112 0x1b5c635c44d0cf1) (w 0x31b60f886888daf 0x354637c3b705ed 0x31ce06382ec98e3 0x27ba63ac70f0d0d)) (q (w 0xf2463bc42d0722 0x14c43a34c79876a 0x1dcc3b683f698f7 0x24c03a8073085e) (w 0x241433d4c7d812a 0x31fe49f881b9036 0x251c41189010cf5 0x208641088ae9903))) (q (q (w 0x1ef2457c7df0f75 0x134c2e04c838fbe 0x2074483867a990b 0x1efa483c55511b6) (w 0x64c3284c878bc6 0x322619689ea8327 0x313e507876d189d 0x1932645cc2510f9)) (q (w 0x18a43384c8d8c12 0x32461598742991f 0x2cc2b88c8b05b5 0x3542b84c8b81aa) (w 0x32563b78a0a9927 0x207e40f88e90ae1 0x193a64bc76d142d 0x74c16e4c99833a))))) (q (q (q (q (w 0x208c47a864e9937 0x6742b88c9d91c2 0x74c33e4c9f81aa 0x328e3b989ea9943) (w 0x238641188e11926 0x286a613cc270aa9 0x19142f18ca58f32 0x1cc3b68a1f0c86)) (q (w 0x154a653ca1700ee 0x112c654c56f16d2 0x23fc4484cab88da 0x7d43434cad91d2) (w 0x32c63738736995f 0x74c16c8bb7172d 0x32d649889109967 0x24c44464cb7929a))) (q (q (w 0x193265dc94d1973 0x7c43434cbd8a62 0x330635489e3197f 0x27ca661c0b305b9) (w 0xcfc19c89df1932 0x1a7c2c684b29933 0x11fe04b809108fe 0x24042c6c6cd0cf1)) (q (w 0x243422f88231666 0x12b425984411982 0x25c048805f12b6 0x33163b88a169047) (w 0x329a663c7a513dd 0x1a643b44ca7998a 0x332604b80950fde 0x2543b487b30ec9)))) (q (q (q (w 0xd8c4f74ccb812e 0x27be3e487a5076a 0x31da666c7ef142d 0x24c3e483b50f4a) (w 0x30b44444c77812a 0x7c40e982f50cf6 0x207444782f49113 0x74c33d481d9226)) (q (w 0x333e2208566985b 0xd2e1a580c7069d 0x333a668c0c105d9 0x1c043424ccf814e) (w 0x33560e982d899a7 0x85249dc93b11ed 0x1cd43614cd790d6 0x336e4a4892299b3))) (q (q (w 0x15c266ecc2511e9 0x3442ba4cdf81a2 0x338e36d867899c3 0x19ea672c7e5142d) (w 0x4e46424ce78d9e 0x72433e4c85802e 0x23fc47e4ce98882 0x2fde5fb864e91fb)) (q (w 0x33ae64b87a3143d 0x239c49589130d09 0x33b623689138ade 0x1c2675cceb1405) (w 0x2e1417a483b9076 0xdac3de4cef85ee 0x33ce5a788d499e3 0x25404983391749)))))) (q (q (q (q (q (w 0xf0c65682f6974b 0x33d606a83151926 0x237646e8bbf05b5 0x122a5dfccdd0add) (w 0x24a267bc46d0a62 0x24c63c4cf99256 0x32242174c79812a 0x25404983b518f2)) (q (w 0x332c658876a98f3 0x25c04a807500ee 0x32c63b68a1e9913 0x1c3c3b386e7141d) (w 0x332e04b80950dfe 0x12cc25a84530909 0x25c04889a500ee 0x33f65b988e699f7))) (q (q (w 0x33fe298844b0915 0x3122680c341084d 0x22c44494c498db6 0x230e49888c29127) (w 0x212a662ccc513fd 0x24c4482484b9262 0x287c3098cbc920b 0x24c446c4d039426)) (q (w 0x32f42318c429a0b 0x252447288f50ade 0x2444a689471262 0x1e646584c43812e) (w 0xacc3a34cb19436 0x34263518cfa9a0f 0x184c3518cab13ed 0x282c2e18a1f1912)))) (q (q (q (w 0x33142f18a070ede 0x32c42f489fb0fde 0x1552644c76d19d6 0x4544ef4d0b81ea) (w 0x326405380f501a2 0x23d42aa85710c9e 0x24c44a488d911ca 0x24c048894d128e)) (q (w 0x1f241e18ca29933 0x1c142e18c991a1b 0x178c50386131426 0x17a44fd8a1f1912) (w 0x1dbc5058cb119d6 0x1c146864c99998a 0x322450f86131426 0x32c467585e3140e))) (q (q (w 0x3436662876f1416 0x23d46268d0313ed 0x251c498894911b2 0x279c6868c4d929a) (w 0x178c5038c891932 0x33ac2f489fb0b86 0x279a64cccc51962 0x27cc5d28c77189a)) (q (w 0x170c2f489fb1932 0x178c5038cc50c26 0x287c3828ceb1962 0x1dbc5058c891426) (w 0x27bc2da86c2989b 0x178c5038cc50c26 0x284c3828ceb1962 0x27be3b78a0b1912))))) (q (q (q (q (w 0x15c432780f513bd 0x239447a85590b4a 0x1104599845911b2 0x251c62189311292) (w 0x1ecc3c789ef129a 0x1cd43098c4d0f6e 0x256c03b805f143e 0x32246278a1300ea)) (q (w 0x178c50385e913f6 0x33143b78cb119d6 0x2ef42a940f58b86 0x11b422cc44b0916) (w 0x1db407a48d98a62 0x239667e856e81eb 0x1e8450788231945 0x32ac48989f708c6))) (q (q (w 0x287c39a86130e0a 0x1d403b85c30eda 0x17a44fd85e3140e 0x3d46628ceb1962) (w 0x3224509876f1416 0x208e619855281eb 0xb624f7c0f5142d 0x15a25dec1cf06f2)) (q (w 0x300a619c029005a 0x19e2621c02902c2 0x134a626c685181e 0x11b46264c4f8876) (w 0x32265db82d898ef 0x16fa41bc933106d 0x1ddc5794c9982ae 0x274c0424ca38eda)))) (q (q (q (w 0x74c6448c2c9963 0x33162c385649913 0x74c681c44b1045 0xa401685669a1b) (w 0xb0439187689a1f 0x344e3d58ad89a23 0xf45fa4d159532 0x207640e868497eb)) (q (w 0x231c47f89150d09 0x345e3d58afc918f 0x346618983b705e9 0x33268dc4f30a8d) (w 0x347617582e702c2 0x347e03280670755 0x184432884ff0add 0x17dc2fc80689a43))) (q (q (w 0x17f42fd80689a47 0xfc403f83ee9a4b 0x55c5c4806887df 0xfc62dd85b904f2) (w 0x1be2693c5e90f7e 0x2b9a694c06500c6 0x34b65728d2b8f32 0x1bda3f3c7f30fce)) (q (w 0x209237ac6f500ce 0x2d8237bc071106e 0x34be1b4836102ae 0x15c2698c79915c9) (w 0x1e8c56c4d338c26 0x243666d890c9a6b 0x14942564cdb8e82 0x69c09b818c9a6f)))))))) (q (q (q (q (q (q (q (w 0x34de2318d36834f 0xd8269cc7f31a59 0x131c2dc4d3b84a2 0x1c441e83cc9a7b) (w 0xd821e6c7070e12 0x2e9c649483d84d2 0x7240f3822e974f 0x3545164d3f85f2)) (q (w 0x12c2d2811c9a83 0x35160e283609a87 0x351e29284630965 0x78a6a4c04b0229) (w 0x5540674d4b8386 0x16943cb4d4d8142 0xe443de4d4f8d52 0x22ee49b88ba9aa3))) (q (q (w 0x21da6a9c24f06c1 0x204e15a805d1026 0x1a2408c811000d 0x10ac13984f902be) (w 0xe443de87bf0852 0xbe465685749aab 0x34aa6abc0d50622 0x1f9c6aa8ae50eda)) (q (w 0x1f9e4bd89fb0686 0x23ea695c17f085d 0x1a12494c9291256 0x13cc3b449119222) (w 0x199c3b54d558ec6 0x11b449889109ab3 0x2b626adc94d1223 0x23cc4194d5d8b92)))) (q (q (q (w 0x1f9c571483380ba 0xa3414582f48fcf 0x357e26386c2851b 0x1c26b0c26d04a9) (w 0x9241b04837906e 0x35965a387bc9ac7 0x359e37486eb00d1 0x2e6e3de8b9b0f7d)) (q (w 0xd8a6b4c7a115bd 0x5641b14d6b830a 0x35be0a9842a9adb 0x220248cc93d1231) (w 0x1afc2df48819262 0x35ce025811e9ae3 0x28b46bac31116f1 0x1f9c1ea8d389aef))) (q (q (w 0x35e626685229a73 0x35ee26687250d85 0x35f63b185150ed5 0x35fe29085130ed1) (w 0x1ef26c0c4cd0d85 0x7740344d838dce 0x1efc60d8d2909f2 0x2ece1c88bb30f7a)) (q (w 0x36163f383d51a59 0x32f45618d4f1aed 0x2ecc3df8a670b86 0xd0c4fd897b0722) (w 0x23d44a68931111a 0x184c3e489471292 0x2b74382877115ae 0xf5457383b50ede))))) (q (q (q (q (w 0x34e43f383cf1502 0x321a446cd8515c2 0x2b9456c89478722 0x2b6c3ff87990f46) (w 0x1f9c1ea8ae7111a 0xe445cd8430911b 0xb2c3fe8d311293 0x27ec4bd8343111a)) (q (w 0x1f9e3f383d515ce 0x1b22446c5370959 0x13342dc4bb3899a 0x1f9e3f38ae29a63) (w 0x252269cc04b0239 0xc6c20349498fee 0x99c1684d77833a 0x7640ee82549b0b))) (q (q (w 0xebe01683ae9b0f 0x3532627c4e9189d 0xac0f04d4d8052 0x77e01581de83c3) (w 0x11820f1c02b03c5 0xb422d4461805a 0x117e016845e88b7 0x6ca105c03d0415)) (q (w 0xac0f241b38126 0xb4604a82d083cb 0x822078c03b01e1 0xec0764209807a) (w 0x3be01d80ee81db 0x13a0d8c0930361 0xe4026404f8072 0x6d604981b4809b)))) (q (q (q (w 0xb4a0d7c093035d 0x25416642d3812a 0xb3e04a82ce859b 0x332067c029019d) (w 0xa406540cd8052 0x152604b85488197 0x151a2a5c0970a95 0x25c2a64547812e)) (q (w 0x14601c80508a9b 0x120a22ec02d08b9 0xfc2404483807e 0x121601f84848903) (w 0x30ea61cc02d1871 0x25c68d4c3b805a 0x2e963f98ba49a37 0x306a6c2c0951b09))) (q (q (w 0x1fcc6a84d898672 0x352e1348d4a9aa3 0x14d2024c01f0091 0x7c0224535811e) (w 0x11e00f8046808b 0x113a299c08f0a65 0xdc239444f804a 0x7e601a81f888e7)) (q (w 0xad206ec03301b9 0x22c0cf42b5811a 0xade04682b6833f 0x353a6a1c3471a85) (w 0x1c0460f4d4f868e 0x318618d8c609b17 0x30da684c5991a11 0x24c5cd4c378fee)))))) (q (q (q (q (q (w 0x2cee01a8b3a9737 0xf325c2c0331709 0x205400343cd8e0a 0x1e40b8006902b) (w 0x17240bc83100b9 0x20d402e482f905e 0x1c641f807080bb 0x272418c8430139)) (q (w 0x216c0df409d9082 0x6fe42c81be906b 0x10da147c873051d 0x22d421b483f9172) (w 0x210e45984369083 0x1eb221bc8b7086d 0x24d43d648599272 0xa3e495828e8f5b))) (q (q (w 0x23a221bc92b086d 0x23fc41f485b91fe 0x21464588850907f 0x20d2418c8b11061) (w 0x24f447648359162 0x27649e809c90e7 0x210a0dfc93d037d 0x24c44204843927a)) (q (w 0x21b6499886c9083 0x2332437c93710dd 0x24dc3d648b1926e 0x20a649788288f5b) (w 0x2052422c92f1089 0x248440b4815925e 0x1e4798006902f 0x172038c8f300e1)))) (q (q (q (w 0xec00d405d9146 0x1f603e801a8077 0x6a017c02f0035 0xf400d40398072) (w 0xfe01f801a807b 0x6a03cc0790035 0x268c00d407b80f6 0x22ce4d2801a9147)) (q (w 0x6a45ac9c30035 0x26a400d48b79366 0x23364e4801a9173 0x6a474c9a70035) (w 0x26ec00d48ed935a 0x23fe4e5801a91e7 0x6a490c9db0035 0x271400d492b93a6))) (q (q (w 0x24c64eb801a925f 0x6a499c9af0035 0x26f400d4935936e 0x24e64e0801a926f) (w 0x21200dc9cf0035 0x44042400f801e 0x4e00980848023 0x112024c0310091)) (q (w 0xc402340458062 0x11e04480488063 0xc2022c0890089 0x9c02740318112) (w 0x136013804c8093 0x3612027c02700a1 0xac6a540518522 0xbe4aa802e810b))))) (q (q (q (q (w 0x228a01cc0270071 0x256c45948a392b2 0x24f61e78be49167 0x22da45ac9831169) (w 0x258c45c48b792de 0x23364c588cc9173 0x23b2474c95f11d1 0x25dc47948ed92ce)) (q (w 0x23fe4c788fe91e7 0x24aa490c99f1241 0x261c497492b932e 0x24c64cd8930925f) (w 0x24d2499c96b1265 0x25ec49b493592e6 0x24e64bf8938926f 0xc200dc9930035))) (q (q (w 0xc4c0f882131926 0xbd45f4840492b7 0x258e1db831303e2 0x260e0ce831f0815) (w 0x263e361826d0d95 0x10124c9c4cf087d 0x33524cdc3b70626 0x116c2b049a38632)) (q (w 0x269626784c70b62 0xbac174827503bd 0x1a24d4c0c1134f 0x26b62d885eb131e) (w 0x1bf24d7c1d31745 0x4ea4d9c6c3131e 0x544d449b780ca 0x10ec22a89b29353)))) (q (q (q (w 0x1e743cf8a9c9377 0x329c2f389ac937b 0x159c0b18560935b 0xc7c1898a249383) (w 0x290c18a8a209387 0x24402749c39386 0x27160c480f0809f 0x15c44e4ccad05f1)) (q (w 0x273e3cc8aaa9397 0x1d4c36149d38f3e 0x1e432149d78e9a 0x20431d49db80fa) (w 0xa4175463b8c7e 0x1fc321463f8056 0x2f9629087351747 0x297458d8c6d1525))) (q (q (w 0x1b6c36a8b1c9a97 0x363636a86789b0b 0x29f26c7c1850275 0x12126c8c3bd0792) (w 0x6240774d938a3a 0x147428c843e9b2b 0x1e7c3cd8aa29b2f 0x1b2c4c782529b33)) (q (w 0x1b0a6cdc0830a32 0x359c3624d9d9ace 0xa840e34d9f84a2 0x5fc0d84da1853a) (w 0x2c442e48b049b47 0x369e06a85749b4b 0x36a6064839f05d1 0x1d926d5c79b11fd))))))) (q (q (q (q (q (q (w 0x20e26d6c49b0942 0x34ba6d7c52f0a52 0x14742594db184a2 0x90c3634db38a26) (w 0x2bdc3048b049b6b 0x184c5744db79622 0x18745754db98c1a 0x36de6db8db915f2)) (q (w 0x36e63d287a31539 0x2f724d1c36d1345 0x11342a94dbb83e2 0x1b343dd4dbd8ba2) (w 0x13dc27a87ba9b7f 0x2d1a6e0cb89087e 0x370e3dd87bf074a 0x1e946e2c7ab1609))) (q (q (w 0x372615989629b8f 0x4c00780111169 0x2f2c3de4a039406 0x370c2fe85fb168e) (w 0x23c04586509b97 0x373e1598b289b9b 0x2a326e8c6d31059 0xc3c5b64dd39926)) (q (w 0x375e1a287969bab 0x15bc6ecccdd1979 0x377646b85529bb7 0x377e58e85311599) (w 0x193263ac1f118e9 0x333c16e4de18a56 0x333e4818bef0cfa 0x266c51f83331525)))) (q (q (q (w 0x74c6674de39306 0x28244e388389bcb 0x1b9402e891e9bcf 0x247e2e88de08dcb) (w 0x2f0e0598bc31895 0x268a6f0cbb705b9 0x17444164de997a2 0x10ec64c4deb8baa)) (q (w 0x166427b845b00d2 0x17a461985650ad2 0x2846c74c9984f2 0x5840348b890b7e) (w 0x9e46198d271932 0x30ce2f487bf0f76 0x1eea64cc519189d 0x19fa1f8c7bf07e2))) (q (q (w 0x14bc3a04d2783a6 0x3c01e4ded8dba 0x30cc5964def8026 0x1e9450f8b2f15ce) (w 0xb6a6f8cdc706a2 0xdd61ba8df3816a 0xdb46fac195080d 0x37e612386c49bef)) (q (w 0x35dc6fdcbf105b5 0x1dc44bf4dfd8166 0x30d62f78c349bff 0x38061a2832d1449) (w 0x154a701c705156d 0x11342ac4445888a 0x20dc59b882b1bd6 0xa0c145820e8ab3))))) (q (q (q (q (w 0x22404682149c0b 0x382646e85549c0f 0x382e56083b71525 0x30ba706c36d1bf9) (w 0x2b52707cc35168e 0xc41084e119966 0x2034709c82903d6 0x2d4056882b105e)) (q (w 0x385e3b88af69c2b 0x111c12b8e150aa9 0x19f42e18b63089a 0x2dec4338bc90f76) (w 0x322444188850d9a 0x1dbc58d81d31346 0x27644ce8e11090e 0x2b041b680f3143a))) (q (q (w 0xc644cf8a1f1c1e 0x267c5968e0f1582 0x1ea45918a5d143e 0x373c4c14e118f4a) (w 0x1eec560836b0dce 0x312c2e18e0f0f7e 0x22145f78bc9114e 0x28fc18e80b31936)) (q (w 0x287c52e8b231c22 0x371c3d287a9133e 0x218c1074dcf9be2 0x38460e282529be3) (w 0x20544158deb0889 0x386641b8b371076 0x2cba70dcdeb1895 0x373e6e78e1d8f4a)))) (q (q (q (w 0x373c70fc7a51621 0x170c1b587be9b9f 0x29cc3828a6e9c43 0x389622688389c47) (w 0x373c713c7a514f1 0x38a605685549b9f 0x274a715c0ad05bd 0x19426e7cdcf06a2)) (q (w 0x4449545278a4e 0x38be00888b89c5b 0x38c60bb8611166d 0x26e0b7809b0249) (w 0x23b2092c5d31ab9 0x279c00780130022 0xdcc0ce840682df 0x3576273854693cf))) (q (q (w 0x123a719c0bf02cd 0x37ac59b4e35808a 0x55405080ca9c6f 0x38ee0e982109c73) (w 0x38f632884dd0c9d 0x35da71fc1850b7d 0x2d42aa4e4186da 0x16e2722c5d51c87)) (q (w 0x145c2694e3f9c7e 0x10e4249845a89a7 0x392636f87429c8f 0x392e36187b30b71) (w 0x393607485910239 0x2a22706c31b1c19 0x22fa727c76f0ee6 0x23c6d74e51984a)))))) (q (q (q (q (q (w 0x2cd659a82da9b5f 0x1592729c4e90b7d 0x16242b24e558bd2 0x39662c285609caf) (w 0x396e0cd814f0c9d 0x1d0272ec4650add 0x194a271c52f09c6 0x2cb272fc64d02da)) (q (w 0x39442454e618f4a 0x3996414882e9cc7 0x39341848cdf15ed 0x2a4c51f818f076a) (w 0x378c202804103ce 0x83c4cd89830816 0x219c61288a7042a 0x268c441887d17de))) (q (q (w 0xacc18c836d03a6 0x1fcc56087ef1652 0x20b47184cdf94ba 0x1d1c57b86dd0dbe) (w 0x63c0cd864b1c9a 0x1041448a93147e 0x260c2058de3080a 0x229c10a820f1336)) (q (w 0x220c5f78cf910ce 0xacc66f81d31346 0x2b04594836d0632 0x2cbc73087f30fde) (w 0x27644ce8b111b9e 0x274c3d28a5d143a 0x38e42b4498386a2 0x337e274845a9337)))) (q (q (q (w 0x7ac3434dcf8876 0xc7c0ce840883d7 0x260e4c18e269bc7 0x30a46828d0b0ae1) (w 0x38c618c8abc9a17 0x349a2e6c5cd0aa5 0x234a693c44d0dba 0x18943374e4d80ba)) (q (w 0x20940184e678bc6 0x25c3394e69906e 0xe8c6914e6b8126 0x1592736cdc31aca) (w 0x329c33a4e6f8be6 0x15aa653c093012e 0xa4016897b0be6 0x329e6538e6a9ce3))) (q (q (w 0x1d12703c1d31c0d 0x39b2735c08f011a 0x339a736cdc30bf2 0x177c2b24ce783a6) (w 0x39d613c83aa9ce7 0x26a622c31b1889 0x2144475409b90a6 0x6ec12c823c90a7)) (q (w 0x96616487668377 0x39de00880130075 0xbe273cc0a905b5 0x2cda73dc2f70512) (w 0xdc416850b02ee 0x2d460e68b5082ef 0x281c008800f125d 0x39fe2658a9e9cfb))))) (q (q (q (q (w 0x5fc0d74e818f3e 0x16ec4d285be9d07 0x269673985df1c72 0xbdc73d83c1106d) (w 0xe040cb840a9d0b 0x3a1e48189248703 0xa6c6b04e899922 0x8ea6b0c36306ce)) (q (w 0x19b20dec285037a 0x7c440c428582f2 0x29e452e8a9319ce 0x1c0419f83470666) (w 0xdce1b98dc89033 0xbe417a81730799 0xdf45ce8b4f0d0e 0x30b464481f11202))) (q (q (w 0x170c2b28ae6879b 0xb6c3d880a70166 0x242c5bd88871282 0x2dcc6128ba89d17) (w 0x20ac441887d1d0a 0x2b9c05985db05b6 0x1ec42e184e10ac2 0x35450e89d9133a)) (q (w 0x19e4220867b03aa 0x2b9a746c37d1d16 0x3a3e05380b30ace 0x22045a7893f1d19) (w 0x110474782db10fa 0x28fc1be8e8b0cf2 0x29741a183471582 0x28744ec879f079a)))) (q (q (q (w 0x1dc457b878d0616 0x1dcc549876f1636 0xd8c13583689d17 0x1042588ad49d1b) (w 0x3a4e231846d1d23 0x3094427857301f6 0x297274ac87d110a 0xdf4560834303a6)) (q (w 0x3a5e18582dd05b6 0xd8c1b4826b0765 0x2cbc74a8e969d33 0x1dbc58d878b0616) (w 0x2bdc3b98a9301aa 0x1e3451f8e8f0ee2 0x2dc65b8888a9d2f 0xedc1b68e9b85ee))) (q (q (w 0x3a7e13683669d3b 0x3a862b38d251c72 0x170c7508c4b15cd 0xb6c1b587bd0f7e) (w 0x287c4cf8bbb17de 0x3a8e51f8e8f05aa 0x3a5407c83fd05b5 0x3a8c424888b05ee)) (q (w 0x3547478e9d1556 0x118c7484e8f947e 0x21ac6a58b6f0422 0x24244858b9d1792) (w 0x7c40e98c2d1202 0x1b345498b1b14ba 0x3a3c5604e918b86 0x1e341858343068e))))))))) (q (q (q (q (q (q (q (q (w 0x1dc457b878b0f0e 0x1dbc58d87731526 0x2ca440c8b229d1f 0x270461e8ea11aca) (w 0x267c3df8e9115ce 0x1e1c3b9830b143e 0x1e2c16a876f1636 0x322240cce8f0f1a)) (q (w 0xc2c366881906d6 0x385240cce8f14ba 0x83c2aa8447055a 0x219c5e485531956) (w 0x22146db8ae709ae 0x349403480f31106 0xd2416c8b631a46 0xe641cd85c31582))) (q (q (w 0x1ef43dd8d5106d6 0x27644cf899d1032 0x1e1c1858a1f143a 0x7c416a877115ee) (w 0x1dbc58d87731526 0x135e7478a5d03a6 0x2dcc1088e931a95 0xdac16c888310ce)) (q (w 0x2c6c54981f10f7a 0x28fa40cca5d03a6 0xd1417c89c181aa 0xdb44808ac1169e) (w 0x20643668c89185a 0x29740f884d71556 0x1e1c3c6830b1d1e 0x2c6c3b88af70f16)))) (q (q (q (w 0x135e3b98a930ede 0x2ca415386ff0ec5 0x1b3436d820f0d0e 0x220c4338b731912) (w 0x7c40e9837d05b2 0xd1c1a28a5d1582 0xc2c26b8b2f1d2e 0x1dbc58d878b0f0e)) (q (w 0x39a226bc7731526 0x11c414680db01aa 0x1a1c17c821108da 0x2e745a7886b1a96) (w 0x74c33e89011216 0x28744ec8a5d03e2 0x102a40ccb1b1526 0x20b443c8197056e))) (q (q (w 0x21e61be88271052 0xb6207dc30b01f5 0xdf4220830b1772 0x12f25dccb2f1582) (w 0x15dc41f85070f3a 0x20bc467881508de 0x216c36a86e100ba 0x39a62e187b09c2b)) (q (w 0x3a3e49f89050cf1 0x27644ce8e151cd2 0x15da70ac0d5143a 0x1424287843711ce) (w 0x205459b846f0d0a 0x1b841e0882f105a 0x24547348e7b05ee 0x159470a89431122))))) (q (q (q (q (w 0x2cc05780a915ce 0x28744ec899d014e 0x7540e680d506fa 0x14262a286748153) (w 0xb6c442884f01f5 0xd1c51f80d506fa 0x110440c83431582 0x1dbc3b88af709ae)) (q (w 0x3ee3b98a930616 0x3a2a2bbc4390909 0x11c07d49438db6 0x110440c820d090e) (w 0x1dbc3b88af709ae 0x317a07dc30b0ee6 0x3ec56a8e1588da 0x28744ce86e110f2))) (q (q (w 0x229c61281d5041a 0x21f45a78e7b17de 0x2c6c5dc80a905b6 0x28fc06a837d0f1a) (w 0xd0c5608a93068e 0x2bdc26b84411032 0xc2c3b9876f0ee2 0x12ca07dcb2f1286)) (q (w 0x3ec33c48798a8a 0x2a416d888316f6 0x2b0451f837d1772 0xc2c40c8343068e) (w 0x2c6c3b88af70f1a 0x11043b98a930ede 0x155a054cb2f09ae 0x16fa07dc0b311ba)))) (q (q (q (w 0x171462549438262 0xc2c1a188189773 0x1dcc26b84410ede 0x1a2734c77115ee) (w 0x1eec1cc839b09ee 0x3a2e61985e90f7e 0x349403484f70f75 0x2c8a748c3990736)) (q (w 0x34943778e938f4e 0x2aac74887bd0f7e 0x267c7458b051b8e 0xff407c4e95943e) (w 0x237c5a7885105ee 0x3ec2ab8e9791aa 0x110474a8ae70166 0xc2c7348ac101aa))) (q (q (w 0x2a4c3b88af70f0e 0x2a605484d70ee6 0x28fc1a384411031 0x2bdc18584d70152) (w 0x2a63b787730ee2 0x1eec1d383a91731 0xea403444d78f7a 0x11c459c4819874e)) (q (w 0x1a8c25a4b9988de 0x3f420082fa9cd3 0x219c42888930426 0x10c62f88e711d6) (w 0x84e0f880d508da 0x1a2260bcc17091d 0x3a762b98e9599fa 0x3a8603280630df5)))))) (q (q (q (q (q (w 0xcfc751c0c705d1 0x3a9e0ea867a9d4b 0xdfe371837f0f61 0x16fa371c17f0365) (w 0x1e944b74ea98a32 0x324c5b48c4a92df 0x3ab63cc899e9d57 0x2d4e226844716a5)) (q (w 0x38a40ea81cd016a 0x24ec3d84eaf8aa6 0x2e3a49dc37d0ca6 0x235c3274eb18e0a) (w 0x3ad60ce8c4b1d67 0x311a75bc7a31169 0x5ec0d94dd99bb2 0x3ea75cc11f0236))) (q (q (w 0x101275dc31b06da 0x74c159881b1152 0x19c43c7866c9037 0x3afe67c8c7a9d7b) (w 0x83a760cde10cfd 0x274c4984ec38566 0x3b1e3cc89309d8b 0xbd24b7c96f133d)) (q (w 0x1e7445a4ec98786 0x1b12766c9311d97 0x98c41c4ecf849e 0xf5c1844ed18516) (w 0x182465e4ed38402 0xaac14687429dab 0x3b6637f87c89daf 0x5460a8814d0aa9)))) (q (q (q (w 0x101c0a581470aa9 0x13742a9414782a2 0x524202414b89b6 0x1c2c60341518812) (w 0x301e2e1855489bb 0xd826fbc3bb1bed 0x3b761ea8edb8722 0x16e276fc1370b75)) (q (w 0x2d3c17c4ee18c72 0x243b6892a9dc7 0x15c2772c00d0016 0x11c43424ee781b6) (w 0x3bae44982f89dd3 0x25ba776c4350971 0x2fbc4d7496f9dca 0x165473849af9116))) (q (q (w 0x340058009126e 0x46c0d180f09ce3 0x241a28771023e 0x2332777c029004e) (w 0x1efc2e1876f1956 0x184c006800b0012 0x11962328b389de3 0xe1c44ec8171139)) (q (w 0x3bd62f485689de7 0x3adc77bc02d0052 0x1a8c3cb4ef9926e 0x184c7554efb8ffa) (w 0x355e2368d569dfb 0x3be2756cee51d59 0x3400580091dfa 0x25ec77889769df3))))) (q (q (q (q (w 0x3be44af859d0b4a 0x340158d8911da 0x1efc2e1800b0012 0x261c6ff83910fe6) (w 0x3bc63b889389bff 0x2c004897b1dfa 0x159c4c385c3001a 0xa46ff8eef11d2)) (q (w 0x3b944cf896b005a 0x1efc0158d8911da 0x24c41c889970fe6 0x24005800d1d5a) (w 0x321c75b4dff92de 0x24c41c887f31bfe 0x267c4b789971d5a 0x3400580091dca))) (q (q (w 0x24c43f887be92df 0x2c004836b06fa 0x1f943374dff801a 0x3e41e1818f133e) (w 0x22145a7884f05ee 0x322c16d860710fa 0xa42b5897b0166 0x25fc06a830d005a)) (q (w 0x25cc1be896b0ee2 0x2374625402d92de 0x39cc765456b8166 0xb42e1856b126e) (w 0xdf44b5830d0052 0x24005800d1262 0x318a016c96f12e6 0x21f44428c25109e)))) (q (q (q (w 0x1f9605980fb05b6 0x16542cf897b12ee 0x24498837d005a 0x25cc186800d0016) (w 0x1dc44bf80d512de 0x3a5c603402d92d6 0x25bc4b9830d1bfe 0x39c4059896b01aa)) (q (w 0x23763b8897f005a 0x167c07c818f0cdd 0x170c44288f3109e 0x15ac16d87e50c0e) (w 0x39c405988dd1916 0x25fc06a802d0fe2 0x3400580090ee2 0x25ac4b78973061a))) (q (q (w 0x17541bc8176805b 0x39ec2b885730ba2 0x309462582db05ee 0x211c5dd8bef169e) (w 0x7405980f91092 0x25cc0ce830d12b2 0x5de4b580d512de 0x33d43f2c76d133d)) (q (w 0x24dc77b88b50c12 0x34005800902ee 0x25cc016898712d6 0x161c687417792de) (w 0x240bb8ef091bb 0x25fa0bbc00d0016 0x22a446e8cb916f2 0xc346fe8407126e))))))) (q (q (q (q (q (q (w 0xb44c3819d12d6 0x340bb893106fa 0x25bc4b980090016 0x5de3088526805b) (w 0xb4293c3c30fc9 0xb64b5896f12e6 0x312a46ec6091925 0xb44954c079776)) (q (w 0xb6006800b0012 0x47c0bdc17b01e1 0xa401380090236 0x37f61b188b698c7) (w 0x315e18683b718ad 0x39c630f84690add 0x31726f9c37b1be5 0x244954c5d861a))) (q (q (w 0xd9a74bc00d0016 0x2fbc66a4ead84aa 0x33562f18dff1116 0x262e0f8876f1315) (w 0x22e41868cd505ea 0x15b42d18c63068e 0x2c004802d12be 0x25cc4b583c3001a)) (q (w 0x2475b8e9712de 0x24763800d0016 0x3a5c3f2800d0016 0x2dae1278b6a8fcb) (w 0x24aa66ac2a307e9 0x2c3f289390ee2 0x24da3f2c009001a 0x39940224d0f9a1e)))) (q (q (q (w 0x15f62be84ac9bff 0xb6a75bc24f06d1 0x1dc474b4ec786f2 0x16262c485669ddf) (w 0x101c62b836b1bf9 0xc34006800b0012 0x37f64b7897312d6 0x6cc0be8ef182f2)) (q (w 0x2b44184ef9831e 0xb6412d84049063 0xf941b04efd86f2 0x34477c81169dff) (w 0x184014802705ee 0x257c4b78973061a 0x3be64b587e5005a 0xacc780c5310e89))) (q (q (w 0x3a5e3c68e969e07 0x3c4782c117022a 0xa401380090366 0x3bbc016895f00c2) (w 0x3c12783c96f0fca 0x257c0138029030e 0x3c16783817d005a 0x6ca783c9050cf9)) (q (w 0x1192778c18f1de2 0xb64738856f0372 0xdac45488811852 0x22dc14683631bfa) (w 0x7400487a50f92 0x25644aa800d0016 0x16944bb8f050c26 0xbd462e8987132e))))) (q (q (q (q (w 0x6cc0bc818f01b2 0xf0c17b80d1022a 0x25cc1868ee5133e 0x9c4b58eef12fe) (w 0x3a5c014802d12be 0x3c264b787e500c2 0x3c244a988211bf9 0x4540c781b302f2)) (q (w 0xa401382f701a2 0x3c141e1830d00c2 0x25cc74b8ee5133e 0x1f94016895f12de) (w 0x63c4ab4dfd92d6 0x36c4168115166e 0x247c77e87c901a2 0x25340a385711ce2))) (q (q (w 0x2fbc42d88fd1152 0x222c4488cb91776 0x16944bd89771bfa 0x7474b89970b3a) (w 0x25644aa8029004e 0xf0c016895f061a 0x184c4b7897312d6 0x1f944c38ee5133e)) (q (w 0x45a4abceef12fe 0x22a42b880d11de2 0x9c4488cb910b6 0xb44af80610052) (w 0x25bc4b9896b0786 0x261c772899f0c26 0x3c14777897f0fca 0x2ef46f5406192ae)))) (q (q (q (w 0x193c1a38b371172 0x23f44bd89971a42 0x22b477b88811852 0x3be449888b51152) (w 0x1f243cc87a3051a 0x34005801d0012 0x261c309895912aa 0x63c62e8c630fca)) (q (w 0x18417b80d1022e 0xc34772899f0786 0x3bbc4bf896f12e6 0x257c013802912d6) (w 0x3be2013c957005a 0x18401389531042 0x3b944cf83c312ae 0x9e4b7897312d6))) (q (q (w 0xbac19e898b1171 0x3400580090056 0x9c4b3896b0052 0x25ac17a8997005b) (w 0x19e4272855280c3 0x143459b882d089a 0x255400e86890d0e 0x1dbc4668d0f12b2)) (q (w 0xab40c88197005a 0x23a420384050552 0xcf419f836b1172 0x22a44cb82eb05da) (w 0x32e44818bbb16e6 0xac030888b111e 0xa4006800b0012 0x9c4b3896f12e6)))))) (q (q (q (q (q (w 0x259c185863e803b 0x25ca00ec01d004e 0x24ac4b5896f0a4e 0x340058009003a) (w 0xb61cb82ec803b 0xa4015878d05d5 0x7600e802712ce 0x194c013c73f0815)) (q (w 0x2400e892a8053 0x101200ec00d0016 0x6e416c402b84fe 0xae144802a80c3) (w 0xa36202882111bd 0x16e4154c5210d85 0x18fe1c589d28a4f 0x1cfe266871b0d85))) (q (q (w 0x1f6a3f2c5d30aa5 0x1dcc00e48ad8a3e 0x3400580091256 0x2e30485708013) (w 0x361e283c71071 0x762e18dbf0cf1 0x15c24aac19d01f1 0x110c33e49578c3a)) (q (w 0xab40e8820e8887 0x2566304856e855b 0x2f1c628495f88da 0x1c9c76749678896) (w 0x25be352879692d7 0x3e24b3c0b312cd 0x1fe4736497381aa 0x15c40b680f892ef)))) (q (q (q (w 0x3814343497b81a6 0x142c2b8497f83de 0x6bc338450b8ae6 0x11342238b50930f) (w 0x265e1be87b09317 0x19324cfc7e10f75 0xf1c3e44b518c26 0x1e8447f43c78c42)) (q (w 0x318e3d288b6978f 0xba24bbc00912ed 0x36fe3df8d0f82c6 0xea449583390fe6) (w 0x38163098cf49bfb 0x378c4798ebf1155 0x1e4c497854b095a 0x58c22f87bf0fe2))) (q (q (w 0x77c15982ed0192 0xcfc19e88e91172 0x6c01f803900fa 0x318a497c0090752) (w 0x24bc174815517be 0x37f41fa89350786 0x1b3403c807b1242 0xea437386ed0dde)) (q (w 0x1dcc49988b3168e 0xcf40ef492f8012 0x58c631c2e905da 0x24bc3ee87bf1bfb) (w 0x22cc5a383a90dde 0x378c474492f8012 0x24bc4954e6d8566 0x23fa74bcbc7125f))))) (q (q (q (q (w 0x4f275fc92f0f4e 0x57c0d84ee582b2 0x3afe75f87bc9ddf 0x30dc45a87f70742) (w 0x10b2778c0091166 0x1dd43994ef782b6 0x248460586570fb6 0x22cc6b281b1178e)) (q (w 0xe8403c807b00fa 0x1efa399c0091de2 0x10b419b873302be 0x22d2399c3a10852) (w 0x30d61d08c351d7e 0x24841ea87a9116d 0x23fc39987bd1d2e 0xe844598c351aca))) (q (q (w 0x13e437c47338012 0x1ef449782731167 0x1ccc77883a11816 0x1ccc3f9892a8e67) (w 0x30d613482528e67 0x45a74bc1570275 0x240c33c4ebf8b36 0x3be62cd80ca9de3)) (q (w 0xf32782c4f708b5 0x24c64743cd861e 0x209c0234c8f812e 0x67476380ff1c36) (w 0x245b34e1b8166 0x2d1e0048b4696cf 0x1a25b0c00916c1 0x245c940698012)))) (q (q (q (w 0x2d8e0048b629727 0x2f2a61bc009186d 0x245eb4bcb8012 0x300e0048c0297af) (w 0x347261ec0091879 0x246b34d1d8012 0x34be0048d2e9acf 0x3492691c0091a45)) (q (w 0x244a44d258012 0x2e6e0048b9a9293 0xf201fc009007d 0x2403e403d8012) (w 0xee004803a80fb 0x26b203cc00900f1 0x246ce49ad8012 0x276e00489da9b3b))) (q (q (w 0x36c203dc00900f5 0x246cf4db18012 0x370e0048dc29b3f 0x30ba6f7c0091bdd) (w 0x247074c2f8012 0xfc600483f09c1f 0x35926e5c0091b95 0x2473b4d658012)) (q (w 0x206600488189cef 0x3a2a748c0091d21 0x2426b4e8b8012 0x10ce219856e8013) (w 0x30ea26bc2b11071 0x2db45764f098942 0x3c360b080ca9e17 0x3c3e0cd85d50c9d)))))))) (q (q (q (q (q (q (q (w 0x3c4629785d116a1 0x23a2789c30d05e9 0x277c0088013001e 0x3c3c46b855491d3) (w 0x3aa42dd4f15816a 0x304064813c9d53 0x94011867e9e2f 0x1fdc165876a8cff)) (q (w 0x3c00989329e33 0x19aa78dc9eb0022 0x1efa78ec5450b26 0x300a78fcb470752) (w 0x3c863df87bb0736 0x300c791c3990f79 0x3c9679085f91a46 0x1a2793c1530279))) (q (q (w 0x297a794c4f902ca 0x380619c8e011896 0x3cae1c7813102cd 0x3cb619e833f0099) (w 0xda40b2826b00d1 0x2d946974f2f86c6 0x1a25b2c6bb04ee 0xe540344f3184f2)) (q (w 0x3cd61738f338726 0xbac17381611e61 0x3cde12886c89e63 0x30ec79cc0170199) (w 0x174c7574c3b82c6 0x2ccc66f4eaf9776 0x3cee1cb836099bf 0x30fe0e98c3f1345)))) (q (q (q (w 0x1b0a79ec3a5168d 0x12d279fc485087a 0x15927a0c4b30aee 0x1e8c5014f43818e) (w 0x47404f80f09e8b 0x1c343e44f47823e 0x1e7450143cb8796 0x3d2e48188e29e93)) (q (w 0x31027a6c30f1911 0x3a1c33c4f4f8ba6 0x3d46298844b0e82 0x14d27a9c1390b7d) (w 0xdf416d4e4d9c9a 0x3d5e09c83669eab 0x10127acc1eb1019 0x1b3439e87c306d6))) (q (q (w 0x3d763f087be9eb7 0x2de27afc25f0809 0x178c6754f61969e 0x24027b1c7bb19d7) (w 0x181c225867911c2 0x25c0498ceb0ce2 0x167c4fb8f630d9a 0x162c4ff85a313be)) (q (w 0x162e653859513f6 0x285a470c2b30815 0x133c2dc458b8b16 0x33ae1e18b78994f) (w 0x162e2c587f1142d 0x1406280850f0e81 0x30827b1c58b1949 0x287a18fc043063e))))) (q (q (q (q (w 0x162c50d879919ca 0x34c31085709843 0xdf45b88cea81a7 0xfd2310c3150166) (w 0x30c445f4ce58ee6 0x323c7a44c3188da 0x1d4039807701ea 0x287c610858b1436)) (q (w 0x135a2c5ca171ec6 0xa2c59b44d78556 0x3086105822c8517 0x323e505876f142d) (w 0x1e3411a4f498e0a 0x118c0f386a90966 0x307c5ff8bfb13ee 0x184c3e4894d196a))) (q (q (w 0x1dc43b789ff1416 0x2540488f49142e 0xf0c2c58a07012e 0x1b9c3dd409193d6) (w 0x1e6450d87ef1e93 0x284c07a87a1141e 0x332a048ca170122 0x32943828a13199a)) (q (w 0x1fbc6654a0f991e 0x2cda647c7051426 0x74c0f683891136 0x19ec76484dd03a2) (w 0x1e944828cb9176a 0x1b343a189271246 0x10140ca836b0f86 0x268404381510812)))) (q (q (q (w 0xc4c1e1858b140e 0x32944f787af13d6 0x2444f182b3141e 0x27dc23f89fe810f) (w 0x1d143e485310c26 0x22ac4528cf9176a 0x162c50382b3010e 0x2444f189eb0786)) (q (w 0x1c5c62a4087941e 0x21c509447f9992 0x3b22043cca508fe 0x1a1c23fc9171126) (w 0x20aa26ec31303e2 0x21c50b489b8dbe 0x278c50784dd1416 0x71a043c9eb0122))) (q (q (w 0x209c018409183ca 0x39a42bb84b29157 0x21c3b98a169343 0x1a8c7a789f6810f) (w 0x1ff43b387690d9a 0x1c146478a131436 0x281c04b80950dfe 0x25e04389f30b16)) (q (w 0x27be6618b9f0d0d 0x24c2188391198d 0x1e6450d87f3012a 0x27ba507c08713e6) (w 0x278c4ef81f103a6 0xcb41a1834513d6 0x2e940b78a0f0616 0x1dc04b87991436)))))) (q (q (q (q (q (w 0x21c4f9807500e6 0x1dc46844097992a 0x27be65b87c893c7 0x27fc67d86131982) (w 0x282c2cc858b140e 0x31e43b989eb0ee2 0x1e643828a1b0fe6 0x1dbc50589e31426)) (q (w 0x25c4fd808713e6 0x27cc3f98ca493c7 0x16e47a24a0f810e 0x17c2b0845b0876) (w 0x1cc32180f500ea 0x1dc42c587c500ee 0x17e4f1809713f6 0x23ac0b788931ae9))) (q (q (w 0x31f46d383b50716 0x1e344f5842f0862 0x1d403980770ee6 0x16744ef80950126) (w 0x27fc309846d00be 0x281c5058a0f0ee2 0x27ec04389f30b16 0x17e4f189f7012e)) (q (w 0x17a039cbd305f1 0x3a8a02fca170ede 0x1f8c6054075866e 0x21e36d83cc80ef) (w 0xcec2cd80c71ae5 0x25641988588127 0x11204bc59b0ac9 0x2fcc25640f58dee)))) (q (q (q (w 0xe2644e8388866f 0x287a1e6c1c303bd 0x375a02fc05f192e 0x3bac48b458b8ffa) (w 0x216619d82ea8f1b 0x2276059831105b5 0x32a4efc7091c6d 0x231c24549e3802a)) (q (w 0x7c478948c788da 0xc3416c49eb8786 0x1efa4fbc37d13e7 0x34cc57a49fb8722) (w 0x446f749ff965e 0x282e02f8bf4940f 0x4400780131269 0x1e7c54c493580be))) (q (q (w 0x3c00988cc941f 0x30d2466c05f0022 0xa647084a138386 0x2a63b680a8942f) (w 0x3b4a2c1c5831cdd 0x14846cd43298652 0x287e18c8bbc9437 0x322a5cfc9891bcd)) (q (w 0x1c046764ba58622 0x2e6601b8b98977b 0x262a109c3130425 0xc6440d40238046) (w 0x262e0108eae9037 0x17fe2ff80650c05 0x180e39780830e61 0x1cbe02f815500d1))))) (q (q (q (q (w 0x33aa36cc6d91d4d 0x17c5034731862a 0x8d25e9c2a1140f 0x12c11b4bf38096) (w 0x30d622084b097eb 0x117a62ac1d31785 0x31e625884b309de 0x3c4984c7d890a)) (q (w 0x322e02f80110026 0x311a5b8cb7116f1 0x11b422585311cc6 0x32560b083b2991f) (w 0x6d40ad804b0235 0xc6c4aa4c978366 0x13d430249558166 0xebc2e085b902b2))) (q (q (w 0x1444273854a994b 0x331e27886049983 0x33042e085b902b2 0x2b6c2e78af89993) (w 0x3c73b4125824a 0x1e7457f4ccb80be 0xc541db89e6999b 0x33ee051813a99d7)) (q (w 0x34263cf86db1549 0x4ea6cdc0630c09 0x379e2e085b902b2 0x290a6f7c18707d9) (w 0x2912708c30d0632 0xc346374e3783a6 0x39de3cd8a7098df 0x30e2757c44b18ed)))) (q (q (q (w 0x39a42598ed38872 0x19ac1a28343009a 0x1a8c2a2859f1df6 0x1e6453b4eeb80be) (w 0x3d8e3cc8a789e9f 0x1ea7b2c70f09b9 0x4c409c806916ca 0x3d9e02f84cf098e)) (q (w 0x29da7b4c27506c1 0x7fc1194f639ec6 0x1d8c13382cc9ed7 0x3dbe4c18a609edb) (w 0x35ca6aec5111ab9 0x8940264f71868e 0x2924d0c9a100be 0xaf43b34f73830e))) (q (q (w 0x3dde02585a89eeb 0x20da7bcc1ad0ce5 0x33ba76bc82b1dae 0x1a9c5f94cef9752) (w 0x3dee098836697e7 0x29e27bec1830b75 0x62c7be4f7f8f46 0x3e063d08a789efb)) (q (w 0x16ea67dc18119f5 0x131c03485e50256 0x33f42ba4f8380be 0x25ba67ec46d1b16) (w 0x3d3a4b7c3430ffa 0x184c6234f4f8fe6 0x2f2a7c2c91510b6 0x15843dd87bf09ee))))))) (q (q (q (q (q (q (w 0x29c46298a670be6 0x29dc7c28a6d12ee 0x243c4818f4f0f32 0x1db453c896f14e6) (w 0x11b4382868500be 0x1db453c896f14e6 0x1aa47a787969f0f 0x1dc45348f8714ca)) (q (w 0x1db453c876f14de 0x1fcc7074f4f8686 0x36fc6b24f8780be 0x1eea6dfc05f072e) (w 0x359278fc05f1e3e 0x17c2f685ef1032 0x371c3b68b009f13 0x3e2e3d58f1f1f12))) (q (q (w 0x22da7c6c7d50d85 0x17c008800f0026 0x39261588e489f1f 0x3e46555876d154d) (w 0x3c7c7c9cf891b72 0x3e567c587bd072e 0x1b24361829d04a5 0x3c7c7c58f929f2f)) (q (w 0x2bcc5bc8a3a9f17 0x2de64808b4f151e 0x17c0078013125d 0x1ddc5bc867a9f27) (w 0x2cb25bcc3b50d9a 0x2de47cccb010f46 0x77c63183230676 0xbb418582510392)))) (q (q (q (w 0x3e2c6df836306ce 0x2d1c377815902c6 0x3c7c7c48f950f72 0x1e645944b7980be) (w 0x2c0a7c5cb271b7f 0x2c127cac7990f46 0x3e765978f9b8f3a 0x1e644904f959f2a)) (q (w 0x1f227d0c9311f3f 0x179c2df4fa38786 0x1c144f78bfa9f4b 0x1f2465b868693df) (w 0x18dc4f78b2e996f 0x17d403449ef8c0e 0x116a7d3c05f0be2 0x3ea62b285690b26))) (q (q (w 0x5422f806703c5 0x398c2b94fab802e 0x53441b88989cc7 0x14340b9825d07f6) (w 0x25fc10782d905ba 0x1a1c34482f505f2 0x2e745a7886b110e 0x74c33e89011216)) (q (w 0x35aa0a6c30f03e2 0x4c71748998316 0x2d1c362497f80be 0x396c7264d6b80be) (w 0x17c7994e2f8c9a 0x19cc27885489c9b 0x2e746364e5b8cde 0x2ca41e18aba9e67))))) (q (q (q (q (w 0x3ebe50f882c9f5b 0x17c31b86391961 0x17c0098e2c9963 0x3ec613b82ec9c5b) (w 0x3ece02f88190f7a 0x78a73cc31b1cf1 0x179c0344fb584ea 0x3b927dbc05f0bd6)) (q (w 0x3b961b383610306 0x2d1a5b3c05f16cd 0x17c5b04b4780be 0x1a602f806896c3) (w 0x132024c05f0091 0x17c5c9404d80be 0x2d8e02f8b629727 0x2f2a61bc05f186d))) (q (q (w 0x17c5eb4bcb80be 0x300e02f8c0297af 0x310a61ec05f1879 0x17c6b34c4380be) (w 0x34be02f8d2e9acf 0x3492691c05f1a45 0x17c4a44d2580be 0x4e02f80129293)) (q (w 0x42007c05f001d 0x17c6ce401180be 0x36c602f8db09b3b 0x370a6cfc05f1b3d) (w 0x17c6174dc380be 0x383e02f8e0e985f 0xfc2619c05f1865 0x17c6e543f180be)))) (q (q (q (w 0x359602f8d649b97 0x3a4240cc05f1031 0x17c7454e9180be 0x2602f80089d17) (w 0x3c824bbc05f12ed 0x17c7924f2180be 0x3cd602f8f349e4b 0x3cba798c05f1e61)) (q (w 0x17c7964f2f80be 0x3ca602f8f289e5b 0x3cf25b2c05f16c9 0x1714580405f80be) (w 0x2ec04b4f3d961a 0x1c6c38e800e9f73 0x3e067c08a709f77 0x29e27dec24506c1))) (q (q (w 0x91c36287a50f96 0x2042dc8c4f168e 0x50409d8d8f07e2 0x114c47680c514c2) (w 0x115c2b2872f1f72 0x3d7a0a0c59b0ac2 0x1874563426584ca 0x1fd479248ed88da)) (q (w 0x3d7e3ef8f209e4b 0x2bda7dfc3991a49 0xe640344fc18f46 0x1a27e2c39b1f87) (w 0x4f21c7c38f071a 0x427e3c3670306 0x134256424d849a 0x3f2e37888189f93)))))) (q (q (q (q (q (w 0xb9a7e6c7bf0f76 0xacc6f14fcf83b2 0x3f463f98dca9bc7 0x22ca7e9cc5b1b5d) (w 0xb9c3de8c0b04ee 0x377464648b38742 0x20626eec5c50896 0x3f563de87bb0bf6)) (q (w 0x2a727ebcc3d1f96 0x19aa7ecc7a90f4e 0x3d72741c6751d06 0xe646b14f5d8be6) (w 0xccc198804c9fb7 0x10145f882d88663 0x4c4263806897e3 0x1a27eec5bb0b72))) (q (q (w 0x1a27efc39f073a 0x10a421582c502be 0x35b40344fe18686 0x1a26b6c4f904e6) (w 0x35b4216815f1696 0x3bca6b6c4f90fe6 0x17542e8895503aa 0x3546618ba50ba6)) (q (w 0x18ac7c14ef39d56 0x3f8e23d85809f07 0x3f962cb8fa70ac9 0xb42167c26f059d) (w 0xb4611a823304de 0x3f9e41b8825008d 0x4c00780111271 0x3fa6007803e9273)))) (q (q (q (w 0x1da43b082730599 0x62c15180109fd7 0x4c4904fed8a42 0x14841518fef801e) (w 0xa543b34ff18316 0x3fd61e783629fe7 0x3fc245ec8bd105d 0xdf42034fed9fda)) (q (w 0x3fde26786c29fe3 0x15827fcc2bf0459 0xc2232ac65b0caa 0x1b3c7444ffb8402) (w 0x1f7c7eb4ce799ce 0x3ffe1d784ae9ffb 0xad22c4c0c70b11 0x104116500190ea))) (q (q (w 0x6746ff5003891e 0x77417750058336 0x2f6e2a28bda85df 0x3daa803c4f51fbd) (w 0x139c21f4f6b83b2 0x337a804c451095e 0x16fa805cd9d1ace 0x1ef2806cea9189e)) (q (w 0x6c2807c3a70de6 0x4dc214842d0656 0x17bc2f1893d079e 0x8d2195cb630746) (w 0x10ba1d1c2cb0d3a 0x19d21ebc2bf07ae 0x3fba49ec4ef09ea 0x18c43168fef8022))))) (q (q (q (q (w 0x74c18c82108c5b 0x60405180f08c63 0x404614f83f48147 0x404e0c3818106d1) (w 0x359c7bdce4d1ef5 0x367280ac6c50dd2 0x322a80bc069098e 0x406e7f790198f32)) (q (w 0xbd280ec7991fdd 0x5841b3501f9676 0xe6c03450218262 0x40963cd8b2aa047) (w 0x35d45795027963e 0x40a64458a8f1476 0x75c13d821d038d 0x115c1ae813100d2))) (q (q (w 0x19ac652421d9d52 0x1aac24e821d0942 0x18dc3e787750d5a 0x8741ac8ea8843b) (w 0x40ae7e287c2843b 0x242a816c5b90982 0x872817cde31042 0x87631b902d0eda)) (q (w 0x2b9a816c79b163d 0x1e845904d699ad2 0x332819cb2f2063 0x40d617382ed0676) (w 0x202281bc7991659 0x40e63e187bb0722 0x2c7c81dc7a11659 0x1a3e34781c6a07b)))) (q (q (q (w 0x9ea81fcf37204d 0x184c5865041858a 0x40dc595504395e6 0x3aa41ac87c3206f) (w 0x180c2915045843a 0x1f9457350479e6e 0x1e6c59147e59622 0xc0c10450498f32)) (q (w 0x27ba181c083038e 0x2c6452d8a9103e2 0x30443b99049164e 0x16fc1ae830303ca) (w 0x1aa48238f37076a 0x19c27784930d3e 0x6422f83af08ba 0x71a181d045043a))) (q (q (w 0x2c6a4f7c7730412 0x2b545948b23177a 0x2c542368ace977b 0x412e3878912a08f) (w 0x2c3c58c8f851b15 0x41365978af51642 0x32a5decbbd15ed 0x10541e78d891e8e)) (q (w 0x20413d82d30826 0x184c58540cb8106 0x2a4a169cb2915e2 0x297458d8a79010e) (w 0x1e64209ca1d13b2 0x2bd43098b0ea09f 0x7c465b5051965e 0x2a440a68a76a0a7)))))))))) (q (q (q (q (w 0x275450c8b1914b6 0x76c3b9904920ab 0x1aa42b280cb8196 0x1a43b884a1094a) (w 0x16e426084cd08b6 0xd4400c80150882 0x1f0c098835d043a 0xc0c3b78ea906b2)) (q (w 0xcf41735057a08a 0x2b4c8268b26a0b3 0x3f3e19e8fcea09b 0x1a282dd0492099) (w 0x1aa422b85650196 0x3cdc82d84a1094a 0x415c31985190c4e 0x8741a880150882))) (q (q (w 0xd643e1813106ba 0x4114181876f1d52 0xb3440287668197 0xc0e3d08b1e843b) (w 0x19aa5d6cbad2051 0x1f0c81350458fd2 0x3aa41ac85b9099a 0x40c63cc9030a0af)) (q (w 0x1f0c82b8519207d 0x240282bcea906b2 0x2a4c2368d8d1e66 0x2c8c5978af71636) (w 0x1dcc8188ad514ba 0x3cdc5a185b90c66 0x1a9434c845b09d2 0x6422090570d46)))) (q (q (q (w 0x3aa41ac87c30196 0x18ce09d85be8197 0x5400c845f00ca 0x36360658081075e) (w 0x28e2799cbcb0f85 0x2aec5398b0b1c1a 0x56c0675057954a 0x82282ec11b023a)) (q (w 0x299282fc1c70ef2 0x29bc5348a711b16 0x4186250856494e3 0x2bdc58d8bfd15a9) (w 0x19409d8ea897fb 0x32c00c801508b6 0x260c55450638102 0x419e0aa813aa0cb))) (q (q (w 0x41968328983139d 0x5475490670ac9 0x363483184a10102 0x5431940cb8196) (w 0x62c0c185bc8c67 0x2c82319c6331b1b 0x36666cc8aa90f52 0x117c1d780650c65)) (q (w 0xa6c36246338032 0x1e9455450638546 0x4124819506993a6 0x292c38184dca067) (w 0x2a045578ae115ba 0x104995be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,1153060608667066549),(5,1540284404982276118),(6,21103076649221157653075471541551022084),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,1603422221811556420),(17,210470662604424519479910858758),(19,792315781318802524586279108640),(20,58492522465416862628466331748485496864),(21,11806208974138999431207),(22,1139513522209980564),(23,106663500726279),(24,145140366901257),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,145140367032329),(36,13423018121),(38,11275534473),(39,13423149193),(40,131954281685163),(46,15089778950057228369924),(47,1139541013624791229),(48,11363464596172608692259),(52,13691617436),(56,14942214005766452543494),(57,16926990801121394355781640),(58,959372836119945369),(59,1148557007965921461),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,12080996517),(67,2535581006037317224051904484605958),(72,6641602579141110317219),(73,7859218298442515480729),(74,20937856214873769768975810266994442244),(75,990909029500002452),(77,1751949734949642263),(78,1878015339741216787),(81,117659959255191),(84,136901613830197),(101,584378126589245836465085604003),(102,954848893111279762),(103,954862087519248530),(105,1540300897387798553),(110,10256632915856673923090),(118,963870386017198226),(119,963870386419859607),(120,963870386419851410),(122,193132550251319538200571092998),(125,3136252770294392332313),(146,1008926177526521949),(160,5131994387723874507944742123413556),(163,102770500966292360578662429),(165,186922681638989),(166,2515273827054778924394453972156422),(168,11806208975238511067165),(183,927840490963058740),(187,12986944724889437282336),(189,963870386621178002),(201,12986944728737794744345),(207,10625756950164884652056),(211,557140121141952939102823506070),(215,864779649745649816),(216,1008894837821505688),(217,1008911880453079196),(218,1008911880453079192),(221,1342130966160039973),(222,1342104577746755623),(223,1878024136908111907),(239,94569275629730),(240,98967322140834),(241,98967590576290),(242,98967590600869),(245,1612349146650714147),(252,10846928735012546469922),(260,1035927981531660455),(261,1035927981531652258),(265,31133049917344037327937561),(270,2832537686050201964323873003097296572324872360),(294,1058459173606678686),(300,77380144857966262831554733),(304,11806208971939237896224),(306,11806407135271785529389),(322,68010268698602297355395227),(325,118478825850720236066701318),(326,12580972226334580736048),(327,128452426897000134244384806),(340,1062978719642673354),(342,10920765256401179451430),(346,11215908654132681343016),(347,11216124826914795126824),(358,864788446912544936),(359,1080961229026295973),(360,594281343638898662748470952072),(361,9372026976514685665375),(375,6936804533563641110676),(385,16644915327),(399,89464679944441726964629529),(404,869295345141883030),(405,633901772826652601057090658480),(408,136901614297225),(411,886430357797342332752749248615),(421,74961259993875254596665493),(441,37783101291024319775170601),(442,11363577187812761837597),(447,1711436584052072493),(448,96718677547953526690521113),(452,2515206976177037316018260806860804),(455,112163139592379),(465,72846303896839356083912840),(470,1135012671898730676),(471,14228742341),(483,14093884489945752018975),(485,14093884491595489140783),(486,94569476980901),(491,77378373727311667563667616),(503,1144019871287689398),(504,1153060607727730907),(521,5152301546758361939615233331830842),(537,1540282755446251587),(539,1914070528260866115),(545,195717969240100),(546,1531274456545730627),(551,11953868503918762827842),(556,414377900331573318),(557,112163609419970),(558,116561655931074),(559,116561924366530),(560,116561924391109),(562,118431225142237190671067079735411348652036),(569,12027736546106405347394),(575,13245334237814020562982),(576,1035945575462789314),(577,1035945575865450695),(578,1035945575865442498),(613,15033917536),(617,1053954476615459010),(619,18776927656597554358921924727409786884),(622,4685968447310448222249),(625,13577312605487772573765),(640,1657386792527847503),(644,77380144799410672119652512),(645,188022327468054),(659,8707921669664318021834),(665,12396644407632502292552),(666,12396716465226540220488),(675,1008921229322191048),(676,1080978823360118984),(677,1080987069898670284),(678,1080987069898653896),(684,3791258727433200855252494780795425303132422148),(693,3394583748519991353369),(699,1035945575865442501),(702,552186547448575603512116961416),(705,1139534415213011092),(708,968391031027835033),(709,9187564043775398912153),(710,23892697156),(742,1531273906789916740),(767,1135030266232520916),(769,1144046262788374758),(781,1540287703517159503),(784,314474552120465857517694918681),(790,9371959421970586910846),(792,10920765254751643549704),(793,66499000707580325109645475),(797,1144037465621479638),(799,1144020420909244541),(810,1157548814259364036),(831,23891640325),(839,1049465718180184227),(875,195720251088973),(876,195720250826797),(881,1008928924963709084),(882,2515296122368746694291070814126084),(890,138554573168874),(891,9777125665127778091014),(919,112161730027669),(920,11437553330685716389913),(921,9334926305739763105938),(927,1085497268340744399),(966,1616823056242884630),(982,14499708363665591451706),(1010,102768066622155797522522180),(1011,954869236425367636),(1030,14351864145614343290884),(1031,59379332710420),(1032,14499438098204019703812),(1033,1541621601013594069809542570573828),(1034,14647012050793696116740),(1035,14794631044877875544068),(1036,139101912670389),(1037,34156139193601260115107881),(1038,33249260383967549006995494),(1039,235851553103894),(1040,3547457),(1041,50583239688228),(1044,3252489),(1045,14315015698961427202052),(1046,14499483139698522718212),(1047,14610163604140780027908),(1048,15975263202939601338387),(1049,14942204997467551956996),(1050,1950081730946039843),(1051,14351918195407746891782),(1052,1582216129875072045039775274549252),(1053,14610172612439680614406),(1054,855787295844180133),(1055,1932084926770348099),(1056,1896056129751384131),(1057,1878041731241902147),(1058,3252503),(1061,3449113),(1063,3514649),(1064,3547417),(1065,2810137),(1068,815244452293714068),(1069,3514711),(1070,3252519),(1074,3449129),(1075,3481897),(1077,3547433),(1078,3186987),(1079,3219755),(1081,3416411),(1084,72846340934460285912662152),(1087,2531625),(1088,3449141),(1091,3547445),(1092,32644797438128138798669865),(1094,65289632134584929007206536),(1097,3547447),(1098,3383611),(1100,122608164495519),(1101,117269973957713831009583108),(1102,11363577188362450542617),(1104,188421),(1105,106663500726289),(1109,215509111078921),(1110,9445881505703953752254),(1111,1148557009375559900),(1112,3219787),(1113,77380587588830130597200053),(1114,981891382267494490),(1115,873800593164091450),(1116,873790697559441448),(1117,3219781),(1118,12064512921968861904900),(1121,3449161),(1122,3481929),(1123,4058747614811845632068),(1125,3187019),(1126,1035941175671111782),(1131,2892117),(1132,34155954870292205582065737),(1134,12618009845614806229017),(1136,96718234826097957221507104),(1138,197368646131782),(1140,927837191354384408),(1142,65893836438640557743071303),(1144,3187039),(1145,900826588974825544),(1150,3514721),(1151,1053948976305422442),(1153,3416421),(1154,3449189),(1155,486439342995439636),(1158,3023207),(1160,1896075923175432265),(1161,495452590168531014),(1164,3416427),(1167,12986944728738130665545),(1168,1144020968852832382),(1172,3023201),(1173,136352462291090),(1175,76473302905768810835624082),(1176,1135013769598091388),(1177,873798394140835894),(1178,927847088032825408),(1179,954869784503271508),(1180,963883581633183830),(1181,309517654397557389162696843296),(1182,9445746394416463519904),(1185,990912328102273181),(1187,9445872500154771710139),(1188,9335137974922652352688),(1194,84628386424216047893815318),(1195,1540300897656692758),(1196,1540284404982276166),(1197,465555464738499039330294502794114902655017),(1199,12618036870511374032969),(1200,70124486727690471777525896),(1201,31132238202054700417024041),(1203,382846104058011673),(1204,9445818463007429755055),(1205,1062978720179380399),(1207,1121528812863496361),(1209,84628017358724685541613588),(1211,139103993340097),(1213,103373488145576027773673492),(1215,7600842277073078861864),(1217,1144037462735388731),(1219,5192853998656006542512838547832984),(1221,8458074319052155222713139302891526),(1223,130857655943341),(1225,1058466322244468931),(1227,14020088505352482988085),(1229,8117526766917053014168),(1231,1148557009039925468),(1232,2776770847971051732626157993881245964991602840),(1233,1387144423317872681),(1234,581899828622128851009372848280),(1235,828761848514101396),(1236,959367887847751827),(1238,8781708647608557986005),(1239,11474437796240113967145),(1241,9298240007917838893258),(1243,923340188796805266),(1245,76171182144862936817508547),(1246,14631256189),(1248,9371630605862884007959),(1249,819747501359243321),(1250,1004420376862843026),(1252,1544765462204956694),(1253,3468379729814993813526),(1255,139650460000314),(1257,17047175293),(1259,1157557611157856458),(1261,76775054691294352141205650),(1263,1260143206203671173919431755035763291900133380),(1265,810737553594581141),(1267,792319407653467451461401509913),(1269,93696436957034982704324649),(1271,75264118557004377445662883),(1273,11363487116369903132708),(1275,11363757335096324431908),(1277,1153060607593291963),(1279,103372529658065001053429782),(1281,981897980142665818),(1283,113261375971486),(1285,113262516822174),(1287,116560715817044),(1289,102266259726501),(1291,102266125508775),(1293,1058468521871622306),(1295,1387144422915153961),(1336,886435798775245886824387584052),(1432,972894630655205529),(1433,1071986469458452675),(1434,1715904447135522836),(1435,14462598659850004201478),(1436,1582191371073917402547305542893572),(1437,2089281327771555914135819929124868),(1438,986402131136774339),(1439,986402131338100931),(1440,869299194237984922),(1441,1148538865957069002),(1442,1148547112361484495),(1443,139104127639708),(1444,34156213174254881401921609),(1445,1067457577909444781),(1446,1603392531307454500),(1447,3383607),(1448,12987079838376689066064),(1449,1724175665335251888982071854546948),(1450,1062978719374139562),(1451,1612350796187099174),(1452,186926976696405),(1453,8191340768108928786603),(1454,15033172059),(1455,15034171488),(1456,1071985916615409820),(1457,139103053766828),(1458,586854610503392973041473765539),(1459,1139541013624758459),(1460,2810197),(1461,1148547110146531482),(1462,11437445230550160171049),(1463,186923151433801),(1464,215420307399721715249061240852),(1465,3481959),(1466,1071985918763180234),(1467,1148557009241342140),(1468,140754468823221),(1469,3481957),(1470,869298094726176922),(1471,999920078253678739),(1472,8117553784117240520858),(1473,2941239),(1474,2089303614319446410256819423412228),(1475,7010609527555657932954),(1476,140754468577483),(1477,9445872498505571590349),(1478,13245014472893621649444),(1479,34156213151715989725290537),(1480,1067474072664383642),(1481,130305752391836),(1482,1071985917487964323),(1483,195718774595620),(1484,2089303612203088261587729672962052),(1485,1153060609002537121),(1486,3383655),(1487,569483248557709473859642834972),(1488,31132422646974139901181972),(1489,9371954918370892693679),(1490,28412966877251568434323481),(1491,1724930340168327193),(1492,1612476689999913039),(1493,3514697),(1494,614082943732197426372006027300),(1495,1148557009039884481),(1496,1139516820946329748),(1497,1062978719374237866),(1498,3383679),(1499,2924853),(1500,12544222869319833788441),(1501,3416405),(1502,628946084140262229470769823838),(1503,194070111248454),(1504,2793781),(1505,3394583746320766631961),(1506,2924885),(1507,1053948976305422463),(1508,3514709),(1509,139101912703165),(1510,75264524646595421894131848),(1511,1013431976647631002),(1512,2548021),(1513,131405465313438),(1514,22817710085),(1515,139104395894977),(1516,1058466323385409690),(1517,77380144799411770624311449),(1518,233653603721254),(1519,1139515171880214682),(1520,932357836096700611),(1521,195721459277860),(1522,76775645059171102991573206),(1523,9371950397727291392174),(1524,2629943),(1525,990910679573176521),(1526,68010047216050380687458440),(1527,3416373),(1528,19647332235249631598346276),(1529,72845197051658138817970329),(1530,70125113957525223174865049),(1531,1724931989905834016),(1532,2924841),(1533,1612358493171146790),(1534,108208232837444331050614822),(1535,1612358493171146822),(1536,13208440776058034905161),(1537,139104396091548),(1538,2916357),(1539,1878051627853062169),(1540,382846105064603668),(1541,1153060607593291957),(1542,986392784549527699),(1543,2941285),(1544,1139540462862295221),(1545,696325),(1546,9372067505057135509588),(1547,1616836251590639624),(1548,12987016787982039982112),(1549,869297544769216676),(1550,8154420255614765015204),(1551,1612349146651091017),(1552,4665409825786960047547858786992264),(1553,851281496790900884),(1554,3383639),(1555,3468402264857574424596),(1556,3449175),(1557,210562785665094),(1558,195720317935657),(1559,1153060608667246785),(1560,1481740908562669641),(1561,9445872513348911407290),(1562,8560262138234951237701),(1563,139104395944129),(1564,121510263562434),(1565,8154415753665008828565),(1566,1153060609002741948),(1567,486424497843773481),(1568,59379802611785),(1569,1139543212782231701),(1570,11363577191111565156377),(1571,1540287703718486089),(1572,1603350194404630601),(1573,1531274456545533977),(1574,495455339551440964),(1575,128656686538949),(1576,1603328201487458345),(1577,1603343596932210761),(1578,3394583746320766672921),(1579,11806208973589176557600),(1580,1531270607113986073),(1581,96717644530285399425548319),(1582,11437373174605322559519),(1583,1540278906014588953),(1584,10330469444392132485142),(1585,9187325324954648723604),(1586,195720653922372),(1587,2547993),(1588,11474127033020337799176),(1589,195720318197837),(1590,1612345296145539113),(1591,11437274092114985525270),(1592,93694961046369001632358425),(1593,959370086870974617),(1594,13208440772759499759657),(1595,4058770141606545268804),(1596,70125667485961969869537416),(1597,13577312604388260913200),(1598,4706088545755149233812123208401032),(1599,25569361956),(1600,25703579684),(1601,1148557009375559868),(1602,70730351788226115544768659),(1603,1153060607929049276),(1604,486421748863377449),(1605,1135020367473262716),(1606,12986944727639021772880),(1607,34155954870293305093693513),(1608,13577312605488510672937),(1609,1540282755446136857),(1610,9298023808193998979221),(1611,4543794602070552273357612181078166),(1612,128657827389637),(1613,1387139475112796180),(1614,1544788004811014176),(1615,29319919527919613718749209),(1616,195717633581097),(1617,2089046),(1618,9298167941526634266821),(1619,1058467972988494019),(1620,3468402264857574424644),(1621,3800452668132514504777),(1622,2810167),(1623,1612349146650828835),(1624,1148554259388391598),(1625,3136275288292529184809),(1626,3449191),(1627,4685968447312394436646),(1628,3449143),(1629,3137847),(1630,12987016787982040137801),(1631,1612349146650828841),(1632,131956429430987),(1633,11363577186163292930073),(1634,1121517267924459668),(1635,9298167940976408666268),(1636,76171182081805395611517137),(1637,113261375897751),(1638,131956026089584),(1639,15385557452095024963620),(1640,959370086870974611),(1641,1612350796187099206),(1642,9372022455321329320094),(1643,15975132595802635272200),(1644,628946084214071732560241180846),(1645,1616854396015837264),(1646,2892119),(1647,8781713157804047007941),(1648,1540314091997552710),(1649,195721459277892),(1650,9372067491317602959518),(1651,4169459615445604016169),(1652,23892369573),(1653,96718677692073663307112473),(1654,495452590168531017),(1655,3992298948324603526429094063671519691820548100),(1656,140754468831293),(1657,2793783),(1658,4685896380920317272089),(1659,99136086636484344456749124),(1660,3481969),(1661,102265051635863),(1662,34156102471267492534231062),(1663,12101573072443377524806),(1664,58337681405927365620793497),(1665,50583239729188),(1666,3449173),(1667,13577312604387119996969),(1668,131953878605933),(1669,127242910916704578211946521),(1670,414377899861647401),(1671,995398884091404445),(1672,77380661380308926557708457),(1673,119860995194939),(1674,119860996030548),(1675,128657491050555),(1676,11437274092114985426982),(1677,1067476271016558792),(1678,7822248249101095469202),(1679,923343489412317364),(1680,12988048112296238112800),(1681,139103322218668),(1682,139103053717676),(1683,13134590733973505613865),(1684,131957302050973),(1685,77379480572492335677833375),(1686,139654889898068),(1687,1071985916682657962),(1688,1058467972988494031),(1689,1540300898059345942),(1690,119860995547220),(1691,7969898771128894758983),(1692,65289410679062857581273238),(1693,1058450378654703779),(1694,1058467972988494029),(1695,6288121436927327965197215933440022),(1696,7822104082230603603991),(1697,9187383865151929393302),(1698,855787295844130979),(1699,8560262138230790037575),(1700,60755311598650549368701076),(1701,108208232837426736717086790),(1702,116560313409685),(1703,1153058407294771353),(1704,1139547610761666747),(1705,1058450378654703791),(1706,9445818464106941358256),(1707,255044061059611542253212057625),(1708,633898146602654643770208157857),(1709,1724939137335353417),(1710,123159329726664),(1711,1071986469458632909),(1712,8744810636617775857818),(1713,1058450378654703789),(1714,1153060608599883932),(1715,132507057873052),(1716,139653681938516),(1717,1139541563380416668),(1718,626472924255425522336682967227),(1719,77378373754336014710841499),(1720,8744815157811736830106),(1721,65289410679062857581273236),(1722,11437373172956055117849),(1723,96717644530288698296016921),(1724,71939757236704607144108230),(1725,1062978720179642575),(1726,9445818463007429746864),(1727,9445818460807802511536),(1728,1071986469458632911),(1729,1153060609002922172),(1730,131957099831405),(1731,8633891473697612832933),(1732,1121502422638174372),(1733,13208377722364716834889),(1734,990912328102305951),(1735,1004404981955256466),(1736,864791192536604731),(1737,1035950524204638402),(1738,1004420376862851223),(1739,122609439637699),(1740,16913350842),(1741,9298167940976408625325),(1742,1085498367852232860),(1743,8892402629444485013660),(1744,131403384914083),(1745,1008928922883293336),(1746,9371954915616207380573),(1747,12617996332615760011289),(1748,959372835851509917),(1749,1053948976305422461),(1750,72846562344929316084162736),(1751,2292152470062705267505270049783812),(1752,1071985916682657955),(1753,8560293671679284551816),(1754,8781713157803979694253),(1755,1144037465285902431),(1756,14631256191),(1757,1914090321684652073),(1758,186923486978125),(1759,139654083879024),(1760,1153060606586699971),(1761,1153060608600146113),(1762,139652607492155),(1763,17047437371),(1764,34155954726159423440871465),(1765,1153060608600088769),(1766,193520556818449),(1767,13624737989),(1768,973055027054585144357029019652),(1769,103372012833922886163685401),(1770,11437445230550093045801),(1771,9445854489604351598745),(1772,34155954870293305429254217),(1773,34155733495852522185236550),(1774,3579078225700204445769),(1775,8855491107651666583633),(1776,1607815856853909524),(1777,96718234970215894479085593),(1778,15385557452095024963625),(1779,8191340768108593004690),(1780,1400655222199984169),(1781,118780540864369113610452996),(1782,1657386792662081613),(1783,7084410014100092207255),(1784,15347943297296510533668),(1785,11363577191111296720925),(1786,96717644530288698296041503),(1787,96717644530287048760139807),(1788,1071986469458256035),(1789,1445688469493293076),(1790,75263786578667493039292573),(1791,188180185631259202587132502020),(1792,841874489467606076042213236790),(1793,8486367034861421453376),(1794,4685909891719199383577),(1795,1333096279584350225),(1796,3394583748519991353364),(1797,9371810780636921716795),(1798,29319587364915352709799961),(1799,1153060608600137921),(1800,819747495520706613),(1801,8052849504285466541877236003528728),(1802,12618036865012607672345),(1803,139654687866966),(1804,31057991495132781406228438453275766704082016845828),(1805,31060344489174630292875169702933444581400336531460),(1806,139654889177147),(1807,139653009899579),(1808,140754467659837),(1809,8855473082259450224692),(1810,14124629654013445671652665942165471236),(1811,139650056806452),(1812,1531274456545533971),(1813,11363577188362316185619),(1814,1117005968963780754),(1815,32154284995056160575826414059606857065925531795460),(1816,1116998264529788969),(1817,66498779238544706291056787),(1818,99141657449598618031161368),(1819,837761893560393765),(1820,98966449619093),(1821,10920724722354997215240),(1822,1585320401457225760),(1823,120960977551519),(1824,96717644530288698228908057),(1825,1531274456545533981),(1826,1531277205324603421),(1827,128106796474565),(1828,1657386792661819437),(1829,77682819034727140338393290),(1830,112162871140533),(1831,16710942774),(1832,2810185),(1833,990912328303681690),(1834,1139531116745236628),(1835,990910129816936596),(1836,990910129817329860),(1837,633897843965326329546490314912),(1838,1540282755446284355),(1839,1585320401323032607),(1840,17047683131),(1841,3210093796932524212246),(1842,9777116656828877504516),(1843,77380587521267891393192096),(1844,75264524574546076341141640),(1845,202317723713553),(1846,53173055019998260636781322765676822569),(1847,1139534415280119956),(1848,1540300897388191817),(1849,1013430327178862740),(1850,8744621485983115149468),(1851,128654941069364),(1852,11363487116369768685587),(1853,1396146674501804054),(1854,8265069193209423577184),(1855,15033172026),(1856,15033409632),(1857,633893310309008307953239031960),(1858,7890624882221308542132586534797318),(1859,3023205),(1860,13171484235866900537385),(1861,9445872513348911407301),(1862,104466155413658),(1863,25569361988),(1864,9445872493556225515707),(1865,139653681234011),(1866,188573156950054),(1867,851282594758877330),(1868,76169411041232688092774554),(1869,18740564065547416613601300),(1870,463918595072901142),(1871,1067456478330593434),(1872,138554371817629),(1873,959370087072440473),(1874,1121513417821560985),(1875,195720317935661),(1876,120960977592474),(1877,28413151353713248679927833),(1878,70729097265496320885670042),(1879,4058770141606545367113),(1880,38387564200831634094071849),(1881,1535780805556273184),(1882,29319919527918514207105049),(1883,1058450378587496602),(1884,554662426678488025538321612936),(1885,3136252773043372728345),(1886,75264229467180991491211424),(1887,64382716206256697879199880),(1888,3984802995485806985236),(1889,89464679908407982143356964),(1890,9372081003215661056146),(1891,11363487114170745593876),(1892,11437553318590484504614),(1893,981891382267494525),(1894,1135026965885239442),(1895,1071986469458370735),(1896,151103483226555375015700246368043690672132),(1897,121510263578821),(1898,106389641527147773230243913),(1899,2256065416017525220485614090073118354050607751473861279748),(1900,1720506457818644542),(1901,1139516821349032106),(1902,1148557006153932970),(1903,999920078253678751),(1904,1148538865957027999),(1905,1860017436120891414),(1906,8154442768665032343698),(1907,1540282755446136863),(1908,1612349146651091023),(1909,633900564638729786918658711745),(1910,12175256455500821782597),(1911,1008927823371681944),(1912,27985281092),(1913,28137028754992854021715447471507095321112356192260),(1914,1139531116543770772),(1915,77378373754336014173970581),(1916,65592084932391524614971538),(1917,9187564034978299257016),(1918,96725429056287803458363437),(1919,1148521271623278762),(1920,13577312605487772540976),(1921,111225344864155832655814697),(1922,130305551278274),(1923,28253388836),(1924,8597178153177540239554),(1925,767592345487157418819263586345),(1926,851279295821291666),(1927,12986944728738130567197),(1928,106390158108042179646234701),(1929,11437274093764252966950),(1930,29319919527918514207105053),(1931,8043739782374401204373),(1932,76473450484245892672528553),(1933,927841590474686518),(1934,77380144799411771899814089),(1935,1153060608600146101),(1936,1153060609002799291),(1937,1153060608666984621),(1938,139104395993275),(1939,981873240057274514),(1940,130306960498860),(1941,66499000622006432550854804),(1942,136901614280841),(1943,995407680587128986),(1944,1067465274222354596),(1945,1139540462862434497),(1946,918837140670292132),(1947,1062978718233223331),(1948,954870333856481429),(1949,1139515171880214698),(1950,1117015867520688213),(1951,71939794188745597435625671),(1952,574473699433001613256558190728),(1953,990910679572979865),(1954,981897980142665855),(1955,534854781291855223646099546248),(1956,1153060609002922204),(1957,2924887),(1958,486421748796268585),(1959,9187451432341821792308),(1960,4169459615997507575881),(1961,990912328102273171),(1962,11363757335096391540756),(1963,986391685037899923),(1964,7890743734137888493133911598088196),(1965,6490997537323502481006968720310328),(1966,1148557008301629628),(1967,1148557009375428795),(1968,15237402452140289875993),(1969,139654889635892),(1970,4685954936511566110761),(1971,586854611093760847591421329563),(1972,855786745148817573),(1973,70126220762172394527023240),(1974,5192893617573557357036902855041192),(1975,9371954898027645567028),(1976,75263602169766953224446100),(1977,860274950338150547),(1978,77380144857966262831407277),(1979,614085967338297850455674658953),(1980,77379554490087314971697305),(1981,8080592741425252483229),(1982,120960977461407),(1983,139650057068596),(1984,139653681676340),(1985,8670983144969795371167),(1986,13245334258707493216329),(1987,1139547610694770881),(1988,9445872505652464279733),(1989,139654890127472),(1990,1148547663123792063),(1991,927843789497942074),(1992,12483280954),(1993,626469297404112141561766363294),(1994,17047716058),(1995,8707921659766498492578),(1996,17047683290),(1997,139652607492221),(1998,139654889947262),(1999,1144020968852832381),(2000,1144052856837652626),(2001,14093884489946221781047),(2002,986405430141468826),(2003,123709890928812),(2004,8302025742198999892116),(2005,954871434978828435),(2006,9372026958915654115383),(2007,7971749568271295158981466295238660),(2008,1067456477927940244),(2009,9445872488607349317780),(2010,103915929772194),(2011,121510733455532),(2012,990909029500002451),(2013,1085498917607686291),(2014,855787295844180131),(2015,1139532216055341243),(2016,139652338770006),(2017,1139522868595875996),(2018,139101912670395),(2019,65893504672012992762839186),(2020,65289669010057028514939032),(2021,1139543212782231733),(2022,1153060609002799285),(2023,1121499673456353443),(2024,1139547610694721729),(2025,29231292870764793461557929665670218224916441907204),(2026,1153060608667197621),(2027,1153060609002741941),(2028,14631256171),(2029,1139539911093215405),(2030,8670969634721742938284),(2031,112163139592373),(2032,633900563900765432433706762409),(2033,8191327264457946112150),(2034,1013427025690697876),(2035,193140408490553001469529890822),(2036,7600954881358488158366),(2037,633898146676441610717519790248),(2038,1144045711958466686),(2039,1144027566728003710),(2040,96718677547956825762471968),(2041,77380144857966262831538351),(2042,869298094726373530),(2043,1071986469458632899),(2044,58337459986447837458366600),(2045,7010591510958125162646),(2046,1148557009375371445),(2047,70125519893996081396629640),(2048,14314961658515886014504),(2049,6653085965131176729224162281332806),(2050,1967581918086851471303006681636868),(2051,995403832497774773),(2052,8560212598639050645640),(2053,8892402629445357707420),(2054,1053963273782206618),(2055,1153060609002479789),(2056,9371810785588482990238),(2057,102815747006615),(2058,72846562340426815028764842),(2059,8892402629446632571036),(2060,1135020367473262719),(2061,1144052857643057310),(2062,1144027566728003709),(2063,421967250374600801396880600072947041959940),(2064,986391134141128853),(2065,1139522868595876012),(2066,16913465451),(2067,16913465578),(2068,125737435788852380123512885),(2069,1139540462862434491),(2070,16644915325),(2071,107900798801651214345117721),(2072,16913350783),(2073,17047716074),(2074,64080005230591513344573586),(2075,17047716088),(2076,628950013665729859171968057531),(2077,17047683179),(2078,17047683306),(2079,9298276035613131497635),(2080,71333744647247422305935524),(2081,1117015867252531295),(2082,77077913344508114606162128),(2083,8855473093253559672903),(2084,4868357730335843371835618782863444),(2085,4685954936513512529990),(2086,5152356033651507408396471498244220),(2087,628943059907026603956870455354),(2088,9372081019710214209631),(2089,38387453520383135225143337),(2090,623991299749885082857206480954),(2091,4868332960049303093139618782683198),(2092,1121499673456353444),(2093,628949711139100025439022399688),(2094,534854176828936405283429826696),(2095,77077507286426321207722147),(2096,8597173647378151415956),(2097,129758144225455),(2098,9372081019708335620264),(2099,837756402512601234),(2100,139654889685119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f02835cf372065 0x18942df880906b2 0x2a3c67a8a3aa0db 0x46c5968abd15e6) (w 0x884353906d01e2 0x304406781c703ca 0x282c303801520d6 0xf7c1f283d10496)) (q (w 0x2c9a110c18b0022 0x2c866c28b210d9e 0x1aa48198c110121 0x282c12583e50442) (w 0x12942dc818b0022 0x1940338f370942 0x6422f83af08ba 0x71a048c6330196))) (q (q (w 0x18ce14f82218496 0x419c032906108b5 0x6400a900d0276 0x246831807f0122) (w 0x4267ec0d519f9 0x2460658f7d0122 0x36161ac87c32065 0x3df400883e5201a)) (q (w 0x3222048c0910196 0x418c048506d86fa 0x2460658f7d0022 0x32e24e84ef08c1) (w 0x1eea833c0a120cd 0x1ea4591506f8fa6 0x1e8455150719556 0x41c483ac7a520e7)))) (q (q (q (w 0x36642dc906f20e3 0x103c33a506f875e 0x3c4db845ea0ef 0x2af24dbc5bf0026) (w 0x16fa83cca8f061a 0x41bc1d783e51b0a 0x41ee0f88b569b0b 0x1aa400d897f119a)) (q (w 0x2e7471686a30d3e 0x23fc36a86791202 0x4c0078c8b08ba 0x11041f18b431e36) (w 0x24481983af1b1a 0x9ea36acd8520de 0xd643e141e183c2 0x41bc1d786d50b7e))) (q (q (w 0x127427785468dab 0x41be19d82e89b0b 0x2c6a40dc37d1035 0x1e7c595507d98ee) (w 0x2982840caa720ff 0x1f4c8384e379c6e 0x39542508dcf0b72 0x366480687bb20ce)) (q (w 0x1f236ac6d51efa 0x322a841cc4f0876 0xf945a180131b56 0xd643e18f7d2066) (w 0x24480681392106 0x1e8455c46d58daa 0x36ae6d58930a10b 0x2b745168cfd15c1))))) (q (q (q (q (w 0x2b7c56b8a811586 0x421e3d28a9a99fb 0x3c2e5418f0b1499 0x2cba844ce61154d) (w 0x3342845cb230f36 0x14647a9508d9fbe 0x420c2dc508f801e 0x2f1c490508396fe)) (q (w 0x424e15186c2a123 0x16e24dbc3af136d 0x363484989b71436 0x2eb453a49b7875e) (w 0x2aac3cf8b2e975b 0x2caa84bd069212b 0x1ffc83b50998f32 0x426e83186d4a0ef))) (q (q (w 0x16ec6e7906720c1 0x337c361509d8b72 0x3e3c3cf8c8a99bf 0x1b547be8b45213f) (w 0x18c7cb50a1a136 0x428e6e785bf0276 0x428485184531d89 0x24436a89b71efa)) (q (w 0x419c8308cde9d8b 0x3b140078ea90a42 0x1b544db8f7d213a 0xfca66fd09b0122) (w 0x1eec84e84110fa6 0x3df484d8cdf0f86 0x104636a8091136e 0x16fa4dbcd31001d)))) (q (q (q (w 0x1b541d786c906ba 0x1f543624cdf8822 0x1b542088fdd0492 0xd643e18c8b1f3e) (w 0x2dfc2dd807b00fa 0x104436a8091194e 0x104c5944d319efa 0x39b27cfc7991d8b)) (q (w 0x5bc4858f431042 0x22e436d80870cf2 0x24ac35186a90036 0x228c73e83b51916) (w 0x128446687bb005e 0x2ccc3618dcf0eea 0x18dc3148f1b126a 0xf8c1ea87d30fb2))) (q (q (w 0xd4436a80910882 0x1044698909b211e 0x3fb2017ccdf1efa 0x373c36185212032) (w 0x114c7d040879efa 0x423c36a8091010e 0x3df42088d312136 0x1a2017c02f19be)) (q (w 0xe641cd83591ca6 0xbe208802f0f86 0x4ea043ce4d05d9 0x10460ac80918306) (w 0x24245e4855315c5 0x17043eb90708dab 0xebc61c80170822 0x313c2e047d3805e)))))) (q (q (q (q (q (w 0x1702451c0810306 0x17a46cc44118822 0x17023e9c02f0fa6 0x96245cc58119f6) (w 0xa8c7f942598ffa 0x34c67ef82e899bf 0x373c2f5855b1171 0xfda45cc4f508c2)) (q (w 0x1dfc2c0818720c6 0x13d472388b90942 0xfda45cc7d3005e 0x62c2d890930efe) (w 0x1ddc3e9802f1172 0x170400b80909173 0x11846e7845b0bd6 0x1e7c553409189ea))) (q (q (w 0x30e400b84109ca7 0x35e484f4411875e 0x39b4394909e9cdb 0xfa61f583e91cdb) (w 0xfb46f780a500f1 0x37e47c690630b6a 0x17a41f48fb70faa 0xf741ed8e6c87d3)) (q (w 0x127427a8e4707d2 0x104422985e90abe 0x24601787d30122 0xfa61238bb30021) (w 0x425a1f5c9cf1551 0xbc20880910bd2 0x6450d80128123 0x18dc84f43ed9872)))) (q (q (q (w 0x4192208c5e90316 0xbf4180908d045a 0x1b1c0528a1304ce 0xfdc1f989db0a42) (w 0x116c25284110c86 0x177c2d988b909ea 0x3edc1f485e90abe 0x16c4849818b07da)) (q (w 0xbf63e9802f0122 0x2ccc1f6c5210025 0x62c2d8909305fa 0x24601787d30122) (w 0x1ea17ec7ed1ef1 0x29c453943f3838e 0x1f4e19182ea8823 0x1f560b1816505d9))) (q (q (w 0xbb417383250199 0x22e63d28ae6864b 0x17940344a719532 0x2b0475a8a3e9767) (w 0x37be5888ae714f2 0x3c22736c9831555 0x148439a4f098ab6 0x355a7bcc5b10d86)) (q (w 0x2a6c51381f10c26 0x2aac5308a971542 0x355e54f8a7b148a 0x1cd27c6c07d0e69) (w 0x92436286c9099a 0x30e40174ff3a0c6 0x1ca4007892aa0c3 0x409c12483e90d8a))))) (q (q (q (q (w 0x35e2846c3e707ca 0x42326bcc6370e52 0x41840488fb70bd2 0x35d451e508d805e) (w 0x424e57a8a771522 0xfd40c3818b0b01 0x3eec495509b8efe 0x409c12483e90d8a)) (q (w 0x337c84d878107c2 0x177c7848091100a 0x42348308fb70bd2 0x116c34d849d1c8e) (w 0x782402c02f09ea 0x78681e824907d2 0x337e1b381391255 0x784043826903b6))) (q (q (w 0xf441e9838d0592 0x157c04884f5100a 0xbc830908d1f6e 0x92434686c483c3) (w 0x17a40f086ad2066 0x2448308fb7211a 0x62c45141e1805e 0x228e353845a900b)) (q (w 0x338e5948ce3165d 0x17a47db8ff32065 0x228c048845b0d42 0x418484684f503c2) (w 0x1c8429141e1805e 0xf941f380130c6e 0x2ccc38d80129e13 0x3c240c5903320c6)))) (q (q (q (w 0x78421d84390196 0x148c00950618122 0xd745aa9032a11b 0x32c78490610b82) (w 0x2440f0843b0872 0x2a3c7b28abca0c3 0x2cb458f8a59162e 0x3ad451d4f6587be)) (q (w 0x2b8c55e8b0d14ea 0x47430380cd05d2 0x1d3417f83050a46 0xf840d980130f7a) (w 0x3c247b283f5002e 0x170c4028c370732 0x32c0f084390876 0x1a9c34d84a50942))) (q (q (w 0x17bc2f184f508c2 0x4184048802f16c6 0x3d9612486c885ff 0xbc8308b6305fe) (w 0xbfe0f0843b0122 0x88c0ee81171759 0xd741ac827b0392 0x144c3ba85c10d62)) (q (w 0x4c0d980f10eba 0xf8c1ea87771e12 0x40cc00b83b507ca 0x156c7db8453100a) (w 0x10e42ef85eb0abe 0x110404881e10876 0x3d9401782ff0bd2 0x24401782ff1f6e))))))) (q (q (q (q (q (q (w 0x148a111c1e10876 0xf9400986370e5a 0x2c7c6328b2485ff 0x170c220872d8daa) (w 0x31960178223175b 0xd742e0818b07d9 0x10ec36490631666 0x1aac17f903286bb)) (q (w 0x177c2f484530a9a 0xbc27a822318ca 0xd7440284390876 0x3ab20f0c09103c2) (w 0x1a8c22d422387be 0x39343c582e885ff 0x1e6c4cb8ab887db 0xf5482a8e8f1cee))) (q (q (w 0x2c841f6903307c6 0x157c2f486a90d3e 0x170c220845f08b6 0x78417f809106a2) (w 0x23a21f1c02f09ea 0x3afc36d8679205e 0x322c49a897f0036 0xfa40078e7d1996)) (q (w 0xf541f38d790366 0x1a7c7f983b507ca 0x3edc252849d0d52 0x177c2f5855f0bd2) (w 0x1104723845f08b6 0x13d40f082ff0122 0x40ca1f1c3e3005e 0x1e0c3de43e996c6)))) (q (q (q (w 0x189c29143ed8732 0xfa41f690328a9b 0xd740f0802f0eda 0xba2017c09107c6) (w 0x1db481940918672 0x2c543878b1c83c3 0x1c143818b1286bb 0x204627435d86ba)) (q (w 0x30e21f1c5b9213a 0x3c09d43e98bbe 0x31961618766900b 0x22bc6bcc5e91871) (w 0x74c53b4e779b32 0x116c27a85b89d1f 0x5ec08d4ead9b9e 0x2a9a0bdc11f1352))) (q (q (w 0xf8c1d749a98f4a 0x11bc2b743e38b72 0x40be0c290669e13 0x41c2830c3c91501) (w 0x311c5694e779cee 0x2a8284dcaf51632 0x428654b8a9b188e 0x1e2851d06705d9)) (q (w 0x1cbc05090a59bf2 0x38b2853c5bb213a 0x1c5c3614e2d801e 0x16fa854cdcf0d62) (w 0x3c6a855c5b9205e 0x429403450ad89ba 0x1b22852c12b026a 0x93436250af848e))))) (q (q (q (q (w 0x42ce1d786c2a163 0x42d654a83c314f5 0xeac85bc26b1ad5 0x395440c81612173) (w 0x1f0c3a690b308ae 0x42046bc8f49186e 0x42ce73b90a90942 0x38fc6c78fbb0d85)) (q (w 0x1942748ead0b7e 0x35e485988a30d4e 0x42451ce772102 0xbb273bc62b0c4e) (w 0x41e453a4fbb84d6 0x42ee3cc8abea167 0x3e5a85ec1dd05cd 0x19c3648e3f049a))) (q (q (w 0x35ec61c845f075e 0x43066fc8068a17f 0x1b12861c13500f1 0x1ec2862c72b0486) (w 0xd040d94d099a12 0x71a75fcebf0236 0x316451e50c783ae 0x3e5a864cae514ee)) (q (w 0x19c2df8d8f002a 0x30e422f83af00ca 0x4336858807aa197 0x2a82867c72b1b69) (w 0x1e9455250d18f4a 0x4356868870521a7 0xebc33681792139 0x16e42dd84a1093a)))) (q (q (q (w 0x435e1f486291d5a 0x4366361829d0d91 0x436e3d287991551 0x2cb286ec7a9163d) (w 0x1f343dd5075a0ea 0x43865d28a3aa1bf 0x35e41f190df20e1 0x1dd432143e3a102)) (q (w 0x42fc84e90df8ef6 0xf8c8408d791af6 0xebc86585b8a17f 0x27c01d50cb9af2) (w 0x3ccc3e68808813f 0x432c22b87bb213a 0x35e445190bf0d56 0x28fa1f1c3e32102))) (q (q (w 0x4222799ca931926 0x2e621f1c3e321ae 0x432e0fb90bf81b2 0x2d3c343868518de) (w 0xb6c441887d16e6 0x2c5c5798a8f157a 0xcbc4ca8a15154e 0x50408e81b70616)) (q (w 0x4d471c86ff00f2 0x429c35681790302 0x18e43ba87770b76 0x2f2c40c81691146) (w 0x131c3e1836b094a 0x39540538081189e 0x38fc1d78dcf0942 0x5068408d7907c6)))))) (q (q (q (q (q (w 0x202431582850b75 0x128424e87bb0282 0x131c6e787c31796 0xf8c0408e3f189e) (w 0x5068408d791146 0x2812142d0dd154d 0x58477b43e39b9a 0x2b5c6238ac29147)) (q (w 0x311c5444ef795ba 0x55c6b750a794fe 0x4bc86280689adf 0x1c6485250d7801e) (w 0x3b842dd84e9189e 0x1a2770c6390102 0x238452950e38256 0x97c3a048e1956e))) (q (q (w 0x324c51b425f8e8a 0x324c51a50e595de 0x18dc62750e795da 0x1cd2874c5bb0b7e) (w 0xfce3628bd307e6 0x43ae26686270b71 0xb9a876cbe50b71 0x380c55d50ef8646)) (q (w 0xaa626682a89c07 0x9ea126c24d07e5 0x133429343f38576 0x43c606285648a4f) (w 0x2cb2879c1810b79 0x62487950f5a086 0x382e7058aaaa1e7 0x43de7ef833505cd)))) (q (q (q (w 0x10ba87cc5971e85 0x18942dc475d8eba 0x2c3c67b8ad2a1f7 0x43f658c8af5164e) (w 0x33268cc1f11a31 0x43fe17682e7067e 0x2a4a880c76d0281 0x2ca452e8ac106e6)) (q (w 0x33621b9caab1636 0x419a66cd0d90a4e 0x42ac8068c4f0102 0x44163c582eaa207) (w 0x29745608dc91525 0x441e5558b1b1652 0x2cba880d101212d 0x9d4174437386e6))) (q (q (w 0x1372884c78b220a 0x2afc548910b8e0a 0x443658c8b2714b6 0x2e8a887d0ab0ac9) (w 0x260c6ab4ba38106 0x44463c187ba9aaf 0x5060a091011af2 0x440636190d90e69)) (q (w 0x4112889cf3700fa 0x88400850458c52 0x445631485b88443 0x445e09b862b0b79) (w 0x24aa88cd06b1f41 0x30441d78f53207e 0xa4c3b3503f8282 0x446e00882211b42))))) (q (q (q (q (w 0x92c88ec68d0549 0x446288fc011040e 0x40fc7a98c110eda 0xb9a81fc141075e) (w 0x16e2088c2ed0222 0x30e481f45798af2 0x3e843149082a07f 0x1a41b08249048a)) (q (w 0x32435584571c9a 0x92481951198182 0x4114726806906c2 0x4464064849d08ae) (w 0xb8c11650458aca 0x92c0fd82c106c2 0x24ac890c1d90022 0x1247568e3f0c4e))) (q (q (w 0x44648228dcf0d62 0x41162b280c11e86 0x23fc84186292075 0x1a41b08249048a) (w 0x30406484571c9a 0x7fc110503b8aca 0x18a43138fa103b2 0x373c3598ead1c7e)) (q (w 0x41142b280c12076 0xbc0a0903f1822 0x1d6c1618e82a077 0x24ac313911f0022) (w 0x116c7568e3f09de 0x411481d869b1b9e 0x3d0c0a08c11005e 0x40fc2b280c10192)))) (q (q (q (w 0x39347de80688eb7 0x411622b903b9256 0x2d0c81951198d56 0x38fc88c91211e6e) (w 0x13a422b80490d62 0x159406480c12076 0x40fc0178c111e86 0x1594060892b0282)) (q (w 0x1dd4819503ba07e 0x437a88fcf372233 0x373c71f911f00fa 0x40ec06090451d5a) (w 0x1d6c01781411822 0x1d6e81f85650192 0x304488a906b1255 0x1d6c2508dcf1ea6))) (q (q (w 0x3cdc495503b8282 0x16ac31a9032a08b 0x24aa86fc6b110b2 0x1ac482290df03b2) (w 0x1dd42bc8642a08b 0x1d286fce3f1af6 0x87435951158716 0x8740ec8858843b)) (q (w 0x1a343218083222a 0x30442bc87750b56 0x411486f8dab1c7e 0x3d4c03384ef2076) (w 0x15746e7845b1d5a 0x304481f875b0942 0x3ef47d0421d8282 0x157622b8e4d00d2)))))))) (q (q (q (q (q (q (q (w 0x373c7d08c1120d5 0x1db40a08c110aba 0x39cc06080c9005e 0x15e681f821d0b2a) (w 0x304064876d0ab9 0x373c3b6906a8abb 0x304401785650aba 0x276c10e8141207e)) (q (w 0x1574756876d0ee2 0x50410e8c11005e 0x40fc2b280c10af2 0x21a10ec21d0f12) (w 0x3edc2aece4d107a 0x40fc10e84f50abe 0xda210ec141005e 0x429c541457984a2))) (q (q (w 0x20f67d68a8c8eb7 0xa9242cce8f14b5 0x84c51f421b8436 0x2b5457b8a931582) (w 0x2a4a6d5cb1b14ba 0x276452e8a79029a 0x9140e34e8f943a 0x88410380109f5b)) (q (w 0x88681c9026840f 0x1dd484882070c4e 0x3d4c71f85b903ca 0x11741d780670d42) (w 0x3ef60a0821d08be 0x9141b083992065 0x4c4359845700d2 0x87c88e503ba01a)))) (q (q (q (w 0x189c00882070496 0x1a84756822103fe 0x4e43ba90912076 0xbc7de900d026e) (w 0xd6c34742218282 0x79449591190f86 0x116c8068f5300ce 0x88434d869d1b9e)) (q (w 0x3e820f2c141043a 0x2dfc49542219ea6 0x15940b083628d1f 0xebc2db824900d2) (w 0x1a3411086c509d2 0xbc35984a10d1e 0x1a3e0f287750282 0x1a3c3508dcf0441))) (q (q (w 0x1f0a347c7750282 0x5047ee86b38732 0xe6c27480689f7b 0x1a343e18fdb0d86) (w 0x7940a0802f0d1e 0x1a6c34e90a88d1b 0x1a7609b83688d1f 0x1a3c34682510022)) (q (w 0xbc0f28d7b12d6 0xf0c55c41e58282 0x4c4034468d9516 0x1a3e2dc85bb09d2) (w 0x313c122808320bd 0x446a4b5c5b90d1e 0x18dc31487cd1b0a 0x25ae0a08ee112d6))))) (q (q (q (q (w 0x32646bdcf531255 0x409a770c1412106 0x1a3c12283610732 0x2a3c8708af2a077) (w 0x28c53a811715c6 0x6cc22b80cf0ef2 0x409c1cc8edd00d2 0x44125836106d6)) (q (w 0x40ec30386370c52 0x1aac25084a50eee 0x540f2821d005e 0x43a409881371dc2) (w 0x3da44b54edd8282 0x504017868f048a 0x1c8c3f58c6492d7 0x814816905498cb))) (q (q (w 0x31941d982bd054a 0x32c4391824b06c2 0x43a409883510882 0x1ac424e896b115e) (w 0x3b840f2821d005e 0xa920f2cedd0282 0x1c8c12581fb0582 0x1a9c6e78b430022)) (q (w 0x43a409b8edd03ca 0x40f47708141005e 0x8160fd82a483cb 0x24ac6d88da10021) (w 0xbc1b08b7f04ea 0x16ec09b85b9099a 0x7940a08fdd0492 0x4e45b5908e854b)))) (q (q (q (w 0x624052449d8c72 0x16fc1ad86c892d7 0x3b762db836298cb 0x5847d0896b211d) (w 0xda4124824f00d2 0x25ae63285b70af2 0x24aa770cedd0441 0x16dc2bc4f69893a)) (q (w 0x3b74152503b9e6e 0x40ec6bd802f0282 0xbc0a081e5054a 0x40ec7b4896a9af7) (w 0x35ec63284e91f8a 0x7940a0802f054a 0x50469d8ee083cb 0xa960f2876d005e))) (q (q (w 0x1f0c1528d631fb9 0x3a62152c141005e 0xe3c250856502c2 0x13a42db83af1b9e) (w 0x8840178141043a 0x1db401781412076 0x79488882a503ca 0x3e84103824c843b)) (q (w 0x13a417f84cd0282 0x3ef409b82750eda 0x2dfc2dc85bb1fba 0x7940a082a5043a) (w 0x2e9451b4207a066 0x81a10eca8b15de 0x307a103c1e50eda 0x444410342219f0a)))))) (q (q (q (q (q (w 0x436400941e583ca 0x9ea103ce3f0a4e 0x2af210dc2410436 0xfca126ca8f0786) (w 0x409a152c38d0482 0xfce0f2843b040e 0x79421d82072079 0x1f0c22a8fc292d7)) (q (w 0x299c0e98a4a88ab 0x1f043e8821a9ac7 0x114403483990572 0x1dd47af86ab0d5a) (w 0xbc4b586370026 0x16fc09883f31c7e 0x36621f9c1e50876 0x79421d83f3040e))) (q (q (w 0x38fc74b87c292d7 0x5c1f9896b0b7e 0x428a1f9c1e50876 0xfcc2dc496b9d2e) (w 0x40ca1f9c1e50876 0x81c0f04d7ba1b2 0x7861f981e50876 0x10a20f2cd6f1b1d)) (q (w 0x4432148c3610522 0xce41484d6f8f32 0x2e9451c4d8f8716 0x3a5e5708af1151a) (w 0x3b76313862b0025 0x782770c0cd134d 0x5020f0c3f32222 0x13d401785b31e5e)))) (q (q (q (w 0x16cc79743f383c2 0x9245b190369ed3 0x275c3de4fbd8c72 0x40ee7b088d49f87) (w 0x4c31c8fbd2111 0x16c45aa82a921b2 0x3cba7dec3f303c2 0x7842d984f5005e)) (q (w 0x3ef40f085e91b32 0x41167de9026a07f 0x41c2835c14d151d 0x1c8c7ba50839d1a) (w 0x18e43ef8d850026 0x178c5b183f30c6e 0x420a1f9c1e1208a 0x2d8c7de85b3005e))) (q (q (w 0xfce1f981e1208a 0x2cda5c3c399170d 0x3ef45d64d85832a 0xfce0f0903f07e6) (w 0x924134910520c9 0x157c35282ff16aa 0x11842ef85e91f6e 0x7841f984f50d46)) (q (w 0x1a8c23085e92066 0x1db40f083f309ea 0x3a340a042ff87e6 0xfa46bd8edc975b) (w 0x5026bdc1e10b62 0x16c459986c70492 0xbc5d64f7583c2 0x416a5d6c1e10b66))))) (q (q (q (q (w 0x114c17f8be51eea 0x35ec0f08fb7175a 0x40ca5d6c3f30ede 0x2eb4230869f1ef2) (w 0x78427a8d7b1746 0x30ba5d6c2ff07e6 0x3de48414c2f8fe6 0x17a45d184610d3e)) (q (w 0xbc5d68b630bc6 0xfcc0f085b309ea 0xbfe1f9876d05fe 0x34621b2c38f06c9) (w 0x2a4c555907b1706 0x2c6c52e8b231582 0xfcc3b882fe8d3f 0xfce13586c885ff))) (q (q (w 0x3a325d6c6a308c1 0x3edc3648d7b8b6a 0x409c7bacfb70492 0x7842f4802f0282) (w 0x40fe7b290969f7b 0x3edc7de90330876 0x1602822c1e10bd2 0x423282dc03f0076)) (q (w 0x3d9481950658482 0x42360fd90c6a107 0x409a7bacf752065 0x3cbc2da90a39eca) (w 0x148a853cfb70282 0x1c8639087db0eb2 0x10ec7db85e92145 0x2cca851c1e11f7a)))) (q (q (q (w 0x3ef48518d990e32 0x2cce82281e10bd2 0x2ccc3558453214d 0x7842f484f5005e) (w 0x17a481f8fb69667 0x2ccc3518dcf03c2 0x3ef60f085e92066 0x7842f4802f1ee9)) (q (w 0x20488090329eeb 0x5c21d85c10276 0x17a42f58f750282 0x1db417f81e11f7a) (w 0x14f42a641419666 0x292c0f88a809667 0x3ef672690fe9eeb 0x396a81fcd911c15))) (q (q (w 0x420a72dc7890f06 0x32942f28069075e 0x78427a814105fe 0x40f44eb9100a08b) (w 0x4ec04081790ce6 0x118425080cb208a 0x17941d785c1002e 0x50422f82ff194a)) (q (w 0x1f6a4ebc1e109ea 0x1c843f480130e46 0x40f60ee90348e43 0x4dc7b287210e59) (w 0xebc2e085c30882 0x391c4eb85e500d2 0x50422f82ff194a 0x420401781e109ea))))))) (q (q (q (q (q (q (w 0x20488090708e43 0x17042f289d78276 0x5c1d782ff194a 0x13d43908bad08be) (w 0x1db4822814103c2 0x41941b047218e42 0x328453a50458e9a 0x2962650c6d514b2)) (q (w 0x274450a8b1720d6 0xbc82287bca0cb 0x2d8c1cc80cb1c8e 0xbfc39085c1026e) (w 0xebc0f084f508be 0xae410d50458282 0x1ab430185230026 0xe647b28137208a))) (q (q (w 0x2d8c0658e47005e 0x117c17f87210b82 0x5041d781e109ea 0x2d541358fc28437) (w 0x1c8410d8b6320e2 0xebc0f084f508be 0x44043964e478282 0x86c09d80811c8e)) (q (w 0x17bc00b85c30882 0x117c17f87210b82 0x5041d781e109ea 0x3d94641872c8437) (w 0x246504e478732 0x118422087df0d4e 0x28ec75d8aa68013 0x45c5718abd14ea)))) (q (q (q (w 0x40ec2a94ca1819e 0x2bcc51d8aa7076e 0xcec5718a8f157a 0x43bc105822d0616) (w 0x9a43de87e31942 0x1cb45aa826b04ce 0x1fc0bc80090d5a 0x1ddc7238cfb0276)) (q (w 0x12842e184410436 0x6400b8461094a 0x1c842e08b630bde 0x78427a845f05fe) (w 0x2d8a004c141075e 0x784004872107da 0x17042f7801713ae 0x13d422f8bad075e))) (q (q (w 0x2417f814103c2 0x26004876d0e42 0x1a47b287992115 0xebc6528b2b0bca) (w 0x5060f084f505fe 0x5040f090831f6d 0xbc0a08fb71af6 0x1cb2017d09703c2)) (q (w 0xebc2308f650d36 0x2427a85c30882 0x78401785e916c6 0x4dc2e0402fa112) (w 0x1dd401741418026 0xbe004876f0012 0x9520f0c2750765 0x86e1b183670536))))) (q (q (q (q (w 0x4a17fc0671b35 0x132403e43ed8992 0x1cb613a8fb68e43 0x16aa4ebce8d1f6d) (w 0x2eb62b08569018e 0x2eca650c5df0ac1 0x418c6a94bb38bc2 0x35ee38e8ece9aa7)) (q (w 0x366e33884a70cdd 0x35161c68d451f59 0x158259fcb3f00f9 0x1812723c5691df2) (w 0x3edc5d9816509d6 0x2dfc74683630b82 0x130c03444eb8272 0x3aee2dd85b90262))) (q (q (w 0x15a2767c477087d 0xa8439a4ef99f6e 0x9440e384cd0d8a 0x147c8804fc39e6e) (w 0x40ee267843f0d86 0x11fe0f8847f18e9 0x2dfa390c7211685 0x3edc2dd4c75a11e)) (q (w 0x9361268b2ca08b 0x3e8a835c38d1695 0x2c645488abf0e0a 0x3fd2841cf8b0f32) (w 0x5b407e4ff5871e 0x32477c416d82ea 0x38d64148e349df3 0x2cc2845c1590b81)))) (q (q (q (w 0x18ac2dd4b318b36 0x428e0608568a11f 0x1c3e550870f1545 0x3c72853c477007d) (w 0x166c71c4f1d8bbe 0x54c0d750a98ad2 0xdec17050c782f2 0x141c77642e1816a)) (q (w 0x437e0cd86528a0f 0x9a41e650e19bd6 0xe246fa8b36879b 0x16340044389905a) (w 0x164c65040098882 0x328626384fa8b1b 0x37d62f187f51e91 0x1a22874cb631fb9))) (q (q (w 0x13ea888c037006a 0x446637484c70bc2 0x1a1a88dc24900d1 0x446288ec1ef0e2a) (w 0x39fa88fc6e9005e 0x4c488d4e7f8f4a 0x286288dc36306c2 0x20643e151218f32)) (q (w 0x446c7ed9022a247 0x15042f684faa047 0x25fa892c6e7098e 0x234204497f801e) (w 0x179c27d408d8116 0x1ba4263854108ae 0x44a6726911aa24f 0x3f72895c4cf1d9d)))))) (q (q (q (q (q (w 0xf4c716512d9f6e 0x14d40c9512f87a2 0x1c4c7744193966e 0x20b446981929dd3) (w 0x131c1c7419380ba 0x1b1a898cf371a76 0x38b4266871b16b6 0x24aa5adc3e107be)) (q (w 0x33527fbcdb11fee 0x37e45ad8367026e 0x9247ab892b1a76 0x44ac4d490e90732) (w 0x181c6fa90f5005e 0x2d5466f5133986e 0x2d8c3a682491bf2 0x337e40c91230f7a))) (q (q (w 0xb7450f85511c5d 0x222c4488bef11fa 0x1374789844d0e26 0x2a3c126906503e2) (w 0x2b8c58b8a15132a 0x296471881d3157a 0x41945ad9022a0cb 0x121c39c8df5161a)) (q (w 0x29d41a891330f5e 0x1ac4017912519be 0x1cfc7164b5ba132 0x4194811818b07be) (w 0x29d45ad8f25161a 0x121c39c835119be 0x44cc01791250f5e 0x30dc4d486b12132)))) (q (q (q (w 0xe645534b5ba132 0x15a40b087a500d2 0x44945ad85e90f86 0xc0c84c802f0d62) (w 0x2d6e40c87be8d63 0x1ac484c86e70605 0x9240ee827a8d63 0x37d65d98fdc99bf)) (q (w 0x337e1c982c719bd 0x1a2832c5432231 0x131c3644f7b9ef6 0x449609885c0a233) (w 0x133c39f8d7b0281 0x446688c8f7aa267 0x3dce2758f73001d 0x3cda89ac16300d1))) (q (q (w 0x5743385137898e 0x44ee267898ea273 0x44f61a081ad0861 0x44fe0eb824704f5) (w 0x1cfc008871d2161 0x450e1c990bca283 0x9247ab913f1255 0x337e3758cdea28b)) (q (w 0x446a88fc543223d 0x1e645695147871e 0x27f4236848ea293 0x250a044c08f0112) (w 0x1bac6b384cf1f6e 0x23e6d88ff71256 0x45124a1c5e90ac1 0xb1c37391330732))))) (q (q (q (q (w 0x2d8c2d88f64a297 0x26a48a590e8a29b 0x40aa358c6b12132 0x1eea8a5c6e7229a) (w 0x45348a58ca10eb2 0x1ac44d486e7005e 0x8b2358c3032132 0x10b23acc33503ba)) (q (w 0x36d284cc38f07a2 0x39f28a5cd670e3a 0x6b47e44e7d8026 0x40342b4465d8cba) (w 0x1eec6018c4302ae 0x3f262f48c3d1e92 0x148a8a6c24106c1 0x453e26084fb0e92))) (q (q (w 0xd8a8a8c29b06c5 0x4c42df8519225e 0x19f45db89f2a25f 0x1d5489c8c02a2a7) (w 0x24841278f568eab 0xd9a89cd1411fde 0x1ac459651558492 0x455e3fa8c868d63)) (q (w 0x45660ef81c32231 0x3d0a8adc6e9226d 0x6a4601515d8b36 0x457e3fb87c10862) (w 0x2bd2621cc430f75 0x14fc33551618f32 0x21411651638bc2 0x17447785dca2cb)))) (q (q (q (w 0x23be0fd8ff88bbb 0x1d27fcc799164d 0x1d62c4915d200e 0x209c311804702d9) (w 0x5b6415882d11e2 0x1a22c4c98f2259 0x3e2478f462383ba 0x3e261da8f3a91e3)) (q (w 0x1f0c83780c3168d 0x328629f8ca0a00f 0x178c78f88190f6a 0x178c5a3802f0f86) (w 0x13042618484a2cf 0x189c3158f928987 0x3dec7ee829b04a2 0x19489180632046))) (q (q (w 0x1fe46434f938bc6 0xe8485e8b62a047 0x35c47bd5169866a 0x3e4c4d44d718262) (w 0x1aac478880922ce 0x3e4e18186b1206e 0x2d1c3768d711351 0xc0c1d087c30dde)) (q (w 0x1ac43568f9322d2 0x146c39a4f93a06e 0x14415c8d6b0d92 0x2d1c3e142b98dde) (w 0x1a1469b8740a2cf 0x24044818b9d124a 0xcda8b5c7050cf6 0x1d0429287050012))))))))) (q (q (q (q (q (q (q (q (w 0xcde7e290d28013 0x1f0a8b6c6131f45 0xd9a8b7d0370bc6 0x189c3158e2d049e) (w 0x228b8c1311fba 0x253c4828cb519f2 0x45c44d44009929a 0x178c8b78b470dde)) (q (w 0x1ef481b516fa06e 0x2d1c2f787bea2e3 0x40dc8b7880922e2 0x3f144d4516f8d62) (w 0x178c0178ca122e3 0x45cc5b389a8a2e7 0x3f142f687baa2e7 0x45cc40489a916ce))) (q (q (w 0x40dc35886ab22de 0x45ce0fe822ca2df 0x3c3c3e483c51b5d 0x2bbc3098b51078e) (w 0x158256fcb0915be 0x45bc18151758b36 0x3d1c1eb8ccaa2df 0x366c73386270c56)) (q (w 0x1fe40d685a117da 0xf5e1a0804b0bc6 0x15f2733c13900f9 0x152c2df85bb075e) (w 0x1e84584457d97b2 0x42ac67d811a97b3 0x2f2c1d284c70b7e 0x5542be43a58722)))) (q (q (q (w 0x6a408f811d018a 0x15f63768b470bde 0x2f2c16291451351 0x33ee89585ed16c6) (w 0x40dc8b7802f0f86 0xe9435886ad0d56 0xd04025802f19f6 0x163c356903722de)) (q (w 0x163c2be86b10d56 0x45bc1eb83410096 0x1ac435686ab206e 0x15f681c89a8874b) (w 0x2d8c162903b2289 0x2a9c81c8cfb8722 0x40dc1eb802f0f4a 0x44ae35886ad0d56))) (q (q (w 0x12b428981890c85 0x203c2318fdd0882 0x1e945718913154e 0x47c08e80a7018a) (w 0x2c9438283410096 0x1ab435583d72086 0x1bbc3668af30d62 0x44ac5a381a90bde)) (q (w 0x45bc81b8b17074a 0x144e4a687c8823f 0x34cc0938c2902e2 0x205c06c809d10aa) (w 0x240c33d81d50046 0x2fea8a2c44d0f4a 0x238c4878571170a 0x29c547880f228a))))) (q (q (q (q (w 0x2a9c0988f2b1fea 0x244c3d2846f08e2 0x6a408f859b15c6 0x1bb45a381430bde) (w 0x410c579912b0d9a 0xf5c58685ad074a 0x1ab4355903722de 0x29d450a89d1132a)) (q (w 0x1ac459287051f26 0x714105411f962e 0x47c18141c58532 0x17b47e287bc823f) (w 0xf5e1248f56874b 0x33042a585150d85 0x3fd671c85649e57 0xbc65091710f85))) (q (q (w 0x40dc2f186b10d56 0x189487489a89943 0x312c76385dca087 0xc6c0598bbb17de) (w 0x20ac7748836a257 0x2fec3a1827f0562 0x238c487892501a6 0x203c22687052256)) (q (w 0x25dc55e512b8166 0x1ebc2d68ae32256 0x28ec50a89d1132a 0x2d1c0a186cd0c8e) (w 0xed42bc512b95e6 0x181c3d287c9154e 0x114c5e7892b0012 0x163471c80bf094a)))) (q (q (q (w 0x410c89585931ce6 0x32843668b470dde 0x29d408f90370d56 0x1ac459287051f26) (w 0xe944d44009962e 0x2435890371012 0x47c67d89a8823f 0xbc35890370d5a)) (q (w 0x19ec0118678823f 0x2408f857c9943 0x1efa08fc6b1206e 0x2d1c2f7857d96ce) (w 0x3e4e40489a919f7 0x26a42f7912f1fb9 0x2d1c3778f9300be 0x1ac481b8009023e))) (q (q (w 0x47e2f183f08013 0x15a2004c0090605 0x13dc2768303a156 0x1efc3dd83971032) (w 0x5ac0cf46b18bd2 0x67e056802282d7 0xf5c7c9cb551241 0x397c59b50438492)) (q (w 0x1a1a72fc7090e76 0x9fc3a141f383e6 0x2dcc67c87090d0e 0x25e062809684ff) (w 0x2b92004c0091659 0x16a42564a0f941e 0x30942238cee8b53 0x3be2895cb73169e)))))) (q (q (q (q (q (w 0x9ac6414ef980c6 0x44be03187191ad6 0x81a8a2cb63115d 0x44bc8a24207899e) (w 0x16ec8338568a25f 0x1ea84ed09d228b 0x2b0a8b7c3e51b62 0x45c656e8ad7183e)) (q (w 0x228bbc629023d 0x16cc4eb51798eee 0x1bcc1cc8c8293af 0x27d28bdcf5f16c6) (w 0x2a3a044ca090112 0x359c39f517d9a32 0x2cee30a8b3aa2ff 0x40b27a6c3771e99))) (q (q (w 0x44ba8c0c7db0e32 0x24142912f8dce 0x44bc86e5183a102 0x16262668588a30b) (w 0x13348bf908b1689 0xf941f38e2d205a 0x422e00491831656 0x1d4c3a68ff72059)) (q (w 0x2cac84584eb2302 0x12723a6c0092306 0x1c8c1f2808f13ae 0x4c45b5408f9962) (w 0x32c48138d7b1ace 0x127600491830e9a 0x1d365b186f31e45 0x3d7c5b185b31d19)))) (q (q (q (w 0x45ec24e475387ca 0x201224ec0092306 0x1e2402c17902a6 0x31b24ebc3e709d6) (w 0x2c5a791cd191706 0x312c53b4ff7a2fa 0x13e42dc502d95ca 0x45f61628426a117)) (q (w 0x34c25bac4c716e9 0x61c08e4d31866a 0x9ac1d8518182fa 0x11bc5c243b196c2) (w 0x461e26689b2a307 0x1ea8c4c4cd131d 0x16e28c5d0b121ae 0x36027c1cbb31f06))) (q (q (w 0x10fc03e4d818e52 0x42928c6c51f0a36 0x16e409584c7168e 0x17a42dd909d194e) (w 0x17bc85b8d64a13b 0x40d285bc3f116c6 0x7748629189001e 0x2e411585a8a31f)) (q (w 0x264c03c82ed05ce 0x463c040854b1e7e 0x1edc0ee802f1bf2 0x2d8c2f685ef0f66) (w 0x448a115c8f10012 0x1f8c70745a99abe 0x3cfe3e588f09abf 0xfc2854d0a90ac1))))) (q (q (q (q (w 0x17028c7c5e30fc2 0x20400b84c90276 0x464e0a981b2a323 0x295a8cac5e92289) (w 0x465e55d8a8d1a32 0x2a945228c911529 0x2d3c6128ceea333 0x44ac43e4cef96e6)) (q (w 0x44ae4f988231106 0x1aac35687770455 0x8ae004909d231e 0x1b548cdc0232255) (w 0x467670480b51942 0x20ac637809b06a9 0x235436e8b4f112a 0xedc36a85530cf2))) (q (q (w 0x2d48cd809b86da 0x29d483c836d1c12 0x2a3c1158af3076e 0x24ac3bc87770132) (w 0x392c6b584cf0472 0x27444ca85ad216e 0x2a9c24e8b25142a 0x2484e8ae3162e)) (q (w 0x95c2f785c3157a 0x42045b186ef1bf2 0x26c43681ba8457 0x44ac05a80231056) (w 0x2f7204dc3b71c12 0x2fc444181f50e7a 0x111c01182db102a 0x10dc44b42398aa2)))) (q (q (q (w 0x6ec40a835508de 0x21b411c9153039a 0x26c2ea882f1056 0x32820ddc3b70dba) (w 0x317441b42398daa 0x2e745a78c251752 0x17444158ca11202 0xedc0dd919d0baa)) (q (w 0x42948c58e2c8377 0x3824056919c886f 0x220c677887c8dab 0x1546223855105b6) (w 0x454c05681d50375 0xedc36a8551101e 0x41e43bb8af306da 0x27444ca85ad14ea))) (q (q (w 0x1ad458b8b25142a 0x48484e8ae3161a 0x1de454785b9096e 0x2af4553849d231e) (w 0x4ac716827d0d9a 0x2d1484085bb168e 0xbb2090c0090456 0x24ac090815503b2)) (q (w 0x10dc5a387b5025e 0x329c24e86ad07e2 0x131c84085bb168a 0x486004822b0b72) (w 0x6ee06c80ad1d35 0x248408d5f0241 0x8ae3bc8a8e8243 0x67a21bcabd076e))))))) (q (q (q (q (q (q (w 0x1cf62aa8551816a 0x486553812121b9 0x19dc155828d0aa5 0xedc0dd912b0136) (w 0x2b8c3bc8a8f20f2 0x26542d685c30bd2 0x1b7c35a8a1513a2 0x2af453a836d0dba)) (q (w 0x229204dcaf3154e 0x7dc2028687173a 0x210c40a428d8556 0x27cc1ba8677105e) (w 0x2e64342890f17de 0x42a457181bb051a 0x1de45479079076e 0x4d425b892b036e))) (q (q (w 0x26c65385bb0b72 0x1bfc50a89d1132a 0x1cac3948e2d02d2 0x1b3401786dd0dbe) (w 0x2a9c55e8a7506da 0x1aac592917915e6 0x4840048b17093a 0x430c2dd409ba102)) (q (w 0x3cfc04d44b7994e 0x26e84081210012 0x2a3c83c83b70da9 0x170c2f48ae30ef2) (w 0xdb450a89d1132a 0x2bcc5538abd14ea 0x2fbc1ba882e8dab 0x111c226890f102a)))) (q (q (q (w 0x6ec5cc8c4d0d0a 0x42a41db828d15c6 0xbc547907904ae 0x1aec0db877900d2) (w 0x16e425b812b098e 0x28544e889950b76 0x1ca471681690dfe 0x2af453a836d0e56)) (q (w 0x2c948bc8af30daa 0x2c5c24e86ab154e 0x26c84081210012 0x420409080091e7e) (w 0x37ac714409b850a 0x246af90808243 0xbe204dc2850136 0x29d20b4c0d5062e))) (q (q (w 0x53c2ee41bb861e 0xdd62f483f0851b 0x2a62146c28d0aad 0xa342a946aba0c2) (w 0x184c655428d9776 0x26c3b690688dab 0x225e0e0803c9087 0xb9c05381c91811)) (q (w 0x10aa5eec44b05d2 0x168c08e8f47030e 0x61c3ae4c09835a 0x168c08e86731e8e) (w 0x1a940278345035a 0x32ca3aec7fb0d46 0x29345588a690632 0x392e667890e99df))))) (q (q (q (q (w 0x5ea74dc7a5152d 0x5ee063833f0b3a 0x26c3b688432129 0x3cfe8688b1a9087) (w 0x277a830c7991635 0x2e5c33c8c1f04c6 0x230445f8903173a 0x43f422c86110c2a)) (q (w 0x112c2368531191e 0x28644ea899915a6 0x277e5878af5164e 0x2436648890d197d) (w 0xa32834c76d13a5 0x31dc48786df0dba 0x26a146c44b183e 0x112c56a50958ee2))) (q (q (w 0x1e94594509d95ce 0x3be07780a4a16f 0x158260bcc170d09 0x43f62ef90c38b2a) (w 0x2c8a895c7730135 0x45aa8bcc35d0e02 0x2aaa42ccb2f10b2 0x15ac51f516b8f3e)) (q (w 0x1b6c7a6518b95ce 0x74c0598ba0a337 0x467627c86fc9743 0x3082816d02d1479) (w 0x3086042824300a2 0x467e5938705165d 0xa328d0c29f0415 0x2c9c5698af5233e)))) (q (q (q (w 0x2ca28d1c9991432 0x1db484b51a5a1a6 0x46a666d8c1ea34f 0x3f327e5cfcb0f7d) (w 0x46ae3f7900f16c6 0x380c6c8861320a5 0x2b045588a7d148e 0x414e3d28a929b23)) (q (w 0x170c416850d1cbd 0x44446a58cbf011a 0x22a43e18c0517f6 0xdc44818b7311fa) (w 0x223c4488cb906d6 0x372418983b71116 0x1b7482981f11a32 0x2972286c6cd0dbe))) (q (q (w 0x3f4c68350538f4a 0x32e467c827f1152 0xc4c1b78371111e 0x276454991071a32) (w 0x46b63d282b3133a 0x14366c890530a1a 0x2944543910b1569 0x14362868a519622)) (q (w 0x291453d910b1529 0x1dcc286c50d1556 0x23c47c387f1234a 0x26c42191ab212a) (w 0x210c8d591a4a35f 0x1b3c64851b18136 0x46be8d79070a367 0x46ac3f983391165)))))) (q (q (q (q (q (w 0x2ac41108ab49167 0x2a7a8dac705155a 0x1e9454d8a970442 0xbcc7ad42218e0a) (w 0x208433c8bfd0d0a 0x23242e18903173a 0x116473188c1117e 0x112c236853119fe)) (q (w 0x2b045888a931c16 0x88457b8ad515ce 0x1fcc8b48c0a8443 0x2064276908a85e7) (w 0x1fc42f18c870f76 0x23263d28b1a88b3 0x882605d1af1e7d 0x425479f82f385e6))) (q (q (w 0x44ac8d88c0b0d52 0x1166421809b08b2 0x2a6454b86d5153d 0x1b5673689831536) (w 0x29e456a8d0d14b9 0x184c38789129817 0x2a5c54f8f4908da 0x1b544c185c31536)) (q (w 0x1abc3f784591cda 0x1eea36ac09b1086 0x1b548ab85e30eaa 0x210c04d86af0fde) (w 0x1abc35191a48d5f 0x1fc408f46d58136 0xf1c06e8d32823f 0x2eec5da8c251c52)))) (q (q (q (w 0xc410a886310c2 0x11344178829108a 0x208c75a8f1504ae 0xc6430985c316c6) (w 0x2fc436f800c81bb 0x3c54226800d9912 0xacc18c86131046 0x17542e8800c9053)) (q (w 0x3615983191052 0x1b348cc8e871859 0x374006836b0f86 0x184c159891308e2) (w 0x38dc54f8a950e0a 0x27b454d89b1148a 0x3dbc4c18e6d12da 0x1ce453890711f0e))) (q (q (w 0x3764c18aa0801b 0x3e148b84829801a 0x21165618ad715b6 0x2814564828d15d5) (w 0x383c8384861930a 0x231c84349858fe6 0x218474d844b0a62 0x3cfa422c705108a)) (q (w 0x1b5458a46af8d5e 0x41c47c3850c8dab 0x1abc35186d501ba 0x44ac22c88430136) (w 0x46944c282208a1b 0x1aa43528f3f0443 0x44ac421809b0a1a 0x1abe88591a48a1b))))) (q (q (q (q (w 0x143604d87710a19 0x321c2f18b8b1795 0x13346cd85488dab 0x55c0ae85bd0ce2) (w 0x1b5468f83ab0df2 0x321c3dd875504f2 0x116428687f10bc6 0x26c3b6809b1086)) (q (w 0x143682b8ae088b3 0x29cc55d8de9232d 0x1b5652b8aa5162a 0x440a3aac7a91625) (w 0x15840aa802f168e 0x17a43c785650b76 0x26c42184591866 0x210e828909a8137))) (q (q (w 0x2c62430ce81161d 0xe7c68748c7a0c2 0x2e2e278876a94e3 0x10c25f8cd670c0a) (w 0x2e2a686c16502be 0x34343024b8b89f2 0x2f645884d0d9716 0x343e4e98e1c97b3)) (q (w 0x3325accb5905d1 0x2c420aac0a102aa 0x33aa6cdcb0f0f32 0x39924a2c9451042) (w 0x2e5a6f4c04706de 0xc445144e378392 0x199c2174e63861a 0x82c150829f0ed2)))) (q (q (q (w 0xb2c11a82370382 0x10c413b8d588ccf 0x8dc0e08fb503c6 0xb7a6acc2cb046a) (w 0x38dc1194e658cee 0x1cda71bc1e71206 0x3a1e3b587690dd6 0x6bc040807f1342)) (q (w 0x19cc335815f1766 0xfa24d0c7fb0a8a 0x39a421cc4b30872 0x15145ed866b0226) (w 0x145c2424bdb8ff6 0x3a6e1d784ab087a 0x12d2638c31518e1 0x167c0258d430cd2))) (q (q (w 0x16e42dd83af0146 0x199421c84b49eb7 0x1ffc2d18dd68873 0x1e5c5ed89a08ccb) (w 0x31c25edc7fb0b3e 0x279e4f38dd797d2 0x3dbe86c8a130d91 0x37aa7dac709166d)) (q (w 0x34842058b370562 0x2fbc61288fd114e 0xeec1dc887d110a 0xc6c7068c451c12) (w 0xee61b6819d0166 0xeee73183151445 0x1e5a690c3470f2d 0x3482706c5a3067e)))))))) (q (q (q (q (q (q (q (w 0x16947b84d218b46 0x2cc1888b709cc7 0x3dc627085dc96e3 0x35d26a0cd4115ad) (w 0x29ea720ce4117d2 0x2a545558a271c0a 0x41c282bca9f1536 0x35f42a350618eda)) (q (w 0x1ef413890878ed6 0x17b42f78b631806 0x1e5c2548236a117 0x389c3d2918a8953) (w 0x260c3b584a90616 0xdac2e18c3720ae 0x422c3b8827104ea 0x1ef45b191ab0bc6))) (q (q (w 0x12a63f78f490dce 0x71c2da80a50071 0x12c4083810f0d92 0x353c2d282090f2e) (w 0x1c7413a8d790952 0x9c46be84850ec6 0x2d542f1908b0ee2 0x1ef47a48b6304d6)) (q (w 0x41843b986e70fde 0x1db48d3809b020f 0x35e63678f508953 0x2b52824d04915cd) (w 0x2bdc58d8b1111b2 0x2c441dc8b2891b3 0x287451f8a791582 0x422e57b899d13b2)))) (q (q (q (w 0xef655d83bd0a19 0x143657388d91651 0x2aaa46cc84515d9 0x1a1a84acae72116) (w 0x28d4512909ba306 0x442e27686f8a207 0x374a873d0e71511 0x374e5788a3905a6)) (q (w 0x16942dc8cc11d35 0x12d41d786c89d37 0xae489f8f2b1842 0x17bc5b187b70f66) (w 0x353c7c38e9b0bda 0xd1c2d287730096 0x2c6c3b982208573 0x3e1c73690950572))) (q (q (w 0x12a404d91a720c2 0x378c6f442218eda 0x36f407e8147080e 0x32e45dd884f1152) (w 0xc5406a888b1122 0x2aac7058a9318e2 0x2b040ce8a1d133a 0x2bdc7c3877301fb)) (q (w 0x12a45948b1115ce 0x1db451f91a720c2 0x9a40ed8f929843 0x1ecc17482e70172) (w 0xcfc74d8b630f6e 0x12a43b684871842 0x469c830822111e2 0x3b4460f42218136))))) (q (q (q (q (w 0x2e745cb867917fa 0x185446088bf1206 0x323c2258cff0c22 0x2b542ea85d108da) (w 0x2c4459482210a1a 0x2c6c4ce89d9143a 0x1db42548af715ce 0xef61de8aa48443)) (q (w 0xf1c3e482890ab1 0x2dcc5da8ec717f6 0x21344238bbb17de 0x12bc02080ff1092) (w 0x11c42dc8cc1075e 0x244c2e185d508c6 0x674059831b1d6a 0x2a545138a610c26))) (q (q (w 0x2a644d88a9f1536 0x1c143d2896d13da 0xee451a4289877a 0x2c1c55b8aed14de) (w 0x26244e38a0915ba 0x26c1de82891542 0x469c8308f870952 0x1abc00642898442)) (q (w 0x260c06e8a95148a 0x26c14482b9234a 0x469c8308f870952 0x3624382210eda) (w 0x1c143098ba71f45 0x2a6c54a8a2714f6 0x1dcc3d28aa1153e 0x8847c384a921a6)))) (q (q (q (w 0x3e3206ed1a720c2 0x76c5aa86c500f6 0xba417380b904d2 0x3a6c5b187b70f66) (w 0x3447880dd067e 0x12a43b691a70136 0x2114868400da0c2 0x342d687af234a)) (q (w 0x12a48d3876d0442 0x368d3811f0ee2 0x3760068aa720fe 0x1a1a08fc00d21b9) (w 0xa26388822183ee 0xee6006811f154d 0x3741dc912f1cc1 0x1c543e443b9801a))) (q (q (w 0xee455343bd878a 0x1b3c65043b9801a 0x12a65928a1513a2 0x32d44208ba90979) (w 0x12f2357c46f1852 0x216c41f856f0c22 0xac3838b36897b 0x12f448a86890d0a)) (q (w 0x11bc35788a91bee 0x20ac41688cb101a 0x174411c44bd86da 0x7340cf84bd0dba) (w 0xdb416d82d903aa 0x1c240158686833f 0x1b7c41588370473 0x32845d48dbd1bee)))))) (q (q (q (q (q (w 0x2dcc6128bc9114e 0x21f44428bef16f6 0x67e1b6819f1106 0x75433b827f0ab1) (w 0x1b7c11c8558897b 0x155c6fb84bd0cf6 0x30945e488a71752 0x22145f78b7b16e6)) (q (w 0x2b416d888310fa 0x28544e88995033e 0xdb45718af3162e 0x1ad42d6819f964a) (w 0x7ce38481f28473 0x185425ec1950c9d 0x1a263bc90788ba3 0x175470446af94ea))) (q (q (w 0x1abc11c8711816a 0x2af4730836d023e 0x345718b0d14ea 0xd045fa411f8772) (w 0x2cdc0f9880c8473 0x2cb20f9c82d1056 0x1ea458f87a51abe 0x1abe13c8f288773)) (q (w 0x3fb20bcc1791e4d 0x157c61d47158fb2 0x20fe26c8eec8fb3 0x2ec2316c62f0c59) (w 0x136428343218642 0x18be314918e8a0f 0x40fa1ddc3f90775 0x1a048bc484186a2)))) (q (q (q (w 0x1d661628758909b 0x452a5fac72b22dd 0x17ac04b4c2180c6 0x30ee2e28c8c812f) (w 0x363a2aec0670ab9 0xcb47004c8d87a2 0x363e2ea8f149abf 0x3eca5b2c25116c9)) (q (w 0x1ff47754de380ce 0x37de35f8f669bd3 0x40123dcc7b91ad9 0xf44148401f803e) (w 0x11fe18c847e8523 0x42a23aec75d0cc9 0x197c32e4d6d8bd2 0x10e633184388cbb))) (q (q (w 0x3afa331cd8121ad 0x4e47b94d818b36 0x35c66b880689c03 0x27ba400c8011ab1) (w 0x311c4ad49ef8ede 0x35666e68e2e92b7 0x64a717c3111de5 0x2341c441939b9a)) (q (w 0xe2618d8e1a811b 0x407a33fc67f1dad 0x386e17b80db01b2 0x1fd48078d231f99) (w 0x213639c884c9d7f 0x7a3dcc7b91aa1 0x4d4331401f8116 0x198e0258d808117))))) (q (q (q (q (w 0x47a010c0211ab1 0x47e0068aa705aa 0x390a6acc6df1d4d 0x36f46ac882d1bd6) (w 0x1e7c1dc8b2a9b03 0x34553811f0773 0x12cc76984b4823f 0x26a43178b2c9c87)) (q (w 0x37608f80dd001a 0xfaa08fc6a50ec5 0x36bc3284ea78eda 0x3b4e279854a9da3) (w 0x22e276bce291941 0x30946234eeb8eda 0xdb46774eed90fa 0x41c70e4cef958a))) (q (q (w 0xb543b689830d4a 0x1a8c0834ef3a0d2 0x32ac481801c820f 0x428454b88e30896) (w 0x2a643f7876d020e 0x181c7798a9b1552 0x24da00ec0dd20d2 0x388475541078022)) (q (w 0x444794e21974a 0x2a0a779c00f0026 0x1e948454f158ee6 0x5fc6a14f2785aa) (w 0x1aa46d986430312 0x2b520bfc5a50096 0x1e945888b29191e 0x2bc446c8af69e53)))) (q (q (q (w 0x260c793817f1e52 0x181c16a85ad0eda 0x37400e8eeb20d2 0x268c5e88d1891b3) (w 0x1db43b9905697a3 0x1eb63d68b369e4f 0x272c380870701b6 0x353c52281f1171e)) (q (w 0x27b44d88c8f152e 0x3ca654d8a99061a 0x9f4794877914f5 0x18dc31c87dd1f1e) (w 0x2a9430385ad0f8a 0x7d485f4f299552 0xbd417b856f03ee 0x253465c8c2918ba))) (q (q (w 0x29ec1e1830d1f46 0x3d9e38289ed12da 0x2114647817f1051 0x2aa454d86070b5a) (w 0x2aac54f8aa51532 0x3ca45558f6705e2 0x2a9454f8a951e4e 0x41a400e88d91536)) (q (w 0x7606e860705aa 0x41e0078013020d 0x28fa414c79f1c39 0x1e9457b48459896) (w 0xd142d28efa91b3 0x1db44c288289c3b 0x436c7c390729e4f 0x1db47938f299556))))))) (q (q (q (q (w 0x1db4464401d803a 0x1d8a00ec01d1542 0x34aa68dc7691a36 0xb2c6bf86430316) (w 0x47a695c7fd0686 0x15144b4411f8582 0x28fa4b4c7fb0d46 0x1e5a622cac1188a)) (q (w 0x20044b74d7f8152 0x1347a048018686 0x167c2a2896f1e4f 0x3dce31488289ecf) (w 0x14227c6c0dd003a 0x1b9c83845098b3e 0x1fc42f187bb1f27 0x1e5c3b983489f67))) (q (q (w 0x29743548d7e8693 0x1b343d28ac1187e 0x31127e6c7f10b3e 0x23643d28ad51dda) (w 0x3f342a486750b46 0xeac0ae8fb31172 0x9e41b582d51a3e 0x1fc42f187bb0f7e)) (q (w 0x121400b81e48a93 0x1e5c354865d0b7e 0x167c33a90770836 0x26142a441e58c4e) (w 0x18a431386071f1a 0x389220dc0dd003a 0x19e46ac8ee9078e 0x248c4828cb5176a)))) (w 0x14943828741124e 0x167c2848675154a 0x2aac4f6896d1362 0x2a4c6cd0fe2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(4,1144050660432199899),(5,1540284404982276118),(6,9187514498682141180090),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,616563661063874969079555506229),(15,29319255323512129057988617),(16,479136183784248837468421668702466146140181),(17,210470662604424519479910858758),(19,792315781318802524586279108640),(20,58492522465416862628466331748485496864),(21,11806208974138999431207),(22,1139513522209980564),(23,129758010237125),(24,145140366901257),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,145140367032329),(36,13423018121),(38,11275534473),(39,13423149193),(40,131954281685163),(46,15089778950057228369924),(47,1139541013624791229),(48,11363464596172608692259),(52,13691617436),(56,14942214005766452543494),(57,16926990801121394355781640),(58,7933059328929609195673),(59,1148557007965921461),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,12080996517),(67,918837140468826260),(68,1477307135977652241),(69,77077728922101723442667667),(70,1961687088985512111901137525291473169937474751491548954628),(71,631424382328749159258066165947),(72,1121502422705283220),(73,7859218298442515480729),(74,20937856214873769768975810266994442244),(75,986405429872664729),(77,1049465171914481850),(78,1878015339741216787),(79,106663500767381),(81,117659959255191),(84,136901613830197),(101,128107333427397),(102,954848893111279762),(103,954862087519248530),(105,1540300897387798553),(110,69521425968615884953436213),(118,963870386017198226),(119,64684246675878904845205651),(120,963870386419851410),(122,193132550251319538200571092998),(125,3136252770294392332313),(126,345758790036551151398581588712850929025049),(131,954876382378442836),(136,977384485380456601),(143,77380440019383342457020585),(144,7971828802781407846060460051922948),(146,1008926177526521949),(160,67103463590368790980288686),(163,102770500966292360578662429),(165,186922681638989),(166,2515273827054778924394453972156422),(168,11806208975238511067165),(170,116558635663509),(180,11437373169106824773657),(181,10625756950164750401559),(182,1716489298933492244467369146483766367763486791998659231748),(183,927840490963058740),(187,12986944724889437282336),(188,119857573224594),(189,616558824954601489610138919048),(191,628948803854389955714897748121),(201,32154284995056160291867726638441184718714346455044),(207,22655951781148157623218040661454383133673149341724),(211,557140121141952939102823506070),(215,864779649745649816),(216,1008894837821505688),(217,1008911880453079196),(218,1008911880453079192),(221,1116991667460038697),(222,1342104577746755623),(223,1878024136908111907),(226,126456052408487),(239,94569275629730),(240,9298023808193998921884),(241,98967590576290),(242,1569461778779005407145176957194061180078420128053249679546),(245,1612349146650714147),(249,32702359267591966461027046038783956510260336836612),(252,10846928735012546469922),(258,71938096822548198619160739),(259,1062978719441445059),(260,1035927981531660455),(261,1035927981531652258),(265,31133049917344037327937561),(269,8633923006041897058458),(270,4746613740603038102058592031440949),(272,1612349146650828847),(273,579413671530262612657850040474),(277,17114791990),(284,70125113998057619821199513),(294,1144050657680343103),(300,75264524673640661775818925),(303,1657386792661942317),(304,11806208971939237896224),(306,11806407135271785529389),(319,1914091971288031279),(322,16644915386),(324,1612347497383387183),(325,118478825850720236066701318),(326,168798831569546040881855583075979990532100),(327,128452426897000134244384806),(328,9445602263834016809135),(338,8707732500335073534116),(340,1062978719642771663),(342,10920765256401179451430),(346,11215908654132681343016),(347,11216124826914795126824),(348,12756621798138937476894478618573419799902298607709444380106905),(358,864788446912544936),(359,1080961229026295973),(360,594281343638898662748470952072),(361,9372026976514685665375),(368,93090424349583742737874973),(375,6936804533563641110676),(377,1557204809343020497521893416815404230215233373921575051367),(382,77077323035183657678020761),(383,1135030266232471725),(385,8117553797862142804154),(399,89464679944441726964629529),(400,1139516820879220884),(402,64080005239605309669081234),(404,869295345141883030),(405,633901772826652601057090658480),(408,136901614297225),(411,9335133477370472685680),(420,633900564306647844700418277528),(421,74961259993875254596665493),(430,1080992568865448047),(434,7527140881267734954138),(441,5152356033651359663286203113078910),(442,1153060607727722709),(447,1711436584052072493),(448,96718677547953526690521113),(452,3791545958151199986923238489114099800038572036),(455,112163139592379),(465,72846303896839356083912840),(466,9445872506202220093627),(470,1135012671898730676),(471,14228742341),(472,76171108344352201986490524),(476,136354140266555),(477,810731500172943415),(478,14093884486097931083823),(483,14093884489945752018975),(485,14093884491595489140783),(486,11476992165),(491,8670956106328527184019),(497,193529079644177),(500,1013431426891686082),(501,139654889685050),(502,986399931912011934),(503,1144019871287689398),(504,1153060607727730907),(505,1062978718233239725),(520,886437612311621326649788104756),(521,5152301546758361939615233331830842),(525,5050889509923921995719196667240501),(537,1540282755446251587),(539,1148554257306738747),(540,77682044212921552598540424),(545,195717969240100),(546,1531274456545730627),(551,11953868503918762827842),(554,626468994619286449688080244892),(556,8597218688323435528378),(557,112163609419970),(558,116561655931074),(559,116561924366530),(560,116561924391109),(562,118431225142237190671067079735411348652036),(569,12027736546106405347394),(575,38387342839902749579452457),(576,1035945575462789314),(577,1035945575865450695),(578,1035945575865442498),(590,1117025214377279707),(596,881488270226925950010522828818),(603,8670969634721742733471),(606,12986944728738600329247),(609,8486488679886291034311),(613,15033917536),(617,1053954476615459010),(619,18776927656597554358921924727409786884),(622,4685968447310448222249),(625,13577312605487772573765),(629,9298158932676165722259),(640,1657386792527847503),(643,1486240109874995269),(644,77380440019376194557911200),(645,188022327468054),(646,5152326320067881003287634743640156),(649,1891581669866717246),(659,1062978719441445071),(665,12396644407632502292552),(666,12396716465226540220488),(675,1008921229322191048),(676,104502245770351930030632261294395932919268327479944429441995096092),(677,1080987069898670284),(678,71939388288306286689861830),(680,25692219556204164505796614),(684,3791258727433200855252494780795425303132422148),(686,855786745685713044),(693,3394583748519991353369),(699,1035945575865442501),(700,1058450378587398298),(702,9445872506752915439803),(705,1139534415213011092),(708,71939757236704607479652539),(709,9187564043775398912153),(710,1013430326977437892),(724,76473339803783100488179893),(742,1531273906789916740),(744,12986944727638753157151),(750,2515256503451195987853398637674500),(767,1135030266232520916),(769,1144046262788374758),(781,1540287703517159503),(784,314474552120465857517694918681),(785,918833841128644764),(790,1013432526134689918),(791,140204712927451),(792,10920765254751643549704),(793,860290344910356643),(797,1144037465621479638),(799,1144020420909244541),(810,1157548814259364036),(814,557140422709347577403647787169),(817,4543787174429467893747834472808596),(818,1121523865665151129),(819,348489191426502555652509748026813879492744),(831,2256099855298882340245098690839372538149239665133755695110),(836,1148554257306689589),(838,8633941017688607113279),(839,8191345281054807646380),(846,986392784549527711),(847,5152311464786228860986334154571889),(853,7822257256847622438975),(855,15906611389),(856,1153060607526346933),(857,1139540462862295213),(874,594280739175997867031923064944),(875,195720251088973),(876,195720250826797),(881,1008928924963709084),(882,2515296122368746694291070814126084),(890,138554573168874),(891,9777125665127778091014),(903,8634112156673470488634),(904,3579051189257086869533),(906,131406606360702),(912,9408830389920308936850),(918,995415928467857573),(919,112161730027669),(920,11437553330685716389913),(921,9334926305739763105938),(926,841827035144166993446876348422),(927,1085497268340744399),(934,9445872508950999163067),(937,77078356138424027361796271),(938,128658296324155),(940,7121258459103539544200),(941,103371644043204984465768502),(942,616566985646785908254812061849),(966,1616823056242884630),(982,20937856214873769842762787661478494214),(988,9335174019113236807867),(1001,824258248953856148),(1002,121508182917277),(1004,995405482033348757),(1010,102768066622155797522522180),(1011,954869236425367636),(1024,616566985905053824539883282568),(1026,927843789497966747),(1030,14351864145614343290884),(1031,59379332710420),(1032,14499438098204019703812),(1033,1541621601013594069809542570573828),(1034,14647012050793696116740),(1035,14794631044877875544068),(1036,139101912670389),(1037,37783101313542318113333289),(1038,33249260383967549006995494),(1039,235851553103894),(1040,3547457),(1041,50583239688228),(1044,17047715899),(1045,14315015698961427202052),(1046,14499483139698522718212),(1047,14610163604140780027908),(1048,15975263202939601338387),(1049,14942204997467551956996),(1050,1950081730946039843),(1051,14351918195407746891782),(1052,1582216129875072045039775274549252),(1053,14610172612439680614406),(1054,9372026958920352137279),(1055,1486237360290619461),(1056,1144019870682701883),(1057,846827762958940601207169286268),(1058,102768066297849343069823029),(1061,3449113),(1062,1144042955796766823),(1063,3514649),(1064,3547417),(1065,2810137),(1068,2832537680732478580796173116858929725049765991),(1069,3514711),(1070,3252519),(1072,16913268832),(1074,3449129),(1075,3481897),(1077,3547433),(1078,3186987),(1079,3219755),(1081,3416411),(1084,72846340934460285912662152),(1087,2531625),(1088,3449141),(1091,3547445),(1092,32644797438128138798669865),(1094,65289632134584929007206536),(1097,3547447),(1098,3383611),(1099,106663836426386),(1100,122608164495519),(1101,117269973957713831009583108),(1102,11363577188362450542617),(1104,188421),(1105,9445602264932790018197),(1109,215509111078921),(1110,9445881505703953752254),(1111,1148557009375559900),(1112,3219787),(1113,9335174026261807243445),(1114,981891382267494490),(1115,873800593164091450),(1117,3219781),(1118,12064512921968861904900),(1121,3449161),(1122,3481929),(1123,139654890045542),(1124,139653412601915),(1125,3187019),(1126,1035941175671111782),(1131,2892117),(1132,139652338729019),(1134,12618009845614806229017),(1136,6490940583621243767063377816780832),(1138,197368646131782),(1140,927837191354384408),(1142,65893836438640557743071303),(1143,58337459986447837324140680),(1144,1153060608600137909),(1145,900826588974825544),(1150,3514721),(1151,1053948976305422442),(1153,3416421),(1154,3449189),(1155,486439342995439636),(1158,34156213174254879254175785),(1160,1896075923175432265),(1161,495452590168531014),(1164,3416427),(1167,12986944728738130665545),(1168,1144020968852832382),(1172,3023201),(1173,136352462291090),(1175,76473302905768810835624082),(1176,1135013769598091388),(1177,873798394140835894),(1178,927847088032825408),(1179,954869784503271508),(1180,963883581633183830),(1181,309517654397557389162696843296),(1182,9445746394416463519904),(1185,1139531116745236676),(1186,115154796441196758221381657),(1187,9445872500154771710139),(1188,9335137974922652352688),(1194,84628386424216047893815318),(1195,1540300897656692758),(1196,1540284404982276166),(1197,56830501066711308511998836824147886121),(1199,12618036870511374032969),(1200,70124486727690471777525896),(1201,31132238202054700417024041),(1203,382846104058011673),(1204,9187564045975026213039),(1205,6863004037123065208978),(1207,1121528812863496361),(1209,84628017358724685541613588),(1211,139103993340097),(1213,103373488145576027773673492),(1215,927837192025522216),(1217,1144037462735388731),(1219,5192853998656006542512838547832984),(1221,8458074319052155222713139302891526),(1223,130857655943341),(1225,1058466322244468931),(1227,14020088505352482988085),(1229,8117526766917053014168),(1231,1148557009039925468),(1232,190088112238395841562529040108171457904437146884186264),(1233,1387144423317872681),(1234,581899828622128851009372848280),(1235,828761848514101396),(1236,16644522111),(1238,8781708647608557986005),(1239,11474437796240113967145),(1241,9298240007917838893258),(1243,71032583247640517277892755),(1245,76171182144862936817508547),(1246,14631256189),(1248,9371630605862884007959),(1249,819747501359243321),(1250,1004420376862843026),(1252,1544765462204956694),(1253,3468379729814993813526),(1255,139650460000314),(1257,17047175293),(1259,631425590553520425547173478559),(1261,76775054691294352141205650),(1263,5111761500860577662433138070839381),(1265,810737553594581141),(1267,2535541387120615099370119880957977),(1269,93696436957034982704324649),(1271,9187262268512283164835),(1273,11363487116369903132708),(1275,11363757335096324431908),(1277,1153060607593291963),(1279,103372529658065001053429782),(1281,981897980142665818),(1283,113261375971486),(1285,113262516822174),(1287,138552693702740),(1289,102266259726501),(1291,102266125508775),(1293,1058468521871622306),(1295,1387144422915153961),(1320,628941246887241070685748781152),(1336,995401632870473885),(1391,2341916605491123920962708409259158928174961773390514405380),(1424,138554573144173),(1432,959377234703327385),(1433,72846562295390820097409222),(1434,1715904447135522836),(1435,14462598659850004201478),(1436,1582191371073917402547305542893572),(1437,140212453987919876542102343787735479877636),(1438,986402131136774339),(1439,8080606259921722556562),(1440,869299194237984922),(1441,1148538865957069002),(1442,1148547112361484495),(1443,139104127639708),(1444,34156213174254881401921609),(1445,1067457577909444781),(1446,1603392531307454500),(1447,3383607),(1448,12987079838376689066064),(1449,1724175665335251888982071854546948),(1450,1062978719374139562),(1451,1612350796187099174),(1452,12544632748019657965653),(1453,1153060607593382069),(1454,15033172059),(1455,15034171488),(1456,1071985916615409820),(1457,139103053766828),(1458,71637525696214962529476771),(1459,1139541013624758459),(1460,2810197),(1461,1148547110146531482),(1462,11437445230550160171049),(1463,186923151433801),(1464,26297272802366881110859801),(1465,3481959),(1466,1071985918763294925),(1467,1148557009241342140),(1468,140754468823221),(1469,3481957),(1470,869298094726176922),(1471,999920078253678739),(1472,8117553784117240520858),(1473,2941239),(1474,2089303614319446410256819423412228),(1475,9334908288042316177562),(1476,140754468577483),(1477,9445818460807668277424),(1478,13245014472893621649444),(1479,34156213151715989725290537),(1480,1067474072664383642),(1481,130305752391836),(1482,1071985917487964323),(1483,195718774595620),(1484,2089303612203088261587729672962052),(1485,1153060609002537121),(1486,3383655),(1487,569483248557709473859642834972),(1488,31132976116851445915263001),(1489,1144037465621446831),(1490,28412966877251568434323481),(1491,1724930340168327193),(1492,1612476689999913039),(1493,3514697),(1494,614085967448978315447620894901),(1495,1148557009039884481),(1496,1139516820946329748),(1497,123709890977964),(1498,3383679),(1499,2924853),(1500,12544222869319833788441),(1501,3416405),(1502,628946084140262229470769823838),(1503,194070111248454),(1504,2793781),(1505,3394583746320766631961),(1506,2924885),(1507,1053948976305422463),(1508,3514709),(1509,139101912703165),(1510,75264524646595421894131848),(1511,1013431976647631002),(1512,3800322045599231156265),(1513,131405465313438),(1514,22817710085),(1515,139104395894977),(1516,139653682036832),(1517,345768261901677472565150383358143488401600),(1518,846777897162809417),(1519,1139515171880214682),(1520,932357836096700611),(1521,195721459277860),(1522,76775645059171102991573206),(1523,9371950397727291392174),(1524,2629943),(1525,990910679573176521),(1526,68010047216050380687458440),(1527,3416373),(1528,42540407629095560041622490629713297564),(1529,72845197051658138817970329),(1530,9408897930169482076306),(1531,1724931989905834016),(1532,2924841),(1533,1612358493171146790),(1534,108208232837444331050614822),(1535,1612358493171146822),(1536,13208440776058034905161),(1537,139104396091548),(1538,2916357),(1539,1878051627853062169),(1540,42540346742246319529917885509111324808),(1541,76774169053898736774381653),(1542,986392784549527699),(1543,2941285),(1544,1139540462862295221),(1545,696325),(1546,9372067505057135509588),(1547,4058747610963085148168),(1548,12987016787982039982112),(1549,869297544769216676),(1550,8154420255614765015204),(1551,1612349146651091017),(1552,1085496716369977517),(1553,851281496790900884),(1554,3383639),(1555,3468402264857574424596),(1556,3449175),(1557,210562785665094),(1558,195720317935657),(1559,1139547610761879745),(1560,1481740908562669641),(1561,9445872513348911407290),(1562,8560262138234951237701),(1563,139104395944129),(1564,121510263562434),(1565,12986944727088997507152),(1566,1153060609002741948),(1567,486424497843773481),(1568,59379802611785),(1569,9445872508950931808405),(1571,1540287703718486089),(1572,1603350194404630601),(1573,1531274456545533977),(1574,495455339551440964),(1575,128656686538949),(1576,1603328201487458345),(1577,1603343596932210761),(1578,3394583746320766672921),(1579,11806208973589176557600),(1580,1531270607113986073),(1581,96717644530285399425548319),(1582,11437373174605322559519),(1583,1540278906014588953),(1584,10330469444392132485142),(1585,9187325324954648723604),(1586,71335294317890092899213499),(1587,2547993),(1588,11474127033020337799176),(1589,195720318197837),(1590,1612345296145539113),(1591,11437274092114985525270),(1592,11437373174605591011353),(1593,959370086870974617),(1594,8117553783566612283539),(1595,4058770141606545268804),(1596,70125667485961969869537416),(1597,13577312604388260913200),(1598,4706088545755149233812123208401032),(1599,25569361956),(1600,25703579684),(1601,1148557009375559868),(1602,70730351788226115544768659),(1603,1153060607929049276),(1604,486421748863377449),(1605,1135020367473262716),(1606,9445854468161928601775),(1607,34155954870293305093693513),(1608,13577312605488510672937),(1609,1540282755446136857),(1610,9298023808193998979221),(1611,4543794602070552273357612181078166),(1612,128657827389637),(1613,1387139475112796180),(1614,1544788004811014176),(1615,29319919527919613718749209),(1616,881445952104505549421138804742),(1617,2089046),(1618,9298167941526634266821),(1619,1058467972988494019),(1620,3468402264857574424644),(1621,3800452668132514504777),(1622,2810167),(1623,1612349146650828835),(1624,1148554259388391598),(1625,3136275288292529184809),(1626,3449191),(1627,4685968447312394436646),(1628,3449143),(1629,3137847),(1630,12987016787982040137801),(1631,1612349146650828841),(1632,131956429430987),(1633,11363577186163292930073),(1634,1121517267924459668),(1635,9298167940976408666268),(1636,76171182081805395611517137),(1637,113261375897751),(1638,131956026089584),(1639,15385557452095024963620),(1640,959370086870974611),(1641,1612350796187099206),(1642,9372022455321329320094),(1643,15975132595802635272200),(1644,628946084214071732561180844234),(1645,1616854396015837264),(1646,2892119),(1647,8892389092256921264297),(1648,1540314091997552710),(1649,13135225833341125115972),(1650,9372067491317602959518),(1651,4169459615445604016169),(1652,23892369573),(1653,96718677692073663307112473),(1654,495452590168531017),(1655,35560905844590612880223677254851846197),(1656,140754468831293),(1657,2793783),(1658,4685896380920317272089),(1659,99136086636484344456749124),(1660,3481969),(1661,9445872506752915431611),(1662,39881586526911834102938031823738617940),(1663,12101573072443377524806),(1664,58337681405927365620793497),(1665,50583239729188),(1666,3449173),(1667,13577312604387119996969),(1668,14020606462192798892092),(1669,127242910916704578211946521),(1670,42540407629094653052096358730520002736),(1671,139654889685051),(1672,77380661380308926557708457),(1673,119860995194939),(1674,119860996030548),(1675,128657491050555),(1676,11437445232199628939305),(1677,633898146676441619514552549552),(1678,7822248249101095469202),(1680,9445854489604955381913),(1681,139103322218668),(1682,139103053717676),(1683,13134590733973505613865),(1684,131957302050973),(1685,5152348606313429337020037038874793),(1686,139654889898068),(1687,1071985916682657962),(1688,918840439003750548),(1689,1540300898059345942),(1690,119860995547220),(1691,7969898771128894758983),(1692,65289410679062857581273238),(1693,1058450378654703779),(1694,1058467972988494029),(1695,6288121436927327965197215933440022),(1696,7896161310237211942935),(1697,9187383865151929393302),(1698,7121298999197035692195),(1699,8560262138230790037575),(1700,60755311598650549368701076),(1701,108208232837426736717086790),(1702,116560313409685),(1703,1153058407294771353),(1704,1139547610761666747),(1705,1062978717293699247),(1706,9445818464106941358256),(1707,42207654375041741359628526929501814936),(1708,195720653479981),(1709,1724939137335353417),(1710,123159329726664),(1711,102767882015088626289516598),(1712,8744810636617775857818),(1713,954862088324022309),(1714,1153060608599883932),(1715,132507057873052),(1716,139653681938516),(1717,1139541563380416668),(1718,76472638723906814787092635),(1719,76171182108810498217934975),(1720,586854611130726402679532593324),(1721,65289410679062857581273236),(1722,11437373172956055117849),(1723,96717644530288698296016921),(1724,4169459615447751761993),(1725,1085497268340482223),(1726,9445818463007429746864),(1727,9445854489604351049781),(1728,7971868490305941735667032796561412),(1729,1153060609002922172),(1730,970574310128848625043851313158),(1731,8633891473697612832933),(1732,1121502422638174372),(1733,13208377722364716834889),(1734,990912328102305951),(1735,3579091735398232530973),(1736,345766766297031131566828768634408953970747),(1737,1035950524204638402),(1738,1004420376862851223),(1739,122609439637699),(1740,16913350842),(1741,139654889996384),(1742,1085498367852232860),(1743,8892402629444485013660),(1744,131403384914083),(1745,1008928922883293336),(1746,9371954915616207380573),(1747,12617996332615760011289),(1748,959372835851509917),(1749,5152301556430506474412395380015230),(1750,72846562344929316084162736),(1751,2292152470062705267505270049783812),(1752,1071985916682657955),(1753,8560293671679284551816),(1754,8781713157803979694253),(1755,1144037465285902431),(1756,14631256191),(1757,1914090321684652073),(1758,186923486978125),(1759,139654083879024),(1760,1153060606586699971),(1761,1153060608600146113),(1762,139652607492155),(1763,17047437371),(1764,34155954726159423440871465),(1765,1153060608600088769),(1766,193520556818449),(1767,13624737989),(1768,973055027054585144357029019652),(1769,846827762516191716340669808752),(1770,11437445230550093045801),(1771,11843201544227201146905),(1772,34155954870293305429254217),(1773,34155733495852522185236550),(1774,3579078225700204445769),(1775,8855491107651666583633),(1776,1607815856853909524),(1777,1153060604975882388),(1778,15385557452095024963625),(1779,8191340768108593004690),(1780,75264524615086170307109057),(1781,118780540864369113610452996),(1782,1657386792662081613),(1783,5152286700545276938076911628435548),(1784,15347943297296510533668),(1785,11363577191111296720925),(1786,8670983146620136677548),(1787,71637525768281353465749659),(1788,1071986469458256035),(1789,1445688469493293076),(1790,75263786578667493039292573),(1791,188180185631259202587132502020),(1792,623988883263422019092392083603),(1793,8855473088856519991360),(1794,4685909891719199383577),(1795,1333096279584350225),(1796,3394583748519991353364),(1797,9371810782839703584831),(1798,9445854489604955480217),(1799,1153060608600137921),(1800,819747495520706613),(1801,8052849504285466541877236003528728),(1802,12618036865012607672345),(1803,139654687866966),(1804,31057991495132781406228438453275766704082016845828),(1805,51509674140279809521464314950674677764),(1806,1121528811856863385),(1807,139653009899579),(1808,633901768140585071801564307481),(1809,8855473082259450224692),(1811,139650056806452),(1812,1531274456545533971),(1813,11363577188362316185619),(1814,136353267695774),(1815,3434695892943463625697686458919701270797352964),(1816,1116998264529788969),(1817,66498779238544706291056787),(1818,119997989021192406117449752),(1819,1032512117250707799992638709799),(1820,98966449619093),(1821,10920724722354997215240),(1822,1585320401457225760),(1823,120960977551519),(1824,240186664156296376713403080729),(1825,70125851971423153459634312),(1826,1531277205324603421),(1827,66498779297111294199693458),(1828,1657386792661819437),(1829,13245735139544716976164),(1830,112162871140533),(1831,16710942774),(1832,2810185),(1833,16644522109),(1834,1139531116745236628),(1835,990910129816936596),(1836,990910129817329860),(1837,616566683710492424974672396448),(1838,1540282755446284355),(1839,533621239656033187857368314968307694436358),(1840,17047683131),(1841,9187383865151929393300),(1842,11363685279701645303828),(1843,8080606256072827879579),(1844,75264524574546076341141640),(1845,202317723713553),(1846,9371954898027645567102),(1847,1139534415280119956),(1848,1540300897388191817),(1849,1013430327178862740),(1850,8744621485983115149468),(1851,1013432526403125411),(1852,11363487116369768685587),(1853,1396146674501804054),(1854,1008919577906888800),(1855,15033426016),(1856,15033409632),(1857,633893310309008307953239031960),(1858,7890624882221308542132586534797318),(1859,42540448193913860576739585414705561773),(1860,13171484235866900537385),(1861,9445872513348911407301),(1862,104466155413658),(1863,5152182703909684722291474061361210),(1864,9445872493556225515707),(1865,139653681234011),(1866,188573156950054),(1867,4868308207292998783531895990222901),(1868,76169411041232688092774554),(1869,2776769486841584068681763063368541607476928665),(1870,463918595072901142),(1871,1067456478330593434),(1872,138554371817629),(1873,959370087072440473),(1874,1121513417821560985),(1875,138555176730682),(1876,120960977592474),(1877,28413151353713248679927833),(1878,999919527222878402),(1879,4058770141606545367113),(1880,38387564200831634094071849),(1881,1535780805556273184),(1882,29319919527918514207105049),(1883,1058450378587496602),(1884,554662426678488025538321612936),(1885,8191345281054673428652),(1886,75264229467180991491211424),(1887,139104395993269),(1888,3984802995485806985236),(1889,89464679908407982143356964),(1890,5152326320066331323638861588832314),(1891,11363487114170745593876),(1892,11437553318590484504614),(1893,981891382267494525),(1894,1135026965885239442),(1895,968384984049549507),(1896,479136349937748296679004279331625090727940),(1897,1080994217730908366),(1898,106389641527147773230243913),(1899,7221379650771100442851810400665606),(1900,1720506457818644542),(1901,1139516821349032106),(1902,1013432526403297454),(1903,999920078253678751),(1904,524942193923181557990433161362),(1905,1860017436120891414),(1906,8154442768665032343698),(1907,1540282755446136863),(1908,1612358492499927119),(1909,136903425425467),(1911,1008927823371681944),(1912,27985281092),(1913,927851486079336520),(1914,1139531116543770772),(1915,103371644043211582743494740),(1916,986405429537317021),(1917,9187564034978299257016),(1918,96725429056287803458363437),(1919,1148521271623278762),(1920,13577312605487772540976),(1921,111225344864155832655814697),(1922,130305551278274),(1923,28253388836),(1924,1540287703718486083),(1925,767592345487589822659620749368),(1926,851279295821291666),(1927,12986944728738130567197),(1928,106390158108042179646234701),(1929,11437274093764252966950),(1930,136903559659574),(1931,8043739782374401204373),(1932,76473450484245892672528553),(1933,927841590474686518),(1934,77380144799411771832705225),(1935,1153060608600146101),(1936,1153060609002799291),(1937,3800344566896171343913),(1938,139104395993275),(1939,4706088545755149215797724698706072),(1940,9372067506161144250426),(1941,8855500134100294574284),(1942,136901614280841),(1943,995407680587128986),(1944,1067465274222354596),(1945,103372529342778942411227223),(1946,918837140670292132),(1947,1062978718233223331),(1948,954870333856481429),(1949,1139515171880214698),(1950,1117015867520688213),(1951,139653413290086),(1952,574473699433001613256558190728),(1953,990910679572979865),(1954,981897980142665855),(1955,534854781291855223646099546248),(1956,1153060609002922204),(1957,2924887),(1958,4612172439626428358697),(1959,9187451432341821792308),(1960,4169459615997507575881),(1961,990912328102273171),(1962,11363757335096391540756),(1963,986391685037899923),(1964,7890743734137888493133911598088196),(1965,23478146808224270729479845499908482669856735699097),(1966,1148557008301629628),(1967,1148557009375428795),(1968,15237402452140289875993),(1969,139654889635892),(1970,1062978718233223341),(1971,41377110003993686361746171522268536984),(1972,8228243272802323906747),(1973,70126220762172394527023240),(1974,5192893617573557357036902855041192),(1975,1062978718233215141),(1976,2515256503451195956328201246081028),(1977,1135030816122560571),(1978,7822239234750920949799),(1979,614085967338297850455674658953),(1980,5152326321881675633142842877763758),(1981,8080592741425252499626),(1982,120960977461407),(1983,139650057068596),(1984,139653681676340),(1985,8670983146620136554655),(1986,13245334258707493216329),(1987,1139547610694770881),(1988,1139513522210029631),(1989,139654890127472),(1991,927843789497942074),(1992,12483280954),(1993,1144053409748197562),(1994,17047716058),(1995,8707921659766498492578),(1996,17047683290),(1997,139652607492221),(1998,139654889947262),(1999,628946083992472085405134463034),(2000,1144052856837652626),(2001,14093884489946221781047),(2002,986405430141468826),(2003,123709890928812),(2004,8302025742198999892116),(2005,954871434978828435),(2006,842268249215500451),(2007,7971749568271295158981466295238660),(2008,1067456477927940244),(2010,970579147049783346803205341190),(2011,121510733455532),(2012,990909029500002451),(2013,815246651786821780),(2014,616558220159672806966648078482),(2015,1139532216055341243),(2016,139652338770006),(2017,5152326321881675633140641572356259),(2018,139101912670395),(2019,65893504672012992762839186),(2020,1153060609002791125),(2021,9445872508952072913077),(2023,1121499673456353443),(2024,1139547610694721729),(2025,29231292870764793461557929665670218224916441907204),(2026,1153060608667197621),(2027,1153060609002741941),(2028,14631256171),(2029,1139539911093215405),(2030,8670969634721742938284),(2031,112163139592373),(2032,633900563900765432433706762409),(2033,8191327264457946112150),(2034,1013427025690697876),(2035,193140408490553001469529890822),(2036,7600954881358488158366),(2037,633898146676441610717519790248),(2039,1144027566728003710),(2040,96718677547956825762471968),(2041,5152326321881675633140641840980141),(2042,8117540287061783961752),(2043,93700901641122295193231401),(2044,138554572267632),(2045,7010591510958125162646),(2046,1148557009375371445),(2047,70125519893996081396629640),(2048,14314961658515886014504),(2049,6653085965131176729224162281332806),(2051,76473229051235223052034201),(2052,8560212598639050645640),(2053,8892402629445357707420),(2054,1053963273782206618),(2055,1153060609002479789),(2056,9371810785588482990238),(2057,102815747006615),(2058,72846562340426815028764842),(2059,8892402629446632571036),(2060,1135020367473262719),(2061,1144052857643057310),(2062,1144027566728003709),(2064,986391134141128853),(2065,1139534415481282748),(2066,16913465451),(2067,16913465578),(2068,125737435788852380123512885),(2069,1139540462862434491),(2070,102767992781118716714647644),(2071,122608030015637),(2072,16913350783),(2073,17047716074),(2074,64080005230591513344573586),(2075,17047716088),(2076,628950013665729859171968057531),(2077,628946084214071732561113546947),(2078,64080005230593712703373458),(2080,71333744647247422305935524),(2081,5152316418058539410215648904888446),(2082,999919528095088794),(2083,8855473093253559672903),(2084,5152326321277028174812952854331476),(2085,4685954936513512529990),(2086,5152356033651507408396471498244220),(2087,628943059907026603956870455354),(2088,9372081019710214209631),(2089,139649251500072),(2090,623991299749885082857206480954),(2092,1121499673456353444),(2093,8191327264457073377426),(2094,534854176828936405283429826696),(2095,77077507286426321207722147),(2097,129758144225455),(2098,8892389113150192591044),(2099,102265185853589),(2101,1067459227311104173),(2102,4612172442925030350889),(2103,846776247090618516),(2104,17047568570),(2106,139654621642938),(2108,1116998272918429749),(2109,13208377722364716572713),(2110,628943057840675982739585441860),(2111,16913465403),(2112,16913465530),(2113,7748509418306077183937996963962974),(2114,128655746392128),(2115,633898146602654643219580125360),(2116,17047683258),(2118,788225053955530915),(2119,1013430877135560858),(2120,1144042961233002642),(2121,767598994579597709721581092926),(2123,17047716026),(2124,77378779596215884910551200),(2125,59485184131473332103568816269303087108),(2126,1144030867007455301),(2127,1135020368278700190),(2128,103371644043204984734203962),(2129,990909029164687507),(2130,589330793994154389098380648603),(2131,968384434159239314),(2133,990912328102264981),(2134,4178627041120646882134491092492329),(2135,1062978718233108643),(2136,8781713157804248031390),(2137,1116998272919437369),(2138,7084387493899240202298),(2139,139654083772475),(2140,626469599635503999223128817820),(2141,138551351042112),(2142,846777897163530409),(2144,8781713157804113813660),(2145,1121520017039073476),(2146,1148547663123570861),(2147,105563922063512),(2148,102767992781118716714647620),(2149,17115575191170419306506276129692844036),(2150,589330793994095836804391616658),(2151,9408902456310104449197),(2154,1080990366889402479),(2156,129758144315567),(2157,16912957567),(2159,12986944727638283395101),(2160,65305464941300537891191145429626650628),(2161,986400480124199067),(2162,103371791617131180762841143),(2163,103371644043195086847918174),(2164,9335110969269954240684),(2165,1058469622255935695),(2166,5152326322788185503389830497353930),(2167,846777347407683748),(2168,990910679572783257),(2169,990912328102043799),(2170,1144050659828088927),(2171,918840439003750564),(2172,1013430876733087897),(2173,1013430877136019658),(2174,1121520016971964612),(2175,75263454537274165730443410),(2176,76775645045663053291045066),(2177,3992146480557568908460976695281067470172061700),(2178,1121524412467937428),(2179,5152326320066700285549632944062524),(2180,1121524412468011156),(2181,1080994218401947820),(2182,623994323835375601401323315324),(2183,8117553799512148492474),(2184,24025817095),(2185,5152326321881675633131296193470610),(2186,959372836052836505),(2187,8302025745497400500383),(2188,71335294313368899676373162),(2189,8670956115124821655739),(2190,1612358492499599401),(2191,8892389117548641870029),(2192,16912474129),(2193,1139540462862434485),(2194,999919527357014173),(2195,8892389109851255054537),(2196,8670956115124821647541),(2198,8670969634171584471212),(2199,1148557009375551707),(2200,71335294313372198815359139),(2201,72846488553452171605598395),(2202,121509726486677),(2203,8707921669113622519971),(2204,345766932572277063946007733380131344072830),(2205,1071985918628880557),(2206,77379554359467530467483801),(2207,71335294173751263377039523),(2208,8892393622247377756318),(2209,842274297536159913),(2210,67103500542409780936261790),(2211,8670956115125022998715),(2212,138551887913032),(2214,855787295844196525),(2215,40047719724170117953834380880804102340),(2216,846779546028302490),(2217,2509049960989318357028),(2218,1058449279075852442),(2220,584378731015118026148848926885),(2221,8892389109850718036131),(2222,990909029500231833),(2223,626470505776470891033460605081),(2224,138552827437142),(2225,77379554490088964776108233),(2226,55617229322867031479206024),(2227,1139539913106489500),(2229,139650460008573),(2230,115457101741641099574255671),(2233,55617340003330373889319048),(2234,990909029500354713),(2235,1153061709319774427),(2237,1148557009375420603),(2238,58337681405931763935813792),(2239,1085496717511090332),(2240,7969853728537095381128),(2242,9408979024653212934203),(2243,76171182144862937220243660),(2244,1071985918628978861),(2246,1076474123549687954),(2248,8191340770857976283292),(2249,1008911880453079195),(2250,76472749431399451878441118),(2251,767595366990482119991082410043),(2253,4612194957624565211177),(2254,1135039063399309484),(2255,9372081028500267327591),(2256,1035932929870848162),(2257,42208100627667102953230755952558030933),(2260,34156213174254880730775625),(2261,1139547611097424053),(2262,190087290021016291847385518943293379721780930613305385),(2265,13577312605488443564073),(2266,554661822510762136254502723648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a64373870f1d5d 0x300455248b98d9a 0x311c4738b731172 0x50c0ae8549152e) (w 0x1eec3df82790756 0x2a5486d85e30fe2 0x9f45558a9905aa 0x13cc0f28a9682bb)) (q (w 0x2f2c757910b09ee 0x408c38786cd04f2 0x178c7c38c2f186e 0x3e3c0ae87ff21b6) (w 0x106c54d8a991556 0x18a4313862b0c0e 0x18a479f80dd003a 0x59a00ec0dd003a))) (q (q (w 0x1aa43cb415d825e 0x1a240cf41e58686 0x46143038d8f0f52 0x16b4730879f1656) (w 0x2c345538abd01ba 0x3fea0cfc01d15c6 0x7d45cc441b865e 0x3174789856f0a93)) (q (w 0x2c7a344cb4f184a 0x41fc3f187a91c1e 0x2a9c1dc819e8e1f 0x18a4844419f803a) (w 0x37600e80dd033e 0x389a0cfc6cd0ec5 0xee63b688292356 0x2ea44ad8c5b0ded)))) (q (q (q (w 0x219c5b9885b1152 0xc4c44788911972 0x31c237bc2b31a32 0xdca45ccc93195a) (w 0x1db4414495b8f4a 0x1e9407e8a3e9053 0x42dc179848702fe 0xee43b68e271052)) (q (w 0x387c06e800d1dd6 0x137454540fd8eda 0xbce34f884d0f42 0x46b43668f790b51) (w 0x42dc6c8905305e6 0x389c4148be51746 0x37400683b90eda 0x23643b68e1f01fa))) (q (q (w 0x35ac83840fd8eda 0x3f63b980fc85e7 0x426a1dcd1ab1d4d 0x32d4699856f08e2) (w 0xf0c3e4894d1852 0x2a943b68aab0e0a 0x343038a7b0772 0x2a7c54a89ed12da)) (q (w 0x3f453087731536 0x23c43aa40fd81ba 0x29bc3cf8b190fba 0x3f455088c91542) (w 0x1db471340fd81ba 0x3e1c45943b994c2 0xfac3b68d0f0b53 0x2bda3aac76d0b52))))) (q (q (q (q (w 0x1d541dc4829a2c2 0xc5c06a89c88773 0x297451f8f3303e2 0xee407e47559526) (w 0xee672980fd81ba 0x403c5b18fcb115d 0x34f440c48af8fbe 0xba43db82e91167)) (q (w 0x110440748c991e2 0x14bc0f984af0dbe 0x364231846f0a4a 0x2ea478785d10c9a) (w 0x309447b85710ade 0x155446a8bbb173a 0x22ce45987c291b3 0x30c5a388d90b86))) (q (q (w 0x2654464804b014e 0x323c56889d1142a 0x2af445c8a3b164a 0x1c2414748d9954e) (w 0x1bdc0f8888f06a6 0x28541598ff71b92 0x2a3c1db8b1713a2 0x2c5c22c88d8851f)) (q (w 0x2af445c8a3b0676 0x433a1a9caa715c6 0x11662d88b630f66 0x131c6a480a30b7d) (w 0x401c1d488190dc6 0x81c49546e38676 0x2e40618b472162 0x32c43e884590dc6)))) (q (q (q (w 0x29641a986370c72 0x2a3c45c8a3b051e 0x1ea458f8b79157a 0x2c3458b8c8f15a2) (w 0xee459588af164a 0x2bcc06e8a75154e 0xa3e3bc80fd15c6 0xc546388c6712e5)) (q (w 0x1edc85e4353833a 0x30c5a388b316c6 0x232405383531476 0x11665478abd154e) (w 0x102423782b103e5 0x216c4548dbd0ae6 0x2ac0588bbb16e6 0x222c44788911972))) (q (q (w 0x67463880d506a6 0x1164185833b1476 0x2c5c4e88a15132a 0x2a9c54783b7164a) (w 0x20b47da40b1957a 0x2eec5b98dbd197e 0x222c447837106de 0x2c452c8ff71b92)) (q (w 0x274450a8995151e 0x2af45928aa7162e 0x181c30886150ef2 0x1ea458f8b79051e) (w 0x2cac4578b0d15e6 0x29d45718aa70772 0x82a058c0fd01ba 0x37611b82330526)))))) (q (q (q (q (q (w 0x3f455380b11cc1 0x3f43878aa68163 0x2c607e90890162 0x3f600686291c4d) (w 0x41c2147cf730019 0xa4e2f187f11e3e 0x3f40068629051e 0x1e5c7968f4081fb)) (q (w 0xa3e3fd859f0a8a 0x34314829307d5 0x3d1a006c0fd14c2 0x1e6454840fd8b46) (w 0x1334892917e8527 0xdc62a882d886df 0x276468288810fca 0x2c442e98e09143a))) (q (q (w 0x13fc48943b995ce 0x193426f80210a06 0x262c16c40219956 0xefc789888b17de) (w 0x20ac308883703ee 0x1ec41bf80210dc2 0xee447c893f0ba2 0x2bdc1868e090e22)) (q (w 0x174c50e89d9133a 0x865738b1106fa 0x841bfc7731525 0x1e6439c8b1b1582) (w 0x15221dcc76d0043 0x3174789856f03ee 0x341465c8c291c52 0x1a240018e1a88b3)))) (q (q (q (w 0x14d40a588d5169e 0x1f24389883711a2 0x253432685d1077a 0xf0c655845911f2) (w 0x432c2b74459861a 0x30a462e8f1305ee 0x3f72281c30d1972 0x1f2437f8d9f00c6)) (q (w 0x24c40db8503129a 0x11642e18b7f194e 0x27544cc87390786 0x1dcc54841b79432) (w 0x2afc8289031036e 0x2cbc5878b1915ca 0x1db405883b915ea 0x2920dbc76d1ec6))) (q (q (w 0x276c44c8e8d192a 0x15e42e18e3f099e 0x2864548903108b2 0x2b9455f899913aa) (w 0x2bd45978b0f1632 0x1dcc30387390042 0x190c0c281890316 0x3d8c058876d036e)) (q (w 0x116454840218eda 0x2cbc57a87390ee6 0x27544cc8abf161e 0x45fa0c2d0511432) (w 0x6142e185bf0262 0x2c645729031099a 0x1db405883b9165e 0x863b68f630042))))) (q (q (q (q (w 0x843f7874d1e41 0x1cf45f140218162 0x24fc4828d0519c6 0x174c1be86db0f62) (w 0x276450e8ac11652 0x6163cc8d9b15ce 0xf1c41b8e491055 0x249c4a68f11077a)) (q (w 0x62e489847111f2 0x93c5fa84cf0d95 0x133c0a041b78e56 0x1fc31c89d70773) (w 0x2daa22cc1370af2 0x11620dbc1b70272 0x6f45ab445987ce 0x141c46a86b9173a))) (q (q (w 0x2d46c78e45101e 0x2cdc6d7886f1162 0x3282281c5290e02 0x6f40008687181e) (w 0x233c25c86b90476 0x20cc02e846f10e2 0x140c30a8d8f1226 0x1d0415882ab0a52)) (q (w 0x1dcc14941bd8e86 0x32d44ff8bfb170a 0x62c238846f1852 0x2cbc8288d8f1226) (w 0x275450c919f164e 0x2c645728abf1332 0x1db46cd818515ea 0x1db453c41858042)))) (q (q (q (w 0x61453b87990973 0xe961d287ba830b 0xdc01980351d39 0x212c4408388806b) (w 0x5d47f343899a0a 0x193c424895501fe 0x5d60ce80b3180e 0x1a1c22380ab1675)) (q (w 0x19e44b98c930a16 0x24144258c29196a 0x336c6c540ab81aa 0x2a02283c7010a62) (w 0x14d67d1850b8ee6 0x15261e1830d1c35 0x2ffc774846f0a16 0x14d44a68cb9196a))) (q (q (w 0x184c55789f912f2 0x30b2285cae10e0a 0x142c57345359d12 0x1db456b8add15b6) (w 0x1dcc546450b8042 0x11c423785518a92 0x264465c8c290ade 0x1dcc41e46899422)) (q (w 0x1aa40bf82b88dc3 0x38f41bc81928573 0xae451c819d1aee 0x121c37087c90e26) (w 0x27344c88b0b030a 0xb4c58a8b29077a 0x37fa0c9c0210eda 0x2e5c62c848d04c6))))))) (q (q (q (q (q (q (w 0x240c5dd88c50cf2 0x112c48f88e311ce 0x64c8238acf0ade 0x23e44a687a1163a) (w 0x2ca410686891152 0x363c58a8a111322 0x1db42858b0b05a6 0x111c2a841938042)) (q (w 0x32e465a867d1dd2 0x74c5088991120a 0x20b4455863084c7 0x15bc6de8cc30d06) (w 0x30945e4886b110e 0x2404484890b06f2 0x74c18c8c2d1912 0x137c2728b50891b))) (q (q (w 0x1f2424682650dca 0x23e44a687a10dc2 0x2c543d782631152 0x363c50889911652) (w 0x98e18c8b0b05a6 0x98c6238f4b172d 0xb4c0c98a5703a6 0x1db40c28021162a)) (q (w 0x169461a41938a16 0x1b3c51f86790096 0x83450e8b230712 0x241460286a9090e) (w 0x1e843b98a8a84c7 0x2ea44828c05170a 0x32d4342846f0d0e 0x2832132cc290ae2)))) (q (q (q (w 0x98c30982650f42 0x32d4426868508c6 0x28741c48a3e84c7 0x32d41c4910284cb) (w 0x37344948e6a891b 0x8343428773091a 0x1c146148cb51752 0xae413286131a66)) (q (w 0x24146148c0504c6 0x6f2131c487041a 0xd44ce8b230d9e 0x21347358ded1236) (w 0x26340c541bd924e 0x6f430987a11b1e 0x249c01a884d1cd6 0x25544298570837b))) (q (q (w 0x99406a837e84cb 0xaac0ba448d947e 0xc6c3a087430c92 0x1924603884882eb) (w 0xaac023874501fe 0x20ac4168837104e 0x18440ce831b0166 0xdec01444e58c2a)) (q (w 0x5d436f84e50baa 0x67418d80351bda 0x2eec6c040298c22 0x3fc42484e59206) (w 0x2cdc41b8825008e 0x184430a80290e12 0x2cc18d819d091a 0xd44ce8a1d147e))))) (q (q (q (q (w 0x9944ae4029841a 0x363c1f1818b1142 0xae401486130e0a 0x22a447c8927037a) (w 0xd442d6848704c6 0x843b681850162 0xa62858193006a 0x29fa023c46d19fd)) (q (w 0x11bc5c280ff8ee6 0x2b546998bff17f6 0x30140448ba9008e 0x24144618c29196a) (w 0x2ff41458c1e84c7 0x240c5dd8b9d1b02 0x184430a88c1117e 0x287456a8c8f008e))) (q (q (w 0x62a023c035133a 0x363c64783e312ea 0x23e402386130e0a 0xd43b6802904c6) (w 0x22aa014c50b0326 0x326c6c082150166 0x241468288651102 0x1b7c04a426383a6)) (q (w 0x98c49385351bda 0x2566c783190566 0x21ac2b78683041d 0xa2e480890b184a) (w 0x1cec4168d850ca1 0xa2c6168d271ab2 0x363c04a87090e0e 0x98c47c81d3006a)))) (q (q (q (w 0x2d8a04ac3190566 0xed43e18d3b2086 0x192c205840906d6 0xc6429a87450d9a) (w 0x437c416428b8566 0xa2c38487ac891b 0x1ad404a86110c2a 0x98c4548927037a)) (q (w 0x287452e83190566 0x1ebc1a885ad133a 0xacc1314095806a 0x1dcc52141bd8632) (w 0x11bc2388549037a 0x32e430987051226 0x278418c8e06837b 0x24144328c05037a))) (q (q (w 0x11c2438094837b 0x23e41f1818a808f 0x1c146c78c8f037a 0xa460980470c26) (w 0x1db40c280b1006a 0x2c426581930a16 0x99406a8e4e8053 0x1e8458982b9146a)) (q (w 0x2c1c58d86131596 0x20340e68b96808f 0x39740568045104a 0x30a462c85570922) (w 0x112c4828d051186 0x1f242008744812b 0xac436f8c7a837b 0x6f4386870b173e)))))) (q (q (q (q (q (w 0x25347888651032a 0x14c404a88f9124e 0x271c4c4820d008e 0x2c1c58d86131b1e) (w 0xc47d78826808f 0x349c64d82150166 0xc6448288651102 0x36ba04ac2b303a6)) (q (w 0x1d1464883c50dbe 0xacc30983c70f92 0x1942131c94d124e 0x1b7c39d8b9f032a) (w 0x6541bc88e084cb 0x20944138837105a 0xc6450489c71312 0x3b1c2ac428b94a6))) (q (q (w 0xa2c01880b312f6 0x213c4358887042a 0x24244858c251792 0x1c2c132867b1202) (w 0x23e478882630e1a 0x271c4c480951152 0x2c6c3098d8f1412 0x294c15981d30632)) (q (w 0x112c0e98f06812b 0x1c3438582648517 0x249c1318f1118f6 0xacc04a828b11f2) (w 0x184c6c7804714a6 0x26244e38b071636 0x1db40c281930052 0x2bba014c50b0042)))) (q (q (q (w 0xe2451740478f42 0x25657589fd12fa 0x8d474d826f16c5 0x12c1a3817f0466) (w 0x2b1410686a9012a 0x2bc465a8bfb03ce 0xc204acaed15ee 0xb8441688271986)) (q (w 0x74c1598d27042a 0x356404a8a4d0632 0x25f448288651102 0x3c5204acaf113fa) (w 0x2bb457b87051f46 0xc6c204419395e2 0x36bc15c83c5145e 0x192c36786df15be))) (q (q (w 0x135c3a287430c92 0x37b44df89fd12fa 0x18645788aed0e0a 0x98e5758af70c2e) (w 0x12c2d28e431d35 0x9c0ba42658d52 0x14941328a2f0636 0x66c2ea837b0ca6)) (q (w 0x1c144df89fd04c6 0x23e44548af115da 0x185c303820d124e 0x2b1404a894d0326) (w 0x3c52013caeb15ee 0x6140138a4d09ba 0x1db457b87050a16 0x840148af115da))))) (q (q (q (q (w 0x203473c8044804f 0x1f0c415882706d6 0x154c2e185d51bd6 0x33fc24881cd08ce) (w 0x341444088c3172e 0x2562258531120a 0x249c47c81bd0ca1 0x438426b4175929a)) (q (w 0x5d430c8617166e 0x23e449387450556 0x241462880948327 0x1b3436e86df0326) (w 0x1c1401385311ea2 0x2bb45758af715e2 0xa44be89fd137e 0x142c010876d030a))) (q (q (w 0xa63b98a7c804f 0x32d46998bfb170a 0x2564f889711852 0x242c0c9c88705bd) (w 0x6f60ea8d5904ba 0x6662ea81990c9d 0x6f614081bd1025 0x227c1c38ba50051)) (q (w 0x6f43a186df1066 0xae451480b30332 0x3c443d087c91572 0x25447c8927129a) (w 0x1ebc0588351041a 0x46d44f88971030a 0x184c489846f08e2 0x2ad43b68ac11c06)))) (q (q (q (w 0x2adc0108abb0a16 0x2052014c0271562 0x7ac4178b3701ae 0x36047228d33223a) (w 0x30a465a8d591a4e 0x11bc23889051a0a 0x36ba04ac6131226 0x2f246998e4502e6)) (q (w 0x242414082af184a 0x30b43a087431202 0x2dcc4188f5881af 0x5c469988e711d6) (w 0x38ac406417182e6 0x243c48b883517de 0x2cdc88e81ef050e 0x20ac44f838702e2))) (q (q (w 0x11bc238882d1066 0x5c60e986131226 0x193c46f81490325 0x5c405a85d51c8a) (w 0x3c443e480d70dbe 0x25447c8927129a 0x184c0148a4703a6 0x26d44f88abb1c06)) (q (w 0x2ac45608ab512e2 0x2c41a88027156e 0x843b681850f5e 0x1dcc52f40278a16) (w 0x32d46998bfb170a 0x11c44b289e51852 0x3c3c0c5402988de 0x184c489802911f2)))))))) (q (q (q (q (q (q (q (w 0x298c5398a791c46 0x29bc5348a6714da 0x9c4f289ab12ca 0x1a12010c0210eda) (w 0x73c10a402788de 0xa6412882b0062 0x25659790511f45 0x20ea06bc855024d)) (q (w 0x2882093c8c51c6a 0x24820a4d0e520f6 0x4c410d41719ea6 0x2ab20b9ce4d00d2) (w 0x1bb46b841858a0e 0x7740c5cb631822 0x9dc7f98fda8327 0xb9a0c9c19303be))) (q (q (w 0x23c40c981998f0e 0x3de46524193872e 0x133c66c903b21b2 0x73e6cb8642837b) (w 0x467427b8ca71c7e 0x6f626781bd0dfa 0xd5c263913505d1 0x4e47ee84eb0b82)) (q (w 0x1bf48ce8b9083d7 0x22642638e4c83df 0x7ac15486432202 0x3e8409c81ef2232) (w 0x2c419e81dd037a 0x9d47f98360842b 0x8540ef83cd04ee 0xaa488042158162)))) (q (q (q (w 0x3e8409c81ef0b82 0x39341c984c7037a 0x98e5ba806884bb 0x1e47be8735017a) (w 0x93c1fa81bd0102 0x5541b383630492 0x97417382ed067e 0x843b98193042a)) (q (w 0x3fcc8ac41bd8162 0xd9c0988b4721fe 0x541cb8f3b1f9e 0x4434597421584a2) (w 0x1ec42e98ae684bb 0xdac12e8c7f0f32 0x16f409b8cd51a76 0x46742768b9517ca))) (q (q (w 0x1dcc8ac8f7b0d9a 0x9440e481d903b6 0x840de82151b36 0x2f947ee426f8162) (w 0xe4c1ca86af16c2 0x34ba140c0b120b2 0x1dcc104829f0542 0x9bc7e181c70502)) (q (w 0x2c401081bd04a2 0x1ec03c8ce4837b 0xe5c0c583d71fb6 0x77c13a8f568317) (w 0x36542e0426f879a 0x393417184c7014a 0x1db40de42818272 0x45fc0329128837b))))) (q (q (q (q (w 0x2a42143c01307ea 0x28fa04acabf012a 0x193c3cc8ac1033a 0x23e44a680951d02) (w 0x120c0bf856f1852 0x13d437f899308c6 0x181c44c8e4d16ea 0x20471f81410b86)) (q (w 0x6f48d580b1050e 0x4052145c4cf0042 0x3e82154c71d049e 0xaa43b991ab0516) (w 0xa2e0588021037a 0xae605c80df0149 0x4e40528d951c01 0x3d5c44c81ea85c3))) (q (q (w 0x20415c82e105ca 0x1abc39f41eb8272 0xfd40078c7506c6 0x1e6479942e38272) (w 0x23545da8c25012a 0x181c69683578aaa 0x31942e086ff0b86 0x58437484c7202e)) (q (w 0xb8482c8f35014e 0xb8c04082b903d6 0xcf466f828b0272 0x6f415487732356) (w 0x292a0f5c0b10042 0x2abc5738a8109ba 0x29c613828b95ba 0x1a8c5f88787134e)))) (q (q (q (w 0x1bfc4c984630906 0x1f54726901709ea 0x77c16686071132 0x2042e182ff0282) (w 0x3e8426782871c7e 0x6f415487732356 0xa1e0f580b10042 0x170c30383570515)) (q (w 0x405c7a985c10dfe 0x29c79a8067098e 0x4e415c82e1017a 0xa2e15482e30102) (w 0xd8c1668bf11ef9 0x1e1c140878b07ae 0xae417080bd0516 0x4e4171826f0102))) (q (q (w 0x1dcc15481eb050e 0x840de91ab0162 0x2563cc8094817b 0x4dc1b3915b1c99) (w 0xaa480a871b0022 0x1db405e41eb84a2 0x2c401081bd03d6 0x16e40e789da817b)) (q (w 0x304427b84ed026e 0x7745b181730436 0x5ce058839720b2 0x19c03183cd1f79) (w 0x1f220dec21b06ce 0x2dec5a641cf86ba 0x155461388db08c6 0x2c1c5288b0a84df)))))) (q (q (q (q (q (w 0x29745ce907a8503 0x235458d8b231526 0x9bc2aa861305a6 0xa043c389a7014e) (w 0x1ef403d85c30b6a 0x3cec13b83f51822 0x43fc0e483cd03be 0x41240de81370262)) (q (w 0xe5c05e81730ee6 0x1ef20b9c0b10042 0x86c6b082690332 0x2f40b981391eae) (w 0x5ce0588021072e 0x40ca0dec613039d 0x6f20b9c0bd02e6 0x70c79d83b51902))) (q (q (w 0x1b3469490ff0392 0xa0405e80151822 0x2c41cb8fcf0ee6 0x43fa137c1730042) (w 0x542f78b6303b6 0x2974426890c8503 0x2c6c5608b291526 0xa04608826f0d9a)) (q (w 0x841cb8fcf0ee6 0x40cc0b980bd0162 0x40ca0b9c76d017a 0x840b991ab017a) (w 0x46ac10a40bd8eda 0x2c48b091ab0326 0x11c05e8af70042 0x863b680bd15ee)))) (q (q (q (w 0x20dc01482af1055 0x253c7228f110796 0x11c45dd88fd10d6 0x243c48a891716e6) (w 0x33b448980d501b6 0xc3c0f889cb0d0e 0x5fc66482648053 0x2fbc4288e2e817b)) (q (w 0x5ce64988e311d6 0x28f401480bd14b5 0x2b4c3b9829302e6 0x2754593919f191e) (w 0x266459790511432 0x2c41a88b1914ee 0x20e2014cd2d1b36 0x11341c2838304fe))) (q (q (w 0x3824308861511b6 0xc447558c4b101e 0x1b6c05e8a3f0166 0x2874594850d1526) (w 0x2c6c762899d13b2 0xd443b9879914f2 0x34b401485d30162 0x1db40108f871b36)) (q (w 0x184c5fb81bc8053 0x10c41da818f0167 0x27ec2e183910852 0x5246e9417f8fe6) (w 0x30a465a8d0b1abe 0x6f4059894d1a0a 0x2ce1a283430c26 0x2cc4a68c2921cd))))) (q (q (q (q (w 0xd143dc83b5037a 0x27ec2e1861302fe 0x129459f40b38fe6 0x353c3cb905d13de) (w 0x3c47778fef0b4a 0x10a421883d307a2 0xe441368f5704ee 0x30bc5b182730656)) (q (w 0x28fa0a4c7f313f6 0xd0c1a28a5d18aa 0x29e428681490616 0xcac2e180290166) (w 0x27ec6178b6304e6 0x35a401080b10fe6 0x40cc0148bd90052 0x1ee44fd40298052))) (q (q (w 0x2a440b98a3c8167 0x1db401441499432 0xed461485128053 0x55451e8b411926) (w 0x7c41da8cb682e7 0x2f41e68a5b06c2 0x2a448cf89df02e6 0xba46c48b2f20a2)) (q (w 0x34b419c80b10716 0x2f601080290b52 0x236c5bd8be31f15 0x72405e85d30aaa) (w 0xe2c17480a71b12 0x34b46cd83390162 0x1dcc01080290b52 0xa401085a9118e)))) (q (q (q (w 0x67c33c40298eda 0x240c16586a50dfe 0x112c471905519da 0x52470e8ad31086) (w 0x1ff453b899920a2 0x4dc3cc9138817b 0x3f742dd86eb071a 0x34ac6868ca706de)) (q (w 0x1ff416586a50686 0x1e6456a4149986e 0x38743cc875482e7 0x174c655814902e6) (w 0x2f0c70e8a3e82ff 0x2a4c0e9830f1816 0x5fc3098a7914ba 0xd4405e85d30292))) (q (q (w 0x1dcc0108c370162 0x34b405884cb0052 0x2f60148021186e 0x281c2a38bf30361) (w 0x4dc6bd876b0862 0x19c03186eb071a 0x34341b78fdd0b76 0xb2c35283431a56)) (q (w 0x231a0bfcc370ffa 0x840148c37017a 0x840148c372066 0x5fc1e640bd8eda) (w 0x362470e815506ce 0x5fe19c838b05d2 0x410a0c9cbdd15a5 0x5240ef86eb0f32))))))) (q (q (q (q (q (q (w 0x30dc0f5817f0326 0x52619c838b1b12 0x5ca0bfcd870799 0x55470e819317ba) (w 0x30dc0a4817f06ce 0xa43fe8c8d1b12 0xce4058838b05d2 0x30dc69680bd0042)) (q (w 0xd82014c0210052 0x1db401440bd879a 0x45847c380468053 0x1db40148af70042) (w 0x11e67d83a48043 0x8d20a4c2790765 0x1dc40104173852e 0x73c3d0868c8043))) (q (q (w 0x2a346738a4282ff 0x64e52f8a8b14fa 0x67e18683131481 0x1e8458984dd14a9) (w 0x294a0c9c35d0326 0x42120decb152366 0x6f458941938326 0x32d467c8685156e)) (q (w 0xd740bf894d129e 0x73e50382d0837b 0x43543d290b50f91 0x291426e8a7a842b) (w 0x13bc2a54265952a 0x28f2137c4b30962 0xdac8a942818f32 0x2b4c2259054850f)))) (q (q (q (w 0x17bc601428b95ca 0x1d8414b82cc855f 0x27ac54842978ed6 0x2c6453b8abf14b6) (w 0xb868a8836685a7 0x80411a42e38262 0x2ce3f980b28657 0x6ba1abc20b0469)) (q (w 0x19c433591170b46 0xe6c7e284f31712 0x178c64383a513f6 0x2041dc436f8fe2) (w 0x15e403c438380fe 0xe1e1c1813709d6 0x2a4a1c4d1a31631 0x4dc847438d8526))) (q (q (w 0x92435783668727 0x3cbc81983a59fe6 0x4dc2dd85e11766 0x2b521d9c02106de) (w 0x1e6458d8af71d5e 0x120a1dcc6cd0dfe 0x11844d98993231a 0x3e842678ca70bc2)) (q (w 0x2ecc3578f648797 0x3f0a200c4cf194e 0x445b28d5304ea 0x16e48758fdd0796) (w 0x16d4364446196fe 0x129688d8f2f0d5e 0x3fcc1d28df71365 0x9242528cd507ea))))) (q (q (q (q (w 0x40cc23085e11766 0x841b783b30ee6 0x44c41dc8d2e8767 0x843238d2d0712) (w 0x329c7d082510b5a 0xee45ca446196fe 0xf4480d84cd2226 0x329c7d0846107a6)) (q (w 0x34b41c483b316fe 0x16b4010864706de 0xf5c69d83ca88c3 0xee48c343cb9766) (w 0xf4480d8d2d1fe6 0x2ecc1c783cb07a6 0x191c69683890bc2 0x841b784610b5a))) (q (q (w 0x168c08c43b38766 0x8da08cc345035a 0xecc81943b98092 0x11a1d9c02106de) (w 0x3d2c62443cb8fe2 0x2bdc56a8b29188e 0x34b41c487991636 0xf2c2d686470713)) (q (w 0x11861d986070042 0x2b1453f8ba51455 0x104410e8e9718a6 0x87667e8905196a) (w 0x5fe10e894d02fd 0x8143cb82290235 0x42440088193068e 0x16fc1ac835b0c06)))) (q (q (q (w 0x33c0bf85a31b82 0x3f142768f53138a 0x1eec1b5839b072e 0x120c31587f10f7e) (w 0x2ef43b980210c4e 0x40cc1d9860708c2 0x178c1c4417f88c2 0x181c32385ad02fe)) (q (w 0x30220bfc0210766 0x3f2102c7ff068a 0xe2207ec345035a 0x181c32385ad13f6) (w 0x841d9817f0ffe 0x8a615d9098843b 0x17842f18bb32036 0x5fc3ff821d0cae))) (q (q (w 0x841d986270c56 0x3600e800c82ff 0x5ba00ec02102fe 0x3fbc78d88e90c42) (w 0x24d46458939020e 0x23a4109897e82ff 0x24e477988cd1e36 0x150c4c34213926a)) (q (w 0x1ea10ece4d072a 0x2dfc12582411d76 0x19c486385ba8497 0x29e45d28a3e8577) (w 0xe265738af71526 0x3a621d9c2950ed1 0x13ac076818d0342 0x1a9469087731e4a)))))) (q (q (q (q (q (w 0x28f20c6c1370ff6 0x2bd45728a7716e2 0xa4e14987990343 0xa4c054c0a914f1) (w 0xd9c330836b0f2e 0x3e0c16382491d0e 0x34843b98f250b76 0x4dc04087fb0d4a)) (q (w 0x8400e818d076a 0x10463758df4831b 0x1d8c136814906cd 0xe4c2f28bb3058e) (w 0x4dc3528f250ff6 0x84040818d0e6e 0x5241b0418d803a 0xb1c6be826d08c3))) (q (q (w 0x14f415d85e51766 0x3c940c683f502fe 0x1fec3528d210ee6 0x3a1a0c6c021003a) (w 0x16ec5d98661058e 0x2f72252c081026e 0x3aec49b88f3043a 0x34740ee81d91766)) (q (w 0x1e5c25283f509d6 0x1dcc792818d067a 0x743fd86a51a42 0x4c40f0418d8042) (w 0x2f4c1b483610462 0x87603f8083053a 0x4532252cf2f0b75 0x137609880690292)))) (q (q (q (w 0x87408f8d55094a 0x40ca285c2c10d4a 0x3c9428545138e3a 0x1fec3528d210092) (w 0x142e00e818d0042 0x15465d98fdd0df5 0x47c6aa823104ee 0x3c942858cd52022)) (q (w 0x1a9469080490ee6 0xb0403f80210ff6 0x3aea285c01d031a 0x774275807b1766) (w 0x8d411b901103f6 0x1fc160850b067a 0x1243b98f25031a 0x743fd86a51a42))) (q (q (w 0x93c750418d8042 0x355426e8e9906d2 0xb04352821d023e 0xe2210ecf250ff6) (w 0x4c41b3836b0526 0x3554118827700d2 0x3354808829b023e 0xb04024821d076a)) (q (w 0x181c313862b2036 0x1dcc3528d21031a 0x740108f250ff6 0x19641508768823f) (w 0x47c19e8797046a 0x189c315901b0582 0x1a946908049031a 0x740108f250ff6))))) (q (q (q (q (w 0x63623f88fe823f 0x3fbc78d816f1ace 0x24d40098011119a 0x129409b813112fe) (w 0x3fac6aa87630a7a 0x2041c38736843b 0x24d485688cc8463 0x1abc5a5429392fe)) (q (w 0x9c41b0447f9766 0x2a226ec2cd04ce 0x1e5c145850b8f32 0xd443fd85a30ee6) (w 0x47c00e80211e4a 0x41c4b3816e8ab3 0x41e474897f1de6 0x14f46be847f0575))) (q (q (w 0x87437f82310526 0xd9a10ec4eb09ba 0x3a1c39b86c104e2 0x17045d986611fd6) (w 0xfd404081370b76 0xd243b98dab043a 0x8479287fb0ab2 0x43fa10ec11f003a)) (q (w 0x44a437d8ea104ee 0xa4e6aa87631c9a 0x3a845d980cd0ab9 0x14f46be871b0576) (w 0x137414982310426 0x1dcc08f8f2509d6 0x743fd821d1c1a 0x9b42a842138042)))) (q (q (q (w 0x150c72683671eda 0x39341eb42939fd6 0x3df403c90651766 0x1cdc1c181eb08ba) (w 0xfd404081370526 0x1fec10e87730426 0x47c00e80211e4a 0x189c315901a8427)) (q (w 0xa4e2408b32843b 0x4c466818d1e35 0x19aa0c6c97f126a 0x32ca15dc2bb0b46) (w 0x29e452e837d033e 0x2b9c56a8ac11526 0xd443b9828b0f32 0x8400e8f25023e))) (q (q (w 0xb341eb80788517 0x44a43b3913307ea 0x7ac88f84111c9a 0x2ecc5c99116859b) (w 0x3a341b48767072a 0xe0e09b84dd06c6 0x32147de81db1dc1 0x17945d985a30f2a)) (q (w 0x5f475e86730bc2 0xe0e3fd80810706 0x2ecc1cac2771f79 0xaec3b385e10bca) (w 0xe0c1fa84eb09ba 0xb3679287fb059a 0xf341248c8521fd 0xe4c1b385e51766))))))))) (q (q (q (q (q (q (q (q (w 0x2f1a1c1ce4d026e 0x4c0088fef2252 0x14f41c183f5001e 0x87410982cd0a86) (w 0x47c14587731e4a 0x2eca166c021003a 0x3af4726807907ae 0x5f40f5911f1326)) (q (w 0x20411884830e6e 0xe0e3a4802f0e9e 0x179472680bd1f79 0xfd427582bb0bc2) (w 0x1dcc166874f0706 0x1fec10e82130516 0x47c00e80211e4a 0x47e0988148817b))) (q (q (w 0x5266b3813106d1 0x1b12109cea108c1 0x3c94819824f0292 0x93c69741498042) (w 0x4e41e690fe843b 0xaee1b183610262 0x2f479282a92065 0x2f6010801d0516)) (q (w 0x1fec1a1866712dd 0x200469080488517 0x41a154c7fb0d4a 0x1d82166c6270c56) (w 0xe1c083853d0822 0x13041494383859a 0xb245d986fb1d76 0x41c29e87690ec2)))) (q (q (q (w 0x13ac1c180ed034e 0x1fec3328773059a 0x3b601082a91e4a 0x3f20d3d11f228d) (w 0x1a2149c75d0c56 0x19c424081ab229e 0x9640178bb31d76 0x40ca0d5c53d0ff6)) (q (w 0x3c9405e80ed034e 0x40ca076c01d0042 0xb3411881070e36 0xaa402787730526) (w 0x8479280bd01da 0x740a480ed803a 0x8479280ed0a26 0x2ecc33840ed803a))) (q (q (w 0x189c3b482c9082a 0x1c6c20881ab0a7a 0xa4c08382cd2066 0xf3c1e882a9009e) (w 0x3c943fd80ed07a6 0x3b605e801d0042 0x2d0421581ad02a9 0x1a9402741078716)) (q (w 0xa2a0a4c665040a 0x5541b383cd0d4a 0x41c1e781490092 0x36241c5833905d2) (w 0x743fd80bd01da 0x76010800d0042 0x3a0a05ec62b070d 0x1efc1cd8fc50a7e))))) (q (q (q (q (w 0x3b62cf87f10bc6 0x3fbc008800f0319 0x353c313862b02de 0x41e3f8836f008e) (w 0xb447ad8e770415 0x12c69083470872 0x9720a4c0210d52 0x41c0a4818d9f3e)) (q (w 0x1dcc1a8801d0042 0x10042f0911a820f 0x5260108627194e 0x34ec2bc811f1e6d) (w 0x133427581491f42 0x3b405e901b0c4e 0x47e010801d020e 0x14e423a83ed0a99))) (q (q (w 0x2afc1e181a08293 0x3b408f90328343 0x41e010801d020e 0x29e452e819f1911) (w 0x1b340c98ac11526 0x1eec0238d4f06d6 0x743f885e30f7e 0x3d1a08fc7730042)) (q (w 0x34841a38f410cd2 0x64e2cf86a90096 0x74010811f031a 0x1fc041877306a2) (w 0x1e640d04107820e 0x33cc398411f871a 0x1e6455f8a3d205a 0x34ec7d08ca70b86)))) (q (q (q (w 0xe348b0811f06d6 0x41c07684eb0ee6 0x5b208fc021003a 0x33e44278d590a02) (w 0x176c441888516f6 0x15ac44e8ba5089a 0xeec36d837d01f6 0x2b045978a79147e)) (q (w 0x2bdc4ce8a1d1652 0x30a4649828081f7 0x47c3039083129a 0xe3410680fb22c2) (w 0x16b432384871a5a 0x41c010801d01da 0x83407d90310ee6 0x34b424386470b5a))) (q (q (w 0x7408380ed071a 0x3b40c687730042 0x740108773020e 0x14d452d40fb86a2) (w 0x1e645938abf14ee 0x64a083cb2106ba 0xd1c8c083f50106 0x432208fc59f0096)) (q (w 0x222c5dd902d1ee2 0x6846ba837b06f2 0x2afc5488a77147a 0x2bd44cc8b2f1432) (w 0x28fc1be8b7082db 0x2bdc5608a9314f2 0x36ec44741a195ce 0x2a441698a5b233e)))))) (q (q (q (q (q (w 0x6820d3cb19165e 0x16b4076816d0f32 0xed400e80210c8e 0x632076c77301f6) (w 0x3b408f83510796 0x8400e80fb0ee6 0x3f141ac8b9082db 0x1fc42f187bf0f76)) (q (w 0x69c0838ec4831b 0x3b408f816d031a 0x7401080fb0ee6 0x2e9c51e40ed86a2) (w 0x43ac30381932106 0x2f403385e11fba 0x2bd4597838d2252 0x167c19e87970fe2))) (q (q (w 0x1e5c3f890330d52 0x3ee2cf86a9067a 0x1e6458d891315ed 0x87425586ff08c6) (w 0x4404303901b09ee 0x14fc2638fdd21d6 0x44a405e80670bc2 0xcf43cb87f101f6)) (q (w 0x40cc010859f0d52 0xcf43cb87f10ee6 0x8400e859f0d52 0x18ac7ee40fb81da) (w 0x418c7f983f51766 0x3b7c1d28f82820f 0x47e1fa862b026e 0x1b2c0ee84c70df9)))) (q (q (q (w 0xa5414f829b045e 0x40cc083811f0546 0xcf43cb87f101f6 0x742cf86a90ee6) (w 0x3e8207dc0ed0042 0x131c7a99137040e 0x329c10e8edc823f 0x243437f8db11242)) (q (w 0x2c6c5948ac114ba 0x3d4c08f86cd0f32 0x178412e838d098e 0xaec1cb8e4d2066) (w 0x1dcc07d80ed0042 0xfd414d86ca81f7 0x1784263911719aa 0x18c1eb8394823f))) (q (q (w 0x41c08f8e4d0dfa 0x1efa083c0210796 0x40cc3f885e3072e 0x3b43b980fb020e) (w 0x1c743b440ed8042 0x1a8c6a7822502fe 0x14242f08f6881f7 0x3ec083c3490226)) (q (w 0x2f45ed86271e82 0x1dcc3cb8f250a8a 0x167c07686a30ff6 0xfd207dc021003a) (w 0x18ac08fccd50766 0x1dcc2a280fb17b6 0x7407686a30ff6 0xa7410940fb8042))))) (q (q (q (q (w 0x8940bf87690ed6 0x3d0408386a31a9e 0x15145ed86270c56 0x1fec3b987971e4a) (w 0x742cf80ed0d46 0x19ca07dc0fb0042 0x41e08f862b02fa 0xa3c70686271341)) (q (w 0x1e5c3b9810701f6 0x3b43fd86a30a8a 0x3b6010801d0b3e 0x2c9c82a844110b1) (w 0x3ee0268f9f1632 0x167c3ff9163228d 0x41e010801d01da 0xe248b08ba50501))) (q (q (w 0xda41b58d4d0232 0x93c60680f106c2 0x41c30386272036 0x34b43b9838d017a) (w 0x3b401080b31ec6 0x3e840a4901a817b 0x2140348d45054a 0x12941b081370262)) (q (w 0x180c2759163071e 0x167c05980bd0dea 0x3b401087ff003a 0x8a41718068820f) (w 0x46629f865f071e 0x167c0f286651e4d 0x130c32e411f8ffe 0xe3c2f084fb0cea)))) (q (q (q (w 0x47c017878b0522 0x189c315901b0232 0x2cc05e86f5020e 0x1ffc00e859f03ca) (w 0x2c8205ec02101da 0x6b407d86cd1fe6 0x14e433586731766 0xf4c1e8901b0c4e)) (q (w 0x1dcc0f28351017a 0x1ffc4a3801d0b3e 0xd9a05ec02101da 0xba41e681ad02aa) (w 0xce464682cf0862 0x79405e8d890716 0x3b43ff801d0b3e 0x189c6f440bd8042))) (q (q (w 0x2f470e86a31ece 0x34010801d01da 0x763b8800d8042 0x2f63fd86a51a41) (w 0x45b200ec76d0039 0x2b02076c6131856 0x259c51f40fba10a 0x2b9c56a8a7914ba)) (q (w 0x4663f989fa820f 0xd9a0a4c76f0039 0x1bac362416d848a 0x2114573417d8492) (w 0x636089804c82ff 0x29e45498d75147d 0x2e247a9419395ee 0x6ae278854a8343))))))) (q (q (q (q (q (q (w 0x17042dc81592321 0x3543c68c6c840b 0x84e23681f1062e 0x2adc55a81851561) (w 0x3a2c7868568830b 0x8762f486b10f7e 0x3fc2112ce8b1285 0x2ae2114c2f717d2)) (q (w 0x450a0c2cabb030a 0x373c3654231867a 0x1abc13b8c1c84b3 0xa2e31c909e84bb) (w 0x28f453b8e4115e9 0x2aa455f8b0f1522 0xa4666e8650851f 0x33aa145c6370515))) (q (q (w 0x2f4c0b942939bae 0x37247c74173839e 0x3fd20e7c97f1e36 0x392a14ed0451f6e) (w 0x1592152cc6d03a6 0xaa60d9815b02be 0xaee31b87290b11 0xb2605385c30ac9)) (q (w 0xdf44cb830d1669 0xb462bb826e859b 0x3402154c2a91e8d 0x1f7c7e442d38346) (w 0xd663f0837485c7 0xb14213821904f5 0x2c942838b168433 0x2b445798b1f161a)))) (q (q (q (w 0xe0e74887be86df 0x2c7c59286cf06dd 0x1db43ba86350c52 0xe366948e74870f) (w 0xb1c11b82770ec9 0xe963b69026872b 0xdd21c3c38705c6 0x2e4c3e143b38fc6)) (q (w 0x77411b435b86b6 0x3cc07a43bb858e 0x19440bb8e390c2a 0xaac00f8bad1dea) (w 0x122c7808f030882 0x32d45d588fd124e 0x1b4c3688c17122a 0x2bcc1b7846d1b16))) (q (q (w 0x14c42f48a1513a2 0x2c9458f8701161a 0x2af43bb8ad1162e 0xdd43ef85bb0766) (w 0xe1c3ba876d0bd2 0xe9200fc76d204e 0x7e1c3801f06b2 0x31403d8b472181)) (q (w 0x42ac2d584c70176 0x17a477a89431326 0x30c4245844120fe 0x1cac2368531154e) (w 0x2c5c5798b25036e 0x7c5688cb1161a 0x1dd431b84830c0e 0x3d63b686350c52))))) (q (q (q (q (w 0x3d404782e32101 0x372a07ac76d003e 0x329c756436f8fc6 0x122a1c3c5e9232a) (w 0x1bbc35943a589c2 0x1f2c85243d78bd2 0x16ea1f6c12b168e 0x5f489644019336)) (q (w 0x3045098fba8823 0x1334102807d0d8e 0x3852102cdf90106 0x11647164415984a) (w 0x6dc15d83d70873 0x7c22ec76d225a 0xe1c83f446181ea 0x118455380f5003e))) (q (q (w 0x17a483f43878eda 0x10041a0905e88ff 0x9cc13b880b084e 0x42943ed8b611ad6) (w 0x1fc23088050306 0x1dd40408777175a 0x131c0958069048e 0x16ec09a892b0b72)) (q (w 0x7c07a8ca70eda 0x29c1b58e648257 0x2eac77a87c30916 0x243c48a8b2b17de) (w 0x1aec5a48c1f0db6 0x11b453a812b0dfe 0x1ddc7568af3175a 0x3d400f8ca70b72)))) (q (q (q (w 0x2b445928b0d0a62 0x1dd43b68b17070e 0x1db42308aa708fe 0x2cac2308e528257) (w 0x4ac07a8359070f 0x44bc1c340f58eda 0x7e3b6801f01ea 0x115c2768d6d0b7d)) (q (w 0x10742118f4681eb 0x19422b8e468257 0x1ab402684ae870f 0x11863e18d98883b) (w 0x193223fc479087d 0x364a240c4e109b6 0x20647d844c1887a 0x9e437c44c3a246))) (q (q (w 0x1ac43dd87bf01ea 0x141441f40f58bd2 0x13863428b1889b7 0x3d600f87cd01e9) (w 0x2c7c07a876d2049 0xc544b940f58eda 0x11bc70d44eb833a 0x1c044808c4d169e)) (q (w 0x41e41da8b170cf2 0xd845798775151e 0x3f1427e87770ef2 0x4c42208c4f06b6) (w 0x35b42dc8b7f070e 0x7c2f485bb0766 0x2c943678a15132a 0x40943b68a75163e)))))) (q (q (q (q (q (w 0xd6e07a876d163e 0x4532125c24b1dfd 0xed47b0438787ca 0xc542758361108e) (w 0x9b457980a7151e 0x1de42dc8abd2216 0xe5c6088e591dea 0x28ec58685e90766)) (q (w 0x40943b6801f1662 0x1db458f835b01ea 0x13ac778884889db 0x1ddc54780a715e6) (w 0x2af451d87790986 0x17a41d9915d0d1e 0x2c7c59286cf161a 0x7c22b84410eda))) (q (q (w 0x1db458f84ed204a 0x100207ac35b01ea 0xd0469c435ba2ea 0x1db407a82848987) (w 0xa1600f858d01eb 0x54c0d781091ce5 0x19ac33684b30fda 0xbc04085390a2e)) (q (w 0x16e437a8285189e 0x18a42c98bcf06b2 0x3d600f80f50bbe 0x28ea0a9c7cd008d) (w 0x2af45478af306a6 0x1de4142cb0d154e 0x166c0a980a706de 0x7c3b689431dea)))) (q (q (q (w 0x32c21a9c63501ea 0x3d43b684ed836e 0x18c0f790b08a03 0x15a471c8e4700f6) (w 0x4312289c5610b36 0x368c034842d04f2 0x144c14280bf057e 0x18e431b876d083a)) (q (w 0x7c2b0859b06a6 0x330426384cf014e 0x14042b490ab0982 0x3d439586350eea) (w 0x32c43eb87790f9a 0x133c86645138eda 0x19403189b30dfa 0x1ec121908c8a6b))) (q (q (w 0x1db420e909f0487 0x18e431b80f5003e 0x131c66084c100d2 0x428c2b490ab099e) (w 0x1dd4289915d1df2 0xd4c31a80f5003e 0x1cac4d6441d8a02 0x140407a828b0983)) (q (w 0x7a1a9c353083a 0x4ea1adc35306b6 0x38b220ec07f036e 0xa12280c76d026e) (w 0x91c3bc905f21ee 0x451403c877503b6 0x1a4053841d0a02 0x3be48518e590ad2))))) (q (q (q (q (w 0x16ec263835b22ba 0x1db45a28ca70b72 0x91e1a980f5003e 0xd4e04084cd1bcd) (w 0x3a1adc2bb0871 0xd6a280c2bb08b2 0x17a407a876d036e 0x91c2f4876d2102)) (q (w 0xd6e3578fb0848f 0x2a3c55e89451a11 0x2c345538b2b1476 0x34c466887d306d6) (w 0xe2289c0c103ba 0xbc3e882d12162 0x166c04b8b470f76 0x1dd431c86370c6a))) (q (q (w 0x17a400f80f508a6 0x150e3e687be8a7b 0x7c2508e551e1a 0x1536123853d0bd2) (w 0x1b342a8cef12051 0x2a3c55e90b1076e 0x110453a8aa71256 0x29c142455988a6)) (q (w 0x1b541b581ce850b 0x5cc3df88cd126a 0x128c2ac87d10e56 0x1de41a682850aca) (w 0xdbc0a9853d0a9a 0x1dd431c86370bd2 0x18d400f80f5048e 0x13b484041538eda)))) (q (q (q (w 0x54e3b680f502a6 0x18e431b84c10021 0x1a41eb813a82e7 0x2a9c21b85508277) (w 0x1b342c2877914ea 0x25c0ab829d0f86 0x1db409d80630262 0x7c22b844101ea)) (q (w 0x17a41d985bb048e 0xdd42dd83ed02a6 0x115c22980f50bd2 0x4ee00f824702a6) (w 0x3d484081b71c59 0x41120abc13b0eda 0x116484041cfa1c6 0x3d409d8157053b))) (q (q (w 0xaec1a9413b8eda 0x3d40a9813b02af 0x2af41db8e408277 0x2a9c5798a3b151e) (w 0x3ee43bc8b0d14ea 0x7c3b685e906de 0x18e400781b70c6a 0x54e07a86370276)) (q (w 0x54c15dc76d2101 0x4ec31c800f036e 0x22a0a9c0f50c6e 0x17a42dd812f168e) (w 0x7c123845701ea 0x14020a9c1530276 0x43148224353836e 0xd4c840408b8116)))))))) (q (q (q (q (w 0x1db40a980f50276 0x54e3e688f08277 0xbb40d8842d0695 0x1f5c798915d0486) (w 0x9e413b85350f9a 0x1de40b986fd04e6 0x1db4395807b2162 0x4ec0a986390c6e)) (q (w 0x7c123845308ae 0x54e3b68cb101ea 0x3ee40da815d168d 0x17a41b791231032) (w 0x36d20aec0c1003e 0x5ce7db85b106b6 0x6c613c827719a1 0x16dc09780691b6a))) (q (q (w 0x5cc7dc8d95014a 0x304007872b0ef2 0x18d431b863902a6 0x7c123845701ea) (w 0x7641a741538276 0x3243bc82ed05d2 0x20648ae8b47125e 0x1db42f483b32246)) (q (w 0x157c2dd4173803e 0x9e413b896b05da 0x1cac03d90b10dfa 0x5cc0ab807f036e) (w 0x3d400f845308ae 0x3d40ab8e2c8487 0x4ec0a982430eda 0x55c0b9829d048e)))) (q (q (w 0x4ec22b845301ea 0x1db400f824702a6 0x17a425b815c82af 0x6c437e415d802a) (w 0x54c0ae808b02e7 0x115c09d815701ea 0x3eda045c01f048e 0x3c4db8729040a)) (q (w 0xb44289804c8363 0x2942e1855b01d6 0x4d40e785bb0572 0x5cc04581b10102) (w 0x3040ae83530136 0x4ec0a9877502ae 0x7c3b6824708ae 0x8b81ea))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14942159955973048942596),(4,1144050660432199899),(5,1540284404982276118),(6,9372067512210203263188),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,136904634491092),(15,140202431127752),(16,1121522766086627540),(17,210470662604424519479910858758),(19,1612349146651091011),(20,75264118782211299936469079),(21,11806208974138999431207),(22,1139513522209980564),(23,129758010237125),(24,145140366901257),(26,6912925703),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,1153060608600137915),(36,13423018121),(38,11275534473),(39,13423149193),(40,131954281685163),(46,15089778950057228369924),(47,1139541013624791229),(48,11363464596172608692259),(52,13691617436),(56,14942214005766452543494),(57,16926990801121394355781640),(58,7933059328929609195673),(59,1148557007965921461),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,12080996517),(67,918837140468826260),(68,1477307135977652241),(69,1148549861408989397),(70,1961687088985512111901137525291473169937474751491548954628),(71,631424382328749159258066165947),(72,1121502422705283220),(73,7859218298442515480729),(74,7748509418305486816070044220383342),(75,986405429872664729),(77,1049465171914481850),(78,1878015339741216787),(79,106663500767381),(81,117659959255191),(84,1144051206966378622),(85,38456988520274400507407547446181296694419154665476),(88,8486511200633811009722),(89,1139547607875961019),(94,1121528813467279513),(101,128107333427397),(102,954848893111279762),(103,954862087519248530),(105,1540300897387798553),(107,14757800614821955338267),(110,574473698252265855907775398024),(118,38387453493357689707175991),(119,64684246675878904845205651),(120,963870386419851410),(122,1148549862080078037),(125,139653681774656),(126,616562149537548458132774264968),(127,136902620020790),(131,76774611865835098239860862),(136,977384485380456601),(140,1139547609687924923),(143,5050894465009030978569448900337857),(144,7971828802781407846060460051922948),(146,1008926177526521949),(147,578493317627761946534930953163900851453958),(149,5213114122920103227108708471480456),(160,67103463590368790980288686),(163,102770500966292360578662429),(164,16711901396),(165,186922681638989),(166,2515273827054778924394453972156422),(168,11806208975238511067165),(170,116558635663509),(180,11437373169106824773657),(181,10625756950164750401559),(182,846779545894019226),(183,927840490963058740),(184,628940038957635722328054972542),(186,1039908020563951805341553524801),(187,12986944724889437282336),(188,119857573224594),(189,616558824954601489610138919048),(190,1085498367852109997),(191,102768066568079616644972597),(194,4868357730336286192782476829360192),(197,42208120932365974873882577360414744738),(198,101716101177481),(201,767599599042507517036168462398),(204,1157562006049824932),(207,810740296265965623),(208,77380587498749892517912723),(211,5152356033651359663284003955605628),(213,1080987070704001230),(215,864779649745649816),(217,1008911880453079196),(218,1008911880453079192),(219,1148547112294113455),(221,1116991667460038697),(222,4868357730335105457028974793965638),(223,1878024136908111907),(226,126456052408487),(239,94569275629730),(240,9298023808193998921884),(241,98967590576290),(242,9445854480807251943593),(245,8892389109849510027427),(247,9298240007367009075354),(249,32702359267591966461027046038783956510260336836612),(252,10846928735012546469922),(259,1062978719441445059),(260,1035927981531660455),(261,1035927981531652258),(265,3800421132487614603289),(266,945858734049574475075058393182),(268,4787126568747871563520468321624224),(269,8633923006041897058458),(270,77380587629354282248241298),(272,1612349146650828847),(273,579413671530262612657850040474),(274,9445872513348911431893),(276,309504657153562303408113975318),(277,17114791990),(280,1121499123700572329),(284,70125113998057619821199513),(293,77077212345713664091185327),(294,1144050657680343103),(300,1071985917353828522),(302,8744752103567186632877),(303,1657386792661942317),(304,11806208971939237896224),(305,8781708646508911755420),(306,475425196851569623211933753402),(311,594281344819634416248291901576),(319,1914091971288031279),(320,138548666687512),(322,614085967227518292526688829589),(323,6973175540374691029028),(324,1612347497383387183),(325,9408974507308213551278),(326,168798831569546040881855583075979990532100),(327,41875225656872440087137695958712680510),(328,1544788004810915872),(329,37782510923156367031590937),(331,633898146602654634422681567400),(338,534854476071523319708075335721),(340,37222765412354752400533893656572272776),(342,10920765256401179451430),(343,1139543212782493915),(346,11215908654132681343016),(347,11216124826914795126824),(349,17114824890),(356,118761550749717),(358,37782916774043986510127124),(359,1080961229026295973),(360,39881545962095649261783236684061122696),(361,58337681405927365620785305),(368,103366643802266),(369,1148557009375420629),(375,6936804533563641110676),(377,9372085531004544303260),(382,77077323035183657678020761),(383,1135030266232471725),(385,8117553797862142804154),(399,89464679944441726964629529),(400,1139516820879220884),(402,64080005239605309669081234),(404,869295345141883030),(405,70124486763723117825433736),(408,136901614297225),(411,9335133477370472685680),(420,633900564306647844700418277528),(427,4706088536082561923127191480320136),(428,9408979012007554146517),(429,1067474619869798548),(430,1080992568865448047),(434,7527140881267734954138),(439,1148557008972718273),(440,6247192628587577255094402257387526),(441,5152356033651359663286203113078910),(447,139654687866934),(448,96718677547953526690521113),(449,9445872497405590020283),(451,1148521271623278765),(452,5152261941744122295589939454918716),(454,72544293987516567415898292),(455,112163139592379),(457,1013430877135790239),(458,596759038582046463027678879880),(465,72846303896839356083912840),(466,12101482991104444407878),(470,1135012671898730676),(471,14228742341),(472,76171108344352201986490524),(476,70125077064037075755761816),(477,72846340749793457857699976),(478,14093884486097931083823),(483,14093884489945752018975),(485,9335174026811965923515),(486,11476992165),(491,9335110967620284145837),(497,193529079644177),(500,1013431426891686082),(501,139654889685050),(503,1144019871287689398),(504,1153060607727730907),(505,1062978718233239725),(512,67103500542409780936212632),(520,72846562340428466443952315),(521,5152301546758361939615233331830842),(522,15237474523479364001817),(525,7010587002960048496790),(526,77077691956531789508599954),(537,1540282755446251587),(540,631425591512823188719278710958),(545,195717969240100),(546,1531274456545730627),(551,11953868503918762827842),(554,626468994619286449688080244892),(556,77078319217912082282799263),(557,112163609419970),(558,9408897945564792660155),(559,116561924366530),(560,1062978169685377210),(562,118431225142237190671067079735411348652036),(569,12027736546106405347394),(575,1040442578087477443),(576,1585320401457225797),(577,1035945575865450695),(578,1035945575865442498),(582,65305464941302653511425022172462186500),(590,1117025214377279707),(594,8191340769208373305498),(596,881488270226925950010522828818),(604,136901278285876),(606,12986944728738600329247),(609,65289410719595254227607702),(613,15033917536),(617,1053954476615459010),(619,18776927656597554358921924727409786884),(621,1486237360089260101),(622,7084405511049885106344),(624,13209003790334295916614),(625,13577312605487772573765),(626,1032560773895185343137299169284),(629,84628386433223247282774036),(641,1219984077616382659327567794560603259027141850935395645085730167898116),(643,34156139382774986936344649),(644,77380440019376194557911200),(645,1144051206966378621),(646,5152326320067881003287634743640156),(659,1062978719441445071),(665,12396644407632502292552),(666,41875550234860217569716782081030463634),(673,1148557008167469244),(675,1008921229322191048),(676,421971238565700394553513316454088336080900),(677,1080987069898670284),(699,1035945575865442501),(702,9445872506752915439803),(705,1139534415213011092),(709,9187564043775398912153),(742,1531273906789916740),(744,12986944727638753157151),(750,2515256503451195987853398637674500),(767,1135030266232520916),(769,1144046262788374758),(781,1540287703517159503),(784,314474552120465857517694918681),(785,918833841128644764),(790,1013432526134689918),(791,140204712927451),(792,10920765254751643549704),(793,860290344910356643),(797,1144037465621479638),(799,1144020420909244541),(810,1157548814259364036),(817,4543787174429467893747834472808596),(818,1121523865665151129),(831,2256099855298882340245098690839372538149239665133755695110),(846,986392784549527711),(847,5152311464786228860986334154571889),(853,7822257256847622438975),(855,15906611389),(874,594280739175997867031923064944),(875,195720251088973),(876,195720250826797),(882,2515296122368746694291070814126084),(890,138554573168874),(906,131406606360702),(912,9408830389920308936850),(918,995415928467857573),(919,112161730027669),(920,11437553330685716389913),(921,9334926305739763105938),(937,77078356138424027361796271),(940,7121258459103539544200),(941,103371644043204984465768502),(942,616566985646785908254812061849),(966,1616823056242884630),(1002,121508182917277),(1004,995405482033348757),(1011,954869236425367636),(1030,14351864145614343290884),(1032,14499438098204019703812),(1033,1541621601013594069809542570573828),(1035,14794631044877875544068),(1036,139101912670389),(1037,37783101313542318113333289),(1038,33249260383967549006995494),(1039,235851553103894),(1040,3547457),(1041,50583239688228),(1044,139654889914454),(1045,14315015698961427202052),(1046,14499483139698522718212),(1047,14610163604140780027908),(1049,14942204997467551956996),(1051,14351918195407746891782),(1053,14610172612439680614406),(1056,1144019870682701883),(1063,3514649),(1069,3514711),(1070,3252519),(1072,16913268832),(1074,3449129),(1075,3481897),(1078,3186987),(1081,3416411),(1084,72846340934460285912662152),(1087,2531625),(1088,3449141),(1091,3547445),(1092,32644797438128138798669865),(1094,65289632134584929007206536),(1097,3547447),(1098,3383611),(1099,106663836426386),(1100,122608164495519),(1101,117269973957713831009583108),(1105,9445602264932790018197),(1110,9445881505703953752254),(1114,981891382267494490),(1115,873800593164091450),(1116,3468379734763064713241),(1117,3219781),(1118,12064512921968861904900),(1121,3449161),(1122,3481929),(1125,3187019),(1126,1035941175671111782),(1131,2892117),(1134,12618009845614806229017),(1138,197368646131782),(1140,927837191354384408),(1142,65893836438640557743071303),(1143,58337459986447837324140680),(1150,3514721),(1151,1053948976305422442),(1153,3416421),(1154,3449189),(1155,486439342995439636),(1158,34156213174254879254175785),(1160,1896075923175432265),(1161,495452590168531014),(1164,3416427),(1168,1144020968852832382),(1173,136352462291090),(1175,76473302905768810835624082),(1176,1135013769598091388),(1177,873798394140835894),(1178,927847088032825408),(1180,963883581633183830),(1181,309517654397557389162696843296),(1182,9445746394416463519904),(1185,1139531116745236676),(1188,9335137974922652352688),(1195,1540300897656692758),(1196,1540284404982276166),(1197,5152356033651359663286203113078843),(1199,12618036870511374032969),(1200,70124486727690471777525896),(1201,31132238202054700417024041),(1204,9187564045975026213039),(1207,1121528812863496361),(1211,139103993340097),(1215,927837192025522216),(1217,1144037462735388731),(1223,130857655943341),(1225,1058466322244468931),(1227,14020088505352482988085),(1229,8117526766917053014168),(1231,1148557009039925468),(1233,1387144423317872681),(1234,581899828622128851009372848280),(1236,16644522111),(1238,8781708647608557986005),(1239,11474437796240113967145),(1241,9298240007917838893258),(1245,76171182144862936817508547),(1246,14631256189),(1248,9371630605862884007959),(1249,819747501359243321),(1253,3468379729814993813526),(1255,139650460000314),(1257,17047175293),(1265,810737553594581141),(1267,2535541387120615099370119880957977),(1273,11363487116369903132708),(1275,11363757335096324431908),(1277,1153060607593291963),(1281,981897980142665818),(1283,113261375971486),(1285,113262516822174),(1287,138552693702740),(1289,102266259726501),(1291,102266125508775),(1293,1058468521871622306),(1295,1387144422915153961),(1336,995401632870473885),(1424,138554573144173),(1435,14462598659850004201478),(1436,1582191371073917402547305542893572),(1438,986402131136774339),(1440,869299194237984922),(1441,1148538865957069002),(1442,1148547112361484495),(1443,139104127639708),(1447,3383607),(1449,1724175665335251888982071854546948),(1450,1062978719374139562),(1451,1612350796187099174),(1452,12544632748019657965653),(1453,1153060607593382069),(1454,15033172059),(1455,15034171488),(1456,1071985916615409820),(1457,139103053766828),(1459,1139541013624758459),(1460,2810197),(1462,11437445230550160171049),(1463,186923151433801),(1464,26297272802366881110859801),(1465,3481959),(1467,1148557009241342140),(1468,140754468823221),(1469,3481957),(1470,869298094726176922),(1471,999920078253678739),(1472,8117553784117240520858),(1473,2941239),(1474,2089303614319446410256819423412228),(1475,9334908288042316177562),(1476,140754468577483),(1477,9445818460807668277424),(1478,13245014472893621649444),(1479,34156213151715989725290537),(1482,1071985917487964323),(1484,2089303612203088261587729672962052),(1485,1153060609002537121),(1486,3383655),(1487,569483248557709473859642834972),(1488,31132976116851445915263001),(1489,1144037465621446831),(1493,3514697),(1495,1148557009039884481),(1496,1139516820946329748),(1498,3383679),(1499,2924853),(1500,12544222869319833788441),(1501,3416405),(1502,628946084140262229470769823838),(1503,194070111248454),(1504,2793781),(1505,3394583746320766631961),(1506,2924885),(1508,3514709),(1509,139101912703165),(1510,75264524646595421894131848),(1511,1013431976647631002),(1512,3800322045599231156265),(1513,131405465313438),(1514,22817710085),(1515,139104395894977),(1519,1139515171880214682),(1520,932357836096700611),(1521,195721459277860),(1522,76775645059171102991573206),(1523,9371950397727291392174),(1525,990910679573176521),(1526,68010047216050380687458440),(1527,3416373),(1529,72845197051658138817970329),(1532,2924841),(1533,1612358493171146790),(1534,108208232837444331050614822),(1535,1612358493171146822),(1537,139104396091548),(1541,76774169053898736774381653),(1544,1139540462862295221),(1546,9372067505057135509588),(1548,12987016787982039982112),(1549,869297544769216676),(1551,1612349146651091017),(1552,1085496716369977517),(1553,851281496790900884),(1554,3383639),(1555,3468402264857574424596),(1556,3449175),(1558,195720317935657),(1561,9445872513348911407290),(1563,139104395944129),(1564,121510263562434),(1565,12986944727088997507152),(1566,1153060609002741948),(1567,486424497843773481),(1568,59379802611785),(1569,9445872508950931808405),(1571,1540287703718486089),(1576,1603328201487458345),(1579,11806208973589176557600),(1582,11437373174605322559519),(1583,1540278906014588953),(1584,10330469444392132485142),(1585,9187325324954648723604),(1588,11474127033020337799176),(1589,195720318197837),(1590,1612345296145539113),(1591,11437274092114985525270),(1593,959370086870974617),(1595,4058770141606545268804),(1596,70125667485961969869537416),(1597,13577312604388260913200),(1598,4706088545755149233812123208401032),(1601,1148557009375559868),(1605,1135020367473262716),(1606,9445854468161928601775),(1608,13577312605488510672937),(1609,1540282755446136857),(1610,9298023808193998979221),(1611,4543794602070552273357612181078166),(1612,128657827389637),(1614,1544788004811014176),(1615,29319919527919613718749209),(1617,2089046),(1619,1058467972988494019),(1620,3468402264857574424644),(1621,3800452668132514504777),(1623,1612349146650828835),(1624,1148554259388391598),(1626,3449191),(1628,3449143),(1629,3137847),(1630,12987016787982040137801),(1631,1612349146650828841),(1632,131956429430987),(1633,11363577186163292930073),(1634,1121517267924459668),(1635,9298167940976408666268),(1637,113261375897751),(1638,131956026089584),(1639,15385557452095024963620),(1641,1612350796187099206),(1642,9372022455321329320094),(1643,15975132595802635272200),(1644,628946084214071732561180844234),(1646,2892119),(1648,1540314091997552710),(1652,23892369573),(1655,35560905844590612880223677254851846197),(1656,140754468831293),(1658,4685896380920317272089),(1659,99136086636484344456749124),(1660,3481969),(1665,50583239729188),(1666,3449173),(1667,13577312604387119996969),(1672,77380661380308926557708457),(1673,119860995194939),(1674,119860996030548),(1675,128657491050555),(1676,11437445232199628939305),(1677,633898146676441619514552549552),(1680,9445854489604955381913),(1681,139103322218668),(1682,139103053717676),(1684,131957302050973),(1688,918840439003750548),(1690,119860995547220),(1691,7969898771128894758983),(1695,6288121436927327965197215933440022),(1696,7896161310237211942935),(1697,9187383865151929393302),(1699,8560262138230790037575),(1700,60755311598650549368701076),(1701,108208232837426736717086790),(1703,1153058407294771353),(1704,1139547610761666747),(1705,1062978717293699247),(1706,9445818464106941358256),(1707,42207654375041741359628526929501814936),(1708,195720653479981),(1709,1724939137335353417),(1710,123159329726664),(1712,8744810636617775857818),(1713,954862088324022309),(1714,1153060608599883932),(1715,132507057873052),(1717,1139541563380416668),(1719,76171182108810498217934975),(1721,65289410679062857581273236),(1722,11437373172956055117849),(1723,96717644530288698296016921),(1724,4169459615447751761993),(1725,1085497268340482223),(1727,9445854489604351049781),(1729,1153060609002922172),(1731,8633891473697612832933),(1732,1121502422638174372),(1733,13208377722364716834889),(1734,990912328102305951),(1735,3579091735398232530973),(1737,1035950524204638402),(1740,16913350842),(1741,139654889996384),(1742,1085498367852232860),(1743,8892402629444485013660),(1744,131403384914083),(1746,9371954915616207380573),(1747,12617996332615760011289),(1748,959372835851509917),(1749,5152301556430506474412395380015230),(1750,72846562344929316084162736),(1751,2292152470062705267505270049783812),(1753,8560293671679284551816),(1755,1144037465285902431),(1756,14631256191),(1758,186923486978125),(1759,139654083879024),(1761,1153060608600146113),(1762,139652607492155),(1763,17047437371),(1767,13624737989),(1768,973055027054585144357029019652),(1770,11437445230550093045801),(1772,34155954870293305429254217),(1773,34155733495852522185236550),(1774,3579078225700204445769),(1775,8855491107651666583633),(1776,1607815856853909524),(1777,1153060604975882388),(1778,15385557452095024963625),(1780,75264524615086170307109057),(1782,1657386792662081613),(1783,5152286700545276938076911628435548),(1784,15347943297296510533668),(1785,11363577191111296720925),(1786,8670983146620136677548),(1787,71637525768281353465749659),(1788,1071986469458256035),(1789,1445688469493293076),(1790,75263786578667493039292573),(1794,4685909891719199383577),(1795,1333096279584350225),(1796,3394583748519991353364),(1797,9371810782839703584831),(1798,9445854489604955480217),(1800,819747495520706613),(1801,8052849504285466541877236003528728),(1802,12618036865012607672345),(1803,139654687866966),(1804,31057991495132781406228438453275766704082016845828),(1805,51509674140279809521464314950674677764),(1806,1121528811856863385),(1808,633901768140585071801564307481),(1812,1531274456545533971),(1814,136353267695774),(1816,1116998264529788969),(1817,66498779238544706291056787),(1819,1032512117250707799992638709799),(1820,98966449619093),(1821,10920724722354997215240),(1822,1585320401457225760),(1823,120960977551519),(1826,1531277205324603421),(1830,112162871140533),(1832,2810185),(1833,16644522109),(1834,1139531116745236628),(1835,990910129816936596),(1837,616566683710492424974672396448),(1839,533621239656033187857368314968307694436358),(1841,9187383865151929393300),(1843,8080606256072827879579),(1844,75264524574546076341141640),(1845,202317723713553),(1846,9371954898027645567102),(1847,1139534415280119956),(1848,1540300897388191817),(1849,1013430327178862740),(1853,1396146674501804054),(1854,1008919577906888800),(1855,15033426016),(1857,633893310309008307953239031960),(1858,7890624882221308542132586534797318),(1859,42540448193913860576739585414705561773),(1861,9445872513348911407301),(1862,104466155413658),(1863,5152182703909684722291474061361210),(1864,9445872493556225515707),(1865,139653681234011),(1866,188573156950054),(1868,76169411041232688092774554),(1870,463918595072901142),(1871,1067456478330593434),(1873,959370087072440473),(1874,1121513417821560985),(1876,120960977592474),(1877,28413151353713248679927833),(1879,4058770141606545367113),(1880,38387564200831634094071849),(1881,1535780805556273184),(1882,29319919527918514207105049),(1883,1058450378587496602),(1884,554662426678488025538321612936),(1887,139104395993269),(1888,3984802995485806985236),(1889,89464679908407982143356964),(1890,5152326320066331323638861588832314),(1892,11437553318590484504614),(1893,981891382267494525),(1894,1135026965885239442),(1895,968384984049549507),(1896,479136349937748296679004279331625090727940),(1897,1080994217730908366),(1898,106389641527147773230243913),(1899,7221379650771100442851810400665606),(1900,1720506457818644542),(1901,1139516821349032106),(1905,1860017436120891414),(1906,8154442768665032343698),(1907,1540282755446136863),(1908,1612358492499927119),(1912,27985281092),(1915,103371644043211582743494740),(1916,986405429537317021),(1917,9187564034978299257016),(1918,96725429056287803458363437),(1920,13577312605487772540976),(1922,130305551278274),(1924,1540287703718486083),(1925,767592345487589822659620749368),(1927,12986944728738130567197),(1928,106390158108042179646234701),(1931,8043739782374401204373),(1932,76473450484245892672528553),(1933,927841590474686518),(1934,77380144799411771832705225),(1935,1153060608600146101),(1936,1153060609002799291),(1937,3800344566896171343913),(1938,139104395993275),(1940,9372067506161144250426),(1941,8855500134100294574284),(1942,136901614280841),(1944,1067465274222354596),(1945,103372529342778942411227223),(1946,918837140670292132),(1947,1062978718233223331),(1948,954870333856481429),(1949,1139515171880214698),(1950,1117015867520688213),(1952,574473699433001613256558190728),(1953,990910679572979865),(1954,981897980142665855),(1955,534854781291855223646099546248),(1956,1153060609002922204),(1958,4612172439626428358697),(1959,9187451432341821792308),(1961,990912328102273171),(1962,11363757335096391540756),(1966,1148557008301629628),(1967,1148557009375428795),(1969,139654889635892),(1970,1062978718233223341),(1973,70126220762172394527023240),(1975,1062978718233215141),(1978,7822239234750920949799),(1979,614085967338297850455674658953),(1982,120960977461407),(1983,139650057068596),(1984,139653681676340),(1986,13245334258707493216329),(1987,1139547610694770881),(1988,1139513522210029631),(1989,139654890127472),(1992,12483280954),(1993,1144053409748197562),(1994,17047716058),(1995,8707921659766498492578),(1996,17047683290),(1997,139652607492221),(1998,139654889947262),(2000,1144052856837652626),(2001,14093884489946221781047),(2002,986405430141468826),(2003,123709890928812),(2004,8302025742198999892116),(2005,954871434978828435),(2006,842268249215500451),(2011,121510733455532),(2015,1139532216055341243),(2016,139652338770006),(2018,139101912670395),(2019,65893504672012992762839186),(2020,1153060609002791125),(2023,1121499673456353443),(2024,1139547610694721729),(2025,29231292870764793461557929665670218224916441907204),(2026,1153060608667197621),(2027,1153060609002741941),(2028,14631256171),(2029,1139539911093215405),(2030,8670969634721742938284),(2031,112163139592373),(2032,633900563900765432433706762409),(2033,8191327264457946112150),(2034,1013427025690697876),(2036,7600954881358488158366),(2037,633898146676441610717519790248),(2039,1144027566728003710),(2044,138554572267632),(2046,1148557009375371445),(2047,70125519893996081396629640),(2048,14314961658515886014504),(2049,6653085965131176729224162281332806),(2051,76473229051235223052034201),(2052,8560212598639050645640),(2053,8892402629445357707420),(2054,1053963273782206618),(2057,102815747006615),(2059,8892402629446632571036),(2060,1135020367473262719),(2061,1144052857643057310),(2062,1144027566728003709),(2064,986391134141128853),(2066,16913465451),(2067,16913465578),(2069,1139540462862434491),(2071,122608030015637),(2073,17047716074),(2074,64080005230591513344573586),(2075,17047716088),(2076,628950013665729859171968057531),(2077,628946084214071732561113546947),(2078,64080005230593712703373458),(2080,71333744647247422305935524),(2085,4685954936513512529990),(2086,5152356033651507408396471498244220),(2087,628943059907026603956870455354),(2093,8191327264457073377426),(2094,534854176828936405283429826696),(2097,129758144225455),(2099,102265185853589),(2101,1067459227311104173),(2102,4612172442925030350889),(2103,846776247090618516),(2104,17047568570),(2106,139654621642938),(2108,1116998272918429749),(2109,13208377722364716572713),(2110,628943057840675982739585441860),(2112,16913465530),(2113,7748509418306077183937996963962974),(2114,128655746392128),(2115,633898146602654643219580125360),(2116,17047683258),(2121,767598994579597709721581092926),(2123,17047716026),(2126,1144030867007455301),(2128,103371644043204984734203962),(2129,990909029164687507),(2131,968384434159239314),(2135,1062978718233108643),(2136,8781713157804248031390),(2137,1116998272919437369),(2138,7084387493899240202298),(2139,139654083772475),(2140,626469599635503999223128817820),(2141,138551351042112),(2142,846777897163530409),(2145,1121520017039073476),(2156,129758144315567),(2157,16912957567),(2164,9335110969269954240684),(2165,1058469622255935695),(2166,5152326322788185503389830497353930),(2167,846777347407683748),(2168,990910679572783257),(2169,990912328102043799),(2170,1144050659828088927),(2172,1013430876733087897),(2173,1013430877136019658),(2174,1121520016971964612),(2175,75263454537274165730443410),(2176,76775645045663053291045066),(2178,1121524412467937428),(2179,5152326320066700285549632944062524),(2180,1121524412468011156),(2183,8117553799512148492474),(2184,24025817095),(2186,959372836052836505),(2187,8302025745497400500383),(2189,8670956115124821655739),(2192,16912474129),(2193,1139540462862434485),(2195,8892389109851255054537),(2196,8670956115124821647541),(2198,8670969634171584471212),(2203,8707921669113622519971),(2205,1071985918628880557),(2206,77379554359467530467483801),(2207,71335294173751263377039523),(2208,8892393622247377756318),(2209,842274297536159913),(2211,8670956115125022998715),(2212,138551887913032),(2217,2509049960989318357028),(2218,1058449279075852442),(2222,990909029500231833),(2223,626470505776470891033460605081),(2226,55617229322867031479206024),(2227,1139539913106489500),(2229,139650460008573),(2233,55617340003330373889319048),(2234,990909029500354713),(2235,1153061709319774427),(2237,1148557009375420603),(2238,58337681405931763935813792),(2240,7969853728537095381128),(2243,76171182144862937220243660),(2244,1071985918628978861),(2249,1008911880453079195),(2251,767595366990482119991082410043),(2253,4612194957624565211177),(2254,1135039063399309484),(2255,9372081028500267327591),(2256,1035932929870848162),(2260,34156213174254880730775625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc39585350839 0x4d6008892a81d7 0x177c5a284590575 0x22c314835901ea) (w 0x329c075876d026a 0x2f3c1ac85df168a 0x3ae07a808b0c52 0x164c07580a11ce5)) (q (w 0x22c314801f179e 0x279470389e08117 0x22c171902681d7 0x30fc52c40f58eda) (w 0x4d653a8aa7157a 0x1d9209dc69b0939 0x42c214415384da 0x23c07a4157885a))) (q (q (w 0x7a047c76d0116 0x4bc719415da2ea 0x1de41428568825f 0x23c31a876d02ba) (w 0x16c46108cb082bb 0x22c07a815d1f6e 0xaf43b1415d8eda 0x8d20b9cd6700d2)) (q (w 0x344416081fb093e 0x1ec8a086cd026a 0x18e40da834d025e 0x23c1d6815d08a6) (w 0x1f340b9877905c6 0x7c893876d0276 0x25c04580f50e32 0x449c38c87cd02e6)))) (q (q (q (w 0x7c3b6813b01ea 0xb8c145412f8116 0x3082047c08f0116 0x4bc09acfb70b62) (w 0x23e07a808b011e 0x2c5c547896314b1 0xba41b58aa7157a 0x3444153834f0eea)) (q (w 0x3be42b2849b0ed2 0x1f343bc81730192 0x4ec893871922ba 0x23c3b6801f0116) (w 0x22c09a80f5036e 0x23e3b68cb101ea 0x228c2b4849b0ac9 0xf6c0b987690bd6))) (q (q (w 0x7c89387190586 0x23c658808b0fd6 0x7c045813b01ea 0x1174840408f8eda) (w 0x3d4047876d05c6 0x1fa478e408f8116 0x7c045808f0c52 0x2b246238aea803f)) (q (w 0x16cc5c3408b960e 0x136c33c408f96c6 0xe343dd40f58d72 0x8ec07a412f8f7e) (w 0x17441988cf10e2 0x12a436c86d70002 0x28544ca89031232 0x2c943678b170e02))))) (q (q (q (q (w 0x2d5c5c2822a8003 0x2654471890f0ae2 0x244c2378471142a 0x244c00080f58e02) (w 0x2bcc6c7827d0b5a 0x7c57186070c6a 0xd445928b170e02 0x2c3453a8abd0162)) (q (w 0x7c31a8775163e 0xe5c0478542826b 0x2c41f2879b1656 0x4d400f8635163e) (w 0x4d600f81490eea 0x29a209dc7750039 0x1d4c813415d99de 0x7c3ba80b1026a))) (q (q (w 0x1efa09ac76d0c6a 0x1f8c1ed8391011e 0x7c3ba80b1204e 0x7c09d81350c6a) (w 0x4d63ba80b0811f 0x7c31a808f036e 0x23e00f813b1962 0x4ee39187df0fb5)) (q (w 0x5ce125838716c5 0xfc20d8ccc11ffd 0x4ec14a8763055e 0x7c571413b8fbe) (w 0x2eec7228000839f 0x7ee1cb81728003 0xd44489800101e9 0x658b8b250e02)))) (q (q (q (w 0x140c7228bc91239 0x1d043a182b109ae 0x2cdc27289251bda 0x1b3c00086150c22) (w 0x28544e8899506a2 0x29d458b8b250e02 0x6dc5868b1f03f6 0x1dd413e808f0b5a)) (q (w 0x15b400f80b1039e 0x127409d40018eea 0xe440b940f58e46 0x1dd407a8001157a) (w 0x15b43ba80b1011e 0x18547734001803e 0x2c40db902681eb 0x7c2b680010eea))) (q (q (w 0x6c47bb84aa8003 0x328a09dc3af1982 0x2b42000c76d0002 0x15cc4df41738896) (w 0x16ea019c0370066 0x4dc1f384a50bda 0x1d040a584d6806f 0x52e7358bd50e86)) (q (w 0x2cdc0a586d11ba1 0x39ac5ea80f5077e 0x1024158808c839f 0x1b4c3a1408d9c7a) (w 0xefc17a41fb8562 0xdc716420583ee 0x205c06b809c806f 0x356436b80d9015a)))))) (q (q (q (q (q (w 0x1ce450a89950952 0xd442d680f51206 0x2eec5868e450162 0x276579801f15c6) (w 0x31745cc8121166d 0x7ec6698289195e 0x23ac67c8b731126 0x27444ca809d11ce)) (q (w 0x7c5718b0d142a 0x2c5c3808abd15e6 0x52a04ecbbb09fa 0x17540ce80ab124e) (w 0x29c19d85551476 0x29640e4802d05ce 0x2654367890d0cf6 0xe5c3808a1513a2))) (q (q (w 0x32d449381fa805b 0x1401381f71c32 0x1c0470d82f50006 0x2b8c0168b0c8007) (w 0x1653a8abd003e 0xb658b8b0d01ea 0x6541e08f0f0119 0x1ebc00282890c2a)) (q (w 0x2b8c58689d1132a 0x23e41a88abd003e 0x23ac6148b731042 0x2eec04e802d11ce) (w 0x2c458b8af31206 0xa002c4fd003e 0x391407a8701039e 0x1b44416400389fa)))) (q (q (q (w 0xa246d78b370e82 0x37cc016c70103f6 0x265400188df110e 0x13f455e8a1513a2) (w 0x3d40478001006e 0x2c5c586801f15c6 0x361c7c44003963e 0x50c04c90351c36)) (q (w 0x32bc013802d1732 0xe5c3808cd30512 0x41ec52c800314ea 0x238c487892501ea) (w 0x27444ca80051116 0x2af458f8b0d142a 0x13f45798b17151e 0x1dd400f80b1006e))) (q (q (w 0x1c82001c08f0002 0xb9c0ee81d916c6 0x29641cb906f0172 0xc541898a751476) (w 0xdc001830b20f2 0x2a3c55e8001011e 0xe3ba801f0162 0x2c4001917b1649)) (q (w 0xe3bc8775003e 0x1ef48358b6313f5 0x2c43f183d50722 0xe00f87750006) (w 0x8e4002c1c10415 0xe0019026805b 0x11c87487cf1fb5 0xbfc0988262806f))))) (q (q (q (q (w 0x1ca42668b430b82 0x23c00f80370872 0x882000c0030002 0xdc42a940038e12) (w 0x4d201bcbbb17de 0x63bb801f0002 0x43fa00fc36d06a9 0x1db400040478faa)) (q (w 0x2046d1770003 0x4447f408f8c5e 0x409204cc013001e 0x399a047cb1f011e) (w 0x2e546fa85c12276 0x133439480010c52 0x23c0db8438813b 0x1f84055cb2b1ca6))) (q (q (w 0x23405540b18002 0x18bc840408d8162 0x4047808d013a 0x3d457b40018eda) (w 0x32e44548d76811b 0x23e53c8193147e 0x2c146db85c9193d 0x1a204ec6470ada)) (q (w 0xba479a80c904ee 0xdb41db808e8157 0x2a4c5558a790ada 0x21243668ef08163) (w 0x29c7e280f90f86 0x250c72a844108ae 0xc5401485e90b32 0x191c54980d50ada)))) (q (q (q (w 0xa65968ac1033a 0x208a06bc33d0151 0x17dc40c40f983a6 0x1fc43de87bb0243) (w 0xe843f987bc826b 0x2bdc6db8dd8836f 0x2e3465f41c18c8e 0x36aa0e7c31303e2)) (q (w 0xba20fdc76f0ee2 0x19474588190f26 0x19ca110cef90192 0x2c12115c5150a42) (w 0x31c59181490f4e 0x11e4804423b965a 0x37c0d18d488487 0xba431f8b2e848f))) (q (q (w 0x8d2125c3411762 0xec44b8d49083e 0x3662131c3410096 0x12bc09d84f71f2e) (w 0x35cc29b857b0b42 0x3c6a78093022a 0xb2c15f8421083e 0xe741c58bb10096)) (q (w 0x4ee1a0824705d2 0xa84142cb611b31 0x12c08a83070416 0xe2c50b839f1762) (w 0xa261a082e9073a 0x15fc242801701e1 0x20c1508d5504de 0x12ca145c3070416))))))) (q (q (q (q (q (q (w 0x80c34a8a070a6e 0x41602581050516 0xe2c3ba90db0495 0x92e1a082e91762) (w 0xebc27b8f97204d 0x12bc28f82848517 0x285c50385370516 0x431e87da850b)) (q (w 0x20c10082a10f02 0x198c2c7824b050a 0x108c6a781050236 0x12c0d681a3081e) (w 0xe741c58d311762 0x85c0ec82e9073e 0xa22082c34105d6 0x92e1a082eb03b2))) (q (q (w 0x200c25784f71b59 0xfdc503842f0a6e 0x1a548048263048e 0x92c3ba82030d22) (w 0x4546b983070b42 0x12c10b81051cc6 0xba41c58d311762 0x4161a082eb03b2)) (q (w 0x11f434b8725204d 0x37c121803a848f 0x34c45d882471996 0x353c15f82eb03b2) (w 0x8d420f81150842 0xd04174804b020a 0x44de8b2a8487 0x91e2c780e50f02)))) (q (q (q (w 0x5c09d8d931159 0x332c2c7877901e2 0x353c6b98243048e 0xbac0ec840d0842) (w 0xafc5d88d310716 0x41411a841f022a 0x4ee025834105d2 0x38401d84752011)) (q (w 0x91c665813b0f02 0x4546b9858f0486 0xafc210841f1a9e 0xe2c0ec8105046a) (w 0xba45d882eb1a62 0x8ca082c3410096 0xec07881d903fa 0x3f7c17780688277))) (q (q (w 0x12c40d484ef03fb 0xd040258d730966 0x8d450584268487 0x91e041807f057e) (w 0x8d421383010415 0x1714581424b848e 0x2ec481b4125824a 0x98e08185a50682)) (q (w 0x2caa142c3411761 0x4144cb010f3a 0x16941d082888517 0xd0417482630002) (w 0x14dc25741038206 0x8d214ac47d04c7 0x1a2101c203057e 0x13bc14ecfdf22fa))))) (q (q (q (q (w 0x11e406184b30962 0x61c0d180791ae6 0x12c7b5810301be 0x3c2157c6a10682) (w 0x90c05c877d0ef6 0x80c1578ccb08fa 0x40c1a0804b0d42 0x1a4162824a8487)) (q (w 0x92e04f84511fbe 0x4409d847b18f1 0x4ee00c81d912c2 0x332c07882bf0655) (w 0x92c258847508ee 0x30c080813b013e 0xd0402580c70172 0x4ee08282430206))) (q (q (w 0x13cc1b18f6f08c1 0xb9421e806909e2 0x92c06e84b103ba 0x3d040c08187013e) (w 0x90c072804b0102 0x68c6b980c301ce 0x60608183410276 0x24c0c0801918f9)) (q (w 0x4ec04080e70346 0x24e12181030096 0x4ee0ec83a12069 0x14fc2568c390cd9) (w 0x43cc09d82888303 0x92e00c83af1872 0x2bcc0058cdd1875 0x1552157cae31602)))) (q (q (q (w 0xabc4304125824a 0x330427890f3055f 0x60412584ad0a4a 0x1a9c06880190276) (w 0x61c14e81890d52 0xabc1d087c28303 0x13c427984e721e6 0x114425685250a7e)) (q (w 0x1aa40688181013e 0x41c204fc187053a 0x1de03b8bdf168e 0x23545ce89bd09c1) (w 0x6040928a0e8303 0x2d0412986cb0dfe 0x13ec03b88610dea 0x1fc051866d21e6))) (q (q (w 0x61c14e80670312 0x1f8c7cb907480ef 0x26c2ff83a10856 0x5045ef85fe8137) (w 0x40da04dc0190136 0x13e404d8d2305fa 0x121421e801900ee 0x27c2318493092e)) (q (w 0x29c061829d00ce 0x61c0d181891ae6 0x12c040807f01be 0x1a9c12181030682) (w 0x1de04986a90146 0x2a04dc0010011 0x2bcc79e8609193a 0x2e57188611602)))))) (q (q (q (q (q (w 0x63c0d681011762 0xd0402580771e8e 0x1aa404d810301a2 0x34c203bc2430126) (w 0x31c2b3915d09ea 0x1de0818077013f 0x2a04fc103013d 0x35cc190818f035a)) (q (w 0x26c08180d10682 0x27c12180930d52 0x1de481b400b80ee 0xc1421340a38d52) (w 0x28c1d08325043e 0x27c00580c30202 0xd04049807701c2 0x26c3bb8f948017))) (q (q (w 0x2c04986a90486 0x139c28884d480ef 0x35ca04fc0cb087e 0x28e1a080c30352) (w 0x1a401d84511119 0xe2c1b3824904a2 0x32e66583f708f6 0xec22884c51d9d)) (q (w 0x8b43ac81d900d2 0x1ddc06582bf053e 0x4f407483410096 0x1aa404d81030146) (w 0x39c07182430126 0x27c25640cb8016 0x1a421384510196 0xb9c08081dd043e)))) (q (q (q (w 0x4ec01d84771762 0x38c05180770742 0x1aa404d800b00ea 0x12c08182430126) (w 0x13c43e1400b8682 0x12b435385371da6 0x1a201dc4510962 0xe845f6803b207a)) (q (w 0x31c051813b0e66 0xd04005811b0172 0x1fcc3c040758096 0x11e41d081570fc6) (w 0x4c19482bf08ee 0x4ec39981a308ea 0x46c05c80c70146 0x2c261804b0682))) (q (q (w 0x24e6b2907080ef 0x1dc1ed841907a2 0x68c23a80130742 0x28c09d87330986) (w 0xd0408d80b9018e 0x1d603a800b0096 0x1de31e80010c85 0x2406e90090c45)) (q (w 0x1dec3bb87710c82 0x1dc00c80130652 0x1aa404d8eca8013 0x31c498877b18f2) (w 0xd04005811b0172 0x4204fc0750096 0x27a065c1d911de 0x2fb403b80a30012))))) (q (q (q (q (w 0x2c26181a30196 0x32c853804b0682 0x46c05c8bed00ee 0x130c0d1804b0682) (w 0x26c14440098016 0x246d986a10d52 0x3aca004c0750096 0x2bcc79e81250c12)) (q (w 0x27e4308ae31602 0x46c06380a717da 0x130c0c7804b0682 0xd5a06fc0750016) (w 0x353c09584251f9e 0x12c06f86a90ee6 0x2c26181a30682 0xb1411c40df8106))) (q (q (w 0x14dc03480e183ba 0x12c350847d0966 0x8481b40e38146 0x31c5f680df0002) (w 0x12c1a0800b0236 0x2c7f180e300ea 0x11dc82d40df8012 0x331c7a040e38b02)) (q (w 0x39e010809b0b72 0xd7c27986c71b31 0x282c5e9829900d2 0x37411a81dd05ca) (w 0x4c19482bf1e82 0x11e421e80e702f2 0x68c06580e3007e 0x31c03a800901be)))) (q (q (q (w 0x46c05c8bed0146 0x2c261804b0682 0x27e354809e81bb 0x11e421e80e701ba) (w 0x29c0518bed007e 0x38c03a818f018e 0x130c0d180df0196 0xd0408d80b90012)) (q (w 0x1a201fc00b0096 0x12c413784ef0776 0x27e04f80dd9e82 0x1a84101801318f1) (w 0x12c1a0811b018e 0x37c00584c30346 0x26c06e40e7807e 0xfc073809f0042))) (q (q (w 0x2406f80cb01c6 0x2e40c781a300ea 0x28c26180a7018e 0xd04025811b17da) (w 0x114401e40098016 0xb2c2a08bf3095e 0xeec03483410096 0x8d201ec3410096)) (q (w 0xb61a0804b005a 0x352201fc3d905a5 0x2c1a080c30352 0x85c01f820a80eb) (w 0x242d2828a807f 0x27e00485a5206e 0x1144009847504c5 0x3c6427886008147)))))))) (q (q (q (q (q (q (q (w 0x1a9c61b8c0322be 0x166c2d083410596 0x32e1d080750012 0xe8427884f30f85) (w 0x91c01f80a281bb 0x2405c810d112e 0x12c11a809f0742 0x77403481d90682)) (q (w 0xd045d880750472 0xf74215403f813e 0xf6418440df8fc6 0x44410b80df0f02) (w 0x43409d87330146 0xafc03482850172 0xd04025803f058a 0x163c2cd85a50016))) (q (q (w 0x27c1d080750012 0xf645f08012807f 0x28e192821f084e 0x23545da87c91659) (w 0x1bfc80385c30aaa 0xfdc29187e70436 0x10c43f1863b1b6e 0x29c1d08341043e)) (q (w 0xed405c87330026 0x12fc088821f084e 0xe841a08013027a 0x4ec399810d00ce) (w 0x131436140e38172 0xf4c83a8b4701cf 0x20439a821f084e 0x28c07182e701be)))) (q (q (q (w 0x43404d83a10682 0x26e05c813b0e66 0xf441ed8d6b20e9 0xafc21382a30536) (w 0xe841a0810d0136 0x468204dc3411762 0x1d6409d829d21de 0x1a405c810d03ba)) (q (w 0x129c24c809b03fa 0xe84065803f0942 0x16941a0804b013e 0x242c7859b0b42) (w 0x1a84070403f80ea 0x1144257409b807e 0xa1405c873308f2 0x12c3508f6b01ba))) (q (q (w 0x26c034803f0682 0x6c423f409f80ea 0xfc350859b0b42 0x4072004c0090096) (w 0x1e44988ecd0002 0x80c14a80090147 0xd0402586a11ed6 0x1d404d8069007e)) (q (w 0x1f40514009813e 0x11e405140cb88a2 0x80c06582950012 0xd0402586a11ed6) (w 0x1d404d8069007e 0x2e40824009813e 0x2601f86a10012 0xa5438f84f70ec9))))) (q (q (q (q (w 0x11e444b409f8a82 0x68c08a80b9007a 0xe8c11c809f140e 0x26c03480090596) (w 0xfc35082031ed6 0xd04025800b00ea 0x8e40ff81e28013 0x2416583410746)) (q (w 0x1b14819400b8096 0xe5201ec4af0ea2 0x3eac01e8693092a 0x1fdc2cd8115019e) (w 0x10c48c0818707ba 0x9dc13482750432 0x281c0d1800b00c6 0x2416583a30472))) (q (q (w 0x2e02583410406 0x3eac257869305e5 0x200c0f18063019e 0x16842cd81151426) (w 0x61c1e983dd0b4a 0x8d411c8a072302 0x80c00484170832 0xf6005804b0682)) (q (w 0x8d411982c503c5 0x6c43659074807f 0x353c00586950d22 0xf4c12983dd007a) (w 0xd04101803f140e 0x10c2005c0090096 0x2c162823904ea 0x2401f8a070346)))) (q (q (q (w 0xf402583410406 0x460423c8fe88013 0x1684004400b8966 0xd04101800b0b36) (w 0x1e8c59440098096 0x3f5201ec7dd0017 0x3a8c7a1803f8d5e 0x1eec1cc8d2280eb)) (q (w 0x1e8c57f409b8f7a 0x119c2358b38813f 0x16744e08c148147 0x27cc54940cb8a9e) (w 0xde418d82610ee6 0x37645c8a92819f 0x348a06fcc291c29 0x2c12070c7bf0dde))) (q (q (w 0x226a071c76f003a 0x42f403440e98dba 0x40e6e28aaa8203 0x4163d087a315f9) (w 0x315a086cfc506c5 0x2cba088c36d1bf6 0x4565608a791eaa 0x19aa08dc5f30705)) (q (w 0xd8a092c6270a72 0xbd2095ce8d192a 0xf0c559413b9082 0x210485a4141950a) (w 0x60c66a41579c16 0x327a0bcc36706c2 0x1e9454e41818b8a 0x34d45734187960a)))))) (q (q (q (q (q (w 0x6c63d18a308347 0x2cba0f1ce05165d 0x1db47ca41fd9b4a 0x2aac4e189e683ff) (w 0x2a4c5978af7147e 0x82e0ab8b111582 0x28f455f81e31521 0x85e0a48f9483c7)) (q (w 0x165473942198eda 0x87e36d881a8437 0x2f2a0c4c1890239 0x1e8c549423389ee) (w 0x28040008a1c8473 0x5c610381708487 0x2c6c52e846d0549 0x1dbc4b78af715aa))) (q (q (w 0x91e2ce87711c3a 0x13d421d83f300d1 0x792125c6af02ca 0x6ba0f2c7ff0b3e) (w 0x36cc335867302be 0x396a0d7cf410102 0x6b43ae80fd0102 0x94e3b887730cca)) (q (w 0x2b1a131c7a315a9 0x14411642858f46 0x78c57a4085810a 0x3edc38b817c83c7) (w 0x8da145cf952066 0x1d7c5f98005800a 0xaa4040807f1e82 0x16740258d4f068e)))) (q (q (q (w 0x11b47c28bfe852b 0xa763fb8d828537 0xa9603182491ad5 0x21e2157c7a31fdd) (w 0xabc50142b18d46 0xabe3b7801d0eda 0x3d2210fc21f1915 0x167c15842b98be6)) (q (w 0xaee7e48f448563 0x407215ec6a51799 0x1fbc15d42bf8eda 0x4400782bf1262) (w 0x1db47f782af0026 0xaee3048c9e855f 0xb062f483d71fb9 0x22d404c88b7003a))) (q (q (w 0x1e8c3d087a51262 0x4c008800f0f32 0x3fbc32380770d02 0x1db43b788cd0ee2) (w 0xb8e00e8f448587 0xbce1618e7d0b2a 0x1e8c45a821d1f41 0x44007801305c6)) (q (w 0x1dcc3b780fd1fde 0x4400780130072 0x1dc41618e7d0ffe 0x239434542e38eda) (w 0x2641e588b685fb 0x255c3d087a5116a 0x1e64448893110b6 0x4400780d51aea))))) (q (q (q (q (w 0x24e41618e7d0026 0xb8c49a83c30ee2 0x22d217fc76d1fde 0x41743d1901b044a) (w 0xbcc17f88e9068e 0x332c3b98f1b0ede 0x4400780130072 0xe616a876d1fde)) (q (w 0xf0c0a48225043d 0x6c17f88e90b46 0x24d44bf876d1fde 0xb0c73e803905c6) (w 0x3c0088013055e 0x6e3b68fef1e8a 0x4c00d87731265 0x406200dc011001e))) (q (q (w 0xb0c73e801b0fe2 0x4d200dc76d1fde 0x24c43d08099125e 0x3fbc00d816f057e) (w 0x4c1618e7d0eda 0x382007c011001e 0x3c716401196ce 0x6e2e28bc28027)) (q (w 0x1ef2008c0110135 0xe63f0899f0242 0x289a04cc19d0ca5 0x2dba070ca310f56) (w 0x1e8c559416f91ae 0x4212157c149043f 0x331415fc0c9168e 0x30443f987dd1582)))) (q (q (q (w 0xafc72a42e38bd2 0x30443f987dd1582 0x1dbc0c242bf8bd2 0xafc1108599168e) (w 0x17a460886cd05c6 0x1f7456087ef055e 0x3cea0c2c7f30fe2 0x61410f42219f8e)) (q (w 0x6163f987dd1582 0xabe3d1855515b1 0x3b9215fc5311bb9 0x8ec5a38c11079a) (w 0x30c751814905ce 0xe5c19f82e90172 0x118c01d423b8fba 0x1e142868c270096))) (q (q (w 0x77449080690ede 0x36dc57b823b1f9e 0x2e406180a705ce 0x2b9c2e287ef05d2) (w 0xe5c7518149160a 0x1fc43ee8b11067e 0x7761cb82208077 0x3a01dc7710075)) (q (w 0x88603e807b00f2 0x4f417083f506c5 0xec05382ae8477 0x9545a38c110b86) (w 0x1f743b9823b00fe 0xb9c0e182690fe6 0x3a8c0a480b903ba 0xe5c19f82e90186))))))) (q (q (q (q (q (q (w 0x502157c94d1a0a 0x1bfc15787c90f46 0x9545a384c50d86 0x1dc46db823b00fe) (w 0x1fcc3ee87730076 0x88413480690fe2 0x52406181dd0386 0xba405c82e71d46)) (q (w 0x1efa01dc397067e 0x1a401d87bd09f2 0x30c05c81dd04d2 0x3a8c17382e90292) (w 0x318a01dc397067e 0x1a402381630386 0x13e4772826d1a4a 0x30e1cb87bd0f7e))) (q (q (w 0x378a0eec0631bf9 0x35940348d610142 0x1efc27c801503ba 0x52211dc3970f7a) (w 0x8ec06182af8bd2 0x318a061c3970f7e 0x70c13481dd019a 0x9a40cc4047808e)) (q (w 0xabc77280471a4a 0x11e061803b072e 0xe5c03387870155 0x3360238c110186) (w 0x15842b284f70e5d 0x13dc3c289428333 0x1e1c17480ab1e2e 0xe5c79d83670306)))) (q (q (q (w 0x8ee06180471822 0x1bb412a82990469 0x2ac02481c3079a 0x1e4c3c7859905ce) (w 0x1fcc028803b072e 0x2d1a028c0c30fde 0x3242b241c38192 0x13dc2b04255968e)) (q (w 0x1fbc12a86f90533 0x8ec02880c31822 0x11e06680471822 0x1f243d1870515fd) (w 0x33670281b080a3 0x33411dc7a31509 0x2c140c08a3e819b 0x2d7c0668a9315ce))) (q (q (w 0x3f0457441819b6e 0x5243b8818104ab 0xb8e3d18afa8303 0x1dcc0c042f39636) (w 0x1fc401d8047030a 0x2be2023c0c30fba 0x3363b980cd0f46 0x3d4c851818b1931)) (q (w 0x1fcc0a482af16fe 0x5c00a80c30fba 0x170c64f4181808e 0xc9c3c98a930aca) (w 0x2d620c5c0c105d2 0x2a4c47c83271a0a 0x2b9c2e28c9f0c9e 0x2c1451f819d0316))))) (q (q (q (q (w 0xe5c0c280cd1622 0x6046db80470076 0x11e06187f10fba 0x952066c7a315d1) (w 0x60406187dd008e 0x20c1fa40478ee2 0x20409f80ee8187 0x76c3c8822105a2)) (q (w 0x34942fe84531bc6 0x39542b285671e5a 0x3a9402382e905da 0x12c43c8809281df) (w 0x24e22980471e5a 0x1343de87830961 0x24c17390bd04ee 0x114c23a85611a4a))) (q (q (w 0x1a0407780c91d4a 0x1a414c87c28127 0x1d048cb413f9a4a 0x253c1328cb919f2) (w 0x1a0410a835d129a 0x61634f8b288303 0x6140de8d470301 0x1e4436686ef1b6e)) (q (w 0x1a043df87c31d52 0x6f469b81808317 0x1a0436686ef030a 0x6043c387bc8303) (w 0x62c2f4855f1b6e 0x1340ed82e70672 0x11c04982211f9e 0x32409f80c11d4a)))) (q (q (q (w 0x3d02049c68101de 0x19c2a58f2d0f16 0x1a0407780c9027e 0x1ef43c18f408303) (w 0xb9c85e8277009a 0x19c752854b0302 0x1a0407780c9027e 0x2048338092827f)) (q (w 0x1a0402380ef027e 0x36e405440938eda 0x1efc2fc8d6481df 0x6063d58ac6827f) (w 0x2edc33c4185952e 0x28e46a78a568317 0x44247d341bd959e 0x85670690f9018e))) (q (q (w 0xce4110c7ff0f2d 0xa6630e904a84ab 0xc0a17fc5f30f7d 0x3edc8ae43019f6e) (w 0xc162cb8e6e8607 0x45744307818e 0xc263d287ab15ee 0x2bdc0bf8b691e65)) (q (w 0x1b346a88f9482ff 0x2c142e28ad51882 0x1b6c6a88b2e8643 0x1411a43258d9a) (w 0x1a942ce87730092 0x330c5db8c50800b 0x4a193c1d3061e 0x40203dc07d00f6)))))) (q (q (q (q (q (w 0x1f619a8da91fbe 0x2c9203cc07900f5 0xf4c009407b8e06 0xca61e983608203) (w 0x28fa195c27703bd 0x17d42b242818502 0x9441b343358192 0xd2e00e8f948683)) (q (w 0x115c71c838f06c5 0x1e21a6c5610aca 0x56403440bf817e 0x720acc36320d6) (w 0x1e8c58d43538bd6 0xc863d1832086ab 0xd5e5328c4714d1 0xf546a781490641))) (q (q (w 0x354427c83911fc2 0x1f9c0a485ff0fe6 0xc843d18a3e8643 0x13e41c88fe107aa) (w 0x5242ff87f31aa2 0x34145dc8f7e8643 0x29e43b8817e86b3 0xbcc1ac894d00a2)) (q (w 0x18040af84310596 0xed41ea83cf0686 0x354427c83911fc2 0x17fc02387f30ede) (w 0xc8407981490b86 0x1dc46db43218fce 0x3f841ea832106b3 0x1fcc6a884f90722)))) (q (q (q (w 0xc865ae81490bfe 0x353c5748eab1461 0x33e47808ac70ee2 0x2bfc3828051129e) (w 0x29ac57c8a8506b2 0xb2c1798321160a 0xf540af8431054e 0x1dbc30083b5079e)) (q (w 0x35443f984f91fc2 0x170c3f383430722 0xc860a485ff008e 0x2621acc14906b1) (w 0x1e9c51b40998a62 0x2bfc3d38b1c86bf 0xd663b6835886e3 0x28b45408c9f15ad))) (q (q (w 0x170c6a787730ee2 0x3374623437595b6 0x2b6c56b83879daa 0x2b743b88ac315b2) (w 0x2abc1ba8ae10b86 0x1dbc0a483590642 0x2be475a8a3086eb 0xe363d18a6b1566)) (q (w 0x29b45758eab1465 0x388464f8a62872b 0xe7e69487bc873b 0xe745348eb51561) (w 0x240c5dd8ed6873b 0x238c7848e1a8747 0x33c401b43b39116 0x2eec1d185550d9a))))) (q (q (q (q (w 0x1e8c3b6817e876f 0xe541ce8a231462 0x5242ff80470b86 0xbc41ba83590642) (w 0x32ac56442f18ee2 0x2c8a1cecb0715d6 0x70459443cb8f46 0x1e841e58afc879f)) (q (w 0x32f457843cb879e 0x2bec76a8b14879f 0x309447b83cf188e 0x112c2a988d51776) (w 0x1e8c3b68ad487b3 0x1dc41ce83d9158e 0x170c3b782f11a9e 0xbc61ba83590292))) (q (q (w 0x3fc655816f079d 0xbc41ba83590b86 0x2bb415f8aca81ff 0x52407f8afb162a) (w 0x3ad452f40ff86ea 0x353c3b98a2514fa 0x5bc3b780fe82df 0x5242ff80470b86)) (q (w 0xbc41ba83590642 0x1dbc6558b0681ff 0x1dcc543416f9592 0x3fe3b882f101fe) (w 0xafe52f8eb51449 0x2b9a178c7a31581 0x52456c876d0f46 0x2ba46558afa86eb)))) (q (q (q (w 0x2c6a1cec7a3158e 0xe7456a8af71956 0x1dc46a7876f0eda 0xdd40a485c306b2) (w 0x29f47558a28873b 0x3f121e7cab114c6 0x1c643de87610a82 0x35fc2d3835f0dce)) (q (w 0x3aac51887a302fe 0xd7e0a485ff0b86 0xd7c5118e050971 0xd7e0a485ff008e) (w 0xd7c5348eb5145d 0x5242ff8047079e 0xe741e782bf0b86 0x3fc3b886a50ee6))) (q (q (w 0x17fc023832106b2 0x3fe1ba81490b86 0x2bac1ca8d4f02dd 0x1dc41ba80ff150e) (w 0x11c2e183590ee6 0x155207fc1490bfe 0x27641868bbb006e 0x2efc61d416f943a)) (q (w 0x232c25d85290a0a 0xafe26c84351056 0x2360468cdd0ba1 0x48c42a8dbd102d) (w 0xde415f85af011a 0x1e8c50e8b2902de 0x38a45ea88731b6e 0x2d7c5dd85531c8a))))))))) (q (q (q (q (q (q (q (q (w 0x3fc2ff87ef0fba 0xbc41a881490b86 0xc8407f85ff0fba 0x3fc3ee8fc10292) (w 0x2b52046c1490bfe 0x350c3d18b29197a 0x15c432780d1031e 0x23447188f71f82)) (q (w 0x1fbc3ee8b5f1b6e 0x5242e180ff0bfe 0x1443b78afa811b 0x142091c94b00a3) (w 0x22f423940518786 0x193477e84ff0a92 0x15bc2198cbd1e22 0x32e461488fd1042))) (q (q (w 0x1444a6895112a6 0x48c5dd8bef0aa6 0x2c141868d8f0786 0x28045598aff15d2) (w 0x2d7c6db808d1302 0x3fc2ff87ef0fba 0x1460a485c30642 0x1f7402882391509)) (q (w 0x68c0a485ff01fe 0x5242ff80ff0fba 0x6ac7a040518ee6 0x3d1c8c98362811b) (w 0x234040808307ea 0xd1c354804b0b4a 0xd840c183f48247 0x98c56341a386ce)))) (q (q (q (w 0x6ac1e582f28357 0x170c5af81230d6a 0x1edc3ee87ef0642 0x1440a485ff01fe) (w 0x29aa028c76f0ee6 0x1f7402380511efe 0x1460a485ff01fe 0x37bc69a8db70719)) (q (w 0x11c2e18db700a2 0x17fc07f87dd0642 0xd8a028c7710292 0x11c7ca40ff8446) (w 0x1fc42cf8d7e8247 0x17142a78dee8447 0x9ba131cb051622 0x5c64b8081090a))) (q (q (w 0x12c354905d1a86 0xff40b7426f8b4a 0x224c47c82f70c9e 0x15c447188eb1852) (w 0x2a4c186826f01a2 0x98c6a787730fde 0x29e41118b110b8a 0x2c143b88af70d52)) (q (w 0x153c1fc876f003a 0x98e00e8dc682df 0x11c555876f0a9e 0x1edc5f5881884df) (w 0x1dcc2cc8b1b0126 0x1fbc1378ae70ede 0x98a137c7710fe2 0x9bc3b787970b32))))) (q (q (q (q (w 0x1aa419e80471556 0x1dcc6a7817e84c7 0x17140b78ac10fe6 0x88c5888b051b6e) (w 0x1dc4354826314f2 0x35c2a781490a9e 0x31740678ed082df 0x224c41088f91cf6)) (q (w 0x23ac61485cb17de 0x36dc46e8c9f11c6 0xc344ec899d160a 0x2c440ce8af701aa) (w 0x5fe13180a8819f 0x28fc06780290161 0x1dc457b82231622 0x1fbc59487731526))) (q (q (w 0x29e46bf87f31582 0x1664354876f04c6 0x1582014c16f15ce 0xaa4040808d05a2) (w 0x5fc3b780290096 0x16646bf87ef0fe6 0x5bc57387710ee6 0x1aa41318a790446)) (q (w 0x36dc2e183868053 0x2bdc4a18561160a 0x373c66c40b19622 0x395406280cf968e) (w 0x25645918b050bd2 0x22fc5ce8c251b16 0x14c405884410916 0x2c6c2368b291622)))) (q (q (q (w 0xa42ce8af715aa 0x5be2e28b048163 0x2b9c0bfc01d0382 0xa456a8b1b0162) (w 0x3c82058cb291622 0x7067e287ef0bf6 0x3b0a111c3df1d6d 0x1b22131cbe317f2)) (q (w 0x3e52137c6c50a36 0x425a154c6af1b1a 0xaa41b342bf87c2 0x1c6c00981830d76) (w 0x1b9c38e86bd0e32 0x436a168c71913a6 0xd9c1f742f187a6 0xafc1688b2f05e2))) (q (q (w 0x1c6400981830552 0x1c7435e871b0d76 0xc3c44441838dce 0x2c6c5498a5d0553) (w 0x30e04080c2857f 0x2d4a168c7f10f75 0x4a178c82f1c26 0x35fa179c71b0e3a)) (q (w 0x2b6a190c5950ff6 0xce4538435992be 0x6de37381b686bf 0x4d21bac7f11a41) (w 0xe1e78f813f0d5e 0xe846e1835f1ac9 0xea41cf435f8fe6 0x6b42d08674871b)))))) (q (q (q (q (q (w 0xe763d18a5c872b 0x5621cfc7ab1489 0x820acc4f90d5e 0x863b787ef1f92) (w 0x16641d0c0ef0f2d 0x1db484380210c02 0x187457d40218fde 0x19841d043cb95da)) (q (w 0x9c43b580210bc6 0x59403488191f8a 0x1db43f787bb0f7a 0xa5c02883aa8043) (w 0x3874605429782ca 0x36e41c4cae70712 0xa5c6a882cb0743 0x36dc3b9836b0b86))) (q (q (w 0xa5e3f787710eda 0x1fbc3dd85ed1b71 0xa5c0238103008e 0x17dc2f685fb09e2) (w 0x1ef401080671716 0x863b687ef0f76 0xa5e7ec8d171545 0x293a1e7c105020d)) (q (w 0x3a4c58243d98552 0x1bcc5b183db820a 0xf763b680210dce 0x1b9c1f2c001052d) (w 0x1fbc1ee8f210042 0x1fbc1ee8f211f26 0x29403c40218042 0xf761f29070814b)))) (q (q (q (w 0x29ac518832715b1 0x2b02193cac7149e 0x3765558a3f01ba 0x7063f781c11879) (w 0x2a121f2c7890041 0x39ba193c7a3064e 0x355c61e85f31886 0x1db40fd83270382)) (q (w 0x1a6435187ef07ca 0x720fdc0210d4a 0x8434c87ef1f92 0x170c7a4829687cb) (w 0x1eac57d43ed9956 0xfb40ae8ab087df 0x576689818107de 0x2a6c54b83ed1541))) (q (q (w 0x1a943f7815d1532 0xf9401086990d46 0x29bc07c8a5282bb 0x8422586990d4a) (w 0xd5c0a68a4c81f3 0x1d6c04480f9188e 0x236c61288c50066 0x1ebc225855311aa)) (q (w 0x1a8c1a886990d4a 0x57479085c30042 0x218c17840f98fde 0x37cc16e83b7015a) (w 0x2b622681d3143e 0x1adc0c0ce450dc9 0x2f2461682ad0d0e 0x22145bd886716e6))))) (q (q (q (q (w 0x53422680ad1106 0x2b2c564830f03e2 0x29244fa8aad14fe 0x3e44dc897514ca) (w 0x1a6435287390f5e 0xd441f281fb01e6 0x170c01086a31e4a 0x3e63f7815d1e42)) (q (w 0x3bdc0f8846d1d29 0x2b0c5258add1502 0x1a8c35280f915ae 0x311a07cc0210d32) (w 0x293a0aec91510b6 0x11b463681fb873e 0xf9407c81c102ba 0x2a120aec0210d4a))) (q (q (w 0x574178ca7b0f56 0x57607c81c107ca 0xf940ae83ef1541 0x3e40e080210d32) (w 0x29345e88aec82bb 0x2a6c5348ab11506 0x8434c86a502ba 0x7040c280f90382)) (q (w 0xf9401086a301f2 0x576244867c81f3 0x7c463681d30c62 0x2dcc433888b1206) (w 0x1dc407c4357911e 0xc3c0ae821081f3 0x29f40f88c6d03a6 0x219c4458903148e)))) (q (q (q (w 0x293a0aec88f16e6 0x311c52942118f46 0xe221cfca49149a 0x170c1b590a10f4a) (w 0x1fbc14b8dc3053a 0x3e41f286a30d4a 0x224442d86990eda 0x30b41cf429d8042)) (q (w 0x216c14e8d510d9a 0x1a9444588911206 0x3e401086a30d32 0x25241a283ce853b) (w 0x1a946a886e70eae 0xe261f280210d46 0x7b40f480d908c9 0x2c6c07a8e710ade))) (q (q (w 0xbd417b89891596 0xcc1878b6d1e16 0x238c044808b073e 0x36e484e40339182) (w 0xce0198bbb0aa6 0xcc5258dd515b9 0x2263558ae68067 0x22e57b83ed1635)) (q (w 0x2260448db915aa 0x22414e86a50065 0xf943b680f90712 0x1fbc01086990d46) (w 0x170c6e182968067 0xe241f287ef0066 0xa5a019c0f90eda 0xe24019808992ee))))))) (q (q (q (q (q (q (w 0x2f5c3b680f907ca 0x3f5c534403381f2 0x2bb454d8d1906ae 0x2ac45628a83149a) (w 0xc4c1ab8ec881eb 0x2c145598a6b03e2 0xa765278a8515f6 0xd5c68c8ec91d1d)) (q (w 0x1ebc1ce819f03e2 0x3dfc01086a50896 0x1a641f2829d0472 0x5320cfc0210d4a) (w 0x7c4187815d0276 0x291c53e8a630896 0x1ebc0cf89b513e2 0xa741aa80210d4a))) (q (q (w 0x84352869907ca 0x1e94850413b8ee6 0x17145b788d5184a 0x170c78f8b0882bb) (w 0x2bac2368cab0532 0x36dc045815d160e 0x1a643f787711d7e 0x11c1f280210d46)) (q (w 0x4ec02381870276 0x1a8c1f281ab07ca 0x10c2045c76d0042 0x1bc43ab8bcb1736) (w 0x5762fb8bca8277 0xf9402381b7052d 0xf9419341878116 0x1db42a781070ee6)))) (q (q (q (w 0x8435286a3030e 0xdac2e183a0820f 0x4ec6a887bd0f76 0x41c3b883451b6e) (w 0x153c1f286a50fde 0x1db401087730116 0x3c940444107830e 0xf9404581070113)) (q (w 0x84c1848a9a8117 0x6143b883e501c2 0x7ec01086a307ca 0xbc401083e50d4a) (w 0x1db458d40e187ca 0x1dc401983cb020f 0x1a640708a6f1512 0x3502019c3e50042))) (q (q (w 0xc7402180730ee2 0x28b45338d631eea 0x2b0c5258add1502 0x1a6435280330382) (w 0xce04580210d46 0x11c04583e51a29 0xcc3f78fd70066 0x5ec1e580f88067)) (q (w 0xf9435186a5009e 0x8434c8add0066 0x1a643b881070116 0x1a6456e8bd70042) (w 0x2b6a021c08b0042 0x245442d895f0112 0x2a0456b846d18da 0x2f5c5618ad91496))))) (q (q (q (q (w 0x8435186a50ee2 0x1ce021808b07ca 0x2a6442d8f2506b1 0x11b46368f23122a) (w 0x2243b88ad68113 0x2b645258a81155e 0x8435186a51586 0x1cc021808b07ca)) (q (w 0x40c30e829c8087 0xf943f780f50eda 0x5ec07c86990382 0x1a8c02780330ee2) (w 0x1cc02180210d4a 0x1a8c02181c1030a 0x863b983e50042 0xda2019c16f15cd))) (q (q (w 0x1cac00940438252 0x847ca40738e52 0x2c1400d8a3e8113 0x82200dcb1115ce) (w 0x841b8408b853e 0x3d63b683da81c3 0x3e63288cdd1925 0x16747e281a10439)) (q (w 0xabc0a482250f7e 0x1b3c0e98ec0820f 0x1e8452e8b290632 0xc646f0413b9f02) (w 0x4ec52a81d30cfa 0x1dcc078413b9f02 0x2c4c14d8acd1a86 0x2c43d08b1d15de)))) (q (q (q (w 0x6cc09d87710ede 0x4c409c81371c72 0x3954220900d014e 0x132c0a480210ac2) (w 0x3ec02381070fe2 0x40cc83882af0232 0x5d2058c0f50002 0x377c1ae86131222)) (q (w 0x2c8c5778b13159a 0x373c20040f1963a 0x1e845de86070b72 0x16742cc876f01e2) (w 0x132c07d80b10b0e 0xabc08c81070fe2 0x41c401080470292 0x2c607a80012066))) (q (q (w 0x58413a82e50755 0x2b542838b1a81e3 0x3ee7028a9a81eb 0x2ca2083c1e3161d) (w 0x8da07acb2301ea 0x1e6407a411983ae 0x1cb417540f59642 0x16740638f4320de)) (q (w 0x20c68d413b867a 0x1ff41658599000a 0x5be352834312de 0x159480684570e5d) (w 0x33320bacfb70ac2 0x4405841858002 0x39540629166830f 0x67e2ce80b10bd2)))))) (q (q (q (q (q (w 0xcda0d0c3a905d1 0x2bfc4a1819f08ae 0x16943ee8b290f46 0x1efc2fe8d648357) (w 0x2d9c69287ba8367 0x3840dbc1b30732 0x6ac6a782250daa 0x1dcc16a85a50ede)) (q (w 0x1d40068dc68357 0x2a9419f85a50eda 0x42da03ac76f0076 0xec55280750fba) (w 0xf457f403b8ada 0xec53981ab003a 0xab40c0403d8ede 0x2dec4338bc9185a))) (q (q (w 0x11340568883110a 0x1ad4585814d0b8a 0x1b54070818706a2 0x1dcc7088a8d03e2) (w 0x2bfc01e8d4f037a 0x29cc0d58ae1003a 0x28444e689910076 0x121c3b78b1501e6)) (q (w 0xab201dcb271576 0xf618c8a1f10fe 0xee01d877115e1 0xea03accbb16d9) (w 0xee01d81851b7e 0x10c2005c76d0015 0xe2c60d8c8d059e 0x7c41878e3a815b)))) (q (q (q (w 0x2a945a38d5081c3 0x2ca43d28f8b0162 0x6061878de4829b 0x400e80970299) (w 0x1dbc01d800b15fe 0x26ec78286c28077 0x6147c540979b9e 0x250c04f414d964e)) (q (w 0x13c3b8817a813f 0x53404f8b28830b 0x94a04fc59d0eda 0xd140d680fd0312) (w 0x17ac2b240fd8ee2 0x17a4067414d818a 0x27c01d876f0162 0x2c57f814d0002))) (q (q (w 0x45948ff90b3a 0x2bfa01dc00b15fe 0x1dbc01d801d0016 0x35430e881e8017) (w 0x424c51e8af51122 0x28e201dcb031522 0x171425e409f8016 0x5600a813c819f)) (q (w 0x1e200bc0170279 0x4e403c40a18142 0x2e605c80788273 0x1e205dc0bb00f1) (w 0x4cc03c40b7816e 0x4b609680788267 0x2c203cc0c100f1 0x400640c19f0e))))) (q (q (q (q (w 0x4f61459096801b 0x272088c30d0221 0x466c409d8f32 0x626000903a830f) (w 0x2520b8c00102e1 0x387414a40958f8a 0x6f688881f28357 0x2aaa0e0c0011379)) (q (w 0xe047e941e39b72 0x1e8c55541f39a0e 0x876296849083f7 0x8e62878283106d) (w 0x522129c161168d 0x1db45558db90436 0x2d1c3f8813f02c2 0xb44553428b954e))) (q (q (w 0x3e446dc85e30516 0x2aa40e090968517 0x70414583dc8383 0xa5609d801c8517) (w 0x373a14bc0011e51 0xbc13882370096 0x443c5a380f10756 0x67c2f489431caa)) (q (w 0x16740a683470162 0xa5414b83eb01e3 0x702138c001003a 0x1db40f141c18042) (w 0x8cc3dd41e3803a 0x17cc2ca85610f7e 0x3ec51342338fe2 0x29ec13282710ee2)))) (q (q (q (w 0x2a7c0608a951542 0x1dcc0f18c330fe2 0x7ec54e8aa10e0a 0x2aac55289cf1552) (w 0x3c7a07dc76d0382 0x257a01fc1b3007e 0x257a0e0c609193a 0x17240e041e399ba)) (q (w 0x7ee2ce858a8383 0x242a07dc76f01f5 0xc633d803119ae 0x2a9a110c32d0441) (w 0x1fd415c426581f6 0x1cec2468e5e84e3 0x58c30242978e0e 0x16e214cc07d1a62))) (q (q (w 0x43f214dc51d0a2e 0x16543cb402f805e 0x1e9407d429d8ff6 0xab64ad80fa853f) (w 0x179c2df82070271 0x44a40f584c70dd2 0xae62368da683d7 0x1d1c12d82831025)) (q (w 0x4dc5c0425b8e82 0x16fc28c80128507 0xb3e14182e10b76 0x2c62168c7f10021) (w 0x1c0c57e42e5a33e 0x5a454942eb95fe 0x36dc07c416995ee 0x13dc40c40f995ee)))))))) (q (q (q (q (q (q (w 0x1fc486182ff026a 0xe0c09742f18be6 0x17cc3f882332186 0x1dbc3b881ae825f) (w 0x1a8c2cf81af809a 0x3faa119c5450ff6 0xbd62bb80830a3e 0x1cdc3a582670d91)) (q (w 0x3fac11584d11d0e 0x20c03f86448457 0x86c7f286730456 0xbd4158810f0226) (w 0x15143b6845308ae 0x1dbc119859f0f2e 0x8ae3fd86a30ee2 0x8ac2b3810f1cd1))) (q (q (w 0x1a8c3fd87970a8a 0x862087c2330b3e 0x3d02087c10f0042 0x8662cf876f0ee2) (w 0x3a0c089822b9b66 0x1e5c27a893d0cd6 0x3e52119c0650b3e 0x44c33a85f70bc2)) (q (w 0x1db411984b5009a 0x8aa119c59f0f2e 0x142c3cb42f58b3e 0x43c3b6859f034e) (w 0x3be2f180ee85ef 0x1e5c3b682f70136 0x19d4198876f0b3e 0xbd40268f2d0226)))) (q (q (q (w 0x2c2089c59f0f2e 0x86428b851f131e 0x57c034818d0966 0x8cc089866b0ce6) (w 0x2c2089c59f0f2e 0x44c35785f91aca 0x19d40c6822a8227 0x167c3cb81130cd6)) (q (w 0xab41a8904e8227 0x38343b68113034e 0x2c2cf87970666 0x167c0d7876f021e) (w 0xfa4268898e8227 0x14e429f86f5233a 0x57c1788c3882bf 0xcac79c82ec82bf))) (q (q (w 0x1abc00c845303ba 0x117c12e919c831b 0x6340af8603027e 0x1dbc357853f0eda) (w 0x263c0bc82ac82bf 0x9b479c85f30dea 0x774195806905da 0x10f400c86af0eda)) (q (w 0x1dc40af84b1090a 0x43c3b783490ee6 0x44c29c853f0b3e 0xf7c009415f809a) (w 0x6be1b0818d87c2 0x1fc0508df7002d 0x68c1b38633131e 0xbb4156836102f2))))) (q (q (q (q (w 0x18c13b826d04f2 0x2d6c0eec6f50dfa 0x57c3b783490ee6 0x14fc2cf810f0eda) (w 0x89400e415f8226 0x89616880b08433 0x1e640d3422b853e 0x1db43b780a90456)) (q (w 0x167c3cb83331c1a 0x4a0afc10f02be 0x2a472682831aa6 0x2a63b980b106e6) (w 0x2a20d3cda10e69 0x7fc00e85df1ade 0x14fc3cb810f0eda 0x1dbc0af81130a72))) (q (q (w 0x1eea054c59f0ee6 0x2a404d813501de 0x167c3b6879702be 0xa2c3f881b68137) (w 0x2c43b68dc71f2a 0x3ec4d781688153 0x3be549830f03e2 0x1a8c190862d1bd1)) (q (w 0x466c3668b2912d2 0x2a4c52e80ef1e9a 0x43c1b940ef81f6 0x3be34087af01de) (w 0x2cbc3f882191b8d 0x1a042cf80fb01de 0x2cbc16a8ec481df 0x2b9c2318ba08227)))) (q (q (q (w 0x44c35183210562 0x1a040778351044a 0x28fc0268a9314ba 0x954332822114f2) (w 0x1dbc58d859f0136 0x2cbc8cd81128137 0x2a4c594876f14ba 0x1a8c05889770ee6)) (q (w 0x1b6c83640ef8136 0x2b0418c8b29165e 0x864081411394ba 0x44c05882d10b3e) (w 0x1dbc04d86a301de 0x4d66e380fa81df 0xd2c10a85f11d05 0x3cd417381610a7e))) (q (q (w 0x98c0e4878b220a 0x7c456083730626 0x2c6c2cf87731526 0xe1c5978a5d0ede) (w 0x2ca40778a790162 0x4920afc09b0d46 0x55478b80130bbe 0x2441b38329035a)) (q (w 0x32341c580ad079a 0x425c2cf83391b12 0x3bc53c838702be 0x26e04d86a30162) (w 0x92404581db038d 0x114c034912900f2 0xcd487e877308ae 0x425c7ca801d0436)))))) (w 0x1fec08980b114f2 0x1dbc04d87f10ffe 0x8b8b3e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,1612350795918270511),(2,41377109999037996752905982617736036521),(3,14942159955973048942596),(4,38552297629426327288967101697735540889),(5,136905305038960),(6,1121522765751042260),(7,136903023509662),(8,1153060608600187067),(9,13825851550),(10,981874339568910491),(11,981891931754954907),(13,5152286702359403411146715857068068),(14,136904634491092),(15,94903075195733588503248922),(16,16980582641),(17,210470662604424519479910858758),(19,1612349146651091011),(20,9372085537052864880766),(21,11806208974138999431207),(22,4706088541220902511881684694409369),(23,9187541526327622066389),(24,653664984396393754718793662488),(25,9371927890719908044893),(26,6912925703),(27,8457992611381862605087017934127110),(28,1148557009039925429),(29,5111707026661596147591558800048190),(30,292763115857453094),(31,1153060608600088757),(33,855786744947400861),(34,145138219417609),(35,139104932552885),(36,13423018121),(38,11275534473),(39,13423149193),(40,9187487476534151176361),(46,15089778950057228369924),(47,1139541013624791229),(48,11363464596172608692259),(52,13691617436),(56,14942214005766452543494),(57,140203773485214),(58,14130669865311754706985),(59,1008928926440472734),(60,959373385405841557),(61,1117024657506951275),(62,959378883769442473),(66,594269254085536595229594140808),(67,918837140468826260),(68,139654688809178),(69,9372067509460215857278),(70,39881545962095649446259689018793468040),(71,42207329752490841992305382543248048188),(72,1121502422705283220),(73,2821383228732960750267354405740159473290748007),(74,945862360605771472568404926574),(75,76171182144862936817533125),(76,106389641527147772022104089),(78,628939431026265092363137769497),(79,136905304703000),(80,106663500800149),(81,17115291237433247915540746219387142148),(82,873787398487720084),(84,136904298938581),(85,71636714043979869497786549),(88,2040042),(89,1139547607875961019),(91,873787398689071253),(92,873797844385079445),(93,959373384130699413),(94,1121528813467279513),(95,959373384130732181),(96,139104932815041),(97,1144028117692047542),(101,76775977001475885534470167),(102,119861129764950),(103,106389051217826065483833375),(105,1540300897387798553),(107,1144051206966288510),(110,628931575259323215972615831639),(111,15532622428658716827673),(112,10920936392637800587272),(113,1144051208777875546),(115,1071986469458518211),(116,14315182367881767813124),(117,1333164457022914577),(118,38387453493357689707175991),(120,5132066190059984538305297040875673),(122,5152356033651507408383271385178199),(124,42207532665728836247662420587872256025),(125,16711630906),(126,616562149611366965673928630408),(127,70729097265501268687995034),(128,927847638929727662),(129,139652607983742),(130,15705260159),(131,628949710548714122194229330044),(134,1139522868662984858),(135,9187564039926101573800),(136,2398342472200383365140),(138,762647840287363581533026189332),(140,70124486732196270763696264),(141,9445872500154369089723),(143,5050894465009030978569448900337857),(144,1139534415615467701),(145,1144051209181028533),(146,77379554481081765521383625),(147,578493317627761946534930953163900851453958),(149,76169411041232688092758165),(150,873801142919995547),(151,76473745650166571187478708),(153,873801142920011931),(154,139654688620730),(156,986394983572717723),(157,9187464954135887290521),(158,9372081029057204691157),(159,1153060608600187068),(160,8043645207329901330495),(163,102770500966292360578662429),(164,16711901396),(165,500952138589626941808100802910167341694982),(166,986407079945412761),(168,11806208975238511067165),(169,72846562326909968094437547),(171,1144019870952112191),(172,1067474620675244219),(174,1139534415615500477),(181,10625756950164750401559),(182,846779545894019226),(183,616566986126437288467179774121),(184,584378731052155641030222561406),(185,136352864313413),(186,8634062633576015929516),(187,12986944724889437282336),(188,76775607953990680858509482),(189,616558824954601489610138919048),(190,1085498367852109997),(191,345768261678526395639748600456262667903049),(192,15385557452094957854761),(193,1085498917742534847),(194,75263491484806059574755481),(195,72544257098552912425738442),(196,72544257098552912358441155),(197,20737523780),(198,113262516986039),(201,767599599042507517036168462398),(204,8744747601617900372123),(207,9335174018015067340953),(208,1139511872942481556),(209,76773873942032803559751850),(211,76775645059171101783130275),(213,338961285152716278373193213731963214831769),(215,927844889882189994),(216,119856969015320),(217,1153060608600088764),(218,1008911880453079192),(219,1153060608600088763),(221,1116991667460038697),(222,3991987215282222468387090580906244691193888772),(223,1878024136908111907),(224,37782732329135543350272032),(225,9335119983615631859861),(226,126456052408487),(231,33249260361445702042460196),(238,345768760524454977894249222448466793767080),(239,94569275629730),(240,9298023808193998921884),(241,13023865240132984168521),(242,1121520015763841193),(245,72846451587901480400019637),(247,9298240007367009075354),(249,18481749196817124355334980093146155787645203905094469178933252),(252,10846928735012546469922),(253,9187564043775197585561),(254,9372081019710482661469),(257,70126220802706440843501704),(258,11437445232199427612719),(259,1062978719441445059),(260,1035927981531660455),(261,42208100588053021401229948588871843966),(264,119858042757160),(265,3800421132487614603289),(267,139654890201300),(268,9445872513349649653976),(269,1121520016971964564),(270,12101573061447455899656),(271,119859653369920),(273,1058448729051619482),(276,309504657153562303408113975318),(280,1121499123700572329),(284,117572131562575955409108998),(285,119858982281270),(289,8456454161),(291,42208039782913869587211541002267844661),(293,1058467421688979645),(294,1144050657680343103),(297,1139541013624758421),(298,9187523507530461880501),(300,1071985917353828522),(301,500914421643760210727410191128293347033092),(303,1657386792661942317),(304,11806208971939237896224),(305,37783101119882584924667940),(306,1523770),(311,129758144356522),(312,1139543212648308949),(319,1914091971288031279),(320,139654889406488),(322,119860190240840),(323,6973175540374691029028),(324,16913465562),(325,15101018170),(326,168798831569546040881855583075979990532100),(327,41875225656872440087137695958712680510),(328,1544788004810915872),(329,37782510923156367031590937),(330,9187514497030323249305),(331,32154296164487064914356187696188737569495300751364),(332,76170591772474340674019497),(333,120960977592519),(334,9187564043776003055800),(335,16711630975),(338,1139541563380555949),(340,3984960624771434192937),(343,139104932831451),(344,9187564039926101622920),(346,11215908654132681343016),(347,11216124826914795126824),(348,103366958029716177233043481),(349,29319845736439719253172249),(350,9187564022331767832712),(351,628943059906972537670456557621),(352,9335110969269954453691),(353,1121509568591151201),(356,118761550749717),(358,37782916774043986510127124),(359,990912327162749082),(360,1139547610694820027),(361,58337681405927365620785305),(368,103366643802266),(369,126458467967078),(370,9372081028507380973679),(373,8855491117548680634458),(375,6936804533563641110676),(376,1139547610023633077),(377,132507192090782),(382,4058747618660606066726),(384,8080633282069242790060),(385,8080633281518480228505),(386,1139534415078301844),(387,1139534415078531225),(399,89464679944441726964629529),(402,76775976893375200826892397),(404,869298094726267039),(410,1013428677709832349),(416,1058449279075770522),(421,1144052860529197268),(422,4462664967283055132442980735418520),(425,1121522765885300893),(429,1067474619869798548),(431,1139547610694557877),(434,7527140881267734954138),(439,1148557008972718273),(442,9335174025162698072217),(447,139654687866934),(451,9445872513349985247413),(454,9445872508402115453085),(455,112163139592379),(457,1013430877135790239),(458,77379554481075717200683161),(465,1032474637155720488923407974406),(466,12101482991104444407878),(470,1135012671898730676),(471,14228742341),(472,76171108344352201986490524),(473,69121945101763825913251073032649310212),(476,70125077064037075755761816),(477,72846340749793457857699976),(478,14093884486097931083823),(483,14093884489945752018975),(486,11476992165),(491,9335110967620284145837),(492,539792635997810254446422581301),(494,1917114),(497,193529079644177),(520,72846562340428466443952315),(521,5152301546758361939615233331830842),(522,15237474523479364001817),(525,7010587002960048496790),(545,195717969240100),(546,1531274456545730627),(551,11953868503918762827842),(554,626468994619286449688080244892),(557,112163609419970),(575,1040442578087477443),(576,1585320401457225797),(577,1035945575865450695),(617,1053954476615459010),(619,18776927656597554358921924727409786884),(622,7084405511049885106344),(625,13577312605487772573765),(629,84628386433223247282774036),(644,77380440019376194557911200),(659,1062978719441445071),(665,12396644407632502292552),(675,1008921229322191048),(676,421971238565700394553513316454088336080900),(677,1080987069898670284),(699,1035945575865442501),(702,9445872506752915439803),(705,1139534415213011092),(742,1531273906789916740),(750,2515256503451195987853398637674500),(781,1540287703517159503),(784,314474552120465857517694918681),(785,918833841128644764),(810,1157548814259364036),(831,2256099855298882340245098690839372538149239665133755695110),(846,986392784549527711),(906,131406606360702),(920,11437553330685716389913),(966,1616823056242884630),(1004,995405482033348757),(1030,14351864145614343290884),(1032,14499438098204019703812),(1033,1541621601013594069809542570573828),(1036,139101912670389),(1038,33249260383967549006995494),(1040,3547457),(1044,139654889914454),(1045,14315015698961427202052),(1046,14499483139698522718212),(1051,14351918195407746891782),(1053,14610172612439680614406),(1063,3514649),(1069,3514711),(1070,3252519),(1074,3449129),(1075,3481897),(1078,3186987),(1088,3449141),(1091,3547445),(1097,3547447),(1098,3383611),(1100,122608164495519),(1117,3219781),(1121,3449161),(1122,3481929),(1134,12618009845614806229017),(1142,65893836438640557743071303),(1150,3514721),(1153,3416421),(1154,3449189),(1155,486439342995439636),(1158,34156213174254879254175785),(1161,495452590168531014),(1181,309517654397557389162696843296),(1185,1139531116745236676),(1196,1540284404982276166),(1199,12618036870511374032969),(1207,1121528812863496361),(1211,139103993340097),(1217,1144037462735388731),(1223,130857655943341),(1225,1058466322244468931),(1227,14020088505352482988085),(1229,8117526766917053014168),(1231,1148557009039925468),(1233,1387144423317872681),(1234,581899828622128851009372848280),(1236,16644522111),(1238,8781708647608557986005),(1241,9298240007917838893258),(1245,76171182144862936817508547),(1253,3468379729814993813526),(1257,17047175293),(1265,810737553594581141),(1273,11363487116369903132708),(1275,11363757335096324431908),(1277,1153060607593291963),(1293,1058468521871622306),(1435,14462598659850004201478),(1436,1582191371073917402547305542893572),(1438,986402131136774339),(1443,139104127639708),(1447,3383607),(1449,1724175665335251888982071854546948),(1450,1062978719374139562),(1459,1139541013624758459),(1464,26297272802366881110859801),(1465,3481959),(1467,1148557009241342140),(1468,140754468823221),(1469,3481957),(1470,869298094726176922),(1473,2941239),(1476,140754468577483),(1479,34156213151715989725290537),(1482,1071985917487964323),(1484,2089303612203088261587729672962052),(1486,3383655),(1487,569483248557709473859642834972),(1489,1144037465621446831),(1493,3514697),(1495,1148557009039884481),(1499,2924853),(1501,3416405),(1504,2793781),(1506,2924885),(1509,139101912703165),(1521,195721459277860),(1522,76775645059171102991573206),(1523,9371950397727291392174),(1525,990910679573176521),(1527,3416373),(1533,1612358493171146790),(1534,108208232837444331050614822),(1544,1139540462862295221),(1546,9372067505057135509588),(1548,12987016787982039982112),(1551,1612349146651091017),(1553,851281496790900884),(1556,3449175),(1558,195720317935657),(1561,9445872513348911407290),(1563,139104395944129),(1566,1153060609002741948),(1568,59379802611785),(1571,1540287703718486089),(1579,11806208973589176557600),(1582,11437373174605322559519),(1583,1540278906014588953),(1584,10330469444392132485142),(1588,11474127033020337799176),(1589,195720318197837),(1591,11437274092114985525270),(1593,959370086870974617),(1595,4058770141606545268804),(1597,13577312604388260913200),(1601,1148557009375559868),(1608,13577312605488510672937),(1609,1540282755446136857),(1615,29319919527919613718749209),(1617,2089046),(1620,3468402264857574424644),(1621,3800452668132514504777),(1623,1612349146650828835),(1626,3449191),(1628,3449143),(1630,12987016787982040137801),(1632,131956429430987),(1639,15385557452095024963620),(1646,2892119),(1648,1540314091997552710),(1652,23892369573),(1658,4685896380920317272089),(1659,99136086636484344456749124),(1660,3481969),(1665,50583239729188),(1666,3449173),(1681,139103322218668),(1682,139103053717676),(1684,131957302050973),(1690,119860995547220),(1695,6288121436927327965197215933440022),(1701,108208232837426736717086790),(1703,1153058407294771353),(1704,1139547610761666747),(1705,1062978717293699247),(1708,195720653479981),(1709,1724939137335353417),(1710,123159329726664),(1714,1153060608599883932),(1715,132507057873052),(1717,1139541563380416668),(1719,76171182108810498217934975),(1722,11437373172956055117849),(1724,4169459615447751761993),(1725,1085497268340482223),(1727,9445854489604351049781),(1732,1121502422638174372),(1741,139654889996384),(1742,1085498367852232860),(1743,8892402629444485013660),(1755,1144037465285902431),(1756,14631256191),(1761,1153060608600146113),(1763,17047437371),(1767,13624737989),(1773,34155733495852522185236550),(1774,3579078225700204445769),(1778,15385557452095024963625),(1784,15347943297296510533668),(1785,11363577191111296720925),(1787,71637525768281353465749659),(1788,1071986469458256035),(1794,4685909891719199383577),(1796,3394583748519991353364),(1803,139654687866966),(1805,51509674140279809521464314950674677764),(1806,1121528811856863385),(1812,1531274456545533971),(1816,1116998264529788969),(1819,1032512117250707799992638709799),(1820,98966449619093),(1823,120960977551519),(1830,112162871140533),(1832,2810185),(1834,1139531116745236628),(1835,990910129816936596),(1844,75264524574546076341141640),(1845,202317723713553),(1846,9371954898027645567102),(1847,1139534415280119956),(1849,1013430327178862740),(1855,15033426016),(1857,633893310309008307953239031960),(1858,7890624882221308542132586534797318),(1863,5152182703909684722291474061361210),(1864,9445872493556225515707),(1868,76169411041232688092774554),(1870,463918595072901142),(1871,1067456478330593434),(1873,959370087072440473),(1879,4058770141606545367113),(1880,38387564200831634094071849),(1884,554662426678488025538321612936),(1887,139104395993269),(1889,89464679908407982143356964),(1890,5152326320066331323638861588832314),(1898,106389641527147773230243913),(1900,1720506457818644542),(1901,1139516821349032106),(1905,1860017436120891414),(1908,1612358492499927119),(1916,986405429537317021),(1917,9187564034978299257016),(1920,13577312605487772540976),(1922,130305551278274),(1935,1153060608600146101),(1938,139104395993275),(1941,8855500134100294574284),(1944,1067465274222354596),(1946,918837140670292132),(1947,1062978718233223331),(1949,1139515171880214698),(1952,574473699433001613256558190728),(1956,1153060609002922204),(1959,9187451432341821792308),(1962,11363757335096391540756),(1966,1148557008301629628),(1967,1148557009375428795),(1969,139654889635892),(1970,1062978718233223341),(1975,1062978718233215141),(1982,120960977461407),(1994,17047716058),(1996,17047683290),(1997,139652607492221),(1998,139654889947262),(2001,14093884489946221781047),(2002,986405430141468826),(2003,123709890928812),(2004,8302025742198999892116),(2006,842268249215500451),(2011,121510733455532),(2015,1139532216055341243),(2018,139101912670395),(2023,1121499673456353443),(2024,1139547610694721729),(2029,1139539911093215405),(2030,8670969634721742938284),(2031,112163139592373),(2046,1148557009375371445),(2048,14314961658515886014504),(2049,6653085965131176729224162281332806),(2051,76473229051235223052034201),(2053,8892402629445357707420),(2057,102815747006615),(2059,8892402629446632571036),(2064,986391134141128853),(2069,1139540462862434491),(2071,122608030015637),(2073,17047716074),(2075,17047716088),(2076,628950013665729859171968057531),(2080,71333744647247422305935524),(2086,5152356033651507408396471498244220),(2097,129758144225455),(2103,846776247090618516),(2108,1116998272918429749),(2110,628943057840675982739585441860),(2113,7748509418306077183937996963962974),(2116,17047683258),(2123,17047716026),(2126,1144030867007455301),(2135,1062978718233108643),(2136,8781713157804248031390),(2137,1116998272919437369),(2140,626469599635503999223128817820),(2141,138551351042112),(2145,1121520017039073476),(2156,129758144315567),(2157,16912957567),(2165,1058469622255935695),(2166,5152326322788185503389830497353930),(2168,990910679572783257),(2170,1144050659828088927),(2173,1013430877136019658),(2174,1121520016971964612),(2176,76775645045663053291045066),(2179,5152326320066700285549632944062524),(2183,8117553799512148492474),(2186,959372836052836505),(2187,8302025745497400500383),(2189,8670956115124821655739),(2192,16912474129),(2193,1139540462862434485),(2198,8670969634171584471212),(2203,8707921669113622519971),(2206,77379554359467530467483801),(2207,71335294173751263377039523),(2209,842274297536159913),(2211,8670956115125022998715),(2212,138551887913032),(2217,2509049960989318357028),(2218,1058449279075852442),(2222,990909029500231833),(2226,55617229322867031479206024),(2227,1139539913106489500),(2229,139650460008573),(2233,55617340003330373889319048),(2243,76171182144862937220243660),(2244,1071985918628978861),(2260,34156213174254880730775625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc3938c1f1635 0x4c5ce824f04b2 0x2bdc33c91171202 0x43f43b884411b9e) (w 0x3e540a485df21d6 0x1ebc0588ad513a6 0x1bfc393907c8137 0x110456a824f04b2)) (q (w 0x22c36d809a815b 0x51411e801e8137 0x21c41d5816b04ae 0x2034003816110ae) (w 0x34406c818f022e 0x31bc0f481ed0806 0x1dc4549815715ee 0x83c51f87730b46))) (q (q (w 0x22544538443063e 0x2fbc5bd8867169e 0xc644d1888310fa 0xdac53c82b303a6) (w 0x4fc1c380fb1582 0x2cbc3f882d112ee 0x191c4ce89d90136 0x22c56a8a5d009e)) (q (w 0x2a4a003c0b10d6a 0x3f200fcaf70426 0x1dcc00f409b8b2a 0xd2a068c76f1636) (w 0x1dbc0038b290042 0x243c5f789f681df 0x2a4c04d8d4b1582 0x11b40688a3f0ee6)))) (q (q (q (w 0x29e40e9877115ee 0x2c6c0108b2f009e 0x1c59480ef0ede 0x1e0458ad514ba) (w 0x61451f8771003d 0x1dbc58d80070ee6 0x29740458ad501de 0x2c4460c8b28800f)) (q (w 0x2cbc0a48f9a803f 0x6046f8408b8042 0x26e0f8830f03a6 0x3be597801d1f35) (w 0x3f6573817f1635 0x2ca42988ddd01c5 0x2c4456a8af70116 0x38e5738771000e))) (q (q (w 0x39b41a8876f1d89 0x38c0c28fd1165e 0x44e05880070ee6 0x31408bcb4708a9) (w 0x2c6a0a2c5650ac2 0x2b04159876f0136 0x29742ce8b290226 0x2a4c071818514f2)) (q (w 0x7c45fe41138ee6 0x11042b0813d1636 0x27dc4418b7322a6 0x74c1238ac106fa) (w 0xc3c0898021165e 0x38c2ce818514f2 0x1dc452e87731526 0x2b543b880d081c7))))) (q (q (q (q (w 0x34652e80e3147e 0x35400e8db71395 0x179c7ef40e395ee 0x72422082e70ac2) (w 0x3b8c4808be30cf2 0xd7c5978f9b0db6 0x166477d8b290162 0xc5c06a81f101c6)) (q (w 0x1c51f87731526 0xce458d8a5d01a2 0x445410b40e395ee 0x2c41af8b2f13a6) (w 0x2cba071c77101c6 0x36dc04e80dd008e 0x2bdc5498ac11622 0xdac883409d947e))) (q (q (w 0x1c01080470126 0x16643b980e31636 0x1c240f9409381a2 0x243449188a503a2) (w 0xacc36d8ee304c6 0x37606a831303e2 0x13740d181531f6d 0x30c14d851f1c9a)) (q (w 0x3d0425984570106 0x1a8c00e85991cd2 0x90409b80128187 0x446c1b0836302ea) (w 0x13ac16486528227 0xbec448884f11fa 0x14ec7268113076a 0x2ca406185250a82)))) (q (q (q (w 0x24c597820b01ba 0x35404e801d0b32 0x27640268a3f033a 0x3440038b11133a) (w 0x2a4c1898b1b03e2 0x38c5608a5d0ee6 0x308c751409395ee 0xcfc00e8303018e)) (q (w 0x3e540238134813b 0x24e0688093013a 0x24a061c12301f5 0x85a049c76f0ee2) (w 0xc3c1bf40dd8f5e 0xc941da82be81c7 0x24c53c87730166 0x2ce0108b290ede))) (q (q (w 0x240c47e82971859 0x83c01e886310d2 0x3a3c0f88b8f089a 0x28744ce89d91526) (w 0x29741598a7903a6 0x39b40598ac10ee6 0x8459480e31b8e 0x24c53c80dd165e)) (q (w 0xcc5738b1b14ba 0x1dbc00e80071622 0x1a8c3fe8d7e800f 0x1e7c3b98412807b) (w 0x166401e8b290ede 0x3440498a79000e 0xf47e88b2e807b 0xdfa01ec0070162)))))) (q (q (q (q (q (w 0x29e459482b30136 0x1dbc58d8a5d0126 0x2b0406880070b32 0x118c258409b807a) (w 0x2dcc0708d4b0082 0x454c441844110ce 0x29740e98a9313ee 0x2cbc3b9837d1636)) (q (w 0x2b0404d80210d46 0x1dbc0038599007a 0x1e068809314f2 0x1a201ec7991605) (w 0xe4a049c27502c2 0x15f43dd409b8bbe 0x159c125845a8167 0x183c06740d18aca))) (q (q (w 0x38fc03b85b8819f 0x4364263914680ef 0x17643d840dd87a2 0x11fc0c440e1870a) (w 0x182c32640e3899e 0x4dc5be41138a52 0x35e06b80068247 0x1a9409d80490775)) (q (w 0x79c3c68bfc826b 0x12418880d5046a 0x45209ecaf7147e 0x34448780a717de) (w 0x92437f8179183e 0x1e6c8b58b2302fa 0x16740fd8ac1061a 0x35c09a8a79027a)))) (q (q (q (w 0x2a4c56a877115ee 0x179c0108b2f0d4a 0x1dcc0038fb7058e 0xbe2068c0011636) (w 0x8dc0f3804118d2 0x114c09c81d71f5a 0xed474c8e390ace 0x2aac1188a790452)) (q (w 0x35418a8293033a 0x1dc457b81ab147e 0xb1c59786a51526 0x16644b78ac11622) (w 0x1060008021000e 0x1dcc7db85df01ae 0x1dbc2f580d10002 0x33e433f40d18292))) (q (q (w 0x14bc1e089051972 0x24fc4a080af0a52 0x265c166893b0452 0xa4c555823114f2) (w 0x95c00389d901aa 0x385c0ce83150db6 0x2c445978a931582 0x317a057cb29147e)) (q (w 0xad463d89271852 0x376c30a883710ea 0x46a423687090e0e 0x34fc5f1413d8a62) (w 0x40020a9c9051972 0x1d1c30a87090472 0x1d0a0aac64d0e82 0x21dc37f827f056a))))) (q (q (q (q (w 0x64c41689b3111e 0xd9c1da852f0b6a 0xdac124914702aa 0x24fc3d8916b01c2) (w 0xc440a988f9124e 0x2b54354829914f2 0x1dc457b80d5027a 0x2bc1fc8343058a)) (q (w 0x90c51f876f1636 0x170c4ce89d90b5a 0x2c43b98a93041a 0x3edc12b85e7000e) (w 0x2cbc36d85df1622 0x34459481490bd2 0x20c04640af8002 0xb6354804b005a))) (q (q (w 0xb456a853102a9 0x8342e189d90ada 0x2c6c5888b29000e 0x2b041628e171582) (w 0x23e4493893f132e 0x1dcc2e185ad0486 0x1b6c2ef8fb704ae 0x29e42ce85e9165e)) (q (w 0x524057876f0276 0x40688b29000e 0x14c423690028107 0xb45fe8ad503ce) (w 0x2b04162877115ee 0x7242b380a7059a 0x32d433c8be30882 0x2c6c04189051186)))) (q (q (q (w 0x16741a3876f14f2 0x2c4436d80af0276 0x17a47db85df165e 0x2a4c0688b290292) (w 0x42e180070ee6 0x16742cc83b88107 0x25bc35283430596 0x27444ca8b38811b)) (q (w 0x3461518004815f 0x3dc07c80830ad1 0x14c4245848f0882 0x3860538b111652) (w 0xb2c0b780d10851 0xb641b580e10ffa 0x105443e88bf05ba 0xd0c243846d0b4e))) (q (q (w 0x2c6c51f8311000e 0x7400d40d18ada 0x6e5498a3f0622 0x166460a80d115a9) (w 0x6e549801b0a9e 0x2c4458281fd1da9 0x15a471c82ce81a3 0xddc55580d10106)) (q (w 0x2cbc22082db06d6 0x3842988fd10916 0x1c0468b290162 0x28fc1888b1105aa) (w 0xe9404c408d88da 0x21ec41682b70a56 0xefc1e08071166e 0x5dc16b808f0816))))))) (q (q (q (q (q (q (w 0x6742758c6104c2 0x28740e4808d1582 0x1c106899d13b2 0x28fc1888b1105aa) (w 0x36da046c46d1526 0x2c400f86070582 0x315c5978aab0042 0x6c560819d13ee)) (q (w 0x21f442388bf011a 0x2b5420a88f5114a 0x161c2cc80cb182a 0x28fc5498b110a9e) (w 0x8410b401b9636 0x23e3b885a6811b 0xcc76a808b013d 0x164457b8149160a))) (q (q (w 0x2b54588808f01e6 0xcc84e85528117 0x34145738b110292 0x85a019c08b11f2) (w 0x1c019808b8052 0x7ac5d18be68067 0x2c41498aab1fba 0x2c1404185871526)) (q (w 0x2b040ce8b1b0382 0x153c60a8ad5147e 0x12419e83bb1622 0x1a9401985990b3a) (w 0x23e5978773000e 0x8c47ee8607003d 0xa4c06f8aab11f2 0x23c05887731526)))) (q (q (q (w 0x2cbc0e08b050106 0x2b542a78c15000e 0x2b040ce8b1b0b32 0x2c44019859d147e) (w 0x2c43c2803e811f 0x7a047c033011e 0x2c146db895f19ba 0x1dcc00d401f9622)) (q (w 0xcc2ce808f14f2 0x16e4263807c811f 0x33e412d8be28133 0x239c2eb85d91206) (w 0x181c15c8ddb11c6 0x1b6c7ce80830132 0x1dcc549801b14f2 0x2c42988fd1165e))) (q (q (w 0x8344ce8a1d1652 0x167451f8b11000e 0x166456a8b1b08da 0xfe4019854f182a) (w 0xa84002401b811e 0x6c16582bd02de 0x124003808f0686 0x6e01985990b3a)) (q (w 0x6a019c1b71865 0x1c5480b401b8ede 0x32411881eb225a 0x21245f78f5514f2) (w 0xc543b88af709d6 0x2b040108b2f1622 0x1594053800712de 0x20c3b98a930036))))) (q (q (q (q (w 0x4dc7be8368811f 0x35ec05d82c304a2 0x5346b382070a4e 0x1594588808f147e) (w 0x44fa047c01b0106 0xeb46b38069058e 0x8409d814d0176 0x10409a409992de)) (q (w 0x1063b7833d0ee6 0x32e3b981111525 0x29e4064804100d1 0x26451f819d0196) (w 0x2aac88784c7099e 0x20c2b280a7011e 0x6c4b78ac11622 0x40cc0108f95000e))) (q (q (w 0x3ba020c08d0042 0x2ca407e8ad50052 0x1dc40038b110082 0x464034408d8ede) (w 0xd1c0a6804b0176 0xd34555408f8d52 0x1f40c9879f076a 0x2c4451f84eb1582)) (q (w 0x115c2b280a715ee 0x1dcc549801b0ac2 0x201a04cc007011a 0x353c0478069058a) (w 0x114c22b8099029a 0x213c5d58cf715aa 0x19e44808909169e 0x20c2b085650882)))) (q (q (q (w 0x23400d8b11000e 0x1b6c58d877115ee 0x3e540208b29165e 0x1c2438381268133) (w 0x244c0ca819d11ce 0x2c146db801f12be 0x14c456089d9143a 0x2bdc2368b291622)) (q (w 0x2e5408b8138803f 0x16fc8878be50262 0x20c4a18dcf0b72 0xa47e88ad5003e) (w 0x6c003820d0132 0x2c6c04680410162 0x5c200dc76f0ee2 0x2bdc05686cd1e6e))) (q (q (w 0x443c71f90fb001e 0x16540588dcf21d6 0x3e00d90fd0bbe 0x1fec35280d70f2d) (w 0x7e00d8595000e 0x3e00d800f0151 0x317c74e8e3711c5 0x11b451f804901aa)) (q (w 0xdd47ca404195aa 0x2b9c00d80070082 0x2bdc3b98a9301ae 0x2c6c007801d0ee2) (w 0x1b6c62040418ede 0xb4408140498b9e 0x2ca40588049165e 0x7458280410d4a)))))) (q (q (q (q (q (w 0x2b5400d80070ede 0x22c007c00f15ce 0x115c8614041800e 0x425a024cfa700d2) (w 0x10419a80492286 0x6c2cf8a79067a 0x106003800f0052 0x29c220818b0229)) (q (w 0x167c7ca8e7321fa 0x1dcc549830d05aa 0x6c0f28ac10082 0x2cbc00f8b290db6) (w 0x6e003800f0052 0x3c00d808b000d 0x3e09882ce800f 0x6e0348fa717d5))) (q (q (w 0x7ba00fc0071659 0xf4c34e4029a2aa 0x1263f8813e8083 0x90a041c799000d) (w 0x2852045c79d0f32 0x114c2b0408d8ede 0x2a63d18a1c8133 0x2b602387a513d9)) (q (w 0x27b43668d5113e1 0x3ac3d28c2d0632 0x241410680ad13ca 0x1c14735892710ca) (w 0x22c50c80211422 0x14c02b808d173e 0x1ac036805500de 0x14c3b68a1c80a7)))) (q (q (q (w 0x1565c486c280a7 0x2822029c0531429 0x33e473587050efa 0x184c121405791f6) (w 0x9b40cc406b8c12 0x27ec0ac87bc80db 0x1dc450a406f8722 0x2a63b680a88117)) (q (w 0x2854046801d1402 0x2a60548a14815b 0x38141f1805713d1 0x27c412180211422) (w 0x1fc4502806b0182 0x280405680b10066 0x22c4fe8a150152 0x51489b80ba80af))) (q (q (w 0x3c47e287b51caa 0x277414a819f0b3a 0x2c42f4803300ae 0x2b40548a010182) (w 0x23450a805313c2 0x14e05482432242 0x15e57f80211601 0x2a9c39c8c370f56)) (q (w 0x1fdc3de80210722 0x6bc0d1406b8dce 0x1a203fc07f0102 0x9240998129098a) (w 0x2ddc361408184a2 0xd8c0948081168e 0x3a0a040c3e706c2 0x1424092815b023e))))) (q (q (q (q (w 0x177c10d85950a8a 0x862045c7fb003a 0x7600e85950fe2 0x274401a8771137d) (w 0xd43b789c6806b 0x2de4082403593a2 0x2a63158f94811b 0x3e54056c5df0019)) (q (w 0x1db40d280a90cde 0x168c3fd87710042 0x2f470e810e8153 0x1dbc05482f28197) (w 0x34600c8f048153 0x15a42b285991b9d 0x1c742cc800481af 0x5bc4b783430596))) (q (q (w 0x60c02182f2800b 0x10e36486cb1ace 0x1a2041c76d0105 0x2c426380df87ae) (w 0x1dc43b7823b001a 0x20c548876d000e 0x2d1c0c340e18ee6 0x843b780b1055e)) (q (w 0x1db400380e10476 0x3863b980831522 0x3ae1cd82af001d 0x20c54880e10476) (w 0xa7c3b680070ee6 0x662041c76d000e 0x373c0c385bf0dde 0x17a401987851286)))) (q (q (q (w 0x1dbc00680210162 0x373c87640338ee2 0x343b68561012e 0x38601987710ede) (w 0x32f458a82b9013d 0x25344a88c2911fa 0x1f243cc82e4813f 0x3ec8419147076a)) (q (w 0x170c2f3809f0f4a 0x1dbc00680830ee6 0x1db400386130ee2 0x461c26690ec813f) (w 0x451c1e883d30026 0x3be3b687710ede 0x2e542b48b3d0141 0x1dc5f2851d09ee))) (q (q (w 0x131c7d28fdd030e 0x343b680ef00ce 0x425c077c7710ede 0xa0470290bb01e3) (w 0x20c04f80e10b3a 0x20a40039149001a 0x1dbc3b68d9b0ee2 0x3d4826409f8066)) (q (w 0x1dbc4148d9b013e 0x27e019876d0ee2 0x16fc167816101ad 0x5f44d690170262) (w 0x1dc43b7800d0822 0x1d9c3c1876481c3 0x263c3628d5d04ce 0x1e6414740f58dd6)))))))) (q (q (q (q (q (q (q (w 0x3be40628983000a 0xcc3b98dcf01ae 0x1c07080fb0792 0x347db80830eda) (w 0x3d480b87710ede 0x286a07cc0b1013e 0x16e4361830101a2 0x3d47db80f900ee)) (q (w 0x1dc43b7800d01c2 0x425a068c0b1013e 0x1b0406b80692042 0x1db47db8e3f098e) (w 0xcc3b8876f001a 0x27c05880d105e6 0x1db414f800681af 0x2b4c6ad809481eb))) (q (q (w 0x1043cc8b1915ea 0x1dcc3b786c101ea 0xcc3b680070ee2 0x2c406882f30dfe) (w 0x1e1c1174033813e 0x1e2020c6a50ed6 0x5ec17687d91326 0x99c020804f1306)) (q (w 0x3ec7b781c504d6 0x1dc7b286c9215e 0x19c37585470066 0x34438d848301ae) (w 0x1db43b9809f0162 0xce3b8876f001a 0x9dc0ed80e30271 0xf347db855f06ce)))) (q (q (q (w 0xe2c6c480ef0122 0x166419c8efb0182 0x425c3b8876f001a 0x1db406080330162) (w 0x13e2f38bea8083 0x1664027807d0081 0x1dc43b7800d0066 0x2c400280f08083)) (q (w 0x3043b78771001a 0x253476c40778eda 0x35d40098cb92312 0x48c88d83b507a2) (w 0xa043d280fb071e 0x1dc7db82c5005a 0x3d3c4148d9b0c26 0x1db40038773000a))) (q (q (w 0x166402780b10106 0x1dc43b7800d0066 0x296a002c0410182 0x1b343cc8b190552) (w 0x1c7db8f651ec6 0x4c26683b50106 0xe3c091911b07a2 0x1db4002898301f6)) (q (w 0x166402780410182 0x1dc43b7800d0066 0x1a8c0fd402d8162 0x159407782cf1c72) (w 0x260c07d838f005a 0x1db40608041000a 0xcc2cc804f0162 0x163b8876f001a))))) (q (q (q (q (w 0xbcc09b8f7d0255 0x844c180fb01c2 0x159400280b10eda 0x1dbc00680330b32) (w 0x3ac06f402d8ee2 0xa7c3b8876f001a 0x1dcc0168d6f0083 0x13c058876d000e)) (q (w 0x1dbc00680330b32 0x41a016c0050ee2 0x29405d80778f32 0x82480981e11f5a) (w 0x2d5417981790b6a 0x359c0be80431af6 0xd4c00280070ee6 0x17a44c180fb0492))) (q (q (w 0xb47db80b10eda 0x35bc3b8876f001a 0x1c3b9802d0bd2 0x1dc43b7800d0eda) (w 0x6ac03b402d800a 0x1401686a9000e 0x1dc43b6800d0066 0xa02021c76f0ee6)) (q (w 0x42ec4148d4f1c0a 0x1c0218d9b100e 0x1dc401980830eda 0x1c020802d000a) (w 0x166402780b10eda 0x1dc43b7800d0066 0x448c0e18e54805b 0x27403b40418bd2)))) (q (q (q (w 0x13c02080070ee6 0xb43b680050162 0x1dbc00680330b32 0xbcc6ce40058ee2) (w 0x26946e783351c7e 0x15dc2ca804d0562 0x3487e80ad21d6 0x402a016c7710ede)) (q (w 0xb40a680cb0152 0x1dbc006859521fa 0xcf44d2402d8ee2 0x2f4352829d0116) (w 0x1dbc0068595005a 0x69c050402d8ee2 0x1b14263812b0126 0x61c8318d5301ba))) (q (q (w 0x86c00e876d040e 0x26c009824f005a 0x1dc405690eb001a 0xa8c4d940338ede) (w 0x9e4014911b1bee 0x408401984f700d2 0x3ec04d8013049e 0x743b680070f4a)) (q (w 0x43ac00690fd0436 0xb43b78771015a 0xce40ee4029800a 0x1a413c827705ce) (w 0x1db43b9876f09ee 0x76c0d38df88083 0x61c03c84c700d2 0xa419a8041040e)))))) (q (q (q (q (q (w 0x43f410d801d0eda 0x2b4875800d0b2a 0x14016876f0ee2 0x3cd40d383b08053) (w 0x1e426381d91f9e 0xbc103818704aa 0x43ac10d801d0eda 0x165419a802d015a)) (q (w 0xcf43b8876f001a 0x13dc3118f30805f 0x43f419a833d005e 0x1dc43b7800d0b2a) (w 0x38e416790da805f 0x1c04b89bb011e 0xbc10d8595015a 0x9cc13c876d0052))) (q (q (w 0x3487e84f70dfa 0xb43b7801d0ee2 0x446c8874041800a 0x10439a86bb0546) (w 0x1db427b86fd04f2 0x342ca90fd003a 0x1dbc3b880ad21d6 0xa7a006c005005a)) (q (w 0xa4017800d0066 0x2c4002876d000e 0x36029882a800b 0x17200ec0531059) (w 0x14c038402980a6 0xd441b402d806a 0x14c41d402f80a6 0x14c59b4033806a)))) (q (q (q (w 0xd44084041806a 0x1360298b988087 0x13e02980351d09 0x8e01a80530045) (w 0xa3202ec0530bb9 0x14c26b407180a6 0x14c2a44077806a 0x22e029881280fb)) (q (w 0x386a047c0530379 0xd40a5409180a6 0x14c01a80368127 0xd40298b52806f) (w 0xd402980a2812b 0x26e02983b2812f 0xd601a80530745 0x2ba04ec05301d1))) (q (q (w 0x147ca405380a6 0x94c097409f8eda 0xbc42f987bb0f7e 0x3e542ca8e6f0fe2) (w 0x1404480050eda 0x1404440a38eda 0x1d47d140898eda 0x7c4189881d11da)) (q (w 0x1d606682110e0a 0x18740f8846d05f9 0x2ac45598a47155a 0x2941e18074814b) (w 0x1d600582e30e0a 0x1d2052c02f0019 0x1c3b8876f0112 0x1d600280830eda))))) (q (q (q (q (w 0x1db4003876f05c5 0x26040384089800a 0x3e543d787a300e3 0x1c38280050c8e) (w 0x22405e800b0eda 0x1c002828500ea 0x140518d350eda 0x1c066876d000e)) (q (w 0x2e3b880050eda 0x143b680cd000d 0x1e9406140758ee2 0x1db400387a314d6) (w 0x1c456340a9800a 0x18740248aff05d6 0xec67a836b0042 0x2a416a862116e2))) (q (q (w 0x1dc400286470ee6 0x20c3b680070786 0x1db400380050362 0x1c03a821f1a6a) (w 0x2c00280a30eda 0x1db4003876f05c6 0x1e8c003400b800a 0x1401e403b8eda)) (q (w 0x23201ec76d000e 0x1c002803d0fe2 0x12405840718eda 0x353c5188b7106d6) (w 0x1c45358eb1149e 0x50401e87f100ae 0x1dcc01d8ab315d2 0x20c3b680070ee2)))) (q (q (q (w 0x34d4044800b000a 0x1db400380a3000a 0x27c4bb80b08017 0x1bc07d400b8016) (w 0x1db400383b50792 0x24201dc7f30106 0x253423784711972 0x5041868fa301da)) (q (w 0xf638289811566 0x354402886cd07b1 0xf43f9803b13f6 0x39fc6db80830ee6) (w 0x2ba43b78afb0016 0x36e40238a6b0ee2 0x1db400387a315fe 0xf201dc021000a))) (q (q (w 0x29ac57f803b1fa2 0x1e8c0238afb15d2 0x1dbc0588e7f1b72 0x36dc04180070ee6) (w 0x1db43b880050016 0x1db40028f950042 0x1f8c1ea806e800f 0x29640dd8a8e8017)) (q (w 0x18240008b008043 0xee5868af321ea 0x40da01ec07b163d 0xf2002c001000a) (w 0x166c2b1403d8162 0x1ef42fd8bca808f 0x9ec6924049975e 0x43c45a340518f86))))))) (q (q (q (q (q (q (w 0x1e42b240578f66 0x1edc19d82ee80df 0x3b52038c0c71a4a 0x2f2c820407583c6) (w 0xcc42e81f880f3 0x3c7c0908d648067 0x20e0b181a080f7 0x2c02044c291188d)) (q (w 0xdbc596408d800e 0x3f444d440919fa2 0x3c8b340918122 0x2441c88f990bd2) (w 0x234a007c36f1fa2 0x1732014c5330052 0x39408e4091889a 0x3efc7af409f834a))) (q (q (w 0x2fc03440a3987a 0x2a62b0856508ae 0x132056c3c10081 0xf44080404d81b2) (w 0x1be04c806e815f 0x116a04cc0990151 0x165c0628563028a 0xe5c1ee406580ca)) (q (w 0x11402188268153 0xe6c5c48d9c8087 0x1f7c3738c831f8a 0x92469240458e32) (w 0x28a058c7c306c2 0x120422740a38fbe 0x2fe063906e817b 0x2aa04ccd250131)))) (q (q (q (w 0x404640ab9c9a 0x30e0038b2a8183 0x32e0618799003d 0x1600380050511) (w 0x1c643de80551031 0x42e2066c6e70fbe 0x334022871902ca 0x2f2a022c7df1e92)) (q (w 0x1b9c641804500aa 0x11600287190fbe 0x2c5a02ac0070d59 0x1c51d40cd800e) (w 0x35e0038a7481a3 0x2bca06ec00715c5 0x1c2d540df800e 0x38e0038ad081c3))) (q (q (w 0x2a3a072c0071649 0x1c58f40e9800e 0x3b6003880881d7 0x2652077c0071579) (w 0x1c58640f1800e 0x3e60038a5881eb 0x38c207dc007069d 0x1c81c40fd800e)) (q (w 0x40e00390888203 0x932082c00720f1 0x1c0b94107800e 0x14e0038052821f) (w 0x8201dc0070075 0x1c8594021800e 0x4463d2801e800f 0x3aa08ac7a504c9))))) (q (q (q (q (w 0x16e404641178f42 0x43d3808c8233 0x9601280948003 0x1e203fc32900fd) (w 0x164c00d407980ce 0x13606d804c8037 0x3822004c6a10011 0x131c0464037806e)) (q (w 0x476267808c812b 0x23208fc4cd0119 0x189404641218bc6 0x496313808c8247) (w 0x232093c62b0119 0x17a404641298bda 0x4be09b808c8257 0x232098c1310119))) (q (q (w 0x17bc04641338b6a 0x4de264808c826b 0x23209cc1390119 0x16fc046413b8b76) (w 0x5e2d68016811b 0x180200ac5ad0029 0x1f8c024413d8b5a 0x2147e281ae8093)) (q (w 0x12c256853f0a72 0x137c3a2413f8b42 0xc4c07c41418e86 0x111c654414981d2) (w 0x4075414b88de 0x66c0ca80a48003 0x5363d0801e814b 0xb6a0a9c59b17d5)))) (q (q (q (w 0x7a0aac0d7000e 0x40bc0464157822e 0x40a641598232 0xdb4132415b81d6) (w 0x58e21e84d282bf 0x3aa0b2c31101a1 0x48460841698f4e 0x28600b80a082d7)) (q (w 0x9920a7c14f00b9 0x4e409d416f8f52 0x5ce090811882e3 0x4aa0bac1310119) (w 0x25408c41778f4e 0x5ee092811882f3 0x2320bec11f0d85 0xd040b380b7023a))) (q (q (w 0x17c0d481350262 0x1e8c0758265168e 0x1c06587a10f4a 0x1eac13240b7803e) (w 0x6a421583d50197 0x1f8c5a3805f02ff 0x1c05b80c1000a 0x2dc06081690616)) (q (w 0x36c06c805280bf 0x3a40b280d680a7 0x3662348574816f 0x4aa02fc05f016d) (w 0x6063e181658f46 0x348a0c1c09500d1 0x1fe489e87c1058a 0x60e0c186c2830b)))))) (q (q (q (q (q (w 0x25a0bec72502f9 0x32bc343868503ee 0x61e06580c0812f 0x1400381898016) (w 0x17c3de80048317 0x64e1c88114831f 0x7c0028007031e 0xc045418f8316)) (q (w 0x65668285548117 0x3e003800f022d 0x38a465e8619012d 0x24b46828cb511fa) (w 0x124204bc705124e 0x22c27184450086 0x6547148caf016a 0x3c0468288c3196a))) (q (q (w 0x1c14298809704be 0x1e40e48d028087 0x4d409480690492 0x10c47c8cbd0c1a) (w 0xfe42e187a101d6 0x3a4010820d000e 0x3c402f80b701e6 0x3c06e810101ae)) (q (w 0x1fe407a87a504ca 0x17c00380cd031e 0x7c00280e301ca 0x40408a400f8316) (w 0x35e203cc6470087 0x1e201ec0eb007a 0x62c00f800500be 0x2bc099836480f3)))) (q (q (q (w 0x454045c2491eca 0x4a4034805f02fa 0xf400387a3026a 0x3c00280e300f2) (w 0x3e0c5801f01ca 0x62c01ec165003d 0x10c002800f01ba 0x7c323800500be)) (q (w 0x64c0c2400f8316 0x62c00f800f01ea 0x2dc0108007000a 0x14fc5e5400f80be) (w 0x1fe40c2815d072a 0x1f041c8816e8087 0x1c02f8dc301d6 0x25e3d1801e80f3))) (q (q (w 0x4a406580070016 0x459203cc0790017 0x40408140f3838a 0x3c02f87e30086) (w 0x1c03c80b70042 0x24169400b8016 0x80c0be8f2b0026 0x22a004c04b0d42)) (q (w 0x40c079807984de 0xc2c08b913f0012 0x17c00780430096 0xb143e28bcb016e) (w 0x84005813500d2 0x4f2004c7a3000e 0x10c06087e302fe 0x2400f40439796))))) (q (q (q (q (w 0x17c007830b0086 0x2c0038021016e 0x24024803c8013 0x2f2c3e1800700be) (w 0x1402f80070016 0x2e08e86c28013 0x240ab806b0009 0x1ac0b4400f800e)) (q (w 0x1c004879d0186 0x1c060800e800f 0x2c6cf81388013 0x47c08c400b8262) (w 0x15940b087c2801f 0x8637c80691a4a 0x46201ec3bf0159 0x15942b4865b09d2))) (q (q (w 0x4ec27486548087 0x1260218e39011a 0x36202fc19700ed 0x524077406b8c3e) (w 0x9943bc81108117 0x11e22b8046815b 0x1b9c0b28c110229 0x2de7fe801f02b6)) (q (w 0x15a43bb845301c1 0x21c0ec812d0332 0x6d406480fb02ce 0x459c37786ed0156) (w 0x61c1cb8c110102 0x2dc0ad803f01da 0x170c15d8ca2810f 0x3a407780d1010e)))) (q (q (q (w 0xfc07680c101ea 0x15a2043c0b702b6 0x31cc0ef80191e0a 0x459c03180c7017e) (w 0x33da055d15d0f86 0x1104066895f1ca2 0x38c06085690eea 0x37c0558819008e)) (q (w 0x31c07a80e51cae 0x2ae3ba80cc808f 0x3340e786ff1ad5 0x31cc3ba81c904d2) (w 0x1edc03880f90566 0x21c0238d250bfa 0xfc07480ef01da 0x11e05b80e502b6))) (q (q (w 0x15a432d8dcf0231 0x7c2f987a31cde 0x2540ac40718fc2 0x459c1cb88190f46) (w 0x7c2f980710192 0x56c01f80470fc2 0xba40ec80fa810f 0x2de8b380c905da)) (q (w 0x2dc1d383a90035 0x17cc043859300de 0x11c183815b008e 0x3ac7fe814c8037) (w 0x11c07687be808f 0x55a023c0a90002 0xe5c056406f9eba 0x6c023806f010f))))))))) (q (q (q (q (q (q (q (w 0x7a023c0eb02ee 0x1be7fe86e70302 0xfe01f877901d9 0xc8c0ef80191f51) (w 0x1bb406482ed05d2 0x17cc3e191670dde 0x6c023806f007e 0x5ea00cc01b010e)) (q (w 0x1fc00a401b826e 0x1b1a01fc24502da 0x11e2a58cc10e52 0x1014203819100bd) (w 0x48c71c813a80bf 0x232037c5f30b06 0x1245c48e911336 0x4ea024c5f31f8a))) (q (q (w 0x5d40988dcf0caa 0x29c1b68154810f 0x6cc043807104ca 0x35c07785f322ce) (w 0x112410e40718032 0x101c16d805f01ee 0x3c4004807106d6 0x35c07280e301de)) (q (w 0x1ac3d080eb0032 0x2fbc462885b1152 0x223c4488cb90f46 0x37c6ba80d51116) (w 0x35c07480d101c6 0x1e8c037405f8032 0x41c00f805f00d7 0x3c941ee405f8032)))) (q (q (q (w 0x17e02f806f84e2 0x459c1a080630131 0xe644f1809880c7 0x18e71c806302c2) (w 0x3f140108e9f0f85 0x18c0af82da80e3 0x1e840758e6f014e 0x17cc398888b17de)) (q (w 0x26606b80d10b26 0x7c04c806b01bd 0x6400480ef01d2 0x3cdc05d405f80be) (w 0x1e8c021c0950086 0x6dc8b38b471f8a 0x165c2f98065028a 0x17c00f8117022a))) (q (q (w 0x54c02b902a80cb 0x17cc08a806b836e 0x7c032805f0b2e 0x1eac145405f82ae) (w 0x45b380ca80cb 0x17cc4cf8f5d0182 0x5c00d405f80be 0x6bc03f8e391f52)) (q (w 0x5e034826d06ce 0x15a471c89e301fd 0x5e00b806709ee 0x17cc024808722cd) (w 0x1b40d7401b836e 0x34a400b40678f86 0x17cc024801b0f86 0x3f1200bc01f0f46))))) (q (q (q (q (w 0x1e8c3e184550086 0x1c1463b86cd02b6 0x1df4220811b019a 0x165c1828561018a) (w 0x7c07185f3002e 0x17c08a80df01ca 0x1c200bc019003e 0x158422b80631c72)) (q (w 0x12cc8b980548037 0x19b40b1810b0212 0x9cc29c81250232 0x84033803f04ee) (w 0x31405d877d00e2 0x3f143e1801b00d6 0x158422984571cde 0x6408185f30b26))) (q (q (w 0x17c3bf805f002e 0x5e02f877900de 0x2e005812f05e5 0x3f1400dc095011a) (w 0x6dc07686e70f86 0x5c08b87a30256 0x8600f8115003e 0x1c243838d590149)) (q (w 0x238c48985c71206 0x257c23680750112 0x1de4003403f8a62 0xfc05540078182) (w 0x3d406f80e50076 0x5c07880ef01c6 0x28c00c80d70182 0x14bc052403f8042)))) (q (q (q (w 0x10e327864d0226 0x23ac0068893009d 0x324c06a85c70b96 0x157c75c4049993e) (w 0x14425984ad044e 0x7240258249008e 0x34942fe85fb0f6e 0x37940358ccf01f2)) (q (w 0x124068859b00ae 0x3c4060846308e2 0x35640db80f501de 0x35c05180e51206) (w 0x172c00e40478032 0x317402180410b8e 0x1c24383889311f2 0x256448988eb1852))) (q (q (w 0x3d406080f1008e 0x240c6ac80ef002e 0x6406b80a301ca 0x1263bc80e8808f) (w 0x4066803b008e 0x8401f80df0eea 0xa1c0584047802e 0x22ec2cd8057017a)) (q (w 0xed401e80d1039a 0x26c10288dd009a 0x6dc07884870a9e 0x186c2b888f71116) (w 0x124471856f08de 0x1dd40668001008e 0xfc00c80d70182 0x8406f80f501de)))))) (q (q (q (q (q (w 0x6400380170076 0x2e0c10240078042 0x1ddc00340038006 0x8406080cb0042) (w 0x5e06980d0800f 0x459a00cc12302e5 0x4ec04a81311f8a 0x1e8c09181210032)) (q (w 0x5c409883408043 0x25408e8fc500d2 0x48c01ec12102e6 0x60a023c7a3007f) (w 0x1e941454049968e 0x14cc03b8746809b 0x4bc09d404f813a 0x14639387250026))) (q (q (w 0x48402882a50079 0xa6014874480ab 0x24a02bc1270025 0x15c028405f813a) (w 0x4a028c7270e4a 0x4941cd813105c2 0xa9402a8049024e 0x1e8c028c12100a2)) (q (w 0x7c0ab804d00ab 0x154c0a7855680af 0x243c36f86dd1776 0x1c143d18c1f1d5e) (w 0x191c3d78057019a 0x43c072801f01e2 0x1c06e80e301be 0x11e377804680af)))) (q (q (q (w 0x4e41b082a32161 0xe64124812f0026 0x48c09d800f023a 0x11c0908019007e) (w 0x55c3d187a504ca 0x13a00cc057003e 0xfec030403f91a2 0x22640928012808f)) (q (w 0x1bbc098803d05c2 0xe5c090816b22ce 0x33201ec1570f46 0x55c072870500aa) (w 0x7404e8c6a809f 0xa200ec041005e 0x38a404740298282 0x1b7433c404180ba))) (q (q (w 0x32d40138041089a 0x741558029124e 0x2eec5f78d591be6 0x1061e387a31206) (w 0x15e6f98bc1028d 0x16c46d8b7b0039 0x1f1c02b803f00be 0x6e433e403f805e)) (q (w 0x13ec15984410066 0x1a43a2853f012a 0x1640a18533168e 0x121c3238d59003a) (w 0x15e01788d10242 0x32443a180470065 0x242c4438df3013a 0x1f241da8fdb00ae))))) (q (q (q (q (w 0x121c323802f007e 0xa2019c3c70f46 0xaac015815106f2 0x9c03e8033078a) (w 0x229c487892517f6 0x191c3d780411116 0x1e8c02880cd090e 0x11c4489402b81e2)) (q (w 0x144066802b0c3e 0x3c009402b8f46 0x1f24100800f8c0e 0x1d1415383ff045a) (w 0x7e45fd8cb5124e 0x14cc16f81c9039a 0x234402c837b016a 0xb4017801d10be))) (q (q (w 0xb66ac830d0616 0x48413e800f0779 0x240c5f7802c801f 0x4402016c3c70f46) (w 0x5cc0ba8125168e 0x118c0f3813f075e 0xb4487868517f6 0x4842438647000e)) (q (w 0x27c00780fd00a2 0xc2c08285a10096 0x3e00c81570f46 0x245420d885b19c1) (w 0x3ba4238818d0026 0x27c00784fd0c3e 0x34407c85a10096 0xc2c18d810501fa)))) (q (q (q (w 0x1e8c02880cd0056 0x3bc07881570032 0x35c00380dd01ca 0x1d0c36f8028801f) (w 0xae1e282ab02a2 0x37a016c05502ad 0x33a41164017802e 0x5c197804b027e)) (q (w 0xa415382b301f2 0x191c0158df3003a 0x220400380dd090e 0x118c4828d591852) (w 0x3945fd81e70d0a 0x32e4774807d01d2 0x33401380ef01ae 0x5e07880df196a))) (q (q (w 0xebc33c86cd0d91 0x12c09f80850882 0xc6c07e80d101f2 0x35c07780070616) (w 0x79c03e80e9002e 0x2fec0138ee908c6 0x208401680cd0d0a 0x241465c8cb519f2)) (q (w 0x3c4a6894f12a6 0x37c027803d01ae 0x6407880ef01ca 0x3e00f804d02ae) (w 0x134007802102ad 0x7c0268f25003e 0x12409a80b2801f 0x4a40bc4017854a))))))) (q (q (q (q (q (w 0x3c0768d648033 0x2ca010cfc502ae 0x1aec3e040278252 0x3f14010813502ea) (w 0x3c0768017004e 0x7c3d1810302ae 0x4ec09a8068801f 0x4d40ba40178032)) (q (w 0x9240098069023e 0x3f141b1836707c2 0x4a400d40138446 0x1b9c00580130033) (w 0x3f148aa80168027 0x2f9a00bc6e70016 0x2c00b810d20c6 0x640ab800f0dce))) (q (q (w 0x45400781570dce 0x4c08a400b803e 0x55c007801f0016 0x54050400b812e) (w 0xd6c79d836707ce 0xe5c3df8d2304da 0xf7401c87e10182 0x2c75f87e1071a)) (q (w 0x1ec2fc8f1e801f 0x3e00587e1001e 0x2a009c7790015 0x32ac05540158eea) (w 0x3742e280df0076 0x3d400580c1000e 0x6000800a802f 0xb9c05381c9120d)))) (q (q (q (w 0x3d42e2839720de 0x2c060800701ba 0x39c05c40198676 0x1cc041813d03b2) (w 0x401c83782e70d9a 0x1c1cb80190102 0x32c19d800b0182 0xec64f80d10002)) (q (w 0x3742e280e901de 0x3d400580c1000e 0xc200cc0df001e 0x14c01781cb104a) (w 0x243438389cb01b6 0x52c0f882b3193e 0x33400180df0b8a 0x154c33b8ec28037))) (q (q (w 0x10c47c8d0510ca 0x3c4001801b0dbe 0x5406681f10b8a 0x3e4000804501ca) (w 0xec00b80190116 0x1c06e80e901de 0x3c07a800b0182 0x3e00587770026)) (q (w 0x4603287e10021 0x4e0ea837913e5 0x2c06080110001 0x2d41bd8e088003) (w 0x30402281688023 0x7d411f81be802f 0x274012802310da 0x3564714855306da))))) (q (q (q (w 0x2eec3d38037006a 0x4400180f11206 0x2edc009401981ba 0x2f1404840139ab2) (w 0xbc009800d003a 0x6447b80cf0226 0x3a400480030022 0x33406e85c501e2)) (q (w 0x3d400a80e50ef2 0x3c06b80ef0002 0x5c00580070182 0x2bc76d40018016) (w 0x459c0ba811f0d7e 0xe00083910f86 0x2d1c034824900f1 0xc00081350252))) (q (w 0x7a001c7a3022a 0x56c00080030312 0xa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h114 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z3997,Z929,Z929⟩,Z1595,Z2377⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4066,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1796,Z2594⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,⟨Z1365,(R Z4137 u60 60),Z1365,Z1365⟩,(R u7 Z1967 7),Z2807⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,(R Z2218 u105 105),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3339,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z4015,Z992,Z992⟩,Z1628,Z2401⟩,⟨⟨(R u65 Z399 65),Z3610,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4084,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,Z2683⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,⟨Z1402,Z4160,Z1402,Z1402⟩,(R u71 Z2004 71),Z2840⟩,⟨⟨Z769,Z3940,Z769,Z769⟩,Z1520,Z2267,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z141,Z3403,Z141,Z141⟩,⟨Z1032,Z4032,Z1032,Z1032⟩,Z1693,Z2432⟩,⟨⟨Z457,Z3653,Z457,Z457⟩,⟨Z1196,Z4101,Z1196,Z1196⟩,Z1880,Z2742⟩,⟨⟨(R Z631 u69 69),Z3877,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1418,Z2049,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,(R (R Z2328 u105 105) u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3508,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1745 u114 114),Z2472⟩,⟨⟨Z503,Z3716,Z503,Z503⟩,⟨(R Z1295 u58 58),Z4119,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2164 u105 105) u122 122),Z2906⟩,⟨⟨(R Z895 u114 114),Z3981,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1572,Z2357,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3315,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z4003,Z949,Z949⟩,(R Z1612 u64 64),Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4071,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1803,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z564,Z3782,Z564,Z564⟩,⟨(R Z1369 u89 89),Z4142,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1974 7),Z2813⟩,⟨⟨(R u71 Z730 71),Z3927,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1506,Z2253,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3353,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z996,Z4019,Z996,Z996⟩,Z1635,Z2411⟩,⟨⟨Z424,Z3616,Z424,Z424⟩,⟨Z1168,Z4088,Z1168,Z1168⟩,Z1843,Z2693⟩,⟨⟨Z609,Z3829,Z609,Z609⟩,⟨Z1406,Z4164,Z1406,Z1406⟩,Z2019,Z2846⟩,⟨⟨Z777,Z3946,Z777,Z777⟩,Z1526,Z2272,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨Z164,Z3433,Z164,Z164⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,(R u50 Z1705 50),Z2437⟩,⟨⟨Z466,Z3660,Z466,Z466⟩,⟨Z1204,Z4105,Z1204,Z1204⟩,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1422,Z2060,Z2886⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,Z1547,Z2332,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3514,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2481⟩,⟨⟨Z510,Z3722,Z510,Z510⟩,⟨(R (R Z1318 u89 89) u122 122),Z4123,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2782⟩,⟨⟨Z686,Z3909,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2168 u105 105) u122 122),Z2910⟩,⟨⟨Z900,Z3985,Z900,Z900⟩,Z1578,Z2361,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z975 u52 52),Z4007,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1617,Z2387⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),Z4075,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),(R u123 Z2638 123)⟩,⟨⟨Z569,Z3787,Z569,Z569⟩,⟨Z1378,Z4146,Z1378,Z1378⟩,(R u71 Z1988 71),Z2819⟩,⟨⟨Z745,Z3931,Z745,Z745⟩,Z1511,Z2259,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4023,Z1000,Z1000⟩,Z1639,Z2415⟩,⟨⟨Z434,Z3620,Z434,Z434⟩,⟨Z1178,Z4092,Z1178,Z1178⟩,Z1849,(R Z2697 u114 114)⟩,⟨⟨Z616,Z3861,Z616,Z616⟩,Z1410,Z2028,Z2854⟩,⟨⟨Z787,Z3951,Z787,Z787⟩,Z1531,Z2304,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z190,Z3439,Z190,Z190⟩,⟨Z1048,Z4040,Z1048,Z1048⟩,Z1720,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z474,Z3689,Z474,Z474⟩,⟨Z1213,(R Z4110 u60 60),Z1213,Z1213⟩,(R Z1900 u69 69),Z2756⟩,⟨⟨(R u6 Z653 6),Z3885,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2135,Z2893⟩,⟨⟨(R u50 Z858 50),(R Z3973 u60 60),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1562,Z2340,Z3245⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2485⟩,⟨⟨Z526,Z3750,Z526,Z526⟩,⟨Z1322,Z4128,Z1322,Z1322⟩,(R u70 Z1946 70),Z2793⟩,⟨⟨(R u7 Z700 7),Z3913,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1484,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z907,Z3989,Z907,Z907⟩,Z1583,Z2366,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z4011,Z979,Z979⟩,Z1623,Z2392⟩,⟨⟨Z368,Z3598,Z368,Z368⟩,⟨(R u71 Z1148 71),Z4079,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,Z2678⟩,⟨⟨Z576,Z3803,Z576,Z576⟩,⟨Z1386,Z4156,Z1386,Z1386⟩,(R u71 Z1999 71),Z2834⟩,⟨⟨Z752,Z3935,Z752,Z752⟩,Z1516,Z2263,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z450,Z3629,Z450,Z450⟩,⟨Z1190,Z4097,Z1190,Z1190⟩,(R Z1874 u5 5),(R Z2723 u49 49)⟩,⟨⟨Z625,Z3871,Z625,Z625⟩,Z1414,Z2042,Z2859⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1536,(R (R Z2323 u105 105) u125 125),Z3204⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3479,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1063 6),(R Z4045 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,Z2466⟩,⟨⟨Z490,Z3710,Z490,Z490⟩,⟨(R (R Z1291 u25 25) u58 58),Z4114,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1912 6),(R u50 Z2760 50)⟩,⟨⟨(R u70 Z668 70),Z3901,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R (R Z2143 u44 44) u58 58),Z2902⟩,⟨⟨Z873,Z3977,Z873,Z873⟩,Z1566,Z2345,Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3547,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3760,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4132,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1951 70),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z714 71),Z3917,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1492,(R u123 Z2202 123),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z919,Z3993,Z919,Z919⟩,Z1587,Z2371,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3311,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z3998,Z931,Z931⟩,Z1608,Z2378⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4067,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1797,Z2613⟩,⟨⟨Z557,Z3776,Z557,Z557⟩,⟨(R u123 Z1366 123),Z4138,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1968 7),Z2808⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2250,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3341,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z993,Z4016,Z993,Z993⟩,Z1629,Z2406⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4085,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1840,Z2690⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1403,Z4161,Z1403,Z1403⟩,Z2005,Z2841⟩,⟨⟨Z771,Z3941,Z771,Z771⟩,Z1522,Z2268,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨Z161,Z3410,Z161,Z161⟩,⟨Z1034,Z4033,Z1034,Z1034⟩,(R u50 Z1696 50),Z2433⟩,⟨⟨Z459,Z3654,Z459,Z459⟩,⟨Z1198,Z4102,Z1198,Z1198⟩,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,Z1419,Z2051,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,Z2329,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4050,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2473⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨Z1307,(R Z4120 u60 60),Z1307,Z1307⟩,(R u6 Z1924 6),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),(R Z2165 u105 105),Z2907⟩,⟨⟨(R Z896 u114 114),Z3982,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1573,Z2358,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4004,Z950,Z950⟩,(R Z1613 u64 64),Z2384⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4072,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z565,Z3783,Z565,Z565⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R u7 Z1976 7),Z2814⟩,⟨⟨(R u71 Z732 71),Z3928,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,Z2255,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z997,Z4020,Z997,Z997⟩,Z1636,Z2412⟩,⟨⟨Z425,Z3617,Z425,Z425⟩,⟨Z1172,Z4089,Z1172,Z1172⟩,Z1846,(R Z2694 u114 114)⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,⟨Z1407,(R Z4165 u60 60),Z1407,Z1407⟩,Z2022,Z2847⟩,⟨⟨Z781,Z3947,Z781,Z781⟩,Z1528,Z2274,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨Z187,Z3434,Z187,Z187⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,(R u50 Z1707 50),Z2444⟩,⟨⟨Z468,Z3661,Z468,Z468⟩,⟨Z1207,Z4107,Z1207,Z1207⟩,Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1423,Z2061,Z2889⟩,⟨⟨(R u50 Z849 50),Z3970,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1552,Z2333,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3515,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2482⟩,⟨⟨Z513,Z3724,Z513,Z513⟩,⟨(R (R Z1319 u89 89) u122 122),Z4124,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2783⟩,⟨⟨(R u7 Z691 7),Z3910,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R Z2169 u122 122),Z2911⟩,⟨⟨Z902,Z3986,Z902,Z902⟩,Z1579,Z2362,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z976 u52 52),Z4008,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1618,Z2388⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4076,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2639⟩,⟨⟨Z570,Z3789,Z570,Z570⟩,⟨Z1380,Z4153,Z1380,Z1380⟩,(R u71 Z1993 71),Z2823⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,Z1512,Z2260,Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4024,Z1001,Z1001⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z437,Z3623,Z437,Z437⟩,⟨Z1181,Z4093,Z1181,Z1181⟩,Z1850,(R Z2699 u114 114)⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1411,Z2033,Z2855⟩,⟨⟨Z789,Z3952,Z789,Z789⟩,Z1533,Z2306,Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3441,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,⟨Z1214,Z4111,Z1214,Z1214⟩,(R Z1901 u69 69),Z2757⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u61 Z1437 61),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2896⟩,⟨⟨(R u50 Z860 50),(R Z3974 u60 60),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1563,Z2341,Z3247⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3540,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2486⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,⟨Z1330,(R Z4129 u60 60),Z1330,Z1330⟩,(R u70 Z1947 70),Z2794⟩,⟨⟨(R u7 Z703 7),Z3914,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1485,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z911,Z3990,Z911,Z911⟩,Z1584,Z2367,Z3303⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3333,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z981,Z4012,Z981,Z981⟩,Z1625,Z2393⟩,⟨⟨(R u1 Z379 1),Z3599,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,Z2679⟩,⟨⟨Z577,Z3805,Z577,Z577⟩,⟨Z1387,Z4157,Z1387,Z1387⟩,(R u71 Z2000 71),Z2835⟩,⟨⟨Z755,Z3936,Z755,Z755⟩,Z1517,Z2264,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4029 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2429⟩,⟨⟨Z451,Z3633,Z451,Z451⟩,⟨Z1191,Z4098,Z1191,Z1191⟩,(R Z1875 u5 5),Z2729⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,Z2043,Z2862⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1537,(R (R Z2325 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3486,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1742 u114 114),Z2467⟩,⟨⟨Z493,Z3712,Z493,Z493⟩,⟨(R (R Z1292 u25 25) u58 58),Z4115,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1918 6),(R u50 Z2764 50)⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2154,Z2903⟩,⟨⟨Z876,Z3978,Z876,Z876⟩,Z1569,Z2348,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4063,Z1105,Z1105⟩,Z1777,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3761,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1347 u59 59),Z4134,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z717 71),Z3918,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1493,(R u123 Z2206 123),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z925,Z3994,Z925,Z925⟩,Z1589,Z2372,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3313,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z3999,Z935,Z935⟩,(R Z1609 u64 64),Z2381⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4068,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z560,Z3778,Z560,Z560⟩,⟨(R u123 Z1367 123),Z4139,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u7 Z1971 7),Z2811⟩,⟨⟨(R u71 Z727 71),Z3923,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2251,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3351,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z994,Z4017,Z994,Z994⟩,Z1633,Z2409⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3614,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,Z4086,Z1158,Z1158⟩,Z1841,Z2691⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1404,(R Z4162 u60 60),Z1404,Z1404⟩,Z2011,Z2844⟩,⟨⟨Z772,Z3942,Z772,Z772⟩,Z1523,Z2269,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z162,Z3425,Z162,Z162⟩,⟨Z1035,Z4034,Z1035,Z1035⟩,Z1698,Z2434⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨Z1200,Z4103,Z1200,Z1200⟩,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3879,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1420,Z2054,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3964,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1543,Z2330,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4051,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2475⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨Z1312,Z4121,Z1312,Z1312⟩,(R u6 Z1925 6),Z2777⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨(R Z897 u114 114),Z3983,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1575,Z2359,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4005,Z951,Z951⟩,Z1615,Z2385⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4073,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u52 52),(R u123 Z2625 123)⟩,⟨⟨Z566,Z3784,Z566,Z566⟩,⟨Z1376,(R Z4144 u60 60),Z1376,Z1376⟩,(R u7 Z1977 7),Z2815⟩,⟨⟨Z735,Z3929,Z735,Z735⟩,Z1509,Z2257,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4021,Z998,Z998⟩,Z1637,Z2413⟩,⟨⟨Z431,Z3618,Z431,Z431⟩,⟨Z1174,Z4090,Z1174,Z1174⟩,Z1847,(R Z2695 u114 114)⟩,⟨⟨Z612,Z3831,Z612,Z612⟩,⟨Z1408,(R Z4166 u60 60),Z1408,Z1408⟩,Z2023,Z2849⟩,⟨⟨Z784,Z3948,Z784,Z784⟩,Z1529,Z2276,(R u61 Z3129 61)⟩⟩,⟨⟨⟨Z188,Z3436,Z188,Z188⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,(R u50 Z1710 50),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨Z1210,Z4108,Z1210,Z1210⟩,Z1892,Z2753⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1424,Z2063,Z2890⟩,⟨⟨(R u50 Z854 50),Z3971,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1558,Z2334,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4055,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2483⟩,⟨⟨Z524,Z3735,Z524,Z524⟩,⟨(R (R Z1320 u89 89) u122 122),Z4126,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2787⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1482,Z2170,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z903,Z3987,Z903,Z903⟩,Z1581,Z2363,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u52 52),(R Z4009 u60 60),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1621,Z2389⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4077,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,(R u123 Z2640 123)⟩,⟨⟨Z574,Z3791,Z574,Z574⟩,⟨Z1381,Z4154,Z1381,Z1381⟩,(R u71 Z1994 71),Z2824⟩,⟨⟨Z749,(R Z3933 u60 60),Z749,Z749⟩,Z1513,Z2261,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4026,Z1002,Z1002⟩,(R u1 Z1647 1),Z2420⟩,⟨⟨Z440,Z3625,Z440,Z440⟩,⟨Z1184,Z4094,Z1184,Z1184⟩,Z1851,Z2700⟩,⟨⟨Z619,Z3867,Z619,Z619⟩,Z1412,Z2034,Z2857⟩,⟨⟨Z790,Z3953,Z790,Z790⟩,Z1534,Z2311,Z3199⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2464⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨Z1269,Z4112,Z1269,Z1269⟩,(R Z1902 u69 69),(R u50 Z2758 50)⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1449 u25 25),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2897⟩,⟨⟨(R u50 Z863 50),Z3975,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1564,Z2342,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),(R Z4060 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1773,Z2487⟩,⟨⟨Z528,Z3758,Z528,Z528⟩,⟨(R (R Z1344 u25 25) u59 59),Z4130,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1949 70),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z704 7),Z3915,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R (R Z2195 u44 44) u59 59),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z913,Z3991,Z913,Z913⟩,Z1585,Z2368,Z3304⟩⟩⟩,⟨⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨Z984,Z4013,Z984,Z984⟩,Z1626,Z2394⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3602,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,Z2680⟩,⟨⟨Z578,Z3808,Z578,Z578⟩,⟨Z1389,Z4158,Z1389,Z1389⟩,(R u71 Z2002 71),Z2836⟩,⟨⟨Z758,Z3937,Z758,Z758⟩,Z1518,Z2265,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨Z453,Z3645,Z453,Z453⟩,⟨Z1193,(R Z4099 u60 60),Z1193,Z1193⟩,(R Z1876 u5 5),Z2730⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,Z2045,Z2863⟩,⟨⟨(R u1 Z804 1),Z3958,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3501,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1743 u114 114),Z2468⟩,⟨⟨Z495,Z3713,Z495,Z495⟩,⟨(R (R Z1293 u25 25) u58 58),Z4117,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1920 6),(R u50 Z2765 50)⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2158,Z2904⟩,⟨⟨Z882,Z3979,Z882,Z882⟩,Z1570,Z2353,Z3291⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4064,Z1110,Z1110⟩,Z1778,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3762,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1354,Z4135,Z1354,Z1354⟩,Z1958,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1494,Z2214,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z926,Z3995,Z926,Z926⟩,Z1590,Z2374,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3314,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z4000,Z937,Z937⟩,(R Z1610 u64 64),Z2382⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4069,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z561,Z3780,Z561,Z561⟩,⟨(R u123 Z1368 123),Z4141,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u7 Z1973 7),Z2812⟩,⟨⟨(R u71 Z729 71),Z3924,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1505,Z2252,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3352,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,Z4018,Z995,Z995⟩,Z1634,Z2410⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨Z1163,(R Z4087 u60 60),Z1163,Z1163⟩,Z1842,Z2692⟩,⟨⟨(R Z604 u5 5),Z3828,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1405,Z4163,Z1405,Z1405⟩,Z2016,Z2845⟩,⟨⟨Z775,Z3944,Z775,Z775⟩,Z1525,Z2271,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨Z163,Z3432,Z163,Z163⟩,⟨Z1037,Z4035,Z1037,Z1037⟩,(R u50 Z1701 50),Z2435⟩,⟨⟨Z463,Z3658,Z463,Z463⟩,⟨Z1202,Z4104,Z1202,Z1202⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,Z2059,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3967,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1544,Z2331,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,Z2479⟩,⟨⟨Z507,Z3721,Z507,Z507⟩,⟨(R (R Z1317 u89 89) u122 122),Z4122,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2781⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨Z898,Z3984,Z898,Z898⟩,Z1576,Z2360,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z973 u52 52),Z4006,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1616,Z2386⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1132,(R Z4074 u60 60),Z1132,Z1132⟩,(R (R Z1824 u44 44) u52 52),(R u123 Z2629 123)⟩,⟨⟨Z567,Z3786,Z567,Z567⟩,⟨Z1377,Z4145,Z1377,Z1377⟩,(R u7 Z1978 7),Z2817⟩,⟨⟨Z739,Z3930,Z739,Z739⟩,Z1510,Z2258,Z3095⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z999,Z4022,Z999,Z999⟩,Z1638,Z2414⟩,⟨⟨Z433,Z3619,Z433,Z433⟩,⟨Z1176,Z4091,Z1176,Z1176⟩,Z1848,(R Z2696 u114 114)⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,⟨Z1409,Z4167,Z1409,Z1409⟩,Z2025,Z2853⟩,⟨⟨Z786,Z3950,Z786,Z786⟩,Z1530,(R Z2298 u41 41),Z3158⟩⟩,⟨⟨⟨Z189,Z3437,Z189,Z189⟩,⟨Z1045,Z4039,Z1045,Z1045⟩,Z1715,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨Z1212,Z4109,Z1212,Z1212⟩,Z1895,(R u50 Z2754 50)⟩,⟨⟨(R u6 Z651 6),Z3884,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1426,Z2117,Z2891⟩,⟨⟨Z856,Z3972,Z856,Z856⟩,Z1561,Z2335,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2484⟩,⟨⟨Z525,Z3749,Z525,Z525⟩,⟨(R Z1321 u122 122),Z4127,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2788⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z905,Z3988,Z905,Z905⟩,Z1582,Z2365,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,(R Z4010 u60 60),Z978,Z978⟩,Z1622,Z2390⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3594,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4078,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,(R Z2643 u113 113)⟩,⟨⟨Z575,Z3792,Z575,Z575⟩,⟨Z1383,(R Z4155 u60 60),Z1383,Z1383⟩,(R u71 Z1997 71),Z2833⟩,⟨⟨Z751,(R Z3934 u60 60),Z751,Z751⟩,Z1514,Z2262,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,(R (R Z1661 u41 41) u49 49),Z2422⟩,⟨⟨Z448,Z3627,Z448,Z448⟩,⟨Z1186,Z4096,Z1186,Z1186⟩,Z1852,(R u61 Z2702 61)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1413,Z2038,Z2858⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1535,Z2317,Z3200⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,Z4044,Z1057,Z1057⟩,Z1730,Z2465⟩,⟨⟨Z487,Z3708,Z487,Z487⟩,⟨Z1286,Z4113,Z1286,Z1286⟩,Z1905,(R u50 Z2759 50)⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2898⟩,⟨⟨Z872,Z3976,Z872,Z872⟩,Z1565,Z2343,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,(R u50 Z2560 50)⟩,⟨⟨Z538,Z3759,Z538,Z538⟩,⟨(R (R Z1345 u25 25) u59 59),Z4131,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1950 70),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3916,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R (R Z2196 u41 41) u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z916,Z3992,Z916,Z916⟩,Z1586,Z2369,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3337,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,Z4014,Z990,Z990⟩,Z1627,Z2399⟩,⟨⟨(R u65 Z396 65),Z3603,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1838,Z2681⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,⟨Z1392,(R Z4159 u60 60),Z1392,Z1392⟩,(R u71 Z2003 71),Z2838⟩,⟨⟨Z761,Z3938,Z761,Z761⟩,Z1519,Z2266,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2431⟩,⟨⟨Z454,Z3652,Z454,Z454⟩,⟨Z1194,Z4100,Z1194,Z1194⟩,Z1879,Z2736⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1417,Z2048,Z2875⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3959,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1539,(R (R Z2327 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3505,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z4048,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1744 u114 114),Z2470⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,⟨(R (R Z1294 u25 25) u58 58),Z4118,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1921 6),(R u50 Z2766 50)⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1475 u89 89),Z2161,Z2905⟩,⟨⟨(R Z894 u114 114),Z3980,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1571,Z2356,Z3292⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4065,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3763,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u123 Z1355 123),Z4136,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1496,(R u123 Z2216 123),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z928,Z3996,Z928,Z928⟩,Z1592,Z2376,Z3309⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
