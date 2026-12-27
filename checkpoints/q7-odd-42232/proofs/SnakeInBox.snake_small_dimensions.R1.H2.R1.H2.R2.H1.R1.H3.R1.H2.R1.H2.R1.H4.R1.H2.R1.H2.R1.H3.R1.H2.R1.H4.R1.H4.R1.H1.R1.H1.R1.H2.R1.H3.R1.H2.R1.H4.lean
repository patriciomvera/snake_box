import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 15033475168) (lf 548899) (lf 548899)) (lf 1433647) (lf 129207314784459) (lf 8121098313)) (node (node (lf 1187977) (lf 16643981329) (lf 1187977) (lf 1187977)) (lf 828762948696850582) (lf 1531274456747122756) (lf 1859795)) (node (node (lf 102815008776339) (lf 139650862661696) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 12765570287955624935450) (lf 141304224751809)) (node (lf 99517413531813) (lf 13356277955) (lf 123710025162911) (lf 3375445))) (node (node (node (lf 565253) (lf 12080701492) (lf 565253) (lf 565253)) (lf 62126769446953) (lf 15906513101) (lf 8389501035)) (node (node (lf 46732801122323) (lf 131952670539816) (lf 46732801122323) (lf 46732801122323)) (lf 12416639157) (lf 52232641372183) (lf 141303956054201)) (node (node (lf 12684861589) (lf 131955623329876) (lf 12684861589) (lf 12684861589)) (lf 69823216705591) (lf 53332555817045) (lf 3227907)) (node (lf 127004935774371) (lf 112713432342723) (lf 53332555800609) (lf 3490145))) (node (node (node (lf 237585) (lf 15033491552) (lf 237585) (lf 237585)) (lf 12550856883) (lf 14966972615) (lf 16175161575)) (node (node (lf 12282159251) (lf 138550545711156) (lf 12282159251) (lf 12282159251)) (lf 16711688377) (lf 53332287348821) (lf 2072701)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 121510733455517) (lf 3260687)) (node (lf 6789194545579406164104) (lf 98531217821735768159698950) (lf 9445746396616225063072) (lf 3473785))) (node (node (node (lf 647185) (lf 12215001142) (lf 647185) (lf 647185)) (lf 6936804533563976614036) (lf 8265082710607389065360) (lf 1144046262452797646)) (node (node (lf 14563942549) (lf 119859250413626) (lf 14563942549) (lf 14563942549)) (lf 846779546229620890) (lf 15101272279) (lf 17249067231)) (node (node (lf 11476967587) (lf 138554169589866) (lf 11476967587) (lf 11476967587)) (lf 141300197744801) (lf 1826911) (lf 3506487)) (node (lf 1053937981860438178) (lf 48933703852103) (lf 925799) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 15704563818) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 981897982156300482) (lf 1630362445917274154)) (node (node (lf 1543675923) (lf 17046683665) (lf 1543675923) (lf 1543675923)) (lf 35737953558581) (lf 134705007239381) (lf 16980582645)) (node (node (lf 837756402579759250) (lf 123158724870216) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 121510733439179) (lf 141303956250849)) (node (lf 810742502000967812) (lf 13624729795) (lf 140202699612375) (lf 3490133))) (node (node (node (lf 1613957) (lf 12483354682) (lf 1613957) (lf 1613957)) (lf 106114751766697) (lf 8707854109071898132676) (lf 139104396091627)) (node (node (lf 14295408787) (lf 100067638165556) (lf 14295408787) (lf 14295408787)) (lf 136902151184567) (lf 1540279456911376406) (lf 136905573990584)) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 68725718605909) (lf 3482023)) (node (lf 127005338427555) (lf 918844288368394372) (lf 12986944727638820388896) (lf 3457383))) (node (node (node (lf 1286289) (lf 15704580202) (lf 1286289) (lf 1286289)) (lf 12550824083) (lf 62128917192783) (lf 17114734823)) (node (node (lf 14429905047) (lf 116560447045686) (lf 14429905047) (lf 14429905047)) (lf 105016045559987) (lf 66526963769431) (lf 141304224653501)) (node (node (lf 10625612834976808796176) (lf 128657893703776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9371806279240076607646) (lf 139103322218709) (lf 3277079)) (node (lf 828759099802173576) (lf 118211393167559) (lf 15772442819) (lf 3219847))) (node (node (node (lf 1433745) (lf 13422960712) (lf 1433745) (lf 1433745)) (lf 9002857884217955877012) (lf 14430150867) (lf 1144046262184165550)) (node (node (lf 12416458889) (lf 131953878499386) (lf 12416458889) (lf 12416458889)) (lf 35738221977645) (lf 123709622493385) (lf 141304359002361)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 141300197728433) (lf 53332690001999) (lf 3408193)) (node (lf 7315234853) (lf 972891882211819716) (lf 8121098343) (lf 1187973)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (lf 1450159) (lf 5436448837) (lf 15772442827)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 134705007206549) (lf 16980549813)) (node (node (lf 6241361941) (lf 136352864600136) (lf 6241361941) (lf 6241361941)) (lf 7084401006900703232156) (lf 122610245001371) (lf 9482770506747171700960)) (node (lf 30239724216359) (lf 15235375299) (lf 140202699579599) (lf 3473751))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 7084346957107568115856) (lf 6375989319) (lf 139104127639725)) (node (node (lf 14295670933) (lf 116560312827956) (lf 14295670933) (lf 14295670933)) (lf 106115288703145) (lf 118211661586583) (lf 1024091)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 53332555767837) (lf 3260681)) (node (lf 8486285992611741450374) (lf 1630279) (lf 141302345474265) (lf 3408241))) (node (node (node (lf 1417349) (lf 16644104312) (lf 1417349) (lf 1417349)) (lf 1387141674337476628) (lf 101553901283135817486237712) (lf 17114734767)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399648923) (lf 66526426865737) (lf 1153060609204256988)) (node (node (lf 15100813469) (lf 139653010145376) (lf 15100813469) (lf 15100813469)) (lf 11806208975238779568176) (lf 139103053717709) (lf 3211559)) (node (lf 102816082665643) (lf 127007486173379) (lf 892965) (lf 3441021))) (node (node (node (lf 1695879) (lf 14630920282) (lf 1695879) (lf 1695879)) (lf 1396149973103861798) (lf 14698602707) (lf 17248952557)) (node (node (lf 972878685320429716) (lf 109964048269376) (lf 972878685320429716) (lf 972878685320429716)) (lf 106115557187765) (lf 14564368585) (lf 141304358969585)) (node (lf 1351717) (lf 9445602264933595545776) (lf 69825498701855) (lf 3162439)) (node (lf 15906218155) (lf 972891882211819656) (lf 8121016361) (lf 12214255621)))) (node (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 119858042454056) (lf 14161207443) (lf 14161207443)) (lf 66524279119913) (lf 9002984002601856041108) (lf 206716306915384)) (node (node (lf 14832345243) (lf 119860995244116) (lf 14832345243) (lf 14832345243)) (lf 35738356244535) (lf 999920078253801626) (lf 3162371)) (node (lf 56628540203047) (lf 5704818755) (lf 9371954918370892693662) (lf 3277149))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 12282405043) (lf 1712335) (lf 1135039063399415980)) (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 972895731106496662) (lf 1040443)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 139103322218715) (lf 3260685)) (node (lf 3288670247) (lf 47834057990211) (lf 8302034753247350751392) (lf 3375481))) (node (node (node (lf 1679533) (lf 17046757502) (lf 1679533) (lf 1679533)) (lf 103915996995733) (lf 123709085556937) (lf 17114685647)) (node (node (lf 14563942551) (lf 105565599039546) (lf 14563942551) (lf 14563942551)) (lf 102816351084699) (lf 136903762043093) (lf 1139544861982818492)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 11806208974138999439392) (lf 9298167940976811344028) (lf 3506485)) (node (lf 102816082649251) (lf 8486430125394151096454) (lf 196819494158374) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 15704342545) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107859607) (lf 14698569875) (lf 1153054011597390000)) (node (node (lf 10404369013426501156891) (lf 128655746220096) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916399665325) (lf 16711950553) (lf 141304358904001)) (node (lf 3557138469) (lf 9445602263833815416992) (lf 140202833862875) (lf 3342663)) (node (lf 12684992677) (lf 120410416455883) (lf 925737) (lf 13422862408))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874309) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 120410416439491) (lf 8121098281)) (node (node (lf 1319057) (lf 16644186232) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 1531274456747122708) (lf 1859763)) (node (node (lf 120407194820755) (lf 116561655005256) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138605) (lf 122610379350227) (lf 141304224686305)) (node (lf 6641602578041397330052) (lf 13624713411) (lf 140202833862863) (lf 3391829))) (node (node (node (lf 1122437) (lf 12214255623) (lf 1122437) (lf 1122437)) (lf 106114751783085) (lf 14832738501) (lf 8389533805)) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 136901614297269) (lf 1540282755513507910) (lf 140754200461528)) (node (node (lf 14832345237) (lf 136353669906516) (lf 14832345237) (lf 14832345237)) (lf 106115691405495) (lf 53332555817037) (lf 3326211)) (node (lf 100617059377319) (lf 117111478853827) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 368657) (lf 15435874311) (lf 368657) (lf 368657)) (lf 12282388643) (lf 1695943) (lf 17114734827)) (node (node (lf 14429642899) (lf 139650057355316) (lf 14429642899) (lf 14429642899)) (lf 16711622825) (lf 48934106603593) (lf 1711436585126035516)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 139103053766861) (lf 3522835)) (node (lf 828759099802173604) (lf 113812943986883) (lf 15772475619) (lf 3506553))) (node (node (node (lf 647215) (lf 12483436602) (lf 647215) (lf 647215)) (lf 9002857885867424759972) (lf 8855378520966094717072) (lf 1144046262452797614)) (node (node (lf 12416360585) (lf 123157785346106) (lf 12416360585) (lf 12416360585)) (lf 855786745484361882) (lf 136903762043081) (lf 17249067199)) (node (node (lf 12013838499) (lf 139653681234026) (lf 12013838499) (lf 12013838499)) (lf 106115557171377) (lf 53332690034775) (lf 3522871)) (node (lf 1053944579064430763) (lf 99135164195684672269221896) (lf 991335) (lf 1089543)))) (node (node (node (node (lf 1204359) (lf 16107217008) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 1053955576194228418) (lf 15906726091)) (node (node (lf 1812127763) (lf 17046839422) (lf 1812127763) (lf 1812127763)) (lf 31339772813353) (lf 134704738771093) (lf 16712114389)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 121510733439131) (lf 141303956250817)) (node (lf 810742502202318980) (lf 14161600707) (lf 122610245099679) (lf 3359063))) (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 5436465223) (lf 132507057873101)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 12416639145) (lf 12617996333166656798742) (lf 140754200232120)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (lf 106115691372719) (lf 51133398294557) (lf 3514795)) (node (lf 127005875298467) (lf 954873085387358340) (lf 123710025212121) (lf 3359083))) (node (node (node (lf 1417361) (lf 16107044871) (lf 1417361) (lf 1417361)) (lf 6863008549520194945170) (lf 53331750395977) (lf 16175128783)) (node (node (lf 100615985488019) (lf 119858981978166) (lf 100615985488019) (lf 100615985488019)) (lf 105016045559979) (lf 66526426882121) (lf 141304224522429)) (node (node (lf 12953329823) (lf 131956428636256) (lf 12953329823) (lf 12953329823)) (lf 1581121) (lf 123709890928797) (lf 3326231)) (node (lf 828759099802157192) (lf 127007486189767) (lf 15772442787) (lf 3375485))) (node (node (node (lf 1695889) (lf 14228267092) (lf 1695889) (lf 1695889)) (lf 9002857885867424645268) (lf 14698586323) (lf 1144042963649282222)) (node (node (lf 14564139169) (lf 136351925076026) (lf 14564139169) (lf 14564139169)) (lf 35738221977629) (lf 136904298930389) (lf 141304359002353)) (node (node (lf 12013887651) (lf 138555109113976) (lf 12013887651) (lf 12013887651)) (lf 141300197728417) (lf 69825498701911) (lf 3440961)) (node (lf 11879686315) (lf 7969930299079227113608) (lf 7584145481) (lf 11275378728)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 6241787981) (lf 15772442795)) (node (node (lf 14161191059) (lf 105564391079976) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 9003002018649834406084) (lf 16443416757)) (node (node (lf 10805813403) (lf 138551887888456) (lf 10805813403) (lf 10805813403)) (lf 9298023808194401632412) (lf 120410684874907) (lf 9482770506746634698944)) (node (lf 56628540153895) (lf 8338874188302428700867) (lf 140202699579551) (lf 3490135))) (node (node (node (lf 1122439) (lf 14227767303) (lf 1122439) (lf 1122439)) (lf 8855234388183685070992) (lf 14027448523) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953526453) (lf 122609976533143) (lf 1024059)) (node (node (lf 12819112095) (lf 136353804124246) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 105181121517887267174711324) (lf 3178765)) (node (lf 8486322024707295297670) (lf 47833655337027) (lf 141302345474209) (lf 3441009))) (node (node (node (lf 1679493) (lf 16912449543) (lf 1679493) (lf 1679493)) (lf 1387139475112755220) (lf 114912858317001) (lf 17114685671)) (node (node (lf 10805764245) (lf 136351656640566) (lf 10805764245) (lf 10805764245)) (lf 103916399583387) (lf 66526963769417) (lf 1153060609204256956)) (node (node (lf 123708011454621) (lf 128658296356966) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779568160) (lf 139103053717661) (lf 3162411)) (node (lf 102815948431523) (lf 127008023044291) (lf 565285) (lf 3506557))) (node (node (node (lf 1433759) (lf 15033573472) (lf 1433759) (lf 1433759)) (lf 1396149973103861782) (lf 14430134467) (lf 16175177937)) (node (node (lf 972878684649324680) (lf 119859653066816) (lf 972878684649324680) (lf 972878684649324680)) (lf 106115557187757) (lf 16711885013) (lf 141304358969569)) (node (lf 3557072931) (lf 9445602264933595545760) (lf 69825364451415) (lf 3211591)) (node (lf 11879686309) (lf 972891882211803272) (lf 6912811049) (lf 12214902838)))) (node (node (node (node (lf 73733) (lf 11274616839) (lf 73733) (lf 73733)) (lf 1433767) (lf 15906480331) (lf 1941613)) (node (node (lf 12013756563) (lf 123156577386536) (lf 12013756563) (lf 12013756563)) (lf 66524816023593) (lf 9003002017000365523092) (lf 141303956283609)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (lf 35738356211759) (lf 990912328639266970) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 46734412161093) (lf 9371950412022486253726) (lf 3375457))) (node (node (node (lf 9740061023700435124228) (lf 14630469639) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550840499) (lf 13893198023) (lf 1080994218401956012)) (node (node (lf 10256632915856606773254) (lf 128654940913716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16711622837) (lf 999917878962077846) (lf 876635)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 123709890977949) (lf 3162383)) (node (lf 97318121824421) (lf 56630687883331) (lf 9445746397716005191840) (lf 3408249))) (node (node (node (lf 918828892453732484) (lf 11274616849) (lf 918828892453732484) (lf 918828892453732484)) (lf 99517816152213) (lf 132505178579145) (lf 17114685615)) (node (node (lf 12416376969) (lf 109963645616186) (lf 12416376969) (lf 12416376969)) (lf 855787295844221098) (lf 14564384981) (lf 2089087)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 106115691421873) (lf 9298167940976811278492) (lf 3359031)) (node (lf 129205167055019) (lf 8486466157489704943750) (lf 15504007367) (lf 3408255))) (node (node (node (lf 139273) (lf 15704662122) (lf 139273) (lf 139273)) (lf 105015642742935) (lf 8043744303020015894674) (lf 2007267)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 16711885001) (lf 141304358772929)) (node (lf 95119098552483) (lf 1597507) (lf 123710025195679) (lf 3457353)) (node (lf 15906218149) (lf 129206509478091) (lf 991305) (lf 14228168788))))) (node (node (node (node (node (lf 1204357) (lf 15436128358) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 129207314800843) (lf 7583899689)) (node (node (lf 1450129) (lf 16912449553) (lf 1450129) (lf 1450129)) (lf 855784546461073558) (lf 1531272257522401300) (lf 1728691)) (node (node (lf 120409073901723) (lf 117661166649416) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138589) (lf 122610379350219) (lf 141304224686273)) (node (lf 774711505958748292) (lf 14161584323) (lf 140202833862815) (lf 3424597))) (node (node (node (lf 1220741) (lf 12214919222) (lf 1220741) (lf 1220741)) (lf 106114751783081) (lf 15906480325) (lf 8389501005)) (node (node (lf 10537312403) (lf 138549740404776) (lf 10537312403) (lf 10537312403)) (lf 106115288719529) (lf 12617996333166656798742) (lf 140754200461496)) (node (node (lf 14832607389) (lf 138552693194836) (lf 14832607389) (lf 14832607389)) (lf 106115691405487) (lf 68725987057755) (lf 3416479)) (node (lf 127005338443943) (lf 117111747289283) (lf 12986944728738600517664) (lf 3391845))) (node (node (node (lf 630801) (lf 15436144742) (lf 630801) (lf 630801)) (lf 12282388627) (lf 1827023) (lf 16175161551)) (node (node (lf 12282224791) (lf 105565330604086) (lf 12282224791) (lf 12282224791)) (lf 9150449853405433594024) (lf 66526426882133) (lf 141304224719069)) (node (node (lf 53330676293663) (lf 139652607492186) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751483038) (lf 139103053766813) (lf 3162391)) (node (lf 792726454291169416) (lf 118210990497987) (lf 15504007363) (lf 3539321))) (node (node (node (lf 9961593105864873607174) (lf 12886089792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9002857885867424759956) (lf 8855446076609906966672) (lf 1080992568866095278)) (node (node (lf 14563844233) (lf 126456320278586) (lf 14563844233) (lf 14563844233)) (lf 1548349) (lf 14564384969) (lf 17114587327)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (lf 141300197728441) (lf 69825498701915) (lf 3350935)) (node (lf 3288703013) (lf 110514274869385) (lf 843849) (lf 1106053)))) (node (node (node (node (lf 1335431) (lf 16643981317) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 1053962173398212802) (lf 15906726059)) (node (node (lf 1234000593027235859) (lf 98967321215016) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279136309) (lf 134705007206597) (lf 16712114357)) (node (node (lf 981886983952629915) (lf 128656283091016) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971885) (lf 121510733373595) (lf 141303956119745)) (node (lf 1368103) (lf 15235342531) (lf 140202699612367) (lf 3408215))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 132504104607917) (lf 6376005711) (lf 132507057873069)) (node (node (lf 12147990677) (lf 105565196386356) (lf 12147990677) (lf 12147990677)) (lf 136901614297257) (lf 1540282755446259734) (lf 1040509)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 53332555767885) (lf 3547567)) (node (lf 127005875364007) (lf 954875284410613892) (lf 141302345490653) (lf 3391851))) (node (node (node (lf 1679505) (lf 16107233392) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 62128917192781) (lf 16175128751)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559963) (lf 53332287332425) (lf 139104664527069)) (node (node (lf 15100813471) (lf 136354475212896) (lf 15100813471) (lf 15100813471)) (lf 35738356260897) (lf 139103322218701) (lf 3195163)) (node (lf 1400875) (lf 127008023060679) (lf 1053968771877191842) (lf 3391869))) (node (node (node (lf 1302663) (lf 14362484822) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 14295916739) (lf 1974385)) (node (node (lf 828750302433935496) (lf 138550948364346) (lf 828750302433935496) (lf 828750302433935496)) (lf 68723839311925) (lf 15101272277) (lf 141304359002337)) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (lf 141300197630113) (lf 53332690001951) (lf 3522881)) (node (lf 11611234469) (lf 936859236700815496) (lf 7584145449) (lf 12080021509)))) (node (node (node (node (lf 1597603) (lf 17046683653) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 14027432139) (lf 15772246187)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 35737953542185) (lf 8117540287063797563540) (lf 1135043461982617780)) (node (node (lf 10537361557) (lf 139651399532616) (lf 10537361557) (lf 10537361557)) (lf 9298023808193998979228) (lf 999920078253867210) (lf 9482770504547611443392)) (node (lf 30239724199971) (lf 1613893) (lf 8265145767599913156766) (lf 3539287))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (lf 8855301943827497320592) (lf 14027448519) (lf 139104396091565)) (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 999917878962176198) (lf 1040491)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 123709890978005) (lf 3195149)) (node (lf 1384489) (lf 47834058006599) (lf 141302345375905) (lf 3482023))) (node (node (node (lf 1417373) (lf 16912539772) (lf 1417373) (lf 1417373)) (lf 11363464596172608667668) (lf 123709085573321) (lf 15772475599)) (node (node (lf 12416376981) (lf 138550679928886) (lf 12416376981) (lf 12416376981)) (lf 105015911276699) (lf 123709622509781) (lf 1153060609204125884)) (node (node (lf 15101075617) (lf 131956831289446) (lf 15101075617) (lf 15101075617)) (lf 11806208975238779502624) (lf 9298167940976811344076) (lf 3391797)) (node (lf 129204227498147) (lf 127008023109831) (lf 195720318058532) (lf 3539325))) (node (node (node (lf 1695903) (lf 15435874321) (lf 1695903) (lf 1695903)) (lf 1396146674501730326) (lf 14430134419) (lf 17248952529)) (node (node (lf 972878685320429704) (lf 123158187999296) (lf 972878685320429704) (lf 972878685320429704)) (lf 106115557187741) (lf 136904298930377) (lf 141304358969537)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 123710025195735) (lf 3227975)) (node (lf 12685025453) (lf 1663051) (lf 991345) (lf 12483338298)))) (node (node (node (node (lf 172037) (lf 11275395112) (lf 172037) (lf 172037)) (lf 1564847) (lf 14027432133) (lf 7584194667)) (node (node (lf 7748434236364146507923) (lf 126455112319016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719541) (lf 9003002018649834291348) (lf 141303956283577)) (node (node (lf 12684894365) (lf 126458065109076) (lf 12684894365) (lf 12684894365)) (lf 35738356211743) (lf 999919527894007962) (lf 3195139)) (node (lf 96218610196643) (lf 5704851525) (lf 1843297) (lf 3408225))) (node (node (node (lf 13490266249) (lf 14630838362) (lf 13490266249) (lf 13490266249)) (lf 12148170915) (lf 14966972619) (lf 1135037413930401964)) (node (node (lf 10256777031044682629126) (lf 131953475846196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953526441) (lf 999917328870719638) (lf 876603)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 121510733455565) (lf 3211535)) (node (lf 101716168335525) (lf 56630687948871) (lf 9445746397716005126304) (lf 3424633))) (node (node (node (lf 253969) (lf 11275477032) (lf 253969) (lf 253969)) (lf 103916265447573) (lf 132506252353741) (lf 17114652879)) (node (node (lf 14564139159) (lf 116560715481146) (lf 14564139159) (lf 14564139159)) (lf 855787295844221082) (lf 123709622509769) (lf 8523604031)) (node (node (lf 2886000675) (lf 131957099724906) (lf 2886000675) (lf 2886000675)) (lf 106115691421857) (lf 9298154428528259072156) (lf 3408183)) (node (lf 129205167022243) (lf 1646665) (lf 15503777959) (lf 3441023))) (node (node (node (lf 270353) (lf 16107044881) (lf 270353) (lf 270353)) (lf 855785096552530086) (lf 1744981) (lf 2007251)) (node (node (lf 120407060603027) (lf 136352327729216) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 9150593986187843240136) (lf 141304224751857)) (node (lf 99517145063587) (lf 4765294659) (lf 123710025162959) (lf 3195211)) (node (lf 15906349229) (lf 120410282221763) (lf 991273) (lf 14362386518))))) (node (node (node (node (node (lf 1335429) (lf 15704342533) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 129207314768067) (lf 8120770601)) (node (node (lf 1712273) (lf 16912621692) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 121510599237829) (lf 134155586912434)) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472885) (lf 122610379350171) (lf 141304224555201)) (node (lf 810740302977712260) (lf 15235326147) (lf 122610245099727) (lf 3473749))) (node (node (node (lf 1351813) (lf 12482723847) (lf 1351813) (lf 1351813)) (lf 132503030849705) (lf 15906611405) (lf 8389500973)) (node (node (lf 12147925139) (lf 139649252048936) (lf 12147925139) (lf 12147925139)) (lf 12953526455) (lf 1540282755513507862) (lf 1153058410180837560)) (node (node (lf 8117414157133615939732) (lf 139652204838996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 51133398294605) (lf 3449251)) (node (lf 127005875314855) (lf 117111747322053) (lf 12986944728738332016672) (lf 3457381))) (node (node (node (lf 9887797121271134814212) (lf 15704342535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550824099) (lf 1712209) (lf 16175161519)) (node (node (lf 14429708439) (lf 109963377180726) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 53332287348809) (lf 141304224653533)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588483047582) (lf 123709890928845) (lf 3211543)) (node (lf 828755251310133384) (lf 127007083520195) (lf 15504007331) (lf 3187075))) (node (node (node (lf 1302673) (lf 13422362641) (lf 1302673) (lf 1302673)) (lf 9002839869819446395028) (lf 8855446076609906933904) (lf 1144046262452601006)) (node (node (lf 14564139157) (lf 128655343566906) (lf 14564139157) (lf 14564139157)) (lf 35738222026805) (lf 16711885015) (lf 140754602934462)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 106115557105825) (lf 53332690034719) (lf 3375425)) (node (lf 4094009381) (lf 114912455614601) (lf 843817) (lf 1089553)))) (node (node (node (node (lf 1597575) (lf 16644087928) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 5436448843) (lf 130307900137643)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 35737953558569) (lf 121510330671253) (lf 16980549845)) (node (node (lf 981886983818403986) (lf 131954818023496) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971869) (lf 122610245066907) (lf 141303419248833)) (node (lf 30239321546787) (lf 14161633475) (lf 140202699612319) (lf 3424599))) (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (lf 132504104607913) (lf 5302214727) (lf 139104127639757)) (node (node (lf 14295474325) (lf 109963242962996) (lf 14295474325) (lf 14295474325)) (lf 16711622839) (lf 122610110881991) (lf 1024107)) (node (node (lf 10805829787) (lf 128657222615126) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 68725987057749) (lf 3383707)) (node (lf 6715398561535624495238) (lf 954875284611965060) (lf 123709890961617) (lf 3285391))) (node (node (node (lf 1286277) (lf 16643981319) (lf 1286277) (lf 1286277)) (lf 1387141674337476644) (lf 62128917192777) (lf 17114734799)) (node (node (lf 118209782210711) (lf 128655075131446) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648939) (lf 66526963769429) (lf 139104127525053)) (node (node (lf 12953329821) (lf 138553498501216) (lf 12953329821) (lf 12953329821)) (lf 35738221944865) (lf 139103322218653) (lf 3277089)) (node (lf 10994520702001000833058) (lf 118211393151171) (lf 892997) (lf 3416479))) (node (node (node (lf 1433735) (lf 14630469649) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 14295916691) (lf 1657386792527724592)) (node (node (lf 972865490509791368) (lf 139650460008506) (lf 972865490509791368) (lf 972865490509791368)) (lf 68723839311917) (lf 136903762026697) (lf 141304359002305)) (node (node (lf 8338730055520019054755) (lf 139654889193596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7121298999747529801888) (lf 69825498701903) (lf 3547567)) (node (lf 12684992683) (lf 972888033719779464) (lf 8121016393) (lf 12080685108)))) (node (node (node (node (lf 873787397950718084) (lf 17046741118) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433771) (lf 13758980293) (lf 129207851638955)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (lf 66524816023605) (lf 9003002018649834406036) (lf 2039929)) (node (node (lf 12684861595) (lf 117661971955796) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 999920078253867162) (lf 9482761497348356702400)) (node (lf 56628540137507) (lf 46734412128323) (lf 9371954918371161129118) (lf 3391835))) (node (node (node (lf 1368199) (lf 14362001415) (lf 1368199) (lf 1368199)) (lf 8855301943827497287824) (lf 14966989007) (lf 1135039063399416012)) (node (node (lf 47832446984211) (lf 123157382692916) (lf 47832446984211) (lf 47832446984211)) (lf 12416622761) (lf 999917878962176150) (lf 1040475)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 123709890977997) (lf 3244301)) (node (lf 26940786663461) (lf 56630687899719) (lf 9445746397716005191888) (lf 3252619))) (node (node (node (lf 1679517) (lf 17046683655) (lf 1679517) (lf 1679517)) (lf 103916265447603) (lf 132505178595529) (lf 15772475567)) (node (node (lf 14563860629) (lf 139650191573046) (lf 14563860629) (lf 14563860629)) (lf 105015911211163) (lf 119311441764553) (lf 1153060608667254972)) (node (node (lf 8265006124671624773776) (lf 136354877866086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208975238511067168) (lf 8265136760400524181660) (lf 3424565)) (node (lf 129205167038635) (lf 7896134315035445444742) (lf 1892455) (lf 3359103))) (node (node (node (lf 1695919) (lf 15436226662) (lf 1695919) (lf 1695919)) (lf 11437260579666835849238) (lf 14698569923) (lf 17248952497)) (node (node (lf 972878685320413320) (lf 126456722931776) (lf 972878685320413320) (lf 972878685320413320)) (lf 139101174472891) (lf 15101272265) (lf 141304358904033)) (node (lf 3557105701) (lf 9445602264933327044768) (lf 123710025195727) (lf 3260743)) (node (lf 15906250925) (lf 12175328513094859710530) (lf 925769) (lf 12885991488)))) (node (node (node (node (lf 303109) (lf 12080021511) (lf 303109) (lf 303109)) (lf 1450033) (lf 14832771277) (lf 68727060930667)) (node (node (lf 1220629) (lf 128654135607336) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 1761367) (lf 136905641107641)) (node (node (lf 14832378013) (lf 128657088397396) (lf 14832378013) (lf 14832378013)) (lf 69823350956087) (lf 1810525) (lf 3219847)) (node (lf 100616656707747) (lf 5704884293) (lf 53332690051105) (lf 3440993))) (node (node (node (lf 7379454313395251101828) (lf 15033171975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12148170899) (lf 1695947) (lf 1135039063399170220)) (node (node (lf 10671546515) (lf 136351522422836) (lf 10671546515) (lf 10671546515)) (lf 136902151184553) (lf 1777753) (lf 745531)) (node (node (lf 14966579351) (lf 131956025983066) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 139103053766869) (lf 3244303)) (node (lf 101716168335497) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 3449251))) (node (node (node (lf 385041) (lf 12080783412) (lf 385041) (lf 385041)) (lf 103915996881045) (lf 132506252353737) (lf 17114652847)) (node (node (lf 10805747849) (lf 117660227125306) (lf 10805747849) (lf 10805747849)) (lf 855787295844155546) (lf 136904298930391) (lf 210015244501054)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (lf 141300197744817) (lf 9298167940976408625308) (lf 3424567)) (node (lf 837765199746654370) (lf 44535120453701) (lf 127008761233574) (lf 3506559))) (node (node (node (lf 663569) (lf 16107315312) (lf 663569) (lf 663569)) (lf 855785096552530070) (lf 51132995510293) (lf 2007219)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 1794139) (lf 141304224751841)) (node (lf 99517413499043) (lf 5033746499) (lf 140202833862871) (lf 3211601)) (node (lf 8707709976289488486564) (lf 129206375243971) (lf 598057) (lf 14630821978))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c6084800500b5 0x248c49984c11299 0x133c262892a92e7 0x245c264891a92eb) (w 0x25524b9c97312ea 0x25924bac5e30bea 0x25d44bbc9570bc2 0xa3414888ac92f3)) (q (w 0x231414b88a892f7 0x132c484497d92f6 0x134c482497f8992 0x23124bfc97f1256) (w 0x2c424c48c5852e 0x260e4b986989303 0x1bac4c2c5f51295 0x69c2ef49878dda))) (q (q (w 0x12e24c5c3cd1313 0x6842ef498d8192 0x26462f48946931f 0x1f424c9c5f51299) (w 0x1cf403249958e4e 0x1c743e4873c932f 0x6644ccc00300ca 0x1b14373499b832e)) (q (w 0x147428a82d7133b 0x254449c858d087e 0x267e33e86b50d76 0xf0c4d0c4030725) (w 0x269633e867b1347 0x261e34489871299 0x26224d3c3cd0969 0x17a44a649898d06)))) (q (q (q (w 0x8ec17882dc9353 0x26b634786d89357 0x26be318862f00b5 0x1ba44c9c9931295) (w 0x1b544d9c6eb1363 0xcec10b82db0cfe 0x25e24dac6b512a2 0x10fc28a49b78cbe)) (q (w 0x21044da80790b1a 0x1ad44a8810510e6 0x26e63ec875a936b 0x11c38c87c70e65) (w 0x5a4dec0031377 0x18624dfc5c90b96 0xa4e0c5c9080e 0x26bc4a747198e32))) (q (q (w 0x11c38f87349387 0x1e239ac73d0e3f 0x254439ec65b0cb2 0x40449c86b7138b) (w 0x17242e58017020e 0x21cc42088010c32 0xbfc200805a938f 0x1ab435b894f1272)) (q (w 0x1e24e4c8731002 0x254443988410cb6 0x5ba4e5c9390d6e 0x1b9a4e6c18d02e2) (w 0x17a44a689cf8dd2 0x194c4e8c94b128e 0xfec4e5813b0c86 0xb3408b82ff00b6))))) (q (q (q (q (w 0x25444e388731002 0x24e4358894f0d6e 0x24e407f89ae9397 0x271c35686b7129e) (w 0x1e432c843f12a2 0x21cc4208801043a 0x1a2436a49d38272 0x4644a8894f0dd2)) (q (w 0x24e408586b70d62 0x274e4e982da93ab 0x26bc4a786ad1389 0x200408280ff1382) (w 0x253a4e2c8731082 0x1ac409d8951139e 0x271449c89d50d6e 0x274c12382d5002e))) (q (q (w 0x252a4e7c8011082 0x253432186531322 0x24e435b8951139e 0x5c12389d2939f) (w 0x210440089cf138a 0x273e4d986d2938b 0x27164e2824913a5 0x24e44e586b11385)) (q (w 0x271408b88731002 0x253c4d789c69387 0x1cf44a886ad1392 0x271408b89c3020a) (w 0x270e43988411002 0x151417086850a35 0x271630c89af0602 0x1ab44a783011391)))) (q (q (q (w 0x91c1248016938f 0x101c4e382e11393 0x1adc4a78939138a 0x21cc42088010d5a) (w 0xbfc02d49c59386 0x24e4358894f0602 0x200420383ff1397 0xc044d743ff90e6)) (q (w 0x24e42c7851c93a7 0x18644e9894f0d62 0x91c124801707fe 0xcf416f82e30d0a) (w 0x270c43988411002 0x254439e89c512a2 0xffe4398841138a 0x1e41fd84051395))) (q (q (w 0x271c4a8833d0676 0xb8c43988411002 0x270c1ff868305c2 0x210419e873c87f7) (w 0xffc34182e310e6 0x150c02d49c59386 0xc0417f851b138f 0x1ab435b894f1272)) (q (w 0xb841fd89c512a2 0x270c1ff86810d06 0x5a1fdc8731002 0x146c1ffc47908ee) (w 0xc0402d89c38a86 0x1ab435b894f1272 0x75c43988411002 0x27161fd82d303ba)))))) (q (q (q (q (q (w 0x26ee00181791375 0x251a4e5c72f0f01 0x194c4eac94b0bc2 0x170c34349d78c86) (w 0x27144eb895093b3 0x163c2c68078938b 0x270c2a2805a93af 0x275c4a886ad129e)) (q (w 0x21cc42088010a36 0xb7433f86d29387 0x253c30686e50dc2 0x24e435b86b112a2) (w 0x76c0ee81d71386 0x26a24e1c9c507f6 0xb7433f86d30dd2 0x194c19e894b128e))) (q (q (w 0x253c306873d0c86 0x24e435b89510d62 0xfec4e289c30a3a 0x1a1a4d4c84110e6) (w 0x184c39e813b133a 0xb5c16c88731082 0x1b5a4cec3fb1352 0x184c3068687130e)) (q (w 0xfec4d482d9138a 0x41439e4987933a 0x261c4a786b11272 0x1cf64d488731082) (w 0x150c4c3c4450a29 0x41407f807900b6 0x1ab435b894f1272 0x20044d4873d12a2)))) (q (q (q (w 0x76c0eb88731082 0x26c4369473d87f6 0x19f44e2860d0c86 0x1ac44a786b712a2) (w 0x77439e83ff1272 0x1cf6400884107f6 0x120c4cec9cb0f15 0x130c24049a9894e)) (q (w 0xc9c16e49b1873a 0x271608385169387 0x272e16e81410a2d 0xfee1fd86150e79) (w 0x252a39ec7b50f51 0x193c4ea47a98bc2 0x1e435a89510cba 0x2544420833d0676))) (q (q (w 0xfec4a488730d6a 0xec41ca839293b7 0x267c4e749dd8902 0x7c40e8810500f2) (w 0x21044ed82db05ba 0x16c17f86b512a2 0x150c43988010a8a 0x1abc4a786bb1272)) (q (w 0x1b9a4cfc3fb1292 0x100c28e82d51366 0x253c35a89510b1a 0x252435d89390d5e) (w 0x91c00b868507f6 0x267c12488411002 0x1e432f8990933f 0x26464208873020a))))) (q (q (q (q (w 0x253c35a89b312a1 0x26ce1fd89490d5e 0x273e19e833b00f1 0x141c4edc1d105bd) (w 0x26cc37349df93ae 0xbfc4cf89cf13be 0x20042a1854500b6 0x1aec49c88731082)) (q (w 0x1ad44a886af129e 0x145a4cfc3fb1292 0x1aec49c8685136a 0xfec4a486af129e) (w 0x41403c49b3933e 0x26cc16d82dd042e 0x1aec49c88731082 0x24e24d9c3fb1292))) (q (q (w 0x1ad44a886bb1322 0x18224c8c3fb1292 0x1ee4397861d0f56 0x11c40e683f51306) (w 0x145c171851908d6 0x267c35d89391322 0x22dc14b86eb1296 0x1ba44a689b305fa)) (q (w 0x253c37386ef11ea 0x252435a89510d5e 0xb4428b41cd87f6 0x106c36843f58d0a) (w 0x26cc1fa81cc8f57 0xfec4a486bb1272 0x193c4e841cd933e 0x1abc4a781cd0cba)))) (q (q (q (w 0xfec4a486b512a2 0x19f416686d4839b 0x273c21f85150a32 0x21cc42081cd0dc6) (w 0x1abc4a786bb1272 0xfec4a486b512a2 0x19fc16d41cd933e 0xabc13e48f58daa)) (q (w 0x251c32887a89307 0x24e40e689d70cbe 0x254442088730d76 0x7361fd89490d6a) (w 0x5a1fdc41b0a35 0x87403c47a98b8e 0x267e34686869323 0x1e24d9c64b00f1))) (q (q (w 0x26424dac65f0886 0x10643d549918886 0x1bcc27c86a68f57 0x274638486a2939f) (w 0xa8c14049d789be 0xc1c1bc49df8472 0x1dd63db877493c3 0x278e3c787bf0fb9)) (q (w 0x279600f801d04a5 0x1c044f3c2a90d49 0x90c00b49e98d12 0x13ac35149eb848a) (w 0x27be2c484bc93db 0x1aa23ebc7d90fad 0x1e0a4f8c68d0572 0x1e8c3ac49f38f9e))))))) (q (q (q (q (q (q (w 0xa024fbc78913eb 0x16a14fc239053e 0x1eec34c49f98612 0x27f63c189fb8e4a) (w 0xafc4ffc22f0391 0x280e29a85169403 0x1472502c7010d49 0x27ec3aa4a07880e)) (q (w 0x93a504c25313f7 0x11ac5014a0b93f6 0x28362c584bc9407 0x11a426a857f096d) (w 0x137422f85be941f 0x8e414e827e89bb 0x284e27186a29423 0x1a8a50ac2b50d49))) (q (q (w 0x1a2c3514a1789b2 0x1f363e787cc9433 0x1a9250dc5510da1 0x101428e4a1d857e) (w 0xa8c13f4a1f8b0e 0x90413f4a218472 0x289611783769447 0x146a513c2f705b9)) (q (w 0x13bc3544a29880e 0x289e1208a269457 0xb723a6c7c90e99 0x5041a34a2d8476) (w 0x28c634486a2945f 0x1daa519c68d0d45 0x1ef251ac7bd0f7e 0x1f643b347bd8e4e)))) (q (q (q (w 0xe9c24947678eb6 0x28e631a805a946f 0x12da3d2c7cf0f49 0x1f3c3aa4a3b8aea) (w 0x1a3415a86a68eab 0x1da63aa8768947b 0x28fe151868d0d4d 0x1e6a520c21900f1)) (q (w 0x69c14f4a438fae 0x288e1918a22853f 0x1d5a515c68b1455 0xcbc5084995932a) (w 0x291e3198a38948b 0x1aa2524c68d0d51 0xc1c36a4a4b855a 0x293e08382e2949b))) (q (q (w 0x1e72528c38107b1 0x29563c18a538f9e 0xdba51dc4711475 0x98a52bc2b1045e) (w 0x282252cc23b05e2 0x2922504c01f003a 0x1f643c54a498576 0x29764ce84a294b7)) (q (w 0x128a3c7c7bf0f1d 0x1a2435449e393c6 0x1cbc3c584a294bf 0x1a3415d86a494c3) (w 0x29964f987ba94c7 0x12ea533c23b13b1 0x1ed43bd4a698792 0x1ed60cf82808ef7))))) (q (q (q (q (w 0x5f4535c19d038d 0x29be148869894db 0x28e2538c2970d31 0x26ca51cc11f084e) (w 0xc1c13249b38c9a 0x29d627b85be94e7 0x29de15e815501e9 0x271a53cc32f0dcd)) (q (w 0x179c44a49c78a8a 0x17fc44e4a7b8bca 0x228253eca7b1216 0x271a53fc90f0bfe) (w 0x2a0636886d30612 0x16c541c30b0da9 0x2a0431a8633138e 0x2a1e2ff87f8950b))) (q (q (w 0x2452544c5ff10d1 0x18f433c4a8b8bfe 0x2a36025804d010e 0x2252547c5e11259) (w 0x29fe53f85f70bf2 0x18f2548c4230759 0x18f6213805b0a9e 0x2a4e37383331321)) (q (w 0x2a560a9854f0b75 0x2a5e23884690ab9 0x7224fcc30b13f1 0x2a6e1528a99834e) (w 0x1b543698553148d 0x18cc50d4a9d8d1e 0x1a3c3828a9d13f2 0x2a7e23585169437)))) (q (q (q (w 0x2a861c184170759 0x21a250fc471143d 0xcbc1bb4aa38bee 0x2a9e2fa887e954b) (w 0x2182554c67910fd 0xedc2514aa5954a 0x1c6638d87189557 0x1c6e1d8839507d9)) (q (w 0x21ea556c5f710fd 0x2a8a557c8870d5e 0x13c44344ab189f6 0x222a559c8830bf6) (w 0x18745544ab58d6a 0x2ade04380850c36 0x21c04285f51551 0x1cce39980469553))) (q (q (w 0x21fc55cc6491569 0x220c55dc87b0bea 0x178c43b4abd8d12 0x1a244418abd157f) (w 0xb9c1a94aaf955e 0x220c27d8868957b 0x2192560c5e30bca 0x20c14b828d154a)) (q (w 0x178443f4aa5810a 0x79c0f283589587 0xd662b085a483cf 0x1c7239ac73500c9) (w 0xc3a8871d8f92 0x2b0455d88768ea3 0x220c16181ca9577 0x5c404280811576)))))) (q (q (q (q (q (w 0x8ec35e88629577 0x2b1635788869583 0x9a435e886305fa 0x12fc2428ac1013e) (w 0x13bc435887b155e 0x1a92560c5ff10d2 0x174c5604ac78dfa 0x5dc42f878302e2)) (q (w 0x220a2e9cabb10ba 0x21742e98ac18bfa 0xa1c34c45d39576 0x17f442e81cb1577) (w 0x2b260b880850102 0x2b2214ec29d06f1 0x12fc2e987250f76 0x20415681ca8ba7))) (q (q (w 0x2040e54ac9810a 0xb0c42e4acb810a 0x217a567c177159b 0x220c5678ad18576) (w 0x1ba43524acf8ba6 0x217427d8a8895a7 0x220c56781711596 0x97435241718ba6)) (q (w 0x174e205851a84bb 0x952396c72d0ed9 0x1bac369476d93f6 0x2b2e205851c9513) (w 0x220a567c5f51105 0x14e436a4ad5954e 0x2b660d585de95af 0x1a9256dc56b1115)))) (q (q (q (w 0x13cc5594add8572 0x21fc55c88769567 0x220c43d85f50bc6 0x21fc37e8ab695bf) (w 0x1ca43d385d50c3a 0x21a41ce84850f0e 0x2acc4358adf09f6 0x12fc04f86af110e)) (q (w 0xa02394c17110f6 0xab454c4787855a 0x168a3d3c0850102 0xe742404ab38ac6) (w 0x155c2bf847a956f 0x44281804d0092 0x24c059447b802a 0x220a56fc0490fd2))) (q (q (w 0x27f42414aa99552 0x20c04080f493fb 0xfac303886895c3 0xe2c1c2888310ba) (w 0x2b7c00b8a33056e 0x20643f480ef0126 0x2b8404380830102 0x2b8652d87b88127)) (q (w 0xabc42e86071105 0x20456f80f70556 0x27c4d446078106 0x130c30382a101ee) (w 0xe2c1c283eb10d2 0x2d404c80d1002e 0x11ec37685ab0126 0x140c2ae859b0aae))))) (q (q (q (q (w 0x206402680490fd2 0x20c040806b00ce 0x21b42b0851f010e 0x13144d4409390d6) (w 0x23c0688a3f1106 0x21b40338819013e 0x2041f9438b816a 0xe74434447b810e)) (q (w 0x12041ca847b0a07 0x129c3c5872f0f02 0x11ee05a886d098a 0x11ec44182bb01ed) (w 0xe2e04180810716 0x218c171865303c1 0xc7c18c88771116 0x9d41398193062e))) (q (q (w 0xfaa303c0690096 0x130c1d88869075a 0x1cac3c984a7095a 0x217443286070ec2) (w 0x3dc14382c30582 0x4c0478095012e 0x1fa443080d10022 0x2040338819009a)) (q (w 0x21ac43680870106 0x2cc07b4097816a 0x1fa404b80c1055e 0xe2c04180810092) (w 0x147c2b085ad012f 0x2aec07b438b90d6 0x1e2c04f872f0f72 0x220c26284a71352)))) (q (q (q (w 0x147c04180810716 0x2d4435886d0ac2 0x220c37480968717 0xe2c2cc855f08f6) (w 0x1ac033804d0092 0x25e43585610a3e 0x1cac3ac817704a5 0x27c42e84830f12)) (q (w 0x20c04080ef0586 0x2b4443584c1050e 0x25c436851f10e6 0xbb40bb82548717) (w 0x120a12ac689110e 0x130c241447b94ba 0xfcc39588690f12 0x1fa412a83ad0eb2))) (q (q (w 0x21ac0438081009a 0x217443280130d46 0xb0c160809f0166 0x16b4519885f01de) (w 0x1243f482870716 0x21b428f80830102 0x25c04180f5012e 0x27c4fe42558102)) (q (w 0x20407a80ef050e 0x131404b851f0106 0x21ac43682551106 0x16b63248abe8717) (w 0x20c040828701e9 0xe541f585028c0f 0x1e0c25184810762 0x1eec39787250f16)))))))) (q (q (q (q (q (q (q (w 0x131430386990f72 0x16ac04b82551106 0x158428f80870102 0x1ea204bc86b10da) (w 0x95640c87e90b8a 0x1e0c251871b0901 0x1eec39787250f16 0x130404380810f72)) (q (w 0x7240d38abe8a07 0xa6c148885d10c2 0x13f42818699050e 0x130404280810d2e) (w 0x2194435886d10e6 0x179c56686a48b57 0xeb41f646078dd2 0x206402687e907b6))) (q (q (w 0x1c6e043808100d6 0x1c6c1c6838707d9 0x120238dc0870102 0xedc1ce84a3133a) (w 0x1cac38d88688e57 0x21ac43684c10e37 0x1a923acc87310ee 0x954394809d01ba)) (q (w 0x220c374875913b2 0x1a922d5c6870b56 0x21fc56787298582 0x1c6a3acc6ef0c92) (w 0x21cc26085610a3e 0x21dc435886d012e 0x158428f85ab0eb2 0x25c2ca85070716)))) (q (q (q (w 0x24c343806700d6 0x177c39588768b57 0x206400a816907ae 0x1a0c436886b00d6) (w 0xec4530471b90d2 0x21dc24085df0f02 0x1c6c0d7872b073a 0x13ec15782c310d2)) (q (w 0x21cc26080691032 0x1c6e341886b10da 0x1a623acc51f15a6 0x218414685038a06) (w 0x147c11e824310be 0x21b443984c10ac2 0xe2c435888309fa 0x147c28147a9812e))) (q (q (w 0x217c14684c10ac2 0x277425145039106 0x1cbc392878b0f06 0x2a92392c7b90f76) (w 0x1a6443282870dde 0x91400b872514e2 0x1fa442f850310c2 0x13042b0851f1032)) (q (w 0xde2281c8830d06 0x3b443282590dde 0x20c04082870522 0x1a6411c8861010a) (w 0x8fc00b80d10e4a 0x13f43d485030472 0x16ac34187591106 0x158428f88190fd2))))) (q (q (q (q (w 0x21cc260838b0126 0x1654282886b10da 0x24e033806b012e 0x1a2436286cd1551) (w 0x15e42ae40938126 0x13402480930abe 0x25e35688868127 0x16642cd82598a72)) (q (w 0x1ac03380931116 0x157c2ba855c8127 0xe2e049804d0092 0x1d7a281c0c901e9) (w 0x113c2d1459b8f7e 0x1aa2392c4cd0b57 0x138c1f8472f89c6 0x1d660438081079a))) (q (q (w 0x1d643afc5e110ed 0x24c2fb8869159e 0x1ea655a887a8f17 0x21dc37e85e31105) (w 0x21c04286410cf2 0x1e2c43f87a90c52 0x16242ab438b8716 0x124049838b0afe)) (q (w 0x1a3c50b4093809a 0x16242ad86eb0126 0xe2e024804d0afe 0xe2e1c585ad1105) (w 0x1e2e34786e9142d 0x135c1f883cd12e9 0x1e2c44180870102 0x12402685890ab6)))) (q (q (q (w 0x21a42bf838b0126 0x156c3c588830c02 0x21fc024804d0b12 0xe2e049857f0716) (w 0x165a3c5c177049d 0x1ac033853f0a92 0x165e44580970126 0x1ab4445438b8716)) (q (w 0x14fc2a485948f53 0xe2c049806b00ce 0x1e6e52d879a8717 0x190c4bac0851519) (w 0xe2e2cb838b133b 0xe2a4d4c6b310c5 0xe2e55385970dc2 0x1a8a4eec6230d85))) (q (q (w 0x24c50bc68b09e6 0x165c370838b1106 0xe2e15786a88127 0xbc444185ad0e2d) (w 0x26fc33245978d96 0x1a440c87e904aa 0x18542054a3380d6 0x4c083851d05c6)) (q (w 0x1bc451fc6871466 0x157c2ad846b0b2e 0x24c035804d0092 0x1bdc56a45978d96) (w 0x28fa2cbc5970de6 0x1bec2af855b08d6 0x1242cb83150df2 0x24c035804d0096)))))) (q (q (q (q (q (w 0x1bd456a45978d96 0x165c11d83150df2 0x165e02580490d96 0x101c4e082d90a39) (w 0x28cc34342d98d0a 0x2b524e0c50b020e 0x2722519c8830b5a 0x184c306868705b2)) (q (w 0xb6251fc8190fd2 0x28fc16d89c90c7e 0x2064026804b0fd2 0x2a8a51fc46b0126) (w 0x27c0b884990746 0x1c9c3ab8251049e 0xa2417686c30fa2 0x272411d886110be))) (q (q (w 0x20643f486870482 0x21ec30f846b0a3e 0x1a0c4e082dc82e3 0x156c2af8a3f02e2) (w 0x1bcc443887f10ca 0x28cc37486f10dea 0x5c602680490b2e 0x165e00981071595)) (q (w 0x269a30fc6e302e1 0x1e8c3d0472788d2 0x21dc324887e8f43 0x16922f7c5ef0c02) (w 0x17bc43449c19486 0x1adc2f7888a9467 0x13c427988691106 0x21c4024804d0aae)))) (q (q (q (w 0x17bc27b8a328bdf 0x28fe35b888a9467 0x192519c8711466 0x1924556473f8e7e) (w 0x290c30388769487 0x15744348a3f0d12 0x28cc44184eb09ea 0x17bc4388049009a)) (q (w 0x1e244fa825089d7 0x1e2623484b48bdf 0x12024fac23f0d0d 0x1bfc2df4a3394ca) (w 0x21c435888869487 0x299635b887094bb 0x222a2d5c4c70b55 0x299652e86e914ca))) (q (q (w 0x1a403586290cd5 0x2a3604380850cf2 0x29743478a650d45 0x92c3434a5d89d6) (w 0xfcc1d183da94cb 0x20440c806b07e2 0x2afc4414aa5810e 0x192451f4aa994ba)) (q (w 0x220c55388711552 0x290c56a4a3f94ba 0x155c2ae85bf0e06 0x12402684eb147e) (w 0x13ae04980870106 0xdba51fc09505b9 0x20644f54a43857a 0x26c08449eb8fd2))))) (q (q (q (q (w 0x297603380490137 0x5c604981710dcd 0x219417b80dd06dd 0x20c190831f10c6) (w 0xc8618b8861010a 0x16b62fa85ad10fd 0x1b1636286cd0cf1 0x2aba553c0c910d9)) (q (w 0x27ac2ed86870c82 0x2a9c25e8abf07a6 0x17d443f84710126 0x1b124f5c4eb10da) (w 0x102a362c087010a 0x272452e851d0c82 0xf4c2ed86c50d0e 0x1fa440c806b009a))) (q (q (w 0x2afc27584710126 0x1d8a2edc5f510fe 0x1d6c13946c58ede 0x1d6e34c87b90fb2) (w 0x219442f870513c1 0x1d6c1438291051a 0x12d425e80b50642 0x20c4f588610bb6)) (q (w 0x21fc2388093010a 0x21b42d6888b0bea 0x21cc29f886b099e 0x1ea2190c4eb0a72) (w 0x12da2edc8870b5a 0x135c393475b8192 0xc8619085da8e4f 0x2b2a2edc5e710b9)))) (q (q (q (w 0x1ea23b1c9bf071a 0x1342af85bf0de6 0x221c04380830092 0x1f6604983211106) (w 0x1a1a30bc6170a39 0x187c35147638ec6 0x42433583211106 0x1a1c3b18255137e)) (q (w 0x2064035804d0186 0x1a403380490fd2 0x12dc3ec868b096a 0x220c049886d08e2) (w 0x1ea212ac4eb0642 0xe2428e82d502e2 0x12d43f488191392 0x24c43684710d16))) (q (q (w 0x26a427583211106 0x95644387d904aa 0x13426c84df0abd 0xc84441886d0092) (w 0x220c518825584aa 0x1d64551461f8642 0x21fc034806b0cd2 0x220c12a861f0dfa)) (q (w 0x28c2034c86d0642 0x220c034806b8dd2 0x21a2034c2550642 0x139c03442558bca) (w 0x1a643683211106 0x29fa190c5f910b9 0x1a9427d861f8586 0x1ba455a4759955e))))))) (q (q (q (q (q (q (w 0x2ae443d87590ec7 0x13d4551475990f6 0x157c2778aa28fb3 0x1d6443f80490fb2) (w 0x1f663ac8975009a 0x1f642d884f30abd 0x16c63ac8049009a 0x1d6634487630d45)) (q (w 0x1a1a3b1c68b0abd 0x1d6456247d98482 0x1c922d8c5b110f6 0x1d6643f888b0ad6) (w 0x222a3c2c7bf0f09 0x16c4275865304b2 0x221c32987a884b3 0x13ec1f947a98b62))) (q (q (w 0x1d62432c0870102 0x1904329878314a6 0x2194434839d0902 0x13043f4804d075a) (w 0x2b6c38d475990d6 0x1b1c0b886a30d4a 0x147452e82d905aa 0x147c3438759080e)) (q (w 0x170c034849f0126 0x14fc12c88730b62 0xb820b8c4eb0f52 0x1c6e0ee86190d9e) (w 0x222a3acc1ab1305 0x142c38d88630d72 0x1fa440c83ff0a12 0x170c3d481710d0a)))) (q (q (q (w 0x16c432985b109d6 0x5c4344876282e3 0x5c6024804d04b2 0x9562df84f504a9) (w 0x2b0a12cc0870106 0x157c12c83ff8e12 0x12402686890d16 0x9660b888770126)) (q (w 0x9540b883ff10ed 0x20c024804d0abe 0x5c443b8093010e 0x179455288688127) (w 0x5c4034849f10ee 0x1a604984f30126 0x1a437e81711519 0x9640b888770c0e))) (q (q (w 0x5c43af406980d2 0xa12034c06910fe 0xa424d40938672 0x4845234171804a) (w 0xe0c2054255804a 0xffe3e3873a84b3 0x145c28c838f0815 0x13ae4288078871f)) (q (w 0x16c623484d9092d 0x1a2437884e70d45 0x1cee0fa83108c0f 0x1a243afc2c30d49) (w 0x1e0e1a086e68ec7 0x12623d4c4cd156d 0x1a8a431c0250052 0xdc52048658de2))))) (q (q (q (q (w 0xcb4062827e90db 0x26a6260848092eb 0x26fe02b80590621 0x15a42d3842b0945) (w 0x15342a7805a9393 0x154c2a8805a93c3 0x290619b899093d7 0x16a529c5c715b1)) (q (w 0x14540fe81170f56 0x15c02a863a94bb 0x2a8e0d58284951b 0x1dc2552c1a704f9) (w 0x16431c47718f8e 0x178c48e46378c6e 0x1c2c2f089208c73 0x2aa631c8922954f))) (q (q (w 0x28fa556c4710d0d 0x77416d4a3f8492 0x7e40f682da955f 0x1aa40af81890cfe) (w 0x13ec0e581c913e2 0x3d255ac7fb007a 0xb6a55cc03d09f6 0x3b2561c16902ce)) (q (w 0x5840c44ac5807a 0x24408a80b2959b 0x2b5627d86aa95a3 0xb6a56cc2f70da5) (w 0x80c1384adb83b6 0x1c740014205840a 0x2b7e27386aa8e3b 0x2462571c13506ed)))) (q (q (q (w 0x15fc3734ae58a4a 0xffe1ff806495cf 0xb6a574c6910da5 0x28e436a4aeb83ae) (w 0x4ec16e4a398da6 0x2bbe2fa892295db 0x248a578c5f71205 0xf40e44af38bc6)) (q (w 0x2bde356892495eb 0xaf41b84af9924e 0x2bf615f8ad495f7 0x1eb257fc11306e5) (w 0x17d449047ad8f9e 0x1d5a581c9231603 0xbdc57b47578f7e 0x2bde307851a8f7f))) (q (q (w 0x2c1649085e11239 0x17ec4914b07845e 0x2bcc553891c9613 0x2c1c1b84aa7923a) (w 0x2a9c48e8af3057e 0x2c2e357891e960f 0x8bc22d86790c56 0x249402d85e11242)) (q (w 0x2c1c17b82f505e6 0x21ac3fd891d154e 0x2c3601e80f6960f 0x249a587c4fb0d51) (w 0x1c0457c4b118d5a 0x2c4e58186f515f3 0x26cc117814b06dd 0xaf44358835160e)))))) (q (q (q (q (q (w 0xd9455a4b139626 0x2c421b4cb1306d2 0x248c2fa89210df2 0x2c4c17b892506d2) (w 0xdc41178b0086d3 0xaf41b48afd1246 0x2c1c3298b0a86d3 0x2ad61b482f7124a)) (q (w 0x2ad449387bf06d1 0x248c385892086d3 0xda448185fb0bee 0x24840a589b28f7f) (w 0x21ac15f83770bee 0x240c2f2891d106a 0x240c58487bf06d2 0x17dc49047bf86d2))) (q (q (w 0xda448187bf045e 0x1efe23884b486d3 0x2be255ac03d07e1 0x248457783690652) (w 0x20d419389b295df 0xda45778aa710d6 0x2b663448ad8954f 0x2c42577c4390cf1)) (q (w 0xde257cc3690652 0x1a245794afd829e 0x249417b83791472 0x2a9c43587fb15f2) (w 0x2bce582822f123a 0x2aa657982bf1551 0x2bc2579c4f90d55 0x2a9c355892109f6)))) (q (q (q (w 0x2aa44d982bd1606 0xda441a886b064e 0x21ae01e80f486d3 0x157c4d9c0590629) (w 0x9045524aa7824a 0x2bc60f582349553 0x2be60be818103c1 0x962550c0291541)) (q (w 0x945684259882e 0x60e013818295a3 0x6120c3c027030d 0x9c0c44185804e) (w 0xebe01483ae8313 0xeb21d4c0290751 0xdc0d843ad8052 0x6ce01b81b28363))) (q (q (w 0x62a0abc08302ad 0x21411a418b804e 0x34601a80d0846b 0x26420d7c037035d) (w 0x21411b49918072 0x8c60428230846f 0x2ca119c0850465 0x21c23140b3804a)) (q (w 0x1196043846488c7 0xfa230c08708c1 0xa41d5403f8066 0xf6601c83d88757) (w 0xf6a1ebc03907ad 0x21c23343db8072 0x119e0148a90810f 0x16c2528c03914a1))))) (q (q (q (q (w 0x21457845b18d16 0x2b663808ad89523 0x1142566c1ed1599 0x6c01d445180fe) (w 0xee2e3898e8037 0xf021dfc031077d 0xbc0cd43c18062 0x2ee01680ba8337)) (q (w 0x2f20a4c07d0291 0xe44da40bd805a 0x29c62648a70936b 0x2a52504c28d1411) (w 0x1a3456e4a958e0e 0xa9e153897495bb 0x2a8a4bac2c31571 0xe45204aa38486))) (q (q (w 0x29363488a4c9483 0x2a1255cc2c315a9 0xe45494a858e0a 0x165e23c85969527) (w 0x266a51cc0831471 0x1c84001499b805e 0xe39180028e43 0x11a391c739008d)) (q (w 0x1d0403240478e6e 0x2363a1808c80cb 0x23239bc7a30f25 0x1f3c3cb408d8ede) (w 0x1d063e387448e73 0x1df23a1c7c70ea5 0x1edc39047458f92 0x1cc63d787308e43)))) (q (q (q (w 0x1c8a3a9c7af0eed 0x1ebc03247238f5e 0x1d2e3b2874a80cb 0x5a001c7650005) (w 0x1c400b4035806a 0xce019801680e3 0x5a01bc037002d 0x1b400b40398072)) (q (w 0x1be037801680db 0x5a3b2c819002d 0x20a400b476f907a 0x1df640e80168eef) (w 0x5a3c9c845002d 0x20c400b47979042 0x1ebe42480168f47 0x5a3dbc859002d))) (q (q (w 0x210400b47c790a2 0x1f3e42a80168f93 0x5a40cc825002d 0x20d400b481d905a) (w 0x209641c80169043 0x1e200bc84d002d 0x3403c400b8016 0x3e0078078801b)) (q (w 0x6a03cc7e500f1 0xfa00dc07b0056 0x82c548402b8046 0x1ee0138acc807f) (w 0x1d92019c0230065 0x1fa403c47658fd2 0x1f961918a2680f3 0x1dda3b7c7ff0edd))))))))) (q (q (q (q (q (q (q (q (w 0x1fac3be47778fea 0x1e4e40287928efb 0x1e8a3cbc7ef0f2d 0x20243d747a38ff2) (w 0x1ede40b87b68f5f 0x1f223e3c80f0f8d 0x204c3e747c99002 0x1ffe3f988188f9f)) (q (w 0x2082409c7f71039 0x1ff441248198ff6 0x5e4058016903b 0x1c6a395c4c30e55) (w 0x1d9c1a8471b848e 0xa3c0c982710ecf 0x7b40c1428f8632 0x208620383928307))) (q (q (w 0x6123c5c2950f15 0x2096133826503f2 0x9aa0c1c1610305 0x1f22414c027004a) (w 0x2072416c76f0a4a 0x2382418c7c90992 0x5a41ac6b10d66 0x92a41cc5c90b96)) (q (w 0xaa41ec005000e 0x8f40c2402b8102 0x342420c26504d6 0xe8c1f54845827e) (w 0x21361d383ea9093 0x214635986ad11dd 0x2156038806d0b31 0x99a42cc23d0d0d)))) (q (q (q (w 0x1662513c027004a 0x18844ae4a9180e6 0x1abc49e4acd8c46 0x11041ed4af18d62) (w 0x2c1e21b80869607 0x2c2601c80350971 0x2c2e220843d0725 0x2c4635986af11cd)) (q (w 0x2c4e10b821b02dd 0x42a58ac5fd114d 0x1abc3d74b178276 0x2c6e2f1892c9633) (w 0x112622684490e69 0xe36584838d0971 0x10de21b844107e1 0x11062c88593001d))) (q (q (w 0x254449b85631289 0x15942b58928963b 0x24e42b9892a963f 0x238258ecb1d163e) (w 0x1e2a58fc6b90d6e 0xa34447478b85ce 0xa644544b21911a 0x22b2454cb210526)) (q (w 0x2232590c8930532 0x2236590829b052e 0x22ca590cb1512d9 0x255a591c8b50ac6) (w 0xe7c2404b258bce 0xc3bc4b278a5a 0xe018842f077e 0x26ba217c2c10d4d))))) (q (q (q (q (w 0x2ca636886d50616 0x2cae35c86bf1289 0xa3a596c4fb0d45 0x17f444e428f8442) (w 0x2c006876e965f 0x23a2438c871001e 0x27e43694b318bf2 0x13bc3514b33935e)) (q (w 0x1a2c279842e966b 0x13cc15786a6966f 0x2cee2f3895a9673 0x2cf626084c71205) (w 0x2cf448d84c31211 0x128c3cd85aa967b 0x298653087b8967f 0x93a5a0ca550901))) (q (q (w 0x32413f417582ea 0x2d1611083509687 0x168a14cc2990d31 0x148e2918b478896) (w 0x1d6a5a4c4db0925 0x1cd25a5c46909b6 0x10ba5a6c8751086 0x148455b442f89ce)) (q (w 0x2d1e2968b46956f 0x2d3e298852d0e3d 0x1b4a5a8c43d04b1 0x15145994b53935e) (w 0x145a599cb290a86 0x297636a86d114ba 0x2d56007800b006d 0x9425abc13506e9)))) (q (q (q (w 0xb041b84b598146 0xe74050848496b7 0x2d7e267869896bb 0x27f21cbc3970901) (w 0xe5c3908b618142 0x1cfc4cb8733169e 0x1a643dd89f307fe 0xf545aa4b63899e)) (q (w 0xf3425c4b658356 0x17d44504b6789ca 0x2dae2fd889496d3 0x1eda5b6c0c916cd) (w 0x25a25b7c243048a 0x17bc2414b718bf2 0x2dce35c8b148bdf 0x25b43448b2d1515))) (q (q (w 0x2a2e35c88a716e6 0x77a56fc2c115bd 0x1ae44b74b7382ce 0x15ac2534a8b9516) (w 0x2dde1e684bc96eb 0x213a5bcc0a10905 0x22c2534b7b8bfa 0x2df62fe88808117)) (q (w 0x2ce25bfc0c901e5 0x28243f84b398d16 0x282600687c68fe3 0x265a5c0c00d0ef9) (w 0x3da5c1c12d0ad2 0x14bc5724b85823e 0x3c006879695cb 0x2a2a42fc85f0016)))))) (q (q (q (q (q (w 0x265a545c2c710a2 0x17c44ac4b87969e 0x169c20985a48be3 0x524032874e8b4f) (w 0x52609d851a80cb 0x168a3a7c5cb0d0d 0x52428a444d889a 0x2e2621d840a8293)) (q (w 0xe2a5c5c43508c9 0x269a5c6c4f30d16 0xabc58749a789c6 0x1a2c27986a8971f) (w 0x11225c9c2c11723 0x2654128407f80fe 0x26563e6875c8893 0x1a3c235853f092d))) (q (q (w 0x2e5e26d8496972b 0x124a044c0890179 0x16925ccc46909ae 0x2c82088c1470222) (w 0x1bf45b84b9b8d72 0x2a2c4b78b9b114e 0xb1c4284a8b8d72 0x105c1d44a8b9516)) (q (w 0x2e6e2498b718706 0x1aa25cec5e11171 0x17f44b24b9f81aa 0x2e8e1738b449743) (w 0x118a5d2c5f91741 0x149c2404ba78802 0xc401684a88a4f 0x2eae2a486d49753)))) (q (q (q (w 0x27825d6c67d0969 0x153c5948b530612 0x2da445143099652 0xb043554b29974a) (w 0x1bfc3514ba58e1a 0x2ec627c8baf8d12 0x129a5d9cae10d31 0xa424e4bb5898a)) (q (w 0x55407b4bb7804a 0x3400780349773 0x2ef601e83ee9777 0x2efe0d382ad038d) (w 0x9d25e0c3b30951 0x265a5e1c2730412 0x1eba096c431025a 0x4b25e2c5c50b8e))) (q (q (w 0x26ea096c0310e3e 0x106402d49bb82e6 0x19f428b851d024a 0x3400587c8978f) (w 0x734471487390e6 0x238a5e5c6b31793 0xb6a5e6c1cd0d7e 0x5740e74bcf8672)) (q (w 0x17844ad415d840e 0xb740f782e2839f 0x2f460f882e0840f 0x256c5e9c5e7114d) (w 0x2f5e22f85c097ab 0xfc25ecc38107b5 0x3fc28d4bdb88be 0x16c21286d097bb))))) (q (q (q (q (w 0x2f7e17f830113d6 0x2f86186830f00b5 0xeee1dd83bd1331 0xbbe31382ef0d85) (w 0xd0c09e813301d9 0x55a313c6e7043a 0x21140768999826a 0x144e7862709ce)) (q (w 0x1ba435380250046 0x273e09986e68c4f 0x92a5f1c67f15a5 0x1c002830705ee) (w 0x2f9e09c834297cb 0x95e41e825717c5 0x2f8e1618a870ef9 0x2fa607780ed09f6))) (q (q (w 0x8c0048007000a 0x21144cc8beb804a 0x2f9412b82c90dce 0x1ba436a804f000a) (w 0x279c1884bed8cfe 0x1b545f682390482 0x19fc028804f0dd2 0x2fb621e851a93cf)) (q (w 0x205c12086b90fe9 0x266428b4bef93ce 0x2fc63428157025e 0x211406881370a2d) (w 0x2fc45f58bf38d0a 0x1c00286b70ede 0x205c5f7804f0012 0x2f9436a49e793ce)))) (q (q (q (w 0x19fc5f789e70e02 0x2f9615a882893cf 0xdc40a5821100f1 0x211422282c101da) (w 0x1ab440b83290dce 0x1c0028be50496 0x2fbe33f80250046 0x1e42ca865b0ba5)) (q (w 0x211422280ed0296 0x2402980050dce 0xb0434280250046 0xb4416486ad102e) (w 0x1f3c5f7824d0496 0x14003800913ce 0xb2450a87ee8593 0x1ab440b42c98cfe))) (q (q (w 0x279c3e782c90dea 0xb2600280070012 0x3ba2e9c623002d 0x2fc45f980ed0d42) (w 0x9401186b10ede 0x279c3e782c9009e 0x285600280070012 0x2faa5f7c2210ef9)) (q (w 0x1a8c06ec0dd01d6 0xe7c1cc89bc81d7 0x5cc5f5c0a3137b 0x2fc62408b7902f2) (w 0x8ec15d83131051 0xc4e33f8051009e 0xe7412789f70901 0x13ec3be87f902ee))))))) (q (q (q (q (q (q (w 0x1435286a30586 0xbb433f8009000e 0x285418987970512 0x13043f982c90fee) (w 0x1f3c400852f0ffa 0x14003800913ce 0x19fc34281710ff6 0x90435987f48593)) (q (w 0x144f387cf0592 0x1472164c009000e 0xc4e20580790272 0x190c37386510c9e) (w 0x20a6342800900a6 0x194c32e865f0625 0x15842b588170dce 0xc4e342800900a6))) (q (q (w 0x218a4f3c5e50f25 0x1a142af89f789e6 0x13c02986c10cfe 0x1bd43734a158592) (w 0x1bc44144bf38652 0x2fd62fb80169053 0xcbc41e825717c9 0x147241ec67f0652)) (q (w 0x4e436986650c16 0x19fc1a1825700ea 0x20f410e88290d0a 0x147212bc6e90dce) (w 0x1e44b88829887e 0x13c02982570682 0x87434287e900a2 0x1e212bc6e90dce)))) (q (q (q (w 0x95c19e82d51052 0x1ba43738313043a 0x15ac2b188170ede 0x2400380050ac2) (w 0xfb43d142578d0a 0x3ae33f80ea8627 0x14c1f78b8b07e5 0x16aa41ec0290046)) (q (w 0x20f43fc839d1682 0x3ac37e86a1002e 0x1c00287fb0982 0x200412b851f0012) (w 0xb24342867f13ee 0x1c0048a150f9e 0x2b1a075c7fd000a 0x1e6c39249718cfe))) (q (q (w 0x19fc587479b9556 0x1e7c3c289b093ef 0x5c4fb87f90e4a 0x147c27987fb12e2) (w 0x28543e782570592 0x200400280070012 0x55a12bc0eb0ffa 0xb2607b80f30262)) (q (w 0x3ac12b86a70e02 0x1c0028a150f9e 0x13c01280230012 0x13e435140eb8cfe) (w 0x25c62f0879284af 0x3ac33f84f90d51 0x27de2fc80169363 0xb0c3be80eb0e12))))) (q (q (q (q (w 0x1c00280091362 0x3ac33f84f90d46 0x26c62fc877c81d7 0x142738be30d51) (w 0x19fc0758009000e 0x2b1e2978800942b 0xb0c5c5c5e70ef9 0x1e4c0048007000a)) (q (w 0x138c1f786a9079a 0x240038005142a 0x19fc07580290046 0x28564b8801681d7) (w 0x2dfe012802316fd 0x139c5f1c2c30d4d 0x72c106823497cb 0x1440118027038e))) (q (q (w 0x3cc063815697ef 0x13c012802301ee 0x1944327807897f3 0x2ff62f1879297f7) (w 0x1407587c70c92 0x72a5ffc009000e 0x50c0764c01845e 0x273c0ab4c03816a)) (q (w 0x4ec16f49cf9332 0x117c1f94c058282 0x8c0138c00980f 0x302635b876e9803) (w 0x2ff2605c5fb0ff1 0x17f43be4c0d8c82 0x30462fe87c6981f 0x140758c0d0f8d)))) (q (q (q (w 0x2022606c009000e 0x2ffc40b8c0d0d6a 0x2ffe18f82709013 0x9401184bf01dd) (w 0x2062606c143016a 0x1428f852f02e2 0x1eba0b8c009000e 0x30563578c138c86)) (q (w 0x5e60bc82e9049d 0x3ac60bc5f50f8d 0x1c0028809002e 0xcac14140eb8012) (w 0x197c03c432b8346 0x30662bc86e69013 0x1faa167c2cf03bd 0x64411a8c1b838a))) (q (q (w 0x14401180270402 0x139425b4c1d831a 0x10442098480983f 0x104e26284828823) (w 0xc4a610c5e1002d 0x2400380050bd6 0x1f1a189c0290046 0x18541714c2396be)) (q (w 0x309e0828516984b 0x30960828c250a39 0x1f1c614c5f5002d 0x30b605c84a69857) (w 0xefa617caab0f25 0x11ac40c4c318eea 0x1c002852f02e2 0x8c5dc41718012)))))) (q (q (q (q (q (w 0x13e45d24bb9804a 0x2edc33e8494974b 0x30d61588c0e9867 0x2ee261bc4f71815) (w 0x131434c4bb98582 0xaf46008c289873 0x30ee0048007000a 0x14fc61ec46b0935)) (q (w 0x30fe3478029004a 0x310634c8ae10951 0x1c0028c3b181d 0x1c2c3554c3b8012) (w 0x13ec5dc883d1887 0x30045fa483d8582 0x20f43fc85ff0fd6 0x2461d880f0582))) (q (q (w 0x156a5dcc007000a 0x14c24c8bb708d6 0x156e0278029004a 0xb8a096c2e90259) (w 0x2ede58b8079042e 0x1b9c2c485910b26 0xc7c3bb88170dd2 0x1c00283170632)) (q (w 0x1fcc075804f0012 0x20b261dcbb90fee 0x24003800502e2 0xc5416e41719002) (w 0x31162f48016905b 0x30ca5e0cbc10e39 0x301a619c029004a 0x202c3d180290046)))) (q (q (q (w 0x142fa85fb180f 0x143e38009000e 0x1dda623c009000e 0x4f418c8c4985ba) (w 0x2d4068813704e6 0x3ac0048007000a 0x127c5dc87f70512 0x19640f04c4b8fe6)) (q (w 0x2af2626c21700f2 0x3ba55ec2890632 0x28d41a94c4f8286 0x6e460d4a358d32) (w 0x87c0c68023004e 0x9bc0ad8bc08373 0x2d625e0c7e30032 0x2e41394b5985d6))) (q (q (w 0x311a05cc289063a 0x1c00287c7186e 0x4f43734c478012 0x314607780d1108a) (w 0x1f3a629cbb1188d 0x146298c558d5a 0x1e2629c009000e 0x1b9c32c865b067a)) (q (w 0x1ddc3d7876f0af2 0x1f3c35986af0d62 0x1bcc0048007000a 0x315e6238c53102e) (w 0xb8a518c6f31461 0x1ebc3bb81db0676 0x1dbc62cc6bb0d7e 0x16142bc8b1700f2))))) (q (q (q (q (w 0x2400380050b06 0x2eda62dc0eb009e 0x1ddc2c185850af2 0x1418b83190dce) (w 0x3ac0278009000e 0x2ede5dc87f70fe6 0x314c40b8a3118ad 0xd1a518cc4709f2)) (q (w 0x6e41ab4c47843a 0x1ddc62682da98a7 0x1c00283170632 0x1fcc07580510012) (w 0x2022626cbb90fee 0x2d1400b48098cba 0x1ebc2cd86430ed6 0xb0c3be86af04e6))) (q (q (w 0xa240048007000a 0x2ee43fb82ed0fe6 0x16842e886c2968b 0x1f14127835314de) (w 0x1b143e687550ed6 0x1f1c139875d0b36 0x2fe407780b5168a 0x8c0048007000a)) (q (w 0x20043f98289004a 0x2ee43fb82ed1462 0xe6c38f87468b43 0x7a40a28481017a) (w 0x93c5ac827306a6 0x1d544dc872d0d86 0x1f145b089f30f9a 0x29bc29787bb0f72)))) (q (q (q (w 0x136c3e387f90ff6 0x168425f84e709ca 0x1f3c18a82ed189a 0x240038019000a) (w 0xa2412687e700a2 0x127c40087f30fee 0x2ee4518804f02ae 0x26e40dc827083d3)) (q (w 0x1f1c2d0c6990f72 0x2d460680ef09ce 0x8c0048007000a 0xa241a98351004a) (w 0x17465dc87f70fe6 0x2fe400b82c317dd 0x1c00284e70c0e 0x218a303c7f70012))) (q (q (w 0x2064431c4690d1e 0x1f1c34c84bf099e 0x1dac3e283510c0e 0x1c002859b0d8a) (w 0x181e40087f70012 0x1a643e2872d0ba1 0x3bc25f84e70f8e 0x143038273016a)) (q (w 0x940118009000e 0x1fcc5dc87f70512 0x1bac61446079462 0xc5c61d86e70f8e) (w 0x2400380050c0e 0x2ee4518804f02ae 0x10c41e04b4583d2 0x6c38e83e3032e)))))))) (q (q (q (q (q (q (q (w 0x112c5a3839b072e 0x2d3c38f87310ea6 0x6405e87470e92 0x2d7400dc7e70fc6) (w 0x139416287f9036a 0x2d40a280ef01da 0x1cb4139827106ae 0x27cc3bd89b90f42)) (q (w 0x1f043dc87c30f8a 0x8c26786990f76 0x1fdc144824d004a 0x28c440087f31772) (w 0x218a1cbc697093e 0x16841cb43c189b6 0x20043f98289099e 0xba41e087fb1462))) (q (q (w 0xf8e5dc87f705d6 0x1b544c887bf0aad 0x139c34486e90dce 0xb9462683e3101e) (w 0x55c3f48053168a 0xf045dc8a31009e 0x17a43e341e983d2 0x112e0ed82e287c7)) (q (w 0x13c58b80eb18b1 0x16243b7859100f2 0x14004800703d2 0x1686374831483d3) (w 0x2fec405471d85ba 0x170c2f387928e63 0x1d4e1748b4e8e93 0xd5c1748205170d)))) (q (q (q (w 0x15c42cf856f06a6 0x1f5c4dc872d0dbe 0x1f1c34c87b90f8a 0x1f8c00c84bf09ce) (w 0x28c440082890fce 0x1fcc0f48817063e 0x1c0048bb90fee 0x1d243be456f800a)) (q (w 0x1c00282c30d0e 0x1f1461180eb0012 0x3bc05a82730d8a 0x94011856f17f2) (w 0x200402781570512 0x1fdc3f9831f1462 0x11c435a87af1772 0x7a440b86b70ede))) (q (q (w 0x15be0028009000e 0x6d42d285710035 0x1394162834f0ff2 0xba407780ed072e) (w 0x9cc13885d1016a 0x1dec4dc87a10e5a 0x1ee43e187c513e6 0x1a6405187bb0f82)) (q (w 0x1f1c2678b6113fa 0x8c0048007000a 0x127c144824d004a 0x28c4400804f02ae) (w 0x1fcc0f48817063e 0xd3e2b78bb90fee 0xb0c1cbcb8b0f25 0x139c3438bf90b86))))) (q (q (q (q (w 0x1dbc3d78471069e 0x1c00286b70d6a 0x205c51880eb0012 0x31521a7cbb903d2) (w 0x2400380050d12 0x302a2b7c1e9102e 0x9cc05a80ef09ca 0x133c34c87b91372)) (q (w 0x141a7856f0f8e 0x940118009000e 0x200402781570512 0x7a440b831f1462) (w 0xd3e5dc87f70fe6 0xd3c40c83c118a9 0x1c00281e9102e 0x266425b41e98012))) (q (q (w 0x8c26d846901de 0x30221a7c04f004a 0x3bc4cc84b708e2 0x1c0278023004a) (w 0x7a406380050012 0x31221e0cbb91462 0x141a98abd05ca 0xa240758009000e)) (q (w 0x15be5dc87f70fe6 0x1ba400b83e30f25 0x78418a86430ca6 0x1c00282e305ba) (w 0x3ac028804f0012 0x1f3c3748c2287c7 0x1ef41f187f50d66 0x1fcc144824d0ed6)))) (q (q (q (w 0x1c09780730fee 0x1fec40080050012 0xf0440b86e7069e 0x13c5dc8a311332) (w 0x8c01280ef0266 0x1dda3a4c1e9018e 0x1b9c3a48abd07c6 0x4cc09783c1102e)) (q (w 0x1407781431332 0x940118009000e 0x1fdc3f9824d009e 0x28c40f480c700e6) (w 0xf6418943c19772 0x1bac32980170f26 0x1d402984e508c2 0x2400380050782))) (q (q (w 0x1742189ca3103d2 0x26e42b782730286 0x1a643e2872d0f72 0xf0427387c7097e) (w 0xa240048007000a 0x1d265dc87f70fe6 0x205c2c983130dcd 0xb9418a8749063e)) (q (w 0x1c17182dd03c2 0x1fcc0758051009e 0x1cc1268bb90fee 0xba400d431383d2) (w 0x145c28f8b610ba2 0x1adc0da876f08e2 0x9c440b80ed058a 0x50419e813304e6)))))) (q (q (q (q (q (w 0x940118313062e 0x1fe4094849f049a 0x1f043bd89f309ca 0x1f0c3d087b91372) (w 0x1d545ac87c50e5a 0x12fc40086990f76 0x141e084e70f8e 0xd3c3fd8009000e)) (q (w 0xa2451881e9018e 0x6e5dc87f70fe6 0x6c0828ab70edd 0x1eec4f984e50ff2) (w 0xd3c3fd82890d32 0x28c440081e9018e 0x1f1c25f8bb90fee 0x1c00283c109ce))) (q (q (w 0x1f3a00dc7f30012 0x1acc40b81430c0e 0xc6417386b9157a 0x1f14396801b0fea) (w 0x12fc27387c70d32 0x2400380050782 0x2ee43fb87f30512 0x87c0db8c1a8037)) (q (w 0x1cb4011802706a2 0x26e4138818d0f8a 0x1d5412783190f72 0x1fcc14482e70f76) (w 0x1df20dbcbb90fee 0x189c16181e98bfe 0x1435987cf0d12 0xb1c0278009000e)))) (q (q (q (w 0x29c440784fb0ff2 0x1fdc5188801036e 0x6de00d87fd1772 0x50c4dc8c4b01dd) (w 0x8c34c8a350f72 0x6c3fe8289004a 0x1fdc17387f30632 0x14402782c70622)) (q (w 0x203a189cbb9049a 0x1ff4260831300d6 0x6c0db8a311002 0x1ac35987ce80d7) (w 0x1ae0048007000a 0x156c37489cf18a1 0x9401180050d16 0x6c5188bb9009e))) (q (q (w 0x1f1c2648312836f 0x1ff45188801036e 0x1c03588190036 0xd42189c0050012) (w 0x26e439682710372 0x6e634c87b90f8a 0xc4c25f84f30f8e 0xc64173806b1032)) (q (w 0xa240048007000a 0x1ae3f98bb90fee 0x28c440084c90371 0x1fcc5dc87f70512) (w 0x1c820dcc01b0ffa 0xed41d98997032a 0x148c251871f008e 0x1f3c61f876f0ac6))))) (q (q (q (q (w 0x140dc82ed05d2 0x1f8c00480070032 0x1f0c3d08a5b0fce 0x9cc05b82710172) (w 0x132434c87b91372 0x1fdc1448a311002 0x6c3fe87f31772 0xbac0a38a348373)) (q (w 0x4bc2b743138992 0x50c0ab8133069f 0xa2418981b88767 0x143e38bb90fee) (w 0x28c44008009000e 0x6e63f9801b0ffa 0xc542b18c3f0edd 0x1f1c2788c0a8627))) (q (q (w 0xed60048007000a 0x120a046c0a10119 0x1f9c00c82510ea6 0x79c12743c18992) (w 0x167c5a782e903cf 0xefa291c7e70032 0x148c240837d1336 0x1cfc07c8775011a)) (q (w 0x158c5c185690e9a 0x6413a84a70952 0x296c4f987e70fc6 0x26e405c87c50e5a) (w 0x1eec3aa8b590f72 0x28c440084c90d32 0x1fcc144801b0ffa 0xb8a046cbb90fee)))) (q (q (q (w 0x197c329810503c2 0x1dbc2ec88051012 0x1c00285630942 0x1cf407580510012) (w 0xc5c26486990f82 0x192432e846481f3 0xa4011805307da 0x3e425183b117fa)) (q (w 0x1ac3bb808d04de 0x1a643fd87b914b6 0x1c00287c70992 0xa243fe88010012) (w 0xf745dc87f70fe6 0x6c51883b509fa 0x93c0f283508053 0x1d440cd41e585d2))) (q (q (w 0x15a425183bb0772 0x1f9c3f1801916c6 0x132434c87b914b6 0x8d419d82da8337) (w 0xb940e28649007e 0x56c0cb824f100a 0x2dc0c681e50336 0x9c014827304e2)) (q (w 0x1ddc07580510046 0x2e43e2872d00d6 0x1fec5ac87b91372 0x1a643dd8755076a) (w 0x1c00287c70992 0x1ff451888010012 0x1fdc3f982890036 0x2012014c7eb1772))))))) (q (q (q (q (q (w 0x9c40cc8c1d0c92 0x1ee44dc80290636 0x2ee43fb82890d32 0x1c00287c70992) (w 0x1fcc3fe88010012 0x5d2014c01b1462 0x300c5da403f85d2 0x9401185691392)) (q (w 0x3e42d141758992 0x63c208827104ea 0x265c5b18b4f0e3e 0x1ddc3f387e30032) (w 0x14004800700d6 0x2e43e187a113e6 0xfc5ac87b91372 0x132434c87bb0eaa))) (q (q (w 0x6c3fe8a311002 0x2ee43fb87f30512 0xc6c0c88270807f 0x6d41628175007e) (w 0x9341da87fb0052 0x1e843dc8a5b1372 0x1fdc14486990f86 0x143e384c91772)) (q (w 0x28c44008009000e 0xa63f9801b0ffa 0x2f0c1ab80b5189d 0x94011831b040a) (w 0x1fcc5dc87f70512 0x2d41d980ee807f 0x13c012802304e6 0x28c45dc87f70512)))) (q (q (q (w 0x79c5a741758fe6 0x169416e899705ca 0x50c0ab812f1392 0x2d413780ef01f2) (w 0x13c01280230032 0x1d5407587e70fc6 0x1f0c3d08a5b0f76 0x5d418b803f0172)) (q (w 0x26e43e2872d0052 0x132414486990f72 0x28c440087c70fe6 0x1ac3bb8bb90fee) (w 0x1ff40028009000e 0x4b412740f98036 0x2842408bc10736 0x2345c183c10a46))) (q (q (w 0x3e413a84a70952 0x1f9c3f1801916b2 0x296c3dd875513e6 0x1cb40148175007e) (w 0x1a643dc89b90f8a 0x6c3fe84c90512 0x28c440087c70fe6 0x1c0358bb90fee)) (q (w 0x1b9a00cc0050012 0x211462583150d96 0xc5c1268051009e 0x26e43e2872d02ea) (w 0x132414486990f72 0x1f1c3f9801b0ffa 0x2ee43fb8a311002 0x1c00c88191866))))) (q (q (w 0xfe01480050012 0x4bc2d2831305b9 0xfc077814302ae 0x6440c8c330a3e) (w 0x1cb40148175062e 0x1f0c3e289b90f42 0x1f1c26486990f72 0x14402780250046)) (w 0x1fdc144824d01d6 0x1ff451888011772 0x1ac3bb87f30036 0x660028009000e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,252562438029986288850331385860),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,1148554256636223541),(13,118209714888757),(21,13423149193),(25,106663500726409),(26,873787398286360708),(27,873790147803627652),(28,896322989347455108),(29,127006881947811),(35,14610163604140780027908),(50,193137990638882247014594248710),(52,16711917713),(53,1148517969463566389),(54,873787398823231620),(55,873794545850138756),(56,932351786366419076),(60,113261375897733),(61,12080996517),(63,2292152470062705267505270049783812),(67,1080987069898670280),(68,1252047977422446613),(69,12617996333166656446483),(73,9408681751339450286230),(75,16912621695),(77,837767947586076827),(89,954862087519248530),(92,11437373174605322559519),(93,1252030385236402194),(94,1252047977422446610),(104,963870386419851410),(110,136903761797253),(117,1466501),(136,106389051217824414873919509),(164,990912328639266975),(171,1008911880453079196),(174,1342104577746755623),(184,1099001463307214941),(186,96725503523373617894637621),(188,1387144423116546093),(193,98967523492005),(194,94569275629730),(195,98967322140834),(196,98967590576290),(197,98967590600869),(215,819750800968704162),(216,1035923583082487970),(217,1035927981531652258),(219,77078208451875946959511605),(220,74961259948810663704903733),(230,15033917536),(231,139653412798577),(242,96725429056287803458363437),(244,873790697559441481),(258,1396146674501820463),(259,855786745484386458),(280,864788446912544936),(281,1080961229026328744),(282,1080969475564880044),(283,1080969475564880040),(298,9335137999112042094736),(299,140754200461537),(300,128656686538949),(302,9445854496199609327765),(327,34155954726159423440871465),(332,1693419986250801193),(334,77378373745326066475860128),(335,1040432131384615062),(339,106115154460831),(356,67707815756651370304929928),(359,6973675499864565571746),(364,71335294326897291684176051),(375,1711436584052072493),(388,633901773675274903634356338820),(400,11275477105),(405,7121271975400382472342),(423,6490841545395528340370406439821344),(428,12987512183940916641824),(436,954869236425367636),(453,136905573990583),(454,562090067762867631467000905860),(455,70730351792736862132076698),(459,1035934578198724754),(468,112163609419970),(469,116561655931074),(470,116561924366530),(471,116561924391109),(477,17115575191167699038926681480905146372),(479,12027736546106405347394),(491,963883583378350274),(492,1035941177416278210),(493,1035945575865442498),(497,5213210675593964789416950192357509),(506,8191345281054270775475),(509,8744747603266966757530),(511,14351918195407746891782),(521,12544330956260780974100),(535,1153058410180829377),(539,1004421478052601992),(544,9408843898519362584720),(548,1715904447135522836),(549,8670825501388973662362),(550,106389641527148872808988749),(552,12396716465226540220488),(560,1008921229322191048),(561,1080978823360118984),(562,1080987069898670284),(563,121510263562434),(573,28413151358217949832331284),(622,77380144799411771564171424),(629,9150512897751291920504),(641,7969961814929762943112),(659,12544195846072802320452),(685,9298258014618491986053),(695,792339055834383541115814322208),(715,70730351788226115544768659),(717,3449143),(720,636378258401029237659779039388),(723,12986944728738331992096),(725,106389641527148872808980553),(726,17113948281),(728,1121517267924459668),(745,8855310942778535420013),(749,11275477095),(759,27808540860932401333182484),(760,1135033558257049641),(779,71032767724088456044175514),(783,136905305424057),(795,138554573168874),(796,126458065264724),(798,71637488901824698408632452),(866,3547447),(908,14351864145614343290884),(909,626468692609228506460562153626),(910,349852647387885802349025751602585167691930),(911,14499483139698522718212),(912,14647012050793696116740),(913,14794631044877875544068),(914,106389641527148872808964169),(915,1040453574143418569),(916,140754200461505),(917,3800452668132514504777),(918,3547457),(919,1121530462063894712),(920,140198336831600),(921,14315015698961427202052),(922,1582216129875072045039775274549252),(923,3514711),(924,3416411),(925,7084401006900703273116),(926,3481959),(928,3186967),(929,3186987),(930,3219787),(933,3350807),(935,1099007515788984483),(938,3416373),(939,3449141),(940,9187518984687166308515),(941,999917878962176183),(943,140754200461481),(945,140754468937897),(946,106663500726417),(947,11474167581912007639088),(948,2629941),(950,36573252940546272940818452),(951,981891382267494490),(952,3187015),(955,873800593164091450),(958,873790697559441448),(961,1153061707239055519),(962,3449173),(963,9187302805307043135638),(964,999917878962200774),(965,1387144423317872681),(967,3449175),(969,1035934577795940454),(971,873797294629208116),(973,2292167330180651074162833566113865),(976,3514721),(977,900826588974825544),(978,3416421),(979,1121523313090568337),(980,1531277205794627657),(981,1153060609204003019),(982,3416427),(983,1053948976305422442),(986,6789226075724801400982),(987,1144020968852832382),(990,3449209),(991,999919528296767686),(995,1116999371088609400),(996,1008912980031717472),(998,3416445),(999,1135013769598091388),(1003,3383679),(1004,1099002567986733239),(1010,1139516821147672730),(1016,819721658540924933),(1023,873798394140835894),(1028,140203235983493),(1033,873803891698974784),(1036,954869784503271508),(1038,963876983758012502),(1040,71032730817084561135534275),(1042,73751264213560905136619668),(1044,999919527894048922),(1046,5111642646526182857584522764189850),(1048,67707741978670179422249049),(1050,14631256189),(1052,1080993118420090992),(1054,136902688120965),(1056,73751411801025943231070356),(1058,1004420376862843026),(1060,65289853509024612403929224),(1062,65289853509026811628535944),(1064,17047175293),(1066,628941248031083332740756684932),(1068,1099002567986684067),(1071,927840490963058740),(1074,1148554810553671896),(1077,7969898764534040232086),(1078,927846537807249552),(1080,981897980142665818),(1081,8265069193209423577184),(1094,864790095776915513),(1108,819754099503210553),(1122,7084369445960928378933),(1146,77380587498733948458459306),(1208,1035934577795940465),(1209,1117015867253227609),(1210,1121506819476553878),(1211,136355549855864),(1212,16644964582),(1213,864790092622274615),(1214,864791196093849657),(1215,1008923977697927257),(1216,9002984002601856041141),(1217,1121500773102272678),(1218,131956428709984),(1219,990912328639307978),(1220,1040440377856123049),(1221,8523413693780588945577),(1222,972895731106496695),(1223,1040455772025462947),(1224,109414226051216),(1225,136355549806688),(1226,3121463),(1227,14462598659850004201478),(1230,1153061709252796561),(1231,1121520566123536562),(1232,68312389428000567644946627),(1233,68312389428000567846273219),(1234,9039890998249018392771),(1235,9187519002281500098761),(1236,12544222869869724082244),(1237,869299194237984922),(1238,1139540462862508220),(1239,9335119983611806351492),(1240,873790697559441521),(1241,9298082356639026282652),(1242,1148544911928443024),(1243,140204377505967),(1244,3383607),(1245,1541626553982344917482255098626052),(1246,1724175665335251888982071854546948),(1247,923343489412317364),(1248,14130642861308592717856),(1249,7121289991998116454554),(1250,8191345281055680061587),(1251,9335047917222749143172),(1252,106398090135931332913127456),(1253,544759813722670512407171031194),(1254,8338730055519816704037),(1255,9445881506802458435740),(1256,1121530463808921816),(1257,76473302905766062459060356),(1258,131956832206944),(1259,1121530463808921815),(1260,1099007517198532786),(1261,7010609527555657932954),(1262,1711436585461579836),(1263,1121496924677259414),(1264,9335065932720770252932),(1265,1724930340235698246),(1266,169328549208069),(1267,1035934577795940425),(1268,139104932602039),(1269,9335047913924214259844),(1270,1153058410180911317),(1271,9408825884121859932310),(1272,136903694655657),(1273,3416405),(1274,1099002567986684051),(1275,1080970574069645353),(1276,9334971341736573534340),(1277,169882667384888),(1278,4464526445387645911060),(1279,8892199939422498898056),(1280,9187564022331767832712),(1281,1013431976647631002),(1282,1139547611298537656),(1283,8670969634171383210138),(1284,614080526323379183558149144696),(1285,4464508415594027458596),(1286,8080642293666678038678),(1287,1148541614467752086),(1288,869299193969549462),(1289,1153058410180829385),(1290,1080990367426560146),(1291,17181909205),(1292,140754200232149),(1293,9335137985918170955908),(1294,1153058410180649129),(1295,1058466323385409690),(1296,1121500773102297238),(1297,869297544769233046),(1298,77380144655278989221634208),(1299,1098979476296319109),(1300,8670960626972128469146),(1301,136903493492920),(1302,855787295844245658),(1303,9371950397727291392174),(1304,1843333),(1305,1697907642959831108),(1307,73752592536779443454714057),(1308,77380587606848377061646468),(1309,1013430327178879126),(1310,1153058408301600949),(1311,855787295843999891),(1312,896321341758038160),(1313,7121298999746992873632),(1314,1148524020133961878),(1315,9335137999109827461252),(1316,16711876789),(1317,1121530462130856105),(1318,1153060607593291957),(1319,8080529691030267969683),(1320,1035941177416278213),(1321,127006882062499),(1322,2892117),(1323,72844901930781155104465056),(1324,9002880405515030405284),(1325,3383639),(1326,5192923329947372372723030622863492),(1327,139104932790456),(1328,1697908742471475270),(1329,17181909173),(1330,604183051228544081255485161618),(1331,9003069580890380656821),(1332,8191327264457946112150),(1333,6789190041979644567688),(1334,6789217066876279218312),(1335,1693419986250899511),(1336,13872496532316647596085),(1337,76473560971029160861778068),(1338,9445746397715199762592),(1339,8302007716803024961672),(1340,1153061707239137463),(1341,13423149159),(1342,15436677288),(1343,16107765928),(1344,633901773675279403935448825988),(1345,9445872510600199282845),(1346,76473561187221185234075780),(1347,13422862377),(1348,9408979022454189818044),(1349,17047027771),(1350,131957302050973),(1351,126458199416918),(1352,9371954918370892693679),(1353,9445881505703416832144),(1354,9335065933273479258269),(1355,9298154426878924521628),(1356,8523224525002375504008),(1357,8523265057399021838472),(1358,77380587593322185016606852),(1359,999920078253891738),(1360,14228742341),(1361,1040435979809480854),(1362,8523251547150365376681),(1363,76170591772478738653487284),(1364,8523251548799699968169),(1365,12618036868861905264713),(1366,1099002568590942386),(1367,8670825501939333480611),(1368,136903761469553),(1369,106389051208818866430599248),(1370,972891882211819689),(1372,140754200109225),(1373,206720602153048),(1375,15436226681),(1376,16644186153),(1377,855787295844130979),(1378,7416419872882147115156),(1379,1008879442443608149),(1380,1121496923871936657),(1381,579423041849166354041907200154),(1382,131957099831405),(1383,16644186225),(1384,116560313409685),(1385,1148557009912496312),(1386,140754200109240),(1387,9445872510600535040188),(1388,1139547610761666747),(1389,8670825501939333480623),(1390,140754199945385),(1391,140754200223937),(1392,3088727),(1393,77379480572492335677833375),(1394,981901275388715101),(1395,1153061707440644286),(1396,1153060608666992821),(1397,8670825501939333480621),(1398,8228103644170304241823),(1399,1153054011597381808),(1400,15705260157),(1401,140754200305848),(1402,905324691983769766),(1403,71637525772793750729613466),(1404,8633891473697612832933),(1405,9445602264933595480233),(1406,9445602263833815416989),(1407,77378373754336014710841499),(1408,131955623403604),(1409,1035950524204638402),(1410,131956832108628),(1411,1080987070838218952),(1412,65289927305004255789858948),(1413,8338932739496235008195),(1414,7969898764534040232084),(1415,136905573867704),(1416,15704998013),(1417,1017911384065999011),(1418,139649252049017),(1420,1053948976305422461),(1421,126458199482454),(1422,1144037465285902431),(1423,14631256191),(1424,139654621102206),(1425,8043744285420178628660),(1426,136354877866025),(1427,1531277205526192205),(1428,16644964520),(1429,17047437371),(1430,140754200461513),(1431,126455112474726),(1432,131953878057001),(1433,633901773675274900335821455492),(1434,1153058410180813001),(1435,140754200207553),(1436,140754200207543),(1437,139653412798505),(1438,1008922878186037335),(1439,279803768798023862292153180230),(1440,1589821251902939204),(1441,968378385838825650),(1444,9003002018100078592196),(1445,122060220833975),(1446,4665206772184756009858194104090628),(1448,128657827389637),(1449,633901773675274883290908196996),(1450,62266099929281262238433412),(1451,77379480572492335946268831),(1453,9445854468162129985712),(1455,1693419986855043128),(1456,36573400640615595303673875),(1458,4685768992811240399326955795775620),(1459,1040449725517078678),(1460,131952670613544),(1461,109962438058024),(1462,1040449725517078711),(1463,1144020970262388862),(1464,13624737989),(1465,837765199746654375),(1466,12618144956902229598230),(1467,8523395679382683590806),(1468,12544200349672429494291),(1469,16643334151),(1470,16643334161),(1471,972895729361543301),(1472,510089935508051612032952303656),(1474,8154433759264740901000),(1476,1053954476615459010),(1478,16711852215),(1479,136905573867703),(1480,16711852216),(1481,16711852225),(1482,1139531116745236628),(1483,9003002018100078592148),(1484,9003002018100078518468),(1485,73752592536779443454697672),(1486,126455917715508),(1487,1121530462130593941),(1488,136355548889129),(1489,792315779695403474408115183657),(1490,16711950529),(1491,72544220132995625156960456),(1492,188022394642439),(1493,9445872510600534991036),(1494,1103503968993730758),(1495,139104932864216),(1496,16980582625),(1497,188574365057080),(1498,12618117933655130808342),(1499,9445881507351542931519),(1500,1581189),(1501,62266099888742817472839812),(1502,972888033719779497),(1503,9187518980837935972488),(1505,1396146674501804054),(1506,1053969321632612458),(1507,606657722713350125802459627652),(1508,15033172026),(1509,15033409632),(1510,15033172059),(1511,9408686257138436554922),(1512,8744603470484557111450),(1513,139649252048999),(1514,139653413142654),(1515,77380144799410672119652512),(1516,1035945575865442501),(1517,8892344072204908544136),(1518,8117553796212875288733),(1519,5192923329947040227730418203492484),(1520,9334971339537013407876),(1521,1153058410180837545),(1522,1153058410180829353),(1523,7084410014100092207259),(1524,5050800361011907991226912827572357),(1525,14124447072712326717601454937149063172),(1526,8228238769203099328666),(1528,56494056020445599095506059006612389892),(1529,1148554809076883643),(1530,1080970574069645385),(1531,1080969476034601093),(1535,11437553318590484504614),(1536,1085473625417785477),(1538,1004406083547381919),(1539,557138306830746677692255305800),(1541,13422862457),(1543,873790697559441529),(1544,1116999371088609321),(1545,9408924951765568340074),(1546,9408924951765568340093),(1547,1116999371088609393),(1548,1153061707440677054),(1551,999917328870744214),(1552,1080970574069645415),(1554,581898921927737105794471444639),(1555,8191345281055680061599),(1556,1080970574069645433),(1557,1117024662003662994),(1558,12617996333166656675871),(1559,6937153595505822213883038953824329),(1560,14647174204573161676866),(1561,120960776315013),(1562,58640023527787414598860921),(1563,123709621837945),(1564,1693419986183954488),(1566,9003002020299101733012),(1567,139102919499909),(1568,4464508430438373982230),(1569,1121528812863496376),(1570,8855310942778535387239),(1571,1144019871287656606),(1573,93698687815643630066655285),(1575,972859992817336353),(1577,96718972695862005115183136),(1581,140202833862789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc097871d139d 0x3ac028804f02ae 0x312c2d086e68053 0x13c0688845027a) (w 0x1ff41268bb900a2 0xfe00c80050036 0xb8c368860d03c1 0x1cc2c7813b0aae)) (q (w 0x144027800700a6 0xfc5f4405381d6 0x6401480250046 0x24003806b0eee) (w 0x2ee41268a31000a 0x20242b08c2e807f 0x13ec35087f90dce 0x34407780ed097e))) (q (q (w 0x6c3fe80250046 0x1ac3bb80190052 0x28c40028009000e 0x1d8439b8bb9049a) (w 0x4ec416403f807e 0x1a7c35086e700a6 0x14e0758051009e 0x211409b83e30dcd)) (q (w 0x1ddc00d8bb9049a 0x14004800700d6 0x3b2046c03f00e6 0x8c04680ef00a6) (w 0x1ddc00c8029004a 0x14004800700d6 0xfc5dc824d1462 0x6427981b6807f)))) (q (q (q (w 0xcf40688be880a7 0x640148053007e 0x1c002806b0eee 0x2ee401280230012) (w 0x6600d8a31049a 0x13f2014c3dd150d 0xa43f582c30372 0xc7c00d8a3107ba)) (q (w 0x1fdc3f98019102e 0x71416240299772 0x934011802709f6 0xa43fc403f9772) (w 0x83c10c8029807e 0x3441a380ef01da 0x94011800502ae 0x28c400d8019009e))) (q (q (w 0xa4076403f9772 0x8c012813d01de 0x1b7a014c03f0266 0x1f1c34c87b90fae) (w 0xa411882c300a7 0x1440048007000a 0xc7c400856b0512 0x1ff43f98019102e)) (q (w 0x2ee43fb8a310036 0x3bc25f80ed00e6 0x4cc0118025027a 0x1f1434c4029807e) (w 0x9c416186c50f8e 0x12fc014818d035e 0x4f409980ef01da 0x1c002803f00e6))))) (q (q (q (q (w 0xa2401280230012 0x1fcc00c8817063e 0x1b7a014cbb90fee 0x1ae2cd803f8fba) (w 0x1c00280dd00a5 0x1fcc18f82890012 0x205c2b58bb90fee 0x1ff451888010032)) (q (w 0x55a029c4bf0036 0x1b7a046c143069e 0xc7c40080dd8ad6 0x1ff43fb8019102e) (w 0x2ee451887f30036 0x1f84396856e81f3 0x50c0ab812f01f2 0x8c13980b501da))) (q (q (w 0xc7c144804f004a 0x14c00c88170052 0x1fcc5188bb90fee 0x1fdc3f9831f00d6) (w 0x6440b856b1772 0x6c3fe8a311002 0x2d404680ee80a7 0x30fc3fd84c1094e)) (q (w 0x1dac3e786b70ede 0x1d842cd86ad0e6e 0x8c0048007000a 0x1fcc18f804f004a) (w 0x205c2b58bb90fee 0x1ff451888010032 0x6e02980290036 0x3e43f0872d02e9)))) (q (q (q (w 0x205c18f80530036 0x2ee43fb87f30032 0x6e51d876e8033 0x2d40128023189d) (w 0x9c45dc87f718a6 0x99a014c7f304e6 0x203c029c68d0576 0x23637e86a280d7)) (q (w 0x3ac012802700a5 0x303a029c0190fde 0x140138267056e 0x3ac0128009000e) (w 0x207207cc0190fde 0x131435888010036 0x1a643e787fb099e 0x1f1c07c86910d26))) (q (q (w 0xa43b587bd00a6 0x1c0028273016a 0x643f787f30012 0x17d460388008037) (w 0x1a643fd84cf09a2 0x2400380050d26 0x17f415b87ea8053 0x643f7802904ce)) (q (w 0xa60758025004e 0x6c36287c500d6 0x1fbc0758025004e 0x1a34407401b8032) (w 0x3ac1438291144e 0x1fbc5dc87f70fe6 0x6e00d806b8032 0xc7c40b86f3176d)))))) (q (q (q (q (q (w 0x3e63f98bb90fee 0x1fdc18f8bb7102d 0x4b600d87f31772 0x1c00280f9182d) (w 0x309c03c40f98012 0x14a432c865b0ede 0x1462d89dd0a3e 0x5a03cc009000e)) (q (w 0x1c09686f701f2 0xc7c40b80050012 0x2ee43fb87f30036 0x1b9c1a6835881f3) (w 0x1fdc00b871713ba 0x243e78801062e 0x1e8460a8005000e 0x133c3dd87c30f9a))) (q (q (w 0x1f1c3fd80290a5e 0x1a4434686930f9e 0x205c03580190fde 0x2ee43fb801b063e) (w 0x1400480070fe6 0x202a096c0f91002 0x144ee86af1826 0x5d61728009000e)) (q (w 0x1ef401482bb101d 0x9c133806b0fa2 0x643f780eb004a 0x1f3c0b88175025a) (w 0x3e4096826905fa 0xc6418f8777102e 0x1c00280270036 0x1fcc07580250012)))) (q (q (q (w 0x643f78bb90fee 0x1a4417e82688037 0xa60758025004e 0x1f344ee8c3702e1) (w 0xa43e78a6f0f76 0x643f783190eee 0x1fdc3f9801b097e 0x1402987c71772)) (q (w 0x277207cc009000e 0x1fec58c8079158e 0x205c07c867d0d26 0x29bc3dd87cd063e) (w 0xc643bb80290f9e 0x6c25f80190fde 0x1f1c5dc87f70fe6 0x24003800500a6))) (q (q (w 0xc7c321881680f3 0x202c5dc87f70fe6 0xa43e78b1900f2 0x643f783190eee) (w 0x145dc87f70fe6 0x782014c009000e 0xb6c02886510c86 0x1ddc18f8817062e)) (q (w 0x1fcc5dc87f70632 0xb940028009000e 0x1f1c61480eb0052 0x24003800500a6) (w 0x140298c168053 0x205a028c009000e 0x202c35686af1826 0x9a434887cf00a2))))) (q (q (q (q (w 0x3ac012802705ca 0x1c00480190fde 0x10b42284051800a 0x303c3e340798b52) (w 0x1c002805301f3 0xadc0e5412d8012 0x1441a8821f025a 0x9c34c87c50e5a)) (q (w 0x1fbc5dc87f70046 0x6c25f806b0032 0x1402987c70052 0xd4200cc009000e) (w 0x56c127401b8406 0x6e104801a8053 0x71a028c20f0469 0x20142fe87eb034e))) (q (q (w 0x6401180270bc6 0x8c0138bbe80a7 0x1a34133406b8032 0x4b60758025004e) (w 0x2dfa0adc6891409 0x55a0b8c01909ce 0x4c42d9855b0e02 0x13cc07b80f31866)) (q (w 0x13c01280231672 0x9fa0bac68b0032 0x13c06c81570266 0x129a075c01901d6) (w 0x1bac373418f8ac6 0x14e02987c68323 0x5d40048005000e 0x66e2fb87f882eb)))) (q (q (q (w 0x13c01280230591 0x13c27d819a809f 0x1f3c2ce86fd002e 0x1400380090d5a) (w 0x1ab43e786890d4a 0x66e00380050012 0x1cc20dbc68915a5 0x26a43c287d113ba)) (q (w 0x6dc3e782ed0a5e 0x1fe4076839d018a 0x13c27d80eb0ffa 0x16740cd881702e2) (w 0x1fec3fb80250046 0x4b43cb801902ea 0x9600380050012 0x13e0128af31001))) (q (q (w 0x1c2400b8bf71361 0x1c0028009009e 0x2402980251002 0x279a012c007000a) (w 0x24003800500d6 0x14605880f03d2 0x13e3fc8009000e 0x300400b81a712e1)) (q (w 0x1c0028027038e 0x8e00c80230012 0x1c002883d1821 0x1df402780250012) (w 0x8c0048007000a 0x33c1424023804a 0x9e1ec84bc804b 0x13e1db85630945))))))) (q (q (q (q (q (q (w 0x3e2029c6730b79 0x1401182af0556 0x1600c8009000e 0x2aa2003c17304a5) (w 0x1a62004c2a50646 0x1c1c1844019897e 0x12a421884a68047 0xe7c1cc89ba80d7)) (q (w 0x3e617686c281d7 0x168a096c6ed0da1 0x1401141718ad6 0x99411d83488047) (w 0x1b5408f812306e6 0x1f1c4ef82b50e02 0xdc01a806f0bea 0x14187869100da))) (q (q (w 0xcc0e4884082eb 0x26c20cdc005006e 0xcc0cd825b0382 0x1d944d7830f0d22) (w 0x18c4037834b046a 0x1401b8629002e 0x6de15c89b08337 0x26bc0ba88130336)) (q (w 0x1431480170eca 0x6de0db80168337 0x6dc13181c90309 0xcc0ba82350336) (w 0x5c318869100de 0x1d944d7830f0c52 0x25c20bac005006e 0x18a400b81750ca6)))) (q (q (q (w 0x1f1c3148c2882eb 0x177c3c9417582ea 0xc1c51c83788337 0x6de00287050d22) (w 0x291c42081230da9 0x8b436980050d22 0x1c1418381b7045e 0x1f1a0dbc6910eca)) (q (w 0x6de0db82b5186a 0xac43e386030ef9 0x47c36a41b9856a 0xde20f3c691060e) (w 0x5c18381e70372 0x6e400b41e7836e 0xa4c4fe41b9836e 0x2c2440c87c712e6))) (q (q (w 0x55407080b1147a 0x9ac3be8685013e 0x18ec0fd81c104c6 0xcc3ff86d3084e) (w 0x79c5a981b7006e 0xde428f86910eca 0x79e00283070372 0x6e40f382390501)) (q (w 0x1b540028037006a 0x18ea0dcc691060e 0x1b4c0ba81f7084e 0x6dc3488307149a) (w 0x6dc61441758372 0x5d60ba87010f8e 0xdc01c85e90335 0x77a0cdc683000a))))) (q (q (q (q (w 0x1c0c36841b783da 0x79e08b81088373 0x3ba0f4c1ef059d 0x13c4249420389e2) (w 0xea2107c3a70413 0x17943d14253884a 0x49408c82de84b7 0xa4e00289d284df)) (q (w 0x16a167c005135d 0x144e3405b800a 0xc4e0028a848613 0x286a1a7c00513f1) (w 0x145234359800a 0xece002863c8737 0x27821dac0051539 0x144f543c1800a))) (q (q (w 0xf8e0028a3887bb 0xe21c6c0050719 0x145844039800a 0xde00280368823) (w 0xd2038c00500e1 0x140364035800a 0x10c6002885480db 0x2d52037c00500dd)) (q (w 0x145b244a1800a 0x148e0028a8089fb 0x29722adc0051665 0x145a9456f800a) (w 0x16a60028bba8b43 0x2f1a2e8c00517c1 0x145ef4607800a 0xdf61be84a2800b)))) (q (q (q (w 0x189e0a385310b49 0x2a7a31ec28904e1 0x982339c46b17da 0x19e2130c26b0cfe) (w 0x1ffa135c705045e 0x2184006800b001e 0x1a8619986e68d3f 0x16da38ec3c70bbd)) (q (w 0x1b52398c45f09d2 0xe6a187c2cf061e 0x1cfe36a86d10602 0xf041cd82ff0da5) (w 0x42a3a4c73f0a9e 0x49402d474d8226 0x13642494751884e 0x1ffa3a9c4690d16))) (q (q (w 0x16a3b2c2470492 0x186217dc2f905f6 0x14bc5f8476b83ba 0x8ec16d477593e6) (w 0xab4352477b85fa 0x1f0618582ce8f2f 0x1f8e1f88bd907e5 0x125a3f3c1a10389)) (q (w 0x3423f4c6930162 0x1fae07b80f5011e 0x2040d382ab0391 0x19c3f547ef810a) (w 0x27f2033c0830102 0x2b0c0d747f38a3e 0x1fde15f81c88feb 0x146a3fcc3870751)))))) (q (q (q (q (q (w 0x41c17047fb820e 0x16b62d6888a8ffb 0x1b42400c6ed0da9 0x101c28a48058d12) (w 0x202e23c89c49013 0x1a1a407c2a51549 0x277c1a3481788ee 0x20f60b382e2905b)) (q (w 0x2ca13bc29104ed 0x12407b80f5011e 0x21da024c0830102 0xb0c35440838fde) (w 0x211634584ef0fdf 0xea41c08b9f0971 0x1d4c23484d90b62 0x1363458069009a))) (q (q (w 0x13427982c300cd 0x2ac4033404d908a 0x27c402440678586 0x13403382c309ce) (w 0x18a4368404d959e 0x221c34486fd00cf 0x1a435a887b0d5a 0x2afa034c04d10fe)) (q (w 0x220c35a887b0c82 0x136026887f00d2 0x622034c38907b1 0x16c60e581c902be) (w 0x2040e5815f0391 0x13ec0464081810a 0x17fc2fc886910fe 0x25c026885d0d12)))) (q (q (q (w 0x136026885d1582 0x25a042c4c116e9 0x13ec4f8408d8d12 0x2b240408189012f) (w 0x179442e8869055a 0x13402588770bce 0xabc0468b0e8097 0x1e9c42e85ff10d2)) (q (w 0x2172025c04d0096 0x220c2fe85e30106 0x222a025c04d0096 0x2c32026c04b133a) (w 0x20615b84f10162 0x9f2041c0110165 0x11c44f7408d833e 0x220c02585ac8ea7))) (q (q (w 0x1e9e27884968b5b 0x211634882fd0db1 0x63a42ac1610309 0x298c2d6485d8992) (w 0x218e3b185ac90c3 0xc82434c87f0642 0x218c2ed487b8586 0x222c434864910ee)) (q (w 0x2ac42d645db8096 0x12643d804890c7 0x21fc2d6886310c2 0x16b443f88631432) (w 0x122026c5db009a 0x134378887f10c6 0x2924025888b0b5a 0x134378887f10c6))))) (q (q (q (q (w 0x126025888b0b5a 0x1bc443f88630fdd 0x1a2c025888b009a 0x21fc19085ad0092) (w 0x222c2d6804d0de2 0x1bd459b40498096 0x1360b481ae8097 0x263a190c31f0c79)) (q (w 0xadc13345ad87ae 0xce413e45db8162 0xa2412748618482 0x21a629789a890c7) (w 0x128243bc2f70da9 0x12443644a1801a 0x235434488d290db 0x2c007881290f7))) (q (q (w 0x1e4a409c049001a 0x124006800b001e 0xfbc21a83f290ff 0x221e2e18bc49107) (w 0x7a20dbc161036d 0x10ec03441e982d6 0x222e1098b7280d3 0xcaa4b8c241179d)) (q (w 0x172c3b5432b854a 0x1c6e2e5871a8ed7 0xa1c6c6810719 0x200c5a6400386fe) (w 0x19603e806486ff 0x3aa03ec0310775 0x1b6c545401f803e 0x7600e877481d7)))) (q (q (q (w 0xeee2aa80570ab1 0x155633080770cc5 0x1566024811500b5 0x22720dac1b501d5) (w 0xd414246618bf2 0x34005869f006e 0x198e02485930882 0x86c250c0490941)) (q (w 0x200e01e81ca8eeb 0x2eb44ccc13d1321 0x19f426f857f096e 0x17dc4aa499b8092) (w 0x266c573499d9216 0x10741d6499b8de6 0xf6c4d4c3ef07e2 0x26ee2f388a4935f))) (q (q (w 0x34007800b0f9d 0x17844b349c58092 0x273e2f28912938f 0x16444e9c3c91759) (w 0x279e10e866493c3 0x1a244f5c9c712b1 0x1e2c3b48ba293df 0x27e635e88ec8f17)) (q (w 0x27e2502c6bb1285 0x87432789c5067a 0x27e6344864312c2 0xab417181670361) (w 0x27142c78a049433 0x1114321865112c2 0x1a244f789f90dce 0x286e090831493f3)))))))) (q (q (q (q (q (q (q (w 0x55c08d803d01e5 0x28c60d1827c944f 0x157a51ac0c7096d 0x147428a81190846) (w 0x10542324a399542 0x107c2af4a3d8866 0x28f428e85150232 0x29260ec82da948f)) (q (w 0x271a526c0330676 0x1a244ac89f90de2 0x29762fb890a93f3 0x17944874a818bc2) (w 0x2a1e5408a8592aa 0xf241e28a4d0b51 0x2a9c0848a8707e6 0x145409b80950232))) (q (q (w 0x19fc51c8a470a3a 0x1bd434586890d1a 0x2936024867d096e 0x10d41e783ab0851) (w 0x29442144a9d93c2 0xf9c2144a51810e 0x2cc07b43e787ca 0x14a449c4ab18186)) (q (w 0x2282294cae51236 0x255255bc5e70bc2 0x2ac255ecab70cc2 0x19f425b869d02ae) (w 0x15c34686f50d16 0x2a7452883e7018e 0x1a241dd867d096e 0x218a34ec68b149a)))) (q (q (q (w 0x233444e82ed02ee 0xf455b88b911ee 0x2a1c33e87570eb6 0x294634689f90dea) (w 0x1ac445a80f911e5 0xeb452883f2953b 0x2a1c1e483c508ca 0x1a2c2948a9d0fa2)) (q (w 0x1a344fc86f5149a 0x2c2d4469d8d3a 0x2e7445e4a518092 0x17942f0890e953b) (w 0x29444f08a869563 0x1a7431b865b146a 0x1a7633e84b70d12 0x278632d80c714a1))) (q (q (w 0x19f425b89f9159a 0xe244f0840c946b 0x19f425b8bad0876 0x1a742218a34881b) (w 0x1b9a206cbad081a 0x42234ec0491332 0x145c16d89e1812a 0x15c02c8419062a)) (q (w 0x294432d82170816 0x2afe31188e8946b 0x19fc37180c71469 0xe2421d86f50d1a) (w 0x12dc34e840d149a 0x103633e8689175a 0xf6a51ac0550abd 0x422526c3e90712))))) (q (q (q (q (w 0x2b0628e85150232 0xa544474ac78cfa 0x5dc44842958512 0x2b3e2f088e49593) (w 0x13045594ad391d2 0x2b9620c840a9567 0x2bce27a82c11885 0x22aa584c6ad1185)) (q (w 0x1abc4604b178d72 0x12d2599c68d0d12 0x2c244604b3789be 0x2d160d081c69673) (w 0x9fa5a3c4fb07d1 0x2d3633f813f0282 0x1ab446186531739 0x1a244608b331176))) (q (q (w 0x190c5844b4f8d1a 0x2ccc45d8b4f117a 0x2c2634686891182 0x2cce33f867d1849) (w 0x2725a7c2c31619 0x17ec4574b53827a 0x2d662f188b896ab 0x16fa5aec5f51179)) (q (w 0x2d7445f4b6382aa 0x50409c851696bb 0x2dce1e484b496cb 0x19fc5bac0ff05c1) (w 0x278609b89e096ff 0x310a5c1c0cd0509 0xc3c3684b87857e 0x17442d0430f8092)))) (q (q (q (w 0x2e2e02485430a8a 0x2e7647486bf127d 0xae45cfc5f91131 0x17d44a086a50d7e) (w 0xb1c3698629173a 0x2e8e35f830f1716 0x2725dbc21503bd 0x2c09e813904ba)) (q (w 0x17243b7821d0cb2 0x12434086830b96 0x99c07286a684bb 0xa3c44c82b90382) (w 0x3449d83411196 0x2edc32c8653036e 0x186410b81e91116 0xb94163805104ba))) (q (q (w 0x22620f4c04911e6 0x1e6c14789071572 0x288449488cb0982 0x196c438813f0b26) (w 0x194c2b084451276 0x190c5ce81e90dce 0xf7448c82e50a3e 0x174420c83c11272)) (q (w 0xc34367830711e6 0xb1c59586bf1746 0x7a6024830f1716 0xb1c32185e91739) (w 0x1afc59586531276 0x2e2c35f81e91282 0x3c3bb41e9861e 0x976024800d0016)))))) (q (q (q (q (q (w 0x190c3298acf1739 0xc3c5c58b1f11de 0x7a436982fd051f 0x186410b81de858f) (w 0x7a60f4828e83bf 0x25b2147c5f91121 0xb823cdc9410d6e 0x4640f4823b0c1a)) (q (w 0xc3c16386cf059e 0x1ab44b441e98092 0x1adc4a142c792ce 0x1ac44a2460d8d5a) (w 0x1eda510c60d12de 0x11dc567c7cf0d5a 0x1b7a595ca2108f2 0x152c02d4b9d863e))) (q (q (w 0x6222a3c0490a8e 0x4c00883ad00b2 0x177c10d81ae8a97 0x2bb25dbc6831747) (w 0x4644f04aed8282 0x14743a985151773 0x177a5ddc43f08e2 0x266602482811332)) (q (w 0x2e06024800f1701 0x1462029c67100a5 0xb3402d83090802 0x2efe024830105fe) (w 0x210605682b31081 0x118a17dc04905f5 0x118e2dd85bf083e 0x2f064b4831f11f5)))) (q (q (q (w 0x13aa5e2c7750509 0x13ae024858d0b1e 0x2826024800f1411 0x6225e3c1fb04d1) (w 0x5f401a4bcf83f2 0x1a14236846f04ce 0x136c24c42678d26 0x14f402d4bd988d2)) (q (w 0x140a5efc0490a82 0x3fc02d45038556 0x19fc16d82dd03ae 0x1241494be18092) (w 0xb3e02482ce8527 0x264202dc04900b5 0x1244da49918092 0xc260248308936b))) (q (q (w 0xd3a189c0490625 0x124549434f8092 0xd6602483589527 0xeca1cdc0490735) (w 0x1241da43b38092 0x9560248254876b 0x29021e0c0490781 0x1241ee4a418092)) (q (w 0x1106024844087bb 0x2a007c049001d 0x124006400b8092 0x13f602484fc801b) (w 0x156a291c0490a45 0x1242b7455b8092 0x168602485a08adf 0x17422d4c0490b51))))) (q (q (q (q (w 0x12430345d18092 0x1602480048c0f 0x1cfa011c0490045 0x1243a4473f8092) (w 0x1d4602487508e93 0x2502024c0490f81 0x2cba3e0c94d0a42 0x13fc41a4b2f8bc6)) (q (w 0x1914323800a97d3 0xbfc0e982da97db 0x2fbe085805b0272 0x24da5f8c0c514a1) (w 0x17d449886490d6e 0x11ac49485e3125a 0x1c0c3a44bf788d2 0x2fe6375873e8e93))) (q (q (w 0xf72138c9cd04e1 0xbfc02d49cd85fe 0xbcc02d4bfb8602 0xc3413442f585ea) (w 0x2ff6342867d02fe 0x1742600c5490259 0x1b543688c038c66 0x30260be8262980f)) (q (w 0x2aca605c6890d0d 0x2d06290839d1682 0x1b4c36885510ba1 0x303e2778864981b) (w 0xed43478c031819 0x1af435d88e09823 0x30563768ae69827 0x20062a4868f1001)))) (q (q (q (w 0x284a575c2ff15d5 0x1da41274c178e16 0x11e43c9476986a2 0x100402d4c1b88ee) (w 0x307628b851501fe 0xc0e182830300b5 0xe6a611c1a70501 0xbf44228265015a)) (q (w 0x47c02d4c258d22 0xafc1b883730452 0x8cc31481e0984f 0x9bc16e820b048e) (w 0x109c0fb805b0232 0x12f25adc70116b6 0x29ca617c44108e6 0x197c5284a738d22))) (q (q (w 0x151c24b4c338cba 0x171401a4c3589da 0x7cc11a4c378b8e 0x207261dc1c9038e) (w 0x30fe007800b001a 0xe2624c65d0019 0xf4c1ea8c4b8016 0x12f423a806c989b)) (q (w 0x1cc55185dd185e 0x313e2c980cf0682 0x3146325864d14a1 0x314e06684750979) (w 0x11140a0821d0019 0x2c00787b698ab 0xa944cc880e98af 0xc8c16e480f834e))))))) (q (q (q (q (q (q (w 0x316e3ba85de98b3 0x9262ec2ed06a5 0x33c61940258682 0x30ce1e98038819f) (w 0xd0462fc0c50505 0x318e11281c098c3 0x3a632c3c71311 0x2dca633c33f0682)) (q (w 0x90c0364b7389ae 0x1df4301801698d3 0xcfc1a08c490016 0x319e32e86e718ce) (w 0x30bc34280370509 0x33c5518c33097a 0x2e0a067c6e30cbe 0x2e0e62982450bba))) (q (q (w 0x2e0c19f83411899 0x319a5c1c01118a6 0x33e5c180cf0c92 0x198c624819b002d) (w 0x197c32486e50882 0x66e06785910b26 0x914005833f1789 0x16442c9819b019a)) (q (w 0x17f45b540cd819e 0x2bb40f781e0819f 0x66e09d824105c6 0xfb2220c6eb1821) (w 0x2c45ec46639542 0x6041304b6b8d26 0x108c1ee85d11707 0x136c5b580b1092e)))) (q (q (q (w 0x136c3f44bd98d22 0x13242514c1197ee 0x117c53a4c2f8ac6 0x2d160be8b4494eb) (w 0xe841f684150725 0x27ee4fd8250882b 0x11ac33982590a35 0xc3431a8ae88ce7)) (q (w 0x314e0068c569893 0x2d8a404c4771011 0x2540684b638e1e 0xbec5ba4c57826e) (w 0x3fc09082e096eb 0x31ae180805a98cf 0x225a636c5f512cd 0x17d44b54c6f8bf2))) (q (q (w 0xbdc38a4c7192ce 0x2282639c6d90da2 0x15ac4a64ba19742 0x1abc4af4c759266) (w 0x2544434892698ef 0x1ab4357896298f3 0x31e663c893698f7 0x254449384c1126d)) (q (w 0x25a42f5895a98fb 0xedc4874c7f922a 0x17ac4ac4c8192aa 0x32162e386869907) (w 0x25a4498856b1295 0x24d42b5894e990f 0x26ec4ac4c8992de 0x322e15c82629377))))) (q (q (q (q (w 0x320e4898c8312cd 0x2582604c2b91811 0x1462646c6ad0d6a 0xd3c36c4c8f8b1a) (w 0x25ac2f888a49923 0x3d408d80b28be3 0x131c4a64c9381e6 0x32564bf89111266)) (q (w 0x23a264bc1150211 0x2a2c5694c998bc2 0x50409c85189937 0x327e646896e993b) (w 0x328642886b911d9 0x225a63dcc7b193d 0x327e48e88978bce 0x259a651c5f512d1))) (q (q (w 0x187656689610c3a 0x2b3619d833d0019 0x7fa652c1d902dd 0x17944ad4ca782f6) (w 0x11e40374ca9922a 0x31dc4b54cab88ee 0x23b435e896098ef 0x24464b4cad9622)) (q (w 0x32be651896c992f 0x32c647786bd12c5 0x32c435c86b511cd 0x24542fb89689963) (w 0x11dc23c80709967 0x23164bd88c4996b 0x2314469828911f9 0x24ae266892a918b)))) (q (q (q (w 0x23a24bdc2b704c9 0x32e64758cb78bea 0x230a65dc38107ad 0x25aa65ec8d7051a) (w 0x145265fc8eb0d66 0x2b244554cc188d6 0x9641c180709987 0x331e03b8342998b)) (q (w 0x23ac4b681b51145 0x332627384b4836b 0x25a445385ed12b5 0x1fee23c87fa9997) (w 0x33364058cc50a29 0x4e403684790a2d 0x73e0e78968999f 0x422668c2fb04d1))) (q (q (w 0x1472669c1190272 0x335603a813904b2 0x335e4a784c91269 0x9a266cc30304c9) (w 0x16a134c123024a 0x11143344cdb8a76 0x337e09e8a5099bb 0x75c30c84050cd1)) (q (w 0x8ec6684ce1843a 0x1efe2c487be99a3 0x91c0c34ce39322 0x924123841099cb) (w 0x50466a4ce78d0e 0x33a60eb861899ab 0x119a672c23b19c9 0x2c0844ceb8a6a)))))) (q (q (q (q (q (w 0x33be29f846699db 0x14520bbc1771181 0x33c65b883a90846 0xa12679c4d51475) (w 0x16a600585a90942 0x146c67ac13b192d 0x30401a4cf78a2a 0x172c0ea861899f3)) (q (w 0x33f621f825899f7 0x14523c4c5750f11 0x12342334cff99fa 0x68c155827c9a03) (w 0x178c4ac45a98b52 0x31a61228c689a07 0x5a40ff83650381 0x5a6114816b02f6))) (q (q (w 0x5ae36186b3157d 0x21fa55fc0730cd1 0x346104d058bc6 0x2392683c00b10fe) (w 0x85c30c4d098d72 0x343629789469a17 0x343e46985f511a1 0x1f2047c08f0069)) (q (w 0x32aa688c199016e 0x2bfa655c6851626 0x15dc28a4aff822e 0x45c04d4d13880a) (w 0x97435c8c528137 0x230c14b89009a2b 0x238c2b588de9a2f 0x88e11181fe9a33)))) (q (q (q (w 0x125a4c3c405130d 0x1ab44764d1b815e 0x347e359896e9a3b 0x31d44b64d2191de) (w 0x238c29788dc98eb 0x11c45064d2391da 0x12845288282941b 0x9f406a82849a4b)) (q (w 0x30663798c1881ab 0x2562693c2bb04c5 0x14bc4a54d0d9a1a 0x343448e4d2992ce) (w 0x241449589169a1b 0x1d464b4917967a 0x33dc33982591257 0x6b413e4b3d88d6))) (q (q (w 0x2a4603b8a9099ef 0x1c4695cd0b0cd1 0x32940064d2d8ed6 0x34be3578952994b) (w 0xb8a698c50f05c5 0xc7c4664d3383ba 0x2f044684d3591ee 0x1bc03886669783)) (q (w 0x26c64d880169a6f 0x223a0bbc1771149 0x34da69cc8d10bf2 0x74c0b74d3b848e) (w 0x32940d4800c9a7b 0x1269fc2470b8e 0xc7c47c40058d1e 0x91c6994d41919e))))) (q (q (q (q (w 0xb4e16986189a67 0x10c2557c247155d 0x342c0074d438822 0x261e23b8149130e) (w 0x351648885e512ad 0x23f2268c4d11211 0x88a6a3c8d3063e 0x246a111c2f303a2)) (q (w 0x3a269c90309a6 0x227a481c58d0ca2 0xdc248dc90d0bfe 0x244a105c2db0416) (w 0x8ec3434d498bee 0x15dc2bd800e9a97 0x353e22286669a9b 0x35462c3858b001d))) (q (q (w 0x22926a4cd4912cd 0x74c1714d538bf2 0xbfc4ed4d55848e 0x355e32f800e93b7) (w 0x148e34487010a45 0xeba6acc2f505bd 0x7bc30c4d5b8846 0xe401a84ba9abb)) (q (w 0x5c30087a29abf 0xbec11d8d269ac3 0x1a1428582069ac7 0x3c082851c9acb) (w 0xe41e78d6788ee 0x147408381d303a2 0x7e418a43cf88e2 0xb8410a81e09ad3)))) (q (q (q (w 0x133c2684a2d945a 0x16451a44d189a6 0x28d6201800e89a7 0x126a6b5c20717bd) (w 0x14d42494d6d8162 0x3c52880269adf 0x35c603484bc804f 0x336a5b1c4e116c5)) (q (w 0x87456d4cdb8a6e 0x1d96120876495b7 0x1e8a6b9c68505c5 0x3c0058c3f0996) (w 0x11e403644cb801a 0x2c5044d7588ee 0x26964d280709413 0x181e33f860705b9))) (q (q (w 0x181a4d1c9a300e1 0x157a303c67f040e 0x2f7c66d81250832 0x202c10382dd0a3a) (w 0xff402d4d77820e 0x11dc28b851501fe 0x101410d86689af3 0x35ee3b581dd02de)) (q (w 0x101c1c984431a55 0x1ff612487fc9afb 0x326bfc1050019 0xc226c0c337066a) (w 0x100c28e4d8385fe 0xedc49a4d8585aa 0x2f7c54f43b79226 0x351e6a3896c9b0f))))))))) (q (q (q (q (q (q (q (q (w 0xde262cc24118b1 0x27d43c94d898e22 0xa3446447939836 0xa3446348b19162) (w 0x11ac4c049f5915e 0x15ec1c7498189e2 0x1ae44744d8b80ea 0x363e1e280389b1b)) (q (w 0x1b5a398c5350e61 0x1a4c4c04d9185ee 0x21560f688549303 0x35be23584e91add) (w 0x16a6c9c3091839 0x17244104d9583ae 0x2f2635c8bc89043 0xb7416d80ff1b29))) (q (q (w 0x1a442e886d89b2f 0x365c5758c6a9b33 0x366e0058b8098d7 0x367619b83351411) (w 0x2a6cfc2491aed 0xb8c6d0c58b03b6 0x41c1248d77143e 0x81c6c34da388e2)) (q (w 0x1a3c5cc4da5820a 0x8ec5ba805a9733 0x19143238d6696eb 0x100430c4da7880e) (w 0x2d4c0054da996ea 0x1f225a9c2491aee 0x16a3e4c8190a5e 0x10043b54d778246)))) (q (q (q (w 0x36b635988e49b57 0x36be15e815506f1 0x7fa6d8c6470019 0x102a0bdc17b03aa) (w 0xbd46cb4db380e2 0x35b63498d6c9b6b 0x124a046c2430119 0x1a0c1704db78d1e)) (q (w 0x36e617f81d719d2 0x36e26ddcbfb0dad 0x36e618485050a0e 0x21ca6dbc46b1b6d) (w 0x19cc61e4873801e 0x1b441cd8255022e 0x14fc34783b500ce 0x85610a82dc8ce7))) (q (q (w 0x36f633f8b7f01fe 0xb825abc14116ad 0x91c69e4dbf848e 0x5940b08da89a7b) (w 0x18ac6d54165830a 0x1fa627887e88c57 0x1b5c1bc814f0735 0x11642db4dc18e0a)) (q (w 0x1ec0e04dc38a6e 0x318e0ce8c628383 0xc3a6e2c18100b5 0xfaa5c5c6911716) (w 0x2b41674dc788ca 0x1a4417e884512f6 0x2bdc5ba4dc98476 0xa5c45c4dcb81fe))))) (q (q (q (q (w 0x2bdc5bf4dcd91ee 0x2fea57bc67d01fe 0x1a3c6b74b7f8802 0x2e762b58b9c9b9f) (w 0x6ca6e8c46b0f4d 0x1ff26e9c21302ce 0x10e42324dd583ae 0xa4c57b86d49baf)) (q (w 0x7a57bc2cf0a8a 0x2c40c40a18142 0x376619e8acd001e 0x1ff2410c4771041) (w 0x185e34081070c2e 0x1ff62e48407130d 0x261e00585fd1701 0x16f25c0c2bd06ed))) (q (q (w 0x3c56545bd82a6 0x141c6b54acb99da 0x249426289349ad7 0x377628382069bb7) (w 0x377e54f8c971879 0x16a6f0c4190a39 0x3f607e800b07f2 0x44e097811319d9)) (q (w 0x1b46cfc4791b3d 0x8a41b74de3867a 0x33661588cd89bcb 0xac6158817d04c1) (w 0x174e005800d0ba5 0x379e099813d01e9 0x1a825ddc4431775 0x1cc33246fb8df6)))) (q (q (q (w 0xe4c0384de980ea 0x36da6f5c443087e 0x42428e4ded89e2 0x100e03a80130806) (w 0x233a663c075198d 0x23ea6f7c8f90522 0x279c3734df18bea 0x14626f9c515087e)) (q (w 0x1bb46f94df5887e 0x37d44f34df38a72 0x11e456b86e703ce 0x14e46f48df30cfa) (w 0x14fc6ef4df38dda 0x37de21f840a9beb 0xcc619883331411 0x33ea050c0a30141))) (q (q (w 0x33ee18485090c62 0x2ee628a8bb90a39 0x2822145c28b117d 0x1a3c2b74df98c9e) (w 0x96a2b7c46b0a7e 0x21fc006800b001e 0x37ee0af803684b7 0x298a29dc53b0165)) (q (w 0x1c46e34dfd8e26 0x1bc5654dc78072 0x18fa6ffc06d00e2 0x1d455f4e01884e) (w 0x14540348cc8957f 0x17dc48a4e0388e2 0x381e2f289149c0b 0x324a704c5e511b5)))))) (q (q (q (q (q (w 0x18f2705ca510016 0x8843b447678ece 0x201460186d48ed3 0x1a2437e8c490612) (w 0x38362f3889a9807 0x2522707c5e71121 0x384648f892f010a 0x226a709c70114c5)) (q (w 0x17e44534e158bf2 0x1a24380855a9c2f 0x386654588e48ab7 0x386e48a85ff114d) (w 0x2a2c44885e71c31 0x17440fd86d29c3b 0x147270fc5430612 0x388600984791bee))) (q (q (w 0x19e2449c5f91125 0x47c1bc4e23883e 0x109c7114e25824a 0x388c712855e9c47) (w 0x2562713c22f1c4b 0x29f2714c8e50d66 0x1acc4924e2b89f6 0x32866508d209c5b)) (q (w 0x386268ecd1d11dd 0x17944784a7b94f6 0x386627387ee9a43 0xfca717c1f900b5) (w 0x1aa433e8a39148e 0x271a718c4fb007a 0xafc64d49c790a2 0x106408485169c67)))) (q (q (q (w 0x3c5638df700ae 0x32b2563c67d0016 0x147271acca10c86 0x9c09c813d1ae2) (w 0x32626b8c47109c6 0x27ac6d68e350d66 0x38244724c999c6a 0xfc41c08cea9b5b)) (q (w 0x29d42db80e907e6 0x24c21c0c70908be 0x179c4504a75951e 0x2cdc379869c951f) (w 0x33ae23884df096e 0x13d41c0c3810d55 0x1c241c04e098e12 0x342c0db86188703))) (q (q (w 0x38d616186aa836f 0x38d271bc4f90715 0x13ec5a74e3989f2 0x38ee37a86a4969f) (w 0x225648785ed1129 0x22542f985eb1141 0x193c3288d708bd7 0x348447b45f38dce)) (q (w 0x1a941618e2a912b 0x326434486e90d46 0x19e457784609a43 0x38ae70689469ae3) (w 0xe6c36981f51ae1 0x38f62a185450612 0x38f271fcd211961 0x1bf40338539165a))))) (q (q (q (q (w 0x38fe64c8e3f0d12 0x23c2720c5f711b5 0x39044744e438bee 0x391e21d83f09c8b) (w 0xc42724c41b0c75 0x392e72486d9022e 0x39361618689161d 0x393e6908e3f039d)) (q (w 0x326471f8e4d1935 0xaec5874c999a42 0x393c2f08d8c9937 0x32646c68a5d1c7e) (w 0x23da52ece3f1c9e 0x1af44af4c998bc6 0x178c4a94d2194ba 0x393e2f188ea9c7f))) (q (q (w 0x256a728c6b912d9 0x17a44b34e538bc6 0x29744bc4e5592b2 0x5160a285a49caf) (w 0x14c42f74e598ada 0xaf44014e5b8146 0x1d460fe87509007 0x26a3a6c12f0e99)) (q (w 0x1a440f4409b85a2 0xb463458c0e83d3 0x2312607c6811955 0x14fc6db48c5849a) (w 0x33ae2ba8cea9957 0xc3a0d6c1ad09f9 0x131c027430f8d22 0x13f63488c0c809f)))) (q (q (q (w 0x3042606c68d1915 0x8f46044c11893e 0x1e2626a87889813 0x387a37dc5850df5) (w 0x14845594c8b8d22 0x2ede00a8bb69567 0x32925ecc46917b1 0x5046674ca5848e)) (q (w 0x2cf62478b3c999f 0x174a4d1ccb51345 0x15442045d3801e 0x10364cd840c9083) (w 0x3092367c6cf16b5 0x1cc0cd499b8476 0x2d6e0078d068337 0x28b2612c68d1a4d))) (q (q (w 0xc941054a2d8476 0x341e29f8dec8417 0x396a6dbc5391c79 0x2fbc0874ded8982) (w 0x2fbe0198dc6821f 0x2d4a3b3c2890ecd 0x372c02d4b53820e 0x372e2638b3e9b8f)) (q (w 0x1c0c62483c1180d 0x1a346044c498d22 0x2f6615b8bd89813 0x2b62182c3051081) (w 0x5040cd46cf8d9e 0x21061248d3a8337 0x2d02087c011021d 0x190c6904ad98982))))))) (q (q (q (q (q (q (w 0x395c52e88eb1ca2 0x348605184829683 0x120a69dc14b06ed 0x16ea298c0a30a62) (w 0x219270fc4f7029a 0x1bf43b14e3d89f6 0x206600688189caf 0x2c007800d0f45)) (q (w 0x4fc09a89749cb7 0x13ec01e84370b32 0x2c00788189cbb 0x397e34483129033) (w 0x11142cc81411a75 0x13ec6214d3b845e 0xafc69d4e618582 0x13d45eb4d3b8e16))) (q (q (w 0x399632884ea9cc7 0x23aa03ec19700f9 0x35c35441979ca2 0x399e35988ea9ca3) (w 0x72c0e3820d0365 0x1b9c3278330841b 0x2c62198ce650df2 0x2b3419e800b001e)) (q (w 0x1bc432886e70c86 0x396c27d89a89633 0xcc58187c90e56 0x2064007800d187e) (w 0x15842c7800b10fe 0x19444fc864f1632 0x1b2732c6971682 0x782734c40703ba)))) (q (q (q (w 0x39a6734840b002a 0x157c170812316a6 0x147420c8aa709a6 0x39ae03981050a2e) (w 0x36f60ab811d1b79 0x2f546de8b4f1951 0xbb414485ef013e 0x24044b788d70a5e)) (q (w 0x249c4a88c5318fa 0x399458486971682 0x1ab44e24e6d8d12 0x39bc3238c7a9cdf) (w 0x39ac7328e6d1ce3 0x2d0433e867f0d12 0x16a45e94e6d8d2e 0x39ac4ad8c53066a))) (q (q (w 0x39b4738867d0cfe 0x19f434b8b411cd6 0x39b63448e650cfe 0x15c090809d1cd1) (w 0xb8c103851b062a 0x4ec09f8141154e 0x39b42cc8a9115da 0x19fc33e86971682)) (q (w 0x31ea734ce650d12 0x399473486450d12 0x39a635689349ccb 0x1b9c19e8b191389) (w 0x396a58cc6f10ca2 0x30fc3e4872b1c7a 0x2c43f8819001a 0x15842c78903138a))))) (q (q (q (q (w 0x2d04328864f1632 0x93a3e4ce650d2e 0x1d5c63c89038142 0x17bc44488570f0a) (w 0x249c63e89510a5e 0x50c5a78bd29633 0x27c39589150b4a 0x1d5400e824e98f3)) (q (w 0x66418d863d0eba 0x1894399856907fe 0x396436182ef18f2 0x37b458c879f0fa2) (w 0x205449b82890bde 0x14bc63e888910ae 0x76493895105da 0x235c1578b0f1c0d))) (q (q (w 0x764ad8901003a 0x36c2127c5c9102d 0x1ab400e42ef820a 0x18963e48e65003b) (w 0x1cac1578b0f1225 0x1f23aecc89126a 0x2e431e84a30332 0x1e142cd878f16f2)) (q (w 0x1f618f84c1007e 0x18f41398d110945 0xa242cd878f0172 0x20243e78159007e) (w 0xc7c03e851f1016 0xfe26088851022 0x1f3c6c082ef1a65 0x1d74127851f1016)))) (q (q (q (w 0x323401f88d50482 0x256449288ff1912 0x189449a896f129e 0x1f2473286971682) (w 0xa1201fc7c91672 0x2e6120827f1432 0x2bb41038a1b0139 0x101c21881598492)) (q (w 0x34cc28f8b2b0292 0x221446a8c8d00fa 0x256449288ff1022 0x7449a896f129e) (w 0x50405c85611cca 0x2a442cc813b027e 0x1a5c5a087c9007e 0x323200ec7c91672))) (q (q (w 0x1f24312896f0c8a 0x763e48b39003a 0x15145fd839b0da5 0xfe37e873f0a86) (w 0x1a5c5a08e65003a 0x1f62c78e6a803b 0x66633f867d14a2 0x218a177c01d1609)) (q (w 0x1896468887d0142 0xce4157819904fd 0x17844ae86250cb6 0x1e3c43484831752) (w 0x14bc33f87850eae 0x1f20ccc2ed0982 0x174a03ec67f0cfa 0x1b0c4ae875d8cb6)))))) (q (q (q (q (q (w 0x196c43f479f93ba 0x6643e847c992a6 0x1f429782ed0f3e 0x23e432d88128333) (w 0x24bc32d8c3e8f3f 0x1f43e4879f0332 0x1a5c5a08bcb0d5e 0x254a03ec2ef003a)) (q (w 0x1964357895d0bc2 0x73a03ec01d00fa 0x7403e81998d5a 0x376203ec01d13d6) (w 0x2e3c48742ef8676 0x21a4241839d0c4a 0x130442587850eae 0xcf42e9462585da))) (q (q (w 0x101c6b345d38676 0x367c69980170f3f 0x1d74039858f020a 0x1b0c4ae86590ba6) (w 0xbb431287d10d5e 0x24c44a588fb1a52 0x189627d87ee8ba7 0x1d7619d833d1025)) (q (w 0x1cc2c7879f1bc5 0x174e2f085d28f93 0x218c27d838b1199 0x120c1ce80a11216) (w 0x1f443c2875710d2 0x130417686230d86 0x251c47b8d0d12aa 0x174c4218875125a)))) (q (q (q (w 0x1f458286971682 0x34cc3e4407d803a 0xe2e19e80a1820a 0x174e32c865b138a) (w 0x1f600e807d13d5 0x1f4408c19913d5 0x1f600e8a9d003a 0x205e3688d830da5)) (q (w 0x25545588e4d00f9 0x744aa8a8f003a 0x1e1e1208786803b 0x242a431c5e10039) (w 0x218c33085f71c9a 0x1b9a00ec07d003a 0x193c17788190b1e 0x1b9a03ec6510de2))) (q (q (w 0xb8a177c58f067a 0x36dc39f466181fe 0x286610381e090c7 0x294434f87650125) (w 0x21fa049c4a1001e 0x1a7e32d86590142 0x28b250dc50d05bd 0x2a3e17d805b01fe)) (q (w 0x372254ec58f1bc5 0x2baa58cc1810612 0x2c640c281fb19c2 0x1a3417e8d270476) (w 0x337451c4b198476 0x11dc2038d7d1a16 0x2c2e58585989657 0x380421288090292))))) (q (q (q (q (w 0x101c23b8b2b0c7e 0x10046bb82649657 0x30746cf851d0596 0xb2e08384790476) (w 0xfee31f8e0107f5 0x34ac576840105f5 0x36a416584450b32 0x285423c810707f6)) (q (w 0x1a3415c81811656 0xb2e34b8b410476 0x7ec0fc8ce105b5 0x8ec165818510aa) (w 0x34aa165c6971682 0x41c1fd851d088a 0x10045958a1508f2 0xb2c69382fb05f2))) (q (q (w 0x7411d868d1632 0x592165c6971682 0x3fc1678c2519c2 0xbf43bd8c0905c2) (w 0x37f40b2c1dd0476 0x1a5c5a0801d0596 0x21143178dc68597 0xd441643fb8612)) (q (w 0x2bac01b806f00da 0x8ec17e83fb1baa 0x17242e58dfd07f7 0x2d0400e82cb0d02) (w 0x1ba45c542cb8d2e 0x93c61087928c7f 0x2d0411d868708f2 0x1e4e00e868d0d2e)))) (q (q (q (w 0x196c0068acd0141 0x21fc2f08838905b 0x20b43e487930016 0xb2c32d863f0cb2) (w 0xb2e34b8b41003a 0x1edc037806d1cdd 0x1a34127c24f0c8a 0x74165823b1806)) (q (w 0x27231fc6971682 0x1a1a3c9c0a7017e 0x8ec346863f08f2 0x18fe00e86971682) (w 0x93c08386810f25 0x8ec1658c030c7e 0x1a5c5a0801d0d1a 0xb2c601824f17da))) (q (q (w 0x2d0400e868d0476 0x18ac17d424f8d2e 0x1914006810505c2 0x18ae11d81dd0c8e) (w 0xb2c3158643049d 0x93e34b8b41003a 0xb2e23b8c211835 0xb2c28a8b0b0861)) (q (w 0x2114212841b020a 0x6041848a8f145a 0x2d0417e823b181a 0x21546b142cb8d2e) (w 0x1a3451682e100b2 0x8ec605462b8476 0x6140fd88450a16 0x8ec165862b184a)))))))) (q (q (q (q (q (q (q (w 0x2d0400e82fd049e 0x11e460542cb8d2e 0x2d0400e823b0596 0x2a0464042cb8d2e) (w 0x1f743c7862b8946 0x31fc3bd83170dbe 0x2a4472e8af9122e 0x6041848d790ac2)) (q (w 0x7417e823b181a 0xb2c2e686971682 0x38544a542cb849e 0x31bc49045cd8982) (w 0x1f5c06e8cca8c7f 0x209404f84830f02 0x18fc2e68e2b0576 0x7ec18b88450a3e))) (q (q (w 0x309442a81850ef6 0x8ec34682fd0596 0x37f434b8b41003a 0x39444ef4185803a) (w 0xa8c131826502be 0x2d0417e823b0d1a 0xa8e0c2801d0d2e 0xf6c3c78b470c55)) (q (w 0xd1c06e80770fba 0x10942108317193a 0x5845ba8e490ef6 0x8ec4228c2502fe) (w 0x93c64f84c1002a 0x30241518e2b0ad6 0x7434b8b4105fa 0x5fc61242a3830a)))) (q (q (q (w 0xa8c0e742bb8612 0x7411d82fd0576 0x6160c286971682 0x25a2151cd5312cd) (w 0x61463d42bb9c2e 0x322c6124185849e 0x1a3417e86e90daa 0x34bc4ac42cb8476)) (q (w 0x2a12315c5e10b9b 0x614165862b012e 0x1a5c5a0801d049e 0x259c357895c812f) (w 0x25e04b8abc830b 0x93c63d86f115b9 0xb2e00e80971806 0x25c601824f18f5))) (q (q (w 0x179c6cd424f803a 0xbbc31fc87f0c57 0x93c32886f10c9e 0xb2c04b86971682) (w 0x207423c83fa812f 0x300c2e58164849f 0x2c642e4824e82cb 0x2d047348c0302ca)) (q (w 0x25c49b801d0d2e 0x59635a892e803b 0x7604b8937003a 0x1bc432782ef187d) (w 0x25c00e8a750ca2 0x146a00ec6971682 0x204204bc405196a 0x324a127c01d0ab6))))) (q (q (q (q (w 0xcc72d82c109f6 0x2944297800b0e56 0x20b400788731032 0x174c177869f0ac2) (w 0xca437386590cb6 0x2d042ad824f0dea 0x372127c01d0d2e 0xc5c0a1856b1382)) (q (w 0x147c17b837106f2 0x1304344870110ee 0xc240fb81cf0582 0x2d0438088770a46) (w 0x2c1400e86890d2e 0x17dc55c8908839f 0x1c040e7894b1c56 0x73e1278c7b003a))) (q (q (w 0x21dc2a18c270d9d 0xca437a868905ee 0xfee1608e3a8597 0x169409583bd00c9) (w 0x14c45d484a70946 0x1f4c3c2878f0f42 0x14bc26086c30fa2 0x2c244fc82db05ca)) (q (w 0xd2c2e683fb0cfe 0x1bd419486e70ac2 0xb2c58289d50c3a 0x16343328201042e) (w 0x73c37a83290dce 0x7434b8b41049e 0x384c2f082c680cb 0x2562095c01d00ca)))) (q (q (q (w 0x8064ad81cf8d5a 0x19400e8e130256 0x19434682b51c76 0x39844e74065803a) (w 0x93e3858a1c8257 0x1cac73086ad1229 0x15ac5e942b58a5e 0x4ac12782b5856a)) (q (w 0xb2e032801d1cbe 0x74165824f1c19 0xda444b42cb80ca 0x7434b8b410596) (w 0x128457a84608597 0x18b408286470cf2 0x191460e851700b2 0x8bc15f8d3b1c4a))) (q (q (w 0x4aa1a5ce5f0e16 0xb2c33e834b056a 0x740328e5f0402 0xd2c70686971682) (w 0x397c10082cb0cfa 0x1a5c5a0801d00ca 0xb2c33e834b112e 0x397c34b8b410402)) (q (w 0x397c63d801d00ca 0x396a095c01d00ca 0x21cc297872b1cc2 0xbbc43f89c50ac2) (w 0x1f4328864f0dce 0x1a5c5a0812b0652 0x740328e5f0e16 0x241203eca7500cb)))))) (q (q (q (q (q (w 0x1f449685e51cc2 0x33a200ec065003a 0x36e416c40659436 0x1b1c5ee407d8ffa) (w 0x1f6203807d059e 0x27ac16184e714bd 0x80643682808257 0x1b2c5fd84010ff5)) (q (w 0xad657b88168503 0xe5a095c12b0039 0x302c03e8249048e 0x1f634482b508e2) (w 0xb2e2e585c9072d 0x287c1708da10c2d 0x1a0c16581070502 0x26ec03e8689056a))) (q (q (w 0x1ed203ec01d0256 0x1ab4654412b8192 0xb2e0fe83148503 0x145203ec19900f9) (w 0xd2e23884b500d2 0x2d6a1cbc1f90315 0x23d21dec335066e 0x1ad46a043fb85ca)) (q (w 0xa2413945238dbe 0x185e72188fa8ba7 0x1a24316ce190039 0x1b0e35a89528d3f) (w 0x2af2395c2bb156e 0xcd4518469f8d3e 0xe1c4d447938482 0x1a7c63d438787de)))) (q (q (q (w 0x1c4c55c47b580fa 0x145a34fc69f150e 0x1caa3dbc51d15ca 0xb7a03ec07d0d3e) (w 0x1814485472b83c2 0x17ae2f58955113a 0x1aaa3e4c4a11875 0x139c71a47d3855e)) (q (w 0x1a7c03e8e1c9023 0xfbc20e846480fb 0x86416d469f87e2 0x1bf43cb42198426) (w 0x1bf443147978d12 0x91c3a748198d12 0x73c35689ce8e9f 0x33220e7c07d1032))) (q (q (w 0x73c654481988e2 0x89c0ce8af4839f 0xf140618a510822 0x12d425b82c31cd6) (w 0x138c4f8847113a6 0x2ca0cec6890cfe 0x3dc10980c318ce 0x89c6de8af512ea)) (q (w 0x27c4161803d1c16 0x161c2c5867f09c6 0x1f40e7862d033a 0x84411840f7803a) (w 0x191c6a8419d8cf2 0x2f5435689ba839f 0x1f407b803f0427 0x85610a82e080fb))))) (q (q (q (q (w 0x3dc03e86890425 0x17944ac407d94ba 0x84e0d181c881ef 0xd146924227844e) (w 0xabc1008b428463 0x21da100c5870192 0x18b634487010d9e 0x1b3e3448701085d)) (q (w 0xc9c1928a1f004d 0x356240ecda3020e 0x1b46b381e10832 0x20b603a8073020a) (w 0x389a41cc1b30391 0x21567018a870e16 0x218e6a486ad1965 0x93e397824f150d))) (q (q (w 0x1cbe00e807d057e 0xafc2718c431c61 0x215400e807d0d9e 0x7403e86cf057e) (w 0x225e2738b8690ab 0x2a1a47acbcf05b5 0x57c47a4905912e 0xf440181c900f6)) (q (w 0x310c5ad8325044a 0x161c2c5890509c6 0xafc397867f10aa 0x93a03dc01d00fa) (w 0x7415f807b0d1a 0x1b3c00e407b80fa 0x1b3e431824f80fa 0x7440c8da70071)))) (q (q (q (w 0x2076238881c8e5f 0x5432283d91991 0x74238881d0e5e 0x1df42ff87a287b3) (w 0x368c192800a8e5f 0x1cba40ec58b0b0e 0x162c0e7881d1b62 0x7436783d90b0e)) (q (w 0x1ee127807b00fa 0x1ed20ccc1991375 0x1ee03e807b1cc2 0x73e01c80350979) (w 0x2a1c385842f0039 0x21e439a43d980fa 0x31ea217c807108e 0x366a03dc07b049e))) (q (q (w 0x1b3e72d824f8bfe 0x138c60b8e330d51 0x7403d807d07b2 0x2a1c44b8a7a87b3) (w 0x1cd600e807b00fa 0x1ed634489c71c51 0x138c3da8b871c39 0x1f403d83d90e6a)) (q (w 0x1d4735407b803a 0xcf40508de880fb 0x264440c40a180ea 0x1034050869b0dce) (w 0x1b9a050c5890d12 0x17cc35143d98652 0x1ec2c48a870de2 0x338c373440d803a))))))) (q (q (q (q (q (q (w 0x28403e86f10be6 0x11c433f86890d1a 0x1ec2c48a5d17e6 0x36c1f940a1803a) (w 0x1bc45238a390d52 0x1efc25b869d0dd2 0x1624050840d09c6 0x7600e847100f6)) (q (w 0x2fec21084f90b6d 0x1bfc29c8ad7102e 0xcdc06280b880f7 0x1e7a050c10500e6) (w 0x1b205cc07300ea 0x2e40828d9f1a66 0x32745d385b881b7 0x72206c13300ea))) (q (q (w 0xa0464145f39c6e 0x336c3a88ce88503 0x307234dc4071012 0x1bfc15a473599b6) (w 0x1e1c436827e8f3f 0x246a3c3c241055a 0x1e7c14047b58d6a 0x38d42f547bf803a)) (q (w 0x31ec00e86ff09f2 0x1ba2f5ca5d0f7e 0x202c0ec81d11af2 0x1efc6b985168f7f) (w 0x206666d8d78902f 0x7440ec7091c71 0x15ec31f45eb8bd6 0x17ac53e463f8aee)))) (q (q (q (w 0x1d4420d85188bd7 0x35a220dc2fb059a 0x32940c186618cc2 0x1dc34d806f048e) (w 0x92452741839b3e 0x218e2bd80da90ab 0x1bfc03d8ab90c7d 0x7427a87ee8c7f)) (q (w 0x17ac00e863f0332 0x1bfc15a85548c7f 0x16d43f542b5803a 0xf471c82c30fc6) (w 0x7415a819909ea 0x1cc03b85f30bd6 0x1ab45ea42b58c7e 0xd1c03a86688b6b))) (q (q (w 0x1fec3fe8d2c8be7 0x13d44e882b48c7f 0xad652e801d0bd6 0x297403d8e190331) (w 0x275c00e82b50aea 0xa020ccc01d056a 0x260a140c1990d12 0xad619a867f0eea)) (q (w 0x1aac68985b3169d 0x19fc33e82ad0b52 0x27bc0cc45a989ea 0xb6c3ba81828b67) (w 0x19fc33d8b5b03b6 0x365c1658ce88307 0x344c202853719b6 0x3fc56885a90306))))) (q (q (q (q (w 0x19fc33e867b0c0e 0x1a2405082810d1a 0x16d20c1c01d0332 0xef422a8991156a) (w 0x13d405085b30306 0x324a050c01d0502 0x30720c1c03d0586 0x2852140c0590a6e)) (q (w 0x1a6c1658d691af6 0x181c6cf80ff1b2e 0x19f4140867f0cf6 0xef410e85f2877b) (w 0x1a34344801d0142 0x10ec1f440a18332 0x145c28e8d01077b 0x28463d45a98cfa))) (q (q (w 0x18fa050c1990d12 0x3fc28385110596 0x76c62382db05c6 0x1a3433f867b056a) (w 0x15ec344857716b6 0xb2e1568792856b 0x7405082b518f5 0x1e1a050c1990d12)) (q (w 0x207405042b594a2 0x38242d9ca7d003a 0xad22dac01d0142 0x15dc2bd8a7d0596) (w 0x1f4a15ac01d0b6a 0x28438482b509ea 0x377466d42b5803a 0x1f8c62380e91cc6)))) (q (q (q (w 0x16cc27a845f0d56 0x16d42bb857b056a 0x19fc00e80a10e12 0x3a600e8ba50332) (w 0x19fc33e82811b69 0x4f430342818aaa 0xb0c57a42b5820a 0x16cc1c080a08597)) (q (w 0x74074857509be 0x55421a85be8143 0xf3c16d8325004e 0x1a429b8cdb05ea) (w 0x12dc15a867f0696 0xa02013c5750cfa 0x274c5798a51064a 0xad4050870d004e))) (q (q (w 0x15d426f8b37096e 0x66433e801d01d2 0x1d9a013c6971682 0x5c17682210326) (w 0x2c43f89c51b36 0x2b343ae8093001e 0xcf419d831710be 0x2862f2887e80d3)) (q (w 0x3a619e833b04b5 0x9c0c9c6f304ad 0x87c6534199803a 0x1cb462e8355052a) (w 0xebc6f580f90faa 0xb5c166814305da 0x147c29b8cdb020e 0x145428e85bf112a)))))) (q (q (q (q (w 0x10e427c861d0c6e 0x2fcc0748659087e 0x297460c8339062e 0x19ec00e85790de6) (w 0x27e458486890cfa 0x1a2074c0270332 0xcec528800b0306 0xeb41f44069867a)) (q (w 0x8dc0ff8187002a 0xb5c62b82cd0306 0x18dc28e8cdb020e 0x115432c843f0b6e) (w 0x3a427a8dc300d2 0xce419d8bf319d6 0x306419e86f31322 0x19f400e857914ba))) (q (q (w 0x9c0cc868d0d12 0x21fc40e862a80d3 0xcec19e80690c9e 0x740138c1914ba) (w 0xf5c01b85de803b 0x1a622185de804f 0x2fec6b287d90fe9 0x9a074c5430612)) (q (w 0x316a0c1c3d70076 0x145c0c3c389020a 0x202c0c184770a2a 0x8de16782d88333) (w 0x2e7212dc5f71219 0x1ad4702428193c6 0xa04468429584b6 0x24c44a58c8712d2)))) (q (q (q (w 0xec430b8917052a 0x276c33342958726 0xa5416bc3090a1a 0x91c1248027046e) (w 0xebc6b287d90d0e 0x6642a285430612 0x17dc3d14199803a 0xa562e385c5002e)) (q (w 0xa542cb85431015 0x66600e81990b86 0x1b62156c2ad1551 0x1a1c6c983f50c62) (w 0x1b64169851885b3 0x1a14635862f0802 0x61c42042d385b2 0x61e34385150a2e))) (q (q (w 0xb2a140c56b0501 0x34dc0d086670422 0x202c169818708ee 0x19216cc01d0332) (w 0xc242a282cf03ae 0x359a032c54317f6 0xf1c16b85df034a 0x359434380651082)) (q (w 0x66400e82d90612 0xcc51e83ec85af 0x202c28a8ccd0072 0xe401983ec85b3) (w 0x33bc23285970697 0x171c2e182d90a86 0x66416b86810b8a 0x199803a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,30830375736082308503060484),(2,9445872493556225515707),(3,1387139475112747028),(4,1040437629345521833),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,206722749636664),(13,11806208974138999431207),(14,136904634491092),(15,210470662604424519479910858758),(17,1139544861915750593),(18,9408807852129016660127),(19,571996610354788228586875928722),(20,11363464596172608692259),(21,13423149193),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(29,127006881947811),(31,9335174031760841990331),(35,14610163604140780027908),(36,1139541013624791229),(37,140204444393665),(38,819753550150434983),(39,12618036870511374032969),(40,1080969476504428716),(41,8892398120349648781472),(45,13691617436),(50,76473229078274965308424379),(51,9445872510601608913116),(52,127008761307302),(53,1540279456911450134),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,58492846981491014125376546817803092000),(61,76473745668176021693358267),(62,343041848743425162644217678445854953193631),(63,2292152470062705267505270049783812),(64,959377233696596128),(65,954862087989067925),(66,12618144956902162472982),(67,1080987069898670280),(68,1252047977422446613),(69,12617996333166656446483),(70,855785096552456355),(71,106663500767381),(73,9408767321931125080118),(75,8670960626971926872218),(77,103915862605979),(80,1035941175671111753),(89,954862087519248530),(92,8670969634170376511647),(93,1252030385236402194),(94,1252047977422446610),(102,77077544364569200174243894),(103,13423149177),(104,963870386419851410),(106,855784546461073557),(109,76170997605355808047456415),(110,1720444883154165822),(116,42041784834256954477221624956985868455),(117,11275329595),(123,138553901154377),(124,14020088505352482988085),(126,66196178785715777160044691),(135,76472601789873624123146395),(136,106389051217824414873919509),(137,927843789497966747),(149,7932928714643804070051),(150,9408979022453854183644),(162,106389051217826615440973855),(164,990912328639266975),(171,1008911880453079196),(172,343041682346469918873851497681319313457299),(173,139104932602040),(174,1342104577746755623),(178,128657222787158),(180,636372513937292176323742294152),(181,14020606462192798892092),(184,106390158035981836896362576),(186,9334926305739763105938),(187,1135006073419169829),(188,1387144423116546093),(189,71335294173751263377039523),(193,571996610354788228586875986066),(194,138554573144176),(195,2832526795685090504306717802235805389691666619),(196,98967590576290),(197,98967590600869),(199,12618009845614873600022),(200,1148557009375445182),(201,140204444647649),(203,139654621249656),(204,1557204809343176624517185543891434436282747818399344582825),(205,8634080632029593223327),(206,77380144848943669340111016),(214,8523364145387386757278),(215,819750800968704162),(216,1035923583082487970),(217,1035927981531652258),(218,1144050657277575288),(219,8707921672961711882405),(220,9335151512113102201052),(224,55617229322867031479206024),(230,15033917536),(231,8191322758108666937490),(239,71335294344902343740719266),(242,96725429056287803458363437),(243,851282594758877330),(244,140754468823221),(256,75263860505274068761985182),(257,7859218286896368222344),(258,1396146674501820463),(259,855786745484386458),(260,9003002017000365564100),(261,77378373745328265700458671),(262,69520023849408354581758088),(263,9003002017000365596873),(265,6789226074625692475528),(266,846779546229661850),(268,846779546229661863),(273,8707732500335073534116),(275,8892159406476499427464),(280,628935806721070828053763309726),(281,1080961229026328744),(282,1080969475564880044),(283,626468692461645542823340433564),(295,927837192025522249),(297,130305551278274),(298,1139543212782231701),(299,140754200461537),(300,128656686538949),(301,128656283148394),(302,927843789497942074),(304,846777897163456660),(307,64383085249239957565005972),(308,9003006503005659103389),(309,9335137998563561709737),(311,995399983804268701),(312,6288106579833246423264789705187365),(315,93696215424967663082061846),(320,38386973837479376612499511),(325,9150395774467387613225),(327,102265856598074),(329,1139541013624758459),(330,1080990919397277842),(332,1693419986250801193),(334,77378373745326066475860128),(335,1040432131384615062),(337,138554572603516),(339,106115154460831),(342,9187518984687434784937),(344,7121289988698977624212),(346,9039904515644030443671),(349,139654084231294),(355,139654890127472),(356,67707815756651370304929928),(357,1121506819946389670),(359,139104127639708),(360,1148554810352115913),(361,5132053815495774713433664333004987),(364,326709956706787096808539641872575261794466),(375,1153061707037761695),(378,112163139592379),(381,112162871140533),(385,112163139592373),(386,1098984424098562205),(388,139103053766828),(391,1153060608600146101),(393,1139544862318354625),(400,11437553318590417379366),(405,869295345141883030),(408,9408956502805308776568),(421,7674750865953434910866),(423,139101912703165),(428,139104395894977),(436,954869236425367636),(446,12617996333166656790595),(447,569483248557709473859642834972),(451,8375794703545371508872),(453,77078319217912082282799263),(454,8375794705192021311634),(455,70730351792736862132076698),(459,103915929796773),(461,139104396091548),(468,112163609419970),(469,116561655931074),(470,116561924366530),(471,116561924391109),(473,1067481769648562348),(474,1153060609002741948),(475,9298122893429356421191),(477,1135030266232520916),(478,7969930302378097582276),(479,12027736546106405347394),(480,139103322218668),(491,963883583378350274),(492,1153061707239137467),(493,1035945575865442498),(494,139103053717676),(497,9445872510601608528033),(499,71334740848004541286244489),(509,77380587498733948391211069),(511,14351918195407746891782),(513,67103463608385938268831900),(518,39881606796944455508627374547540631711),(520,7969961829224152318098),(521,12544330956260780974100),(522,68312057364085944201273480),(525,71637046152928840081957045),(535,579387977797812130688010534940),(536,76775054691294352141205650),(539,1004421478052601992),(544,1148557009375371445),(548,1715904447135522836),(549,8670825501388973662362),(550,106389641527148872808988749),(552,12396716465226540220488),(560,1008921229322191048),(561,633897843965326329546490314912),(562,1080987069898670284),(563,121510263562434),(573,28413151358217949832331284),(592,113261375971486),(613,64685132308756622771953753),(616,1008922878186299481),(617,1135030266232471725),(622,77380144799411771564171424),(629,9408956492909703970936),(638,1153060608667197621),(641,7969961814379067605128),(657,14094366420192233250910),(659,12544195846072802320452),(660,1008926177526521949),(664,12544222867670566346781),(669,68010231800608349406535826),(675,123709890928812),(677,954871434978828435),(684,112161730027669),(685,1139547610694770881),(695,1153060607727722709),(715,70730351788226115544768659),(717,3449143),(720,9445872510601205874844),(723,12986944728738331992096),(724,4969740064468760516912457054699674),(725,106389641527148872808980553),(726,571996610354788228586875986083),(728,6789212563826609037448),(734,77379554490089513994952861),(742,138554170458214),(744,139101912670389),(745,11437274093764252966934),(749,9002970474208640180388),(759,27808540860932401333182484),(760,1135043460975624316),(771,9039904515644231999642),(774,16913219711),(782,138554573144173),(783,136905305424057),(786,136905573867689),(787,106389051217824416216391709),(790,9335174003719872667816),(795,138554573168874),(796,126458065264724),(798,11437274093764252966950),(816,41875124190354455748022019254446801061),(817,7822356347589263671432),(825,1153060609002791125),(846,1153061707239186583),(847,72543814291113555061686408),(848,1153061707239137439),(865,128658296528998),(866,3547447),(871,927851486079418526),(893,140202833617055),(908,14351864145614343290884),(909,76473229055746519663403162),(910,1040455772227002534),(911,14499483139698522718212),(912,14647012050793696116740),(913,14794631044877875544068),(914,106389641527148872808964169),(915,1040453574143418569),(916,140754200461505),(917,579413369298807704052754038938),(918,3547457),(919,900826589377609874),(920,77380144799411771832705225),(921,14315015698961427202052),(922,71032693937112161206100140),(923,3514711),(924,3416411),(925,7084401006900703273116),(926,3481959),(927,9445872510601608790203),(928,3186967),(929,3186987),(930,3219787),(932,1139544862318403771),(933,3350807),(934,119857573224594),(935,1099007515789058211),(936,15906611389),(937,1148538315932745878),(938,3416373),(939,3449141),(940,9187518984687166308515),(941,999917878962176183),(943,140754200461481),(945,140754468937897),(946,106665178718262),(947,19647332235249081842532390),(948,279794096210731191758800363556),(949,1062978718233223331),(950,36573252940546272940818452),(951,981891382267494490),(952,3187015),(954,13825794206),(955,873800593164091450),(957,1139515171880214698),(958,873790697559441448),(961,1153061707239055519),(962,3449173),(964,1013430327111753926),(965,34154552760098472675680297),(967,3449175),(971,1139547611097129129),(973,139654621511800),(975,76473745668181519452823739),(976,3514721),(977,900826588974825544),(978,3416421),(979,9003002017000365564052),(980,1531277205794627657),(981,1153060609204003019),(982,3416427),(983,1053948976305422442),(986,128656283598975),(987,70730351788228314702299290),(990,3449209),(991,8191345281054136459435),(992,9150593986731289845845),(995,1116999371088609400),(996,594273485621071167658835296392),(998,3416445),(999,1135013769598091388),(1003,3383679),(1004,1099002567986733239),(1009,69521204585165703364550792),(1010,1139516821147672730),(1011,8523188488507969790088),(1012,990909030104375477),(1013,65289890294415920855236744),(1015,136905573990569),(1016,819721658540924933),(1017,8154005864518749978644),(1019,9187347840203805212808),(1020,124808261599429),(1021,990912328102273171),(1022,1062978719441445059),(1023,873798394140835894),(1024,1148557008301629628),(1025,905329639786094756),(1026,1153060609539801308),(1028,1058467972988494019),(1029,999920078253678739),(1031,8523413681684753039529),(1032,140754200223913),(1033,927847088032825408),(1035,67103500542397135948472474),(1036,8302034752696185479340),(1038,136905372737705),(1040,1058466322244468931),(1042,73751264213560905136619668),(1044,999919527894048922),(1046,318541185997836231699099274876372676501650),(1048,67707741978670179422249049),(1050,14631256189),(1052,569508035374384771429181964424),(1054,7010605019007691284634),(1056,9372026982010902241459),(1058,1139540462862295221),(1060,65289853509024612403929224),(1062,65289853509026811628535944),(1064,17047175293),(1066,986392784549527699),(1068,1099002567986684067),(1070,12618117935304666701846),(1071,927840490963058740),(1072,1148520721666203814),(1073,76170997618866606929567903),(1074,1148554810553671896),(1076,12544348973408069525572),(1077,7969898764534040232086),(1078,113262516822174),(1080,981897980142665818),(1081,1008919577906888800),(1083,9445872510600199282875),(1085,1103481972586381366),(1087,1035941175671111782),(1089,972891332455989384),(1091,127008827916394),(1093,102266125508775),(1094,864790095776915513),(1097,105564391481408),(1099,1121528812796387497),(1108,819754099503210553),(1112,7822239241349198676025),(1122,1116998272918429749),(1153,6247192628587577255094402257387526),(1163,1008923978503880793),(1173,113811936993429),(1208,1148521271623344298),(1209,1117015867253227609),(1210,1121506819476553878),(1211,136355549855864),(1212,16644964582),(1213,9002857884217955917972),(1214,864791196093849657),(1215,1008923977697927257),(1216,986405429872984245),(1218,131956428709984),(1219,927837192025522297),(1220,1040440377856123049),(1221,8523413693780588945577),(1222,972895731106496695),(1223,1040455772025462947),(1224,13356228766),(1225,136355549806688),(1226,3121463),(1227,14462598659850004201478),(1228,69823804871354847736512678),(1229,9335137989766059327669),(1230,131956832010342),(1231,1121520566123536562),(1232,68312389428000567644946627),(1233,68312389414486470093455506),(1234,74054787057655958673309842),(1235,9187519002281500098761),(1236,7969948313477736579208),(1237,869299194237984922),(1238,1139540462862508220),(1239,569517707961695456360910045320),(1240,1080970574472429714),(1241,9298082356639026282652),(1242,140203236319390),(1243,140204377505967),(1244,3383607),(1246,1724175665335251888982071854546948),(1247,923343489412317364),(1249,7121289991998116454554),(1250,1135020367473262716),(1252,106398090135931332913127456),(1253,544759813722670512407171031194),(1254,1139532216055341243),(1260,1099007517198532786),(1262,1711436585461579836),(1264,102265051635863),(1266,169328549208069),(1267,1080992568866095295),(1268,139104932602039),(1270,1153058410180911317),(1272,136903694655657),(1273,3416405),(1274,7379517383580169338937),(1275,1080970574069645353),(1276,1148554810620690556),(1277,4464508415594027458580),(1278,4464526445387645911060),(1279,8892199939422498898056),(1280,9187564022331767832712),(1281,1013431976647631002),(1282,138553095848043),(1283,8670969634171383210138),(1284,1117005968963780728),(1285,4464508415594027458596),(1286,986406529182982294),(1287,1148541614467752086),(1288,869299193969549462),(1289,1153058410180829385),(1291,17181909205),(1292,579413369261873683508621492378),(1294,1153058410180649129),(1295,1058466323385409690),(1296,17047716058),(1297,869297544769233046),(1298,77380144655278989221634208),(1299,4543794602070552273357612181078166),(1300,8670960626972128469146),(1301,136903493492920),(1302,70729097265500169176367258),(1303,9371950397727291392174),(1305,1697907642959831108),(1306,986399931912011934),(1307,73752592536779443454714057),(1308,76170591776986187913904325),(1309,1013430327178879126),(1310,131956429430987),(1311,855787295843999891),(1312,109414226288823),(1313,7121298999746992873632),(1314,1148524020133961878),(1315,623994323614149800849548394705),(1316,7010609527555859275939),(1317,1121530462130856105),(1318,569517707961677441962534838468),(1320,113261375897751),(1321,127006882062499),(1322,2892117),(1323,72844901930781155104465056),(1324,9002880405515030405284),(1325,3383639),(1328,1697908742471475270),(1329,17181909173),(1330,604183051228544081255485161618),(1331,9003069580890380656821),(1332,8191327264457946112150),(1333,6789190041979644567688),(1334,6789217066876279218312),(1335,1693419986250899511),(1336,13872496532316647596085),(1337,9334921797192333541524),(1339,8302007716803024961672),(1340,1153061707239137463),(1342,15436677288),(1343,16107765928),(1345,9445872510600199282845),(1348,9408979022454189818044),(1349,17047027771),(1350,131957302050973),(1353,1153061707239186625),(1354,9335065933273479258269),(1355,9298154426878924521628),(1356,8523224525002375504008),(1357,8523265057399021838472),(1358,77078319145840743074250911),(1359,999920078253891738),(1360,14228742341),(1361,1040435979809480854),(1362,8523251547150365376681),(1363,76170591772478738653487284),(1365,12618036868861905264713),(1366,1099002568590942386),(1367,1058450378654703779),(1368,16107765863),(1369,12986944727088997507152),(1372,140754200109225),(1373,206720602153048),(1374,16108011688),(1375,139654084739231),(1376,67103463608383188885553298),(1377,855787295844130979),(1378,7416419872882147115156),(1379,606661349601624560814907572382),(1380,837761893560393765),(1381,38884422113922013366774196199052525724),(1382,1148531167496462499),(1383,1144052856837652626),(1385,131956831895610),(1386,140754200109240),(1387,9445872510600535040188),(1388,3579078225700204445769),(1389,1058449279075893423),(1390,140754199945385),(1391,140754200223937),(1392,3088727),(1393,77379480572492335677833375),(1395,1153061707440644286),(1396,1153060608666992821),(1397,9335110951675620638893),(1398,1004406083547447455),(1399,1153054011597381808),(1400,15705260157),(1402,905324691983769766),(1403,9445872506752915431611),(1405,9445602264933595480233),(1406,9445602263833815416989),(1407,9445602264933326889115),(1408,131955623403604),(1409,1035950524204638402),(1411,1080987070838218952),(1412,16712114228),(1414,7969898764534040232084),(1415,136905573867704),(1416,15704998013),(1417,1017911384065999011),(1418,139649252049017),(1419,102266662019124),(1421,126458199482454),(1422,1144037465285902431),(1423,14631256191),(1424,139654621102206),(1425,8043744285420178628660),(1426,136354877866025),(1427,1531277205526192205),(1428,16644964520),(1430,140754200461513),(1431,15436415097),(1432,131953878057001),(1433,74055377421030206991720607),(1434,1153058410180813001),(1437,139653412798505),(1438,8634062631925674623125),(1439,279803768798023862292153180230),(1440,126458535559288),(1441,968378385838825650),(1442,8523224523902394065032),(1443,1121510669915046084),(1444,9003002018100078592196),(1445,122060220833975),(1446,1103504516601798815),(1447,1121506819476553876),(1448,128657827389637),(1449,5111716931694100839933007115747475),(1450,109963243364404),(1451,9445737374571684036767),(1452,126455917781044),(1454,136355549446196),(1455,1693419986855043128),(1456,36573400640615595303673875),(1457,8892344075504383033537),(1458,990912328639176863),(1459,1040449725517078678),(1460,131952670613544),(1461,118211795779765),(1462,1040449725517078711),(1463,1144020970262388862),(1464,13624737989),(1465,8191322759759008489673),(1467,8523395679382683590806),(1468,12544200349672429494291),(1469,16643334151),(1470,16643334161),(1471,9335110967619613073595),(1472,9445602264932790116512),(1473,6936804533563641110676),(1474,8154433759264740901000),(1476,1053954476615459010),(1478,16711852215),(1479,136905573867703),(1480,16711852216),(1481,16711852225),(1482,1139531116745236628),(1483,9003002018100078592148),(1484,9335043411426850447556),(1485,73752592536779443454697672),(1487,119858042642522),(1488,136355549347952),(1489,8523413684433464918178),(1490,16711950529),(1493,9445872510600534991036),(1494,1103503968993730758),(1495,139104932864216),(1496,16980582625),(1497,188574365057080),(1498,12618117933655130808342),(1499,8523287581994631192744),(1500,8191340772507713486999),(1501,9408839397120100917434),(1502,972888033719779497),(1503,76473229060259465408258235),(1504,9372026958920352137279),(1505,1396146674501804054),(1506,7600914342914796273814),(1507,73753219599959565679304852),(1508,15033426016),(1509,15033409632),(1510,15033172059),(1512,8744603470484557111450),(1515,77380144799410672119652512),(1516,1139528917520392361),(1517,8892344072204908544136),(1518,8117553796212875288733),(1519,121510733455532),(1520,74055377407511161772409019),(1521,1153058410180837545),(1522,1153058410180829353),(1523,7084410014100092207259),(1524,12483272795),(1525,14124447072712326717601454937149063172),(1527,4868332967303522188213834308927634),(1528,113261980008599),(1529,1148554809076883643),(1530,1080970574069645385),(1531,117112149319766),(1532,9408979022454189686971),(1533,139101912670395),(1534,9335002860335821774996),(1535,11437553318590484504614),(1536,9408979022453854183637),(1538,1004406083547381919),(1539,9445872510601608790197),(1540,1121499673456353443),(1541,1139547610090717362),(1543,120410684645540),(1544,990910129817165945),(1545,14631256171),(1546,1148557008301646014),(1548,1148554809278423230),(1550,71032583247640519694049452),(1551,999917328870744214),(1553,8523224525002509721750),(1556,1080970574069645433),(1557,1117024662003662994),(1558,12617996333166656675871),(1559,12618117935304666701894),(1560,14647174204573161676866),(1561,1040449724778561682),(1562,9003024534998502178964),(1563,127008827957394),(1564,1693419986183954488),(1566,9003002020299101733012),(1567,963883581633183830),(1568,4464508430438373982230),(1570,8855310942778535387239),(1571,1144019871287656606),(1572,139104395993269),(1573,7600954881358488158366),(1574,8523364145386782736542),(1575,9408879927315576184991),(1576,132506654589079),(1577,1144027566728003710),(1578,14966841507),(1579,117659959255191),(1580,869298094726373530),(1581,1040455772562571422),(1583,855785096552431775),(1584,1148519072331514015),(1585,58337459986447837324140680),(1586,8523301092793580413097),(1588,106664910282911),(1590,138554572243065),(1592,138555110064252),(1593,5152358511949806598310347851661499),(1594,9372063005311704694879),(1595,138555110015096),(1597,17047716074),(1598,9371954913422955495513),(1602,1099005316765728931),(1603,9372026976514685665375),(1606,16913350783),(1607,9408830389920309264538),(1608,9335151509363249217729),(1609,65289816507438525834215560),(1610,1117015867253129305),(1611,102265185853589),(1612,126456723087424),(1613,136905573867701),(1614,990912328102305951),(1616,17047716026),(1617,139654083887225),(1621,1139531116745236676),(1622,16913350842),(1623,139654621692030),(1624,17047568570),(1625,139654084493438),(1626,120410684907682),(1627,131953878573114),(1628,136355549495354),(1629,963883583378350277),(1630,9371765743541136859193),(1631,138555109621880),(1632,999920078253891786),(1633,837768498012176421),(1634,1053953926456688786),(1635,932350688801276086),(1636,1121518367436062918),(1638,579423041886100376784526074018),(1639,8117553787416043864223),(1640,9002929945110730014868),(1641,995400533492850834),(1642,8634062630276407222431),(1643,9298167937122211668057),(1644,73752002137368698985717908),(1645,123709890977964),(1647,113262516879511),(1650,102816351060133),(1651,73752813897709427480871099),(1652,8707921672961711890605),(1653,1148554809278423255),(1654,7600896323567142273179),(1655,1139532216458059970),(1656,8191340772507579359426),(1657,1013430327111753878),(1658,122608030015637),(1659,8523251547150365376687),(1660,106664910143639),(1661,9335110968720198623395),(1662,15705137349),(1663,8634076146574324023493),(1665,138553901154425),(1666,1035941175671111801),(1667,1139531116543811780),(1668,126456320483430),(1669,1062978719843958959),(1670,9298194964223439454301),(1671,136355549462582),(1674,1144027567533441182),(1675,9371810779537410564153),(1676,8265105217605241397306),(1677,9003002018649834406045),(1678,139654889685050),(1679,139654889193531),(1680,12544200349672429494301),(1681,9298167936026860560442),(1688,67405695067783848804106410),(1689,1058450378587398298),(1690,8486367065098930667583),(1691,9372026982010902036626),(1692,131953610522678),(1694,8338770589565932830883),(1695,8523323606392395554974),(1696,8633941017688607113279),(1697,628941248031092348738252062866),(1698,136354878521464),(1699,9372062987717371166783),(1700,138554572865660),(1701,1099002567986733237),(1702,1013432526403297454),(1703,1144046262452740270),(1705,138549740404849),(1706,855786745148760218),(1707,1148544912398508190),(1708,7527140881267734954138),(1709,121510263587013),(1710,8707921672961711906989),(1711,8191327264457073377426),(1712,8855337981969559601273),(1714,8154447284909244899501),(1715,67103463590368790980288686),(1716,9298023808193998921884),(1717,67405768890801585246396594),(1718,990909030104334517),(1719,9003024538297238626500),(1720,77380144848952466238668976),(1722,120410684539039),(1724,8191345281054673428652),(1727,8080601748624037404827),(1728,927846539149631651),(1730,549711573879897606298606723251),(1731,999919528095088794),(1732,42208100647482002485378846088077115552),(1733,70730462473201304254800026),(1734,131953878622320),(1735,968384434159239314),(1736,9445872506202152771771),(1738,1058458075168858268),(1740,1139540462862434485),(1741,927837192025522216),(1742,9150512907099087233144),(1743,9298158932676165722259),(1745,76170997591842810142089363),(1746,67103463621887390765170847),(1749,8707921669113622519971),(1750,126457260490810),(1751,9445746381770938777769),(1753,8633995072433504403602),(1754,71032472495104188405473458),(1757,9445872506202152861883),(1759,846779545692692634),(1760,76473450412166856815607984),(1762,918833841128644764),(1765,34155733495852522185236550),(1766,8486367063999016386617),(1767,9335065931624010555588),(1768,9003002020299101773972),(1769,126456052408487),(1770,8670956106328527184019),(1771,131956429430988),(1773,9298122900026426335321),(1775,604181842671807983931708883102),(1776,8191349784655307579546),(1778,58337681405931763935813792),(1779,972882535221813384),(1780,131957100691615),(1781,8338874191051073274002),(1783,8633941017688204460089),(1784,131954281226304),(1785,5172640919135237649581518840619194),(1786,626471412544739685635192209566),(1787,128656552321218),(1788,9408956502802288590968),(1789,106663836426386),(1790,76776087826070365852401845),(1791,38884422113922013292942183907135291538),(1799,102265856516154),(1800,846821717296752795736613928982),(1804,136905573982377),(1805,139651399876734),(1807,9445746397716005068959),(1808,8634076146023561117843),(1809,1153054010590732464),(1812,138553901662310),(1814,138552692867131),(1815,112162870960284),(1816,41875732781495086156627210056922235049),(1818,140754200232105),(1820,140754200305833),(1822,1148554810553671881),(1823,128658296479850),(1824,109963645952058),(1825,109964048605248),(1826,131954818629690),(1827,7969930302378097582216),(1828,1080994218401947820),(1829,344406301646218892272255450244206883602587),(1830,139104932667561),(1831,136351924936762),(1833,139653412798585),(1834,1135039062928752761),(1835,139104932995241),(1837,927851486079336520),(1838,76775977033006586390978729),(1840,136905372541121),(1843,136351925117048),(1845,2810198824906138932381431738359799686991593631),(1847,1135020367473262719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c17f877b0315 0x1a1433387bf181e 0x66400e82d3030e 0xb5e0cc8a7e830f) (w 0xb5c1aac3c7176d 0x35943ec86871082 0x740c3830900ca 0x28f45a341878332)) (q (w 0x145466682950072 0x171c2e286811016 0x2d1a0ccc01d0b86 0x11942cb82950072) (w 0x170c0cc854319de 0x61c16bc5c50b8e 0x39bc6294187803a 0x321e7c6570703))) (q (q (w 0x316c01c83f58cae 0x367c00e80db1012 0xb6c2148e2e886b 0x1efc60780ff0a26) (w 0xeac3438667102e 0x6942ef44df9082 0x177c10d86668a6f 0x7406d83ce8aab)) (q (w 0x61e0c38c7b079f 0x342d9c03918b5 0x367c06d8657001e 0x28e4523834a8b6b) (w 0x1a042e285c7052a 0xd2e1c48554852b 0xb6c6b48d3f1a6e 0x10d428a86670f7e)))) (q (q (q (w 0x3fc6cf867b003a 0x19f43468e6b0c0e 0x10d60c3867f0d12 0xf3c16d82170ccd) (w 0x1a243468435154e 0x29fa0c3c1870cfe 0x202c03880690342 0x14521e7c01d030e)) (q (w 0x1dc03a8477146a 0x17ae01d8a7e886b 0xf3e0c38435079d 0x1a1c12382491bd5) (w 0x150c18483af1aca 0xf3c32a8c7b0be7 0x1a230bc187003a 0x2a9c16d81e102ce))) (q (q (w 0x1a341e7865509a6 0x7430b867f0d12 0x1d9a1e7c18700ee 0x350444f82218442) (w 0x1ad445d88f912ba 0x37f230bc2bb1a72 0xeb42128617108a 0x2b0c01d82e5168e)) (q (w 0x10d442080710eb2 0x1a40c683cb1016 0x741e784390caa 0x315c4ba4435830e) (w 0x55c6b282ad0a3a 0x1a242a2830901d2 0x1d41e78069087e 0x10d400e818700ee))))) (q (q (q (q (w 0x32d451c89a281d3 0x542338b46855b 0x10d40748d9f055a 0x741e783cb0872) (w 0x81c18440e9830e 0x1c40838d9f1016 0x3a434185c50b8e 0x3322074c01d030e)) (q (w 0x61e34382471866 0xab62e285c7039d 0x73c5f08d691a7d 0x145440588090802) (w 0x11c428b80ff020a 0x10d66198554879f 0x1efc16d8d691a7e 0x3fc08283cf0cce))) (q (q (w 0x61c34686890cfe 0x11c44058517055a 0xf3e1ea8cc8830f 0x10d20c3c471030e) (w 0x1945568597048e 0xab221ac5430d12 0x11c421a85c30b2e 0xab42f944358a86)) (q (w 0x12d425e84e3147e 0x150c5fd843507aa 0x3a40c384710d12 0x340e74435803a) (w 0x36c32b85f3801e 0x78230bcd9f08e2 0x10642af826f042e 0x134c69b8c330726)))) (q (q (q (w 0x2a9c524866684df 0x185c1378247133e 0x367c1568a39030e 0x740748471086a) (w 0x740748471079e 0x1a24380887681d3 0xdc01c85de830f 0x30741798aaf04df)) (q (w 0x3a4405801d1012 0x339431b8222886b 0xe24179853705b6 0x88e3df81871af2) (w 0x62c15f8e310305 0x102c4cf8d3f00b2 0x199c11188411a6e 0x145428b8105086a))) (q (q (w 0x3a40c3880b003a 0x11dc2d9801c8447 0x202c00e80db07ea 0x10d611180e9030e) (w 0x11dc33e808709bd 0x61c21a86370446 0x1fdc0c544df81d2 0xbc417a82f307ce)) (q (w 0x85c40b82db0a26 0x17743338211181e 0x10d431b84df0aaa 0x61c00e82230d0a) (w 0x195463d422381d2 0x61c0cc8223086b 0x2872111c0e9003a 0x137e344862d0e02)))))) (q (q (q (q (q (w 0x144e00e80e90b6a 0xafc0d282250385 0x267a0e1c18914fe 0xf1c0e145378476) (w 0x11dc00785370aaa 0x88c2698d37105a 0x7407484df1b3e 0xb2c0c541c38a26)) (q (w 0x2c4c10b82db05e2 0xf5c2ee86670422 0x7426f84d30aaa 0x144c0e18247002a) (w 0x720e1c22301d2 0xf444d04295852a 0x32d469b8a390597 0x2d1a1e8c295003a))) (q (q (w 0x107c289ca7f0796 0x119c56181a105ea 0x19541e88069002a 0x367c14a82230386) (w 0x70e00e80e909be 0x2572111c6170039 0x88c63d45b384b6 0xf3c07484df0386)) (q (w 0x3a600e81c308e2 0xb7a01fc689007d 0x7840828537154e 0xdc326877508ee) (w 0xfc269801d0bbe 0x316c1c480388387 0x88e28a8517020a 0x70c1c4864d1acd)))) (q (q (q (w 0x16d413784770446 0x70e01f8d9f003a 0xe3a1e7cc9b0629 0xf5c1e78057024a) (w 0xb7417181670bbe 0x19040828607040e 0x54123864d001a 0xf3e01f801d0386)) (q (w 0x134c416864d001d 0x16d413784770446 0x185e01f8d9f003a 0x3408286070e51) (w 0xf3c38586170c9a 0x1abc3e743cf803a 0x18ae2e285c7110e 0x74315864b079d))) (q (q (w 0xf3e074803f1b3e 0x181a0e1c6170385 0x1934642800d020a 0xab432581c3048e) (w 0xfc6cf83cf08e2 0xd2a074c01d01d2 0xb542a2851d046e 0x9bc23b8c0b0446)) (q (w 0x11e41248c0a8387 0xb3a0e1c1c3046f 0x77436c82e101fe 0xb561238bbf19f6) (w 0x230c46b8221114d 0x199a1a5c9691202 0x321416a83cf843a 0x1a2400e81c3048e))))) (q (q (q (q (w 0x70e00e82d701d2 0x48c124821516a5 0x1064203855f04de 0x14dc28b851d154e) (w 0x264462d42d5803a 0x1b423c82d485af 0x210216ac1050172 0x14dc03e851d0712)) (q (w 0x11e4137407d820a 0x155403e855f88ee 0x3a400e82d705aa 0xc9c16b407d8386) (w 0x1f6074801d00fa 0x230216ac5371cd5 0x235445288ff0442 0x6341a586ad058e))) (q (q (w 0xf5a01dc5df0076 0xbec01d822189f6 0x1a8c23880150802 0xb94389801d0cfa) (w 0x32743a886188077 0xc5c0ee82e10076 0x4141938d81048e 0x155201dc01d05ae)) (q (w 0x11c4351803b0442 0xc9c38982d50cfa 0x540e1801d05ae 0xee074807d048e) (w 0x41c03ecde10b2d 0x1a042e182950332 0xee00e81c30076 0x8dc6058d8500e1)))) (q (q (q (w 0x195400e4199996a 0x147408383d08387 0xec65a81990386 0x66601d843f01d2) (w 0x2fec0e1c1d305c1 0x88612385430612 0x1d41a381ab00d1 0x66400e803b00ee)) (q (w 0x142c11040e981d2 0x91c60580e9030e 0x68428941878332 0x28e4523801d00d2) (w 0x61e0c381990076 0x29fc110c2c1161d 0x7433e80690342 0xec0cc80e9030e))) (q (q (w 0x1c4083882881d3 0x1a0400e85c70b8a 0x24d201dc03b01d2 0x72074c94f0982) (w 0x26ca0c3c03b0c82 0x666553838f00ae 0x31ea074c0e91249 0xee01d803f030e)) (q (w 0x1f6083807d1015 0x218a03dc68900f5 0xb5c2da4187866e 0x130c2f74187830e) (w 0x21ec47f89130512 0x3e214ac935124a 0x235c311863d132a 0xa5435689691202))))))) (q (q (q (q (q (q (w 0x1a5c0c681af12ea 0xa243b442959612 0x21ec45288ff02ee 0x1ab415d42d592ce) (w 0x25d416ac2d50613 0x2c2414a85df07ae 0x147c04f868705ca 0x4f409982491baa)) (q (w 0x1b46678b53062e 0x1a5c03980b910c6 0x157c29b8735030e 0x61e00e803b00f6) (w 0x367c1378657001d 0x139c51d429585ae 0x218c09e8327030e 0xec03d801d052a))) (q (q (w 0x5bc0d082d4830f 0x41417082e503f2 0xc5c16b8337064e 0x14dc6428b090b6a) (w 0x1ec00e86970e6a 0x61c0ee82470076 0xb5606d83f4852b 0x13e4206853b01dd)) (q (w 0x4f400e81830056 0x5dc3b4402b8266 0x259c45288c111fe 0x1aa414389750612) (w 0x54008802b09ea 0xb5c099813d062e 0x36ac17d402b803a 0xb84172802b0836)))) (q (q (q (w 0x11c416b8327020a 0x77412382950cfa 0xec03d818705aa 0x1ec63d402b803a) (w 0xb6a015c02b0076 0x5de1238161079e 0x61e19b881d035d 0x4141c486070bbe)) (q (w 0x16bc0078d670d46 0x7d43a886790c9a 0x88c13788190e12 0x157c01d864100fa) (w 0xb7214ac01d0056 0x20740264187830e 0x193408281870482 0xac01d8c5b0bbe))) (q (q (w 0x359c1c48295003a 0x157c03e826f0c9a 0x13600e802b0c82 0x4143db867d04ad) (w 0x13400a864d001a 0x7401587090c82 0x1ec00e84350076 0x170c63d402b8076)) (q (w 0x7401d802b00f6 0x9ba01dc4450057 0x1362bd8d4d0016 0xac026865718f5) (w 0xb8a03dc01d0076 0x313462d41879432 0x39741d742958b32 0x101c41081490846))))) (q (q (q (q (w 0x5040ac42d58b16 0xb545db4159827e 0xf1c30f42d5803a 0x1c4c33f86a505aa) (w 0x2a9c16e8241003a 0x56413784070292 0x14dc01581050282 0x56663d807b003a)) (q (w 0x316c16b8da31865 0x7463d81590b32 0x1ee03d803b0056 0x5662cc8c3318b5) (w 0x76432b866102ed 0x91c16b800d1a7e 0x504699866682ef 0x5dc039810505ab))) (q (q (w 0xac00e853700f6 0x157c00e407b8076 0xb5c171417780f6 0xb520ecc00d03b2) (w 0x5dc0ecc1d900e6 0x7403d86850a1e 0x146a03dc03b0056 0x14e41c48ad70136)) (q (w 0x9bc0ac8c5b0dfe 0x302c11b802b0d12 0x1ad42d94177803a 0x25a459f891485ab) (w 0x147c16a893712a2 0xf1c1c489170292 0x1b42b085550762 0x162c2bd801d046e)))) (q (q (q (w 0x1ec015803b02ee 0xb540328a2885ab 0x5dc082814100da 0x1ec11b803b0056) (w 0x34dc3cf843082ef 0xac0bb847708e2 0x5de03d82370d12 0x91c642850f03b1)) (q (w 0xec03d868902ee 0x215201dc02b003a 0xfc63d407b842e 0x7401d86410076) (w 0x21540ac8ba50077 0x111416b8667042e 0x10a20acc01d0056 0x60c1d58575010e))) (q (q (w 0xe5c15f81c907ce 0x141c28882f50c6e 0x34fc0d482e305b6 0x14dc0ac8015048e) (w 0x21541088c5b0076 0x111416b8667042e 0x34c2043c01d0056 0xb5c10b80870d0a)) (q (w 0xac00e84450cce 0x137c1928d4e810f 0x21e01d802b010e 0xfd42bb86570099) (w 0x10420acc01d0aee 0xf4c2578da307ea 0x111416b8c5b0b32 0xec043855b02b2)))))) (q (q (q (q (q (w 0x16620bbc01d0056 0x5dc23881590caa 0x21e015801d010e 0x50401d84df18f5) (w 0x8820acc02b010e 0xe4c21182f517c2 0xec0a08149078e 0x101c0158087003a)) (q (w 0x372c48a417782b2 0x60e49b895112d2 0x60e0c186ad1a91 0x6a61548b4d0fb1) (w 0x249449a80e908f5 0x24dc63e847a81d3 0xec407486ad124e 0x147c233841f168e))) (q (q (w 0x36d404f84010292 0x5dc0368249013a 0x137c2bd813f0ac2 0x50408281591a66) (w 0xac043858b0076 0xe4c6ad814881d3 0x29542d54177880e 0x253c110c48303b3)) (q (w 0x8de4b389351226 0x25444b482211229 0x147c11b86ad126e 0x27430a809f0292) (w 0x5dc036824910aa 0x15842ef81af06d2 0x7426f813f00e6 0x50408281591a66)))) (q (q (q (w 0x3a448b803b0352 0xac043857b0b16 0x52428f818282ef 0x5dc1d883d70712) (w 0x15ec03a856101d2 0x162c01d814109be 0x34cc6ba802b010e 0x21c082814102b2)) (q (w 0x3402640878056 0x1cba026c4450c9a 0xf4c16b829500f6 0x1342cc83cd112e) (w 0x21c015844518b6 0x32026c03b003a 0x21c222804d0c9a 0x1ca2026c01d0056))) (q (q (w 0x5432081870cfe 0x9240c3407b8e16 0xf5a074c07300da 0xb8c0b385df1cc2) (w 0x1ec22280e9048e 0xac2c581050282 0xec043804d00e6 0x740438641003a)) (q (w 0x85c42a806e8077 0xac22283cf1a9e 0xec2e185c70b8a 0xd1c0c3404d803a) (w 0x21e222859880f7 0xec33d870904ad 0x17145674159809a 0x193403d41778b8e))))) (q (q (q (q (w 0x171c3418177020e 0xfc00e803b0b86 0x1c2c394403f809a 0x13401d867b007e) (w 0xac1008086807f 0x56401f803b0d06 0x4140a080e8807f 0x17142e385c3007e)) (q (w 0xae00e802b0076 0x2c137867b04ad 0x197419d8acd001e 0xac60c801d0de6) (w 0x9bc32e8d568077 0xfb420f8464807f 0x17dc3d182d908ce 0x5c01c803300e2))) (q (q (w 0xfc34085c50b86 0xee01d802b003a 0x3400e865d0055 0x1974005403b8076) (w 0x74015865f007f 0xac00e865f0076 0xcc27d83868077 0x197c007826f0072)) (q (w 0xac01d858d003a 0x1ee5fa8e5a809b 0x163400e865f001e 0x136015803b009a) (w 0x2a043c65f0019 0x74043804d0cbe 0xee015803b0b1a 0x1363d786af1389)))) (q (q (q (w 0x192401d41598016 0x1caa01dc02b003a 0x8ec28b819909a6 0x1d454e818708ee) (w 0x41419e858f00e6 0x326c1eb85de82ef 0xb8c238819902ce 0x171c1238c8505ba)) (q (w 0x181c3748177002a 0xbbc5f986531832 0x1d42c7833d020a 0xae00e802b0076) (w 0x1bc13785c30ccd 0x10fc1c48c5a8077 0x23a430288908307 0xf5c62d419991b6))) (q (q (w 0x1bd42c786a08353 0x541c88a648403 0x4e428e87b70026 0x2192110c3430dca) (w 0x2f8a11bc68b09e6 0x1a2c59a426f89e6 0x9be345826e852b 0x267450b86f11561)) (q (w 0x5a154ca170de2 0x3e216ac00b001e 0x47c24b42d78892 0xca08dc1570236) (w 0x2af216cc00b001e 0xc26277868b0fde 0xc221a5c0390d3d 0xaa61548a170de2)))))))) (q (q (q (q (q (q (q (w 0xc262c6858f001d 0x2294476878b1181 0xbb416b436991fe 0xe1e1238c8485af) (w 0x334417c81ed05c1 0x51c1a943978476 0x192430f8b90828f 0x1fe462d43538552)) (q (w 0x19746b343ab8a7a 0x16342c781a8875f 0xf4632982a88353 0x102c3db805713c1) (w 0x1b8435143e79772 0xfd6345835309de 0x1194206c3c707d1 0x11ac249853d17de))) (q (q (w 0xe8c019834a8837 0x11ac03e834b8836 0xf441fa865d0837 0x1bcc168846b070e) (w 0xd4c27782a90d46 0xc641b443878d16 0x259c47f88d511da 0xa1c64d87ef1622)) (q (w 0xabc34584ef1456 0xb441c3804b1456 0x13bc34586a30dd2 0x12e154865306a6) (w 0xb64154c7c91361 0x21c32f83090016 0x562157c58d0b1e 0x163c043865f0612)))) (q (q (q (w 0x1a3c24d41598b1a 0xaba18cc46b0a7e 0x564655831901ce 0x744184802682b3) (w 0x35ac6ac86830492 0x21c5ef853d0a0e 0x9e194858d0b1e 0x84428d809b06dd)) (q (w 0x1bc2e281830d0e 0x13ac2fd8e5a8137 0x384054809b03a3 0x163461e849301ce) (w 0x26e025846b0b1e 0x85c21482f505b5 0x19fc0d483090306 0x21c31b809b0cf6))) (q (q (w 0x15e4583858d0b1e 0x21da04dc0270652 0x9c04d868f0dde 0x1abc4b5402782b2) (w 0x257c310896a8137 0x9e324802682b3 0xbbc043800f0099 0x197403e865f0e2e)) (q (w 0x28220c1c46b0096 0x6a6043800f1ac2 0x84648885f712c9 0x2edc157c14b1485) (w 0x147410381eb0712 0x6a40828d590f6e 0x197c5ef853d05e6 0x9c025865d00fa))))) (q (q (q (q (w 0x28220d4c32908d6 0xd4e72d82f38bf6 0x197c0d48517020a 0x12c0c1846b0cba) (w 0x21c1544183804e 0x39c0728a35087e 0x145440586ef020a 0x15bc65585170632)) (q (w 0x197c23581830a7e 0x10fc1a94183804e 0x14d45018515020a 0x6a632f804b08d6) (w 0x90432e8da50125 0xaa632f826d0672 0x9c15481a90305 0x1fec61540278c92))) (q (q (w 0x32ec62d85c50756 0x16342c78b51010e 0xeba0c1c0270096 0x6a632f8cf116e2) (w 0x9c0d486490305 0x1a3c5fc402788d6 0x1714165800e8307 0x9e32980268353)) (q (w 0x742165c9b518b5 0x197c2c7858d0096 0xd4e375867283a3 0x1a1c125898914fd) (w 0x102c00a85c50712 0x392c048807500b2 0x1a3c37783191bea 0x2dc428b86490ade)))) (q (q (q (w 0x377a18cc46b0a2a 0x171c0364369958e 0x6f40ff43878b8a 0x27d20dec22906de) (w 0x16b403641ff8bf6 0xc6465643ab870e 0x11ac28a8b711ada 0x31b20e8c02703a2)) (q (w 0x308a18cc2111622 0x12c18c43af8556 0x14fc01386490633 0x26d2013c65303a2) (w 0x33cc5018789026e 0x41404341d18b12 0xb2a043c5170446 0x180446342238cba))) (q (q (w 0x1ee44dc827511a2 0x6341b782870d32 0x177c05a8131097e 0x30cc0f584bd096a) (w 0x1c5c6aa82f51ab2 0x88c177833d020a 0x2f7c29e853f0422 0x197403e82ad010e)) (q (w 0x1624025846b0552 0x2432043c02703a2 0x136c25b41318bf6 0x145c5b88369026e) (w 0x9c2c4846b0a2a 0x9e32f865d010e 0x21c013853f0631 0x21e08187b6804f)))))) (q (q (q (q (q (w 0x9e3298649004d 0x25e209bc1fd1c91 0x17ec48541d18096 0x351401382118bc6) (w 0x132013c0270096 0x1be4373404d801a 0x193c08280928553 0x9b412082070ca2)) (q (w 0x8ac0c081ca855b 0xab619c82ac8457 0x38a2165c04b0661 0xbfc36c43198bc6) (w 0xcc629f868f0c62 0x8221c5c38b1411 0xdac3f5420988d6 0x13c424a436586ca))) (q (q (w 0x2c0068c2887a3 0xf1c1c943f58612 0x11262fa8ba08863 0x12be6cc85d1178d) (w 0x16341fa804b136d 0x26dc27543f58b1e 0x37421fac04b07ea 0x260401344df8d1e)) (q (w 0x9c67e82088a0f 0x142e23583f50a2a 0x26d400682d907d5 0x88c4bc450f8cbe) (w 0x145c082850b0cf6 0x88e1fa804b08d6 0x52c07181eb06dd 0xe244248d5905ea)))) (q (q (q (w 0xbbc28e87b70e2e 0x1194287833d020a 0x2f7c025846b0cba 0x9c278853f0a7a) (w 0x11ac278849903a2 0x142e11183f5004e 0x106a288c5f512b9 0x33f432e851d1afe)) (q (w 0x25e4013846b0cbe 0xfd4025850b090e 0x414103441b8446 0x11942874487867a) (w 0x19fc24389790cba 0x106c244848d17be 0x12c01382230a7a 0xff403681088447))) (q (q (w 0x3ec007441b80ae 0x269420d805b1b66 0x144e15e886a8a17 0x62c0b785dd07d1) (w 0x19fc33d848b0a26 0x4e4373871707a2 0xfe408489e10226 0x142c0f18a3d00ae)) (q (w 0x8240258d070cbe 0x11ac1fa85150a2e 0x546fb80270446 0x82428a82230a16) (w 0xfd423585170cbe 0x40c07e418b804e 0x145c32f85150316 0xfa207ec46b07ea))))) (q (q (q (q (w 0x145451e83d10916 0x102c1e3846b0412 0x164013851500ea 0x62e23583f501fa) (w 0x1540c5843f19d9 0x1454111865f01fa 0x25e41fa846b0a2e 0x8a440140fd8096)) (q (w 0x1c5c0b184490317 0x10c43738c690496 0x2b041c38cd30d0e 0x14fc5ef804b08d6) (w 0x143401383f50446 0x13c424c416381fa 0x9c23581630122 0x1c5c28984488123))) (q (q (w 0x2b04669812f0dce 0x27841fa853f0096 0x24424485410446 0x11ac01380fd0a1a) (w 0x244081803e8123 0x13c41a5403f8cbe 0x15040138db30806 0x147411180fd0a7a)) (q (w 0x2461fa846b007e 0x242097c0151bed 0x3f429e812f1c42 0xfd4235803f0a3a) (w 0x14f42068db28123 0xfc28e8a3d004e 0x24424483f508d6 0x16a4205412f81fa)))) (q (q (q (w 0x14f4097801502c7 0xfc28e8a3d004e 0x24424483f508d6 0x4c0b1412f81fa) (w 0x28f40488489025e 0x9c235803f0a3a 0xfe07e853d07ea 0x24621d83890f6d)) (q (w 0xfe025803f12f1 0x3f429f8223197d 0x137a01fc04b007e 0x14fc0138223167a) (w 0x33f401f40fd807e 0x4be23583f50a2a 0x6840b483e50bbd 0xe1c6ff87170d0e))) (q (q (w 0x1edc66a81030dce 0x11ac224865d1596 0x18dc11183a70746 0x4bc2468bdf0a82) (w 0x12c07e865f007e 0x12c4bc802707ea 0x4be35e88ea807f 0xfc11180fd197d)) (q (w 0x3f6283803f8096 0x11ac28e865d19d9 0xe1c42c806c82c7 0x11ac28e81630206) (w 0x33fc2a08cfd0d26 0x9c32f83a308d6 0xfd4111803f12f2 0x143a01fc04b01fa))))))) (q (q (q (q (q (q (w 0xfaa07ec3f908b2 0x11541e585b901be 0x197c0d480fd0816 0x14d423584950a2a) (w 0x280c082802709d2 0xfc02589790af2 0xfbc01e81ae81fb 0x38c1f741038bbe)) (q (w 0x541e3810304fe 0x4e42dc84591bee 0x2784039814d1bd2 0x19fc08a80fd192e) (w 0x13a46b784950cf6 0x14d428a80271406 0x33f4235803f0af2 0xfc29a85790a2a))) (q (q (w 0xfe0e8865308d6 0x38e462897d117d 0x30a207ec65312f1 0x40e504800d001e) (w 0x42602d83310211 0x1f8a0a6c5fd1141 0x1a4c2ed4163807a 0x6a62f185cc82d3)) (q (w 0x89a0e8c651007d 0x228a0f1c2ab007a 0x21fa104cb2f164a 0x74427585e30c92) (w 0x163c2c6803f0096 0x71601e81c48447 0x56447e88c505ad 0x2ef20acc8bf12d6)))) (q (q (q (w 0x115c1de424b89e2 0xb6422d884c85af 0xb5c006840b0072 0x145c4058105146a) (w 0x132198c46b0a2a 0x2cbc0ac434b801e 0x27c06880f082b3 0xf2c0ac8b73058a)) (q (w 0x115c1f983e9007a 0x11ac27881570696 0xab42a0851f06a6 0x744278833117be) (w 0x88c01f80270096 0x41c16b851c82b3 0x19d41f442ad80fa 0xcf428e86e70122))) (q (q (w 0x13c41568159020a 0x88c013803f08d6 0xab61e5820882b3 0x564198c6f907b1) (w 0x29320acc223007e 0x12dc37386750c92 0x2bc64b89e10272 0x145c278849505ae)) (q (w 0x88c013846b0a2a 0x147216bc159007e 0x1244101434b8122 0x1b9c34e82210266) (w 0x92c01e83f30cea 0x192432782091596 0x88c025803f08d6 0x14f42a0815903a2))))) (q (q (q (q (w 0xef601384f105ae 0xfcc1f4803d0559 0x58c10442ad88ae 0xd0437386490cea) (w 0xef45a582ad1596 0x88c025803f08d6 0x14f42a0815903a2 0x58e01384f105ae)) (q (w 0x2b2a156c5e31b99 0x4e41b44087810e 0x193c23585170552 0x1a8456542a9807e) (w 0x193c15485410a7a 0x7440ac81630df2 0x566111803f08d6 0x147403e81050099))) (q (q (w 0x11ac67e86510c9e 0xe8c111803f06a6 0x80a026c02702b2 0x44c1048163807a) (w 0x1944327851d1772 0x13459e864919fa 0x88c01f804b08d6 0x2cba026c02702b2)) (q (w 0x14545ef822d15f6 0xb2c194864919fa 0x9c1d3846b05ea 0x9a0acc03f0df2) (w 0x746235804d0fd2 0x82601389810099 0x55c01980350405 0xe5c243817f020e)))) (q (q (q (w 0x1a4c013823b19a2 0x20458885f082af 0x1944327851d0226 0xd4c235864919fa) (w 0x123c0ab804b007e 0x14f401382090746 0x1340e8854117be 0x334c1ba404b8446)) (q (w 0x8b432780870226 0x145428e854117be 0xe9c0ac830319fa 0x194437c82090746) (w 0x11ac111804d0096 0xfc321803f004e 0x15e437b87308097 0x9e013803f0096))) (q (q (w 0x23a201fc5fb121d 0x257a025c95d0d7a 0x130446f404d825e 0x1a3464d408791c6) (w 0x9c32f801c8227 0x1acc448412f936e 0x178c35e88e482af 0x4be328812e82b3)) (q (w 0x251a0e8c3951041 0x192461442098bc6 0x2c00684eb0447 0x4bc2c7858d0612) (w 0x16342c784eb1a0a 0x1af43d7422d825e 0xac329825d0553 0x2c006822d003a)))))) (q (q (q (q (q (w 0x16342c7812f0612 0x28f4331422d804e 0xb5e2b68c2c8597 0xb2a184c5f5007d) (w 0x133c1044353807a 0xe5e2fb891086d3 0xef6007800d00f5 0x25921cbc5f5072d)) (q (w 0x19241e8c397007e 0x40e32e810287cb 0x2443438353176d 0xe1c28e86070f6e) (w 0x9c0978103020a 0x8b432e807d0c92 0x59c2ef435387ca 0xef408280e905c6))) (q (q (w 0x1a143408649025e 0xd4c23b83d708f2 0x71459443878cba 0xb8c11a816102ce) (w 0x40c08280e9090e 0x11dc3428649025e 0x59e1c3835308f2 0x8d619e8acd05a9)) (q (w 0x4bc32e800b0205 0x40e0b3833d0c92 0x4140c380c51545 0xce4120865d0126) (w 0x24e097810304da 0x12c04985f50099 0x1aa026c0930c92 0x1ae1ff8719016e)))) (q (q (q (w 0xc401684a9106d 0x2c00782a88127 0xca4199825d001a 0x13437786e70cba) (w 0x25e4081c12f045a 0x193c43f41678cda 0x178c4aa86eb05de 0x564097810302ce)) (q (w 0x5660818e3f0206 0x97637582ef1bf1 0x5645a0816712ca 0x782081c103025e) (w 0x40c0d4415983da 0x30461b404d809a 0x19ec2e3882482cf 0xaa60818cac8353))) (q (q (w 0xb5637386490e2d 0x136081804d18ed 0x2f0a194c64918d9 0x1ccc390806b016e) (w 0x40c194406b808e 0xe1e357851086a7 0xf96468828d1179 0xd4e1a98649070d)) (q (w 0x1341a9833112f1 0x57c0d9404d845a 0x13415443319006 0x3f2026c10318ee) (w 0x13602681038c86 0x2152154c06505a5 0x34cc154806d0c26 0x2e419e81051666))))) (q (q (q (q (w 0xe2a154c6591412 0x311443f42d38cb2 0xe1e321897886a7 0x27cc3aa89030901) (w 0x29444da87528717 0xfd60638a0c87d7 0x414238851d0122 0x1340c8866507d6)) (q (w 0x73a048c22d025e 0xfe619e8acd001e 0x145c00a84d31059 0xb541f581050f6e) (w 0x11c403e83f9004e 0xb56026822d025e 0x4140bb80150f6d 0xb5433286f90be6))) (q (q (w 0x1f41fc86e70122 0x11c4097822d004e 0x2c2f9407d809a 0x2441e983f48123) (w 0x8b40c8866508e2 0x16ca0bbc12f009a 0x1d4c1e68e450d7a 0x1f4238817707ce)) (q (w 0x13411681910cca 0xd2c3a94177825e 0xb56238813d0272 0xfd201fc397007d) (w 0x244324803f079a 0x8b4026812f08e2 0xfc03e8318807f 0x11c404882d502ee)))) (q (q (q (w 0x1f6116804d025e 0xe1a048c0c7183d 0x197401fc07d007e 0xfe01f864f12f2) (w 0x282403ec1050f6d 0x5de23883d507a6 0x19942fb83c91221 0x5de4b282a902ee)) (q (w 0x12d42fb84e51221 0x974238896502ee 0xfc026812f045a 0x257c01f809b02ef) (w 0xfc09782d3007e 0x313c012417782ee 0x17dc0488910804b 0xb540c8896508e2))) (q (q (w 0x8b4026812f1412 0x1341168bbb007e 0x399a026c10302ee 0xfc026896b02ee) (w 0x1b5409b8c9c807f 0x2cb41eb404d900a 0x4e41a5865d08ee 0x194c4da82d50d12)) (q (w 0x8b437486e7003a 0x2b0209bc027007e 0xef416585df0d02 0x2c250800d05b2) (w 0x1974324802b025e 0x9c01f801d045a 0x298c1104177826e 0x1974344802b025e))))))))) (q (q (q (q (q (q (q (q (w 0x804013801d0ca6 0x1ba437381770682 0x17aa097c22d007e 0x11e423b806d026e) (w 0x740bb8649025e 0x132110c027007e 0x2d1c110404d8d12 0x1342a18cef08ca)) (q (w 0x1b9c324812f08ee 0x8b432986e90cba 0x4dc013803f003a 0xfc0158cad02ee) (w 0x106c205404d804e 0x2c3db8ac10016 0x74329804c825f 0x1e0a01fc03f004e))) (q (q (w 0x52c5c0404d8b1e 0xfc37b8978826f 0xcec37341778cbe 0x5de0bb803f0af2) (w 0x15e4328865f1be5 0x5de0bb8cad007e 0x31b2110c21d15cd 0x8b601f86ed0dee)) (q (w 0x1b9c0bb85f50469 0xfc2bc86490cba 0x19f43d58d8a846b 0x14e45b28139193a) (w 0x97601f85790dce 0x79c28c87ab071d 0x8d40058ac715ae 0x14e40bb85790cba)))) (q (q (q (w 0x2b5a0f3c25d007e 0x1454647867d059a 0x15e43738539087e 0x9740bb8d05007e) (w 0x193c682423583ce 0x15e40f382351be6 0x79e12e8177007e 0x8b40f383291a05)) (q (w 0xfc37b851083cf 0x227a116c1e70d5e 0x1eba11ac95d0bf2 0xaa6007800b001a) (w 0x88a166c60111e1 0x1974007800b001a 0xce4373422385de 0xbbc1118d0485a7))) (q (q (w 0x25e216ac22d02ee 0x8b411182d50c9e 0x34097422382ee 0x4be01f8579001e) (w 0x79c36082231959 0x88e32e897883cf 0x257c01f86ed0135 0x974656409b83ce)) (q (w 0x5dc504809b05de 0x19b4111409b83ce 0x193c04d41778136 0x26e0f3817712ca) (w 0x5de57b8bbf0dad 0x6ba04dc1030135 0x542e285df1c72 0x2f9c32e87b70696))))) (q (q (q (q (w 0x194c60c86f30cbe 0x26c0158579003a 0x29fa0d7c03f004e 0x11e435184f50756) (w 0x33ac0d7867d08ee 0x197c1a1865d0c92 0x9c01586f3003a 0x6be01f809b1832)) (q (w 0x1dd40f3c6810bbd 0xac1008a93025e 0x7432e865f0ca6 0xfc2bc86f3004e) (w 0x26440f342018136 0x6bc026812f0eea 0x197c01586531832 0x1bcc013801d0cba))) (q (q (w 0x9e100809b007e 0x25a401fc6b512b9 0x17d435a896c809b 0x26c2fa895e8137) (w 0x26e013804d004e 0x4be2fa80270099 0x24da026c5f50099 0x9c47041af85ae)) (q (w 0x8065f481e790a2 0x88e1da86711359 0x8b621c84450b7d 0x97636884210b81) (w 0x2fc16ac14b1589 0xf6c00980d085af 0x109433c897885b3 0x5f40cf81c685df)))) (q (q (q (w 0x25e20cfc03501a2 0xca656e8319845e 0xca41b68b4f12f1 0x1cc0684329845e) (w 0xe1e11f82390366 0x6cc03b807305b1 0x29441e1819e85b3 0xb6415380c10346)) (q (w 0x724401815f070e 0xca615e803d0652 0x31c01a8a6d14a1 0xca406183c9078a) (w 0x16a194c2bd007a 0x10741c3c3031706 0x2c341f883ef029e 0xdba1c7c2bd007a))) (q (q (w 0x1cc11281c910da 0x9ec0d9439780ee 0x9ee1cb81c906de 0xeae29485211285) (w 0x8bc0e4821b0365 0xf4060817d12f2 0xfb21dec4fb057a 0x25e401e845b0652)) (q (w 0x13ec1de80350742 0x9ec181817d01ae 0x8bc57a880302be 0x25e406c82bd007a) (w 0x14a40b5432989f6 0x25642f1896a82d7 0x1b461b871c877b 0xf5632e8a51017e)))))) (q (q (q (q (q (w 0x6ec1bc86e306dd 0x2d1406c839707aa 0xf5619482bd007a 0x24fc4a5818f1261) (w 0x24cc0c7894c87af 0x1e3c1eb85f51282 0xf5e638816b0fa2 0xbc401380b50c92)) (q (w 0x12fc1ea82e5060e 0x139419484f109ee 0x8bc1eb43d589f6 0x200c172830705e2) (w 0xaf401383d504c2 0x13dc27d84bf016a 0xf5627284f101ae 0x2d4117851b07ad))) (q (q (w 0xddc628871087b7 0xf6c0e481a50692 0x2a8425f82e505e2 0x6ec3258d888693) (w 0x994528867b00d2 0x29cc1a48261072e 0xb5c0608099012a 0xe842118035047e)) (q (w 0x139427884f709f6 0xaf401e8b4501b2 0x1a606b832907aa 0xf2c04cc45307d9) (w 0xf1c0dd85de8693 0x4f40368c3706de 0x9841cb8a51017e 0xaf401e8b4501b2)))) (q (q (q (w 0xf5a1bbc0d70652 0x10541f6847708b6 0x2fc0368c37078e 0x8940e44397816a) (w 0x1a41a441a5834a 0x1c421ebc329007a 0xeb41bc83ed08ae 0x344009823f14e6)) (q (w 0x69452883cb1536 0x1a0c66c43ad8606 0x9840dd85df0cf6 0xf2c1eb8303075a) (w 0x13c427b84fb14a2 0xf5406b80d909ca 0xf415e8329034a 0xc0c034839681af))) (q (q (w 0xddc172830705e2 0xca45a280d700ea 0x13ec27b84f109ca 0x1a615e803d097e) (w 0x10741818de500b5 0xf1c05683f107de 0x4f40a5806d161a 0xf45a28069017e)) (q (w 0x10e41f840bf857a 0x69405f8a510796 0x2fe03482bd007a 0xc0c02d822904f5) (w 0x26a206bc08f0742 0x29ac006819f0792 0x84a06cc01502fa 0xf1452880d1044a))))) (q (q (q (q (w 0x23c06b83ef0786 0x29c05680d301b2 0x1a415e803d0162 0x12cc0e7408f817e) (w 0xb6406183c50962 0x200c0e4817d0346 0x2fc15e803d044a 0x722068c069071e)) (q (w 0x3040d980d38632 0xf241e1819f0022 0xe3c4f880d114a2 0x1a415e803d011e) (w 0x27c44bc408f817e 0x83409e825f14ae 0x2c3401e80bf018a 0x23c03482bd0296))) (q (q (w 0x30400a89ae8183 0x1d4063814b0102 0x2fc034803d011e 0x2061d5848280d3) (w 0x2c32047cae11769 0x2fe15e80ad029e 0x16c060c1810315 0x1654013859881a3)) (q (w 0x35c23984b881af 0x3cc05889a881b3 0x62e01e82bd00d2 0x67e0be8c630019) (w 0x52c53b80d90315 0x363c01e80690a26 0x29c53b80d7033e 0x52c01e82bd01e6)))) (q (q (q (w 0xf421b80690a26 0x57c1e1803681b3 0x115c0e4880307e2 0x25e415e803d045e) (w 0xf415e80f3014e 0x302441c418b80d2 0x292c55c836506da 0xaf401e818b1612)) (q (w 0x1a4289814b049a 0x114c068418b80ee 0x2fc01e83cb07e2 0x3640348a690316) (w 0x12ec1e28d5e81a3 0x8943ba81c88317 0x67c01c800f0347 0x3cc05380d10296))) (q (q (w 0x1a4289803d057a 0x1074115805a8367 0x8363f183ef0d3e 0x2c40d2800f1351) (w 0x52c01e82bd01e6 0x6cc06880690a26 0x67c0c581b3041a 0x29c0a580d901a2)) (q (w 0x3cc53b80bf0a26 0x2fe03482bd007a 0x2bd41f683a1006d 0xaf401e822f08b6) (w 0xaf401e822b00b6 0x2fc27d897901a3 0x36601e82bd033e 0xf406c81a30015))))))) (q (q (q (q (q (q (w 0xcc40e440d9857a 0xaba0c5c2bd007a 0x200c0c5825f065a 0x1cc05f84fb0632) (w 0xf415e814b01da 0x53c562419f80d2 0x68e03482bd015a 0xfb4508836105dd)) (q (w 0x2b1418c84530316 0x1a415e803d070e 0x36403b80bf09f6 0xa720d9c1a3033e) (w 0x291412f80d10e22 0x7240c5880302be 0x1a415e803d0632 0x36403b84f709f6))) (q (q (w 0x38405381a3033e 0x343206cc0bf0366 0x57e4f984830bc6 0x128c2f1856b12b5) (w 0x67c0af878c833f 0x11ea0afc6390412 0x25ac4a68c750a5e 0x24ca0afc15f1246)) (q (w 0x62a0afc15f1636 0x8bc0af8a450ca2 0x1a406c83b112f2 0x13c427b84fb097e) (w 0x200a06cc0bf09ca 0xaf4562826106ce 0x86c0c5415f80d2 0xd740d9ca11033f)))) (q (q (q (w 0x6ec03482bd158a 0x83606c809f02be 0x67e0348a45033d 0x27c0af81bb0365) (w 0x2620d9c06901b2 0x6cc43680998786 0xe1c01e80370742 0x27c562814b0346)) (q (w 0x6ce03482bd01b2 0x2661d08099001d 0x57c0be81b301a5 0x27c01e80bf09f6) (w 0x25e2069c2bd01b2 0x21420afc0bf09f6 0x8640c541b3820e 0xef40d9810d1446))) (q (q (w 0x9940cf867d013a 0x57c1178af5041a 0x2b140a580d3047e 0x1a415e80d9013e) (w 0x34e05f84fb0346 0x3704135841f0aad 0xaf411783130736 0x68c05f84f109ee)) (q (w 0x1b6206cc691060e 0x1a44183841f0842 0x34c06c815e821b 0x52c04c817481a7) (w 0x29cc56282b1047e 0xc1c03482bd007a 0x1a0c342839281b3 0xf1c1d083ec82bf))))) (q (q (q (q (w 0x43406c80a702ea 0xaf401e8b45034a 0x68c060805b01a6 0x2040b5892481b3) (w 0x1ecc3d887850f9a 0xb9430e81850cde 0x2964131821f03be 0xaf401e8b451006)) (q (w 0x13dc4c980c101a6 0x12fc27d84f101b2 0xccc388410d817e 0x97c0dd836f06f2) (w 0x19f423b85df021a 0x171404c843102be 0x36415e81a509f6 0x111c27884f70596))) (q (q (w 0xf406983ed0842 0x27c0d180c100b6 0x26416a80bf01c2 0x2fc27d80691856) (w 0xaf401e8b45034a 0x68c060805b01a6 0x3861d08c2a8133 0x38404c83c71855)) (q (w 0xf45a280bf09f6 0x30402d80d3057a 0x197421a40998346 0x29c16b800b01b2) (w 0x34c15e81a50132 0xf1c6fd4099807a 0x52c07680a701a2 0x27fc401864b0942)))) (q (q (q (w 0x6945a28099045e 0xf403481a301a6 0x29416b4069857a 0x6840c44099857a) (w 0x8bc15e89ff1006 0x31ea05fc03d00d2 0xde419987050c82 0x7ec0f681f9037a)) (q (w 0x200c250814b017e 0xaf40d2822f13fe 0x1f0424140bf807a 0x17741f640c19246) (w 0x62402a80b30a96 0x379c09e84f101da 0xd840e488030942 0xaf40d2806906be))) (q (q (w 0x32f434c40d1807a 0x1eec3ed86df12da 0x128404c803681a7 0x71c1148188806f) (w 0x38b465b40998392 0x34c4f980c10102 0x1b5c28c8993163a 0xb2c1f6842508ce)) (q (w 0x16c05980130bba 0x27c09c8141062e 0x36624289268103 0x1ef434c84851161) (w 0x27cc06c86df0fba 0x27cc06940d981a6 0xe5458e80d90182 0xf1c16583ed0a32)))))) (q (q (q (q (q (w 0x2fc04080370246 0x34455c81a7062e 0x27c09c81410666 0xc9c09e814b01da) (w 0xaf40d280990942 0x624401835b007a 0x7e41bc403780d2 0x52c01b82291006)) (q (w 0x69403480990942 0xde068803d057a 0xfc46f383c71895 0x139427b80368103) (w 0x69404084bf09e2 0x35a01bc03d057a 0x1d4427e4081827e 0x1b4417f83c08183))) (q (q (w 0x148449240d18da6 0x34e2948943129e 0x36636a86310781 0x70a070c5fb12d9) (w 0x1adc49e410d848e 0x174c468416b8d6a 0x5d65e088fb117a 0x6164a186211279)) (q (w 0xb8416d8139188d 0x67e35988ee8313 0x11ac6628d431981 0x68e3258a508343) (w 0x1ab40cf802b1441 0x235c01388ca833f 0x9c44441b38d62 0x357402d41bb90de)))) (q (q (q (w 0x4942e484230706 0x31c62841bd8ea2 0x4fc25c41c396ce 0x19f40efc44518b6) (w 0xf345098bad0cf6 0xa445af41ed89c6 0x23e0478c38841b 0x84e279868b0fdd)) (q (w 0x73a10cc5e31411 0x73e61f876f08e2 0xcc2658bdb1061 0x34007800b0072) (w 0x9861c685de843f 0x12fc130821f1851 0x34528800f0072 0x396a10fc00b0942))) (q (q (w 0xec2fb86f30d3e 0x19ec3518033002e 0x2c006803918b6 0x131c72d427b801e) (w 0x1c2433a887307e2 0x316c33d86a304f6 0x98461f821f0f8e 0xe40198a510942)) (q (w 0x12fc006800f0016 0x1df2130c0a1043f 0x87c43f85e70426 0x2c01c80331352) (w 0x396c25f800d001e 0x87c43f821904c2 0x1a3c2a484968433 0x98622c884c843f))))) (q (q (q (q (w 0x20042a481fd0259 0xac62348410853b 0x2f6a033c54900cd 0x136415842cb89ea) (w 0x280473086ce8563 0x3c006800b0066 0x138c4d442d58942 0x177c33d875e85af)) (q (w 0x3c00580390942 0x28612780a1001a 0x28437e86f10701 0xe401982d68143) (w 0x396c006800f0016 0x26a472d424f8142 0x2c01c80330142 0x396c27d800d001e))) (q (q (w 0x1adc62942d78142 0xb5c0508e5b05a2 0x4540848e6e85b3 0x11ac0058a9f092e) (w 0x294424782028213 0x3c006800b0066 0x45408481a0822b 0xb643b7846b0236)) (q (w 0xb441f78c53074e 0x35c16b868b09de 0x28472d82cb05aa 0x3c00580390066) (w 0xac412740a1801a 0x3c006800b0142 0x34007807b0143 0x2844fb407b8016)))) (q (q (q (w 0x426007800d0016 0x2c00780a117e9 0x13ec72d4115801a 0x13ec34f411b822a) (w 0x3c00580390066 0x396c2ce80a1001a 0x4246cd4115822a 0x1ee27a807a8213)) (q (w 0xafc34589a90d9d 0xe401986ab0d46 0x1c34006800f0016 0xe608a88730236) (w 0x21fa08dc0a104f5 0x28400b811b0bda 0x5e006800b001e 0x934161826f1925))) (q (q (w 0x34005803314a2 0xae4353411b801e 0x1df408d885f1612 0x3c006800b002e) (w 0x1ec08a88730de6 0x324a00bc11510e6 0x2944161826f09f2 0x34005800f0066)) (q (w 0x424126811510e6 0x1ec37f8e6e80f7 0x5c629811510e6 0xcc15c87c8802f) (w 0x284007800d0016 0x42400b885f0072 0xe614980d8802f 0x1ee72d801705e5)))))))) (q (q (q (q (q (q (w 0x262050c2cf0db1 0x2c15e80330942 0x1ea019c00d001e 0x73a019c03300d2) (w 0x2c2b0856b0aca 0xa1203dc00f001a 0xc5c18f87ff0eca 0x12840058d150dbe)) (q (w 0x1b6c528800f001a 0x86455d40999026 0x341206cc0171412 0x36411887651846) (w 0x3c006800b0ffe 0x282401986db14a2 0x1ef453780d9802e 0x204c10c80990fba))) (q (q (w 0xcc03d80171412 0x282410c869880f7 0x204c06c8291002e 0x36600b8a090066) (w 0x42632086b50551 0x19f433f8aeb0e69 0x158435b87490ede 0x2c35c80990eee)) (q (w 0x5da08ac00f001a 0x158435b876f0a72 0x1ae404c81150eee 0x2c38181090cd6) (w 0xcc36d800f001a 0x1ee43eb807b10e6 0xec334407b81b2 0x2c007807b0db6)))) (q (q (q (w 0x34201dce6f001a 0x190c1a940398072 0x2c35d82a90ca6 0x9c438800d001e) (w 0x5c504803b18a6 0x2e00b8a09130e 0x1ea2006c68f0539 0x156200bc72514aa)) (q (w 0xee2498497084a 0x1b9a03dc077068d 0x2a04cccc7088a 0x178449d40d18682) (w 0x42632c800a81b3 0x208a08ac2bd1449 0x46e016802f04ea 0x3242818135144d))) (q (q (w 0x2a0bbc03d0eb6 0xcfc1a081a18cba 0x80e276821e839f 0x7ac11942198162) (w 0x125433e849c8463 0x1934325800a8467 0x55427b8512849b 0x9be2fd8914849f)) (q (w 0x2a07dc0fb0a35 0x1b6036807100de 0x23aa037c5f5127d 0x11dc03640718bea) (w 0xc9c005427b88f2 0x195432b800a853b 0xac619382da8553 0x316a15cc13f0fd5))))) (q (q (q (q (w 0x1c3c2de42bf888a 0xb460ee8dbe8597 0xb6a16ac477140d 0x1d8c1dd42d785ee) (w 0x164c00542d98056 0xcf419d800a85df 0xc0e5e6893885e7 0xd1a18cc6b71229)) (q (w 0xca617082db0272 0xc662fb8319120d 0xc6449f86b712d1 0xeec16c86e90dfa) (w 0xeec3448b0f0056 0x242a16cc2c30056 0x308a00bc955002e 0x1dc1a243199312))) (q (q (w 0x3934659432d80ea 0x2bc09284968663 0xd1619a844a8677 0xd1e23a847300d9) (w 0x25b21a9c43f0c31 0x8ec170435b9ca6 0x1ee03a807a86bb 0x1d221afc6ff1009)) (q (w 0x191c00543658d1e 0xaac62f43678c8a 0x347a1b7c1a7049a 0xdbc19b88ef0f2e) (w 0xf1c48a80e1049a 0xdbe0d385c50bbe 0x2a9461181671331 0xdbc5b782ab034e)))) (q (q (q (w 0x926124806c82cf 0x35a1b7c5850015 0x160c1b74377888a 0x8f411f806c86df) (w 0x8fe0568b84847b 0x2c8c2b580271185 0x13dc2e043819166 0x1adc453438382aa)) (q (w 0xe3635688a6870f 0xe321c7c6b11131 0x1ab4452438d804e 0x2234545889105ee) (w 0x2cba1cac027114e 0xe5462c8105049a 0x2234545889116d2 0xe1a1cac0271152))) (q (q (w 0x6c644c81b110c2 0x76c1c3c6bb113d 0xe5414381b0872f 0x7741c341b19152) (w 0xe5444c83970362 0x6c4153824c8363 0x22a4446824116d2 0xb5c35888a48363)) (q (w 0x22a412083230362 0x6c61ca8899111a 0x22640d886bf1121 0x1c3c1bc41b1872a) (w 0xccc00542a782aa 0x77c4d343878dce 0xc420efc4e3079a 0xd8c0ce82d915ba)))))) (q (q (q (q (w 0x388c2a68551083e 0x1bf4352812500b2 0x13ec6b8419d8d12 0x16c0fa86790b5e) (w 0x1b4c09286a3033a 0x67637e86890da2 0x304c47386bf1279 0xd6065803483eb)) (q (w 0x258a065c6510015 0xd8e0b589450d76 0xe56328836f0321 0x29f204ec09d00d9) (w 0x18a43da43978c92 0x3420cece57033a 0xe5632783950ca2 0x395c0ce83971c35))) (q (q (w 0x1bf434486a309f6 0xe5e1f18378833b 0x1ea21d0c54d069d 0x196c00543ab8a42) (w 0x1aec4ae43ad8cb2 0x118a1dec93f0777 0x25408543c38266 0x85c4b882e30602)) (q (w 0x11146f48665178a 0x85e120833905a6 0xb4e5788a0512c1 0x2e7a180c33d0015) (w 0x6741de86890ebe 0xf161b182d30dd2 0xf1435d8b2d04b5 0x1ba40ce83bd0d12)))) (w 0x12dc36305a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,30830375736082308503060484),(2,9445872493556225515707),(3,1387139475112747028),(4,1040437629345521833),(5,13825851550),(6,1148557008301629613),(7,113262785314974),(11,594280739470767423107560603733),(12,206722749636664),(13,11806208974138999431207),(14,136904634491092),(15,210470662604424519479910858758),(17,1139544861915750593),(18,9408879927315576275103),(19,2089179),(20,11363464596172608692259),(21,136903896236219),(25,927847637788729502),(26,873798943896756375),(27,571991169893429535729608106146),(28,9445872510601206177979),(29,604186376143618027993171329179),(31,131957099847792),(35,14610163604140780027908),(36,1139541013624791229),(37,131957100331120),(38,139654084771961),(39,12618036870511374032969),(40,1080969476504428716),(41,8892398120349648781472),(45,13691617436),(50,76473229078274965308424379),(51,77380587606848380216287445),(52,110513872085161),(53,2096685877483642310338304965106838032386533840699581841412),(54,13020446866),(55,131956026056794),(56,136351925018682),(60,58492846981491014125376546817803092000),(61,1144028117692047542),(62,579423041849166354041236054175),(63,2292152470062705267505270049783812),(64,1008928926440472727),(65,954862087989067925),(66,12618144956902162472982),(67,8265105217602691178554),(68,1252047977422446613),(69,12617996333166656446483),(70,855785096552456355),(71,4464535452037144838166),(72,999917328870744223),(73,188030850367495),(75,8670960626971926872218),(76,9445881497456609804470),(77,136355549888731),(78,63475763668198435427893396),(80,9335151508813493272732),(89,954862087519248530),(92,8670969634170376511647),(93,1252030385236402194),(94,1252047977422446610),(95,8892371088305114587305),(96,9445872497955345768629),(101,140203907465374),(102,77077544364569200174243894),(103,13423149177),(104,1148531167496429742),(105,1135030266031145053),(106,855784546461073557),(107,1008928926440472734),(108,126458467852378),(109,76170997605355808047456415),(110,1720444883154165822),(112,139654620758089),(113,1116998272919437369),(116,70729318639943150436868250),(117,11275329595),(123,138553901154377),(124,14020088505352482988085),(125,8117553796212875059357),(126,140204377506027),(129,17114792171),(132,140203504550046),(134,846779545894019226),(135,76472601789873624123146395),(136,106389051217824414873919509),(137,16711753909),(138,9445818439365110866080),(141,170436516577287),(149,7932928714643804070051),(150,9408979022453854183644),(151,131957100601465),(152,128656283213930),(155,9445602264932790116511),(162,106389051217826615440973855),(163,96717644530288698296041501),(164,990912328639266975),(166,131952670613616),(171,102265856696360),(172,1053937981793280162),(173,139104932602040),(174,1342104577746755623),(175,909835989534924979),(177,7859218291844841652372),(178,128657222787158),(179,9372031483960523825278),(180,959366238378991780),(181,15705260159),(184,106390158035981836896362576),(186,767599600001783245966729412630),(187,4543794606302456801369307429134505),(188,1387144423116546093),(189,71335294173751263377039523),(193,9408979020803512901819),(194,1135035763588440154),(195,70729171052474814881349786),(196,76773873942032803559784618),(197,69520651088253604238573737),(199,12618009845614873600022),(200,1148557009375445182),(201,140204444647649),(203,139654621249656),(204,1080973874215321658),(205,8634080632029593223327),(206,16980582641),(207,1144052860529049725),(208,140203236114590),(209,1085494515467534487),(210,8523265057948710543496),(212,69823841733316148160954516),(214,8523364145387386757278),(215,846827761556519607416551563295),(216,810740300024061992),(217,100064014868534),(218,1144050657277575288),(219,8707921672961711882405),(220,9335151512113102201052),(221,8456454161),(222,1058467421688979645),(224,55617229322867031479206024),(225,1085494518219423945),(226,905320293467472036),(230,15033917536),(231,140203236253879),(232,1058466322244460613),(236,103065095523208642578538569),(239,9187519004480523354313),(241,1085478023397236905),(242,96725429056287803458363437),(243,102262970728506),(244,140754468823221),(246,1153058409308414153),(250,15705260218),(255,900819993112813625),(256,12483272762),(257,1139534415078768788),(258,1396146674501820463),(259,855786745484386458),(260,126458870571104),(261,77378373745328265700458671),(262,13872496532316513378359),(263,9003002017000365596873),(264,15436677241),(265,16711852201),(266,846779546229661850),(267,5192928284428276754220142040670391),(268,1139534415078768821),(271,9335065929974743187604),(272,1153061707440644271),(273,1139543211641577660),(275,8892159406476499427464),(277,8892159405376853581960),(278,1153045214162182304),(280,1080961229026320552),(281,990910679573102740),(282,131957100183658),(283,140204444623061),(286,13020602547),(287,8154433759266351587464),(292,106665178718370),(293,959377234837668009),(294,16175128734),(295,1013420430030348438),(297,130305551278274),(298,1139543212782231701),(299,140754200461537),(300,128656686538949),(301,16712024282),(302,633901773675229864890847568032),(304,68010047306142167665787016),(307,64383085249239957565005972),(308,9003006503005659103389),(309,9335137998563561709737),(311,139651399532665),(312,6288106579833246423264789705187365),(315,93696215424967663082061846),(317,14698569890),(320,38386973837479376612499511),(325,9150395774467387613225),(327,102265856598074),(329,1139541013624758459),(330,140754200207561),(332,1693419986250801193),(334,927847638929727662),(335,1040432131384615062),(337,138554572603516),(339,8892344059559652294832),(340,15772475550),(342,1035933479492067385),(343,7121298999746992873631),(344,7121289991998116544671),(346,9039904515644030443671),(348,552186547411574018525864583304),(349,139654084231294),(351,1040455773703422110),(355,139654890127472),(356,67707815756651370304929928),(357,72846082666534654589804701),(358,900825486711464000),(359,139104127639708),(360,1058449279075770522),(361,16913350874),(362,1058467972921188506),(363,9334921800491271078058),(364,9187487476534151176361),(375,1148540514956066990),(377,140201558532283),(378,112163139592379),(381,112162871140533),(384,1148531167496462510),(385,15034171488),(386,1098984424098562205),(388,16107765881),(391,1153060608600146101),(393,1139544862318354625),(396,8523287575947384266902),(400,11437553318590417379366),(404,628931575333132726761755623594),(405,869295345141883030),(406,1144028117692047546),(408,9372085537055482126462),(413,9002984002601855983773),(418,8670811988391068295322),(419,14430134434),(420,8523328119890110873736),(421,8634076146023964139674),(423,139101912703165),(425,1062978719843999914),(426,8523301092793513304232),(428,139104395894977),(429,139654621610110),(430,846779546430947482),(431,1139547610761928924),(433,17047568602),(434,1139543211977121979),(435,16175161502),(436,1035951067718426709),(439,140202833862830),(443,123160269340830),(446,12617996333166656790595),(447,569483248557709473859642834972),(448,963869282814124084),(449,9445746396615688134849),(451,9445881505703886594222),(453,69287875479875414630545204979186139142),(454,120407798554664),(455,119858042740776),(458,1148557009375469751),(459,633901773675301907639599300784),(461,139104396091548),(464,1139534415615500477),(468,112163609419970),(469,1531277205727518793),(470,17114685598),(471,1040432131183288470),(473,1067481769648562348),(474,1153060609002741948),(475,9298122893429356421191),(477,131957099724891),(479,12027736546106405347394),(480,139103322218668),(481,5192891137763953291644848660013215),(487,1144046262452601023),(488,16644964552),(492,1153061707239137467),(494,139103053717676),(498,8855256909476933795897),(509,77380587498733948391211069),(511,14351918195407746891782),(521,12544330956260780974100),(535,579387977797812130688010534940),(539,1004421478052601992),(544,1148557009375371445),(550,106389641527148872808988749),(552,12396716465226540220488),(560,1008921229322191048),(573,28413151358217949832331284),(599,626471412470885137752549335188),(616,1008922878186299481),(622,77380144799411771564171424),(648,131957099798634),(649,7969898769481842557078),(657,14094366420192233250910),(659,12544195846072802320452),(664,12544222867670566346781),(675,123709890928812),(684,112161730027669),(717,3449143),(720,9445872510601205874844),(723,12986944728738331992096),(728,6789212563826609037448),(744,139101912670389),(759,27808540860932401333182484),(771,9039904515644231999642),(774,16913219711),(786,136905573867689),(787,106389051217824416216391709),(795,138554573168874),(796,126458065264724),(798,11437274093764252966950),(825,1153060609002791125),(846,1153061707239186583),(865,128658296528998),(866,3547447),(893,140202833617055),(909,76473229055746519663403162),(911,14499483139698522718212),(913,14794631044877875544068),(915,1040453574143418569),(918,3547457),(921,14315015698961427202052),(923,3514711),(924,3416411),(925,7084401006900703273116),(926,3481959),(927,9445872510601608790203),(928,3186967),(929,3186987),(930,3219787),(932,1139544862318403771),(933,3350807),(934,119857573224594),(935,1099007515789058211),(936,15906611389),(938,3416373),(939,3449141),(941,999917878962176183),(943,140754200461481),(945,140754468937897),(949,1062978718233223331),(950,36573252940546272940818452),(952,3187015),(954,13825794206),(962,3449173),(967,3449175),(973,139654621511800),(976,3514721),(978,3416421),(979,9003002017000365564052),(982,3416427),(990,3449209),(1003,3383679),(1009,69521204585165703364550792),(1010,1139516821147672730),(1011,8523188488507969790088),(1012,990909030104375477),(1015,136905573990569),(1016,819721658540924933),(1017,8154005864518749978644),(1020,124808261599429),(1022,1062978719441445059),(1024,1148557008301629628),(1031,8523413681684753039529),(1032,140754200223913),(1038,136905372737705),(1040,1058466322244468931),(1050,14631256189),(1054,7010605019007691284634),(1058,1139540462862295221),(1070,12618117935304666701846),(1076,12544348973408069525572),(1083,9445872510600199282875),(1085,1103481972586381366),(1089,972891332455989384),(1093,102266125508775),(1094,864790095776915513),(1097,105564391481408),(1108,819754099503210553),(1112,7822239241349198676025),(1173,113811936993429),(1209,1117015867253227609),(1211,136355549855864),(1212,16644964582),(1213,9002857884217955917972),(1215,1008923977697927257),(1218,131956428709984),(1221,8523413693780588945577),(1222,972895731106496695),(1223,1040455772025462947),(1224,13356228766),(1227,14462598659850004201478),(1228,69823804871354847736512678),(1229,9335137989766059327669),(1237,869299194237984922),(1238,1139540462862508220),(1242,140203236319390),(1244,3383607),(1246,1724175665335251888982071854546948),(1247,923343489412317364),(1249,7121289991998116454554),(1252,106398090135931332913127456),(1253,544759813722670512407171031194),(1254,1139532216055341243),(1260,1099007517198532786),(1262,1711436585461579836),(1266,169328549208069),(1267,1080992568866095295),(1268,139104932602039),(1270,1153058410180911317),(1273,3416405),(1274,7379517383580169338937),(1276,1148554810620690556),(1277,4464508415594027458580),(1278,4464526445387645911060),(1285,4464508415594027458596),(1287,1148541614467752086),(1295,1058466323385409690),(1296,17047716058),(1297,869297544769233046),(1302,70729097265500169176367258),(1303,9371950397727291392174),(1305,1697907642959831108),(1307,73752592536779443454714057),(1310,131956429430987),(1312,109414226288823),(1321,127006882062499),(1325,3383639),(1328,1697908742471475270),(1331,9003069580890380656821),(1335,1693419986250899511),(1336,13872496532316647596085),(1337,9334921797192333541524),(1340,1153061707239137463),(1345,9445872510600199282845),(1348,9408979022454189818044),(1349,17047027771),(1350,131957302050973),(1354,9335065933273479258269),(1355,9298154426878924521628),(1356,8523224525002375504008),(1357,8523265057399021838472),(1359,999920078253891738),(1361,1040435979809480854),(1362,8523251547150365376681),(1363,76170591772478738653487284),(1365,12618036868861905264713),(1369,12986944727088997507152),(1372,140754200109225),(1374,16108011688),(1375,139654084739231),(1378,7416419872882147115156),(1380,837761893560393765),(1385,131956831895610),(1386,140754200109240),(1388,3579078225700204445769),(1389,1058449279075893423),(1390,140754199945385),(1391,140754200223937),(1393,77379480572492335677833375),(1396,1153060608666992821),(1398,1004406083547447455),(1399,1153054011597381808),(1402,905324691983769766),(1406,9445602263833815416989),(1407,9445602264933326889115),(1408,131955623403604),(1409,1035950524204638402),(1412,16712114228),(1415,136905573867704),(1418,139649252049017),(1419,102266662019124),(1421,126458199482454),(1422,1144037465285902431),(1423,14631256191),(1424,139654621102206),(1427,1531277205526192205),(1428,16644964520),(1431,15436415097),(1432,131953878057001),(1437,139653412798505),(1440,126458535559288),(1441,968378385838825650),(1442,8523224523902394065032),(1444,9003002018100078592196),(1448,128657827389637),(1450,109963243364404),(1451,9445737374571684036767),(1452,126455917781044),(1454,136355549446196),(1455,1693419986855043128),(1456,36573400640615595303673875),(1457,8892344075504383033537),(1459,1040449725517078678),(1461,118211795779765),(1462,1040449725517078711),(1464,13624737989),(1467,8523395679382683590806),(1468,12544200349672429494291),(1469,16643334151),(1470,16643334161),(1471,9335110967619613073595),(1473,6936804533563641110676),(1476,1053954476615459010),(1478,16711852215),(1479,136905573867703),(1481,16711852225),(1482,1139531116745236628),(1483,9003002018100078592148),(1484,9335043411426850447556),(1485,73752592536779443454697672),(1487,119858042642522),(1489,8523413684433464918178),(1490,16711950529),(1493,9445872510600534991036),(1495,139104932864216),(1496,16980582625),(1497,188574365057080),(1504,9372026958920352137279),(1508,15033426016),(1509,15033409632),(1510,15033172059),(1512,8744603470484557111450),(1515,77380144799410672119652512),(1516,1139528917520392361),(1518,8117553796212875288733),(1519,121510733455532),(1521,1153058410180837545),(1522,1153058410180829353),(1525,14124447072712326717601454937149063172),(1528,113261980008599),(1531,117112149319766),(1533,139101912670395),(1534,9335002860335821774996),(1535,11437553318590484504614),(1536,9408979022453854183637),(1538,1004406083547381919),(1539,9445872510601608790197),(1544,990910129817165945),(1546,1148557008301646014),(1553,8523224525002509721750),(1559,12618117935304666701894),(1560,14647174204573161676866),(1562,9003024534998502178964),(1563,127008827957394),(1564,1693419986183954488),(1568,4464508430438373982230),(1571,1144019871287656606),(1572,139104395993269),(1578,14966841507),(1584,1148519072331514015),(1586,8523301092793580413097),(1592,138555110064252),(1593,5152358511949806598310347851661499),(1594,9372063005311704694879),(1597,17047716074),(1603,9372026976514685665375),(1606,16913350783),(1608,9335151509363249217729),(1610,1117015867253129305),(1611,102265185853589),(1612,126456723087424),(1613,136905573867701),(1616,17047716026),(1617,139654083887225),(1621,1139531116745236676),(1623,139654621692030),(1624,17047568570),(1627,131953878573114),(1628,136355549495354),(1630,9371765743541136859193),(1633,837768498012176421),(1638,579423041886100376784526074018),(1643,9298167937122211668057),(1645,123709890977964),(1647,113262516879511),(1651,73752813897709427480871099),(1652,8707921672961711890605),(1658,122608030015637),(1659,8523251547150365376687),(1660,106664910143639),(1665,138553901154425),(1668,126456320483430),(1669,1062978719843958959),(1671,136355549462582),(1675,9371810779537410564153),(1676,8265105217605241397306),(1677,9003002018649834406045),(1678,139654889685050),(1680,12544200349672429494301),(1681,9298167936026860560442),(1689,1058450378587398298),(1690,8486367065098930667583),(1692,131953610522678),(1694,8338770589565932830883),(1698,136354878521464),(1699,9372062987717371166783),(1700,138554572865660),(1701,1099002567986733237),(1702,1013432526403297454),(1705,138549740404849),(1708,7527140881267734954138),(1715,67103463590368790980288686),(1716,9298023808193998921884),(1717,67405768890801585246396594),(1718,990909030104334517),(1731,999919528095088794),(1734,131953878622320),(1736,9445872506202152771771),(1738,1058458075168858268),(1740,1139540462862434485),(1742,9150512907099087233144),(1750,126457260490810),(1751,9445746381770938777769),(1754,71032472495104188405473458),(1757,9445872506202152861883),(1762,918833841128644764),(1767,9335065931624010555588),(1769,126456052408487),(1771,131956429430988),(1773,9298122900026426335321),(1778,58337681405931763935813792),(1783,8633941017688204460089),(1784,131954281226304),(1799,102265856516154),(1800,846821717296752795736613928982),(1804,136905573982377),(1807,9445746397716005068959),(1809,1153054010590732464),(1818,140754200232105),(1822,1148554810553671881),(1824,109963645952058),(1825,109964048605248),(1827,7969930302378097582216),(1831,136351924936762),(1833,139653412798585),(1834,1135039062928752761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc11a86b50575 0x9c63d8689033a 0x32c401584f304b6 0xc4211ac25b004e) (w 0x96e09081f904be 0x15e02b8a8d1b31 0x391a12fc5f711a1 0x2dc412c8433007a)) (q (w 0xb2605882c8877b 0x30da1e2c6b7127d 0x2d9c0ef80c38186 0x1b542a985a087ab) (w 0xf6e35f88e887af 0xb1c1f1c027127d 0x321a163c9670d62 0x127c2ce856307c6))) (q (q (w 0x47c0fb805a87c7 0x1b4c213837306e2 0x1ff21f3c2f710ee 0x7843a6862f00ca) (w 0x288c046809500da 0x7ac02d83e70cf6 0xdc41b98aff0462 0xb5c3f282f70416)) (q (w 0x91c12440658646 0x13145198c38811b 0x7ae62a8d32812b 0x82e2628a611871) (w 0x42632d83410211 0x42a0a2c5210289 0x4c05940118022 0x2ce122806c8027)))) (q (q (q (w 0x1b2085c46f00d9 0x29c0364107820e 0x2a6054806c814f 0x1b2052c0a500d9) (w 0x2ac03641018202 0x2ae12180b280db 0x2aa059c46d0215 0x4fc15a410b98ca)) (q (w 0x91612083448463 0x3a2123c27b1999 0x90c09540e98202 0x33613680cc8257) (w 0x120210bc027042d 0x1b9a121c3df07c2 0x42432d824986de 0x13940bb41098dda))) (q (q (w 0x178c47241778556 0xd060138cb0856b 0x79a1a2c0271069 0x27c04e41e78a4a) (w 0xdd410e803286e3 0xb2c0a9844516ae 0x18a431a839b0766 0xce117845f0cf2)) (q (w 0x54e0d3810b0509 0x1a3c64887150da1 0x1ae465b42cb8a7e 0x23a432088e486eb) (w 0x23aa1d9c5f50bc6 0x224212bc3b304ae 0x1a2437f85f90ebe 0x23aa1efc62911d2))))) (q (q (q (q (w 0xf7e1ef83e18766 0x2c7c29c835f07c1 0x1a2412b435f87be 0x23bc37683b311d6) (w 0xd14650425786be 0xd040fa434591da 0x95e1a2825703eb 0xd066d68e3d15a5)) (q (w 0xd061a086890689 0x741a08b1f11dd 0x741098e0e803b 0x304187401d91ca) (w 0x95c47140c187ae 0x77e23881de861f 0x23a43448625051d 0x23a47208341833a))) (q (q (w 0xc3c2ce8d23033a 0x84c147430f88fa 0x23b2147c30f11ba 0xa3c474819d03ce) (w 0x1a2c4f681e791c6 0x3472147c30f11ba 0x79c14786ff0de6 0x22440ce8b3083cf)) (q (w 0xd12147c3450426 0x1e740b8430f833a 0x8041a088ec82e3 0x66618781988683) (w 0x23b434486a90586 0x23ba1a0c3410402 0x120401389f302e2 0x113c56c839d11c2)))) (q (q (q (w 0x21c1a084fb11b6 0xa3c46e81e711be 0x2ec4471830f11d2 0x662043c20111da) (w 0x80447686891c32 0xf542388b1e82e3 0x1a8c37488ef02e2 0x23b4344801d09ce)) (q (w 0x203a00ec0870402 0x1c2043c67f0cf6 0x19040fa4071803a 0x2faa038c07111d2) (w 0x5c6209848116f2 0x1c4472801d1c9d 0x554387811480e3 0x6664cc827c822b))) (q (q (w 0xea2033c70300cd 0x29ba0f3c3d30846 0x107c2304201898a 0x1a044c7834684fb) (w 0x31c06182be851f 0x30e14784b9096a 0xa3e2c585870015 0xf34529834716d9)) (q (w 0xc3e19b824c857f 0xd062be85810015 0x1c3c117845f0cf1 0xbbe2c882ee868b) (w 0x1b9a164c2b70591 0xd7e32783018602 0x27e2124c65f0491 0x87466f43a9906a)))))) (q (q (q (q (q (w 0xf5637986e68767 0x64c01386530751 0x108c1f443a9846a 0x8b42db811f0aba) (w 0xcf44c8800b08aa 0x64c34586890752 0x1bcc01383d5043a 0x196c11a411f89f2)) (q (w 0x47e08f819386de 0xf0a116c6430469 0x196411a43a980ea 0x87411683a90016) (w 0x47c27c86f30dce 0xdbc180411f8326 0x19fc34284928327 0xdbe08289ca845b))) (q (q (w 0x145c28d843d0015 0x256a1b7c36f042a 0xf0e2f183a98c82 0xe634486ff0071) (w 0x2a151c6250545 0xcd616d8337066a 0x8f20cfc19f12dd 0x2e8a1aac23906aa)) (q (w 0x23434343d5878e 0x8d432082ba87bf 0x247a15dc8a71676 0xac65043e18d6a) (w 0x2dfc1b743e79442 0xfae13d81070a36 0x9fe67b8bf104fd 0x48407d84070139)))) (q (q (q (w 0x1b5207dc27b024a 0xf5a149c6d10526 0x5121ebc293139a 0x1a4406041458ace) (w 0x52406b85148183 0xfbe08289c281af 0x9ec1238b510a35 0xfd604682e0848f)) (q (w 0xdfa1fcc0271075 0x1a7425a44038bc6 0x10362bf84d5141e 0x2bbc222875100a5) (w 0x232029c155054e 0x6741984411880e 0xaec109819f0576 0x16c2a38a36833f))) (q (q (w 0x25b41e18cae8577 0x67c0704331833e 0x33a466d40e1922a 0xf0e2e484070ffa) (w 0x169220ac19f195d 0x67c590407980f2 0x10761d184988837 0x2212218c5f910f9)) (q (w 0x190421844338d5a 0x124a218cb7d046a 0x179c1bf44358746 0x18402080450862) (w 0xdfe02e805f0086 0x8b605583a30459 0x1a4c0b481811869 0x5f405941818162))))) (q (q (q (q (w 0x1ad4217416982d2 0x11402080430c82 0x100c030805f00ba 0x17402280410086) (w 0x17d443e806100be 0x178c32488748083 0x17d443e80411112 0x10e0b481808083)) (q (w 0x2bd201dc1f10075 0x18cc1a74045857a 0x112019c3450066 0x193c0c94045845e) (w 0x6ea02ec6f70ca2 0x1ba43af405f8d62 0x222402f88850d12 0xdfc42d80411102))) (q (q (w 0x18942fb886680bf 0xdfc42d868910fa 0x10cc0208881033a 0x1a2c1f3404180be) (w 0x250202fc6530d12 0x228a030c93f033a 0x19044ab85e704d6 0xd3c314819d08b6)) (q (w 0x6060ce8d4482fb 0x191c00583ef1681 0x5f4369867f0c8a 0x1c1431486410302) (w 0x5f60ce86430f36 0x1cc03a83350651 0x1b9c37481028303 0x22da081c33d15da)))) (q (q (q (w 0x178442541938702 0xb401884ac8377 0x1ab4429433d8ad6 0x212c1bfc19d068b) (w 0xfbe2f1884e8703 0x20fa201c68f1801 0x15cc2b1819f023e 0x20bc55c881a885f)) (q (w 0x6ea218c5e50bce 0xdfc42b44338de2 0x208a0ddc1bb0866 0x6ec1f7437f851a) (w 0x4ae155812a8377 0x10c2219c65105dd 0x215a0ddc3ef0376 0xf340614345868a))) (q (q (w 0x17e440d85f7105e 0x215a1f7c1bb1086 0x212c37884318d5a 0xfbe273885307de) (w 0xfbc37486b710ad 0x77c2fb882e8873 0x10e441d82350b86 0x210c1f7819d1096)) (q (w 0x17fc40d41df8376 0x7b441784e71c6a 0x77e0dd884303be 0x10bc0f6c3f910ad) (w 0x1e0452d84a5010a 0x212c0ce885310d2 0x130c01680310bee 0x20cc1ce81df106e))))))) (q (q (q (q (q (q (w 0x206c40e884a87df 0xfbc41f85ff0bee 0xe0411b885687df 0x8de2fb83ef1096) (w 0x14bc43485cf01f1 0x20dc5c7868910a6 0x1e0411b882f03be 0xe065c688330f96)) (q (w 0xe0440f8b091935 0xe0611b882f107e 0x47c27a8baf0689 0x8dc4178381068b) (w 0x8dc1a2882e8703 0x63c2b581ec868b 0x63e01680310956 0x1ba441d86b110a5))) (q (q (w 0x15ac25641ed804e 0x20cc14a81ed10ae 0x1d8439b818f0982 0x44c40f828904ea) (w 0xe044118345107e 0x20dc017802d0062 0x44e11b882f03be 0x56c4f482870235)) (q (w 0x128c3ca86c507ce 0xc45c988330982 0x215c2b581131056 0x56e0ef8837107e) (w 0x56c37a82c115a9 0x44c4158237105e 0x44e089882b174a 0x296c0ef833d106d)))) (q (q (q (w 0x56e1a2883f0226 0x9c41d842f0959 0xb4018815b10ae 0x44c52d81df106e) (w 0x56e2fd882e8227 0x30a0efc113109e 0x77c0f6c3cd09ca 0x8de0898b7a83bf)) (q (w 0x131404942759036 0x24e089884f106e 0xa7c0f1864b17e1 0xa5c148881f1046) (w 0x6ec4218113109e 0x207c54d837e83c7 0x78c4158069045e 0x7b401e88371872))) (q (q (w 0x206c4198113109e 0x56c0dd8843046e 0x212a0f1c113109e 0x213c0f182898bea) (w 0x77c04941e38226 0x6ec42187b914b6 0x78c11b881b1066 0x44c2fa884e8127)) (q (w 0xd4126828883bf 0x44c42781bb1086 0xd41558318806b 0x69c2ef8a530b8a) (w 0xeba01ac1bb1086 0x78e0dd88430216 0x9fc67c85c71331 0xf2c1e381e30556))))) (q (q (q (q (w 0x210c0d3810b006a 0x44c427815b0376 0x14188403584ea 0x86434784930676) (w 0x1bb400685491002 0x1924144400589da 0x1cdc256857310ae 0x11ac41d811b0ec2)) (q (w 0x210c016803117ee 0x208c14880930376 0x78e089884f006a 0x20ec32086bb108d) (w 0x9d60dd8843004e 0x214c13fc6b3104d 0x77c13a884a852b 0x214c381867284eb))) (q (q (w 0x1adc41f86ad1076 0x1f14049883714e2 0x213c148811b0d8a 0x46e01a88230226) (w 0x215c08d81ed02b5 0x210c0ef884b04ea 0x46e089884f0376 0x10c10c823b0529)) (q (w 0x24c08d881f03c6 0x20dc25f818e82b7 0x1ab44298bd9172a 0x56c41f86b71076) (w 0xc7c13b87610e6e 0x44c427802f005a 0x207c05880351046 0x30ba017c0930236)))) (q (q (q (w 0x20fc41b84c91766 0x24c018821917b2 0x213c01a88230522 0x46c40f81e30226) (w 0xbc42b80271076 0xc42648c40805f 0xb6089884f005a 0x30c5b581e71821)) (q (w 0xb441b81ed09b6 0x213c04981bb1086 0x8ec13f402d8226 0x214c016883f0086) (w 0x24c08d881f005e 0x213c01a88230522 0xb611b881b0226 0x44c42783590511))) (q (q (w 0xb6016882b0126 0x1ac441d80270861 0x55a016c02d10a6 0x1a418388a505e2) (w 0x22742e283d4805f 0xc605380690bc6 0x22941c68069071d 0x1a4159803114e6)) (q (w 0x1a41c6838e8063 0x2a243208362806b 0x2cbc45086330626 0x1a4182805b0bea) (w 0xacc348826302fe 0xbc0188035114a 0x2c420e402f80d2 0xbc1aa8b2e8063)))))) (q (q (q (q (q (w 0x13c4018402f80d2 0xc611e86850cfe 0x6ca017c5fd005d 0x1afc47740358d5a) (w 0x24e02087328087 0x11a061c0410e3d 0x10439140478082 0x10401683fe8227)) (q (w 0xb402089968237 0x1fe016807e82af 0x7e0168041003d 0x56e020802d0715) (w 0x1ae016804100d5 0x5fe01680411379 0xb6020802d02e1 0x241a020c2eb028d))) (q (q (w 0xdba0a3c93b1556 0xa2c469417188d6 0x25020c7c8a91146 0x24cc63a8563004e) (w 0x41c28d41b3929a 0xbd418a41bb84f6 0x30141fe8bfb0242 0x2f7c0f081490936)) (q (w 0x77e00a807308d6 0x100469980fb00b5 0x78608282dd040e 0xb8c074816d0d0d) (w 0x1d403e8141020a 0x31ea03ec46b011a 0x1f434780e9804e 0x35ac0f0814880fb)))) (q (q (q (w 0x11ac0a0813f02db 0x2720f1c07d011a 0x4f4235874f0152 0x361c046820700fa) (w 0xb120f3c10503c6 0x3be07880ef037e 0x1244244809d02de 0x7e40f3867b0d16)) (q (w 0xcdc193818105f2 0x81c0eb8133027a 0x1f40f18a9f1b0e 0x4142358027011a) (w 0x61c07d831480fb 0x414039820705ba 0x50416a8c7a837f 0x1f400a8105037e))) (q (q (w 0x1a3c11886930cfe 0x5b40c341bf804e 0x8c40df83270c0e 0x414039846b0cfe) (w 0x35620b6c07d002a 0xa3446741bf83ae 0x30120f1c95f1176 0x2f7c0eb8ce903fa)) (q (w 0x2e420385c90292 0x3a405cc07d08d6 0x2fec31a89ac83cf 0x91c1fe809b03be) (w 0x14fc11a8149153e 0x54082846b03ce 0x26e05c816d00fa 0x50428e83910d0d))))) (q (q (q (q (w 0x2e404d823b030e 0x41403e801502da 0x186203ec46b00e6 0xe9c5cc409b8b96) (w 0x5b627882328173 0x3420c3cb171185 0x9e404e40d1867e 0x1a140b440ab8156)) (q (w 0x1fa413380f282d3 0x2c415b84f1007a 0x77e1f1893081e7 0x79e3638d1b059d) (w 0x2e0a036c06d092d 0x2fec4d64231856e 0x8f62348b96846f 0x2c41ee86cb0461))) (q (q (w 0x9c35d8940848f 0x23207ec0fd12be 0x178c49d415f82be 0x74328835e84cf) (w 0x9de2fb806084eb 0x67c13cc6ad1285 0x1bfc5f1427f823e 0xa2627c827f0d12)) (q (w 0x24a42408b1d03b1 0xe743b186e91c32 0x1a243128907099a 0xa2449c869700c2) (w 0x1fbc02f823483b3 0x3642fb890709f6 0x1bc40ec8a2080bf 0x183202fc05f127e)))) (q (q (q (w 0x15840a340d983b2 0x61413a81478ca6 0x277407c86b3127e 0x1e043c28a5b0fa2) (w 0xe7426689290902 0x67c02f8ab9120e 0xbb4144893901b2 0x17c40881d91286)) (q (w 0x23cc02f8ade81f3 0x51c1ec418581f2 0x1acc357801d127a 0x24a4240878114b6) (w 0x13340ec8943030a 0x241c1ce82891272 0x3640cf805f1572 0x22d206cc0f911e6))) (q (q (w 0x17e02f80d915ba 0x17e02f82131231 0x84c02f827f01a5 0x34e34b827700bf) (w 0x1a240698625120d 0x34e5cf805f80be 0x1a5c069806104f1 0xe458f4061833e)) (q (w 0xe60cf82351442 0x22642f386491275 0x17c5cf893f00c2 0x71c0f981c880bf) (w 0x192435a893680c3 0x17d44988641125e 0x8fc16440d39636 0x335a06cc03d056e)))))))) (q (q (q (q (q (q (q (w 0x34c26480f99796 0x51c29f8302828f 0x34c264869712e6 0x34c2648302828f) (w 0x190433a87e2830b 0xb3c36882cb0c8a 0x9c347805500b2 0x35c21b851480ab)) (q (w 0x11ac6558055077a 0x25cc0a3803d030a 0x15625f897f0d2e 0x220c21b83bd0a29) (w 0xe241254185807a 0x61406b840b04b2 0x15407c40d788d6 0x15606984c91136))) (q (q (w 0x16c1f9845b1309 0x261207cc233015e 0x82406984c90c82 0x3e20c2c0d30992) (w 0x226c0a3803d00aa 0x12fc4bf869712e6 0xc0a02ac0d30992 0x61402a83a701ae)) (q (w 0x25fc25f889b028e 0x1a5c06984c912e6 0x1a3c36840558bfa 0x1543478baa81a7) (w 0x3e606f83f081af 0x434046812f021d 0xf43f3410f8152 0x25e465180eb025f)))) (q (q (q (w 0x7dc0fd810f1972 0x1a5c546863b0152 0x15406b87031002 0xb3a075c3a3084a) (w 0xf12075c0eb015e 0x3ac6e78ca30bea 0x15440080d70e06 0x1a3c2a486d881af)) (q (w 0xe6c1e840eb80aa 0x1a5c07580d7015e 0x9844da8b0281af 0x4d4090805b01be) (w 0x1094249846d0b6e 0x7f402d825d0842 0x1b2434785490242 0x3ae34781e681bf))) (q (q (w 0x3fc5ee841102e1 0x1a3c235853f0142 0x23ec14888d0821f 0x4de1998136828f) (w 0x158c0cf802700bd 0x1ac402f41718ad6 0x72635c801c830b 0x5c64a381711259)) (q (w 0x359a0ecc1df1295 0xf7c20386550cae 0x19246a441df8b86 0x8d207bc91301ee) (w 0x38f415141e78ca6 0x3de0f389f901ee 0x354c4b386410469 0x79c2f3895883cf))))) (q (q (q (q (w 0xf9a0f3c213114a 0x149a07bc1e701ee 0x11f41f341e7873e 0x9c0c241f38d82) (w 0xbbc180418583e6 0x6a20f9c6510c9e 0x6a62e385c5014e 0x5de0bb812b068d)) (q (w 0x2af20fbc2bd15f9 0x256437489f917ca 0x2af20fdc91d030a 0x256400b86e91572) (w 0x7ec290818502e2 0x251c013893b123a 0x20f41424017823e 0x27340c141718336))) (q (q (w 0x66e1bb8a788307 0x23520fdc5f911a1 0x34e2104c19d006a 0x7ea109c19d0586) (w 0x7ee161888f0412 0x23240c2821311a9 0x23540ce825e8413 0x61443d8b0f118e)) (q (w 0x61610486971192 0x13cc34581fb0d51 0x1b243fe4185830a 0x234a087c53f021e) (w 0xed20fdc1850bf6 0x61468741838306 0x43c04683ea830b 0x43e34783d70a7e)))) (q (q (q (w 0x1b6059869300d9 0x1dd2104c68f0141 0x84e30c8abf087e 0x8fe02f85f51281) (w 0x24ea03cc34d00f1 0x17c4a085e30c82 0x20409d81708497 0xce4120864f06ee)) (q (w 0x64432780d082e3 0x424124821681a3 0xc740ab41918dda 0x97611782a6842f) (w 0x1a427880d901e5 0x197c37d81a080d3 0x686192829c81b3 0x97e0a084450015))) (q (q (w 0x10d40364261843a 0xc42036c0b30d26 0x92c0b54275951a 0x195419a416b928a) (w 0x8e4533834703ba 0x8fc324893e8497 0x197c32e8386847f 0xbdc0fa42778dde)) (q (w 0x60e375818284f3 0x9fe34980b112f5 0x99a144c3c90015 0x4040d6423f847e) (w 0xa1455180e70156 0x12f41e98a411686 0x2ae06482410eb6 0x40602f823f1281)))))) (q (q (q (q (q (w 0x10412886dd0221 0x4040b5404185d6 0x5ae14b81788223 0x1864194843f0669) (w 0x1a3c1eb417995b6 0x2504088806e835b 0x7b448a405f80be 0x1be34c85fb00aa)) (q (w 0x23aa088c19f12d9 0x1adc02f423f803a 0xa2e358805e84cf 0x99c0cf42958056) (w 0xa2e14580f684cf 0xc5214ec19d1579 0x1ab407b429f824a 0x1a2c235874f021e))) (q (q (w 0x1472087c027033e 0x11ac0d0840504c2 0xa9e1d68c468547 0xace34586e907ad) (w 0x67a145c10f0515 0xa2c15982c18d6e 0xb02087c10f00be 0xac133428b8dd2)) (q (w 0xa762eb829c84cf 0x5a133c10f04cd 0x43c14e82670ca6 0xa2c1494017833a) (w 0x1a2402f801705b2 0xa5200bc10f0056 0x5e00b80f7021e 0x47c087802b0071)))) (q (q (q (w 0x56200bc235002e 0x5c0e4402b82c2 0x17a01cc027033e 0x5c00e80390d7e) (w 0x7634181a8802f 0x256a01cc0270201 0x44458a85e300de 0xfb4072809c80df)) (q (w 0xec41db882107d2 0x6342ec40f784f6 0xa1c3c882830e7a 0x107c07b820b0946) (w 0x24d40a4805b0846 0x9ec02a81e101f6 0x15842bd813f051e 0x249416e8d33040e))) (q (q (w 0xcdc03e810501b6 0x2564120896b00e6 0x340a06dc0170c82 0x3de00b896b0c82) (w 0x27207dc96f191a 0x128c1d8882102be 0x40613d85610a0a 0x27ea087c08d0139)) (q (w 0xbec47f88c1052e 0xdbc04f82e505ea 0x1004203808d013a 0x9c650896b0a36) (w 0x395208fc01704f6 0x6c446a800901ee 0xa5c14c828d11fe 0x5c650896b1182))))) (q (q (q (q (w 0x376c4fe80a70013 0x27c20989f30f76 0x5c492896b126a 0x4c13089aa814f) (w 0x328409180a705aa 0x111416a4013804e 0x1f0c004820a81ef 0x4041c987370762)) (q (w 0x68416e89ab037a 0x101c16a856101ee 0x32844b5809d0b92 0x9ec49a8925004e) (w 0x742080c017023e 0x158410580950762 0x230446a82d5051a 0x25ac11d8241011a))) (q (q (w 0x76c1474123802e 0x68416a810105c6 0x4060138ca101ee 0x76c68584271ab1) (w 0xa3c09189348293 0x3dc0d081010292 0x32842e4840705aa 0x47c28f8925004e)) (q (w 0x9ec0138ca1021e 0x1eec4d580088203 0x27f450f89f30342 0x25ac49280130906) (w 0x27c28f80271942 0x14f40df4009802e 0x402009cbdf0546 0x328408f80130012)))) (q (q (q (w 0x5240074009804e 0xb5407b813f0342 0x9c65085c9080e 0x2354146808e81ef) (w 0x15841478cf9126a 0x23040ed84190a3a 0x25ac4d582e31b6a 0x328404680b504f6)) (q (w 0x244a080c017004e 0xa3430088c1005e 0x24d44b38561011e 0x287c07d88d50a3a) (w 0x4040d08323080a 0x9c650896b01ee 0x5c49280b504f6 0x101c0468db4805f))) (q (q (w 0x25c28d81a10802 0x4c017409784f6 0x9c6508009012e 0xd9c00b8c708013) (w 0x9c6508013820a 0x1d4415382de805f 0xa3c0ed82451a16 0xbc00482d50b16)) (q (w 0x172400a80271942 0x87416f4097880e 0x35341e181d703fa 0x9c650837719b6) (w 0xf418440f785aa 0x235407688a501b6 0xa0404f82870536 0xe4c1d8847b0416))))))) (q (q (q (q (q (q (w 0x253c09182dd037a 0x15ec09a813f124a 0x158407b807d0282 0x25ac00482d511fe) (w 0x147c0138ca112de 0x11dc20385c9002a 0x4c00b8097126a 0x3a004c0271942)) (q (w 0x7f416f8c05043a 0x11142e481d719d2 0x253c2678924801f 0x5c4b58cdb17be) (w 0xb5428d8009001e 0x9c650840708ee 0x1a0412f851c8013 0xb8410e81fd0c32))) (q (q (w 0xcc2007c1d7040e 0x27405380138d5a 0xb8c0ed828f0102 0x147c66d8bdf04c2) (w 0x11140f5827b0376 0x9c650808d001e 0x26c3a882d0801f 0x147428c827b03ba)) (q (w 0x3e0138ca1001e 0x1ee450589b904e1 0x230c10084c5002b 0x44449389371202) (w 0x5c07186ad006a 0x235400a8c38806b 0x230449289351bb6 0x11c413d803512d6)))) (q (q (q (w 0x5600b80e3004e 0x1b143e2801901dd 0x25bc47f88d517fe 0x5c0c680e312d6) (w 0xd6c34a81de8033 0x20c69e80190d5a 0x5c00a80271942 0xd601383308033)) (q (w 0x1ab405384e1096d 0x35a400c809d006a 0x147c0928aa7053e 0x4cc19b80150a2e) (w 0xb9417d800b00fa 0xc5c0d083b304c2 0x185417182e1043a 0x3c20084050c22))) (q (q (w 0x3e0138ca1011a 0x9c00780130011 0x24356802e8013 0xb1a004c0270662) (w 0x25644b586430bd2 0x17c3588a210ca6 0xb4a004c0170012 0x2ca2004c00901d2)) (q (w 0x5dc268400f802e 0x5600b89788027 0x22fa00cc01712ad 0x5c4914027802e) (w 0xd600b8972805f 0x244203ec0171265 0x5c4b54083802e 0x26e00b8964812f))))) (q (q (q (q (w 0x257a04ec01711a5 0x5c38a40a7802e 0x3a600b88fc81b7 0x2532076c0171019) (w 0x5c45140ef802e 0x3ee00b8b5c81ef 0x3252080c01718e5 0x5c0da410f802e)) (q (w 0x48e00b8976823f 0x3672092c0171a8d 0x5c1e84135802e 0x56600b81968293) (w 0x6ca07ec01701f9 0x5c0c7415f802e 0x38e00b80e282c3 0x2a9200bc01703c5))) (q (q (w 0x42c54c806100a2 0xd2c02f4051834e 0x345c09c81410d6e 0x308c63082830d0a) (w 0x23dc0d386410632 0xa1c14b80c50bc6 0x17a030c88d01c6 0x42c5aa41398a3a)) (q (w 0x31444682871846 0x31615680e3052e 0x308c02882270345 0x22bc01e82ad0216) (w 0xa1c45680c50bf6 0x17a062c88d01c6 0x184126410b8a32 0x31414b85e311ee)))) (q (q (q (w 0x14601e805080c3 0x23dc03088fb059a 0xa1c06282970bc6 0x22030c88d01c6) (w 0x345c08840c583d2 0x5de65e81108283 0x20a0c7c8b1005d 0x37bc053419793ea)) (q (w 0x67e580802e833b 0x2e2033c68f00cd 0x51c04d40b98aa2 0x68e3f880ec828f) (w 0xca0d4c691180d 0x90419a40338e0e 0x17602e81908363 0x192010c02102fd))) (q (q (w 0xac40c040658482 0x60627482ba82ff 0xba009c0130069 0x1a4425741918c72) (w 0x14e38780528367 0x17ba06fc0df1001 0x19b400a415b82b6 0x6ee235805e836b)) (q (w 0x17a0dec47100bd 0x100402f41bf84f6 0x746203805e8393 0x17a0edc58700bd) (w 0x14e402f41df880a 0x78e2ba805e83c3 0x17a0f4c57700bd 0x162c02f41eb8af6)))))) (q (q (q (q (q (w 0x81e2a1805e8403 0x17a113c53f00bd 0x41402f42358a12 0x3fe07f805e820b) (w 0x17a12fc50d00bd 0x41c02f42618a8a 0x99e28b805e820f 0x17a138c51500bd)) (q (w 0x13fc204405f8a36 0x4627f801084f7 0x6ca02ec33900b9 0x37c20141b380b2) (w 0x171c0d5819881bf 0xde409080f08333 0x19b407d40f1857a 0x190c35d88ba81f7))) (q (q (w 0x3ee01c80fb117a 0xfda140c43301a1 0x22c28086bb081e 0x1de43a2874b0176) (w 0x22e21583bf0ee6 0x197432f80250015 0x33e4611801c804b 0x171c2e282390542)) (q (w 0x9263768248803b 0x29c141c6bb0071 0xa3e2f280188517 0x339a14ac6b5014d) (w 0xe94054828f0b8e 0x2e411e84930106 0x89c0dd868f09b6 0xa6614a8110852f)))) (q (q (q (w 0x2d4412c892b04cd 0x9c467a805e8537 0xa3e1478082853b 0xd3a00ec01d0d0d) (w 0xa7e36986d1040e 0x76e10081db0015 0x9ac36b864b04f9 0x76a135c70505ee)) (q (w 0x3642055c0ab0c9a 0x41416e427d8e0a 0x662f380188543 0x1ce039802b02fd) (w 0xae1ae82150055 0x168a10ac20700b5 0x5c406842a388a2 0xa9e5fd86d882e3))) (q (q (w 0x2d2210ac2610429 0xe245c442ad88d2 0xace35d80a68563 0xaee1f884430fc5) (w 0xf920dcc67d0371 0x3fc02f42c18bea 0x1c1c1e085c08587 0x1dc126818a858b)) (q (w 0x192c05f42c7845e 0x114117821b0316 0xb040718161008b 0xae42dd418b813a) (w 0xd3c54b40f581ea 0x117425b85bb01e2 0x3c61178b6309c2 0x9c210dc68f0559))))) (q (q (q (q (w 0x7ec0cb42ad8392 0x2bbc065418b8316 0x7da065c6f9045e 0x7f46d741978616) (w 0x139428941fb8452 0x74402f40c7818e 0xb4409381bf014a 0x108416240a581fe)) (q (w 0x49e38381fb0c76 0x1240a782610149 0x1adc053823f059e 0x5dc00486b50d72) (w 0x18da0a7c0e30582 0x3d2093c155024e 0x1b3454a82250682 0x8c167804903ee))) (q (q (w 0x52011c1550e0e 0x3d60a780498ca6 0x3d40fbc6bb002d 0x65a07ac14f0072) (w 0x53e117839b0e0a 0x38c0b080f50012 0x62c1468b5881eb 0x1b5c11483c08317)) (q (w 0xb1a0cbc7071b5e 0x38c0ff80bf00ea 0x1d616081610316 0x2a05fc56104e1) (w 0x19fc32a81a10542 0x40617b81010cae 0x35620c5c5f70105 0x75c67481a104be)))) (q (q (q (w 0xe0c22c834e83f7 0x7f638381970742 0x38c07a82790dad 0x186444581c683ff) (w 0x7fc0dbc5c3036e 0x1b5c17b803d050e 0x3d40a481fd147a 0x16409180e302c2)) (q (w 0x1d409141c780ea 0x7fe35e80168247 0x10a40ff86bf0391 0x3d436b82f7047e) (w 0x71e0e3807501c6 0xf414381b703e9 0x105c0da816101ea 0x52403a809b038e))) (q (q (w 0x3d436b82f700b2 0x1ae411f41b581c6 0x9dc17b8177038f 0x2b1409e808106e6) (w 0x2c23d814b013e 0x1f40af80350762 0x7b40d283ed0692 0x107c211818f0246)) (q (w 0xa1c0da851f0aa2 0x3d40a481fd007a 0x20603a80e302c2 0x1bbc0bb86b7040d) (w 0x70209ec0e30102 0xb5c0ac415f9ba6 0xdb436c815f0cfe 0x584143836106d6))))))))) (q (q (q (q (q (q (q (q (w 0x38c377807501ea 0x4040e481b6831f 0x1ad400b405980b2 0x5c35b8058802f) (w 0x1bbc0bb803d050e 0x38c07a81fd0102 0x52409e81610246 0x2c01b82ae80b3)) (q (w 0xf40d286551bae 0x172408382e0806f 0xd4c0fd40818d06 0x5640af80818102) (w 0xa1c00b817b006e 0x5240fe803d00ea 0x8a436d834f01ea 0x58402c826100b6))) (q (q (w 0x8fa01bc6b701c6 0xdc0bb41078d7e 0x89a01bc07501fa 0x7b400a41238d6e) (w 0x5e00b8176827b 0xd3c01b86d70dde 0x57e07180f500b2 0x1bbc0fe8101038d)) (q (w 0xd4c0d041018dae 0x29402d8de503ae 0x1adc080818f02b2 0x5dc0af86d90cf6) (w 0xd3c01b86d70dde 0x3d4071828700b2 0x5840a4803d00ea 0x52c06340378012)))) (q (q (q (w 0xecc2c080f080b3 0x1c3c08a8053049a 0x14e117815504ba 0x32a052c327055d) (w 0x31e11786f9026e 0x1ac404b817d03ed 0x25e03a80e3006e 0x5e04b8039002d)) (q (w 0xdc00b817d0011 0x9c200bc07501c6 0x44c3cc403783be 0x48436c40758a66) (w 0x1a3c02d83dd092e 0xc6c10b40978c76 0x38e18682308197 0x5b2078c4410291))) (q (q (w 0xe6c06d40f5874e 0x3d40d9805a8203 0x15c05880f10062 0x15e14a81110882) (w 0xf7405880e3001d 0xa54088844100ae 0x48c42281c680af 0x15c22086290222)) (q (w 0x524079800e8227 0x3cc123800e81e7 0x15e08980570182 0x1b52079c38504a5) (w 0x522089c68f01b6 0x2c407a41159892 0x7d435b82c281eb 0x36c1cd8d6d16e2))))) (q (q (q (q (w 0x4de34789ad0daa 0x15c09b8169019d 0x8ca09bc05704de 0x13b410c80f381e6) (w 0x45409b414b8162 0x18a40a4411581e2 0x33a08ac115135a 0xf7402b80b101c6)) (q (w 0xa6c24940e3822a 0x45634781bb053a 0x74c086817f0021 0x1b5408089ac8023) (w 0x18ec4d641018d1e 0x8cc5fe83a71892 0x1524274806d092e 0x2d44133406d8d1e))) (q (q (w 0x1b4089410d80be 0x1b607180b10446 0x89c058c6b70835 0x38c018827f00da) (w 0x2004034800e80db 0x1a6071806d0882 0x1a44d68629001d 0x1b6071803104fe)) (q (w 0x152406d8641165d 0x1a4060805700da 0x15e071803104fe 0x9fc02b8441001d) (w 0x125a018c0e30062 0x15e34781bb022a 0x8640a581b90291 0xc42e8855101ea)))) (q (q (q (w 0xc417e81f480d3 0x17c09d836680db 0x15440dd81c904e2 0x44e35b833081c7) (w 0x1b406080db01c6 0x3c401885d100d2 0xc42e8855101ea 0x25c5e889ac8063)) (q (w 0x328a034cbfb011a 0x2e6c138406d8d6e 0x1fe430c40c18376 0xd940fa40e396e2) (w 0x3c60a4806780ce 0x1f5c12c80bf0a45 0xca400887b900ee 0x7c404680a90d32))) (q (q (w 0x25c1d186d901ae 0x83c24980af17f6 0x5c2a4868f0406 0x1de01880f109da) (w 0x1dc05fc6b70375 0x1dc35b805680ef 0x8da03bc4ed0a92 0x6b4347820f01d6)) (q (w 0x3a075c0bf01af 0x2a439d8015025e 0x16c1d1820903f2 0x80c1078493015e) (w 0x13b42a480310d1e 0x152403b80eb017e 0x1de65180f109da 0x35c0e340eb8532)))))) (q (q (q (q (q (w 0x44407884ed0a92 0x3ac03b8111017e 0x1ec205827080ef 0x74c00882db03c6) (w 0x1ee02d808d17f6 0x13b403d806d00ad 0x2a405780b908d2 0x8f40788b990746)) (q (w 0x1b62a4868f00ee 0x1c9c1338abf192d 0x18641a9827b03c6 0x35c16785cb03aa) (w 0x2e402d846909da 0x2e641d180a9015e 0x3ae2a4868f047a 0x1ec036813d023d))) (q (q (w 0x2bc1d180a901d6 0x11a411e80b91732 0x3c42a4868f00ee 0x5441cd80d280db) (w 0x1b4381845f0b82 0x1b62a484ed01e2 0x4742dd85850759 0x8cc1d3805b0c76)) (q (w 0x20040a484e901be 0x1a3c2a4812d001a 0x103203bc06d0dda 0x3cc002407b88d2) (w 0x1a3c2a4812d09da 0x1bb403d807704aa 0x1524036812d1002 0x13a45eb40058d1e)))) (q (q (q (w 0x1dc1cd811d000a 0x200409686ed00f6 0x162a4868f00da 0x45c24d8b7100bd) (w 0xec0d8406d8242 0x3e201dc68f135a 0x7a413885b90562 0x25c01d801108aa)) (q (w 0x35c05780a900d2 0xe9c10f822d17f6 0x1a3c27484930746 0xcb41e740118a92) (w 0x2a400a81ab01aa 0x87c002822d0022 0x1a3c27484930746 0x5ba01dc1490a92))) (q (q (w 0x172c0ea825b0426 0xec4ec8209059e 0x8b405780a90302 0x13a424983a3043e) (w 0x52400885490d1e 0xaac0cc4011800a 0x13a400a822d001e 0x14615580508077)) (q (w 0x52400285490075 0x4603380110166 0x9d201dc6b70221 0x174006812d0212) (w 0x1400883951002 0x16018868f0a92 0x3fc08680af0935 0x33c33b85b0801b))))) (q (q (q (q (w 0x4624980e701ca 0x434138810506ed 0xc4008805d96e2 0x40417f81490e7e) (w 0x36002868f001a 0x1a3c006805d0935 0xa6413786b7000a 0x460828366801b)) (q (w 0x1adc02ec1c900be 0x24dc02783a880cf 0x296c0338951122a 0x43c03086990f72) (w 0x2fec02e803b00ba 0x1a3c00686290db2 0x48c0a480050062 0xee0fa800d81c2))) (q (q (w 0x8fc45580610ed9 0x39c0e58a8b1986 0x126c249809f01ca 0x1cec0f781f901c6) (w 0xb944df806d0622 0xc43478629135a 0x340a48005021e 0x1adc01dc03b044e)) (q (w 0x36006803b0086 0x1d201dc4db0181 0x4c2021c5a50b4e 0xd9c06d404f8d6a) (w 0xa5c5fd4067835a 0x1a3c11e80af0202 0x804033804f044e 0x3434782270076)))) (q (q (q (w 0x38435b80e1000a 0x86c5b8829c8077 0x34113868f047a 0x2fc07086b70076) (w 0x2bc080400d81c2 0x13c4107849717f6 0xee00282270d1e 0x106a027c6b7001a)) (q (w 0xcc44b1406782ce 0x3401d80698d76 0x1a405f803b809e 0x15a01dc03b0376) (w 0x3462027c22709e2 0x27c0b140698d72 0x282c12881431592 0x5ac17280b50086))) (q (q (w 0x23644d684a70082 0x2f2435c862911be 0x1a40c389e506ea 0x11f43608227009e) (w 0x1eec3aa803b001a 0x1f0c3d087b914b6 0x15434c87c50e5a 0x1adc018800500c2)) (q (w 0x1ae432082b48083 0xec113805706ea 0x1adc006804109ae 0x1e9a020c03b038e) (w 0x27c35f868f044e 0x1bc3dd875504a2 0x23bc48082e7000a 0x1601881411186))))))) (q (q (q (q (q (q (w 0x23bc00286bf0375 0x16006803b0082 0x60c35d804912b9 0x362fa80050072) (w 0x3f2018c6530515 0x3600680050306 0x7d2012c2410049 0x17d41ed403b801a)) (q (w 0x14020c6430072 0x5201dc03b001a 0xec08340438c86 0x160028039001a) (w 0xb42006c65d05e5 0x1ae412b403b81fe 0x182c33e82a6809f 0x41408582670392))) (q (q (w 0x15632b86550016 0x195402a81eb0015 0xbf412540578cae 0xc6c05d40698d22) (w 0x15a036c7410236 0x7740c4405783c2 0xbf40348d4b068e 0x1a62e186910476)) (q (w 0xa62037c5f5007d 0x1440c2404d809a 0x1adc02b801480eb 0x82a02bc04f009a) (w 0x105203bc42b085a 0x178c69a405780ae 0x25e2f186c280f7 0x78408281eb04cd)))) (q (q (q (w 0x193400586b7013f 0x15c3a4867d0c96 0x27a054c097009e 0x192c326800b0d76) (w 0x7d472987490cfa 0x27e02b80a912c6 0x1c0c0f0805d1b75 0x1adc3a4867d0c52)) (q (w 0xcc402b809f0153 0x13c19840af813e 0xa6404fc09f015e 0x2bc054804e815f) (w 0x15e02b809f0222 0xad204fc52b1a41 0xbf457440a98d72 0xc2415f8146815f))) (q (q (w 0x14b422640b38d32 0x261205cc6270126 0x69c0a640bb80ae 0x90404780b5050a) (w 0x31418b8bc100c2 0x36c0ec89310dbe 0x105435c88e91242 0x15845bb890e817f)) (q (w 0x1b7c05a85fb037a 0x3065e081750d6e 0x5242e1898b001d 0x1a43dc89b90182) (w 0x1ae447480bf0166 0x133c0268057082a 0x1a605d80051242 0x8341848075001d))))) (q (q (q (q (w 0x248403487dd0f7a 0x1a62fa80bb000a 0x37c203ac1a30fd9 0x312034c01500d2) (w 0x2ce026805701b6 0x1b4c0eb867f02f1 0x81c1678bfb00b6 0x1ae411f805504c2)) (q (w 0x36c20a85610aca 0x170c034805701de 0x81c02f40bb809a 0xb8c0df8bfb0c2a) (w 0x41469980bf85ba 0x1adc32b86550016 0xc5c092823f0482 0x105405d86df0d72))) (q (q (w 0x62a060c069009a 0x2a8c05f40918122 0x195408281350482 0x76c04840bf8552) (w 0x28bc30a83fa8123 0x1ac02a805f0052 0x46c2d183b90a3e 0x414094865700fe)) (q (w 0x1e1459386270552 0x166c04e83210946 0x9c00b81e50172 0x1d5c3f0872d0166) (w 0x21405a80bf024a 0x36c3ee878f00fa 0x105435b86b9047e 0x1e840768035009a)))) (q (q (q (w 0x1401780c10fbe 0x1a407480ef0136 0xdc2014c0570176 0xdec24282d1011a) (w 0x6c1df802105ca 0x175c0148063032a 0x166c19084a3020a 0x2e43b8809d016e)) (q (w 0x2cc013801703ca 0x4943ab87e10e5a 0x8fc04280b5017e 0x1e142fb86b70d72) (w 0x1f7c3d080bb0c4e 0x1401a807d005e 0x1f743c7804d0552 0x3a4077809b0182))) (q (q (w 0x15c20a806901da 0xa4c11a871a802f 0x5a00dc67d037e 0xaa4082801b0122) (w 0x1adc35c823f0cae 0x26c02b80db082a 0xab200bc04d00d2 0x5c00a401b840e)) (q (w 0x8602b8bc8802f 0x9e010856b02c9 0x1ad42fd81c31219 0x25c01381bd002e) (w 0x15c35a8948804f 0xf82013c0270aca 0x1f5c2914029800a 0x1564132402f8f72)))))) (q (q (q (q (q (w 0xbf411d8a2d040e 0x672026c6911336 0xbe0178b5f0d6a 0x17f444f830f02a5) (w 0x384405a85fb121a 0x5c00286b503ea 0x15602b87b914b6 0x6f435a80ab11cd)) (q (w 0xbc00b86b900aa 0x15601380210052 0x8e40cc81bf0039 0x2d7c14380610d22) (w 0x84013802f00aa 0xa8a00ec0970052 0x27cc29084cf0756 0x863e187a10f76))) (q (q (w 0x245200ec6b70039 0x9e0de85fb0386 0xadc1158b450099 0x17ec20d8915007a) (w 0xb2014c01d002e 0x18f41ab81950b3e 0x30c08d80cb040a 0x64c298816b0126)) (q (w 0x24dc0d785690052 0x296c4dc8755102a 0x7d43e2872d0f72 0x133c3dd89f3164e) (w 0x14493805712a2 0x7448088d70522 0x19c00e8017004e 0x3712014c01d002e)))) (q (q (q (w 0x266c13180ad040e 0xbf434882b712f6 0xa4729402f8476 0x59c7294029803a) (w 0xbc20d404d91ae 0xbe00e81f5002e 0x186c0e286770dad 0xb94126860900e6)) (q (w 0x18f41a8818d02ba 0x2340ab806d040a 0xc1bd83b90a3e 0x27cc00b806b005a) (w 0x1cb452d89b90f5a 0x1af42eb80610f8a 0x24c3a180c30f72 0x2dc3dd875502d6))) (q (q (w 0x1b6433d85de8007 0x18f42ea818d0c36 0x168c1a6851f08fe 0x282c03b89c905ca) (w 0x40b98007077e 0x245446b81af0006 0x1dc420d85fb02ce 0x23bc1d8816b0126)) (q (w 0x2c9c35e808f0416 0x258c40a8017126e 0x1eec3aa89f30f4a 0x189c3dc8a5b1372) (w 0x133c3e187a10052 0x14493890112a2 0xbc461805700c2 0x5c01385d7003a))))) (q (q (q (q (w 0x1aec00e8e53003a 0x132000c01d12c6 0x2544000841b041a 0x1400e8901124e) (w 0x614c801700ae 0xe48f84cf1291 0x1e00b86410001 0x7613082071b29)) (q (w 0x4417e884506ba 0x1c05440278c52 0x9e00b8001004e 0xa600380050c71) (w 0x15c413380890fe5 0x1d1c0de86df0ac2 0x14c40f280c3125a 0x22e459380dd04e6))) (q (q (w 0x1d544f98075119a 0x1ee44dc87d70f76 0x178c34c87c50e5a 0x1c01380610052) (w 0x73400080170022 0x3264003807b00ae 0xcc400380a9000e 0x19040c840078002)) (q (w 0xda400b8001000a 0x15c00380170c82 0x98402d40078002 0x6e00d8267004f) (w 0x16c0ef82610585 0x6fc19b81d70016 0x2fec16882dd05c2 0x6fa014c2450482)))) (q (q (q (w 0x81c0e4805d0ed6 0x18a40088029005b 0xa43208d088053 0x178c00b8001000e) (w 0xfd2003c0010662 0x6c09c81d703a2 0x1b6200dc01117f6 0xb7c33f81d7004e)) (q (w 0x28ba013cbfb05ba 0x6fc00d8027043a 0x18a40088bfb05a2 0x18a40168001002e) (w 0x4440e380170002 0xa40e3401b800e 0x5c00381110036 0x44c00040078002))) (q (q (w 0x73c1244001800e 0xe42fa83ba800f 0x46401540178002 0x8ec057839b04d2) (w 0x7d40d4869105fa 0x5e00080170dd6 0xeb200dc643033d 0x417e823b0206)) (q (w 0x1040004027802e 0x22a00bc027002e 0x2174559837d0486 0x14842408563185e) (w 0xe35d8002804f 0x5e00b828b0001 0x5a014c0010ca6 0x5e00080290086)))))))) (q (q (q (q (q (q (w 0x922014c6eb03e5 0x432981f5001a 0x13dc22f82ba801b 0x545978211007a) (w 0xa400a402b801a 0x4015800d005b 0x4cc26e8210805f 0xbc04c834313ce)) (q (w 0xac2bf8c150442 0x10c00680010dda 0x52006c00d0002 0x40068395000e) (w 0x122003c0010516 0x1e00080070c86 0x30c2006c6bb123d 0xba4559804700ee))) (q (q (w 0x1f0c1058a0b0f42 0x28c1cf8399003e 0x2545b08b5f0ac6 0x23e449785fb13fa) (w 0x2f3435d8521100e 0xe4002800d003f 0x1c030800101f6 0x1442015c5d7002e)) (q (w 0xac0fa86bb0052 0x1400180010072 0xa600380010072 0x18400685e3003d) (w 0x3401681f4801b 0x407d8039000a 0x360148017000e 0x1c00680030071)))) (q (q (q (w 0x168a001c001000a 0x764498802100ee 0x17d429087c30f42 0x1a643dd89f303ce) (w 0x9cc2fa8078801b 0x7b4447401f9372 0x7c46888c70c06 0x1dfc006849f017a)) (q (w 0x5ac04980c30e82 0x1d40f385fb02b6 0x2d8404f87550f72 0x5143dd89f30a42) (w 0x1a643e187a1179a 0x37c401c80fb0c86 0x5403086430036 0x133c4c2400d8c86))) (q (q (w 0xc321800d0036 0x5c0038001000a 0x17d432489208007 0x24c2006c0050002) (w 0x12c0a28025004e 0x175c13680391296 0x1ee439c85f514b6 0x1eec4f987c30f42)) (q (w 0x144449401b8d32 0x194c00d88fb1c86 0x5c003864900c2 0x3600680010006) (w 0x190c140817103e9 0x3400180150002 0x334597400d800e 0xc00680350026))))) (q (q (q (q (w 0xe0038001000a 0x1601c86430565 0x5400080030061 0x60018001000a) (w 0xaa4127813f1c3d 0x25a435a895d001e 0x17d40a480010e0e 0x40cb800e8007)) (q (w 0x41d0806f059e 0x5465180030a9e 0x7f401181268007 0x1600082bd007a) (w 0x183c04681a105ad 0x28416181d103be 0x1e00082f70db2 0x75c114817b0101))) (q (q (w 0x98410382cf00b6 0x6fa006c00105ee 0xbdc00380a10076 0x41400540078002) (w 0xdda005c03704ce 0x2b6c00581db15da 0x34003867d0cfe 0x3c003c00105ee)) (q (w 0x17d401f80030d6e 0x2632001c5f51b1a 0x2e09584e5068e 0x2c02c832b0511) (w 0xc651400b8192 0xe432983ba8007 0xe00a80030bea 0x26c2fb813d0105)))) (q (q (q (w 0xaf4029400d8006 0x2a0a009c00d0002 0xa7c31a839b042a 0x53c13581f4802f) (w 0x4c000800d0c82 0x844147401383da 0x2e00580448037 0x4c000800d051e)) (q (w 0x3400580130422 0x13dc002400b8002 0x19402740058292 0x3640888005054a) (w 0x1600180010e0e 0x8fc003c6b7000d 0x194c00181110d72 0xa0c0884005800a))) (q (q (w 0x1405380030d6a 0xa52002c0150006 0x4002800d82fa 0x3600680008027) (w 0x5a00ac0330421 0xe5a00bc0010e0a 0x1b4200fc0010e0a 0x7c1a786331c46)) (q (w 0x4a00fc0010e0a 0x21c00f40218bc6 0x7e00082a5045e 0x2392011c0450001) (w 0x1432086b9000e 0x143208021002a 0x932003c0130002 0xbdc11786c3014a)))))) (q (q (q (w 0x14003802103ea 0x2b8c0cd40078002 0x438280d1065e 0x44400f8e528027) (w 0x411782a50026 0x2e003800b000a 0x4088814f018d 0x9ba009c005000e)) (q (w 0x140038001008a 0x8a00ac0130016 0x842005c0050016 0x4c00a800b0c92) (w 0x36400d400b800a 0x2c019800701c2 0x3c002c0050002 0x62005c00d000f))) (q (q (w 0x3dc00581110c92 0x1c2003c007000a 0x14058400b9516 0x343248b2e801b) (w 0x227a006c003000a 0x106c00285fd0d6a 0x3e0068039000a 0x4413e801d05c1)) (w 0x5c33f800105ee 0xe4007800b0c52 0x1c0018005001a 0x12))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h76 h114 h119 h123 h125
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3924,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1110,Z1886,(R u52 Z2664 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4009,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1372 u123 123),(R (R Z2138 u41 41) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1517,(R Z2298 u41 41),Z3303⟩,⟨Z882,(R u65 Z1670 65),Z2415,Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3948,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1181,(R u70 Z1947 70),(R u50 Z2758 50)⟩,⟨⟨Z431,Z4044,Z431,Z431⟩,(R u76 Z1404 76),Z2188,Z3097⟩,⟨⟨(R u70 Z676 70),Z4119,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1547,Z2330,Z3321⟩,⟨Z928,Z1720,Z2448,Z3762⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3964,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1255 121),(R u71 Z2002 71),(R u119 Z2833 119)⟩,⟨⟨(R u76 Z503 76),Z4061,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u76 Z1420 76),Z2224,Z3158⟩,⟨⟨(R u71 Z732 71),Z4137,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2362,Z3386⟩,⟨Z998,Z1772,Z2487,Z3862⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3986,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1316,Z2059,(R u119 Z2853 119)⟩,⟨⟨(R u76 Z566 76),Z4081,(R u76 Z566 76),(R u76 Z566 76)⟩,(R Z1479 u125 125),(R u76 Z2256 76),(R u119 Z3245 119)⟩,⟨⟨(R u65 Z824 65),Z4160,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1623,Z2382,Z3578⟩,⟨(R Z1053 u69 69),Z1804,(R u52 (R u50 Z2648 50) 52),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1127 7),(R Z1900 u69 69),(R (R Z2723 u49 49) u55 55)⟩,⟨⟨(R u1 Z370 1),Z4013,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1376,Z2155,(R u121 Z2973 121)⟩,⟨⟨(R Z627 u69 69),Z4105,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1522,Z2307,Z3307⟩,⟨(R Z896 u114 114),(R u65 Z1679 65),Z2420,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3952,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1200,Z1952,Z2781⟩,⟨⟨(R u76 Z451 76),Z4048,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1408,(R (R Z2194 u41 41) u59 59),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨Z686,Z4123,Z686,Z686⟩,Z1564,Z2335,Z3335⟩,⟨Z937,(R Z1742 u114 114),(R Z2461 u64 64),Z3789⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3970,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1261 121),Z2019,(R u119 Z2837 119)⟩,⟨⟨(R u76 Z510 76),Z4066,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1455,Z2229,Z3199⟩,⟨⟨(R Z760 u12 12),Z4142,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1586,Z2367,Z3427⟩,⟨(R Z1002 u116 116),Z1777,(R u121 Z2531 121),Z3868⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3992,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1320,(R u121 Z2093 121),(R u119 Z2857 119)⟩,⟨⟨(R u76 Z570 76),Z4086,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1492,Z2260,Z3291⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1628,Z2387,Z3615⟩,⟨(R u6 Z1076 6),(R Z1846 u116 116),(R u52 Z2652 52),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 (R u71 Z1146 71) 119),(R u6 Z1918 6),(R u119 Z2738 119)⟩,⟨⟨(R u65 Z399 65),Z4034,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1382,Z2162,(R u121 Z2979 121)⟩,⟨⟨(R u6 Z651 6),Z4110,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1528,Z2317,Z3311⟩,⟨Z903,(R u65 Z1685 65),Z2425,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,(R u7 Z1976 7),Z2788⟩,⟨⟨(R u76 Z463 76),Z4052,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1412,Z2211,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u71 Z717 71),Z4128,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1569,Z2342,Z3355⟩,⟨Z947,Z1746,Z2473,Z3827⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3974,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1292 u25 25) u58 58),Z2034,(R u119 Z2841 119)⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,Z1460,Z2237,(R Z3205 u125 125)⟩,⟨⟨(R u76 Z778 76),Z4146,(R u76 Z778 76),(R u76 Z778 76)⟩,(R Z1609 u64 64),Z2372,Z3500⟩,⟨Z1032,Z1784,(R u52 (R u50 Z2554 50) 52),Z3876⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3998,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2102 121),(R u119 Z2887 119)⟩,⟨⟨(R u76 Z576 76),Z4090,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1508,(R u76 Z2264 76),Z3295⟩,⟨Z845,Z1635,Z2392,Z3642⟩,⟨(R u70 Z1093 70),(R Z1850 u116 116),(R u52 Z2656 52),Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,(R u71 Z1153 71),(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z409 65),Z4039,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1390,Z2167,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4114,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1535,(R Z2326 u125 125),Z3317⟩,⟨Z916,(R u50 Z1701 50),Z2433,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1246 121),(R u119 (R u71 Z1994 71) 119),(R Z2801 u114 114)⟩,⟨⟨Z493,Z4057,Z493,Z493⟩,Z1416,(R Z2220 u123 123),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u71 Z726 71),Z4132,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2358,Z3376⟩,⟨(R u52 Z958 52),Z1757,Z2483,Z3858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3978,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1301,Z2048,(R u119 Z2846 119)⟩,⟨⟨(R u76 Z560 76),Z4077,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1471,Z2252,(R Z3209 u125 125)⟩,⟨⟨Z792,Z4156,Z792,Z792⟩,(R Z1613 u64 64),Z2378,Z3569⟩,⟨Z1041,Z1795,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4005,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1356,(R u121 Z2109 121),(R Z2911 u116 116)⟩,⟨⟨(R Z604 u5 5),Z4097,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1512,(R u76 Z2268 76),Z3299⟩,⟨(R u50 Z863 50),Z1639,Z2411,Z3651⟩,⟨(R u70 Z1100 70),Z1880,(R u52 (R u50 Z2660 50) 52),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1116 7),Z1889,(R u52 Z2665 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4010,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1373 u123 123),(R (R Z2140 u41 41) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z619,Z4102,Z619,Z619⟩,Z1518,Z2303,Z3304⟩,⟨Z892,(R u65 Z1673 65),Z2416,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3949,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1191,(R u70 Z1949 70),(R u50 Z2764 50)⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,Z1405,(R (R Z2191 u41 41) u59 59),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4120,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1561,Z2331,Z3327⟩,⟨Z929,Z1721,(R Z2456 u64 64),Z3763⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3967,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1257 121),(R u119 (R u71 Z2003 71) 119),(R u119 Z2834 119)⟩,⟨⟨(R u76 Z504 76),Z4062,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u76 Z1421 76),Z2225,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z739,Z4138,Z739,Z739⟩,Z1581,Z2363,Z3410⟩,⟨(R Z999 u116 116),Z1773,(R u121 Z2525 121),Z3863⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3988,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1317,Z2060,(R u119 Z2854 119)⟩,⟨⟨(R u76 Z567 76),Z4082,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1480 u125 125),Z2257,(R u119 Z3246 119)⟩,⟨⟨(R u65 Z826 65),Z4161,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1624,Z2383,Z3579⟩,⟨(R Z1054 u69 69),Z1821,(R u52 (R u50 Z2649 50) 52),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R u119 Z2729 119)⟩,⟨⟨(R u1 Z379 1),Z4014,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1377,Z2159,(R u121 Z2975 121)⟩,⟨⟨(R Z628 u69 69),Z4107,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1523,Z2309,Z3308⟩,⟨(R Z897 u114 114),(R u65 Z1681 65),Z2421,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3953,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,(R u7 Z1965 7),Z2782⟩,⟨⟨Z457,Z4049,Z457,Z457⟩,(R u76 Z1409 76),(R Z2195 u59 59),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4124,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1565,Z2336,Z3337⟩,⟨Z939,(R Z1743 u114 114),Z2462,Z3801⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3971,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1263,Z2022,(R u119 Z2838 119)⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1456,Z2231,Z3200⟩,⟨⟨(R u76 Z771 76),Z4143,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1587,Z2368,Z3430⟩,⟨(R Z1003 u116 116),Z1778,(R u121 Z2532 121),Z3873⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3994,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1321,(R u121 Z2096 121),(R u119 Z2858 119)⟩,⟨⟨(R u76 Z572 76),Z4087,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1493,Z2261,Z3292⟩,⟨⟨(R u65 Z835 65),Z4165,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1629,Z2388,Z3616⟩,⟨(R u70 Z1086 70),Z1847,(R u52 Z2653 52),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),(R u6 Z1920 6),(R u119 Z2739 119)⟩,⟨⟨(R u65 Z403 65),Z4035,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1384,Z2164,(R u121 Z2982 121)⟩,⟨⟨(R u70 Z661 70),Z4111,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1531,Z2320,Z3314⟩,⟨Z907,Z1687,Z2427,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,(R u71 Z1988 71),Z2793⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,(R u76 Z1413 76),Z2214,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u71 Z720 71),Z4129,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1570,Z2354,Z3372⟩,⟨Z950,Z1748,Z2477,Z3828⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3975,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1293 u25 25) u58 58),Z2038,(R u119 Z2843 119)⟩,⟨⟨(R u76 Z554 76),Z4074,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1462,Z2240,(R Z3206 u125 125)⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,(R Z1610 u64 64),Z2374,Z3517⟩,⟨Z1035,Z1786,(R u52 (R u50 Z2557 50) 52),Z3878⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4000,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2104 121),(R u119 Z2888 119)⟩,⟨⟨(R u76 Z577 76),Z4093,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1509,(R u76 Z2265 76),Z3296⟩,⟨(R u50 Z854 50),Z1636,Z2394,Z3644⟩,⟨(R u70 Z1095 70),(R Z1851 u116 116),(R u52 Z2657 52),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3945,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u119 (R u71 Z1155 71) 119),(R u70 Z1941 70),Z2753⟩,⟨⟨(R u65 Z411 65),Z4040,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1393,Z2168,Z3090⟩,⟨⟨(R u70 Z670 70),Z4115,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1539,(R Z2327 u125 125),Z3318⟩,⟨Z921,Z1704,Z2434,Z3758⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3961,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1249 121),(R u71 Z1997 71),(R Z2802 u114 114)⟩,⟨⟨(R Z495 u12 12),Z4058,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u76 Z1417 76),(R Z2221 u123 123),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u71 Z727 71),Z4134,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2359,Z3382⟩,⟨Z978,Z1760,Z2484,Z3859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3981,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1303,Z2049,(R u119 Z2847 119)⟩,⟨⟨(R u76 Z561 76),Z4078,(R u76 Z561 76),(R u76 Z561 76)⟩,(R Z1476 u125 125),(R u76 Z2253 76),Z3211⟩,⟨⟨(R u1 Z795 1),Z4157,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1615,Z2379,Z3572⟩,⟨Z1045,Z1798,(R u119 Z2632 119),Z3882⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4006,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1365,Z2112,(R u121 Z2932 121)⟩,⟨⟨Z610,Z4098,Z610,Z610⟩,Z1513,(R u76 Z2269 76),Z3300⟩,⟨Z872,Z1640,Z2412,Z3656⟩,⟨(R u70 Z1102 70),Z1881,(R u52 (R u50 Z2661 50) 52),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1118 7),Z1892,(R u52 Z2666 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4011,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1374 u123 123),(R (R Z2141 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,Z1519,Z2304,Z3305⟩,⟨(R Z894 u114 114),(R u65 Z1675 65),Z2418,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3950,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1194,(R u70 Z1950 70),(R u50 Z2770 50)⟩,⟨⟨(R u76 Z448 76),Z4046,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1406,(R Z2192 u41 41),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4121,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1562,Z2332,Z3331⟩,⟨Z931,Z1724,(R Z2458 u64 64),Z3776⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3968,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1258 121),(R u119 (R u71 Z2004 71) 119),(R u119 Z2835 119)⟩,⟨⟨(R u76 Z506 76),Z4064,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1423,Z2226,Z3196⟩,⟨⟨Z749,Z4139,Z749,Z749⟩,Z1584,Z2365,Z3422⟩,⟨(R Z1000 u116 116),Z1774,(R u121 Z2528 121),Z3864⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3990,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1318,Z2061,(R u119 Z2855 119)⟩,⟨⟨(R u76 Z568 76),Z4084,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1481,(R u76 Z2258 76),(R u119 Z3257 119)⟩,⟨⟨(R u65 Z828 65),Z4162,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1626,Z2385,Z3613⟩,⟨(R u6 Z1069 6),Z1829,(R u52 (R u50 Z2650 50) 52),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1142 71),(R Z1904 u69 69),(R u119 Z2730 119)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4032,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1379,Z2160,(R u121 Z2976 121)⟩,⟨⟨(R Z630 u69 69),Z4108,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1525,Z2311,Z3309⟩,⟨Z898,(R u65 Z1682 65),Z2422,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1204,(R u7 Z1967 7),Z2783⟩,⟨⟨(R u76 Z459 76),Z4050,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1410,(R (R Z2196 u41 41) u59 59),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4126,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1566,Z2340,Z3339⟩,⟨Z942,(R Z1744 u114 114),Z2464,Z3803⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3972,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,Z2025,(R u119 Z2839 119)⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,Z1457,Z2234,Z3201⟩,⟨⟨(R u76 Z772 76),Z4144,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1590,Z2369,Z3443⟩,⟨Z1004,Z1780,(R Z2537 u114 114),Z3874⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3996,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1322,(R u121 Z2098 121),Z2859⟩,⟨⟨(R u76 Z574 76),Z4088,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1494,(R u76 Z2262 76),Z3293⟩,⟨⟨(R u65 Z837 65),Z4166,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1633,Z2389,Z3619⟩,⟨(R u70 Z1089 70),(R Z1848 u116 116),(R u52 Z2654 52),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R u119 Z2742 119)⟩,⟨⟨(R u65 Z405 65),Z4036,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1386,Z2165,(R Z2998 u114 114)⟩,⟨⟨(R u70 Z664 70),Z4112,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1533,(R Z2323 u125 125),Z3315⟩,⟨Z909,Z1693,Z2430,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1213,(R u71 Z1991 71),Z2794⟩,⟨⟨Z474,Z4054,Z474,Z474⟩,Z1414,(R Z2217 u123 123),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u71 Z721 71),Z4130,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2356,Z3373⟩,⟨Z951,Z1751,Z2481,Z3830⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3976,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1295 u58 58),Z2042,(R u119 Z2844 119)⟩,⟨⟨(R u76 Z556 76),Z4075,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1466,Z2250,(R Z3207 u125 125)⟩,⟨⟨(R u76 Z784 76),Z4154,(R u76 Z784 76),(R u76 Z784 76)⟩,(R Z1611 u64 64),Z2376,Z3564⟩,⟨Z1037,Z1789,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3879⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4003,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1346 u25 25) u59 59),(R u121 Z2106 121),(R u119 Z2893 119)⟩,⟨⟨(R u76 Z578 76),Z4094,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1510,Z2266,Z3297⟩,⟨Z856,Z1637,Z2409,Z3645⟩,⟨(R u70 Z1097 70),Z1852,(R u52 (R u50 Z2658 50) 52),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3946,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u119 (R u71 Z1156 71) 119),(R u70 Z1944 70),(R u50 Z2754 50)⟩,⟨⟨Z417,Z4042,Z417,Z417⟩,Z1402,Z2169,Z3091⟩,⟨⟨(R u70 Z673 70),Z4117,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1540,(R Z2328 u125 125),Z3319⟩,⟨Z925,(R u50 Z1707 50),Z2435,Z3759⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3962,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1251 121),(R u71 Z1999 71),(R Z2804 u114 114)⟩,⟨⟨(R Z496 u12 12),Z4059,(R Z496 u12 12),(R Z496 u12 12)⟩,(R u76 Z1418 76),(R Z2222 u123 123),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 Z729 71),Z4135,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2360,Z3384⟩,⟨Z979,Z1763,Z2485,Z3860⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3982,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1307,Z2051,(R u119 Z2849 119)⟩,⟨⟨(R u76 Z563 76),Z4079,(R u76 Z563 76),(R u76 Z563 76)⟩,(R Z1477 u125 125),Z2254,(R u61 Z3227 61)⟩,⟨⟨(R u1 Z804 1),Z4158,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1616,Z2380,Z3574⟩,⟨Z1048,Z1799,(R u119 Z2639 119),Z3883⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4007,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1370 u123 123),Z2117,(R u121 Z2933 121)⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,Z1514,Z2270,Z3301⟩,⟨Z873,(R u1 Z1644 1),Z2413,Z3663⟩,⟨(R u70 Z1103 70),Z1883,(R u52 (R u50 Z2662 50) 52),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1122 7),Z1895,(R u52 Z2667 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4012,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,Z2154,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,Z1520,Z2306,Z3306⟩,⟨(R Z895 u114 114),(R u65 Z1676 65),Z2419,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3951,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1196,(R u70 Z1951 70),(R u50 Z2771 50)⟩,⟨⟨(R u76 Z450 76),Z4047,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u76 Z1407 76),(R (R Z2193 u41 41) u59 59),(R Z3101 u123 123)⟩,⟨⟨Z682,Z4122,Z682,Z682⟩,Z1563,Z2334,Z3333⟩,⟨Z933,Z1730,(R Z2460 u64 64),Z3780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3969,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1260 121),Z2011,(R u119 Z2836 119)⟩,⟨⟨(R u76 Z507 76),Z4065,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1428,Z2228,Z3198⟩,⟨⟨Z755,Z4141,Z755,Z755⟩,Z1585,Z2366,Z3424⟩,⟨(R Z1001 u116 116),Z1775,(R u121 Z2529 121),Z3866⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3991,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1319,Z2062,(R u119 Z2856 119)⟩,⟨⟨(R u76 Z569 76),Z4085,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1482,(R u76 Z2259 76),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1627,Z2386,Z3614⟩,⟨(R u6 Z1074 6),Z1832,(R u52 (R u50 Z2651 50) 52),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z2736⟩,⟨⟨(R u65 Z396 65),Z4033,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1380,Z2161,(R u121 Z2978 121)⟩,⟨⟨(R Z631 u69 69),Z4109,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1526,Z2315,Z3310⟩,⟨Z900,(R u65 Z1684 65),Z2424,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1207,(R u7 Z1971 7),Z2787⟩,⟨⟨(R u76 Z460 76),Z4051,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u76 Z1411 76),Z2201,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u71 Z714 71),Z4127,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1567,Z2341,Z3341⟩,⟨Z945,(R Z1745 u114 114),Z2472,Z3823⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3973,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1291 u25 25) u58 58),Z2028,(R u119 Z2840 119)⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,Z1459,Z2235,Z3204⟩,⟨⟨(R u76 Z777 76),Z4145,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1601,Z2371,Z3472⟩,⟨(R Z1025 u5 5),Z1783,(R u52 (R u50 Z2553 50) 52),Z3875⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3997,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1339,(R u121 Z2100 121),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u76 Z575 76),Z4089,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1496,Z2263,Z3294⟩,⟨⟨Z840,Z4167,Z840,Z840⟩,Z1634,Z2390,Z3620⟩,⟨(R u70 Z1091 70),(R Z1849 u116 116),(R u52 Z2655 52),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u119 (R u71 Z1152 71) 119),(R u70 Z1938 70),Z2745⟩,⟨⟨(R u65 Z408 65),Z4037,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1388,Z2166,Z3052⟩,⟨⟨(R u70 Z667 70),Z4113,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,(R Z2325 u125 125),Z3316⟩,⟨Z913,Z1698,Z2432,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1214,(R u71 Z1993 71),(R Z2800 u114 114)⟩,⟨⟨Z490,Z4055,Z490,Z490⟩,(R u76 Z1415 76),(R Z2219 u123 123),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u71 Z723 71),Z4131,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2357,Z3375⟩,⟨Z952,Z1754,Z2482,Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3977,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1296,Z2043,(R u119 Z2845 119)⟩,⟨⟨(R u76 Z557 76),Z4076,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1468,Z2251,(R Z3208 u125 125)⟩,⟨⟨Z789,Z4155,Z789,Z789⟩,(R Z1612 u64 64),Z2377,Z3566⟩,⟨Z1039,Z1794,Z2594,Z3880⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4004,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1347 u59 59),(R u121 Z2107 121),(R u119 Z2894 119)⟩,⟨⟨(R u76 Z579 76),Z4096,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1511,(R u76 Z2267 76),Z3298⟩,⟨(R u50 Z860 50),Z1638,Z2410,Z3647⟩,⟨(R u70 Z1099 70),(R Z1875 u5 5),(R u52 (R u50 Z2659 50) 52),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3947,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1163,(R u70 Z1946 70),Z2755⟩,⟨⟨Z421,Z4043,Z421,Z421⟩,Z1403,Z2170,Z3094⟩,⟨⟨(R u70 Z674 70),Z4118,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1541,Z2329,Z3320⟩,⟨Z926,(R u50 Z1710 50),Z2439,Z3760⟩⟩,⟨⟨⟨Z190,Z3963,Z190,Z190⟩,(R u121 Z1252 121),(R u119 (R u71 Z2000 71) 119),(R Z2805 u114 114)⟩,⟨⟨(R u76 Z501 76),Z4060,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1419,Z2223,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u71 Z730 71),Z4136,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2361,Z3385⟩,⟨Z985,Z1769,Z2486,Z3861⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3984,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1312,Z2054,(R u119 Z2850 119)⟩,⟨⟨(R u76 Z564 76),Z4080,(R u76 Z564 76),(R u76 Z564 76)⟩,(R Z1478 u125 125),Z2255,(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4159,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1622,Z2381,Z3575⟩,⟨(R Z1051 u69 69),Z1800,(R (R Z2644 u116 116) u123 123),Z3885⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4008,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1371 u123 123),Z2135,(R u121 Z2934 121)⟩,⟨⟨Z616,Z4100,Z616,Z616⟩,Z1516,Z2276,Z3302⟩,⟨Z876,(R u1 Z1653 1),Z2414,Z3690⟩,⟨Z1105,Z1884,(R u52 (R u50 Z2663 50) 52),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
