import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1866860 : Store4 := (node (node (node (node (node (lf 548899) (lf 35737953542185) (lf 68725987057741) (lf 3375485)) (node (lf 46732801155093) (lf 69823216705591) (lf 130857454583974) (lf 138548666662936)) (node (lf 8191210140627843104918) (lf 128107668906181) (lf 16175194345) (lf 119860995244116)) (node (lf 129204361715875) (lf 14698569923) (lf 3195179) (lf 129204361715875))) (node (node (lf 1351813) (lf 136901614280873) (lf 9298167940976408625308) (lf 11275378728)) (node (lf 819742003734659206) (lf 12953575613) (lf 1925227) (lf 100067638165556)) (node (lf 1017906985415508131) (lf 129207314800843) (lf 136904835801273) (lf 123159932829786)) (node (lf 15906349229) (lf 990910679573102740) (lf 3547567) (lf 15906349229))) (node (node (lf 1679517) (lf 103366643761306) (lf 1843297) (lf 10201653272)) (node (lf 120407060603027) (lf 1613893) (lf 59930565189709) (lf 123157516910646)) (node (lf 11745435815) (lf 14832738501) (lf 138555110064320) (lf 131957099724906)) (node (lf 62125695672361) (lf 48933972287513) (lf 3473749) (lf 62125695672361))) (node (node (lf 1187977) (lf 103916399665309) (lf 15772442787) (lf 10201735192)) (node (lf 14832345243) (lf 13490512067) (lf 69826572574799) (lf 123158187999296)) (node (lf 8560081976655523119240) (lf 1712209) (lf 3293453) (lf 8560081976655523119240)) (node (lf 103366442524820) (lf 122610245066907) (lf 3424613) (lf 103366442524820)))) (node (node (node (lf 1597575) (lf 35737953443865) (lf 123709890977997) (lf 3473789)) (node (lf 117108525703317) (lf 106115691372719) (lf 62129454227497) (lf 102265856147496)) (node (lf 87045020344130017658339344) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 131955623329876)) (node (lf 1053937981860438178) (lf 1531274456747122756) (lf 3473717) (lf 1053937981860438178))) (node (node (lf 1237127) (lf 136901614182553) (lf 53332690034719) (lf 14228168788)) (node (lf 84628054252200188107210760) (lf 12953559225) (lf 130307900334251) (lf 12080300084)) (node (lf 55528357437477) (lf 5167996997) (lf 208915598770236) (lf 138553095848026)) (node (lf 11879702699) (lf 1777753) (lf 3424585) (lf 11879702699))) (node (node (lf 9961593105864873607174) (lf 68723839311931) (lf 12986944728738600517664) (lf 13422878792)) (node (lf 120409073901723) (lf 55531042086981) (lf 132507057873101) (lf 12214845494)) (node (lf 12282290339) (lf 1695823) (lf 3195139) (lf 16107159664)) (node (lf 106114751766697) (lf 136903762026649) (lf 3359067) (lf 106114751766697))) (node (node (lf 1204243) (lf 106115557138605) (lf 1603338648727093284) (lf 15033573472)) (node (lf 14832607389) (lf 1646665) (lf 16175194319) (lf 138551351017536)) (node (lf 1400875) (lf 62127843418185) (lf 3260687) (lf 1400875)) (node (lf 105015777091751) (lf 999920078253801626) (lf 3359083) (lf 105015777091751)))) (node (node (node (lf 873787397950718084) (lf 136901614297269) (lf 139103053766869) (lf 3383707)) (node (lf 7822122132367603810436) (lf 864796144299262110) (lf 16175145161) (lf 11274993704)) (node (lf 8265006124671490523280) (lf 58829979639883) (lf 991319) (lf 14630469718)) (node (lf 11879686315) (lf 12544200349672429617172) (lf 3391803) (lf 11879686315))) (node (node (lf 40134926082057) (lf 1414164371881811994) (lf 69825498701903) (lf 1089636)) (node (lf 7969822186296669536392) (lf 13356277955) (lf 1071986469458493610) (lf 131953475846196)) (node (lf 99517413499043) (lf 7315628109) (lf 139104060407996) (lf 131956428636256)) (node (lf 11745452199) (lf 48934106603545) (lf 3195211) (lf 11745452199))) (node (node (lf 1433759) (lf 68723839311917) (lf 15101321433) (lf 15033491552)) (node (lf 1946378261) (lf 117111747289283) (lf 1135039063399416012) (lf 12483067962)) (node (lf 26940786647049) (lf 16040730831) (lf 3482023) (lf 26940786647049)) (node (lf 1482805) (lf 1008925627771322520) (lf 3408225) (lf 1482805))) (node (node (lf 14161191059) (lf 7084401006900703232156) (lf 15637995687) (lf 98966247473176)) (node (lf 10805829783) (lf 99135754527527676485877768) (lf 1080995317913600174) (lf 119860189937736)) (node (lf 10994520702001000833058) (lf 123709085573325) (lf 3277083) (lf 10994520702001000833058)) (node (lf 104465954168982) (lf 53332555817045) (lf 3408241) (lf 104465954168982)))) (node (node (node (lf 303109) (lf 136901614297257) (lf 123709890928845) (lf 3506559)) (node (lf 100615985504407) (lf 11806208975238779568176) (lf 15638012073) (lf 128654135607336)) (node (lf 15235063971) (lf 120410282221763) (lf 2039929) (lf 16107044950)) (node (lf 11879686309) (lf 990910679573217476) (lf 3408193) (lf 11879686309))) (node (node (lf 7379382255801213173892) (lf 105015911211163) (lf 123710025195679) (lf 16912523388)) (node (lf 50031738724379) (lf 14161600707) (lf 62129722712165) (lf 105565330604086)) (node (lf 810742502202318980) (lf 15906480331) (lf 16980582593) (lf 15704342628)) (node (lf 16040452263) (lf 48934106505241) (lf 3342673) (lf 16040452263))) (node (node (lf 139273) (lf 106115557187765) (lf 1925347) (lf 16644104312)) (node (lf 85837127663781805736280084) (lf 954875284410613892) (lf 1957999) (lf 109964048269376)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 3211529) (lf 89464347826477860678565896)) (node (lf 1387141674136010772) (lf 122610379350171) (lf 3514795) (lf 1387141674136010772))) (node (node (lf 1220629) (lf 35738356244535) (lf 16040648871) (lf 10201251864)) (node (lf 14966579355) (lf 110514274869385) (lf 13577312605488510992464) (lf 131954818023496)) (node (lf 102815948431523) (lf 8855446076609906933904) (lf 3424553) (lf 102815948431523)) (node (lf 35737953558581) (lf 68725718605909) (lf 3506545) (lf 35737953558581))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737953542169) (lf 68725987057693) (lf 3391869)) (node (lf 99516071190675) (lf 69823216705567) (lf 130857051930790) (lf 10201579544)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 16175194321) (lf 123159530176596)) (node (lf 129205167055019) (lf 14698569875) (lf 3309867) (lf 129205167055019))) (node (node (lf 1613957) (lf 136901614280857) (lf 1826911) (lf 12080685108)) (node (lf 1253401) (lf 12953575609) (lf 1630363545496281162) (lf 102266661453876)) (node (lf 1351717) (lf 129207314768067) (lf 136904768684216) (lf 14630551642)) (node (lf 3288719403) (lf 52232641372183) (lf 3178821) (lf 3288719403))) (node (node (lf 1679533) (lf 104466155389082) (lf 53332690018337) (lf 11275395112)) (node (lf 120409073885339) (lf 46734412128323) (lf 68727060930661) (lf 12214632502)) (node (lf 12282306727) (lf 15906480325) (lf 138555109933248) (lf 138554169589866)) (node (lf 62126769446957) (lf 53332287234073) (lf 3490133) (lf 62126769446957))) (node (node (lf 1319057) (lf 139100906021045) (lf 59930162274341) (lf 12080783412)) (node (lf 12684894365) (lf 13893181639) (lf 69826572574767) (lf 12885721152)) (node (lf 8560118005452542083208) (lf 53331750412361) (lf 3326221) (lf 8560118005452542083208)) (node (lf 101167217803412) (lf 120410684874907) (lf 3457381) (lf 101167217803412)))) (node (node (node (lf 1335443) (lf 106115288719541) (lf 139103322218715) (lf 3506557)) (node (lf 117110136316053) (lf 106115691372703) (lf 57731139051561) (lf 105564391079976)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 1859795) (lf 136353669906516)) (node (lf 3288703019) (lf 1531274456747122708) (lf 3506485) (lf 3288703019))) (node (node (lf 1368199) (lf 1531963) (lf 53332690001999) (lf 704517)) (node (lf 84628054252200188107194376) (lf 12953559201) (lf 130307900137643) (lf 123157382692916)) (node (lf 55528894308389) (lf 5436448837) (lf 208915598639164) (lf 14630764634)) (node (lf 11879702695) (lf 53332287348821) (lf 3457353) (lf 11879702695))) (node (node (lf 1302663) (lf 68723570860085) (lf 12986944728738332016672) (lf 14228185172)) (node (lf 120409073868947) (lf 97926090784102505085681668) (lf 132507057873069) (lf 105565599039546)) (node (lf 12282355879) (lf 14027448523) (lf 3219847) (lf 16644030584)) (node (lf 132503030833321) (lf 136904298930377) (lf 3391835) (lf 132503030833321))) (node (node (lf 1812111379) (lf 106115557138589) (lf 1603340847750348836) (lf 1032209)) (node (lf 2214846491) (lf 48933703852101) (lf 16175194287) (lf 12885934144)) (node (lf 58827831877675) (lf 62128917192781) (lf 3408153) (lf 58827831877675)) (node (lf 105015777091735) (lf 990912328639266970) (lf 3391851) (lf 105015777091735)))) (node (node (node (lf 1089541) (lf 106115288719529) (lf 121510733455517) (lf 3408255)) (node (lf 1237015) (lf 864796144030826654) (lf 16175145129) (lf 119858042454056)) (node (lf 2885984291) (lf 58829979607107) (lf 1040471) (lf 15033172054)) (node (lf 11611234469) (lf 121510330785941) (lf 3522875) (lf 11611234469))) (node (node (lf 79790579942186610048679940) (lf 1414163272302936090) (lf 69825498701855) (lf 15704563818)) (node (lf 7969822190145161576584) (lf 13624713411) (lf 1062978719843958954) (lf 138550545711156)) (node (lf 99517413531813) (lf 14027432139) (lf 1720444884026638398) (lf 136354475212896)) (node (lf 12819226795) (lf 53332287348809) (lf 3342667) (lf 12819226795))) (node (node (lf 1695903) (lf 68723839311901) (lf 15101321425) (lf 1106020)) (node (lf 2214830101) (lf 117111747322053) (lf 1135039063399415980) (lf 131953878499386)) (node (lf 89464347826477860678582308) (lf 13893198023) (lf 3514795) (lf 89464347826477860678582308)) (node (lf 1387141674337476644) (lf 1794139) (lf 3440993) (lf 1387141674337476644))) (node (node (lf 10403111059) (lf 9298023808194401632412) (lf 16040878279) (lf 105563317338136)) (node (lf 12819112095) (lf 99135754527527676485861384) (lf 1974385) (lf 123158724870216)) (node (lf 10994736874783114616866) (lf 132505178595529) (lf 3490077) (lf 10994736874783114616866)) (node (lf 101167352037526) (lf 53332555817037) (lf 3441009) (lf 101167352037526)))) (node (node (node (lf 565253) (lf 136901614297241) (lf 123709890928797) (lf 1105925)) (node (lf 100615985488019) (lf 11806208975238779568160) (lf 136905372803273) (lf 131952670539816)) (node (lf 11476983971) (lf 129206375243971) (lf 16712016089) (lf 16643981398)) (node (lf 12685025453) (lf 990910679573217428) (lf 3440961) (lf 12685025453))) (node (node (lf 7379454313395251101828) (lf 104466222637226) (lf 123160269373646) (lf 1032197)) (node (lf 50031738707987) (lf 14161633475) (lf 68727060930667) (lf 109963377180726)) (node (lf 1368103) (lf 14027432133) (lf 16712081633) (lf 16107044964)) (node (lf 16040583343) (lf 53332287332425) (lf 3375445) (lf 16040583343))) (node (node (lf 270353) (lf 106115557187757) (lf 1859779) (lf 16912539772)) (node (lf 10805813403) (lf 954875284611965060) (lf 69826572574827) (lf 116561118134336)) (node (lf 97318121824421) (lf 16040714439) (lf 3178765) (lf 97318121824421)) (node (lf 11363464596172608667668) (lf 121510733439179) (lf 3539297) (lf 11363464596172608667668))) (node (node (lf 46731190509587) (lf 69823350956091) (lf 130857454813382) (lf 123155503644696)) (node (lf 12819095703) (lf 119311039013063) (lf 13577312605488510992432) (lf 138551887888456)) (node (lf 129204227498147) (lf 14698586323) (lf 3506473) (lf 129204227498147)) (node (lf 31339772813337) (lf 53332555767885) (lf 3449251) (lf 31339772813337))))) (node (node (node (node (lf 1204359) (lf 31339638497305) (lf 105180088500219139439820828) (lf 3416479)) (node (lf 117110136283283) (lf 106115691405495) (lf 1908841) (lf 98967321215016)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 16175194289) (lf 14227898452)) (node (lf 129205167022243) (lf 981901281160872082) (lf 3391797) (lf 129205167022243))) (node (node (lf 73735) (lf 136902151184553) (lf 53332690034775) (lf 12885991488)) (node (lf 84628054252200188107210772) (lf 12953575601) (lf 1630363545496281130) (lf 105565196386356)) (node (lf 55528088969251) (lf 981897982156300482) (lf 2072701) (lf 128657491050586)) (node (lf 4228259887) (lf 6376054807) (lf 3342661) (lf 4228259887))) (node (node (lf 918828892453732484) (lf 1548349) (lf 53332689952801) (lf 12080701492)) (node (lf 102815008776339) (lf 55531042021443) (lf 68727060930605) (lf 128655075131446)) (node (lf 100617059360931) (lf 15906611405) (lf 138554573062336) (lf 15704506474)) (node (lf 62126769446953) (lf 136904298930389) (lf 3539285) (lf 62126769446953))) (node (node (lf 1450129) (lf 139100906021037) (lf 1603340847951945796) (lf 704529)) (node (lf 12684861589) (lf 13893165251) (lf 16175194347) (lf 128655746220096)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 3162383) (lf 8560118009301034123400)) (node (lf 103366241058964) (lf 999920078253867210) (lf 3506533) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 101717107974313) (lf 123709890977949) (lf 3539325)) (node (lf 117110136348821) (lf 105015911309487) (lf 62129453998121) (lf 109962437656616)) (node (lf 123708011454617) (lf 1663051) (lf 1851602) (lf 138552693194836)) (node (lf 3020251173) (lf 1531272257522401300) (lf 3522869) (lf 3020251173))) (node (node (lf 1630343) (lf 34638710399003) (lf 69825498701911) (lf 1089622)) (node (lf 119307280507029) (lf 7121298999747529801888) (lf 1071986469458690250) (lf 12080414772)) (node (lf 55528894341157) (lf 6241787981) (lf 16980484285) (lf 15033204832)) (node (lf 12819243183) (lf 48934106603593) (lf 3490121) (lf 12819243183))) (node (node (lf 1433735) (lf 68723570860061) (lf 12986944727638820388896) (lf 704519)) (node (lf 837756402579759250) (lf 97926681079912863791333380) (lf 139104127639757) (lf 109963645616186)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 3416479) (lf 16912466044)) (node (lf 7084346957107568115856) (lf 136904298930329) (lf 3277149) (lf 7084346957107568115856))) (node (node (lf 10134659219) (lf 139100905971885) (lf 13134568226422339960868) (lf 1187966)) (node (lf 6375596055) (lf 99135754527527676485877828) (lf 16040943823) (lf 116561655005256)) (node (lf 58827831894059) (lf 62128917192777) (lf 3424537) (lf 58827831894059)) (node (lf 105015642742935) (lf 999919527894007962) (lf 3457387) (lf 105015642742935)))) (node (node (node (lf 73733) (lf 106115288719513) (lf 139103053766861) (lf 3441023)) (node (lf 47830836387863) (lf 860289795624386718) (lf 16712016073) (lf 123156577386536)) (node (lf 11208532131) (lf 12175256455500821782594) (lf 1040439) (lf 819286)) (node (lf 12684992683) (lf 121510599237781) (lf 3350935) (lf 12684992683))) (node (node (lf 110512261243017) (lf 105016045559963) (lf 69825364451415) (lf 16107217008)) (node (lf 7969822190145161560200) (lf 15235326147) (lf 1071985919098699946) (lf 12080627764)) (node (lf 774711505958748292) (lf 13758980293) (lf 16980582641) (lf 138553498501216)) (node (lf 16040452267) (lf 66526963769431) (lf 3178833) (lf 16040452267))) (node (node (lf 1695919) (lf 68723570810925) (lf 15101305049) (lf 15704580202)) (node (lf 6241394717) (lf 918844288368394372) (lf 1080994218401956012) (lf 138550948364346)) (node (lf 89464347826474012186542088) (lf 14966972619) (lf 3547567) (lf 89464347826474012186542088)) (node (lf 1387141674337476628) (lf 1558297154291458122) (lf 3473761) (lf 1387141674337476628))) (node (node (lf 14161207443) (lf 9298023808193998979228) (lf 16040878247) (lf 109961363914776)) (node (lf 10671579287) (lf 119310502125765) (lf 62129856913489) (lf 13422592072)) (node (lf 102816082665643) (lf 123709085556937) (lf 3277089) (lf 102816082665643)) (node (lf 855785096552431766) (lf 68725987057755) (lf 3457393) (lf 855785096552431766)))) (node (node (node (lf 1122437) (lf 136902151184565) (lf 139103053717709) (lf 1089553)) (node (lf 711652314142883974) (lf 11806208975238511067168) (lf 136905372803241) (lf 138549740404776)) (node (lf 15235080355) (lf 129207314784459) (lf 16712016057) (lf 16912449622)) (node (lf 12684992677) (lf 972894631594852500) (lf 3506497) (lf 12684992677))) (node (node (lf 9887797121271134814212) (lf 104466222637210) (lf 123160269373598) (lf 1089662)) (node (lf 10404368998033204142098) (lf 15235375299) (lf 62129722712109) (lf 116560447045686)) (node (lf 11342766243) (lf 14832771277) (lf 16712081601) (lf 16912449636)) (node (lf 1450033) (lf 66526963769429) (lf 3391829) (lf 1450033))) (node (node (lf 401425) (lf 106115557187741) (lf 1859747) (lf 1032199)) (node (lf 10537361557) (lf 1630279) (lf 62129856929871) (lf 12885606464)) (node (lf 101716168319113) (lf 16040845519) (lf 3195149) (lf 101716168319113)) (node (lf 103916265447589) (lf 121510733439131) (lf 3375461) (lf 103916265447589))) (node (node (lf 46732801122323) (lf 69823350956087) (lf 130857454813350) (lf 10201366552)) (node (lf 14966579351) (lf 114912455614601) (lf 13577312605488242360368) (lf 13422805064)) (node (lf 129205167038635) (lf 14295916739) (lf 3522857) (lf 129205167038635)) (node (lf 35737953558569) (lf 68725987057749) (lf 3187075) (lf 35737953558569))))) (node (node (node (node (lf 1335431) (lf 66524279119897) (lf 123709890978005) (lf 3441021)) (node (lf 99516339658901) (lf 106115691405471) (lf 62129454227529) (lf 100066832859176)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 16175177961) (lf 128657088397396)) (node (lf 837765199746654370) (lf 1744981) (lf 3424565) (lf 837765199746654370))) (node (node (lf 1122439) (lf 136902151184537) (lf 69825498701915) (lf 13422862408)) (node (lf 84628054252196339615170568) (lf 12953575585) (lf 131407546245291) (lf 109963242962996)) (node (lf 55528894275619) (lf 1053955576194228418) (lf 208915598770268) (lf 136354072559706)) (node (lf 4228243499) (lf 12617996333166656798742) (lf 3408201) (lf 4228243499))) (node (node (lf 385055) (lf 35738222026805) (lf 12986944728738600517712) (lf 12886007872)) (node (lf 120407194820755) (lf 55531042054213) (lf 68726792429613) (lf 131953610063926)) (node (lf 11745419427) (lf 8707854109071898132676) (lf 3162371) (lf 138554572243056)) (node (lf 132503030849705) (lf 136903762026697) (lf 3424599) (lf 132503030849705))) (node (node (lf 1712273) (lf 139100906021021) (lf 1603340847951945764) (lf 1187926)) (node (lf 14832345237) (lf 927851487757353094) (lf 132507192090799) (lf 131954281152576)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 3211535) (lf 8560118009301034107016)) (node (lf 846777897163456660) (lf 999920078253867162) (lf 3539301) (lf 846777897163456660)))) (node (node (node (lf 1597603) (lf 101717107974297) (lf 121510733455565) (lf 3359103)) (node (lf 6641530511650192507012) (lf 105015911309471) (lf 16712081641) (lf 116559507521576)) (node (lf 8265006124671624773776) (lf 58829979623499) (lf 1040505) (lf 14228111444)) (node (lf 4094042157) (lf 1531274456545656852) (lf 3359035) (lf 4094042157))) (node (node (lf 1122313) (lf 1414164371881812010) (lf 53332690001951) (lf 15033475168)) (node (lf 119307280507017) (lf 5033730115) (lf 1071986469458690218) (lf 128654940913716)) (node (lf 99517145063587) (lf 6241755205) (lf 16980353213) (lf 128657893703776)) (node (lf 16040468655) (lf 66526426882133) (lf 3162443) (lf 16040468655))) (node (node (lf 1695879) (lf 68723839311925) (lf 15101321437) (lf 1106006)) (node (lf 981871590655615122) (lf 117111478853827) (lf 139104127639725) (lf 12482953274)) (node (lf 31339370061861) (lf 14966989007) (lf 3449251) (lf 31339370061861)) (node (lf 8855301943827497320592) (lf 136903761928345) (lf 3318163) (lf 8855301943827497320592))) (node (node (lf 10403094675) (lf 139100905971869) (lf 15638225063) (lf 92369177608216)) (node (lf 10805829787) (lf 99135754527523827993837576) (lf 16040943791) (lf 13422477384)) (node (lf 58827831861283) (lf 101553310987325458780586000) (lf 3490073) (lf 58827831861283)) (node (lf 104465954168998) (lf 1810525) (lf 3285391) (lf 104465954168998)))) (node (node (node (lf 172037) (lf 136902151184567) (lf 139103053766813) (lf 3473791)) (node (lf 100615582834835) (lf 1581121) (lf 16712016041) (lf 11275108392)) (node (lf 11476967587) (lf 120410416455883) (lf 712759) (lf 15704342614)) (node (lf 15906218155) (lf 121510330671253) (lf 3375425) (lf 15906218155))) (node (node (lf 6198790635083801870468) (lf 103916399583387) (lf 123710025195727) (lf 16644087928)) (node (lf 1269787) (lf 13624729795) (lf 1941613) (lf 102266795671606)) (node (lf 810742502000967812) (lf 14832738507) (lf 16980582625) (lf 15033417824)) (node (lf 12819226791) (lf 53332287348761) (lf 3211601) (lf 12819226791))) (node (node (lf 927837191354318982) (lf 68723570810909) (lf 8302034753247350751392) (lf 16107233392)) (node (lf 6241624093) (lf 954873085387358340) (lf 1135039063399170220) (lf 12483280954)) (node (lf 89464347826477860678582280) (lf 16040714443) (lf 3383707) (lf 89464347826477860678582280)) (node (lf 1387139475112755220) (lf 1558297154291458074) (lf 3490145) (lf 1387139475112755220))) (node (node (lf 945840594210685075) (lf 1564735) (lf 15235342503) (lf 116558433779736)) (node (lf 12819095707) (lf 128106595147973) (lf 62129856716849) (lf 128656283091016)) (node (lf 129204361732267) (lf 8855446076609906966672) (lf 3408169) (lf 129204361732267)) (node (lf 104465886920854) (lf 53332555816989) (lf 3482023) (lf 104465886920854)))) (node (node (node (lf 1220741) (lf 101716973658265) (lf 139103053717661) (lf 10201636888)) (node (lf 819738705199775878) (lf 11806208974138999439392) (lf 136904835670185) (lf 11275321384)) (node (lf 15235113123) (lf 120410416439491) (lf 16711884985) (lf 1032278)) (node (lf 15906218149) (lf 990909030104334484) (lf 3522881) (lf 15906218149))) (node (node (lf 1417373) (lf 855787295844155546) (lf 123160269275294) (lf 1105937)) (node (lf 120407194837147) (lf 8338874188302428700867) (lf 68726792478821) (lf 12214517814)) (node (lf 100617059377319) (lf 15906513101) (lf 16711950529) (lf 1032292)) (node (lf 35737416605737) (lf 53332287332377) (lf 3424597) (lf 35737416605737))) (node (node (lf 663569) (lf 103916399665325) (lf 15772442819) (lf 1106046)) (node (lf 12684861595) (lf 113812943986883) (lf 62129856929839) (lf 119859653066816)) (node (lf 8560118009301034123428) (lf 8781650092566125297862) (lf 3260685) (lf 8560118009301034123428)) (node (lf 103366442524836) (lf 121510733373595) (lf 3391845) (lf 103366442524836))) (node (node (lf 29139004497941) (lf 69823350956063) (lf 127558517047462) (lf 131951596797976)) (node (lf 14966841503) (lf 119310502125705) (lf 13577312604388730732592) (lf 14227783764)) (node (lf 102816082649251) (lf 14295916691) (lf 3162411) (lf 102816082649251)) (node (lf 35737953558553) (lf 53332555767837) (lf 3219847) (lf 35737953558553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2c38d83ab0e65 0xef41d787128e17 0x1bfc1da8702875f 0x78a1d7c70b075e) (w 0xacc25643b5825e 0x153c30343bd856a 0x122399c5270e17 0xc7c15f474f8ace)) (q (w 0x14a216fc2df0ea3 0x1d562618753849e 0x1123abc2590479 0x156a3acc4cf099a) (w 0xc01e85470bfa 0x117c19184b28a8f 0xf42a5855c8eb7 0x1122aec5670a97))) (q (q (w 0x12bc25a81a10672 0x1d7613387588acf 0x14323afc4150089 0x15442f1476188b2) (w 0x1d8e06583e68aa3 0x15a3b2c0790715 0x18442f447678376 0x128c3b4c6010bd3)) (q (w 0x128a3b5c4bf0ea6 0x139425a476d897e 0x4f424b847e8edf 0x1dce25c84a48ee3) (w 0x1d9a3bac1850969 0x17f42d1476786b6 0x68c0b845af8b5e 0x1dde163846882e3)))) (q (q (q (w 0x7ca3bcc24b03a5 0x154c2d6477b8422 0x155e2ab858e8b5b 0x183a2c7c3f50a55) (w 0x15442c4460f8c22 0x1df611085228b13 0x162a3bfc6050b79 0x75c2e1858b8bb2)) (q (w 0x178c2fb85c08f03 0x170a3c1c38d0bc7 0x8340f945538aa6 0x16362aa858c8f0b) (w 0xe323c3c20b03e1 0x180a3c4c01b002e 0x924295478b8c0a 0x1e3e10881f08f1b))) (q (q (w 0x15ba3c8c49f0ef9 0x18142ef456f8bb2 0x16123c9c5a70bbf 0x1e562cc85858c0a) (w 0x16fc226854f0ba5 0x1e5e0db80568a9f 0x1e123ccc5850ad5 0x50c23e47858286)) (q (w 0x1e7614281f08f37 0x161a3cfc70b0b7d 0x1e0c3bb47a18e16 0x1e960db82908f47) (w 0x15f22bcc5fb0af1 0x32c121457d8aaa 0x1ea610885228f4f 0x1eae2de86050ba1))))) (q (q (q (q (w 0xbca1c8c54f0721 0x9640ef454f8f26 0xdc61b883468f5b 0x171a3d7c1c502b1) (w 0x125429145c78bf6 0x1ece0a181f28f63 0x120a3dac13b03e5 0x17dc2d547b785ba)) (q (w 0x1ee6171847a8b57 0x1a6a3afc4170ebd 0x1eee39d86f90916 0x1ef637e848b0e7d) (w 0x1efe24684870d2d 0x1efc34684890de9 0xd0416c47bb8f76 0x1f0610981ee8f7f))) (q (q (w 0x1f0e275814708f9 0xf9a3e2c14302c9 0xcd416c47c786f6 0x8140eb47c98566) (w 0x14ca0ebc0810256 0x162423347cb84f6 0x151a0ebc12b03ae 0x2e405d8313061e)) (q (w 0x5ac0b783d707aa 0x11942f183888f9b 0x119439985e08f9f 0x1f4604081d48e67) (w 0x149a3e9c24f0a55 0x1e0c23247d5897e 0x1f6624380810faf 0xe2a3edc2c708c9)))) (q (q (q (w 0x50c3e047dd8102 0x156e2ad803c8f83 0x15222aec55d0091 0x12fc29445498bfe) (w 0x1f8603c81e28fbf 0x130626082c908c9 0x1f8e1f782c1073d 0x13e23f2c36d09fd)) (q (w 0x8440ef47e786da 0x1c2e38585e08fd3 0xfb22aac5550b3d 0x144c333459f864e) (w 0x1fae0a4847e8ccf 0x7ca3f6c1490905 0xe0c06647ef8432 0x1fce21284468fe3))) (q (q (w 0x13ea3fac2c70711 0x41c22447f7838a 0x1fee22c84ac8ff3 0x4ac0e985890eed) (w 0x1ffe1b684468ffb 0xefc3fc48018776 0x201609584669007 0x201e29182170a89)) (q (w 0x14ac404c78b0ba1 0x203604580b49017 0x203e306858d03a5 0x15362a686030a4d) (w 0x1192301c24b0a55 0x1da425248118986 0x1da625c8466894b 0x1432409c58703a9)))))) (q (q (q (q (q (w 0x32c2cf481586f6 0x12ec293459f801a 0x175e2ec85d6902f 0xe16005800f0709) (w 0x162e2e1858b03a9 0x17d2176c36d05d9 0xecc3ff45c38bee 0x1ffe039823c8beb)) (q (w 0x204a2d4c5fb0b51 0x15b2409c6070bf6 0x17ec2f0456d8bf6 0x149c38584668bc3) (w 0x15342f84819890e 0x17ec2df454d89f2 0x206e3cf83888b7f 0x130c163881d8a4e))) (q (q (w 0x20860e284fe903f 0x208e1c485e308d1 0x1592412c2b3064d 0xaec19345658bfa) (w 0x208a413c3e707d2 0x1e5a411c12b058e 0x16f41c447978056 0xeec3e745bd8c0a)) (q (w 0xa2c04c81f08f9f 0x77c07280909053 0xeac1c4482b83c6 0x20be07f8290905b) (w 0x9c6020804304e1 0x107620f841d0089 0x135220fc45d0fd5 0x7da3f5c041007e)))) (q (q (q (w 0x144c36448318292 0x145c38f48338d7e 0x20de4198515106b 0x1fda41cc2810461) (w 0x50c0f7483b8912 0x134402184d2907b 0x8ec06f856689a3 0x1e2c2f844d38486)) (q (w 0x130c41fc4fb0a52 0x210e0c2823a9083 0x8ea422c3f50a4d 0x152400148478236) (w 0x15261fa87008007 0x1582424c4bb0a51 0x14aa2b0c03d0b9e 0x6222e7c40304ae))) (q (q (w 0x1594024484b832e 0x21360be823a8acb 0x132626484cb0089 0x17aa427c0f90479) (w 0x17ec2c345eb8c0a 0x12ae25583ea8b0f 0x12b22f6c5f70bd9 0x17de190845909da)) (q (w 0x10842fdc04304e9 0x80c14d485181d2 0x6440e74853820e 0x1f2601187c890ab) (w 0x4d2412c3351049 0x8409b41358042 0xb6e01182da826f 0xb6216ac02305a9))))) (q (q (q (q (w 0x18c08742d98046 0x860108138821f 0x28209cc065039d 0xac0a640a18052) (w 0x27e014809e829b 0x1d9a04ec0290139 0x62c0b841cf805a 0xe6013803882e3)) (q (w 0xda031c0630221 0x1940e64037804e 0x24600f80908223 0xdda00fc01f011d) (w 0x9c01d408f80ce 0x62e01182d68077 0xde20e6c02d05cd 0x8c3df406780ce))) (q (q (w 0x19603288548047 0xca16bc21d0f59 0x11743b84015802a 0xb9e02f836e8067) (w 0xb32165c01b0595 0x16c08442cd8036 0x42622c876e80b7 0x20a21b7c45d0f85)) (q (w 0xe0c2cf4215842a 0xde6261881886ef 0x1dd22cfc48b0ff9 0x157c01e476788c2) (w 0xf62b1803c8abf 0x362024c5690091 0x164a06cc5d90ae6 0x18442e445638b42)))) (q (q (q (w 0x15ce30285908ad3 0x15fa2c8c6050b95 0x17fc2c0457f8bfa 0x164e2ff85b08b03) (w 0x1222afc5ef0abd 0x165401e40498bde 0xa60148010807b 0x42027c04f0021)) (q (w 0x9c00845958c36 0xae0158010804f 0x42016c02d0021 0x134008404b8096) (w 0x168631f8010809b 0x422d8c6430021 0x190400845c98ca6 0x176632280108b97))) (q (q (w 0x422f7c6490021 0x197c00845fd8caa 0x181632c80108bff 0x42308c6510021) (w 0x191c008461b8cb6 0x190632580108c7f 0x42321c64f0021 0x1402b40118cae)) (q (w 0x1e0038056800b 0x52004c00900ad 0xe200ac059004a 0x7401b4025803a) (w 0xe600e803a806f 0x165201dc1a900c9 0x7401340138026 0x9e30e85a0803b))))))) (q (q (q (q (q (q (w 0x172202bc6210b61 0x187c2e540598c62 0x165631185d880cb 0x17f22d0c6270bdd) (w 0x18f42ff45b18c66 0x172e31b86048b93 0x186a2ecc62f0c21 0x189431f45ef8c72)) (q (w 0x17fe31486408bfb 0x42302c62d0c85 0x82414f40118c6a 0x65c25a4611820e) (w 0x7f414c461b895a 0x4ac0e9461d84f2 0xf1c3d8461f8402 0x7840ce81348c43))) (q (q (w 0x1896042862383c6 0x120a313c12b0ef1 0x332314c02d0056 0x1e84294462f8082) (w 0x92c26186270c63 0x189600586248c4f 0x1ce2319c37f0a19 0xe231ac4bb0986)) (q (w 0x4640ef403980c2 0x116c23d40618a1a 0x18e607e809c8c6f 0x18fe1be845f0a19) (w 0x140628085070959 0x141e027804b087d 0x10ee21e80530875 0x10fa21ec4610a19)))) (q (q (q (w 0x12fc39d464180a2 0x16231ac6350e82 0x119439f464388ca 0x1d1425f873e8c8b) (w 0x1ae2322c6450c8f 0x19a140c27b0502 0x186c0c34649869e 0x192e02a8355096a)) (q (w 0x12ba327c4c90959 0x120a328c1850992 0x6e40904653828e 0xfd43954655836a) (w 0xd942ae46578e6e 0x614269436b86d6 0xd3c1ac830889a7 0x5de0bb84b08cb3))) (q (q (w 0x1cdc38f84250e55 0x109c21687108cb7 0x1c8421a87128cbf 0x187a21ac65b0cbe) (w 0x4ec0ab465b848e 0x1dc628987148edf 0x144c37f47758e7e 0x1aa23d6c70f0ef3)) (q (w 0x2ec2a347bf8a26 0x1ff604981f08f87 0x73240cc1c50fc9 0x80414c482986b6) (w 0xecc3764855838a 0xeb437948578756 0xe2242bc8570e06 0xdb437b48598f56))))) (q (q (q (q (w 0x71430846f78e82 0xd9e1b3844690b7 0x136c27c43f387e6 0xefc3ee485d86da) (w 0xdb41e1844690bf 0x218e245877690c3 0x1e06040878110bd 0xfee1ff83fb0a95)) (q (w 0x20921ffc4e508f5 0x4ac236486586aa 0x21a601882f290cf 0x21ae00480050055) (w 0x21b6230817b095d 0x204429879503a9 0x1b9426d86e690df 0x1cec26d87388dcb))) (q (q (w 0x21ce26d871690e3 0xb1c23648758e32 0x21e61d5838a90ef 0xe2a161c2c30711) (w 0x9e4364458b8b16 0x91c43742798dd6 0x21f62cf873e90f7 0x1cba43fc11b030d)) (q (w 0xa440c73109b6 0x1ac2161c55b0586 0x1d3a357c6af09b6 0x19e2161c5650586) (w 0xd8c22548838792 0x2216385852886c7 0x11221b3c40106cd 0x172a443c60b0bae)))) (q (q (q (w 0x1c02b45cb800e 0x10142af85cc9113 0x15261fe8548880b 0x1400480070b29) (w 0x41c14d45958cc6 0x198e13d85cd8492 0x222e06e806f003d 0xfaa446c14b0905)) (q (w 0x2e41eb488f81f2 0x17d406a844a9123 0x214a06ac3b306da 0x2242429c27b048e) (w 0xe0c28643f787ee 0x223e44783e49123 0xfcc2aec1030ab9 0x91c42a43f38896))) (q (q (w 0xf3c3d8485584f6 0x21ee101887a9127 0x13ea1b5c05f06d5 0x10d2262c1c1098a) (w 0x10441cd489586f6 0xcd416a489786f6 0xa7244dc2b31133 0x13fa14ec209020e)) (q (w 0x100c2ae41c18382 0xf0c43083670896 0x82433144ff86da 0x218624785228abb) (w 0x16e6173803d0b71 0x13f244ec5e108cd 0x1da202ec05f00ba 0xe6a02fc4890256)))))) (q (q (q (q (q (w 0x1f423b4c37b080e 0x158c30647d18406 0x18042b483d48ac7 0x2286163873c913f) (w 0xa2451c4e508f9 0x58a452c0070012 0x16c2453c1430432 0x7ba454c45b08ba)) (q (w 0x131c29448ab8422 0x11641ff425584aa 0x1c00285d887ff 0xca416544c78cd2) (w 0x1b4147809c8597 0x19a6108877b03de 0x94c128832d0b71 0xa7a196c5290a4e))) (q (q (w 0x17c2082c253020a 0x16e641d82538bbe 0x212a456c12b1139 0x22be11e82410366) (w 0x22c611e81950485 0x1f72459c12b0d3d 0xfc442f48b58762 0x9b4137804490bf)) (q (w 0x22de04581e084df 0xd541f548b98446 0x18b6289862c9177 0x4245ec49f0a45) (w 0x12540e648bf8986 0x230e23e84831183 0x41c3ee87ab0891 0x43a462c3ab0fbb)))) (q (q (q (w 0x231e05a80b101e2 0x71444e859b0531 0x1f5a464c12b0912 0x71430e48cb858e) (w 0x233630385288c3b 0x8fa318c63103a9 0x12ba467c0ff01f2 0x10942fa41838306)) (q (w 0x234e157831491a3 0x104446ac37b073d 0x218e095886291af 0x162a1b1c42b06c5) (w 0x93c04083fd077e 0x162e24b85228857 0x902078c0f10141 0x6ec14948d98312))) (q (q (w 0x23761fe860291b7 0x13f60e2836d09f9 0x166246fc3f90715 0xa6429488e18f16) (w 0x714127883e91c7 0x239e028809c91cb 0x12b20d6c1ad0271 0x229a474c3e506ba)) (q (w 0x144c30248a7892e 0x18b6316863c91d7 0x29231ec4950609 0x24c3da48ed820e) (w 0x23be1fe881e8f6b 0x1fe12b807f03b5 0x95e163878310c5 0x272431c4891159))))) (q (q (q (q (w 0x13bc0c148f181ea 0x20412b418388b2 0x84c142883c84af 0x4a4092854691e7) (w 0x79411081348a8f 0x136431448f583c2 0x23e607080ce91ef 0x61a47bc62d11ed)) (q (w 0x23ac2e448fb8326 0x23f606f80cc91d7 0xb52283c62d0a0d 0x168c16648ff8686) (w 0x1d76316875c859b 0x159a3acc62d0eb1 0x18b402245678c5a 0x1d7e316875e808b))) (q (q (w 0x1322415c62d1055 0x18b420e44c98c5a 0x18a63168628883b 0xaa016c62d0059) (w 0x18b4027402b8c5a 0xa63168028809f 0x193a025c62d0095 0x18b4026464f8c5a)) (q (w 0x134e31684d2809b 0x21aa328c62d0ca1 0x18b4452486b8c5a 0x9be316826e914b) (w 0x18b60f180711055 0x272480c0e5003d 0x240e0f781f301f6 0x1c004800500c9)))) (q (q (q (w 0x1d431c40658cc2 0xdec45d87c680eb 0x21404680ce8cc3 0xb840a4802c9177) (w 0x13941ff847d120b 0x241423d49078922 0x50423e490588fa 0xd1407480449213)) (q (w 0x1f6e25c87da9217 0x24361108223006d 0x112487c4970ef9 0x98402249118342) (w 0x24560ef891384be 0x78c0ef80e51221 0x245e0c284b29223 0x226248cc00d0121))) (q (q (w 0x12e42514899877a 0x246e131823a8947 0x36c09a815b0559 0x7bc11d823d0236) (w 0xfc142820b03ce 0x36c06e875681b7 0x22c1cd40db850a 0x2cc03680a082b7)) (q (w 0x211c0a640a1816a 0xab615a88fe83cf 0x119248ec2b505a9 0xdb416384f904a6) (w 0x248606583ea923f 0xb623edc4870fb5 0xff440b4923856a 0x2496470829a902f)))))))) (q (q (q (q (q (q (q (w 0x2072493c3f90a4d 0x130c399481d8976 0x24a625f84668e67 0x20aa495c0cb0481) (w 0xf92496c1e300da 0x94414c492f8646 0x24ce12485289263 0x123401882090f5d)) (q (w 0x1d8e1c187628f5f 0x143249ac08103b5 0x1dec14949378702 0xa4c08d82429273) (w 0x24f610d85229277 0x4d249fc00b0199 0x48c0ef4941822a 0x12fc3ef8467048a))) (q (q (w 0x10ae101842a9287 0x2aa4a2c0210241 0xf24430456b8ad6 0x21a423187e4928f) (w 0x15e42d485c302b2 0xdb422585d30baa 0xc41048107038a 0x147c0f841598916)) (q (w 0x118e006801e8897 0xe841cd837d05a9 0x1ffe3ff809c8bab 0x1cca4a4c2b70399) (w 0xc2a4a5c2c707fa 0x22b4466494d893e 0x98c29848cd849e 0x254608b8134929f)))) (q (q (q (w 0x92449988e10c39 0x254e114858a8c3b 0x14a2333c6670cd9 0x93c407466d8496) (w 0x2040fd81d4901f 0x18c6125863083f7 0x74a42ec48d10b9 0x5520e9c24f03f2)) (q (w 0x15b42bc80a90f6a 0x25561fe882c8f6b 0x7142c285990c21 0x2566289871c92af) (w 0x1c435495b8e9a 0x1e5e333879690d7 0x1400480070c51 0x3d43ff495d8cce))) (q (q (w 0x23c23ffc23d03ee 0x1ee44ae48f180e6 0x1400485fc8f73 0x167a4afc667000e) (w 0xd34185459f8402 0x11644544307860e 0x23ee08b88fa9153 0xb2a43fc1b110fd)) (q (w 0x118448b42af855e 0x194e22e86528597 0x192a483c459120d 0xecc1b1464b86ba) (w 0x151e00c854686c7 0x232248bc4871295 0x121c48f48c98402 0x199c06e8044923f))))) (q (q (q (q (w 0x21ae333886a9297 0x4ac3c049618372 0x258e07d81ce8f03 0x1c00480050bdd) (w 0x39413a49658cce 0x20410188ec92cf 0x25a609f81ee91db 0x10823eec3bf0fb9)) (q (w 0xfb41f280e10682 0xccc047496b8f92 0xcf421043338696 0xccc1f683e501c2) (w 0xbe417e834692db 0x1c0c1fc872085f3 0x1445242fd8a92 0xeec17645498cce))) (q (q (w 0x332176c487058e 0x20431848a580e6 0x25c601f842092df 0x7e60fc82010d0d) (w 0xc9a3f9c3ab0fe5 0x144c35a4973866e 0x93422280d892eb 0xc5405d807b07ee)) (q (w 0x16042c9800302e2 0xd940d1836b0e9e 0x13ec1628113031a 0x1ccc260846709f2) (w 0x181c2f0860b097e 0x1db430085690b86 0x1f5430485ed0ee6 0x52c23e400387fa)))) (q (q (q (w 0x2ee09e816280f7 0x200206cc4870e65 0x44e16383bb10b2 0x207a0c6c1910221) (w 0x3ec03b4191875a 0x9440e182988347 0x93606182408387 0x94607f80f707cd)) (q (w 0x11f214cc0f51149 0xadc192436b892e 0x6cc0c3444586a6 0x160625684b108c2) (w 0x12cc25681b5030d 0x229620783ea8b27 0x1dec108806d0c45 0x106c02249778016))) (q (q (w 0x213a20dc6670832 0x38414c484f81fe 0x11fc4b1847c92f3 0x22224b1c66703e6) (w 0xfa2444c6670012 0x8d4022875f063a 0x25ee333826704ca 0xc1418183cf006d)) (q (w 0x1f524bec667092a 0x2384499497f87fa 0x3a413949818cc6 0x244e33389129307) (w 0x172e33380090b95 0x112071c0e3116d 0x104e3338413081e 0x24003802d0901)))))) (q (q (q (q (q (w 0x2616333886b000a 0x12024c3c5130e99 0x262624884e905c6 0x8ec47cc0f711f1) (w 0x199c3ae498b8482 0x1d6633387588ebb 0x1122b3c6670acd 0x199c0e740458cce)) (q (w 0x963338024839f 0x1d7a01bc667006d 0x199c264475f8cce 0x1076333841c8993) (w 0x12004c6670011 0x199c00340058cce 0x193e333864e800f 0x1942269c66709a5))) (q (q (w 0x199c13746518cce 0x2456333891484df 0x2432488c6671221 0x199c485490d8cce) (w 0x242e0bc823a8ccf 0x12924c6c28503dd 0xe82252c7df097e 0x99402243a18582)) (q (w 0x96c022498f84ce 0x3dc067425d84ba 0x60400349918482 0x264e26187148303) (w 0x20a623e882908fd 0xa724cac12f03bd 0x21643f9429d838a 0x148a42cc3f1058e)))) (q (q (q (w 0x265e24f83c70432 0xda426c2651099 0x1124ccc21b0432 0x1f1c1f280c3063a) (w 0x9a4022499b86f6 0x144438f426984d6 0x116c286450f8a1e 0x267601f81348a23)) (q (w 0xa24cfc82b0122 0x4e24d0c45d08b6 0x4e60b281630332 0x18124d1c0e70121) (w 0x26960048005000e 0x20f241fc1c5107d 0xc8c2c949a7841a 0x13bc27685489353))) (q (q (w 0xa242a481f29357 0x26b614587970416 0x26be00280090b91 0x11fa109c2130f65) (w 0x93c14d49b192c2 0x26ce08f884a8537 0x2924dac45d0a19 0x29603c81d50f32)) (q (w 0x90c42781950311 0x12e42dc41d581f2 0xb1c40d45b980be 0x213e3e483049037) (w 0x2ea05cc0b90f85 0x20941f540bb825e 0x26ba3e1c37b0cc2 0x3b405449af800e))))) (q (q (q (q (w 0x24ba076c1030892 0x6dc14941038702 0x3ec07a8242925f 0x936489824c936f) (w 0xda406b818f0809 0x13ec27c85290a4e 0x23dc26d88a881af 0x99e1338044831f)) (q (w 0xd7a1b4c37b1369 0xb640c5833b05ee 0x14c21afc3e506f6 0x14c2202c3e9046a) (w 0x10162028317131e 0x1c6438b83fd1039 0x19e247bc7130dfe 0x26e638986ff077e))) (q (q (w 0x19ee1d583b10cf5 0x19ec33b83b70e05 0x12540c546779372 0x26e60a488368cf7) (w 0x120a4ddc45d0242 0x26ee22e89bb022a 0x1cb24dec5130e31 0x8e44dd49bf87fa)) (q (w 0x27061f283eb06ba 0x1b824e1c5130e91 0x13e402e83fd065a 0x18242f883890f12) (w 0x17942a885df0aa6 0xcb6216872c80bb 0x1742a9c285106d 0x1e26289864480bb)))) (q (q (q (w 0x1e2402e85130e1d 0xebc31a88f71386 0xa9c2a0405d92b6 0xd7c26c805d08ae) (w 0xcec1a48485080a 0xb6418082e90596 0xb043e4800f0316 0xd744dc848280bb)) (q (w 0xbdc4e0850b00ba 0x17600787c90316 0xf941ac835d1375 0x174330823906f6) (w 0xd4c1ab89ba854f 0x1743308239054e 0x1cdc4aa870e80bb 0xeac38f42a78e3e))) (q (q (w 0x19ea1a4c7370e1e 0x1cc202ec05d001e 0xd7e3a48719085a 0x1cd2196c32d0e29) (w 0xebe3a6871d085a 0x2652202c22103bd 0xda402e45418442 0x1e26287874a80bb)) (q (w 0x3c02e84910315 0xc5c24882d491ef 0x23dc1bd800f07ca 0x14c42a1449180ba) (w 0x8d424884370aa6 0x17424788f70cc2 0xd7428587ec80bb 0x62c17b83e907d6))))))) (q (q (q (q (q (q (w 0xb6402080cd052a 0x14c3e4800b001e 0x1c1214ac05d00aa 0x82c0ef4491937e) (w 0x21ec33f454384d2 0x1b4c37386b10e62 0x2556180839a91ef 0xb5402080cd0cc1)) (q (w 0x17414a800f0016 0x374066499580a6 0x2c330839b1377 0x2654180805306f6) (w 0xfa202ec05d052a 0x62a14ac0ff01ee 0x6ec3294995801e 0xbdc3e48295000e))) (q (q (w 0x12ba02ec05d132a 0x1d1a17bc1bb0366 0x4824cac7430972 0xf0c2a749bf82fe) (w 0x270628a86c28a9f 0x265631a89950e79 0x271607f80f70f8d 0x9ca02ec36900b9)) (q (w 0x1d324e3c0410086 0x18d429449c98c8a 0xe041c1804c9397 0x273e15a8482939b) (w 0x26ea38dc5130e35 0x1c6c3a549bb80de 0x274624a871b8a1e 0x1d343a489170e6d)))) (q (q (q (w 0x274e39f870f0dfa 0xb624eac20b0c45 0x18be00480050c5e 0x275e1c08383009d) (w 0x142e5c50f0b95 0x276e1dd871293b3 0x27761c082b50a19 0x7824efc71b0cf6)) (q (w 0x93c464421f843e 0xac615889ce9193 0xdec02a882507c9 0x12fc4c049cf93be) (w 0x26ec3e149818412 0x278e247871a93c3 0xe6a4f2c055087d 0x1c6c1e289e193c2))) (q (q (w 0xdec14889cf13ca 0xf924e7c9df138a 0xdec38d84951136 0xecc3c9886893cf) (w 0x1d2434f89c906da 0x1c7c39b86fd0d06 0x11941b6854e8f27 0x1c4c33c80310c6a)) (q (w 0x1c54348871d0e32 0x153e3c985130dde 0x1a5c396885d0e75 0x27823c9c6f50e72) (w 0x153a4f0c9c506f6 0xc0438d83c9092e 0x153e160848513c2 0x153c29f843713b1))))) (q (q (q (q (w 0x20dc4e2828913ce 0x153e4ef89cf13c6 0xf9422889e50521 0xa8444b83011136) (w 0x153c29887c31376 0xc064ef89c506f6 0xace41282b3009d 0xdec28682b50a0d)) (q (w 0x269628989a48a9f 0x153c21b89af935e 0xac4026454f851a 0x153c14988db125e) (w 0x32c15983e5138a 0xdec180805d0f86 0xac6180855313be 0xc063a284bb0e91))) (q (q (w 0xeb637e83ad0e3d 0x1c3a2a7c6af0d69 0x13c44ae46af875a 0x1ad4180866c939f) (w 0x24824ecc6d70e9a 0x141aa89218706 0x1d8c15983e493bf 0x6ec0bb85808567)) (q (w 0x142c021859282ef 0x18bc00483eb05b2 0x10c2c042d98f92 0x192c1ae89230b03) (w 0x5dc16c89d707ca 0xbda0bbc7c9052a 0x255216cc2b108b2 0xf941f3889b1376)))) (q (q (q (w 0x160416a462f86f6 0x24742c945819132 0xfac0668041007e 0x26942e448999136) (w 0xdec44c82cf009e 0x1741588177138a 0x25542c0489985b2 0x14330835d1376)) (q (w 0xdec3178899001a 0x1741588177138a 0xe0c1f3417785b2 0x12ca2c0c0f70096) (w 0xf941f4850b0472 0x6ec1de804c8c5f 0x142c11c83ea877b 0x172a44cc4ad0962))) (q (q (w 0x240c5804f092a 0x18bc1de889906ba 0x1743e482951242 0x23aa1dec1770562) (w 0xac402e81030ec6 0x116425945cb82ee 0xdec44d83eb0472 0x18bc16788ea8c5f)) (q (w 0xb644ef82b100ba 0xef44e281770b96 0x5de48981e480bb 0xfb407080f70199) (w 0xac624a82d481c3 0xb6624a891d0a19 0xef612582490d49 0x158e3018563045d)))))) (q (q (q (q (q (w 0x7922e5c20f03c5 0x112317c0e701d2 0x1f74341440d881a 0x1cdc38786b50dd6) (w 0x3419180e09133 0xef42b140e18702 0x192c07f80088ac7 0x12ca070c00f01c2)) (q (w 0xa3446c464b82fa 0xd04158871a91b3 0x125416d405d80ba 0xb6e10e81e08563) (w 0x4d202ec9dd00b9 0x104401149238016 0x269609586b292ab 0x271636a827b0dd1))) (q (q (w 0x226c16a834107c9 0x272438587d493c3 0x272639f87450e9a 0x2d431280f10161) (w 0x3e607c89ba81e3 0x12a4f1c5130e2d 0x13943fd486d90da 0xf9407c83ea8ff7)) (q (w 0x31c436804481f3 0x5ec25940c7817e 0x9f435b417b88c2 0x4cc0ef427d8d96) (w 0x115c07780cc90db 0x130c33640cd87d2 0x12b40da84b281df 0x33621c80cc88af)))) (q (q (q (w 0x18a24f2c06d0051 0x1bfa4f3c95d0ca6 0x27324f4c71307fa 0x5140fb49eb8caa) (w 0x27b612786ca828b 0x8cc11881a702e5 0x21ac0a2802a834f 0x23f41f5414583ee)) (q (w 0x8ce19088e88463 0x24ca435c0f507d1 0x1b5c3a686eb0602 0x21ae07e886a91d3) (w 0xa213cc2790dad 0x12ec27d48fd80e6 0xef44f686a289f7 0x1a8c3e986ca93db))) (q (q (w 0x2421dec52b077a 0x1a8e0f281df0446 0x1b2e3a383fd0e61 0x1bfa4f7c9e90e39) (w 0x276e42b86ef13b6 0x78c28681190c45 0x130c30e49f18422 0x3e428d839a8c3b)) (q (w 0xb540c5834106f6 0x27ce38d84951136 0x1f0c41280531375 0x7ba4ddc37b01f2) (w 0x15432049f58296 0x27de435809c8c83 0x1a39cc85d0e71 0x136c36349bf937e))))) (q (q (q (q (w 0x27ee4e6818893f3 0x27f6064843907d1 0x62a383c3fd0e0d 0x61412149d193a2) (w 0x2126127884893ff 0x273a365c6cb0e11 0x273e026804f0096 0x27424d2c9a50d39)) (q (w 0x5e409049d186f6 0x26fc0a380069403 0xd7424149bf88ba 0x27442864a0386b2) (w 0x3241214a0588b2 0xcd40618044940f 0x12ca19ac3e507ce 0x217406b4a09846e))) (q (q (w 0x15c1c386090be2 0x19ec2a885df0b42 0x12ec3218495092e 0x17bc00885c909b6) (w 0xf4c2d88013004e 0x219449082c1090a 0x47c50180068027 0x4c423823b02fe)) (q (w 0x4e432888f091e 0x4c159890b0669 0x27444f9805d0a62 0x190a009ca050e36) (w 0x444e584bb0e16 0x12142d885ef091e 0x26d443289210582 0x274450282450e36)))) (q (q (q (w 0x141a009c9f30026 0x24840098537136a 0x1c6c4e889f310ca 0x26d41594013940a) (w 0x27444f98a050026 0x8cc22b80088027 0x1b12013c381111e 0x269439e405d8a2a)) (q (w 0x8ce26d891e81af 0xf0433e43358972 0x4a2d8c6f50e0a 0x1c1c397401393ba) (w 0x1cf411987348c87 0x8ce3a186fb0e1a 0x1c1e21b84390011 0x1d1a485c35d09e1))) (q (q (w 0x56a119c9950466 0x86c4fb415b8792 0xf644588412934b 0x2746456860687b3) (w 0x1b0a4eec70b1251 0x1cb24f9c7150a2e 0x1ce634b86f50e72 0x1bb6381836d0dd9)) (q (w 0x9e2502c3dd1161 0x10b437f42818502 0xfb2506c7031417 0x283e1c080090192) (w 0x17842e184650f25 0xb623c9c6070c12 0x4c1a082b106f6 0x87431140138e36))))))))) (q (q (q (q (q (q (q (q (w 0xb660ce82748563 0x224b8c04312e1 0x1024206431f863e 0xe041c1804a881b) (w 0xb7e16f804e9423 0x103407483370841 0x22c411e83ed0826 0xf92509c0cb0ec6)) (q (w 0x11250ac3ef061a 0xf9c1f280c30632 0xa340034a178702 0x104c3e34a19851e) (w 0x287620986609437 0x20fa117c24b045d 0x1bdc27c483f8492 0x235237bc7410e5e))) (q (q (w 0x26b40f84741810a 0x1f5450a876c935b 0x24a250fc5eb0f16 0x1e2c4a14a218256) (w 0x64c4a849438bbe 0x24c60df893092a3 0x112511c31d068d 0x8f411d80c302fa)) (q (w 0x289e1378530944b 0x99e512884d04cd 0x266a444c0051111 0x1184269499b8826) (w 0x936126804489a7 0x68e50981a30009 0x26a6007845f1351 0x1bca512c25d1449)))) (q (q (q (w 0xe62514c6ef085a 0x242634a2b86f6 0x28b63e188d4898f 0x1fc61f287f107d1) (w 0x1d62517c1b30479 0x87e298821f010e 0x93606184ab0499 0x24aa255c0cb009d)) (q (w 0x1e343674a3182fa 0x28ce38e89ef0dba 0x9e22f8323004d 0x104a321c6430e85) (w 0x235431181e30262 0x28de0068326946b 0x28e6003800900b1 0x1bfc389897f0e39))) (q (q (w 0x28ee19b83ec92ff 0x162509c3831425 0x22fe0028007117e 0x3ce07980fb0165) (w 0x28f62b3819504e5 0x12b230dc3210c35 0x29065138a3f863a 0x290e0ce80df0089)) (q (w 0xc9a522c7eb0a61 0x133c0bd4a4786ae 0xfb20bdc75f07b6 0x1a421edc3e512f2) (w 0x45401549798a26 0x1e409187a29493 0x1e8e16381e103be 0x22c11183c901e1))))) (q (q (q (q (w 0x1f8609187e081e3 0x1bf251cc0051471 0x27943114a4b858e 0x293e014877a949b) (w 0xdec20383c50731 0x29461a284d6880f 0x1ba435989c510f5 0x1c343a687350d02)) (q (w 0x67c0ef46d58daa 0x288e5118a26938b 0x1bf4387891f0e6d 0x1bf4411869e94a7) (w 0x41c1c848238d6a 0xb1c1c8c36d0102 0x1c3c37587370d06 0x21ea52ac6b50dfa))) (q (q (w 0x1cb433e8a5784f6 0x1b44356873f0e0a 0x23dc38446d18dc6 0x1a442dc871691ef) (w 0x296638a86a90dba 0x1c4c36e887b0cf1 0x1a0a52dc6cf0dfe 0x297e39b8a5d8856)) (q (w 0x148a3b2c76503c1 0x3740484a618452 0x2924415406f80de 0x3761c183811206) (w 0x290a524c19d0089 0x1bc0f081e3138e 0x1d3e217874e9487 0x115e22b88fb0965)))) (q (q (q (w 0x1d3247dc3cd1279 0x1c3c37586b514be 0x1e344708662927b 0x296e52d86a88cc7) (w 0x1baa48fc4b9123d 0x21ee34186b510f6 0x23da52aca550e91 0x1bc1f348f784f6)) (q (w 0x199e0d0866694bf 0x732469c32911a5 0x142c4f54a6386b2 0x28ae2088a2a93d7) (w 0x1942140c22b0501 0xdec452446188c2 0x1fb622e87ec8ca3 0x1fca452c9df0ec5))) (q (q (w 0xefc47647f387e2 0x95e1e0825691db 0x1602070c45f01c1 0xe5c4dd458181fe) (w 0xb7e4eb82de9377 0x75245fc009117d 0x80c43741d580a2 0x3364fe80cc90df)) (q (w 0x1120d1c0cb0345 0x1eec3c9424d849a 0x36e13080da8f27 0x5620eac0ff03a9) (w 0x7442b141598786 0xeae1d588588ac7 0x17fa42cc7950cb5 0x1c2d049df800e)))))) (q (q (q (q (q (w 0x277a4fec0050012 0x1b224efc0050012 0x1f443414a658a2e 0x1e43114a678dd6) (w 0x2861e680a094d3 0x126e1e7849b0a45 0x1aa2535c45f126d 0x25c4528497592ea)) (q (w 0x29be1918a0e94db 0x29861e7849f14c1 0x62252eca5d0e99 0xf7c11f4a719162) (w 0x29ac0158a4e847f 0x133412643df9122 0x24e2126c75f129e 0xac026804b0052))) (q (q (w 0x98c1268a31109a 0x4d40ce892a849b 0x1e04341484d92a2 0x204c29549398d3e) (w 0x8fe11f864a9027 0x28c6014802b03e5 0x1baa527ca550e7d 0x67c0104a5594ba)) (q (w 0x29ae0ce802094bb 0x263a3ccc79911d9 0x1a1a476c531068e 0x1b1435c86c70b72) (w 0xa344b446878d42 0x1d1c2dc869c8d43 0x1a763a186b30dd2 0x1b161f6897307cd)))) (q (q (q (w 0x1e3a3a1c2191179 0x1cba45ec77b0f2e 0x1cb439886f30fb6 0x1c3c43d87368de7) (w 0x124243dc6d704f2 0x14ac2948643097e 0x190e51782408923 0x4fe0e3813f02c9)) (q (w 0x71e3a48a530e7d 0x25a6028805314dd 0x32450989ff0095 0xa40a2497392d2) (w 0x7c20a2c38113ae 0x28be10c87ef0f2e 0x286113810d0141 0x5fc0ba8a170099))) (q (q (w 0x299438f410d8ec6 0x58406182d882eb 0x6d44b082430476 0x90a0b0c05100aa) (w 0x1dac38e42d9821a 0x1c5c36e86a90e2a 0x277c12b85948ed7 0x1944448a3913fa)) (q (w 0x294e411873e80cb 0x30c06589510d45 0xfaa537c23d0476 0xc9c0bf823713f6) (w 0x8643504237881a 0x1a842a48a2e8d43 0x11f41ad847e8a93 0x1d7c502850c86b7))))) (q (q (q (q (w 0xd5c1a9847a93f7 0x11fc4b0847a945f 0x16419a85a092c3 0x172400885d90bfe) (w 0x168622e845b1152 0xfa22ecc2191079 0x133418e85311412 0xbfc0b2426784ce)) (q (w 0x176441b45ff8a46 0x1d640be823e9413 0x10544c7875f082e 0x741998304847f) (w 0x1d8c1f282b3005a 0x13c410d88e6882f 0x1fb4473c83103de 0x46c5034a738292))) (q (q (w 0x297253ac48313ce 0x27ac1f188ed1236 0x29d427882d9021a 0xe040e6818b139e) (w 0x1d8c50480670a1a 0x52447348ed84ce 0x2612473c495120a 0x11f40a3811b140e)) (q (w 0x99448d8020828f 0x13c408689eb0476 0x14341c089cf028e 0x1d8c13388ed092a) (w 0x220439b42659412 0x9964fd826484cf 0x1684016833312f9 0x142c3b183e50566)))) (q (q (q (w 0xace22c845d08b6 0xddc2d0802d12f9 0xacc20a8955011e 0x99422d845d08b2) (w 0x23bc00842659412 0x27f426389651472 0x279c277800713be 0x279a263c9db039a)) (q (w 0x13bc00348819362 0x220401688ed89a6 0x25cc08184c7092a 0xd1c52448ef9426) (w 0x27ac06183e30476 0x29d427882d9021a 0x24dc4e7818b0a1a 0x99447784d11426))) (q (q (w 0xe041f2410d80ce 0x43608681cd056e 0x11fc23d81b909e1 0x99613285448373) (w 0x2202477c009098d 0x60c0048007005a 0x18f2440ca1312e6 0x25ac4b6802d003a)) (q (w 0x142c22d845d0b42 0x40c269804e8c7b 0x1cfa4aac76309da 0xd5c4d2496d8b72) (w 0x5243f6883103de 0x1a0c12b873e934b 0x1c3c37e86b50d3e 0x26964d288369363))))))) (q (q (q (q (q (q (w 0x277e1328763009e 0x20da4fec9b906b5 0x27f4238851d03de 0x9943b1804f13be) (w 0xe0418f83e488e3 0x11c44efc05500a6 0x8fc536447184ca 0x129437b423f8bee)) (q (w 0x5a408d848309b2 0x1eec11e8243048a 0x13c286803307ba 0xc7c4b582be894b) (w 0x15402984a50702 0x149c30485c31426 0x274c119899507de 0x20da18fc9fb047e))) (q (q (w 0x90c428811b1156 0xb44da83dd047a 0x274c3b8831f05ca 0x99423889fb1426) (w 0x12964fd8470863f 0xb7e4eb896b05bd 0x3c019802312f9 0x11c42528a1305be)) (q (w 0x125417187b906a2 0x99402a8053063e 0x1d8c458875e8067 0x117402780cb1426) (w 0xce132803308b6 0xb423f8495098d 0x23b4132c3810056 0xcc29c876312e6)))) (q (q (q (w 0x8940b242df8a1a 0x97412d82f90042 0xb6411d83e304b2 0x13c40d789eb036a) (w 0x12540dc814708f2 0xb7c4e784d1021a 0x14e43b1850d0702 0x125c20b410d8066)) (q (w 0x117422c82b30b42 0x9663b1850b08b6 0x125c12e81e70905 0x28bc18b83530fda) (w 0x11ea0f3c05506ae 0x9741a38351069a 0x1bba12dc35b108e 0xb1c3bc42b38a26))) (q (q (w 0x91424887930566 0xb661198771132a 0xd1c1a8834d0905 0x211c11d8179008a) (w 0x62c12d849705b2 0x96e29c84d113a6 0x30c12d82e31349 0x277c4e781e707d2)) (q (w 0x1d8c12c810d12aa 0x1254477410d8066 0x25cc53688810306 0x43401985391426) (w 0x284c49b89ce83cf 0x96e0f380330a72 0x6e40e688e7106d 0x6d427842df801e))))) (q (q (q (q (w 0x73416c8a750476 0xb7c24b849513a6 0x284c0f3825b001e 0x1d420f3c0330a72) (w 0x275c4e7896b05ca 0xb644e9425b8c7a 0xb7e171897c85b3 0x4f412e833d05b2)) (q (w 0x3c0118539108e 0x8f41ee850c84bb 0xd6c24b849505b2 0x79c11f825b04ba) (w 0x14e4509863d021a 0x24dc01540338066 0xb2086c48f08fe 0x3244b081e7856e))) (q (q (w 0x11fa11fc3e507ce 0x142212dc02b005a 0x10840d58345067a 0xfb427580c308fa) (w 0x8fc08682b7141e 0x284c247825b0702 0x126c415410d8a6a 0x27c03181008357)) (q (w 0x9d445581ab0446 0x104074882680c7 0x46c23f81cd00c6 0x22c411e8243022e) (w 0x51c00384e50192 0x123c086800f06de 0x18e29e85351426 0x27e22d845d11d5)))) (q (q (q (w 0x11ec17289b9009d 0x27c03184e906b6 0xcc29a8a13091e 0x18e49b825a8067) (w 0x14e4149851d03e5 0x2734014802b0096 0x2244031850d0702 0x904061875880c7)) (q (w 0x25ec0bd81850a62 0x4364fc86868203 0x20da0bdc1bb09e1 0xcc03181ab9432) (w 0xb418285a080c7 0x8c0478377003a 0x117422d8259082a 0xdda047c06308b2))) (q (q (w 0x116412c85a1082a 0x18e047849500c6 0x25843cb81cf08f9 0xe041c1825a811f) (w 0x131a12ec50d047f 0xbdc07381a30096 0xcdc1918a6d0842 0x18c01983ed07ce)) (q (w 0x29b43ad41a3892a 0x32c11c84c70206 0x18c01981a30192 0x12c13241a3892a) (w 0x18c0d183810706 0xe041c189ce8347 0x9740d182658a1a 0xdda0d1c0330356)))))) (q (q (q (q (q (w 0x96406582759476 0x68c28584590c7a 0x275c286406380c6 0x90212cc0630347) (w 0x10543af898f02f2 0xd5c1a987ec85ef 0xbde17b83e885f3 0x144c3ba87a30ddd)) (q (w 0x71e0e389db0f5a 0x278c26d87a30df1 0x1cfa182c87113b6 0x1eb418286fd1196) (w 0x8405a8079038e 0x147425b819f1206 0x43c09085310a36 0x30c11c823507ba))) (q (q (w 0xe44ed82f905ee 0xd6c2428497092a 0x15402982930292 0x1434080800b00c6) (w 0x8629c803304b2 0xaca080c4ed0ecd 0x181c2df8389058e 0x27ba11ac527038f)) (q (w 0x1dc411a82f78a26 0x26544e987ad0466 0xd6c24a89db0202 0xcc149814905f2) (w 0x964031805500a6 0xc8408040218042 0x8d611388928203 0x8601985530041)))) (q (q (q (w 0x1c5a12cc87314b1 0x1c64354869100be 0x170428987750aa2 0x1eec52987ad0716) (w 0x25f43d680790752 0x50c03b81df0a46 0xc1624081ed03d2 0x96628982590e31)) (q (w 0x25dc0f98097149e 0x1254237851d13b6 0x14e41498305092e 0x1d7c4c7892b0326) (w 0x116402a80530066 0x1d8c011833707de 0xfb41a983570666 0x117422d804f0196))) (q (q (w 0xc7e03180210a16 0x10840c480e91255 0xcdc18f8971068b 0x13c065876307da) (w 0x142c22d845d08b2 0x8603180550042 0x23c031c28f106d 0xc7e0108033091e)) (q (w 0x11ec1f682e50955 0x8fc18f84e9145e 0x17ea19bc021091e 0x14f414943478082) (w 0xc7c029835b0292 0x123c019833706de 0x9d43b140338042 0xc5c1a242758196))))) (q (q (q (q (w 0x9d41f6897100aa 0x116404f80cb0ec6 0x14d4019850b08ba 0x91453740218042) (w 0x23940e285951082 0x4d416b40338986 0x2894050804300ca 0xe40a280330bfa)) (q (w 0x12c02b8059139a 0x23aa019c3810706 0x143402bc3810706 0x6ac4b988ec80cb) (w 0x28601080650a6e 0x9920a2c8710e7d 0x5740b041ab8142 0x13c40d7865502f6))) (q (q (w 0x20da0aec13d06d6 0x26fc02884f1120a 0x734005815d14d6 0xc2a0aec00f0372) (w 0xdd44df80cd104a 0x9840ee890d0812 0x2c29b815d1226 0x6e40e683cb0a46)) (q (w 0x840d5800f0142 0x11f40bd823a819b 0x11f20aec115022e 0x32427882410236) (w 0x3340ae89bf00a2 0x20da066c1ab0142 0x454241817b14e6 0x12540e680a10016)))) (q (q (q (w 0x5760d5800f019a 0x14427887ed106d 0x734050815d137e 0x6ac00780cd092a) (w 0xa1c2788a748143 0x336007800b00a2 0x286010853f0141 0x5760be84cb095d)) (q (w 0x286010853b0141 0x186c4eb840d07c9 0x586080832109da 0x1cfa0d5c143106d) (w 0x6be3a4869f1076 0x1daa0d1c1a30141 0x6bc37541dd8a26 0x144c43a41dd83ba))) (q (q (w 0x1784233877484c3 0x95c37c42658c0e 0xa1e39d867f0d36 0x28218fc9b50345) (w 0x280219bc1a313fa 0x904149819d0292 0x10341ee8179140a 0x52428e81ee868b)) (q (w 0xd4652c8718869b 0x1bac35a88e50d3d 0xdd64ca85130e92 0xd441ba869d0e79) (w 0x1b94132875286eb 0x9961ba854f132a 0x1d2437588c90d3d 0x5142a7899504ca)))))))) (q (q (q (q (q (q (q (w 0x48c132c95b06ea 0xd3413b82390242 0x20dc0a482f907d2 0x125c24281610a6e) (w 0x68c18f8345066e 0x84050805300aa 0x8e618b83708243 0x77c0f081311295)) (q (w 0xa4c17c821107d2 0x48411c891314de 0x125c33d84d1068a 0x1540298537066e) (w 0x3c01080a102c2 0x8429f831f0346 0x148a050c0210a76 0x48624081e908aa))) (q (q (w 0x18242e1899503b9 0x51413088b282c3 0x35a0d1c2650a9e 0x9940d181610a4e) (w 0x121424b846f12ee 0xc341ab83530242 0xfb413b829307de 0x13c0658a130ec6)) (q (w 0x116c285805300aa 0x28422c899508ba 0x222206bc0210a6e 0x121424b85f10fee) (w 0x13c40c78985143e 0x17bc2e480590bfa 0x22a4026804b0022 0x116c28580d704ea)))) (q (q (q (w 0x8429b899508ba 0x8429f80a108b2 0x24ea010c0210a76 0x14c4eb83e10292) (w 0x84501850d00aa 0x6c40da847c80b3 0x35e53882428143 0x4426c88bf11c9)) (q (w 0x16544ae89651112 0x10e4383800512be 0x17408689c08243 0xf7c149410d8a2a) (w 0x125426c81210066 0x12c0088485092e 0x141c4e786290bde 0x16401089cd047e))) (q (q (w 0x4628683830702 0x6ec24a81cd0ca5 0x1c0bf8243011e 0x46c27888c28067) (w 0x14407f824313fe 0xe041f080110066 0x4602c80210a1a 0x1d2439f84870df9)) (q (w 0xe0429b8506811f 0x4444880210a1a 0x51c4608a748023 0x14407f89ff09e2) (w 0x3c4da83e10066 0x8402c88910022 0xd641ae847a8023 0x44247825c80b3))))) (q (q (q (q (w 0x58641888368243 0xdbc00380ff01fa 0x4424780590242 0x14fc21f40078042) (w 0x460108059000e 0x10dc08d82d90481 0xf844e780331406 0x125428683810706)) (q (w 0x14e40108011092e 0x25441204011800e 0x141c080843e8067 0x14341c083830a7e) (w 0x4600380210022 0x51a080c02103aa 0x13c400780cd1182 0x1c080805100a6))) (q (q (w 0x336010801101fe 0x3344ff8a110a19 0x8400880c901fe 0x33602880d68023) (w 0x1e003853d0021 0xc0c00e87c91241 0x24341a340118612 0x190c43283270616)) (q (w 0xb44c280cb1242 0x148c29b801108e6 0x116422e845b0796 0x1c229844f086e) (w 0x1e9c02640118042 0x1e9a00ec90b036a 0x2614240804d0362 0x5ec240401d803a)))) (q (q (q (w 0x73400ec01d0f2e 0x116c01084370022 0x46003845908ba 0x21342a2852f0609) (w 0xfbc01182930286 0x120406588a501ae 0x1541a7835d009e 0x116c2858021003a)) (q (w 0x44003845908ba 0x1bf443e869e803b 0x8e086870f0d6a 0x4400e8359087d) (w 0x22c411b40118042 0x14dc14683470f4e 0x190c065800512ee 0x20dc04f80cb000a))) (q (q (w 0x116422d8021086e 0x1c008846f092e 0x7614980d6800b 0x8c37581f90d69) (w 0x245c3614023821a 0x1af436086c70d76 0x98c4e982330a2a 0x7432182450046)) (q (w 0x32c24b845908ba 0x125400380050b42 0x964411401d8022 0x22941f787ad0eea) (w 0x1164010864113b6 0x11bc00e8977090a 0x125400285a1092e 0x35a002c0070022)))))) (q (q (q (q (q (w 0x85c4fa8a310196 0x116c0028837050a 0x16003845908ba 0x199c28440118a76) (w 0x25c40a1811111b2 0x32c452848101ae 0x141c1ac834f06ba 0x116c010843f0c82)) (q (w 0x123c003845908ba 0x4441b80050a6a 0x332002c0050a7a 0x116400280c901fe) (w 0x16010800708ba 0x17fa003c5f11041 0x88c44940118442 0x8627784b4803b))) (q (q (w 0x188a011c4510a45 0x8c1ed402d933e 0x11fc0e782b703ea 0x8641b5825b047e) (w 0x2582011c4970286 0x20f2080ca2f056e 0x4360a1821912c6 0x12d2088c4ef1211)) (q (w 0x226c258889b055a 0x51e1e387908243 0x4e20bfc2010cdd 0x116c0e641398286) (w 0x68e0e6847a831f 0x14320dac2b70c6d 0xdec3b041cf88ea 0x1b14020829883bb)))) (q (q (q (w 0x17a0f4c3db064e 0x14420fcc65b0b12 0x63c240423386f6 0x116c22e804a831f) (w 0x59c0cf85088097 0x4cc0b342378396 0x83c0f841cb8396 0xcec0d485088473)) (q (w 0x6a644d82d50962 0xc7405f84c9018d 0x31e08183e507ce 0x13622d845d0099) (w 0x111a12cc2e1057d 0x234a12ec32f0656 0x1b12132c2af0b5e 0x18c213ac353056e))) (q (q (w 0x9d41f642998406 0xade026850c84eb 0x1c0a15fc38b0e05 0x1bb438442d98de6) (w 0x94e12987e48607 0xef2182c21b1125 0x151c494431787fa 0x442162c2c50912)) (q (w 0x213a088c459092e 0x4f41ad431f8666 0x26411c432b88ba 0xcbe22e86228473) (w 0x186c280887f08f9 0x42619084590212 0xc864b88a511351 0x43219bc0c90d89))))) (q (q (q (q (w 0x18bc351433b892e 0x13041628464868b 0x130c37142c58976 0xd360728a3c868f) (w 0x1a5c34685e10fb5 0x24cc41f86070d32 0x1c3c525873e869f 0x2340cf804486df)) (q (w 0x299a1b8c1e1122a 0xdd637586830f32 0x14c41e382ad0a19 0x10441bd889711ae) (w 0x1bac12383750e1e 0x8c21bbc6b50dae 0x247444d8891111e 0x225c46b8271078e))) (q (q (w 0x1c3c1bd841106ee 0x1ad436b824706ea 0x41c1db80a50dd6 0x1bac12386830406) (w 0x14e438f86b50dae 0x7d40a1869e814b 0x21bc14f8277038a 0x1bac10181070e92)) (q (w 0x16142cc853510f6 0x1a0c220870f14ce 0x1b5c29c86eb048e 0x24e05280930d6a) (w 0x162c052c21902e9 0xf2407180b483eb 0x1f5a05ac08d0446 0x1cfc387836f075a)))) (q (q (q (w 0xbf41f8872881c7 0x221c42242318716 0x58c0e4813686eb 0x3f421f41c982ca) (w 0xeb6517832686ef 0x21dc1c6c7e10719 0xef616385df0efe 0x1c321edc4590675)) (q (w 0xbf4394873507e2 0x1c8c1f8872c85fb 0x1f4438743dd8e0a 0x130c44e43df8b0e) (w 0x24121f0c12b0912 0xc2c285837f0a06 0xba435743e3873a 0x9140fd80148813))) (q (q (w 0xfbc1fd85310ab2 0x12dc261874d0712 0x161c2df866b0c76 0x1a7c45386c908ca) (w 0x1784091812b025a 0xdb41798777005e 0x562f0870f0b52 0x1cdc29b88110e99)) (q (w 0x17843a4808f002a 0x1024174836f0e7e 0xbe29f86ea802b 0x1d32096c53b0029) (w 0x1cdc1c483fd0a6a 0xdbc2048015025a 0x1e242df870f05d2 0x1adc26d87ca802b))))))) (q (q (q (q (q (q (w 0x17428a86c70d72 0x22c44b3823c825b 0x1a9c31886cc83f7 0x1c4c3fc86dc85e7) (w 0x228437d43fb8cf2 0x1036323874c8813 0x9e613c828104f9 0x90411d80f711b5)) (q (w 0xa9c3cf878c84fb 0xa061b786eb0dae 0x1bfc377881b1465 0x276c38e871513d2) (w 0x10562898712854f 0x1d8c30244178e6e 0x1c741fa8711142e 0x4f4414442187de))) (q (q (w 0x142c1c0838304b6 0xfac1aa8376886f 0x18e21aac7b307ce 0x1e3c0a48a4d001a) (w 0x844320882f1156 0x188c036802c86ef 0x290c06e83e68873 0x14d417e80050a7a)) (q (w 0x14ec1f788370422 0x290c06e835506ee 0xbf400283ef0a7a 0x14ec41b82110a6a) (w 0x52c41783e6889f 0x8441f781f30f1e 0xa42229c2fd000a 0x1e3c229814b01ee)))) (q (q (q (w 0x1ea44f880ad03e6 0x2b617e80050422 0xe0411f81491051 0x1cc4d0414b8a16) (w 0x2b408687b306aa 0xbf4227801d0296 0x123c1f7853b0a7a 0x2b641b82110a6a)) (q (w 0x195a0a5c4210e25 0x10ec4ad814b0a26 0x3ec4d08291114a 0x1ecc09f81cb0176) (w 0x14ec29e89a7021a 0x94247853507de 0x84405689470c42 0xb9431b413f906e))) (q (q (w 0x7cc27481490056 0x123c4a3809d117a 0x844056813f0c4a 0xfd4388402b906e) (w 0x1d320a5c7130e3a 0x52c28981cb8cae 0x1e3a0a5c5350a76 0x1b3a11fc9f7052a)) (q (w 0x220c38e87171302 0x144c38986dd0d22 0x250c2b542e58eea 0x1d1410481070062) (w 0x1ef43a686830dfa 0x1cdc375869f0e7e 0x52a172c3a905ca 0x1894015804b102a))))) (q (q (q (q (w 0x20dc10880ad027e 0xb940e786688057 0x226c1bd8a3500f2 0x14f427288370c42) (w 0x21844a385350a76 0x1340278984815b 0x68a025c45d0096 0x2b40da804b145e)) (q (w 0x13e3128621091e 0x8cc02589b504b5 0x20a2056c37b0c4a 0x1884312825b1372) (w 0x11745188836827f 0x20da09fc625027e 0x18943118395047e 0x1c543ea871c8297))) (q (q (w 0x3c0a580088347 0x2b427484eb027e 0x21844a3848f009e 0x1ed43f080aa8013) (w 0x1124027c5d30ada 0x1bf410481070062 0x144c34f87bd0d06 0x2441b84350752)) (q (w 0xac43089470c42 0x144c37540ad8a76 0x2b629e80ad027f 0xc4083848b009d) (w 0x220c37783fb0412 0x2b438a86dd0d22 0x2441b84350752 0xac43089470c42)))) (q (q (q (w 0x14ec20b853d0a76 0x103408383748013 0x13e37586830e56 0x1c5c2e8878b0345) (w 0x105c027851307f6 0x298c13a843512b6 0x59447885050902 0x1ecc285845908b6)) (q (w 0x14ec29e810d0286 0x123c1d485350056 0x251c310802510c2 0x248a004c8370012) (w 0x241c0ae81e3021a 0x1d1403c845909ca 0x1c3c36b87d50716 0x1e2c3c685130e7e))) (q (q (w 0xac2e985d10b7e 0x241e8848f0752 0x1a0a027c53b10c2 0x13c22481070a26) (w 0x14d443083a9130e 0x14f409f88370056 0x2b62898736809f 0x193a027c53b009e)) (q (w 0xffc272846103ce 0x12dc3fd840c827f 0x181c1ea8527061a 0x16ec2df872b0ad2) (w 0xdbc140882d000a 0x14f405685130e1e 0x14d4004802b0a76 0x14d44c3804f003a)))))) (q (q (q (q (q (w 0xa9c00e83fa809f 0x2b6519860b0bae 0x74122880b07f5 0xb1c03c86ef03c2) (w 0x2b400283890462 0x13c38e83a90e2a 0xac43085350012 0x4fa056c53d0a76)) (q (w 0x21c0418717013e 0x174438a83fb12fe 0x7842df86070efe 0x181c29582450752) (w 0x24027871d0b7e 0x14ec01588610a6a 0x181c519848f0a7a 0x2402780ad0b7e))) (q (q (w 0x1c4c29e853b0a6a 0x13c37f804f0a76 0xdbc1c4404f8012 0x14ec0028434815b) (w 0xf9a09fc04f0012 0x290c0f0819d1306 0x145c36481e301ba 0xea4216838b00f2)) (q (w 0x13c09f84170846 0xac43085350012 0x7a20a5c53d0a76 0x1ecc22c845b1312) (w 0x1a4406e810d0286 0x198c0ff82090d7e 0x1c7c36e86cf0cf2 0xac09f84170846)))) (q (q (q (w 0x13c1d7848f0a7a 0x218400483d10a6a 0x16fc0a5410d8a76 0x1bac36b878d0c0e) (w 0x4fc20b810d085a 0x13c1d7853d0056 0xa9a086c5350a76 0x43400e8281085a)) (q (w 0x14f40158009082e 0x14d429d804f075e 0x282c387402b827e 0x2402784170056) (w 0x14ec02784350a76 0xae10888368013 0xf143b4404f8012 0x149c3858866821b))) (q (q (w 0x52e21686c8827f 0x90432184a91365 0x57648981771296 0x22ac3c381490871) (w 0x12f40e04177843a 0x1c3c1fe874c8347 0x148c24e85448383 0x79e1108008839f)) (q (w 0x28fa0f4c48f07fd 0xf0c22641ff899a 0x130c4224231820e 0x20a415c847e8467) (w 0x96e28986dc847f 0xa9e29c82818dd6 0x14407b81891235 0x23426688af019e))))) (q (q (q (q (w 0x21b40f08371010a 0xb9613182210a82 0x234186c9911235 0x77c0f0862512a2) (w 0xd44a6437584c6 0xebe1d489db006b 0xd2181c38b0605 0xebc2238303079e)) (q (w 0x87c0228341067a 0x254408b81930312 0xf5c05b82410c86 0x1e40ef85350a6e) (w 0x98c11181e1010e 0x184c2c886150b7e 0x200201ac6190bae 0x276c377838b0f56))) (q (q (w 0x144c21386ff003a 0x88c0f080790a6e 0xfc43bc430384c6 0x88c13188b70606) (w 0x20ec53086928607 0x1c943ed84db0de2 0x12dc3ac83030e02 0x141f783dd129e)) (q (w 0x88c0f08087116e 0x18542f0853704c6 0xc0e15386170b86 0xd438088790e21) (w 0x78421a80790606 0x98c45b80050a6e 0xd630a85bf0446 0xd4181c9c30e31)))) (q (q (q (w 0x298401940358a6a 0xafc1eb8857016e 0x184c2c886150b7e 0xce38980050e42) (w 0xb6441d8a610d29 0x253c25b875904ce 0x1cc4396803307de 0x21c03c82a7006a)) (q (w 0x77c0f084350a6a 0x88c13188b7000a 0x170c30a85e10a6e 0xa3c06740338c2e) (w 0xd6131891b0482 0x8e647c8239019d 0x8e411e82770a65 0x87c18d84ad09b2))) (q (q (w 0x1a840c4845f0eb2 0x14dc21a803312a2 0x64c02281171462 0x22dc0028083006a) (w 0x88c0f0808703be 0xdb41d5403384c6 0x2544530873f0dfa 0x1c3c39b872b0e92)) (q (w 0x77c01a80330e3e 0x20c04388b7000a 0x14dc131822303c2 0x98c18640338a6a) (w 0x87e2c58950806b 0x23d2019c033106d 0x12073c03f01ce 0x24447a42398822)))))))))) (q (q (q (q (w 0xd1408b819301ce 0x23ac1c9851081cf 0x10740c9817903ca 0x98c11c898b01ce) (w 0xadc14940e78066 0xd410880c906f6 0x65c1b8891b0482 0x14e41318043007e)) (q (w 0x252a0bcc0e7129e 0x64e1cc839b0686 0x24bc0c9850b08f9 0x84428e851f04fa) (w 0x28c20c9c24101ee 0x242c1ac80610c6e 0x190421f851b0526 0xd0c1bd83e51456))) (q (q (w 0xdc445d84cd0672 0x90407b819303c2 0x14e429b82631236 0x5e4073894f0a6a) (w 0x6240d8816480c3 0x9408b8951099a 0x146c1e381df06e2 0xec01982630a3e)) (q (w 0x1d6201dc5350a72 0x46c42588f5011a 0x175208bc2630362 0x46e3ac84cd011a) (w 0xdf41ba851d1051 0x28ac1cc82e50a16 0x14d408d84d50686 0x1474185411b929e)))) (q (q (q (w 0x28ac172803706ea 0x6260198343067e 0x1354046818511e9 0x45c08d8189008a) (w 0x14d413180610076 0xee0bc80e7129e 0xa4c25a80550649 0x46407b80410fd6)) (q (w 0x90413e8035001e 0x67c4a881351236 0x53423e403584c6 0x190c0ae84a7030a) (w 0x10401f87eb0482 0xd40f286a300de 0x98c11082110a3a 0x253c29a85390066))) (w 0xd601d800501ce 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1393950400817067627923708945881330515504578564),(2,136903896236219),(3,125732454690528032258007081),(4,136905372401845),(8,616564264678144458866598158502),(9,129758010237125),(10,1896131999811838005),(14,136902688022681),(15,810733705035423890),(16,1058470170803429546),(17,41376805750515145051704878553304907922),(18,13423018121),(19,1062978719441445059),(20,106663500767378),(21,16711622837),(22,64079857656638373778096274),(23,136904298184768),(25,1139547607473234073),(26,9335174000421002190994),(27,11275534473),(28,13423149193),(29,9335174014714787569810),(30,15089778950057228369924),(34,13691617436),(36,14794640053176776130566),(37,1071984269898301586),(38,15235145874),(39,16712081589),(43,14698569890),(44,127558517252303),(45,10625612834976808796184),(46,128655075303530),(47,13134590746069744132137),(49,12819325087),(50,15168397474),(51,1080987069898670280),(55,116558635663509),(58,122609707712663),(61,1071984269831102639),(63,93091900048575592447320089),(71,131954818138217),(72,954848893111279762),(73,42041886228971090884972153616649404513),(78,86871620378770),(79,1859730),(80,127558516859051),(82,136901614182526),(86,102766516987519933581295701),(90,9187437914944326279304),(92,15121510078609214046209153087049875460),(93,8560118012049813168264),(99,596759038692789997659016020127),(102,8633932013240480686234),(106,106389641527148872473321501),(107,8633932013241286017178),(108,4612194980716792586308),(109,869297544702107805),(110,66196510993748888892383384),(112,71032546349635577232965806),(113,7822320276454805143572),(115,9335174019112834080914),(118,7140101456227233525095251621126152),(119,14020088508101865988149),(120,75263491403740715653734536),(121,7969853728537095381128),(124,8117553796212875280533),(128,1044959371988590750),(129,1058467972988494019),(130,96718677547953526690521113),(132,8892402629446632857786),(134,1121520016971964564),(135,1008911880453079196),(136,136904969674921),(137,34155881083317010591031369),(144,1071985917353828522),(150,945858734197148427664734806110),(154,94569275629730),(155,98967590576290),(156,594281343638898667696608845960),(159,309517654655852345188547993641),(162,131957099716708),(163,1121513418693976233),(165,819708464871432246),(172,279804977834532940315026071577),(173,9187469457737460916377),(176,12752019606),(184,1342104578082299938),(186,1491070),(187,616558219753857949244572631192),(189,1080995317913600191),(191,6198790591647723200536),(192,1058459173606678686),(193,129758144192687),(197,116561655931074),(198,864788446912536744),(199,8781695139007692341414),(200,37783101282031965806698569),(209,111225344850648882533998633),(211,777516413555760094552778883098),(212,4888650045274046785104982274752687),(213,1384615),(214,1080969476504428716),(215,111230030598375278671396929),(218,130857454624963),(220,8855491125251906584774),(224,1135023662786420829),(225,96718677764131257546375213),(227,115157563587935596899401813),(228,574462515688425413388788842632),(229,1135030266030440541),(230,113263121064130),(231,76171514123195422036394153),(233,11363757335096324431908),(234,1053964920901877919),(235,32644834507272614469509145),(238,15772377301),(243,136905372377257),(244,136905372819654),(250,136903694557310),(252,34156102462244348481675305),(253,76169411041232688092758165),(255,9335124487216131956941),(265,106115154387094),(266,106115154305177),(271,1121515066820485285),(279,11585118262331840045098),(280,106389051208812818109833241),(281,14020088508101866299483),(282,136902688120985),(283,596759038582046463027678879880),(284,1139547609755246779),(287,1044959372525502630),(294,42041886268587288647777406148228325538),(296,990912328639176863),(297,107900798851212253072007216),(298,1711436584655953965),(299,3726625148993387438105),(300,8338874188302630027459),(301,12885942336),(302,12986944728738331992133),(304,131957099847791),(306,3320792278522405650501),(307,1080992568462663776),(308,112163139592373),(311,139101912670389),(312,923343489412317364),(314,8634076146023964139674),(316,105565600006207),(318,8818408461728264667306),(320,1572928),(323,72542928631195542101860405),(330,990912328102305951),(332,37782916652443497901793300),(333,96718677547956825762471968),(334,96718234970215894479085593),(339,16980582464),(342,130307363242181),(343,1459212463790161989),(344,9187347842952517140628),(345,13422813256),(353,254426609642326730393683722865885989214686525366779908),(354,3969702805299427304236673657772283389913726982),(357,1062978718233223331),(358,14315123802947623362626),(362,112163609419970),(363,1121502422638174372),(365,1121502422705283220),(367,9187415411242793730216),(371,12396644407632502292552),(374,99136086627477145067790406),(377,495232237406155066083593617428),(379,1135030265627795549),(380,113813078073507),(382,1135030266031145053),(384,1080992561886109805),(385,1966192),(386,136902688039065),(387,8560262141533687939208),(395,114855037250882571191722069),(399,594281344819616400200514977928),(400,5111761502371734968487073197613242),(405,127557241741475),(406,123153825955935),(407,1022418282630938772),(409,131956429430987),(410,38387564218865826631688265),(411,579423041849166354041236054175),(413,136904365760681),(418,75263786686757732990877842),(419,864759855516065856),(420,123159530422361),(422,623993719557086362710129983637),(423,318537529545647357278056378279935403892795),(424,72544183117894342329352278),(426,554663636600548929133299966106),(429,127558517121190),(431,131956428636255),(433,12986944724889437282336),(435,106390084249006641569701961),(436,14698586275),(437,1121527164266946726),(439,116561655349317),(443,5050874655851564616936049488494744),(444,4612194980716792586276),(450,119860996235427),(454,102765483884262521735512101),(456,18777313062001057649614182724296679449),(464,990910679572709445),(469,30528956023495086865776713),(470,8634121185868125921474),(474,828761848581218452),(478,8458220421365081889438950572597321),(492,8228243272802927886523),(493,136904969740457),(495,127247264501416264691261465),(496,15532721522146049171497),(497,4888635183948134466115505979818120),(505,2157826314143824837549357088167646152077864753058023522308),(507,12765583799854018551837),(509,871577494587040455893816377430),(514,1121499673456353444),(515,1121520016971964612),(516,1135017065582338117),(518,138554169606253),(521,121510733455532),(522,15033426016),(523,1835104),(525,123709890928812),(527,127556637876387),(533,4612122914324849532953),(538,15034171487),(539,1044955524234805417),(540,64079857656638373778096279),(542,15772303523),(546,119860459299015),(549,1121515616979050646),(555,8707921672961711882405),(561,878300893853974677),(593,13355951676603929239626),(610,111225787599531549472956457),(616,138554573168874),(617,1071985916682657955),(637,111225787599531549674766384),(638,911158025127196119508502192169),(639,32154429971678521008880133346533593942607945318404),(647,121),(648,1720515),(673,918840439138066596),(676,9187406393047214530718),(677,14499483139698522718212),(678,37783101322573159686963280),(679,1080992565509873716),(680,3481957),(682,3547457),(683,3383611),(685,14315015698961427202052),(686,792320013149539043741066928153),(687,14794631044877875544068),(688,14942204997467551956996),(689,58033051441885882312204330),(690,14351918195407746891782),(691,8781708649255677542556),(692,3383643),(694,3449113),(695,3514649),(697,3416379),(700,3449129),(702,3547433),(703,3186987),(704,8117553787416043864223),(706,3416373),(707,3449141),(709,136903694680233),(710,3547445),(711,1711436584387829820),(712,3416411),(713,71335294344902343740719266),(719,30528513220560428238020649),(724,3449161),(725,3481929),(726,3514697),(728,954873082366689369),(732,34156213169750180115161129),(734,1878051628054650948),(735,3449173),(737,3481969),(739,3449175),(741,824258248618221716),(742,792319407653467451461401509913),(743,1711436584387518493),(747,3514721),(748,136901949841577),(751,3416421),(752,3449189),(753,2924885),(756,3383659),(757,3416427),(758,3481963),(762,106389641527148872808980553),(763,129758144454863),(769,1711436584052023349),(775,3383679),(776,96717644530287597978984473),(782,37783101282017120520429609),(783,11363649248705603084329),(784,136903493492920),(785,828761848514101396),(787,37783101282013821784203305),(790,7822369847941442863256),(793,15168348307),(794,131957099831405),(795,130857454584003),(799,15772328131),(800,15034212527),(802,13135135692071627456580),(804,1080987070838218952),(805,8707921672961711890605),(808,986405430141468826),(812,8560293671679284551816),(813,11363649248705535975465),(815,119855291048031),(816,990912328840634522),(822,1711436585125765173),(827,123159530635353),(855,116561655349337),(866,70730351788228314702299290),(869,9298240000219713241181),(872,67707668182699881750790244),(874,623989487468014358430909399164),(891,7464521016093097188125774514569320),(909,248),(921,4612194982366664163396),(924,7464506157789425626704522838376548),(928,8117553797861740028051),(929,1121515067961434281),(935,970574310756137020334836678662),(937,1711436585125814325),(938,14020088508101866037301),(939,869299194237984922),(940,139104127639708),(942,1139541013624758459),(943,139103053766828),(944,1925330),(945,999920078253678739),(946,102765631471777038054654037),(947,1071985917487964323),(950,13356005719799457685578),(951,89466672332408328712167432),(952,1040484),(953,13355951676603929239594),(954,100),(956,14228119636),(957,1121496924677259414),(958,1121523865061073065),(959,3416405),(960,250093207781356216607876390937),(961,1607833451187699732),(962,100617462030486),(965,3416445),(967,1121500773102297238),(968,1121515067961417897),(970,2629941),(973,1071984269831102633),(974,869297544769233046),(975,3121493),(976,3121461),(977,465521072037195040879454888009),(978,864796144299204766),(980,1121523865061089461),(982,1736788),(983,89464679944441726964629529),(984,136903694819512),(985,101167352062102),(987,130857051668551),(989,131954818482281),(990,109959619354665),(991,12080635956),(992,106115624263849),(993,8634067138824910708890),(994,8560118013149794607240),(995,999920078253891738),(996,14228742341),(997,14093884489946221781051),(998,57491281268285738268900803298793144324),(999,267426484283631322373177286724),(1001,1711436584052072501),(1002,1711436585059000412),(1004,2292179710789748355117882213310489),(1005,13134590746069744394313),(1006,29319919527918514207105049),(1007,1711436585059000380),(1008,101167216762901),(1009,959382179283705925),(1010,111225344855152483302449200),(1011,111225344864161882050404425),(1012,1121499673590669476),(1013,131957302050973),(1014,130855172759715),(1015,1121496923871953046),(1016,67103500542403732950991004),(1017,12986944727088997507152),(1018,12544240884268300673097),(1019,111225344864161882050142249),(1022,104465954168855),(1023,7010609527556194746520),(1025,106389051217826615239647257),(1026,13134568226422339837993),(1027,76171514195261814315090103),(1028,3121505),(1030,65289853400927223680278664),(1031,14056981969857986076708),(1033,4612100382582213353492),(1034,15168397525),(1035,14020088508102268952661),(1036,911158025053409143213663985705),(1038,37783101309053563638030404),(1039,37783101282031965873807433),(1040,111225344855152482161532969),(1044,1044959371787255974),(1046,12544222869869724082244),(1047,1004408282839204014),(1048,104465886896278),(1049,1490998),(1050,1032247),(1051,182),(1052,11585127268431583174682),(1053,111225344864161881848815657),(1054,104465954169001),(1055,309519166034519324153791078441),(1056,37783101322570960462118960),(1057,1058450378654703779),(1058,1711436585126076507),(1060,14020088508102268690485),(1065,96718751479049958145302553),(1066,96718751551107552183230505),(1068,11843264594621984317481),(1069,96718234970215894344867865),(1070,911162256478263255050549272617),(1071,12544222869319833788441),(1073,15532667476201741656105),(1074,128657827389637),(1076,812120101089506725772176728089),(1077,990912328102043799),(1083,107598382910851810100584484),(1087,102266125508775),(1090,196271215050812),(1093,98966449619093),(1094,1071980969417171119),(1095,990912328639266975),(1096,15168397459),(1097,136902688047257),(1098,123159598227551),(1099,1139531116745236628),(1100,554661217752650394309801787484),(1101,13624737989),(1103,1715923141249425482),(1105,1085496718383661222),(1107,1121496923871936648),(1109,1121500773102297254),(1110,15532644956004581548073),(1112,104466155413658),(1114,12544200349122673680409),(1115,959370087072440473),(1116,1121513417821560985),(1122,240188780772717486579781115929),(1123,554662426678488025538321612936),(1126,37782916828106973918961705),(1127,1004406083547381919),(1128,106389641527147773230243913),(1130,990912328840544404),(1131,1139531116543770772),(1134,14020088499304699224117),(1135,12544348970109601751060),(1136,3121473),(1137,37782916652445147639250992),(1140,114857251103395487526895742),(1141,13020446866),(1144,10403119255),(1145,106115422937257),(1146,9187325324954648723604),(1147,326708294928329163740212770198325796806715),(1149,1121523865665069209),(1150,106663500800151),(1151,130305551278274),(1152,851279295821291666),(1159,136903694655657),(1160,1067465274222354596),(1163,4612194980717128228937),(1164,954870333856481429),(1166,124808261599429),(1167,34156213169750182262906953),(1168,990912328102273171),(1170,14056711752231344865312),(1171,1711436585126027349),(1172,13134644789265474297892),(1174,7822248249101095469207),(1176,96718677547956825762406441),(1177,1711436585125814331),(1178,93090424327065744601022489),(1180,3407821185270313383890162977013813),(1182,76170591731935346085265534),(1183,837759151493054619),(1184,94569275646117),(1185,126037305911864475790409829),(1186,68310950410805689481216163),(1187,1121528812662096025),(1188,113263322398919),(1189,112161730027669),(1191,1139540462862295221),(1192,11476992165),(1193,136903694557337),(1195,93393688966275664114425881),(1196,16912474236),(1197,2064508),(1201,8560307168732727664806),(1204,8670969634170376511647),(1205,76170591776986187913904325),(1206,38085332777476264607260713),(1207,37782916742515490650759193),(1208,1135030266232471725),(1210,1474612),(1211,9187302806956243468435),(1212,11275329576),(1214,9187415407944057520296),(1222,869297544769233062),(1225,68727060930646),(1226,138554573144173),(1227,1121513418693992617),(1228,136901614297225),(1229,8670969634171584471212),(1230,92370051023005),(1233,995412076083191954),(1235,104465887043753),(1237,131407411396759),(1238,7600927854263769931926),(1239,13825851550),(1240,7822320306145646018686),(1242,1720483),(1243,102815747006615),(1245,8634062631925674623125),(1246,16107167856),(1250,1067456478129332397),(1251,1135019818925662394),(1252,9298212924738631336004),(1253,1711499815500619836),(1256,14056905430107817418793),(1257,9298240000219713962110),(1258,7121267470700773654676),(1260,114857251103395487124193406),(1261,123159531028569),(1262,14056981992950951878692),(1264,8191340772507579359426),(1265,15704514666),(1266,106663500767381),(1267,71939425123242140522234002),(1268,1008922873152905302),(1270,864793395117137981),(1272,9187424405246566531220),(1273,1491044),(1274,104465954169007),(1275,8117553791811473039506),(1279,1058450378587398298),(1286,1008922873287139412),(1290,999919527893114955),(1292,927846539149631651),(1293,999919528095088794),(1294,986405430275440794),(1296,107599010113662765448470569),(1297,626468995172720309192258781365),(1299,1139540462862434485),(1300,1008916276217372744),(1301,1139531116745236676),(1302,8634067138824910356628),(1307,1053955576194228371),(1312,626469599672591162497771987125),(1313,623985859952658728897794498712),(1314,9335133493865227976861),(1315,1076488967493869762),(1322,76169410870062361577431093),(1323,38386973823956482364186649),(1325,554661217752677431302473564222),(1327,67103500542409232119693461),(1328,136902687924377),(1330,12214845527),(1332,828761848514101269),(1334,9298240007367345021140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866860,get4 s1866860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c28682b90c6d 0x129c0c288eb043e 0x1bc3f582410952 0xd40ef81e10122) (w 0x98c073894f0076 0x219201ac5350066 0x1d8c4908741049a 0x14e4002837b0472)) (q (w 0xee01a800d0016 0x2140f0821114c9 0x8442df876480c3 0x145c22486c90ba6) (w 0xedc030870f07e2 0x1cdc3958683020e 0xcc13182a70a26 0x14dc01d8435006a))) (q (q (w 0x20dc10881e080c3 0x16fc1c5807901cf 0x1bfc1f883fb0ba6 0x1c4438984350cee) (w 0x45c04280e6822f 0x14dc019826300c2 0xce01d80350a72 0xd61b683f50a99)) (q (w 0xee29189990cb1 0x1bbc37f82570e29 0x228a030c6790d22 0x13a44d740e788b2) (w 0xfe4395411789d6 0x50c24980e68233 0x2fe05f83ea8237 0x14320a6c5270e99)))) (q (q (q (w 0x144c33c415d86fa 0x21120c4c68302f3 0x9020c9c3f5113e 0x1e7c46f4197830a) (w 0xdb411841b1924e 0x87e1c289b483cb 0x8c635487dd0cf1 0x1cfc3a284b901c5)) (q (w 0x4424040e38e92 0x4cc14881ad0376 0x269c0a1892d01f6 0x2400e849f0f0a) (w 0x8e601981750023 0xfc439580050125 0x14dc39b82391132 0x90614b83871126))) (q (q (w 0x8841c385390471 0x8e40a3870e8473 0x93629c86ea8473 0x90629b84350482) (w 0x90400288930125 0xe1c11c85370e6e 0x265c41b4093814a 0x24e049870f0473)) (q (w 0xa72120c3f10e55 0x15541eb8611045a 0x11242e885db0b22 0xefc220872b086a) (w 0x8b637581c5020e 0x95e02980550521 0x10e403786c50f1e 0x27c422d845906ee))))) (q (q (q (q (w 0x8b406e850d136a 0xe1c22081750422 0x1ad401986d70d06 0xddc52f422d8d3e) (w 0x84406e803313e2 0xa4e27e86ea84c7 0x54e0e2848902a5 0x1bf2153c24f1269)) (q (w 0xf2c2a242b7802a 0x126410c85230573 0x1d243d786ea857f 0x234216cc53b0a7e) (w 0x1cac0e588451012 0x1baa172c74d0e6e 0x81c101874b0a7a 0x1f7c470829e840f))) (q (q (w 0x46c3e28745037a 0x1cdc12781070e7e 0x14f429d80250dd6 0x14d44cb82190e9a) (w 0x6f624e82070146 0x81e007845d1051 0xa7e00782bb0b25 0x1ad2185c48d09f9)) (q (w 0x1a3a186c6a9085a 0x1a14344866f14ae 0x24e435a431b8d16 0x1aa43c08678867b) (w 0x1eb419e831b0a26 0x26c014431b882e 0x1de03b88ea8053 0x1aa204dc21b106d)))) (q (q (q (w 0x214a030c51300c2 0x8219ec65b0f2a 0x11640d9888d1292 0x1b6c18b86e08043) (w 0x90438741b38dd2 0x1a9410486848483 0x814101868a862f 0x5fc3384317862e)) (q (w 0xcea0bfc3170ce6 0x130c09f43178a16 0x1d541f08606827f 0x1234163813e867f) (w 0x1cfc1dd881e827f 0xd063a4874d0dfa 0x71425c825300bd 0x94406b4253891a))) (q (q (w 0x1d8c3308641087e 0x23aa128c37b0196 0xdec4da82510a22 0x23aa128c5370822) (w 0x24045224343936a 0x278c3a2401f803e 0x178425c846a86e3 0x20e436343758c2a)) (q (w 0x15cc4f983750da6 0x4b60ba812d0c26 0x48c096805d0e89 0x14c4122827103c6) (w 0x164156891d03e2 0x146c05b82c10a6a 0x1f0c1e488f10a3e 0x10fc29c82570846)))))) (q (q (q (q (q (w 0x226c1f28537111e 0x9444dd8897078e 0x28da02ec41106f6 0x7c138812d8cc2) (w 0x10441bd80f91116 0x289c18c8342855b 0x14d429682ad0e82 0x94446b80f90a72)) (q (w 0x28ac1e4841106f6 0x1fa441b42ad80ba 0x3e419c84d5033e 0xab4298837b11ae) (w 0x14d402e82510822 0x222c096801e833f 0x28ac1e48535033e 0x3e415685310672))) (q (q (w 0xdec128805d11ae 0x134080401f8822 0xd5c2788a4700a2 0x6d402583ac809b) (w 0x1844d8404b809a 0x271402ec01f009b 0x125c26a81a10a3a 0x14d419c804b092a)) (q (w 0x26d406e883680c3 0x174513831911d6 0x147400f8497092a 0x98c41b405d80c2) (w 0x14c4002853904e2 0x17402580610a6e 0xed207cc535003e 0x23ac07c81018442)))) (q (q (q (w 0x10418c82710122 0x14c429c805d0096 0x14d400f800500c2 0x14432087f080bb) (w 0x192402987f080c3 0xa54148406780ce 0xe0447588371062 0x17428689f700c2)) (q (w 0x7c0028537013e 0x23ac417816081f3 0xfac03a83810c82 0x1fac29880df07d2) (w 0x174002853701f2 0x17629c8535003e 0x1d619c82710a61 0x1202026c2df0099))) (q (q (w 0xd4c02684970356 0xccc03a8a47064e 0x17400685350f92 0x14e429b801f000a) (w 0x20bc225803a80eb 0xee24a8061087e 0x134030c2190b15 0x62c033843f07a2)) (q (w 0x1cc06088370076 0x1d41f5888f07ca 0x3429a801f000a 0x14dc29c805d0706) (w 0x1dec2c087a48077 0x1cc1aa404d8f1e 0x14108804d0872 0x20dc1c1800d0016))))) (q (q (q (q (w 0x17429c85370076 0x144c367403b803e 0x17604d8892809b 0x1cdc34f88190df9) (w 0x14e414840738dd6 0x7c40f98581036e 0x86c22d809f012e 0x7c00289b50a1a)) (q (w 0x279a03ac8370076 0x95a04dc1cd02f6 0x7bc04c809b0a72 0xe0c475814903e6) (w 0x14d4002850b0702 0xec02e88370436 0x1fd201dc075003e 0x1bf439f87db0bc6))) (q (q (w 0x1d638787450e92 0x1bbc38983350e31 0x276c03a87750a26 0x276c03a87ad13c6) (w 0x1741f78535003e 0x23aa03ac03b0816 0xe041c183450262 0xfbc0bf831a8137)) (q (w 0x1d400f80050da2 0x30629c803b0816 0x1b9c3a488f70da5 0x9dc2ec827881bf) (w 0x3e42898a5a81f3 0x102c03a801f000a 0x3e606085390076 0x1ad41b783a90721)))) (q (q (q (w 0x1cdc34180930dfa 0x37c0fa870f0dd6 0x30407c8535000a 0xec20583ef003e) (w 0x1cda060c53900ea 0xc7c1f640df845a 0x25dc03783d108ee 0x20dc4f887a906ee)) (q (w 0x14d4002850d013e 0x9b404d85390816 0x7c01d875f0182 0x25da07cc075006e) (w 0x26d4016850d08de 0x1d407c88370422 0x1d7c060826d0136 0x101200fc01f0076))) (q (q (w 0x304136801f0266 0x9200fc03b0ebe 0x66c2a281670796 0x10c099840504d2) (w 0x243c24b81e7003e 0x269c41b402d8442 0x7c0f385450542 0x1b43c288368077)) (q (w 0xb4005803b11ea 0x14fc52183e6805b 0xe0c016845108aa 0x8844878005003e) (w 0xee18c804a805b 0x10dc05d88eb07ca 0x11441e58455004a 0x884487849703ce))))))) (q (q (q (q (q (q (w 0x1d608088ea80db 0x7c4b5825907a1 0xe04036809f121e 0xec016806f00ea) (w 0x79c24b806f00ea 0x24403a409b805a 0x125c025803b0082 0xe041f6403b83ce)) (q (w 0x26c1f489a300ea 0x23aa01dc02d0076 0xf4417f82e10176 0x1b401d80590372) (w 0x243c110802d013e 0x582016c49703ce 0x13c40bd8051013a 0x23ac195813d08fa))) (q (q (w 0x11fa01dc09f092e 0x18441b404b8356 0x12c17083d100b3 0x12e01d809f092e) (w 0x1e6c029805109e1 0x27c24b80050046 0xec007804b106e 0xee19d88368047)) (q (w 0x894152883d106d 0x4dc4b883548097 0x50c109815f11e2 0xb424b801f106e) (w 0x89401183830016 0x1f62011c53f0096 0x1acc37d84090762 0x1c3434087470e3a)))) (q (q (q (w 0xbca025c9950e7a 0x1f62028c6d90406 0x20402882c70782 0x1b9c14c86d280a3) (w 0x1eb40c480510102 0x1402589750eea 0x8c00f8995005a 0x12c15f88368097)) (q (w 0x24f2011c01f0046 0x1aa2025c1f50796 0x144c38986dd0856 0x14ec36a81790f5a) (w 0xb40258023000a 0x66409b404b803e 0x229c3e2820700a3 0x1b641b82190286))) (q (q (w 0xb424b804b004a 0x229c02887c4805b 0x8c29e802c8097 0x27c04b82128047) (w 0xb601188370076 0x7c41b88fb0a89 0xee0168023092e 0x14611480990f65)) (q (w 0x8c01d8117106e 0x5040c7836a8077 0x20f202ac49700aa 0x15441b80510522) (w 0x8c11480050076 0x8c1148893005a 0xb61e489528047 0x1bac35a840d0ea5))))) (q (q (q (q (w 0x1b040a586be8077 0x125c10c804a80a3 0x9424b806c8097 0xb402c83c700ab) (w 0x72203ac02300db 0xa944d34091840e 0x27743ef40978f8a 0x1d1439f874d011e)) (q (w 0x27e442846c8137 0x8842a28097106d 0xf14012807503ce 0x125c0168059078e) (w 0x231a03ac023003e 0xb4c4a540bb8116 0x104c1cc839b0f86 0x10a41fb40c186f6))) (q (q (w 0x15fc2b2803d02e2 0x1f3a07cc5a30b4a 0x4061f882c70916 0x93c3e987a10c3d) (w 0x1f4a098c3f5025b 0x43a099c12b101e 0x2cc05880f30112 0x7f4099408983e2)) (q (w 0x4ce04585ca81e7 0x25ba078c03901e1 0x1a0c34f86b5040a 0x23aa09bc6d70e1e) (w 0x1cda09ec891087a 0xb6434141418382 0x18cc31f88ea8297 0x586172871e82bf)))) (q (q (q (w 0x6c20b3c749078a 0x1aa438886790102 0x276005809c8103 0x33a005c00b019d) (w 0x1a4475400d801a 0x33e1bf88ea80d3 0x23aa038c07111d5 0x20c47540cb8196)) (q (w 0x31606288ea8107 0x33a042c08511d5 0xdec06e40cf86fa 0x31606280cc81bb) (w 0x6a2066c203054d 0x1394084417b89ce 0x464cb80108213 0x5240bfc0cf0a19))) (q (q (w 0x11744f2418f88de 0x524014419b88b6 0x10418e80668053 0x148a033ca271446) (w 0x8640e7419f8792 0x13602686d68353 0x55c177813b0f6d 0x6c6246882082af)) (q (w 0x2720dac3c908c5 0x7bc3bd809d81f6 0xe64067818f01f7 0x2120dbc7a90422) (w 0x6e64da850d08b6 0x3ee108814901f5 0xaac0878537138d 0x2d44068099008a)))))) (q (q (q (q (q (w 0x22e401c80b1033a 0xb41e4808b0266 0x4d2058c2110c42 0x7840ce890f01f6) (w 0x3c2087c21103c6 0x149a078c02d003a 0x116409e413593a2 0x67624a8806827b)) (q (w 0x3647e80f50019 0x1d5c00680f50015 0x36c10582850f3a 0xa2414589ae801b) (w 0x1c5c25f871481b7 0x706289840c81eb 0xf920e4c2110011 0x3d20e7c35906a6))) (q (q (w 0x101a07ac5250382 0x249429541c18026 0x81e10788b68407 0x1a3436c88cd0d4d) (w 0x122c466420b8dea 0x26bc4db8830841f 0xb2c0c282f91432 0x11642868183019e)) (q (w 0x1fa40ca887e8307 0x218c34842139156 0x130c33685130c0e 0x1344ad87710f7e) (w 0x267448c4251937a 0x1434311862d00e2 0x96619f869e80e3 0x1cfc364861d0d3d)))) (q (q (q (w 0x1cca131c74d0dd6 0xdbc395827187f2 0x1d2213cc74d0e7e 0x9643a4426384c6) (w 0x9663a686eb0e7e 0x1dbc24142898d6a 0x1422145c4d909ee 0x12050c0a1031a)) (q (w 0x10b4375418d902a 0x7ee44581fa852b 0x12ba14cc4db0945 0x6e44f842a589ca) (w 0x153c2a18072854f 0x1824091812b0b86 0x70420787d506f2 0x1a7c00f874d090a))) (q (q (w 0x1d2424a86fd0e8a 0xdbc4e442ab87de 0x265426880750556 0x125400f8485028a) (w 0x13fa155c83707de 0x17c40d1854b0e9e 0xdb42f285df0bae 0x153a0d1c4010806)) (q (w 0x19740d18a21054e 0x7c3a6866b0c76 0x13740a280750d3e 0xdec3a4874509be) (w 0x53c1d180a6855b 0x175c17887e50bea 0x182c2b685a90b86 0x1f541bc86070c12))))) (q (q (q (q (w 0xdb43418031055a 0x1c7c03c83a90792 0x70446a839904ce 0x4c242899506f6) (w 0x1a7c00f874d09a2 0x1bf40a2874500ea 0x20dc1558749092a 0x78c06781b8814f)) (q (w 0x153c108813301f6 0x17842338a210246 0x1f544e4860706de 0x12543a684bb090a) (w 0x1d240a284970d3e 0x169c0ab41b98e8a 0xb04168891d0aee 0x6dc4a18623010a))) (q (q (w 0x8242a7821101f6 0xf143758259038a 0x1d343a284d90a7e 0x1a7c01881450e92) (w 0x1a0c37e871f0772 0x84407d8a6882af 0x38e0ab89b101c6 0x154412286091395)) (q (w 0x1c3c35787db0f46 0x55e3a286fd0e92 0x4cc12281230135 0x9642a78157040e) (w 0xfbc071821b0a7e 0x125c3a684850372 0x58204dc145092a 0x1d3425d89d3014e)))) (q (q (q (w 0x1d143a484950dfa 0x2d405d409b8136 0x20da053c2230792 0xc0c1b884db0136) (w 0x109406a83f28137 0x56412640b58786 0x1ad205dc7490d3e 0x14e437580a704a6)) (q (w 0x2ee21280ba81ab 0x1c3c06a86830e3e 0x7c39582670202 0x125c34f80390136) (w 0x51425c84950dfa 0x26c29b87450e92 0x1dfc1c684688137 0x26f404d40d58bbe))) (q (q (w 0x40426d89e28203 0x9843a4409b8136 0x17c0d183788203 0x18ec38f84df09ba) (w 0x1d3409587450cba 0x1eec08082610cd6 0x98439f853904ce 0x116c042832e82af)) (q (w 0x250c2d3408588ba 0x21423d82dd05e2 0xf0c29c821d0e9a 0x1d1413386b506da) (w 0x136401881570e7e 0x1eec08082610136 0x58613086fc82af 0x58413081570d3d)))))))) (q (q (q (q (q (q (q (w 0x67a0abc2610d06 0x26c0ab8161844e 0xc0403a82e482af 0x1bf438f85390e9a) (w 0x55e080826102ae 0x55c0d1c53913a5 0x9844e9415784c2 0x1cac1d5873e8373)) (q (w 0xdb438781b9003e 0x1bf4133871f0202 0x6640d641b984c2 0x50c10c87c503de) (w 0x940ba81ad914e 0x55c04d81c1805a 0x20d20f1c1b904c2 0xaae13086c904c2))) (q (q (w 0x1cfa156c21b033d 0x151400f872b0176 0x78c15582ad0d06 0x1bf4133871f0372) (w 0x2ee0ab82610136 0x21a40f280790fc5 0x15bc2d685d70156 0x123408383c306da)) (q (w 0x5fa055c2090062 0x6e610880fb010a 0x78e2b282c50599 0x6b41e880af0fdd) (w 0x1c52057c0610286 0x1bbc38e86ff103e 0xb1600f874c83cb 0x4ec12282770ffd)))) (q (q (q (w 0x15540a98611053a 0x7e42f3804d0afa 0x153c0a2805f0256 0x99c3a286210422) (w 0x1a0c1048101038a 0x2ec049869f060a 0x51613085390dd6 0x1c3c12088c50459)) (q (w 0xc143758683028a 0x1d3421a80930a72 0xaac05d810104ce 0x15120a2c261058a) (w 0x54e0a282970a4a 0x6720fcc26114c9 0x78a0cec525078e 0x13d403580d101d6))) (q (q (w 0x9741eb84490626 0x1cac21a81930fe6 0x197426e84df05d2 0xe9a035c81d0cd6) (w 0xb7c16e80db0ffa 0x85c223836112fa 0x7c401489ae81a3 0xb8406d89f503de)) (q (w 0xa610b897d05be 0x4dc075c0fb0561 0x1134069805b0146 0x1242ba802906c2) (w 0x1ac00280d1085e 0x175c160838b00f2 0x17842df85c70ad2 0x181c300860b103a))))) (q (q (q (q (w 0x5040a6870f0692 0x67432e866b0dd6 0x1d1429284df09ba 0x5140a9869f03f2) (w 0x99c13081010176 0x36a024c1450c6a 0x50c3e0848105c6 0x14940248a65057e)) (q (w 0x136404d80bb028a 0x126130871f04c2 0x12402dc5370e99 0x18412c406b84c2) (w 0x962051c2b7078a 0x212430380a3057e 0x28e37586c90a4a 0x6b434f848d01c5))) (q (q (w 0xf2c22a86fd004a 0x28c35a88fb0f52 0x14943a281010136 0x12413086c900d6) (w 0x1c7c28b80490a7e 0x14fc474404984c2 0x149c1fc872b000a 0x1d2425d8525070e)) (q (w 0xb1204dc05b0e8a 0x1cdc3a28749102e 0x205c3a640a38136 0x37a05dc7370e92) (w 0x24c0e88539003a 0x1ad42dc824c81a3 0x1bf4049869f01a2 0x12439f8737123e)))) (q (q (q (w 0x1cdc12087450e92 0x28c05d80d1870e 0x1ad204dc7450136 0x2ac2fc40a392da) (w 0x1bac24682930177 0xf1c3d480a281bf 0x1a0c37580df0dfa 0x3ec05140e3855a)) (q (w 0x5d415680e3019e 0x1bac39b87490d3e 0x28c04981c08147 0x28e3a280490a72) (w 0x5b418880b50e3d 0x128c026868302d6 0x175c01980a70ee6 0x17c42fc86b50bd6))) (q (q (w 0x124375829304a6 0x19ac31d865d0e8a 0x1a7c242801f0e56 0xdb439f84970072) (w 0x1d2405184950dfa 0x28e38785390e6e 0xec00982270a45 0xfbc1bd815b0732)) (q (w 0x134411987d50e56 0x28c3a687370e7e 0x1c3c1e487450e92 0x8744a140a78136) (w 0x17c42f0805f0d6a 0x12ec06f87e70be6 0x148a05ac48906f6 0x5c411589d9043a)))))) (q (q (q (q (q (w 0x160c2d983150002 0x158401e83650dd6 0x131427d84f91076 0x17a42f8876d0ee6) (w 0x4c23285dd0bbe 0x1bf41e383990582 0x1d434f8489016a 0xfbc201840106f6)) (q (w 0x134411987d50e56 0x19ac31d80490e7e 0x1d3425d87370e1e 0x1d143a4809b0146) (w 0x14dc000c0a70d06 0x1ad4424802e807b 0x1d343a287490002 0xac4a1402f807a))) (q (q (w 0x1a7c0d784890be2 0x1cfc25c802f0092 0x1d3437587490e8a 0xf1429f890f007a) (w 0xbc04d870f0002 0x2994479804c8003 0x50421a85450f9a 0x18ec32e81470796)) (q (w 0x243c38f872b0cd6 0x1f6c0b3870e8057 0x12e4292802b0dfa 0x28a015c90f0e92) (w 0xac3a6853701a2 0x18042b486070bc2 0x17b43a4873f0ee6 0x1243a280010c12)))) (q (q (q (w 0x1fdc375402b80ea 0x1f9c39b402f8e92 0x10d41eb403d8e92 0x15a439b80a307e2) (w 0x19ac0b780b90c02 0x128c189865d061e 0x1dcc0b5801f0e56 0x18242f687490e7e)) (q (w 0x13402487450002 0x26e29b863b0066 0xea41e780ed0d05 0x1c3c0a080030f62) (w 0x1d34335863b0cba 0x3e415740a78e6e 0xd94053838704ca 0x13e437e8151029e))) (q (q (w 0x14fc39b803d09f6 0xca416b804d02da 0x87409181250252 0x1d3401789290c8a) (w 0x1dcc25184890136 0xac34f873f0972 0x19743a287490092 0x15b42f0866b0c76)) (q (w 0x18242f685c30c0e 0x182c2eb86010ad2 0x17c39f402b8002 0x430385e10137) (w 0xac35a87450e92 0x2d65308682814f 0x1c3c03a872b10be 0x1ad400086070b7e))))) (q (q (q (q (w 0x29c34f87370056 0x29e053869f0472 0x29c37e808f0079 0x430485c30092) (w 0x1d143a4874d0976 0x1d24246802e807b 0xbc02c869e805f 0x12ec30485c30092)) (q (w 0x401e83c50e9a 0xf429f87490e8a 0x23e29f8258805f 0x1bf40478743106d) (w 0xac35a83c5005e 0xf7c05a402f807a 0x1ad4375874d049e 0xbc00086070056))) (q (q (w 0x1bf401586b504b2 0x26e04d869e814f 0x5401e853f014d 0x1ad40008607005e) (w 0x14dc051402f8056 0x1d143a4873f0fb6 0xbc00086070bc2 0x1bf4049809a807b)) (q (w 0xac35a802f007a 0x1d1400086070bc2 0xa344d740018e92 0xc92017c23b051e) (w 0xf625784b306ae 0x125435a87a9106d 0x14ec29b808f0796 0x6142b38196811f)))) (q (q (q (w 0x3dc005409b82be 0x2e0af84d30136 0x1164259815d11fd 0x26e04780011136) (w 0x40c280cf0ec1 0x9e204dc4f30136 0x149404d870f000a 0x23c37e869f091a)) (q (w 0x914017827c8137 0x1bac0c281c51082 0x1a7c246853f02be 0x13cc000808f0dfa) (w 0x4640c840a389b2 0x28c053c70f000a 0x422c84ed0e3e 0x28e04784f30dfa))) (q (q (w 0xfc0c284d70079 0x2c0af863f0082 0x28c0008525080e 0x26c22c871f014e) (w 0x23c27986fd0002 0x11140ca84b08017 0x10640ef89110516 0x48c10480310836)) (q (w 0x52c0d88683036e 0x15e42e184590162 0x844303860909b2 0x98c499883f0d6a) (w 0x429f86eb04b2 0x1a7c24684c30a4a 0x13404784f30dfa 0xf620383c50016))))))) (q (q (q (q (q (q (w 0x9cc0ca89110961 0x43c0ef808d138e 0x27c26c81230162 0x92441f86b50422) (w 0x14fc375825904c6 0xf1401e82c11136 0x123426185250002 0x23c27986fd0d3e)) (q (w 0x172a01ec00b009a 0x136409187e9069a 0x92441f86b5013e 0x14fc375825904c6) (w 0x422c836f009a 0x1234261800b007a 0x149404786fd0d3e 0x3ec038408d89e6))) (q (q (w 0x4dc41b80718422 0x2c01e8459011a 0x16c27984c30002 0x14ec3a4400b8e7e) (w 0x2a2005c00b007b 0x204a02dc1070412 0x4f2046c04d0496 0x774172408f8c7e)) (q (w 0x43a6873f0986 0x2c29e85390e92 0x95a04dc71f0dfa 0x1fb40e682f90ece) (w 0x2240f780991356 0x1d84067837d031e 0xe415683c90436 0x251c005809b0002)))) (q (q (q (w 0xadc35a40898436 0x26c303852a8137 0x5040e486b5049e 0x26e00585350e9a) (w 0xdbc26185bd000d 0x1bac38783fd0e7e 0x1bf43a4836d091a 0x38404140078e6e)) (q (w 0x29044a882130c46 0x1ad425787ed111a 0x196c25b84d905ba 0x134039830b05da) (w 0x142e185ab0b1a 0x20b439585c10b8a 0x1c3c39f836f0756 0x11643a4836d091a))) (q (q (w 0xecc10d80070e9a 0x2c39b86fd0e3e 0x1bac04d80010d3e 0x167c35a40a38112) (w 0x1a7c2988067048a 0x1ad2053c70f0dfa 0x17cc2f88015077a 0x1cfc246870f1042)) (q (w 0x9c0c580a6802b 0x9040028015096e 0x1d3439f80a307de 0x1c7c1d9869f000e) (w 0x1d241b680010436 0x1bf404486eb0136 0x68a003c00b0e6e 0x2c04480070a7a))))) (q (q (q (q (w 0x22540554007906e 0x1bac3d781590af6 0x1cdc29a85390e92 0x1bac05d8072802b) (w 0x1ce37e87370d3e 0xb9402684590319 0x8143a484c30c4e 0xb740f440898e9a)) (q (w 0x15dc2ef88048137 0x123c073813b02aa 0x1a0c10286fd0062 0x22434f812b000e) (w 0x2c39f812b002a 0x1ef400386830e3e 0x12ba051c6fd0d3e 0x123c272853d0142))) (q (q (w 0xd8405184b708b2 0x1cdc1d985ad05e2 0x54044809b0062 0x1a0c39f87bd0256) (w 0x1c7c34f800b000e 0x123c073409b8dfa 0x26c2bd81550276 0x1ef409580150112)) (q (w 0xc438f800b0e7e 0x1c34182050dfa 0xe941b340158d3e 0x6940df85650ab6) (w 0xd8c14d8611012a 0x15b42eb855500b6 0x1d4c303860b0c1a 0x19743758107049e)))) (q (q (q (w 0x1cdc1d9866b0c76 0x1d3434f82050062 0x179c2c6807f0a7a 0x1ef407a812b1442) (w 0x1d1429a874d0e7e 0x2c38f80150002 0x1c34182050dfa 0x1c0e889b10d3e)) (q (w 0x12dc44d8066802b 0x2254208807307ca 0x1cfc0ac8423091a 0x1a7c39b87490dd6) (w 0x116403840318dfa 0x10d4018883700b7 0x1d24000873f02b2 0x1bf434f85350066))) (q (q (w 0x1c341800b0e6e 0xc637580150d6a 0x1c3c0a0804f0681 0x225403940678e6e) (w 0x13c3a481590986 0x1a7c39f87bd00ce 0x1c34186fd0e6e 0x1d3437580150d6a)) (q (w 0xb92003c00b0062 0x14e43a684c3102a 0x1bf43a4873f0e3e 0x874004800108b2) (w 0x87400481a30063 0x5435a800b000e 0x188402d8000800f 0x740ba82110392)))))) (q (q (q (q (q (w 0x75c3874009800e 0x200ac4c30912 0xaa442180cf0ec2 0x13400a86210546) (w 0x1cfc003874d0c4e 0x1a7c00486b5040a 0x1a0c29c80010e92 0x130c09a40158a7a)) (q (w 0x1d243a681410912 0x5429e853902c2 0x1cfc00486b50016 0x5600384950d3e) (w 0x16e00a80090511 0x1cdc21a82411131 0xf7c2cd885a80cf 0x19c002804d048e))) (q (q (w 0x1bac35a87370d06 0x1a7c003805d0e92 0x19e00a800b0012 0x6140c1875d005d) (w 0x91c4ab865a805f 0x1a0c1ad802f009a 0x33c41b83050292 0x1ad439f87370d3e)) (q (w 0x1bac00384950012 0x116400a800b0e92 0x1434033805b0002 0x1b22017c00108b2) (w 0x33c0e5814901e6 0x1a7c073876106f6 0x125400486b50e7e 0x14d43a686eb000e)))) (q (q (q (w 0x16e0058015005e 0x1b2403c899907c5 0x11ac0e981db0582 0xec30385e10b0e) (w 0xf1c310805b081a 0x1c24a873f0256 0x1d34127869f0402 0x54375802f0a6a)) (q (w 0x4b2003c0090d6a 0x14d43a680070282 0x2c00a86eb005e 0x1a7c39f80090d6a) (w 0x2615c87a8800f 0xe2c03c80eb106d 0x1eb429386070b7e 0x19dc4ca82fd12b2))) (q (q (w 0x5da005c007046a 0x1c299883704ee 0x265417b8526802b 0x5430989590f16) (w 0xfa200ac00704c2 0x77c4a0831f12e2 0xa84037877b05c6 0x5dc4ea843901b6)) (q (w 0x108c28a805101f6 0x8d401b800b002a 0x2e0038539043a 0x20da00ac51500a1) (w 0x11ec17a82fb0052 0xa622c821d0a46 0x13b441b80db02ed 0x148c1e7800b0052))))) (q (q (q (q (w 0x2e29f8495043a 0x2c24a8009106d 0x2fc19180768013 0xa602b80e901ca) (w 0xbe0e5852b0e99 0xee447843f07c9 0x1c03a83db000d 0xb3c231839c80b7)) (q (w 0x16e02d883680cf 0x1be33585130cc9 0x1e2c18187550ee9 0x1fe22c82a480e7) (w 0x8bc0b4807301ea 0x1e2c3a9827b096e 0x14ec37340738ae6 0x8ac0d986e301de))) (q (q (w 0x1cc3c5852503a2 0x1c2204ac53f0113 0x1e2c38280ef0a7a 0x1b2c301409b8112) (w 0x1e2c077853d0a4a 0x1cb2044c0950112 0x25404d808911ba 0x9c09e40898f16)) (q (w 0x163c39189cb06f6 0x19b425b80890e5a 0x1e2c125852b07de 0x2540778302812b) (w 0x5cc11740958f16 0x1a405e80470506 0x160c2b881a7087a 0x6409385610abe)))) (q (q (q (w 0x173c2c7806f0ae6 0xdec12a84a10662 0x14ac1f780270112 0x1e2c33684b70496) (w 0x24fc0c381208033 0xec328888f06ba 0x5ec4f080410086 0x4c1e382d51136)) (q (w 0x76403c839f0736 0x8ac1bd80270032 0x12dc04a80890b0a 0x3d4125852b07de) (w 0x1b7a009c78b0cda 0x25403980130a7a 0x4e3c5824b0b1e 0x1cc009853d0dc5))) (q (q (w 0x14f43704013812a 0x4e03980950026 0xd1c33640198a76 0x64039878b0dce) (w 0x2992009c0130a7e 0x4c02d4019837a 0xbc261803c804f 0x92c292873f0cda)) (q (w 0x4e01380130f16 0x1c6a013c50f0e4d 0x10dc3b0402f8026 0x1c02784970056) (w 0x234402783028057 0x1c7c015872b0482 0xee35a86fd0e6e 0xdb43f9805b0e55))))))))) (q (q (q (q (q (q (q (w 0x1c3c39b85350e92 0x1f4a020c71f0dfa 0x181c020874d0282 0x10637582b70ba6) (w 0x1cdc01582410159 0x16fc35a870f0752 0xae020803b0ba6 0x1cfc29e89170e91)) (q (w 0x1c3c3a686fd0e6e 0xae01585390056 0x1c7c00083db14c9 0x10629e80070077) (w 0x1ad4021c04f0a89 0xf3c049804114aa 0x1cdc003870f0056 0x7440d580908057))) (q (q (w 0xac1e383c9004a 0x1060038225092e 0xf1c02080310d69 0x4e40ba40318056) (w 0x8840f380010222 0xac1e383c9004a 0x1060188007092e 0x125c0128139106d)) (q (w 0xac1e383c90062 0x29400380010222 0x10435a8019000e 0xac1e4871f0d06) (w 0x7d40034001800e 0x13cc01d40018002 0x6000803d000e 0x1aaa003c50b047d)))) (q (q (q (w 0x66c0f04019861a 0x269c106878512c6 0x6ec010402b8286 0x1c4a010c2570522) (w 0x1972018c6ff07e2 0x7ba01dc64d0a26 0x149a01ec1f3013a 0xa5436e404181ea)) (q (w 0x1bc2a540478dc2 0x1bc01d856480b7 0xec03782c280d3 0x1bc01d800280e7) (w 0x27fc01480448007 0x32411e88b1063a 0x31408f850c8053 0xdec19b80ff0486))) (q (q (w 0x223a01dc0c900a6 0x3fc07e83d90052 0x22c2014c03b06f6 0xa401dca1b00c6) (w 0x68446740298192 0x223c209817d0c96 0xdec4b4832308be 0x32401d40458052)) (q (w 0xa4007804503aa 0x1bbc24687188053 0x12c4cb80248077 0x18e2898000808b) (w 0x8a40cf406f8e22 0xc5c4da80448113 0x5240c28944808b 0x11640c1817f099e))))) (q (q (q (q (w 0x71447140918066 0x1bc01340938986 0x58c0cc8164804f 0xb8c1b98308812b) (w 0x27621680008137 0x2050c72f0e2e 0x27434840a3882a 0x16fc039409d8d2a)) (q (w 0x1f4221816d02de 0x181c2cc893101a6 0x80404682030ac6 0x237421984310026) (w 0x18ac38986a913d2 0x27b413d85130f5a 0x11c0028001009a 0x3d41074073813a))) (q (q (w 0xcb203eca29065a 0x5f403f408d825a 0x1fe211899b0996 0xfb450d834b046d) (w 0x23c43d940a586f6 0x265c2a48025014a 0x108c24e82190112 0x32a044c0050052)) (q (w 0x7b424040a588b6 0xe5415e88b100ee 0x9d43e383ed1436 0x29e1bd8423014a) (w 0x148c053811d0079 0x151403f837b0a1a 0x1441b82ad0a4a 0x27403e8000807b)))) (q (q (q (w 0x32c362407d8032 0xfc03389b50136 0x147c108807d0182 0x108c1568037007a) (w 0x1fc41b808906f6 0x14942a28047000a 0x45c2928545091e 0x14942a280050052)) (q (w 0x151408d8074806f 0x173433c403d8a4a 0xab42cc85130e26 0x6403980130402) (w 0x14942a2848f0392 0x401b804d04f6 0x4e01e809d008e 0x15c06383ef0119))) (q (q (w 0x6403d8149135e 0x424272845901ce 0x4c050848f0392 0x1514211803d013a) (w 0x11c00080370a4a 0x40a009c435106e 0x2c00340378642 0x1434032812f022a)) (q (w 0x13c10e845903be 0x17c442e8414800f 0x2743dd8a291286 0x87405080750016) (w 0x4196835f0026 0xb1c3c188768017 0x276c03c8123141a 0x125416d81df1452)))))) (q (q (q (q (q (w 0x8740058007090a 0x1e000832d0026 0x1eb442e86211451 0x10cc4a180030be2) (w 0x18ac389821704a2 0x4c2928513106e 0x122402480a10986 0xd7c21a8075013a)) (q (w 0x21428640038456 0x2854293400b843a 0x15442f486090532 0x2c00c805f0bba) (w 0xc026800506f6 0x108c0508075013a 0xd7c26184350026 0x2e0ee84348007))) (q (q (w 0x60428a821500a1 0x17dc22b84b30c5a 0x143410e800514da 0x9a418e845900ca) (w 0x419684c3000e 0x4c21a852506be 0x26b441c80508033 0xfa4029886b016e)) (q (w 0x18042ab80190fe2 0x9ac1348529063a 0xcb42618007048a 0x140268001043a) (w 0xd7c2118013086a 0x5418b813c800f 0x1c292803704a2 0x108c0008435000a)))) (q (q (q (w 0x1e00580130a7a 0x400380030659 0x12a001c0130a7a 0x1e1128497012e) (w 0x942005c3db0045 0x4e002800b0012 0x79200ac53712b5 0xde4ed80198a26)) (q (w 0x14941c383fd0031 0xdc18140198002 0x24051800107fa 0xaa01bc3870a4a) (w 0x10c4d384970542 0xae41b8525006e 0xea400cc0190605 0x20dc05182170a46))) (q (q (w 0x1c644c98080806f 0xdc11a80130a26 0xac10b85230752 0x20dc29283870002) (w 0xae28983fa8027 0x4e29280130a89 0x12541c389db0031 0x724009c0130146)) (q (w 0xc143774019906e 0x175c3ba83fb0fea 0x181c30584270b7e 0x46c011804100de) (w 0x14941c381a90752 0x20dc009853d0a26 0xde05183fd0002 0x1aa4348812d0ee9))))) (q (q (q (q (w 0x14f401ec5130502 0x6405183fd0002 0x2ba009c013006e 0x5c1c74019892e) (w 0xf8433e40178036 0x1a4200dc3030cde 0x22d406687150256 0x181c2df85870036)) (q (w 0x1e44004401b8fa6 0x1a4419f86dc8013 0xde28986a90e2a 0x6c37340478002) (w 0xfe402e80470d62 0xf2c004800500de 0x4c29283870a76 0x14fc00983cb00b2))) (q (q (w 0x944000401b8026 0x2400d80590097 0x14941c380130796 0x11a004c0130a76) (w 0x4c29d83030a7e 0x20dc00983cd00c2 0x11e00480550037 0xfe4356881f0d61)) (q (w 0xa1c40f8774809f 0x11c00d8009009e 0xc0a027c06f07f2 0xf04338866f027e) (w 0x241c3804f0b62 0x1bc1fc80470036 0x130c29f820a8037 0x4c00d86f90dea)))) (q (q (q (w 0x6e00480470f76 0x11c00d800504a1 0x14ec00083870a4a 0x264059401b8026) (w 0x14ec00940478216 0x19cc1e086d8809f 0x1940a488aa80a3 0xf3402340218042)) (q (w 0xe4108802100e2 0x3d4130834e8043 0x2c02680210f76 0x4c0008387000a) (w 0x20dc027801b0012 0x21dc3f0838e8017 0xfe430385e10b7e 0x121c163806f124e))) (q (q (w 0x1c54377800b0986 0x84403187190dba 0x13c00d8009106e 0xb1c1fc80d88017) (w 0xe241e0867e8043 0xfe402782c70042 0x16c13f81c28043 0xb9c2da85b700d2)) (q (w 0x138c27082710592 0x82441d8821020a 0x1be434684c3038a 0x5c22080210cea) (w 0x41fc890f0f76 0x24027801b0026 0x1b9c028881e802f 0x13c00480170db2))))))) (q (q (q (q (q (q (w 0x14fc009401787f2 0x26f2005c00b0043 0xfe40e389270986 0xea403787750073) (w 0x12143dd877d0046 0x116400d8009070e 0x8e000804f0016 0x402780090071)) (q (w 0x11e00085130e2a 0xea42d8853f002d 0x16fc2e18555008e 0x249c30386090c1a) (w 0x3d40048013070e 0xa0200bc00b08b2 0x1b62023c6071266 0x119416386f9069e))) (q (q (w 0x3d401080470bc2 0x8c000804f04c2 0x14026845900ea 0x2c00b806f070e) (w 0xaca00bc7750012 0xe42a6873305d6 0xc0c000806f07f2 0x148c2428009009e)) (q (w 0x5c1e6801b0446 0x20c19740098026 0x2403a845d08b6 0x88c00580f50eea) (w 0x13c130801b002e 0x2600584590002 0x242005c0010e95 0x6d41cf401387b6)))) (q (q (q (w 0xdf40bf82b50732 0x144c1a8400f801e 0x1aa401887dc802f 0xc408986ee8037) (w 0x1c6438987150dfe 0x9c21a85130043 0x149400a80050a6a 0x1b7400d86fe8047)) (q (w 0xc1428981890e26 0x9c00084350046 0x149400a85390066 0x243d64005800a) (w 0x14011c95b0037 0x27c20d83a0800b 0x22c122825f0246 0x6e424282070266))) (q (q (w 0x14fc1e280370f52 0x18400084c3000a 0x3d201bc005078a 0xe600284b70306) (w 0x1dc401b853b0605 0x342a240378002 0x3601b85250392 0x11e29280370a89)) (q (w 0x1c5435481310d21 0x11428987130dba 0x14023848f055a 0x9c0008037001a) (w 0x1a9c02f868c808f 0x170c01a86f70e72 0x181c30483030bc2 0x10543dd8001108a))))) (q (q (q (q (w 0x524067876102ae 0x85c4c6853d0c42 0xe4006804711e6 0xdc0138001000a) (w 0x1bbc1858718801b 0xb402240358d22 0x429c8016805b 0xb429a801300d6)) (q (w 0x344ad80050066 0x23c404a8a1c801b 0xab401287b303da 0x3424b80290a92) (w 0x176400289970432 0x5e4fa80d68027 0x26bc33083ef0079 0x32c00b828d050a))) (q (q (w 0xa422e845b054e 0x141bd850d0002 0x3400f895b0026 0x19841cb8306802f) (w 0xa340f589af00ee 0xa406584951162 0x30401f80671332 0x141e3800d06f6)) (q (w 0xda400b82110436 0x22b2019c00d000a 0x1dd435486ef0916 0x10430389790a26) (w 0x3d4000866107de 0xaa01bc01f12b6 0x182c1ce85d70752 0xfbc2078041123a)))) (q (q (q (w 0x107c065402b86f6 0xe6c00781cf0a42 0x222c08680030056 0xa344d780370186) (w 0xdec28680010052 0x86c10b8013000a 0x3400f895b0066 0x292001c0170422)) (q (w 0xc47881f7023a 0xdec28680170436 0x28b2007c00d000a 0x7ec00788b10826) (w 0x84410b821b0006 0x34002801f002e 0x14006837b011e 0x1628a88328007))) (q (q (w 0x2001c0010006 0x2c40bc400d800a 0x7f4104883304a2 0xc00a80010a4a) (w 0x3e140800112f2 0x144c34880930e29 0x54000827b0492 0xc0c0078003009a)) (q (w 0xf14487400f8502 0x3e29d800f00da 0x3e007801b0029 0x2c407840138146) (w 0x5e289800a802b 0x37400dc761003d 0x115c13687e88053 0x20c3ac82bb053e)))))) (q (q (q (q (q (w 0x88c0018623010e 0x10a015c3170a16 0x6b44194033801e 0x51c01284970a2a) (w 0x429a8003002a 0x10dc00d40378066 0x125c000865f0037 0x8400d80268073)) (q (w 0x4c29a800f0072 0x18c01b8033092e 0x6c00880048037 0x1600182210002) (w 0x1fa410f81ff04dd 0x12bc3b089510056 0x136402484b708b2 0x1c640e280350fca))) (q (q (w 0xec3778003002a 0x4629a8691003a 0x84438a82c701a9 0x14d4348803b0dde) (w 0xc00a89db0dfe 0x442f8801d001e 0xcc36e8005106e 0x200a008c01300c6)) (q (w 0x11640bf86ff0062 0x183c2eb87cb0092 0x9c21a85970b3a 0x19e407d8029053a) (w 0x9ec41b82110022 0x1c640078003009a 0x1b7400980330a6a 0x2c03180050d22)))) (q (q (q (w 0xb437f40058a32 0x1428985151066 0x429a895b0012 0xbc2cc855c8017) (w 0xa0435486910cf2 0xc02682ad0a26 0x14d44ad80050026 0x1454419800b091e)) (q (w 0x256c00487ad0002 0xcf438a400b8a6a 0x1aa433c86dd0d22 0x4009804d00c6) (w 0x2152008c003000a 0x1b74348871510b2 0xc0c00dc5130d52 0x134000800b000a))) (q (q (w 0x14016401d8006 0x96c000401d803a 0x8428982308043 0x140098001086a) (w 0x4e182800f07a6 0x146400980170dfd 0x5c0184013803a 0x7400785190026)) (q (w 0x7c1ed80108027 0x43bc800912b6 0x741828013004e 0xc00d804c8013) (w 0xc0c00c8001000a 0x7400780090016 0x8740254001801a 0x14f43108539044a))))) (q (q (w 0x1bba002c0010006 0x8a002c00500c6 0x14004c0010a72 0x429c895a800b) (w 0x2c292804a8017 0x14f4000400b8006 0x14e4011806d0016 0x540dc400b8002)) (q (w 0x1c00580090006 0x94000883701f6 0x2c0048003002a 0x38d800505d2) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h89 h107 h114 h115 h122 h125 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866860 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1386,Z2343,Z3873⟩,⟨Z437,Z1547,(R (R u115 Z2645 115) u123 123),Z4030⟩,⟨Z735,Z1839,(R u128 Z2890 128),Z4114⟩,⟨Z1043,(R u121 Z2107 121),Z3519,Z1043⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1416,Z2381,Z3906⟩,⟨(R Z526 u107 107),(R u128 Z1617 128),Z2700,Z4048⟩,⟨(R Z840 u89 89),Z1892,Z3098,Z4132⟩,⟨(R u70 Z1103 70),(R Z2169 u122 122),Z3620,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1479 u89 89) u125 125),Z2435,Z3944⟩,⟨Z613,Z1693,Z2759,Z4069⟩,⟨(R u115 Z931 115),(R u70 Z1949 70),(R u128 (R Z3312 u127 127) 128),Z4158⟩,⟨Z1176,Z2238,Z3712,Z1176⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1513,(R u121 Z2532 121),Z3980⟩,⟨(R u70 Z668 70),(R u115 Z1775 115),Z2814,Z4094⟩,⟨Z1000,Z2011,Z3378,Z1000⟩,⟨(R (R Z1318 u89 89) u122 122),Z2315,Z3778,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1392,Z2357,Z3877⟩,⟨Z460,Z1565,Z2660,Z4034⟩,⟨Z760,Z1850,Z2908,Z4119⟩,⟨(R Z1053 u69 69),(R (R Z2138 u41 41) u58 58),Z3568,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1421,Z2386,Z3918⟩,⟨Z552,(R u128 Z1626 128),Z2733,(R Z4053 u107 107)⟩,⟨Z858,(R u6 Z1912 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4138⟩,⟨(R u71 Z1139 71),Z2223,Z3654,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1485,(R Z2458 u64 64),Z3956⟩,⟨Z622,Z1710,Z2782,(R Z4076 u127 127)⟩,⟨(R u115 Z939 115),Z1958,Z3319,(R Z4164 u127 127)⟩,⟨Z1200,Z2265,Z3733,Z1200⟩⟩,⟨⟨Z368,Z1518,(R (R Z2565 u49 49) u58 58),Z4000⟩,⟨(R u70 Z679 70),Z1799,(R u115 Z2838 115),Z4100⟩,⟨Z1004,Z2023,Z3386,Z1004⟩,⟨Z1353,(R Z2326 u125 125),Z3801,Z1353⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1405,Z2361,Z3881⟩,⟨Z469,(R Z1584 u127 127),(R u115 Z2679 115),(R Z4038 u107 107)⟩,⟨Z791,Z1866,(R u59 (R u57 Z3002 57) 59),(R Z4123 u107 107)⟩,⟨(R u70 Z1086 70),(R Z2143 u58 58),Z3591,(R u70 Z1086 70)⟩⟩,⟨⟨Z161,(R (R Z1451 u25 25) u61 61),Z2390,(R Z3926 u114 114)⟩,⟨Z577,(R u65 Z1670 65),(R Z2750 u125 125),Z4059⟩,⟨Z876,(R u6 Z1925 6),(R (R Z3209 u122 122) u125 125),Z4143⟩,⟨(R u71 Z1148 71),Z2227,Z3663,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1496,(R u128 Z2467 128),Z3964⟩,⟨(R u6 Z638 6),Z1724,(R Z2800 u114 114),(R Z4083 u114 114)⟩,⟨Z963,(R u71 Z1994 71),Z3335,Z963⟩,⟨Z1269,(R Z2271 u107 107),Z3759,Z1269⟩⟩,⟨⟨(R u65 Z403 65),Z1528,(R u115 Z2630 115),Z4016⟩,⟨(R u71 Z717 71),Z1824,(R Z2856 u127 127),Z4104⟩,⟨(R Z1025 u5 5),Z2039,Z3446,(R Z1025 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2330,Z3827,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1410,Z2366,Z3885⟩,⟨Z506,(R Z1609 u64 64),(R u115 Z2683 115),Z4043⟩,⟨(R u65 Z828 65),Z1883,Z3052,(R Z4128 u107 107)⟩,⟨(R u70 Z1095 70),(R Z2164 u122 122),Z3615,(R u70 Z1095 70)⟩⟩,⟨⟨Z189,Z1468,Z2412,Z3936⟩,⟨Z590,(R u65 Z1681 65),Z2754,Z4064⟩,⟨(R Z897 u114 114),(R u70 Z1941 70),(R u128 Z3303 128),(R Z4148 u114 114)⟩,⟨(R u71 Z1155 71),Z2232,Z3696,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1508,(R u121 (R u115 Z2525 115) 121),Z3974⟩,⟨Z656,(R Z1744 u114 114),Z2806,Z4090⟩,⟨Z977,(R u71 Z2002 71),Z3352,Z977⟩,⟨(R (R Z1294 u25 25) u58 58),Z2306,Z3763,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨Z421,Z1535,(R u115 Z2639 115),(R Z4022 u107 107)⟩,⟨(R u71 Z727 71),Z1829,(R Z2880 u64 64),Z4109⟩,⟨Z1035,Z2062,Z3510,Z1035⟩,⟨Z1376,Z2335,Z3831,Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1387,Z2345,Z3874⟩,⟨Z450,Z1550,(R (R u115 Z2646 115) u123 123),(R Z4031 u127 127)⟩,⟨Z746,Z1846,(R u128 Z2893 128),Z4115⟩,⟨Z1045,(R u121 Z2109 121),Z3524,Z1045⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1417,Z2382,Z3908⟩,⟨Z527,(R u128 Z1620 128),(R (R Z2721 u49 49) u61 61),Z4049⟩,⟨Z845,Z1895,(R (R Z3102 u122 122) u123 123),(R Z4133 u114 114)⟩,⟨(R u7 Z1113 7),Z2188,Z3632,(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1480 u89 89) u125 125),Z2442,Z3946⟩,⟨Z616,Z1698,Z2764,(R Z4070 u114 114)⟩,⟨(R u115 Z933 115),(R u70 Z1950 70),(R u128 (R Z3313 u127 127) 128),Z4160⟩,⟨Z1178,Z2241,Z3713,Z1178⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1514,Z2560,Z3984⟩,⟨(R u70 Z673 70),(R u115 Z1778 115),Z2815,(R Z4095 u114 114)⟩,⟨Z1001,Z2016,Z3380,Z1001⟩,⟨(R (R Z1319 u89 89) u122 122),Z2320,Z3780,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1402,Z2358,Z3878⟩,⟨Z463,Z1566,Z2663,Z4035⟩,⟨Z772,Z1851,(R u121 Z2942 121),Z4120⟩,⟨(R u6 Z1060 6),(R (R Z2140 u41 41) u58 58),Z3569,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,Z2387,(R Z3919 u107 107)⟩,⟨Z553,(R u128 Z1629 128),Z2736,Z4055⟩,⟨Z860,(R u6 Z1918 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4139 u127 127)⟩,⟨(R u71 Z1142 71),Z2224,Z3656,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1488,(R Z2460 u64 64),Z3958⟩,⟨Z625,Z1715,Z2783,Z4077⟩,⟨(R u115 Z942 115),(R u71 Z1988 71),Z3320,(R Z4166 u127 127)⟩,⟨Z1202,Z2266,Z3735,Z1202⟩⟩,⟨⟨(R u1 Z373 1),Z1519,(R (R Z2566 u49 49) u58 58),(R Z4013 u127 127)⟩,⟨(R u7 Z688 7),Z1810,(R u115 Z2839 115),(R Z4101 u127 127)⟩,⟨Z1013,Z2025,Z3433,Z1013⟩,⟨Z1354,(R Z2327 u125 125),Z3803,Z1354⟩⟩⟩,⟨⟨⟨Z35,Z1406,Z2362,Z3882⟩,⟨Z474,(R Z1585 u127 127),(R u115 Z2680 115),Z4039⟩,⟨(R u1 Z798 1),Z1869,(R u59 (R u57 Z3011 57) 59),(R Z4124 u107 107)⟩,⟨(R u70 Z1089 70),Z2150,Z3596,(R u70 Z1089 70)⟩⟩,⟨⟨Z162,(R (R Z1453 u25 25) u61 61),Z2392,Z3930⟩,⟨Z578,(R u65 Z1673 65),(R Z2751 u125 125),Z4061⟩,⟨Z882,(R u70 Z1935 70),(R (R Z3235 u61 61) u64 64),Z4144⟩,⟨(R u71 Z1150 71),Z2228,Z3670,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1497,(R u128 Z2469 128),(R Z3966 u114 114)⟩,⟨(R u6 Z644 6),Z1730,(R Z2801 u114 114),Z4086⟩,⟨Z973,(R u71 Z1997 71),Z3337,Z973⟩,⟨(R (R Z1291 u25 25) u58 58),Z2276,Z3760,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z405 65),Z1531,(R u115 Z2632 115),Z4019⟩,⟨(R u71 Z720 71),Z1825,Z2859,Z4105⟩,⟨(R Z1027 u5 5),Z2043,Z3456,(R Z1027 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2331,Z3828,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1411,Z2368,Z3896⟩,⟨Z512,(R Z1610 u64 64),Z2690,Z4044⟩,⟨(R u65 Z830 65),Z1884,(R u128 Z3095 128),(R Z4129 u107 107)⟩,⟨(R u70 Z1097 70),(R Z2166 u122 122),Z3616,(R u70 Z1097 70)⟩⟩,⟨⟨Z190,(R (R Z1476 u89 89) u125 125),(R (R Z2429 u107 107) u127 127),(R Z3937 u127 127)⟩,⟨Z599,(R u65 Z1684 65),Z2755,Z4065⟩,⟨Z898,(R u70 Z1944 70),(R u128 Z3307 128),(R Z4149 u114 114)⟩,⟨(R u71 Z1156 71),Z2234,Z3707,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1509,(R u121 (R u115 Z2528 115) 121),Z3976⟩,⟨(R u70 Z661 70),(R Z1745 u114 114),Z2808,Z4091⟩,⟨Z978,(R u71 Z2003 71),Z3372,Z978⟩,⟨(R Z1295 u58 58),Z2307,Z3764,(R Z1295 u58 58)⟩⟩,⟨⟨Z428,Z1538,(R (R u115 Z2641 115) u123 123),Z4024⟩,⟨(R u71 Z729 71),Z1830,(R Z2881 u64 64),Z4111⟩,⟨Z1037,(R u121 Z2096 121),Z3514,Z1037⟩,⟨Z1378,Z2340,Z3861,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1389,Z2351,Z3875⟩,⟨Z457,Z1561,Z2647,Z4032⟩,⟨Z751,Z1848,(R u128 Z2894 128),(R Z4116 u114 114)⟩,⟨Z1048,(R Z2112 u107 107),Z3564,Z1048⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1419,Z2383,Z3914⟩,⟨Z550,(R u128 Z1622 128),(R (R Z2722 u49 49) u61 61),Z4050⟩,⟨Z849,(R Z1900 u69 69),Z3158,Z4135⟩,⟨(R u7 Z1118 7),(R u59 Z2189 59),Z3641,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1481,Z2444,Z3948⟩,⟨Z618,Z1701,Z2768,Z4072⟩,⟨Z935,(R u70 Z1951 70),(R u128 (R Z3314 u127 127) 128),(R Z4161 u127 127)⟩,⟨Z1181,Z2261,Z3715,Z1181⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1516,(R (R Z2562 u49 49) u58 58),(R Z3995 u107 107)⟩,⟨(R u70 Z676 70),(R u115 Z1784 115),(R u115 Z2833 115),Z4097⟩,⟨Z1002,Z2019,Z3382,Z1002⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2323 u125 125),Z3782,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1403,Z2359,Z3879⟩,⟨Z466,Z1571,Z2666,Z4036⟩,⟨Z784,Z1852,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4121⟩,⟨(R u6 Z1063 6),(R (R Z2141 u41 41) u58 58),Z3570,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1431,Z2388,(R Z3920 u107 107)⟩,⟨Z557,Z1634,(R Z2747 u125 125),(R Z4056 u114 114)⟩,⟨Z863,(R u6 Z1920 6),(R u128 Z3199 128),(R Z4140 u114 114)⟩,⟨(R u71 Z1144 71),Z2225,Z3658,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1491,(R Z2461 u64 64),(R Z3959 u107 107)⟩,⟨(R Z627 u69 69),Z1716,Z2787,Z4078⟩,⟨Z945,(R u71 Z1991 71),Z3331,(R Z4167 u127 127)⟩,⟨Z1210,Z2268,Z3746,Z1210⟩⟩,⟨⟨(R u65 Z396 65),Z1525,(R Z2567 u58 58),(R Z4014 u127 127)⟩,⟨(R u7 Z704 7),Z1820,(R u115 Z2844 115),Z4102⟩,⟨Z1019,Z2028,Z3434,Z1019⟩,⟨Z1365,(R Z2328 u125 125),Z3806,Z1365⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1407,Z2363,Z3883⟩,⟨Z481,(R Z1586 u127 127),(R u115 Z2681 115),Z4040⟩,⟨(R u65 Z821 65),(R Z1874 u5 5),(R u59 (R u57 Z3012 57) 59),(R (R Z4125 u107 107) u114 114)⟩,⟨(R u70 Z1091 70),Z2156,Z3613,(R u70 Z1091 70)⟩⟩,⟨⟨Z187,Z1457,Z2394,Z3932⟩,⟨Z579,(R u65 Z1676 65),(R Z2752 u125 125),(R Z4062 u127 127)⟩,⟨(R Z894 u114 114),(R u70 Z1938 70),(R u128 Z3301 128),Z4145⟩,⟨(R u71 Z1152 71),Z2229,Z3689,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1499,(R u128 Z2473 128),Z3970⟩,⟨(R u6 Z648 6),(R Z1742 u114 114),(R Z2802 u114 114),Z4088⟩,⟨Z975,(R u71 Z1999 71),Z3339,Z975⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2297 u41 41) u61 61),Z3761,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z409 65),Z1533,(R u115 Z2633 115),Z4020⟩,⟨(R u71 Z723 71),Z1827,Z2865,(R Z4106 u114 114)⟩,⟨Z1032,Z2048,Z3472,Z1032⟩,⟨(R Z1373 u123 123),Z2332,Z3829,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1414,Z2372,Z3901⟩,⟨(R Z522 u107 107),(R Z1612 u64 64),Z2691,Z4046⟩,⟨(R u65 Z834 65),Z1886,(R u128 Z3096 128),(R Z4130 u107 107)⟩,⟨(R u70 Z1100 70),(R Z2167 u122 122),Z3618,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1477 u89 89) u125 125),(R (R Z2431 u107 107) u127 127),(R Z3938 u127 127)⟩,⟨(R Z602 u5 5),(R u65 Z1685 65),Z2757,Z4066⟩,⟨(R u115 Z928 115),(R u70 Z1946 70),(R u128 Z3308 128),(R Z4151 u114 114)⟩,⟨Z1163,Z2235,Z3708,Z1163⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1510,(R u121 (R u115 Z2529 115) 121),(R Z3977 u127 127)⟩,⟨(R u70 Z664 70),Z1746,Z2809,(R Z4092 u107 107)⟩,⟨Z991,(R u71 Z2004 71),Z3373,Z991⟩,⟨Z1306,Z2309,Z3775,Z1306⟩⟩,⟨⟨Z431,Z1541,(R (R u115 Z2642 115) u123 123),(R Z4025 u114 114)⟩,⟨(R u71 Z730 71),Z1832,(R Z2884 u64 64),(R Z4112 u127 127)⟩,⟨Z1039,(R u121 Z2098 121),Z3515,Z1039⟩,⟨Z1380,Z2341,Z3866,Z1380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1391,Z2356,Z3876⟩,⟨Z459,Z1563,Z2659,Z4033⟩,⟨Z758,Z1849,(R u128 Z2896 128),Z4118⟩,⟨(R Z1051 u69 69),Z2117,Z3566,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1420,Z2385,Z3916⟩,⟨Z551,(R u128 Z1623 128),Z2730,Z4051⟩,⟨Z854,(R Z1901 u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4137⟩,⟨(R u7 Z1124 7),(R Z2192 u41 41),Z3653,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 Z295 7),Z1482,(R Z2456 u64 64),Z3954⟩,⟨Z619,Z1707,Z2771,Z4073⟩,⟨(R u115 Z937 115),Z1952,Z3317,Z4163⟩,⟨Z1196,Z2263,Z3719,Z1196⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1517,(R (R Z2563 u49 49) u58 58),(R Z3996 u107 107)⟩,⟨(R u70 Z677 70),(R Z1794 u107 107),Z2836,Z4098⟩,⟨Z1003,Z2022,Z3384,Z1003⟩,⟨(R Z1321 u122 122),(R Z2325 u125 125),Z3783,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1404,Z2360,Z3880⟩,⟨Z468,Z1572,(R u115 Z2678 115),Z4037⟩,⟨Z789,Z1860,(R u59 (R u57 Z3000 57) 59),(R Z4122 u127 127)⟩,⟨(R u6 Z1071 6),(R (R Z2142 u41 41) u58 58),Z3589,(R u6 Z1071 6)⟩⟩,⟨⟨Z141,(R (R Z1450 u25 25) u61 61),Z2389,Z3924⟩,⟨Z562,(R u1 Z1647 1),(R Z2748 u125 125),Z4058⟩,⟨Z873,(R u6 Z1923 6),(R u128 Z3200 128),Z4142⟩,⟨(R u71 Z1146 71),Z2226,Z3661,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1494,(R u128 Z2464 128),(R Z3960 u107 107)⟩,⟨(R Z628 u69 69),Z1721,Z2788,(R Z4080 u107 107)⟩,⟨Z962,(R u71 Z1993 71),Z3333,Z962⟩,⟨Z1213,Z2269,Z3756,Z1213⟩⟩,⟨⟨(R u65 Z399 65),Z1526,(R u115 Z2624 115),Z4015⟩,⟨(R u71 Z714 71),Z1823,(R u115 Z2845 115),(R Z4103 u107 107)⟩,⟨Z1022,Z2033,Z3437,Z1022⟩,⟨(R (R Z1370 u89 89) u123 123),Z2329,Z3823,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1408,Z2365,Z3884⟩,⟨Z503,Z1587,(R u115 Z2682 115),(R Z4041 u114 114)⟩,⟨(R u65 Z824 65),Z1880,(R u59 (R u57 Z3015 57) 59),(R Z4127 u107 107)⟩,⟨(R u70 Z1093 70),Z2161,Z3614,(R u70 Z1093 70)⟩⟩,⟨⟨Z188,Z1462,Z2410,Z3934⟩,⟨Z580,(R u65 Z1679 65),Z2753,Z4063⟩,⟨(R Z896 u114 114),(R u70 Z1940 70),(R u128 Z3302 128),(R Z4146 u127 127)⟩,⟨(R u71 Z1153 71),Z2230,Z3690,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1500,Z2483,Z3972⟩,⟨(R u6 Z653 6),(R Z1743 u114 114),(R Z2805 u114 114),(R Z4089 u127 127)⟩,⟨Z976,(R u71 Z2000 71),Z3341,Z976⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2299 u41 41) u61 61),Z3762,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R Z417 u89 89),Z1534,(R u115 Z2636 115),Z4021⟩,⟨(R u71 Z726 71),Z1828,Z2869,Z4108⟩,⟨Z1034,Z2061,Z3509,Z1034⟩,⟨(R (R Z1374 u89 89) u123 123),Z2333,Z3830,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1415,Z2374,Z3904⟩,⟨(R Z524 u107 107),(R Z1613 u64 64),Z2693,(R Z4047 u127 127)⟩,⟨(R u65 Z837 65),Z1889,(R u128 Z3097 128),(R (R Z4131 u107 107) u127 127)⟩,⟨(R u70 Z1102 70),(R Z2168 u122 122),Z3619,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1478 u125 125),(R (R Z2433 u107 107) u127 127),Z3941⟩,⟨Z610,Z1687,Z2758,(R Z4067 u107 107)⟩,⟨Z929,(R u70 Z1947 70),(R u128 Z3309 128),(R (R Z4152 u114 114) u127 127)⟩,⟨Z1174,Z2236,Z3710,Z1174⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1512,(R u121 Z2531 121),(R Z3978 u127 127)⟩,⟨(R u70 Z667 70),Z1773,Z2810,Z4093⟩,⟨Z999,Z2005,Z3376,Z999⟩,⟨(R (R Z1317 u89 89) u122 122),Z2311,Z3776,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z433,Z1544,(R (R u115 Z2644 115) u123 123),Z4028⟩,⟨(R u71 Z732 71),Z1834,(R Z2885 u64 64),(R Z4113 u107 107)⟩,⟨Z1041,(R u121 Z2100 121),Z3517,Z1041⟩,⟨Z1381,Z2342,Z3868,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
