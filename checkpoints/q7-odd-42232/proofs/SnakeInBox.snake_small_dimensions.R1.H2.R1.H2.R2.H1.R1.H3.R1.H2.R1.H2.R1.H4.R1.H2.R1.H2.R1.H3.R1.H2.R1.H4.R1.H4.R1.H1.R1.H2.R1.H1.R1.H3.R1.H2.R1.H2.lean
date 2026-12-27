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
private def s2476097 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 136350717116456) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238511067168) (lf 123709890977949)) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 15637995687)) (node (node (lf 84628054252200188107210772) (lf 1106053) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 16040714443) (lf 139104127639757)) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 53332287332425) (lf 1711436585126035516))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 105565330604086) (lf 101716168335497) (lf 101716168335497)) (lf 15235326147) (lf 1826911)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 131956428636256) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 66528037642313)) (node (node (lf 7969822186296669536392) (lf 13422362629) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 123709085556937) (lf 16175194287)) (node (node (lf 35736342749209) (lf 12886089792) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 136904298930377) (lf 2040001))) (node (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218878664867) (lf 123157785346106) (lf 96218878664867) (lf 96218878664867)) (lf 97926681079912863791333380) (lf 53332555735073)) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 5436448843) (lf 61030211084363)) (node (node (lf 102815008776339) (lf 16644087928) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 1531274456747122708) (lf 13577312605488510992432)) (node (node (lf 1306066984232058915) (lf 16107315312) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9298023808194401697948) (lf 122610379350227) (lf 3350935))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 116561655005256) (lf 3288703019) (lf 3288703019)) (lf 927851487757353094) (lf 1859779)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 15906611405) (lf 1071985919098699946)) (node (node (lf 6241624093) (lf 12886007872) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 5973401623) (lf 712759)) (node (node (lf 99517145063587) (lf 128653061865496) (lf 99517145063587) (lf 99517145063587)) (lf 12953575583) (lf 68725987057755) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 105565196386356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953575609) (lf 139103053766861)) (node (node (lf 270353) (lf 3473749) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 15704342614) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 130857454813382)) (node (node (lf 88520954929301) (lf 10200743941) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558581) (lf 8781650092566125297862) (lf 1080994218401956012)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 48933972287513) (lf 139104060407996))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 53332690001999)) (node (node (lf 14161240211) (lf 3473761) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 16107044964) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 16712081641)) (node (node (lf 50029859676187) (lf 704517) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 8855446076609906966672) (lf 16040943823)) (node (node (lf 53328528777241) (lf 14228267092) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665325) (lf 1117015867454554312) (lf 16980582641))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 136351925076026) (lf 129204227498147) (lf 129204227498147)) (lf 918844288368394372) (lf 12986944728738332016672)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 6241755205) (lf 13355938164705535279146)) (node (node (lf 837756402579759250) (lf 1105937) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 121510330785941) (lf 13577312604388730732592)) (node (node (lf 11476983971) (lf 16912621692) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 121510733439131) (lf 3514795))) (node (node (node (lf 385041) (lf 3211591) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 13422592072) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485877828) (lf 57731139018789)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524820) (lf 6376005711) (lf 68726792478821)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 1414164371881811994) (lf 12617996333166656798742) (lf 16712016089)) (node (node (lf 810740302977712260) (lf 98967321215016) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819325103) (lf 51133398294557) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 119858847760436) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12953559201) (lf 123709890928797)) (node (node (lf 1319057) (lf 3424599) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (lf 8560262138234951729288) (lf 130857051930790)) (node (node (lf 88520954929289) (lf 12080021509) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558569) (lf 53331750395977) (lf 62129856929871)) (node (node (lf 10671579287) (lf 11275477032) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 66526963769369) (lf 16040845503))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 15101321423)) (node (node (lf 29138736029715) (lf 3375461) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 136355146301546) (lf 62125695688745) (lf 62125695688745)) (lf 129206509461699) (lf 16712016041)) (node (node (lf 50031738740763) (lf 15033171973) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 14295916691) (lf 1958095)) (node (node (lf 87046200935750735069642768) (lf 14630920282) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021021) (lf 1794139) (lf 16712081601))) (node (node (node (lf 9887797121271134814212) (lf 3277117) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 12885606464) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 15101321425)) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497287824) (lf 14027432139) (lf 130307900334283)) (node (node (lf 1946378261) (lf 11274616839) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 119311307415701) (lf 16175177905)) (node (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 999920078253867210) (lf 3211529))) (node (node (node (lf 1302673) (lf 3424585) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455614661) (lf 1603338648727093284)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (lf 1499191) (lf 6375989319) (lf 68727060930661)) (node (node (lf 14832378013) (lf 14630838362) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 66526426882133) (lf 136904768684216)) (node (node (lf 10846928735012546469894) (lf 109962437656616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 7084410014100092207262) (lf 68725987057749) (lf 3227925)))) (node (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 8265136760400524181660)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 50033081294923) (lf 62129454227497)) (node (node (lf 119307280490633) (lf 12482723845) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136297) (lf 101553310987325458780586000) (lf 16175194347)) (node (node (lf 14966579351) (lf 12215001142) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 123709622493337) (lf 2072801))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 1008928926708908190)) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 120407194837147) (lf 15704342533) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 1744981) (lf 62129856716849)) (node (node (lf 8265006124671490523280) (lf 1187940) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971885) (lf 1558297154291458074) (lf 3187075))) (node (node (node (lf 1286277) (lf 3440961) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 128655746220096) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027664488512300269574) (lf 15101272225)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674337476628) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433594008) (lf 990910679573217428) (lf 1859795)) (node (node (lf 29140078370853) (lf 10201251864) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 999919527894007962) (lf 3244301))) (node (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 14227898452) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 15638225095)) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 14027448519) (lf 68726792429645)) (node (node (lf 1302559) (lf 1106020) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 53332287348761) (lf 208915598770236)) (node (node (lf 11342766243) (lf 123156577386536) (lf 11342766243) (lf 11342766243)) (lf 35737953509409) (lf 105180088500219139439820828) (lf 3375385))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 138549740404776) (lf 11745419427) (lf 11745419427)) (lf 11806208974138999439392) (lf 121510733455565)) (node (node (lf 927837191354318982) (lf 3375445) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 14630469718) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 16040878247)) (node (node (lf 84628054252196339615170568) (lf 1187845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855785096552431766) (lf 14966972615) (lf 139104127639725)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 66526963769429) (lf 16980484317))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 128104984289445) (lf 109963377180726) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 66528037642281)) (node (node (lf 7969822190145161576584) (lf 13422862408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 132505178579145) (lf 16175194319)) (node (node (lf 53328528793625) (lf 13422362641) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 123709622395033) (lf 1974497))) (node (node (node (lf 110512261243017) (lf 3473717) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 12483067962) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 12986944728738600517712)) (node (node (lf 83417800140907063963435012) (lf 3457387) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 5167996997) (lf 1630363545496281162)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297241) (lf 1531272257522401300) (lf 111225344864161882050265136)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 122610379350219) (lf 3416479))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 13422477384) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 1859747)) (node (node (lf 47830836387863) (lf 3473785) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447573) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 85837127663781805736280084) (lf 13422362631) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576050203) (lf 52232641372183) (lf 2039929)) (node (node (lf 99517413499043) (lf 131951596797976) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 53332555816989) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (lf 12953575601) (lf 139103053766813)) (node (node (lf 401425) (lf 3490133) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 16107044950) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 130857454813350)) (node (node (lf 84122774184073) (lf 10201636888) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813353) (lf 1712209) (lf 1135037413930401964)) (node (node (lf 10805829783) (lf 10200743953) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 66526426865689) (lf 1958111))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235375299) (lf 53332690001951)) (node (node (lf 945840594210685075) (lf 3490145) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040583343) (lf 16643981412) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 16175145161)) (node (node (lf 32437539397651) (lf 1089622) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023593) (lf 8855446076609906933904) (lf 16040943791)) (node (node (lf 53330676293661) (lf 704529) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665309) (lf 1008925627771322520) (lf 16980582625))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 138550948364346) (lf 129205167038635) (lf 129205167038635)) (lf 954873085387358340) (lf 12986944727638820388896)) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 7315497029) (lf 1630362445917274154)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 117112149942421) (lf 16175194349)) (node (node (lf 15235080355) (lf 92369177608216) (lf 15235080355) (lf 15235080355)) (lf 35738356244527) (lf 121510733373595) (lf 3547567))) (node (node (node (lf 647185) (lf 3227975) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 128656283091016) (lf 7315267629) (lf 7315267629)) (lf 99135754527523827993837576) (lf 59930162274341)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 7449747535) (lf 59930565189709)) (node (node (lf 14832345243) (lf 704519) (lf 14832345243) (lf 14832345243)) (lf 1414163272302936090) (lf 1777753) (lf 16712016057)) (node (node (lf 810742502000967812) (lf 100066832859176) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325087) (lf 68725718605901) (lf 3424531)))) (node (node (node (node (lf 1597603) (lf 3522847) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 123157382692916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7121298999747529801888) (lf 139103053717709)) (node (node (lf 1450129) (lf 3473751) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 14630551642) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 119307280507017) (lf 12080685108) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 62127843418185) (lf 62129856929839)) (node (node (lf 12819095707) (lf 12080021521) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 66526426767385) (lf 15973728446))) (node (node (node (lf 1122439) (lf 3260715) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 15101321375)) (node (node (lf 46730922074131) (lf 3391845) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 138554169589866) (lf 62126769446959) (lf 62126769446959)) (lf 129207314800843) (lf 15638012073)) (node (node (lf 50031738707987) (lf 15033475168) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 14698569923) (lf 1958063)) (node (node (lf 123708011454617) (lf 15033171985) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 52233044189259) (lf 16711950529))) (node (node (node (lf 1286289) (lf 3244351) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 119859653066816) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 15101305049)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 13758980293) (lf 131407411962027)) (node (node (lf 4093878299) (lf 11275395112) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 121510330671253) (lf 16175145169)) (node (node (lf 24741763391523) (lf 105563317338136) (lf 24741763391523) (lf 24741763391523)) (lf 11732412989545260630046) (lf 999920078253867162) (lf 3227913))) (node (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 14227783764) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 1603340847750348836)) (node (node (lf 819738705199775878) (lf 3441021) (lf 819738705199775878) (lf 819738705199775878)) (lf 34638307581975) (lf 7449862223) (lf 62129722662989)) (node (node (lf 12684861589) (lf 15033171975) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 48934106603545) (lf 2072701)) (node (node (lf 10846928735012479320070) (lf 116559507521576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1581121) (lf 53332555767837) (lf 3277077)))) (node (node (node (node (lf 172037) (lf 3506467) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 66527500738633)) (node (node (lf 6789122479188201341064) (lf 12483338298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 114912858317001) (lf 132507192090831)) (node (node (lf 14966841503) (lf 12482723857) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 136903762026697) (lf 2072769))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 116560715481146) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 1843297)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (lf 91880723694654925561987088) (lf 1053962173263995074) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 15704563818) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 51133264076869) (lf 62129722695761)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 12765570287955624935450) (lf 3195139))) (node (node (node (lf 1417349) (lf 3473729) (lf 1417349) (lf 1417349)) (node (lf 1053944578930204834) (lf 131954281152576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13490512067) (lf 15101206689)) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387139475112755220) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 6241394717) (lf 12214919222) (lf 6241394717) (lf 6241394717)) (lf 9150449853405433495704) (lf 972894631594852500) (lf 1851602)) (node (node (lf 55528357437477) (lf 119856968712216) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 1810525) (lf 3260685))) (node (node (node (lf 1695879) (lf 3440973) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 15638225063)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 14966989007) (lf 68726792429613)) (node (node (lf 2214846491) (lf 15704342535) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 66526426882121) (lf 208915598639164)) (node (node (lf 100617059377319) (lf 11275108392) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 123709890978005) (lf 3408153))))) (node (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 100067638165556) (lf 12282290339) (lf 12282290339)) (lf 106115691421881) (lf 139103053766869)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 15033172054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455598217) (lf 15235342503)) (node (node (lf 84628054252200188107210760) (lf 1089553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465886920854) (lf 16040714439) (lf 1135039063399416012)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 35738222026781) (lf 53332287332377) (lf 16980484285))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 116560447045686) (lf 128105521225897) (lf 128105521225897)) (lf 14161600707) (lf 53332690034767)) (node (node (lf 10403111059) (lf 3408225) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 138553498501216) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 62129453998121)) (node (node (lf 7969822190145161560200) (lf 14227767301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 132506252353737) (lf 16175194287)) (node (node (lf 53330676293663) (lf 13422960712) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 136904298930329) (lf 1974465))) (node (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 12986944728738600517664)) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849705) (lf 5436448837) (lf 1630363545496281130)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 1531274456545656852) (lf 13577312605488510795824)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 122610379350171) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 119860189937736) (lf 7315234859) (lf 7315234859)) (lf 48933703852101) (lf 15772442819)) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 1695823) (lf 62129722712165)) (node (node (lf 10805813403) (lf 13422878792) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 6376054807) (lf 8121032793)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 51133398294605) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 116560312827956) (lf 31339370061861) (lf 31339370061861)) (lf 12953559225) (lf 123709890928845)) (node (node (lf 663569) (lf 3359063) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 16643981398) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 127558517047462)) (node (node (lf 101715094462613) (lf 11274616837) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 53331750412361) (lf 1135039063399170220)) (node (node (lf 12819112095) (lf 10201735192) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 66526963769417) (lf 1958079))) (node (node (node (lf 188423) (lf 3506473) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 12214632502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8338874188302428700867) (lf 52232909938719)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 16912449636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 16175145129)) (node (node (lf 50031738724379) (lf 14630469637) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 14698586323) (lf 16040943823)) (node (node (lf 53330676293657) (lf 1187926) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 1117015867454554264) (lf 16980582593))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 109964048269376) (lf 102816082649251) (lf 102816082649251)) (lf 954875284410613892) (lf 15101321437)) (node (node (lf 99516339626131) (lf 3408241) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 7315628109) (lf 131407546245323)) (node (node (lf 981886983818403986) (lf 10200743943) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 121510599237829) (lf 16175194345)) (node (node (lf 15235113123) (lf 98966247473176) (lf 15235113123) (lf 15235113123)) (lf 35738356244511) (lf 122610245066907) (lf 3383707))) (node (node (node (lf 385055) (lf 3375433) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 131954818023496) (lf 4094009381) (lf 4094009381)) (lf 99135754527527676485877768) (lf 1603340847951945796)) (node (node (lf 100615985504407) (lf 3375485) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 6375989323) (lf 59930565189677)) (node (node (lf 10805813397) (lf 1106006) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 53332287348821) (lf 16711884985)) (node (node (lf 810742502202318980) (lf 102265856147496) (lf 810742502202318980) (lf 810742502202318980)) (lf 12819292335) (lf 68725718605853) (lf 3522835)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 12080414772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1597507) (lf 139103053717661)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443753096) (lf 66528037642341)) (node (node (lf 88520954912905) (lf 12214255621) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023607) (lf 62128917192781) (lf 1648378493627121710)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 123709622493385) (lf 2072825))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 58826892337187) (lf 138550679928886) (lf 58826892337187) (lf 58826892337187)) (lf 55530505150531) (lf 14967070927)) (node (node (lf 29139004465171) (lf 3424613) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 136355548954736) (lf 35737416605737) (lf 35737416605737)) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 819205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 14698569875) (lf 1974385)) (node (node (lf 7084274890716363292816) (lf 15033573472) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 52232909840411) (lf 1135043461647171776))) (node (node (node (lf 1417361) (lf 3375425) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 123158187999296) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 15101304993)) (node (node (lf 117108525703317) (lf 3506545) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 14832738507) (lf 131407411765419)) (node (node (lf 6241361947) (lf 12080021511) (lf 6241361947) (lf 6241361947)) (lf 7084382990303170461848) (lf 990910679573217476) (lf 16175145137)) (node (node (lf 55528088969251) (lf 109961363914776) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 999920078253801626) (lf 3178765))) (node (node (node (lf 1695889) (lf 3490121) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 819742003801809030) (lf 3473789) (lf 819742003801809030) (lf 819742003801809030)) (lf 105015777091751) (lf 100949364644900102929465414) (lf 62129722662957)) (node (node (lf 14832345237) (lf 15033491552) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 53332287348809) (lf 68726792364093)) (node (node (lf 96218610196643) (lf 11274993704) (lf 96218610196643) (lf 96218610196643)) (lf 35738356162593) (lf 68725987057741) (lf 3211543)))) (node (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 101716705222823) (lf 138550545711156) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 1234000593027235859) (lf 3490139) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819243183) (lf 15033204832) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 66527500738601)) (node (node (lf 7969714099905612644488) (lf 12885426181) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 123709085573321) (lf 1974511)) (node (node (lf 8191210140627843104918) (lf 12483436602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 119311307448473) (lf 2040049))) (node (node (node (lf 79790579942186610048679940) (lf 3375413) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702001000833058) (lf 12482953274) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 53332690051161)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 1053962173398212802) (lf 1117024664621220008)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184567) (lf 51132995510293) (lf 62129722499121)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 7084401006900703232156) (lf 1558296054712582170) (lf 3219847))) (node (node (node (lf 1679493) (lf 3506497) (lf 1679493) (lf 1679493)) (node (lf 1053944579064422562) (lf 136352327729216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13893181639) (lf 8302034753247350751392)) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136010772) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 9150449853405299277976) (lf 990909030104334484) (lf 991319)) (node (node (lf 55528894308389) (lf 123155503644696) (lf 55528894308389) (lf 55528894308389)) (lf 12953575607) (lf 53332555817045) (lf 3293453))) (node (node (node (lf 1433759) (lf 3440975) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 16040927431)) (node (node (lf 48930482233365) (lf 1105925) (lf 48930482233365) (lf 48930482233365)) (lf 104465954168998) (lf 13893198023) (lf 132507057873101)) (node (node (lf 2214846487) (lf 15704580202) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 48934106505241) (lf 1711436585126035516)) (node (node (lf 11745435815) (lf 128654135607336) (lf 11745435815) (lf 11745435815)) (lf 11806208975238779568160) (lf 123709890977997) (lf 3424537))))) (node (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 102266661453876) (lf 12282355879) (lf 12282355879)) (lf 12953575613) (lf 121510733455517)) (node (node (lf 139273) (lf 3424597) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 819286) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 16040648871)) (node (node (lf 84628054252200188107194376) (lf 1187973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515577) (lf 16040845519) (lf 1135039063399415980)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 68723839311931) (lf 66526426865737) (lf 16980353213))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 12214517814) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 53332690034719)) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 15704342628) (lf 12819226791) (lf 12819226791)) (lf 129206509478091) (lf 66527500509225)) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 8265082710607389065360) (lf 1958123)) (node (node (lf 35736342732825) (lf 14227767313) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 136903761928345) (lf 1843393))) (node (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 12986944728738600452128)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833321) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 1187847) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 12544200349672429617172) (lf 13577312605488242360368)) (node (node (lf 15235063971) (lf 16912449553) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 121510733439179) (lf 3482023))) (node (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 123158724870216) (lf 3288703013) (lf 3288703013)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 47830836371475) (lf 3539321) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524836) (lf 5436465227) (lf 68727060930667)) (node (node (lf 10537361557) (lf 14227767303) (lf 10537361557) (lf 10537361557)) (lf 1414164371881812010) (lf 5839052823) (lf 1693419987324829752)) (node (node (lf 774711505958748292) (lf 138548666662936) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325111) (lf 68725718605909) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 12080300084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12953559217) (lf 139103322218709)) (node (node (lf 1187977) (lf 3408215) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 16912449622) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 130857454583974)) (node (node (lf 119307280507029) (lf 11275378728) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 62128917192783) (lf 1957999)) (node (node (lf 14966595743) (lf 11274616849) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 53332287234073) (lf 1827007))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 15101321435)) (node (node (lf 15944596496403) (lf 3539297) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 16712016073)) (node (node (lf 32437673615379) (lf 14630821978) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 14295916739) (lf 16040943791)) (node (node (lf 87045020344130017658339344) (lf 14630469649) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021037) (lf 1117015867454455960) (lf 16712081633))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 116561118134336) (lf 129204361715875) (lf 129204361715875)) (lf 954875284611965060) (lf 15101321433)) (node (node (lf 117108525670547) (lf 3441009) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320592) (lf 100344827939109294114947140) (lf 131407546245291)) (node (node (lf 2214830107) (lf 10201653272) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 121510599237781) (lf 16175177961)) (node (node (lf 1017906985415508131) (lf 100065759117336) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 35738356211759) (lf 122610245001371) (lf 3178761))) (node (node (node (lf 9961593105864873607174) (lf 3408201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 99135754527527676485861384) (lf 1603340847951945764)) (node (node (lf 100615985488019) (lf 3391869) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 7449731147) (lf 68726792478765)) (node (node (lf 12684894365) (lf 14630469639) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 48934106603593) (lf 136904835801273)) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (lf 12819292319) (lf 53332555767885) (lf 3178773)))) (node (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 128654940913716) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4765294659) (lf 9298167940976811344076)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 62129454227529)) (node (node (lf 101715094446217) (lf 12214902838) (lf 101715094446217) (lf 101715094446217)) (lf 31339772715033) (lf 62128917192777) (lf 16175194347)) (node (node (lf 12819095703) (lf 12214255633) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 136904298930389) (lf 2072817))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 105565599039546) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 14967070879)) (node (node (lf 46731190509587) (lf 3457381) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 1089636) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 981901281160872082) (lf 62129856913489)) (node (node (lf 8265006124671624773776) (lf 819217) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 1558297154291458122) (lf 3162371))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 12885721152) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027628456416746422278) (lf 15101272273)) (node (node (lf 117110136316053) (lf 3539313) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476644) (lf 15906480331) (lf 129207851638955)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594024) (lf 8117540287063797563540) (lf 8892402629997261095088)) (node (node (lf 55528894275619) (lf 116558433779736) (lf 55528894275619) (lf 55528894275619)) (lf 12953575611) (lf 990912328639266970) (lf 3195149))) (node (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 123159530176596) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 16040927459)) (node (node (lf 819742003734659206) (lf 3506557) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015777091735) (lf 14027448523) (lf 68727060930605)) (node (node (lf 14832607389) (lf 819207) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 66526963769431) (lf 208915598770268)) (node (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (lf 35738222010417) (lf 68725987057693) (lf 3277079)))) (node (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 97318121824393) (lf 102266795671606) (lf 97318121824393) (lf 97318121824393)) (lf 14161584323) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 128657893703776) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 57731139051561)) (node (node (lf 7969822190145161576596) (lf 12885991488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 132505178595529) (lf 16175194319)) (node (node (lf 1318945) (lf 12885426193) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 2040033))) (node (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 119859250413626) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 53332689952801)) (node (node (lf 46732801155093) (lf 3391851) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 1679437) (lf 1925227)) (node (node (lf 120409073885339) (lf 16643981317) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 1531274456747122756) (lf 13577312605488510992464)) (node (node (lf 2885984291) (lf 16107044881) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697964) (lf 1558297154224209946) (lf 3227907))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (lf 13893165251) (lf 1925347)) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 15906480325) (lf 1062978719843958954)) (node (node (lf 6241361941) (lf 12885426183) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 990910679573102740) (lf 991287)) (node (node (lf 55528894341157) (lf 10201366552) (lf 55528894341157) (lf 55528894341157)) (lf 12953575599) (lf 53332555817037) (lf 3162383))) (node (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 16040927399)) (node (node (lf 84626873552489231146975240) (lf 1089543) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104465954168982) (lf 14966972619) (lf 132507057873069)) (node (node (lf 4228128799) (lf 16107044871) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 66526426882073) (lf 1711436585126035516)) (node (node (lf 12282306727) (lf 131952670539816) (lf 12282306727) (lf 12282306727)) (lf 11806208975238779502624) (lf 139103322218715) (lf 3473689))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fc546856d1545 0x160c2b88a849577 0x29cc2bb8a768b07 0x282255dcabb0b06) (w 0x299a55ec30f062a 0x298a55fc5770af6 0x2afe55f8a850b1a 0x2884560c32b13d5)) (q (w 0x2b161908a209587 0xbaa563c0d70ab5 0x7e43464ac983c2 0x108420e86d89597) (w 0x2b3e3e288f2959b 0x1f840374ad18eee 0x1eec47587e095a7 0x10b256ac00100de))) (q (q (w 0x10ec5334ad7895e 0x2b6e1ca877895b3 0xe841bb4add8de2 0x12cc31a85d095bf) (w 0x1c0c380806495c3 0x1edc47487d48e03 0x2b960008ae380a2 0x2b9e33286670029)) (q (w 0x1f5a3dbc7b70001 0x1f5e02887bd8f7a 0x135c0324ae98fc2 0x2bae36d86e10506) (w 0x192576c3b10e01 0x77c5714aef8c12 0x197c3ad4ae38002 0x2bce3e388b695e3)))) (q (q (q (w 0xdda57ac1470ba5 0x2b416d4af782ee 0x22cc47888dc95f3 0x2bf6121837895f7) (w 0x2bfe26b827900c9 0x20a580c6630029 0x23ec45e4b038556 0x1b0a582c8ed117b)) (q (w 0x1c5c3704b078dd2 0x7e4358868c9613 0x2c3637286c49617 0x20a587c2530dc1) (w 0x2c0a588c7330a0a 0x23a44314b038a0a 0xa2411e4b1390ee 0x2c5e1d98064962b))) (q (q (w 0x1b7a58cc0d10ab1 0x5dc30e84d509c2 0x2c7621d86709637 0x20ca58fc38b05ad) (w 0x1a3a403c807118e 0xcdc18048338d56 0x1f8c46c886a9643 0x21d63e4887490d7)) (q (w 0x6c16d4b23905a 0x1d744944b25803a 0x1f363e68848964f 0x1dea410c8d91041) (w 0x238446748498bc2 0x210a595c8df1653 0xd2c3b84b2d95e6 0x2cc64788884965f))))) (q (q (q (q (w 0x222c599c8ad1089 0x234c4444b3585b6 0x2ce62a18b37916e 0xc0259dc7c91115) (w 0x20fc16d4b3d8666 0x1f2c4234b3f91e2 0x14b42fd85d2908f 0x2d0e19882fe9683)) (q (w 0x23ba56fc3d715bd 0x2d1e46e8b4591e2 0x151a5a4c3390605 0x11142aa4b4b8be2) (w 0x2d3e3e3882a969b 0xbfa5a8c3870ef5 0x7fc4864b53866e 0x2d5e3cf893096ab))) (q (q (w 0x20125acc3ad06ed 0x1bc09a87e111d6 0x201635d8b2e8fc3 0x2d6e46f88e110b1) (w 0x20025aec7c511bd 0x23c44594801915a 0x20fa5b0c86f16bf 0x2d8e42b883f91e2)) (q (w 0x229a5b2c85707f9 0xa9c0414b678f8a 0x2dae41f87fa96d3 0x6c00c810705be) (w 0x7fc59e4b6d803a 0x2dc61c5884896df 0xdda48ec7a11239 0x7fc3454b7387ce)))) (q (q (q (w 0x2dde1ea82fe96eb 0x21025bccacf110d 0xf745a14b7b959e 0x2dfe59c8b1c96fb) (w 0x20a25c0cb7b0ef5 0x1f2c417482991c2 0x2e0e0a3837c905f 0x1dc22b0c5611251)) (q (w 0x145c2374b85866e 0x221447888a4970f 0xb9c10d890c9713 0xff4349837f0426) (w 0xcdc1e381ef0ee2 0x7400c8b531642 0xe543ca89428427 0x2454109891116da))) (q (q (w 0x20ac3fe87c510b2 0x6c08387ff0f8e 0x2472109c91d0032 0x84e109821b835a) (w 0xf9c4a183871231 0xbfc1e383fd0f2a 0x41c3fe87c510b2 0x86c48e80190036)) (q (w 0x2d5c48a82130eda 0x86e31185b88427 0x38449480e50425 0xca45aa42138ac2) (w 0x19222b0cb21123a 0xc7c48e47ff8a2e 0xda22b0c5611222 0x1584109482b8716)))))) (q (q (q (q (q (w 0x24a4072891501c2 0x1bc3e087e88427 0x1f061d082e68ac3 0x1fa600f801b1695) (w 0x7c00c86a1170d 0x24561c38368921b 0x84e1098b27127d 0x223248cc2b9042d)) (q (w 0x2384448488d91f6 0x247659682de9123 0xc02593c6af0ee1 0x7bc3454b4b83fe) (w 0x2d5e59888dc96ab 0x1d9a5b6c71d0d15 0x188c3224b8796ae 0x21ce46988729717))) (q (q (w 0x1a225c6c6ab0d15 0xedc1744b8f88ba 0x182e3058aee9723 0x2bbe536869f13fd) (w 0x2e4e191803b020d 0x2e56491869f126d 0x27ea577caef1551 0x29a25cbc6a50d2e)) (q (w 0x2bbc5cb89f10d32 0x2e6626e844c95df 0xbf25cdc5a11509 0x80c3454b9d8672) (w 0x8ba5d0c721173f 0x14b42e94ba383fe 0x70c17c82ea974b 0xf0402f83be85f3)))) (q (q (q (w 0x1074269844c877f 0x21de47488768783 0x2fc0ee832305b5 0x2ea6596866e974f) (w 0x2b925d5c1dd174e 0x4b4099849f0936 0x8dc11d85b90b6e 0x19b459b853e975b)) (q (w 0x22d25d8c43b175f 0xb62568c66d15a2 0xe543bd4bb3817e 0x23dc59d8540976b) (w 0x2ee63ae89ac976f 0x1eda5ddc6e90eed 0x1d744e247b78f72 0x2efe21d866c977b))) (q (q (w 0x2fc2a04bc18d36 0x2f160ff8b9c9787 0x7fc4cc4bc787ba 0x1d7c4cc4bc9845e) (w 0x2f363ea80509797 0x2f3e190838105ad 0xb625e8c0bf0a85 0x99c2014bd38176)) (q (w 0x1c2c3ab4bd584da 0x15c02a871d0f2e 0x27225ebc0950126 0x2ba40374bd98ef2) (w 0x2f6e0d6840295d3 0x4023ddc8eb0f75 0x19b25eec1a70176 0x26b25efc6e50d2a))))) (q (q (q (q (w 0x2f8e4cc8be18ec2 0x2714358822b03fe 0x744049808f1772 0x2ca659487fc97cb) (w 0xb9c1bf879517b1 0xdfc1734bd9866e 0x2fa63b0899897cf 0x265447781d117b2)) (q (w 0x26444d6866b03ba 0x1aa45eb4bd997ca 0x2b925f6c9c117d7 0x240c04280b3017a) (w 0x1ba43bc4bef928e 0x2f5e5eb89c097e3 0xbaa5f9c33717c5 0x2fde2a18bf5815a))) (q (q (w 0x26f433686e517d9 0x26a42cd89a50d3e 0x2f645f9856b17ee 0x2654459888503a2) (w 0x2f665f2899103ba 0x1bae375843d0cd9 0x2f962ed842f0ab9 0x1dfa5f9c5f30a81)) (q (w 0x114c2354bf78dd2 0x10e433644538862 0x2fee5dc89c497f3 0x1a545eb4bd997b2) (w 0xd045f14bd78d26 0x23c34c89910462 0x7445f686930126 0x8c25fecbb9138a)))) (q (q (q (w 0x2ffe049808f0682 0x30065dc8beb1389 0x40a601c5170e91 0x159c2898bef0652) (w 0xec235846f08a6 0x26b44d4898d0876 0x300c4da85970b4a 0x76c0ea82b90ad6)) (q (w 0x11ae28b873e88a7 0x114c289c6b11321 0x159e37286af134a 0xb9a5f7cbff17c5) (w 0x26641bf8bff866e 0x6b43b083290806 0x169c4da89ad131a 0x114c4ca89a50b42))) (q (q (w 0x2fbc4c881dd0572 0x30044e086e50ace 0x215c3fd81d1137a 0x2f643e188cd10de) (w 0x114e5fe8bb9138a 0x1dfc2b3cacf1169 0x2f663d089a0959f 0x114e5dc89c508a6)) (q (w 0x19ca3bfcb790efd 0x26944d4843b1672 0x2fbe2b585a10b2e 0x1dfe2f8877f0a81) (w 0x19bc5fec69717d9 0x2fc447987c5116a 0x1dfc4d4859b134a 0x27243748bef136a))))))) (q (q (q (q (q (q (w 0x2b422989bd0ad6 0x217a600c37f0f2a 0x1ea44e047cb8f96 0x2ce2602c6e510bf) (w 0x2fea5e0cbc10876 0x12e42ec4c019802 0x27243cb89c0980f 0x26f437486e51813)) (q (w 0x1ffe0d687fe9817 0x151e3398b370a8d 0x1a42606c2050d19 0x2bec3374c0f840a) (w 0x270419686950ece 0x27143cd87971342 0x302c229856b0f2a 0x26841ee841295f7))) (q (q (w 0x1d7c183832d1332 0x22cc3e188dd0ece 0x2f5c04980910cde 0xc1c18d8bc897af) (w 0x19225e4c093011e 0xfdc0378101030a 0x1ee44d087df035a 0x1c4402887d50f42)) (q (w 0x300c39f828f04d2 0x251c48180850a2e 0x26a42cd89a517da 0x1ddc0b085f10bea) (w 0x229446688f317e2 0x22d43e187c50ff6 0x27242b5866f1166 0x26f42298bef136a)))) (q (q (q (w 0x9a63ce89c0830b 0x26a42cd89a50d2e 0x23cc3e288870a82 0x26921fbc56b0eee) (w 0x17c44d4859b17fa 0x114c5f789b507ee 0x27245eb89c5030a 0x15ac6008c0b15f6)) (q (w 0x151a1fbc0ad08a6 0x26d44d285f10876 0x151e2b58bef0b4e 0x15ac2f88bb70eed) (w 0x168c5e089a48f73 0x151c4e287b9136a 0x167c5fd45478ad6 0x1ba42a389a90f73))) (q (q (w 0x1f561bf87888a8f 0x1f1c45b8c050ce5 0x269421d85431112 0x1ee44d48bfb0b4e) (w 0xfdc4c685471392 0x114c4de856b015a 0x1b9442f89c887ef 0x22dc33985478dd2)) (q (w 0x10ec2a188890f8e 0x1f1e1a083008f73 0x167c4c687950309 0x2fac4e089bd0dca) (w 0x114c3dc89a917fa 0x1ee64d289bd0ad6 0x2e8a42fc5350291 0x1a644c888b38682))))) (q (q (q (q (w 0x1d845f589991382 0x22de3498093011e 0x22ce049808f1165 0x1e544e486e90309) (w 0x1ee42d3898d137a 0x1abc4d24185916e 0x22de31186428f73 0x1d0257dc43b0a7d)) (q (w 0x2a40a54bc18572 0x18625ebc07100a6 0x6b432246198f32 0x2fbe15c821497db) (w 0x2ff601d81dd1231 0x14c32687950c3d 0x2d9c46f4c0180ae 0x26b46008bbc91bf))) (q (q (w 0x241c3308b0096cf 0x1f2446a4b019296 0x197c36c47c99806 0x301628b86429803) (w 0x2fc16d4c0b8b02 0x304e2c28bec9823 0x19ba435c86b00dd 0x10bc2ad4c1583ba)) (q (w 0x306606882ec982f 0x305a3e4c7c91155 0x1bc44dc4c1b815a 0x307e5a288a4983b) (w 0x30861ca86450ef6 0xb5a611c0d70249 0x18e2612c8f9108e 0x1d403886050c1e)))) (q (q (q (w 0x23bc3bb4c2796ce 0x1e745de4c298f86 0xe2c3bd4bbd935a 0x176c60e87809857) (w 0x2ef44e08c271392 0x1e844e24c1d86fe 0x308a617cbb9185b 0x26944c6859b069a)) (q (w 0x190c3228517035a 0x308a618c091011e 0x244047834d0b3e 0x264418e82d89867) (w 0x1dc409286bb015a 0x26344d28c358686 0x23c2b585790aea 0x166c61a4c378122))) (q (q (w 0x145c0d689a5131a 0x23c61b86430c8a 0x19344da4c358122 0x1f144528841186a) (w 0x2d4447788f30f86 0x27044d686210bb6 0x2ee44e28b67177a 0x26841ca8be11332)) (q (w 0x1f1661389c9185e 0x2dcc2e2864d0c39 0x26541e287c5133a 0x309c02b805500a6) (w 0x1f165f08999185e 0x3072369c6d304ad 0x3443e182e911de 0x15e461880f1114a)))))) (q (q (q (q (q (w 0x19343c789b516a6 0x1f1419b8c33131a 0x30bc4d08be11332 0x2ef44e08bb9138a) (w 0x252c3108b67135a 0x1ed23e2c5db00e2 0x1d7c4e24b678e3a 0xdf436a84b89773)) (q (w 0x2c0400881470bb2 0x187429687930eb6 0x1d402b80530c3e 0x2fea36ac7870f8a) (w 0x1b5636a8c1d8f3e 0x17240a38b010eb5 0x3c369875a8b93 0xddc2e4814b17ae))) (q (q (w 0x154029879306ea 0x1b543e2807300e2 0x1b4e58286c48b93 0xb6236ac6e50cdd) (w 0x14b43ad4bd79082 0x440a38c06984f 0x1d402b8b01185f 0x2d92618c52d0f8a)) (q (w 0x26343e18313035a 0xf143c08c3311de 0x1bc436b837b06fe 0x2b9c0a389b90bb2) (w 0x241c4e087b51862 0x1f142ed894b00aa 0x14b44da89c91342 0x1f0e02980570c3e)))) (q (q (q (w 0xf1c3e1879d1771 0x17241f3899907ae 0x14c30f852d0eb6 0x1b9c3bb47c380ae) (w 0x2d963cf8bb895cf 0x17241f389990f86 0x1f0c5b2861c8f87 0xf9c4cc805700a6)) (q (w 0x22b445545c98b92 0xcbc5e489908f87 0x191446f87669157 0x1f8c03748df835a) (w 0x3c00985368fc7 0x222c59982d88a6f 0x2cce46e87669117 0x11a25b2cb870a81))) (q (q (w 0x234c4684b878a2e 0x1d743cf89c49773 0x30c62c987669793 0x2d1e5a88b470ecd) (w 0x1d9a61ac1f90d15 0x307430e4c3796ba 0x26f261cc05300ae 0x1b8c37487570e2e)) (q (w 0x301261dc0950126 0x1e5461c4c058aea 0x26341a989909873 0xff41fd81ad0572) (w 0x2eb43624c3d860e 0x30fe5dc885a975b 0x192a61ccc3917f5 0x2941bb4c41835a))))) (q (q (q (q (w 0x311632f89bc9887 0x21c2623c0d105d1 0x23845eb4c4991c2 0xd543b84bd791e6) (w 0x2f661e48bd89897 0x1ff2626c3f10f25 0x238445a4c4f91c2 0x314e2b3866e98a3)) (q (w 0x2684229869716a2 0x17243d089b9133a 0x26f42ed89c10dce 0x187c2cd89a51392) (w 0x14c02b87950ca6 0x314c3bb46538f3a 0x2f2430f4c538d2e 0x15c4d680530a72))) (q (q (w 0xae45ed4bc98f2a 0x22cc1a18991131a 0x215c61e8bd91332 0xe1c3be88ef11e2) (w 0x17243d0899d1342 0x17ec4da8771060e 0x30e42ed8bc91352 0x1e544e489c10dce)) (q (w 0x17263ce89bd0ca6 0x834081856308d9 0x301460180ad0076 0x156c4c685750a2e) (w 0x17ec2968c33136a 0x10ec0ee89a9132a 0x2294336866f085e 0x22d43fe887111a2)))) (q (q (q (w 0x23bc47088d311e2 0x176c3bb88f311ea 0x272434989ad1872 0x15d45d8420d8dca) (w 0x17fc30289b51352 0x27044d286e5041a 0x1aa435789b91322 0x194c2e486930d62)) (q (w 0x26b461c85db137a 0x158e61488cc841b 0x309c30f45c98e7e 0x30e4029863b0ca7) (w 0x1e5402b820d0cbe 0x26a42b78bb08ffb 0x1bc43fe89b50bf6 0x27044d287951392))) (q (q (w 0x1a4c35486af1372 0x1ff661c89ad0bb6 0x12d436c87af0e19 0x21c632f868908c2) (w 0x14fa443c8e1110d 0x10ec45ac77716f2 0x27044dc88ef8de2 0x118c2b788710e2e)) (q (w 0x252c03a80570bb6 0x17ec4d487fd00aa 0x83461c85ff1392 0x116c22645ff935a) (w 0x26942d08493092a 0x241c02b85fb0bfe 0x1ff461c8095011e 0x14c02b86528bff)))))))) (q (q (q (q (q (q (q (w 0x17fc106865f1872 0xae43a4420d8f2a 0x194e1f383048bff 0x3a43f288c70fed) (w 0x8345fd47f780de 0x1e4c1eb87b48ffb 0x8c013855c90e3 0x2a642cd8a649763)) (q (w 0x2f6620e84b89793 0x12e23efc8e90fbd 0x2f6e2e985d50852 0xb62614c9850105) (w 0x160457d4b6b96d6 0x2da601b8b689873 0x221647888850a7d 0x29625d7c581175d))) (q (q (w 0xbfa61eca45070e 0x37262ac3db01da 0x315e17582e702e6 0xef262cc56d0a7d) (w 0xbf262dc06100c6 0x19262ec40d080e 0x95a62fc6150c26 0x14143ab4c61854a)) (q (w 0x3032631c46109f2 0x8141824c0d8cc6 0x1d743af8a2698cb 0x31a63b08a3c98cf) (w 0x1a645e04c6b943e 0x31be0ff82fc98db 0x1c1a433c8e910cd 0x2baa382c70500c6)))) (q (q (q (w 0x1c1e1be837502d2 0x1de4638cb451199 0x1bc463ac74118e7 0x31e63738a7a98ef) (w 0x197263dc25306e9 0x1c3c3c94c7d8a42 0x320613a837498ff 0x1dda641c7611449)) (q (w 0x7241ba4c858bc2 0x3226021811a990f 0x37a645c1c503d5 0x2192646c0a102ce) (w 0xdfc1ba486591d6 0x1443de883a991f 0x178457347bd8576 0x1eee3dd80009923))) (q (q (w 0x31d2639cc730e7d 0x1d845394c9386fe 0x234446988a8992b 0x325e2f08a7491a3) (w 0x1f7264cc6e70ef1 0xb623eec0511142 0x1dea64dc0bb073a 0x95a1cec5f7073a)) (q (w 0x1f7c0374c9d84f2 0x1bf437f80648fbf 0x32860ca8376993f 0x210245fc8f1117d) (w 0x10c092484191c2 0x230e46988c29947 0x1a42652c4b30a11 0x1ca436c4ca78cbe))))) (q (q (q (q (w 0x1b7a654c4b30cbe 0x18c1e24cab8966 0x32be0bb861f195b 0x32c60d6831f07f9) (w 0x95a659c273059d 0xf0265ac1e103ca 0x134c5ec43c1804e 0x32360118c8c97b3)) (q (w 0x79a0f4c02503d1 0x940f541e7804a 0x113e013844e83d7 0x1132224c0270891) (w 0x2440db444d804e 0x7b601281ec836f 0x3da167c093059d 0xdc10440f7806a))) (q (q (w 0x3ce01a80f28413 0x3c207ac03501e9 0xe458140f1806a 0x9861308b149607) (w 0x6e2023c033008d 0xcc02241b98122 0x6d604881b4808b 0xb42169c09305a5)) (q (w 0x24c16542d18126 0xb3604982cc8597 0x37206fc02301bd 0x8c06d40dd8046) (w 0x14a604a852881b7 0x122293c0950a4d 0x9c22540498066 0x118601c84608897)))) (q (q (q (w 0x2e62295c0950a55 0x1ac44594b15804e 0x2e660498cb29167 0x30a645c2751915) (w 0x6402040c38036 0xf600c803c8083 0x2c2a01fc019007d 0x23428c4b0b8cc6)) (q (w 0x10fe00f843e8a33 0x115a220c01f0881 0xc422c44578062 0x7ce01781f288b3) (w 0x3a2017c02f03e1 0x22c15d40e9805a 0x31e00d80c683e3 0x6c2062c01b0189))) (q (q (w 0x2240d741b18112 0xaee04582bc835f 0x2c4215ec65f1611 0x16344864b098072) (w 0x2c463318ba0921b 0x2f725d0c33b18a9 0x14d46174bdd863e 0x315601c8c62985f)) (q (w 0x2c3a629c6f118a5 0x1efc0004b0f8cce 0x1efe3ed80508003 0x1ba028c7d900a1) (w 0x1f9c03747d98fca 0x1f6e3f6809c80df 0x58a04ec7eb0139 0x202c0b147e59012)))))) (q (q (q (q (q (w 0x58e40681628fcf 0x6223f5c8110311 0x204c0c447ed901e 0x70640d81c08313) (w 0x133a138c83704e1 0x21f427a44cf90f6 0x9c6469827089eb 0x1f9a404c8ad1139)) (q (w 0x218440147e7915a 0x202e430884e9007 0x58a3edc8610fb5 0x21840c4416390c2) (w 0x203647d88968313 0x212a3f6c8fb0fd9 0x23c444c480f91e2 0x276470809c9023))) (q (q (w 0x20c2409c8e91039 0x23ac43c481b91d6 0x1f4e46c87d2903b 0x23f8c8d90fe1) (w 0x231c3df400191b2 0x1f6646387d88f7f 0x52037c8a100dd 0x1ec00a4035806a)) (q (w 0x20c647e801480f7 0x52014c0290029 0xdc00a40338066 0xe601c8014806f) (w 0x5203bc0770029 0x252400a407980f2 0x212e4a58014906f 0x52427c9710029)))) (q (q (q (w 0x254c00a486192ba 0x21ee4bc801490f3 0x5243ec94f0029 0x259400a489792ae) (w 0x22764be80149133 0x52450c9850029 0x262400a48ad92ea 0x234e4ad8014918f)) (q (w 0x5246cc9610029 0x25b400a48e192d2 0x564c0801491d3 0x20a004c0090105) (w 0x34041400b8016 0x20e4808082801b 0xf2020c02b0081 0xac01f403d8056))) (q (q (w 0x1060438040807f 0xfa01ec0870079 0x84023403f810e 0x1160108044808f) (w 0x2e62024c0210091 0x9464548eb8532 0x5e00b883091e3 0xca014c8ff0051)) (q (w 0x241441b40338042 0x20de483884a9063 0x213a041c9070105 0x246c430484b925e) (w 0x21864878878909f 0x21f243cc93710f5 0x244c44b487b9216 0x225e491889890fb))))) (q (q (q (q (w 0x228244cc93b1139 0x24cc456489d9282 0x22b64a288c69143 0x2362463c91711a5) (w 0x249c47048d3923e 0x238649588e891b3 0x1dfa00ac93d0029 0x76c337477f8ada)) (q (w 0x23ee2f08a3e91d3 0x23f60d683290805 0x23fe36c82790dc1 0x24061e4831107f5) (w 0x241618e81dd05ad 0x79a483c59b164d 0xbac174892f84fe 0x1924a2c0d11277))) (q (q (w 0x25262e1860711fe 0x1c3426f84e10abd 0x2c7a4a5c6d911fe 0xd0c502494f83ba) (w 0x23fc3864953939a 0xdc34849578db2 0x1840a4495b8072 0x25865bd877892bb)) (q (w 0x25961c586f1129e 0x2a8c546857913c9 0x1a4423e86bc92d3 0x1bc450a447d8d16) (w 0x25124b6cc2b0eee 0x11144ab4945801e 0x17844504445883a 0x15dc47049719096)))) (q (q (q (w 0x16444ec49759142 0x180c4a445778aee 0x14c43ad47c58f8a 0x156c0ba85549293) (w 0x1994333801492f3 0x2a142bf89dc92fb 0x253c50245778aee 0x15e43224981945a)) (q (w 0x1b9c3788aa6930b 0xca418889ce9313 0x27ac18989ca9733 0x23c0244b999732) (w 0x1a643518aaa8093 0x322e330868898c7 0x12324b4c57712d1 0x111c2464cb38886))) (q (q (w 0x32e60cc80f0996f 0x32ee29786650eb5 0x32f63a6874f0db1 0xbaa65fc6670eb5) (w 0x11b2660c0250046 0x2aa2661c5170076 0x26264c48aaf0dd2 0x26e2662c66d10f1)) (q (w 0x6540a443f787ee 0x2a7c2f08a94998f 0x332e0d686469993 0x14aa666c4ff0979) (w 0x66407a452b89f6 0x334634e88de999f 0x952669c6ab0d11 0x20427f86e111fe))))))) (q (q (q (q (q (q (w 0x335e64f86d899ab 0x73a66cc2030d21 0x85a66dc2a50552 0x52a66ec32f0076) (w 0xed41744cdf832a 0x1d7c4634ce181b2 0x121c3ab4ce3913a 0x143c57444818902)) (q (w 0x94c3834ce58a2a 0x27bc34c8a5a99cf 0xf241c383fa99d3 0x13ec281849299d7) (w 0x2a8c2f08a9899db 0x91612286dc99df 0x2a22678c3811209 0x188c5394cf38e4e))) (q (q (w 0x283a67aca7714ea 0x14fa67bca110c46 0x9c267cc5ef087a 0x22f45d64cfb8dda) (w 0x2c4254bad901a 0x26c64d8800d0012 0x2a7454386231525 0x234044864899fb)) (q (w 0x340628b846c99ff 0x2b92681c7f100a1 0x8dc67d4d058266 0xad60ed8383056a) (w 0x28c267dc2b91805 0x14142304d078ec2 0xae418e83fa9a13 0x34362868ae89a17)))) (q (q (q (w 0x343e2b6857514c1 0x343c53b856f14cd 0x34465c4853e9a1f 0x344e557851714d5) (w 0x7ca68ac2b911f9 0x6f610b8215037a 0xfea68bc1d905ad 0x14443214d198572)) (q (w 0x190a68dc5df0a23 0x306c16d4d1d8a16 0x306e5af883f0ce2 0x2f0a20bc41708b1) (w 0x163c32144598b0a 0x1a7c58e4d1f8a2e 0x14462f785109a43 0x1f5a691c43b1555))) (q (q (w 0x1a222f7c5f30bde 0x13fc5ec4d258e2e 0x1f8614887e09a4f 0x11ba694c1dd0ce9) (w 0x2401b4d2b8076 0x6941fe4d2d801a 0x92436d4d2f8702 0x2d8c16c4d318cce)) (q (w 0x3392699c0bf1962 0xac63a0873f0562 0x4d609a8807047d 0x14fa11fc43b0ce9) (w 0xa5410744338866 0x22c10b4295851e 0x222c2a04807810e 0x34ce1c08d329117))))) (q (q (q (q (w 0x10ca69ac1c904a9 0x1f8c0008bcd0bde 0x11ba000c7df15a6 0x10ec57d8b930c82) (w 0x21cc05f85850076 0x21144008b3b1086 0x19062f784588867 0x1a2a5c9c0b90a81)) (q (w 0x84c0814d378cbe 0x192200dc01b0032 0x1f0c32242138a1a 0x2c44e450d91ee) (w 0x34ee04d80c49a73 0x325a69ec00b10c1 0x2c43e4c978be2 0x34fe4ca8009001a))) (q (q (w 0x35061c381ad07f9 0xe343bc826506cd 0xe3611986da84cb 0x1f825e9c38917a5) (w 0xda41b380b90306 0x34044b1418385b2 0x11ba3f0c0310056 0x105e01d846d082e)) (q (w 0x36a680c80f10ad 0x1a426a1c1670142 0x131c3224d45840e 0x1f6440c4d478c92) (w 0x20660ca85d68fb3 0x175a6a4c69513f5 0x4b42dc4d4b9a86 0x353e6318a009a9b)))) (q (q (q (w 0x35326a8c3811961 0x14d43ad4d4d8bc6 0x206640c85d09aa7 0x355620d84750891) (w 0x14a26abccc70bad 0xe046854d5989f2 0x228e40688a29a17 0x2c9a6adc7830ba1)) (q (w 0xc7c6994b278b4e 0x33960468ce49a67 0x35766158c1f0c85 0x15ac3b84d5f8bc2) (w 0x2dee5bd8c2a9ac3 0x2a726b1c51713e1 0x1f640d84d6592ca 0x14b430285588363))) (q (q (w 0x6ac0af86448fb3 0x1454265873e82bf 0x35a63e980509acf 0x14346154d6b8dea) (w 0x35be6a1855c9adb 0x11226b8c8e90fad 0x10026b9c41d09a6 0x1dda6bac329035a)) (q (w 0x1bdc3bc4d77983e 0x105e2c784168def 0x34626bcc6a90ee1 0xc7452e4d7b8702) (w 0x179429f4d7d864a 0x10f43798d288bcb 0x3606466873e9aff 0x9c493860f0abd)))))) (q (q (q (q (q (w 0x31443374d838046 0x23404587469b0b 0x36260ee86d49b0f 0x362e21184fd08c1) (w 0x15626c6c6991b11 0x2eca6c7c52d0bf6 0xacc1fd4bb3863e 0x202e40588f89b23)) (q (w 0x364e476880d0b6d 0x1cfa6cac6f11555 0x1b8c3374d978de2 0x366e21785549b33) (w 0x2a326cec43b1559 0x157a2bec5930afa 0x1a2a6cfc023004e 0x6cc0924da18e2e))) (q (q (w 0x2c00680348367 0x2c5e6708b169b47 0x8b2058c0b105b1 0x2b4a6d2c1ff0682) (w 0x36a62788da7830e 0x36ae33086631131 0x222a6d6c7310f25 0x36a26d7c38b0bce)) (q (w 0xbf26d4c0310fae 0x1bec3bc4db1866e 0x197c6924db38736 0x2b8e0eb8ae29a4b) (w 0x26d400580091141 0x10fe261843e9b6b 0x25a26dbc3e706e9 0x100a6dcc337066a)))) (q (q (q (w 0x22026ddc399034e 0x23326b8c5191ae2 0x36fe6368dbd96be 0x366e3ac8d9b0cd9) (w 0x1d1a6e0c1dd1b09 0xdf26e1c2b90d46 0x2f0a6e2c37704ee 0x177422c4dc78ae6)) (q (w 0xee41dd80649b93 0x373635a84949b97 0x1c2e030805f0e15 0xd346e7c0d705d1) (w 0x374e0ef866e9ba3 0x6da6eac7611255 0x375448b4dd7831e 0x37560c983f0922f))) (q (q (w 0x24da6ecc4ff0bad 0x1aec3b84ddb8de2 0x377e6bb8c049bbb 0x11826f0c7a111a5) (w 0x1e544564de38d5e 0x2f0c5c486449bcb 0x379e2b68bc3835a 0x35662488d590929)) (q (w 0x37a6013802100ba 0x494090818b036d 0x361442c83fa9bd7 0x37b60ee86990572) (w 0x1de2480c2b91201 0x258416c4def91e6 0x37c66e0886092c3 0x1bc456d88f30d62))))) (q (q (q (q (w 0x1ecc3d7891f002a 0x1a4c00380050006 0x37d615c820e9be7 0xb3a6f4c6af1bd1) (w 0x9411682310536 0xb6a6fbc05b0042 0x2172219c1dd0866 0xb241184df990ea)) (q (w 0x37f63ae892a9bf7 0x12526ffc75d1139 0x37f444e4e018a4a 0x22743ae88e09c07) (w 0x17c45d888d89c0b 0x1c00280030bb6 0x381e12886da9763 0x3012704c4b30105))) (q (q (w 0xb0c1564e0b8c46 0xfea706c1fd0587 0x15020acc40102b2 0x2d5e5ab8e0f8bb6) (w 0xdd2697c3cd1a5d 0x36ba708c3d7074e 0x10141764daf817e 0x14b446c440585d6)) (q (w 0x1400185f11762 0x840d94bb1800e 0x165c6c141b38046 0x1c002800311b2) (w 0x1a4c7008b949b07 0x2142709c0270042 0x14b42ae48518f7e 0x8c70bc6051c2b)))) (q (q (q (w 0xd3c0d94e19804e 0x10e426384689c37 0xe6e1cd86f6898f 0x348237bc2090d21) (w 0x14b430e4d2183ba 0x8c02e855b1b3e 0x314a70ec059004e 0x2fc2194e1f83ba)) (q (w 0x388637887808867 0x25c2109c6290425 0x1c00280031762 0x161444549719266) (w 0x2ec61ca80bf0be2 0x3da711c6b10ee1 0x1ae47004e258316 0xdf2700c0270042))) (q (q (w 0x2ed2713c25107d2 0xf2714c857168a 0x9441be403d9ad2 0x38ae3ca83c49ad3) (w 0x345a716c6ad0d15 0x179c2a04d178722 0x38c62f3877a9c5f 0x20a6edcddb0f01)) (q (w 0x171431b86351c4e 0x17602c805d0c3a 0x20e149828b07f5 0x25d42bf8e1b1215) (w 0x1c00280031256 0x2d1442b428b8ad6 0xfec719c7791c37 0xae41ca8c749c6b))))))))) (q (q (q (q (q (q (q (q (w 0x1d363a687929c6f 0x369271cc29d059d 0x840128da58d62 0x1e844a04025922e) (w 0x944874e3b9bfa 0x21f471d891f063a 0xc1c6fe89411982 0x38f60028003000e)) (q (w 0x195470e87ad036d 0x4940908d9f0316 0x16401180210b3e 0x1eb63d68e1c8cab) (w 0x1c00180051c05 0x39063ce893c9c7f 0x23dc3e1864b0a2e 0x376c7204e43835a))) (q (q (w 0x38742cd89231c86 0x24cc3b9839512e2 0x21f448f879f1bca 0x38fc32a887b1982) (w 0x25c60038003000a 0x165c4568df30ee1 0x21f429c89371b06 0x1400180071982)) (q (w 0x8c0108dea9bb7 0x2ec46f2402380b2 0x25c4493891f1c7a 0xc0038cc110fa) (w 0x38847204059800a 0x17c462c888711e6 0x10ec3ca88ad072a 0x8c2d3892b1246)))) (q (q (q (w 0x247c31d80591216 0x21f449b8971124e 0x1400180071982 0x23cc0128df080b3) (w 0x1400186f115ba 0x21824b8c937000e 0x546fb89710d32 0x247c49b87af1be6)) (q (w 0xc0038cc110fa 0x25c602c8933000a 0x24cc4b887ab1159 0x1c002800300b2) (w 0x25c60d6810080b3 0x1400180591bfd 0x1400188e1000e 0xf1c3c94059800e))) (q (q (w 0x37c63cd88ac9bcb 0x23ba660ccc11225 0x19fc3c94e3f8be2 0x16671d80589c83) (w 0x62609883cd0311 0x38ee1c881df05bd 0x245c02c83411c09 0x243c00380050006)) (q (w 0x1c3c0f78d369c87 0x36243a3820f1132 0x1400182b90d32 0x24dc0ee8e3d000e) (w 0x2ec43d488ac9a6f 0x34dc49e85251266 0x9c01084950a16 0x2bcc59f88cd104e))))) (q (q (q (q (w 0x225c35782db1086 0x1c00180050876 0xb5407c820b06ba 0x390c0ee83f300b2) (w 0x1db405f89371c7a 0xb5407c820b06ba 0x8672183f300b2 0x9e21d8b391a41)) (q (w 0x2cd405f80210a85 0x24dc71e8e4303ba 0x20fc5d34021817e 0x218434e876711ba) (w 0x234c19e8339113a 0x1c00280030042 0x24dc02c8e3d122e 0x212c0a28e088043))) (q (q (w 0x94436c84970b7a 0xdd438b865f024e 0x1ba449e889906ee 0xdfc37187750de2) (w 0x1449b894f109e 0xf543378003000e 0x2d7c0ee894f109e 0x1d9c46e8811107e)) (q (w 0x24dc19c88610d3a 0x16448b833d113a 0x38f400380050006 0x1400188d31be2) (w 0x237441f82d7000e 0x218434e81dd0ece 0x234c19e8339113a 0x24dc48b80591c7a)))) (q (q (q (w 0x1dd60018007000a 0x315423c85251c39 0x1a2c10382cb0eae 0x1c1ae86a91a4a) (w 0x197c38b891700b6 0x14963568b7480b7 0x226438b865f00b6 0x1b8c37886e9127a)) (q (w 0x245c00380050006 0x1d9a02dc773126e 0x1a646e04b398d2a 0x25040128861167f) (w 0x1c00280031672 0x2e9e5ae8e3d126e 0x2e542cd8e131c39 0xc01288611b82))) (q (q (w 0x1dcc49b8007000a 0xc5d3893d1c0a 0xfcc02d8007000a 0x2b6a5cac05905aa) (w 0x16402d8b9511e6 0x367a02dc3f305aa 0x6b432285db0eda 0x1646c189330c46)) (q (w 0x23644958e191096 0x2e560018007000a 0x37fa5d3c19101e1 0x22b449588a7172a) (w 0x8446c80f900b6 0x1dd40018007000a 0x225c2cd8de8972b 0x1ea400a869917fa)))))) (q (q (q (q (q (w 0x24dc0128d8310c2 0xc003800511b2 0x22b45ca88291c0a 0x3e471e877500b6) (w 0x1c002802111b2 0xe5c3bc40218006 0xcdc70140258df6 0x16448b80211226)) (q (w 0x8600380050006 0x8448583431c05 0x1c002891700b2 0x1cac70340218006) (w 0x1ea44a040598cbe 0x22b449e860f12ea 0x1400186e90dca 0x15ac6cf8937000e))) (q (q (w 0x242c1a1802280b7 0x15ac48b89330af2 0x25d43d689408047 0x15ac00380050006) (w 0x1e4c3d1805c8df7 0x17638c891707ce 0x246c3bacb7b163d 0x1dcc378893d00ba)) (q (w 0x250202ec5db126e 0x25d449586fb0046 0x1c00280030c1e 0x3872011c56b1b3e) (w 0x367a37dc0230ad6 0x16c44c856b00ba 0x8446c8023115a 0x16e0018005000e)))) (q (q (q (w 0x1ebc44e857b11c1 0x7744878e011246 0x24dc378893d00b6 0x1bec01188ad0ad6) (w 0xc003800511b2 0x384c49e405b8042 0xd044308dc10d32 0x23cc6fe89411bb6)) (q (w 0x22b437d805b0eee 0x23646cf85db0046 0x245c00380050006 0x8e49b80210ad6) (w 0xd0c43d857311c1 0x245c00380050006 0x22b202dc0230042 0xc3b887ab1be6))) (q (q (w 0x17649b8007000a 0x14001856f11c1 0x16c02e457b800e 0x238202dc0210ad6) (w 0x1c00280030ada 0x17402d893280bb 0x238202dc0230042 0x8c02d889d0ae2)) (q (w 0x8400380050006 0x234c145890e8047 0x140018321064a 0x1ecc499405b800e) (w 0xc18f857911a6 0x16c4a08007000a 0x1aec6fb428b9256 0x247c18e890f1c02))))) (q (q (q (q (w 0x17444b89330366 0x242c32a89270af6 0xc1c02d89410516 0x1c00280030046) (w 0x3304011c0210ad6 0x21ec2bf88e080b7 0x16c19b8335113a 0xc01080231226)) (q (w 0xe48b8007000a 0x402002c0bf004d 0xf54637400781ca 0x75457240218672) (w 0x10dc571402383b6 0xe543c04027887a 0xbb41a581e680b7 0x1c9c348405d85d2))) (q (q (w 0xdc01c81b38cbe 0x13a46d3428b8006 0x195613a82548af7 0xb3a37dc1690291) (w 0x134c25b47ad84fa 0x243e2ce811c9217 0x1122489c59d01b5 0x218c220491789be)) (q (w 0x19043e880408883 0x2fc0d68e3b020e 0x19060018aec8083 0x2baa380c0030e01) (w 0xc03248638006 0x246e0018afe80cb 0x315a305c0030c15 0xc64f491f8006)))) (q (q (q (w 0x1c1e00187069247 0x256a493c00318bd 0xc01c492b8006 0xde00180368073) (w 0xd203dc00300f5 0xc03b40358006 0x1f1600187c480ef 0x1e2499c00319ad)) (q (w 0xc67340798006 0x24f60018d2c926f 0x372a4a0c0031b45 0xc58b495b8006) (w 0x25d615b8ae88007 0x1f2c3eac7d507f9 0xcb40d68b3911ce 0x36a571c7fd0b22))) (q (q (w 0x65c0784ae582e6 0x1912575c2fd0602 0x21ea576c1ab0be6 0x2634005800d0012) (w 0x2c5e0538cb895ff 0x2bb45bdcb890a81 0x2e925c4c56d0182 0xe25cac52d1bb2)) (q (w 0x1a2c5fec45b040a 0x315e35587171a4a 0x2ff63458bfd0d11 0x317e00f801d0ce9) (w 0x2c004800d118d 0x1be45fc4c9f9332 0x33060fe868a8df3 0x5dc0324cd78d5a))))))) (q (q (q (q (q (q (w 0x1b945df4ce789c2 0x33362158ccc977f 0x34861be816919bd 0x34961a5834d0089) (w 0x2322696c6b1165d 0xeac03245618ac2 0x34de17388c98752 0x1b0a6c1c01101b9)) (q (w 0xeb41ba4d9f8dca 0x7745d48cf09b47 0x35c2ac4ba98d3e 0x48c04f80f69b4f) (w 0xe544b04dcb824a 0x26741eb83749bb3 0xdfc1ca838b1342 0x1e243cb87089bb7))) (q (q (w 0xdfc02b8ddb1392 0x197c03982570ffa 0x245a6edc0550cc6 0x10842244de98842) (w 0x1cfc6de866c9be3 0x2b9a6f9c5170876 0x51c2eb4df7968a 0x26e43728c449bfb)) (q (w 0x37fe34b8bbe988b 0x1232700c4210899 0x25404784950cf2 0x19e602b85391c02) (w 0x2724701c5f115cd 0x26f43cf89b50f2a 0x19b457988f50cbe 0x19e44d286970876)))) (q (q (q (w 0x22d233cc9b9188a 0x26e432f89bd0a8e 0x17c42c0843b1392 0x37344e489b5134a) (w 0x19e44e087a90f5e 0x15c29c89b91c02 0x24722a3c095011e 0x264434c8d8903ba)) (q (w 0x7ac3428ddb0456 0x34424983071a7e 0x2c043578907137a 0x26e4224865f0cc6) (w 0x1084056879d1382 0x151c4d485550ab2 0x1c402a807500ae 0x254049808f00e6))) (q (q (w 0xfda2a3c20d0eb2 0x157233cc5470cbe 0x24763ac859b1be2 0x22e459d856b17a1) (w 0x19e448e89a90876 0x2c0602b820d0a8e 0x17c45e8c7951391 0x26342d289b50a7e)) (q (w 0x2cec2b5843b1602 0x19e448e89a91172 0x169602b820d0a8e 0x263405f865f0309) (w 0x16944d285a7135a 0x15c33c891d1352 0x1b52106c547041a 0x197c2d2c9bd08a6))))) (q (q (q (q (w 0x2f42106c547041a 0x169457988f517e2 0x26f41fb805d06fe 0x151c02a865f0cc6) (w 0x2652106c20d132a 0x1a1405f822f0696 0x26a4700848f030a 0x169c2cd89ad131a)) (q (w 0x1a644d289910cbe 0x15c10686930d2e 0x151c04a8093011e 0x270432f8bea841b) (w 0x1b9c45a420d841a 0x83610689b88a8f 0xb622d2c6f115a1 0x32c2d74679872a))) (q (q (w 0x8361068bfa8dab 0xdea48ec6e90cdd 0x6841fe4ad1828e 0xbac04f891e9603) (w 0xfe61fc8c0297d7 0x100a5f4c8b317d1 0x12d42e84c458572 0x13a4279873e9b9b)) (q (w 0x381e1c387789bb7 0x1a9401d83291231 0x2bd629a8af49233 0x1d6a16fc0bf05bd) (w 0xacc4ba4e098a66 0x48c04f80de92eb 0x2440478053024a 0x12dc587883680a7)))) (q (q (q (w 0x15c29685310a5e 0x70c0f3409180ea 0xdfc0e882e69c27 0x38663748bf10cde) (w 0x1bc44e086a91875 0x2ec618f8bb09877 0xfa70ec5dd15f5 0x1f5a71dc7d70fa2)) (q (w 0x9bc201416182c2 0x167c6bc426b84d6 0x34ac3358c029c7b 0x20a46248bb9042e) (w 0x145c32488a71152 0xec19481ad0572 0x106c226466b8d3e 0x14bc2244e438926))) (q (q (w 0x2e32722c55f0ab2 0x164459c4b8d8e3a 0xcdc6c48d3e9c8f 0x1f2c6ba83c705fa) (w 0x1d0446788d718a2 0x1c3c39389bd0dca 0x264434582b90d32 0x1e8445986af1342)) (q (w 0x26d4039807100ea 0x8345c689c1183a 0x2f844cc8d8997f6 0xf746374be183de) (w 0xcbc19689911342 0xdfc1744e49860e 0x1f2c08083fd015a 0x6b447288e71002)))))) (q (q (q (q (q (w 0xf744e089a11c8e 0x8bc17e86ad078e 0x23c59e833301c2 0x26942c781ef0126) (w 0x392460e89b517c2 0xf9c6a8899c8127 0x2cf660e89b5078e 0xdfc621cc4301e1)) (q (w 0x1c46a883fd133a 0x30744da81ad01f2 0x77c3384e4b967a 0x19246a3846700a2) (w 0x30744da80851206 0x359c3eb4e4d8d36 0x100c5ea84690576 0x2f3c27984f109d2))) (q (q (w 0x61c1e9806f0702 0x208441c88531c9a 0xbc40f88231026 0x4145ee8e4b0526) (w 0x1f2c59e830501c2 0x2ee443988010f86 0x23944738b5f107e 0x6b461888dd11c6)) (q (w 0x7bc4a380851206 0xbc460e89b50b1e 0x39245f089a50d36 0x1c44c880931a7e) (w 0x2e72017c07500e6 0xbc4d0809387ba 0x3022017c99103de 0x10044ce83870572)))) (q (q (q (w 0xc141e383e707fa 0x20043e5810501c2 0x6b461888e511ce 0x30744da858f03de) (w 0xbc01d8e490d36 0x27220c3cbe1134a 0x310a149c94f0f36 0x10341ee830500e2)) (q (w 0x3e441f8293133a 0xbf41988d3f1c92 0x61c4d081ef07ba 0xbc03a807300e2) (w 0x30744da858f1666 0x2f844d28e490d36 0x272437885fe805f 0x11b46248795119e))) (q (q (w 0x114435489c10a2e 0x7bc10686910d16 0x268460e89b50b1e 0x264401d869f0f42) (w 0x269401789c51166 0x114c722418797c2 0x41c10b89a9015a 0x314462788291bfe)) (q (w 0x145c15c8747119e 0x1c7439389c1137a 0xca401d81870e1e 0x26844c881ad0d3e) (w 0xbc4e287a11166 0x26942c787fd00ae 0x2f8c60e89b517c2 0x61e61d8bd0805f))))) (q (q (q (q (w 0xf1c462816107f9 0x18846ed87930e2a 0x6b415b86490c96 0x30744da80851206) (w 0x1c520b0c7490d7e 0x9a44e242938ac2 0x2f2a134c69b0d2e 0x11b401d899116ea)) (q (w 0x1cfc387868908a2 0x30c44718bb910e6 0x9a42c7820d1156 0x1bc460e89b50a2e) (w 0xf4e5de89c11392 0x1af43af8bc71331 0x1d8c2318bbd07a6 0x30745de87630f6a))) (q (q (w 0x131c0b0870887a7 0x7fc348845115c6 0x21cc106805500ae 0x264432588e70f96) (w 0xf1c3a482b30bfe 0x2ee439f870f0f26 0x192431083d311c6 0xcb461888e50f86)) (q (w 0x145c0d6858f04d2 0x30744da8bbd1382 0xf1c3ea40559796 0x1b944de87270f26) (w 0x192431080550dc6 0x239447387c30f96 0x1ff40d6832d1862 0x270428b82690b1e)))) (q (q (q (w 0xf4c60e89b5177a 0x1543cd89a080ab 0x586616805587a6 0x10e413782971b51) (w 0x35d43a4874702ba 0x41c695846d11fa 0x200443a885b119e 0x8544168b4f1052)) (q (w 0xca401d82b90cd6 0x145c2c780851206 0x21660e89b5035a 0x2644137cbe91359) (w 0x5844d0808507a7 0xbc1348bbd1382 0x1182017c055138a 0x17c42d240558846))) (q (q (w 0xfdc2ae40858876 0x1e6c1f841618aaa 0x7245c68d8912ae 0x18e441b86e10f26) (w 0x2442968531096e 0x1c403a805715e2 0x269460e820d00e6 0x24665d8727005e)) (q (w 0x582134c37f16e5 0x20da0b0c52f0886 0x81410681611292 0x1ff40488be31b12) (w 0x1252048c02f134a 0x1abc4d681851c86 0x58604a808f00ae 0x2fc01789a517f6)))))))) (q (q (q (q (q (q (q (w 0x12520c2c0911352 0x1a2422d85ad089a 0x83404a808f00ae 0x20fc6084057983a) (w 0x27040ee8e4711ba 0x15c35986ab1322 0x269407c8763064e 0x26a460e89b5005e)) (q (w 0x15e0c287270122 0x2444d486991755 0x27143ce89c1030e 0x15c4e283d300ae) (w 0x24ec051875a80af 0x1a2c1028bfd066e 0x9bc5f186af041a 0xbc4d28057132a))) (q (q (w 0x81419b893a811f 0x15c4ca8be31b12 0x23c3938161015a 0x9bc01789a50122) (w 0x1bc43bb402f97f6 0xa3441d82ba80af 0x23e1fe84030fae 0xbf2048c0a50ba5)) (q (w 0x37046f7409583ee 0x94c36d40a3872a 0x6162ce855882c3 0x1e22106c851073d) (w 0x7140f3426f875a 0x272456e89c0851b 0x240215dc7950f3a 0x61c5fd43279c36)))) (q (q (q (w 0xe7e5dc85fe830f 0x169c4d48e3f1349 0x30744da856b0b3e 0xf4e5fd802f131a) (w 0x23cc1fbcb3f1321 0x34fc029805b06a6 0x2634039807100ea 0x1e844d08187005e)) (q (w 0x17c43ce89c107a6 0x272460e89b51352 0x1ee2029cbfb0f2a 0x61c60e89b51806) (w 0x26341a687710d26 0x1e544e483d3005e 0x26843ce89c10572 0x61c2b18bfb0f42))) (q (q (w 0x30744da89a90be2 0x2fec02987951392 0x14c1a687710a26 0x27041e9802f131a) (w 0x2fec3ca89c90f3a 0x1e8415d89a080a7 0x2fec0298c331a7e 0x1cc038802f131a)) (q (w 0xd4c71142bb80ea 0xf4c017898d08a7 0x1e544e4879d1382 0xaec47983f717f6) (w 0x27040298c331a7e 0x26345fd81870f3a 0x1cc0388075005e 0x14e1c58778805f))))) (q (q (q (q (w 0x3092038c4611595 0xd241754073872a 0xe1c480407581ae 0xaee1c58960830f) (w 0xbf21e9c5370eb5 0xca410b43f787ce 0x2cac3b344c78076 0x144e18482d689e3)) (q (w 0xf1c1fd4561872a 0x158e17482fd06fe 0xbf238ac5f118b1 0x26e23afc33107ba) (w 0x2c49e402f805e 0x1f560178b688f73 0x28023fec0cb0155 0xcfc409c9f50eba))) (q (q (w 0x7fc500481f8686 0x34005892a9047 0x310a41bc02f0012 0xf9c1bb83050322) (w 0x21460528ba69077 0x1ac45ba8b090d19 0x20da429c02f03fe 0x3446948ab971e)) (q (w 0x22ce017800b0012 0x36aa462c8ef1445 0x71432a49038cbe 0x24f61508d348cab) (w 0x336221fc419087d 0x2342bd49478cc6 0x26363908cd68af7 0x33724c8c65f18ad)))) (q (q (q (w 0x141c66a46a78d4e 0x14462c08510932b 0x345a4ccc6991afd 0x15d4109499d863a) (w 0x237e19688de8427 0x3342222c4210889 0x7401349a18b22 0x8e00e8022804f)) (q (w 0x212219c69f0865 0xc746f640858d2e 0x26a634b8df2934b 0x186a4d6c08d1ae1) (w 0x374a30bc61700c2 0x164446f461b8dda 0x268619589a091bf 0x1dda219c3230865))) (q (q (w 0x1c6454549b5992e 0x26e637486f11512 0x273a3dcc02f0f71 0x1ee24deca211762) (w 0x10c11742a98552 0x27160cb8b029383 0x272637186d91311 0x2c00680091159)) (q (w 0x2d8c6bd4acb805e 0x5cc1e24ae399e2 0x2fc18f897082e7 0x2cae0fd82fc92e3) (w 0x187a599c5851785 0x17642e8816b09ba 0x13442944b3d8782 0x136c30f44f789ee)))))) (q (q (q (q (q (w 0x13dc2ec85d102d6 0x2da61268374967f 0x2e3e23b847b09c5 0x325c53b85e71521) (w 0xbc0048940974f 0x10ec2c08b86977b 0x2ed452b4b878d2e 0xf246a04bc3942a)) (q (w 0x27345038bcb8626 0x5225e8ca09140a 0x1bc45214bdd814a 0x17c30f4be1948e) (w 0x17440b5814897c7 0x65c1f84be98bb2 0x26064c089ea97f7 0x302652181dd13d9))) (q (q (w 0x12e245bc56d116d 0x18fc3f34c1189aa 0x4cc05b8d4d071e 0x20743dd82610942) (w 0xa246728ad31036 0x10dc0df82630a1e 0x1bac337873f0e82 0x314447b86e90b4a)) (q (w 0x23b44068bb911e6 0x23d44618b0d160e 0x1a2a130c5f11776 0x8cc362438f840e) (w 0x1f9e34b85a48943 0x206e0a18c6500ed 0x1dda40ec56f11dd 0x4fc1bd4c1d96f2)))) (q (q (q (w 0x2f760c88bdc984b 0x3c2616c7330f25 0x4ac3ed4c338022 0x2de3eb87bb016e) (w 0x95a095c6b10d15 0x12da3edc0130962 0x95261dc4fd0846 0x1b743338c438546)) (q (w 0xa9412a4c578db2 0x175a62cc6df0db2 0x18440324c978c06 0x19b2308c02f0c1a) (w 0x66c6504cd1898a 0x33560b58bdc9943 0xc0434689c50d15 0x3469e49c5805e))) (q (q (w 0x169c0224cd7805e 0xbc357848f0916 0x1984331886099b3 0x345e2f88bba99bb) (w 0xbba69ace1b1c0d 0xf0a69ec2830502 0x35c613f8d6782ee 0xbc6e782eb0006)) (q (w 0x232601788c88007 0x1d6426f84e10ab9 0x35fe4ce87d69af7 0xbc31a86371851) (w 0xbc0068d389853 0x362614082ec9a73 0x36ae33186611139 0xa6e9c31f0161))))) (q (q (q (q (w 0x373a001c33501ae 0x78401a4ded82de 0x37be297853105d6 0xbc303860300c9) (w 0x1a2422e87d49be7 0x1a3a71fc71d171a 0x24006800b0072 0x1a3a721c02f0f72)) (q (w 0x1aac38f8e4588ba 0x57426580509c93 0x132e16b82db0ce2 0x1c02320c02f0c81) (w 0xbc4314701805e 0x196017806490c7 0x11a581c02f1605 0xbc0224047805e))) (q (q (w 0x246e017891a808b 0x182a584c02f1611 0xbc491460b805e 0x1c1e01787069247) (w 0x32493c02f124d 0xbc004400d805e 0x2e017800a8013 0x24da499c02f1265)) (q (w 0xbc4a04937805e 0x256e017895a9283 0x349269bc02f1a6d 0xbc6734d25805e) (w 0x339e0658184805f 0xdd2725c3731885 0x64c1d78e4d848e 0x373a727c14b00ca)))) (q (q (q (w 0xc6c52889d90742 0x2942728c307062a 0x7dc3e089f50656 0x27d23e0c3070386) (w 0x35c5288def0656 0xc0417e8aeb07aa 0x14c429788e10f82 0xf5417e47c1860e)) (q (w 0xc844fa8a5103ee 0x23843e08a0f064a 0xf5618385310a5e 0x289c1878e51141d) (w 0x1e9c4b443d587aa 0x1b4c3bc47c18676 0xdf41ca86e70466 0x2a3c545870f19e6))) (q (q (w 0x1e643d187930322 0x29444b48cb901e2 0x37be1f383f70f82 0x36da728c6311b59) (w 0xf9c1268c2d1a42 0x1e4c28186909a43 0x2322729c7590e62 0x283c3088a6318fa)) (q (w 0x27646f782770b26 0x3b45b9837d12d2 0x2ef40cc81910316 0x31941028d211ca6) (w 0x1d9c633856b07ce 0x14c429788e10a5a 0x2a1a1eac3d50ec6 0x34865458c7d8d2a))))))) (q (q (q (q (q (q (w 0x1d64102868b0e3a 0x1a4c298852f11c2 0x1a7454343d587aa 0x23840fc89f51bdf) (w 0x1b4a72ac5310a5e 0x319a72bcbf10dd2 0x65441b43d587aa 0x36345078e5316b2)) (q (w 0x1d643c987971516 0xcfc65c4e598e1e 0xf9c1fb8793060a 0x396c72c89f49cb7) (w 0x2c343878c6707ce 0x22fc5af87971516 0x93411983d511ba 0x23841298a890392))) (q (q (w 0x319a72cc5310a5e 0x2c7288e5b87ce 0x9b45e687df02f2 0x2a2c34a87130cde) (w 0x2d7c4d5896b1252 0x1e8c54486e911ba 0x17b42f58a85093a 0x2eec64286c50d96)) (q (w 0x39645478bf10dd2 0x8cc12682531512 0x14bc470852d1506 0x237445f8b450a62) (w 0x1e8c542426d87aa 0x1ba472ecc851cb3 0x1b6c3718e5c9cbf 0x2a0c3ac8e5f1512)))) (q (q (q (w 0x1de41f58c8e9cbb 0x1c8c39289b90016 0x10bc2af49b99cba 0xd6c33a8599191f) (w 0xbb417481d103c2 0xf5c5288add141e 0x36dc0c9814b02ce 0x176c542837b06ea)) (q (w 0x1de43bb8c8506fe 0x26e454586950de2 0x14bc470852d1506 0x2d145af87630a62) (w 0x26e613683d511ba 0x2ec2af859d13b1 0x6ac2f187e5015a 0xacc5318ce5088e))) (q (q (w 0x1cfc3a08517056e 0x5e43cc870f150a 0x337c0a589270f26 0xebc0938a0f00ca) (w 0xdf46d1837f0762 0x24a42988e5b06ea 0x2d742968a8312d6 0x29441ea88e31772)) (q (w 0x9b44dc8a8f1c22 0x1b6a1eaca8b0d2a 0x1b8c3728a8919e6 0x1d6454583d50fcb) (w 0x26e4547879704da 0xf5624d8ae884db 0xec61d883af00c9 0xe8e1d283a300c9))))) (q (q (q (q (w 0x2a1a1d2c0d905d9 0x2f3c507426d84da 0x27624dcc1d103c2 0xc1c19682eb01ae) (w 0x38461028c6699bf 0xb944808563144d 0x158e15c837f05c2 0x1f2c2b18d990f11)) (q (w 0x74446e88e716be 0x25a46dc8dce8ac7 0x111c35e4d998f32 0xb9417e855f138a) (w 0x15ac6cc895b05c2 0xcac2b1876718ce 0x9b451e87630eb2 0x2a1c3cb8a8b0d2a))) (q (q (w 0x27d40f189270386 0x14c429788e103c2 0x396e3cd8a508ac7 0x1f9433745638ac6) (w 0x29445e7884315e6 0x7142b18a0f0f36 0x14bc470875903a2 0x1a541368a3d0a62)) (q (w 0x158e54387971516 0x93c3c98199106d 0x2a246798e5318ca 0x19bc1b386e5078e) (w 0x210c41e8af30f9a 0xe0434a8759179e 0x25a23f2cc670466 0x2f3e17e881f0f32)))) (q (q (q (w 0x23741b38767078e 0x1d8c41e883f0f9a 0x2c346794e5d98ce 0x207c65c87930e1e) (w 0xd9c1e382fd18ca 0x2afa72fc8bd0f9a 0x276440f8ca30f32 0xf1c1fe819f01fa)) (q (w 0x236c3b3856b179e 0xb640568e5f10aa 0x1f940ee89f51cba 0xe04708876318ce) (w 0x1f9611983210d2a 0x73a46dc6b308c1 0x23843ac8e110fca 0x1e6447e8a848fcb))) (q (q (w 0xcd44fa89d90572 0xf2451382fd0666 0x73c1198367078e 0x14c429788e10eb2) (w 0xa8c31c8792979f 0x964040807d19b6 0x1e2413c87010f32 0xdfc1d282ed0a92)) (q (w 0x14b43ac81cf179e 0x28f4298852f11c2 0x2374473880f0f96 0xbac3cc8db8874b) (w 0x2bac1718d98979f 0xe943b38bcf01ae 0x283c66f8c67040a 0x14c429788e10fca)))))) (q (q (q (q (q (w 0x1a541368a3d0ec6 0x158c54387971516 0x93c00543a59cb6 0x24044dc89f48ac7) (w 0xfb41518a27039e 0x337a3f2c00b0faa 0xcac50789f503c2 0x14c429788e10642)) (q (w 0x1a4c72a8b6c95d7 0x8145c64b6d8eb2 0x2d743b38c67157e 0x1ed44248b6d11e6) (w 0x14b45418759150a 0x1d8c298852f11c2 0x2a3c1368a3d070e 0x2db65288aeb074a))) (q (q (w 0xfbc348845d0fc9 0x157a3f2c2050f1a 0x11d43268cb9021a 0x1d645fe86910f26) (w 0x73a5e7c2fd0a62 0xae411989f51372 0x33cc3738c750d8a 0x319c10283870e1e)) (q (w 0x1f945e78c649373 0x9b451e83870eb2 0x2a2c1d28a8f14a2 0x23841028b6d0f46) (w 0x6c23f2c5310a5e 0xda40bd82b3025a 0x39441e383fd07f6 0x298c2308c3109ca)))) (q (q (q (w 0x1f2c4dc86910fca 0x23b447c88c30f9a 0x26ac4b5875911ea 0x28f41c3852d1506) (w 0x1e8c545863b04da 0x2384633820516da 0x1d9c2b585310a5e 0xe945478a5115d6)) (q (w 0x26e63788a868fcb 0x28f4575c3870ef2 0xe945478a5104da 0x9b65b687a31516) (w 0x23cc4208b5d0fc9 0x1e8c5458c7d04da 0x114246426d96da 0x32143d38a848fcb))) (q (q (w 0x2a3c2968a831372 0x2a2a1d2c26d074a 0xe9613683a50f4a 0x27644fa80d71591) (w 0xc3c18d8319141e 0xc1c298852f11c2 0xc6e3d2826c861f 0xf7410287c105f9)) (q (w 0x1f063b1876718ce 0x283c4ec80d705f1 0x7dc4fa8325065e 0x289c1ee82fd05fe) (w 0x31f43e08307061e 0x23cc5ae831b1516 0x14bc470826d074a 0x3424346426d8a62))))) (q (q (q (q (w 0xae46ba430f8d16 0xe965a288488637 0x359a3e0c3ed1859 0x42c32e82ef04ee) (w 0x23ac11381130222 0x283c4fa81e1039e 0x1e6454683210656 0x2944183879f0f46)) (q (w 0xbac08582268223 0x1ab40f081cf11d6 0xc841958a0f13ea 0x381a5b6ca51060e) (w 0xae44e48c0318e2 0x1e5454589f5151e 0x2db4546879d10a6 0xfdc51e8111150a))) (q (q (w 0x13f417e83dd14a2 0x298c345869309f2 0x117c47080f108ba 0x1f041808bbd0d22) (w 0x2cb44a74111860e 0x344445b48539b1a 0x1dc24a7c5dd0876 0x2db635d859b0682)) (q (w 0x2f3e1a183410089 0x2d8e1fd8b6305ad 0x31f637088ff1279 0x12b40324ca38eb2) (w 0x336e2e985d1027e 0xed61da83b300c9 0xb325bbc33b16ed 0xf9c3c94cdf8536)))) (q (q (w 0x34c0f382ee9a13 0xcd45b9814b00be 0xdf465e82569b33 0xeac1d6814b0f6a) (w 0x13fc6cc83a90742 0x342464586350c62 0xd422f87310cc2 0x81c63782050f72)) (w 0xfdc17f80ed01d6 0x36663b1833507ce 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,254427066361588396300845661517396213053130167845699588),(1,623988580810597178802177482905),(2,30528623955072463600427033),(3,693273021577830176428665282580),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(13,1261056277933662213),(16,106115422937257),(17,2048711556803578913924463196241926),(18,1711436584656052269),(19,2048733840631423137338152290746374),(20,106663500726279),(23,130306960498860),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,188180185631259202587132502020),(31,145140366901257),(32,2084424434117214354401449467701789864547487597385570451460),(34,11275534473),(35,13423018121),(36,13423149193),(40,14610163604140780027908),(41,1711436585125765173),(42,113263322398919),(43,1711436585461653596),(44,129758144192687),(45,14020088505352482988085),(46,9187325324954648723604),(50,13691617436),(55,14942214005766452543494),(56,70126036393821296271892643),(57,14056981969857986076708),(58,959366237774971033),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,11806208974138999431207),(66,4612194980717128228937),(71,3568271690894264748228015965825468779053842436),(72,8191345281055679766675),(73,106115154387110),(74,855785096552456355),(78,1896029738250698771),(81,37782916828106973918961705),(88,11363464596172608577555),(91,4828646273487268707177574572442548048733716484),(97,10182836931263069331474),(98,10182981046451145187346),(99,10182981059645553156114),(109,810733705035423890),(110,954848893111279762),(111,954862087519248530),(116,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,100066162573463),(123,100066162565266),(136,4827773101668989797411006463000633),(149,1121527164266946726),(154,17614096474918247351157474233877225490),(172,11806208975238511067165),(175,106389051217824414873919509),(176,8781713157805590405283),(177,130869614444426742494085140),(185,9298023808193998979221),(193,1925044882429983957060518835195988198909772343714011807750),(194,8117526774615043678356),(195,96718677764131257345040425),(196,1072084487135500449676905406486),(215,10625612834976808796184),(216,1947304454500553425822304321011718),(217,15772205222),(218,864779649745649816),(219,1008911880453079196),(220,1008911880453062808),(222,6004321182858131837627412322263048),(224,1927563732809187363),(243,94569275629730),(244,98967322140834),(245,98967590576290),(246,98967590600869),(248,11215908654132681343016),(249,1324087980348203042),(260,819750800968704162),(262,2515206976177037316018260806860804),(265,12986944724889437282336),(269,12765583798754507153434),(287,107598382910851810100584484),(290,8781713157803979694253),(304,1393950400817067627923708945881330515504578564),(306,14020939695025891532845),(308,102816619380797),(309,11806407135271382786080),(310,117112149319766),(311,1139540462862295221),(312,128452353101016640017219620),(325,129205636710546),(326,94569476980901),(329,33551602555355647738773510),(330,89464606297072073175277604),(340,131405465313438),(344,33615797800456672231659040655817814511996060614660),(346,128452316392185424108691497),(349,4612172439626495467540),(350,132506923385002),(353,71938207566063035659657382),(357,864788446912544936),(358,1080961229026328744),(359,1080969475564880044),(360,1080969475564880040),(361,1080969475564863656),(367,93090424327065744601022489),(380,6752323574330410852500),(391,1044959371787255974),(397,96718234970215894479085593),(403,115154353575221052337217577),(454,1071986469458690091),(455,1071984269831102639),(461,1711436585461260333),(462,1711436584387518493),(463,128452537784660947901095977),(465,112163139592379),(466,1878069770600538172),(472,139101912670395),(474,112163139592373),(479,1135012671898730676),(480,14228742341),(489,124259445407907),(490,145655974592827369775372087065332959723524),(507,102816686727334),(508,7464206541237527701206335371026465),(514,869299743591006356),(523,54504960150233189029299359746003116057),(537,30528955996465790372356121),(543,1459212463790161989),(544,14315123802947623362626),(546,76171182144862936817508547),(548,112163609419970),(549,116561655931074),(550,116561924366530),(551,116561924391109),(553,136903694557337),(555,1468216364308684866),(556,12544222869869589602329),(560,113263121064130),(565,111225344864161882050404425),(574,74962256325243360108675238),(576,72846562344929316084162736),(592,1630397080735154283),(611,732891938021772498227228344345),(613,4416032162577047676284158816876558280372125700),(615,126941195970631135958483012),(632,1661894789933236280),(634,126941269766614630185648198),(635,131956429430987),(646,14056855885013754511392),(648,12986944728738130665545),(649,11363487116369903132708),(652,12396644407632502292552),(658,1085498367248097449),(659,1008921229322191048),(660,1080987069898670284),(661,1080987070838218952),(667,119860996235427),(675,37783101309053563638030404),(688,11363757335096324431908),(689,1058459173606678686),(691,3121509),(699,123155503849561),(701,14462675240287337824262),(702,136345415131161),(705,123153423212629),(722,4612194982366664163396),(740,37783101322573159686963280),(754,12544195846072802320452),(759,118780540864369113610452996),(767,111225344855152482161532969),(773,139103053766828),(776,123709890928812),(779,1135030266232520916),(780,9335047916675678175388),(781,13134563722822712467501),(800,1139541013624758459),(809,102816619479190),(810,102266259726501),(821,2292162378420493914619087646171161),(828,11363757335096391540756),(851,89464975092337560468619289),(873,1715931938416320554),(874,74961665934850261261656211),(885,13134563722822712729677),(891,71939425087204546068152482),(892,13134644787616005333065),(893,851282594758877330),(896,139104127639708),(898,138554573168874),(899,8781708649255744790698),(901,138554371817629),(906,12544348973408069525572),(934,132506789331134),(943,106115154485414),(954,4612100382032457539620),(959,37782916796574081288208404),(982,1080969476370210990),(987,14351864145614343290884),(988,113261375971486),(989,14499438098204019703812),(990,1541621601013594069809542570573828),(991,14794631044877875544068),(992,14899667119),(993,3514721),(994,71939757254721205549359317),(995,1121496923871953046),(996,106691873031597623897301040),(997,3547457),(998,3383611),(1001,3252489),(1002,113262516822174),(1003,14499483139698522718212),(1004,1139531116745236628),(1005,7637866384454172639403),(1006,14942204997467551956996),(1007,14351918195407746891782),(1008,99139296414993015154343943),(1009,14610172612439680614406),(1010,65289669010057028514939032),(1011,4612194980716792586308),(1012,12544348973408136634373),(1013,125731753507048062728749078),(1014,124825059142337090847719446),(1016,3252501),(1019,1582161660512826952449269436645382),(1022,7859258815994681016467),(1023,871543943390403563851205845017),(1024,3514649),(1025,3547417),(1026,1121515067961417897),(1027,10920940896786378424337),(1028,3514715),(1029,3121467),(1030,3383643),(1031,3416379),(1032,3416411),(1033,16644374568),(1036,990912328639266975),(1037,66195846816386091807105174),(1038,37783101282031965806698569),(1039,101717107744808),(1040,3252519),(1041,1116993324109987880),(1044,3449129),(1045,11585118262331840045082),(1047,3547433),(1048,106663500726289),(1049,1085498365570498726),(1051,1071980969953968286),(1053,846779546565132440),(1055,3416373),(1056,3449141),(1059,3547445),(1060,1711436584387829820),(1061,981891382267494490),(1063,873800593164091450),(1064,10403119255),(1065,309519165923807309774526521385),(1071,8080624266071344644251),(1072,873790697559441448),(1073,8781708649255677542556),(1074,3219781),(1075,3187015),(1077,12064521930267762491398),(1080,76171477301776965430919355),(1081,3481929),(1082,3514697),(1083,3187019),(1084,106663500726372),(1085,873787398353469464),(1086,873797294629208116),(1090,1878051628054650948),(1091,3449173),(1093,27808540860932401333182484),(1094,3383639),(1096,3449175),(1099,900826588974825544),(1100,1053948976305422442),(1102,1116999371088609400),(1104,1008912980031717472),(1105,2892123),(1109,8781695138457600770206),(1110,1135013769598091388),(1113,927847088032825408),(1114,4612172457770585071684),(1115,106389051208818866363474000),(1118,3383659),(1119,3416427),(1121,3481963),(1122,4056932568687735245241479412228150),(1123,873798394140835894),(1124,112162871140533),(1128,3023201),(1129,873803891698974784),(1132,954869784503271508),(1133,1049451976231239849),(1135,36573843403010711197589529),(1136,106663500726358),(1140,13134568226422339772457),(1141,131954281685163),(1143,37783101282031965873807433),(1144,12080996517),(1149,8043618154394042474554),(1150,96717644530287597978984473),(1151,1071985919098699949),(1152,96718234826097957422948393),(1153,15234908266),(1154,11363649248705603084329),(1155,136903493492920),(1157,981897982089142466),(1158,12101609110037294817285),(1159,64382716206256697879199880),(1161,65592084932391524614971538),(1162,11585118263981308862490),(1163,130305551278274),(1164,89464679944441726964629529),(1165,130305752391836),(1166,13134644789265474297892),(1167,7822248249101095469202),(1169,132507057873052),(1171,139103053717676),(1173,1071980969148563602),(1175,103915124465826),(1177,8892402629447102578844),(1179,8781708649255744790691),(1181,828761848514101396),(1182,102266125508775),(1184,927837191354376338),(1186,959367887847751827),(1187,130855172694179),(1188,15168348307),(1189,5111761503278835184084015625355412),(1191,250093207744476256303917432905),(1193,9187311813598091051032),(1195,76171182144862937689981130),(1197,139101912670389),(1198,923340188796805266),(1200,4612172440176251281428),(1202,37783101282013821784203305),(1204,136354475475033),(1206,14020336212679246708795),(1208,693275741697948407379888644118),(1210,18776927656597554358921924727409786884),(1212,972894631594852509),(1214,1080993118420090992),(1216,762626076966171254961583095862),(1218,106389051217826615373594649),(1220,131957099831405),(1222,132506319184041),(1224,1085496716302934162),(1226,8670987650768714547362),(1228,107598567364772951683932201),(1230,1387144422915153961),(1232,299612018463099035158772523033),(1234,279807093602160608068915077161),(1236,34156213174253781890277449),(1238,3969679664602973470892420365498727004916383748),(1240,981897980142665818),(1242,14020507397294648033377),(1244,68727060930646),(1246,475423986818751692881856479285),(1248,70125113957525223174881433),(1250,8560307168732727664806),(1252,8855509136350269907053),(1373,136354475966553),(1374,864790092622274615),(1375,123158725075033),(1376,6715371514092491055158),(1377,7084369471803746623542),(1378,7084369445960928378933),(1379,7969952822025031950489),(1380,828761848581218452),(1381,1135020367473262716),(1382,1071986469458452675),(1383,1607853793696514108),(1384,986391685037899923),(1385,14462598659850004201478),(1386,1582191371073917402547305542893572),(1387,68312389428000567644946627),(1388,8265042120479133573189),(1389,1711436585125814325),(1390,14020088508101866037301),(1391,106115422920858),(1392,1058466873409683663),(1393,279804976653797196712353636393),(1394,851279295821291666),(1395,1711436585461702748),(1396,1582216129875072045039775274549252),(1397,14020088508100859404347),(1398,106389051217824416216391709),(1399,131954818482281),(1400,1925330),(1401,3481957),(1402,999920078253678739),(1403,995399983804162202),(1404,1387190602604912676),(1405,12544240884268300673097),(1406,7010609527555657932954),(1407,927837191354384408),(1408,96716463925156082222358553),(1409,131404995747998),(1410,3121515),(1411,13356005719799457685578),(1412,16040648862),(1413,136902486597795),(1414,13355951676603929239594),(1415,1071985917487964323),(1416,132506721837219),(1417,2711877),(1418,121510263562434),(1419,122609707712663),(1420,8117540287063797440659),(1421,623992812530671267157087068330),(1422,13134550210373489336356),(1423,11363757331797856657444),(1424,1121496924677259414),(1425,2695465),(1426,169328549208069),(1427,136902688047257),(1428,3023129),(1429,855785096552505513),(1430,2924853),(1431,1121523865061073065),(1432,3416405),(1433,29319919527918514207105049),(1434,1535758262815981588),(1435,2924885),(1436,13872496541113680330808),(1437,3514709),(1438,76170591776986187913904325),(1439,623994323614149800849548394705),(1440,1013431976647631002),(1441,869299193969549462),(1442,3416445),(1443,309521583664725558137494921272),(1444,7121298996997744017558),(1445,101167352062102),(1446,8117540287063797637315),(1447,3481897),(1448,1711436584052072507),(1449,1121500773102297238),(1450,130857454813223),(1451,1697978561459822612),(1452,1139515171880214682),(1453,3088705),(1454,3449209),(1455,3416421),(1456,2924873),(1457,19647332235249631598346276),(1458,36573843380489414056017940),(1459,1135043461580062912),(1460,855787295844196515),(1461,1265544484398473236),(1462,1121513418693992617),(1463,100617462030486),(1464,14020088499305101877301),(1465,103366643867802),(1466,1071984269831102633),(1467,869297544701878422),(1468,3121493),(1469,1589821251902939156),(1470,106115154485398),(1471,257522056795314169643624857620),(1472,169882935853116),(1473,986392784549527699),(1474,1121523865061089461),(1475,99136086627477145067790406),(1476,240188780772717486579781115933),(1477,106389051208818866430599200),(1478,132506319397030),(1479,71334740848004541286244489),(1480,1139516820946329748),(1481,12544200349672429494291),(1482,990912328840634522),(1483,92366560895049),(1484,819747501359243321),(1485,1121515617716535382),(1486,869299193969451174),(1487,1071984269831037091),(1488,106115154305177),(1489,8560118013149794607240),(1490,999920078253891738),(1491,1008926177526521949),(1492,32644723700696387932299305),(1493,32644834507272614469509145),(1494,562164749229097569010686127702842412154884),(1495,267426484283631322373177286724),(1496,4612122914324849532953),(1497,11363577191111565156377),(1498,1711436584052072501),(1499,1715922041469313044),(1500,3481969),(1501,1711436585059000412),(1502,113261375897751),(1503,107598567391804996419493961),(1504,111225344864161882050142249),(1505,14020390286112150290524),(1506,106115624263849),(1507,12953510057),(1508,8043757814362546061384),(1509,96718677692073663307112473),(1510,14315015698961427202052),(1511,136901614297225),(1512,6490846498365386159343272775655476),(1513,11363460092572981239833),(1514,11806208971939237896224),(1515,1715904447135522836),(1516,128656686538949),(1517,70730351792736862132076698),(1518,102265051635863),(1519,13134626778165701025860),(1520,1080966173539803194),(1521,9298167940976408625325),(1522,959382179283705925),(1523,101167217803325),(1524,67103463608383188885553298),(1525,7822248249101095469207),(1526,106389051217826615440973849),(1527,732894659248564768110910160904),(1528,1711436585059000380),(1529,12544222867670566150164),(1530,101167217803285),(1531,14020088504803331375164),(1532,13134568226422340034633),(1533,7084410014100092207255),(1534,8781695138457600843922),(1535,1121499673590669476),(1536,130857723322570),(1537,111225344855152483302449200),(1538,106389641527148872808980553),(1539,579423041849166354041907200154),(1540,837761893560393765),(1541,106389641527148872808964169),(1542,127556637876387),(1543,1071980969417171107),(1544,1053963822665654466),(1545,106389051217826615239647257),(1546,13134568226422339837993),(1547,972894631594459205),(1548,959370086870974611),(1549,8458299659202765846484612114980900),(1550,187475122028636),(1551,3121505),(1552,309514329740872988888255602720),(1553,65289853400927223680278664),(1554,986391685037899933),(1555,15168397525),(1556,1117015317832646776),(1557,1711436584052023349),(1558,14899724463),(1559,70730351788226115544768659),(1560,13872496536163998695449),(1561,107212988154007),(1562,1071984269830987939),(1563,1896081970556502072),(1564,12544240887017348177993),(1565,119860459299015),(1566,8633941019887496151101),(1567,3023169),(1568,106389051208817216626106393),(1569,860289794953273506),(1570,96718234826097957221507104),(1571,959370087072440467),(1572,3449161),(1573,616564265231515256430517354648),(1574,71939277486232558187692190),(1575,3449113),(1576,3449189),(1577,4612194980716792586276),(1578,72846488539929276753395888),(1579,71939794188730202729169068),(1580,71335294344902343740719266),(1581,923343489412317364),(1582,106115557154982),(1583,1603340847951945733),(1584,1076488965346123938),(1585,136347026006057),(1586,104465886896278),(1587,1491065),(1588,12482723895),(1589,12483739706),(1590,111225344864161881848815657),(1591,104465954169001),(1592,3121521),(1593,37783101322573159686864956),(1594,37783101322573159686701104),(1595,37783101322570960462118960),(1596,8634031058344133632084),(1597,1058450378654703779),(1598,8781708649256550088871),(1599,14899724399),(1600,855787295844180133),(1601,116560447070292),(1602,1711436585126076507),(1603,855787295844130979),(1604,60755311598650549368701076),(1605,130857454584003),(1606,116560313409685),(1607,990910679572709445),(1608,14020088508102268952667),(1609,57126357171776894173773872),(1610,14227767351),(1611,8080633286467893411994),(1612,1711436585461702716),(1613,11363757330148387692569),(1614,1067481766225600674),(1615,927841590474686518),(1616,122608164495519),(1617,8781708641010212880551),(1618,71939757236704607144108230),(1619,130857655910566),(1620,129758144454863),(1621,8707921672962852905130),(1622,9298082356639026282652),(1623,76170591772478738653487284),(1624,96717644530288698296016921),(1625,65289853509024612403929224),(1626,8633891473697612832933),(1627,65289853509026811628535944),(1628,122605748281490),(1629,15772328131),(1630,1085496718450770122),(1631,15772303523),(1632,1071984269831037097),(1633,6652910155882276769684387900235801),(1634,107601556012066007086334020),(1635,1004404981955256466),(1636,8634085152667758051421),(1637,106389051217826614904102937),(1638,1053967122341511371),(1639,122607761555607),(1640,13134568226422340067405),(1641,1085498367248244934),(1642,121508518387863),(1643,7600842277073078861864),(1644,9187415407944057520296),(1645,71032583247640519694049452),(1646,124805845237800),(1647,1080961228892078247),(1648,959372835851509917),(1649,1116999372430917778),(1650,2292152470062705267505270049783812),(1651,8117526774615043678355),(1652,8855301938875063902272),(1653,96718677547955176495046704),(1654,8560293671679284551816),(1655,9150593986731625611357),(1656,11363649248705535975465),(1657,16039886934),(1658,1008926177526276180),(1659,981883681323606068),(1660,12544240887017079742541),(1661,911158025053409143213663985705),(1662,123159932862559),(1663,1585320401457315857),(1664,2629947),(1665,10219838514597906743300),(1666,123875410563966681466545386598760192196612),(1667,131953610063959),(1668,130856783405239),(1669,96718234826099056934559785),(1670,132043018340425329124535490640242781765636),(1671,1008922878186037335),(1672,1589821251902939204),(1673,8855491107651666583633),(1674,96718234970215894344867865),(1675,14020088504803331416149),(1676,96718234826099057001693225),(1677,106389051217826065685258313),(1678,12987449133546267705432),(1679,106389641527148872808865817),(1680,131949516365910),(1681,1116958683990401093),(1682,136901614280841),(1683,128657827389637),(1684,107598382910851808959569961),(1685,812120101089506725772176728089),(1686,136903694655657),(1687,96717644530287048760139807),(1688,1071986469458256035),(1689,29319587364915352709799961),(1690,1445724207110955067),(1691,918837140670292132),(1692,9150512897751291936888),(1693,10182981046451346538517),(1694,1067454278904684692),(1695,927840490963058740),(1696,792319407653467451461401509913),(1697,98966449619093),(1698,1071980969417171119),(1699,12986944728738331992096),(1700,756671265435885608),(1701,66499000698575873895497877),(1702,12765583799854018551837),(1703,1116985074618605673),(1704,96717644530288698228908057),(1705,15168397459),(1706,128106796474565),(1707,552187756521978178479307587730),(1708,594281344819634415148780257416),(1709,9335119976469209170122),(1710,309514329740872988889262284853),(1711,309514329740868485289634914357),(1712,136904768421977),(1713,7379454296350136082472),(1714,554634920701109858978455003177),(1715,9298154414233064259756),(1716,1058450378587496602),(1717,656142376997500772385088995332),(1718,309514329740872988887852949536),(1719,66498779337643690846019736),(1720,9298154414233064259749),(1721,13624737989),(1722,96717644530288697490612249),(1723,194072191795292),(1724,136905372663992),(1725,1067477920552427668),(1726,1116998264529788969),(1727,7971749568271295158981466295238660),(1728,15348200036564627947600),(1729,954870333856481429),(1730,1896074823731028004),(1731,1657386792662138897),(1732,1067456477927940244),(1733,13624737991),(1734,13134590746069744132137),(1735,1013430327178862740),(1736,96718234826099057001693231),(1737,1715923141249425482),(1738,1116961435118608493),(1739,111225787599531549473415248),(1740,842273747780182137),(1741,881481922628994172990792728677),(1742,1134975281523138629),(1743,13355951676603929239626),(1744,1085496718383661222),(1745,1139515171880214698),(1746,1121496923871936648),(1747,8117540287063797440665),(1748,1927017100693637863179502787624964),(1749,136354676752504),(1750,14899863742),(1751,309512516130751096919064748057),(1752,1121500773102297254),(1753,1711436584655953965),(1754,8265069193209423577184),(1755,103366643867818),(1756,1008908033638965337),(1757,96718677547953526690521113),(1758,3023205),(1759,107900798860221651618373673),(1760,15532644956004581548073),(1761,111225640025578958186094633),(1762,104466155413658),(1763,12544200349122673680409),(1764,12544222869319833788441),(1765,65288783480752204265234568),(1766,8670969634721743126723),(1767,959370087072440473),(1768,1121513417821560985),(1769,11363487116369768685587),(1770,7084410014100092207259),(1771,1008928924963709084),(1772,4612172442925030350868),(1773,13577312604388730855503),(1774,1121515067961442473),(1775,309519165960682802767305826377),(1776,1121502970715979840),(1777,1121524414145945794),(1778,15973728319),(1779,240188780772717486579781115929),(1780,130307363242181),(1781,554662426678488025538321612936),(1782,7859141737248313286809),(1783,66527500615721),(1784,124808261599429),(1785,121510733455532),(1786,732894659248564768110910160932),(1787,1878069771674411100),(1788,2695489),(1789,72846340790327503502999688),(1790,8117553796212875288723),(1791,13134590746069744394313),(1792,124808798503109),(1793,14020088508102268952661),(1794,136352462291090),(1795,1711436585125814331),(1796,15168397507),(1797,106389641527147773230243913),(1798,8781519478279179157673),(1799,1531345375247114260),(1801,94569275646117),(1802,990912328840544404),(1803,1139531116543770772),(1804,940942031044051750304210550885),(1805,3121473),(1806,102762421346445566719729737),(1807,37783101282031964866912297),(1808,14020088508101866258492),(1809,136903694680233),(1810,100066363891858),(1811,129205167055002),(1812,1445724206037213237),(1813,9187343343751741669532),(1814,1085498367247982758),(1815,12544348970109601751060),(1816,1711436583985127484),(1817,176480005750844),(1818,37782916652445147639250992),(1819,309519166034519324153791029289),(1820,1080969476504428716),(1821,188188648259570457581031858180),(1822,1121528812662096025),(1823,8892375602899858219166),(1824,128108004360359),(1825,1071984268488851614),(1826,1071984268556181670),(1827,113643491664803269873958937),(1828,132505044328614),(1829,860282098304696475),(1830,855787295844180131),(1831,626463553862685261213461602450),(1832,15101190334),(1833,116012369821862),(1835,4612181473217049231402),(1836,16174022742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476097,get4 s2476097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c0b28659036d 0x3c49d46598242 0x3ac19a830103fe 0x2d6c3b34e118192) (w 0x396e330875a9cab 0xc047088205006e 0x17745b24e5d866a 0x29cc3b18a851576)) (q (w 0x1240914b658eba 0x142432d851d0cae 0x14cc5418b650c62 0x2b406b8e5d0852) (w 0x198439886890d26 0x29445a589f50656 0xbfc1f787d508be 0xc047088205006e))) (q (q (w 0x24ec5be875d066a 0xcd41808b4b040a 0xcd4009893a8caf 0x1cc43998bbc8cb7) (w 0x1a440ff865a9cbb 0x198432b80ed1cba 0x81c1f682fc8cb7 0x8d40e981c09cbf)) (q (w 0x21dc3db87d70946 0x13040d78815102e 0x190c32281310266 0x22942dc8d4d0b6e) (w 0x220c5988b3b101a 0x2aec54185dd0a82 0x18843188635150a 0x25ac4d589290ec6)))) (q (q (q (w 0x1e4c3ae8a7309ca 0x2d9454141af87e6 0xcac3c986310c6a 0x7fc4fa81af14a2) (w 0x35c34981ef05f6 0x196c6458691015a 0x3e420a866108be 0x39743ae8d99147a)) (q (w 0x384419a8e5f1282 0x17520d7c65701da 0x2d94541876716ae 0x2d1a0e0c75d14e6) (w 0x1e6432e8a8f0bb6 0x52453985870382 0x34c06b810f0212 0x4263ae8a3d015a))) (q (q (w 0x2d7c58e81d105d5 0x7062c3876711ba 0x74e539826d0eb5 0x4440848a870382) (w 0x140c27e8a5114c6 0x1a4c1ee845d09f2 0x198c34582fd0d22 0x25040d7807b040a)) (q (w 0x195c0768e5d1cbe 0x1d7419a8d991c22 0x44670c8a868213 0x1e1c3cc85af0ab1) (w 0x1d8c1708111151e 0x2d145af8463013e 0x27641968c3111ba 0x3c40538af11512))))) (q (q (q (q (w 0x3962088c75d0212 0xae40828a8b035a 0xccc4fa86a70076 0x1d8c2be832d01c2) (w 0x29cc58e8a86835f 0x7440d782e90222 0x2d3c46e8b5f013e 0x30c4472880111c6)) (q (w 0x42407889d9065a 0xbdc3c941118eba 0x3c404f811105d6 0x1182088c1091cba) (w 0x1b9454541af89f2 0x7443a981c18cde 0xbdc17d82eb0d1e 0x2bc45448793150e))) (q (q (w 0x25a43b388dd16be 0x1d8c3e08bbd0a3a 0xcb407880a7013e 0x298c72e810913b2) (w 0x2ef2170c75d0222 0x130622e84158f82 0x1d740888a6305c2 0x23cc2c58c3685c3)) (q (w 0x142420a457d94e6 0x44453182e10982 0x1e4a088c75d1cba 0x1a3a170c69105f6) (w 0xbdc17d893b0d66 0x70220ace5d0f26 0xbac34781d10d5a 0x2a1c17b82fb1276)))) (q (q (q (w 0xb8432f87931512 0x298c61888dd16be 0x3c404f800f082a 0x397408489d9065a) (w 0x130423041c18eba 0x4408881c109fa 0x2a1a088c10901e2 0x11745de41c18d36)) (q (w 0x70453187c1082a 0x29441ee879285c3 0x1d7472e82e10222 0x424078809f001e) (w 0x1e9413d82cc8223 0xdfc0cf82ef0826 0x2d143e1877b0c8a 0x17843b388dd11ca))) (q (q (w 0x18d44b48a851506 0x2a3c1978bbd0c62 0xcc45c889f51cbe 0x27643b183dd178a) (w 0x424078809f0eba 0x29ca166c1110c42 0x2a0c46f85dd128a 0x2ef43188635150a)) (q (w 0xb863108e5f18de 0x10bc29e855d14e5 0x2d7c4008bdf0202 0x6b42ed88dd11ca) (w 0x25a454289a11c8e 0x1e5c3cc8a871516 0xcb43b18af11512 0x2bc45ec441593b2)))))) (q (q (q (q (q (w 0x29cc31a85d70aba 0x176c2f085f11506 0x1562260c62111be 0x176c2f38a730c9e) (w 0x15f232bc62f1506 0x1bc421787770aae 0x19345438a8b0b4a 0x2a1432b864f0f46)) (q (w 0x27d420a8a8f0982 0x27c07082e10666 0x188407880a7014a 0xb34528832d0222) (w 0x1e3c084875d13b2 0x397c5de41118222 0x2a2c19981ff1c92 0x298c34e869513ea))) (q (q (w 0x1d740888a870382 0xb3640188f88223 0x79a170cb451909 0x105648f80dd00be) (w 0x130633186610069 0x1e4a2bec3331655 0x9ec16746578e5a 0x215a167c22f045a)) (q (w 0xe961c38d41074a 0x16443518e550635 0x1a9e1c28ce48cb7 0xc141038dad0f71) (w 0x268454347538222 0x2a145288a8f0bc2 0xf341e58ad2902b 0x100c5ea820d0fae)))) (q (q (q (w 0x177c5a787cb041e 0x237c47188e70bc6 0x196c35182b90ece 0x20543b987971516) (w 0x25a45428a83035a 0x26ac4b58a5113ea 0x139431a89d91252 0x7bc3b182070f72)) (q (w 0x2f54672420d8c42 0x1f0c3e5820f0c92 0x239447385e3169e 0x8343a9481591c6) (w 0x2df408482d50eba 0xbfc1998307060a 0x39443dc420d8222 0x444182820d040e))) (q (q (w 0x390c5ca8a72841b 0x1a4c2ed85f1024e 0x203c3b38b5106d2 0x215c5418b5d168a) (w 0xe1c6a083a510b2 0xf1c3c68797151e 0x1d4e196875d147a 0x34004800b11c1)) (q (w 0x196c3a98a8a902f 0x2a141968b6f13ea 0x1d8c4ec8a5112d2 0x4445be81090eba) (w 0x8341f683e7078e 0x250615c8c748ea7 0x133414481a115d1 0xd9c1fd83fd02b6))))) (q (q (q (q (w 0x1f2c5a88e0704ca 0x23744738b45101e 0x1e8c545415b870e 0x2bc425d49a18572) (w 0x32dc13685b10a12 0x29cc2fc851d1966 0x30c42b5858b14c6 0x18c4398863b0ece)) (q (w 0x70461844bb9bde 0x227c25d845d14c6 0xda426681550f7e 0x203c5a88e0704ca) (w 0x26841fd8857168a 0x1e64547838702b6 0xcb4272804513ea 0x294451e881716de))) (q (q (w 0x276449489ab12d6 0xf1c1f383ed0ea6 0x1d740888b7d041a 0xccc63741118212) (w 0x4441f7879282ab 0x22fc250837482b7 0xdfc1c388cd147a 0x1b9c15c8c750e82)) (q (w 0x1c746798a8b0d46 0xdda0e0c75d0e1e 0x2d443bd8a3d06fe 0x178432288a5168a) (w 0x25a45428a83035a 0x18840ca86330c6e 0x27643b181c102b6 0xfbc0aa89f50212)))) (q (q (q (w 0xb9a0adc75d0222 0x104c3d28cdf04f6 0x2a0c25a8c588383 0x326442486e31512) (w 0x1d9c46e8b450ef2 0x1a8c3d38969150a 0x27d419787631516 0xe843d2875d13b2)) (q (w 0xd40e0837f0766 0x62c17e84c1040a 0x29445a1833101de 0x1d740aa810902b6) (w 0x33920adc11107de 0x1d04080826b017a 0x2ee440087cb1b86 0x238c47288e70796))) (q (q (w 0x1d9c0d6865b14e6 0xae44b48a8504da 0x1c3c51e875b0d46 0x2d642608a8b0f32) (w 0x64407787970f26 0x5e43b180e10332 0x27d4197896b1252 0x29444ec83ef02aa)) (q (w 0x124c531418b8f36 0x2ee46e1850b0a2e 0x1d9c13688e30b5a 0x1a8c4b48a850eb6) (w 0x1c3c34186870cfe 0x1e5c3c98a8b0f32 0x7064ec832f0ec6 0x237c3b383cb1029))))))) (q (q (q (q (q (q (w 0xcbc35182b90cb6 0x1e5c545420d835a 0x2a145418a3d041a 0x18cc31b8b5912d2) (w 0x7bc0e08621032a 0x1e6c528818b060a 0x1144fa815b151e 0x2764494896b02aa)) (q (w 0x5e4084875d0ec6 0x1e4a084c11107de 0x1c845de41118e3a 0x2ef4180415b8e3e) (w 0xf6c3ea833107b2 0x7062178bde8317 0x83619f80490239 0x38b2132c39507f9))) (q (q (w 0x3b4181426b8e3a 0x1cf41fd432f87de 0x21cc3e5866d08d2 0x238c473843b16be) (w 0x1a4c3b38a8711ba 0x1a443458a8b08a2 0xe862c3875d04d6 0x2fc45458797151d)) (q (w 0x23745af8b45177e 0x2a24543869b0ece 0xe0439883a10cbe 0xf9c1f68a3d102e) (w 0x29442c381ff078e 0x1e4a1d0c75d178e 0x1a3c23083b38a06 0x2dcc51e44698d5a)))) (q (q (q (w 0x20fc16c837f0702 0x2a2c350876711ba 0x4405284690943 0x207c4ec80f1017e) (w 0xe8418282fd1cba 0x29442c381ff0416 0xe863ae8a63178e 0x130405f826b0941)) (q (w 0x64407680ef13b2 0x29441d083ef060a 0x1d745318587178e 0x1cc472243a183fe) (w 0xfbc077830488d3 0x1e5c59c8a8a8943 0x2ec44008a8f11ca 0x376225dc58b12e2))) (q (q (w 0x2a2c54785878dce 0x12ec54287a30f32 0x294407089d9017e 0x397c5ce8305103e) (w 0x2a1c250881707da 0x198c32f88e11512 0x82c347868b08b6 0xe8435984690eba)) (q (w 0x12ec54345f983fe 0x2a3c3ae8799150a 0x2fc5ce8a510b0e 0x33cc07080ed13b2) (w 0x205c1f7871d1516 0x1acc23485f90e66 0xc143ae83a103fe 0x17e4399881707de))))) (q (q (q (q (w 0x7fc1d086b308d2 0x24c52843a18eba 0x1d741d0832103fe 0xe86084875d141e) (w 0x12ee084875d141d 0x9b42c3c6630eb5 0x17e61d0875d14e6 0x74e1d0875d03a5)) (q (w 0x1d9c336856b182d 0x23a32dc75d04da 0x1e8c54281ad1a8e 0x196c3b286951516) (w 0x1f2c05d82d703be 0x31444208b5d0f86 0x23cc47b88f912c2 0x24a41ca8bf10dd2))) (q (q (w 0x23e190875d1356 0x176c5af81c10ab9 0x1a5459c88df11ba 0x1e5c4b48a851516) (w 0x18840478a8f0f32 0x27c72e89d90f26 0x9b43b1830501d6 0x23e25083210eba)) (q (w 0x8a411386b3008d 0xabc05582f701d6 0xfec0e880ad024e 0x1f2c16b82d906d2) (w 0x2374473883f101e 0xe041e3832104da 0x2a1c04783e7147a 0x2a242fc866111c2)))) (q (q (q (w 0x82c53981d30cbe 0x1d740ff809314a2 0x11a205dc4bb0742 0x3ac5a541c18d66) (w 0x1d9c2c989d9067e 0x2ec0e08a630d36 0x128404783ed102e 0x198454488e1150e)) (q (w 0x294419081d30cbe 0x7fc10585f90126 0x1d741d084bb14e6 0x2ee19f832e811f) (w 0x43e2ae810f0aa9 0x36a0e9c1fb0605 0x32190c55b12f2 0xc121d0c3ed07de))) (q (q (w 0x49c5b944bb83f6 0x17e640583688b27 0x2a9232dc38b00a6 0x1c864f38ab71986) (w 0x2594543473d9406 0x1d960ee8a868ea7 0x95a40ac23306f9 0x6541be8ca104ee)) (q (w 0x36343728dbe9093 0x283c5288a87113f 0x1c3c04789f50212 0x237e3ae8a8b19e6) (w 0x2ee41ce839b0561 0xe6e46e88e3168a 0xe6c3b38ba10aed 0x237c3cd8a8f0dce)))))) (q (q (q (q (q (w 0x25ac4d58929150a 0x1a8c0848a0f064a 0x33cc387808f13ea 0x1ccc398881702f2) (w 0x38da1cdc75d1516 0x2a3c528839d8dce 0x33cc1cd87990f4e 0x1a8c0848a0f0e1e)) (q (w 0x1d7404789f51516 0xfbc31987928737 0x28f43a98a8e91bf 0x6c23a9cd090f32) (w 0x13ac0ab80fd02fe 0x1d9c2ff83fb0806 0x23e45ae8bb90f96 0x38dc4b088f311ea))) (q (q (w 0xe5415c89b915b6 0x1e643d38a8f14a2 0x1d4c3188817050e 0x25ac4d5863b11be) (w 0x1a8c0848a0f064a 0x1d7404789f51516 0xcec72f40fd8736 0x51c078417f8aee)) (q (w 0xfdc5b983050676 0x14c3bc8a3d06fe 0x5fc3b388dd168a 0x81c1f686390f6a) (w 0xc943b1808100fa 0x2a2c3518109141e 0x3f43ae808f13ea 0x18d440b417f8ee6)))) (q (q (q (w 0x28f41bf8a831942 0x1d4e0298779190a 0x3144473cc15150d 0x2a2c3518109141e) (w 0x26863ae808f13ea 0xac424c82950fbd 0x1fbc3f981310f7e 0x26c5b980c5147a)) (q (w 0x16dc2dc825f024e 0x156454185db124e 0x25ac4d589290fb2 0x160c4d088cf1136) (w 0x2b44178a850b22 0xb5c1bf82db02ba 0x1a8c33788bb108e 0x2a1c0ee83251516))) (q (q (w 0x3f43b18abb04da 0x283c04789f50ad6 0x1d4a062c75d0212 0x2a140848a0f02fe) (w 0x2684479875d01fa 0x23745af88e682ff 0x5fc54780c50ece 0x1a8c0848a0f064a)) (q (w 0x1d7404789f51516 0x1fc469d40c58c42 0x1d9c723853b02ba 0xb5c26585b70b7e) (w 0x2044471867105b6 0x209c5a78b5f107e 0x1a8c19289ab1252 0x77431080fd150a))))) (q (q (q (q (w 0x424507808f13ea 0x1b8c36c84970dea 0x1b94544865f0736 0x1d740628a8b150e) (w 0x83c0f7830482bb 0x1e6c52882b902ba 0xfbc31b81991506 0x27d40ee86a3064a)) (q (w 0x2a3c0848a0f011e 0x3145458a870de2 0x3ac1ae415d8eba 0x1e418282fd02ff) (w 0x81c1f6879b049e 0x57431c8817096a 0x197c36d86d909fe 0x1bc43728a8f1512))) (q (q (w 0x1d8c06286e3150e 0x1d74545808f0212 0x2d8a062c0fd0736 0x29441c082b90eca) (w 0x34241e383dd147a 0x2a2c1cd80c50f26 0x27d40848a0f064a 0x155a062c75d011e)) (q (w 0x176c4c8826d0196 0x15ac55f85771576 0x19c43b3877b085e 0x2bcc46e88f31512) (w 0x210c41f88410dd2 0x1a740ee89050146 0xe543d183250ec6 0x23c4fa8797151e)))) (q (q (q (w 0x283c06287a514a2 0x1d74543875d0212 0x198c33088c6811f 0x3f61e0848e818b) (w 0x319a084c2a70411 0xcac68c408f811e 0x9b60968d0482bb 0x300a14ac65f0db5)) (q (w 0xf2158c58d09e2 0xbba01ec1ab035a 0xae415842db83ca 0x1e4a158c6a10656) (w 0x2f642eb43258e4e 0x37321cdc52d172a 0x29407b44998a66 0x6441be44cb8322))) (q (q (w 0x232461244f1832e 0x15de29685868a77 0x11d428445838782 0x14b4226844b09b2) (w 0x4c3c685830ba2 0x23c50d45838c6a 0x16463b08a8c8b1b 0x1a8e04786719466)) (q (w 0x112a3a9c08f1571 0x1e223b2c0130aee 0x17c42a347f18762 0x26463e588ba91cf) (w 0x2a14539858513b1 0x15b42b989dc9343 0x275c2bc8a769373 0x112a4d0c9a11372)))))))) (q (q (q (q (q (q (q (w 0x2f7c54449b98d5e 0x2c765468a871516 0x277a59cc5f11539 0x239c5514b479762) (w 0x239e55a8ab114fe 0x1a8a5abc6ab0895 0x18d42ea4b6387ce 0x2ce659c8a7896cb)) (q (w 0x278a5c8c3dd0f69 0x296c50c8aa11a66 0x5b406f4b95948e 0x156206fc1210246) (w 0x15d45514b9d890e 0x2afe55f8a6f151a 0x2a5d0c1670291 0x17525dfc3ef07da))) (q (q (w 0x112a5eac19b0326 0x1f2c18d4bdf8026 0x2c1558946982f 0x2f7c23a83c117aa) (w 0xa8c36d45838b06 0x1b9455b4bdf8556 0xfac0054c259566 0x9340e74c3187d2)) (q (w 0x26246128aac986f 0x328615c8a56984b 0x32ce0cd81931749 0x32de51887611515) (w 0x330e52b83951429 0x112a2c1c5770b05 0xf0a66fc4750836 0x280a1e1c06100c6)))) (q (q (q (w 0x292c50e8a5f19e2 0x34664c487789a0b 0x34ee299853500f1 0x2940788ba10249) (w 0x239e4738ab89a8f 0x23d47034d999576 0x36fe35786a29b5b 0x2e826e1c4210d21)) (q (w 0x1e3c2e84ba18142 0x37361e085831a76 0x11326ecc3311275 0x2576006800912ba) (w 0x37be299853500f5 0x1752708c6350ba2 0x2f54708895d0f1e 0x38b62c18dcd0782))) (q (q (w 0x297255ecabd1589 0x2af655e8a330612 0x327c562c761102d 0x2f541f38e459c22) (w 0x23c69c4e478782 0x2a1272cc0091cab 0x10843ad4e618b02 0x1bda732c5331cc7)) (q (w 0x160c7234e678d62 0xa126e6cdcd1c5a 0x2e742244e2d83d2 0x14b42e884d3083a) (w 0x37341cd81931742 0x39a64c4865a9c8f 0x391a735c3951349 0x196c50d4e478f1e))))) (q (q (q (q (w 0x1d4c4c4808f1492 0x39be20d84609cdb 0x39a450d4e7188ea 0x39ce5248ab91cd3) (w 0x2ad450d86e500a5 0x2aac5248ab11572 0x2d865b08d2a9ceb 0x1ea73bcc09140d)) (q (w 0x391273ccbd9083a 0x39e465983e707d2 0x391c2c1839b028e 0x2041f84dcd9b9a) (w 0x47417b81249c8b 0x239e04788e685ef 0x29c2723c38106d1 0x6c484473d8e7a))) (q (q (w 0xefc14280648037 0x2922484c0d1019e 0x39a45244e7b86d2 0x37f629a8dfc9cd3) (w 0x39e657a8e790ba1 0x39f6155824518ad 0x11343ac806318b1 0xf044ae800d0bae)) (q (w 0x38040318c569cff 0x37bc2e889950a0e 0xf045ea8e7d1cfe 0x373432f8bde98af) (w 0x35cc5d08b9c97bf 0x2e7629685d10ba6 0x3400480390365 0x32cc2968ae10faa)))) (q (q (q (w 0x2f7c2c18dcd18ae 0x1dc29a85d297bf 0x2d6c0ae4c578326 0x1d641b986de82bb) (w 0x1e25adc5d10baa 0x175a155c2ab159a 0x1b6436e875906e6 0x1ec3578e549cff)) (q (w 0x39fc283800d0896 0x2f546fe8b5b0556 0x2f7c6e685830782 0x2bd424c828a8557) (w 0xa2e2c18dcd17be 0x39c42c1c7d50365 0x32cc1458dcd0c6a 0x2324176428b8556))) (q (q (w 0x5ac0c981488557 0x18d43ea869096b7 0x14cc2ec819b0f22 0x2c54700801116b6) (w 0xa2c26e83c119be 0x2ae42d28ab497bf 0x1aac3da4cb39556 0x18142fd83df0d5e)) (q (w 0x17626e6c28b17be 0x395603f819317b2 0x2e425adcb5b0bb1 0x1a8a73fc3f10d56) (w 0x37343578e7f07ba 0x18142fd84dd0892 0x2f7c2968e550516 0x4420e8b5a9b9b)))))) (q (q (q (q (q (w 0x2f7c296828b1b9a 0x37361f686a297bf 0x373473fc08f1851 0x3a0e35784489d03) (w 0x39c43ea8e811b86 0x2f7c0cd87910c6a 0x2d6a3c8c28b09ba 0x14b46b984490022)) (q (w 0x32ce0478cb297bf 0x1d6a6e1c3b505d1 0x113a740c6af1be2 0x295a5efc4dd17be) (w 0x2f7a742ca4316a2 0x2d6a743c28b0d56 0xf0458a80110a66 0x542d288789d13))) (q (q (w 0x34c4745cacb0012 0x2efc7454ca5994a 0xfbc1f68ca50e5a 0x2822652c5db0d26) (w 0x36fa698c38b070e 0x3a1c6f98605194a 0x120c26e8d55085e 0x1e445ef8e890886)) (q (w 0x199c65544838516 0x325efc2490016 0x2c547008013132a 0x18d4745499589ba) (w 0x1aac302819b0bb6 0x137421786930892 0x66c4ca8df317be 0xa2c24185c31cfa)))) (q (q (q (w 0x141c00649958f22 0x170c73e8995159a 0xa2c3c884830336 0x1e4619a82ea8907) (w 0x2ad450d839d14b9 0x15c44ec439d9402 0x2b9c52245718b16 0x265619982ea8b17)) (q (w 0x2b360ba817705d9 0x2f7e50c8ae7142d 0x18040324ca59856 0x4425a8b5a8c03) (w 0x30ac50d4b5b8a66 0x1b9c5184cab9492 0x2d8c2414dbf945e 0x2d8e3b08a348907))) (q (q (w 0x66c72a4e01951e 0x10bc3498cb29cab 0xa741424e7d8bb6 0x3a0c2414e878546) (w 0x113a145c28b09ba 0xa9c348444f8d5e 0xa2e732828a8907 0x30f25e8cbd11425)) (q (w 0x3a0e742877b1776 0xab4744c2070d45 0x3c0048e8b84b6 0x1d5431b86350292) (w 0x1e4c0308063192e 0x1c746b984490896 0x2f62746c28b0d56 0x2e762e88b9d00fe))))) (q (q (q (q (w 0x2c52747c0090291 0x77450e4e918c0a 0x3a342968b569d27 0x112426e85d096af) (w 0x1ba45d44e8d9ae6 0x280455c8a5d1436 0x29245558ab114de 0x251471281209d2b)) (q (w 0x81c1824e25824a 0x17445ce83c09d2f 0x1d6c33d83049d33 0x3a760ca8ba09d37) (w 0x2c5a74fc39b0fb2 0x3a8618282fd066a 0x3002751cba105d9 0x175a752cd730e2e))) (q (q (w 0xd274ec5d11d3a 0x5fe18282fd02fe 0x2d5e5ab86ab1d49 0x3a9633382490dbd) (w 0xd92753c38b06d5 0x2aec4734365901e 0x1744754c62f11cf 0x3aae2178b150782)) (q (w 0xe6c2ac86371741 0x176c6594ead973a 0x10bc3498eab1d5a 0x32ce5ab86bd090e) (w 0x112a755c50117b1 0x96c1614eaf8d66 0x7f403189470f6a 0x118473f84490e66)))) (q (q (q (w 0x3ab43178635090e 0x1122161ceaf173a 0xb0e16184dd0d66 0x32ca5cec1e505cd) (w 0xb0e5ab828b0586 0x32ce3c98eab0ba1 0x3abe39981fd0d21 0x1dc758cc650d45)) (q (w 0x3aa42ea8bdd0292 0xf0403085350a5a 0xb0c2968b15089a 0xb0e5ab828b085e) (w 0x1b7c40c856318b1 0x2c5422683c100c6 0xc922b1c65f1952 0x20da62cc2c30516))) (q (q (w 0x1e2c0d986db0542 0x3aa632f8ca90c6e 0x2d5c35e847518b2 0x3aa41924c598586) (w 0x1cac0ca8e8e9d53 0x3a3436c8c9700c2 0x197c2b18d730892 0x28622b1c6b31952)) (q (w 0x6da759ca471856 0xd3e4878121069e 0x3166161856318b1 0x1b62122c72f0489) (w 0x1d6429683c10e4e 0x3a2a161c2c318b2 0x1e6c39982d3128e 0x112c4ae80630d66))))))) (q (q (q (q (q (q (w 0xbaa169ce71089a 0x96c1a482ad0446 0x1d940fe806318b6 0x1e2c74784490d7a) (w 0x1e6c0b484870b5e 0x3a7416987890fb2 0xa2c31a8bd90bae 0xb0c7488e9916ae)) (q (w 0xb0c7488e990c5e 0x1af423a8ea88447 0x88c5ab828b0ac6 0xb4e1e48a4e8447) (w 0xd223ac7611465 0xa2c7544563813e 0x1fc5ec84ad1aaa 0xb0c74882231032))) (q (q (w 0x20dc4a3892a8447 0x1d6431a878b0ecb 0x1840a485d519be 0xf047488535089a) (w 0x257616182230a5a 0x3ac25abcca113f5 0xa2c31b85d50322 0x14b44ae80770782)) (q (w 0xb0c74882230a6a 0xb0e1698a248447 0xb4e52d83c91461 0x257654285f114e5) (w 0xc1262cccff1365 0xe5451b4ca18402 0x29cc2bf89d69aab 0x15cc4f245718ae2)))) (q (q (q (w 0x15c62b88a8d14fe 0x275c4f98d15149d 0x1e4c75585d48aff 0x175c31a8bd89d17) (w 0xccc1734e998ba6 0x29042f88a3a9d63 0x29401a4eb59496 0x3ae637387409d6f)) (q (w 0x3aee3dc8bbd0605 0xc1275ec5991b4d 0x296a086c2fd021a 0x30f43738a4716a2) (w 0x2ef275fc77b0eee 0x35545034ec181da 0x2ed451b4d559a62 0x3b0e3bd8d31140e))) (q (q (w 0xbb4173834d01b9 0x2adc2f88aa09d8b 0x25764ae8a8e9d8f 0x343c5318e6114e5) (w 0x1d6c0e3893a9a1f 0x19b2730c33705d6 0x1da42ac4ec98ace 0x112c26e852d1d3a)) (q (w 0x88c3578d730892 0x2f6403f8ba08447 0x3b2e2968e9d0736 0x28c44f58d0b1441) (w 0x3b3e10382fc9d9b 0x3b462968e9d0ab1 0xae43738c9306e9 0x22cc44c801504ae))))) (q (q (q (q (w 0x1c3c0058cd71596 0xc943c98c2d028a 0x37f43178e510baa 0x394631b800a9927) (w 0x394261bcc370015 0xdc41268e8b16ca 0x324e3d38c929ca3 0xf04349844d00c6)) (q (w 0x1aac111826f0516 0x239a769c44b0d66 0x337c145842f1d52 0x1aac111826f1da6) (w 0x18dc7454ed38896 0x17c453d4e8b828a 0x112c3578ed29dab 0x161c7024ed3962a))) (q (q (w 0x3b4c296855901a2 0xd474d8ce29daf 0x121c6b98dfd0aee 0x3b4c296828b1dae) (w 0x3a6e3cf85778446 0x145c2c78b611989 0x22b4450887b0de2 0x54430889710f2)) (q (w 0x1abc35486b10b0e 0x1a4c2ac8da701a2 0x14b42bb826f085e 0x9be74d82231da6) (w 0x18c0e386b103cd 0x1dbc22482eb0eb6 0x15dc13784870aa2 0xaaa137ced30a5a)))) (q (q (q (w 0x37cc2bbc8c91902 0x3b4c13784dd0aa6 0xdf2137c2230516 0x31144fe476f84a6) (w 0x32625b0caaf14b2 0x17347204c45872a 0x1d64728837d039e 0x32067298c368b9b)) (q (w 0x1d6474585cd190e 0x39067638a7c8b9b 0x1a4c7548c9311cd 0xf04111828b085e) (w 0x112c35986ab19be 0x324e296844d00c6 0x2264469870f113d 0x21e4495801510c2))) (q (q (w 0xa2c75485cd10fa 0xf0429a87590446 0x1acc0f686ab19be 0x1134031826f0896) (w 0x324c3c483a70a5a 0x3a4c50143a78446 0x1b9c3698c988b9b 0x14b44dc83a68da7)) (q (w 0x30dc33f8764874f 0x324e31a8e050cc6 0x198c61b82030015 0x17440f68c92986f) (w 0x18c3598dfd1032 0x113422583c119be 0xf061d3822304de 0x198c00587330ec9)))))) (q (q (q (q (q (w 0x32cc31a8e711c0a 0x140c28386908897 0x5140a3844a8a0f 0x88c14583c10736) (w 0xe9c3ad43c1874e 0xf061e0844b8cbe 0x1923b2c14506f9 0x17442e984d3027e)) (q (w 0x23d456d8de09927 0x543738cc515e6 0x226443e88ad0d52 0x2da40054cdf8d26) (w 0x37f440c863519be 0x324a5b4c42f1a4e 0x1e245b48e791c9a 0xe9c111826f0516))) (q (q (w 0x3312137c44b0782 0x5468c86e70ace 0x1a4c44c88ad0d52 0x2da66938dfd085e) (w 0x324e51787611511 0xdfc1e0858716d1 0x88c13783a70896 0x39e2137c3c10f2a)) (q (w 0x112c13783c18b0e 0x27ba137c3a70446 0xc6656183150632 0x1af21d3c1fb0559) (w 0x25c44f0444b9d5e 0x285c53d8a59153e 0x2da61ae82fe9587 0x2752662c6fb1d45)))) (q (q (q (w 0x355a2b9c56f0ae6 0x15cc0024cdf80c2 0x2a2450b8a7b13c2 0x9ba2b9ca6b13fa) (w 0x3b5454f426f9cca 0x28ac2f88a249aaf 0x2a9421989e69bc3 0x29c45408a03155a)) (q (w 0x37146f94e05943a 0x13742268e4d8b8a 0x1136137828b0446 0x23ca728c7c31809) (w 0xebc57e4e659b82 0x2bf63998d44875f 0x108404786a31852 0xab2226c44d0836))) (q (q (w 0x37141114e8b84ee 0x398c13785c50516 0x113c13785c11be6 0x88e226826f09ba) (w 0x2a1c226c7611459 0x293c44f8a0c8b83 0x398e4f98a7b14f2 0x1dd21d1c3a306f1)) (q (w 0x28644f181dd0646 0x27fc55b8aa9148e 0x3a6e0f282ea9d27 0x2982751c8410ac1) (w 0x286a754ca770a2e 0x229a763ca5d072a 0x5142ec4ed398a2 0x9ba76ac533001a))))) (q (q (q (q (w 0xa2c111874d1cfa 0x39f47048e909cfb 0x9bc14587930cee 0x14b474042238446) (w 0x88c13784dd089e 0x9be13f83c48447 0xddc1bd82a304ad 0x176426a88c90517)) (q (w 0x2f8e0318be2889f 0x1ea704c4af0019 0x35c2d74e7d895e 0x1552740c5550aba) (w 0x1c6c36c4e918bf6 0x17f4300471b8966 0x18060048d388bfb 0x17f40bb84d50c3d))) (q (q (w 0x37141bb85d91be6 0x174269cc14715ea 0x2bd276bc5db092e 0x1572227c147089e) (w 0x5140054ed99be6 0x384276dc37d055a 0x17c45334e7d9cfa 0x4fc1e24edd94c2)) (q (w 0x3b8625c8dfc9dbf 0x2e9276ecedd14e1 0xe2c1b34ee39be6 0x14b406c8ed89dcb) (w 0x3b8c6f98d6e9db3 0x3b9e0b585d89adf 0x25a4563c52d158d 0xd2774c56b1576)))) (q (q (q (w 0x16745634eeb81d6 0x25061c389409ddb 0x2abc54f8d130e7d 0x3bc60688e149ddf) (w 0xcae195832d1395 0x2d145dd8ed7160d 0x77448e432d917e 0x38542ce8d429daf)) (q (w 0x2d7c5a28e189de7 0xa3613a828c9deb 0x3a4629685951d21 0x1e22266c4cd0cd9) (w 0x2466b4ef792b6 0x224045840099af 0x24de33389369df3 0x3bee0a28dc51dc5))) (q (q (w 0x228229dc53b00c9 0x293277ec8d90be2 0x23fa77fca3916a2 0x12e2780c665096a) (w 0x159c6d94f0380f6 0x2243254db38c36 0x14b42aa4f05811a 0x36d60068db49e0f)) (q (w 0xdd2784c39b1c29 0x217c2ea4f0b8486 0xa8c1bb485f8ba2 0x3c362ce8da68547) (w 0x3c3e0b6816f05d1 0x123269ecd3d1be5 0x14b40c24f118a52 0x3c4e2ce8554830b))))))))) (q (q (q (q (q (q (q (q (w 0x385278ac14700f5 0x2e40134f179d3a 0x1e3c72585d89e33 0x28f46a08a509c97) (w 0x315a78dca85151e 0x2d4451e4c578c6e 0x3c76547895d14a2 0x3bfe5388edd1dfd)) (q (w 0x2f4276cc05f1db1 0x34c43bc4f1f963e 0xfa449b80789e43 0x3c960d680069e47) (w 0x381c5278d1714a9 0x3ad459c8d570dd2 0x381c5214f279d06 0x346034f2994ae))) (q (q (w 0x355c5594c079d1e 0xbac0f18df29aaf 0x21e2795ce151276 0x2a3a796c00b001a) (w 0x3cbe5398a851a2e 0x1802798c5af0ab5 0x1b8c1c64f3387da 0x2d144078e0706ce)) (q (w 0x248c38d438d870e 0x1c6c7738ae08e37 0x2e8470a471b8966 0x64c5d04923974a) (w 0x17625d2cba51c2a 0x14d469c4ee789aa 0x3cd61f580771a73 0x217a79bc3ed0e99)))) (q (q (q (w 0x370a79cc06109c2 0xe1c52d4dc3868a 0x1ddc3bd8be10de2 0x65c0914f3b9d0a) (w 0x12cc4ab4f3d831a 0x2e465c887929e7f 0x3aca7a0c4b311fd 0x1f922c5cca50b16)) (q (w 0x79475847e58b5a 0x3d0e3058787194b 0x273a266c4c90999 0x28ac5128a0508b2) (w 0xa240bd813488b3 0x3c1a09ac3fb07fa 0x5a40324ef39de6 0x5242ec4f4584fe))) (q (q (w 0x12be03f8011095e 0x39127a3c3ed0f25 0x3c944e84e4580fe 0x290451b8a1f147a) (w 0x28644b889e29e4b 0x3d265508a7d14b6 0x27827a5c6051245 0x12e27a6ca9f035a)) (q (w 0x25c44e84f4f8a02 0x290451d8a07146e 0x27bc4b889ca9ea3 0x3d4e4f989f913d2) (w 0x2e4446f8f330f25 0x381c1e485f89e67 0xf8430045f9870e 0x22f44654f5587be))))) (q (q (q (q (w 0x232e0608f18917b 0x182c2e387031d49 0x174466a85d88b8f 0x3c66252885e99ab) (w 0xda7abcec91a2d 0x7445bf4f598386 0x10ec17482e7015a 0xd342cf8e2496ff)) (q (w 0x247964e2581ae 0x29f43bf8aa09e5b 0x25045274f5b9516 0x9f41764f5d93e6) (w 0x158c49d4f5f84f6 0x17ec2cb85549ec3 0x33545a94f638a5a 0x1d6c257842b0742))) (q (q (w 0xe403d8f108743 0x34474d8df29e23 0x1e46034e9b9de2 0x1c327b2c07700f6) (w 0xc2c4b24f6789c2 0x3da621d8a6c8617 0x1dd60ee831d0ee9 0x23f27b5c76113d5)) (q (w 0x2a944f387211bf2 0x3d72390cab70572 0x36f43374c7998f2 0x217e5ea885e9bf3) (w 0x28225cacb9514f9 0x3d7650a89e918da 0x3db650a86e5142d 0x29444fa889f1511)))) (q (q (q (w 0x29127b7ca87141e 0x27b45038a37113e 0x34cc4ec4f719486 0x28f45398a8514a2) (w 0x3dd61a987709ee7 0x376050816701b9 0xba417583c31e89 0x34c45fb4f4581ba)) (q (w 0x2fde51b8a5714b2 0x28525a3cb471429 0x277c52b8a9d1762 0x29f44b289f29763) (w 0x274a7bbca79141a 0x381a186c309061a 0x320c5394f799d92 0x3dee72287929907))) (q (q (w 0x3df62ff82b70079 0x3dfe18683131399 0x30ae6158b791b8d 0x26a27b9cf73141d) (w 0x29645268f818dca 0x135c3844f8394aa 0x1e240b483bc9f0b 0x6943224f879f0a)) (q (w 0x222a7c5c62b1f13 0x100a445c0c10be6 0xba7c6c0890116 0x1074485402f8506) (w 0x1f6e04087da883b 0x2af2485c50308c1 0x18147834abd85aa 0x3dfe1f98f7e9e0f)))))) (q (q (q (q (q (w 0x1ff264bc52d192d 0x198c60747fd8a62 0x339e2988ce6981f 0x3c8a5adcb5b0931) (w 0x1aac71f4f238e5e 0x22de2ee88b69c7f 0x47a4b8c58512e1 0x1624002420d841a)) (q (w 0x16262a98eca800b 0x1c6a2bbc0630aed 0x17cc5c4471b8c6a 0x212603e88488be7) (w 0x3c1a01ec0190079 0x6446a34b899d3e 0x3a7e3028ef29a8f 0x532445c56d1115))) (q (q (w 0xcc788414d9c9e 0xd3e2ce834e9c9f 0x1962756cead0aa9 0x317c4d646599742) (w 0x3b2e00c8f7c935b 0x1020c1c4f30305 0x66c4244041863e 0xf6044803c8337)) (q (w 0x19aa424c6051711 0x3c0a6466b8b1e 0x253e2b6894e829b 0x3ab21a7c043069d) (w 0x3042a04b898a5a 0x2fce0608bf29d5b 0x1d12779c3cd1c8d 0x1922274c4f309d2)))) (q (q (q (w 0x2c46c44f399ca 0x3400588969e23 0x347884f7d8012 0x1d8464f4f118012) (w 0x307660e8dc69f1f 0x3ad4373850d0eed 0x3e465228a411496 0x3e4e52b8bb313bd)) (q (w 0x14320e9c33f03a5 0x2cac75d4f95835a 0x28ba595c3410f1e 0x1e0c1224f978ec2) (w 0x3d9a122c5c30c16 0x12d43704f6797c6 0x1cbc1288f230cca 0x3c8e35d8f748ccb))) (q (q (w 0x51c7134f758b4e 0xacc3a046658cca 0x313c42080409c4f 0x6a43224041910e) (w 0x1d0461f84029f33 0x17dc2fa8974987f 0x69431586489f37 0x29847548c0312ea)) (q (w 0x259c4d389251a1e 0x76410b4f9d94ee 0x7663e78bcd007e 0x1f3e28b89750e8d) (w 0xf3e1e782b30801 0x95a7cfc3951a29 0x37bc7254fa19b8a 0x194c64f4e4b8dc2))))) (q (q (q (q (w 0x2aa329c7b9177a 0x51c667828b05c6 0x1dfc51a444f889e 0x79c13f8ad0993f) (w 0xf9c04a4fa3851a 0x2a743bf8aac812b 0x3d6e7ad8ab68eff 0x2d8652c8f4d16c1)) (q (w 0x1dea7d2ce1b11f9 0xdc1804fa797ae 0xa0c1e24fa9806a 0x3eb613f81ec9f57) (w 0x28b451786e51461 0x3db67b68a189f5f 0x3e0e52d8f8314ad 0x3ec63c484e30761))) (q (q (w 0x3ece184831113d1 0x29ac4f0866b13f9 0x29f27daca9f155e 0x344c3244e639cc6) (w 0x280a689ca9f1e9a 0x287452f8ab7113e 0x30442e94f4d9566 0x31145094c118bb2)) (q (w 0x29545508aa5153e 0x27b433589d09f6f 0xd046ee4fb99472 0x3eee3dc82ce9bbb) (w 0x3ef659087d516a5 0xfec2888aed12e9 0x160442c88a71a5e 0x37fc54f45118702)))) (q (q (q (w 0x3efe54e8aa114ce 0x2eca689cd1314b1 0x29544ee8a130702 0x272a7e0ca4114ee) (w 0x13642944fc3835a 0x287226cc4930922 0x28227e2c9e712e2 0x274c4f78a570866)) (q (w 0xa8c1bd4433949a 0x3f1e5dd8a568547 0x3f2616281fb045d 0x24d44bb89b715d1) (w 0x25ec4dd8ae89f97 0x17c38649399272 0x25b4759497b80c2 0x26ee1848fa692db))) (q (q (w 0x7aa2fec5fd19b5 0x9f41ba4ae98502 0x279a139c2cb04e6 0x29c450e8a03000a) (w 0x1c1a165ca81155a 0x15cc553470784a2 0x336e3b08a208ae7 0x9f476f4fcd94a2)) (q (w 0x9f676d837506fa 0x270276dc4fd0915 0x194a4e0c6bb06a6 0xfac1f48edf958a) (w 0x2f0457389fc9f9f 0x1a327e8c8cf11e6 0x1a327e9c461006e 0x1a22282c68b0a0a))))))) (q (q (q (q (q (q (w 0x3f4a7eac50109fa 0x2c2e35884611616 0xaa634682a90d11 0x28b27e9cb8714d5) (w 0x28945158a231352 0x3f5e1a08c6e9353 0x3f663b8847f045d 0xe401984f7091d)) (q (w 0x3f6e57a85d11cf2 0x390a219c43314a9 0x1a2c10181c90eca 0x14cc70485d08ecb) (w 0x29aa7eec08100fe 0x9bc61b423f847e 0x3f7e6f0845884df 0x336256bc45f15ad))) (q (q (w 0x3f4c5534fe188ba 0xe27e9ca9f155e 0x174c0a282a90846 0xe43464fe38ba2) (w 0x6e40ce4fe5806e 0x1dfc54341b981e6 0x150c21d8edc8eff 0x3f9e687877f0a82)) (q (w 0xaa43ea8b030d15 0x14cc29a8fe49607 0x3fae23f822a9fd3 0x1d6a617cee7185d) (w 0x91c1bd4ee79bde 0x182430583b1048f 0x140427e8c0e8c13 0x182630485d49fdb)))) (q (q (q (w 0x3fbe2598729161d 0x187c12b817715a1 0x1846564ff197c6 0x3fce6578bdb195b) (w 0x30be0a38c2f15e9 0x24ae49584b512ad 0x29e211fc91d047d 0x33a43364ff59f26)) (q (w 0x145364ff794ae 0x29f455489e313fe 0x3fe63b582fc800b 0x2ab27fdcf6f1515) (w 0x1450c4f4d9e9a 0xa84152868a800b 0xa7c14d868a9ffb 0x3e867d0837c853f))) (q (q (w 0xe8a7ffcfd314f5 0x17222e7c5cf0952 0x2c4400550018a2e 0x401603e8fa0a007) (w 0x3b82803c6e51349 0x1d5a770ccad195e 0x117c3445009805e 0x30b4006500b8e62)) (q (w 0x40367f2900b1606 0x2c5424784db0a51 0x1c3c7c088971fb6 0x1e403d8f2d0d1e) (w 0xe401b803311b2 0x197c48180151142 0x1e7c80687590cc2 0x2c562d58c4a89b7))))) (q (q (q (q (w 0x4fc64681b70239 0x1754657837a9897 0x6dc3b6811a995f 0x32bc09f8c8d1896) (w 0x1e547ea879f162a 0x7e445580490392 0x198c39880f70a0a 0x3b1258ac4db0016)) (q (w 0x2752625c13f06de 0x299c52689f1182e 0x305e3bb88ef11f2 0x297c501872114e1) (w 0x323660b8f688e43 0x15fe53b857f14f9 0x295c5548b5707f5 0x1f2c2bf853f191a))) (q (q (w 0x1e0447988f9110e 0x309448f83070e42 0x37fc5384c8d95de 0x21cc4798fff0f02) (w 0x3f9c444888715e6 0x17fa657cc251eb6 0x2a047108f6998e2 0x32bc52789f31d52)) (q (w 0x32be6128f5b15de 0x2b4657877f14f1 0xdfc646834d05d6 0x312c2ea837b0bb6) (w 0x3fbc7ea8c25162a 0x7240e181f90f2a 0x11443c983c70a0a 0x1cc434488ab1a1e)))) (q (q (q (w 0x1e7c26d800b0cc6 0x312e1f48c2c962b 0x12cc25287951fe1 0x51c57a80090bb2) (w 0x3236625800f0a6a 0x1ec56b87951679 0x3e0444c4caf9bde 0x3df400a870f0e4e)) (q (w 0x36d441b8f111e5a 0x32346258caf001a 0x3bf42a34caf8f3e 0x1e54687843b1596) (w 0x236403d8879112e 0x32bc3308903002a 0x1abc3cf8c8d1896 0x37fc2b38fb6995f))) (q (q (w 0x388660b8edd0be2 0x293c4f98e6b1419 0x2ec453c4e219c42 0xb2c00285731c42) (w 0x48c06e82e91763 0x12409f836f036e 0xdbe68783c7184a 0x309402480df1761)) (q (w 0x2b3c11f40df9a1e 0xdfc27187210bb6 0x14ec22884f909fa 0x7140f1869106f6) (w 0x198c48f81d10386 0x6da27ccfef0e62 0x23342ff453b9e1e 0x27cc7548a811dea)))))) (q (q (q (q (q (w 0x13e45278a7d14f6 0x386c6ba44f99fde 0x27ec4ef8b571932 0x295c54e8aa9154e) (w 0x11441bf84f90e42 0x70c0e2869106f6 0x37c29d8123123e 0xf1c07b8d0f06de)) (q (w 0x1da43b58c250e0a 0x1cc47f787950f26 0x4c331800b1372 0x1ac43578049195e) (w 0x312c6468b150d26 0x116c64540f78f3e 0x3b7c1b7c73300f2 0x240a27cc0f70c6a))) (q (q (w 0x547f2870f1f02 0x3c447218f2d1efa 0x1e229dc00d1b6a 0x2b3e69d89b99cb6) (w 0x3dc27c86350a76 0x1ccc3b244f98f3e 0x14ee331800b1862 0x37f23b2c34b1fb1)) (q (w 0x230c36584971c1e 0x2fc447988f5110e 0x1dfc6498e01162b 0x268407a80ab015a) (w 0x2ec661281470a6a 0x215a707c34d164d 0x29e42bf86991dea 0x29f453d89f31502)))) (q (q (q (w 0x1d94707844f1762 0xa84770868f08c2 0x37143ca82330532 0xfa4332837f1706) (w 0x51c00482a30e66 0x14ec27c80110a6a 0x113e07b86350f3e 0x37fc27ccdbd0bfd)) (q (w 0x6cc44c8bb18dca 0x335c00a80390a2e 0x3c444598f2d1efa 0x38860068db50f72) (w 0x8fc4f881dd1415 0x3fd450a423f9bfe 0x23cc6288841047e 0x345c7db4e6b9932))) (q (q (w 0x330c11f8af311ea 0x275a11fcc251cd6 0x27cc5308a790cd6 0x3882735ca77149e) (w 0x1a4c31a879f159e 0x3dc22786af0d62 0x118439989469c43 0x279a4a3c0130016)) (q (w 0x280c5388aa50cd6 0x3ed452c4edf94be 0x1dfc76f8b151e1f 0x3247ad8e6b184a) (w 0x3b8461282eb015a 0x2e0c3ca876b0466 0xa8c1f4866506fe 0x440a380091f46))))) (q (q (q (q (w 0x1abc68789471c42 0x188431a844f0d62 0x1a2a07bc79f01ee 0x1e4103844f8cc2) (w 0x136c31a86530e66 0x136e3d080f705e2 0x194c58ac76b1cbd 0xbc426d8caf0c6a)) (q (w 0x1a2a26dc7a101ee 0x81472e83f70ed6 0x32be1f3866318ca 0x397c33283371dc1) (w 0xddc31a86530f2a 0x136c0088147191a 0x3dc17883e7195e 0x390a07bc7a10f3e))) (q (q (w 0x1e7407b44db8e3a 0x5141f5900481ef 0x2f0470c8a02991b 0x2bcc5dc88f31dde) (w 0x1dfc7f38889110e 0x1dfe6128f5b1f06 0x29ec5408e5714f1 0x1a3405686930efe)) (q (w 0xd34585846105d6 0xeac6d881b91c1e 0x3fcc11981c50392 0x198c1bb837d06fe) (w 0x1c3c69c8c8d0026 0xc943cf87950f3a 0xfac0a287a10f26 0x3de07b807f0c6e)))) (q (q (q (w 0x24ea646c761143d 0x108c1544415882a 0x27146374caf9faa 0xaa2710c1ff0682) (w 0x1ca479f4e6b88c2 0x1cae3958cc09e7f 0x88a26dc6a909b5 0xe5416b4cc18e0a)) (q (w 0x37a66f482229eb7 0x23cc5e8805b17ed 0x16c5034bf790b2 0x19e45e84fa39e42) (w 0x23cc47c88410f96 0x28227f2cfa31fb3 0x3f967f28a370576 0x3d6c5e84fe79c02))) (q (q (w 0x23cc47c88410f96 0x3acc3788fa29eb7 0x166c4024eb39d0a 0x3fce3b08a2a9fe3) (w 0x88c3b84ff5950a 0x34f42cf834d158e 0x14b46d380d7069a 0x32c2ad4ac78b3e)) (q (w 0x15546b98ed09a7b 0x145c2ba8d5d0bb6 0x3ffe51b852d149a 0x4d2807c6990b49) (w 0x20ac0d581bf0136 0x4d61ca82651dca 0x1bc46e088cf0bfd 0x281451689eb0a2e)))))))) (q (q (q (q (q (q (q (w 0x3e6a415ca2b1446 0x19243258c030c56 0x145c45288cd0426 0x2f5e5eb805a8427) (w 0x6dc0b681710ab1 0x24006803282db 0x366c2ed8bba9f37 0x3a326cdcb5f168a)) (q (w 0xe544dd50118836 0x324ddca311432 0x35ba809c6350c6e 0xc744e54d6f8a5a) (w 0x290c73289eca02b 0x27ba15dc2bb00b6 0x2b8c50e501792ca 0x297c5018aad1496))) (q (q (w 0x393433b879295c7 0x406629683e70eb6 0x1cc433f832f180d 0x3fb4781501b8f82) (w 0x2fa46038f039c12 0x1f0480d879307de 0x27d460289f0a037 0xc7415d501d93f2)) (q (w 0x283c6028a0aa03f 0x408680e901f1426 0x29545288fff1411 0x33c44ff4fffa042) (w 0x296c5238aa91432 0x23dc42087c31ffe 0x3ffe577858b11e6 0x2ab45258ba91439)))) (q (q (q (w 0x3ffc52f8a711406 0x32c80c901b0c42 0x156c2ed8603015a 0x1c14111855512f2) (w 0x388c3b88795184a 0x14b42cf8ac71af2 0x3e825d4c79f0f42 0x198c17f8e5f10a2)) (q (w 0xc027ffc3e70eb6 0x40666a9809f0cf6 0xc841d085871f51 0x1dc44bc855b2032) (w 0x7fc167501b8a5a 0x36346b189f8a043 0x1cfc3a08f5d16ae 0x2fa23a0caef1dde))) (q (q (w 0x9747164f039e06 0x32e47de83209c5b 0x406c80c86350c6e 0x406629687710ab6) (w 0x406e1df8e2d1add 0x3b644a283a11f51 0x1c1481082d12036 0x1f043b487950f3a)) (q (w 0xe8629685870f42 0x3aea7d4c66b0029 0x18d431b878f1d9e 0x3ffc02390190742) (w 0x33021d0c52d1752 0x1f666bc87710fb2 0x1744428878f05fd 0x16243ec854d0736))))) (q (q (q (q (w 0x2ea47ff83a11ae6 0x393469c43a18a5a 0x14b478385550642 0xcdc1a183e70eda) (w 0xb4438289088fb3 0x3044040879d04ba 0x242600887a10a5a 0x245d4c3ed1d2d)) (q (w 0x27c48486350c6e 0x156c19086031a86 0x161c0f48f070aaa 0xd0c3ec876d0a5a) (w 0x194a3ecc3370682 0x18d431b8dfd00f2 0x19846f88e8d0c06 0x14b42c382f10eb6))) (q (q (w 0x396c74649099ae6 0x37c457e90129d77 0x1db47684afd8892 0x39bc57e86031fff) (w 0x35cc4848ebb0c6a 0x2bc41d0852d0fb2 0x5b46e543a18a5a 0x2d1402d8bde8fb3)) (q (w 0x3f446288741119a 0x387c4f7490995de 0x2bf652b8a4d1412 0x26ec52d4bdf9212) (w 0x1c3c7a68bdf1fa3 0x2b43ec8f3d0f26 0x156c61280490bb6 0x35e47118f070aaa)))) (q (q (q (w 0x1e84296859f158e 0x2f5a3ecc79f0742 0x366c50a4bd7872a 0x285c0d6858f0426) (w 0x24444c989cd1416 0x2f5c5098a0f12aa 0x3632488cafd1732 0x279c50e831b1322)) (q (w 0x2a945018ab3155a 0x2ada488c91114be 0x1d6c1e389111fa2 0x30941d083211a72) (w 0x176c5778f070f42 0x14b42ad80ad0aaa 0x22b462988789223 0x198c0e88015112e))) (q (q (w 0x1d6c69b89450cc2 0x15542ed86031222 0x14b46bc8e231e0e 0x6e2488c7d90f3e) (w 0x40341f58991828a 0x2aa5efc0370cc2 0x3cd407a8af50a9e 0x34de2968011028e)) (q (w 0x198480586071fc5 0x7e469b803717be 0x1ac43ca879d059e 0x312c3cf87a10a5a) (w 0x22cc484801497bf 0x1cc47a68991001a 0x309462587930e1e 0x390c330807a9323)))))) (q (q (q (q (q (w 0x26441f5878d0eb6 0x26463ca805f1896 0x18dc0248dd71b95 0x167c3ec8e2312f2) (w 0x1e7c1d087a10a5a 0x26442ed8e148fb3 0x1e543b48d3701b6 0xe843d08d6f00be)) (q (w 0x40a06dc52d0b0e 0x39437287491652 0xc4405685170076 0x21ec46988790572) (w 0x228400a889711c2 0x240c66e80c51e56 0x36c3ad89450cc2 0x161c3cf87a115de))) (q (q (w 0x24445ef856b0a5a 0x1e741d087d9008e 0x1a3c330890a818b 0x1e2c7dd81fd0256) (w 0x393206dc6b10f3a 0x39629685550f1e 0x36d466b8fa91ef9 0x404c7968aff1166)) (q (w 0x40e31b86350c42 0x2a745348d1f13bd 0x8542338a0a9223 0x40742ff82b91b1a) (w 0x347c4e944679732 0x19b42338a55149a 0x2fb44f144679222 0x344c2338a5b1542)))) (q (q (q (w 0x31444148bb90f86 0x1e0447988f511ee 0x37cc142837f0e42 0x1c146128aef0bb6) (w 0x119c6a5855c88cf 0x3ff414f845103de 0x19846578c8b0d16 0x1ccc03c87950ed2)) (q (w 0x18841d087a10206 0x161c0f4856b0c6e 0x371471544678a5a 0x2ac15183e9019e) (w 0x14b423381470012 0x333c31b86350f42 0x1e408140cf8742 0x33c3ad89450cc2))) (q (q (w 0x36c29685870f3e 0x1e8402386350c6e 0x1e743ec80c501ca 0x33e4dc8102818b) (w 0x3f647908c45140d 0x2e642e08edf1f6a 0x2b47e68cb7184a 0xa6c1428df30aba)) (q (w 0xefc382868f0542 0x1e8429687950ed2 0x2423087330742 0x14b40f480cf0022) (w 0x18dc4a386210f42 0x6ac67240cf8c6a 0x1f843228643034a 0x313c62487c30036))))) (q (q (q (q (w 0x3a0c7fa88f311ee 0xa6e76f8aac8037 0x2bbc65b8b990036 0x176c6f9825f1f9a) (w 0x19842968caf0bae 0x15ac1d087a10ed2 0x40c03c8795050e 0x33c76c8945198e)) (q (w 0x251c31080c50f3e 0x11c31a863701b6 0x28e200dc7a10fb2 0xae46018a23030e) (w 0x2ee43e187cb203a 0x3fd447a88f711f2 0x394452640cf9d06 0x33c47b8a5514a2))) (q (q (w 0x32dc067c29b1d06 0x3c1c2aa8c250bb6 0xe842968aef0036 0x36c31080c50f3e) (w 0x1f6402386350c6e 0x1984230401b8f42 0x1da43478b0308cf 0x301c3998c2d054e)) (q (w 0x1e063988f7a8e43 0x248c30386030e41 0x1e841d087810a5a 0x1c3c23086888e43) (w 0x406c3a080130cc6 0x31443828c2505a2 0x1d0647a8bb911e6 0x1c3c39f8bc11ac5)))) (q (q (q (w 0x3a0c79587409223 0x153c3b48e01196e 0x1f643cf85db0c0a 0x1f43d083a10f02) (w 0x3143ce801b0e42 0x230c6d68f248e83 0x324c1968d9f0ff6 0x36024c8cb990b82)) (q (w 0x293452c8517065a 0x38044c88a5514ae 0x1e543878c25196e 0x2e9405684970f26) (w 0x15ac3a0855d0ba2 0x1e7c1d087a10a5a 0x2bbc00d87d9018a 0x108c241432d8f3a))) (q (q (w 0x3d943998c2d0cc2 0x120e4a38c0717d2 0x4c33084231ccd 0x1e4c0c98c110bb2) (w 0x120c488874180fa 0x3fd415d8bd1128a 0x1e043cf852d1732 0x1e7457787a10742)) (q (w 0x23d447c8bb90f96 0x3f3470087a11d06 0x32dc2ed8603015a 0x15544bc855b184a) (w 0x14b419687711e0e 0x1f6406283a10f42 0x322a15dc79d0036 0x64c60885d90846))))))) (q (w 0x1a0c3ad432d8f26 0x1c8403e82cf065a 0x1e0415d86b11c46 0x14b43ec80470036) (w 0x3143ce83a10f42 0x37 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,254427066361588396300845661517396213053130167845699588),(1,623988580810597178802177482905),(2,72543371497183896128389232),(3,693273021577830176428665282580),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(13,75264266333642592001491128),(16,106115422937257),(17,2048711556803578913924463196241926),(18,1711436584656052269),(19,2048733840631423137338152290746374),(20,106663500726279),(23,15906611389),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,29319255323512129057988617),(31,145140366901257),(32,4694444354485606741841303947273002907777236996),(34,11275534473),(35,13423018121),(36,13423149193),(40,14610163604140780027908),(41,1711436585125765173),(42,113263322398919),(43,1711436585461653596),(44,129758144192687),(45,14020088505352482988085),(46,9187325324954648723604),(50,13691617436),(55,14942214005766452543494),(56,70126036393821296271892643),(57,14056981969857986076708),(58,959366237774971033),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,11806208974138999431207),(66,4612194980717128228937),(71,121),(72,8191345281055679766675),(73,106115154387110),(74,842274297670344867),(78,1896029738250698771),(81,37782916828106973918961705),(88,11363464596172608577555),(91,4828646273487268707177574572442548048733716484),(93,824251651682721945),(97,10182836931263069331474),(99,10182981059645553156114),(103,188590164214384102607702381055050275201434081968242780),(109,5050872174833846487740651765219464),(110,116558635663509),(111,188590712389034498784385607814572331360338071893721150),(114,8228234263954405753019),(116,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,100066162573463),(123,136903896236219),(126,70125519893996081396629640),(129,326708295151502522374185745007296401047698),(132,860287595661549730),(134,855784545655660693),(135,8117526774614708134039),(136,16175055038),(149,1121527164266946726),(154,239481111623868623838714921268947973437072163842859029),(166,9335034398176925941915),(170,104465887043753),(172,11806208975238511067165),(173,132507191459991),(174,113945723119687133609558057),(175,106389051217824414873919509),(176,8781713157805590405283),(177,130869614444426742494085140),(182,67707815851241258546897054),(185,9298023808193998979221),(191,5030517960476306921193488325591202),(193,234990830374753901008364076009824521238251360695222278),(194,8117553797862075342996),(195,96718677764131257345040425),(196,1072084487135500449676905406486),(197,927847638929694901),(205,1053964920901877919),(215,114912388505794),(216,1947304454500553425822304321011718),(217,15772205222),(218,864779649745649816),(219,1008911880453079196),(220,37222887052336060889489435367969063058),(222,6004321182858131837627412322263048),(224,113812943741094),(233,7010587002960048496790),(236,35444715357133872064206818748589053145730460549124),(243,94569275629730),(244,98967322140834),(245,98967590576290),(246,98967590600869),(248,11215908654132681343016),(249,1324087980348203042),(260,819750800968704162),(262,65289373781066162262687892),(265,311299575980064445014509315929850713220237959570178052),(269,12765583798754507153434),(273,129758010237125),(287,1544935115890970608595175024199291522387837735507069829205),(290,9335110969819844534447),(291,846779545894019226),(304,1393950400817067627923708945881330515504578564),(306,96718677547956825762471968),(308,102816619380797),(309,132506319134886),(310,15121510078609214046209153087049875460),(311,5111677309451819576542125664485532),(312,128452353101016640017219620),(313,7084405511049885106344),(318,343044174831538364949651838591279958376611),(325,8633923006041897058458),(326,11476992165),(329,33551602555355647738773510),(330,130857723322538),(333,5111721877711196084341933939236958),(335,127558516875439),(337,103366643802266),(340,1044959372189941918),(341,918837140468826260),(344,36574175493945281862967337),(346,128452316392185424108691497),(350,132506923385002),(353,7822284278442500808763),(357,76170148956027783652507772),(358,3121433),(359,594281343638898662748470952072),(360,1080969475564880040),(361,8855301946572114747451),(365,6936804533563641110676),(367,93090424327065744601022489),(368,1878069771338784859),(379,65289041739672835490742408),(380,6752323574330410852500),(389,37783101282013821717094441),(390,864774695164502069),(391,1044959371787255974),(396,864791195288543289),(397,96718234970215894479085593),(400,65289853518029061671288978),(402,15772401854),(403,115154353575221052337217577),(405,756688308402659385),(406,589330189420577636387829432479),(407,828762947891486873),(423,4543787174429467893747834472808596),(434,15384863813639971618842),(439,1044945626213925010),(454,1032513932521261816584878932027),(455,1071984269831102639),(461,8634067138824910708890),(462,41210936123060651407057474781035978856),(463,128452537784660947901095977),(464,1121516718034321591),(465,7527140881267734954138),(466,309514329630070912962005499929),(467,71938096854073946102120617),(471,9334908288042316177562),(472,139101912670395),(473,130855776870590),(474,112163139592373),(479,1135012671898730676),(480,70730351792736862400454843),(481,1135019818925662394),(487,96718234826095758131191840),(489,124259445407907),(490,145655974592827369775372087065332959723524),(507,102816686727334),(508,7464206541237527701206335371026465),(514,869299743591006356),(522,64079857656638373778096274),(523,54504960150233189029299359746003116057),(526,119860593516741),(537,554657590975191559220115447872),(543,1459212463790161989),(544,14315123802947623362626),(546,76171182144862936817508547),(548,112163609419970),(549,74962256302725360831217839),(550,12214632535),(551,130857454559398),(553,136903694557337),(555,1468216364308684866),(556,841866934382196247516467134518),(560,113263121064130),(563,124808395817159),(564,127557242003622),(565,111225344864161882050404425),(570,136351656640599),(574,74962256325243360108675238),(576,72846562344929316084162736),(588,1058467972988494019),(592,100616455315603),(599,67103463608385938268831900),(605,855784546259771542),(608,15234949266),(611,732891938021772498227228344345),(613,12215083159),(614,1603338648727298125),(615,126941195970631135958483012),(620,594281344819634416248291901576),(621,1121528812192252062),(628,13577312604388126744624),(632,102815747006615),(633,3925084978690034150381971261897289218629091332),(634,126941269766614630185648198),(635,131956429430987),(636,107900798851212251931090985),(642,127558517121190),(643,124259780911270),(646,14056855885013754511392),(648,2574677074154824625813154685754525058365538306248885190660),(649,11363487116369903132708),(652,12396644407632502292552),(658,1085498367248097449),(659,1008921229322191048),(660,1080987069898670284),(661,1080987070838218952),(667,119860996235427),(669,8560275651781874442398),(675,37783101309053563638030404),(688,11363757335096324431908),(689,106663500767381),(691,3121509),(696,136353670168665),(697,70729982767761952366329962),(699,855786745685713044),(701,14462675240287337824262),(702,855784546662473897),(703,6490965352095059700885056257687612),(705,1058459175418847390),(707,1720483),(708,8634062631925674623125),(709,114856808354489731648561244),(710,16644472884),(712,16643981367),(713,103366643867675),(722,4612194982366664163396),(736,1491044),(739,9335110968720198623395),(740,37783101322573159686963280),(742,9297969753449839763493),(743,552187453700159905521364066474),(754,12544195846072802320452),(759,118780540864369113610452996),(761,29319919505400516070252573),(764,4612172442925231693850),(766,71032693937112161206100140),(767,111225344855152482161532969),(768,1117005968963780728),(772,76472749431393403960320154),(773,139103053766828),(776,123709890928812),(779,1135030266232520916),(780,9335047916675678175388),(781,13134563722822712467501),(800,1139541013624758459),(809,927844339253755958),(810,102266259726501),(811,129207516127422),(812,475425196925311578906547110024),(813,4612172441275964235802),(818,129207314636975),(821,279804977834532940315026071577),(824,16644489336),(828,11363757335096391540756),(849,2031798),(851,153823748380749206129592357108796140601348),(873,4612194985665601437738),(874,74961665934850261261656211),(885,13134563722822712729677),(891,71939425087204546068152482),(892,13134644787616005333065),(893,851282594758877330),(896,139104127639708),(898,138554573168874),(899,8781708649255744790703),(901,138554371817629),(906,12544348973408069525572),(909,8892389113699948445903),(917,1058473470948925609),(926,446492340950471451380434478338919046512710),(928,41377049161717542147583187507230458015),(934,132506789331134),(937,16913465468),(943,106115154485414),(946,616564264678144458866598158502),(951,1058450378587398298),(954,37782658519626954844839977),(959,1544935115890970608595175024209198972301262776666096631828),(960,999912929616150710),(968,824258248618221716),(982,1080969476370210990),(987,14351864145614343290884),(988,113261375971486),(989,14499438098204019703812),(990,1541621601013594069809542570573828),(991,14794631044877875544068),(992,14899667119),(993,3514721),(994,71939757254721205549359317),(995,1121496923871953046),(996,106691873031597623897301040),(997,3547457),(998,3383611),(999,275380615581335613240420343180608564062020228350001156),(1001,3252489),(1002,113262516822174),(1003,14499483139698522718212),(1005,932356736383549611),(1006,14942204997467551956996),(1007,14351918195407746891782),(1008,99139296414993015154343943),(1009,14610172612439680614406),(1010,5030592242923957305944472466817176),(1011,4612194980716792586308),(1012,12544348973408136634373),(1013,125731753507048062728749078),(1014,124825059142337090847719446),(1016,1139540462862434491),(1019,1582161660512826952449269436645382),(1022,959351393294139539),(1023,871543943390403563851205845017),(1024,3514649),(1025,3547417),(1026,1121515067961417897),(1027,10920940896786378424337),(1028,3514715),(1029,3121467),(1030,3383643),(1031,3416379),(1032,3416411),(1033,16644374568),(1034,104466155257899),(1035,113261375897686),(1036,990912328639266975),(1037,66195846816386091807105174),(1038,37783101282031965806698569),(1039,101717107744808),(1040,3252519),(1041,1116993324109987880),(1044,3449129),(1045,37222440814562956935821486363467325494),(1047,3547433),(1048,106663500726289),(1049,1085498365570498726),(1051,1071980969953968286),(1053,846779546565132440),(1055,3416373),(1056,3449141),(1059,3547445),(1060,76473192171274919294443706),(1061,981891382267494490),(1063,873800593164091450),(1064,10403119255),(1065,309519165923807309774526521385),(1071,67103500542403733286764700),(1072,873790697559441448),(1073,8781708649255677542556),(1074,3219781),(1075,3187015),(1077,12064521930267762491398),(1080,76171477301776965430919355),(1081,3481929),(1082,3514697),(1083,3187019),(1084,106663500726372),(1085,873787398353469464),(1086,873797294629208116),(1090,1878051628054650948),(1091,3449173),(1093,29319661241962540382461981),(1094,3383639),(1096,3449175),(1099,900826588974825544),(1100,1053948976305422442),(1102,1116999371088609400),(1103,34156213169750180115161129),(1104,1008912980031717472),(1105,2892123),(1109,8781695138457600770206),(1110,1135013769598091388),(1113,927847088032825408),(1114,4612172457770585071684),(1115,12986944727088997507152),(1118,3023211),(1119,3416427),(1121,3481963),(1122,4056932568687735245241479412228150),(1123,873798394140835894),(1124,112162871140533),(1125,250089580155203019694128889862),(1128,3023201),(1129,873803891698974784),(1132,954869784503271508),(1133,1049451976231239849),(1135,130856984699039),(1136,106663500726358),(1139,76171477301774766407581764),(1140,13134568226422339772457),(1141,131954281685163),(1143,37783101282031965873807433),(1144,12080996517),(1149,8043618154394042474554),(1150,96717644530287597978984473),(1151,1071985919098699949),(1152,96718234826097957422948393),(1153,15234908266),(1154,11363649248705603084329),(1155,136903493492920),(1156,21925134052078007211686671424548465685433452036161),(1157,122608969900226),(1158,12101609110037294817285),(1159,64382716206256697879199880),(1161,65592084932391524614971538),(1162,11585118263981308862490),(1163,130305551278274),(1164,89464679944441726964629529),(1165,130305752391836),(1166,13134644789265474297892),(1167,7822248249101095469202),(1169,67103500542409780936261790),(1171,139103053717676),(1173,5111761503278835184085664288489618),(1175,103915124465826),(1177,8892402629447102578844),(1179,1071985916682657955),(1180,579387977797812130688010534940),(1181,828761848514101396),(1182,102266125508775),(1184,309519166034519324153791078441),(1186,959367887847751827),(1187,113263120769182),(1188,15168348307),(1189,5111761503278835184084015625355412),(1191,30528956023495086865776713),(1193,9187311813598091051032),(1195,76171182144862937689981130),(1197,139101912670389),(1198,1135030265627517014),(1200,4612172440176251281428),(1202,37783101282013821784203305),(1204,136354475475033),(1206,114856808138313647308636219),(1208,84628386424216047893815318),(1210,18776927656597554358921924727409786884),(1212,972894631594852509),(1213,138554573168797),(1214,1080993118420090992),(1216,762626076966171254961583095862),(1218,106389051217826615373594649),(1220,131957099831405),(1222,132506319184041),(1226,824258248953856148),(1228,107598567364772951683932201),(1230,1387144422915153961),(1232,123159530635353),(1234,279807093602160608068915077161),(1236,554661218047807285246858985526),(1238,484580037182980160021047407897793823842332),(1240,981897980142665818),(1242,14020507397294648033377),(1244,115460466294930),(1245,594266231623165875646714355732),(1246,475423986818751692881856479285),(1248,9187383869000824176793),(1250,8560307168732727664806),(1252,8855509136350269907053),(1373,136354475966553),(1374,1116998272918429749),(1375,136354475868249),(1376,6715371514092491055158),(1377,46527726490980527795162845075072548886),(1378,113261375897655),(1379,1121516718034165913),(1380,828761848581218452),(1381,1135020367473262716),(1382,121508182917277),(1383,120408268619922),(1384,986391685037899923),(1385,14462598659850004201478),(1386,1582191371073917402547305542893572),(1387,8338914725097725526211),(1388,8265042120479133573189),(1389,1711436585125814325),(1390,14020088508101866037301),(1391,106115422920858),(1392,1058466873409683663),(1393,5111642645316998729479975353172024),(1394,851279295821291666),(1395,1711436585461702748),(1396,130304208838818),(1397,14020088508100859404347),(1398,106389051217824416216391709),(1399,131954818482281),(1400,1925330),(1401,3481957),(1402,999920078253678739),(1403,995399983804162202),(1404,1387190602604912676),(1405,12544240884268300673097),(1406,495234050795078152159933202496),(1407,927837191354384408),(1408,96716463925156082222358553),(1409,1044959372189884574),(1410,3121515),(1411,13356005719799457685578),(1412,16040648862),(1413,75263971127183470264393874),(1414,13355951676603929239594),(1415,1071985917487964323),(1416,132506721837219),(1417,2711877),(1418,136904835522735),(1419,122609707712663),(1420,8117540287063797440659),(1421,623992812530671267157087068330),(1422,13135198805145888145476),(1423,11363757331797856657444),(1424,1121496924677259414),(1425,2695465),(1426,169328549208069),(1427,136902688047257),(1429,9187482964686240293022),(1430,2924853),(1431,1121523865061073065),(1432,3416405),(1433,29319919527918514207105049),(1434,1535758262815981588),(1435,2924885),(1436,1008922873152962653),(1437,3514709),(1438,76170591776986187913904325),(1439,623994323614149800849548394705),(1440,1013431976647631002),(1441,869299193969549462),(1442,3416445),(1443,54407270255861656078426177),(1444,7121298996997744017558),(1445,101167352062102),(1446,8117540287063797637315),(1447,3481897),(1448,1711436584052072507),(1449,1121500773102297238),(1450,130857454813223),(1451,864783495015989297),(1452,1139515171880214682),(1453,8670969634170376544442),(1454,3449209),(1455,3416421),(1456,53173988189125156632816830249959915576),(1457,138550679928919),(1458,990912328437940378),(1459,1135043461580062912),(1460,614076294935477124259111960726),(1461,1265544484398473236),(1462,1121513418693992617),(1463,100617462030486),(1464,14020088499305101877301),(1465,103366643867802),(1466,1071984269831102633),(1467,869297544701878422),(1468,3121493),(1469,1589821251902939156),(1470,106115154485398),(1471,465521072037195040879454888009),(1472,169882935853116),(1473,986392784549527699),(1474,1121523865061089461),(1475,99136086627477145067790406),(1476,70730757621106484413374650),(1477,106389051208818866430599200),(1478,132506319397030),(1479,71334740848004541286244489),(1480,76171477301776965430919351),(1481,12544200349672429494291),(1482,4868332966094153579178642782421054),(1483,92366560895049),(1484,819747501359243321),(1485,1121515617716535382),(1486,846777897163530409),(1487,1071984269831037091),(1488,102265185853589),(1489,8560118013149794607240),(1490,67103500542409780936302778),(1491,1008926177526521949),(1492,12282355862),(1493,32644834507272614469509145),(1494,562164749229097569010686127702842412154884),(1495,267426484283631322373177286724),(1496,2292177235816843764418069370773545),(1497,11363577191111565156377),(1498,1711436584052072501),(1499,1715922041469313044),(1500,3481969),(1501,1711436585059000412),(1502,113261375897751),(1503,113262516953251),(1504,111225344864161882050142249),(1505,14020390286112150290524),(1506,106115624263849),(1507,12953510057),(1508,8043757814362546061384),(1509,96718677692073663307112473),(1510,14315015698961427202052),(1511,136901614297225),(1512,6490925728341436736077993987776564),(1513,11363460092572981239833),(1514,990912328102305951),(1515,37782916774043986577235988),(1516,128656686538949),(1517,70730351792736862132076698),(1518,102265051635863),(1520,1080966173539803194),(1521,1135030266232471725),(1522,959382179283705925),(1523,101167217803325),(1524,67103463608383188885553298),(1525,7822248249101095469207),(1526,106389051217826615440973849),(1527,732894659248564768110910160904),(1528,1711436585059000380),(1529,12544222867670566346781),(1530,101167217803285),(1531,571713260889788503822577575486220447613020),(1532,13134568226422340034633),(1533,7084410014100092207255),(1534,8781695138457600843922),(1535,1121499673590669476),(1536,130857723322570),(1537,111225344855152483302449200),(1538,106389641527148872808980553),(1539,38884422113922013366774196199052525724),(1540,837761893560393765),(1541,106389641527148872808964169),(1542,127556637876387),(1543,130855172759715),(1544,70730351788228314702299290),(1545,106389051217826615239647257),(1546,13134568226422339837993),(1547,20463253258517268583593743324072510823245757980734),(1548,959370086870974611),(1549,8458299659202765846484612114980900),(1550,37782916774056083151298585),(1551,3121505),(1552,309514329740872988888255602720),(1553,65289853400927223680278664),(1554,138554573144173),(1555,15168397525),(1556,1117015317832646776),(1557,37782326455726625052336153),(1558,14899724463),(1559,70730351788228314702241939),(1560,113262516986019),(1561,107212988154007),(1562,1071984269830987939),(1563,927844338582708382),(1564,12544240887017348177993),(1565,119860459299015),(1566,8633941019887496151101),(1567,2292184664666115886695801392857120),(1568,106389051208817216626106393),(1569,860289794953273506),(1570,14020088508102268690485),(1571,959370087072440467),(1572,3449161),(1573,14899699887),(1574,71939277486232558187692190),(1575,3449113),(1576,3449189),(1577,4612194980716792586276),(1578,72846488539929276753395888),(1579,8117553787416043864223),(1580,1585390220445679633),(1581,923343489412317364),(1582,106115557154982),(1583,1603340847951945733),(1584,1076488965346123938),(1585,136347026006057),(1586,104465886896278),(1587,1491065),(1588,12482723895),(1589,12483739706),(1590,111225344864161881848815657),(1591,104465954169001),(1592,3121521),(1593,37783101322573159686864956),(1594,37783101322573159686701104),(1595,37783101322570960462118960),(1596,38884219222964518018771058982474383419),(1597,1058450378654703779),(1598,8781708649256550088871),(1599,14899724399),(1600,559612675604581568353790091422),(1601,14228570196),(1602,1711436585126076507),(1603,855787295844130979),(1604,60755311598650549368701076),(1605,130857454584003),(1606,102266795909178),(1607,990910679572709445),(1608,14020088508102268952667),(1609,15704965226),(1610,14227767351),(1611,986405430141468826),(1612,1711436585461702716),(1613,11363757330148387692569),(1614,1067481766225600674),(1615,5111617862939097015059958827761684),(1616,855784546259722390),(1617,8781708641010212880551),(1618,846777347407716521),(1619,130857655910566),(1620,129758144454863),(1621,114857103286218826661691484),(1622,1135019818925662388),(1623,1044959371988590750),(1624,96717644530288698296016921),(1625,70730351792736862400454846),(1626,8633891473697612832933),(1627,16107618416),(1628,122605748281490),(1629,15772328131),(1630,1085496718450770122),(1631,15772303523),(1632,9298240005718681542853),(1633,864790092891062333),(1634,6863004037123065208978),(1636,8634085152667758051421),(1637,106389051217826614904102937),(1638,1053967122341511371),(1639,122607761555607),(1640,13134568226422340067405),(1641,1085498367248244934),(1642,8191340772507713486999),(1644,9187415407944057520296),(1645,105565330792512),(1646,124805845237800),(1647,552187756521978180129649016978),(1648,959372835851509917),(1649,1116999372430917778),(1650,2292152470062705267505270049783812),(1651,990909029500002451),(1652,8855301938875063902272),(1653,96718677547955176495046704),(1654,8560293671679284551816),(1655,9150593986731625611357),(1656,11363649248705535975465),(1657,16039886934),(1658,1008926177526276180),(1659,981883681323606068),(1660,12544240887017079742541),(1661,911158025053409143213663985705),(1662,123159932862559),(1663,1585320401457315857),(1664,2629947),(1665,10219838514597906743300),(1666,762647233610817463778347548773),(1667,131953610063959),(1668,130856783405239),(1669,96718234826099056934559785),(1670,132043018340425329124535490640242781765636),(1671,123159531028569),(1672,1589821251902939204),(1674,96718234970215894344867865),(1675,14020088504803331416149),(1676,1711499815500619836),(1677,106389051217826065685258313),(1678,12987449133546267705432),(1679,106389641527148872808865817),(1680,131949516365910),(1681,1116958683990401093),(1682,136901614280841),(1683,128657827389637),(1684,107598382910851808959569961),(1685,812120101089506725772176728089),(1686,136903694655657),(1687,96717644530287048760139807),(1688,864790092890742843),(1689,29319587364915352709799961),(1690,1445724207110955067),(1692,9298158932676165722259),(1693,120410684645538),(1694,7969952822025031721107),(1695,927840490963058740),(1696,792319407653467451461401509913),(1697,98966449619093),(1698,1071980969417171119),(1699,65288857276735698156839048),(1700,756671265435885608),(1702,12765583799854018551837),(1703,1116985074618605673),(1704,96717644530288698228908057),(1705,15168397459),(1706,864793395117137981),(1707,9298212978621948969053),(1708,594281344819634415148780257416),(1709,9335119976469209170122),(1710,309514329740872988889262284853),(1711,309514329740868485289634914357),(1712,136904768421977),(1714,554634920701109858978455003177),(1715,9298154414233064259756),(1716,1058450378587496602),(1717,656142376997500772385088995332),(1718,309514329740872988887852949536),(1720,9298154414233064259749),(1721,13624737989),(1722,96717644530288697490612249),(1723,194072191795292),(1725,1067477920552427668),(1726,1116998264529788969),(1727,7971749568271295158981466295238660),(1729,954870333856481429),(1730,1896074823731028004),(1731,1657386792662138897),(1732,1067456477927940244),(1733,13624737991),(1734,13134590746069744132137),(1735,1013430327178862740),(1736,96718234826099057001693231),(1737,1715923141249425482),(1738,1116961435118608493),(1739,111225787599531549473415248),(1740,623996742056138886410910236740),(1741,8458326894790435264605517922500709),(1742,1134975281523138629),(1743,13355951676603929239626),(1744,1085496718383661222),(1745,1139515171880214698),(1746,1121496923871936648),(1747,8117540287063797440665),(1748,1927017100693637863179502787624964),(1749,136354676752504),(1751,309512516130751096919064748057),(1752,1121500773102297254),(1753,4612167960768899620909),(1754,1008919577906888800),(1755,103366643867818),(1756,1008908033638965337),(1757,96718677547953526690521113),(1758,3023205),(1759,8855491097757337100342),(1760,15532644956004581548073),(1761,918840439003750548),(1762,104466155413658),(1763,12544200349122673680409),(1764,12544222869319833788441),(1765,65288783480752204265234568),(1766,16644563119),(1767,959370087072440473),(1768,1121513417821560985),(1769,11363487116369768685587),(1770,7084410014100092207259),(1771,1008928924963709084),(1772,7121267470700773654676),(1773,13577312604388730855503),(1774,1121515067961434281),(1775,309519165960682802767305826377),(1776,8265096208206829166646),(1777,1121524414145945794),(1778,15973728319),(1779,240188780772717486579781115929),(1780,1049463522445557957),(1781,554662426678488025538321612936),(1782,7859141737248313286809),(1783,120410684907682),(1784,124808261599429),(1785,121510733455532),(1786,732894659248564768110910160932),(1787,1878069771674411100),(1788,1661887643107762212),(1789,72846340790327503502999688),(1790,990912328102273171),(1791,13134590746069744394313),(1792,16912924796),(1793,14020088508102268952661),(1794,623989487468050383928588173436),(1795,1711436585125814331),(1796,986399931912011934),(1797,106389641527147773230243913),(1798,8781519478279179157673),(1799,136902688022681),(1800,990912328437940386),(1801,94569275646117),(1802,990912328840544404),(1803,1139531116543770772),(1804,940942031044051750304210550885),(1805,3121473),(1806,102762421346445566719729737),(1807,37783101282031964866912297),(1808,1121523865732178089),(1809,136903694680233),(1810,75263491403740715653734536),(1811,111225344864161882050142255),(1812,1445724206037213237),(1814,39216972425023949205077171292744253602),(1815,12544348970109601751060),(1816,1711436583985127484),(1817,176480005750844),(1818,37782916652445147639250992),(1819,309519166034519324153791029289),(1820,1080969476504428716),(1821,188188648259570457581031858180),(1822,1121528812662096025),(1823,1085491768500674718),(1824,9298240000219713241181),(1825,1071984268488851614),(1826,932350688801276086),(1827,11584848046354197815322),(1828,132505044328614),(1829,4827795385799951104115667908264098),(1830,8228243272802927886523),(1831,4868332967303522188213834308927634),(1833,116012369821862),(1834,8634062630276407222431),(1835,4612181473217049231402),(1836,136353267695774),(1837,1720515),(1838,16040312983),(1839,12349530287),(1840,9187424405246566531220),(1841,594281948839714265106926649428),(1842,14056905430107817418793),(1843,616566079247587108063962054818),(1844,5030631863653494694638757029068826),(1845,8560307176980138705054),(1846,623996742056138865518041350170),(1847,113263121064133),(1848,128106930692293),(1849,5111781310923889586323798633201690),(1850,940910601334190783687191593080),(1851,837768498012176421),(1852,579423041886100376784526074018),(1853,94909827262544455701856282),(1854,990912328437612690),(1855,136354408915118),(1856,614085967448973810198726082741),(1857,14020579443897663463516),(1858,14020390289410685173852),(1859,8707723493685574607012),(1860,16644432039),(1861,71938096881095543866368166),(1862,8191340772507579359426),(1863,7600896323567142273179),(1864,1013430326977437892),(1865,623994322212008072021699067996),(1866,5111781309109246505329742948139128),(1867,104465886994582),(1868,8634067138824709382298),(1869,66196547819683041766613139),(1870,8117553796212875280533),(1871,76472638723906814787092635),(1872,8228198220861722239142),(1873,15532721495754683097124),(1874,1062978718233108643),(1875,11585118260682169860122),(1876,8265096218101628436561),(1877,131407344656581),(1878,12544200349672429494301),(1879,124258102927529),(1880,846777347407683748),(1881,940906972490453379473411375169),(1882,9298167936026860560442),(1883,106663500800151),(1884,111225787599531549674766384),(1885,999919527893991621),(1886,8302025742199402438809),(1887,114856808354493030586097756),(1888,927842140230459543),(1889,14020390289414376366172),(1890,75263454537274165730443410),(1891,9150449850652828827709),(1892,1715930838636208196),(1893,4103490942106170476107750607369269538055127049),(1894,6490965342422546231178928872407093),(1895,104465954169007),(1896,8117553799512148492474),(1897,2924897),(1898,67103463590368790980288686),(1899,107599010113662765448470569),(1900,986405429537317021),(1901,70125667467950870230540484),(1902,9298167936027800084552),(1903,41875225622210118322929122830229217374),(1904,2810212436533122768864989873028577424567599251),(1905,999919528095088794),(1906,11585118262331840045098),(1907,124259512475810),(1908,9150593987286146654297),(1909,873798943896707223),(1910,8080633281519486935193),(1911,7464521016093097188125774514569320),(1912,8117553797861740028051),(1913,11584848044704527540250),(1914,126037305911864475790409829),(1915,1139540462862434485),(1916,1441187619047669777),(1917,8191340774156175630495),(1918,67707668191693884584075357),(1919,940910600448620948668271771720),(1920,1071985918628880557),(1921,318541185957249133802845670171244460490898),(1922,1585320401323098129),(1923,1139531116745236676),(1924,8634067138824910356628),(1925,855787295844196525),(1926,8117526774615043907737),(1927,39881586512052321653130922690618368094),(1928,954876382378442836),(1929,8117526774615044030617),(1930,8080606256072827879579),(1931,66499000712091072300875962),(1932,549711876443393908779894685852),(1933,6490995062655264653182021673615385),(1934,114857251031325798861062230),(1935,3568538496863224864022954743634499631648800804),(1936,14020390286112150356027),(1937,1121515067961319577),(1939,940910600817609879935061016701),(1940,14020390289410685239396),(1941,66196547819683041766604948),(1942,113261375897700),(1943,114857251031325793156112470),(1944,614085967190705876870083313812),(1945,623996742056156899709505953912),(1947,1085495618200592559),(1948,71637046152936537535758494),(1949,14020606465495427686492),(1950,7969853728537095381128),(1951,76171182131347190535807180),(1952,8781708649257691111597),(1953,9335047917223487643817),(1954,623985859952658728897794498712),(1955,130856783372463),(1956,46527848185438149705185388758982918166),(1957,76472749431399451878441118),(1958,623994323982949552891488075886),(1959,1076488967493869762),(1960,46527523637167885485150476973384351766),(1961,46527523637167885263735504893341138966),(1962,1117005970239119480),(1963,309517654766546325379436159044),(1964,106663836426386),(1965,518627549466075408571125396131867412332580),(1966,911181903994965917928767979572),(1967,99517682000020),(1968,7158165462447820128407),(1969,1121520016971964612),(1970,38884422113922013292942183907135291538),(1971,9298240007367345021140),(1972,115154353768900026979328041),(1973,100066833129512),(1974,1080992565509857332),(1975,70729244807920410675757142),(1976,579413973687899006572616859706),(1977,554661217752677431302473564222),(1978,136902687924377),(1979,594275298567006647295790243896),(1980,37782916828106974120386619),(1982,927851486079336520),(1983,810731500172943415),(1984,34156213169750182262906953),(1985,594281949282472158266152099904),(1986,1080994218401947820),(1987,42041703724425277677364306200268996763),(1988,106389051217826615440973855),(1989,106389051208817217095868447),(1990,1441187618913452049),(1991,927841590474686551),(1992,41875428505733322018336818417497489440),(1993,93094372344652875566645301),(1994,115153763410032676957593625),(1995,128655075131479),(1996,106389051217826615440678937),(1997,927837191622869129),(1998,275402448033332739016036784511001556278659608018952220),(1999,792319408243907378657047683097),(2000,8633932013241286017178),(2001,940892465159230023203325444161),(2002,115153763279410692893253657),(2003,4612100382582213353492),(2005,9298226471827102138524),(2006,103915929796773),(2007,1080992565644075062),(2008,76473265944734366996922555),(2009,810740296265965623),(2011,940910601039015851412919058528),(2012,33234472838802972583746236523838185530),(2013,4868352771321393406830600757952648),(2014,9187406390848056967318),(2015,107603253436822848663191637),(2016,762638771867976949219611312224),(2017,6198790609240446009377),(2018,5679698665209537801720185896837142),(2019,14020390255874372501568),(2020,72846340749794557503545480),(2021,30226023524740091458338844),(2022,12886392896),(2023,13825990843),(2024,594269254011749593642162683924),(2025,812161209954471480855186022470),(2026,127558517121227),(2027,136901949841577),(2029,2676407966671268462611742643143145828472283298),(2030,999920078253842627),(2031,841866934382196247516467404854),(2032,9187415411242793730216),(2034,304924906006038552104914172768616855306260),(2035,343041848134871161424024098687730978324500),(2036,1044959373062463650),(2037,574469769870617971911373930660),(2038,113813078073507),(2039,1058466322848374947),(2040,1121513418693976233),(2041,123157516910679),(2042,15033876576),(2043,107603253247640871813808192),(2044,1121524413072072870),(2045,72544183117894342329352278),(2047,75263749824808528268181689),(2048,309519166034519324155938832457),(2049,1085495067370872990),(2050,8633932013240480686234),(2051,279806791370705704411621400617),(2052,72846562326917117067632816),(2053,127558517121219),(2055,4612194980716792545321),(2056,8191340772507579375813),(2057,122610244935854),(2058,6198790591647723200536),(2059,3894638629537421891186809117278261),(2063,30907958656330362181456535237222014996),(2064,594281343638898667696608845960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc03c87691915 0x1e842a68dfd0206 0x31629685871ae6 0x40e3b887951981) (w 0x384406d8e6f0189 0x1e7c3d085871cf2 0x153440c859f008e 0x6c6b9879d0206)) (q (w 0x3ee452140c58a5a 0x3f347fa882b0bf2 0x309465b829b1276 0x2bbc4a386210f2a) (w 0x18d43ce804701b6 0x206409380c50ba2 0x167c2a685510736 0x1e842968d730206))) (q (q (w 0x6c3ce879f0742 0xea413a837a8037 0x1db407240c58556 0x1db400d40db8036) (w 0x15e45a2821281cb 0x23844568bbb035a 0xa446988a1112e 0x21e400a8831002e)) (q (w 0x344330890310f6 0x161c1aa8aef0eb6 0xa65eb8a0a802f 0xff2081cbd7142d) (w 0xdfc3ee82758356 0x6fc11e8ad1106a 0x230c77c86cb0466 0x23d442b801f0872)))) (q (q (q (w 0x2eec6cd85a518a6 0x145c2e4871306be 0xa6e5eb8a14803f 0x7a15dcbd71425) (w 0x40c14d82bb0d2e 0x38047e88fcd0052 0x17643ad83c7092e 0xd2c1908d431a72)) (q (w 0x6c18383a1002e 0x176c3d08f07184a 0x37cc12f855b015a 0x3d8c06d80e50aaa) (w 0x113c43e40178a5a 0x26ec4848bd70e1e 0x7c57e8a5a803f 0x17fc60d88cc803f))) (q (q (w 0x2ab450e85cd0a2e 0x297c5528a711406 0x8243b5801f156e 0x2b1c1a980cb15de) (w 0x30942ed80ad002e 0x39478385550ab6 0xe843d080db1896 0x161c7b1801b060e)) (q (w 0x33a00bc79d0a5a 0x7e65b8c2515de 0x1184014c1fd0d1d 0xc843c580110012) (w 0x18dc00f86b10696 0xe843d086210c6a 0x3c1c00b8f630036 0x14b407285550bb6))))) (q (q (q (q (w 0x161c3308f64803f 0x33e29680d10eb6 0xc846a180111821 0x1e8400f8781019e) (w 0x156c4bc80170742 0x14b407285550c06 0x22b480f887c803f 0x1d6c3308cdd11a6)) (q (w 0xd4c0658aef0b0e 0x176c056801f158e 0x3c1c2aa855b184a 0x6c3d0852d01ca) (w 0xaa200bc79d002e 0x18146f887050446 0xdc347401f8c06 0x37f4154878b0cc2))) (q (q (w 0x18d431b8e6f003e 0xde29685871ae6 0x33e00d80170ed6 0x36e330900b1da9) (w 0x1dac0678c4b1d1a 0x5c6b9801b0a5a 0x7c7ff40cf8f3a 0x35cc31a86371cde)) (q (w 0x3aec00d8017019e 0x5e3ce80170a5a 0x6e31a86371cd5 0x5c00fc52d15e1) (w 0x161c1538e66802f 0x2d6c23081b30d12 0x1c9c32f83250f02 0x30440308bdc819f)))) (q (q (q (w 0x2822072ccd50972 0x288452b89ef0616 0x3ecc5714103946e 0xe6c2aa429b946a) (w 0x390c1b781471c9a 0x18d431b878f0f16 0x161c00b859b0d5e 0x122a15dc01f0a5a)) (q (w 0x180c727852908b6 0x1362185c52d0aaa 0xc2c22180330072 0xc862968c2f0617) (w 0x3d424885530155 0x1ec7918221028e 0x342464582091fb6 0x1fc398845d08d2))) (q (q (w 0x7c15d8c4b0642 0x1e74483852d0b0e 0x5c2cd86af0f3e 0x2f3c08b8fe681eb) (w 0x2b429484951a4a 0x15542ad85db0c06 0x45e183859b0a5a 0x27d2110ce770ce5)) (q (w 0x31ac5438a0f19e2 0x260450f42bb8ec2 0x31444208ff70576 0x2b8a15dc58b11e6) (w 0x297c51a8a4b0792 0x383c79182bb156e 0x241c18380ab199e 0x15642ed842f184a)))))) (q (q (q (q (q (w 0x88452142bb8b36 0x6b42bc8d6c8443 0x27e44fa89cb13d2 0x277c0d68a9c8643) (w 0xc8415c8403201e 0x31443e58221070e 0x8862c588f311f2 0xc866788b2d1b19)) (q (w 0x2acc5568a4b143a 0x3a4c61282211406 0x295c67485a48443 0xd0c749822114be) (w 0xc1c15d8b6d170a 0x17142ed842f0c42 0x309408b85890ab2 0x166c29686af120e))) (q (q (w 0x8842c380788443 0x1e2c72181170886 0x241c3d086350c6e 0x1e7461280f50f3e) (w 0x5c29686af0f2a 0x1abc2c3830a8443 0x28da15dc59b0a5a 0x21047ad87cb1e3e)) (q (w 0x162c5fb81d111f2 0x30941df8e011d0e 0x403c4f6430b8e0a 0x23b43e689151486) (w 0x27ba1aace011d06 0xd5452f8a57201e 0x47465b830b1fe2 0xf1c3ea868f08ee)))) (q (q (q (w 0x5b439987c1185a 0x37cc15d81430012 0x3942ac81270bb6 0x10bc22185891822) (w 0x241c18387a1022e 0x1e7461280f50f3e 0x14b42cd86af0f2a 0x1e4a08bc221002e)) (q (w 0x1e04234811d85ea 0x1e8411081170e62 0x3d400b89070d5e 0x32c409a89d0802f) (w 0x1f343e58bd1072a 0x3acc47688f91eb6 0x5a07acfe51fea 0x1ed200bc52d15e2))) (q (q (w 0x77450d41178c5e 0x4d6628866f011e 0x2aaa0b6c08f1545 0x300c5374221811e) (w 0xaee09a88cf011e 0xaea185c08f1569 0xaee0b688130572 0x29a454e82b113f5)) (q (w 0x2972158c2bb1556 0x2bbc18582b1011e 0x1a2c7d881fd0dc6 0x390c03c8661195e) (w 0x1574065852b0f16 0x14ec31780170a5a 0x3a0430286350c6e 0x16bc29681170c0a))))) (q (q (q (q (w 0x45a158c0170c5e 0xac47834117802e 0xf5c7264117822e 0x32c4dc8e7e8563) (w 0x14b470a85550b5e 0x18dc29d80170c5e 0x32e08b82b10c6a 0xb04293900906f1)) (q (w 0x37cc30185c50486 0x2aac3748ab8822f 0x81c08642b19562 0x38542aa86a30b5e) (w 0x1c74721878f022e 0x18d431b862f0196 0x4002065c0170a5a 0x2ad45558ab90d2e))) (q (q (w 0x4366128a6f1546 0x45e7ea86631cf9 0xf9c3988efb0ca5 0xaee62582f11a12) (w 0x2eec34f813511e5 0x2aac55c8a010562 0x45a09aca6f1562 0x1a8a08bc5d115ea)) (q (w 0x5c06582bb8576 0x36a01bc0370197 0x36e6258e8d1ae6 0x37c403c8147192d) (w 0x1c741548e431916 0x18dc01b90031cde 0x32c6b980db0c6a 0xe8c3da40378a5a)))) (q (q (q (w 0x180c30285c50486 0x14b472d40cb9be6 0x3c2436a855481b7 0x32c06d8079028e) (w 0x251c317852d07d2 0x39fc00b86370c6a 0x3abc8094243802e 0x39c41118de9122e)) (q (w 0xdc00b86bd0486 0x90e00b82bb0c6a 0xa8c25c8e811959 0x1d3c0a38dfd0446) (w 0x5c29680790f4a 0x5c06d8e7f0f2e 0x251c31780370486 0x393201bc6370c6a))) (q (q (w 0xbc463340db87d2 0x36c61482438ca6 0x5c31a8637006e 0x198456b800c806f) (w 0xdc00b82ba81b7 0x4d60478134806f 0xaee31a8637106d 0x385a01bc01f006d)) (q (w 0x242c20d84231d3a 0x5c22583558a5a 0x108c78b435f806e 0x1c14757822308c2) (w 0x5c31a852d0d7a 0x38521afc03706be 0x37a45c480790daa 0xdc00b835f0cc2))))))) (q (q (q (q (q (q (w 0x18d431b89470c5e 0xde600b8e7e86bf 0xd7e00b835f1cfd 0x2a8c55a8ddf1571) (w 0x30940478a6f151a 0xd7c1d0c5db0c0a 0xd7e00b862f0c42 0x280452488531435)) (q (w 0x23c5588aab1572 0x5941858413060e 0x52437d81fd0f6a 0x175c740868b1c2e) (w 0x106c584829f1d3a 0x2c0c0089013195e 0xdc296801b0552 0x5c31786370c6a))) (q (q (w 0x24044f8429f86be 0x1a3a1d1ca4d1446 0xde439983a99d12 0x18d414f866108c2) (w 0x1a3a14fc35f002e 0x1ccc0fe868b08ce 0x18841d0829e86bf 0x52214fc0170c5e)) (q (w 0xde6111839b0e16 0xe8604787a51d29 0x441bc83fd9d02 0x1ab431b80370a5a) (w 0x5c317829f0f2e 0xff629683fc86f3 0xa7c3cb86ad006e 0x88a209c0170c5e)))) (q (q (q (w 0xde61bc8413122e 0x2d147418d051559 0x6ac6864413907e 0x1be432286431f16) (w 0x23cc47b8c510f86 0x2aac55c8a5d1d06 0x270c5378a8d1546 0x1e94047893f1306)) (q (w 0x39fc227cabf050e 0xde42ed8df304be 0x18bc31080370d26 0xde614f8797002e) (w 0xd5c2d781650235 0x155c0a484cb1d02 0x3a742eb841b040e 0x19846578c8b0d16))) (q (q (w 0x106e024852d0022 0x106c1d4c4610751 0x5c317835f006e 0x1c741bc8e430f4a) (w 0x119e14f86370c6a 0x29bc555869f1401 0x37cc12f844f011e 0x390c1af84670bb6)) (q (w 0x18d4310803706f2 0x1c7400b862f0c6e 0x1d6a14fc29f0f2e 0xdc5d287930cee) (w 0x14b414f85d11ae6 0x145c1c58c7286f3 0x2ad455c8a491436 0x30940478a6f1546))))) (q (q (q (q (w 0x119e5d28792889f 0x2ab2241cdcd1859 0x124655b8ab31b3e 0x346461e8b071e51) (w 0x30945a288bf0922 0x30b41ef87b48997 0x17ec5c886a28a4f 0x5c14f83790c0a)) (q (w 0x436047810c8a57 0x18142fd852b0e1e 0xde600b83790bb6 0xff600b879707f9) (w 0x1bda295cf370d45 0x176400986610846 0x1fc0c983ef1822 0xc0688f308a77))) (q (q (w 0x3c1df8e2c8aa3 0x301c1f88f030aa2 0x37cc301852b0a76 0x1d3c11183fd0c0e) (w 0x1ab43d187a50eaa 0xde438e87970e9a 0xa7c01b80170a5a 0xff675f8e0086f3)) (q (w 0x2adc5018bc114bd 0x2ad48008ab88a57 0x14ee0478a6f1546 0x1fc0318e5b0971) (w 0x1e5c3cd8f4b1f0e 0x14b42e88d730ba6 0x198433180768aaf 0x162c03880768b17)))) (q (q (q (w 0x19de34b8aaa80e3 0x1b560478a6f156a 0x155c233870f089e 0x14b42e88d731d02) (w 0x1c7401b829f002e 0x17446b98ba50f26 0x113e14f80370a5a 0x2fa40938e9b1cd9)) (q (w 0x2ae22abc52d0bb2 0x29bc55a8aab18a6 0x97414281d1011e 0x1c142ab8fd50cc6) (w 0x3c4a28e2c84bb 0x1ec3318fd48aaf 0x390c12e855717d2 0x101c204840b01b6))) (q (q (w 0x1c1429387b507c2 0x1e4c1e380170a5a 0xfc43c0835e84bb 0x2d2c19f8f30880f) (w 0x17640c98ba1080e 0xdc00b852d19aa 0x155e14f879306f2 0x7fc72184fd0d1d)) (q (w 0x101e3c9840707da 0x155a37bc07f0659 0xde437b8037080e 0x1a3a2abc52d053e) (w 0xfc43c082a708c2 0x442a887218f26 0x1c843308b028aa3 0x390a390c7930f02)))))) (q (q (q (q (q (w 0x154439083ed1e06 0x1e9437b85570742 0xdc296879304ba 0x176c00b8379053e) (w 0x113c30286031be6 0x15463508a6884bb 0x1c3c38e80170219 0x113c30285db04ba)) (q (w 0x1c3c38e810c84bb 0x9748088e8d1916 0x14b422785db0c0a 0x4361bc829f002e) (w 0x97652e85f91465 0x7fc0478ab91492 0x162c03884230d1a 0x28045e08a5c80e3))) (q (q (w 0x1c4577808f156a 0x132c49188cd0286 0x1e9c3878731184a 0x35cc5d287930f46) (w 0x1e642e88127092e 0x14b408685fb1682 0xde414f8037002e 0x43622582a880e3)) (q (w 0x4425a8cdf1255 0x14b4086846106aa 0x1f1415d8037002e 0x251c038865f0e4e) (w 0x32f2086c6350c6e 0x1d3c36d429f8cbe 0x12d423081b30542 0xa7e393865f053e)))) (q (q (q (w 0x263414f841b0035 0xaec3e2810d0f4a 0xdc00b86350c6e 0x6e03887270cbe) (w 0x149c3da83e1106d 0x5c6f986051e82 0x2e9439383250cbe 0x924104410d864a)) (q (w 0x64c1f786db1dc6 0x1f5415386ad0e9e 0x1c6c23081b30d12 0xc945ad8e8d021a) (w 0x197c01b852d0036 0x160a00dc0710e4e 0x1264192819308c2 0x17ec3178b4115c2))) (q (q (w 0x6e29680710036 0xdd201bc8bd0e7d 0x1c6005824d1862 0xb1c11882810ead) (w 0x1c941f48792821b 0xdc448d87888553 0xb1e0058ce28577 0x194a1aac0490235)) (q (w 0x37143928723028a 0xdc61f382f11a12 0x368c7558d431c2d 0x4fc15d8d0907ce) (w 0x14b430285d10ba6 0x39ec6808cb08577 0xcd417f43799436 0x174c6a18e1487c3))))) (q (q (q (q (w 0x1acc114441b8a5a 0x10b415085ce8897 0x110c22d86610d22 0x244c70a444f8a5a) (w 0x1e224cc52d0aaa 0x12622abc6610cc6 0x10b22c1c061088e 0x13dc2eb45cf88b6)) (q (w 0xdbc331868a8d43 0x190a38dc6b303fa 0x3622264c4c9098a 0x32a3a6cef712b6) (w 0x2e7a065c01707d2 0x37643da47558aae 0x1c23e2c3ed0afa 0x2dac00347d59192))) (q (q (w 0x27c15083051466 0x1e241bf8ae51706 0x29747c2831f035a 0x2b42eb83af13ca) (w 0x3a7c2b5859d0f36 0x6c2968f071c2e 0x30a41f48a1b151a 0x3eb461b47d9802e)) (q (w 0x1f7644e871b00e2 0xdfc46188f517e1 0x8cc24b83770d96 0x204e5c18dfd028e) (w 0x6c3ee844f0f69 0x30a41f486370c6a 0xfa455c8813002e 0x2aac55a86e51852)))) (q (q (q (w 0x30a43ec8733002e 0x5c0478ab11546 0x192439c8402889f 0x230c3e188570d86) (w 0xb644218845107e 0x125c1c0831f035a 0x2b474e8a5d13ca 0x385c3cd856b0b3a)) (q (w 0x188400d852d1092 0x1f6600b8ab11492 0x28cc04f83ed0609 0x1c6c0fe87611c2a) (w 0x5c5468c290036 0x31446c68a010e66 0x113c3ec8e7511e6 0x2ad43728aa31852))) (q (q (w 0x23c5558a1b1562 0x32c614444f802e 0x2f1423a40cb802e 0x3a1a3ecca8d0f6a) (w 0xefc519851303a2 0x1f647aa83ed14ba 0x28040658a490716 0x23cc62888411b1a)) (q (w 0x181455c87051776 0x18d422785db1be6 0x286c5588ab51852 0x32e00b808f1556) (w 0x194038827f186d 0x18d46fe813f113a 0xf24519444f8c6e 0x1a3c1c08379040e)))))))) (q (q (q (q (q (q (q (w 0x11cc2438a5d13ca 0x6c424879b030a 0x16241cd81271436 0x5c61487331492) (w 0x28041198e0c88e7 0x1f346c68ea70f6a 0x23cc47683c718a2 0x11cc55c8e751ce6)) (q (w 0x2a8c55a8c290e66 0x29240938a1b1556 0x111c693839b089e 0x2ac4065801b0886) (w 0x8aa239c017011e 0x1a3c0e8848788ee 0x314415f81fd0ce6 0x403c4798a010e66))) (q (q (w 0x2ae438287770446 0x11cc2ed8df30c0a 0x30a400d80cb085e 0x2ac45558ab50dca) (w 0x11d2065c017011e 0x1c6c6d5847d040e 0x14b477885550e66 0x23c00b8c29151a)) (q (w 0x3392239c0cb0036 0x19140d481a38346 0x2eec47b87c30c86 0x37cc302825f1572) (w 0x3bb44f284730bb6 0x24fc310801b1dd2 0x2a8c55a8ab11306 0x23c61482871556)))) (q (q (q (w 0x1c220d4c0cb002e 0x1a8a239cef70e9a 0x162423985870f8a 0x30a4296839b089e) (w 0x110c0658017011e 0x6a4693801b088e 0xafc243868e889f 0x280439981fd03ca)) (q (w 0x2ae43828223201e 0x113c2ed8df30c0a 0x2aac06581a9085e 0x5c0478c29156a) (w 0xc4c00340cb8036 0x2c1468c4007835a 0x5146e241a98d86 0x3424351444f87d6))) (q (q (w 0x1744243ceab08eb 0x14b430285d31d3e 0x2c1a289c0170036 0x176c24b8ae7160a) (w 0x18040a285d30bb2 0x312c438870f0e62 0x5c55c8ab50a5a 0x2ac455585130f8b)) (q (w 0x144e0658017011e 0x19c23eec3e91e15 0x5c00d8eed0576 0x2aac28980cb0f8a) (w 0xaee00b808f1562 0x1f1429686050781 0x23c5588aab0576 0x106a15dc0cb002e))))) (q (q (q (q (w 0x5221e0c52d1e26 0x106e03084a900ee 0xe2c1e38c7f0351 0x286c55c8a491cd2) (w 0x3a7c612808f1562 0x17442e98497024e 0x32c00d80170a5a 0x108c60844a98576)) (q (w 0x5c351451389fa 0x33545a487b48ce3 0x1b0c300849707de 0x2e44411870f0e62) (w 0x32c29685270ce2 0x280447a88c3184a 0x39d44798c511b1a 0x2ad425486050576))) (q (q (w 0x23c5558a1b1562 0x37941bc44a9802e 0x297475589e50702 0x1e6c2e88185024e) (w 0x6c29686050ba6 0x2a8c25485890196 0xaec0478a491436 0x395418247c5802e)) (q (w 0x208c398860101ca 0x363429386711722 0x1f1473a88f318a2 0x2ac455a8aab1436) (w 0x14b42548443011e 0xaec065801b002e 0xc140c98e8e8953 0x19843418c1101ca)))) (q (q (q (w 0x2e4429685270e62 0x181423947c5802e 0x102417444738b12 0x32cc72a83f1076a) (w 0x11a46e182088813 0x2fa4747800f0f02 0x204e29685d90036 0x204c0a1858b0eb5)) (q (w 0x822409c52d0bb2 0x11a424984050432 0x161c28987930f02 0x13dc2e58eab17b2) (w 0x1024303854d1026 0x1c1411185890a5a 0x6c22384730a4e 0x181c3e24219802e))) (q (q (w 0x2e44755875b0ba2 0x11cc00b852d0432 0x3bc210cc01b088e 0x1d6c6d587c50c0a) (w 0x32c00b852d0ce2 0x12a476c808f0576 0x32c15d84a90432 0x32c748801a8197)) (q (w 0x6d408a8d8e8433 0x197424987a702ca 0x88c03f851d09fa 0x1744382821917b2) (w 0x18bc2ca8b410f32 0x6c29680cb0bf6 0xfb425d40cb803e 0x6d61218600822b)))))) (q (q (q (q (q (w 0x362210cc59d1a79 0x23f452b4243805e 0x2a744ef89fb16ae 0x1a744ff42bb9552) (w 0xa0c1408c18880b 0x32c3928cd288e7 0xb141d344938036 0x10ac2118492874f)) (q (w 0x38540b385d70972 0x6c29684990b06 0x80c03c44938c6a 0xab2101c5cf171a) (w 0x2da224cc22911e2 0x155c10144a9822a 0xd3c1ab811e8407 0x80e2e18202869f))) (q (q (w 0x14b400d80cb0926 0x372a249c0171cfe 0x7d43ab8357090a 0x9f411182c10402) (w 0x9347d583c51bae 0x5c1f48071027e 0x1c9431b86350f2e 0x3b4400d859d0196)) (q (w 0x110c03c8d270b3a 0x7d6249839b0036 0x1e5c038813f04dd 0xe6c06586370c6a) (w 0x4fe1f68ca080e3 0x292455c82b104b9 0x1c409f8223811e 0x5c3cb81f51972)))) (q (q (q (w 0x6c22180790196 0x1e94249839b024e 0x80415640718196 0xb0412086a307da) (w 0x1e403881f59be6 0x110c00b80cb0e4a 0x5c73f801b0926 0xb8c150837480e3)) (q (w 0xfa435182ff060a 0x4fc21580788403 0x80474e86a30eb6 0x3bb465c80170a5a) (w 0x80c0388e150036 0x80600d80cb0a5a 0xe4101c71d1065 0x80480987b90016))) (q (q (w 0x18dc31a80cb0036 0x7843d2835a8403 0x4fc37d8cc505d2 0x14b41cd8f0d1972) (w 0x1f542c480cb002e 0x6c223844300f2 0x1e40fa86350c6e 0x1c406580170e4a)) (q (w 0x39fc00d82010886 0x1e946564071802e 0x37f41f483770972 0x440658797028e) (w 0x27c5d486a2827f 0x18d431b80091c2a 0x1d5a0fac01700e2 0xfb4254420188f2))))) (q (q (q (q (w 0x156c4788fea8483 0x80c2b1835d055a 0x9043558e5f040e 0x14b410c86a307da) (w 0x44392801b002e 0x7d46f982c1001e 0x18d431b80710012 0x81c5c641f58196)) (q (w 0x32c3d281f48433 0x81c100820283eb 0x90c1608ccf0d56 0x37cc2e2855b0156) (w 0x7d477880d11dda 0x24392801b0a5a 0x32c31a863700e2 0x28cc1e4865a83eb))) (q (q (w 0x23c50d8a491572 0x120437182411f9a 0x349c3928ce71da2 0x49c09f80170f2e) (w 0x4f403282c1014a 0x6c0fa84470736 0x18d431b80710012 0x4fe06587a50196)) (q (w 0x8060fe80430455 0xab423882790ead 0x1c941f682070d1e 0x32c6f982c10036) (w 0x7d409f825d8d46 0x1c431a86370012 0x5c00d80cb0d56 0xb042398480827f)))) (q (q (q (w 0x37f4768813d00ca 0x4fc12e84470736 0x240fa87251a4e 0x1aac03886350c6e) (w 0x1c600b801b0196 0x4fe03883c10035 0x7d606580710551 0x181c0a485131915)) (q (w 0x14b40fa8be90972 0x4fc301807d00e2 0x32c35587250102 0x16741a7425d8036) (w 0x49c111426f836e 0x3d1c12e80111822 0x20439287a503ea 0x32c3cb80710a5a))) (q (q (w 0x147c76d41f5802e 0x97600682c68447 0x9f600b807108e9 0x2c12e82571b6d) (w 0x3d3c2808063195a 0x2bd40a28e0904fa 0x1e5c29685d10ba6 0x7d403880170196)) (q (w 0x37cc1b886a284bb 0x5c065807104ba 0x279212ec0cb0f4a 0xaa652e8ec706f2) (w 0x3132160c5130bb1 0x32c355852d0dee 0x6c12e81f500e2 0x122a1a7c0cb0e3a))))))) (q (q (q (q (q (q (w 0x4421bcc51f08ba 0xd3c1bc8c0707de 0x1c406586ab0a5a 0x180c303825d03ea) (w 0x7d600d859d027e 0x35421a7c1ff08d1 0x29744f28cab1c36 0x2a8c50d8a491572)) (q (w 0x1e5c1bcc3c7011e 0x176c0fa80170196 0x32c088825d027e 0x1e94065411180e2) (w 0x32c3d28110827f 0x5141b882c68223 0x17442ec8c2f1be6 0x9f475587250e46))) (q (q (w 0x1c406580170a5a 0x7d600d81110886 0x4440fa85890309 0xaa455141858036) (w 0x32cc1e38753011e 0x14b42e98127030a 0x32c3cb801700e2 0x9ba0c2c11103ea)) (q (w 0x9762968e4501ca 0x11a478182fb0ff9 0x11dc24285090b96 0x9741f682f7180e) (w 0x14b43c98e55036e 0x1c400b80cb0d56 0x162400d84470886 0x6142a6860703ea)))) (q (q (q (w 0xde43c941118222 0x1c40c285db0222 0x7d400b80cb0f2e 0x32c3d280cb0e3a) (w 0x1e4c1f48e428223 0x45c29685d3028a 0x14b400d80cb0d56 0x1c74038846700e2)) (q (w 0x174424381178196 0x61600b852d00e2 0x11a465982f51275 0x111c2048c0f16de) (w 0x214427e80811d56 0x6c78685d117b2 0x6142c4852d0ba6 0x6c06586ab022e))) (q (q (w 0x1a08bc11100e2 0x27945198bbb059a 0x2aac55c8a8d14ba 0x2b40478ab11546) (w 0x1d5a0c2c9690bb6 0x614155824304f6 0x23243ee81b50a3e 0x113c3ee81b50e46)) (q (w 0x1aac3cb88c906e2 0x37cc03880170196 0x44477681170c06 0x265402241858036) (w 0x88c0f1848f0a9e 0x2fa40a48f650a26 0x147c77686031be6 0x526303852d095e))))) (q (q (q (q (w 0x11a41a782f51e55 0xfbc603814901a2 0x6c2968f470f26 0x1c7430186070196) (w 0x1c406586ab0ce2 0x61400d8111022e 0xcc01a890e8293 0x78c0a381b706b6)) (q (w 0x31422782e903ca 0x5c46483710556 0x301a00bc0cb0036 0x1e4c3ab8e550a3e) (w 0x32c00d852d1e8e 0x19c41218f5f0e3a 0x5242218553002e 0x45c3038df30c06))) (q (q (w 0x1c400d80cb0d56 0x5e00f813f0222 0x204192865f1605 0x197c455401b80fa) (w 0x32c3d18016803f 0x2b3c0a38376802f 0x29da038c3e90f0a 0x3efc53b40c58a82)) (q (w 0x192476587488197 0x21d43e188cd08de 0x1b9421d88b916be 0x2aac53f85171bfe) (w 0x2ac455a8aa314ba 0x2aec04789c314de 0x188403887f1097e 0x18d44a38693002e)))) (q (q (q (w 0x1a2a038c7b50c6e 0x44603885571d12 0x2e0c23082a10d1d 0xfa431a81110022) (w 0x17141d7407180e2 0x1ed403881118c16 0x1a8a038c73307d2 0x45e35e82251cbe)) (q (w 0xab409fc27904b5 0x1af40fe8733022e 0xef415f8e8a822f 0x316c25c85d7027a) (w 0x1d6c2ab86610f12 0x1c435e811703fa 0x18dc4a38d3b0e66 0x19841d440718c6a))) (q (q (w 0x251c69d87330eb6 0x1c208bc6350c6e 0x1c63da81170f1e 0x29fc6028ed31bfd) (w 0x2ad45518a8d1556 0x29f208bca6f1562 0x23c08b41499d52 0x5c31080710bb6)) (q (w 0x284c6c689f880e3 0x8a08bca9f153a 0x1acc0144185886e 0x2eac4ce8e3a8053) (w 0x20bc4238cf9042e 0xae445c88bb1676 0x24fc6c681dd063a 0x1b220dac6e51386)))))) (q (q (q (q (q (w 0x230432484030e72 0x1040d68859114e 0x1264100830713ca 0x23ac478849706fe) (w 0x2e0c6fe82a30466 0x1acc38d81fd028e 0xfa439984631402 0x297450d89c3127e)) (q (w 0x2aac372801714fe 0x318c0da41f5956a 0x2aac53f85f303ea 0x2a8c50d8a8d14ba) (w 0x4440478ab1156a 0x2aec31083e90f6a 0x4460388463002e 0x280401380970e35))) (q (q (w 0x1ccc60a866f0cda 0x74a0dac9c31306 0x28044f2871b01d6 0xfb439989051766) (w 0x454070856883a7 0x2804349868f08a2 0x2bcc4468d8d036a 0x81c0e98843107a)) (q (w 0x2a3439986e50d46 0x29fc1c085f31556 0x286c5248a8d14ba 0x23c5588ab51546) (w 0x5c55d86210222 0xfb40aa407180e2 0x19b457681848223 0x2d7c45386eb0cde)))) (q (q (q (w 0x1a8208ac88f1122 0x10bc176848d0f0e 0x616337866d03a2 0x176c2858e990fc9) (w 0x22e43e186450c92 0x16b455d8621030a 0x15a20c2c045002e 0x29bc0c28451022a)) (q (w 0x25c04f81ad0cd6 0x21440788a0113ca 0x15f43da833501c2 0xfb417e8ea11752) (w 0x2aac37286a3040e 0x1c455d86370c42 0x2ad455889c31306 0x29fc5468a5d1546))) (q (q (w 0x1a8a08ac017011e 0x45434c8a010222 0x1c40478ab51556 0x446358835e80e3) (w 0x2cac72f83071eed 0x45664187951502 0x320c0c2c3371cbd 0x7d670789a083a7)) (q (w 0x18d451d81d30229 0x5c03880f70c6e 0x88e28b8bb083a7 0x8965208a4313da) (w 0x28da121c7611445 0xae45014225844a 0x23347908fb71806 0x96e5798b5f11ea))))) (q (q (q (q (w 0x2ab428b8b391ab9 0x9766ff80cb142a 0x96c47a8f2114bd 0x3094112825d15e6) (w 0x3b743ba8a70844b 0x29a45268a3913e2 0x4443ca82251416 0x28f45958c8c844b)) (q (w 0x9763ca8a4a84b7 0x19bc57988f51a2e 0x290c372825b1812 0x28d2137ca41140e) (w 0x28144de82798f2a 0x3dca13ecf751456 0x3dd413e83c90ec2 0x27aa13ecb2b1f9a))) (q (q (w 0xaa65168a050642 0x2a1c4fa8381200d 0xaa41e48761141e 0x3c847e242ab9f9a) (w 0x2d7c5a28803022e 0x2a3a08bc88f112a 0x283c54389f512ca 0x27bc6c68a56857f)) (q (w 0x223c08b8b5f1412 0xd0c07082bf0ad2 0x309472f8305060e 0xfb4347879508a2) (w 0x9bc13e82ab040e 0x1ccc31082250d5e 0x29042b68a3c844b 0xb1e2b68ff284df)))) (q (q (q (w 0xe0437283c91349 0x294454389f5144e 0x9be13782c7141e 0x3c8c13783431cbd) (w 0x8942b58d0f1342 0x37fc28b84f8844b 0x1d845118a2b13d6 0xb1e66d844d0dca)) (q (w 0x27d2166cdbd1805 0x29445438a630446 0x61408882c7150a 0x381c5b18f1c8447) (w 0x2bcc47a8c6b1f9a 0x74461285c10cde 0xa423f822d0f2a 0x3dc402834b03fa))) (q (q (w 0x5c0c286af0e66 0x17c428642c780e2 0x6b43ca8a351e4e 0x336c3b08a2b139e) (w 0x1e545a28f2e85ef 0x27641e4831b10ae 0x294454389f5144e 0xb1c63582f7150a)) (q (w 0x61431082231c1e 0x18dc07b81d3044a 0x88e03880170c6a 0x89411181f51a1d) (w 0x1c407b86370c6a 0x2aca0fac1d3002e 0x88e18e89650f2a 0x285c112c1851f2d))))))))) (q (q (q (q (q (q (q (q (w 0x18d408889fd0446 0x2a2400b80f7148a 0x9f44fe42c7954e 0x291452c8a170446) (w 0x2a9c16382250447 0x18d40fa8a8914b2 0x5c03880f70c6e 0x61468341d383a6)) (q (w 0x2a2c5958d0683eb 0x1e54612866e844b 0x774678884315e6 0x2aa450c822513fe) (w 0x2a2c52d8a4703ea 0x3dc31b863503a6 0x2bba0e9c071002e 0x45451d42c78222))) (q (q (w 0x96c34c89ec822b 0x33a452b425b9486 0xafc08b856885ef 0xc14183834301c2) (w 0x1e542288c251cbe 0xaac10383ed0d1e 0xd0c59341178e66 0x45c4d0826f0557)) (q (w 0x1a4c310827d05ee 0x45e163811504b6 0x45408b8223154d 0x1e547c84115858e) (w 0x290451b89d1035a 0x28d41c38c9e822f 0x386c78d42238ec2 0x276479783c90626)))) (q (q (q (w 0x324c7fa8223144e 0x2ac0568fcd0b82 0x1e5429a8c251e8a 0x333c399834b0e36) (w 0x26840c28c83022e 0x18dc08a82c71c1e 0x1c407b81d30c6a 0x113208bc0170c42)) (q (w 0x27d2111cf6b0d32 0x88c12dca870d32 0x18dc08a8185022e 0x1c400b81d301ee) (w 0x3c9c55b41158c6a 0x33c442088f30f2a 0x296c50c822513fe 0x2a2c0fa8aa9148e))) (q (q (w 0x5c03880f7022a 0x29fa038c6370c6a 0x1ab41af4115811e 0x5940b78376822f) (w 0x1242d48dcb036e 0x5b42f8813482df 0x4541ab816f0596 0x1d6c330817e826b)) (q (w 0xfa43cb8135040e 0x5b60478a48826b 0x45c09a87970741 0x18dc31a89471a76) (w 0xa8a09ac01700e2 0x5c0a387971dc2 0x1e3c156416f8022 0x1d5a0e9c72511e2))))) (q (q (q (q (w 0x11ec1f683a7027e 0x804115844b06b2 0xb140fe802903a6 0x5fa014cb110e4a) (w 0xa4351820707da 0x2c441b7801102de 0x1c431a81350d56 0x4d65bc87148053)) (q (w 0xac421d8f571561 0x1a7c5518a6f1572 0x4540478a6f1402 0x5c31a81170442) (w 0x37f208bc0710f2e 0x148c3ab802f09ae 0x2e0c1bb82991192 0x4fe39283e9028e))) (q (q (w 0x3840a3c4510ad1 0x22441038ba90406 0x2ae479388f30d46 0x4fc55d808f151a) (w 0x45c3558b1106de 0x1c431080290f2e 0xa6038879d002e 0x15a2038c0170229)) (q (w 0x264433811788ae 0x10dc0ed8023179a 0x1acc5008aab123a 0x270c4c1893f0d26) (w 0x1d541b7413f94de 0xf7c3ec416f8e66 0x24720bfc79b0f4a 0x74e21b86990046)))) (q (q (q (w 0x25c0bf8a011556 0x143c0ab813f02de 0x1324321864514de 0x22443e18541180a) (w 0x23cc47b8c51110e 0x2ae437385f10eee 0x2ac455a8aa31b32 0x1c404789831386)) (q (w 0x1e6c3d28abb0c42 0x2a32038c0170052 0xa43d08071011e 0x1c6750875a8053) (w 0x1acc5558b8714dd 0x83209fc65f0e56 0x3a744f280e1033e 0x12d45d985690c92))) (q (q (w 0x22344548d3b0a2e 0x29bc2308381107e 0x21b443985a9128e 0x4fc3598a1b10de) (w 0x18dc31a862102aa 0x29fc5468aa31576 0xfb43328a49002e 0x329c228865f0d16)) (q (w 0x4fe01482070e5e 0x23f401f8d6b0369 0x2d3c42b8999042e 0x774421883f15e6) (w 0x17cc1c08d7d19e2 0xae423180711436 0x2aac09f8a010d7a 0x81c1f682450d16)))))) (q (q (q (q (q (w 0x197c39786210d46 0x297455189c3127e 0x2ad401486651492 0x5c0478a7f151a) (w 0x1a4c3958d4e80e3 0x197c0478ab500e2 0x1a2a038c7b50052 0x1a8c10c8207053e)) (q (w 0x1cbc31a865f00e2 0x3a8457840718052 0x143c3fb413f9956 0x191404c817d01f6) (w 0x1f0c2a085690c86 0x23cc47b88871122 0x81c6a28451027e 0x2ae42f886a305e2))) (q (q (w 0x2a8c5468a7f156a 0x197c04789831386 0x199414386210f4a 0x1e6c1ef8abb0e5e) (w 0x1c600b802900e2 0x4fe32f86b10e55 0x24040bec38d10ad 0x197c3978a250586)) (q (w 0x28ec3ca8a81070e 0x29f409f89f30cca 0xa43d08a4f0f3a 0x29e20bfc01700e2) (w 0x614506831d12ca 0x293c54089f302fe 0x1e743328a3b14fa 0x5c09f87950f42)))) (q (q (q (w 0x38020bfc02900e2 0x61a0dac0710f2a 0x28ac4fc83c902fa 0x7d601687f682fb) (w 0x5bc2b480970ec2 0x33640d686af08a2 0x10bc1d1850b0a1e 0x3e2c60286430c8a)) (q (w 0x1f0c3e5871518b2 0x23dc47c88871122 0x5f42f88b5111e6 0x4fc32f872f050e) (w 0x31ac66d8d07070e 0x1c43ce87a102fe 0x6d431080290cca 0x27d41c3832682fb))) (q (q (w 0x294478e8a271516 0x19940da8c6b02fa 0x4fc3ca87a10f3a 0x5f60148071002e) (w 0x1cbc1038b150d15 0x354c0b7417f8cbe 0x5fc0be8d0f0d5e 0x5c01480710cbe)) (q (w 0x123a038ce7f0053 0x1e54038417d9a3a 0x6d63d088b282ff 0x10bc3e186af02f9) (w 0x20742a388f71efa 0x5fc5658efd15ce 0x6cc00a88991e5a 0xe42b6807109b6))))) (q (q (q (q (w 0x246da800b0066 0x3c4480988170f72 0x188431a86370052 0x108c5f44029802e) (w 0x4433086910a66 0x1f5c1c183fa80e3 0x120a0becef912ea 0x13dc07e417f8052)) (q (w 0x80618a8ac081fb 0x28e2101c6950aa1 0x28ec5208a43170e 0x8663688d5a841b) (w 0x295454e86e90bf1 0x88e5528a2b153e 0x15ca112c451170d 0x32dc6418e05047e))) (q (q (w 0x1243b586591276 0x251c0888721058e 0x1e543ce83ed07be 0x2e840408733185a) (w 0x88c520411180fa 0x196c2fc8a048447 0x2c9c707830715c6 0xc1c49d423f9382)) (q (w 0x28143e58d410eca 0x196c2fc88f9139e 0x1abc11f8e011e4e 0x1d84528423f8446) (w 0x2adc2fc8a30848b 0x31ac7e6823f04df 0x1abc581868f0cc6 0x30440938ba10222)))) (q (q (q (w 0xfb41ef83c701ca 0x1e543ce8c25053a 0xa9c03e80f700e2 0x5fc3998029185a) (w 0x251a088c081002e 0x1d6469d868b0d5e 0x8fe399807d0102 0x44400d8de30365)) (q (w 0xa9c0388081047e 0x5fc39980f7185a 0x6e014807d002e 0x3cb444c8f810029) (w 0x36d4006800b1efa 0x2b6454e41119e22 0x348c537417f94ee 0x9f67d789a8847f))) (q (q (w 0x80e101867714dd 0x2e1c3e784551639 0xa1e6c3890d0876 0xa1c53586e50d8d) (w 0x18a422a84f4850f 0x24d453485170f9e 0xa1e6c38287150e 0x2ac45378f811555)) (q (w 0x352450042999546 0x1014554429f98c6 0x1412151c29f156a 0x2752153c66303f2) (w 0x2fcc7b642ad835a 0x2b0c3f086c9050e 0x2ee443988010196 0x2d745af8b31117e))))))) (q (q (q (q (q (q (w 0x1d9c46e88e311ca 0x2aec10181151f06 0x1b22065c1150532 0x279437280411182) (w 0x2ac452e8aab1436 0x24fc4e18aa314fe 0x2aec0658463011e 0xd74185820b092e)) (q (w 0xfdc07080ed060e 0x7246328609097e 0xdf47d083b10466 0x5e40a28b5916e6) (w 0xf9c38787310ca6 0x6c35182f11a12 0x1060148797002e 0x1bdc3ac8c351fd1))) (q (q (w 0x1eb411340cb8d66 0x3ac41998beb0216 0x42e5b781ff132a 0x2420e0c1ff0381) (w 0x3f740f0807b1bde 0x5c5b78f430216 0x3b41f040918f2e 0x2dbc0488bbc8217)) (q (w 0x211c0c185108123 0x22c445d8c510f9a 0x37945378f811bfe 0x24fc27287310382) (w 0xe0455189c31306 0x1594279418394ba 0x1f0c5868971046e 0x210c42288c31002)))) (q (q (q (w 0x6b46998bb30796 0x2ec3c989e50e1e 0x60c300817907de 0x222c4c1893f03fe) (w 0x60e52e83811546 0xd443a8225181d 0x37fc5a588b901d6 0x1cc40e0807114de)) (q (w 0xc7c4f280bb0c02 0x28044118183060e 0x6c01485b10642 0x297400b8a7f1546) (w 0xfbc04840359492 0x39c04e407182aa 0x10dc29e8023025e 0x19b43378f8b15da))) (q (q (w 0x217462887c30dd6 0x18ac0d2840110b2 0x33e459b86ea8123 0xc6c1b088fc813b) (w 0x1f2c586810b13ca 0x2f0446688d7117e 0x1b941f787930e1e 0x5640be40e78572)) (q (w 0xfc05e8540825f 0x37fc0de87d70bde 0x31444438829056a 0x2084097885910b6) (w 0x27456987e30fa6 0x24637282b90122 0x8e45e088bd1619 0x3b9a097c6e50e26))))) (q (q (q (q (w 0x32422e8dab181e 0x29fc5bf82e914de 0x3c620bec731002e 0x5f41dd895b0f0e) (w 0x244183832913ca 0x13943988de5025e 0xa7c50080e70c02 0x2aac01a8a1b00e2)) (q (w 0x24fc17880290036 0x297455189c31306 0x2ac400b8a7f1492 0x5c55d808f151a) (w 0x1e5c18586a30082 0x1063da80358f36 0x1c60a283eb06ed 0x70415384071c21))) (q (q (w 0x24ea048c79307de 0xac43bb40e78cc6 0x5c53f85f1168a 0x1c7423a417d9572) (w 0x1e4a020c0290082 0x1394000418396ce 0x180411c823b046e 0x292435183ef1dca)) (q (w 0x1f345f98b930082 0x2ed447988ed110e 0x270c4c1893f1436 0x5f44528f8b1562) (w 0x29fc55c85f10036 0x23c5468aa314ba 0x60c1e380171576 0x38fa000c029006a)))) (q (q (q (w 0xfbc11f81c101ce 0x5f417a8e4882fb 0x18043988b91047e 0x14fc05686a307de) (w 0x2d4447988870a82 0x60c00080411492 0x297455c8a7f0be2 0x2aec01a808f1546)) (q (w 0x6014801b002e 0x1c47d0820518b9 0x2ab2020c3dd028a 0x194a0beca711f02) (w 0x14ea020c2f10082 0x1a1c26c8c25053e 0xbf42d680450cfe 0x5c19881550216))) (q (q (w 0x2e44398870f07ba 0x10435141838f4a 0xf5c00d87930e62 0x2aaa020c0290002) (w 0xcec19788231b1a 0x60c50d8c2b13ca 0x1a8c5c887310c02 0x2ad470188f318a2)) (q (w 0x17c40208a490f4a 0x29fc5468ab11572 0xd4000808f1546 0x600b801b0052) (w 0x12cc7f78f411c95 0x1c9c32f83eb106e 0xa4000801b064a 0x197c1f78836806b)))))) (q (q (q (q (q (w 0x2d92020c3250e4e 0x354c3058655198a 0x1cb403f8f410dc2 0x195417641838966) (w 0x176436e87871742 0x60c3ac821915c2 0x60e39684b300fe 0x1a2a0dec1c90411)) (q (w 0xaf47a08cbd127a 0x1a8a10cc4b30cbe 0x4014801b0082 0xe040938364844b) (w 0x2e1c50d8b6510de 0x2aac0c1878314ba 0x292400b8a7f0f36 0x12cc3708233078e))) (q (q (w 0x114422e8a6f0e1a 0x3ce455a893d0d22 0x32a47a082190dc2 0x197c112807f0966) (w 0x23c55183250e4e 0x6c0148001006a 0x28b46cf8a308003 0x8345234035945e)) (q (w 0x8364078e468307 0x2fa210cc7950001 0x1abc07e868d0eb2 0x1ee40058f9b0222) (w 0xdc6cf41118012 0x29e40a48a610d2e 0x44201bca7b14fa 0x1e7438787311612)))) (q (q (q (w 0x3dc00d80290f26 0x3e72088c001002e 0x1f0c10984390356 0x23dc5a285a51772) (w 0x3afc388869711ea 0x293c53e8a7914c2 0x29dc5398a8114f6 0x309449289a712ce)) (q (w 0x23bc51c42259a1e 0xa1e5238a431496 0xd040028c171c09 0x166878c250686) (w 0xa6618086851aa5 0x38145438c2b1429 0xd0c1a0800513be 0x2f8c6b3805d0532))) (q (q (w 0x2fa42e88cd5001e 0x118416084fd1742 0x4443d083f1078e 0x6c0148b3d01b6) (w 0x8643ce8d0f050e 0x1600b800101ee 0xa66004841b0971 0x242153c2d11c59)) (q (w 0x24600b80f70d62 0x24473083bf054d 0x1ec252813d00ca 0x174c2e88ba10532) (w 0x246382801701ee 0x24608829917d1 0x34c460b82ba827b 0x1ac42098e0510ae))))) (q (q (q (q (w 0xbec075868f172a 0x187c0ba805d0156 0x142403d84a50b96 0x2445f18d67027a) (w 0xf1c1438005181e 0x4443d083f10f1a 0x2cfc6878c2501ee 0xa459e80db0f3a)) (q (w 0x5c000801b0432 0x4f634b85c8800b 0x29e40a48a61044a 0x3dc0028a8114fa) (w 0x1e7461287a1002e 0x2efa002c2190002 0x176c2e880911fda 0xa459e80db000a))) (q (q (w 0xfc43c6879d0432 0x3dc00d81110f42 0x31e2002c0170002 0x2a0451d8a7d044a) (w 0x217c0b28d468123 0x37fc55b40db8baa 0x3f4c7418eff155a 0x221c579887311e6)) (q (w 0x343c04885411112 0x7b417480ad0bb6 0x2f8c12c8d67039e 0x1dac024830101b6) (w 0x4ac22886930ed2 0x8147f68c0f0a0a 0x14cc29a883700f6 0x86401480050eb2)))) (q (q (q (w 0x1e841f8878d0f3a 0x407b801b0222 0x2cfc7f04005802e 0x390c3ac834f167a) (w 0xfc400286af1156 0xa43d0879d0f1a 0x400b80f70036 0xcb2002c1110432)) (q (w 0x1e4c1f7807f0e82 0x3cf448f80de8123 0x1a247ac87690ed6 0x2c2c23080490d22) (w 0x2443ac85330a6a 0xa43c983c7032e 0x1e8403f8219002e 0x36e000879d000a))) (q (q (w 0x14ac77783870351 0x3e0c61284cb119a 0x52409e8a6081bf 0x4465408a7d14f2) (w 0x9f42fc817d1565 0x4ae612826f184a 0x98209ec9a91461 0x2a1c5318a8f0d2e)) (q (w 0x24a44b58cf31516 0x132c4528f050ec2 0x4ac09385d9092e 0x4441438f831fea) (w 0x1e840bc80f70052 0x1c3c09e8d0f000a 0x1e7410c8c2501b6 0x3e0a0b2c0170002)))))))) (q (q (q (w 0x125c11180370256 0x3ad42e98819024e 0x3dc01481650bb6 0x309400287a1002e) (w 0x1c3c10c80010f3a 0x2424702403781b6 0xc0c1a183411d26 0x1a1c1608db10322)) (q (w 0x30940888f830052 0x1c3c00b821901ee 0x59600080050f42 0xa9c0bac6b11c41) (w 0x1dc216841b00ca 0x2d4c632858b077e 0x1c140c881430272 0x4e472d8c108273))) (w 0x1fc07b801b02ca 0x2cf400080050f42 0x59600b82190052 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644833499),(1,623988580810597178802177482905),(2,128657894629534),(3,693275741697957414579277602836),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1794261),(13,15034179759),(15,8781708652555017765022),(16,106115422937257),(17,2048711556803578913924463196241926),(18,1711436584656052269),(19,2048733840631423137338152290746374),(20,15034212571),(23,15906611389),(25,106663500726409),(26,109416642166221696641089590),(27,8634085153223218888886),(28,109414427410578),(30,29319255323512129057988617),(31,145140366901257),(32,1058467972048674990),(34,11275534473),(35,13423018121),(36,13423149193),(40,14610163604140780027908),(41,1711436585125765173),(42,113263322398919),(43,1711436585461653596),(44,129758144192687),(45,14020088505352482988085),(46,9187325324954648723604),(50,13691617436),(55,14942214005766452543494),(56,120409141239967),(57,14056981969857986076708),(58,959366237774971033),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,11806208974138999431207),(66,4612194980717128228937),(71,121),(72,75264413975154125165969567),(73,106115154387110),(74,842274297670344867),(78,32342603052375556594769997),(81,37782916828106973918961705),(88,11363464596172608577555),(91,4828646273487268707177574572442548048733716484),(93,824251651682721945),(97,10182836931263069331474),(98,102766959763404405464563732),(99,10182981059645553156114),(101,71939720343216459254931615),(103,5050901890231193672674157935411382),(109,1071985369208807624),(110,116558635663509),(111,23021327195927062515322745774302998873958425116731),(114,579423041849166354041236045975),(115,1022418282630938772),(116,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,12053408591635491845305698617351467941857308569860356237099052),(123,136903896236219),(126,594281344819616400200514977928),(129,475425196851623688948457283648),(132,860287595661549730),(133,855784546662342809),(134,596759038582046463027678879880),(135,8117526774614708134039),(136,5111761499046746148053551399272532),(138,16644735060),(139,6937391249767489132686006022586390),(142,1071978769521500327),(149,23021327195927062758731466847685909561302485262362),(151,279806791481548300089664331817),(154,14056981987452252758084),(156,1544941851038690056650471284736177249819880159059519987867),(158,594278926525201258426628145206),(159,136904969674921),(163,12618469214426132832278),(164,8855446078258770772049),(166,9335034398176925941915),(170,104465887043753),(172,11806208975238511067165),(173,132507191459991),(174,113945723119687133609558057),(175,106389051217824414873919509),(176,8781713157805590405283),(177,130869614444426742494085140),(178,39881687948866395248421693258487750748),(182,16644522042),(183,127556839137426),(185,9298023808193998979221),(186,136904365760681),(191,1008922878186094661),(193,812161209585482556190835130426),(194,136901480063151),(195,96718677764131257345040425),(196,1072084487135500449676905406486),(197,927847638929694901),(205,1053964920901877919),(209,18777313034753681551416683047986184196),(212,594281945629611461525507751996),(215,114912388505794),(216,1947304454500553425822304321011718),(217,15772205222),(218,1121509568591151168),(219,1008911880453079196),(220,37222887052336060889489435367969063058),(222,819750801170038951),(224,113812943855785),(233,32519805381012908415419984993208384177039665659910),(236,35444715357133872064206818748589053145730460549124),(243,94569275629730),(244,98967322140834),(245,98967590576290),(246,98967590600869),(248,11215908654132681343016),(249,1324087980348203042),(250,193134968324319696343904960528),(256,819747499278868537),(257,136352864542825),(260,819750800968704162),(262,15384877325538365448218),(265,311299575980064445014509315929850713220237959570178052),(268,16980377819),(269,12765583798754507153434),(272,2031716),(273,623992510225285252773009162266),(287,1117002666804420677),(288,74960485190089012900200598),(289,109963377303624),(290,12885426231),(291,846779545894019226),(301,92366560895062),(302,136901680922682),(306,96718677547956825762471968),(308,102816619380797),(309,132506319134886),(310,15121510078609214046209153087049875460),(312,128452353101016640017219620),(313,7084405511049885106344),(314,96717644530288698296041501),(316,136901412487222),(323,623994322728543885897593692218),(325,8633923006041897058458),(326,11476992165),(329,33551602555355647738773510),(330,130857723322538),(333,41874576550437458497729787611142692926),(335,136350717059177),(337,136355549347945),(340,450664582160376052728679850038),(341,136902688039065),(342,7379382229958327279649),(344,1135043461243666541),(346,128452316392185424108691497),(349,792354168956826382205434232892),(350,132506923385002),(351,76168968220255039022129208),(358,107900798851212253072007216),(359,594281343638898662748470952072),(361,8855301946572114747451),(365,6936804533563641110676),(367,93090424327065744601022489),(368,1878069771338784859),(379,1080969474960334912),(380,6752323574330410852500),(389,16644964464),(390,864774695164502069),(391,1044959371787255974),(396,864791195288543289),(397,96718234970215894479085593),(400,34156102462244348481675305),(402,15772401854),(405,756688308402659385),(423,1044948926493810857),(426,60453080139243292447654036),(455,1071984269831102639),(462,41210936123060651407057474781035978856),(463,128452537784660947901095977),(466,309514329630070912962005499929),(472,139101912670395),(473,130855776870590),(474,112163139592373),(479,1135012671898730676),(481,1135019818925662394),(487,96718234826095758131191840),(489,124259445407907),(490,145655974592827369775372087065332959723524),(507,102816686727334),(508,7464206541237527701206335371026465),(510,940910601039015833820330377308),(521,1032518163724583890795063738460),(522,64079857656638373778096274),(523,54504960150233189029299359746003116057),(526,119860593516741),(537,554657590975191559220115447872),(543,1459212463790161989),(544,14315123802947623362626),(546,76171182144862936817508547),(548,112163609419970),(549,7416419876731041923236),(550,12214632535),(553,136903694557337),(556,841866934382196247516467134518),(560,113263121064130),(564,127557242003622),(565,111225344864161882050404425),(574,74962256325243360108675238),(577,16644817071),(584,109417084915129651676692554),(592,100616455315603),(608,15234949266),(611,732891938021772498227228344345),(612,12986944728738331992133),(613,1032518163946133974162864980042),(614,1603338648727298125),(615,126941195970631135958483012),(620,594281344819634416248291901576),(621,1121528812192252062),(628,13577312604388126744624),(632,102815747006615),(642,127558517121190),(643,124259780911270),(646,14056855885013754511392),(652,12396644407632502292552),(658,1085498367248097449),(660,1080987069898670284),(661,7464550728466248030946107084079208),(667,119860996235427),(675,37783101309053563638030404),(683,15235145874),(688,11363757335096324431908),(689,106663500767381),(691,3121509),(696,136353670168665),(699,855786745685713044),(701,14462675240287337824262),(702,855784546662473897),(703,6490965352095059700885056257687612),(707,1720483),(709,15235014802),(710,16644472884),(712,16643981367),(713,103366643867675),(722,4612194982366664163396),(736,1491044),(739,9335110968720198623395),(740,37783101322573159686963280),(742,9297969753449839763493),(743,8338874188302630027459),(754,12544195846072802320452),(761,29319919505400516070252573),(764,4612172442925231693850),(766,71032693937112161206100140),(767,111225344855152482161532969),(768,1117005968963780728),(776,123709890928812),(779,1135030266232520916),(780,9335047916675678175388),(781,13134563722822712467501),(800,1139541013624758459),(809,927844339253755958),(810,102266259726501),(811,129207516127422),(821,279804977834532940315026071577),(828,11363757335096391540756),(849,2031798),(851,153823748380749206129592357108796140601348),(873,4612194985665601437738),(874,136355549610089),(885,13134563722822712729677),(892,13134644787616005333065),(896,139104127639708),(898,138554573168874),(899,8781708649255744790703),(901,138554371817629),(926,446492340950471451380434478338919046512710),(934,9335043405377388781716),(937,16913465468),(943,106115154485414),(951,1058450378587398298),(959,1544935115890970608595175024209198972301262776666096631828),(960,999912929616150710),(968,824258248618221716),(982,1080969476370210990),(987,14351864145614343290884),(988,113261375971486),(989,14499438098204019703812),(990,1541621601013594069809542570573828),(991,14794631044877875544068),(992,14899667119),(993,3514721),(995,1121496923871953046),(996,106691873031597623897301040),(997,3547457),(998,3383611),(1003,14499483139698522718212),(1005,932356736383549611),(1007,14351918195407746891782),(1008,99139296414993015154343943),(1011,4612194980716792586308),(1012,12544348973408136634373),(1013,125731753507048062728749078),(1014,124825059142337090847719446),(1023,871543943390403563851205845017),(1024,3514649),(1027,10920940896786378424337),(1028,3514715),(1029,3121467),(1030,3383643),(1031,3416379),(1032,3416411),(1034,104466155257899),(1035,113261375897686),(1036,990912328639266975),(1037,66195846816386091807105174),(1038,37783101282031965806698569),(1039,101717107744808),(1040,3252519),(1041,1116993324109987880),(1044,3449129),(1047,3547433),(1053,846779546565132440),(1055,3416373),(1056,3449141),(1059,3547445),(1061,981891382267494490),(1063,873800593164091450),(1064,10403119255),(1065,309519165923807309774526521385),(1072,873790697559441448),(1073,8781708649255677542556),(1074,3219781),(1077,12064521930267762491398),(1081,3481929),(1082,3514697),(1083,3187019),(1084,106663500726372),(1090,1878051628054650948),(1091,3449173),(1094,3383639),(1096,3449175),(1100,1053948976305422442),(1103,34156213169750180115161129),(1105,2892123),(1109,8781695138457600770206),(1113,927847088032825408),(1114,4612172457770585071684),(1115,12986944727088997507152),(1119,3416427),(1121,3481963),(1122,4056932568687735245241479412228150),(1123,873798394140835894),(1124,112162871140533),(1125,250089580155203019694128889862),(1128,3023201),(1132,954869784503271508),(1133,1049451976231239849),(1135,130856984699039),(1139,76171477301774766407581764),(1140,13134568226422339772457),(1141,131954281685163),(1143,37783101282031965873807433),(1144,12080996517),(1149,8043618154394042474554),(1150,96717644530287597978984473),(1151,1071985919098699949),(1152,96718234826097957422948393),(1154,11363649248705603084329),(1155,136903493492920),(1163,130305551278274),(1164,89464679944441726964629529),(1166,13134644789265474297892),(1167,7822248249101095469202),(1171,139103053717676),(1175,103915124465826),(1177,8892402629447102578844),(1179,1071985916682657955),(1180,579387977797812130688010534940),(1181,828761848514101396),(1182,102266125508775),(1184,309519166034519324153791078441),(1188,15168348307),(1189,5111761503278835184084015625355412),(1191,30528956023495086865776713),(1193,9187311813598091051032),(1195,76171182144862937689981130),(1197,139101912670389),(1198,1135030265627517014),(1200,4612172440176251281428),(1204,136354475475033),(1206,114856808138313647308636219),(1208,84628386424216047893815318),(1210,18776927656597554358921924727409786884),(1212,972894631594852509),(1213,138554573168797),(1214,1080993118420090992),(1216,762626076966171254961583095862),(1218,106389051217826615373594649),(1220,131957099831405),(1232,123159530635353),(1238,484580037182980160021047407897793823842332),(1240,981897980142665818),(1242,14020507397294648033377),(1250,8560307168732727664806),(1252,8855509136350269907053),(1373,136354475966553),(1374,1116998272918429749),(1375,136354475868249),(1377,46527726490980527795162845075072548886),(1378,113261375897655),(1380,828761848581218452),(1382,121508182917277),(1385,14462598659850004201478),(1386,1582191371073917402547305542893572),(1389,1711436585125814325),(1390,14020088508101866037301),(1391,106115422920858),(1395,1711436585461702748),(1396,130304208838818),(1397,14020088508100859404347),(1398,106389051217824416216391709),(1399,131954818482281),(1400,1925330),(1401,3481957),(1403,995399983804162202),(1404,1387190602604912676),(1405,12544240884268300673097),(1407,927837191354384408),(1408,96716463925156082222358553),(1411,13356005719799457685578),(1413,75263971127183470264393874),(1414,13355951676603929239594),(1415,1071985917487964323),(1417,2711877),(1419,122609707712663),(1420,8117540287063797440659),(1421,623992812530671267157087068330),(1423,11363757331797856657444),(1424,1121496924677259414),(1425,2695465),(1426,169328549208069),(1427,136902688047257),(1431,1121523865061073065),(1432,3416405),(1433,29319919527918514207105049),(1434,1535758262815981588),(1438,76170591776986187913904325),(1439,623994323614149800849548394705),(1441,869299193969549462),(1442,3416445),(1443,54407270255861656078426177),(1445,101167352062102),(1446,8117540287063797637315),(1447,3481897),(1448,1711436584052072507),(1449,1121500773102297238),(1450,130857454813223),(1451,864783495015989297),(1452,1139515171880214682),(1453,8670969634170376544442),(1455,3416421),(1456,53173988189125156632816830249959915576),(1457,138550679928919),(1462,1121513418693992617),(1463,100617462030486),(1464,14020088499305101877301),(1465,103366643867802),(1466,1071984269831102633),(1467,869297544701878422),(1469,1589821251902939156),(1470,106115154485398),(1472,169882935853116),(1474,1121523865061089461),(1475,99136086627477145067790406),(1477,106389051208818866430599200),(1478,132506319397030),(1479,71334740848004541286244489),(1480,76171477301776965430919351),(1481,12544200349672429494291),(1483,92366560895049),(1484,819747501359243321),(1485,1121515617716535382),(1486,846777897163530409),(1489,8560118013149794607240),(1491,1008926177526521949),(1494,562164749229097569010686127702842412154884),(1495,267426484283631322373177286724),(1497,11363577191111565156377),(1498,1711436584052072501),(1499,1715922041469313044),(1500,3481969),(1501,1711436585059000412),(1502,113261375897751),(1504,111225344864161882050142249),(1505,14020390286112150290524),(1507,12953510057),(1508,8043757814362546061384),(1509,96718677692073663307112473),(1510,14315015698961427202052),(1511,136901614297225),(1513,11363460092572981239833),(1514,990912328102305951),(1517,70730351792736862132076698),(1520,1080966173539803194),(1521,1135030266232471725),(1522,959382179283705925),(1523,101167217803325),(1526,106389051217826615440973849),(1527,732894659248564768110910160904),(1528,1711436585059000380),(1530,101167217803285),(1531,571713260889788503822577575486220447613020),(1532,13134568226422340034633),(1533,7084410014100092207255),(1534,8781695138457600843922),(1535,1121499673590669476),(1536,130857723322570),(1537,111225344855152483302449200),(1538,106389641527148872808980553),(1541,106389641527148872808964169),(1542,127556637876387),(1543,130855172759715),(1544,70730351788228314702299290),(1545,106389051217826615239647257),(1546,13134568226422339837993),(1549,8458299659202765846484612114980900),(1550,37782916774056083151298585),(1551,3121505),(1552,309514329740872988888255602720),(1553,65289853400927223680278664),(1554,138554573144173),(1555,15168397525),(1558,14899724463),(1560,113262516986019),(1561,107212988154007),(1564,12544240887017348177993),(1565,119860459299015),(1567,2292184664666115886695801392857120),(1568,106389051208817216626106393),(1569,860289794953273506),(1570,14020088508102268690485),(1571,959370087072440467),(1572,3449161),(1573,14899699887),(1575,3449113),(1576,3449189),(1577,4612194980716792586276),(1578,72846488539929276753395888),(1579,8117553787416043864223),(1582,106115557154982),(1583,1603340847951945733),(1584,1076488965346123938),(1586,104465886896278),(1588,12482723895),(1589,12483739706),(1590,111225344864161881848815657),(1591,104465954169001),(1592,3121521),(1593,37783101322573159686864956),(1594,37783101322573159686701104),(1595,37783101322570960462118960),(1596,38884219222964518018771058982474383419),(1597,1058450378654703779),(1598,8781708649256550088871),(1599,14899724399),(1600,559612675604581568353790091422),(1601,14228570196),(1602,1711436585126076507),(1603,855787295844130979),(1604,60755311598650549368701076),(1605,130857454584003),(1607,990910679572709445),(1608,14020088508102268952667),(1610,14227767351),(1612,1711436585461702716),(1613,11363757330148387692569),(1614,1067481766225600674),(1617,8781708641010212880551),(1618,846777347407716521),(1620,129758144454863),(1622,1135019818925662388),(1624,96717644530288698296016921),(1626,8633891473697612832933),(1627,16107618416),(1629,15772328131),(1631,15772303523),(1633,864790092891062333),(1636,8634085152667758051421),(1637,106389051217826614904102937),(1638,1053967122341511371),(1640,13134568226422340067405),(1641,1085498367248244934),(1644,9187415407944057520296),(1645,105565330792512),(1648,959372835851509917),(1650,2292152470062705267505270049783812),(1653,96718677547955176495046704),(1654,8560293671679284551816),(1655,9150593986731625611357),(1656,11363649248705535975465),(1658,1008926177526276180),(1659,981883681323606068),(1661,911158025053409143213663985705),(1662,123159932862559),(1663,1585320401457315857),(1665,10219838514597906743300),(1668,130856783405239),(1669,96718234826099056934559785),(1671,123159531028569),(1672,1589821251902939204),(1674,96718234970215894344867865),(1676,1711499815500619836),(1677,106389051217826065685258313),(1679,106389641527148872808865817),(1680,131949516365910),(1682,136901614280841),(1684,107598382910851808959569961),(1685,812120101089506725772176728089),(1686,136903694655657),(1687,96717644530287048760139807),(1688,864790092890742843),(1690,1445724207110955067),(1695,927840490963058740),(1697,98966449619093),(1698,1071980969417171119),(1702,12765583799854018551837),(1704,96717644530288698228908057),(1706,864793395117137981),(1707,9298212978621948969053),(1708,594281344819634415148780257416),(1711,309514329740868485289634914357),(1712,136904768421977),(1714,554634920701109858978455003177),(1715,9298154414233064259756),(1716,1058450378587496602),(1720,9298154414233064259749),(1721,13624737989),(1722,96717644530288697490612249),(1723,194072191795292),(1725,1067477920552427668),(1726,1116998264529788969),(1727,7971749568271295158981466295238660),(1729,954870333856481429),(1730,1896074823731028004),(1733,13624737991),(1734,13134590746069744132137),(1736,96718234826099057001693231),(1737,1715923141249425482),(1738,1116961435118608493),(1739,111225787599531549473415248),(1742,1134975281523138629),(1743,13355951676603929239626),(1744,1085496718383661222),(1745,1139515171880214698),(1746,1121496923871936648),(1747,8117540287063797440665),(1748,1927017100693637863179502787624964),(1751,309512516130751096919064748057),(1752,1121500773102297254),(1753,4612167960768899620909),(1754,1008919577906888800),(1755,103366643867818),(1756,1008908033638965337),(1757,96718677547953526690521113),(1758,3023205),(1759,8855491097757337100342),(1760,15532644956004581548073),(1761,918840439003750548),(1762,104466155413658),(1763,12544200349122673680409),(1764,12544222869319833788441),(1767,959370087072440473),(1768,1121513417821560985),(1769,11363487116369768685587),(1770,7084410014100092207259),(1772,7121267470700773654676),(1773,13577312604388730855503),(1774,1121515067961434281),(1776,8265096208206829166646),(1779,240188780772717486579781115929),(1781,554662426678488025538321612936),(1782,7859141737248313286809),(1783,120410684907682),(1785,121510733455532),(1786,732894659248564768110910160932),(1787,1878069771674411100),(1788,1661887643107762212),(1789,72846340790327503502999688),(1791,13134590746069744394313),(1792,16912924796),(1793,14020088508102268952661),(1794,623989487468050383928588173436),(1795,1711436585125814331),(1797,106389641527147773230243913),(1799,136902688022681),(1801,94569275646117),(1804,940942031044051750304210550885),(1805,3121473),(1806,102762421346445566719729737),(1807,37783101282031964866912297),(1808,1121523865732178089),(1809,136903694680233),(1810,75263491403740715653734536),(1811,111225344864161882050142255),(1812,1445724206037213237),(1815,12544348970109601751060),(1816,1711436583985127484),(1817,176480005750844),(1818,37782916652445147639250992),(1819,309519166034519324153791029289),(1820,1080969476504428716),(1822,1121528812662096025),(1824,9298240000219713241181),(1825,1071984268488851614),(1827,11584848046354197815322),(1828,132505044328614),(1833,116012369821862),(1835,4612181473217049231402),(1836,136353267695774),(1838,16040312983),(1839,12349530287),(1840,9187424405246566531220),(1841,594281948839714265106926649428),(1842,14056905430107817418793),(1843,616566079247587108063962054818),(1851,837768498012176421),(1853,94909827262544455701856282),(1858,14020390289410685173852),(1867,104465886994582),(1872,8228198220861722239142),(1873,15532721495754683097124),(1874,1062978718233108643),(1875,11585118260682169860122),(1876,8265096218101628436561),(1878,12544200349672429494301),(1882,9298167936026860560442),(1883,106663500800151),(1884,111225787599531549674766384),(1886,8302025742199402438809),(1887,114856808354493030586097756),(1888,927842140230459543),(1889,14020390289414376366172),(1890,75263454537274165730443410),(1891,9150449850652828827709),(1892,1715930838636208196),(1894,6490965342422546231178928872407093),(1895,104465954169007),(1899,107599010113662765448470569),(1903,41875225622210118322929122830229217374),(1906,11585118262331840045098),(1909,873798943896707223),(1913,11584848044704527540250),(1914,126037305911864475790409829),(1915,1139540462862434485),(1916,1441187619047669777),(1920,1071985918628880557),(1922,1585320401323098129),(1927,39881586512052321653130922690618368094),(1930,8080606256072827879579),(1939,940910600817609879935061016701),(1945,623996742056156899709505953912),(1948,71637046152936537535758494),(1949,14020606465495427686492),(1951,76171182131347190535807180),(1954,623985859952658728897794498712),(1955,130856783372463),(1956,46527848185438149705185388758982918166),(1958,623994323982949552891488075886),(1960,46527523637167885485150476973384351766),(1961,46527523637167885263735504893341138966),(1964,106663836426386),(1966,911181903994965917928767979572),(1968,7158165462447820128407),(1971,9298240007367345021140),(1972,115154353768900026979328041),(1975,70729244807920410675757142),(1976,579413973687899006572616859706),(1978,136902687924377),(1980,37782916828106974120386619),(1982,927851486079336520),(1983,810731500172943415),(1985,594281949282472158266152099904),(1988,106389051217826615440973855),(1990,1441187618913452049),(1991,927841590474686551),(1993,93094372344652875566645301),(1994,115153763410032676957593625),(1995,128655075131479),(1996,106389051217826615440678937),(1999,792319408243907378657047683097),(2000,8633932013241286017178),(2001,940892465159230023203325444161),(2002,115153763279410692893253657),(2003,4612100382582213353492),(2005,9298226471827102138524),(2009,810740296265965623),(2013,4868352771321393406830600757952648),(2014,9187406390848056967318),(2016,762638771867976949219611312224),(2017,6198790609240446009377),(2019,14020390255874372501568),(2020,72846340749794557503545480),(2021,30226023524740091458338844),(2022,12886392896),(2023,13825990843),(2026,127558517121227),(2027,136901949841577),(2031,841866934382196247516467404854),(2036,1044959373062463650),(2038,113813078073507),(2040,1121513418693976233),(2041,123157516910679),(2042,15033876576),(2044,1121524413072072870),(2045,72544183117894342329352278),(2050,8633932013240480686234),(2055,4612194980716792545321),(2058,6198790591647723200536),(2059,3894638629537421891186809117278261),(2064,594281343638898667696608845960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c40c80550271 0x2cf401b81650bb6 0x5c07b801b0052 0x143d0807f0432) (w 0x36c3c680010f3a 0xe1c5dc852a806f 0x2b42a0877f1112 0x19fc0e781ed05d2)) (q (w 0x2bbc6878c250ed6 0x3b1209cc70f1f06 0x1d847fd4165959a 0x4e43468f5902ca) (w 0x17545f182591ace 0x4ac06f8127092e 0xa1c577813d1fea 0x30940888f831a1e))) (q (q (w 0x303206fc70f01ee 0x2a02088c2051ff2 0x4ac111413998f2 0x17c44fc412b9f06) (w 0x132c466852b1782 0x4ac09385d5092e 0x3ad472081391f06 0x2bbc08880df0bb6)) (q (w 0x14d403b84611616 0x1e3401b87590a66 0x6c01480db0e1e 0x1e8403f801701ee) (w 0x43ce8c25000a 0x1d8415f40378432 0x3b3450240db9f66 0x104c42b8c6b01b6)))) (q (q (q (w 0xbb41e1852881bf 0x150421780ad092a 0x3afc47988870a7e 0x11448f8e010eda) (w 0x1abc06f8e0f1342 0x37e65b8fcd1906 0x3b1466d80db0551 0x3ad45ed80610786)) (q (w 0x37c2ed895d1aae 0x14d43458f59196e 0xfbc0c987590a66 0x1e4c04880cb078e) (w 0x1fc10c80f70052 0x1abc3ce80050f42 0x2460008017006e 0x2f2c4f08b0713bd))) (q (q (w 0x23d44618491006a 0x3f347fa8c6b07fa 0x125c2d384cb10ae 0x116c330842d0916) (w 0xd638786af0f3a 0x2fdc2fc88871fbd 0x28ba065cc6b1c02 0x3d347b885f90552)) (q (w 0x30940658f75196e 0x161c03b40cb8e1e 0x3dc01a8c110286 0xdc00287a100fe) (w 0x86459f8b3d0122 0x43ce8029002e 0x19847108cd8806b 0x304206fc6af08b6))))) (q (q (q (q (w 0x1fc06f80e51036 0x320c2f88b6281bf 0x174c093822312ba 0x2cfc06f80350bb6) (w 0x5c07b8029167a 0x43ce80050f42 0x2443c680370432 0x1840b88bda806b)) (q (w 0x1fc07981b9033a 0x21043b0898081bf 0x3d347b88ebf11e6 0x3dd41838cb71ff6) (w 0x32c09380df164e 0x1e3438780370052 0x1e847e685350122 0x8643ce8035000a))) (q (q (w 0x32e00b800101ee 0x1d1432582b91f85 0x14fc21784950a16 0x23dc4438bb90f86) (w 0x380475f88f311ea 0x3d143b68d250696 0x268465b8ff501be 0xa464180cb1c1e)) (q (w 0x1e3438780370d5e 0x3f3401a85350122 0x143d0879d184a 0x5c00080f70432) (w 0x3fd42f88e008197 0x86400b80cb1906 0x214c6988f928197 0x2b0c7a48f511eba)))) (q (q (q (w 0x313c4208bb91ea6 0x268479388f311ea 0x3b47318f4d060e 0x31946d882fd01c2) (w 0x3fa40658e21040a 0x1c3c3c680350eb2 0x309401b86af0122 0x86400b80f70f3a)) (q (w 0x1600080050f42 0x5c07b87a10f01 0x61c70d877c806b 0x10bc2a34037870e) (w 0x32e75188f28123 0x17c406fcb9901e9 0x1c3412f84331fea 0x247c25686e31c0a))) (q (q (w 0x70c6518c830db6 0x33c091800f0392 0x1da43b58e670092 0x6340d986890d62) (w 0xd45fd83f108c2 0x1afc3ce801b0b62 0xc945ad83c70cbe 0x1439387a101ee)) (q (w 0x86400b80010052 0x32a479c8f3e806b 0xc9402083ef0966 0x24f436d40cf8cbe) (w 0x2602072cbe31ece 0x3ce4208c6b01b6 0xc1c07988f31f45 0x37e14d80df164e)))))) (q (q (q (q (q (w 0x3782079c10314bd 0xa6c06f8eb501b6 0x1afc2d88cb701e6 0x17c1418ec501ee) (w 0x1b6c371870d04be 0x14d40fc81c90386 0x2f542e98c57095a 0xd4357868b01ca)) (q (w 0x37545ad83c70cbe 0x8643ce80cf07e2 0x1419287270f42 0x407b801b0052) (w 0x18bc2414001802e 0xdfc03840058002 0x2c44c401b9932 0x29ba014c00d0012))) (q (q (w 0x1b1201acaab1bfe 0x230c3c9870f102a 0x5141f5801b11ea 0x1b9c00286010c5e) (w 0x1e6455c87a3156a 0x6e0478ab10002 0x5544f28bb31435 0x1c61f781ff0176)) (q (w 0x1c45008c6d0441 0x18bc3518f330e1e 0xe1c53f80050c02 0x23d45dc88f31082) (w 0x5c00d8a491c0e 0x2ac43d18ab50dce 0x1e9c52e87991572 0x17fa002c08f0002)))) (q (q (q (w 0x19b200dcbb90a16 0x1c637386eb03a6 0x6c201ac1c10069 0xd9c11c817b029e) (w 0xfec1ff832906d2 0x1f2c01a8a010572 0x23b447c8c510f9a 0x29241c38e0711e6)) (q (w 0x1e4c1e386a307ce 0x260c317863b0e62 0x142728a7f1386 0x1b9c00b87a714ba) (w 0x1e6455c87a3156a 0x160478ab10002 0x5e19283ed0081 0x3c5201ac72f1e8d))) (q (q (w 0x37bc2fe85d91e02 0x1cb4000862f161e 0x5c35140418966 0x2ee00080050c5e) (w 0x1fc1f887a3019d 0x18bc04087a70f26 0x104000872d0f32 0x2002c0050176)) (q (w 0x29fa000c0050f3e 0xb547614005847e 0x37b4092404187e6 0x1fe06c834d0b3e) (w 0x2ee63781ff1389 0x33e22e851b091d 0x321206dc0010c71 0x17745c540df8a1a))))) (q (q (q (q (w 0x3965408a8f1536 0x33c38f84df0ead 0x66406d40cf8a46 0x29b470e8a7c81e7) (w 0x3d62b585a70b3e 0x29f2081c0e11695 0x221c57d80f51846 0x321432288f3033e)) (q (w 0x29b42ba85e10c46 0x383c1a180491c1e 0x1ac408982ce8223 0x1e8471181ff1696) (w 0x309455b81850222 0x1e5445286bf0686 0x38643ca8ab68257 0xd0c5af87710d26))) (q (q (w 0x4ac59880f5168a 0x4ae223855e81eb 0x125c39389c90221 0x2cc440688a50b6e) (w 0x25f42b685411106 0x2b406b80c914fa 0x2abc1a186231276 0x1e5455b85e101ea)) (q (w 0x199c2d883d28223 0x1e3424b894a8273 0x23b417e880d0b6e 0xdfc175877b1eb2) (w 0x4e46e880d70b3e 0x44400780130cce 0x3d455783430c46 0x4463ca8ab70bc2)))) (q (q (q (w 0x44432f86b10175 0x3d61a180f5155e 0x2a6c55285dd1501 0x178c7cc4111974e) (w 0x1a643788d848273 0x2d3c263413d83ba 0x50e35282b91086 0xdda0a2cb9d00c9)) (q (w 0x5cc1bb41658762 0x7ec04941719b8a 0x5ee1c3877c82e7 0x27645428bed14a1) (w 0x6366ce8a7082fb 0x2a0a0cece2f0a86 0x2a120d8ca290ec2 0x13fc07941b98ec2))) (q (q (w 0x24ec04f84148387 0x2a3c2f08a8283db 0x1ec72141fb950a 0x866331858b0aae) (w 0x295c4ef8f951d09 0x6b468886448447 0x96602f861c844b 0x2a52130c761139d)) (q (w 0x54c201426f9776 0x451441538356 0x44d7427d8c46 0xa1e69a8cea8507) (w 0x29d454880851535 0x2d0c10281ec8533 0x14fa0f6c3471b62 0x2c5c58c418d831a))))))) (q (q (q (q (q (q (w 0x212a14dc19901e2 0x145c40b894f0002 0x3426d801510f2 0x3892153c00b0012) (w 0x240198bbd1f7a 0x213a154c00d0016 0xa445986530642 0x1ee40d987a1158a)) (q (w 0x34fc43c84db002a 0x2401c820b0552 0x236457f800b001a 0x2c0068009054e) (w 0x188c33581b48053 0x205c01480011362 0x3426d801510f2 0x3e3a00ac00b0012))) (q (q (w 0x1ac43d08fbb0682 0x205c019801510c2 0x2c004800d09b6 0x231c5908d3e802b) (w 0x2ef43dc87611666 0x169c57f88170c46 0x3df42cd88d90bba 0x2c0068009002a)) (q (w 0x13640da80011362 0x18ec00a8f7d0d5e 0x3400480390066 0x1faa004c4db0016) (w 0xf3431680e3041a 0x36d2005c1310342 0x2672c80090f3e 0x29aa006c7010f11)))) (q (q (q (w 0x192a00aca690dca 0x3212014c1ad0b1e 0x9844ec40338de2 0xc3c212868c8073) (w 0x83667684d8836b 0xba2130c517129d 0xfbc00442a7866e 0xafe40688ec8553)) (q (w 0x22160c93d0dc1 0xb0e1f683ef069e 0x15a2163c00114a5 0x2b742b888f31122) (w 0x193c3268ab90ab2 0x1144070809f0f32 0x1a3c1208a1b0eb2 0x7f42be87330d16))) (q (q (w 0x1a4c101829f02de 0x18cc00483ed0c42 0x29745468aab0c62 0x1e8c55a829f02e6) (w 0x27e31886330012 0x3ac04f875d1a41 0x36c2ab83050f3e 0x1f041f68207071e)) (q (w 0x27e349808100fa 0x1a6c4ff81c114d9 0x7fc250416f8d3a 0x1a740b789ff0012) (w 0x220b7cab51552 0xa7c0ff81c10942 0x13620b7c16f0406 0xbfc577876d179e))))) (q (q (q (q (w 0xfbc07781ff0d0a 0x5bc00488df0942 0x27c34986610432 0x1dc45e78cec82e7) (w 0x2a741118aac83fb 0x104c3fd8f530d32 0x3847b080a51f42 0x1db42cd82ff0222)) (q (w 0x1e840fe856b0b4e 0x1e4c31086310f2a 0x88a052c0010d26 0x88e54e8aad19fa) (w 0x27dc6428c1f116d 0x27e44fa8a0313e6 0x142428582230d32 0x1e5407e8111184a))) (q (q (w 0x1142b585a10f1e 0xbd44838b270ee2 0x117405283dd07ce 0x197c0008aef08d2) (w 0x198410c816f0cc6 0x2960b9809f0d26 0x40841808113008d 0x7fc0e083411c46)) (q (w 0x37c55b42238f42 0x296c3ca81ad184a 0x17740008a970f42 0x278c5508a7d0c46) (w 0x15ac2d385a10b36 0x47206fc001152e 0x2a2c06f877103fa 0x88c57780a508d2)))) (q (q (q (w 0x198410c816f02e6 0x29604f86930cbe 0x188c0d685e11841 0x278c5508ab70af2) (w 0x37e54b8a8b1432 0x280a08ec0331785 0x24120b9caad0d32 0x3d744ef89cb072a)) (q (w 0x191439b873b035a 0x21045dc87c30c86 0x47447988f511ee 0x1a644fb411d8c46) (w 0x1a644fc42199526 0x1a644e54223953a 0x15e408e424193be 0x88c12d82410bc2))) (q (q (w 0x1e5406f81730432 0xd0c17b80010f3e 0x3bc17f8b53067a 0x2ff4455816f07de) (w 0x27e5ba809f15de 0x3e7a077c693014a 0x283c4fa8bb51c36 0x47654781fb13b2)) (q (w 0x36820b7c65f1265 0x117466942238cbe 0x29fc2f38a9884b7 0x7fc35682228597) (w 0x1d5c268816e85a3 0x5be38b80610dfa 0x370c01784df0ab9 0x1a22017c34505d2)))))) (q (q (q (q (q (w 0x1e400442f78d9a 0xed40a2407980f6 0x1c1203dc34519c2 0x1dc03c414595e2) (w 0x1984297875a80ef 0xb9c06881e100ee 0x55203cc34505d2 0x1ab46fd418b8316)) (q (w 0x35c1728047028a 0x198429785cf005e 0x137c26b834500ee 0x1572017c07900f6) (w 0x8a20a2c0d10a62 0x89a114c6ad0592 0x1a2c3598047081e 0x73c11487050d9e))) (q (q (w 0x7e40f0866300ea 0x5141a28079005e 0x1e6c03d84df09c2 0x14d42998076805f) (w 0x1ee443818c80f3 0x1d120a2c08f0009 0x30ec17b422791a2 0x6ca114c65f09ae)) (q (w 0xb0632f87270582 0x3212140c28103cd 0xdea172c5e11b26 0x35842a042f784a6) (w 0xa2181c0ad05c6 0x234432143158a2e 0xcb629b8586864f 0xcbe5368c391551)))) (q (q (q (w 0x83a14cc2991525 0x35a219dc2b90d32 0x13742ad434587c6 0x1d6446482e30ab2) (w 0xb7e1ca82de869f 0x1b6c37084d7096d 0x1b6c28086de86af 0x10d43eb43598eb2)) (q (w 0x364c3bb435b8f76 0x41c04c80c686bf 0x307c7054099820a 0x4c331830e818f) (w 0x11ec5748756861f 0x241628fc90896 0x7fc356868f1c92 0x4340f5822c858b))) (q (q (w 0x3ac16281af008e 0x56c26086630d1e 0x31bc5a58197138a 0x22086c1ff0d5a) (w 0x38f20adc5030332 0x18cc004419986a6 0x29d40888b8a835f 0x15fc42e80010f86)) (q (w 0x275c5278a77035a 0x6b42d98648858b 0x18c40d74361862a 0x3360668076835f) (w 0xba21b2c0010c31 0x1d9a069c0d3066a 0xab4526415d82ba 0xdbe0008cf6855b))))) (q (q (q (q (w 0x68e32281a30c85 0x1a9a1b8c7c90629 0xde61e583cd0706 0x283a1aac3550b55) (w 0x2ac03b43838ec2 0x27442c78a408157 0xe6e24e83d4871b 0x28ec4e88dc9140d)) (q (w 0xc3450443a1947e 0x1cbc004430d9efe 0xc5453843a38e5a 0x2adc52f89e7154a) (w 0x354468589ca874f 0x282419489e88753 0xc8c18f89ee875f 0x40544e643af875e))) (q (q (w 0x5d21d7c3af13a6 0xafc2dc41758eb2 0x2b7409e88f2876b 0xef63ce8aa08777) (w 0x36321e0c3bb1459 0x1a9415c86e5059a 0xf561a58ac8859b 0xf7e330866300ed)) (q (w 0x7aa1f0c3411c45 0x7ae6d28ba304f6 0x289a1f8c59f08a5 0x288213eca2b04fa) (w 0xc344e78a05063e 0x1ac41a081ea861b 0x2e8c205815483d7 0xf7e62383de87fb)))) (q (q (q (w 0x37aa202c1ab0c91 0x1a7c5d7440781ae 0x2ed2204c5dd0876 0x2e0416b407380e6) (w 0x103e0ee80728817 0x286455480f5196d 0x114c4ff44139516 0x2ed4479884119e2)) (q (w 0x2a842f08a470826 0x2adc3d08a5b0f3e 0x2aa40008a970f2a 0x23cc443832e8827) (w 0x169c2cf8a7d16a2 0x1e8452d8a470826 0x2adc3cf8aa10bc2 0xcbe0008a970f2a))) (q (q (w 0x2ef426083b30d11 0xbfc07580ed1cba 0x3ae1fb83e7040e 0x13fc5da89c91cc9) (w 0x27fc07a80f31432 0xbfc3498aa90f26 0x3ac33d867f03fe 0x32dc1a183f707ce)) (q (w 0x2adc55085e1065e 0x1e843ca879f14b6 0x3ae0008a971516 0x1b6207ac311081d) (w 0x81e6b98445122e 0x3892197c0d70f21 0x454b43b38092 0x9241ac84b6881f)))))))) (q (q (q (q (q (q (q (w 0x184c49387031d4a 0x23fc16044138a5e 0x188c20742c18cbe 0x2439488aa881f) (w 0xe361c68a38882b 0x106e4a48cbb00ed 0x2a0c5398bb71909 0xe9454b4423951e)) (q (w 0x291c4f18a5b05a6 0xe92169cab71542 0x38dc52a442b8792 0x37c52d442d93f2) (w 0x11ac5e08a4c81bf 0x297c0d689e68867 0x31c46014435954a 0x27ac67d8a22888b))) (q (q (w 0x294c065805a8897 0x16e5088a9b1452 0x297c52881351909 0x4d607589e28197) (w 0x382c32485e10869 0x37a227c6230a2e 0x188c547445381d6 0xd222aca9b154a)) (q (w 0xd6040807d01b6 0x37d222bc5dd1f11 0x3c07844678652 0x3e007814a81e3) (w 0x1da008c0110295 0x29c03b4097812e 0x2860508076814f 0x1da0a5c53100ed)))) (q (q (q (w 0x32403b40a98152 0x5060a080768193 0x1da09dc13b00ed 0x14bc0a5407781a2) (w 0x1e62e3807881a3 0x104a0a5c7271801 0x504802407980f2 0x1e2bc80068827)) (q (w 0xb7a00fc727003d 0x1c9c16042df863e 0x4be34c812e8583 0x6a2238c7731e4d) (w 0x15d410941a98d7e 0x2a9428b8ab68427 0x11d6068875a88e7 0x3b9223bc67b040a))) (q (q (w 0x158a23cc0531016 0xd6a23dc6610cc6 0xd6e337866d03ae 0xadc44288cd1805) (w 0x160434b843b0dea 0x12060ff830488ff 0xb4a241c79502d9 0xc7c18a81eb0f3a)) (q (w 0x28ec1f889d1008e 0x451f85e11872 0x281c1f9863b0cc6 0x23dc3e188871496) (w 0x28e4479808f1492 0x19143118a3c85a7 0xfc4242c9d1035a 0x221c2f08c391476))))) (q (q (q (q (w 0x23c52488f70f86 0x66451d448791e6 0x17842438c39071a 0x221c31d8001147e) (w 0x28e4479808f1492 0x447d8028871b 0x11440c183f113a2 0x1a5c639870f0d12)) (q (w 0xb4c1c68a470a2e 0x31241ca863b0d62 0x23c52488f70f86 0x281c5258adb11e6) (w 0x167c3b840299472 0x15ac2d384848307 0x121673b82de85a7 0x972243c6a50bfd))) (q (q (w 0x29040008a3f0bc2 0x122e65f807684bb 0x3c212ec79f04b9 0xbf4590848d832e) (w 0x155406884770923 0x359a249cb85066e 0xbac62e878703c6 0x3442a4847705d2)) (q (w 0x1d6c330807683c7 0x78c2ad84998b0e 0x124e19b8b850926 0x22945a28be10ef9) (w 0x28fc52586230c86 0xdfc13f8df3124e 0x9742a782e905d6 0x290428b8a3d0ad6)))) (q (q (q (w 0x28e43ce8a470b2e 0x1242250c337120e 0x30ca248c337040a 0xcdc17e8b21032e) (w 0x34424c855c894b 0x124e24984a10922 0x2e142af81e30ab5 0xcdc249859f01ae)) (q (w 0x6dc3d583c283c7 0x308c07680650822 0x124090827f00fe 0x167c06b832f1ba2) (w 0x48619b890707e2 0x5545d183fd1c71 0x9fc248892f0d62 0x11c3ce82e905d6))) (q (q (w 0x6de19b89070242 0x78c0db854b0931 0x68420041b798d6 0x33443eb41e387a2) (w 0xf3c2018ad3072e 0x383c1d943cf89d6 0x290a249c3f10823 0x292a07ac25d01ea)) (q (w 0x6dc50380f50906 0x28dc50f83f113da 0xeec52540f58f42 0x291c4f68a370f2a) (w 0x38f43d08a071486 0x6dc1f880f50686 0x292c6aa82d681eb 0x28dc18f88470f2a)))))) (q (q (q (q (q (w 0x281c07a89d10f42 0x10452540f5836e 0x28dc0db8a0704ba 0x3d447c87950f42) (w 0x2f8207ac1b71cee 0x292c5218029071a 0xa45b68c6a8053 0x28dc12e8a410082)) (q (w 0x1e5452580f5140e 0xa63cf87a1036e 0x1e5452580851485 0x291c0148a3b1482) (w 0x1063cf8a390f3a 0x39dc1d080bf1669 0xc1c19b8341140e 0x10415589d10b62))) (q (q (w 0xa451d8c69143e 0x28dc2428a0681eb 0x16843d98ddd170a 0xaac4e886af1476) (w 0x21046348a1f0082 0x1e745f0877711e6 0xa43ca8a4b04ba 0x1dc41698a368053)) (q (w 0xa452080f50f42 0x23dc3e18001147e 0x1e545258be10eee 0x104357879d04ba) (w 0xbf2020c16d0053 0x64400840f5938a 0x644007416d9d6e 0x23c158416d82da)))) (q (q (q (w 0xf641ed8008836f 0x1bbc3748fca84bb 0x6de3b981b685a7 0xe3635681ff0d1d) (w 0x6de4c4879d036d 0xb241c6866118a9 0x373a164c6ad0a4a 0x28c50543a1866a)) (q (w 0xf6653489f1149a 0xd344f580a312a5 0x2dd2051c0f906a6 0xc8c6d743db8d62) (w 0x29ec4f08a1713fa 0x1d844fa4483952a 0x12863788e06890b 0x1692254c16702d9))) (q (q (w 0x309c07b44ad8bce 0x12ce3598b74895f 0x1ef2163c623058d 0x1cfc3a48267051e) (w 0x5c66a18170896b 0x2e8a25cc1270b79 0x2c4c25144bb8d66 0x126624c8e608983)) (q (w 0xd342cf807f080d 0x343c5fa819c80ff 0x2994534891d03a2 0x2ee42ff8c031d52) (w 0x23cc47a8c51110e 0x1241a6807f136a 0x31c4243419d8572 0x276c4ea80330a2e))))) (q (q (q (q (w 0xf44225440793be 0x76c1bf8ce517fe 0xc6c47e8dbb03a2 0x2ee43e5891d0bfe) (w 0x23cc47a88f918a2 0x29944908a690066 0x101c194837112c6 0x21aa0cec2b9033a)) (q (w 0x382c68f84170c4e 0x1fc62487c313a6 0x145c52788f311ee 0x267c4af84090066) (w 0x67452b8a53149a 0x340c04c419d8092 0x23346278b45004a 0x6b401d858f119e))) (q (q (w 0x276c28b84870652 0x24b45298a651526 0x17d42f8807f135e 0x6745d385e10bee) (w 0x1cf2012c2d50092 0x76c2f185df1b52 0x24641d3831b0c7a 0x1f0c3e58edf13ce)) (q (w 0x235c03f88291892 0x121c54088cf11aa 0x29c452f84090a2e 0x250c4e38a9b155a) (w 0x966128049004a 0x1fc3e183151395 0x21401989f311ee 0x27c44fd89ef0bc2)))) (q (q (q (w 0x1240128a0313ee 0x2b4c0d08098804b 0x11943df87d70fe6 0x17fc6dd819d83b6) (w 0x313c5dc87cb123a 0x23cc47a88f918a2 0x403c5dd84390876 0xdc601d83290572)) (q (w 0x2474336819d0bfd 0x23d46288c4f1772 0x67601d832911e6 0x313c33684650131) (w 0x11dc6d8409998a2 0x78c2008a2b078e 0x68435889f90652 0x216c04c839e83c7))) (q (q (w 0x2b4c0d081e310b2 0xe5c3df87d70fe6 0x17b42f5819d17e2 0xec1b88ba70bce) (w 0x26cc16a86930652 0x2a7454889731262 0x26635889f90572 0x1fc088817f201d)) (q (w 0x2a7452a809913ba 0x9455289f914ce 0x12434987110e26 0x26661286af0d62) (w 0x19140cec40f1515 0x32142f088f70f86 0x296c55081ad0b1e 0x4d455b8a6d152e))))))) (q (q (q (q (q (q (w 0xdc62228ae683c7 0xb3450e439f87b2 0xe7c1d3caad14e2 0x387c504439f8572) (w 0xe7c52b8a5f149a 0x294c2f08a5e873f 0x2a4c1668a10880f 0x101c1d383d90bc2)) (q (w 0x382c4fa439f873e 0x178464288f70f86 0xe7c50189f713e2 0x29541dd8a12873f) (w 0xe7c55289f9153a 0x1abc34981e30132 0x3da204ccc250d62 0x296454f80330a2e))) (q (q (w 0x2a9c53589fd152a 0x1a4c04c8aaf1566 0x1e7c61286b10d5e 0x78e3b08a288133) (w 0x26600087a10131 0x2620c4c0e30311 0x2ee424340998f2a 0x38409380aa874f)) (q (w 0x1df41348a4681c3 0x16e4360812702f6 0x22945a288110b6e 0x15ac54586230c8a) (w 0x296c0d68cb7170a 0x2adc2f081350f42 0x2a8404c8aaf0f2a 0x5ee0008a970f3e)))) (q (q (q (w 0x1e7c07587a101bd 0x5ee0bd87950002 0x1ce43c986210c8d 0x6b41328403078e) (w 0x1f0c3e5870f072a 0x99618f88f711f2 0x3322134cdf71149 0x2fba1eccbb5188a)) (q (w 0x39a204c46d1646 0x103e331866100ee 0x2e8c17e827b1c71 0x105e6d281ff0682) (w 0x102221dc3430305 0x1a24345845103de 0x2b45f244098d4a 0x1f0c0838d2b062a))) (q (q (w 0x163c28b880110ea 0xca401d86a5035a 0x121c3ca8c24888b 0x10243ac844511aa) (w 0x264387803b0652 0x10260bd858f0a2e 0x27dc64887951405 0x19244528b450002)) (q (w 0x27f44fa89f70c46 0x105c00081ad0812 0x145c04c843b008e 0xe7a204c58f02f6) (w 0x1c4c0008025184a 0x27bc3528a590e22 0x22a2012c17b0f42 0x15d422786e7074e))))) (q (q (q (q (w 0x272c4ec89db13ce 0x145c012840913c2 0x11c20b800102f6 0x1e8404c87950876) (w 0x12442078474804b 0xeec1cfca13066e 0x2a9452a89f9153a 0x11c20b817b004a)) (q (w 0x1e8404c87950876 0xe5c0c0839a804b 0x16e42db8d751b76 0x2d1440887cb0efa) (w 0x178432288a5115e 0xae419486230dce 0x29c43898579035a 0x275453189f114ca))) (q (q (w 0x29344b189211346 0x1e540128a6714d6 0x26421d8047082e 0x9600087a102f6) (w 0x1cdc3ef80710881 0x22dc57684570136 0x20343e185410b72 0x127c24d8c51110e)) (q (w 0xd7c47988ed11ee 0x151c31186e71c06 0x299453887130e22 0x268c5308a6313e2) (w 0xdc2038ca6b12c6 0x1b04243435f8dce 0x22a44088bb90b6e 0x2a6c22a8e0b114a)))) (q (q (q (w 0xae4352835f151e 0x31c701435f8a2e 0x27cc4fa89f71406 0x2a9a063c11106be) (w 0x31c53d8ab311de 0x1c60888d0f00e2 0x105c2d581130f8d 0x3012063c3e103fe)) (q (w 0x293452f82c704d2 0x4440388a5914a2 0x29dc0bf854680e3 0x4440388aa5153e) (w 0x31c687800102f6 0x1e5404c87a1004a 0x27643ff8a50804b 0xfc44ec407194c6))) (q (q (w 0x1f0c243831513ea 0x2b9c47a88f71772 0x7ec52885170dce 0x2a245318a85151e) (w 0x121c63883d88227 0xfc41d989f71422 0x1b9c5488a650a2e 0x15d42274269952a)) (q (w 0x23dc3e181e31fe6 0x947f9435f8002 0x17845738f9686e3 0x1e54121835f06e2) (w 0x78c0bd87a1004a 0x1e545b180250002 0x2d147e3435f804a 0x297c2038e0b114a)))))) (q (q (q (q (q (w 0x29645298a55149a 0x29d44778a9286e3 0x3212134c2690222 0x22943b08b451b7e) (w 0x15d413485e11c16 0x943ca837106be 0x90c0bd87a10002 0x947fa4243804a)) (q (w 0x943ca8b630486 0x29cc4778a86804b 0xd340c18d0f0487 0x9a60fd8a8f14c6) (w 0x29cc32188ef19f9 0x23dc08987c31a1e 0x29440fd8a8f07b2 0x44e5428a630a2e))) (q (q (w 0x2d141afc033150d 0x9a44ec8315114a 0x7ec5288113141e 0x2a0c5318a85151e) (w 0x5ec3ca8001004a 0x2a3a012c7a10132 0x2d8a089ca630486 0xb0c0aa42438f2a)) (q (w 0xdfc68a8a0304d3 0x1f2c2a080ad054e 0x229c4578a1d110e 0x2a0408880e51bce) (w 0xaac4f3857908aa 0x3cc18240e5954a 0xcec0fe81ef06e3 0xa44178d0907ce)))) (q (q (q (w 0x36340ee83211176 0xcdc5018a1d155a 0x241c2cd8b6d060e 0x297c155843501ca) (w 0x1e5455987a10f2a 0x26438780010486 0x7d2121c02502f6 0x3f042b48cff1a2a)) (q (w 0x210444887c30f96 0x23dc47c87130e22 0x2684761848311e6 0xa46aa80d1174e) (w 0x25c5a9819b0eb6 0x116c0ad820502f2 0x1a2c1c788ab08a2 0xbc41f9870f0d12))) (q (q (w 0x83204bc6210556 0xc1417f86850eda 0xb14048848283eb 0x3e840148d5519b2) (w 0xfcc3b9802502b6 0x3cc27d885102f6 0x166c0408243174e 0x3cc73081fd0ad6)) (q (w 0x1d6433181f508f6 0x90c0bd8793012e 0x1c3c04c82ab008a 0x6c2844091804a) (w 0x11c407e878f11ea 0x3bc61282f5120e 0xfbc004845d08d2 0x11404883e707da))))) (q (q (q (q (w 0x9404c870f0556 0x90c0bd83f30ee6 0x3e54573401b8002 0x246517827d139e) (w 0x20403e80db1895 0x26843b08090812f 0x2462bc809081fb 0x90c7f98761139e)) (q (w 0x17840f141f582f6 0x83600d8ff283fb 0x90c10681fd03e9 0x28a0fac01b0002) (w 0x113434c8b270ec2 0x7d4012824302f6 0x90c3b98c250036 0x2d1401989fa8037))) (q (q (w 0x15e40d68645114a 0x1d844f582ab1396 0x44fb86230bc2 0x940bd801b13f2) (w 0x1e844f7401b8486 0x7d63d08a528147 0x1d840fec7a11441 0x3212162c01b041b)) (q (w 0x36340fa8af311ea 0xcdc52b8a090002 0x336219ec907067a 0x191428580fb028e) (w 0x1f0c2178541116e 0x268406588871122 0x293c47988f713a6 0x101c4da82ab058e)))) (q (q (q (w 0x1dcc00087a103ea 0x1e8452c40cb867a 0x6c05182c50196 0x28e0bd80250486) (w 0x28c065c7a114a9 0x6e121801b1312 0x3fcc051c2c31fad 0x51e00d80250132)) (q (w 0x2e9c0518f7501f9 0x83207ec001120e 0x264012801b0146 0x51c121817b01fa) (w 0x3f604c80250036 0x28a44e785e10121 0x3f41a987611442 0x26400087a10146))) (q (q (w 0x6c121802502f6 0x9941ec401b828e 0x454185e1141e 0x189c1e74091950a) (w 0x5f454387390e6e 0x1f0c3e580bd0c96 0x23dc47c842318a2 0x29cc4da89a111e6)) (q (w 0x6b418980911fe2 0x25ac49489ab13b2 0x178454486e70ee6 0x294454280011506) (w 0x6c0bd80251eea 0x2f6000832c8123 0x203461884b906f9 0x403c4768029087e))))))))) (q (q (q (q (q (q (q (q (w 0x14e45438c91050e 0x5e45698865017a 0x118c10480090392 0x2a24373896b1356) (w 0xbc40008a830bc2 0x11744fa83110572 0x2f43318688817b 0x104a05ec2f10412)) (q (w 0x198c330800907d6 0x25c05e868b08d2 0x2444fa80370052 0x9404c870f14a2) (w 0x2a2437387110e26 0x454185e102f6 0x345201bc01b150a 0x2b43e582a706fe))) (q (q (w 0x15ac4da842311f2 0x27d419b8b85120e 0xaac051811d13b2 0x1e845288037144e) (w 0x2643b986e70bc2 0x2a14544802502f6 0x9600d80011506 0x6c0128795151d)) (q (w 0x22012c79f0037 0xde1ba83e507c6 0x294c4fb86f11c6d 0x140425b40919536) (w 0xbda04cc6db0dbe 0x2f620d825310c6 0x199c1a7807705d9 0x51e0c9800e81fb)))) (q (q (q (w 0x4120bcc0d115e1 0x7b2082c1ad0652 0x199c04c417b84ba 0x3b0417f41938026) (w 0x189c22b41ed9d9e 0x143c3128642841b 0x976000896e8487 0x2a5a132c6f1136d)) (q (w 0x2a4a143caa116e2 0xa1c3788a9d16e2 0x14c000879f0f3a 0x23c6774287968a) (w 0xa1c5a2838b0ef6 0x8ec36542c58002 0xd3e0478a98867b 0xe2e4c1893f15a9))) (q (q (w 0x2ad2162c7a30589 0xb1414380531b2a 0x882162c08f168a 0x2d1414380530de2) (w 0x4a431385ba80a7 0x20e443b87df0946 0x4a613384b503e2 0x26aa0f8c795138d)) (q (w 0x270a110c9b30aea 0x1e544e14287811e 0x1a644db43a7811e 0xf8e3ce89bf079f) (w 0xcc4cd84af135d 0x1d244668b450942 0x26fc1f18fcb0de2 0x1343cf89b30f3a))))) (q (q (q (q (w 0x19c027804b011a 0x197c045806b00d2 0xa1c4cf83a7138e 0xf8e3d08286874f) (w 0x37fc4db43a7874e 0x1a943a388cf18a2 0x268c4d389bf004a 0xd3459380d70f3a)) (q (w 0x19c49c808b011a 0x1ac02780690096 0xe9c04789c3009a 0x1d1437289b687cb) (w 0x3f2a203c08b011a 0xdfc1db89c717e2 0xc1c19482e7133e 0x23346278b45020e))) (q (q (w 0x24e40438089119e 0x1a40258067074e 0x2b4026806b009e 0x101a083c3e51316) (w 0x19c49c8735004a 0x1ac02780690096 0x1e744df43b7809a 0x41c204c3b7080f)) (q (w 0x41e04789c3074e 0x265c17983cf0429 0x3e3477c837f17fe 0x2244cf832901fe) (w 0x20a4627808b010e 0xedc46b87cb119e 0x2261d3879d137e 0x1dc411086af1345)))) (q (q (q (w 0x15ac04483470f66 0x2b41f2898b020e 0x1022044c08f1386 0x267c7c6885b1772) (w 0xbb4183834706fe 0x23c4e1808905d6 0x12c1694089874e 0x1ac0348067009e)) (q (w 0xc747198f8c81ff 0x35dc7824107872a 0x26da10ac56d0be2 0x8864678c511b1a) (w 0x943a28dbd1b19 0x2347e587b1137e 0x3fc083899f0116 0x1a402580671272))) (q (q (w 0x264c026806b009e 0xeda07fc089074e 0x12c03389390442 0x134035804f00d2) (w 0x26fc1d380891326 0xa1c07f89c70f52 0x271c3d489be8113 0x2d7c467891d0e8e)) (q (w 0x22c046886f1892 0x265c0bd899e81ff 0xc8c18b83291326 0x268c4838b271316) (w 0x114438780ff08da 0x234346868b0a0a 0xe9c49c820b010e 0x12c7e5808903a2)))))) (q (q (q (q (q (w 0x13c033806900d6 0xc1c3b8856b009a 0x262c18b899681ff 0x24ec7b080c91642) (w 0x3fc331866103d2 0x22c043821103de 0xc1c04481d10416 0x3fe34c8406810f)) (q (w 0x1ac0258fcb010e 0x134027806700d2 0x3fc48e81f0810f 0x24e4043882716be) (w 0x3f2c04481d1074e 0x19c034806b0096 0x1d0a043c04d009e 0x26fc01286e51bf2))) (q (q (w 0x23404386930d52 0x3f2c04481d10116 0x12c03383a71272 0x134035804f00d2) (w 0x943728742810f 0x24744e387a9137e 0x209c4148b5f119e 0x24e4045808d100e)) (q (w 0x13c034804b00ce 0x21c07f804d00d6 0x12c7e5808903a2 0x13c033806900d6) (w 0x12e14383a7009a 0x342026c3951f19 0x62a027c07503c2 0x198477540678e3e)))) (q (q (q (w 0x1ab4161826b061e 0x1a60ff815516de 0x6d2035c13b00c9 0x105c4cb40758eb2) (w 0x241c02389ab0ec2 0x12c4c786b107e2 0x21e1f1808f1386 0x269c4d582650429)) (q (w 0x270c3cf89b3010e 0x132043c9bf011e 0xc1c1a589931c52 0x23c4e1804b131e) (w 0x12c3ce80868097 0x1e7c4d982830bc2 0xf8c4cf808f1386 0x12e04789c303e2))) (q (q (w 0xe2026c0631279 0xe6393865f07b6 0x1a2c0fc84751341 0xd7c54540878d62) (w 0x1d844528b450f3a 0xfac1d280288113 0x2a2c18a8a63082a 0x1884192879d078e)) (q (w 0x1d84043808902fa 0x1e8432f813f0bc2 0xc4c3cf86b10e4e 0x9143cf81b90072) (w 0x1b8c0a540878f42 0x20442db8497190a 0x15e432288a5168a 0x28ac51385e1035a))))) (q (q (q (q (w 0xf6c043827d1442 0x1e7c39387a10cbe 0xf6c00081b10072 0xf6c70087270cbe) (w 0xe632f87270f2a 0x2894043c8c51459 0x38040898d0f0ec2 0x2c9c68780010222)) (q (w 0xf6c1f887950f3e 0xd4c3ce81350cbe 0xe601c80f90e4e 0x255a043c0871469) (w 0x12ac03240899876 0x94c1258141026e 0x2361b78a128117 0x25ca07fc08f1305))) (q (q (w 0x190a083c6230f3e 0x41c12e4137914a 0x1e744bf413b8ad2 0x1f8434b8976827f) (w 0x15d42b4889310e6 0x1e7c4b78973020e 0x25ac01680310002 0x25da09fc13f08c6)) (q (w 0x1eac4bf89870776 0x4120bdc9510f5e 0x25540bd89730af2 0x10ec4a88b85129a) (w 0xac0168b6d0b36 0x4fc4b186af12d6 0xaac4a6417b8ff2 0x4fc4b1802d12e2)))) (q (q (q (w 0x6d60bd89670ff2 0x253408280a312a1 0x15b40da89551c1e 0x25ac015802d12e6) (w 0x1fe409f89630d5e 0x25da015c17b12ce 0x1ebc56d897f0de2 0x1eac5c2898712aa)) (q (w 0x258c357802b0b42 0x2562015c8ed027e 0xae4b5802b0ec2 0xae01587a112bd) (w 0x1d844a6843b12b1 0x25bc08385690af2 0x25ac01680310002 0x223409f89630d5e))) (q (q (w 0x4163cf89730056 0x4144b3856d0275 0xac446879f12e6 0x3fc016803112d6) (w 0x29d43118a768057 0x36c41f780f0805b 0x123417e40319642 0x6dc3bb40f18602)) (q (w 0x29541638a5081ff 0x41e0258bcc820b 0x14209dc04b0fad 0x12c3df40518096) (w 0xac025806e827f 0x12c01587de80df 0xac0258ad282f7 0x7a601587b6836b))))))) (q (q (q (q (q (q (w 0x33920f8c02b0f75 0xac2bd42118056 0xac0258026842b 0xac0258022804f) (w 0xac0258bac8047 0x9760258d7e8443 0x2de015804b016d 0x996015804b04d9)) (q (w 0x9ae025802b1195 0x9b6015804b12e9 0x84a0ecc04b03b1 0x74a109c04b0056) (w 0xa4a0e9c04b0056 0x68a141c04b0056 0xac1bc41a38056 0x12c015835a850f))) (q (q (w 0x12c015839a8527 0xb4e025838a858f 0xae015804b0251 0x41a025c17b020d) (w 0xe4c13a412983d2 0x188c0008a9884eb 0x572179caa3151a 0x5763b189fb053e)) (q (w 0x9b214fc59d0abd 0xfb4154430f834a 0x27e43528aa08553 0x1a9452d431394ce) (w 0x81403a4317949a 0x19842e7407581a2 0xc5e18b89ee8647 0x288a113c2270c91)))) (q (q (q (w 0x273c4f5827d0cd6 0xd1e5168a211462 0x7ae0f58b6d008d 0xc9e28b832708d5) (w 0xb6a1adc0770ab1 0x18c12c42db8692 0xa0614082ec84b3 0xb6a1a4c51706c1)) (q (w 0xb6e06b89270f0e 0x14221afc3cd058d 0xd86154878d0f1e 0x2772193c6e7064d) (w 0xb1a1b7c9db0c46 0x4e211cc239046e 0x36a09ccd4d1146 0x2a5a03ec08100fa))) (q (q (w 0x294a1bcca9300ae 0x23cc1bc87b1176a 0xe2e05f8541110e 0xe2c1c9c7951535) (w 0xe6e3cf8a908717 0x2a0a1c5c38b0b0a 0x2a5a1d2ca93103a 0xe961d283a78f3a)) (q (w 0x1aec541826903c5 0xe2c50883a514ca 0x14e414c438b8726 0x78a14cc79f0f2a) (w 0xa6453285a707c2 0xe9c541838b13b6 0xe45a2826e83c7 0x1a5c49681ad0426))))) (q (q (q (q (w 0x276c5488ff114ca 0x1bc40f18a7507e2 0xe4c0fa8a971526 0x165c71142139506) (w 0xd2c0f18a750426 0x13b403742138f3a 0x326c10888351996 0x2f2c1e881d7047a)) (q (w 0x28a402d86d3160e 0xadc5b68a95004a 0x100c53280390566 0xc7c0d683151962) (w 0x1dcc49683f3072a 0x276c54b8a930de2 0x230c479884107e2 0x1f2c47b87c311ea))) (q (q (w 0x84c508837911f2 0xe6c0fa81e314ea 0xd4c0c1405b8726 0x16e3ce805a80df) (w 0x5d60ba858703d5 0x78e07c82d50362 0xff45d1829d2041 0x6c43ce86b102aa)) (q (w 0x28441a58ff1008e 0x276a0d8c0f903c6 0x4420d8c1b107e2 0x1e540d8805b0f3e) (w 0x1bc415c8e3480b7 0x16c10c83a68363 0x16c3d0809083c7 0x2a5c549877303c6)))) (q (q (q (w 0x1a048c79d004a 0x28a41768a83015a 0xd3419b81d113b6 0x31446278ef5123a) (w 0x31d446788cd06fe 0x1e8452982b91782 0x2a5401280911422 0x78c548805b13ee)) (q (w 0x2a5c54986f10f3e 0x92c02e40078f3a 0xdd463d80a10123 0x32ec6ba83c706ee) (w 0xa446b837f0f96 0xae44a08bc118ea 0x32ec03b809083d7 0xdfc1e3893706ea))) (q (q (w 0x12843bc8d750052 0x233446b8b450f96 0x31ea048c2b90de2 0x36403b80bd028e) (w 0x74417382ed01fa 0x1de65d837f0cde 0x28a207ecfa50ef1 0x1e4c3b0829b16a6)) (q (w 0x35d43bb83c70bb6 0x22ec57987cb11ea 0xe1c01480771506 0x2446018bc901fa) (w 0x1d8c4ed81eb0e1e 0x1bc43cf81e31522 0xeec50882b9000e 0x27dc549879d152e)))))) (q (q (q (q (q (w 0x71c58d407780b6 0xbac49d855f051a 0x1240c184891ba2 0x1fc06b834d0b3e) (w 0x1c3b9879f00ee 0x1e7454b83bb1422 0x16c4fb8a9314a6 0xeec7078a10800f)) (q (w 0x299402d89f714a6 0x2a4c0038a75010a 0x1e7c548879d152e 0x4ec14b821480ef) (w 0x3f46dd8d75072e 0x276a048c3291826 0x17fc28a809100ee 0x2ee43e187cb1782))) (q (q (w 0x26d447a88f711f2 0x24b40038a750222 0x1e7c3b981e31522 0x294c15c8a930de2) (w 0x1e7454b805b13ee 0xd3c003c3930f42 0x36c0c7812280b7 0x8ba03bcced01e6)) (q (w 0x1252048c22d04f6 0x91a07ec6b90a46 0x249c30283b1029a 0x2b464741238c26) (w 0x10cc23589f0829b 0x78e35788aa838f 0x7ae3118001000d 0x9f20faca9f1512)))) (q (q (q (w 0x16d40d442138ec2 0x27d210ac3870bf2 0x31a10cc9f903d6 0x28c81080470b3e) (w 0x1e741a087c107c2 0x304094422d8d62 0x9b420140b98172 0x1bc4ec81ad1936)) (q (w 0x6fc31380b914e6 0x127424d849f04c6 0x1d8436186d3150a 0x7d437380250d62) (w 0x1f2c47a88c3072a 0x2c9433c856111f2 0x1884116827d0612 0x2341ec88f31082))) (q (q (w 0x1e742298105000e 0x1be00080390ee6 0x1dcc6128be70351 0xe40fa879d004a) (w 0x4205cc06f0696 0xdd40b380a107d6 0x32d402e828b0183 0xa40d4809706fe)) (q (w 0x7840f28c25042a 0x1c08287730172 0xe40fa879d004a 0x1884000822d04fa) (w 0x30417440b980de 0x31044ec40c18516 0x142c2714167950a 0x3fc47ba861702ce))))) (q (q (q (q (w 0x1d845458c5314c6 0x19cc21780c11192 0xd2c0e881e103ca 0x1ac40378b2f0ad6) (w 0xa43b98705092e 0x1884116827d042a 0x1f0c4798c51020a 0x230c362823311ee)) (q (w 0x2e42d98bbb11ea 0x1ba4003879d004a 0x306000803903ea 0x4640238ff119e9) (w 0xbac3d683030462 0x221c04b80c105ce 0x2eec10a88f30052 0x1e7401281050dd2))) (q (q (w 0x8b413e803903ea 0x1bc597834b0c42 0x1c05c85b30d62 0x1be0008cfd0002) (w 0x2d4a05cc3c706cd 0x3061f38b730952 0xdfc1c382a70052 0x30606082a68233)) (q (w 0x2a820b3c16902d9 0x464109419d833a 0x1a6415c8c770353 0x67408283bb011a) (w 0x7ec03782190f3a 0x4120f0c0010ee6 0x157a0f2c0010352 0x342409041f58912)))) (q (q (q (w 0xc44194827d06de 0x1e4c1e381e50362 0x2e9c0fd81e10e1e 0xeec04687730c42) (w 0x1e740ce810519fa 0x78603782190002 0xca4024807f06dd 0x7944d681b108c6)) (q (w 0x13a41dd808d18a2 0xf1c34c85ff0572 0x2ee4636870f0f26 0x4140f0877711ea) (w 0x1e740ce8cfd0de2 0x188c310806f0432 0x9c20f2c001000e 0x4ec148839703b6))) (q (q (w 0x146443f888102f6 0x317c0f2802d103a 0xae42748c6d18a2 0x1ddc47a8bb90bfe) (w 0x1bc10c869903c2 0x1e740ce8cfd0de2 0x1c3168623020a 0x13142d2402d8002)) (q (w 0x23d45dc86990bfe 0x1bc408281e10eee 0x43ce819d19fa 0xa20edc06f0432) (w 0x53c13e8d0906d2 0xe640ac83ff0622 0x23b43e681db005a 0xf1c15c88f90f96)))))))) (q (q (q (q (q (w 0x2ee4636870f0f26 0x4140f0877711ea 0x1e740ce8cfd0de2 0x4310806f0432) (w 0x464188827c805b 0x2a1431f83ff0802 0x1c3c3c983c7005a 0x2ee43e58c6d0bfe)) (q (w 0x7843bb88f511f2 0xeec3788699011a 0x67415c862119fa 0x41403782190f3a) (w 0x15c67e402d8002 0x23cc000879d033a 0x6a43bc4057805a 0x33f41dd86f1011a))) (q (q (w 0xb4479805703f6 0x1e740378219033a 0x1e843b981050002 0x15e03e8792805b) (w 0x14c46681c70859 0x27a44a08a0880a7 0x1ec453405380a6 0x1bc7058a8e80df)) (q (w 0x40888ab7000e 0x1e7c5528a810b02 0x2be42af406f94e2 0x2a3c2ba86430bb6) (w 0x235442087c308aa 0x2a9418e8473119e 0x1a44253846080f7 0x3540e4824900ca)))) (q (q (q (w 0x15542af80d10a5e 0x724068408d8cbe 0x187404489790d22 0x197c3cf800109aa) (w 0x52c36d808d0e4e 0x81c03d85ff0dc6 0xb34559865f0e4e 0x2e5c03f8a1d0b9a)) (q (w 0x167c5018049155a 0x11cc000806f07e2 0x2a9455b83f314e2 0x1e8452f406f8f3e) (w 0x115476f406f80de 0x2adc3cf80010072 0x367a03dc06f155a 0x235445f87c30692))) (q (q (w 0x94612873f119a 0x1e8452f807b1566 0x163c2398001000e 0x1a5c3cf8aa513ce) (w 0x2adc538806f155a 0x947a6406f8f3a 0x2261f3893680f7 0x119a046c6af00dd)) (q (w 0x173432f872716aa 0x280c556807b02e6 0x380445380a31052 0x2adc046806f0c8a) (w 0x1e8421a8a5f0f3a 0x2a3c2bc800108aa 0x3563cf8aa513ce 0x28c102817900f5))))) (q (q (q (q (w 0x2343458761146a 0x41603787a10f3a 0x1e7404680a300f5 0x2a3c5b1806f0f42) (w 0x197c3938104829f 0x2a3c06a8111029e 0x380206ac79f0002 0x297c55b800101ca)) (q (w 0x1e7454787a1086a 0x3963cf806f011a 0x3942cd8b851c01 0x356046806f01aa) (w 0xd5c072c2a10379 0x1a2c344845d08b6 0x416000865f0e4e 0x2341558f7500f6))) (q (q (w 0x35470787a10f3a 0x12947b0406f80de 0x2360a0837680f7 0x127c24d82370251) (w 0x2a740bf87e681ab 0xef42f38a670a72 0x4120a0c001000e 0xeec06541058072)) (q (w 0x2e140518a1313f2 0x1e7455081411fea 0x28c49d40cb953a 0x23cc44380c5015a) (w 0x15ac19b84910eee 0x2e6c2d387611456 0x45d381410196 0x2a8454e86f10a72)))) (q (q (q (w 0x307450940c58f3a 0x2e6c2d389dd018a 0x14e40008ba70196 0x2a8454e86f10282) (w 0x3160a086af0f3a 0x304c576809b0185 0x20343e185410b72 0x23cc47688f7110e)) (q (w 0x4d46098a5a8187 0x1abc0518cd88197 0x8c337414188a2 0x1abc05182411396) (w 0x53e4ef89d50de2 0x3ec52681410ad1 0x314428b814f035a 0x130c217809b1122))) (q (w 0x5442db853f0832 0x1504476880d0b72 0x400388f3110e 0x5f4321850b0c8a) (w 0x1f0c29c89a1005a 0x3ee06285f111ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,219),(1,623988580810597178802177482905),(2,1117009269243183173),(3,16711893082),(4,13825851550),(5,27506272422468054115672089),(6,1139539913106489500),(7,981874339568910491),(8,981891931754954907),(10,1053952271551668296),(11,129207516119223),(13,1121528264315895919),(15,1058473469271195806),(16,106115422937257),(17,30528181147628708391256082),(18,136905305702511),(19,30528513202539431115063314),(20,16711630906),(21,10160536686659991970354464988433234930675891394716176240288979575353155588),(22,136904231067743),(23,1067470222628659369),(24,9187302806956109226136),(25,14020088508101866299483),(26,129207650148527),(27,927844889882189994),(28,16712032425),(30,29319255323512129057988617),(31,145140366901257),(32,1523770),(34,11275534473),(35,13423018121),(36,13423149193),(37,23576857594774246886965252),(38,112712425496743),(39,959382731254735001),(40,1783467236833591300),(41,304926235355723839254766320532298264281147),(42,113263322398919),(43,130856917647535),(44,129758144192687),(45,1785946),(46,9187325324954648723604),(50,13691617436),(51,8892407109954099912873),(52,1085468127658320025),(53,7527145383217088184475),(55,16913473660),(56,7139903414535149802000090707722326),(57,4612100385330992422948),(58,1044952225699922103),(59,574471886302535611694217109640),(60,9335110968719795970211),(61,5050775608558757680924003784654999),(62,15034212527),(63,75263897371727973898723464),(65,11806208974138999431207),(66,4612194980717128228937),(67,623982232805936190179504726070),(68,1071985916481298595),(69,8670884048183659585691),(70,7158192487895150117023),(71,121),(72,8560118007651766681736),(73,106115154387110),(74,842274297670344867),(75,15033917615),(76,71335294344911141041881258),(78,32342603052375556594769997),(79,8855509139650415878249),(80,106663500800149),(81,1121523864054456489),(82,1080994767687835753),(83,116011497177239),(84,116011497177243),(85,7748506298356499398804),(88,11363464596172608577555),(91,71952436469305585431718447393812955140),(92,1414235290381803562),(93,1044959370713424041),(94,71939757254715705709002906),(96,9187460436792767340725),(97,63310081484496007080816323316106666036),(98,1121519460906958933),(99,5050914272654085551961416213651625),(100,873797844385079445),(101,7140024747167585339664878055161941),(102,873797844385112213),(103,72846340853389445305860232),(104,14295916706),(105,846777347407585433),(106,2170443155347414701820859834843140),(109,123160269275294),(110,116558635663509),(111,623994323614131771605483978864),(112,7748506298356095737879),(114,100067035119783),(115,1022418282630938772),(116,10256632915856673923090),(117,136905305038960),(119,131957368741993),(120,828762947891519640),(121,123160269275287),(122,1044959370713424038),(123,136903896236219),(125,7728214620837780823286643837247573),(126,72845750548569687986610312),(127,208922913775708),(129,101167352061975),(130,1121525515402420406),(131,1747438439814627332),(132,860287595661549730),(133,855784546662342809),(134,8892204443023065907369),(135,8117526774614708134039),(136,1135030266031145053),(137,76170148955990944912179286),(138,16644735060),(139,6937391249767489132686006022586390),(140,75263675875685049490219069),(142,41875225666772332959743962790685753409),(144,9187437917694850408601),(145,9335047913925221048476),(148,22972025741072761161400324),(149,8117540287063462060180),(151,34156102462244348481626153),(154,136905304703000),(155,15348127970173423124560),(156,29319919523416563444326425),(157,1769956437951479812),(158,15532721522146049171497),(159,1805985234970443780),(161,93393688858189271782424601),(162,136353670561861),(163,981889733067243675),(164,8855446078258770772049),(165,15839617226),(166,990910679572062229),(169,96717644530285398955630619),(170,104465887043753),(173,122608902586519),(174,3407744429058831842530185397633080),(175,106389051217824414873919509),(176,8781713157805590405283),(177,130869614444426742494085140),(178,1139522868662984858),(179,119859452272791),(182,119857237680279),(183,1085496718383489200),(184,76169411041232688092741781),(186,9187437916045381542040),(188,15772328098),(189,213860246470686),(190,871577494587040455893816377430),(193,1121523864859771033),(194,136901480063151),(195,96718677764131257345040425),(196,8782516118614831367528893548584985),(197,927847638392807593),(198,102767992727044730833797205),(201,8707921668563799457955),(204,1121528812661973145),(205,1053964920901877919),(209,479136349937748310583274581436438405128196),(215,15101321390),(216,309519165702284252952962465833),(217,15772205222),(218,215509513912350),(219,15704498285),(220,15033172023),(224,113812943855785),(225,123160269250711),(227,7464421968194166824600753199186017),(233,484582861975027746191918626326447489515538),(236,4326747480118880867212746429271124651578425348),(241,9187550529676975128734),(243,94569275629730),(244,1751936541212688388),(245,136895707996247),(246,927845989192491161),(248,1769950939722170372),(249,1324087980348203042),(250,70428046532839212619825289),(254,136901411995702),(256,819747499278868537),(257,136352864542825),(260,819750800968704162),(262,106389051204313617334280223),(264,279803768318201326599764410372),(269,12765583798754507153434),(272,8376907545761727824966402764660740),(273,132506923630758),(274,240188780772721990179609911321),(275,2292184664665857762898553426280480),(276,1067482319874113739),(278,9187487477082564780201),(284,264946674236744958718098243588),(287,1117002666804420677),(289,106389641527147773230252111),(290,12885426231),(300,1135030266232520877),(301,1085498367248294089),(302,973113960970617084836604772356),(304,34155881083315360988045385),(306,225328059175747842285173432324),(308,1044945626750951593),(309,3726625146794364149781),(310,279798025736176287515788148740),(312,128452353101016640017219620),(313,7084405511049885106344),(314,96717644530288698027581469),(316,136901412487222),(318,123157516902454),(320,8744603467185351049364),(321,499957837989265438),(323,279803768318286905440125542404),(326,11476992165),(329,65305546098179376534503584655198011396),(330,130857723322538),(333,67405731983802638340915351),(335,8117526769666905809044),(337,136355549347945),(339,1121499673590669460),(340,13825990839),(341,136902688039065),(342,7379562404181669642273),(344,1135043461243666541),(346,128452316392185424108691497),(349,792354168956826382205434232892),(350,132506923385002),(351,3121499),(352,129206173876410),(353,1044945627287838889),(354,229256563482677),(355,264946674236686412472698241028),(356,72846562344919969698341033),(357,9150566961835326505053),(358,279806791370849825647346753577),(359,594281343638898662748470952072),(360,132506923229353),(361,614054530138126393590352691218),(365,9335047913924818444441),(367,93091900179186579851739161),(368,1878069771338784859),(370,4612172460519766843466),(377,136354475212895),(379,1058449279075770522),(380,6752323574330410852500),(389,16644964464),(390,864791196094103609),(391,2292152469157117802024758612819972),(393,8855446071659553693792),(395,8855337980870450290752),(396,864791195288543289),(397,96718234970215894479085593),(400,34156102462244348481675305),(401,945866985912697027),(402,15772401854),(403,20771479618803674398697911343169339465),(405,756688308402659385),(406,14631469219),(407,959367338091905177),(413,732894659137884303668652851236),(414,13355929156954310008867),(418,1058448729051619482),(419,4868332962467376102313759678930998),(420,7139687984254075314605736073895961),(426,4543797081275471995963021739606164),(428,1062978718837366954),(429,66498890031626629506572450),(431,17780270328607835364028268547213066244),(432,936859786456588471),(434,1139532215988355228),(440,8265145761001232588966),(449,12080046132),(454,1085498365369049257),(455,1071984269831102639),(462,41210936123060651407057474781035978856),(463,616561847269155022634803265588),(464,959370087005331609),(465,16040943774),(468,6490787066965084969836955658838069),(471,864790095777169465),(473,75263491484806059574755481),(474,1715923141249425434),(477,4612194980714980483113),(478,136904230961248),(479,1135012671898730676),(480,55010736987426550482116649),(481,1135019818925662394),(489,124259445407907),(490,1121495824360300692),(495,1022434226019434677),(504,136903493230745),(507,102816686727334),(508,7464206541237527701206335371026465),(514,106389051217824415880847389),(517,4612100382582213353508),(520,9187437915495692828825),(521,8633950029289935356063),(523,75264487753106725658763400),(525,129207784612002),(526,119860593516741),(533,309514329630070911312536723481),(541,1121523864859762841),(543,1459212463790161989),(548,112163609419970),(550,12214632535),(553,623997044287548750772053639280),(556,841866934382196247516467134518),(560,113263121064130),(563,732894659248564759864371609625),(565,111225344864161882050404425),(570,15168348322),(571,128107400323239),(572,4612172441275964235818),(573,15234949269),(574,74962256325243360108675238),(575,279804977834523939713378164781),(576,104465886945430),(578,11274739752),(581,8670929096825860694165),(584,1121496924677234840),(585,1121513417418907801),(588,9187437930888989941928),(592,14020088508101866037307),(598,37783101295547712759570500),(601,1071980969618497705),(605,7416419880579802407048),(608,11990861072357764194370),(612,12986944728738331992133),(614,1603338648727298125),(615,126941195970631135958483012),(620,594281344819634416248291901576),(632,102815747006615),(642,127558517121190),(643,124259780911270),(667,119860996235427),(675,37783101309053563638030404),(688,11363757335096324431908),(691,3121509),(696,136353670168665),(699,855786745685713044),(703,6490965352095059700885056257687612),(707,1720483),(710,16644472884),(712,16643981367),(713,103366643867675),(722,4612194982366664163396),(736,1491044),(740,37783101322573159686963280),(754,12544195846072802320452),(761,29319919505400516070252573),(767,111225344855152482161532969),(776,123709890928812),(781,13134563722822712467501),(800,1139541013624758459),(810,102266259726501),(811,129207516127422),(821,279804977834532940315026071577),(849,2031798),(874,136355549610089),(885,13134563722822712729677),(892,13134644787616005333065),(896,139104127639708),(898,138554573168874),(899,8781708649255744790703),(901,138554371817629),(934,9335043405377388781716),(937,16913465468),(943,106115154485414),(951,1058450378587398298),(992,14899667119),(993,3514721),(997,3547457),(998,3383611),(1005,932356736383549611),(1012,12544348973408136634373),(1014,124825059142337090847719446),(1028,3514715),(1030,3383643),(1031,3416379),(1032,3416411),(1038,37783101282031965806698569),(1039,101717107744808),(1040,3252519),(1041,1116993324109987880),(1044,3449129),(1053,846779546565132440),(1055,3416373),(1056,3449141),(1064,10403119255),(1081,3481929),(1091,3449173),(1094,3383639),(1096,3449175),(1103,34156213169750180115161129),(1105,2892123),(1114,4612172457770585071684),(1115,12986944727088997507152),(1119,3416427),(1121,3481963),(1124,112162871140533),(1128,3023201),(1133,1049451976231239849),(1135,130856984699039),(1139,76171477301774766407581764),(1140,13134568226422339772457),(1141,131954281685163),(1144,12080996517),(1152,96718234826097957422948393),(1154,11363649248705603084329),(1155,136903493492920),(1166,13134644789265474297892),(1171,139103053717676),(1179,1071985916682657955),(1181,828761848514101396),(1182,102266125508775),(1184,309519166034519324153791078441),(1197,139101912670389),(1200,4612172440176251281428),(1204,136354475475033),(1206,114856808138313647308636219),(1213,138554573168797),(1218,106389051217826615373594649),(1232,123159530635353),(1238,484580037182980160021047407897793823842332),(1242,14020507397294648033377),(1252,8855509136350269907053),(1373,136354475966553),(1374,1116998272918429749),(1375,136354475868249),(1390,14020088508101866037301),(1391,106115422920858),(1397,14020088508100859404347),(1398,106389051217824416216391709),(1399,131954818482281),(1400,1925330),(1401,3481957),(1403,995399983804162202),(1408,96716463925156082222358553),(1414,13355951676603929239594),(1415,1071985917487964323),(1421,623992812530671267157087068330),(1423,11363757331797856657444),(1424,1121496924677259414),(1426,169328549208069),(1432,3416405),(1441,869299193969549462),(1442,3416445),(1443,54407270255861656078426177),(1445,101167352062102),(1446,8117540287063797637315),(1448,1711436584052072507),(1449,1121500773102297238),(1451,864783495015989297),(1452,1139515171880214682),(1455,3416421),(1456,53173988189125156632816830249959915576),(1463,100617462030486),(1465,103366643867802),(1466,1071984269831102633),(1467,869297544701878422),(1469,1589821251902939156),(1470,106115154485398),(1475,99136086627477145067790406),(1478,132506319397030),(1479,71334740848004541286244489),(1480,76171477301776965430919351),(1481,12544200349672429494291),(1498,1711436584052072501),(1500,3481969),(1504,111225344864161882050142249),(1507,12953510057),(1513,11363460092572981239833),(1526,106389051217826615440973849),(1527,732894659248564768110910160904),(1532,13134568226422340034633),(1535,1121499673590669476),(1537,111225344855152483302449200),(1541,106389641527148872808964169),(1542,127556637876387),(1543,130855172759715),(1545,106389051217826615239647257),(1546,13134568226422339837993),(1549,8458299659202765846484612114980900),(1554,138554573144173),(1558,14899724463),(1560,113262516986019),(1561,107212988154007),(1564,12544240887017348177993),(1565,119860459299015),(1567,2292184664666115886695801392857120),(1569,860289794953273506),(1575,3449113),(1576,3449189),(1583,1603340847951945733),(1584,1076488965346123938),(1586,104465886896278),(1590,111225344864161881848815657),(1591,104465954169001),(1595,37783101322570960462118960),(1597,1058450378654703779),(1598,8781708649256550088871),(1599,14899724399),(1600,559612675604581568353790091422),(1601,14228570196),(1602,1711436585126076507),(1603,855787295844130979),(1604,60755311598650549368701076),(1605,130857454584003),(1608,14020088508102268952667),(1610,14227767351),(1613,11363757330148387692569),(1614,1067481766225600674),(1618,846777347407716521),(1622,1135019818925662388),(1624,96717644530288698296016921),(1627,16107618416),(1629,15772328131),(1631,15772303523),(1633,864790092891062333),(1638,1053967122341511371),(1641,1085498367248244934),(1655,9150593986731625611357),(1656,11363649248705535975465),(1668,130856783405239),(1669,96718234826099056934559785),(1671,123159531028569),(1674,96718234970215894344867865),(1676,1711499815500619836),(1677,106389051217826065685258313),(1684,107598382910851808959569961),(1686,136903694655657),(1687,96717644530287048760139807),(1698,1071980969417171119),(1702,12765583799854018551837),(1706,864793395117137981),(1708,594281344819634415148780257416),(1711,309514329740868485289634914357),(1714,554634920701109858978455003177),(1720,9298154414233064259749),(1725,1067477920552427668),(1726,1116998264529788969),(1729,954870333856481429),(1730,1896074823731028004),(1733,13624737991),(1734,13134590746069744132137),(1736,96718234826099057001693231),(1739,111225787599531549473415248),(1743,13355951676603929239626),(1745,1139515171880214698),(1747,8117540287063797440665),(1752,1121500773102297254),(1753,4612167960768899620909),(1755,103366643867818),(1756,1008908033638965337),(1757,96718677547953526690521113),(1760,15532644956004581548073),(1762,104466155413658),(1763,12544200349122673680409),(1764,12544222869319833788441),(1769,11363487116369768685587),(1772,7121267470700773654676),(1773,13577312604388730855503),(1779,240188780772717486579781115929),(1791,13134590746069744394313),(1795,1711436585125814331),(1797,106389641527147773230243913),(1799,136902688022681),(1801,94569275646117),(1809,136903694680233),(1811,111225344864161882050142255),(1816,1711436583985127484),(1820,1080969476504428716),(1822,1121528812662096025),(1825,1071984268488851614),(1827,11584848046354197815322),(1828,132505044328614),(1833,116012369821862),(1835,4612181473217049231402),(1839,12349530287),(1853,94909827262544455701856282),(1867,104465886994582),(1872,8228198220861722239142),(1875,11585118260682169860122),(1878,12544200349672429494301),(1883,106663500800151),(1884,111225787599531549674766384),(1886,8302025742199402438809),(1887,114856808354493030586097756),(1891,9150449850652828827709),(1892,1715930838636208196),(1899,107599010113662765448470569),(1909,873798943896707223),(1913,11584848044704527540250),(1915,1139540462862434485),(1927,39881586512052321653130922690618368094),(1949,14020606465495427686492),(1958,623994323982949552891488075886),(1968,7158165462447820128407),(1975,70729244807920410675757142),(1978,136902687924377),(1980,37782916828106974120386619),(1995,128655075131479),(2000,8633932013241286017178),(2003,4612100382582213353492),(2005,9298226471827102138524),(2009,810740296265965623),(2022,12886392896),(2023,13825990843),(2026,127558517121227),(2027,136901949841577),(2038,113813078073507),(2040,1121513418693976233),(2041,123157516910679),(2042,15033876576),(2059,3894638629537421891186809117278261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c07d879d0195 0x3142f8802d11ee 0xcc66140fb8f42 0x1c718877308a6) (w 0x1e8407d879d0002 0x1c9c14a4141818a 0x2ffc06086551d7e 0x1b8c3ce8141030a)) (q (w 0x3ec718877706fe 0x1c06285f10f42 0x117c05340c18002 0x46c1b0875b065a) (w 0x190c056819f0a16 0x343c02485410c8a 0xd0c000853903c6 0xb42f883ef0552))) (q (q (w 0x71a07dc0c1018a 0x2941558025036e 0x16dc24b80fb0cbe 0x221c5dc880d0f86) (w 0x23cc47a88ed11ee 0x1e7411680eb1e76 0x400380c50be2 0x342406087c1005a)) (q (w 0x7b2052c79307ba 0x29439880fb8552 0x882052c0c10686 0x1fa46058a6b0dce) (w 0x23b447b88870f86 0x17c40128ebf11e6 0xb40008007018a 0x343c3ce80eb0f42)))) (q (q (q (w 0x46e01480c10a72 0x494160815b06a9 0x19140568497033e 0x20343e185410b6e) (w 0x23cc47688f7110e 0x12429c8d0f00fa 0x3142f8811b1e76 0xb41a18001000e)) (q (w 0xaac05287a10f3a 0x67c092411b8182 0x1f0c2a08645015a 0x26d447988f7110e) (w 0x322c33089c90ed2 0x81428184ff1dd6 0x46c1fb81ed05fe 0x406285f10092))) (q (q (w 0x2943c5802d0686 0x14e41558d0f0f3a 0x1ac4063411b8182 0x30429c82ab0236) (w 0x2943c787a10f3a 0x3063b08112814b 0x343c2f88773010e 0x3ac05280c50a72)) (q (w 0xcb408440878f3a 0x16e405680e0818f 0x224440685410ad2 0x23cc476856d110e) (w 0x114422d87590cc6 0x1a3c34580ff1ede 0x4140168025018e 0x21c70786af1eea))))) (q (q (q (q (w 0x1e743d0878d01d6 0x1c06285f10a72 0x822070c0a50002 0x402b868b07a6) (w 0x28846368a2c8213 0x23d45dc876113d6 0x17c40db8f6f01fe 0x29408280251c1e)) (q (w 0x21c357879d01d6 0x1a1c26c4105818a 0x1e4c6168731059e 0x4141a9804300ee) (w 0x1abc2d3879d01c2 0x158203bc0870f42 0x116460989cd04d6 0x21043e185410a7e))) (q (q (w 0x3fc47988f7110e 0x17c43d08fcd168e 0x268401680a5018a 0x21e01c80770a72) (w 0x2c340f48235027d 0x3e5c22687ef0fe6 0x132420c80c30136 0x16e40be8aed0196)) (q (w 0x1fa42a0853f1f9a 0x221c461880d0f86 0x23cc47a88ed11ee 0x1e8401280ff05ca) (w 0x6dc04382d50f3a 0x400380c50be2 0x14e44d0802d014a 0x1a2a01cc03900ee)))) (q (q (q (w 0x1c9c32f8109018e 0x74c4e540878002 0x26c2648f97089a 0x5f46098aed0196) (w 0x150429f8fcd0b72 0x3144443880d0f86 0x3fc47988ed11ee 0x1c06285f1010e)) (q (w 0x268401680a50002 0x1e7401c80770a72 0xd1c0608cb6800f 0x1dcc00386a90d5e) (w 0x268405280c50be2 0x1e8401c80770a72 0x139c27785c8800f 0x272c09e89de8073))) (q (q (w 0xeec5284077826a 0x1a043ca8713ea 0x21c50740078f3e 0x198406480e6810f) (w 0x3f5402a409b8cc6 0x31ec656819280ab 0x5ac57b40a584a6 0x15642ad84dd0c3a)) (q (w 0x208402840c182e2 0x7410b405183e6 0x261451340198032 0xcc47b87c304fa) (w 0x1784516879d1462 0x28ac0d680011452 0x30e51089cf0f3e 0x178403981dd1459)))))) (q (q (q (q (q (w 0xd343d78a051456 0x1ec40c18a21060e 0x28940cc89eb1452 0x1ce3d48a35000e) (w 0x281403983c11461 0x27ac1a88a21069a 0x43ca8a3506a6 0x2894003827880e7)) (q (w 0x167c0398770818b 0x1aa45184073818a 0x28b43ca8a350776 0x167c71189eb00e6) (w 0x31e039876b018a 0xb6c21785a51469 0x3446d3855b0bb6 0x167c35b83d51462))) (q (q (w 0x28b406b80730d26 0x1ce0628411018a 0x7f2062c49705c9 0x1ce0398a05018e) (w 0x31e0f884310cd9 0x1e8413c80730185 0x30e108864880e7 0x16a065c0d106b5)) (q (w 0x57c06140e18002 0x39e0b383748187 0x32a082c1af0f69 0x1aa084c0d1169a) (w 0x22c00484a70fb6 0xdf2035c2510496 0xde01b808b82ce 0x1a2c348850711b5)))) (q (q (q (w 0x1d64068852f03f2 0x46e0db8e068227 0x48a092c169001d 0x55c16c41238c2a) (w 0x2dcc0b682fe827b 0x34e19a83e701a6 0x41a09fc66702c1 0x5063218405099a)) (q (w 0x4a20a7c7131c4d 0x2922094c49f0936 0x10bc27141518052 0x2a7c44f89f882af) (w 0x2a8452a8a9d1426 0xd040ff83f682b3 0x1a04053830482bf 0xdfc2bf4161884a))) (q (q (w 0x49c5308b730556 0x1f0c3e585b91c16 0x23b447b88f9101a 0x29dc088805b02be) (w 0x3dc3ce8a7d0f42 0x1e7c016800714e6 0x28320afc79500de 0x1c5da877b0232)) (q (w 0x1c3d08a4f02be 0x1e54037879f0222 0xe5452a40f781ee 0x46664287791426) (w 0xaea0afc3f102e9 0x215c4618b61161a 0x56468c82e111ea 0x20ec119837f036e))))) (q (q (q (q (w 0x114c1838343006e 0x161c1fb8db11ca6 0x1e841f38c65040a 0x1e7c00d805b00de) (w 0x22c643401b8f3a 0x1e5400d408b8392 0xd0c3b680c082b3 0x1e843cf8b5305fe)) (q (w 0x3dc068879507ce 0x3e8463080568183 0x43a02bc37d1b8a 0x15c75b88510842) (w 0x56423a80c101a2 0x15e1f3879f01ee 0x292060c0f702f2 0x5a42788b531f56))) (q (q (w 0x31ec3b782530746 0x1e5402b80c10112 0x2c6a02bc3e70f42 0x29663d866704a6) (w 0x6a060c1770789 0x1e7c07b8123014a 0x95a00dc05707ce 0x5b418282a115e2)) (q (w 0xf9c6db8b7302d6 0xa845788fa0814b 0x36c45a9816d06fa 0x96405281770182) (w 0x15c1f387a10f3e 0x1e5407b801b01a2 0x6e00083e71fae 0x232426a84d30ab9)))) (q (q (q (w 0x232202bc6d706f6 0x2961bd86dd1af6 0x294125836d00b9 0x2ac0cb80570746) (w 0x32ec65f875b0916 0x2f41f583a280af 0x1d6406882f70756 0x1e744bd405780ae)) (q (w 0xbdc32080571f56 0x30c202bc3d702f2 0x32fc129805706b2 0x1e544bd405782f2) (w 0x51c03080990f3a 0x32fc2968cbb0cce 0x15e0bc805706e6 0x15e02b893702f1))) (q (q (w 0x1765438e0b14d1 0x1ca02bc72700ad 0x15c030c01b192a 0x15e3ca806f000e) (w 0x1c04cc79500dd 0x1ca030c061014b 0x1ca055c01b0372 0x75c09440c18ec2)) (q (w 0x326c058826301ef 0x1b0c58683950ac2 0x2a245438a5113b2 0x37c1c18b250ec2) (w 0x2104186879d004a 0x46447a88c311e6 0x1cc037805b036e 0xfc43ca80570036))))))) (q (q (q (q (q (q (w 0x2c63cf800100c2 0x190c32285170559 0x2c63d080b081bf 0x178465b88a501bd) (w 0x1e840dc805b05c2 0x165c0db8001005a 0x3fc43ce806f0ad6 0xfc405887951a5a)) (q (w 0x18402b801b00e6 0x9146368cb680c3 0xb8446685c1090a 0x6c0308073036e) (w 0x94000805b00de 0x2ac3ca879d00ae 0x274c2c783268037 0xc5c5268a5914b6))) (q (q (w 0x1e7c3d0801a80af 0x1ad425081348037 0x1fc3b88049153a 0x2d141628a13069a) (w 0x167c52a801b0052 0x1e7c4ee800714ee 0xa9c6b881f480c3 0x1fc06b832f0092)) (q (w 0x10ec2cf879f0036 0x1c1f88a768093 0x1fe3cf89dd00de 0x12670780490765) (w 0x6c01481870779 0x359409a40ab93f2 0x2ac03983431c7a 0x215c0248a13063a)))) (q (q (q (w 0x29dc03f89f900c2 0x6c014806f000e 0x1e543cf89dd14aa 0x28c02384168093) (w 0x3e47f980478d62 0x1e743cf8a850092 0x2c84018807a80c3 0x1e7c0528a768063)) (q (w 0x33c40ee814280f7 0x1cc54e80311426 0x295400d80290ec2 0x1844fc804901f2) (w 0x299c3ce8aa1150a 0xc63cf807b120e 0xa454e8cf1073d 0x20fc7f989f90036))) (q (q (w 0xc40f78bef104e 0x2a841898a670076 0x3e4542879d120e 0x295403089f90652) (w 0xc603d80490f3e 0x284c54e83bb0131 0x1843ce8aa113f2 0x3fd201dc79f14aa)) (q (w 0xc401d83370f3e 0xee09084928063 0x3443ce80470931 0x1cc00d803b0922) (w 0x11c64140498ec2 0x382c5308e0f0afe 0x23dc47c87c30f96 0x293c53e838716a2))))) (q (q (q (q (w 0x1bc08880070f3a 0x124000805b0f2a 0xc43cf801b0052 0x4215805a808f) (w 0x241c183833700e6 0xa45398a5113b2 0x1c02380310036 0x2baa024ce0f00de)) (q (w 0x163c03888a5168a 0xec3ce89d91516 0x298c5398a51005a 0xa403780070092) (w 0x11c018879f0036 0x1b1411c86c28077 0xee3ca803a808f 0x1d1c5ab86e51e1d))) (q (q (w 0x2bbc0e380150a2e 0x5446880de802b 0x1260d5830e802b 0x6b44d0802d0c89) (w 0x23dc3e1803113ae 0x6c0148a4f16a2 0x2752030c79f000e 0x178400a40718af2)) (q (w 0x1e7c0378453005a 0x402d803b0062 0x1c200ac79d004a 0x5402b811d0aea) (w 0xb42f08af1004a 0x1d43ca806f08a6 0xec018879f0876 0x56000805b0f3a)))) (q (q (q (w 0x1bc2298c2500a5 0xa4000803b0f3e 0x1e543ce80250036 0x9600a8af10d26) (w 0x34423b876b01e1 0x27c200ac015004a 0x1745268a0b0776 0x21c47b87c31c16)) (q (w 0x1e5403785e112da 0xec018801501d6 0xa4000805b0f3a 0xf2c0d140158036) (w 0x2c941d481df0af2 0xebc018840b00ee 0x23dc3e188f31082 0x25b447c87cb0576))) (q (q (w 0x6c6aa879d0052 0x2732012c79f0076 0xc401289e91a2a 0x25b447c87cb1aaa) (w 0x6c014879d0076 0x9480b8a08804b 0x20343e58d4d0576 0x25b404388ed11f2)) (q (w 0x114c6aa802d0bc2 0xaac1d7879500de 0xa4000805b002a 0xec018879f0036) (w 0x357c03740158f3a 0xa4000805b0f2a 0xec0af40258036 0x2945064015802a)))))) (q (q (q (q (q (w 0x262016c0150076 0x14e155801500c2 0x1e7c02987950221 0x14e07085b1002a) (w 0x52468780250059 0x7ac029879d0f3e 0xc400a80a514e6 0xec6aa81b0802b)) (q (w 0x1cc00d80290792 0xb1404c4025802a 0x6c014802d90ae 0x14c480848480a7) (w 0x5465b80730702 0x14e3ce801b0052 0x28544f480250131 0x32dc0398fb300a6))) (q (q (w 0x9143ce803b002a 0xe0a012c01500e6 0xee00a80730076 0x32c2029c0150181) (w 0x1cc1e489d9005a 0xa400a803b0702 0x6e02980310036 0x1bc00383f114e5)) (q (w 0x94029801b0f2a 0x1e8400a8073048a 0x4cc0968128800f 0x1c49f8a491562) (w 0x6e0038752802b 0x9600381050649 0xa600381050f25 0xb636d806b0db1)))) (q (q (q (w 0xc61ba812506f9 0x17c0b6403b89e2 0x2ac2029cfa104ae 0x29fa02bc007073a) (w 0x2ac455a82cb0a8e 0x23c02b405d800e 0x15da02bc0070546 0x18602f83351b06)) (q (w 0x51202bc0571e99 0x16b402288e71ab2 0x18402b87a716ee 0x3424387871d0cfe) (w 0x18c02f80110336 0x319417f83050002 0x123a02bc00707ce 0x1402e40618a42))) (q (q (w 0x18404780071572 0x1ed419a80450ae2 0x1c7433f840d078a 0x44032819b1a12) (w 0x15c12b837502d2 0x344054841f084a 0xc140008c651f42 0x15e00383e705fe)) (q (w 0x1863d282730ead 0x286c64885671dad 0x2ac45558a011546 0xc2c04780071572) (w 0x18415180291bb2 0x342472181af09f6 0x198434184130142 0x1d6c0e58fa10cf6))))) (q (q (q (q (w 0xc14000805b00ae 0x632032c00707ce 0x202444388f70ef2 0x44408a85b91136) (w 0x36e40228d7b019e 0x36c19a82e31192 0x3eac1bf86210336 0x1d6c684874f0ea2)) (q (w 0x15c38e87a506ea 0x16c7d08c9d024e 0x1b8c1f382ff0002 0x19438287a30e16) (w 0x1d2c6844045800e 0x724018837d032a 0x40328705008a 0xc140ff83e7060a))) (q (q (w 0x14c073403187ce 0x395c55540459f42 0x14e0038ab91562 0x1d6c0e281911901) (w 0x114045803b039a 0x15e00083e70062 0x34240d7850701e5 0x22c04780530e1e)) (q (w 0x11401d81cd0466 0xddc1bf80310002 0x3512018c3e700ae 0x9343ac80a7084a) (w 0x2041f38037054a 0x55c464403b8002 0xa6c41d857100ba 0x1c00083f7066a)))) (q (q (q (w 0x29fc6e389e4808b 0x156477588870596 0x1de423d866111e6 0x2a340228ec71436) (w 0x1d6c666808f1572 0x1e9c61287050076 0x1e8c32686510c9e 0x342412682a100fa)) (q (w 0x2041f38037054a 0x3a5c00380310002 0x16da018c3e70062 0x16c1798ab919de) (w 0x164201bc0070002 0x1e9452e403b800e 0x16e2022c007011e 0x16c17986a30b26))) (q (q (w 0x286a02bc0070002 0xdfc4648a01120a 0x1bf4351805705a2 0x23cc4208cef1556) (w 0x2a8c64288ed101a 0x16c37187a3008a 0x1c3cb8ab90002 0x32145204057811e)) (q (w 0x24f415e405d9c0e 0x15c3a782290446 0x2d4202bc0010dfe 0x29246778037057e) (w 0x23c00380011572 0x125c3cb87a3008a 0x1a22032c0570296 0x324644405580aa)))))))) (q (q (q (q (q (q (q (w 0x87420d80fd0b5a 0x1840ad818f043e 0x1e4c0b78cad09a2 0x3f3c20e8c3b011a) (w 0x1aac669801f08b6 0x1e8c000825b171a 0x197c02283f30f2e 0x16438c813f0296)) (q (w 0x7e003805700ca 0x33bc01b82bf0ef5 0x2dcc1bf808f1572 0x362c35681b30412) (w 0x1e8c000801f00aa 0x1640a584970f2e 0x19409f865f005a 0x7e00380570e32))) (q (q (w 0x2aaa022c0070d79 0x1c4f24057800e 0x1860038a1a80b3 0x2aea032c00714fd) (w 0x1c546406b800e 0x1c600385ae80df 0x1ed2039c00714dd 0x1c55c4077800e)) (q (w 0x1f60038ab480f7 0x2ac203fc0071465 0x1c52e4081800e 0x22e003893e810f) (w 0x2802046c0071545 0x1c1ae4099800e 0x28e003847c8143 0x35f2052c00712d1)))) (q (q (q (w 0x1c41140a9800e 0x2c6003858c8157 0x1a8a060c007157d 0x1c2b840cf800e) (w 0x37e0038e7a81b7 0x3b1a073c0071579 0x1c5c840eb800e 0x3f600382b081f3)) (q (w 0x80a082c0070615 0x1c11f410f800e 0x1600380048223 0xb4a08ac0070da9) (w 0x1c1794119800e 0x1e00382a2823b 0xe345ba84270219 0x38e4637410d8d5a))) (q (q (w 0x1acc0ff84bb0122 0x23c04c40438086 0x48604780868123 0x22a092c81f019d) (w 0x1e40684135811e 0x50e2ee8c3880f3 0x96a0a2c6b30585 0x1acc13441478e3e)) (q (w 0x600080d28293 0xa4a069c62d0311 0x163c1a4415798be 0x6600c81d882b3) (w 0x16a00ec01d0055 0x16c425e402b8c0a 0x57e2d884b680b7 0x420b3c5b10a6d))))) (q (q (q (q (w 0x16c400740118b62 0xb609f802c801f 0x34a031c0630e99 0x743a440d38342) (w 0x198c10280f4803b 0x1fc188809881eb 0x346c024416b8402 0x9b20b6c5170c92)) (q (w 0x4820b7c5df0bc6 0xcac0ae4121870e 0x4143788a5700ae 0x10406d801b0242) (w 0x7fc17a82ef0192 0x1954348841b04ee 0x13f42588fed1886 0x940048d09078e))) (q (q (w 0x1e9c3cc88df035e 0x1c9c36d814b003e 0x2df2020c6e30cbe 0x36e03b80f90386) (w 0x3bdc20d805f06c9 0x195c2538fed1886 0x1c9c36d814b09fe 0x134750405f8cbe)) (q (w 0x17c154801702be 0x38406d875b0852 0x1c9c36d814b003e 0x2d6406d40178cbe) (w 0x10400b83e7005a 0x52c393865f003e 0x584578402d8dc6 0xe3c1f68d45049e)))) (q (q (q (w 0x197c39386db005a 0x6a016c6e30162 0x2d2c04d4041836e 0x198c33083351dd6) (w 0x1060168040809b 0x20403e86e500ad 0xb43cb808f00bf 0x1e5c07e402d8082)) (q (w 0x4c42df404180be 0x43404c405f836a 0x18418380e70152 0x6ac0d2804a8137) (w 0x17745bd8c1281b7 0x43611d811881fb 0xba417683330519 0xeb46d18b5901ba))) (q (q (w 0x16dc451864481bb 0x178417081368243 0x23408e80c10a2e 0x4de03d807300fa) (w 0x5ec08c80b5020d 0x1bc402b40b58116 0x4661198478820f 0x11c00a838506d1)) (q (w 0x20402086c30116 0x354362414b82a2 0x1afc020808b0d86 0x57610280f081ab) (w 0x57e0b58319010d 0x79a0b0c3b91949 0xcbc1d0827f01ea 0x82c194804500b2)))))) (q (q (q (q (q (w 0x1e5c04380cf060e 0x3c60fb80f082d7 0x1c2027c0d1009e 0x65c61980cb0f32) (w 0x584493830105fa 0x2ac18380cf01e2 0x134067816b0132 0x5ac04c804f0eb6)) (q (w 0x524065c0cf060e 0x249c09540f1819e 0xe842ce827f12b6 0xca402c832f01ae) (w 0x33c06580f10132 0x13c3ad40cb810e 0x4ae223829e81e3 0x367a065c08f0195))) (q (q (w 0x235445f87c302b2 0x1fa0acc46b119a 0xf7c078403b8076 0x47433580990666) (w 0x23401d808700ae 0x1cc3cb807d00b2 0x161c199804e82c3 0x1c433581090132)) (q (w 0x5844ad8057023a 0x23401d808700e6 0x13e3cb807d00b2 0xf9c64382a11939) (w 0x13a038c83b1b6e 0x89a084c03b0292 0x1e4c3878c3f050e 0x119a0b0c3c71d42)))) (q (q (q (w 0x216c41482b500a2 0x15740b0831b10b2 0x384c25f84470376 0xbb438481e703a2) (w 0x1e240d682f100c6 0x14609782b9000e 0x18e32488d10bfd 0x84468a82b510b5)) (q (w 0x8420b5c3cd050e 0x313c15a810101c6 0x5ac18d885910b6 0x4bc02880ad00c6) (w 0x4e40848099000e 0x474052807102a2 0x3843c4805700de 0x20401d808b0196))) (q (q (w 0x21c02c81ad0082 0x13c3cb807d011a 0x4c407187ec809f 0x21540b582b50422) (w 0x4bc68a806310b6 0x4e40848099000e 0x47405280e100ae 0xdfc1d6815100de)) (q (w 0x6b43cb807d009e 0x204043808b00b2 0x1d2027c08d0082 0x1343ad80f1008a) (w 0xe844ad812b0f2e 0xec02780d7066a 0x54c163404f8f32 0x16e40a7831b0302))))) (q (q (q (q (w 0x22bc4088bb90f96 0x191409088a51152 0x1c15c811d014a 0x1640d6879700fa) (w 0xee465283a10132 0xac493808d04be 0x10402785db0c1e 0x21c04580cb0102)) (q (w 0x1e4578402b8076 0x1c3c051855e809f 0x2ee433a8bc1085e 0xc6c42c885b18a2) (w 0x199c65f815102c2 0x384c0f382b91076 0x36e408e8099000e 0xbb417481d10666))) (q (q (w 0x34371870301b2 0x2340d6808b0f12 0x1e5c03e83a100b2 0x21c065804f00ae) (w 0x363cc803b0056 0xeb43c28799002d 0x23c01d802b001a 0xae0a48006801b)) (q (w 0x2fe2021c33f0085 0x2ac182404f8de6 0x19841668fa11d6e 0x1d6c1f380810cc6) (w 0x15c04b80cf15e2 0x1463cb807d011a 0x33c18e80ab07ed 0x1ca031c0b1060e)))) (q (q (q (w 0x1e64047808700a2 0x36a028c00d0162 0x191432182430a2a 0x306c413833a80e3) (w 0x28400381dd0b3a 0xbfc24081ef0156 0x19847d08eb7060a 0x33c3ad83e70cc6)) (q (w 0x34058809715e2 0x1e5c03e8057010e 0x18c3cc808f00a2 0x146006808f010e) (w 0x1c3c1f381130f25 0x3843b0815900fe 0x49404a407580de 0x26403a8059019e))) (q (q (w 0x1cc0208081059a 0x21c02b808d00fa 0x34400680b1011e 0x1e640288797022a) (w 0x7e4022868880eb 0x2c3a03cc1b30e4e 0x1d439380791b16 0x14406887590f2e)) (q (w 0x1acc44f809880eb 0x33c6078c0d0e1e 0x1e145c7822a80f3 0x59447888eb0cfa) (w 0x13c4684883b0142 0xfdc0ad80ed0322 0x24067820518ca 0x1e422e8fcf00b6))))))) (q (q (q (q (q (q (w 0x48c009800d0162 0x15c043807501a2 0x23c040879700fa 0x1443cc809701c2) (w 0x1c9c04480ce8027 0x4e02880d10026 0x4a40ab871100bd 0x204020808b01aa)) (q (w 0x391c1af85be80a3 0x353404580510266 0x1c4c02340518102 0x31fc023405b80da) (w 0x164240800b01e6 0x43c02181450382 0x104040805b00a2 0x1f402b80870116))) (q (q (w 0x1bc046811d1a9a 0x8cc05c405f81c2 0x34408981cf064a 0x1b6393865f0eb6) (w 0x33c055879700be 0x2640e881df03ae 0x204445f8cf105ae 0x1e645af883f101e)) (q (w 0x4c0a8838100ae 0x34058808f010e 0x304388816c80eb 0x844021873f00e6) (w 0x32c41fd827500b2 0x1f404680870116 0x1e60408041023a 0xfd4388816f0c8d)))) (q (q (q (w 0x16204ac7490e7e 0x8440398bd30086 0x25e03e808b0a2e 0x21c045809500f1) (w 0x10408e807d011a 0x6b406140798102 0x43c0218059014a 0x34bc045809700f2)) (q (w 0xb6408e807d011a 0xb5c0ef8cf10132 0x1e602b80870702 0x5ea04ac3cb1b21) (w 0x304230814109ca 0x1a4c3598c51084a 0x6cc5ba884d0eb6 0x1e4393865f00da))) (q (q (w 0x2ac0e881df012e 0x38467882d70132 0x23469780570116 0xe0403e8095023a) (w 0xcf203cc08702a2 0x3534045805f058e 0x104070811d011a 0x1f404083210132)) (q (w 0x9c202fc057010e 0x17c0ef82b7046e 0xe0402b80410102 0x230c579807d010e) (w 0x264055806c80bf 0x25e0a881d103ba 0x1acc4788d8b0dc1 0x7fc5ba806d0366))))) (q (q (q (q (w 0xdc2036c65f0e4e 0xf1c0f783250a0e 0x1b404c8d0b0676 0x203402f865f012e) (w 0x1e4421883d0f9a 0x15c03e80cf012a 0x233445288270702 0x54403a88571a5e)) (q (w 0x3405880870026 0x1e5c3cc808f011a 0x16c0eb805080bf 0x22fc337861b1a9a) (w 0x22c5af880f1022 0x1922028c0810082 0x14445288cd07f2 0x14628b80570082))) (q (q (w 0x114444881030ad1 0x14403681b3109a 0x1f408a80730182 0x1bc08e87970086) (w 0xc7c04c80ab00b2 0x17c18380cf063a 0xe043cc808d01c2 0x23c043801302a2)) (q (w 0x3bca006c00d0162 0xe2409e40138262 0x17e047808080b7 0x262036c43d0bc9) (w 0x39c05480590086 0x2ea03ac087063e 0x3ab203cc65f0d66 0x1a4c04f40978bd2)))) (q (q (q (w 0x28637688e8813f 0xeb41f3800101b9 0x2dbc14040a3801a 0x1b8421480a7019a) (w 0x1e14381870104aa 0x197c578801702ce 0x28c070800d0e4e 0x98403e4017806a)) (q (w 0x3840a4879700e6 0x8c6c288a6814f 0x3f409c8c130166 0x177411284370bba) (w 0xad445280708047 0x2b42a088891662 0x1343ad81671276 0x2740118059066a))) (q (q (w 0x22c03e8007025e 0x15c07080650bba 0x1e5c04c82d5005a 0x21c00b8081014e) (w 0x1e64046811d00de 0x54402b800d00ca 0x5e04780cf0146 0xb043798497099d)) (q (w 0x11bc3258451007a 0x221c43988a5170e 0x145c23f88891662 0x1cc08881150286) (w 0x1f407085dd00ae 0x1e640354023803e 0x45a00bc017001a 0x1f0c106824301d2)))))) (q (q (q (q (q (w 0x85c412882d111a 0x21a401f806f023a 0xae412e87d10fea 0xbc40218099000e) (w 0x1cc0138437019e 0x50c5c9853f00b2 0x20fc04b806d1b92 0x15c043808b1662)) (q (w 0x1f4070808d0bba 0x1f441c8813a804f 0x83c01f817b0106 0x2640ee82170032) (w 0x16428a80490086 0x379c45b864500e6 0x22c037811d1c16 0x17741218087041a))) (q (q (w 0x1a00cc08d00fa 0x6403980590086 0x4742f98e0b1bce 0x215c45280cf00de) (w 0x21c03e8027104e 0x23403285dd00ae 0x5c058879701c2 0x663cc808f001a)) (q (w 0x1cc08a802300a1 0x1e5c08e804300fa 0xc7c048815100b2 0x6403180cf0152) (w 0x23404380170162 0x3404780650f32 0x343cc806b01c2 0x5e19c8078801b)))) (q (q (q (w 0x14fa006c79b0019 0x3e9c205826b00d6 0x3ac5da88f3110e 0x18402b87a5010e) (w 0x1943d1808d0be2 0x66006808f00f6 0x1e94011c71d0135 0x151200cc08f0032)) (q (w 0x179c05f82df0cd2 0x1cc40e806e804f 0x1ec07085e70966 0x1e9c075402d801a) (w 0x1694337826b12c2 0x1ddc4798c5100c2 0x1bc403280e10bce 0x15c03d801900fa))) (q (q (w 0x33a01ec00d011e 0x9c02c803f8086 0x1c08a87a7010e 0x23cc4438841007a) (w 0x18407085e70eee 0x6403e86f100ca 0x34047805700f6 0x2b740028ec8804f)) (q (w 0x1bc4030808700ea 0x15c03d801900fa 0x9c3d3800d011e 0x7fc0498074807b) (w 0x6401e8007022a 0x9c067808f00c2 0x2640038dc0804f 0x1ddc4798061178e))))) (q (q (q (q (w 0x6403e86f10be2 0x234032805700f6 0x33c006808f004e 0xeec01f8098807b) (w 0x372402c803d010e 0x214039806101c2 0x17c43bb88f3110e 0x1bc40138065011a)) (q (w 0x15c03d801900fa 0x1c1200cc00d011e 0x341df4027801a 0xfe0068076807b) (w 0xf0a024c00d00f5 0x340014051801a 0x1ae00680f88007 0x25ea00dc00d0035))) (q (q (w 0x34012406d801a 0xa60068028804b 0xc2029c00d00a5 0x3401b4031801a) (w 0x360068136806f 0x145c02784310039 0x1064260843e803b 0xe4172404f8986)) (q (w 0x72038c5e11bb6 0x16942358c03051e 0x203447a8bb90bc2 0x23cc628866f11da) (w 0x33a00ec6f10066 0x1c400e8073002e 0x31445dc8c150132 0x1bc401988f311ea)))) (q (q (q (w 0x18435f801f00fa 0x5e1f9804901c2 0xdc2dc80210029 0x2640eb811d019e) (w 0x31444068c150cde 0x3fc6d988f311da 0x15c00b80410102 0x12407085e100c2)) (q (w 0xfa00bc08f011a 0xc400a401d803e 0x47406780370b72 0x77c0eb880d003a) (w 0x3ac5da840b11da 0x18402b8017010e 0x23402480e10bc2 0x27c0674017811e))) (q (q (w 0x7600f865f0e4e 0x4b409981df01ed 0x16e40188151163e 0x22c08e80cf006e) (w 0x23402480e10bc2 0x23b4420880d0102 0x5c00e80ff11e6 0x3842f0806100ae)) (q (w 0x5e047808d0092 0x1640398dd3018d 0x8604585990b2a 0x8a038c7a3002d) (w 0x8e03887a5011e 0x1c62f383b50eed 0x184416e814d0ce9 0x2d203bc25f03be))))))))) (q (q (q (q (q (q (q (w 0xe40274079893e 0x2640038d8d1a52 0x1bc400c853900c2 0x124011807d00ae) (w 0x1bc01b8e0b178e 0x23dc628880d0f86 0x178401988f311da 0x1f4024805701c2)) (q (w 0x23c0468023019e 0x19342af40398f4e 0x12a027c3250c9e 0x1d24388805b098a) (w 0x1bc40458c770806 0x23d45dc88f31082 0x23b43e680e10026 0x2b7447c87cb012a))) (q (q (w 0x21c011807d00c2 0x23c024803901d6 0x131424e80788097 0x230c5dc8d971b3e) (w 0x1840248add11ea 0x23c043802300fa 0x54753405b8072 0x184414282330d96)) (q (w 0x1c440da80210abe 0x9c02582af00b6 0x210400b80190102 0x10bc05688f51186) (w 0x23cc62886f10cda 0x1f340708013007a 0x1f2c0a8809511da 0x18402b8add11f2)))) (q (q (q (w 0x3ac043802300fa 0x4e04780490072 0x362c1e381190dc1 0x1c9c0d9804f0966) (w 0x640a880130cbe 0x7441dd80ab0132 0x2b416b81df03ae 0x5c075884105b2)) (q (w 0x3144378866d085e 0x12402b8add11e6 0x21c011807d00c2 0xc2009c039011e) (w 0x10bc00983e7009e 0x1bc400b80190cda 0x210416c80ad18a2 0x8c03e8add11e6))) (q (q (w 0x3ac0308057010e 0x4e04780490072 0x2f4c023870f01dd 0xc402c81510016) (w 0x45400e80430102 0x2104461806f0026 0x2b7404c88f311ea 0x22c02b86f10776)) (q (w 0x12401c808700c2 0x23c070802300fa 0xf1c637400b819e 0x75c218826501be) (w 0x1dc337866d0df2 0x166462888410f9a 0x2b7400688f311da 0x6402b81150de2))))) (q (q (q (q (w 0x3ac045815101c2 0x1cc183807d0092 0xc7c02c802300ea 0x2a404c80cf010e) (w 0x23c01c80610016 0x23c043800b00c6 0xf34580400b8072 0x35c17c8dd88027)) (q (w 0x563af8b7d0016 0x157c028841f0891 0x166406b83a11d7a 0x321452a40178016) (w 0xccc078401980ba 0x19c164401d8016 0x3924005802f0016 0x8600581ff0316))) (q (q (w 0x2a00ac0150015 0x51c07d402380d2 0xbe19a800a804f 0x2a01cc0d70015) (w 0x2d0c005403d8662 0x11e49d800a8087 0x2a024c1550015 0xc005404b9ec2)) (q (w 0x13e085800a8007 0x2a028c0c90015 0x2b7c005405b865e 0x1860a4800a80bb) (w 0x2a000c0010015 0xac005404d809a 0x40b480108017 0x2240148eeb068a)))) (q (q (q (w 0xf9c17f804f0746 0x106a000c02f0062 0x4632f8727027e 0x3a014c3c70091) (w 0x1b449b80bd07d6 0x197c00887270836 0x1c1c012401181c2 0x13e7bc801a8057)) (q (w 0x18e2de83630d95 0x58c1b580af0219 0x18c24f82c7025a 0x2fb2031c135011e) (w 0x4740468059014a 0x8400a4067811e 0x8c0674021819e 0x3d4349891c8047))) (q (q (w 0x16c017804703a2 0x23c00d803900ae 0x314401180cf0073 0x384010801911e6) (w 0x23c00f80410102 0x33a00cc7a30036 0x7c00c80218062 0x2342f080668033)) (q (w 0x1f0c3d1808f0036 0xc40a8811b11ee 0x643d28087003e 0x33c047801b01c2) (w 0x23c00f80408033 0xbc0268026803f 0x23dc3e187a300ce 0x6403285e70eee)))))) (q (q (q (q (q (w 0x38400d808f010e 0x22d2011c01f0f4a 0x1cc002806f0ade 0x3842f3801f0046) (w 0x6c047801900ca 0x7e0828019819e 0x15c03280050959 0x16047801b003e)) (q (w 0x400b860d0005 0x41a000c01901c2 0xe00f801b011e 0x23c32f801d0075) (w 0x197c01680ce802f 0x194047801f0e4e 0x5e0478057002e 0x125c021815b0581))) (q (q (w 0xd401b878f007e 0x23c00c872700d6 0xcc476880d019e 0x6c0708057011a) (w 0x47a00ec01f011e 0x303c0cf82fb00a2 0x142425883ff0366 0x6bc00483c708ba)) (q (w 0x168c0178e5f004a 0x2643d380870572 0x6439388df002e 0xa0a004c01f011e) (w 0x1641948013012a 0x142c275807f0012 0x2ee43e585ff030e 0xe1c4a088f511f2)))) (q (q (q (w 0x743d380870942 0x5c00380990d7e 0x7c0a880570de2 0x2600c801b011e) (w 0x114345805518f9 0x1c9c00b865f0012 0x49c02e40098032 0x384037803f0436)) (q (w 0x20340478019011a 0x1942f3877711da 0x1bc407080090022 0x23c00f801b00ae) (w 0x197c01540118032 0x443d380090e4e 0x1b400740138032 0x39410486db06f6))) (q (q (w 0xfa439380e10cbe 0x57c0d8837f07d6 0x4c1e3800907ce 0x1e9c04380170132) (w 0x23c00c80570022 0x112007c01b003e 0x3c0d9850508ba 0x197c00480131f9e)) (q (w 0x17c004c019002e 0xcc3d3808c801f 0x7c00d80e100ae 0x1840674011811e) (w 0x1e00381150027 0x17840d140178032 0x29402c81390142 0x54404c808d023a))))) (q (q (q (q (w 0xc45e387a700b6 0x15c48e81d1019e 0x6c070801f026a 0x5c004808f001e) (w 0x23cc47b8c510f86 0x3c00f87130022 0xca46dd89ac8023 0x17fc02c84c51a2a)) (q (w 0x31445dc87cb0072 0xae447988f511f2 0x2642508387009e 0x33c018806102a2) (w 0x21c388805708c6 0x7c00d80030022 0x5e004800f011e 0x4b40d3806306d1))) (q (q (w 0x6d41c3813b0bda 0xc00787110e26 0x7c09a801b01c2 0x2640148366803b) (w 0x34c00e82b5046e 0x10e446187cd101a 0x13c47a88ed11f2 0x54402c84a1070e)) (q (w 0x33c00680310002 0x15c00b807300de 0x3c0478011010e 0x7c00d800301c2) (w 0x6400380190012 0x18b405b81b4800f 0x99403880118aca 0x54404c80a103aa)))) (q (q (q (w 0x1bc067803100c2 0x1bac2d2891d086e 0x1cc47c87130e22 0x3fc4798c511bfe) (w 0x1c03280570bce 0xc00d80e1026a 0x7c004808f001e 0x2e00580ce802f)) (q (w 0x31446ff8073002e 0x1942f380ff11e6 0x23c0708057000e 0x7c00780190036) (w 0x31419140078012 0x23408e80d10886 0x1e9c00a815d0096 0x1841ee8043007a))) (q (q (w 0x23c001801b01c2 0x4c04c4015819e 0x54400a80871282 0x7c00d808f000e) (w 0x4e00480210006 0x1bc0a880110441 0x10dc2e484c511f2 0xa240df88ed0b4a)) (q (w 0x2ee475c8267161a 0x12744798c51123a 0x3fc47a88c31b3e 0x15c00980650bce) (w 0x6c0708135000e 0x7c047800f0006 0x2c00480210012 0xf1c0a5400b8032))))))) (q (q (w 0x8ec46187cd01a6 0x23b447c8049046e 0x16404c805311ea 0x44a083870942) (w 0x1c02b87a7010e 0x454002800d00de 0x38400481510016 0x6c001800f011e)) (w 0x840678019003e 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476097 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z4045,Z935,Z935⟩,(R Z1612 u64 64),Z2359⟩,⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z4121,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,(R u115 Z2630 115)⟩,⟨⟨Z550,Z3898,Z550,Z550⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2000 71),Z2787⟩,⟨⟨(R u7 Z700 7),Z3972,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,Z2234,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,Z4064,Z985,Z985⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4143,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),Z2664⟩,⟨⟨Z577,Z3915,Z577,Z577⟩,Z1388,Z2048,(R u115 Z2839 115)⟩,⟨⟨Z745,Z3990,Z745,Z745⟩,Z1508,Z2266,(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨⟨Z164,Z3566,Z164,Z164⟩,⟨Z1031,Z4082,Z1031,Z1031⟩,Z1716,Z2450⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,Z1193,(R u6 Z1909 6),Z2703⟩,⟨⟨Z618,Z3934,Z618,Z618⟩,Z1410,(R (R Z2140 u41 41) u58 58),(R Z2881 u64 64)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4008,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1530,Z2303,Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4102,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1794 u107 107),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,Z1306,(R u70 Z1951 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3954,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,(R u59 Z2180 59),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z873,Z4027,Z873,Z873⟩,(R u127 Z1570 127),Z2332,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4050,Z945,Z945⟩,(R u128 Z1620 128),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3712,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4127 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z554,Z3903,Z554,Z554⟩,Z1376,Z2005,(R Z2802 u114 114)⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,Z1487,Z2238,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z999,Z4068,Z999,Z999⟩,(R u65 Z1684 65),Z2387⟩,⟨⟨(R u65 Z412 65),Z3761,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1155 71),(R Z4149 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,(R u115 Z2678 115)⟩,⟨⟨Z584,(R Z3919 u107 107),Z584,Z584⟩,Z1392,Z2061,(R u115 Z2844 115)⟩,⟨⟨Z752,Z3994,Z752,Z752⟩,Z1512,(R Z2270 u107 107),(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,⟨Z1037,Z4087,Z1037,Z1037⟩,(R Z1742 u114 114),(R Z2460 u64 64)⟩,⟨⟨Z450,Z3825,Z450,Z450⟩,Z1207,(R u6 Z1923 6),(R Z2724 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3941,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,Z2150,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4012,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,Z2309,Z3337⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3644,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),(R Z4106 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1820,Z2557⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2758⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u25 25) u61 61),(R Z2192 u41 41),(R u128 Z3095 128)⟩,⟨⟨(R Z895 u114 114),Z4032,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u127 Z1575 127),Z2336,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z4054,Z974,Z974⟩,(R u128 Z1629 128),Z2368⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3719,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4132,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1849,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z558,Z3907,Z558,Z558⟩,Z1380,Z2022,Z2809⟩,⟨⟨(R u71 Z723 71),Z3982,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2242,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,Z1696,(R u127 Z2416 127)⟩,⟨⟨Z424,Z3775,Z424,Z424⟩,⟨Z1170,Z4159,Z1170,Z1170⟩,Z1890,(R u115 Z2682 115)⟩,⟨⟨Z596,Z3923,Z596,Z596⟩,Z1402,(R u121 Z2100 121),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z761,Z3998,Z761,Z761⟩,Z1517,Z2276,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3602,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,(R Z4092 u107 107),Z1045,Z1045⟩,Z1746,(R u128 Z2469 128)⟩,⟨⟨Z457,Z3829,Z457,Z457⟩,Z1214,(R u70 Z1935 70),Z2732⟩,⟨⟨(R u6 Z638 6),Z3945,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,Z2158,(R u128 Z2900 128)⟩,⟨⟨Z845,Z4018,Z845,Z845⟩,Z1540,(R Z2323 u125 125),Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3654,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1079,Z4111,Z1079,Z1079⟩,Z1826,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z522 u107 107),Z3875,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1322,(R u7 Z1976 7),Z2764⟩,⟨⟨(R u70 Z674 70),Z3962,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2226,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z923 u51 51),Z4036,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1581,Z2341,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z980,Z4059,Z980,Z980⟩,(R u1 Z1647 1),Z2377⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1854,Z2660⟩,⟨⟨Z568,Z3911,Z568,Z568⟩,Z1384,Z2033,(R u127 Z2834 127)⟩,⟨⟨(R u71 Z730 71),Z3986,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,Z2262,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4078,Z1019,Z1019⟩,Z1705,(R Z2430 u107 107)⟩,⟨⟨Z431,Z3782,Z431,Z431⟩,⟨Z1181,Z4165,Z1181,Z1181⟩,(R Z1901 u69 69),Z2692⟩,⟨⟨Z610,Z3929,Z610,Z610⟩,Z1406,Z2117,Z2869⟩,⟨⟨Z791,(R Z4002 u114 114),Z791,Z791⟩,Z1525,(R (R Z2299 u41 41) u61 61),Z3318⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3616,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4097,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1772 u51 51),(R u128 Z2480 128)⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1424,(R Z2166 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z856,(R Z4022 u107 107),Z856,Z856⟩,Z1565,(R Z2328 u125 125),Z3375⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3663,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),(R Z4116 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,(R u115 Z2623 115)⟩,⟨⟨Z527,Z3879,Z527,Z527⟩,Z1356,(R u71 Z1991 71),Z2770⟩,⟨⟨Z686,(R Z3966 u114 114),Z686,Z686⟩,(R Z1478 u125 125),Z2230,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u115 Z928 115),Z4040,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1604,Z2351,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z937 115),Z4046,(R u115 Z937 115),(R u115 Z937 115)⟩,(R Z1613 u64 64),Z2360⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3707,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),(R Z4123 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,(R u115 Z2633 115)⟩,⟨⟨Z551,Z3900,Z551,Z551⟩,(R Z1373 u123 123),(R u71 Z2002 71),Z2788⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,Z2235,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z4065,Z990,Z990⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨(R u65 Z403 65),Z3758,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4144,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),Z2665⟩,⟨⟨Z578,Z3916,Z578,Z578⟩,Z1389,Z2049,(R u127 Z2840 127)⟩,⟨⟨Z746,Z3991,Z746,Z746⟩,Z1509,Z2267,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨Z187,Z3568,Z187,Z187⟩,⟨Z1032,(R Z4083 u114 114),Z1032,Z1032⟩,Z1721,(R Z2456 u64 64)⟩,⟨⟨Z442,Z3806,Z442,Z442⟩,Z1194,(R u6 Z1912 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,Z1411,(R (R Z2141 u41 41) u58 58),Z2882⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2304,Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),(R Z4103 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,Z1307,Z1952,Z2753⟩,⟨⟨Z656,Z3955,Z656,Z656⟩,Z1442,Z2188,Z3052⟩,⟨⟨Z876,Z4028,Z876,Z876⟩,Z1571,Z2333,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z4051,Z951,Z951⟩,(R u128 Z1622 128),Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3713,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4128 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z555,Z3904,Z555,Z555⟩,Z1377,Z2011,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z717 71),Z3979,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2239,(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4069,Z1000,Z1000⟩,(R u65 Z1685 65),Z2389⟩,⟨⟨(R Z417 u89 89),Z3762,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u71 Z1156 71),(R Z4150 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,(R u115 Z2679 115)⟩,⟨⟨Z586,(R Z3920 u107 107),Z586,Z586⟩,Z1393,Z2062,(R u115 Z2845 115)⟩,⟨⟨Z755,(R Z3995 u107 107),Z755,Z755⟩,Z1513,(R Z2271 u107 107),(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z4088,Z1039,Z1039⟩,(R Z1743 u114 114),(R Z2461 u64 64)⟩,⟨⟨Z451,Z3826,Z451,Z451⟩,Z1210,(R u6 Z1924 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,Z2152,(R u128 Z2887 128)⟩,⟨⟨(R u65 Z834 65),Z4015,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1536,Z2311,Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3645,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4108,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1823,Z2560⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2759⟩,⟨⟨(R u70 Z668 70),(R Z3959 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1453 u25 25) u61 61),Z2223,(R u128 Z3096 128)⟩,⟨⟨(R Z896 u114 114),Z4033,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u127 Z1576 127),Z2337,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3467,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z4055,Z975,Z975⟩,Z1634,Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3721,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4133 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1850,Z2647⟩,⟨⟨Z562,Z3908,Z562,Z562⟩,Z1381,Z2023,Z2810⟩,⟨⟨(R u71 Z726 71),Z3983,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2243,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,Z1698,(R u127 Z2418 127)⟩,⟨⟨Z425,Z3776,Z425,Z425⟩,⟨Z1172,Z4160,Z1172,Z1172⟩,Z1892,(R u115 Z2683 115)⟩,⟨⟨Z599,Z3924,Z599,Z599⟩,Z1403,(R u121 Z2107 121),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z784,Z3999,Z784,Z784⟩,Z1518,Z2278,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3609,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4093,Z1048,Z1048⟩,Z1748,(R u128 Z2473 128)⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,Z1215,(R u70 Z1938 70),Z2739⟩,⟨⟨(R u6 Z641 6),Z3946,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,Z2161,(R u128 Z2902 128)⟩,⟨⟨Z846,Z4019,Z846,Z846⟩,(R Z1560 u63 63),(R Z2325 u125 125),Z3353⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3656,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),(R Z4113 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z524 u107 107),Z3876,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1339,(R u7 Z1978 7),Z2765⟩,⟨⟨(R u70 Z676 70),Z3963,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2227,Z3158⟩,⟨⟨(R Z924 u51 51),Z4037,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1587,Z2342,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3485,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z981,Z4060,Z981,Z981⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,Z2661⟩,⟨⟨Z574,Z3912,Z574,Z574⟩,Z1385,Z2038,Z2835⟩,⟨⟨(R u71 Z732 71),Z3987,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2263,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨Z161,Z3546,Z161,Z161⟩,⟨Z1022,Z4079,Z1022,Z1022⟩,Z1707,Z2435⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,Z1184,(R Z1903 u69 69),Z2693⟩,⟨⟨Z612,Z3930,Z612,Z612⟩,Z1407,Z2128,Z2871⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1526,(R Z2300 u61 61),Z3319⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3617,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1055 u69 69),Z4098,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u115 Z1775 115),(R u128 Z2481 128)⟩,⟨⟨Z468,Z3858,Z468,Z468⟩,(R (R Z1293 u25 25) u58 58),(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3950,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1426,(R Z2167 u122 122),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z858,Z4023,Z858,Z858⟩,Z1566,Z2329,Z3376⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3674,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,(R u115 Z2624 115)⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,Z1365,(R u71 Z1993 71),Z2771⟩,⟨⟨(R u7 Z688 7),Z3969,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1479 u89 89) u125 125),Z2231,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z929,(R Z4041 u114 114),Z929,Z929⟩,(R Z1609 u64 64),Z2356,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z939 115),Z4048,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1614,Z2361⟩,⟨⟨Z315,Z3708,Z315,Z315⟩,⟨Z1105,(R Z4124 u107 107),Z1105,Z1105⟩,Z1838,(R u115 Z2636 115)⟩,⟨⟨Z552,Z3901,Z552,Z552⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2003 71),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1484,Z2236,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z4066,Z995,Z995⟩,(R u65 Z1681 65),Z2384⟩,⟨⟨(R u65 Z405 65),Z3759,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4145,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,Z2666⟩,⟨⟨Z579,Z3917,Z579,Z579⟩,Z1390,Z2054,(R u127 Z2841 127)⟩,⟨⟨Z749,Z3992,Z749,Z749⟩,Z1510,Z2268,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨Z188,Z3569,Z188,Z188⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,Z1724,(R Z2458 u64 64)⟩,⟨⟨Z443,Z3820,Z443,Z443⟩,Z1196,(R u6 Z1918 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,Z1412,(R (R Z2142 u41 41) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2306,Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4104,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1810,(R u121 Z2531 121)⟩,⟨⟨Z484,Z3863,Z484,Z484⟩,Z1312,Z1958,Z2754⟩,⟨⟨(R u70 Z661 70),Z3956,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1449 u25 25),(R u59 Z2189 59),(R u59 Z3060 59)⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,Z1572,Z2334,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4052,Z962,Z962⟩,(R u128 Z1626 128),Z2366⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3716,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4129 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z556,Z3905,Z556,Z556⟩,Z1378,Z2016,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z720 71),Z3980,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2240,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,(R Z4070 u114 114),Z1001,Z1001⟩,Z1687,Z2395⟩,⟨⟨Z421,Z3763,Z421,Z421⟩,⟨Z1158,(R Z4151 u114 114),Z1158,Z1158⟩,Z1886,(R u115 Z2680 115)⟩,⟨⟨Z590,Z3921,Z590,Z590⟩,Z1394,(R u121 Z2096 121),(R u127 Z2846 127)⟩,⟨⟨Z758,(R Z3996 u107 107),Z758,Z758⟩,Z1514,(R Z2272 u107 107),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z4090,Z1041,Z1041⟩,(R Z1744 u114 114),(R u128 Z2464 128)⟩,⟨⟨Z453,Z3827,Z453,Z453⟩,Z1212,(R u6 Z1925 6),Z2729⟩,⟨⟨(R Z631 u69 69),Z3943,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1417,Z2154,(R u128 Z2890 128)⟩,⟨⟨(R u65 Z837 65),Z4016,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1537,Z2315,Z3341⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3652,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4109,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1824,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1973 7),Z2760⟩,⟨⟨(R u70 Z670 70),(R Z3960 u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2224,(R u128 Z3097 128)⟩,⟨⟨(R Z897 u114 114),Z4034,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u127 Z1578 127),Z2339,Z3410⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,(R Z4056 u114 114),Z976,Z976⟩,Z1640,Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1851,Z2658⟩,⟨⟨Z564,Z3909,Z564,Z564⟩,Z1382,Z2025,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,Z2260,(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1011,Z4075,Z1011,Z1011⟩,Z1699,(R u127 Z2422 127)⟩,⟨⟨Z427,Z3778,Z427,Z427⟩,⟨Z1174,Z4162,Z1174,Z1174⟩,Z1895,Z2690⟩,⟨⟨(R Z602 u5 5),(R Z3925 u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,(R u121 Z2109 121),Z2859⟩,⟨⟨Z786,Z4000,Z786,Z786⟩,Z1519,Z2291,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3614,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4094,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,(R u128 Z2477 128)⟩,⟨⟨Z460,Z3831,Z460,Z460⟩,Z1269,(R u70 Z1940 70),Z2742⟩,⟨⟨(R u6 Z642 6),Z3947,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1422,(R Z2164 u122 122),(R u128 Z2903 128)⟩,⟨⟨Z849,Z4020,Z849,Z849⟩,Z1561,(R Z2326 u125 125),Z3372⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3658,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨(R Z525 u107 107),Z3877,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1353,Z1979,Z2766⟩,⟨⟨(R u70 Z677 70),Z3964,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),Z2228,Z3178⟩,⟨⟨Z925,(R Z4038 u107 107),Z925,Z925⟩,Z1595,Z2343,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z982,Z4061,Z982,Z982⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3739,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1144 71),(R Z4140 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,Z2662⟩,⟨⟨Z575,Z3913,Z575,Z575⟩,Z1386,Z2042,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z735,Z3988,Z735,Z735⟩,Z1500,Z2264,(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨⟨Z162,Z3563,Z162,Z162⟩,⟨(R Z1025 u5 5),(R Z4080 u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2436⟩,⟨⟨Z434,Z3801,Z434,Z434⟩,Z1186,(R Z1904 u69 69),(R Z2699 u114 114)⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,Z1408,Z2135,Z2875⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1528,(R (R Z2301 u41 41) u61 61),Z3320⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3618,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1056 u69 69),Z4099,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u115 Z1778 115),Z2483⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,(R (R Z1294 u25 25) u58 58),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1427,(R Z2168 u122 122),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z860,Z4024,Z860,Z860⟩,(R u127 Z1567 127),Z2330,Z3378⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3683,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,(R u115 Z2626 115)⟩,⟨⟨Z540,Z3896,Z540,Z540⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1997 71),Z2782⟩,⟨⟨(R u7 Z691 7),Z3970,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),Z2232,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u115 Z931 115),Z4043,(R u115 Z931 115),(R u115 Z931 115)⟩,(R Z1610 u64 64),Z2357,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z942 115),Z4049,(R u115 Z942 115),(R u115 Z942 115)⟩,(R u128 Z1617 128),Z2362⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3710,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,(R (R Z4125 u107 107) u114 114),Z1110,Z1110⟩,Z1839,(R u115 Z2639 115)⟩,⟨⟨Z553,Z3902,Z553,Z553⟩,Z1375,(R u71 Z2004 71),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1485,Z2237,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,(R Z4067 u107 107),Z998,Z998⟩,(R u65 Z1682 65),Z2386⟩,⟨⟨(R u65 Z409 65),Z3760,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),(R Z4148 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1881,Z2667⟩,⟨⟨Z580,Z3918,Z580,Z580⟩,Z1391,Z2059,(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z751,Z3993,Z751,Z751⟩,Z1511,Z2269,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨Z189,Z3570,Z189,Z189⟩,⟨Z1035,Z4086,Z1035,Z1035⟩,Z1730,(R Z2459 u64 64)⟩,⟨⟨Z446,Z3823,Z446,Z446⟩,Z1202,(R u6 Z1920 6),(R Z2723 u49 49)⟩,⟨⟨Z625,Z3940,Z625,Z625⟩,Z1414,(R Z2143 u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z828 65),Z4011,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,Z2307,Z3335⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3642,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4105,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨Z487,Z3864,Z487,Z487⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1962 7),Z2755⟩,⟨⟨(R u70 Z664 70),Z3957,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u25 25) u61 61),(R u59 Z2190 59),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4030,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u127 Z1573 127),Z2335,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z4053 u107 107),Z973,Z973⟩,(R u128 Z1628 128),Z2367⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3718,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4130 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z557,Z3906,Z557,Z557⟩,Z1379,Z2019,Z2806⟩,⟨⟨(R u71 Z721 71),Z3981,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2241,(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,Z1693,(R u127 Z2411 127)⟩,⟨⟨Z422,Z3764,Z422,Z422⟩,⟨Z1163,Z4158,Z1163,Z1163⟩,Z1889,(R u115 Z2681 115)⟩,⟨⟨Z592,Z3922,Z592,Z592⟩,Z1395,(R u121 Z2098 121),(R u127 Z2847 127)⟩,⟨⟨Z760,Z3997,Z760,Z760⟩,Z1516,(R Z2274 u107 107),(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z4091,Z1043,Z1043⟩,(R Z1745 u114 114),(R u128 Z2467 128)⟩,⟨⟨Z454,Z3828,Z454,Z454⟩,Z1213,Z1926,Z2730⟩,⟨⟨(R u6 Z635 6),Z3944,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,Z2156,(R u128 Z2896 128)⟩,⟨⟨(R Z840 u89 89),Z4017,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1539,Z2317,Z3351⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3653,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1825,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,(R Z1321 u122 122),(R u7 Z1974 7),Z2762⟩,⟨⟨(R u70 Z673 70),Z3961,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2225,Z3098⟩,⟨⟨Z898,Z4035,Z898,Z898⟩,(R u127 Z1579 127),Z2340,Z3412⟩⟩⟩,⟨⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z977,Z4058,Z977,Z977⟩,(R u1 Z1644 1),Z2376⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2659⟩,⟨⟨Z567,Z3910,Z567,Z567⟩,Z1383,Z2028,(R u115 Z2833 115)⟩,⟨⟨(R u71 Z729 71),Z3985,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2261,(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z4077,Z1013,Z1013⟩,Z1701,(R u127 Z2424 127)⟩,⟨⟨Z428,Z3780,Z428,Z428⟩,⟨Z1178,Z4163,Z1178,Z1178⟩,(R Z1900 u69 69),Z2691⟩,⟨⟨Z609,(R Z3926 u114 114),Z609,Z609⟩,Z1405,(R Z2112 u107 107),Z2865⟩,⟨⟨Z789,(R Z4001 u114 114),Z789,Z789⟩,Z1520,(R (R Z2297 u41 41) u61 61),Z3317⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),(R Z4095 u114 114),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u51 51),(R u128 Z2478 128)⟩,⟨⟨Z463,Z3832,Z463,Z463⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1941 70),Z2745⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1423,Z2165,Z2908⟩,⟨⟨Z854,Z4021,Z854,Z854⟩,(R u127 Z1564 127),(R Z2327 u125 125),Z3373⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3661,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4115,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R u115 Z2621 115)⟩,⟨⟨(R Z526 u107 107),Z3878,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1354,(R u71 Z1988 71),Z2768⟩,⟨⟨(R u70 Z679 70),(R Z3965 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),Z2229,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z926,Z4039,Z926,Z926⟩,Z1598,Z2345,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z983,Z4063,Z983,Z983⟩,(R u65 Z1675 65),Z2381⟩,⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4142,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,Z2663⟩,⟨⟨Z576,Z3914,Z576,Z576⟩,Z1387,Z2043,(R u115 Z2838 115)⟩,⟨⟨Z739,Z3989,Z739,Z739⟩,Z1506,Z2265,(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨⟨Z163,Z3564,Z163,Z163⟩,⟨(R Z1027 u5 5),Z4081,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,Z2444⟩,⟨⟨Z437,Z3803,Z437,Z437⟩,Z1190,Z1905,Z2700⟩,⟨⟨Z616,Z3933,Z616,Z616⟩,Z1409,(R (R Z2138 u41 41) u58 58),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4007,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1529,(R (R Z2302 u41 41) u61 61),Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4100,Z1057,Z1057⟩,(R u115 Z1784 115),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,(R Z1295 u58 58),(R u70 Z1950 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3953,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R Z2169 u122 122),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z863,(R Z4025 u114 114),Z863,Z863⟩,(R u127 Z1569 127),Z2331,Z3382⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,(R u115 Z2627 115)⟩,⟨⟨Z548,Z3897,Z548,Z548⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1999 71),Z2783⟩,⟨⟨(R u7 Z694 7),Z3971,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2233,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u115 Z933 115),Z4044,(R u115 Z933 115),(R u115 Z933 115)⟩,(R Z1611 u64 64),Z2358,Z3436⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
