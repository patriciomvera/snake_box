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
private def s2450073 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 17046741118) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 129207314784459) (lf 1957999)) (node (node (lf 927837191354318982) (lf 16107315312) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499283) (lf 990910679573102740) (lf 17114718399)) (node (node (lf 7969822190145161576596) (lf 139650191573046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107355) (lf 68725718605853) (lf 3506473)) (node (node (lf 88521357631641) (lf 15704342628) (lf 88521357631641) (lf 88521357631641)) (lf 11806208975238511067168) (lf 13134568226422339960868) (lf 3457387))) (node (node (node (lf 565253) (lf 13422878792) (lf 565253) (lf 565253)) (lf 12684992677) (lf 15906480331) (lf 17114718443)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 12416639143) (lf 53332287348761) (lf 16980582593)) (node (node (lf 837756402579759250) (lf 119859653066816) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311917) (lf 123709890928845) (lf 3391803)) (node (lf 55528357437477) (lf 55530505183301) (lf 66528037642281) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 16644104312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 14966989007) (lf 16175194345)) (node (node (lf 117108525670547) (lf 11275108392) (lf 117108525670547) (lf 117108525670547)) (lf 35737953542169) (lf 119311307448473) (lf 3547567)) (node (node (lf 14832345237) (lf 138551887888456) (lf 14832345237) (lf 14832345237)) (lf 35738356244535) (lf 69825364451415) (lf 3457353)) (node (lf 12282290339) (lf 13893181639) (lf 1630362445917274154) (lf 10201636888))) (node (node (node (lf 1679533) (lf 12886089792) (lf 1679533) (lf 1679533)) (lf 91880723694654925561987088) (lf 132505178595529) (lf 16712016057)) (node (node (lf 819742003734659206) (lf 131953475846196) (lf 819742003734659206) (lf 819742003734659206)) (lf 136902151184565) (lf 1558297154224209946) (lf 3227925)) (node (node (lf 12819095707) (lf 16643981398) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 53332689952801) (lf 3277149)) (node (lf 8560118009301034107016) (lf 128107668906181) (lf 68726792478765) (lf 1089622)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 401425) (lf 16912621692) (lf 401425) (lf 401425)) (lf 1482805) (lf 990910679573102740) (lf 17114833145)) (node (node (lf 1269787) (lf 12482953274) (lf 1269787) (lf 1269787)) (lf 12550758555) (lf 68725987057741) (lf 3260715)) (node (node (lf 8265006124671624741008) (lf 17046683748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1597507) (lf 15973810342) (lf 3408241))) (node (node (node (lf 1613957) (lf 1106006) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 15906480325) (lf 140203773485231)) (node (node (lf 29138736029715) (lf 136349643374616) (lf 29138736029715) (lf 29138736029715)) (lf 855785096552431766) (lf 66526963769429) (lf 1144052859925168320)) (node (node (lf 2214830101) (lf 131954281152576) (lf 2214830101) (lf 2214830101)) (lf 106115557187757) (lf 139103053717661) (lf 3440961)) (node (lf 99517145063587) (lf 97926681079912863791333380) (lf 16175145129) (lf 3391869))) (node (node (node (lf 7379454313395251101828) (lf 17046757502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 14966972615) (lf 16175145137)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 136904298930329) (lf 3178765)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 140202833862863) (lf 3342667)) (node (lf 31339370061861) (lf 48933703852101) (lf 130857723322538) (lf 12080685108))) (node (node (node (lf 647185) (lf 14228267092) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 8855446076609772716176) (lf 208915598770268)) (node (node (lf 48930482233365) (lf 102266795671606) (lf 48930482233365) (lf 48930482233365)) (lf 106115288604825) (lf 122060556427466) (lf 3408153)) (node (node (lf 14966841503) (lf 14630551642) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 12986944728738600452128) (lf 3473761)) (node (lf 58827831894059) (lf 8560262138234951729288) (lf 68727060930605) (lf 15033475168)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 5436448837) (lf 140203907735787)) (node (node (lf 1450129) (lf 98966247473176) (lf 1450129) (lf 1450129)) (lf 1387141674136010772) (lf 12617996333166656798742) (lf 17114800369)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311931) (lf 123709890977997) (lf 3211569)) (node (node (lf 1351843) (lf 139653681234026) (lf 1351843) (lf 1351843)) (lf 13624713411) (lf 1908841) (lf 3506545))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 7449485359) (lf 5436465227) (lf 1974385)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813337) (lf 66526963769417) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 116561655005256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472861) (lf 53332690034775) (lf 3547567)) (node (lf 1368103) (lf 918844288368394372) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 9887797121271134814212) (lf 11275477032) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 1712209) (lf 991287)) (node (node (lf 7822230220957885309060) (lf 105565196386356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279021593) (lf 1117015867454554264) (lf 3293453)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (lf 69823216705567) (lf 1144037465621479630) (lf 3490133)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877768) (lf 1941613) (lf 12483338298))) (node (node (node (lf 1433745) (lf 14630920282) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 1531274456747122708) (lf 1711436585126035516)) (node (node (lf 84628054252200188107194376) (lf 12214517814) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7084382990303170461848) (lf 122060489179290) (lf 3277083)) (node (node (lf 53328528793625) (lf 138553095848026) (lf 53328528793625) (lf 53328528793625)) (lf 9371806279240076607646) (lf 15101321433) (lf 3375461)) (node (lf 96218878664867) (lf 50033081294923) (lf 132507057873069) (lf 15704563818)))) (node (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 7315628109) (lf 16175194319)) (node (node (lf 1812111379) (lf 109961363914776) (lf 1812111379) (lf 1812111379)) (lf 12148056213) (lf 66526426882133) (lf 17114734785)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 139103053766869) (lf 3473717)) (node (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (lf 55530236715075) (lf 66527500738633) (lf 3424633))) (node (node (node (lf 1630343) (lf 15704580202) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 7449731147) (lf 13577312605488510992432)) (node (node (lf 83417800140907063963435012) (lf 116559507521576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524816023607) (lf 123709622493385) (lf 3416479)) (node (node (lf 14832345243) (lf 13422592072) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697964) (lf 69825498701911) (lf 3227975)) (node (lf 11745435815) (lf 1630279) (lf 1925227) (lf 1187845))) (node (node (node (lf 1286277) (lf 12215001142) (lf 1286277) (lf 1286277)) (lf 35737416605737) (lf 62127843418185) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 119858847760436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136902151184567) (lf 52232909840411) (lf 3244303)) (node (node (lf 10805829783) (lf 15033172054) (lf 10805829783) (lf 10805829783)) (lf 140200686117047) (lf 1144036915530023070) (lf 3473751)) (node (lf 8560118009301034123428) (lf 110514274869385) (lf 62129722712109) (lf 13422862408))) (node (node (node (lf 1695879) (lf 1187940) (lf 1695879) (lf 1695879)) (lf 1482915) (lf 121510599237781) (lf 139104060407996)) (node (node (lf 101715094446217) (lf 128655075131446) (lf 101715094446217) (lf 101715094446217)) (lf 1414164371881811994) (lf 68725987057755) (lf 3211559)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 35737953509409) (lf 1603340847951945796) (lf 3506533)) (node (lf 129205167038635) (lf 12175256455500821782594) (lf 1135039063399415980) (lf 16644087928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 120410416439491) (lf 69826572574827)) (node (node (lf 1187857) (lf 16643981329) (lf 1187857) (lf 1187857)) (lf 1532067) (lf 120960776315028) (lf 17114587327)) (node (node (lf 7969822186296669536392) (lf 105565599039546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819325099) (lf 53332555767885) (lf 3522857)) (node (node (lf 106113677910169) (lf 16107044964) (lf 106113677910169) (lf 106113677910169)) (lf 11806208974138999439392) (lf 16040927399) (lf 3211631))) (node (node (node (lf 1122437) (lf 14227767303) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 14027432133) (lf 16040943823)) (node (node (lf 1237139) (lf 10201366552) (lf 1237139) (lf 1237139)) (lf 105015777091751) (lf 66526426882121) (lf 16712081633)) (node (node (lf 2214830107) (lf 123158187999296) (lf 2214830107) (lf 2214830107)) (lf 68723839311901) (lf 139103322218709) (lf 3522875)) (node (lf 55528894308389) (lf 55531042054213) (lf 62129453998121) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 16912449543) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 13893198023) (lf 16175194289)) (node (node (lf 117110136283283) (lf 128654135607336) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023605) (lf 136903762026649) (lf 3383707)) (node (node (lf 14832607389) (lf 139651399532616) (lf 14832607389) (lf 14832607389)) (lf 35738356244527) (lf 123710025195727) (lf 3490121)) (node (lf 12282355879) (lf 13893165251) (lf 131407546245323) (lf 11274616837))) (node (node (node (lf 918828892453732484) (lf 13422362641) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318524526761) (lf 132505178579145) (lf 16711884985)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 122610379350219) (lf 3277077)) (node (node (lf 14966579355) (lf 16912449622) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 53332555735073) (lf 3318163)) (node (lf 1400875) (lf 8560262142083443769540) (lf 68727060930661) (lf 14630469637)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 981897982156300482) (lf 69826438324271)) (node (node (lf 663569) (lf 17046683665) (lf 663569) (lf 663569)) (lf 1387141674337476644) (lf 5973401623) (lf 17114833137)) (node (node (lf 50029859676187) (lf 119859250413626) (lf 50029859676187) (lf 50029859676187)) (lf 855787295844155546) (lf 68725987057693) (lf 3309867)) (node (node (lf 8265006124671490523280) (lf 131957099724906) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4765294659) (lf 15570878630) (lf 3441009))) (node (node (node (lf 73735) (lf 14630469639) (lf 73735) (lf 73735)) (lf 3288719403) (lf 15906611405) (lf 17114718415)) (node (node (lf 29139004465171) (lf 138548666662936) (lf 29139004465171) (lf 29139004465171)) (lf 1515577) (lf 53332287332377) (lf 1144050660901912768)) (node (node (lf 6241394717) (lf 136352327729216) (lf 6241394717) (lf 6241394717)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3473729)) (node (lf 99517413531813) (lf 117111478853827) (lf 16712016073) (lf 3416479))) (node (node (node (lf 237585) (lf 10200743953) (lf 237585) (lf 237585)) (lf 12819226791) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953443865) (lf 136903761928345) (lf 3195149)) (node (node (lf 2214846487) (lf 14227898452) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 140202833862815) (lf 3391829)) (node (lf 26940786647049) (lf 57729796874309) (lf 1071986469458493610) (lf 12214255621))) (node (node (node (lf 385055) (lf 704529) (lf 385055) (lf 385055)) (lf 106114751766697) (lf 1744981) (lf 208915598770236)) (node (node (lf 84628054252200188107210772) (lf 105565330604086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184553) (lf 122060556427418) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 128657491050586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084410014100092207262) (lf 12986944728738332016672) (lf 3490145)) (node (lf 58827831861283) (lf 8560262142083443769480) (lf 68726792429645) (lf 819205)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 6241787981) (lf 132507192090831)) (node (node (lf 1712273) (lf 100065759117336) (lf 1712273) (lf 1712273)) (lf 11363464596172608667668) (lf 1777753) (lf 17114800353)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504349) (lf 139103322218715) (lf 3375413)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 66528037642341) (lf 3539313))) (node (node (node (lf 1122439) (lf 819207) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 6376005711) (lf 62129856913489)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136309) (lf 53332287234073) (lf 3195139)) (node (node (lf 10805813403) (lf 13422477384) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 69825498701915) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 954873085387358340) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 1286289) (lf 12080021521) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 53331750412361) (lf 1040471)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 1117015867454455960) (lf 3326221)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 1008928926708908190) (lf 3539285)) (node (lf 89464347826477860678582280) (lf 99135754527527676485861384) (lf 62129722712165) (lf 12885426181))) (node (node (node (lf 1695889) (lf 15033171985) (lf 1695889) (lf 1695889)) (lf 8855301943827497287824) (lf 1531272257522401300) (lf 1711436585126035516)) (node (node (lf 119307280507029) (lf 119858981978166) (lf 119307280507029) (lf 119307280507029)) (lf 9150449853405433594024) (lf 1810525) (lf 3490077)) (node (node (lf 53330676293663) (lf 139652607492186) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 15101305049) (lf 3391845)) (node (lf 102816082665643) (lf 58829979623499) (lf 139104127639757) (lf 16107044869)))) (node (node (node (node (lf 73733) (lf 12885426183) (lf 73733) (lf 73733)) (lf 12684992683) (lf 14027432139) (lf 16175194287)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 48934106603545) (lf 17114603713)) (node (node (lf 120407194820755) (lf 109964048269376) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977645) (lf 121510733455517) (lf 3506485)) (node (node (lf 55528088969251) (lf 139654620758136) (lf 55528088969251) (lf 55528088969251)) (lf 46734412128323) (lf 66527500738601) (lf 3449251))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 83418980732527781374738436) (lf 11274993704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279136297) (lf 136904298930389) (lf 3449251)) (node (node (lf 10805813397) (lf 128656283091016) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697948) (lf 53332690001951) (lf 3375433)) (node (lf 12282306727) (lf 12027628456416746422278) (lf 61030211084363) (lf 1089553))) (node (node (node (lf 1679493) (lf 12482723857) (lf 1679493) (lf 1679493)) (lf 62125695672361) (lf 62128917192781) (lf 8120901689)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 1558297154291458122) (lf 3260687)) (node (node (lf 12819112095) (lf 819286) (lf 12819112095) (lf 12819112095)) (lf 140200686117039) (lf 1843297) (lf 3359067)) (node (lf 8560081976655523119240) (lf 128107668906183) (lf 68726792478821) (lf 14227767301))) (node (node (node (lf 1433759) (lf 15704342545) (lf 1433759) (lf 1433759)) (lf 1482899) (lf 119311307415701) (lf 2089087)) (node (node (lf 119309428007061) (lf 131953610063926) (lf 119309428007061) (lf 119309428007061)) (lf 1414163272302936090) (lf 53332555816989) (lf 3408169)) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779568176) (lf 1603340847951945764) (lf 3539301)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 1080994218401956012) (lf 16912449541))))) (node (node (node (node (node (lf 1204357) (lf 1105937) (lf 1204357) (lf 1204357)) (lf 1053944578930204834) (lf 129206509461699) (lf 62129856929871)) (node (node (lf 139273) (lf 16644186232) (lf 139273) (lf 139273)) (lf 1532051) (lf 118761551593620) (lf 140203773386943)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819325083) (lf 68725987057749) (lf 3162411)) (node (node (lf 7084274890716363292816) (lf 16643981412) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953575613) (lf 16040648871) (lf 3285391))) (node (node (node (lf 1220741) (lf 14228185172) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 14832771277) (lf 16040943791)) (node (node (lf 1269907) (lf 128653061865496) (lf 1269907) (lf 1269907)) (lf 12819292327) (lf 66526426882073) (lf 16712081601)) (node (node (lf 1946378261) (lf 12885721152) (lf 1946378261) (lf 1946378261)) (lf 68723570810925) (lf 123709890928797) (lf 3350935)) (node (lf 55528894341157) (lf 55531042086981) (lf 16712081641) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 16912539772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 14966972619) (lf 16175177961)) (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 31339638497305) (lf 136904298930377) (lf 3211529)) (node (node (lf 8117414157133615939732) (lf 14227783764) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244511) (lf 140202833862875) (lf 3162443)) (node (lf 6715398561535624495238) (lf 927851487757353094) (lf 130307900137643) (lf 11275378728))) (node (node (node (lf 253969) (lf 13422960712) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 8855446076609906966672) (lf 136904768684216)) (node (node (lf 18143619768341) (lf 138550545711156) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 122610379350171) (lf 3277079)) (node (node (lf 12819095703) (lf 17046683734) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 12986944728738600517712) (lf 3408225)) (node (lf 58826892337187) (lf 7969930299079227113608) (lf 62129722662989) (lf 14630821978)))) (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 1053955576194228418) (lf 13503584176538449985582)) (node (node (lf 1187977) (lf 17046839422) (lf 1187977) (lf 1187977)) (lf 1387141674337476628) (lf 52232641372183) (lf 17114833121)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 105180088500219139439820828) (lf 3457325)) (node (node (lf 2617548835) (lf 136355146301546) (lf 2617548835) (lf 2617548835)) (lf 5033730115) (lf 130857454583974) (lf 3457393))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (lf 3288719399) (lf 8707854109071898132676) (lf 17114718383)) (node (node (lf 46731190509587) (lf 139648178307096) (lf 46731190509587) (lf 46731190509587)) (lf 35737953558581) (lf 66526426865737) (lf 1135043461647171776)) (node (node (lf 4093878293) (lf 138551351017536) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3506497)) (node (lf 810740302977712260) (lf 117111747289283) (lf 16712016041) (lf 3441021))) (node (node (node (lf 368657) (lf 10201735192) (lf 368657) (lf 368657)) (lf 16040452263) (lf 16040845519) (lf 1040505)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023593) (lf 1117015867454554312) (lf 3244301)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 140202699612367) (lf 3424597)) (node (lf 89462576903014139050622984) (lf 44535120437257) (lf 129758144315562) (lf 12214902838))) (node (node (node (lf 9961593105864873607174) (lf 1187926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 51133264076869) (lf 208915598639164)) (node (node (lf 84628054252196339615170568) (lf 109963377180726) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184537) (lf 999920078253801626) (lf 3490073)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 9371810785588751483038) (lf 12986944727638820388896) (lf 3514795)) (node (lf 10994520702001000833058) (lf 8560262142083443753096) (lf 68726792429613) (lf 1089636)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 6241755205) (lf 132507192090799)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 53332287348821) (lf 17114800321)) (node (node (lf 120407194837147) (lf 136351925076026) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 123709890977949) (lf 3391797)) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (lf 111063963566275) (lf 62129454227529) (lf 3252619))) (node (node (node (lf 1237127) (lf 1106020) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 7449747535) (lf 62129856716849)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 66526963769369) (lf 3219847)) (node (node (lf 10537361557) (lf 119860189937736) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 53332690034719) (lf 3342661)) (node (lf 11342766243) (lf 954875284410613892) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 1417361) (lf 12080783412) (lf 1417361) (lf 1417361)) (lf 62125695688745) (lf 62128917192783) (lf 1040439)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719529) (lf 1794139) (lf 3162383)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 1144037465621479582) (lf 3359063)) (node (lf 89464347826477860678565896) (lf 119310502125765) (lf 68727060930667) (lf 12885991488))) (node (node (node (lf 1302663) (lf 15033573472) (lf 1302663) (lf 1302663)) (lf 1499317) (lf 12544200349672429617172) (lf 16980484317)) (node (node (lf 119307280507017) (lf 123157516910646) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 53332555817045) (lf 3277089)) (node (node (lf 35736342732825) (lf 15033204832) (lf 35736342732825) (lf 35736342732825)) (lf 35738356162593) (lf 8302034753247350751392) (lf 3424613)) (node (lf 129204361732267) (lf 58829979639883) (lf 139104127639725) (lf 16107217008)))) (node (node (node (node (lf 172037) (lf 12886007872) (lf 172037) (lf 172037)) (lf 15906218155) (lf 13758980293) (lf 140203907735759)) (node (node (lf 10403094675) (lf 10201251864) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 53332287348809) (lf 16980582641)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977629) (lf 139103053766861) (lf 3522869)) (node (node (lf 55528894275619) (lf 139654889193596) (lf 55528894275619) (lf 55528894275619)) (lf 55530505150531) (lf 57731139051561) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 16107233392) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 83418980840616371454885892) (lf 119858042454056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 66524279136281) (lf 123709622493337) (lf 3482023)) (node (node (lf 14832378013) (lf 131954818023496) (lf 14832378013) (lf 14832378013)) (lf 9298023808193998979228) (lf 69825498701903) (lf 3408201)) (node (lf 100617059360931) (lf 12027664488512300269574) (lf 1630363545496281162) (lf 1187973))) (node (node (node (lf 1417373) (lf 12483436602) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 62128917192777) (lf 1693419987324829752)) (node (node (lf 711652314142883974) (lf 12080414772) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614297257) (lf 1558297154291458074) (lf 3293455)) (node (node (lf 14966595743) (lf 15704342614) (lf 14966595743) (lf 14966595743)) (lf 140200686117023) (lf 53332690051161) (lf 3391835)) (node (lf 8560118005452542083208) (lf 119310502125705) (lf 59930565189709) (lf 14228168788))) (node (node (node (lf 1695903) (lf 15704662122) (lf 1695903) (lf 1695903)) (lf 1532087) (lf 121510330671253) (lf 69826438225983)) (node (node (lf 6789122479188201341064) (lf 136351656640566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819341499) (lf 68725718605909) (lf 3424553)) (node (node (lf 87045020344130017658339344) (lf 138553498501216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208975238779568160) (lf 1603338648727093284) (lf 3359083)) (node (lf 129205167055019) (lf 120410282221763) (lf 1135037413930401964) (lf 16912523388))))) (node (node (node (node (node (lf 1335429) (lf 1187975) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 129207314800843) (lf 62129856929839)) (node (node (lf 270353) (lf 16912449553) (lf 270353) (lf 270353)) (lf 837769598329962642) (lf 120960574849172) (lf 140203706269886)) (node (node (lf 7969822190145161560200) (lf 116560715481146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 53332555767837) (lf 3195179)) (node (node (lf 8265006124671624773776) (lf 16912449636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7121298999747529801888) (lf 15973810374) (lf 3375473))) (node (node (node (lf 1351813) (lf 704519) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 14832738501) (lf 140203773485263)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 12282290327) (lf 53332287332425) (lf 16711950529)) (node (node (lf 6241361947) (lf 128655746220096) (lf 6241361947) (lf 6241361947)) (lf 68723570810909) (lf 139103053717709) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 16175145161) (lf 3375485))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 16040714443) (lf 16175177905)) (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 66524279119913) (lf 123709622395033) (lf 3227913)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 123710025195679) (lf 3195211)) (node (lf 1384489) (lf 1646665) (lf 130857723322570) (lf 12080021509))) (node (node (node (lf 385041) (lf 14227767313) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 8855446076609906933904) (lf 2072701)) (node (node (lf 31338296188951) (lf 139650057355316) (lf 31338296188951) (lf 31338296188951)) (lf 136901614280857) (lf 122610245001371) (lf 3375385)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 12986944728738600517664) (lf 3440993)) (node (lf 58827831877675) (lf 8560226109437932765320) (lf 62129722662957) (lf 15033171973)))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 5167996997) (lf 16175194347)) (node (node (lf 1319057) (lf 92369177608216) (lf 1319057) (lf 1319057)) (lf 1387139475112755220) (lf 6376054807) (lf 17114833089)) (node (node (lf 50031738740763) (lf 12483067962) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026805) (lf 123709890978005) (lf 3178801)) (node (node (lf 2885984291) (lf 138554169589866) (lf 2885984291) (lf 2885984291)) (lf 13356277955) (lf 15973531814) (lf 3482023))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 4228259887) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 31339772813353) (lf 48933972287513) (lf 3162371)) (node (node (lf 6241624093) (lf 139650862661696) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 1826911) (lf 3522881)) (node (lf 810742502000967812) (lf 117111747322053) (lf 15638012073) (lf 3473789))) (node (node (node (lf 630801) (lf 11274616849) (lf 630801) (lf 630801)) (lf 16040583343) (lf 8781650092566125297862) (lf 991319)) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023577) (lf 1008925627771322520) (lf 3260685)) (node (node (lf 4228112411) (lf 131955623329876) (lf 4228112411) (lf 4228112411)) (lf 69823216705591) (lf 140202699612319) (lf 3473749)) (node (lf 89464347826477860678582308) (lf 99135754527527676485877828) (lf 130857655943338) (lf 12482723845))) (node (node (node (lf 1302673) (lf 14630469649) (lf 1302673) (lf 1302673)) (lf 7084346957107568115856) (lf 1531274456747122756) (lf 1711436585126035516)) (node (node (lf 84628054252200188107210760) (lf 116560447045686) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614182553) (lf 120960977551514) (lf 3195163)) (node (node (lf 35736342749209) (lf 136354072559706) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588483047582) (lf 15101321437) (lf 3539297)) (node (lf 10994736874783114616866) (lf 1663051) (lf 132507057873101) (lf 15704342533)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307651620) (lf 7315497029) (lf 17114734831)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 12685058197) (lf 48934106603593) (lf 17114734817)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 121510733455565) (lf 3424565)) (node (node (lf 1400995) (lf 139654083887216) (lf 1400995) (lf 1400995)) (lf 1613893) (lf 62129454227497) (lf 3408249))) (node (node (node (lf 1368199) (lf 15704342535) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 6375989323) (lf 13577312605488510992464)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558553) (lf 66526426767385) (lf 3227907)) (node (node (lf 12684861595) (lf 123158724870216) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3162439)) (node (lf 100617059377319) (lf 954875284611965060) (lf 1117024664621220008) (lf 1105925))) (node (node (node (lf 1679505) (lf 12214255633) (lf 1679505) (lf 1679505)) (lf 62126769446959) (lf 53331750395977) (lf 712759)) (node (node (lf 47832447000599) (lf 12080300084) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 52233044189259) (lf 3211535)) (node (node (lf 10805829787) (lf 14630469718) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 1144037465621381278) (lf 3424599)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 62129722712141) (lf 13422362629))) (node (node (node (lf 1433735) (lf 819217) (lf 1433735) (lf 1433735)) (lf 1532085) (lf 121510599237829) (lf 16980353213)) (node (node (lf 88520954912905) (lf 12214632502) (lf 88520954912905) (lf 88520954912905)) (lf 1414164371881812010) (lf 53332555817037) (lf 3309861)) (node (node (lf 53328528777241) (lf 128657893703776) (lf 53328528777241) (lf 53328528777241)) (lf 35738222010417) (lf 59930162274341) (lf 3457381)) (node (lf 129204227498147) (lf 58829979607107) (lf 1135039063399416012) (lf 16643981317)))) (node (node (node (node (lf 303109) (lf 13422362631) (lf 303109) (lf 303109)) (lf 11879686309) (lf 14832738507) (lf 140203907735727)) (node (node (lf 1220755) (lf 119856968712216) (lf 1220755) (lf 1220755)) (lf 12819308727) (lf 66526963769431) (lf 16980582625)) (node (node (lf 120409073868947) (lf 12885606464) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 139103053766813) (lf 3359035)) (node (lf 29140078370853) (lf 55531042021443) (lf 66528037642313) (lf 3506553))) (node (node (node (lf 79790579942186610048679940) (lf 16643981319) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702695) (lf 14027448523) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542185) (lf 136903762026697) (lf 3514795)) (node (node (lf 12684861589) (lf 136352864600136) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 69825498701855) (lf 3424585)) (node (lf 11745419427) (lf 13490512067) (lf 1630363545496281130) (lf 10200743941))) (node (node (node (lf 1679517) (lf 12885426193) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 123709085573321) (lf 16712016089)) (node (node (lf 819738705199775878) (lf 128654940913716) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297241) (lf 12765570287955624935450) (lf 3178773)) (node (node (lf 10671579287) (lf 16107044950) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 53332690018337) (lf 3440987)) (node (lf 8560118009301034123400) (lf 128107132035269) (lf 59930565189677) (lf 704517))) (node (node (node (lf 1695919) (lf 16107044881) (lf 1695919) (lf 1695919)) (lf 1499299) (lf 120960776315076) (lf 17114718431)) (node (node (lf 7969714099905612644488) (lf 138550679928886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107371) (lf 68725718605901) (lf 3457321)) (node (node (lf 87046200935750735069642768) (lf 139653010145376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238779502624) (lf 1603340847750348836) (lf 3391851)) (node (lf 129205167022243) (lf 129206375243971) (lf 1135039063399170220) (lf 17046683653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25444b0849512f5 0x12a424c8958933f 0x251424f89488933 0x2342254c99f0932) (w 0x24da159c2b30572 0x24ca15cc49f0946 0xae615c89590962 0x1212251c2c311d5)) (q (w 0x6ec2c544b1818e 0x26860da858a933f 0x1eb24d1c3910b8d 0x269e33489a58d76) (w 0x1b5a4d4c6d700d9 0xc03686b30f4a 0x26b620183949357 0x19aa4d7c3a3126d))) (q (q (w 0x26ce2f189b1863e 0x101c4dac54d09d1 0x17d42f98062936f 0x1abc3d186c88be7) (w 0x26e600185f580a2 0xa4ddc4090b99 0x1ad436546af8d5e 0x1b5c365c0510d6b)) (q (w 0xa0c1428016937b 0x147628e8062937f 0x17d600181a50be9 0x13aa4e0c6bd0eed) (w 0x29c14749c3823e 0x1dcc3d58796938b 0x27260f9830a938f 0x2024e5c30109d5)))) (q (q (q (w 0x1ed43be49cd849e 0x16f24e7c7a70efb 0x183c2e749d18bb6 0x27562e985be93a7) (w 0x2024ebc1ff0b9d 0x27324ecc62d0896 0x1e8c39949cd8896 0x8ac0f649db8e8a)) (q (w 0x277e1d1857c93bb 0x1c224f0c3150515 0x1ce2384c6f10f0a 0x197239cc6d90f2a) (w 0x1afc3a149e38f3a 0xa3a4f2c7010e87 0x1f7a4f3c01f003a 0x1b0c38f49e98c9e))) (q (q (w 0x1c7e32987fe8d87 0x27ae140827f002d 0x1c624f6c4f90cd9 0xb9433249ef9382) (w 0x27ce3b6871a93e3 0x1d3a4fac28f0ea2 0x11cc4fbc7770f1e 0x27ee35f875093f3)) (q (w 0x1c72197c32f00c5 0x143c275471d8d82 0x27fe300858893fb 0x280616a83590551) (w 0x280e010801d08e5 0xaa2502c7ab0f51 0x141423a4a0785aa 0x1bfe35e86fe9413))))) (q (q (q (q (w 0x1c7a505c3110cd9 0x1bba506c7e70d26 0x1b408986d70f4a 0x1bbe2da89f08daf) (w 0x1bb23ccc6bb0f31 0x1eac3b946ed8eda 0x1c52508c73d141f 0x28563938a138f56)) (q (w 0x1d4433686bf0f61 0x15b435d8766942f 0x92c0404a198e9a 0x287650986e89437) (w 0x7400d80f10526 0xc544f64a1f803e 0x288e50786fa9443 0x28963e986950e3d))) (q (q (w 0x1d32513c1bb0b11 0x285c5014a29934a 0x269438b4a038a0a 0x1bf2515c66d142f) (w 0x1b0438146fd8f36 0x122e24587de8e07 0x1d92516c2d30cc9 0x11d2517c74b0f56)) (q (w 0x28441e94a199432 0x1fec344871e9463 0x9d43e38a1f063e 0x289238fca250f96) (w 0x35c506871f02f6 0x289238fc48b0fbe 0x19942d687c30596 0x11742b547c38556)))) (q (q (q (w 0x1ae43eb8765141b 0xa443ed8715097e 0x1f3c29c83151406 0x1f9c3fd87ff0fe6) (w 0x1a8434a86a504fa 0x1f1c16087d30d4e 0x7c00e87c304ea 0x1f0e18a82f88e2b)) (q (w 0x122c38f80e70e29 0x39e3ef80d70f96 0x122e010801d1411 0x1fda38ac31105f1) (w 0x752073c0e713d2 0x1ed43aa471f84be 0x1d5e3cd87568eab 0x16223e3c5ab0cc9))) (q (q (w 0x1e3c3a047cb8362 0x1f3e2d385888e83 0x14723e9c3c10b0d 0x1674462451d8a3e) (w 0xf4078451f927a 0x147c4c147db858a 0x250c2ce89888a3f 0x168c2ca88c093d3)) (q (w 0x22dc2cb89389407 0xed228fc51f1406 0x13144ac4a09884e 0x28960df8588943f) (w 0xcc41974a338c36 0xcc60dd81de865f 0xce619d805d0671 0xcee1c8841d0769)))))) (q (q (q (q (q (w 0xa3a3a2c7a30e89 0x28d605a81a3058a 0x28d451bc9ef0af5 0xfcc4dc4a358346) (w 0x136c086811107ee 0x28e60f381eb09ba 0x15e451dc9f708dd 0x1dd251fc3a3147b)) (q (w 0x29062bc89a7934e 0x19b2521c0b50519 0x27ec2384a45863e 0x193c4364a478f62) (w 0x292e2ed86689493 0x2212357c6b10d5d 0xe8c2bc4a4d8c9e 0x2232528c599149f))) (q (q (w 0x2d42384a538c9a 0x77c0dd885894ab 0x2966328885894af 0xa2a52dc6c900a1) (w 0x11ca52ec2c3061e 0x2c41464a5f816a 0x1a2c2fe864a94c3 0x24402b80550c2e)) (q (w 0x26f40364a638126 0x29960bd8382937b 0x1be4359c7a50d65 0x164c2bc46f98006) (w 0x195c4364a678ba6 0x6ec535c85914d3 0x292444285ad03b6 0x29b60cc8091011a)))) (q (q (q (w 0x9d4537c65710b1 0x21b40d1885514e3 0x298a536ca6d10a2 0x29ce329888d0b4a) (w 0x29c44364a759102 0x176c3354a7190aa 0x298e531888094ef 0x17762ee83a50af1)) (q (w 0x29e62798397090d 0x19c253dc50708e1 0xe842bc4a7d8bb6 0x2a06524888494ff) (w 0x298e2c8859314c5 0x18da541c45d0c7d 0x16b44284a8588ba 0x26964d28774950f))) (q (q (w 0x15fa338ca290ce1 0x219443483a313f2 0x2a2624984c50976 0x19c6282867108e1) (w 0x15ec545c59514e9 0x29dc3d686bb0eea 0x19c443484bf10ca 0x22242ed8a8910ea)) (q (w 0x29c536887d0926 0x2a36329888c8ce3 0xc343388a8f8d12 0x1b06360872e8ce3) (w 0x174c397c69d1101 0x19c6338886c9523 0x294652883a313f1 0x13c2338c6711501))))) (q (q (q (q (w 0x19344424a93881a 0x2204345888d0d3a 0x21f42ed85d31112 0x34413d80cc952b) (w 0x1a742fd867908f2 0x14c3de8a53110a 0x19c4071805700aa 0x11e60bd8a0c81a3)) (q (w 0x11d62bf89f708e9 0x163a506c65310d9 0x271c2bd4a978382 0x220416785930cba) (w 0x2214347868b10c2 0x29b424980d10d12 0xd641c340d1952a 0xaac167885910c2))) (q (q (w 0x1ae43cb865d0ca2 0x244047857b0ee6 0xaf452b49c794c6 0xaf6048808d0556) (w 0x15aa4e3c9c714a5 0xddc03680eb02a6 0x1ac443086d502f6 0x14444686c90d2a)) (q (w 0x8c410986050c06 0x20c22e8a830c6e 0x21b453a88030f72 0x142443484bf10ca) (w 0x29dc334812f0a0a 0x1ba43b287890f5a 0x1dcc3ba86b90d76 0x21d444484930af6)))) (q (q (q (w 0xdde43e8a6d1512 0x159434885391119 0x21942ca83cb1102 0x15fc2388869097e) (w 0x1aec3b2874d0eea 0x19a43d487ad0d72 0x21b454488750926 0x12fc54588648797)) (q (w 0x21d41e5850510d2 0xddc536886d1512 0x34444489c7110a 0x29b42498671152a) (w 0xe8c23a40d1814e 0x132c43a88650a0a 0x19a21e5c4931512 0x11d62498505148e))) (q (q (w 0x21d42638a5110c9 0x124c1e5888508ea 0x11d62618a808797 0xf2e2ed83cb10d2) (w 0x15fa263c30d0cf1 0x1d3c35e87771522 0x132c43283a308e6 0x222423a88691502)) (q (w 0x29c068884d0796 0x346536887d0926 0x176c2e9872f1111 0x1d3c35e87770afe) (w 0xdda1e5c3a308e6 0x174c261884d151e 0x2a2c539888110fa 0x124c53683cb10d2))))))) (q (q (q (q (q (q (w 0xcc21e5c86510fa 0x165c428847385ba 0x195c53988591102 0x11d62c88091011a) (w 0x11ce048808d08e5 0x1a2444485db06ed 0x132c426887d151a 0x21921bbc4750796)) (q (w 0x14c42b243cb8b56 0x19c61d1846e88eb 0x159a358c25f0c71 0x97c0e946bd82f6) (w 0x155c344852c8d93 0x1bc02b80530ade 0x1cbe4368a4d00e6 0x1afe54186bf0f21))) (q (q (w 0x68c14589ef13bd 0x1dce22e85648e9f 0x2d41474777894e 0x294625586bc938f) (w 0x15ea39cc73900d9 0xe5c2424a538346 0x1afe35f876a94af 0x1aa252bc0a714ad)) (q (w 0x1d92531c66505b2 0x159c3368a73940a 0x41a544c31f14eb 0x1c741454a8b818e) (w 0x143c2ac4a918f66 0x1cbc039806f0aae 0x146429185528ab3 0x148e397807300de)))) (q (q (q (w 0x2a5635c87a90cd1 0x293643686911499 0xc543364a998ab2 0x2a7634a88849537) (w 0x2a2a2acc5591492 0x23c04682e70986 0x214415f828c9517 0x199408385b5014e)) (q (w 0x21344328a9f85be 0x23424984a1093a 0x12fc54f4aa1811e 0x11740bd8865109a) (w 0x23455085650ace 0x15bc43a4a9f811e 0x1aec3b28717153e 0x282c3d487ad0d72))) (q (q (w 0x2204436852f09e6 0x2924442872f1532 0x218418f8a6910b2 0x148e29188890ab2) (w 0x2154291827d10b9 0x216413a8a6910b2 0x185c356452394d2 0x1ae62f185788ab3)) (q (w 0x10244dd830909e1 0x221413e8a588e5f 0x2a664e785be9493 0xa3254fc5d30af5) (w 0x17fc3974aa18e2e 0x15c02a87bd137e 0x21e2551c523100e 0x1aec38b828b14da))))) (q (q (q (q (w 0xab418f86730f5a 0x9f413b885910aa 0x2a8c43e85d509e6 0x222444088610a56) (w 0x1a2434886950d26 0x1aee02b80531492 0x2926009811f1525 0x1daa551c5d50cd1)) (q (w 0xaf4428476b8eda 0x2a3c43642bd85a2 0x1b6636c806c85a3 0x21f45368595153d) (w 0x2a9630b86211102 0x1d463a889f30519 0xf3a4dfc9bf0401 0x1e3c3c649f388ba))) (q (q (w 0x2214349888c954f 0x1972554c64f0ca6 0x2aa443644b7896e 0x14c02b852b1557) (w 0x192c307887c955b 0x24c04885d10bb6 0x1dce24e8772955f 0x2a3e4368a8f1559)) (q (w 0x97c42682ef10a1 0xaac1be837b02f6 0x2ac651c85be955b 0xe1a547ca8f1501) (w 0x201c4f54ab385d2 0x29409049eb8f7a 0x2ade0378053156b 0x17242048197137d)))) (q (q (q (w 0x1e6c39f49bf8b8e 0x1eb43cd8aa09573 0x2aee17886649543 0x2af61a0869510c1) (w 0x1baa55fc36b0d0d 0x2a344364ac18f36 0x2b163cd87749587 0x282c563c9a50af5)) (q (w 0x21744308a6d0b2a 0x175435d869510f2 0x21f427988811586 0x14b425f88651112) (w 0x14c02b82d10ae6 0x2b263488a8c9587 0x19a2561c86d1586 0x14b2563c595158e))) (q (q (w 0x21b4029846b1552 0x2992554c2d100ae 0xb7c428884d04be 0x2ab455e885908e6) (w 0x19bc3d487ab0e4e 0x1a5442e88610622 0x19941558a8d0d76 0x2aa4434850f10ea)) (q (w 0x17544368a8f09e6 0x2b0c16888891102 0x29964368ac910fa 0x724076848d07a1) (w 0x1dcc54180a7007a 0x1214426849d08ba 0x21542878a8b10ea 0xe5c1d181a310d2)))))) (q (q (q (q (q (w 0x1e343b285790af6 0x1eac3ba86eb0e7e 0x1ebc3d4879b0f1e 0x2a3c27986690f5a) (w 0x174c444859110da 0x21a424e8a3e8dd7 0x1bac289851910ea 0x214444088650ba6)) (q (w 0x16b42d285ab10f2 0x21f45618a650b22 0x1bae4368a8f09e6 0x220444685390eed) (w 0x1d2c3d587650d12 0x21a424e83a308de 0x13cc289851910ea 0x21e42d2886d151e))) (q (q (w 0x1e2239fc5ab10ca 0x1ea631b8775952a 0x13cc22e89bf0c02 0x2a3c03887bd100e) (w 0x16ac43285910dd6 0x178c02a80570bfe 0x1694440873f1112 0x125c51f49bf90f2)) (q (w 0x26fc43a850f10d2 0x219439f88890bc6 0x16942d588791102 0x2a3c43684f30b22) (w 0x171c35185fe8e7f 0x26fe2c383c50812 0x11ba3a6c79b0e99 0xe8c51fc6691452)))) (q (q (q (w 0x220443c8a658bc6 0xf1c24b89bf0c1e 0x201c039805709e6 0x143c434873f00aa) (w 0x1bac54785131112 0xefc1da49bf90da 0x219426283eb07da 0x1ef402b850f137e)) (q (w 0x1cfc5478093011a 0x1a5414f836a937f 0x1bc31086870d76 0xa7e375852300e2) (w 0xc2439789d30bfd 0x15c20484f1156e 0x188454646bb80aa 0x201c03983c50b0e))) (q (q (w 0x199414f8a8c8e5f 0x14b435d872f097e 0x21b4291805300ae 0x26fc39f86eb151e) (w 0x97c31f429f85a2 0x1aee182812085a3 0x36436d87850dc9 0xa7c54040d980da)) (q (w 0x1a1c1a986ac853f 0x9401484868dcb 0x25bc25f89348dd7 0x1cfe1c8840c8e5f) (w 0xa1a36ac7a30da9 0x210404049bf802a 0x2a3e2538670951b 0x2a5601280290909))))) (q (q (q (q (w 0x11ba50dc0371435 0x28f23a5c7ab0e96 0xc444934a3d894e 0x12542374aa99222) (w 0x2af60b4836c955b 0x2b0e02f8061066d 0x14a6294852700c5 0x2b2602f805d0bf5)) (q (w 0x2b2e327865111e1 0x23a4566c6571211 0x23c43298900959f 0x2b4e32b896495a3) (w 0x1ac256acad10caa 0x1e8c39b4ad78b2e 0x17dc03085f88e6f 0x17e650287888bef))) (q (q (w 0x2b6e31c8ad98cd6 0x18043434add8bc6 0x2b8632b88ee95bf 0x33a571c4f90cd1) (w 0xa32572c09d026a 0x1ad43884ae7814e 0x2a8a35ac26100a2 0x1acc001471189f2)) (q (w 0x2b6656c86368d67 0x1da2574c6571289 0x251a3c6c78d0f1e 0x17543354aeb89f2) (w 0x1443b186d095db 0x2c4193828c8da3 0x142c193866c95df 0x1b5636a806c95e3)))) (q (q (q (w 0x2bce2f785f100c5 0x1c5a3bfc7ab0efd 0x1e3c3c047178f36 0x1e6e203844e8f03) (w 0x2bd620386230b8d 0xcf257bc4070b99 0xcf60a1852d00c2 0x2be60bd82c106f9)) (q (w 0x1cfa19dc0290675 0x94572473f883a 0x6b601381ac95cb 0xeda013c027035d) (w 0xa41d841af8052 0xed601483b48763 0x9c20c3c08f030d 0xd407042718122))) (q (q (w 0x71601b81c481c3 0x37206fc03501bd 0xe44e640dd806a 0x82e10589dc876f) (w 0x62a023c033008d 0xcc022418b811e 0x6260478188808b 0x9ca0c2c08f0309)) (q (w 0x24413742738122 0x33e01280ce84df 0x32a066c0250199 0x24c2324025804a) (w 0x119604984688197 0xeca024c0330091 0xe41e243b38052 0x119e0498466878b)))))))) (q (q (q (q (q (q (q (w 0x11ca014c0291411 0x7405c44698b5a 0xfe00d803e8173 0xe9a020c01b0081) (w 0x841d443a78042 0xeee01883ba8753 0x6ca1dec0310779 0x7c0d3402f805e)) (q (w 0x6ce0448260834f 0x2ea05ec01d0179 0x21c0bf40bb803a 0x5f6043817c82ff) (w 0x2b1a130c03913b1 0x16743a744738bc6 0xe35b80028e9f 0x14235bc6cf00a1))) (q (q (w 0x1b4c02846cd8d9a 0x1b3e36d806c80a3 0x4c2036c6dd00d9 0x1c3410b41318de6) (w 0x1db409842178f1e 0x1b4e39887228263 0x1c8236dc7b50eb5 0x1eac3ae46dd8f56)) (q (w 0x1c163d187048de7 0x1d1a383c7a50e0d 0x1e54363470d8f4a 0x1b863ca86e08d8f) (w 0x1ada001c7950005 0x1e1436746b78f0a 0x1b63b1806c8d9f 0x5a028c72500a1)))) (q (q (q (w 0x1e400b4035806a 0x1c863db801680f3 0x5a019c033002d 0xe400b4037806e) (w 0x1d603a80168073 0x5a03bc077002d 0x201c00b4723900a 0x1cc641680168e4b)) (q (w 0x5a3a3c819002d 0x20d400b475b901e 0x1d8e40580168ebb 0x5a3b6c813002d) (w 0x20e400b47859042 0x1e5642480168f1f 0x5a3d1c841002d 0x211400b47a59062))) (q (q (w 0x1ed640b80168f57 0x5a3dbc81d002d 0x20a400b4805904a 0x5e41e8016900f) (w 0x202005c00b0101 0x3c040400d801a 0xfe015803e801f 0xfa020c02b0081)) (q (w 0x214020403f810a 0x11e01180468083 0x122022c0230089 0x6439040498046) (w 0x8e01180328033 0x1c92019c7bb0e45 0x1f9439840818f7a 0x1c8e3e887468e43))))) (q (q (q (q (w 0x1d72392c7c50eb5 0x1f043b147318fda 0x1d6e3e4876c8e8f 0x1e3a3aec7d90f09) (w 0x20043ca47638fe2 0x1e163fc87a28edb 0x1eaa3c7c7e90f49 0x1f343da47958ffa)) (q (w 0x1e963ea87b68f47 0x201a3d5c7dd1009 0x1fd400b47b58fc2 0x1ede27c890a802f) (w 0x1eee0bd82cb0705 0x8762e3821d0b9d 0xdea3dec4090729 0xa2a3e4c341056a))) (q (q (w 0x1f1a3eac2bf0346 0x87403147e5897e 0x27823f8c4e30a36 0xb7c46647f58346) (w 0x8742ff47f99122 0xdc2c747fd8b8e 0x17c09048058072 0x202e50b866a900f)) (q (w 0x203e18a85e30fea 0x16242c783db0b6d 0x19a42f188dc87b7 0xeb43fe48139536) (w 0x12d444e48178722 0x145c3f8449f893e 0x50423f45238a46 0x14ac23f4141890a)))) (q (q (q (w 0x102c2e747f18282 0x228240cc015032e 0x127e24f8959094a 0x2602252c4a10acd) (w 0x224a40ec5d50bc6 0x223a410c2cb056a 0x209641088b1056e 0x2612024c08d0091)) (q (w 0x382414c5970b42 0x19142e3482d82ce 0x1d42ab48318c82 0x1f42a8483580f2) (w 0x1ec2ab45518aaa 0x117401e83d08aab 0x262c2ed89829073 0x15e4398481d903a))) (q (q (w 0x210632a88e8907b 0x21e2422c5db0af1 0x15e44c440d181a2 0x27360b181209093) (w 0x27664c885db1311 0xd3c47548499092 0x13e44b5434f868e 0x5ec2b449dd92ee)) (q (w 0x119e22084669413 0x802563c5a70b0d 0x111457dc5cf043a 0x6fc2c74afd80fe) (w 0x25fc27c897295ff 0x1e1432887a29603 0x116c22a89bc9607 0x22d42cb8928960b)))))) (q (q (q (q (q (w 0xd04188837a960f 0x110422483ea9613 0x25ec27c896e8883 0x2c360fa85ca9617) (w 0x25fc4b2853112e5 0x14cc29c8956961f 0x259c2a089589623 0x1f52587cb0f1622)) (q (w 0xb1c4684b11861e 0xb0c4574b13916a 0x2572166cb13059a 0x14c44a24b138c42) (w 0x235a58ac949128e 0x11ba58bc8d90a62 0x256a58cc503074a 0x2c764c48b1b8ca6))) (q (q (w 0x2c7e4aa86531289 0x2ac2590c65311ad 0x1c82558c6db0efa 0x21c4007800b001a) (w 0x256c298896890e3 0x21c2b54b2392ea 0x11741e84b258116 0x2ca637086cc964f)) (q (w 0x2a0a595c1111371 0x195c47d4b2d84be 0x2cc622583c4965f 0x2cce12f82bf06f5) (w 0x24c259ac4531379 0x24da59bc495093a 0x2cde59b8949092e 0x24ea59cca2f08dd)))) (q (q (q (w 0x1eea59dc98b08ba 0x67c1454b3d84be 0x115e22b8564833f 0x11442b24b3f89ee) (w 0x15f452b828e9683 0x18da5a1ca0f1426 0xef25a2c45d0c06 0x12ac52a438b8716)) (q (w 0x11742598564877b 0x2d262ce89de968f 0xef25a5c50308ad 0x26125a6c0b513ea) (w 0x140c3654b4f8746 0x183c2c345038a0e 0x2d4e222873e96a3 0x160211ac2350dad))) (q (q (w 0xf41e946d78346 0x3c005803696ab 0xc3c0b9837c96af 0x2d6e0fb85c896b3) (w 0x2d457c8a150519 0x18dc12a8b0496bb 0x180c4c042558c72 0x1c240f74b5f9306)) (q (w 0x180c4ae47098226 0xe8c2c04b6192be 0xe6e1cd846e96c7 0x8e61188239039d) (w 0x2d96042808903a9 0x2d9e13f82810ed9 0x24023a8c75108e1 0x2d725b4c92f0682))))) (q (q (q (q (w 0x64c1004b6b861e 0x296c281839a96db 0x1b544d486d90006 0x1f6c2b183d28007) (w 0x12ac01e83a30ce2 0x27ec38c8741016a 0x25da2b1c71b0dda 0x1aca36cc9790c06)) (q (w 0x23821cdca5b0736 0x26a23edc8df0c06 0x11c21cdc6d50736 0x39c0764b6f815e) (w 0x15aa00dc01d0036 0x142422b40e788a6 0x1ec43b5856688a7 0x2dc6006878488af))) (q (q (w 0x1c925b9c0990175 0x1adc3b04b75801a 0x1414575450d8a1a 0x3c006875a8ec3) (w 0xdf2575c8550016 0x5125bbc31102f6 0xd1c5bb4b798182 0x19ac10782f696f7)) (q (w 0x78c2e4420f862e 0x29861898a60862f 0xbdc05781510469 0x21da0a8c28d05f2) (w 0x2c9c40f42358346 0xf4a593c0310056 0xe2e01e83d10716 0x925bec6dd0e4d)))) (q (q (q (w 0x163a5bfc135013a 0x1b3c37a4b818386 0x2e160b184ee9707 0x13ba5c3c5931181) (w 0x43426e4b8996fe 0x11642eb86369717 0x2e3641488c68baf 0x11743b9812b0ad5)) (q (w 0xc3c57c412b893a 0x2e2a5c8c347171f 0x2e142744b8b89f6 0xe3c1eb83b0970b) (w 0x2e564e684ee9727 0x2cfc5cbc1711379 0xc3c5994b998ad6 0x1e925cdc3471667))) (q (q (w 0x1f1a5cec28104fe 0xb045b54b9f8996 0x2c160458b0496d7 0x2e8654d8a730ac9) (w 0x17a431c4ba389f2 0x285c54d45e984b6 0x2e9e22e88b6974b 0x5fa5d4c80f12e9)) (q (w 0x1464241417f9706 0x2eae360876e9707 0x1b1e2f386c70d99 0x121a5d6c4571535) (w 0x10741d84baf96fe 0xe025d9c3911763 0x19a25dac2cb02f6 0x96c31f4bb794e6))))))) (q (q (q (q (q (q (w 0x15ac2858b9684b7 0x11742598b4708a6 0xe2e259838a972f 0x19925bdc2cb16f5) (w 0xafc4954bb98b4a 0x174c2bc4bbb858e 0xe942f286d6977b 0x2f063c48636977f)) (q (w 0x2d925e1cac50af5 0x22431e4235846a 0x68c54f4b658116 0xe4c22183c4953f) (w 0x2f1e2cb8a9e978b 0x290a5e4c50f0905 0x95c1bd4a438582 0x1b4e36987b29797))) (q (q (w 0x2f363d386db09b5 0x18da5e7c5e31309 0x178c31f4bd18bc6 0x2141e9886297a7) (w 0xe8c4c34bd58116 0x2f66307858897af 0xd6006800f0069 0x772054c0a90519)) (q (w 0x26a25edc1bb05ba 0x1b2c21d815582aa 0x17b4335443b8062 0x6742fa4325864a) (w 0x1e3a5eec0a90beb 0x2f7e43a800d0016 0xe0a1d3c40f074d 0x1e220bac32302ea)))) (q (q (q (w 0x2f8656b8323941e 0x2f8e04f82830071 0x15d25f2c1a31785 0x126c52a4be782ae) (w 0x2fae08c84ee97d3 0x18a5f6c4f50779 0x17f2199c333066a 0x15ea19ac05f00ba)) (q (w 0x195c3f045fd834a 0x2fc60ae818697df 0xdaa3e6cbef0f99 0x11142774bef82c2) (w 0x2fd63118afa97e7 0x1a245fbc6531001 0x16d43324bf98fc2 0x1f143ae84cb17f7))) (q (q (w 0xb7c3f68b110746 0x1c5c23783bd0f82 0x141450587ad0e9a 0x2413a875b0fba) (w 0x9f43e88007000a 0x1e9434a8bf68f83 0x2fe43ca87cd0f82 0x1437587dd092a)) (q (w 0x1fa43f08009000e 0x1f065db87728dd7 0x188430b881d002e 0x1f160048007000a) (w 0x110c34386bb09e1 0x161c1e2807d0a9a 0x16400480050f8a 0x1f845fb87d90fc2))))) (q (q (q (q (w 0x14b454a84bf0cbe 0x16402d86670a56 0x1aee3f486eb09e6 0x5ec3e2c6950f49) (w 0x19a43d8876b0ada 0x1a4400b85e308ba 0x1fb435d85391002 0x124c26187d90e8e)) (q (w 0x199c2968a95097e 0x24003805b000a 0x13cc3f487e100b2 0x16ac1e240598dd6) (w 0xa96152858e80b7 0x2402c86890f29 0x159a02cc005000e 0x1aee0bd8a55145e))) (q (q (w 0x1645fb46eb892a 0x5640c340598fc2 0xdea3e6c1070206 0x165c12f8bc30e52) (w 0x97c3e447d18346 0x1f843498bf68f93 0x1eb4335405980b2 0x1f76405828c8fb3)) (q (w 0xa3a3f4c25f039d 0x1cb22b1c1a30ac6 0x193c3f0472d8e86 0x2400380590f0a) (w 0x193c3da4005800a 0x7f42e440078f0a 0x16629887728013 0x1f860dc826704a1)))) (q (q (q (w 0xfe23f6c34516b1 0x14642434801871a 0xe8420983ce9017 0x29560e2858e8827) (w 0x11ca54ac1a31691 0x2d42b14b498346 0x39e29b80e68ac7 0x2d428284ab0ea1)) (q (w 0x16b43324537863e 0x5660ac80e096b3 0xdba5fbc31f06f5 0x2814522436f849e) (w 0x16a42c44bf98e4e 0x2ffe2828a9a97fb 0x18f20cfc31b033d 0x19b218dc25f08ba))) (q (q (w 0x8b41bd4c0189fa 0x6360c6828a845b 0x1c9a116c2370459 0x300e3358237940a) (w 0xc7c56d4c0586f6 0x19043434c0784be 0x302622685c68c83 0x16b45ed4c0b89d2)) (q (w 0x3036282846e97b7 0x3aa607c6530f69 0xcfc3434c1182f6 0x30562828a649827) (w 0x2c619380b10525 0x2a52193c6010f95 0x289a4fcc3a313f2 0x164c32e4a958b52)))))) (q (q (q (q (q (w 0x30662cb8be4982f 0x17b62f683210cd5 0x2782004c6250011 0x2d44fc4ba5974a) (w 0x35e06b80ea93f3 0x26e60d0819b1371 0xe961d2839f0be9 0x15922fac31f0ce5)) (q (w 0x188457d4c1b8a72 0x307e310858e983b 0x308600280370072 0x1db20aac43302a9) (w 0x4dc0904c0f981e 0x20d600288349847 0x30960038689181d 0x92613c4c101fd))) (q (q (w 0x10a41d84c298982 0x50c09c830a9857 0xea639983a88287 0x18a2f9c0050be5) (w 0x1428e4063800a 0xcbe002832e8a3b 0x14a2579c00515e5 0x144024529800a)) (q (w 0xe60028038900b 0x1e201bc005006d 0x1403a4079800a 0x148e002852280eb) (w 0x2d5a03bc00500ed 0x145f14b57800a 0xd6002803497c7 0x26f2002c0050665)))) (q (q (q (w 0x131c1be433384ba 0x305c3d086c1098f 0xa7c25a82cf02f6 0x30be09f8024985b) (w 0x30c60bc85070acd 0x34007800b0e8d 0x28bc2384747909a 0x30ce24a80b71862)) (q (w 0xe25f9cbf309d5 0x162461ac3bf0382 0x30de2d3860f16a2 0x30d62c48c350b0d) (w 0x86010801f0b01 0x34005800f0f45 0xefc2c54c3990b2 0x17ae2f58a7e9877))) (q (q (w 0x16a461ec1b90b11 0x293e2e98a4e987f 0x310617282e70089 0x1e8a4f8c5ad13e1) (w 0xbda621c283050a 0x268c5d84c4596fa 0x311e2e985bc9763 0x16740d18a371621)) (q (w 0x23ac18888e8946f 0x120a624c27704ea 0x26c0704c4b818e 0x712626c107020a) (w 0xc8c2bc4c4f832a 0x314622e83a30c6e 0x13ba629ca051545 0x16545274c55823e))))) (q (q (q (q (w 0x315e2828aa2949f 0x222262cc23706f9 0x175451f4c5b8d12 0x29062f18a40947f) (w 0x15ea62ec31f0519 0x5c42b34c5f8bb6 0xde61bc8a8298c3 0x13a2537c46914dd)) (q (w 0x10f431b4c638812 0xc841bd44338866 0x319e188866a98cb 0x29455b82830101) (w 0xf4165871e956f 0x2d4149471f8b46 0xcce12b833298d3 0x33a635c2df0cc9))) (q (q (w 0x14c08381050136 0x482047c08f011a 0x1694557409b8022 0x14da557c5e31102) (w 0x1b1402045378582 0x4bc3654c6d8d96 0x31c62618bb898df 0x7545aa85771505)) (q (w 0x1da437e8ab9154e 0x97c22e856b0ece 0x167401e82cb02f6 0xfac1c783b48aef) (w 0x31d6009802498e7 0x305a3e7c6170f9d 0xefc4f54c17896a 0x31de54085ab0b16)))) (q (q (q (w 0x29a60d88a6910b2 0x2156164827510a9 0x63411686f9005d 0x1e8450986c10152) (w 0x22041878c170f2e 0x76c16a85a910c2 0xe2442e802703ae 0x27ac13e827f15d6)) (q (w 0x1ee4039885104ea 0x234038806f00aa 0x2aac43a88030122 0xbe42a829d0362) (w 0x9f45758b1110b9 0x1c4037807304ea 0x166425b87971426 0x29a4432802f10aa))) (q (q (w 0x1fd43478888831b 0x163a116ca0d111a 0x121c4e08aa5071e 0x158c11688690e32) (w 0xa04575885d004a 0x218413a89eb04fa 0x166442a802f031a 0x1c4037805300e6)) (q (w 0x22340718aab10ea 0x21940d8829f141a 0x178c168402f94d2 0x2ae4344878b1112) (w 0x1694440845d07a2 0x6c42c785890772 0x218455588750966 0x1674506888d0d2a))))))))) (q (q (q (q (q (q (q (q (w 0x22142348851007a 0x6365348865005e 0x1e2c37e8a6d03a9 0x220422e825f0c7a) (w 0xf40c686010c2e 0x2184428859d0596 0xbc442869508d2 0x29a44328a0d111a)) (q (w 0xbe5358aab10ea 0x28344468aaf18b5 0x1e0c637837c831b 0x10cc343860d067e) (w 0x9742b5856d0a5e 0x21d404187b902f6 0x18fc44685b91556 0x22143488880845b))) (q (q (w 0x283444685990b2a 0x16664e089e288d3 0x18365068a4d1119 0xf44288a2714b1) (w 0x18042c383b907a2 0x1e7455387410c6e 0x11a425982bd096e 0x178c555887508ba)) (q (w 0xaf630688811112 0x75c13a827f004d 0x194442c81bb05aa 0x16dc048808d00aa) (w 0x19641e3860d057a 0x2aac30686590d5a 0x104c11685fa83af 0x6ec2c783b9185a)))) (q (q (q (w 0x1b043a0805500ae 0xb44428856d0f42 0x1a1c19f863f04ae 0x1e7455386370c02) (w 0x14bc506888d03ae 0x12dc3cf876b0ad6 0x5ec2598469059e 0x21d4306888108ba)) (q (w 0x131a116ca591556 0x21f43108687067e 0x14bc11685d10ba6 0x1e843b586c10ad6) (w 0x5ec16784b70f3e 0x117423484b3053e 0x2aac43a860d1102 0x8b6506888d03ae))) (q (q (w 0x75c116868f10c1 0x2a740ebca0d111a 0x10ea116ca0d111a 0x4b41d082150476) (w 0x1eec5da863f0c7a 0x1e2c0788b5507a2 0x1bf437687430e56 0x15dc0e987010dfe)) (q (w 0x1ee4165803d04be 0x5ec22e84b30106 0x21b2041caab10ea 0xaf6428821594de) (w 0x220411688610106 0x221401784690c1a 0xe4c1e2402f83ae 0xe8c2828a408107))))) (q (q (q (q (w 0x11fc068848683af 0x21c455b84ee81a3 0x21442cb8a4109f2 0x1bc039873f042a) (w 0xa7c555887500e2 0xeac1cb86911102 0x2224049808d07da 0x21942d584bf0d12)) (q (w 0x856506888d005e 0x16245b68be30905 0x17fc10a86210b92 0xfb41f586890756) (w 0x15c2d58691097e 0x24c046807100aa 0x219414f8a0d111a 0x27ac5354055805e))) (q (q (w 0x16bc13a81c4842b 0x121c2c3858f004a 0x4c00a83ab077e 0x38c0388053042a) (w 0x18840178865053e 0x342029ca0d111a 0x9ec04040d18756 0x169c325408181a2)) (q (w 0x15ec44085d10c2e 0x22340498091153e 0x2bac2cc81a3141a 0x6ec428859b0102) (w 0x29ac63b88550382 0x221425a805310fa 0x1c4037807300aa 0x219414f8aab10ea)))) (q (q (q (w 0x31cc1f64053805e 0x15c2d5886d06ee 0x21945408093011a 0x14c43480b5005e) (w 0x13441da83ec80ab 0x23402b8587077e 0x271a02bcaab0126 0x68c60b87971426)) (q (w 0x16bc2d388511102 0x38c32c82c900ae 0x2aac43a802f10ca 0x154310805310d2) (w 0x28d2017ca0d111a 0x63402988690b2e 0xbc44286911102 0x221415e8a0d111a))) (q (q (w 0x19a2017ca71005e 0x2f943ec40538bc6 0x7fc2e44055863e 0x206260848280af) (w 0x1a4444489b31101 0xe4c57d408d8d12 0x24e11b87c88123 0x2a02068c31118ce)) (q (w 0x3054432418d831a 0x124c26184cb10d2 0xbc4268aab10ea 0x306442841c19502) (w 0x17d417787ad03ff 0x1bc0398aeb011e 0x634017884d00e2 0x22040e0869510c2)))))) (q (q (q (q (q (w 0x21d443485050d22 0x2a0434488891556 0xf2a047ca0d111a 0x63455588751506) (w 0x213417386650b22 0x1a2444481c1005e 0x2184348888104be 0x2a04506888d0d2a)) (q (w 0x21a4282818d0eea 0x1a244448aab10ea 0x2a040478a0d111a 0x23c1738665150e) (w 0x22040e0802f109a 0x2a0434488890d22 0x2182047ca0d111a 0x28344468695011a))) (q (q (w 0x2a040478a8b15d6 0x1c4037802f109a 0xbbc5ac408d80e6 0x704017884d042b) (w 0x1a2444486911102 0x7fc5408a0d111a 0x2a2c575808d0f5a 0x6343488881011e)) (q (w 0x2234017884d1502 0x1c40378073141a 0x1be18a866a805f 0x2a42038c3c51341) (w 0xc443e44073863e 0x2d4158828c811b 0x63618a87dc811f 0x7520e0c5a31689)))) (q (q (q (w 0xa2a0ffc03d0596 0x2ab2116c31f055a 0xbc43c429f8a0a 0x26743298962805f) (w 0xb3e0068b56857b 0x231a1bbc02f1435 0x3440243cb8376 0x104e017800b001e)) (q (w 0x3c3d244698fa6 0x131e017800d0016 0x1d3a268ca6511d9 0x9145b64599857e) (w 0xe9e1c683a68c1b 0x30fa0aac08b02a9 0x113457e46518c36 0x1d3e2538b4a8df3))) (q (q (w 0x67a3bac597177d 0x1274073419f857e 0xe9600f83a481cf 0x158a3c1c01f1371) (w 0x16540eb45638b3a 0x1e8615f87d083af 0x17f23d2c59518a1 0xb142b145df8bbe)) (q (w 0x17f63b086688ac7 0x224a167c02f059d 0xb3a3dcc8eb0a6e 0x68c5a647d1849a) (w 0x3c00587948fa7 0x30423ecc02f001a 0x1aea401c0b50582 0x109c29646bb8956))))) (q (q (q (q (w 0xcec27884e90272 0x10fc20d80ca909b 0x4e4212852c8837 0x106e20d84f109d2) (w 0x1d844a484fd12cd 0xbc0058034884b 0xe8c25389f2806b 0xd045bb443f8b2a)) (q (w 0x22444678761856e 0x482428c8d1119a 0x2d40c648558142 0x244c2f1890e90b3) (w 0x218602e852c90bb 0x13c427481390241 0x21a60b2836a90cb 0x21b648781a31165))) (q (q (w 0x103223ac49508e9 0x15840984875883e 0x4440568b8b0632 0x1c34359820b07f2) (w 0x8ac58289a90e0e 0xe7c0c7820d08aa 0x17742bd86370c72 0x2b143d885db1482)) (q (w 0x1e9c36d8aa70f5a 0x1ebc3c089d513a2 0x1622056c5051496 0x6d40ee41318386) (w 0x1c1e2ca8a408633 0xe8c2538b390eed 0x9be10c826e8e1b 0x19a243cc49714c9)))) (q (q (q (w 0xe841e7487d9452 0x57c42a43cf88b2 0x2206316868690ab 0x102a442c5ad0b11) (w 0x802444c4430726 0x924100488d848e 0x13ba4d0c5cd0b8e 0x149403149b98a2e)) (q (w 0x15e2290c02f0a42 0x9340e245258822 0x21524e3c58b0b0e 0x3c5ba49e38272) (w 0x17cc2e449eb805e 0x132c0224a0d805e 0xbc2d583e707c6 0x29362828a4a9437))) (q (q (w 0xa6a52cc23718cd 0x232111c2250446 0x97c0e986fd0e52 0x15342a78a8c844b) (w 0x3c5b84a69805e 0xb040544a6b805e 0x886110802694db 0x31c537c13d0905)) (q (w 0x146c28b806294e3 0xe42c64a81805e 0xb3c005800f001a 0xf042c64a87805e) (w 0x4b420b86cc9517 0x105e145828f0afa 0x18a2f9c02f0be5 0xbc1db4063805e))))))) (q (q (q (q (q (q (w 0x11e0178046876f 0x982022c02f0089 0xbc28e4261805e 0xcbe017832e8a3b) (w 0x14a2546c02f15e5 0xbc0074529805e 0x2e017800a801f 0x12006c02f0019)) (q (w 0xbc6204005805e 0x2a4605f8080805f 0x27ca446c3071119 0xe5c24449f38746) (w 0x2a7e1f989bc953b 0x18a552c32d00c5 0x32194c32b0652 0x178c4ad432b83f6))) (q (q (w 0x2abe188866b1557 0x2ade2c48b310b15 0x27b2579c25f1769 0xd9c4404afb940a) (w 0x163c1e187b495fb 0x2cc6140827f0826 0x1fd65e389ef0fe9 0x36c4cf8261144d)) (q (w 0x11d25a2c1bb1402 0x2ce627a83a31672 0x16d425f82dd0cc9 0xb7c16e80449697) (w 0xdec50a828a808b 0x4642008062969b 0x1a1a5abc4eb09d2 0x193c4b24b6d86c2)))) (q (q (q (w 0x13340814b718c9a 0x18b401a4b758092 0x28145714bbf8c56 0x77410f827097c7) (w 0x2bec393427183be 0x1ed257dc31116ee 0x3046007800b001a 0x2682616c25f15b5)) (q (w 0x185c3434c3f8812 0x2c007876c9883 0xe5c1f7839498a3 0xb6c02480fe98b7) (w 0x31ce18f837c98df 0x256c4b18c1512b1 0x16a4347869b12be 0x17540c64c158b12))) (q (q (w 0x1a3c44e8963016a 0x2c4c5df895f01b6 0x9f44848c150c2e 0x6ec5b8864f1402) (w 0x10242e34c77895a 0x257458985d118f3 0x300457689b112ae 0x167c32e8797140a)) (q (w 0x2ff263dc4ad0c9e 0x36c1544bfd8c2e 0x256263fc36918fb 0xee4346895b13e6) (w 0x257c1548bbf0b1e 0x3a4f9c1bb17fa 0x27cc1b38b310c56 0x2d444e82db18fe))))) (q (q (q (q (w 0x1e745098741051a 0x31ec32e89630f2e 0xc3c5fe895f0b3e 0x9fc13e87b51212) (w 0x12b40dd8b710502 0x24cc3278c77123e 0x18ac54544ad8c9e 0x267c1df87b493e7)) (q (w 0x12b42d7827f0502 0x305449944ad8c9e 0x31fc5a28bbf0b5e 0x6ec48f889d1402) (w 0xaac32d82c30592 0x235c5b8864f095a 0x235a161c2750c9e 0x27ca256c2750c9e))) (q (q (w 0x15bc23f465b8b5e 0xefc1c782b91517 0xd9c31688810b1e 0xb6c63f4b318926) (w 0x16bc1df899e982b 0x299c62d85bc98ef 0x12dc3cb8a0f0efe 0x304460a889d0592)) (q (w 0x1804315862d0ba6 0x307c2c7895b12ba 0x1ed463b89330b3e 0x2ff44af827f0502) (w 0x2dc4256864f0376 0x7a421889bc94cf 0x275462385df0c6e 0x2c4c2eb895b0ba6)))) (q (q (q (w 0x209c43587df0c02 0x11fa2ebc59f0c9e 0x25642698b4709e6 0x175c343852f0a96) (w 0x1dfc553876b14c2 0x1e743cf8a0f1426 0x227416484b70f2e 0x19640a38369182a)) (q (w 0x167c13e8909128a 0x2ff44af8c771266 0x1ed4533838f0376 0xb0c256864f0502) (w 0x29722ebc27f16e2 0x29841e7830f17ba 0x28045098741123e 0x12dc06e87970f3a))) (q (q (w 0x21ac3ef80e30592 0x2a2a1e7c59f104e 0x3cc23f44b78ae2 0x2e844b140f3890e) (w 0x117407984f30a32 0xaa425b89590aa6 0x256c1e7889d05b6 0xd9c4408b310a5e)) (q (w 0xf0c1c785d71822 0x31dc4998a670772 0x1ed4484895f0712 0xa0413f827d17fa) (w 0x193c0dd84ad128a 0x92079c2c316e2 0x3aa161c4850282 0x3ae053828d143a)))))) (q (q (q (q (q (w 0xbe21c4c27f00e9 0xc5403783cf8da6 0x265441c897c895b 0x175e46484b79156) (w 0x256a3cfc80f12b5 0x1fd44ad48398346 0x2f1c2e98be09403 0x235c48f895b14bb)) (q (w 0x180407988bb04ea 0x2dc4327895f1626 0x9f4500890894c3 0xb1c530868f12c6) (w 0x3cc45d827511ae 0x193c4af8b711626 0xda42a586869403 0x24243cf89628a97))) (q (q (w 0x5fa3cfcb6d0d1a 0x10d409480e9029a 0x1974168837b0706 0x1ecc3cc8aa70d82) (w 0x301c3ee87ad0f5e 0xc7c12f8aab1362 0x1a3434d8963123e 0x1e7c2a48c110452)) (q (w 0x209c435855b0a96 0x2dc413a88d7058e 0x3cc45d895f0b42 0x2422074ca010c9e) (w 0x256a0a6c06f04fa 0x235c562854994a6 0x22ec4af85a104ea 0x1b523ccc64f01e6)))) (q (q (q (w 0x1adc12a83f10472 0x242436f86e3021e 0x82404c827d0176 0x13cc29484db09ba) (w 0x1f7c5c1848312ae 0x1e2c3af882710d6 0x256425a84990f32 0xa3c09680a70e06)) (q (w 0x15ec3bd871d0516 0x68c163895f0b42 0x3a432c84a912b6 0x235c07988bb0926) (w 0x235a11cc64f04ea 0x1eb43278275029a 0x9fc612414d8f32 0x283c2a442558502))) (q (q (w 0x258c11c865d0f2e 0x9d446b82c7029a 0x3cc45d895f0b42 0x2dca0a6c52f0c9e) (w 0x305c236812d0dc2 0x105c26d84e10cba 0x1e742be828f0516 0x1bfc5078a130de6)) (q (w 0xb1c43587df0df6 0x14bc07489590b42 0x235c07988bb0346 0x171c1f785e704ea) (w 0x174c4ae8a010ba2 0x193c0a6895f12b6 0xe4c1408804825b 0x4b40e781b10b1e))))) (q (q (q (q (w 0x9fc347891f04be 0xb1c5b8854f12ae 0x3cc45d81a30b42 0x178c4b1827511ae) (w 0x257450085d10b8e 0x5344af895b0ba6 0xa0403b412d8c9e 0x154c608840903f6)) (q (w 0x17242e38445025a 0x17444ad85d312ba 0x2804327895f029a 0x20e45a640e981d2) (w 0x242448f830f04be 0x1a1c5b6833f06b2 0xb1c4af8a0101d2 0x3cc45d827511ae))) (q (q (w 0x1202074c64f16e2 0x12a42798c37017e 0xe5c24982b9093e 0x25742be865d0cda) (w 0x176c4e087970f5a 0x15438c8a130e2e 0x19642cd81a30faa 0x258c18f8697058e)) (q (w 0x247c07988bb0d16 0x235c5b880e90d32 0x193c4ad864f04ea 0x3ce12581c481d3) (w 0x2caa074c0e91595 0x6ac14d412d821a 0x6ae3108686829b 0x13ba0d4c1a90631)))) (q (q (q (w 0x31420fdcbf30e7e 0x54c0774239801a 0x3820a9c1710ace 0x1432147c15f0142) (w 0x19a422c812f0426 0x4be31c86370cd6 0x29aa109c27716fd 0x3a4471429b8c9a)) (q (w 0x23f432b89608633 0x248a20bc0e907e3 0x26c4334891d0a0a 0x11b6074899888b3) (w 0x257424cc505147d 0x127e4ac894512be 0x25644a284ab1139 0x125424d88a0896b))) (q (q (w 0x226c25089488a1b 0xeca25ac4b50a1a 0x194c4af450d8b56 0x168628289748a93) (w 0x228a2f3c53912e9 0x14e44bd464d8a6e 0x12644bd464f92c2 0x12664c9898d12a2)) (q (w 0x25fc4aa849512c9 0x257c29c89788ebf 0x179c4ad4799932e 0x1e7e074899a8bcf) (w 0x105a166c2cd0cb9 0x1534276465d86c2 0x17c09084ee9073 0xcec0088015076a)))))))) (q (q (q (q (q (q (q (w 0x252a500c28300fa 0xd6435645a18b42 0x25e45b588a694c3 0x299e489892911c2) (w 0x40c082813b019d 0x2a2e0ca858e819f 0x2fca555c3e10905 0x441d8805f0242)) (q (w 0x2cae03e8283002a 0x24fc4b0849d12f5 0x4d409042b98572 0x445f984831663) (w 0x280459583e100fa 0xd9c0064a018506 0x5842764b2b86d2 0x91c2e44b4d82d2))) (q (q (w 0x174c4ca4b71849e 0x12cc5184b73931e 0x2f7632a88f69463 0x2dce40e8b73130d) (w 0xec402f812103f5 0x2f8603d80150022 0x93c5f083d715fd 0x2ff612f892497c3)) (q (w 0x13aa5f0cb7117c1 0x257a60bc16902c2 0x32612c8fb0cae 0x28065008c1717c2) (w 0x2f86492831f11b9 0xeca500c2831401 0x201a61bc3d7071e 0x31461d981af0026)))) (q (q (q (w 0x19aa62dc8491339 0x2ef44ca4c7b903a 0x41a5dec987131e 0x28605080dd1662) (w 0x12a424cc4991331 0x320e3d78c669903 0x2582642c5ab082d 0x2745984c878ca6)) (q (w 0x3a4643899a9663 0xcec2748683190f 0x13bc03d8c510b56 0x75c4bf4c898676) (w 0x25544a1899d132e 0x194c24f4c8b9312 0x2c40383b4893f 0x28ec4224807801e))) (q (q (w 0x1d8c39884950a0a 0x15143d587b517be 0x13b4007800b0fb2 0x26d41cb88071072) (w 0xcec27748398676 0x28ee2d58c86908b 0x164441c884518a2 0x13b241cc33b169a)) (q (w 0x2d344da88070d06 0x1a8464344ed8676 0x322441c84ed06da 0x13b619d8b4d1402) (w 0x128a41ccc370b1d 0xab449542b38566 0x20e2159c2b311fa 0x3042251c24f0496))))) (q (q (q (q (w 0x26d461c88398cae 0x211619d8b4d06c2 0x2c61cc0e914d5 0x8e4005829a9913) (w 0x323625389588537 0x2b52647c5ad14a9 0x13b44228c9184fa 0x6b411344a38946)) (q (w 0xe4455583b089db 0x58459884e9083a 0x12b220ec4a303f6 0x15dc4484845903a) (w 0x234c45788db11a2 0x1072649c8e111ba 0x12b4471441d8d06 0x11b440e80e9122a))) (q (q (w 0x32561c783c4895b 0x325e03f873f09d1 0x321a64ccb3103f5 0x155a64dc5a5083a) (w 0xf5c64a4c9d80fe 0x326664c8482993f 0x325c64e8c870976 0x10742518c1706da)) (q (w 0x32865d984e8992f 0x2664422c84511c5 0x174c0374ca3922a 0x26344cc899311c6) (w 0x3282652c985122a 0x2d52650cc870b56 0x316c22e849d1422 0x250c45689971196)))) (q (q (q (w 0x28c2508c96512fe 0xf440e857908ba 0x258c4af8959113a 0x194c499895b1176) (w 0x7044c14a119422 0x24e44c088c112ea 0x329e43688ce9463 0x284264ccc171931)) (q (w 0x321c654c4c30b5a 0xe5c2c88c9907c2 0x1a9c2a1829a9933 0x305c1aa8ca11932) (w 0x107464b8c9b15aa 0x32741b6429b8946 0x2ecc27486830ae2 0x2cc41c28b8307c2))) (q (q (w 0x305c14d867903f6 0xe4403c429b8946 0x194c608436d8e7e 0x7ea20ec239070b) (w 0xdaa14dc29b060a 0x3a424c44a380fe 0x325e18782f88933 0x32664c885d5132d)) (q (w 0x1efa2ebc5d71281 0x125c4b2401b8036 0xbe448a47bf9286 0x211642289149937) (w 0x25523edc7db11cd 0x18bc20947bf8f7e 0x113e232844e993b 0x26744738c9900dd)))))) (q (q (q (q (q (w 0x111462a44659232 0xdb427444458016 0x93c2e34ca19386 0xcec40384ee9957) (w 0x201c37c84e8900f 0x201e19d8b4d1956 0x2aaa656cb710535 0x13a42758bb31662)) (q (w 0x2ec65d885c6995f 0x3c0058039183d 0xa6c60b89b706ee 0x2682658ccad1402) (w 0x2ecc277812100ba 0x1e41c2876c9967 0x305c6588cb30756 0x32b4500829b100e))) (q (q (w 0x2cc45558bb09967 0x32cc0058bf3089a 0xa6c4038c17195e 0x1da403ccad1402) (w 0x30e2555c24f1346 0x3c1d980790b56 0x13a455585c7089a 0x280419d8b4d18aa)) (q (w 0x3082555c8070536 0xa6c40389c318c6 0x194c3b64b4d9402 0x318c4e187b5169a) (w 0x1ed6403829b1402 0x17325a6c377183d 0x2ec65d984ef060e 0x28045d883ab181d)))) (q (q (q (w 0x1ed465684450536 0x32c45558c17100e 0x4e40b081208537 0x28143348bbc888b) (w 0xddc2c747b5941e 0x5a4342854d100f 0x321c009844509e2 0x30dc01481af0b56)) (q (w 0x280614d84270676 0x26144cc8a411325 0x16ac2d386ac9557 0x280428c850f06b6) (w 0x1cfc2784bb18536 0x13c25dec07d02c2 0x169c5304c0f888a 0x2dcc3da4c2186d6))) (q (q (w 0x30841ac84168f6b 0x9fc14080789843 0x2ec42d58c20986f 0x146428784270762) (w 0x2ec65008bbd0536 0x2ec40098391181d 0xd9c20b4bb18536 0x30e60748a689843)) (q (w 0x24944c1808d1181 0x2b142bc890f11ee 0x19a43da87ad0e4e 0x16ac1d847b596e6) (w 0x153464f8806995b 0x1a165d881690d0a 0x4c6074807990e 0x109c5d983b11763))))) (q (q (q (q (w 0x201c2d5829b1963 0x2aae0748aaa900f 0x1fc22682a506e1 0x1a1440381690aae) (w 0x109c5c98a010a1e 0x282c49242a58536 0x169c6584371921e 0x2ec401446858536)) (q (w 0x290439848078676 0x28063ec800b002e 0x28023cdc79b16b6 0xd9c3cd86271656) (w 0x1e6e279859106d2 0x2cae18a831111a1 0xbda5d8c27900e9 0x3212659ca9b0da6))) (q (q (w 0x1a1454085190f36 0xf7c2138b93072e 0xa9465888070756 0x2bdc00646858536) (w 0x1a1451d479b83ee 0x3a342c29b1962 0x201e01480150df2 0x5a4279854d1401)) (q (w 0x2bd42ab4a018a32 0x16441d885a71402 0x1e6c2878427072e 0x32ac0b488071502) (w 0xa9414d868509c6 0x201e226800e8f37 0x138c655879b1346 0xa6c152868502d2)))) (q (q (q (w 0x1a165518910854b 0x1e6e4708aa311bd 0x14540314a019536 0x24bc35d88ac8a2b) (w 0x28ee4bf895511ce 0x2bde0098409181d 0x238a607c27b00e9 0x32ca642c9151536)) (q (w 0x5a40074cab9656 0x32c600a8af70df2 0xbf618182fd044d 0x32ce47c85d511f5) (w 0x23fa32ec65d0549 0x32de4b18cb58cae 0x321a65cc2830359 0x5a45de465d8cba))) (q (q (w 0xc1618284f0977b 0x32ee1b1854d001d 0x18e44ca8a4b1315 0x270450787af0f12) (w 0x16445554cbd8af2 0x201a65fc4f3072e 0x268c18384f102d2 0xc1e1c885cd16e2)) (q (w 0x9061238241044d 0x1972123c2771971 0xa6e14d8427195a 0xd8c1a9827305f9) (w 0x19762d581ae85fb 0x163a182ccbb0609 0xc1456a48078496 0xc1c5de839104fa))))))) (q (q (q (q (q (q (w 0x236a14dc2a50536 0x292c55442a590a2 0x105a182c3710cda 0x81412883078386) (w 0x153409080110016 0x1844dc86490a9e 0xec41d9868700be 0xa6c2d386171766)) (q (w 0x32bc03e873e840b 0x143c014485189d2 0x32b6005812096e3 0x239265cc5190051) (w 0xd1c4934cbb8346 0xd1c4964cc19222 0x109c2744cc3922e 0x28da662cbb30762))) (q (q (w 0x266449588e30bb6 0x26144c6893f118e 0x26945254cc7922a 0x26244c8899d18b6) (w 0x9ec0ac810298b7 0x8146434159820e 0x13a4428833a840b 0x332e0b18b309993)) (q (w 0x2572666c1fb1706 0x2d6c03a4ccf8ca6 0x2ecc30785c699a3 0x13a466584ee99a7) (w 0x46c668806299ab 0x169c6694cd1822a 0xcac2e44205840a 0x335e18a82fa99a7)))) (q (q (q (w 0x3366481834d11d1 0x13a42a284a90931 0x12661cb80290676 0x7ec241854f1661) (w 0x13cc5554cdb90a2 0x164424c8cdb1557 0x8142db83e1072e 0x3376223873e8933)) (q (w 0x21440fd8ccb0905 0x126624c8c869997 0x2ad266fc5af0765 0x58c1f083b100be) (w 0x337c42881fb1996 0xe5c2c884991556 0x33742744499840a 0xc1c2c748518d0e))) (q (q (w 0x6e42c74aab8c5a 0xcac4d04cdf8c5a 0xcec03085cd170a 0xa657a8029076a) (w 0x126414d81ab190d 0x172412284128657 0x2bd42a7867f183e 0xf5c1958c871343)) (q (w 0xcae24c82050b6e 0x32b24d0c9a10355 0x26e402f862502c6 0x2ecc1d88cc50b8e) (w 0x58e2d78af50052 0xe22670c5e300dd 0x7d42e443898502 0x2a6c4704ce38c52))))) (q (q (q (q (w 0xba40c34ce59226 0xcaa174cc270206 0x1da195c49902c6 0x18a4586449999a6) (w 0x15d40ab8cae99cf 0x13ac1f083df0676 0x2dc42a28cc509d2 0x171c12485cc8677)) (q (w 0x19e409b8ab496e3 0x33242a6873f09de 0x3326643832b1972 0x32bc1eb89a10aad) (w 0x2bd401481630b6e 0xcac65c82050536 0xd0448e40299992 0x332632b88fc82c7))) (q (q (w 0xa6014833b190d 0x10045c9829b1341 0xa45c2807d0e7e 0x13aa19dc32b1972) (w 0xcec355854717ce 0x19e419783e107be 0x2e1439f84011766 0x32e4102802900fa)) (q (w 0x2bfc40240298656 0x2ff446042058826 0x58e0b188ee8657 0xcbe4ac85051289) (w 0x240a19dcb2510e5 0x8cc0f743df863e 0x2282119c2fb05f2 0xbee4a488db14be)))) (q (q (q (w 0x226c45c8b3d1239 0x297e61184ee8d57 0x13ac277854d0e7d 0x24b46068922964b) (w 0x101c6044be7923a 0x30262038c0a97fb 0x319a605c1331569 0x24644ce892f1932)) (q (w 0x193e327899a981b 0x245c4868505120d 0x2da65b4891899d3 0xaa2675c5d50c71) (w 0x24a201ac2cf006a 0x2aa42ea89131416 0x233a676c66d0cd2 0x240a1efcb2b07be))) (q (q (w 0x19b459588cf148a 0x13bc5c28ab499df 0x26542828978956b 0x33ce197896299e3) (w 0x2cdc4998c8d1289 0x3462f180d0966f 0x120a646c9a50af1 0xecc2138cd50cbe)) (q (w 0xa42d58bb30762 0x1cfc03e8b308053 0x120a67accd503f6 0x1fc2aa4cf799aa) (w 0x33e6282894c8aab 0x2bb267dc2770051 0x33c44a74cfd863e 0x2654301899c99e3)))))) (q (q (q (q (q (w 0x1e403a8c9c99ff 0x32ec4644c9d80ee 0x175454c8aec9977 0xa414280069533) (w 0x2eca003c0290506 0xc242e64d018b56 0x1c68084ef0b9b 0x7040974d018052)) (q (w 0x1c9423587af0f12 0x14344e08a0f0eba 0x175441e85ab0b5a 0x1e5400b876d0c06) (w 0x13543b180190066 0x2d4c62a83970b22 0x1f1200cc5a50506 0x20f44e087af1362))) (q (q (w 0x1e542d280170baa 0xa0c2c887630eb6 0xe5c5a98c550032 0xce1418ca08033) (w 0xa467d86790032 0x2572003cd01000e 0x13ba00cc8f90cae 0x34040148b530602)) (q (w 0xa400389cb000e 0x30245b8800e800f 0x8fc2c7412f970a 0x1d6e0db82508a1b) (w 0x2a923b6ccdf0b6d 0x163a3cac679075a 0x1e923e2c2450492 0x3a41ec5d30c06)))) (q (q (q (w 0xe3c643854d1556 0x13a40038391170a 0x228a4e5c0070722 0x2a9649c894b095e) (w 0x125e24b849b1131 0x2e5224dc5a51395 0x125c4fc4aab80be 0x257446f894d114a)) (q (w 0x143224bc93b1186 0xc0412382270486 0x18c2d681f383e6 0x3242286c38f075a) (w 0x33ee4e58b958d26 0x9f4007844d191d 0x272c1c780150a1a 0xe442778119170a))) (q (q (w 0x2cdc24f4d01800e 0xe5c15e85ab1916 0x33e667c8976893f 0x340e47a850511dd) (w 0x4bc4e58d01093d 0x33ec00383910936 0x252a680c9cb0d2a 0x15e45f382fb0c9a)) (q (w 0x11643d68ac50e9a 0x25f42b188aa85f7 0x25044a988c9130e 0x9dc64982fb08b3) (w 0x197c33081c3189a 0x2cdc024862d0b1e 0xe5c2d58b730b22 0x3c28685ad071e))))) (q (q (q (q (w 0x34045f88c910a9a 0x126c297812f1396 0xe442778119170a 0x3a17dccfb000e) (w 0x332a286c5430a8e 0x150e1cb85911952 0x150a2a3c44d0c5d 0x143424f850d0756)) (q (w 0x150c25d8cca893f 0x3144277450d8756 0x127c28685ab00f6 0x1c1c8812f1396) (w 0x336a24dc2fb0936 0x273402f81af0cbe 0xbec24d85ab164a 0xe4409789cb0026))) (q (q (w 0xc0461142fb800e 0x126e33c84ef170a 0x13a222cc45911c9 0x4c1c8849b05f6) (w 0x30e441a4007800e 0x143c141828500ee 0x1c0148427076a 0xed63b5877285f7)) (q (w 0x105a24dcbe50f59 0xcb44e4449f84ea 0x14363168b80865b 0x3a4643841714d2) (w 0x169417dc2fb071e 0xa0c14288348a87 0x143c32e40298052 0x158e17d8007084e)))) (q (q (q (w 0x26524e4c661070d 0x25f44a089630ee6 0x27264e486a89397 0x86c10c855702ba) (w 0x150c14d89bb17fa 0x1c540802905f6 0x40c5084b258ac6 0x323c2c782a70542)) (q (w 0x16b40248b250a8e 0x11f401480150756 0xbec1cb859108ee 0x1c2138b930a86) (w 0x109c32e85630aaa 0x1972014c2fb000e 0x1c21380290a32 0x19cc4e5402985f6))) (q (q (w 0x1de44e0876b0f5e 0xa9e32b88f68207 0x40c2bc856392b6 0x40e5b9830b061a) (w 0x1dac3d786691395 0x8924e5c7791382 0x23dc4518821007a 0x261c49c8983124a)) (q (w 0x15e2112c90f1182 0x3fc08182251396 0x2fc40d88245105a 0x18b434a858f1702) (w 0x1245b98013001e 0x16ac2d689a10762 0x164423b851b08fa 0x14bc21384f3072e)))))))))) (q (q (w 0x1a4c2a1800709ca 0x327c2a7829b05f6 0x109c32e80290a9a 0xa434482fb000e) (w 0xca4185402985f6 0x68c1628ba48207 0x260c48988e1114e 0x6ba112c8c5132a)) (q (w 0x1c5c11642fb884e 0x252422e89308653 0xd3e1a78b688a87 0x2086495831f11c5) (w 0x13c24d0cac50ecd 0x1a4e5c00f023a 0xa46438641197e 0xb258536))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,254427066361588396300845661517396213053130167845699588),(2,139101912670389),(3,1062977619929817285),(4,129758144192687),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,15704965226),(13,1261091464453488645),(16,1603340847951945733),(17,106663500726409),(18,810733705035423890),(19,98967590576290),(20,1062977620131143877),(23,136901614280841),(25,8634076146574323916987),(26,7600914343464887763102),(27,106663836401810),(28,109414427410578),(31,145138219417609),(32,145140366901257),(34,136901614297225),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,1711436585461653596),(42,37782916828106973918961705),(43,1071986469458370723),(44,106389641527147773230243913),(45,1121524414145945794),(49,13691617436),(54,14942214005766452543494),(55,1711436585125765173),(56,8560217101688653553827),(57,14056981969857986076708),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,990909029500002452),(65,113263322398919),(70,96718677764131257345040425),(71,11363577188362450542617),(72,71939757133108620098388130),(73,115154353575221052337217577),(77,837759151493054619),(80,534846318811018840950361481352),(84,11363464596172608577555),(86,1393950400817067627923708945881330515504578564),(88,93091900048575592447320089),(92,10182836931263069331474),(93,10182981046451145187346),(94,10182981059645553156114),(101,1080987069898670284),(102,954848893111279762),(103,534854176828936405283429826696),(104,37783101282017120520429609),(107,693273021577830176428665282580),(108,1582161660512826952449269436645382),(110,86871620378770),(111,100065759912082),(112,100066162565266),(115,12986944724889437282336),(116,121),(117,368932730288936363325267320854),(121,860287595661549730),(129,7527140881267734954138),(149,106389641527148872473321501),(150,15121510078609214046209153087049875460),(151,8707921669664317980867),(152,130857454461103),(160,118761551593629),(161,995399983804268701),(166,6936804533563641110676),(168,1925044882429983957060518835195988198909772343714011807750),(169,7140101456227233525095251621126152),(170,14462675240287337824262),(172,65288783480763748801740936),(177,7822284278442500808763),(186,96718677547953526690521113),(190,10625612834976808796184),(191,1947304454500553425822304321011718),(194,864779649745649816),(195,1008911880453079196),(196,1008911880453079192),(197,1008911880453062808),(198,4612172439626495467540),(207,1387144422915153961),(211,10773348923201055662114),(212,8560118012049813168264),(213,140203504943294),(214,98967322140834),(215,116561924391109),(217,11215908654132681343016),(224,911162256478263255050549272617),(226,819750800968704162),(235,4612194980717128228937),(249,71333929110185659487027355),(253,1053963273782206618),(255,732891938021772498227228344345),(258,8781578029473656455314),(261,1342104578082299938),(263,14020939695025891532845),(265,102814740316309),(266,136903694557337),(267,128452353101016640017219620),(270,130857655943341),(272,103915929772194),(273,1067454278904684692),(274,623994322212008072021699067996),(278,11363757335096324431908),(281,777516413555760094552778883098),(282,10920940896787183771665),(283,3121473),(284,1144027566728003710),(288,8707723493685574607012),(291,12550733989),(298,16980132023),(301,111225344855152482161369129),(304,140203773190302),(311,864788446912536744),(312,594281343638898662748470952072),(313,1080969475564880040),(327,12215083159),(333,1062977619862528191),(335,12544348973408069525572),(338,6490925728341436736077993987776564),(339,12214632535),(345,9150449851756030926901),(348,136354475868249),(350,17047715964),(353,7969952814327376576658),(358,113646111404239746914648152),(359,113261375971486),(360,111225344855152482161532969),(372,304928894237698004548296326711805285138568),(381,121510263587013),(382,631421964292444311084720259236),(386,14020579443897663463516),(387,16644432039),(395,130857723322411),(396,16644472884),(397,911158025127196119508502192169),(401,3023205),(402,1711436584655953965),(403,15570165799),(404,15532721495754683097124),(405,864783495015989297),(406,9334908288042316177562),(407,1008922873152905302),(408,8560118013149794607240),(409,18776927656597554358921924727409786884),(410,138554371817629),(412,1135012671898730676),(413,1585390220445679633),(414,76170591772478738653487284),(423,9371810782839703068731),(438,1053953926456688786),(439,9372022455321329320094),(440,14020390289410685173852),(443,113262516822174),(444,7464206541237527701206335371026465),(450,113261375897727),(452,13020618911),(453,54504960150233189029299359746003116057),(461,254426609642326730393683722865885989214686525366779908),(466,2048733840631423137338152290746374),(467,1459212463790161989),(468,14315123802947623362626),(472,112163609419970),(473,116561655931074),(474,129661463554730484422074441),(475,131404995747998),(477,1468216364308684866),(478,12544222869869589602329),(482,113263121064130),(485,1116993324109987880),(487,1715905546915635226),(493,9150666055326954225830),(495,864793395117137981),(504,16644489336),(521,130855709556894),(523,2031798),(525,76171182081805395611517137),(526,139651802579102),(530,1008926177526521949),(537,13577312604388730855503),(541,1927017100693637863179502787624964),(543,99136086627477145067790406),(544,8560293671679284551816),(546,995400533492850834),(551,4868367632043137927903439725592774),(553,106390084249006641569701961),(555,14056855885013754511392),(556,623989487468050383928588173436),(562,940911205944674543591455359102),(563,1080987070838218952),(564,1071984268153307294),(566,16913465468),(569,4612194980716792586276),(570,106389051208818866363474000),(572,871543943390403563851205845017),(581,12544348973408136634373),(587,579420018833505913784975048805),(588,589330793994095836804391616658),(589,14056905430107817418793),(591,2031797),(593,7637816842660053696670),(594,106389051217826615373594649),(596,136354475966553),(598,623996742056138865518041350170),(600,972894630655205529),(602,123159530635353),(603,446492340950471436871701113292307105890345),(611,927847088032825408),(616,4056932568687735245241479412228150),(630,584364524697841972512619298978),(641,118780540864369113610452996),(646,140201021595823),(650,1013431426891743404),(654,139103053766828),(655,131954818482281),(656,123709890928812),(657,8781708647608557986005),(658,13134568226422340067405),(660,139103053717676),(667,4612122914324849532953),(673,8265096218101628436561),(675,9372026984762365960366),(676,16107167856),(677,1148548761964175519),(680,139653010940122),(682,139653010940079),(684,9408974521053451387072),(689,1491044),(699,2292162378420493914619087646171161),(716,30528513220560428238020649),(720,1008922873152962653),(742,1062978718233223323),(747,446492340950471451380434478338919046512710),(750,13134563722822712729677),(751,13134563722822712467501),(755,123153825955935),(756,111225787599531549472956457),(757,13134644787616005333065),(758,1711436584656052269),(761,139104127639708),(762,14020088505352482988085),(763,138554573168874),(764,3121521),(766,14020507397294648033377),(774,102266125508775),(800,1148550411768807614),(806,45943793281787630782521397),(807,1144050659827318879),(808,16174669993),(813,1148531717923217574),(814,1121524414548639941),(824,12544240884268300673097),(834,114856586777354525418946618),(853,6490896017779829669019916712968252),(855,14351864145614343290884),(856,111225344864161882050142249),(857,14499438098204019703812),(858,1541621601013594069809542570573828),(859,14794631044877875544068),(860,13134644792564009181252),(861,29319919527918514207105049),(862,106389051217826615440973849),(863,106691873031597623897301040),(864,3547457),(865,3383611),(867,656142376997500772385088995332),(868,732894659248564768110910160904),(869,14499483139698522718212),(870,14610163604140780027908),(871,14794640053176776130566),(872,14942204997467551956996),(873,3121467),(874,14351918195407746891782),(875,107598382910851808959569961),(876,8855491120847215517792),(877,3383643),(878,3416379),(880,3252501),(882,631425591512845717163984273595),(885,240188780772717486579781115929),(886,3514649),(887,1121515067961417897),(889,3416411),(892,1058468521871622306),(894,3449129),(895,3481897),(897,3547433),(898,3186987),(899,4612194980716792586308),(900,17614096474918247351157474233877225490),(902,34155881083317010591031369),(904,14020088508102268952667),(906,11585118263981308862490),(907,3449141),(910,3547445),(911,89464679944441726964629529),(912,981891382267494490),(913,873800593164091450),(914,873790697559441448),(918,2695489),(919,8043757814362546061384),(920,106663500726372),(923,3187015),(924,12064521930267762491398),(927,128656686538949),(928,3481929),(929,3514697),(930,3187019),(931,927837191354384408),(933,1878051628054650948),(934,3449173),(935,12986944728738130665545),(936,27808540860932401333182484),(938,3383639),(939,3449175),(941,71938096854073946102120617),(942,900826588974825544),(943,1144037464882528345),(944,96718677692073663307112473),(945,1053948976305422442),(949,3514721),(950,77078171666485186922070191),(953,106389641527148872808980553),(954,107598567364772951683932201),(955,106389641527148872808964169),(958,3383659),(959,3416427),(960,3481963),(961,2048711556803578913924463196241926),(962,1116999371088609400),(966,3023201),(967,1008912980031717472),(970,626468994619286449688080244892),(972,1144046261780742239),(973,114856808354486429422420020),(975,17047683198),(976,279807093602160608068915077161),(977,873798394140835894),(978,34156213174253781890277449),(980,37783101322573159686963280),(981,954869784503271508),(986,343044507442738791098611167328799587795012),(987,8043618154394042474554),(988,475423986818751692881856479285),(989,96717644530287597978984473),(990,1058466322244468931),(991,1144030867007455321),(992,309519165960682802767305826377),(993,11585118262331840045082),(994,13288988843),(995,136903694819512),(996,96718234826097957422948393),(997,15973810215),(998,554662426678488025538321612936),(999,140203907424422),(1000,131405465313438),(1001,250093207781356216607876390937),(1002,11363649248705603084329),(1004,1135020367473262716),(1005,9372026982009962094644),(1006,4612172440176251281428),(1008,8781519478279179157673),(1010,136903493492920),(1012,732894659248564768110910160932),(1014,96717644530287048760139807),(1016,76170591758970140204040388),(1018,309519165923807309774526521385),(1020,9187311813598091051032),(1022,9298240007917838893258),(1024,12175256455500821782597),(1025,693275741697948407379888644118),(1026,130854904152210),(1027,130855172825263),(1029,1139531116543770772),(1031,37783101282013821784203305),(1033,14020336212679246708795),(1035,76171182144862936817508547),(1036,8781708644858772160675),(1038,131957099831405),(1040,9150449850652828827709),(1042,819747501359243321),(1044,136347026006057),(1046,122607761547410),(1048,132506923638986),(1050,9371954918369550155922),(1052,113261375897655),(1054,38387564218865826631688265),(1056,102266796236858),(1058,5030631863653494694638757029068826),(1060,107603769945603031427776580),(1062,9298167941526634266821),(1064,77077655076579184211435710),(1066,102265051635863),(1068,37782916742515490650759193),(1070,1080966173539803194),(1072,9298167940976408625325),(1074,8191340768108593004690),(1076,7084410014100092207255),(1078,837761893560393765),(1080,981897980142665818),(1082,1053963822665654466),(1084,37783101282031965806698569),(1086,187475122028636),(1088,140202632265903),(1090,136905170952358),(1092,119860459299015),(1094,860282098304696475),(1231,127556637876393),(1232,2924897),(1233,1071986469458452675),(1234,3121509),(1235,196271215050844),(1236,14462598659850004201478),(1237,1582191371073917402547305542893572),(1238,986402131136774339),(1239,8265042120479133573189),(1240,1711436585125814325),(1241,14020088508101866037301),(1242,1148538865957069002),(1243,1148547112361484495),(1244,986405430141468826),(1245,1062978719374139562),(1246,1582216129875072045039775274549252),(1247,878304194133917842),(1248,3481957),(1249,999920078253678739),(1250,1387190602604912676),(1251,1044943977416294562),(1252,42208100649957882896130612652875841696),(1253,67103463590368790980288686),(1254,1004404981955256466),(1255,3121515),(1256,13356005719799457685578),(1257,132506923385002),(1258,13355951676603929239594),(1259,1071985917487964323),(1260,1144042956669296749),(1261,2711877),(1262,8634085152667758051421),(1263,13134550210373489336356),(1264,11363757331797856657444),(1265,121508518387863),(1266,2695465),(1267,169328549208069),(1268,1144024264971460649),(1269,7600842277073078861864),(1270,1711436584387829820),(1271,2924853),(1272,136903694655657),(1273,1148545462221480102),(1274,1535758262815981588),(1275,2924885),(1276,30528623955072463600427033),(1277,3514709),(1278,1013431976647631002),(1279,15570616431),(1280,114856808354486429422420027),(1281,92366560895049),(1282,3416445),(1283,7121298996997744017558),(1284,106389051217826614904102937),(1285,1711436584052072507),(1286,1139541563380416668),(1287,3416421),(1288,42208100627673148468114853946056310852),(1289,3416373),(1290,2629941),(1291,3121461),(1292,240188176162224716727684694036),(1293,9187415407944057520296),(1294,2531609),(1295,1121515617716535382),(1296,14020088499305101877301),(1297,2924841),(1298,130857454395555),(1299,130857454461097),(1300,3121493),(1301,169882935853116),(1302,1121523865061089461),(1303,2892117),(1304,7464521016093097188157661626859620),(1305,132506721837219),(1306,32644834507272614469509145),(1307,32644723700696387932299305),(1308,57491281268285738268900803298793144324),(1309,5152286700545276938076911628435548),(1310,267426484283631322373177286724),(1311,37783101309053563638030404),(1312,4612194982366664163396),(1313,11363577191111565156377),(1314,1711436584052072501),(1315,1715922041469313044),(1316,70730351788226115544768659),(1317,1711436585059000412),(1318,14020088504803331416149),(1319,13134590746069744394313),(1320,106389051217826615239647257),(1321,13134568226422339837993),(1322,8781541991879202373794),(1323,118761550553109),(1324,1445724207110955067),(1325,14315015698961427202052),(1326,34156213169750180115161129),(1327,66499000662539930453655698),(1328,77078319276470423518699703),(1329,628949711471168441463070195895),(1330,37783101282031965873807433),(1331,4868332960049303093139618782683198),(1332,9408956492909703970936),(1333,9150512897751291936888),(1334,11363487116369768685587),(1335,972894628306198676),(1336,7969952806079764340889),(1337,3121505),(1338,37782510954696409776357408),(1339,1711436585059000380),(1340,117107921231941),(1341,12544222867670566150164),(1342,14020088504803331375164),(1343,13134568226422340034633),(1344,121510733455532),(1345,111225344855152483302449200),(1346,111225344864161882050404425),(1347,1071984268488851614),(1348,309514329740872988888255602720),(1349,15973531811),(1350,132507057873052),(1351,12544240887017348177993),(1352,990909029500002451),(1353,70730351788226115544826010),(1354,132507124555945),(1355,130855172759715),(1356,4612194985665601437738),(1357,1711436584052023349),(1358,990910679572709445),(1359,145655974592827369775372087065332959723524),(1360,1715904447135522836),(1361,1711436585461702748),(1362,954873082366689369),(1363,3481969),(1364,8633941019887496151101),(1365,67405731997309040586080402),(1366,12544222869869724082244),(1367,14020088508100859404347),(1368,562164749229097569010686127702842412154884),(1369,58337681405927365620793497),(1370,990912328102264988),(1371,127556772184230),(1372,3449161),(1373,616564265231515256430517354648),(1374,9371950397727291424942),(1375,631421359313030172756741046430),(1376,3449113),(1377,923343489412317364),(1378,3449189),(1379,132507124703430),(1380,131957302050973),(1381,1491065),(1382,12482723895),(1383,12483739706),(1384,17047142454),(1385,17046683703),(1386,2080950),(1387,111225344864161881848815657),(1388,37783101322573159686864956),(1389,37783101322573159686701104),(1390,37783101322570960462118960),(1391,140202632265839),(1392,116560447070292),(1393,1711436585126076507),(1394,116560313409685),(1395,1387190602873372725),(1396,14227767351),(1397,927840490963058740),(1398,1711436585461702716),(1399,11363757330148387692569),(1400,1711436584387518493),(1401,96718234970215894479085593),(1402,129758144454863),(1403,71032583252144118314819770),(1404,96717644530288698296016921),(1405,309514329630070912962005499929),(1406,140202632208559),(1407,130855172694179),(1408,9371954915616207380573),(1409,1116999372430917778),(1410,2292152470062705267505270049783812),(1411,8855301938875063902272),(1412,96718677547955176495046704),(1413,9150593986731625611357),(1414,8781713157803979694253),(1415,139653010899039),(1416,11363649248705535975465),(1417,140203772428374),(1418,1008926177526276180),(1419,981883681323606068),(1420,12544240887017079742541),(1421,1040484),(1422,2080868),(1423,17047388244),(1424,12080635956),(1425,123159932862559),(1426,9298276035615212134597),(1427,99139296414993015154343943),(1428,10219838514597906743300),(1429,864790092890742843),(1430,911158025053409143213663985705),(1431,131953610063959),(1432,102265185853589),(1433,96718234826099056934559785),(1434,132043018340425329124535490640242781765636),(1435,123159531028569),(1436,250093207744476256303917432905),(1437,8855491107651666583633),(1438,96718234970215894344867865),(1439,106389051217826065685258313),(1440,12987449133546267705432),(1441,1032507282617047744531914989604),(1442,9408884418820575666329),(1443,106389641527148872808865817),(1444,37783101282031964866912297),(1445,1121513418693992617),(1446,9408897936767290171550),(1447,1116958683990401093),(1448,132506923630790),(1449,128657827389637),(1450,812120101089506725772176728089),(1451,8670969634721742938284),(1452,136903694680233),(1453,1071986469458256035),(1454,240186059693386569948638650393),(1455,1080992561953103972),(1456,1080992561953103958),(1457,107598382910851810100584484),(1458,1657386792662138897),(1459,139650997346430),(1460,9371810782839703584831),(1461,29319587364915352709799961),(1462,1148548761762881719),(1463,12544200349672429494291),(1464,129758144315567),(1465,138554573144173),(1466,5030592242923662081461603888447636),(1467,792319407653467451461401509913),(1468,66498779238544706291056787),(1469,792320013149539043741066928153),(1470,2629947),(1471,98966449619093),(1472,130855172759727),(1473,1139531116745236628),(1474,120960977551519),(1475,756671265435885608),(1476,8117553791813352095893),(1477,12765583799854018551837),(1478,1116985074618605673),(1479,96717644530288698228908057),(1480,96718751479049958145302553),(1481,128106796474565),(1482,16711950523),(1483,32154429971678521008880133346533593942607945318404),(1484,2157826314143824837549357088167646152077864753058023522308),(1485,96718751551107552183230505),(1486,106665514295360),(1487,136902688047257),(1488,309514329740872988889262284853),(1489,309514329740868485289634914357),(1490,4612100382032457539620),(1491,7379454296350136082472),(1492,554634920701109858978455003177),(1493,2892097),(1494,309514329740872988887852949536),(1495,8117526766917053014168),(1496,106664775901330),(1497,13624737989),(1498,96717644530288697490612249),(1499,194072191795292),(1500,136905372663992),(1501,1116998264529788969),(1502,1053962722549948575),(1503,140203772854423),(1504,15348200036564627947600),(1505,1896074823731028004),(1506,13624737991),(1507,13134590746069744132137),(1508,1013430327178862740),(1509,96718234826099057001693231),(1510,1715923141249425482),(1511,1116961435118608493),(1512,111225787599531549473415248),(1513,111225787599528250737033264),(1514,12101964889459450740753),(1515,1134975281523138629),(1516,132506923630758),(1517,1121496923871936648),(1518,12214853732),(1519,8265069193209423577184),(1520,864790092891062333),(1521,1878069771338784859),(1522,15532644956004581548073),(1524,12544200349122673680409),(1525,990912328102273181),(1526,12544222869319833788441),(1527,7084410014100092207259),(1528,1008928924963709084),(1529,120960977592474),(1530,8670902070829513031842),(1531,96718677547956825762471984),(1532,1445724206037213237),(1533,1121515067961442473),(1535,14020088499304699224117),(1536,1711436583985127484),(1537,176480005750844),(1538,37782916652445147639250992),(1539,309519166034519324153791029289),(1540,1062978719441445071),(1541,102265387204763),(1542,940911205944674543591858061438),(1543,106664775925919),(1544,113261375897686),(1545,140203706269759),(1546,9408663729243554046105),(1547,120960977461407),(1548,15532667476201741656105),(1549,106390158035981836896362576),(1550,9408897934567461470370),(1551,140203504746662),(1552,140204377104559),(1553,851282594758877330),(1554,16107618416),(1555,64382716206256697879199880),(1556,65592084932391524614971538),(1557,130305551278274),(1558,309519166034519324153791086633),(1559,851279295821291666),(1560,106389051217824416216391709),(1561,240188780772717486579781115933),(1562,1071984268153381010),(1563,13893124279),(1564,1148554259388391598),(1565,127556839301286),(1566,130857454395561),(1567,71335294313373298058428578),(1568,140203907596478),(1569,106665178742838),(1570,1445689569273405482),(1571,13355951676603929239626),(1572,864790642646556726),(1573,990910679572979865),(1574,65288783480752204265234568),(1575,100067236446375),(1577,1878069771674411100),(1578,990912328102273171),(1579,14020088508102268952661),(1580,14056711752231344865312),(1581,76776087758453691225178180),(1582,11363757335096391540756),(1583,13134644789265474297892),(1584,106389051217826615440695321),(1585,1058467972988494019),(1586,96718677547956825762431021),(1587,1711436585125814331),(1588,93090424327065744601022489),(1589,1121523865061089433),(1590,188188648259570457581031858180),(1591,534850550088384564190698979476),(1592,1121528812662096025),(1593,96718677547956825762471968),(1594,878300893853974677),(1595,110514006319273),(1596,1071986469458632899),(1597,1711499815500619836),(1598,7010591510957521100953),(1599,9408668240539762811033),(1600,623996742056138886410910236740),(1601,1909594968730116155),(1602,114857103286218826661691484),(1603,2081016),(1604,136353267695774),(1605,76776087785529172307804286),(1606,1715930838636208196),(1607,75264413970637328915742882),(1608,2080955),(1610,113263121064133),(1611,11584848046354197815322),(1612,9372026982006338330733),(1613,94909827262544455701856282),(1614,9372026982010902036626),(1616,70730351792736861527957666),(1617,5111781310923889586323798633201690),(1618,940910601334190783687191593080),(1619,837768498012176421),(1621,475423381359569067556051787818),(1622,7600896323567142273179),(1623,576947161807529617883995259038),(1624,71032546349635577232965806),(1625,8855491097757337100342),(1626,138550679928919),(1627,16912924796),(1628,1139532216458059970),(1629,9297969753449839763493),(1630,41875550224918914227934190508255510576),(1632,8633941019887630368831),(1633,9298023806541174374463),(1634,999919527222878402),(1635,5111781309109246505329742948139128),(1636,136351656640599),(1638,5132029053067990172542396003819706),(1639,15704514666),(1640,589330793994154389098380648603),(1641,8781713157804248031390),(1642,990912328102264981),(1643,11585118260682169860122),(1644,7084387493899240202298),(1646,131407344656581),(1647,140201021530281),(1648,14020088508101865988149),(1649,1148547663123570861),(1650,114856808138313647308800092),(1651,9408902456310104449197),(1652,9298167936026860560442),(1653,111225787599531549674766384),(1654,114856808354493030586097756),(1655,14020390289414376366172),(1656,9298240000219713241181),(1657,1135030265627517014),(1658,8634067138823836876949),(1659,8117553799512148492474),(1660,8634085149369223168093),(1662,14020088508102268690485),(1663,9372081028500267327595),(1665,8265096208206829166646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450073,get4 s2450073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc113849f0359 0x544e585af040e 0x19dc3478cb9035e 0x3374592851d0a32) (w 0x220432086870c56 0x109c14d8c870356 0x28c20d7c029000e 0x1ebc5628aa70af2)) (q (w 0x32f44c34a318f5a 0x94c62d8a310cd2 0x272c11386010c56 0xc041848b73191e) (w 0x173413e81f3048e 0x169427983970b22 0x14645408b930b5a 0x13c41d880150a1e))) (q (q (w 0x19742d58bb30052 0x7ce0d78007084e 0x16b42d585911421 0x8644e442478b4a) (w 0xe5c12389bb0436 0x146454085a50536 0x4840ab80ff0a1e 0x11f423b83b10026)) (q (w 0xa427881f310aa 0x109c32e851b1766 0x16ac2d68049000e 0x97c65e421b835e) (w 0x23244ca8987125a 0x160c1548b730f6a 0x1a1c33086950c02 0x7cc42a821b0356)))) (q (q (q (w 0xa6c1cb859109e2 0x16b45d985a509e6 0xa432e85190a36 0x1c21381af0b56) (w 0xa60308860800f 0x134a0d7c403001d 0x7ce23f8487018e 0x171a10dc50f08fd)) (q (w 0x1452123c4070c26 0x9f4621429b8a22 0x100e0058a6a8603 0x109e27983ef09d1) (w 0x24da288ca81090d 0x14564a089310a0a 0xbda2e6ca8109d5 0x3242884613862a))) (q (q (w 0x17345408bae8a23 0x4e609c84f08f6b 0x30b2430c4c10961 0x2cec31b49bb8622) (w 0x121a4e4c98b12ee 0x109c4e840c38186 0x109e3bf8a051496 0x2dfa508c1a318bd)) (q (w 0x86a518c4870982 0x964632421b8972 0x2c96200842c94d7 0x27aa002c0050cf1) (w 0x2241c049eb8016 0x145c2164be7810e 0x17bc2008463075e 0x118e5408b56885b))))) (q (q (q (q (w 0x17be1418c790f09 0x1e3e3d585050f1d 0x334a5fec4090439 0x5461f4c2d8c2a) (w 0x91c616800c987f 0x310e03c840c985b 0x31462ef89a50649 0x2a342048a8117d5)) (q (w 0xa0c2f787850be2 0x22c043856c8bdf 0x24cc29c893697d7 0x2a3430a8b0c98b7) (w 0x2f7e0078bde961b 0x2a02632ca8d1859 0x8742314c798446 0xf9606583e49927))) (q (q (w 0x11fa64fc40900ed 0x47c03c4ca98982 0x32f666a84869973 0x2021d2c0af0749) (w 0x22342784cbf818a 0x282c484488d8d06 0x332e4b18cf3123e 0xa92288c05d0a21)) (q (w 0x10240974cd393c2 0x336e595866a825f 0x35a67dc28300ed 0x293449140d782f6) (w 0x33e42ed8c67123a 0x33e61828ce90b42 0x34064928c67121d 0x2a4e656800f1525)))) (q (q (q (w 0x1cc2656c0130819 0x258a682c00d001e 0x341e4a28959149a 0xc5a684c3670805) (w 0x1b7463382f70ba2 0x91a18bc311140a 0x101c6494247951a 0x91c09c89b69927)) (q (w 0xa142f74139880e 0x121a123ca690c3e 0x2cc22f7c4eb1662 0x2cc6275848702c2) (w 0x1d2685c41f09e1 0xd9c3204d0d850a 0x344621584e89a1f 0x24a2657ccaf0bdd))) (q (q (w 0x19b442e85e30622 0x412689c3710cd2 0x1ff20b2c15b02ca 0x29843434d15880e) (w 0x345e203821c94c3 0x1a16500868519c9 0x112c223839500f1 0x24a418788e09403)) (q (w 0x23341de88929a33 0x1c221dec8f511de 0xdec1be822b0292 0x1c26518847e8457) (w 0x128a518c3670d0d 0x2b2433c44a380fa 0x242406b88949a37 0x35e486890311d2)))))) (q (q (q (q (q (w 0x24a44708803114d 0x17ba68ec979129e 0x5ec4524d1f8a32 0x111c2064d2192ee) (w 0x152c68486869a47 0xd041e7454b94c2 0x1e1a1e7c31118ce 0x2dc1d247878efa)) (q (w 0x13a44f184f0874b 0x34264e78c6693c7 0x562692c6531175 0x56606382e70986) (w 0x250a682c00b1a09 0x12ec23f4d278746 0x1e41f24d298a1e 0x1dc54943e58072))) (q (q (w 0x17fa695c07500f2 0x330c5b54d2d8856 0x25f4455892d11ca 0x330e48b8953133a) (w 0x2e960d182bf1749 0x1eea697c6571161 0x25f445584b70e5a 0x33225bc99504be)) (q (w 0x195447a40cd813e 0x34c642089188e5b 0x12066c0cd0445 0x5ec50c4223964a) (w 0x2daa50cc45d016a 0x25d44518b25868e 0x243c46e89891296 0x1b043554d33924a)))) (q (q (q (w 0x299e533894e8d57 0x23744578ad711a1 0x22ec52e895c9a6b 0x34de4ad88d7123e) (w 0x233c4818a5d1221 0x227269cc90f1166 0x25144ac891f16d6 0x14dc4564d3b9212)) (q (w 0xbbc3324d3d92fe 0x249c5958a7c9a7f 0x26a253ec903124a 0x193446e4b2b8a76) (w 0xab415888968c9b 0x2b8657089448563 0x350644b83411125 0x22426a1c4a30d0d))) (q (q (w 0x31aa6a2c2b1056e 0x28a45f44d478992 0x34f44ce4d499536 0x34f64aa892f11ce) (w 0x1e9269dcd3b11ad 0x2dac4974d4b8ba6 0x299a6a6c8ad11ce 0x352c48d4a67868e)) (q (w 0x17ea6a7c923124e 0x4dc19b4d518842 0x34ea19bcd510cf2 0x5cc2b34d53868e) (w 0x1d426abc53b1aab 0xe0a3a8c0b70a0e 0x302a6acc0870112 0x103c4004c0b82ae))))) (q (q (q (q (w 0x356e22483c49003 0x11fa159c2890565 0xdcc6a24d5d8a32 0xd3e17a834e9a8b) (w 0x2c3257bcaf718c5 0x146c65f4b0d80ba 0x11d627a8474997f 0x200a6afc015138d)) (q (w 0x31bc08048038956 0x27e625789f898df 0x4e223ec47d19e9 0x141c61941398a9a) (w 0x30ce6668d5c8a0f 0x1c22050c15f0141 0x12543a847098a32 0xf9601183e48ea3))) (q (q (w 0xba25aec2c116b9 0x10f40a842e98982 0x10f628c8c3282a3 0x32aa2bbc4b30aed) (w 0x125459c4c338512 0xba602182e89673 0x325a53dc0b714f5 0x2c142b54cab868a)) (q (w 0x33d650a8b10999b 0x1d726b0c00d0f55 0x1d76005800f001a 0x3586005800f1ac1) (w 0x2fa26b1c6571201 0x290c451487d90fa 0x290c4564d65924a 0x5ec22b4d67925e)))) (q (q (q (w 0x35ae53987769ad3 0x6dc154828101b9 0x199434180350996 0x23e206ec5b505ba) (w 0x19d467341b78cae 0x34b2673c4e30a3a 0x10242e74d6d8052 0x18a40fe8cfb1adf)) (q (w 0x35c620489ca99f7 0x132c2dac5b51a7d 0x153c6b88d0c9a7f 0x33ea686c28300f6) (w 0x5dc2b34cfb850a 0x142c284833282ef 0xd2412b83809ae7 0x35d618f8b3c8693))) (q (q (w 0xc02446c88d0b9d 0x8dc3dd4301801e 0x232c3e988ac9aef 0x2a86550866c9af3) (w 0x23ea50eca1d1005 0x35ee47b88f90ba6 0x353e4948d4f1249 0x35f615682b5115d)) (q (w 0x24ec45285771185 0x15aa6bfc9771316 0x2cee4bb8d211676 0x24b44ca8a5d1191) (w 0x13aa690c98f11ca 0xc2a43ac4f110ea 0x33f446d42038406 0x248c4bc897d12ee))))))) (q (q (q (q (q (q (w 0x360e16e8bfa9b03 0xcca6c2c2cf04e1 0x1fb41bd874f1862 0xc3c25387290ece) (w 0x24dc52789768e9f 0x249a6c3c97512f2 0x35344bf4b3b9676 0x353648c8b6912aa)) (q (w 0xfac1f484230195 0x3626525892487d3 0x1fac41988771379 0x20dc43d89bc8fd7) (w 0x204c67247ef8fde 0x20de1568aa09027 0x259214dc29b16ad 0x27e4455487b9ac6))) (q (q (w 0x261c4a088e51192 0x125c4c04b5792a6 0x362e32b88ea892f 0x20e41804d8d923e) (w 0x1ac455188c29b1f 0x162a6c8c78b0f5a 0x161a6c9c5890896 0x32826cac4470886)) (q (w 0x161a6cbc01518c6 0x23da3e8c58b0fa2 0x23bc47a88ed0f4a 0x36666a7891c8f4b) (w 0x357a36cc6d912fd 0x9343174d9b877e 0x2622126c58b0b0e 0x27e44c44d9d94ba)))) (q (q (q (w 0x250c47388cb115a 0x2d8c49d4d9f92aa 0x340e68183bc96c7 0xc2a4d6c3c31359) (w 0xe4c01c4da1867a 0x13a4275811d0fa2 0xdc01c858a9b47 0x37c0c5816a9b4b)) (q (w 0x93e127862e9b4f 0x1f441bb83b70b11 0x29266858a489b53 0x342e2238443152d) (w 0x36ae203862313ad 0x258a6d6c2ed173d 0x13aa6d7c97d092a 0x36bc4a9433d867a))) (q (q (w 0x47c52489c29b5f 0x201420487fc9387 0x2d7e5af89889493 0x17225b1cc5f16c5) (w 0x252a6d8c1f90be2 0x6ec56a4d659aca 0x36d613e81c49b67 0x24f25b0c65316c1)) (q (w 0x260c45388c513f2 0x36e669b895e9b6f 0x1622690cd21130d 0x1622124c2450492) (w 0x19726ddc243047e 0x16544a1465d8852 0x161a6dec9971312 0x2b526dfc449089a))))) (q (q (q (q (w 0xff40814dc184fe 0x11743d4410389ce 0x28be517877289cf 0x161a6e1c5d30f41) (w 0x3a1e1c62b0786 0x36941e18da91102 0x2aea6e3cc911b8b 0x61c07f4abb899e)) (q (w 0x3f26e4c11915ca 0x12dc4a04dcb8cc6 0xb4225bc92d1192 0xa0c6e34dcd8bf2) (w 0x373e1b188809b8f 0x1e44d686891099 0x352c3b14dd19922 0x1d7400b86010c42))) (q (q (w 0x2f7c2098d611a0a 0x32446e78dd1001e 0x37462d58b95050a 0x37426e9c78905a1) (w 0x371e1428dc70506 0x18b403b83bf0b0d 0x371c2a68d8f1ba3 0x3c6d24d8f9922)) (q (w 0x37245f88dca9bab 0x13ba08cc11915ca 0x46455d4ae59b42 0x9dc0dc804915ca) (w 0x161c1c985890492 0x3754316836300ee 0x371c6c780e10a9a 0x32443448b951922)))) (q (q (q (w 0x2aee1738b9e8233 0x46614182850231 0x293c572c32305a1 0x307c3b18d8f8ba6) (w 0x27ac00b803908ba 0x35842638d050eba 0x36860078bdf059e 0x2d8c45b81a311a5)) (q (w 0x359446e4b63949e 0x1eb4562871716c6 0x29346c04aed95da 0x2f845b189c10f5e) (w 0x226a576cb7315da 0x22e4498894b0aee 0x125c5768949123a 0x9dc0678c2516ae))) (q (q (w 0x33ec344865f0cc2 0x15342978b951b42 0x16ac2d680490b22 0x32446e380e10232) (w 0xf143168afe81c3 0x22aa24bc015001a 0x23244a0897d0aee 0x35fc4934aed925a)) (q (w 0x125c14280e095ff 0x371c2a681190b56 0x1a5464840e19922 0x46413e80e08233) (w 0x2d8e30b8a8681c3 0x386648869101c1 0x13ac19e80290405 0xd942a7807b04ee)))))) (q (q (q (q (q (w 0x1a4c3448283023a 0x153c1b286950356 0x173a070cc9101c2 0x15c433242038c4a) (w 0x2e5632b88e8867b 0x278a32ec65d000d 0xedc1c982a9067a 0xb744428da50b16)) (q (w 0x1f4219ec5ad0376 0x1f421dbcd950726 0x188c68a4d65878a 0x18963128c3c9a2b) (w 0x1a5b1c5a516c5 0xc7c1454da18bee 0xa942fa8a7c9b8f 0x173a53ec7290f5a))) (q (q (w 0x17d44674dc99766 0x31741524dcb99b6 0x1eb43d987170d82 0x23426ebcdcb1bab) (w 0x375e6eb8903031a 0x178c6124dd9996e 0x2fdc1524ddb8ac6 0x1b046e382a497ef)) (q (w 0x371e3d687b30e2e 0xdc467285e31b95 0x339625f86ee86e3 0x25646e5c65711e9) (w 0x12c400386649bbb 0xb9c63c84c305ce 0x12c62618c4b018e 0x13cc23f8bb319ed)))) (q (q (q (w 0x246c22e849d1742 0x165c5204c799206 0x63c04c822a9bbf 0x31cc30987c302f2) (w 0x14ec6b9422b863e 0x39c2b5856d1506 0x35ce22e87650f12 0x29be0c3813b14dd)) (q (w 0x324e2a686271925 0x20da6f0c38f1989 0x23ec4708837863e 0x15342a7800e9bc7) (w 0x379e15f888e9bcb 0x17d4487849b1165 0x203c45a418d831a 0x160c63f8a929bd3))) (q (q (w 0x310a2c1cafd0c56 0x2a4c0d7c1af1a16 0x160c343836910ca 0x1dcc45b4c4395fa) (w 0x632685c8bf1176 0x1dcc4694deb857e 0x37ac46d8ded91ae 0x31e44684deb9a16)) (q (w 0x31e66f58923123e 0x260c4708b111189 0x1dac63c89291226 0x1a143d687b10e2e) (w 0x28dc4724c798a3e 0x25044648987122e 0x310c2978c79125a 0x145c05380bf04fa))))) (q (q (q (q (w 0x11fc0a0848509e6 0x1a245b985f7000e 0x12c45dc8b590cca 0x310e34986950986) (w 0x31e614082750585 0x22fa6f5c1bb04e1 0x34d41958bc7174e 0x147c4e486370c72)) (q (w 0x6be0d788649a6b 0x1ed4103c20709d9 0x37ac13982750672 0x197c34486910bee) (w 0x13b613f869515fa 0xd26f7c577002d 0x197c341867f0262 0x31e4276854d0a9e))) (q (q (w 0xd6621827d008e 0x2ee43328b831b41 0x310e64a87d089db 0x11dc5c289b50cbe) (w 0x2ecc23e84ed08ef 0xb0a01ac27d006a 0xb4c16f86630502 0xa84330858a89db)) (q (w 0x14346f249b59bc2 0x198c67b450d8762 0x3254286851718f3 0x2ecc13e89b50a9a) (w 0x32f201ac03509da 0x1a445408689102e 0x9f44028409043a 0x9fc01a86210502)))) (q (q (q (w 0x13b65378c4c806b 0x1e2450285f50f35 0x147c6c88ac51a6a 0x23445a488b48a1b) (w 0x14343cdc9251236 0x26d46f18928936b 0x59434386011a42 0x12427980a709da)) (q (w 0x357423f848516e6 0x130c2588bb916b2 0x59634980350d2a 0x9dc276c2850585) (w 0x2ee608e8da6936b 0x368a67bcdc506ca 0xdc67b83c30a36 0x1a4413881b5050a))) (q (q (w 0x373c34986950b5a 0x131c2868016836b 0x18ac6908bb9001e 0x2dcc6e786870c02) (w 0x17dc02e81ad05fa 0x2fc462642fd8d12 0x2d640a0854f0092 0xd434a84c302ca)) (q (w 0x13cc24341658d26 0x174142802505fa 0xa0c01a86950f6a 0x11c0da869304ee) (w 0x6d6348803502ca 0x19fc6c281b91109 0x1d7217ec5ad0d22 0x131c5ef89eb1bde)))))))) (q (q (q (q (q (q (q (w 0x14bc6f28d050e8e 0x228a3dac54f0a9a 0x22164ba8939168e 0x2f1c0e983cd11a5) (w 0x209468582d104be 0x246c5a38896879b 0x22142bc83cd1246 0x25e435e88a6879b)) (q (w 0x1dac59d83cd1252 0x1ec456286fd154e 0x12dc33987ad0f5e 0x13cc5408227061a) (w 0xf362fb8b730a3e 0x6c41e68b89090d 0x16241248dbb0772 0x1a2432f83b70b0e))) (q (q (w 0x1a543da862d00ee 0x124c2a7852f006a 0x9dc1428283035a 0x15342a782fd0d26) (w 0x6d44da8695008e 0x233a0dac69102ca 0x35fc6ea8cdb19fa 0x2dcc412856315da)) (q (w 0x121c0538d8d184a 0x91411f82271502 0x197c19c85f70b1a 0x18b401a86950d12) (w 0xa1c009800b078a 0x125c2978035035a 0x2c1211fc54d0a9e 0x159c2b2817302f2)))) (q (q (q (w 0x2ae43b5801b164e 0x37743d687b11582 0x2bb44c3401b860a 0x3094412801b079b) (w 0x2a041048d8d0a3e 0x197c1db84ef09e6 0x8a424980350d2a 0x27343da80770d12)) (q (w 0x1a4c11f851104f6 0xbf424b852f036a 0x594023854d0a9e 0x234482401b8d2a) (w 0x342c12f8a8311da 0x1ecc553876b0d82 0xc146ee87af0f62 0x247c1da891a847f))) (q (q (w 0xc1411f87b11246 0x13cc612823f879a 0x6c6ae847f16e6 0x6d434980350a3e) (w 0x15342a782fd0a5e 0x6e34a8165008e 0x2a4c440865f1b51 0xed63158d4285fb)) (q (w 0x17bc28d851705f9 0xbf634a8035076a 0x2e9a1e6c3c50b0d 0x12de30086370d62) (w 0x1ebc5538c4f0b12 0x2dcc28f83051bba 0x23023daccb7184a 0x1e0435889c913a2))))) (q (q (q (q (w 0x147c18287af154e 0x363432f87b4910b 0xd434984f30a32 0x6c17e807b0d2a) (w 0x35a3dac1b50d22 0x311c37487811906 0x20942b18019084e 0x11742138bc08033)) (q (w 0x248c492891b124e 0x2dcc6128cb70032 0xfbc34386890c02 0x121c2748b31014e) (w 0xd434a84930f6a 0x6c0b281b50d26 0x201a00cc6910a3e 0x34ac31688810726))) (q (q (w 0x35e24b8a9310ca 0x13c400a8393191d 0x1ec343816110ea 0x9ec06b84b70f6b) (w 0x20946ee818d054a 0x1a5401a83b50d26 0x2a9c36086910a3e 0x1a5418287af0f66)) (q (w 0x145c0538d8d196e 0x12145b98c2509e6 0x19946ae847f0282 0x6d401a86950032) (w 0x66348801b02ca 0x13c406bc3930b0d 0x636343816110ea 0x23b444c87611209)))) (q (q (q (w 0x16540bd88a2896f 0x12dc22e86370ada 0x165454244b79bba 0x12dc49189251236) (w 0x1ecc553876b0d82 0x12de18287af0f62 0x2b6c3c484271551 0x195c49946398c72)) (q (w 0x158c31c859511da 0x2dfc14c81e104a6 0x12dc279848709d6 0x30940c68601196e) (w 0x124c17e868916e6 0xed400c85ad16b2 0x1a540b280470036 0x6d43488693006a))) (q (q (w 0x6e32f85868033 0x11dc33286891b41 0x6600c86911766 0x13b20b2c29505e1) (w 0x1a540b281b585ca 0x37b44704165890a 0x1c5c3b5828d11b6 0x1d9214cc7ad0f62)) (q (w 0x239465d87731686 0x26544b18941130e 0xc3414c8d810ce6 0x19fc54382490616) (w 0x6415586610d06 0x2dcc2a7854d0a5e 0x147c27284f30d2a 0x29c0b284b105de)))))) (q (q (q (q (q (w 0x198c6ae847f090a 0x5966948019006a 0xbc214cc6630031 0x5e41be42fd84ee) (w 0xd40da82fc86fb 0x6d614c86950032 0xbf66f189ff0a19 0xbf617e879b1251)) (q (w 0x11741688b430f11 0x23244c388e51976 0x2654496897d1282 0x147c0e2866105fa) (w 0x29c0da84b105de 0x11fc2428b7309e6 0x5946e782991aba 0x6415580350d2a))) (q (q (w 0x59634882831a52 0x30945b9851f047d 0x8fe0dc858c836b 0x19fc009800b078a) (w 0x6d42d682e50586 0x1a54297854d0a9e 0x5946948019006a 0xa6423f84f31aba)) (q (w 0x2dfc0098874836b 0x6d41da82950586 0x59400c80350d2a 0x125a0dac299090a) (w 0x89c139807f00f6 0xce414381970322 0x6d425882ef017e 0x11fc24285f71502)))) (q (q (q (w 0xd434a82991aba 0x59634881650032 0x14642fb80070fa1 0x15342a78c42836b) (w 0xa5600c81650cc2 0x373c66283c31395 0x2ecc00c8661052a 0x6d463c429582ca)) (q (w 0x2ecc2a6854f192a 0x6d600c8165052a 0x546af82e5050d 0x6d46f08cc50026) (w 0x59400c80350cc2 0x359200cc691052a 0x35c20b2c54d0a9e 0xa1464988051bca))) (q (q (w 0x6d6310828319f6 0x121c66a809f193d 0x153c29184970826 0x640da86210a9a) (w 0x2a2c1258c8e852b 0x2bdc1e28c1f0b0e 0xa6631081ab076a 0x104c64a87c51b91)) (q (w 0xa642a6854f052a 0xd400c8621036a 0x17c42a40198d2a 0xd64f1840d10ea) (w 0x19fc54382851ba1 0x642d5854d0a9e 0xefc1f142958506 0x11fc28b83e50196))))) (q (q (q (q (w 0x8c01c83e88533 0x270c14cc2990756 0x1f431584688587 0x6d414a8dcf0586) (w 0x16ac34986910506 0x37620dac019097e 0xfb4017804501f2 0x13cc28b80a70196)) (q (w 0xaac25f847f090a 0x6e461382f0805f 0x162413d80a307b2 0x15fa022ca870fa2) (w 0x1143f240cb994e 0x32c48740458b56 0x5ec2508bac8197 0x22fc45d888f115e))) (q (q (w 0x228c0bd897481f3 0x3e412f83831bbe 0x2b1436080cb0622 0x32e34287ad0f66) (w 0x3e658889ef178d 0x263c4c3891711ca 0x8945b980cb1192 0x24945838a408197)) (q (w 0xb7c11280cb125a 0xaac0228b4b145a 0x13cc1cb8a6f0a5e 0x2dcc017847d0906) (w 0x11625f85ab0fca 0x32e03b81950b11 0x2a1c01783ab008a 0x1a542a6854f0cfe)))) (q (q (q (w 0x2dcc0da86930fca 0x642d586890d22 0x5ec6a08894808b 0xa945fb831f0706) (w 0x32dc34287b30d82 0x3fc1298d8d1bba 0x162c19c83d9044e 0x6440ca815704f2)) (q (w 0xa64432819704fe 0xd439f85f70556 0x2a0427983ab10ea 0x2dcc017847d0906) (w 0x55e25f85ab0fca 0x371c3608cd31205 0x29f40cc87b30e2e 0xce465b82410d0a))) (q (q (w 0x22ca0c8c5f716e6 0x1b0c38a890f1bbe 0x90665b83050f4e 0x24b44928ddf1169) (w 0x30940c88ce50482 0xddc2c683d901fe 0x18b457e8881067e 0x55c08d800b14de)) (q (w 0x120c08484f31502 0xeac23e8875006a 0xaac34a802f072e 0x2dcc0da86930fca) (w 0x12fc2d586890d22 0x1a1a017c0450032 0x18ac1da89f30546 0x16ac34a8045005e))))))) (q (q (q (q (q (q (w 0xbe0da80190fca 0xc7c57c822b1129 0x371c36186c1054a 0x37741b887a70f66) (w 0x32dc6ed8d8d1bae 0xcfc1bb815b01fe 0x2a0429182090356 0x121424183d909e6)) (q (w 0xdc04f827b0146 0xefc1e082a1032a 0x16e431085870b12 0x1a5426a81b5005e) (w 0x1a4c3f282ab0d22 0x6425f85ab0d12 0x3a40d188e28033 0x25ea017cac50af6))) (q (q (w 0x3a44c2403781d2 0x55e0748992808b 0x26344c285db1331 0x6d613e84168323) (w 0x1654273422b8032 0x25ec4c989851332 0x2aca120cb73127e 0xbc3d641838306)) (q (w 0x231c0c88a4b0b3a 0x24fc4c689851332 0xc0414e8aca805f 0xa664d6800e852b) (w 0x104a017c0e9005d 0x202a151c54d0a9e 0x356c1c7839319aa 0x8ac00c876d054b)))) (q (q (q (w 0xf141c98cbc8587 0x16dc2fb8cdf000e 0x8ac16180190a9a 0xbc600c8c388587) (w 0xb0e00c82c31871 0x25ec4c987c11331 0x2dcc074893f12c2 0xb0c17ec4f30a32)) (q (w 0xb0e00c85450a5e 0x231c48a87f511c5 0x3a44c689851332 0x4cc0ab83870556) (w 0x48461181b90d5a 0x13bc0f985891016 0xe3c1308dbb19aa 0x36a40098de5076e))) (q (q (w 0x153411581650fa2 0xb0c00c85450a9e 0x23b43e488b68587 0xc1c2c643719236) (w 0xe1e3168c3c860f 0x151429782fd0585 0xcd409042c38032 0x331a17ec00703f6)) (q (w 0x7cc19ac0e90d32 0x8ac00982fd0787 0xb0c34585a90a9e 0xf0a17ec0190a8a) (w 0xb0c34585a90456 0x1a1f2c0190a8a 0xbf617e83e51856 0x15946ab81791669))))) (q (q (q (q (w 0x2b143b585eb0ace 0x24ac18287ad0f62 0x25844bd89851332 0x1fdc41f8883127e) (w 0xae4114869901d2 0x2a041048c39060b 0x8ac2c882fd09e6 0x1a2c00c85450a5e)) (q (w 0x4cc07e42fd8586 0xa3c0f982f309a6 0xe3c0e184810242 0x161c2c48cd509de) (w 0xa3e0248013076e 0x8ac14783c5060d 0x1a6400c8545070e 0x153430b82fd150e))) (q (q (w 0x231a183c2c30a9e 0x3a449f89850b3a 0x13cc5408209060a 0xbf45438387060e) (w 0x153c2a6852f0456 0x1a2c30b80190a8a 0x26fc20642c38586 0x1f434380610b06)) (q (w 0x27407d8135066e 0x1a3c6578b3109a6 0x13ac1158d5d1016 0xb0c2748bb303e6) (w 0xc5456c40fb8032 0x266448a88e308ba 0x3a449f897b1326 0x2cc434342fd96e6)))) (q (q (q (w 0x3ec17e8601060b 0x642c8822b03e6 0x3ee16184e91766 0x261a183cc211101) (w 0xf964ca898f188e 0x31ec55489d11a01 0x2dcc502877f07ca 0x24ac6848c4687db)) (q (w 0x264c4c28999122a 0xc1430080e9131a 0x3ec3468b730d36 0x8ac27483ef1766) (w 0x1ab207dc0190586 0x105a1adc88106b6 0x3ec28c850f14c2 0x90223bc0190586))) (q (q (w 0x11dc300824181d2 0x3ec27985190a1e 0x1a2c1e140fb8032 0x343c20b43c38032) (w 0x541c98a5488ef 0x5841b4887509e2 0xce4103448180fa 0xdac0d782750022)) (q (w 0x145c23b84811526 0x1c1e1851b1502 0x1a5c34c86490c8a 0x185c34586410b52) (w 0xb0c115801901f6 0x3ee6768cb68023 0x265446486b11259 0x283c5538d348787)))))) (q (q (q (q (q (w 0x238a23bc7970f3a 0x2614463892b14ba 0x55c23b82cd131a 0x174c4c242cd8a3e) (w 0xb34074898d1326 0x541c98287133e 0x634030840d0c02 0x347c19b809d00fa)) (q (w 0x64345868f1016 0xb362748bb309d6 0x2612038c07100e9 0x24fc4c983378b2a) (w 0x180417e847781d2 0x2ecc0f982cd060a 0x4400c82b909d2 0x1a1c30b822b0586))) (q (q (w 0x8ac2748bb31662 0x9ec25641f38586 0x365427888650212 0xd6c356835d150e) (w 0xb36343833f0032 0x111217ec38706d5 0x1a1c11584f1014a 0x110c2c643058586)) (q (w 0xbf41b381bb150e 0x1f40c642fd8d0e 0x8ac17e8304888b 0xbf61618011088a) (w 0xed412583c50b19 0x4c13a868706d6 0x1a1c1da8da8860b 0xd9c0d78a868903)))) (q (q (q (w 0xbf419a83050902 0x1a1c1668699088a 0x6400882c30456 0x6be0f985190a2e) (w 0x902166c59f1271 0x6bc30086170032 0x6be0f9851909e6 0x7ce49583cf11f9)) (q (w 0x6ec0748999122a 0x1c603883930b16 0x264c46386b11255 0x46c038851f01d2) (w 0x2dcc1f685ef0f12 0x1a5c34d86010c56 0xfbc5d98b310d0e 0x27f434684e90212))) (q (q (w 0x8ac00c81af0a1e 0x1f42008c0110586 0x2aac52440718eda 0xf1415280130812) (w 0xa8c115801900e2 0x125c00886210a46 0x1722038c54d0a9e 0xf1460f82450c8a)) (q (w 0x6be31088310812 0x19440d7828f02c9 0xa8c29180710d32 0x8ac00c854d0a9e) (w 0x104a038c0110c42 0x345c1ad86ad06ba 0x6ac00c8a810a32 0x6ac59882418c42))))) (q (q (q (q (w 0x17340fb81c4851f 0x19140b083690b92 0x161c1bb824b0b52 0xa3c09c83c5183e) (w 0x1c40d58af7198a 0x1c600886210456 0x6ac0b083c51699 0x15144fe89b718c6)) (q (w 0x4600880710a1e 0x1a1a038c7870c6d 0x2c0a09cc61f06c6 0x12407e41f7801a) (w 0x33745bf880a81fb 0x13a42758b6d04ee 0x2df457c428f8a32 0x192a152c8e31936))) (q (q (w 0x864325423d847a 0x108c11e42198b96 0x8f65d983b10b96 0x3342161cbaf09d5) (w 0x13ac2008115151a 0x40a17ecc6309d2 0xefc2c78395048a 0x30a424341038756)) (q (w 0x17c1d7830588fe 0x108e1df839486bb 0x1592240c5af1879 0x200220ac4150822) (w 0x30ba256c3a713b6 0xcb46a88679050a 0x202c38484c109de 0x29a41b180111aba)))) (q (q (q (w 0xa0c3c2432d8032 0x12dc08186ac896f 0x6453483630022 0x29a4196862d050a) (w 0xe0a081c01901d2 0x1c9c2de856b0c6a 0x1c6c50987810ed6 0xb040bd828d0e32)) (q (w 0x24ac45483ef061e 0x124c26080a719aa 0x4421e880b0d1e 0x644c689150a5e) (w 0x29a42408010865b 0x2f1c463862d0032 0xcb465287ad158a 0x174c4bd8a690206))) (q (q (w 0x2614471898d1326 0x1202081c01901d2 0x134e463832d8c5a 0x292c3d68ac5178e) (w 0x40c27985191332 0x26344c98a690022 0x64074898511c6 0x12de62a84b68207)) (q (w 0xa940e1834111f9 0x24ac454858d061e 0x1a3c04083d507c2 0x4244718011087a) (w 0x18b448a847d03f6 0x1f8221ec01914d2 0x335c35688c703c6 0xcfc56286c3178e))))))))) (q (q (q (q (q (q (q (q (w 0x329465187ad0f4e 0x29a4316843d1332 0x238c4c2897b1326 0x7ec25b89150212) (w 0x40c00883ab16a6 0x10f600c80e9131a 0x16340cc83d903b5 0x2b1413181b90afe)) (q (w 0x377c3d688c70c5a 0x26642fb8669000e 0x10f42798a810a32 0x29a40088103072e) (w 0x26344c289930ba6 0x3322081c01901d2 0x18b424083db0386 0x64534896108fe))) (q (q (w 0x2c120edc01101d2 0x6424f417182e2 0x31ea081c10304c7 0x105a1ecc5bd139e) (w 0x13a466e83db96da 0x4428c84eb0e12 0x273c4e8443d8032 0x13c427983ef1546)) (q (w 0x18ac201811d09d6 0x264c6e786e50c02 0x10f425bc0191332 0x64074898d130a) (w 0xa3c1f8443d8206 0x12dc00c801110c2 0x26344c2843d0206 0xca147c01901d2)))) (q (q (q (w 0x261414784b70a32 0x40c00c80e9131a 0xa3e65482c28067 0x17c1fe80750241) (w 0xcfc56f83d88587 0x266448a8845062a 0x2dcc074898d11c6 0x13ac1f781090e12)) (q (w 0x40c008801909d2 0xe4c43a43f18066 0x6420b443d8886 0x278c50386ac896f) (w 0x16f420183ef06d2 0x29841e586010c56 0x2dcc081835b096e 0x2f1c46387af0f02))) (q (q (w 0xcc65287ad158a 0x26344c983f10a32 0x64074898511c6 0xc3c60982a487e3) (w 0x4244958cdd1152 0x13ac34784e90102 0x11f408180110a32 0x2454471897b07e2)) (q (w 0xce00c803301d2 0x298431583890805 0x3a4019835b096e 0x4400c83f10756) (w 0x42019c2630206 0x2f22081c0330436 0x1a6c099818501ee 0x117c221857507d6))))) (q (q (q (q (w 0x40c39f800700fa 0x27f434684e90bee 0xcc28785450972 0x102424c40338022) (w 0x17c02e87fd0bfe 0x30e4314852281ef 0x40e00c81db0066 0x482099c011051e)) (q (w 0x100a0c2c07b19f6 0x76e00c811d052a 0x6140ed8bb10bdd 0x13ac09985110186) (w 0x40c01989b718c6 0x40e01981030482 0xa8c40283d71449 0x153c2a68621040a))) (q (q (w 0xcc08183ab0267 0x2e4c10241db8022 0x18844db8c171b52 0xeac01982410356) (w 0x40c0ed8011075e 0xf541f0858683b7 0xcac3dd8924840b 0x260c4ba88a31182)) (q (w 0x27c10284828437 0x2c31480110a46 0x40c04fc54d0a9e 0x163a0edc03303b6) (w 0x8161bb8da91726 0x81214ac59b1189 0x6ac31089b7182e 0x441d780330482)))) (q (q (q (w 0x612081c10303b6 0x61603d862901ee 0x6464481610355 0x1a3428789b7030a) (w 0xcc081854513fa 0xcc04e8bc88067 0x151400889fd0972 0x187c56340338206)) (q (w 0x1d6a04ec0110066 0xe4c04e410384d2 0x121c09a84ef081a 0x1534008830506ba) (w 0x1f3c0df8076813b 0x8d442741358846 0xbcc080418590a6 0x138c09a41bf85d2))) (q (q (w 0x30e40088033013a 0x10c179409d8032 0x7ca080c101184e 0x3a448a89990322) (w 0x1a2c141827f026b 0xeac03b80330032 0x2740fd81090022 0x9420edc0330d32)) (q (w 0x7c420b8367037a 0x1dc0ed8a8104ca 0xeac00c80330c3e 0x6461c8011013a) (w 0xa0420b409d84c6 0x27604e8019037b 0x420edc1c30f9d 0x4e20f8c09d051e)))))) (q (q (q (q (q (w 0x161a09cc033013a 0x219428d8121087a 0x7c403d809d0272 0x4401985a70c3e) (w 0x61c26081be8243 0x21d40848134837f 0x4e451881210026 0x27403f861f0d32)) (q (w 0x48600c80330d16 0x4d600c809d07b5 0x24ac41082a51151 0x7ce21e84f08273) (w 0x111455f416182c2 0x48404e80330b4e 0xcc30b80110456 0x11841e083e2840b))) (q (q (w 0x2a4c1b48c408483 0xcc2d382050482 0x146c1158121013a 0x4426081f10a2e) (w 0x321411b8b8e8243 0x24544cc892b1152 0x3a4102c97b11c6 0xcc3458241867e)) (q (w 0x7c427981210032 0x2740198c410456 0x7c634c80328243 0x48601986990241) (w 0x270c08e827d03ed 0x337430f861d09e2 0x2740198019026a 0x4d600881210756)))) (q (q (q (w 0x48409a847d0101 0x4e44bd40818022 0x214419f846d01d2 0x27427581090102) (w 0x4d4019868b0032 0xd40df40818242 0x30dc54940358946 0x1a1c5de803506ce)) (q (w 0xebc1d5809d0032 0x146c09a847d0022 0x1a1a01ac1210102 0x20427980350482) (w 0x64019868b013a 0x1a640198617026a 0x91a01ac2630066 0x64019803501d2))) (q (q (w 0x1dc06084868103 0x994616812f00c6 0x1024065409d8c8e 0x18442438cd50182) (w 0x20400880330b4e 0x45c5bc40c1806a 0x6b408184168197 0x18c61681f5044e)) (q (w 0x6404e80c1151a 0x4401a842d0c22 0x1a2c04083390a9e 0x6461c86830066) (w 0x138c5868c38813b 0xcc01a809d1502 0x319403b409d8032 0x18a060ca91197e))))) (q (q (q (q (w 0xcc2168a8d19c6 0x32c09941038022 0xd406081890206 0x4404e83ab0a9e) (w 0xcc34580810672 0x2a042718b0c8103 0xcc1788081013b 0x30c6e84081806a)) (q (w 0x1da060c2790022 0x9e406083ab013e 0x4401a80330b4e 0xd4019809d0102) (w 0x2060f880191872 0x1ec03f8da90355 0xcc00885a7013b 0x322204fc0350102))) (q (q (w 0x204019861105fa 0xd44db8019013e 0x324c6868a868183 0x862061c0330c22) (w 0x2a346448461080e 0x3043088a810a36 0x4401985a7013e 0x402065c0350032)) (q (w 0x21a410284c1017e 0x1a1c19f815b06d2 0x30c065807501d2 0x6400885a70d16) (w 0x2ff4279809f0102 0x184428d8a8d16b6 0x3045408033006a 0x4460780ca8023)))) (q (q (q (w 0x146c5468b5b17fa 0x2a0401980350c22 0x1a5c01986990182 0x361c4a440118066) (w 0x2ad46118d1a8033 0xf141c9801309de 0x16dc0dc80338b1e 0x15342a7862d036a)) (q (w 0x70c0098286806b 0x125c316803302ca 0xd40da854d0a9e 0x268452740338d5a) (w 0x25844c289510ee6 0x24fc4c6899312f6 0x2062a1894e806b 0xcc27980e90069))) (q (q (w 0x8fa019c0110a5e 0x67c63640358b5e 0x1c7458c81d5146a 0x1de43bd89fb0e06) (w 0x2f1c0d182bf04be 0x27e2e988830fee 0x27a05fc481118d 0x254428384d31052)) (q (w 0x238c4b0892b130a 0x3a44c6899312f6 0xf1c00884a90a5e 0x294c05f40338066) (w 0x28c416409f8c5a 0xce24f8032817f 0x22e4060c5ad070d 0x4c457040c3946e))))))) (q (q (q (q (q (q (w 0x174c06189310b56 0x235448e862d1296 0x32e13a8ae08187 0x30a080cabb0969) (w 0x3844a689070196 0x363a065c0110066 0x243c459810388ba 0x195c4764117921a)) (q (w 0x45e08b89028243 0x3604541825f1191 0x283c3d7878919b6 0x16845d041339382) (w 0x6446e898708ba 0x336c4964019949e 0x644e081330f5e 0x250200ccb73022e))) (q (q (w 0x241445b8515174a 0x6446989391236 0x2e5200cc0c10d12 0x245a08bc90901ba) (w 0x1ebc52681338d12 0x45c436857b1382 0x2434467890f0ba6 0x1ee434488fe826b)) (q (w 0x4e669f88f5119a 0x4e41a086571a75 0x4e606e8d8d1a7e 0x23dc46680f91161) (w 0x22ec1878dc282b7 0xd0432b88d712b6 0x5960988d8d02b6 0x642d581350272)))) (q (q (q (w 0x242200cc62d0a5e 0x372a09ac90d092a 0xd043d041ad892a 0x22ec478830f0ba6) (w 0x6b446b891f12b6 0x16ac2da8131026a 0x642498b37096a 0x117457240198c5a)) (q (w 0x23b447a88b1149e 0x362c15385d30cae 0x6fe1918a82835b 0x256c49981031175) (w 0x3040d68959123e 0x32d4665410384ea 0x1ebc5678d8d18ce 0x2dcc2b1857b1382))) (q (q (w 0xf740ee86890332 0x1bbc17281b9006a 0x9d42d5862d01c2 0x115a01ac0330022) (w 0x1a2447f8cf90a0a 0x195c47a889302f6 0x281468341ad9b16 0xd0457987270d12)) (q (w 0x256c45d88f1113a 0x2b3c0d68959123e 0x14bc0818abb006a 0x384065801904ea) (w 0xcc008854d0a9e 0xd40808b36806b 0x3842a7854d0032 0x6606580110066))))) (q (q (q (q (w 0xafc4078689131d 0x237c13a81b6806b 0x244406088c3006a 0x26044ae801101c2) (w 0xd409c88c28197 0xd6488892711be 0xcc00c80cb124d 0x34642cc88e08033)) (q (w 0x9d459740cb9252 0x30446280cb0203 0x2cba065c95f127a 0x15ea06ec95f01ba) (w 0x1c644e0868916e6 0x37446281a31622 0x32c080898311c2 0x257c49489831226))) (q (q (w 0x153c2a68019129e 0x66019801101c2 0x241a060c0c10a3d 0x22ca061c94d0186) (w 0x32e48781170b2e 0x2e7a081c62d02c9 0x4e4081411785be 0x30406180cb0b22)) (q (w 0x32c01a89808197 0x30201ac0c10186 0x30e0198019065a 0x32e6978597054d) (w 0x32c4ad85971175 0x153c01a82750186 0xcc008801901c2 0x33e44ca40358a9a)))) (q (q (q (w 0x2c4438b87ad0d12 0x24a447080dd118a 0x257c08089831226 0x38400c80c1006a) (w 0x153c2a680110066 0xce07489508033 0x2dd201ac5a9070d 0x31340c3813b017e)) (q (w 0xba05fc049099a 0x2fc5ab80370a0a 0x1a2c13e803305e6 0xde0748914805f) (w 0xd4017868b0669 0xbe00880190a9e 0x169c51981bd1ba1 0xa7a017c019005e))) (q (q (w 0xee424840359452 0xbe24f802e817f 0xba060c50519dd 0xca00cc0190d22) (w 0xeec248402f8022 0x1e0c52d80970e6e 0x261462f839f0342 0x1fdc2c885af118e)) (q (w 0xce49f8883107e 0x30e3168a251ba1 0xe7c2cb878318bd 0xcb446389850197) (w 0x4a401980c3012a 0x15942b3893f08aa 0x1dac2388773082a 0x1ec4562874d0eae)))))) (q (q (q (q (q (w 0x175428286690f5a 0x264c4bd8c811332 0x3a441f8883131a 0x1a64254852f005e) (w 0xbe00880190d1e 0x1a5401780e912c1 0x10fc49f40198032 0xbe31285af130a)) (q (w 0x22a4069816d18dd 0x290c248856b19aa 0x1d543b4845d0812 0x24fc1e2830f1426) (w 0x1cf439d8741099a 0x9d401785af11c6 0x25ec254854d0a5e 0x2454008895112c2))) (q (q (w 0x163c1dc858919f6 0xbe00c81c30c52 0x1eec02086c7013d 0x1bfc393877503aa) (w 0x68c38c8a131382 0x141c1878bbb1622 0x97c1e3827511c6 0x261401788c70b6e)) (q (w 0x105c0e18ce70b12 0x220c3fb86290a5e 0x33ec48a892b12f6 0x25444b089930032) (w 0x2e32017c01101d2 0x264c01785910c4a 0xbe356801901d2 0x76c0e181af0b11)))) (q (q (q (w 0x18a42a6802f082e 0x9d4642402f8032 0x39422a80d88067 0x15942b380970296) (w 0x1d5c3b584710922 0xcc3d687b10e9a 0x105c14e8b810772 0x25444c989990a0a)) (q (w 0x20fc441897b12c2 0x8a4297869901d2 0x1a3c254862919f6 0xbe0088019005e) (w 0x1c9a019c5ad0c49 0x58c3e48041862e 0x254c188862911de 0x22e467d89070d12))) (q (q (w 0x2474348894f0066 0x4401780190d2a 0xafc407894a813f 0x22e404f827511aa) (w 0x241c4a7891d12a6 0x1a2434a869119f6 0x6401780110066 0xbc3448cb6813f)) (q (w 0xd04020808c81bb 0x362020c8f5117e 0x124404a8657005a 0x5ec2d583b90186) (w 0xdc422884551436 0x1dcc2b28567072e 0x1b0414f833b1aae 0x1ecc3a687570ed6))))) (q (q (q (q (w 0x141450587ad0f62 0xcc31482290082 0x2b3c6c58b2f0622 0xbc3488695013e) (w 0x374297801919f6 0x22ec188809281b3 0x247c66588f112be 0x33ec06e8acf01b2)) (q (w 0xcc34486950d22 0x24e00c802f0022 0x3dc5b88d2d1569 0xf14140840917fa) (w 0x70c5c085890b56 0x18a467d854f0a9a 0x25e206cc6890d22 0x22ea020c9230082))) (q (q (w 0x247c478895f011a 0x1ecc3608041092a 0x172413d85d119b6 0x36bc2d580c30492) (w 0x3640498b37026a 0x1a543448033013e 0x33ec314802f0d22 0x30e400cc0110032)) (q (w 0x1065a083e6805f 0x131a049c689005d 0x16ac020409f8d2a 0x1ec43ae83970ed6) (w 0x1e3c5518879147e 0x1d8c68280930fb2 0xbc5b18c1f002e 0x340118039092a)))) (q (q (q (w 0x3044167800b17be 0x153c00c8d611bca 0x66008852f0a9a 0x163c017c39310c9) (w 0x6418340138026 0x24e2c982cc8083 0x2434487843f1209 0x176c1e740c3920e)) (q (w 0x23d44bb892312ea 0x29403b40d992fa 0x29603d807f092e 0x247a06cc0d91219) (w 0xf3c47d40dd8cae 0x16ac6d440f7932a 0x3840098875014a 0x64440824b00f6))) (q (q (w 0x1fc00880410c5a 0x27402d8c1e814b 0x92c009807f014a 0x10431680e11102) (w 0x10600c807b0022 0x34143b18d4b002d 0x2f7c007800d0eba 0x26bc4ba405b9ac2)) (q (w 0x2d3c49f409d9292 0x4066bd87a4814b 0x24e0498337127d 0x40e4148b87118d) (w 0x40c4c982951305 0x4d60bd88988207 0x1d3a09cc1bb0cb5 0x2b14361871d02a2)))))))) (q (q (q (q (q (q (w 0x352c52787710ef6 0x18ac09c8c13127e 0x220c41f87f7085e 0x52e495830f12f6) (w 0x200c0f3848f1999 0x1e04376876b13aa 0x290c1a187190e36 0x22a4300817b16d6)) (q (w 0x51c1b48c150d0e 0x1fdc0dd814b0806 0xc3c4bd8751107e 0x4c61b414b9256) (w 0x22a460a84030c56 0x231c1e5814b0582 0x10400c84d501f2 0x2454495801112a2))) (q (q (w 0x4c13a88e28027 0x31145994013930a 0x52e187834303d2 0x3a44b080131319) (w 0x105c0da80110952 0x1a3c345801382ae 0x28140c8866882a3 0x266400889510a0a)) (q (w 0x4c30b83da82af 0x156434340138032 0x79c217800282c7 0x184c20181e903d6) (w 0x4c48a841706d2 0x1d343618a7b16de 0x238c52287ad0f4e 0x2634441883f0fee)))) (q (q (q (w 0x1040ab87651aae 0x24ac4a889990a0a 0x12a4074896112f6 0x5440b1833f0022) (w 0x261a001c49f0032 0x2612009c9411a96 0xb5c63f83cb178e 0x9d44718d491152)) (q (w 0x105c530862b0806 0x264c62b87ad158a 0x14140da89150d32 0x25444b0898d1332) (w 0x54400180e912f6 0xe00880410032 0x101c6d58d171119 0x6ac31083650826))) (q (q (w 0x54600c80030082 0x6ac31083690825 0x128c57b8c3682af 0x58e313868f0d0e) (w 0x16220b2c1930389 0x274c68b88310c1a 0x55c20b4187880e 0x64e00180190082)) (q (w 0x61c68881630bfd 0x64c2038af51a2e 0x6400181510c42 0x23dc62388fa8007) (w 0x30c489415191f2 0xa46968c3e8187 0x64e344800282c7 0xb3c02d85ab0b15))))) (q (q (q (q (w 0x1c4623405b8016 0x252c04089310b2a 0x16a038c94d129e 0x1a44300862b04c2) (w 0x4402080190d0e 0x2994482405b8006 0x6b6489890f122e 0x1a541b58c370789)) (q (w 0x64426829900b6 0xc07081930082 0xb0c20641af8022 0x9cc10341bd8016) (w 0x21d40de88648387 0x6bc54b8c370016 0x16c34a836b0d02 0x64426829901c2))) (q (q (w 0x4400180410326 0x6f62ca87a8835f 0x6bc0e2c5ab08d1 0x16c00180410d02) (w 0x1f43da818c80b7 0x16c00c868706d2 0x6f4498418d8006 0x254c4a7894b0102)) (q (w 0xf3c009898e835f 0x2dcc07b8b730202 0x3de3d288fa8027 0x24cc4b185950159) (w 0x209c589895f12b6 0x1d945f586570fbe 0x42427883ef07da 0x6b46a78ddd0026)))) (q (q (q (w 0x51c0708019035e 0x3dc59b805b0d2a 0x64c5b9818d0c02 0x3de00880030d22) (w 0x36403880131a9d 0x13ac5c2810907de 0x6407b84f319d2 0x16c34a801101c2)) (q (w 0x64c001869116e6 0x1162009c18d0c02 0xb7c16e82250a1a 0x7cc13a815f0552) (w 0x6bc6a780190b0a 0x440c980e116e6 0xc02d86950c02 0x3de2d6899e80e3))) (q (q (w 0xe5416180630386 0x9d413f833900ea 0x4062fb811b022a 0x16442d688850785) (w 0x1434690411596e6 0x4542c58a2d0376 0x4561f6878916e6 0x133c08a82751a39)) (q (w 0x4f40b580d301b6 0xff41f6852d0dd2 0x21d427884eb07de 0x6bc6a780710202) (w 0x1a5403e80e10082 0x2cdc5b9800300b6 0x64c00c884d0c02 0x20c08040718022)))))) (q (q (q (q (w 0x1c427984eb170a 0x10400c884d0026 0x1f40c9801101c2 0xc348805b0d2a) (w 0x36e2009c18d0d02 0x274445140718cae 0xf940a88761114a 0x2b3c07d87af0f02)) (q (w 0xfb43938d8d1bba 0xe541f183ef0996 0x18042d58691077e 0xf3c3a68d0281f7) (w 0x4065678cb714fa 0x34e41e7815b11f1 0x40469f8c251a42 0x363413c860116e6))) (q (q (w 0x21d4084811b00ea 0x1a5403e80e101f6 0x21340c6801300b6 0x6400881930836) (w 0x286a07dc0030d22 0x4061c48c77077e 0x33cc57085051969 0x13cc275810901b2)) (q (w 0x213420d810101f6 0x1a5400880e10032 0x64c001869100b6 0x1a541da40138026) (w 0x1eb202dc01101c2 0x16b462740d98652 0x16c1e28c1f0b0e 0x3840d58af70082)))) (q (q (q (w 0xc00c80130c42 0x344468a405b8022 0x3ee0ab840715ea 0xa46b6860d0b91) (w 0x16c2d5858909d6 0x64c34880fb17de 0x4c0d586210d2a 0xc07080410032)) (q (w 0x151418340038022 0x343b140138006 0x24fa00cc00f0016 0x238a014c985149e) (w 0x305413a88a91486 0x2b5c02240418376 0x152c3008041118e 0x4c2018545082e))) (q (w 0x1eb438b831112a2 0x245463387af154e 0x264c2ea8011036a 0x1a344cc898d0d2e) (w 0x3a4001869b1256 0x27 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17114595547),(2,1139540462862434485),(3,129758010237125),(4,129758144192687),(5,113261375897747),(6,113261375938718),(7,113262785314974),(8,17114554581),(9,1148554260126589134),(11,1080970574069645424),(12,1053955574180593770),(13,136905171345606),(16,1603340847951945733),(17,106663500726409),(18,810733705035423890),(19,98967590576290),(20,107603548431548460242395221),(23,67103463558839744693780626),(25,136904969674921),(26,14056981987452252758084),(27,16644522042),(28,109414427410578),(31,145138219417609),(34,2031716),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,1711436585461653596),(42,37782916828106973918961705),(43,1071986469458370723),(44,106389641527147773230243913),(49,13691617436),(54,14942214005766452543494),(55,1711436585125765173),(56,72544183117894342329352247),(57,14056981969857986076708),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,8855446078258770772049),(65,113263322398919),(70,96718677764131257345040425),(71,11363577188362450542617),(72,71939757133108620098388130),(73,136352864542825),(77,837759151493054619),(78,1008922878186094661),(79,9408960987160462475328),(80,65288857276735698156839048),(82,1117002666804420677),(84,11363464596172608577555),(86,1393950400817067627923708945881330515504578564),(88,93091900048575592447320089),(92,10182836931263069331474),(93,10182981046451145187346),(94,10182981059645553156114),(95,12618469214426132832278),(96,114855037250882571191722069),(97,812161209585482556190835130426),(101,32519805381012908415419984993208384177039665659910),(102,71636677060415880300822680),(103,534854176828936405283429826696),(104,37783101282017120520429609),(107,130857454624963),(108,14056981969857918967844),(110,12885426231),(111,100065759912082),(112,136903896236219),(115,12986944724889437282336),(116,121),(117,368932730288936363325267320854),(121,860287595661549730),(123,136902486712489),(124,34156102462244348481675305),(125,631425591217675285190065709230),(126,60453080139243292447654036),(129,136355549347945),(139,136902688039065),(140,16711688379),(144,109963377303624),(149,106389641527148872473321501),(150,15121510078609214046209153087049875460),(151,1062978719441445059),(152,130857454461103),(153,1148554806660399162),(154,7379382229958327279649),(156,1148531717923332265),(160,118761551593629),(161,995399983804268701),(165,34156102300111462958751785),(166,6936804533563641110676),(169,7140101456227233525095251621126152),(170,14462675240287337824262),(171,9408897945563919999150),(172,9187437915495692705928),(176,8634076146023225876639),(177,5111761502371734968487073197613242),(178,819750801170038951),(184,18777313034753681551416683047986184196),(186,96718677547953526690521113),(187,106389051217826615440678937),(190,10625612834976808796184),(191,1947304454500553425822304321011718),(193,58337681405927365620785305),(194,10921283231934937759761),(195,8892402629446632857786),(196,1008911880453079192),(197,1008911880453062808),(200,1135043461243666541),(207,1387144422915153961),(211,10773348923201055662114),(212,8560118012049813168264),(213,140203504943294),(217,11215908654132681343016),(218,2031803),(219,128655075131479),(223,107900798851212253072007216),(224,911162256478263255050549272617),(226,1121527162589266078),(235,4612194980717128228937),(253,1053963273782206618),(255,732891938021772498227228344345),(257,129206173687978),(261,1342104578082299938),(263,14020939695025891532845),(265,102814740316309),(266,136903694557337),(267,128452353101016640017219620),(269,792354168956826382205434232892),(270,130857655943341),(272,103915929772194),(273,626468995172720309192258781365),(278,11363757335096324431908),(281,777516413555760094552778883098),(282,10920940896787183771665),(283,3121473),(284,1144027566728003710),(286,4888650045274046785104982274752687),(292,15570690219),(294,9372026982013452533958),(295,9372026984762365821119),(298,16980132023),(301,111225344855152482161369129),(311,864788446912536744),(312,594281343638898662748470952072),(332,986396083621314718),(333,8670983146620136677548),(335,12544348973408069525572),(339,12214632535),(344,864774695164502069),(345,1116998272918429749),(348,136354475868249),(350,17047715964),(359,113261375971486),(360,111225344855152482161532969),(381,121510263587013),(382,72846562340428466511110303),(384,927844339253755958),(396,16644472884),(397,911158025127196119508502192169),(401,3023205),(402,1711436584655953965),(403,15570165799),(405,864783495015989297),(407,1008922873152905302),(408,8560118013149794607240),(409,18776927656597554358921924727409786884),(412,1135012671898730676),(413,1585390220445679633),(414,5050877130522495993634588858761362),(420,96718234826095758131191840),(423,1144019870682701883),(438,1053953926456688786),(439,9372022455321329320094),(444,7464206541237527701206335371026465),(446,96717644530288698296041501),(450,113261375897727),(453,54504960150233189029299359746003116057),(461,254426609642326730393683722865885989214686525366779908),(466,250089580155203019694128889862),(467,1459212463790161989),(468,14315123802947623362626),(472,112163609419970),(473,116561655931074),(475,127556973519006),(478,841866934382196247516467134518),(482,113263121064130),(485,1116993324109987880),(486,1071984268489064642),(487,4612172442925231693850),(492,594281945629611461525507751996),(495,864793395117137981),(500,594281344819634416248291901576),(522,12986944728738331992133),(523,2031798),(526,139651802579102),(529,111064164892867),(530,1008926177526521949),(531,126038708035550863757762661),(537,13577312604388730855503),(541,1927017100693637863179502787624964),(544,8560293671679284551816),(551,4868367632043137927903439725592774),(553,106390084249006641569701961),(561,8670969634171584471212),(562,940911205944674543591455359102),(563,1080987070838218952),(564,1071984268153307294),(569,4612194980716792586276),(570,12986944727088997507152),(571,136355549610089),(572,871543943390403563851205845017),(574,8634062631925674623125),(581,12544348973408136634373),(589,14056905430107817418793),(594,106389051217826615373594649),(596,136354475966553),(598,3320792278522405650501),(600,1121516718034165913),(602,123159530635353),(611,927847088032825408),(616,4056932568687735245241479412228150),(641,118780540864369113610452996),(648,986405429537317021),(654,139103053766828),(655,131954818482281),(656,123709890928812),(658,13134568226422340067405),(660,139103053717676),(667,4612122914324849532953),(675,9372026984762365960366),(676,16107167856),(680,139653010940122),(682,139653010940079),(699,279804977834532940315026071577),(716,30528513220560428238020649),(747,446492340950471451380434478338919046512710),(750,13134563722822712729677),(751,13134563722822712467501),(755,123153825955935),(756,111225787599531549472956457),(757,13134644787616005333065),(758,1711436584656052269),(761,139104127639708),(762,14020088505352482988085),(763,138554573168874),(764,3121521),(766,14020507397294648033377),(774,102266125508775),(777,11585118262331840045098),(786,129208186953897),(806,54407270255861656078426177),(807,1144050659827318879),(814,1121524415018467525),(824,12544240884268300673097),(834,114856808354489731648561244),(853,8782808302992468426925956108288060),(855,14351864145614343290884),(856,111225344864161882050142249),(857,14499438098204019703812),(858,1541621601013594069809542570573828),(859,14794631044877875544068),(860,13134644792564009181252),(861,29319919527918514207105049),(862,106389051217826615440973849),(863,106691873031597623897301040),(864,3547457),(865,3383611),(868,732894659248564768110910160904),(869,14499483139698522718212),(870,14610163604140780027908),(871,14794640053176776130566),(872,14942204997467551956996),(873,3121467),(874,14351918195407746891782),(875,107598382910851808959569961),(876,9372026982012914884704),(877,3383643),(878,3416379),(880,3252501),(885,240188780772717486579781115929),(886,3514649),(887,1121515067961417897),(889,3416411),(892,1058468521871622306),(894,3449129),(895,3481897),(898,3186987),(899,4612194980716792586308),(902,34155881083317010591031369),(904,14020088508102268952667),(907,3449141),(910,3547445),(911,89464679944441726964629529),(912,981891382267494490),(913,873800593164091450),(914,873790697559441448),(918,123157517164640),(919,8043757814362546061384),(920,106663500726372),(924,12064521930267762491398),(928,3481929),(929,3514697),(930,3187019),(931,927837191354384408),(933,1878051628054650948),(934,3449173),(938,3383639),(939,3449175),(942,927851486079336520),(943,1144037464882528345),(944,96718677692073663307112473),(949,3514721),(953,106389641527148872808980553),(955,106389641527148872808964169),(958,3383659),(959,3416427),(960,3481963),(961,2048711556803578913924463196241926),(966,3023201),(970,626468994619286449688080244892),(972,1144046261780742239),(975,17047683198),(977,873798394140835894),(980,37783101322573159686963280),(981,954869784503271508),(987,8043618154394042474554),(989,96717644530287597978984473),(990,1058466322244468931),(991,1144030867007455321),(993,11585118262331840045082),(995,136903694819512),(996,96718234826097957422948393),(997,15973810215),(998,554662426678488025538321612936),(1000,127557174870174),(1001,250093207781356216607876390937),(1002,11363649248705603084329),(1005,9372026982009962094644),(1006,4612172440176251281428),(1010,136903493492920),(1012,732894659248564768110910160932),(1013,30226023524740091458338844),(1014,96717644530287048760139807),(1015,579387977797812130688010534940),(1016,76170591758970140204040388),(1020,9187311813598091051032),(1022,9298240007917838893258),(1025,84628386424216047893815318),(1029,1139531116543770772),(1031,37783101282013821784203305),(1033,114856808138313647308636219),(1035,76171182144862936817508547),(1036,8781708644858772160675),(1038,131957099831405),(1040,9150449850652828827709),(1050,9371954918369550155922),(1051,4612100385330925314068),(1052,113261375897655),(1054,38387564218865826631688265),(1056,102266796236858),(1060,107603769945603031427776580),(1062,9298167941526634266821),(1068,37782916742515490650759193),(1070,1080966173539803194),(1080,981897980142665818),(1085,17047142526),(1086,37782916774056083151298585),(1088,140202632265903),(1092,119860459299015),(1231,127556637876393),(1233,1071986469458452675),(1234,3121509),(1235,196271215050844),(1236,14462598659850004201478),(1237,1582191371073917402547305542893572),(1238,120410416382147),(1240,1711436585125814325),(1241,14020088508101866037301),(1244,986405430141468826),(1245,309519166034519324153791078441),(1246,1582216129875072045039775274549252),(1248,3481957),(1250,1387190602604912676),(1251,1044943977416294562),(1253,67103463590368790980288686),(1256,13356005719799457685578),(1257,132506923385002),(1258,13355951676603929239594),(1259,1071985917487964323),(1260,1144042956669296749),(1261,2711877),(1262,8634085152667758051421),(1263,13134550210373489336356),(1264,11363757331797856657444),(1266,2695465),(1267,169328549208069),(1268,1144024264971460649),(1270,1711436584387829820),(1272,136903694655657),(1274,1535758262815981588),(1275,2924885),(1276,3726625148993387438105),(1280,1076474123549687954),(1281,92366560895049),(1282,3416445),(1283,7121298996997744017558),(1284,106389051217826614904102937),(1285,1711436584052072507),(1286,1139541563380416668),(1287,3416421),(1288,107599010113662765448470569),(1289,3416373),(1290,2629941),(1291,3121461),(1292,18777313062001057649614182724296679449),(1293,9187415407944057520296),(1294,93393098616422109410435094),(1295,1121515617716535382),(1296,14020088499305101877301),(1297,2924841),(1299,130857454461097),(1301,169882935853116),(1302,1121523865061089461),(1303,103065095523208642578538569),(1304,1148548761762848943),(1306,32644834507272614469509145),(1307,32644723700696387932299305),(1308,57491281268285738268900803298793144324),(1309,5152286700545276938076911628435548),(1310,267426484283631322373177286724),(1311,37783101309053563638030404),(1312,4612194982366664163396),(1313,11363577191111565156377),(1314,1711436584052072501),(1315,1715922041469313044),(1317,1711436585059000412),(1319,13134590746069744394313),(1320,106389051217826615239647257),(1321,13134568226422339837993),(1323,118761550553109),(1324,1445724207110955067),(1325,14315015698961427202052),(1326,34156213169750180115161129),(1327,66499000662539930453655698),(1329,628949711471168441463070195895),(1330,37783101282031965873807433),(1331,326708294928329163740212770198325796806715),(1333,96718677547956825762406441),(1334,11363487116369768685587),(1336,7969952806079764340889),(1337,3121505),(1338,37782510954696409776357408),(1339,1711436585059000380),(1340,117107921231941),(1343,13134568226422340034633),(1344,121510733455532),(1345,111225344855152483302449200),(1346,111225344864161882050404425),(1348,309514329740872988888255602720),(1349,15973531811),(1351,12544240887017348177993),(1354,132507124555945),(1356,4612194985665601437738),(1357,1711436584052023349),(1358,990910679572709445),(1359,145655974592827369775372087065332959723524),(1360,4612100382582213353492),(1361,1711436585461702748),(1362,954873082366689369),(1363,3481969),(1366,12544222869869724082244),(1367,14020088508100859404347),(1368,562164749229097569010686127702842412154884),(1370,990912328102264988),(1371,127556772184230),(1372,3449161),(1373,136902688022681),(1374,9371950397727291424942),(1376,3449113),(1377,923343489412317364),(1378,3449189),(1379,132507124703430),(1380,131957302050973),(1382,12482723895),(1383,12483739706),(1384,17047142454),(1385,17046683703),(1386,2080950),(1387,111225344864161881848815657),(1388,37783101322573159686864956),(1390,37783101322570960462118960),(1393,1711436585126076507),(1395,1387190602873372725),(1396,14227767351),(1397,927840490963058740),(1398,41875225622210118322929122830229217374),(1399,11363757330148387692569),(1400,1711436584387518493),(1401,96718234970215894479085593),(1403,8670969634170376544442),(1404,96717644530288698296016921),(1405,309514329630070912962005499929),(1406,140202632208559),(1407,39881586512052321653130922690618368094),(1408,9371954915616207380573),(1410,2292152470062705267505270049783812),(1412,96718677547955176495046704),(1413,9150593986731625611357),(1415,139653010899039),(1416,11363649248705535975465),(1418,1008926177526276180),(1419,981883681323606068),(1421,1040484),(1422,2080868),(1423,17047388244),(1424,12080635956),(1425,123159932862559),(1426,38386973823956482364186649),(1427,99139296414993015154343943),(1428,10219838514597906743300),(1429,970574310756137020334836678662),(1430,911158025053409143213663985705),(1433,96718234826099056934559785),(1435,123159531028569),(1436,30528956023495086865776713),(1438,96718234970215894344867865),(1439,106389051217826065685258313),(1442,9408884418820575666329),(1443,106389641527148872808865817),(1444,37783101282031964866912297),(1445,1121513418693992617),(1448,132506923630790),(1450,812120101089506725772176728089),(1452,136903694680233),(1454,29319587364915352776908825),(1455,1144046262451822692),(1456,131957099847791),(1457,9408961006404063576222),(1458,1657386792662138897),(1459,139650997346430),(1460,9371810782839703584831),(1462,1148548761762881719),(1465,138554573144173),(1467,792319407653467451461401509913),(1469,792320013149539043741066928153),(1471,98966449619093),(1473,1139531116745236628),(1474,120960977551519),(1477,12765583799854018551837),(1479,96717644530288698228908057),(1480,96718751479049958145302553),(1483,32154429971678521008880133346533593942607945318404),(1484,2157826314143824837549357088167646152077864753058023522308),(1485,96718751551107552183230505),(1486,106665514295360),(1487,136902688047257),(1489,309514329740868485289634914357),(1492,554634920701109858978455003177),(1493,2892097),(1497,13624737989),(1498,96717644530288697490612249),(1499,194072191795292),(1501,1116998264529788969),(1503,140203772854423),(1505,1896074823731028004),(1506,13624737991),(1507,13134590746069744132137),(1509,96718234826099057001693231),(1510,1715923141249425482),(1511,1116961435118608493),(1512,111225787599531549473415248),(1513,111225787599528250737033264),(1514,12101964889459450740753),(1515,1134975281523138629),(1516,132506923630758),(1517,1121496923871936648),(1518,12214853732),(1519,1008919577906888800),(1520,864790092891062333),(1521,1878069771338784859),(1522,15532644956004581548073),(1523,1441187619047669777),(1524,12544200349122673680409),(1525,1585320401323098129),(1526,12544222869319833788441),(1528,1008928924963709084),(1529,120960977592474),(1530,8670902070829513031842),(1532,1445724206037213237),(1533,1121515067961442473),(1534,1071985918628880557),(1535,14020088499304699224117),(1536,1711436583985127484),(1537,176480005750844),(1538,37782916652445147639250992),(1539,309519166034519324153791029289),(1540,1062978719441445071),(1541,12483567771),(1542,940911205944674543591858061438),(1544,113261375897686),(1546,9408663729243554046105),(1548,15532667476201741656105),(1549,106390158035981836896362576),(1550,9408897934567461470370),(1551,140203504746662),(1554,16107618416),(1557,130305551278274),(1559,851279295821291666),(1560,106389051217824416216391709),(1561,58033051441885882312204330),(1562,1071984268153381010),(1565,127556839301286),(1571,13355951676603929239626),(1572,864790642646556726),(1573,990910679572979865),(1575,100067236446375),(1576,4612167960768899620909),(1577,1878069771674411100),(1579,14020088508102268952661),(1580,14056711752231344865312),(1581,1008916276217372744),(1582,11363757335096391540756),(1583,13134644789265474297892),(1584,106389051217826615440695321),(1585,1058467972988494019),(1587,1711436585125814331),(1588,93090424327065744601022489),(1589,1121523865061089433),(1592,1121528812662096025),(1593,96718677547956825762471968),(1594,878300893853974677),(1595,110514006319273),(1597,1711499815500619836),(1598,7010591510957521100953),(1599,9408668240539762811033),(1603,2081016),(1604,136353267695774),(1605,76776087785529172307804286),(1606,1715930838636208196),(1608,2080955),(1611,11584848046354197815322),(1612,9372026982006338330733),(1613,94909827262544455701856282),(1614,9372026982010902036626),(1616,70730351792736861527957666),(1619,837768498012176421),(1621,11584848044704527540250),(1622,1053955576194228371),(1624,71032546349635577232965806),(1625,8855491097757337100342),(1626,138550679928919),(1627,16912924796),(1628,8080606256072827879579),(1629,9297969753449839763493),(1632,8633941019887630368831),(1633,5152356028814992302041032736047228),(1634,999919527222878402),(1639,15704514666),(1642,990912328102264981),(1643,11585118260682169860122),(1644,7084387493899240202298),(1645,14020390286112150356027),(1648,14020088508101865988149),(1650,1121513418693976233),(1653,111225787599531549674766384),(1654,114856808354493030586097756),(1655,14020390289414376366172),(1656,9298240000219713241181),(1658,11843264594621984317481),(1662,14020088508102268690485),(1663,9372081028500267327595),(1673,14020606465495427686492),(1674,9298240006267497734348),(1677,9335133493865227976861),(1680,623994323982949552891488075886),(1681,1076488967493869762),(1682,11275329576),(1683,9371846778645937561669),(1684,1121520016971964612),(1686,1135039063399309484),(1688,139650460467258),(1689,628941247625155879530505896036),(1691,70729244807920410675757142),(1693,554661217752677431302473564222),(1694,628949710548705114994840371326),(1695,136902687924377),(1698,810731500172943415),(1699,1121523865665069209),(1701,34156213169750182262906953),(1702,5152286700545276965115005691428990),(1705,37222684228238815373147063826568978491),(1706,106389051217826615440973855),(1708,1441187618913452049),(1709,122608969900226),(1710,1139531116745236676),(1713,139650191573079),(1715,762647838073574119013219794997),(1716,115153763410032676957593625),(1717,115154353719354934325583945),(1719,1071985918628880554),(1721,311299575980064445014509315929850713220237959570178052),(1722,792319408243907378657047683097),(1723,115153763279410692893253657),(1724,42206396687356349278079764326877954101),(1726,810740296265965623),(1729,1121515067961434281),(1732,14020390255874372501568),(1733,105565330792512),(1734,12886392896),(1737,15570952358),(1738,15570952395),(1739,8191345281054807711931),(1740,594281949282526205865230188608),(1741,1044945627556266152),(1742,628911625289750655913362366505),(1743,76774611865835098239860862),(1746,127556369268882),(1748,127557174812830),(1750,136902688120985),(1752,1085498367852109997),(1753,17047036071),(1754,842268799105556642),(1755,72542928631195542101860405),(1758,1144046260170244201),(1759,15571083471),(1760,2080931),(1764,1071985917353828522),(1765,123157516910679),(1766,115154353768900026979328041),(1769,125732454690528032258007081),(1774,15033876576),(1775,4612194980716792545321),(1779,6198790591647723200536),(1780,3894638629537421891186809117278261),(1781,594281343638898667696608845960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17542ee80cb0af1 0xa609c80288083 0x7a40a4812302fd 0xdfc16582f905ee) (w 0xa4463825f06f6 0x1ecc56286c30d82 0xc4463387ad0f4e 0xcfc20b8361122a)) (q (w 0x15142ad862b0d0e 0x10bc4a88883107e 0x4434d892b0026 0x266434b89930baa) (w 0x3a44c680030d1a 0x4e2f189248023 0xa60d5836702ad 0x32e202dc6291461))) (q (q (w 0x275c14d84f117fa 0x101c31380030a8a 0x151401484168203 0x3ea014c0030022) (w 0x1a1c03e836b0d2e 0x1a342a2807f0d36 0xa408080030c4e 0x1a4c00140118022)) (q (w 0x2944a840038022 0x255469389888023 0xdcc1448cee8053 0x97c5fc837a814b) (w 0x10842e740fb863e 0x4060cb88190b92 0x24bc4568a1d1acd 0x2b2437c85568213)))) (q (q (q (w 0xe4455a8b8509d2 0x1a7433c8b6704fe 0x4244aa85191016 0x156c497830f1ac6) (w 0x297a08ac8e71232 0x12fc5d98281170a 0x146408a8b831016 0x2464187810912aa)) (q (w 0x3ac4978d6311ce 0x22b4160817b0942 0x239c48c892f061e 0x232a075c6a112ca) (w 0xcfc12f82a90376 0x5ec4cb8b5d0706 0x1a746a6892f0582 0x25546b38a130e4e))) (q (q (w 0x24bc18788ad0ab6 0x34c47389190d42 0xb7443d40d381d6 0x41a084cb5901d7) (w 0x32417384c314e2 0x6e413381de8193 0x154c0018556822b 0x77413580268237)) (q (w 0x59c08d412383be 0x5466ca840c8273 0x25c44be84f512a5 0x13ec0bb4157884a) (w 0x1c5c521895482b7 0x165c2f18bc282bf 0x1bfc0ff41778346 0x5fe2d1825f0e32))))) (q (q (q (q (w 0xfa0c6c3c70f7d 0x19e4362830d011e 0x267423784f30a06 0x222c3ff85d10bc6) (w 0x24042bc87170e9a 0x68c0d288cb17b6 0x277c01d8ac50332 0x255455c845d07a6)) (q (w 0x1ae44ce403b958a 0x36f401d897f0d3e 0xa44c48ac5132e 0x24ba01dc18d078e) (w 0x1a8c01d403f8d4e 0x141434e899c8327 0xec0c9897f08de 0x25541e38029031a))) (q (q (w 0x1dca01dc79f0e9a 0xc44337418d94e6 0x256435e891e8327 0xd3449041ad913a) (w 0x2f5c4a041af91e6 0x6f64ec899c8373 0x70e5b4834f19b1 0x25fa0eac6551231)) (q (w 0x195c4ab41db8caa 0x195c4ac41dd91e6 0x7c6329895883bf 0x20d427441f392fe) (w 0x13e44ab41f586da 0x26720fbc95912c6 0x9d456a41ff9602 0xf32103c691040b)))) (q (q (q (w 0x11ba10cc0d71b2a 0x195c44942258052 0x8ae525896a8453 0x1b5a11fc69115a9) (w 0x23ca120c669134a 0x14e429889010006 0x21bc001888a848f 0x94652c8b088497)) (q (w 0x251c4b381d712e1 0x96e2ec825a84c3 0x26720dcc1b908dd 0x1aa2131c9550a0a) (w 0x2832132c6650b66 0x8e202ec05d03f2 0x30445b182678ca6 0x9ce2d28b5084d3))) (q (q (w 0x2ce4390800304cd 0x5c398845d1822 0x34005800f04d2 0x8c13a8158850f) (w 0xa3e007800d0016 0x131c18080f90e45 0x307c34a88390032 0x1cc41348017059e)) (q (w 0x2c01c828f15d6 0x1d1c20e800d001e 0x3c00582870f56 0x15dc04f4019801a) (w 0x8e400188710a62 0x1cc46088019070a 0x2c0078269002e 0x16b46d24017801a)))))) (q (q (q (q (q (w 0x2c00780170e4a 0x9d45754017801a 0x14c432b86bb0f46 0x13d426587471822) (w 0x5c3ae84bf0f56 0x21c4006800f0016 0xfa404f841d0006 0x5c3ae841d0b56)) (q (w 0x2c01c80230ab6 0x2e134800d001e 0x99c005869317bd 0x36644800b9822) (w 0x3e49c85d31275 0x5e0bd84b30ad9 0x227200cc5e315c5 0x194c48f40238452))) (q (q (w 0x324204fc92f0073 0x15c42ab42298d12 0x1e9a133c4e9170a 0x18342e742698db6) (w 0x24bc0018920850f 0x335410984ee851f 0x30242148d148427 0x2ecc2748b850236)) (q (w 0x5ec27c8a88852b 0x25e44ca84a10a62 0x25b44af88e1114e 0x261c2cb88c88537) (w 0x25a42cb88bc853b 0x228c2cb888e8547 0xb0e1408c34854b 0xb362c88a270a3e)))) (q (q (q (w 0x22ec52282371ae9 0x258c0fb889d11ae 0x25144fc895a859f 0xb5e44e88bb1266) (w 0xba630d86190019 0xbc60dd85a917b1 0x161a179c6691339 0x1dc00642f78b86)) (q (w 0x76203ac07500f2 0x327203bc5a904da 0x2fd203cc27904f6 0x9320ecc00d076e) (w 0x6e217cc5871402 0x222417b41b98e9a 0xa1c60f42f78842 0x194c44e42878c42))) (q (q (w 0xc166df87d08603 0xc1e27c8bcd15c5 0x159218bc45d002d 0x1aec44f43298f1a) (w 0xcb646c892112ce 0xcd646b86bb1139 0x2b5219bc41f1111 0x2a3c4c1434f8d12)) (q (w 0x9844b4435b927a 0xd7613a887a84c3 0x13d44b98c9101a5 0x1a7c4bf835d1476) (w 0xd861b9846b173e 0xd841b3c6a1125d 0x34a1b0c69f161e 0x25fc1b08c91173e))))) (q (q (q (q (w 0x3ac235835d0d3e 0xd865a58ad481a7 0x25ca069c0d312aa 0xd74473436b89ea) (w 0xdde18d892e86e3 0x73e12f8597039d 0x173a1bfc31f18d1 0x108420543858886)) (q (w 0x250a1c3c5c90b9e 0xe7436543898076 0x2f34334439d8d66 0x3c404b80bc873f) (w 0x29cc02c409781de 0x25cc0ff8ae3017b 0x24ba1d7c99d12fe 0xb24160899b0d4a))) (q (q (w 0x29dc11b83828593 0xbc4198899104a6 0x25fc18f817b1312 0x1a943518047125e) (w 0x1a745a582dd133a 0x8de2d982c901c6 0x60a164c015156d 0xd5c03b80470442)) (q (w 0x16a413682d50246 0xb6c63e40778376 0x1a743518d3c8307 0x60c4568c87046e) (w 0x16a40dd858905d2 0x130c01d422191ce 0x336c19887ad008e 0x19944ce81bd0c86)))) (q (q (q (w 0x250c178869d05ba 0x8841af891911ce 0x162c1df801500ee 0x16a40dd858905d2) (w 0x1de5b38275190e 0x88622481670019 0x1d2136c2ef18e1 0x135c2b542d5850a)) (q (w 0xc6a16dc31702f6 0x9ec03a431b8b46 0x4d448d427984f2 0x14e400188e6826b) (w 0x15921afc8d7162e 0xc5a0b8c56702e2 0x297459043b58d7e 0x3f607e84ce8777))) (q (q (w 0x22cc4478b251171 0x239a1e1c8b5115e 0x1f4c44e43cd9af2 0xf341e1865311ae) (w 0x235a0f9c1f3163e 0xb7c56a43c38cae 0xb5e16b88d6879b 0x28545c843d58ca6)) (q (w 0x12cc48643d79622 0xfd454f43db912a 0x2474060892287c3 0x2fb446740c1925a) (w 0xf8e4858907112a 0xac66a282b111a1 0x321b5c36b12a9 0x25021f2c6270c52))))))) (q (q (q (q (q (q (w 0x24b4455897d062e 0x2ccc44743e7932a 0xb2c45743eb971e 0xb0445a43ed91a2) (w 0x22421f6c3ed058a 0xfb61f688971bce 0x9021f8c6551161 0x5dc3d642418bc6)) (q (w 0x1a440ed44039366 0xe8c12041db92f2 0x100c47b42418b46 0x174c0df8bc6880f) (w 0x84a0dfc5a304be 0xc40582f90726 0x2e14182421380ea 0x84c1c7836d1b2e))) (q (q (w 0x197c141828500ea 0x84e28c869d0986 0x250c1d5828300e9 0x262410a88cb037e) (w 0x2e0c0fd811f16fe 0x239c4bf821308fe 0x1a7c13b85190006 0x180c52e8bdc8427)) (q (w 0xeec46e42f987e2 0xc142d682f9115e 0x32840fa838f04fa 0x84c30180030506) (w 0x47434f8277023e 0x47e28c847f03f6 0x46c2a384490b0d 0x4745d984e90aaa)))) (q (q (q (w 0x146434e800303f6 0x47c25f865f0d3e 0x946178d1a823b 0x4744058285004b) (w 0x146434e811f0986 0x15244cb411d84ee 0x1a74001811d023f 0x7d66678990823b)) (q (w 0x47608e81fb8006 0x1a8408e8003013d 0x46c32f8dbe823b 0x2ecc274869f170a) (w 0x47423e8b83097e 0x2fcc65642138a32 0x2dfc0128ac3050b 0x1a7414b851919aa))) (q (q (w 0x130c08e880b0d42 0x81214bc2131aba 0xa1401242f98006 0x130c34e82f916fe) (w 0xa5c33c84211aba 0x474109880b19aa 0x1ec1db40258a32 0x476223862f1a46)) (q (w 0x35e08e80d702a1 0x9400183d51b3d 0x2b2433080cd023b 0x35c2d585ad0bf6) (w 0x1a7401280030842 0x141fe8078819b 0x16b42d58003023a 0x2b0a08ec0cd0d3a))))) (q (q (q (q (w 0x47406b83fd00f2 0x324406686790d42 0x13a2066c69d0006 0x33455a411d88ce) (w 0x13ba0a8c0031922 0x5445648679026e 0x19e2066c69d019a 0x2b5209bc4211586)) (q (w 0xb745ac41518006 0xa1632989088427 0xc14bc3cd173d 0x13ac60580a0860b) (w 0x26b432f80cf0272 0xb7c0018c910cba 0x9fc1408075019a 0x35a050c151004a))) (q (q (w 0x99a067c69d026e 0x199406784e91b7e 0xc64880a10d42 0x9d40a880cd05be) (w 0xe4c13340a182a2 0x2d6403a80f71b26 0x12414085ad0376 0x54416f827f0142)) (q (w 0x1a7c0668003060a 0x293c4fb86708143 0x26444cb89431312 0x20f44af40cd92aa) (w 0x2c74329893312b2 0x2c7c6678b37019a 0x940018b37019a 0x144c18284f30d3a)))) (q (q (q (w 0xfb40f940cd8142 0x946488d3309e6 0x28428980cd0006 0x299c48940cf8d42) (w 0x366209bc929132e 0xd1c3018b9d18ee 0x34ea0e1c1c31982 0x324409b81c30ca6)) (q (w 0x334001869d004a 0x33c35080a10a26 0x70e0018c91050a 0x239c01484931431) (w 0x25fc45680d31286 0x4dc0848955125e 0x70c34e80031922 0x144c2798025019e))) (q (q (w 0xbe435080cd0142 0xc1fe80d6804b 0x6a403a84e90143 0x15c42628573008e) (w 0xb944f885ad040e 0x1e61038078819b 0x944268423099d 0x9ec03c80cd13e2)) (q (w 0xc03c80a10006 0x1d203cc2070b5a 0x133c1ee83bf0352 0x33403c8dbf049a) (w 0x81c4f882e504f6 0x1d203cc5ad0006 0x162a050c0031b82 0x84c56a40cd9b66)))))) (q (q (q (q (q (w 0x3341df84cf019f 0x33600180a10b5a 0x289c03e807b0c5d 0x16b40018c91067a) (w 0x28400a80cd15aa 0xa0456a40a18006 0x34f2050c0a10006 0x3360018109098a)) (q (w 0x256448f853711ad 0x330c1808b1f0ca6 0x2840018c910d46 0x3360128079019a) (w 0xb24013c21f004d 0xb740dd8bdb0662 0xc066804715aa 0xcc203cc0790b5a))) (q (q (w 0x1e2013cbdb004e 0x2b5203cc0a10d4a 0x1ec03e862f144e 0x162c0178ab680fb) (w 0x155c2d681bb0502 0x2b540dd807d1b26 0x1a9c2d680031922 0xbe03c8dad0d4a)) (q (w 0xc0a88d470d51 0xbc03c85ad004a 0x267c55e816080fb 0x16b400181bb0306) (w 0x1f430d82e915aa 0xbc03c80031922 0xbc5138150805f 0x130c10a402f8b5a)))) (q (q (q (w 0x1f600180ce80f3 0x24bc47381bd1361 0x23d412388f08143 0x233416088ea819b) (w 0x54206bc2b11126 0xb7401341378376 0xb240a880278b5a 0x12fc02385ad026e)) (q (w 0x1f6017807900fa 0x1f2091c2c90245 0x2ad209bc003040a 0x16f413b84f307de) (w 0x1dfc50285db1496 0x6a606387cc82c3 0x14410585351715 0x1ccc39a87050daa))) (q (q (w 0xe8c2ce8a3c8387 0x285c3ea41f389ea 0x36a210fc31f148a 0x1cc522416982d2) (w 0x91e515828a80e7 0x3092126c1a300e5 0x2312133c8e104ea 0x1eb438b8b11042a)) (q (w 0x13e44898267148a 0x1a54494869312f2 0xc4b68689132a 0x1d341ad42679306) (w 0x130c4a78a0b0f5a 0x24a448982670996 0x1a4c4bc84f90d2a 0xc4b68689132a))))) (q (q (q (q (w 0x99c13e8c2484cf 0xad41264267823e 0x205c61585c6849b 0x1240ac427b9766) (w 0xac6001896c82b3 0xb26062851b0905 0x1e6210ec21d050d 0xa1e2ad85310562)) (q (w 0xac6006862308d1 0x241216ac28305a9 0xb1442c42e987b6 0x255445688cb11ce) (w 0x9fc03a42f99232 0x98c4bf42818502 0x25145238ae284c7 0x2bea180c96312ae))) (q (q (w 0x130c07f43058682 0x28c06f40ff818a 0x22fc60389228147 0xa6e14d892881bf) (w 0xcf654286b11235 0x25f4496817b1155 0xdb62fc8a8286b7 0xede4588b2d11d9)) (q (w 0x23cc49080d90be9 0x2b8a06cc8d912e2 0xd6496891f006a 0x12ec1ddc3af12c9) (w 0x99c45343cd932e 0x15ac27c835a87ab 0xf6e298845d00b2 0x258a1eec2670535)))) (q (q (q (w 0xfc64b8897d0a62 0x1fc03d811b00b5 0xff627a8d5480b7 0x1d2205c2cb0fd1) (w 0x31dc1404075812a 0x103631085c6812b 0xdfa209c0030211 0x188410e437f8582)) (q (w 0x3ee15f80fa843b 0x61a11ec6150479 0x540ec41878c1e 0x7662dc83d8802b) (w 0x26521ecc49d1ae5 0x184a20dc97d08ba 0xe7220ec06f0da6 0xe762bd8579033a))) (q (q (w 0x2422210c53f18c1 0x217433444238a72 0x88c200811c8853 0x1a2401b4005800a) (w 0x159c2988908806f 0x1e408ec89502f6 0x1d3427c8a8f120e 0x3a448a87b10ed6)) (q (w 0xbc442042238f5a 0x1f6001807d1232 0x2a3c174826d120d 0x1f448584f90446) (w 0x3a448a874d0ab6 0x5a03ec9050f5a 0x246444a80030f6e 0x23a4061865500f2)))))))) (q (q (q (q (q (q (q (w 0x18042c38a270772 0x244c22e859515b2 0xc7c2ad85ad00fa 0x24543d8876b1572) (w 0x245c4d887ad01d2 0x199200bc905119e 0x132c08e40c38986 0xb74132411d8926)) (q (w 0x996653837e8447 0xc142c2851231 0x1006329891885d3 0x2e1408d442d8d26) (w 0xa0463184091b7e 0x10f62d182d0885f 0xc48584f90265 0x31d2099c285121a))) (q (q (w 0xe44243847f0986 0x10b4099443f956a 0x9d456741339212 0xc8429286ca885b) (w 0x10d41a483831352 0x10d655d81588693 0x934487444580f2 0xdc0ea44478266)) (q (w 0x10b44678447122e 0x240c47480791166 0xdc34a81d4806f 0x100c48b403791d2) (w 0x754344840083ab 0x244c48488b31206 0x10a20eac8cf121e 0x243448b8423031a)))) (q (q (q (w 0x1a5435386a11232 0x2424489890503aa 0xdc16f8c710fca 0xde216813300f2) (w 0xa120c6c49b0cd1 0x1a2414241d58d2a 0x245c1ef828a8847 0x240c160871d0846)) (q (w 0x233c01b889503aa 0x29448b4037885a 0x240c21688cf0266 0xdc3d9842303aa) (w 0x217201bc42d194e 0x245c487801700fa 0x5c5a58ace802f 0x240c099890d014a))) (q (q (w 0x108c48b8037119e 0x34c200bc1d5085a 0x5c25d86930426 0x14dc4674017806e) (w 0x245c00b8907040e 0x240a01bc90d0d3a 0x225403ec0370d4a 0x81c67740a58d46)) (q (w 0x1a9434e89170266 0xe8c14f874d0f5a 0x1a7448b8017120e 0x1324484890f121a) (w 0x1f2052c905014a 0x2942658895098a 0x240c351803680fb 0x31ac47440378d4a))))) (q (q (q (q (w 0x22ca052c07d0b4a 0x245c099824d042a 0x243c481807d0d3a 0x1a9401b8895014a) (w 0xdc10388ce806f 0x9d40238026806f 0x16b404a8d4704fe 0x245c0eb890e80fb)) (q (w 0x5c483890d0d12 0x1a4c48280371226 0x298a052c9090802 0x2d44fa41d58b56) (w 0xb744678ca707c6 0x225426a82ab05a6 0x2b3447480a5022e 0x233a10ac017120e))) (q (q (w 0x360c516890304ca 0x16ac48384c50d4e 0x23a40528117112a 0x19a43d68717159a) (w 0x245c099803710ba 0x240a00bc0170846 0x85434a8665023a 0x242c00b890d050a)) (q (w 0x19a43d8876b05d2 0x4cc211891710ba 0x5e05285ab006e 0x64201bc52f18c5) (w 0xd5c00640a581d2 0xc4ce411d86aa 0x25742ed895a842b 0x99632981bc849b)))) (q (q (q (w 0xa162f085db0fd5 0x207434886670149 0x112422184e8814b 0x9340528264853f) (w 0x1c69440a58cce 0x99662c866c849b 0x22dc48d805511a5 0x1543fc42e99272)) (q (w 0x38c17782e71162 0xd562d68a2680ab 0x194c3d68c191175 0x2c6c59085e300de) (w 0x152400b867b057a 0xf8e32b88ba86af 0xc2a200c5e318cd 0x100c465413f827e))) (q (q (w 0x240406888ca8617 0x265c4ce892f1312 0x2624185899681a3 0x239c185c99d125e) (w 0x924137864a8847 0x9be2d78a268493 0xa3e2988539051d 0x18fc10882310d69)) (q (w 0xc08f44298c6e 0x110e30785c8885b 0x47a223c9db07f5 0x115e3b38533168e) (w 0x262c4ca89a718bd 0x9d43ed445996e6 0x267423981a308bf 0x16ac4a188cb004a)))))) (q (q (q (q (q (w 0x4dc2798003132e 0x11860a8800316be 0x96c3658b2b172d 0x1de4507876b0f12) (w 0x96e284850b08ba 0x211c12d8a1108bd 0x944ce888b0ffe 0x18145af81371196)) (q (w 0xc4cb89910c0e 0x72424680ec88cf 0x1dac1e88a830ee6 0x1ec45608ab9154e) (w 0x292c23987ad0f5e 0x1174456803d08ce 0x259405384930986 0x934243847f0db2))) (q (q (w 0x17dc003859116e6 0x4dc4658025133a 0x16ac4a18b5f1322 0x5442308003132e) (w 0x1a9c185845e81db 0xeea22fc5ad049b 0x26742ea8c8b01da 0x26444cb85ab1286)) (q (w 0x3240d440ed88be 0x5a064c2e70986 0xedc13b82b504a2 0x17f43d78aa704ea) (w 0x6a612f80490192 0x6422e85f90879 0x946451889f1132 0x2c1413a834b076d)))) (q (q (q (w 0xb4457981750342 0x2b1455386c118be 0x643d687af0f66 0x207c49a87d71272) (w 0x6a412882cb076a 0x14d439c41a984be 0x225c02c8b470716 0x1ec40648ab90ed6)) (q (w 0x6422e891d0f5a 0x246c42f881b03e6 0x1240d489251242 0x17b459480968353) (w 0x1e2c3c48ac1140a 0xb2c0bd803d0966 0x25a444f845d087a 0x21bc3f18921126a))) (q (q (w 0x142c28485050192 0x1240d4842509f2 0x10ec2eb41a98512 0x15740d084fb09ee) (w 0x22ac38f83e715e6 0x2ae43b586c115da 0x1e443c980c90dfa 0x117421e89530f16)) (q (w 0x261c4a0892d03e6 0x6a43fd888712e2 0x223a0d4cb730092 0x1ec4064876b062e) (w 0x13e40eb80191172 0x22f445b88c1116a 0x6a602481a91192 0x1b8c4d4816f012d))))) (q (q (q (q (w 0x6841e486b70d96 0x317c1688175012f 0x2b145608aa70d82 0xe8c3d687af0f66) (w 0x97c6ef8a4b0742 0xb420b7c03d0596 0x2a9c62f8579012e 0x1eb43d78ac51582)) (q (w 0x4ca04bc03d0596 0x13fc04b840104ee 0x16440b784fd0a02 0x20bc3f388730512) (w 0x16b445f897512ce 0x55c04e8dde812f 0x248c04b88a10192 0x25f445f893712ea))) (q (q (w 0x164430286070352 0x2dcc2d585ad0092 0x4ce143895e812f 0x13e43d8876b0ace) (w 0x25e40bd84b315c6 0x265449e896d1252 0xdb4551416f87aa 0x2392143c2e904a3)) (q (w 0xdb64c38941037e 0x2342143c25f050e 0x2494496891b1692 0x13e44964287850e) (w 0x6fc46c438b9242 0xdb417484f912d2 0x22ea143c2870716 0x2b8c3d8876b00b2)))) (q (q (q (w 0x232445e88b709f2 0x100c46d4287850e 0x25f445f89751246 0x16440b78097050e) (w 0x25e5b985ad0b56 0x25dc00c845d1b99 0x24ec461896b124e 0x25c4c5898f1302)) (q (w 0x2dcc2d685ab0b22 0x5be34981f4812f 0x3b40fac69315a9 0x25c349816f0c06) (w 0x25e04b8693023e 0x26f20b7c0ed15a9 0x1dac2f5842102b6 0x11643d88ac50342))) (q (q (w 0x2b8c29984b308ae 0x2d7c5b986d909f2 0x1a9c43f87f31076 0xf5449e88c512da) (w 0x5bc301860b0c12 0x25c2d685ab0b22 0x5be32b88f282b7 0x56e04b869502b5)) (q (w 0x12cc298812b1731 0x56c34a8cfe8257 0x1644ae415b812e 0x277433487b10ed6) (w 0x25ac49d86a70db2 0x56c4c786951316 0x25e5b985ab012e 0x10b404b415b83f6))))))) (q (q (q (q (q (q (w 0x5420adc15b0c06 0x25c001815b01da 0x232c2bb8366812f 0x6fc47340ed932e) (w 0x546350892f0192 0x2594076c53101d9 0x7cc4aa8151115a 0x25c01289730db2)) (q (w 0x250c2d688cb0092 0x265c5af85d30b56 0x54604b869f1322 0x25e0a88689012d) (w 0x25a0a8caa70879 0x180c667415b8a92 0x244a04bc09702b6 0x136c2dd819304fa))) (q (q (w 0x159c3b28a050de6 0x28b4249895f0a62 0x1a54494817b184a 0x1a244ca84f907aa) (w 0x1a4c4bc80971316 0x2d844cb800312da 0x99c34a829a82b7 0x56c34480030d26)) (q (w 0x15a20adcb61132e 0xcfc31a86870a5e 0xc7c0bd8c730706 0x1ecc3b586c10c02) (w 0x1d920c9c2c10f62 0x33f44ee41f398a6 0x279436441fb948a 0x96c239436d87a2)))) (q (q (q (w 0x25943038605178e 0x1a544c888470ffe 0x8544b8425b8346 0x267210ac24b04b6) (w 0x13e4239425b8d2a 0x56c5b0821504b6 0x1a5436c81a30a3e 0x1a544c442158d42)) (q (w 0xdc210acb61042a 0x8565b082150d2a 0x96e5b086951285 0x2d8410a86951195) (w 0x1a54456421584b6 0x30a10acb61042a 0x25c10a825b85da 0x326409b83ae842b))) (q (q (w 0x250c4b286a1133a 0x56c5b082150d2a 0xe863508c8a842b 0x8565b082150d2a) (w 0x26221dacb611915 0xed401289731672 0x25940ad845d12aa 0xed65b089430db2)) (q (w 0x2d84300835510f5 0x24045b08ad2876f 0xb7c06143bb96c2 0xee40d8836c8793) (w 0x25cc076898886db 0xf2445686a9004a 0x25941da83b70776 0x2d8404b89430db2))))) (q (q (q (q (w 0xdb42c440ed842a 0x29e21b6c5a30b0e 0x3c45aa8317014e 0x117437687430ed6) (w 0xf42d1817b0966 0xb2c1b640f18596 0x117404b8601007a 0x23221b6c15b0966)) (q (w 0xc45e87110d12 0x14c42b58765140a 0xdb446188bb117a 0x18041aa800302f6) (w 0xdb6259815b08ba 0xc0d48b73050d 0x249c302860701da 0x56c10a88b50b46))) (q (q (w 0x17540a887688353 0x227c455849d07b6 0xdb4452888f113a 0xc0ad845d0352) (w 0x3b434483c906aa 0x54610a8601012e 0x25d4201827511b5 0x5444be8923117e)) (q (w 0x3b4344835502b6 0xf820a8c2150c02 0x2ed40ba8321029e 0x1b0433784dd09b6) (w 0x1d943b78a050de6 0x14c42ea84f90ace 0x12840bd825f0596 0x22dc49a89410c0e)))) (q (q (q (w 0x1f5c43188991266 0x24dc49d891b103e 0xf241aa868902a2 0x8540ad80970c02) (w 0xea20a7c0ed0006 0x18cc020c6d50082 0x11d461883fd0132 0x1b6c3b5847109ba)) (q (w 0xfdc1f98ac50e9a 0xe7c3d687a70f62 0x28fc29885d518ae 0x24d44a086070c0a) (w 0x218c4988933116e 0x9420a8c93b103e 0x16ec21e41a98baa 0x1da43798aa709b6))) (q (q (w 0x25c41f880590eca 0x97c2d181a912c6 0x2f462b41a988ba 0x22e445d88bd1192) (w 0x260205ec1570352 0x2f44a6898f14ca 0x2f60ab8b3702a2 0x24b414781f30ee5)) (q (w 0x2f4493891f1236 0x27451f40bd82ae 0x2f44be89771292 0x3b4001815b02ae) (w 0x8540a78355166e 0x2f607686890c02 0x24cc44e8479123d 0x22ec03c889c829f)))))) (q (q (q (q (q (w 0x2a9c3b5843d062e 0x175455187af0f62 0x258c0fb891f08ba 0x5464ae893312b2) (w 0x236421e85f903f5 0x117403c8159117a 0x25ac2ea8967126a 0x372c24e83da8353)) (q (w 0xc3d8876b02de 0x94605e8dca83e7 0x94427c8aa3036d 0x2f4344812103e6) (w 0x5bc0ad821501da 0x32d407680bd0006 0x7ce07680bd0d12 0x1643b28a051b11))) (q (q (w 0x248c48d892d0716 0x25a2128c9271242 0x6a40ab894714ca 0x28146598ae28353) (w 0x13e402c87650cae 0x9440f9849d0352 0x3b400180bd0d12 0x2f4090815b042a)) (q (w 0x48405e8ddc8243 0x3b405e8689196a 0x2514532895a817b 0xb9c0618b370243) (w 0x6a60fb89631266 0x25142b28a651645 0x1ec40a8876b166e 0x247c0fb896303f6)))) (q (q (q (w 0x5464ac893308ba 0x28140f9c01912b5 0x6a444e83170eca 0x7dc48f815111ae) (w 0x255c499895912c6 0x3b43448003017a 0x2f610a809702b6 0x3b6499812112c5)) (q (w 0x48665a86890775 0x54600180251339 0x3e40d4c27d002d 0xb4c3ed8b5f042b) (w 0x232c0ad89910fca 0x1a8449780bd01a6 0x1bac1b8425196c2 0x22b4128895506d6))) (q (q (w 0x2c3c3508117125e 0x48405e86d9133a 0x2392128cb6102a2 0x254c0ab86eb04ea) (w 0x25f408b88ab07e2 0x239410a8986850f 0x1f945a582d31192 0x1a54344892d050e)) (q (w 0x4841288689131e 0x2f40ad8b6102a2 0x5461df82808243 0x2f404b86010585) (w 0x224c6b48aa2842b 0x195c128c8f9019a 0x128412842c3896a 0x372c32b889304a3))))) (q (q (q (q (w 0x5ba1b6c15b0242 0x8546e543a989f2 0xed41d4836c876b 0x8541dd80030242) (w 0x2e7c32b805486db 0x4840ad82a70b2e 0x2dcc10a836d017a 0x230202ac1210cce)) (q (w 0x159c3b28a050032 0x45c44784a102f6 0x14c427c86571162 0x232c45f8003117a) (w 0x2f40ad8b6100aa 0x1a5445a40558242 0x1a5449042159196 0x1a54475436d92e6))) (q (q (w 0x1545b086571202 0x27043d78ae28753 0x23440018bc706da 0xb6416981d5124a) (w 0xede33387e5097e 0x114407280bf1435 0xe5c23884750ace 0xd43a687570ed6)) (q (w 0x1eb43d88897096a 0x17f408b828f123a 0xc34a836d0716 0x52402040358cce) (w 0xfdc3198099024a 0x11d420a84dd0ace 0xf1c1b68b0f060e 0x222c42386050c0e)))) (q (q (q (w 0x54450d4041947e 0x5262b28451017f 0x5f4071827505f1 0x2fc228856d0252) (w 0x52429d86cf0dea 0xe5c238804101c2 0x2b143a686db0ed6 0x1eb43d387b1147e)) (q (w 0x98c17989550ebe 0xedc01a88471116 0xd633386070c0a 0xd44c88695124d) (w 0x48402a82150752 0xd65b0815b017a 0x1b64020c6951245 0x48402a881d006a))) (q (q (w 0x25469f82c2806b 0x15600187e5084a 0xd404a86951b15 0x4840ad8055017a) (w 0x15605e8035076a 0x23cc44984f904a1 0x154177865711d6 0x56c0018695012a)) (q (w 0xed401a8121017a 0x2fe04a8d6280ab 0x1545b080bd006a 0x235c0c981fa806b) (w 0x2564001895709f2 0x18cc29a834880ab 0x15b40d6895b0c6a 0x2b143b586c10166))))))))) (q (q (q (q (q (q (q (q (w 0x1eb43d887b30602 0x33944a285fd096a 0x22740bd82b700aa 0x199c41387df10d6) (w 0x255c27c895d0baa 0x247c4ac89650006 0x2d840ad80bd1a7e 0x100c4ad4055806a)) (q (w 0x15445d815b11ae 0x9e202ac035123e 0x180402a8587077e 0xb3a02ac0bd012e) (w 0x23c408b809504ea 0x199c34a891f00aa 0xc4ac80bd02b6 0x15601a8b6112ca))) (q (q (w 0x259402a868912c5 0x267201acb61006a 0xd434980558d3e 0xd54126409796c2) (w 0x240404b86670c02 0x195c01a869316c2 0x2d8401a869312ca 0x3843538c0c806b)) (q (w 0x11ac33484fd12e6 0x26444cb85d50cce 0x315c4ce409780aa 0xd9a059c97f132e) (w 0x232c1ae88e714ba 0x25fc6a5894301a6 0x26444cb80351312 0x264404b80b3017b)))) (q (q (q (w 0x2ce6ce88e6812f 0x168c1bb80f10f21 0x28b40594121925e 0x24bc0908943097e) (w 0x232c43d83c9115a 0x37aa059c97f132e 0xb741aa83310486 0x11c4b286571202)) (q (w 0x1a8405980d300f2 0x2592059c991006a 0x79c0f483f50256 0x27546238017115a) (w 0x1dfc3b582770192 0x6fc3c4879111ce 0x264401a892f06ee 0x25cc44587ff108e))) (q (q (w 0x1244658591004a 0x250c22e89890b5a 0x25fc4cb80b30b56 0x582059c9550d42) (w 0x15e447383970a22 0x1e2c3c48ac5178e 0x4862cb85d5150a 0xbd423282e10cc9)) (q (w 0x1d241fc80010416 0x14422a892f0e16 0x33ac31b8ad70da2 0x1e244e889d50bd2) (w 0x15e43b88a0f0efa 0x12fc23f8397000e 0x232c2cb81211286 0x13cc2858509026e))))) (q (q (q (q (w 0x17dc00c8a4b12e6 0x222c3ff80351312 0x26742ea897f12aa 0x26444cb80970166) (w 0xfa028c69f0003 0x265c00088e719fa 0xfe028899d1322 0x14401f82771819)) (q (w 0x358a000c0010d4e 0x98c5878a390352 0x1ffc4238ce5098a 0x27c44b289731116) (w 0x293c1e68954807f 0x174c333803f1286 0x2ca01fc9f1132e 0xfc4ce869f017a))) (q (q (w 0x1e9c36d87ad158a 0x1e044cb898913aa 0xd44c880010f5e 0x1ac4497403f826e) (w 0x2a144bf4051932e 0x2c3c26e4097932e 0x1b6c4bf80b309ea 0x222c0f5812d0f4e)) (q (w 0x311c1fb884707e6 0x27540f3802512e6 0x1ebc3c089971312 0x5c01a89910002) (w 0x9634f87ff04ee 0x124c26581531159 0x255413180ad0f8e 0x267444587ff108e)))) (q (q (q (w 0x70c1d340bd92fe 0x115405e846b095a 0x18dc4a181cb0392 0x1a9c4bf809719d6) (w 0x103c13b801703d2 0x2124170819b0342 0x944ce805118be 0x174c4ea8c470b2e)) (q (w 0xd401f88cb1312 0x1ffc4238991132e 0x1eb45608ac51116 0x1b6c3d78781154e) (w 0x43d8876b0f4e 0xfe5e38988804b 0x265c00087ad158a 0x2f601288e71322))) (q (q (w 0x2fb4090cd3f1159 0x1d344aa813712e6 0x9447380010f5a 0xd8405e88cb12fe) (w 0x25a05ec0bd1196 0xd405e89431b7a 0x175400087af154e 0x25e4c88997133a)) (q (w 0x1464cb85a300a1 0xd402880cf1195 0x26742ea87af154e 0x264400080970976) (w 0x14604b86a7132e 0x2b5205ec6a70615 0x1444a180bd1b06 0x25c01288e70976)))))) (q (q (q (q (q (w 0xc7c0af812080a3 0x94473892f133a 0xc2c02880010f5a 0x4864a1802511ce) (w 0x48201fc03f1195 0x14401d80970d4e 0x9447380010f5a 0x293c34f80b280a3)) (q (w 0x2b144c889971312 0x25e02880010f5a 0x25c4a180d3007d 0x2b1401288e700a2) (w 0x265c4c880010f5a 0x9dc05e88e68003 0x239a01fc6310cce 0xc2c068805184ea))) (q (q (w 0x5c31886670d4e 0x265a01fc055007e 0xfe01f80558d46 0x25e0bd82cb01dd) (w 0x2ce00b83151541 0x10fc0d184f308e5 0xb24140827d11ce 0x26242f183af0962)) (q (w 0x1a943508997133a 0x25944a1803f1196 0x149c44440bd8986 0x11fc6ae85c70b1e) (w 0x73c1cb86010362 0x1bfc2e8857d0636 0x1c6451b89c1154e 0x25fc13e80171622)))) (q (q (q (w 0x26240d182bf007e 0x130c4a188cb11ce 0x32449783c90b22 0x1aa400089970092) (w 0xb7c638803f017a 0x3461c488e6817b 0xc7c06887ad0cd9 0x2674131820711ce)) (q (w 0x374a068c03f0d3a 0x262401485e30e96 0x168c49789550a0a 0x25fc4a1899708ba) (w 0x5c588805081a7 0x25cc3a980e10e3a 0x26240148b39155a 0x25944cb845d12aa))) (q (q (w 0x232c01f897f1286 0xa605e892f01a2 0x14186859911cd 0x25544a188cb0cf2) (w 0x1e2c01d8050800b 0x1201dc5a305a2 0xec2e8812f0766 0x262401484f306d6)) (q (w 0x127446580d3133a 0x265c22e800112ca 0x250c05e892f01a2 0xe82002c03f12fe) (w 0xfc05e80050d4a 0x3142f98794800b 0x2b52014c48308fe 0x3c43804005800a))))) (q (q (q (q (w 0x1a844cb892f0e3e 0x15ea01dc97f0d3a 0x1462f181a30ef2 0xe5c1dc87bd05a9) (w 0x1443a183d307a2 0x178c40783af002e 0x25fc24e899708ba 0x1464ce82c5007a)) (q (w 0x294a05ec3b904e5 0x6c40e886fb141e 0x250c01e85a517b2 0x68c00288ad058a) (w 0x68c01d80511196 0x22b44b2803f1312 0x250c46589e9000a 0x1a9412485c881a3))) (q (q (w 0x3442e885a50c1e 0x12743a183d108a2 0x14405e803d12fe 0x26244f481a30076) (w 0x232c01f8005115a 0x2f6205ec94312ca 0x1c040e881b10b4a 0x68c01d8051017a)) (q (w 0x259401f898913d2 0x22b41628943007a 0x114a01dc8cb000a 0x96436a8a5b091e) (w 0x31cc3dd80d5045e 0x1dac360809701ce 0x1eb43d887b31582 0x24bc0bd831f1362)))) (q (q (q (w 0x127444587ff108e 0x232c162803d12fe 0x1c7405886a5133a 0x2940d18a110ef6) (w 0x1a744ce898913d2 0x259401d80011322 0x22b41628943007e 0xa246cf88cb000a)) (q (w 0x1ff2002c371000a 0x13cc28b87a90c02 0xa542888ab48077 0x9dc13c84090076) (w 0x1a844ce85e3075e 0x265c22e898912ca 0x81c000897f1286 0x9d46cd82788077))) (q (q (w 0x165c51a8954807b 0xefc16a40518bc6 0xfc0ea89c70163 0x12fc14180050b56) (w 0x2674407801700a2 0x239c1628989000a 0x1a844cb88cb06ba 0x632028c6a5115a)) (q (w 0x267413185970bc6 0x1a94350825b132e 0xd74473803f00a2 0x142d588cb1312) (w 0x1441ae842280a3 0x2c3c1b58a3a817b 0x1ca459e40d192fe 0x38400b830f02be))))))) (q (q (q (q (q (q (w 0x239c4bf88ad01a2 0x1414b8997125e 0x14401f835d1196 0x9541508c3a81a3) (w 0x2f406887e515aa 0x2b5205ec0050b56 0x2f45a883bf0502 0xa4a068c0050b56)) (q (w 0x2b1438b857f14ae 0x3440de80a10f5a 0x144c481a3097e 0x267418f88cb057e) (w 0x14449780bd0d3a 0x87a002c35d11ce 0x1a744ce800504c6 0xfc028892f017a))) (q (q (w 0x232c4c4835d11ce 0xfe32a80cc800b 0x267201ec5ab0079 0x69a028c1ff0cda) (w 0x46c27440a18dee 0x66423940bd970a 0x11c354826b03c2 0xf245a5899d1286)) (q (w 0x13cc28c8a810a1e 0x144cb82dd1312 0x60c26740d18006 0xa0417d82991962) (w 0x18940dd80950ae6 0xc00280e10826 0xc002813701a2 0x1dc00180050b5a)))) (q (q (q (w 0xc56a8003000a 0x34e001882a81a3 0x21aa06ac53910d5 0x178c43b40e78ca6) (w 0x1a4c510887281df 0x220c073888b0496 0x282078ca0501d2 0x63c1ea86d11366)) (q (w 0xa4415f82c1003e 0x178c08f40a1851a 0x2c4458d4121834e 0xb044f0818f0242) (w 0x26433d846b0176 0x1b3437086d10dee 0x284c30980a1003a 0x49c10780f1062a))) (q (q (w 0x106436e83470f86 0x7650289b1148a 0x2864a78a4307a9 0x7405089b31639) (w 0x281433d8a13062a 0x120c1558ae6803b 0x110c05240a18cca 0x174430981e3003a)) (q (w 0x1b7450289b1068e 0x33843518928803b 0xa2417a80c1124a 0x2ee00e8a050cce) (w 0x1a944a740c18d4e 0x2ec502894b19c2 0x199c6788a9a8243 0x2ec5028ce10d4a))))) (q (q (q (q (w 0x2ffc4ba40bb8182 0x281406081210176 0x4bc1408bdc8177 0x25d44f6896918f6) (w 0x19b4279806f0ba2 0x25b2060ca05062a 0x33844bc89ed085a 0x30650283150182)) (q (w 0x184a090c6a511d5 0x44c035835103de 0x1954090827f00ea 0x1adc38586f10466) (w 0x1b7400f819d0da2 0x2bc44f6801d01e2 0x4bc19285b90832 0x174418a866d09e6))) (q (q (w 0x372203aca0500de 0x2e14226809b0402 0x17c03080bd1372 0xec45d9823d198a) (w 0x121c2418007097e 0x4bc03a8291014e 0x30405d8a1305ea 0xc5433684f30ba2)) (q (w 0x1e502806f014a 0x7400386a51241 0x281418a89ed0182 0x1c3528924800f) (w 0x248a003c0c1003a 0x7406080070d4a 0x1ba030c6a3000f 0x7450289290026)))) (q (q (q (w 0x1e00386a700c2 0x4e4bc8a2112d9 0x358a00ecdbf02d1 0x25940028061846e) (w 0x265a03ac4c3115a 0x281403a809b99c2 0xc5405080071312 0x142d680d11426)) (q (w 0x356a03ac0070006 0x2e1417e84cb0812 0xa7c0478239115a 0x1dc3078b511202) (w 0x4dc01985ad01a2 0x262203bc003000a 0x104c4aa80770136 0xc54001800500ea))) (q (q (w 0x1d60038a13140a 0x1bc02885e300a9 0x281418a86671312 0x25a2003c075000e) (w 0x4c2f189751442 0x1bc03a86930d22 0x2c2a003c007140a 0x281418a866d01d2)) (q (w 0x1702009c003000e 0x3a44b7405183d6 0x20fc3fb89aa80ab 0x4e34b801280eb) (w 0x1c0378bcf1325 0x4e0748a050026 0x1c03785e30089 0x1c6434045940a)))))) (q (q (q (q (q (w 0x2e1400a40138026 0x9431282790812 0x34407082070b5a 0x81c1ea4025800a) (w 0x944b9836b00b2 0x25fc26780e312ca 0x2b52037c8e71286 0x11d44b980d1085e)) (q (w 0x265c00085ad08ba 0x25544bf80050d3a 0x291203bc9651286 0x1eb403b899d04c6) (w 0x1de49783890ece 0x25fc012836b0449 0x1d3447389550926 0x9603b806f0ece))) (q (q (w 0x262435281d7132d 0x25544ce894312fe 0x9601286a1004a 0x9400280bf12c9) (w 0xee6de803a804b 0x11c1448db30245 0x16b401284bf0986 0x239a037c00505d6)) (q (w 0x12fc352806f0076 0x37ac43d403b804a 0xb9410380010066 0x9425f84c3008e) (w 0x1be01d80050b5a 0x16b40238deb15a9 0x9425f84c30076 0x3ac00280010066)))) (q (q (q (w 0x1bc4738061000a 0x942618965115a 0x4240024001800a 0x14d426f40018002) (w 0x1d1436a83fb0216 0x84421481b30e1e 0x1425d8108804b 0x1f456a403b8002)) (q (w 0x1212000c001000a 0x195401d40058756 0xe8c1dc8867183e 0x2140458bd507a2) (w 0x22c5e9403b90c6 0x35400040618112 0x1a7c43986890676 0x1da43c58061110e))) (q (q (w 0x164401d87411572 0x215c2d585a510fe 0x1a402587eb04ea 0x134027806500ce) (w 0x201dc0e91106 0xe045b2833b0cfa 0x1a8442f86890d3e 0x1de044808700df)) (q (w 0x1e2c03b8bd3110d 0x1bfc37e876b0e56 0xec0d881d30e02 0x164404480850116) (w 0x19c034804b0fd6 0x21fc026804f00ca 0xee07488830b4a 0x1e2c030806f110d))))) (q (q (q (q (w 0x1bfc37e876b0e56 0x21c01d81850e02 0x1fac2c881c70112 0x19403380690096) (w 0x169443f804d009e 0x21aa01dc0e91106 0x1a7c037c873093a 0x1bf43c58061110e)) (q (w 0x12c3f58591030a 0x13c032806700d2 0x218c2d2887f009a 0x71c07488830b56) (w 0x32442540618076 0x21cc25384b310ce 0x215a03bc6a10d3e 0xe041a6808f84ea))) (q (q (w 0x431f87930d82 0x1bc353869310be 0x18403b88870bc6 0x21fc43180490076) (w 0x3a444185a50b56 0x71c04480870116 0x1a402587eb0b22 0x134027806500ce)) (q (w 0x217c15a8c488077 0x217a030c66b0d4e 0x1843538853057e 0x178c31f8789140a) (w 0x22404585a510fe 0x12c3f5803b0b22 0x13c032806700d2 0x3a44414061809a)))) (q (q (q (w 0x186443806100ef 0x1bc13c80370675 0x215c13e885a806f 0xdc42982af000e) (w 0x64437866909e6 0x1e243c88a050ed6 0x21fc43185e31506 0x3a444185a50b56)) (q (w 0x224443806110e6 0x1a402587eb0b22 0x134027806500ce 0x1a8442f40378076) (w 0xdc01d82bf00c3 0x23c15a806080df 0xdc01d806f10a6 0x215c13a8852806f))) (q (q (w 0x1be15d82c700c3 0xdc441403b8076 0x1a7403b40378076 0x2d9419381d28077) (w 0x171c28e83368137 0x180402e86790b0e 0x2d9442d830d0ba2 0x1e2c5888d590c7e)) (q (w 0x1bfc37e8a130e56 0x22c42981850df6 0x21fc2cb81c70112 0x220c350885f0076) (w 0x2f9a02ec03701d2 0x14cc1a385691756 0x19e427986890002 0x9dc42d80870116)))))))) (q (q (q (q (q (w 0xe041a0808e8143 0x174431f87930d82 0x224043808b0142 0x26a047c27710b6) (w 0x1ca439586fd154e 0x26e01b8089010a 0xd1c186808f0495 0x21cc04d83811ab2)) (q (w 0x17413b869f10b6 0x21fc2cb8089010e 0x220c350885f0076 0xad4030403b81d2) (w 0x1a8442f803b057e 0xee43b80e91106 0x220a02ecbe50f15 0xb1c42f80618d4a))) (q (q (w 0x22404281cd057e 0xafc6ac40858346 0x182043c6ff0e56 0xc7c043406181d2) (w 0x6c4042806110be 0xec443803717b2 0x172030c87710a6 0x12c3f585970bc6)) (q (w 0x13c032806700d2 0x214c030887f009a 0x165c31f803b110e 0x18443f87eb0bc6) (w 0x13c025808b009a 0x224034806700ca 0x21da02ec03b110e 0x81c030c87f0b2e)))) (q (q (q (w 0x9dc42d408580ba 0x18fc3c48a050802 0x21fc04287eb0bc6 0x12c045804d040e) (w 0x1a40338065009e 0xec02e88870112 0x21da043c07710be 0x214441408f8b36)) (q (w 0x35419d4085811e 0x23e24988731116 0x1da455380ef0c7d 0x1a9c332887f011e) (w 0x22c1708695040e 0x21c04280770112 0xdc01d888700ba 0x13c0258284806f))) (q (q (w 0xee034806700ca 0xc7c15f8c031ab1 0x1a54329888a80bb 0x21602e885f10d6) (w 0xd431d8323178d 0x22c3f586a510fe 0xec02e885f0112 0x19c02580650fde)) (q (w 0x214c0268069009e 0x288c5e3403b806e 0x12c02687eb046a 0x1a40338065009e) (w 0x1754042405d90fe 0x1a84352888710fe 0xdc3f782bf10be 0x13c033804b00ca))))) (q (q (q (q (w 0x1bc441804d00d2 0x215c32b886a80df 0x1bc429808584ea 0x1a7401d888680df) (w 0x186030803b810a 0x1fbc030803b00b9 0x19c0258065006e 0x1bc0268069009e)) (q (w 0xde03b808510a6 0x11fa01dc31f1ab1 0xa0202ec2810756 0x1a5444140618122) (w 0x2d62037c88b01d2 0x1e443b58beb0926 0x18843f785d50c76 0x12c045804d0c02))) (q (q (w 0x1a40338065009e 0x21cc01b884f0112 0x12e07488830d26 0x21ac32b835510ad) (w 0x3a44418037109e 0x1a4c43984f90096 0x92c07488831116 0x2fe401d404b90fe)) (q (w 0x213c15582e510a6 0xde0748883006e 0x13e401b86910095 0x220c34988730496) (w 0x1bc42f888b01d2 0xdc3448886806f 0x39c07488831116 0x18841aa8022806f)))) (q (q (q (w 0xb541a080168047 0x235c1df831f04ca 0x124c25989f11266 0x5ec15b85ad0b0e) (w 0x81c0f9895e8077 0x1d945028a4511ae 0x5a025c4f90cae 0x24cc158836515f6)) (q (w 0x1a4419f895f062e 0x12c0d6852f0356 0xcc27c86570076 0x1a4c2d686210d2a) (w 0x1a4c0ef8023056e 0x103201dc69501ba 0x136c1f78ae30ba2 0x159c3b28a050de6))) (q (q (w 0x23c427c817b0942 0xec06688eb11ea 0x1a4c310869506aa 0xd5400181dd0046) (w 0x1a241aa8cb70c42 0x134447b40238c42 0x12e32b88ef0077 0x55c65b80ed166e)) (w 0x1a4c5cf8b370006 0xf541aa80790d12 0x38c31082ef0d22 0x238046)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047691390),(1,2089179),(2,972894630990864532),(3,1878137942200246325),(4,129758144192687),(5,136903023509662),(6,13825851550),(7,1053952271551668296),(8,1117009269243183173),(9,229256563482677),(10,8671014656971906597022),(11,16711630906),(12,14020088508101866299483),(13,136905171345606),(14,15571083455),(16,1603340847951945733),(17,140204444573865),(18,681862074672076015379609822701527536042777823686778189909584451021152671131287556),(19,9187302806406554730632),(20,626468692387845065625761702041),(23,1121524964774281385),(25,136904969674921),(26,136905305702511),(27,17),(28,12885942336),(29,495231026451139551355820744758),(30,136902688022696),(31,123157517164639),(32,1148554809210306624),(34,1878069771674017845),(35,13423018121),(36,13423149193),(37,524947029663159822928243785815),(40,13355929156954310008867),(41,1711436585461653596),(42,16644784218),(43,1071986469458370723),(44,106389641527147773230243913),(45,1148547112629625007),(46,990910679573143735),(48,71939757133103672094736546),(49,13691617436),(54,14942214005766452543494),(56,72544183117894342329352247),(57,4612100385330992422948),(58,5030334710891531416292169246457872),(60,136903493230745),(62,136904298651817),(64,8855446078258770772049),(65,113263322398919),(70,96718677764131257345040425),(73,136352864542825),(74,13490380969),(75,693275741697858322191322628104),(78,1008922878186094661),(79,17047224384),(81,12215058583),(82,15704498285),(84,11363464596172608577555),(86,1393950400817067627923708945881330515504578564),(88,13490512059),(89,75262495022806620793380884),(92,10182836931263069331474),(97,1121523864859771033),(100,75263897371727973898723464),(101,32519805381012908415419984993208384177039665659910),(102,123157516902454),(103,139654688604329),(105,17113497607),(107,864791196094103609),(108,5111707020012504139686906734264356),(110,12885426231),(111,37222278520607181863238341085889298485),(112,136903896236219),(116,121),(118,76170148955990944912179286),(121,860287595661549730),(123,136902486712489),(124,34156102462244348481675305),(125,37783101241484724075405353),(126,4543797081275471995963021739606164),(127,75263491304648328705392776),(128,1071985918561861795),(129,136355549347945),(138,8560158546096129646728),(139,136902688039065),(140,16711688379),(141,123160269275294),(142,113262651236535),(143,17047617648),(150,15121510078609214046209153087049875460),(152,130857454461103),(153,131948912320607),(154,7379562404181669642273),(155,136904902926505),(156,123160269275287),(159,7010605014608973611157),(160,118761551593629),(161,995399983804268701),(165,34156102300111462958751785),(166,6936804533563641110676),(167,7139903414535149802000090707722326),(170,14462675240287337824262),(171,1135030266031145053),(172,75263491484806059574755481),(177,5111761502371734968487073197613242),(178,819750801170038951),(183,119858981978199),(184,3925084978690034160298185371127303414810198020),(186,96718677547953526690521113),(187,15532721522146049171497),(191,93393688858189271782424601),(195,1085496717511090362),(196,1008911880453079192),(197,1008911880453062808),(200,1135043461243666541),(207,1387144422915153961),(213,140203504943294),(214,871577494587040455893816377430),(215,8043645207329901330495),(218,2031803),(219,128655075131479),(220,127248740574240971621597269),(223,279806791370849825647346753577),(224,911162256478263255050549272617),(226,1121527162589266078),(231,732894659137884303668652851236),(235,4612194980717128228937),(236,72540161358351517690183740),(237,1121519460034543671),(238,14631223386),(248,15033426016),(250,16711950518),(251,1135030266030170198),(253,940905160282459663197761183797),(257,129206173687978),(258,2080949),(259,16712081589),(265,136903694672041),(267,128452353101016640017219620),(268,130857454624968),(269,792354168956826382205434232892),(270,1148547111153352890),(271,4612140932571649712169),(272,122608902586519),(273,628949711471096375070791491753),(276,16980582587),(277,114856586921469712689496154),(278,11363757335096324431908),(287,16712081590),(288,309519165702405862788157579305),(291,4612100382582213353508),(295,9372026984762365821119),(304,76170591758967934468964425),(306,37782326356634788933599264),(307,136905305038960),(308,3121499),(310,1121528812661973145),(311,130855374086313),(312,594281343638898662748470952072),(316,1589429),(317,76171182144862936817533125),(320,1589431),(323,41875732741879191141749657100817719361),(327,864744461145137216),(331,139654688481433),(333,623994323614131771605483978864),(334,1134999473396523113),(337,981877085327663194),(338,756688307866116120),(339,12214632535),(345,1116998272918429749),(348,136354475868249),(350,17047715964),(358,131957368741993),(359,41875225666772332959743962790685753409),(360,111225344855152482161532969),(362,1589435),(363,7822320306145646018646),(365,58488323967009384977272709015541391385),(372,495234050795078152159597756488),(376,132506923229353),(379,1067482319874113739),(382,72846562340428466511110303),(386,309514329630070911312536723481),(387,4612172460519766843466),(395,106389641527147772022104089),(396,16644472884),(404,13614134027244725272656),(405,864783495015989297),(406,4543799551110183454731602712281173),(407,1008922873152905302),(409,18776927656597554358921924727409786884),(410,445704356902973994120256331841),(412,1135012671898730676),(414,7464421968192137669240746486276137),(423,16980582582),(426,136905171067049),(427,76171514195236522594467967),(429,9298167925029462835233),(431,98962556837940),(439,9372022455321329320094),(444,7464206541237527701206335371026465),(446,96717644530288698296041501),(447,93091900179186579851739161),(450,1071985917823606954),(451,8781708644858772078762),(461,254426609642326730393683722865885989214686525366779908),(462,4382581011548450427458792370138170240649969668),(463,4612172458870365184074),(466,250089580155203019694128889862),(467,1459212463790161989),(478,841866934382196247516467134518),(481,12080046132),(482,113263121064130),(484,1121523864859762841),(485,1116993324109987880),(487,4612172442925231693850),(490,136905304703000),(491,314467298934392975925621104665),(492,38000436521003960573060218926970104856481133281284),(494,623997044287548750772053639280),(495,864793395117137981),(496,17780270328602092265278209970992627716),(497,11274739752),(498,140203773485214),(500,594281344819634416248291901576),(501,6490787066965084969836955658838069),(502,864790095777169465),(504,1135030266030424159),(512,14020088508101866037307),(513,4612194980714980483113),(515,55010736987426550482116649),(517,732894659248564759864371609625),(518,140203572158666),(522,12986944728738331992133),(523,2031798),(525,9298240000213807407177),(526,4612172441275964235818),(530,1008926177526521949),(531,126038708035550863757762661),(537,13577312604388730855503),(538,9187437915495692828825),(544,8560293671679284551816),(546,1121513417418907801),(547,11990861072357764194370),(551,4868367632043137927903439725592774),(561,8670969634171584471212),(571,136355549610089),(581,12544348973408136634373),(594,106389051217826615373594649),(596,136354475966553),(602,123159530635353),(655,131954818482281),(656,123709890928812),(660,139103053717676),(680,139653010940122),(699,279804977834532940315026071577),(751,13134563722822712467501),(755,123153825955935),(757,13134644787616005333065),(761,139104127639708),(763,138554573168874),(766,14020507397294648033377),(774,102266125508775),(806,54407270255861656078426177),(807,1144050659827318879),(824,12544240884268300673097),(834,114856808354489731648561244),(853,8782808302992468426925956108288060),(855,14351864145614343290884),(856,111225344864161882050142249),(857,14499438098204019703812),(859,14794631044877875544068),(864,3547457),(865,3383611),(869,14499483139698522718212),(874,14351918195407746891782),(875,107598382910851808959569961),(877,3383643),(878,3416379),(887,1121515067961417897),(889,3416411),(894,3449129),(899,4612194980716792586308),(902,34155881083317010591031369),(907,3449141),(918,123157517164640),(919,8043757814362546061384),(928,3481929),(934,3449173),(938,3383639),(939,3449175),(944,96718677692073663307112473),(949,3514721),(955,106389641527148872808964169),(959,3416427),(960,3481963),(961,2048711556803578913924463196241926),(966,3023201),(980,37783101322573159686963280),(996,96718234826097957422948393),(997,15973810215),(1006,4612172440176251281428),(1010,136903493492920),(1014,96717644530287048760139807),(1016,76170591758970140204040388),(1025,84628386424216047893815318),(1033,114856808138313647308636219),(1035,76171182144862936817508547),(1040,9150449850652828827709),(1051,4612100385330925314068),(1086,37782916774056083151298585),(1088,140202632265903),(1233,1071986469458452675),(1236,14462598659850004201478),(1240,1711436585125814325),(1241,14020088508101866037301),(1245,309519166034519324153791078441),(1248,3481957),(1250,1387190602604912676),(1253,67103463590368790980288686),(1256,13356005719799457685578),(1257,132506923385002),(1258,13355951676603929239594),(1264,11363757331797856657444),(1267,169328549208069),(1272,136903694655657),(1281,92366560895049),(1282,3416445),(1283,7121298996997744017558),(1284,106389051217826614904102937),(1285,1711436584052072507),(1286,1139541563380416668),(1287,3416421),(1289,3416373),(1293,9187415407944057520296),(1295,1121515617716535382),(1302,1121523865061089461),(1303,103065095523208642578538569),(1312,4612194982366664163396),(1314,1711436584052072501),(1320,106389051217826615239647257),(1321,13134568226422339837993),(1325,14315015698961427202052),(1330,37783101282031965873807433),(1333,96718677547956825762406441),(1334,11363487116369768685587),(1338,37782510954696409776357408),(1343,13134568226422340034633),(1345,111225344855152483302449200),(1346,111225344864161882050404425),(1349,15973531811),(1351,12544240887017348177993),(1354,132507124555945),(1356,4612194985665601437738),(1358,990910679572709445),(1360,4612100382582213353492),(1362,954873082366689369),(1363,3481969),(1367,14020088508100859404347),(1368,562164749229097569010686127702842412154884),(1373,136902688022681),(1378,3449189),(1379,132507124703430),(1384,17047142454),(1386,2080950),(1387,111225344864161881848815657),(1390,37783101322570960462118960),(1393,1711436585126076507),(1396,14227767351),(1398,41875225622210118322929122830229217374),(1399,11363757330148387692569),(1403,8670969634170376544442),(1404,96717644530288698296016921),(1406,140202632208559),(1407,39881586512052321653130922690618368094),(1410,2292152470062705267505270049783812),(1413,9150593986731625611357),(1415,139653010899039),(1416,11363649248705535975465),(1418,1008926177526276180),(1422,2080868),(1423,17047388244),(1424,12080635956),(1425,123159932862559),(1427,99139296414993015154343943),(1435,123159531028569),(1438,96718234970215894344867865),(1439,106389051217826065685258313),(1442,9408884418820575666329),(1443,106389641527148872808865817),(1445,1121513418693992617),(1452,136903694680233),(1462,1148548761762881719),(1465,138554573144173),(1467,792319407653467451461401509913),(1469,792320013149539043741066928153),(1471,98966449619093),(1477,12765583799854018551837),(1485,96718751551107552183230505),(1489,309514329740868485289634914357),(1492,554634920701109858978455003177),(1497,13624737989),(1498,96717644530288697490612249),(1499,194072191795292),(1501,1116998264529788969),(1503,140203772854423),(1506,13624737991),(1507,13134590746069744132137),(1509,96718234826099057001693231),(1512,111225787599531549473415248),(1516,132506923630758),(1520,864790092891062333),(1521,1878069771338784859),(1522,15532644956004581548073),(1524,12544200349122673680409),(1526,12544222869319833788441),(1528,1008928924963709084),(1533,1121515067961442473),(1535,14020088499304699224117),(1536,1711436583985127484),(1538,37782916652445147639250992),(1546,9408663729243554046105),(1549,106390158035981836896362576),(1550,9408897934567461470370),(1551,140203504746662),(1554,16107618416),(1560,106389051217824416216391709),(1561,58033051441885882312204330),(1571,13355951676603929239626),(1573,990910679572979865),(1575,100067236446375),(1576,4612167960768899620909),(1581,1008916276217372744),(1582,11363757335096391540756),(1585,1058467972988494019),(1592,1121528812662096025),(1594,878300893853974677),(1599,9408668240539762811033),(1603,2081016),(1606,1715930838636208196),(1608,2080955),(1611,11584848046354197815322),(1613,94909827262544455701856282),(1621,11584848044704527540250),(1627,16912924796),(1629,9297969753449839763493),(1643,11585118260682169860122),(1650,1121513418693976233),(1654,114856808354493030586097756),(1658,11843264594621984317481),(1673,14020606465495427686492),(1680,623994323982949552891488075886),(1682,11275329576),(1686,1135039063399309484),(1691,70729244807920410675757142),(1695,136902687924377),(1705,37222684228238815373147063826568978491),(1717,115154353719354934325583945),(1719,1071985918628880554),(1723,115153763279410692893253657),(1726,810740296265965623),(1734,12886392896),(1737,15570952358),(1738,15570952395),(1752,1085498367852109997),(1754,842268799105556642),(1755,72542928631195542101860405),(1764,1071985917353828522),(1765,123157516910679),(1774,15033876576),(1780,3894638629537421891186809117278261),(1781,594281343638898667696608845960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2450073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ba01dc03b11fd 0x236a026c96d0d3a 0x13d44ac404f86be 0x3a441f4065928a) (w 0x4349882e80cf 0x211a034c5410a62 0x1de349806f8ca6 0x211a042c7650ac9)) (q (w 0x1244329806901a6 0x2263298826810f 0x20ec0448691108d 0x2c9c2ca88328117) (w 0x127424887590e82 0x1a4c415882f00d2 0x209c01680310006 0x209c037808b078e))) (q (q (w 0x210c20188328117 0x2034351869f1076 0x20bc2508096811f 0x28b44048811011e) (w 0x2d2c25f83c9101a 0x16ac413802b005a 0xae373808b103e 0xb440181171011)) (q (w 0x208c373808b103e 0x9d4408402b8056 0x20ca015c82f0056 0x1a8c4d8883b0bc6) (w 0x1a7c51688431022 0x207c2d5802b098a 0x2052015c7a70116 0xae413802b0cae)))) (q (q (q (w 0x206c34a806f104d 0x1dc413402b8056 0x20241e4881480df 0x1a424884a10cae) (w 0x22442380031056 0x16ac413802d0062 0xac3aa808b103e 0x21a034c06f105e)) (q (w 0x20bc0348823092a 0x209c015875500de 0xae033802d0062 0x1613c80c70009) (w 0x247a016c0a50cd1 0x296a018c923051e 0xdc3654067806e 0x1be01b86b680d3))) (q (q (w 0x1b6015803700d9 0x1de01b802b0da9 0x21e01580371351 0x1aca044c02b0d5d) (w 0xac582408b8056 0xac01b839a811f 0x25e01581548123 0x26e01580370f05)) (q (w 0x28601580371561 0x2b601b802b0159 0x2ee01580370259 0x2f601b802b0749) (w 0x2fe01580370665 0x30601b802b07b1 0x32e01b802b0195 0xe72068c02b02e1))))) (q (q (q (q (w 0xf82069c0370056 0x1d206ac0370056 0xdc0124075806e 0x1dc03340258056) (w 0xde04480668057 0x25ba073c31d06f9 0x258432785310006 0xc64840eb92f6)) (q (w 0x3c60b980be81df 0x24a2062c0c50289 0x42645a891b0b46 0x22c4066857711d9) (w 0x23dc47588fb1126 0x9c5a580468217 0x11741948a848227 0x48e31185ce8243))) (q (q (w 0xb6a093c2e30299 0x19dc093412b88ba 0x352093c0c70a52 0x1754090412d868a) (w 0x7a40f380d48243 0x1fc03d811a825f 0x25a4029896c80f7 0x1a94522892080a7)) (q (w 0x11c43a687ad00a6 0x2c3c196407f816a 0xa2407186890d3e 0x25c4350807f12e2) (w 0x84c479407f80fe 0x52600080b58caa 0x124c25589670d26 0x194c000407f80fe)))) (q (q (q (w 0x5ba0a8c957029b 0x54e46c895704ea 0x132405a407f80fe 0x1fc44f86930002) (w 0x11bc5878a2e816b 0x129c1d1868912ae 0x19640268d3f126a 0x259c03f889f12d2)) (q (w 0x11ac130404d816a 0x5ba0aac0b5009a 0x55449a84cb0426 0x5564ab807f113e) (w 0x2d44b38a8f12d1 0x236452287ad0e9a 0x25b43528921040e 0x136026897102aa))) (q (q (w 0x13449a84cb019d 0x227c0aa896d0d22 0x2814115404d80fe 0x5ec35480c10046) (w 0x24d42ca87e306e6 0x1e444f896719ca 0x178c333804d128e 0x306a03fc96d12d2)) (q (w 0x248434a8001176e 0x12744b485e300fe 0x339449a896708ba 0x1fe4b6804d128e) (w 0x25c405ac6890299 0x2d6203fc95700fe 0x1344a3807f0976 0x2fea03fc20705ca)))))) (q (q (q (q (q (w 0x30632c89350e5e 0x1c2c504843700d9 0x6740f68aef011e 0x2a644e887610696) (w 0x25ac01a88f301b2 0x8c12b825d1696 0x1aa457c8383126a 0xc7c160817b062e)) (q (w 0x178c33387e306e6 0x1e444f896d12d2 0x1ebc3c087ad0e2e 0x1ecc36087b10ed6) (w 0x251c03f88d900a6 0x2d1a036c55b009a 0xbac34a80c1161e 0x25b42ad806d1242))) (q (q (w 0x1ec43b58079113e 0x14e026894700a6 0x259c34984bb0291 0x14e026894700a6) (w 0x25c4036c68902a1 0xbbc061405380a6 0x124c58785668183 0x5ec57c81af0446)) (q (w 0x1dac36080c1113e 0xc7c52287b10f66 0x25c4490800112ce 0x16cc35286910d46) (w 0x1344a380530d3a 0x44a026c07f11b2 0xa240ee805384fe 0x1954000407f81c6)))) (q (q (q (w 0x1fe03f815281b3 0x1fe03f8079113d 0x1340ab869302a1 0x9fc013404d80fe) (w 0x136036804c804f 0x1b62f1825f1809 0x25b403fc69102a1 0x5a071c04d0546)) (q (w 0x35dc335411384ee 0x52418881128293 0x178c3498967113e 0x100c46c825f02a2) (w 0x22f44b4807f12da 0x140244153809a 0x1a4c0a980c90986 0x25b420188d902a2))) (q (q (w 0x22f44b4892100fe 0x2aec46c4005809a 0x13445e89210806 0x144a381d7126a) (w 0x259c03f896d12d2 0x25a0a9c1510d26 0x2ed419080690476 0xb2c528814902ea)) (q (w 0x1a40a9889e80d3 0x1b0435882d108b6 0x1ec43d98aa70ed6 0x251c0ab85fd0f5e) (w 0x38c4b387e3000a 0x178c0a886930cce 0x22f4490825f12d2 0x1a5403f896d009a))))) (q (q (q (q (w 0x1a244b8400582a2 0x154002c151000a 0x46c0ae8104809b 0x2a7202ac4410272) (w 0x2a1445b4069814e 0xc002407f867a 0x25e29c85310002 0x2071c97712ba)) (q (w 0x195c066410583e2 0xf3c26c81d88237 0x25c45d41398622 0x1d340484149917e) (w 0x2bc2af81e903d6 0x1eb43938a6b0252 0xafc05982651866 0x2ffc29f853d000e))) (q (q (w 0x1f7c4ac88d7065e 0xf7c1a38653163e 0xc0708001002e 0x179a048c1490062) (w 0xbc409b40b3843e 0x54633380030d52 0x194c4ac8b771139 0x1c15f83c90e4e)) (q (w 0x1694103804f0122 0x5c1a386670d52 0xc4001800101de 0x2ca003c1510292) (w 0x4c400682fd09e6 0x81c0c3860f009e 0x52400380e30b4a 0x199c354852f02a2)))) (q (q (q (w 0xc4001800101de 0xaa2003c00315aa 0x11c07a83550d02 0x6ec10980951bd6) (w 0x16b434882dd15fa 0x2bc05b80368123 0x2bbc05f8382815f 0x2514060889d02f6)) (q (w 0x8340c78535015e 0x25641fa83f307ee 0x16b432b85bd1532 0xc7c07185d5006a) (w 0x1ecc36087af0f02 0xab44f38c5d045a 0x1c5c2978091019a 0x1402781fb0f5a))) (q (q (w 0x199c34883dd0062 0x2be0038b0f0046 0x199c5b981390225 0x1a4401a80050062) (w 0x244066802301c6 0x2bc2978007161e 0x2ce0998978815f 0x100c02782750235)) (q (w 0x1a4405980b78062 0x7dc0578149161e 0x332060c0070cce 0x2c8a089c2b504ea) (w 0x2c8a060c0070182 0x52434880b3016e 0x2de0038b0f015e 0x25642b081130701))))))) (q (q (q (q (q (q (w 0x1804343833f016e 0x2a9c3608ad705a2 0x30433487af0f66 0x100c2f18597009e) (w 0x2cc12f852f1646 0xc405781490d22 0x318a003c007161e 0x1f9462d403182c6)) (q (w 0x2b43c48b1f0382 0x256416c853f084e 0x14bc3298ad50fbe 0xd407185e3000e) (w 0x2c3c09b81490b2e 0x272a027c0b30cf6 0xb5420481230406 0x14bc070846303f2))) (q (q (w 0xfa056c67b161e 0x199c1ab807900a6 0x81400380ad0d4a 0xa0401f40ad8cf6) (w 0x2c3c07086670062 0x1c29786950002 0x405680070d4a 0x179a01fc0070d2a)) (q (w 0x1a54003404f809e 0x401f804e815b 0x1e00386a5015a 0x37a01fc07b0d0d) (w 0x116022878900fe 0x11445789bb11a1 0x13e0dc8766808b 0x14027805912c5)))) (q (q (q (w 0x129c0018157132a 0x2504349897d12a6 0x13cc4e28488809f 0xfc44b1849d0aca) (w 0x1e2c3c887170ed6 0x2b64be82bf0836 0xc20f81410a55 0x1744206847f0d26)) (q (w 0x188413d80ad05a2 0x239465d81bf131e 0x1244c38a030192 0x13c03c84c31192) (w 0xdcc4a0841b0006 0x13e349897d132a 0x13e02786951259 0xc01183f115d9))) (q (q (w 0x13c4c389950d26 0x1dac0958c46815b 0x18dc3c487910efe 0x2b44c7803516e6) (w 0xc0028695125a 0x25f445584b30836 0x13c4c385950d26 0x13e34889951282)) (q (w 0x13a056c0351a41 0x1f2c20540af8b56 0x2b414e8cbb0c42 0x25437e88c9130e) (w 0x13c2b38cb70ece 0x24b43488995015e 0xc1f8869506b6 0x25f445589630942))))) (q (q (q (q (w 0x17447f40b38d26 0x55c02784bf0cae 0xc4b180b309e6 0xa1c65b405d8d26) (w 0x258c34a892d0006 0x32da059c693009e 0x17405984bf145a 0x59202ec0af009e)) (q (w 0xf041df8387048a 0xc31085890b0e 0x45c69f80ad0167 0x2aec34a8691015e) (w 0x13e15e804f00ba 0x1aa40b3801d140d 0x1f40198031002a 0xa040dd85ad05e2))) (q (q (w 0xd5a00ac0e1005e 0x560708015007a 0x13a018c693023d 0x79c01b40338d3e) (w 0x2c7a02ec3f707e6 0x4ec0c5407d8d26 0x25d404e8706815b 0x27627e893708d6)) (q (w 0x1404e869112f1 0x41204ec1050006 0x133c10940af8d22 0x27400a872c816f) (w 0x199c001800108d6 0x8c0594015815e 0x22fc20180408167 0x3774516809511b6)))) (q (q (q (w 0x25d40578979013a 0x23d2020c959029a 0x10450f865704ea 0x21f446d40c1813a) (w 0x287c26588a10182 0x11ac00a84250082 0x25e44ba85e3013a 0x5604e85ab015e)) (q (w 0x16b40dd8d930239 0x3d408a800c8083 0x2546c980b701b6 0x16b435480410552) (w 0x199c16e8b590376 0x10413e83568083 0x199c2358001040a 0x26405c404195aa))) (q (q (w 0x11c426e8a511862 0x1ec43a686db0ed6 0x10204ec7ad0f4e 0x45c49940b7840e) (w 0x1dac58e81ad0ce2 0x1eb43d885330e9a 0xbc4017802d000a 0x199c23582230926)) (q (w 0x2b5402086a50ca6 0xbe00a85050002 0x235c45d821f1639 0x43528653013e) (w 0xbc05b80150a0a 0x2944494402f8082 0x35ac133404187aa 0x5428286911802)))))) (q (q (q (q (q (w 0x2de0178003000a 0x2e61dc80951435 0xa94447809b0af5 0x228c44c85e3012a) (w 0x246c05c84908137 0x117404d817b01ca 0xe5c04c8757158a 0x136c237838d081e)) (q (w 0x1e9c36d84dd024a 0x143d6874d08e2 0x11442b3802f0006 0x12d400381ad0aca) (w 0x14143d8876b08d6 0x1a44020409b802a 0x1ec43b5802f0136 0x1a5400a8505000e))) (q (q (w 0x645f0409b805e 0x14600866707ba 0x1a5404d86910006 0x26e13a8015005e) (w 0x234a05cc687005d 0x246c45b80fb04ea 0xda41ac833f038a 0x5400385050eee)) (q (w 0x26c017869104ce 0x24468987b10ed6 0x2bf400a85050d22 0xbc05c835916da) (w 0x67c0a580d48173 0x24ec469817909b6 0x1b6c3eb891b116e 0x1e9c05b8a750e2e)))) (q (q (q (w 0x5c0dd8b370f5a 0x45c34a868507be 0x9d413e814718fe 0x18843158267001a) (w 0x11ac57e80b90c2e 0xc00280150a0a 0x26c00382df005e 0x24ec2ea80a0801b)) (q (w 0x1d343b5848b0eee 0x33b43d687a70f62 0x1400a8505006a 0x99c34a80070006) (w 0x11ac59b802f0d22 0x3f2050c0170136 0x5b4083821d0442 0x136c2b380a707de))) (q (q (w 0x1d3436d876b08e2 0x1ec3d687a70f62 0x344c024846b166e 0x1400a85050142) (w 0x1a4400382df0006 0x45c006802f0d2a 0x19fc1aa827d0136 0x3b2006c02f001a)) (q (w 0x199c01d807b8cae 0xee2358b370a0a 0x1a44133800d002a 0x654079409b805e) (w 0x16ac69f80a18b12 0x3401786810136 0xfc6278588816f 0x23ac56b88f6807f))))) (q (q (q (q (w 0x1ebc55386571162 0x14140528d37005a 0x3405980351576 0x26c2d5869104ce) (w 0xfa205cc015005e 0x220431582710b0a 0xbbc02180550d0e 0x132c34880b70172)) (q (w 0xbc04d86950b56 0x15634a802e8087 0x294444880bd0459 0x1dac238846f077a) (w 0x1eb43d8874d0e2e 0x1546c6864d005a 0x1c00680150a0a 0x8c021846b096a))) (q (q (w 0x7940374055805e 0x1b7c37189d50112 0x27404c81b7054e 0x30c40208415071a) (w 0x11bc6c684dd035a 0x1b6c3b5848b08e2 0x1e9c3d8874d0f02 0xb418387ad0f5e)) (q (w 0xa241038695006a 0x5428280a500aa 0x1c0068003000a 0x8c021846b096a) (w 0x28401f4023805e 0x32c447403f8c42 0x26420a81b7054e 0x6b45288c310082)))) (q (q (q (w 0x11c42378d8d09ba 0x2b143a686db0ed6 0xb43d687a70f62 0x1400a8505007e) (w 0x1c006802f0006 0x8c021846b096a 0x1ec612403f840e 0xfc2d285ab0216)) (q (w 0x3400a85050cce 0x8c021846b096a 0xb5a01fc02f0d2a 0x16942d58c250096) (w 0x12d400680150a0a 0xfc011804308d6 0x1a4401d8c248047 0xee006802f002a))) (q (q (w 0x195c44e8bed11ad 0x17f43d6874d077a 0xc00280150a0a 0x29401f804308d6) (w 0x8c006802f0166 0x10e43d4400d8076 0x5dc45140158862 0x22ea011c3d5111e)) (q (w 0x2fa41bf895b0346 0x1eb43a687170046 0x1bbc01e402f948a 0x22ec201891e8077) (w 0x1a4c14b403d92b6 0xf446b403f801a 0x1a4c0008653007b 0xbc4944041801a)))))))) (q (q (q (q (q (q (q (w 0x13f401f804111c2 0x131401d80e1000a 0x33c006846b0d46 0xbe0068693098a) (w 0xba01fc1f50019 0x2017c00d0d4e 0xbc067804386ae 0x3434984c50076)) (q (w 0xbe00686a30cce 0x1a8c13386a70081 0x342648213001a 0x9c01f403b807e) (w 0x106017803b008e 0x13f446e8a6511c1 0x36dc5328b1c808f 0xbc0068693008e))) (q (q (w 0x1427e80410076 0x223c12083d4808f 0x11c55284af1122 0x10401d802f08d6) (w 0xba2002c00509fa 0x24f449c85e30d4e 0x10428f800d000a 0x3841ab4005805e)) (q (w 0x11ac3338041000a 0x1a8c00686930002 0x1601f8275001a 0x120a006cd950105) (w 0x62409d813d0986 0x23c2017c15d17e2 0x1ec43b580cd094a 0x23dc34888fb0032)))) (q (q (q (w 0x5ec00188f309f2 0x23ac449869311ea 0x1cc0d188f68077 0x1a8c46688f509f2) (w 0x30c47582ab05ce 0x9b445888f30d4a 0x1a7447f800511de 0x10620388fa807f)) (q (w 0x23ac17388cd007e 0x23fc17788b105da 0x1a8c020403f869e 0x10411f86a88083) (w 0xd3c47f803f0006 0xbb447582e7119a 0x2b4201fc2ef1162 0x11e47f80418d12))) (q (q (w 0x1992025c8ef000a 0xfe02584c3007e 0x23fc20185a511f5 0x22c401f88f70082) (w 0x198402584c316b2 0x290447f4041807e 0x12142798127072e 0x130c2d988fb1896)) (q (w 0x23dc063803f0b22 0xfe02584350096 0x23ac025c69515a1 0xfe01f88cd0082) (w 0x10604583990af1 0x199c01f803b0d51 0x12c0fa823f008e 0xfe001804c8077))))) (q (q (q (q (w 0x2a2c0cb83850201 0x4a414640478c42 0x17240fc85288097 0xfcc01b40558cea) (w 0x44cd403787ee 0x1ce00b891480df 0x2514032870d1265 0x194c4af895912b6)) (q (w 0xc7c491407b961e 0x20e571866b11b6 0xea029c07900a5 0x413e80898caa) (w 0x2661f2836e8117 0x26604c836515a9 0x9f401d835301b1 0xd941b1800a8137))) (q (q (w 0x178c2a0839e813b 0x1a8c4928929123e 0x13459083ef106e 0x101404e808a8143) (w 0x2642e7409d85aa 0xc0c04d827d013a 0x121c25f8dc88133 0x121425d852a8137)) (q (w 0x28346d88817090e 0x120a04ec06305aa 0x50c04e409b8136 0x172a04ec0990136) (w 0x274059c42b083e 0x284000409b8136 0x9dc34985cf0d4e 0x17242f9804f0a56)))) (q (q (q (w 0xec27981430166 0x26c053809904fa 0x31d45bf813e813b 0x173c1c8847f0986) (w 0x26c04c827705aa 0x35bc16a409b813a 0x107c2e3409b8136 0x27623f87f10856)) (q (w 0x2b52050c69515a9 0x154422740b38d0e 0x13c019869d0d12 0x199c11f827a816f) (w 0xe541d583ad016e 0x171416a80ef04fa 0x1a1c06c40b78136 0xec05b84490173))) (q (q (w 0xa205bc09904fa 0xbc05940298986 0xbe25d847b028a 0x1a4409d855102d5) (w 0x28c01786a30906 0xbc0c080c4805f 0x3fc0b380b8805f 0x2ce01d826d0092)) (q (w 0x28c0b586910aa1 0xbc290813d0166 0xeb4031822904f6 0x7e413e83950756) (w 0xbfc16a809901de 0x2c2e281190612 0xbe04d81fd016e 0x5ac2a886911a59)))))) (q (q (q (q (q (w 0x18c261813d0146 0x9f4290842b013a 0xc2404c80ef03f2 0x26c0fe80b70016) (w 0x2ce16a802f071e 0x17c2a886910bfd 0x28c63a80ad02d6 0x121c23f84bb0986)) (q (w 0x3bc0fc827d0166 0x46418482770132 0x26c0fe80b70016 0x17e16a802f071e) (w 0xa409d80a302d5 0x1542f98551090e 0xe3c02f869f0d12 0x9f405b800b005e))) (q (q (w 0xb5404c80ef03fa 0x502005c09b0612 0xffc1c980630036 0x7e400585c71346) (w 0x2005c09b05aa 0x1884045401b8112 0x2c84000400b8016 0x9f4574803a8053)) (q (w 0x13c002800b005f 0x8a4027400b8452 0xea017c02f000a 0x67401b40558cae) (w 0x2bbc054820d00bf 0x16f44ea831f045a 0x25744ad891f113a 0xa6c1e189e70cae)))) (q (q (q (w 0x35c0458691006a 0x1ebc3c087ad0e2e 0x13c02680a50106 0x8a4005827d0076) (w 0x2c09b802f00f2 0x4d2017c27d03ea 0x18e2b2856708ba 0xbe13b8119005d)) (q (w 0x24a444b84b30241 0x20e084891b124e 0xbc13e80710075 0x28413b800b006a) (w 0x1a4406c400b84fa 0x2e13e803b0016 0xad401d827506ad 0xcc34980010cce))) (q (q (w 0x1a4c0008d250016 0x256a017c693013e 0xc4432988bb00da 0xcc3498001068e) (w 0xc4017800b002e 0x27c2017c693013e 0x14c04440318976 0xc434980718002)) (q (w 0x1f2017c6a3005e 0xbe0178033000a 0x25d42d8840107a9 0xb9c06486650092) (w 0x5c502801311b6 0x252426189230016 0xc601788a1000a 0x13c00280791291))))) (q (q (q (q (w 0x562019c02f1142 0x76a024cabb04ea 0x22fc0058017011a 0x31c45d483d480fb) (w 0xafc03e803b05be 0xc4393804911b6 0x144a48033117e 0x248c0058017009e)) (q (w 0x2562018c02f1142 0xc60178031016a 0xd52019c02f0209 0x25646e580910cfe) (w 0x13a019c02f0066 0x1f600280498d12 0x5fa045c02f1292 0x9d446d8b110346))) (q (q (w 0x5c32b803b12ea 0x22fc01889230016 0x1a444bc89590066 0xbc04587e5126e) (w 0x2ba018c02f020a 0x100c024408b805e 0x25e445f88db12ea 0xbc49180330116)) (q (w 0xce0178959029a 0xcc169802f1bb9 0x9d422240318062 0x195c13a803a8067) (w 0x194c344806e8117 0xc182804c811b 0xaac16986a90076 0x247c44e87e5040e)))) (q (q (q (w 0xbc0058017128a 0x13c002808b0062 0x281455740919576 0x257c259814f0eca) (w 0x1c0198207113a 0x2444998945123e 0x2c00b804f000a 0xce0458031005e)) (q (w 0xce01986890409 0x22e2df812f0b79 0x18f419585d315fd 0x147c03f800f08ba) (w 0x3c3c68062801f 0x18e0bc80f0801f 0x5ec25a80070acd 0x1ec43b580311136))) (q (q (w 0x2c00b891d1416 0x226203fc02f000a 0x14c4a240918942 0xcc32986550076) (w 0x434e804f000a 0x4c3938b7a8133 0x27c46b88bb113a 0x2c00b83c90ca6)) (q (w 0x1a7402780330062 0x195401d80990b4a 0x13c0028b1f0002 0x3a04cc6910d3a) (w 0x13c1ee800709f2 0x1340198031005e 0x3e04c80350006 0x11c2c3800d1839))))))) (q (q (q (q (q (q (w 0xc005805b0c42 0xb3c24e8090801b 0x3401a800f0106 0x13c1ee800709f2) (w 0xc401783c90d12 0xc02680990066 0xf745b98044801b 0xc019802f009e)) (q (w 0x26401a800b002e 0x272007c5910d12 0x3074344865f1766 0x3c02d8621008e) (w 0x34001802f0016 0x12841a180d0801b 0x8c4f383eb034a 0x1c5c1f68031048e))) (q (q (w 0x86c3d8876b0f5a 0x5c40987b30d82 0xcc00583df0132 0x2cf4448400f805e) (w 0xf7c018800f115e 0xcc40987b30d82 0x3e00580170132 0x86c0078de911a1)) (q (w 0x1ecc36d86c11716 0x13e4409803d0f4e 0x13c1ee83df000e 0x3408b83ed0d12) (w 0x2c00b8003009a 0x2640198031005e 0x22ec1eb895a800f 0x53446b889d123e)))) (q (q (q (w 0xcc0008031002e 0x33d45cd400d8016 0x235c48f88bb12b6 0x34133800f8ca6) (w 0x1c00080990066 0x13a003c00b002e 0xc02686891746 0x14a011c00b002e)) (q (w 0xa2003c0070066 0x1402786890066 0xa6003803311aa 0xcd201ac0390001) (w 0x458780350ca6 0x135401980310d12 0x1c03f804f005e 0x2543554035822e))) (q (q (w 0xc3c0bd85670ede 0x253c48e8b151136 0xc40058017006a 0x12d426a80290132) (w 0xd6003802f022e 0xd40ab808d00c9 0x1354003802f0cb2 0xc04a800c806b)) (q (w 0x3608b8035009a 0x401c86531aa5 0xcc017800b002e 0x1c002804f0d12) (w 0x2c0078016806b 0x132007c0010066 0x741278af700f6 0x3dc154844b078a))))) (q (q (q (q (w 0x84c1aa802701ea 0x400785ad0376 0xd416f826700fa 0x3404c80330016) (w 0x2c7c000c007005e 0x2cdc0148023000e 0x3404c802f0102 0x1c0008945012e)) (q (w 0x1e00d80018062 0xd0401983df00d9 0x401d800b002e 0x1c9c0098048801b) (w 0x4e0058017001f 0xc3c00987c907c5 0x5c0008c250076 0x122009c0990016))) (q (q (w 0x4c46e88af001a 0x4612803b1afa 0xec06e80990066 0xf0a003c0070002) (w 0x36000803b0066 0x152009c0010111 0x3c57c401b8002 0xc3c01d8341113a)) (q (w 0x1964009806f001a 0xc400580170002 0x1e44a2400d8036 0x34344804f000a) (w 0x1964009806f0036 0x401d80dd000e 0x2c7a003c6950003 0x13a002c04f000a)))) (q (q (q (w 0x10a006c0010d42 0x2c00686670d2a 0x1a94000400b8002 0x1a54038400b8016) (w 0x1c00280010016 0x1613a80010d42 0x600280a10001 0x2634088810d006d)) (q (w 0x1600087f7122a 0x3ac4cc8b0b09b5 0x1e0008003009a 0x407486991255) (w 0x3600081b48017 0xbdc5ec860d13a5 0xc2f8800d0c8a 0x1c1348a0a801f))) (q (q (w 0xc4cc89151616 0x1a5c00580e90002 0x3c20683ef0d16 0x18440588ac68007) (w 0x36d460f400b8006 0x2c10c8bc50b52 0xc02b8009081a 0x2612001c00f0c22)) (q (w 0x445440098002 0x3e00088e28017 0x12a2009c00112a1 0x44b040178002) (w 0x76000893e8037 0x2662011c0010d59 0x44c940278002 0xbe000898c8053)))))) (q (q (q (q (q (w 0x1fda018c0011255 0x44bd40338002 0xe600088c6806b 0xf2a01dc0011775) (w 0x418c403d8002 0x11600082b88087 0x326a023c001082d 0x464340498002)) (q (w 0x13e00082b2809b 0x642029c0011041 0x404940558002 0x46000801080af) (w 0x1d2032c00108ed 0x4075406d8002 0x6000810280e3 0x92010c02101a5))) (q (q (w 0x18a00fc63f003e 0x9622e856b167e 0x18e27b84fb017d 0xbc01485d30011) (w 0x1d4345805480eb 0x1bc329801a80ab 0x21c08784e080eb 0x15602a807480f3)) (q (w 0x13c01d8a950071 0x2f8c0424075801e 0x1c4022845d09f2 0x9c00e8029006a) (w 0x1b4055806680f7 0x1072033c03300ee 0x19ec026406d83c6 0x16f402e85be80ef)))) (q (q (q (w 0x1762dc80550066 0x13203ec275008d 0x9fc030407f8d1a 0x2062f28a7e80c3) (w 0xdc010860500f1 0xbc02a803300ba 0x325c09684e08043 0x2e2c01980210222)) (q (w 0x181c0454021805e 0x25402b403780d6 0xbc01b802100af 0x24018803300aa) (w 0xd40388b8b0052 0x18460f405d807e 0x1ae310805b00c3 0x11c01e868b00ba))) (q (q (w 0xa2c01c81a5033a 0x1b74379877f1622 0x2403f8a0f1426 0xc40068073061e) (w 0x1f4026804301d2 0x114302802480f3 0x23c04a8637003a 0xc4019837b01ce)) (q (w 0x1540388029006a 0x18c2b44025805e 0x18fc31b83750c0a 0x117404a801c80c7) (w 0x18c01240838052 0xa401a80310066 0x15c017805500e2 0xa401a87ed0106))))) (q (q (q (q (w 0xa2c0d28b110072 0x960048031061e 0x9202bc3431795 0xfc588803d00d6) (w 0xc3c01480570012 0x142012c03100e6 0x2e2c019805d01aa 0x15401f8071006a)) (q (w 0xa401780f90072 0x85a028c0090062 0x1440d2825d03ce 0xc3c0048055005e) (w 0x1e044e080290062 0x68c01e806a80a3 0x18e0dd806a80bb 0xe40e781b100c1))) (q (q (w 0x188402d805d00c6 0x1c4c36186db00a2 0x11c02b80250e32 0x1bec18780090052) (w 0x1c9c3f687890eca 0xc4006807300f2 0xd403e804d0086 0x134345807f01d2)) (q (w 0xdc0ce8020804b 0x1dfc2bd85df1716 0xcc50786dd0de6 0x15aa010c02f00aa) (w 0x843b2878906f2 0x18c22e800900aa 0xa4032801d008a 0xe4038868b012a)))) (q (q (q (w 0xfc0128047057e 0x34039807f006a 0x13402180e90062 0x43c655402180fa) (w 0xde189804a804b 0x13c01d80950071 0x13434780208087 0x11634b804c8043)) (q (w 0x11ba025c6990099 0x2a8412380bd002e 0x14c52287ad0e9a 0x3c004804b0062) (w 0x4c02280350a0a 0x5e01080e9004e 0x13e026861700e9 0x5e07480170096))) (q (q (w 0x2f43ee869b00a5 0x2b140078a410af6 0xfc27e86690f5a 0xa42f18013009a) (w 0x3a40048027002e 0x25402340518042 0x144000806500b7 0x446464051802e)) (q (w 0x3c01880431366 0x9c00b80290bc6 0x4601080e90012 0x4402ec69b0099) (w 0x254032401180a2 0x5c008800100a3 0x16bc5a24011808e 0xe40008be480c3))))))))) (q (q (q (q (q (w 0x2c0eb801d00c2 0x3c026803f17da 0x141433487ad0e9a 0x9c00b80290bc6) (w 0x4401a80130012 0x186023802101d2 0xc4201805b0071 0x75c00e800f00c2)) (q (w 0xa40088013006a 0x3a40048027002e 0x15bc34340118042 0x5e01085f68027) (w 0x8a030c0210671 0x8401340238042 0x1e0108006804f 0x7a010c02100f5))) (q (q (w 0x7e22e80810732 0x103c1c68447074d 0x10cc00a830680c7 0x8c400f406b89f2) (w 0x13e45208a851506 0x1e9c36d87af154e 0x643d68ac50af6 0x16c00e401f8bc6)) (q (w 0x294c01c806b003e 0x1eb43d78ac5154e 0xc01485e30032 0x9c01f800f0b72) (w 0x9f4002401f86e6 0x1c4023800709ba 0x1b6c2bd819d00b7 0x31443d687a7158a)))) (q (q (q (w 0x7c02a802f005a 0xfc27c800f0012 0x3a401a8027009a 0x16c0018022803f) (w 0x1e9c0d2819d0db6 0xc40298a45048e 0x13e40078009003e 0xd4013804d007e)) (q (w 0xb34023401f81d2 0x17a001c0030c42 0x27840868111034a 0x1c26e827d00e6) (w 0x13e40198071008e 0xbc01a8027007e 0x1eb43d387170db6 0x2400f8003005a))) (q (q (w 0x13401f84f9001e 0xe0748035004e 0x2c00e8a6d0081 0x7e01984bd0972) (w 0x13a011c0450005 0x8e011804b01d2 0x148414880690b01 0x19a016c209034a)) (q (w 0x54031404187ee 0xe40008bc70dae 0x178c008846b001e 0x9c01180290012) (w 0x840038059012a 0x2b1436d876b0036 0x643d687a70f62 0x178c026803f09f2))))) (q (q (q (q (w 0x11c01480270012 0x17407480350046 0x15c42b784888003 0x104401540078356) (w 0xe0c31f8605006e 0x1c5c2f1803315ba 0x943d78aa70f5a 0x1b0c03b806f007e)) (q (w 0x1ecc36080570f4e 0x8c014800f1366 0x9c00080530062 0xfd4020401581d2) (w 0x2a9c5e88c470822 0x9c4d987af0f02 0xc40118029001e 0x335a00cc00101d2))) (q (q (w 0x89c0f185c1000a 0x21c00f84890a42 0x5412980190c0a 0xc008802f002e) (w 0x29c3d787810e2e 0x2b142f18579072e 0xfc01280610f5a 0x1e9c361807700de)) (q (w 0x1ecc360807300ae 0xa400780091366 0x402980310046 0x173a002c0e9004e) (w 0x9bc5e2833f00da 0x143108c1f000e 0xf401c801100e6 0x6940ce81990806)))) (q (q (q (w 0x1c5c14680a70516 0x1dc037800300a6 0x2b142f18579072e 0x9c00489b30f5a) (w 0xc40118029001e 0x14413e800101d2 0x3c00484030072 0xa401380010062)) (q (w 0xe02380e90046 0xaa423f8bbf0025 0xe6405d8049067e 0x15e42f5819d072e) (w 0x1c5c361802d0af6 0x1eb43d384bd158a 0x1942f189b30042 0xfc60a80110012))) (q (w 0x14c0198073009a 0x741558029004e 0x2c01e80230086 0xe402380310582) (w 0x400780030076 0x11c13a800d01d2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h64 h89 h107 h114 h115 h122 h125 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450073 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3938,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1051 u69 69),Z1886,Z2806⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4008,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u89 Z1258 89) 121),(R Z2165 u105 105),(R u128 Z3246 128)⟩,⟨⟨Z576,Z4076,Z576,Z576⟩,(R u89 Z1460 89),Z2339,Z3514⟩,⟨⟨Z766,(R Z4148 u114 114),Z766,Z766⟩,(R Z1612 u64 64),(R Z2567 u58 58),Z3806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3956,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R u115 Z2843 115)⟩,⟨⟨(R u65 Z405 65),Z4024,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u89 Z1350 89),Z2230,(R u128 Z3303 128)⟩,⟨⟨(R Z627 u69 69),Z4093,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1496,Z2366,Z3591⟩,⟨Z858,Z1705,Z2665,Z3864⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,(R u71 Z1144 71),(R u71 Z1993 71),(R u128 Z2890 128)⟩,⟨⟨Z454,(R Z4041 u114 114),Z454,Z454⟩,Z1387,Z2264,Z3339⟩,⟨⟨(R u70 Z677 70),Z4111,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1535,Z2394,Z3656⟩,⟨(R u115 Z939 115),(R u115 Z1778 115),(R (R Z2725 u49 49) u61 61),Z3904⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3990,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1184,Z2043,(R u128 Z3096 128)⟩,⟨⟨(R Z526 u107 107),Z4059,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1414,(R (R Z2302 u41 41) u61 61),Z3415⟩,⟨⟨(R u71 Z726 71),(R Z4129 u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2444,Z3746⟩,⟨Z1003,Z1839,Z2762,(R Z3920 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1057,Z1895,Z2820⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4012,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R Z2169 u122 122),(R u128 Z3291 128)⟩,⟨⟨Z580,(R Z4080 u107 107),Z580,Z580⟩,(R u89 Z1471 89),Z2343,Z3522⟩,⟨⟨Z790,(R Z4152 u114 114),Z790,Z790⟩,Z1640,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3827⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3960 u107 107),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u70 Z1950 70),Z2847⟩,⟨⟨Z424,Z4029,Z424,Z424⟩,(R Z1373 u123 123),Z2235,(R u128 Z3314 128)⟩,⟨⟨(R u6 Z644 6),Z4098,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1509,Z2374,Z3616⟩,⟨Z873,Z1716,(R u115 Z2680 115),Z3874⟩⟩,⟨⟨⟨Z190,Z3978,Z190,Z190⟩,(R u71 Z1152 71),(R u71 Z2002 71),(R u128 Z2903 128)⟩,⟨⟨Z466,Z4046,Z466,Z466⟩,Z1391,Z2268,Z3372⟩,⟨⟨(R u7 Z688 7),Z4115,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1539,Z2416,Z3670⟩,⟨Z962,Z1810,(R (R Z2748 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3994,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,Z2063,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z540,Z4063,Z540,Z540⟩,Z1418,(R (R Z2323 u105 105) u125 125),Z3433⟩,⟨⟨(R u71 Z732 71),(R Z4133 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,(R Z2459 u64 64),Z3761⟩,⟨Z1019,Z1849,Z2768,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2834⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4016,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R Z2192 u41 41),(R u128 Z3295 128)⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,Z1485,Z2357,Z3546⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4161,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R u65 Z1673 65),Z2647,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2859⟩,⟨⟨Z433,Z4033,Z433,Z433⟩,Z1378,Z2240,Z3318⟩,⟨⟨Z656,Z4102,Z656,Z656⟩,Z1523,Z2383,Z3620⟩,⟨Z898,(R Z1742 u114 114),Z2690,Z3878⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3982,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,Z2011,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z473,Z4050,Z473,Z473⟩,Z1395,(R Z2272 u107 107),Z3378⟩,⟨⟨(R u7 Z701 7),Z4120,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1550,(R Z2429 u107 107),Z3713⟩,⟨Z975,Z1824,Z2753,Z3912⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3998,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1213,(R (R Z2140 u41 41) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z553,(R Z4067 u107 107),Z553,Z553⟩,Z1422,(R (R Z2328 u105 105) u125 125),Z3446⟩,⟨⟨Z746,Z4138,Z746,Z746⟩,Z1586,(R u128 Z2467 128),Z3775⟩,⟨Z1031,Z1854,Z2783,Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R u70 Z1086 70),(R u6 Z1925 6),(R u115 Z2838 115)⟩,⟨⟨(R u1 Z373 1),Z4020,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u89 Z1303 89),Z2226,(R u128 Z3299 128)⟩,⟨⟨Z616,Z4089,Z616,Z616⟩,Z1491,Z2361,Z3568⟩,⟨⟨Z845,Z4165,Z845,Z845⟩,Z1696,Z2661,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R u7 Z1974 7),(R Z2881 u64 64)⟩,⟨⟨Z442,Z4037,Z442,Z442⟩,Z1382,Z2260,Z3331⟩,⟨⟨(R u70 Z668 70),(R Z4106 u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1529,Z2388,Z3645⟩,⟨(R u115 Z931 115),Z1746,Z2700,Z3900⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3986,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1174,Z2023,Z3052⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1408,Z2291,Z3385⟩,⟨⟨(R u71 Z717 71),(R Z4124 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1567,(R Z2434 u107 107),Z3721⟩,⟨Z999,Z1829,Z2757,Z3916⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4002 u114 114),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u89 Z1251 89) 121),Z2156,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z567,Z4072,Z567,Z567⟩,(R (R Z1451 u25 25) u61 61),Z2332,Z3500⟩,⟨⟨Z755,Z4143,Z755,Z755⟩,Z1604,(R (R Z2562 u49 49) u58 58),Z3782⟩,⟨Z1039,(R Z1874 u5 5),(R Z2801 u114 114),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1053 u69 69),Z1889,Z2808⟩,⟨⟨Z315,Z4009,Z315,Z315⟩,(R u121 (R u89 Z1260 89) 121),(R (R Z2166 u105 105) u122 122),(R u128 Z3247 128)⟩,⟨⟨Z577,Z4077,Z577,Z577⟩,(R u89 Z1465 89),Z2340,Z3515⟩,⟨⟨Z771,(R Z4149 u114 114),Z771,Z771⟩,(R Z1613 u64 64),(R u115 Z2627 115),Z3820⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3957,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1944 70),(R u115 Z2844 115)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),(R Z4025 u114 114),(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1353,Z2231,(R u128 Z3307 128)⟩,⟨⟨(R u6 Z635 6),Z4094,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1497,Z2367,Z3596⟩,⟨Z860,Z1707,Z2666,Z3866⟩⟩,⟨⟨⟨Z187,Z3975,Z187,Z187⟩,(R u71 Z1146 71),(R u71 Z1997 71),(R u128 Z2894 128)⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,Z1388,Z2265,Z3341⟩,⟨⟨(R u70 Z679 70),Z4112,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1536,Z2410,Z3658⟩,⟨(R u115 Z942 115),(R u115 Z1784 115),Z2729,Z3905⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3991,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1190,Z2049,(R u128 Z3097 128)⟩,⟨⟨Z527,Z4060,Z527,Z527⟩,Z1415,Z2304,Z3417⟩,⟨⟨(R u71 Z727 71),(R Z4130 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2450,Z3756⟩,⟨Z1004,Z1846,Z2764,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1060 6),(R Z1900 u69 69),Z2821⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4013,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u59 Z2180 59),(R u128 Z3292 128)⟩,⟨⟨Z584,Z4081,Z584,Z584⟩,(R Z1478 u125 125),Z2345,Z3524⟩,⟨⟨Z791,Z4158,Z791,Z791⟩,(R u1 Z1644 1),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),(R u70 Z1951 70),(R u115 Z2849 115)⟩,⟨⟨Z427,Z4030,Z427,Z427⟩,Z1375,Z2236,(R u128 Z3315 128)⟩,⟨⟨(R u6 Z648 6),Z4099,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1510,Z2379,Z3617⟩,⟨Z882,Z1721,(R u115 Z2681 115),Z3875⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3979,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R u71 Z2003 71),Z2908⟩,⟨⟨Z468,Z4047,Z468,Z468⟩,Z1392,Z2269,Z3373⟩,⟨⟨(R u7 Z691 7),(R Z4116 u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1540,Z2418,Z3708⟩,⟨Z963,Z1811,(R Z2750 u125 125),Z3909⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3995 u107 107),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1200,Z2117,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z550,Z4064,Z550,Z550⟩,Z1419,(R (R Z2325 u105 105) u125 125),Z3434⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,Z1581,(R Z2460 u64 64),Z3762⟩,⟨Z1022,Z1850,Z2770,(R Z3925 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),(R u6 Z1920 6),Z2835⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4017,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1295 u58 58),Z2223,(R u128 Z3296 128)⟩,⟨⟨(R Z602 u5 5),Z4086,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1487,Z2358,Z3563⟩,⟨⟨(R u65 Z830 65),Z4162,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2658,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3965 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1967 7),Z2865⟩,⟨⟨Z434,Z4034,Z434,Z434⟩,Z1379,Z2241,Z3319⟩,⟨⟨(R u70 Z661 70),(R Z4103 u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,Z2385,Z3632⟩,⟨Z919,(R Z1743 u114 114),Z2691,Z3879⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3983,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z2016,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z474,Z4051,Z474,Z474⟩,Z1405,(R Z2274 u107 107),Z3380⟩,⟨⟨(R u7 Z704 7),Z4121,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1564,(R Z2430 u107 107),Z3715⟩,⟨Z976,Z1825,Z2754,Z3913⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3999,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1214,(R (R Z2141 u41 41) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z557,Z4068,Z557,Z557⟩,Z1423,Z2329,Z3456⟩,⟨⟨Z749,Z4139,Z749,Z749⟩,Z1587,(R u128 Z2473 128),Z3776⟩,⟨Z1032,Z1860,Z2787,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3953,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z396 65),Z4021,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),Z2227,(R u128 Z3300 128)⟩,⟨⟨Z619,Z4090,Z619,Z619⟩,Z1492,Z2362,Z3569⟩,⟨⟨Z849,Z4166,Z849,Z849⟩,Z1698,Z2662,Z3861⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,(R u7 Z1130 7),(R u7 Z1976 7),(R Z2883 u64 64)⟩,⟨⟨Z443,(R Z4038 u107 107),Z443,Z443⟩,Z1384,Z2261,Z3333⟩,⟨⟨(R u70 Z670 70),Z4108,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1530,Z2389,Z3652⟩,⟨(R u115 Z933 115),(R Z1769 u51 51),Z2703,Z3901⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3987,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1176,Z2025,(R u59 Z3062 59)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,Z1409,(R (R Z2297 u41 41) u61 61),Z3386⟩,⟨⟨(R u71 Z720 71),(R (R Z4125 u107 107) u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1569,Z2435,Z3733⟩,⟨Z1000,Z1833,Z2758,Z3917⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4005,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u89 Z1252 89) 121),Z2158,Z3211⟩,⟨⟨Z569,Z4073,Z569,Z569⟩,(R (R Z1453 u25 25) u61 61),Z2333,Z3509⟩,⟨⟨Z758,Z4144,Z758,Z758⟩,(R Z1609 u64 64),(R (R Z2563 u49 49) u58 58),Z3783⟩,⟨Z1043,(R Z1875 u5 5),(R Z2802 u114 114),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1055 u69 69),Z1890,Z2809⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4010,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 (R u89 Z1261 89) 121),(R (R Z2167 u105 105) u122 122),Z3257⟩,⟨⟨Z578,Z4078,Z578,Z578⟩,(R u89 Z1466 89),Z2341,Z3517⟩,⟨⟨Z786,(R Z4150 u114 114),Z786,Z786⟩,(R u128 Z1617 128),(R u115 Z2639 115),Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3958,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1946 70),(R u115 Z2845 115)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z4027,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u89 Z1359 89),Z2233,(R u128 Z3308 128)⟩,⟨⟨(R u6 Z638 6),(R Z4095 u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1499,Z2368,Z3613⟩,⟨Z863,Z1710,(R u115 Z2678 115),Z3868⟩⟩,⟨⟨⟨Z188,Z3976,Z188,Z188⟩,(R u71 Z1148 71),(R u71 Z1999 71),(R u128 Z2896 128)⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,Z1389,Z2266,Z3352⟩,⟨⟨Z682,(R Z4113 u107 107),Z682,Z682⟩,Z1537,Z2411,Z3661⟩,⟨Z945,(R Z1794 u107 107),Z2736,Z3906⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3992,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1193,Z2061,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,Z1416,Z2306,Z3427⟩,⟨⟨(R u71 Z729 71),(R Z4131 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,(R Z2456 u64 64),Z3759⟩,⟨Z1011,Z1847,Z2765,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),(R Z1901 u69 69),(R Z2832 u51 51)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4014,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2188,(R u128 Z3293 128)⟩,⟨⟨Z590,Z4082,Z590,Z590⟩,Z1481,Z2351,Z3531⟩,⟨⟨(R u1 Z795 1),Z4159,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1647 1),(R (R u115 Z2645 115) u123 123),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),Z1952,(R u115 Z2850 115)⟩,⟨⟨Z428,Z4031,Z428,Z428⟩,Z1376,Z2237,(R u128 Z3316 128)⟩,⟨⟨(R u6 Z650 6),Z4100,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,Z2381,Z3618⟩,⟨(R Z895 u114 114),Z1724,(R u115 Z2682 115),Z3876⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3980,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u71 Z2004 71),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,Z1393,(R Z2270 u107 107),Z3375⟩,⟨⟨(R u7 Z694 7),Z4118,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1541,Z2422,Z3710⟩,⟨Z972,Z1812,(R (R Z2751 u113 113) u125 125),Z3910⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3996 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1207,Z2128,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z551,Z4065,Z551,Z551⟩,Z1420,(R Z2326 u125 125),Z3437⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,Z1584,(R Z2461 u64 64),Z3763⟩,⟨(R Z1025 u5 5),Z1851,Z2771,(R Z3926 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3949,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),(R u6 Z1923 6),Z2836⟩,⟨⟨Z368,Z4018,Z368,Z368⟩,(R u89 Z1298 89),Z2224,(R u128 Z3297 128)⟩,⟨⟨Z610,Z4087,Z610,Z610⟩,Z1488,Z2359,Z3564⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4163,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R (R Z1687 u105 105) u113 113),Z2659,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3966 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1126 7),(R u7 Z1968 7),Z2869⟩,⟨⟨Z437,Z4035,Z437,Z437⟩,Z1380,Z2242,Z3320⟩,⟨⟨(R u70 Z664 70),Z4104,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,Z2386,Z3641⟩,⟨(R u115 Z928 115),(R Z1744 u114 114),Z2693,Z3881⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3984,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1170,Z2019,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z481,Z4052,Z481,Z481⟩,Z1406,Z2276,Z3382⟩,⟨⟨(R u7 Z706 7),Z4122,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1565,(R Z2431 u107 107),Z3716⟩,⟨Z977,Z1827,Z2755,Z3914⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4000,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u89 Z1246 89) 121),(R Z2143 u58 58),(R u128 Z3198 128)⟩,⟨⟨Z562,Z4069,Z562,Z562⟩,Z1428,Z2330,Z3472⟩,⟨⟨Z751,(R Z4140 u114 114),Z751,Z751⟩,Z1595,Z2483,Z3778⟩,⟨Z1034,Z1866,Z2788,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3954,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2840⟩,⟨⟨(R u65 Z399 65),(R Z4022 u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,Z2228,(R u128 Z3301 128)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1493,Z2363,Z3570⟩,⟨⟨Z854,Z4167,Z854,Z854⟩,Z1699,Z2663,Z3862⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,(R u71 Z1139 71),(R u7 Z1978 7),(R Z2884 u64 64)⟩,⟨⟨Z446,Z4039,Z446,Z446⟩,Z1385,Z2262,Z3335⟩,⟨⟨(R u70 Z674 70),Z4109,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1533,Z2390,Z3653⟩,⟨Z935,(R Z1772 u51 51),(R (R Z2721 u49 49) u61 61),Z3902⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3988,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,Z2028,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z522 u107 107),(R Z4056 u114 114),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1410,(R (R Z2299 u41 41) u61 61),Z3388⟩,⟨⟨(R u71 Z721 71),(R Z4127 u107 107),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1570,Z2436,Z3735⟩,⟨Z1001,Z1834,Z2759,Z3918⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4006,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1255 89) 121),Z2161,Z3231⟩,⟨⟨Z574,Z4074,Z574,Z574⟩,(R u89 Z1455 89),Z2335,Z3510⟩,⟨⟨Z760,Z4145,Z760,Z760⟩,(R Z1610 u64 64),(R (R Z2565 u49 49) u58 58),Z3801⟩,⟨Z1045,Z1883,(R Z2804 u114 114),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1056 u69 69),Z1892,Z2810⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4011,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u89 Z1263 89),(R (R Z2168 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z579,Z4079,Z579,Z579⟩,Z1468,Z2342,Z3519⟩,⟨⟨Z789,(R Z4151 u114 114),Z789,Z789⟩,Z1634,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3959 u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u70 Z1949 70),Z2846⟩,⟨⟨Z421,Z4028,Z421,Z421⟩,(R u89 Z1362 89),Z2234,(R u128 Z3309 128)⟩,⟨⟨(R u6 Z642 6),Z4097,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1500,Z2372,Z3615⟩,⟨Z868,Z1715,(R u115 Z2679 115),Z3873⟩⟩,⟨⟨⟨Z189,Z3977,Z189,Z189⟩,(R u71 Z1150 71),(R u71 Z2000 71),(R u128 Z2900 128)⟩,⟨⟨Z463,Z4045,Z463,Z463⟩,Z1390,Z2267,Z3353⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1538,Z2412,Z3663⟩,⟨Z951,Z1799,(R (R Z2747 u113 113) u125 125),Z3907⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3993,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,Z2062,Z3158⟩,⟨⟨Z533,Z4062,Z533,Z533⟩,Z1417,Z2317,Z3432⟩,⟨⟨(R u71 Z730 71),Z4132,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,(R Z2458 u64 64),Z3760⟩,⟨Z1013,Z1848,Z2766,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1067 6),(R u6 Z1912 6),(R u115 Z2833 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4015,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1293 u25 25) u58 58),(R u59 Z2189 59),(R u128 Z3294 128)⟩,⟨⟨Z596,(R Z4083 u114 114),Z596,Z596⟩,Z1482,Z2356,Z3545⟩,⟨⟨(R u1 Z798 1),Z4160,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1670 65),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z1958,Z2856⟩,⟨⟨Z431,Z4032,Z431,Z431⟩,Z1377,Z2238,Z3317⟩,⟨⟨(R u6 Z653 6),Z4101,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,Z2382,Z3619⟩,⟨(R Z896 u114 114),Z1730,(R u115 Z2683 115),Z3877⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3981,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),Z2005,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,Z1394,(R Z2271 u107 107),Z3376⟩,⟨⟨(R u7 Z700 7),Z4119,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1547,Z2424,Z3712⟩,⟨Z973,Z1820,(R (R Z2752 u113 113) u125 125),Z3911⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3997,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1210,(R (R Z2138 u41 41) u58 58),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z552,Z4066,Z552,Z552⟩,Z1421,(R (R Z2327 u105 105) u125 125),Z3443⟩,⟨⟨Z745,Z4137,Z745,Z745⟩,Z1585,(R u128 Z2464 128),Z3764⟩,⟨(R Z1027 u5 5),Z1852,Z2782,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1079,(R u6 Z1924 6),(R u115 Z2837 115)⟩,⟨⟨(R u1 Z370 1),Z4019,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u89 Z1301 89),Z2225,(R u128 Z3298 128)⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,Z1490,Z2360,Z3566⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4164,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1693,Z2660,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R u7 Z1973 7),(R Z2880 u64 64)⟩,⟨⟨Z440,Z4036,Z440,Z440⟩,Z1381,Z2243,Z3321⟩,⟨⟨(R u70 Z667 70),Z4105,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,Z2387,Z3642⟩,⟨Z929,(R Z1745 u114 114),(R Z2699 u114 114),Z3896⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3985,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1172,Z2022,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z484,(R Z4053 u107 107),Z484,Z484⟩,Z1407,Z2278,Z3384⟩,⟨⟨(R u71 Z714 71),(R Z4123 u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,(R Z2433 u107 107),Z3719⟩,⟨Z998,Z1828,Z2756,Z3915⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4001 u114 114),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u89 Z1249 89) 121),Z2154,(R u128 Z3200 128)⟩,⟨⟨Z564,(R Z4070 u114 114),Z564,Z564⟩,(R (R Z1450 u25 25) u61 61),Z2331,Z3495⟩,⟨⟨Z752,Z4142,Z752,Z752⟩,Z1598,Z2560,Z3780⟩,⟨Z1037,Z1869,(R Z2800 u114 114),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3955,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1940 70),Z2841⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z4023,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u89 Z1349 89),Z2229,(R u128 Z3302 128)⟩,⟨⟨Z625,(R Z4092 u107 107),Z625,Z625⟩,Z1494,Z2365,Z3589⟩,⟨Z856,Z1701,Z2664,Z3863⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,(R u71 Z1142 71),(R u71 Z1988 71),(R Z2885 u64 64)⟩,⟨⟨Z451,Z4040,Z451,Z451⟩,Z1386,Z2263,Z3337⟩,⟨⟨(R u70 Z676 70),Z4110,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2392,Z3654⟩,⟨(R u115 Z937 115),(R u115 Z1775 115),(R (R Z2722 u49 49) u61 61),Z3903⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3989,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,Z2042,(R u128 Z3095 128)⟩,⟨⟨(R Z524 u107 107),Z4058,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1411,(R Z2300 u61 61),Z3412⟩,⟨⟨(R u71 Z723 71),(R Z4128 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2442,Z3737⟩,⟨Z1002,Z1837,Z2760,(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4007,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1257 89) 121),(R (R Z2164 u105 105) u122 122),(R u128 Z3245 128)⟩,⟨⟨Z575,Z4075,Z575,Z575⟩,(R u89 Z1459 89),Z2337,Z3512⟩,⟨⟨Z761,Z4146,Z761,Z761⟩,(R Z1611 u64 64),(R (R Z2566 u49 49) u58 58),Z3803⟩,⟨Z1048,Z1884,(R Z2805 u114 114),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
