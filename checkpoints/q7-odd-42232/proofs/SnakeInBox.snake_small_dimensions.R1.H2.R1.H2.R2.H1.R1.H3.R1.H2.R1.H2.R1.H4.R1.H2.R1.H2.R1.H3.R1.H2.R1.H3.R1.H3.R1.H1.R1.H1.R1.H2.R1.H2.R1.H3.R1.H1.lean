import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 16644866148) (lf 17314136068) (lf 17314136068)) (lf 93696104730988573316399126) (lf 12986944728738600517664) (lf 3162383)) (node (lf 12147925139) (lf 4094042145) (lf 131407143297191) (lf 3457353)) (node (lf 123705863938201) (lf 1663051) (lf 8523735147) (lf 3506557)) (node (lf 4094009381) (lf 52232641470535) (lf 68727329366077) (lf 10200875032))) (node (node (lf 1613957) (lf 3825655833) (lf 1859683) (lf 3178789)) (node (lf 100615985488019) (lf 55530505183301) (lf 7047028777) (lf 3440987)) (node (lf 55528357437477) (lf 14027432133) (lf 7449976913) (lf 327685)) (node (lf 16040583343) (lf 999917328870719638) (lf 1153060609606910140) (lf 15033172008))) (node (node (lf 1207006484530069508) (lf 1414164371881738282) (lf 59930162274341) (lf 3375413)) (node (lf 84628054252200188107210760) (lf 118210990497987) (lf 9224444023324234301610) (lf 3424615)) (node (lf 1324114368224616454) (lf 8781650092566125297862) (lf 974899) (lf 1187847)) (node (lf 12282388627) (lf 15101305037) (lf 141304358887615) (lf 139650057355316))) (node (node (lf 401425) (lf 138551150149788) (lf 1062975421309026468) (lf 3375425)) (node (lf 12684861589) (lf 99135754527527676485877828) (lf 68726792429645) (lf 3391859)) (node (lf 89464347826477860678582280) (lf 1728707) (lf 8523800679) (lf 17046757502)) (node (lf 101716973625493) (lf 140202833862863) (lf 3195139) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 105015642841255) (lf 123710025212113) (lf 3178773)) (node (lf 12147990677) (lf 1441185969645944864) (lf 1071984270166769830) (lf 3195211)) (node (lf 1008894837687255184) (lf 128656552321218) (lf 131407411994831) (lf 3408255)) (node (lf 12684992677) (lf 103366625961301253300994070) (lf 1711436585662906428) (lf 117657945423896))) (node (node (lf 319495) (lf 31339638497305) (lf 15504023779) (lf 3162407)) (node (lf 6715326495144419672198) (lf 125907571876035) (lf 136904835899593) (lf 3440993)) (node (lf 10773348923201055662084) (lf 15906480325) (lf 1657385143260479568) (lf 12214902838)) (node (lf 401453) (lf 53332287234073) (lf 2089087) (lf 2031656))) (node (node (lf 918828892453732484) (lf 1024061) (lf 107598678058756990325784612) (lf 3522869)) (node (lf 101715631349911) (lf 127008023060679) (lf 7315742821) (lf 3359083)) (node (lf 127005875298467) (lf 6510223437) (lf 13651122103079349665842) (lf 12080021511)) (node (lf 64324987297813) (lf 139103322218653) (lf 1153061709118554334) (lf 125356540198966))) (node (node (lf 1450129) (lf 1040447) (lf 108203214782563847118798918) (lf 3506497)) (node (lf 10805829783) (lf 99135754527527676485861384) (lf 130307900350637) (lf 3228021)) (node (lf 163834346438699) (lf 14832787653) (lf 7986798647) (lf 12080021521)) (node (lf 846776247694688404) (lf 1144037465621446862) (lf 3350935) (lf 128657222615126)))) (node (node (node (node (lf 1089541) (lf 139653681234026) (lf 1089541) (lf 1089541)) (lf 855785096552530070) (lf 141302345474257) (lf 3375385)) (node (lf 1252047977019793414) (lf 13624713411) (lf 57731273498697) (lf 3408215)) (node (lf 15235063971) (lf 7315497035) (lf 140203773452495) (lf 3539327)) (node (lf 11879702695) (lf 103367511432038389123694614) (lf 141304224768237) (lf 128653061865496))) (node (node (lf 1368199) (lf 136901614297241) (lf 15772475619) (lf 3408169)) (node (lf 7896026205551422750854) (lf 125907840344261) (lf 59930564976683) (lf 3539297)) (node (lf 125906229436579) (lf 14966989007) (lf 1657385142991847472) (lf 15301640197)) (node (lf 1466419) (lf 778333) (lf 1720444884563640382) (lf 109963242962996))) (node (node (lf 1695879) (lf 4094074925) (lf 128108474425509) (lf 3473719)) (node (lf 720660063086346376) (lf 7896134315035445444742) (lf 68726792478821) (lf 3375473)) (node (lf 1035927981531652230) (lf 123709085556937) (lf 1859795) (lf 14362001415)) (node (lf 93091568007182266614972436) (lf 1826911) (lf 1148555359906676926) (lf 138550679928886))) (node (node (lf 12013723795) (lf 140200551833759) (lf 108203214782563847118569510) (lf 3195205)) (node (lf 14966579351) (lf 128106595147913) (lf 139104127590573) (lf 3449251)) (node (lf 95669055742114) (lf 14765670596) (lf 140754200363192) (lf 14362001425)) (node (lf 30239992635415) (lf 1144036915261587614) (lf 3514795) (lf 125359358771296)))) (node (node (node (lf 565253) (lf 1515577) (lf 1013431976714698912) (lf 3490073)) (node (lf 118207768879251) (lf 15235342531) (lf 57731273269289) (lf 3539287)) (node (lf 12013887651) (lf 7315628109) (lf 1076488969238724782) (lf 139269)) (node (lf 12819226795) (lf 122060220809414) (lf 141304224653501) (lf 12080021544))) (node (node (lf 900799099506311300) (lf 4228358187) (lf 15772442787) (lf 3522857)) (node (lf 48930482233367) (lf 1630279) (lf 131407546245291) (lf 3457381)) (node (lf 1026919682161262724) (lf 16040714443) (lf 958547) (lf 16912449541)) (node (lf 12282405043) (lf 1810525) (lf 141304358985967) (lf 126455917625396))) (node (node (lf 927837191354318982) (lf 139100905971885) (lf 130307497435301) (lf 3391803)) (node (lf 828750302635262088) (lf 8486466157489704943750) (lf 7315693645) (lf 3482023)) (node (lf 89462576903014139050622984) (lf 1008921229187940496) (lf 8389566565) (lf 15704342535)) (node (lf 101716973740181) (lf 8523604055) (lf 141304224751841) (lf 125357748158536))) (node (node (lf 151734215417860) (lf 139650795946142) (lf 131407277777095) (lf 3342663)) (node (lf 6509830169) (lf 936859236700815496) (lf 1135037413930401964) (lf 3391869)) (node (lf 7315234859) (lf 14765555860) (lf 16980599019) (lf 15704342545)) (node (lf 93696104730989123407855654) (lf 53332689952801) (lf 3195149) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 105015777091751) (lf 12986944728738600452128) (lf 3211535)) (node (lf 99516339658901) (lf 11806195463340117327904) (lf 1071984270166999238) (lf 3490121)) (node (lf 725166411895472272) (lf 7181279307) (lf 8523735143) (lf 3539325)) (node (lf 11611234469) (lf 52232641470487) (lf 68727329235005) (lf 98966247473176))) (node (node (lf 1105927) (lf 31339772715033) (lf 6913040483) (lf 3195173)) (node (lf 118208171532435) (lf 1459208065542299652) (lf 136904835916005) (lf 3318163)) (node (lf 55528894308389) (lf 14832771277) (lf 7449976881) (lf 1089576)) (node (lf 8781505959783715651750) (lf 53332287348809) (lf 1153060609606779068) (lf 15301640232))) (node (node (lf 1417373) (lf 1548349) (lf 107598678076773038304280644) (lf 3391797)) (node (lf 84628054252200188107194376) (lf 127007083520195) (lf 9224435015574619766954) (lf 3457383)) (node (lf 1324114369164140550) (lf 1712209) (lf 811091) (lf 1105937)) (node (lf 819754100241744018) (lf 16980386013) (lf 141304358756543) (lf 109963377180726))) (node (node (lf 663569) (lf 138551150084252) (lf 1062977070777794724) (lf 3408193)) (node (lf 14832345237) (lf 99135754491495030974873608) (lf 68726792429613) (lf 3424627)) (node (lf 89464347826477860678565896) (lf 1728659) (lf 8523800663) (lf 10200743953)) (node (lf 846777897163571364) (lf 140202833862815) (lf 3219847) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 100617327796375) (lf 141302345490653) (lf 3227925)) (node (lf 6641530511650192507012) (lf 1441185969377509408) (lf 1071983720075411622) (lf 3178833)) (node (lf 11208532131) (lf 1679437) (lf 131407411994799) (lf 3441023)) (node (lf 15906218149) (lf 103367511432038939215151126) (lf 1711436585126035516) (lf 123155503644696))) (node (node (lf 581639) (lf 3825541145) (lf 15772459235) (lf 3211559)) (node (lf 7895918115861830975622) (lf 13758931139) (lf 128108541542600) (lf 3473761)) (node (lf 10773348927599370608644) (lf 15906611405) (lf 1657385143260479536) (lf 13422362629)) (node (lf 401449) (lf 1549291054346977304) (lf 69826975227999) (lf 16912449576))) (node (node (lf 18119524358) (lf 4094074925) (lf 107598678076773038304034852) (lf 3359031)) (node (lf 88520954912905) (lf 118211393151171) (lf 8389501035) (lf 3391851)) (node (lf 127005875364007) (lf 6510223433) (lf 2056419) (lf 12214255623)) (node (lf 93089501971846011145191444) (lf 16980353229) (lf 1153061709118554302) (lf 126456051843126))) (node (node (lf 1712273) (lf 8523341879) (lf 108203214782563847118798886) (lf 3522881)) (node (lf 12819112095) (lf 128106595147973) (lf 139104127639757) (lf 3309941)) (node (lf 129204361732267) (lf 14832787605) (lf 7986667575) (lf 12214255633)) (node (lf 846777897163456660) (lf 1008928926440472734) (lf 3416479) (lf 16644751446)))) (node (node (node (node (lf 73733) (lf 16913465468) (lf 73733) (lf 73733)) (lf 828762948696850582) (lf 141302345474209) (lf 3408153)) (node (lf 10256777044238889312262) (lf 15235326147) (lf 57731273498665) (lf 3424599)) (node (lf 11476983971) (lf 5436448837) (lf 140203773452463) (lf 57349)) (node (lf 12819243183) (lf 122609976631495) (lf 141304224768221) (lf 16644243480))) (node (node (lf 1630343) (lf 136901614280857) (lf 15504007363) (lf 3424553)) (node (lf 1253401) (lf 15369576645) (lf 61030076801099) (lf 3375461)) (node (lf 125906229502117) (lf 16040730831) (lf 1657384043480219696) (lf 15435874309)) (node (lf 3691421747) (lf 761931) (lf 1720444884563509310) (lf 117659824472116))) (node (node (lf 1433759) (lf 8389107765) (lf 130307766132933) (lf 3506487)) (node (lf 828750302635278484) (lf 8486430125394151096454) (lf 59930565189677) (lf 3408241)) (node (lf 26940786663461) (lf 941365585509941392) (lf 1859763) (lf 15033171975)) (node (lf 93091568025196665124454420) (lf 6510338135) (lf 141304359002361) (lf 139650191573046))) (node (node (lf 14161207443) (lf 105015575691422) (lf 108203214782563297027211302) (lf 3342661)) (node (lf 14966841503) (lf 128107132035269) (lf 1135037413930598604) (lf 3187075)) (node (lf 128654538801323) (lf 14765670548) (lf 17181909176) (lf 15033171985)) (node (lf 34638307581975) (lf 1843297) (lf 3547567) (lf 126458870415456)))) (node (node (node (lf 1122437) (lf 3825655861) (lf 1153045214564941984) (lf 3522841)) (node (lf 100615985504407) (lf 14161633475) (lf 7047258185) (lf 3178841)) (node (lf 8338730055520019054755) (lf 13758980293) (lf 1144045712696787118) (lf 1187845)) (node (lf 16040452267) (lf 122060220809366) (lf 141304224522429) (lf 12214255656))) (node (node (lf 368657) (lf 516157) (lf 8634112179769926238370) (lf 3162411)) (node (lf 48932092846103) (lf 56630687899719) (lf 9224444023324234498250) (lf 3539301)) (node (lf 1026919682631049348) (lf 14966972615) (lf 958515) (lf 17046683653)) (node (lf 12148170915) (lf 6510321741) (lf 141304358985951) (lf 128654940913716))) (node (node (lf 1187857) (lf 139100905971869) (lf 1062977070778040516) (lf 3440955)) (node (lf 10805813397) (lf 1646665) (lf 7315693613) (lf 3506545)) (node (lf 89464347826477860678582308) (lf 1728595) (lf 8389566517) (lf 2031623)) (node (lf 103915996995733) (lf 123710025162959) (lf 141304291885280) (lf 126457259802696))) (node (node (lf 99516071190675) (lf 4228358193) (lf 131407277777063) (lf 3375433)) (node (lf 1297089471455625232) (lf 1044945627757707400) (lf 1135037413527748780) (lf 3416479)) (node (lf 3288703013) (lf 1761367) (lf 17114816747) (lf 2031633)) (node (lf 93696104730989123407855638) (lf 53332555800609) (lf 3244301) (lf 139653010145376))))) (node (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 105015777091735) (lf 12986944728738332016672) (lf 3244303)) (node (lf 10537345173) (lf 1441185969646010416) (lf 1071984270166999206) (lf 3539273)) (node (lf 1008894837821505680) (lf 181426532745291) (lf 69826438324327) (lf 3359103)) (node (lf 12684992683) (lf 52232641372183) (lf 1711436585663037532) (lf 100065759117336))) (node (node (lf 73735) (lf 3825639465) (lf 7181475939) (lf 3227941)) (node (lf 118209782145171) (lf 1459221259950268420) (lf 128108608659657) (lf 3375457)) (node (lf 55528894341157) (lf 15906513101) (lf 7449747505) (lf 12080021509)) (node (lf 3288703017) (lf 53332287348761) (lf 1139548160517701820) (lf 15435874344))) (node (node (lf 1679517) (lf 499765) (lf 107598678076773038304280612) (lf 3424565)) (node (lf 88520954929301) (lf 118211393167559) (lf 9224444022773874507946) (lf 3506535)) (node (lf 100617059360931) (lf 53331750395977) (lf 811059) (lf 10200743943)) (node (lf 1482805) (lf 15101304989) (lf 140204578824415) (lf 117659958689846))) (node (node (lf 1187977) (lf 1564735) (lf 1892455) (lf 3440961)) (node (lf 14832607389) (lf 99135754527523827993837576) (lf 139104127639781) (lf 3473779)) (node (lf 1400875) (lf 14430134467) (lf 8523800631) (lf 327697)) (node (lf 846777897163571348) (lf 140202699579599) (lf 3252619) (lf 125358687682646)))) (node (node (node (node (lf 1597603) (lf 16644915306) (lf 1597603) (lf 1597603)) (lf 105015642742935) (lf 141302345490641) (lf 3162391)) (node (lf 1237015) (lf 1441184869865881632) (lf 1908841) (lf 3211601)) (node (lf 11476967587) (lf 5436448843) (lf 140203773485263) (lf 3473791)) (node (lf 15906349229) (lf 103367511405016791359471638) (lf 14020088509751603462204) (lf 125354526933016))) (node (node (lf 1122439) (lf 101717107974297) (lf 15369789635) (lf 3227943)) (node (lf 7896026202252887867526) (lf 15369543875) (lf 136355080077512) (lf 3490145)) (node (lf 99517413499043) (lf 8707854109071898132676) (lf 13577299093589848621104) (lf 14362001413)) (node (lf 11879694480) (lf 1549287205854838808) (lf 69826438225983) (lf 17046683688))) (node (node (lf 1302663) (lf 8389107765) (lf 130307766132963) (lf 3408183)) (node (lf 101715631349909) (lf 127008023044291) (lf 7315742797) (lf 3441003)) (node (lf 819750800901554310) (lf 12396644407632368042000) (lf 2056403) (lf 12214919222)) (node (lf 93091568025198314593337380) (lf 16980353181) (lf 1153061709118423230) (lf 128655075131446))) (node (node (lf 10134659219) (lf 8523341879) (lf 108202919607636519910162470) (lf 3547567)) (node (lf 14966595743) (lf 110514274869385) (lf 139104127639725) (lf 3342709)) (node (lf 129204227498147) (lf 14161584277) (lf 141303956185273) (lf 12215001142)) (node (lf 1499191) (lf 1144037465621446814) (lf 3449251) (lf 138552827412566)))) (node (node (node (node (lf 172037) (lf 17047683198) (lf 172037) (lf 172037)) (lf 855785096552431766) (lf 141302345375905) (lf 3424537)) (node (lf 1252047979033059334) (lf 13624729795) (lf 7047274569) (lf 3473751)) (node (lf 12013854883) (lf 6241787981) (lf 1144045712696983758) (lf 1105925)) (node (lf 16040468655) (lf 122609976631447) (lf 141304224768189) (lf 138548666662936))) (node (node (lf 40134926082057) (lf 101717040857240) (lf 15504007331) (lf 3457321)) (node (lf 18143619768329) (lf 15369609413) (lf 13355938164705535475786) (lf 3391845)) (node (lf 810742502000967812) (lf 13893198023) (lf 974965) (lf 15704342533)) (node (lf 434227) (lf 778315) (lf 1720444884026638398) (lf 123157382692916))) (node (node (lf 1695903) (lf 8389107757) (lf 130307766132901) (lf 3522871)) (node (lf 828746454143238280) (lf 8486466154191170060422) (lf 68726792478765) (lf 3441009)) (node (lf 22542605918217) (lf 1008921229322190992) (lf 1728691) (lf 15301640199)) (node (lf 93091568025198314593222676) (lf 8523620447) (lf 141304359002337) (lf 117661166649416))) (node (node (lf 945853788350218387) (lf 139650796011694) (lf 128108608643271) (lf 3211591)) (node (lf 999903581619609750) (lf 128106595131529) (lf 1135037413930598572) (lf 3219847)) (node (lf 1417261) (lf 14094467220) (lf 16712007864) (lf 15301640209)) (node (lf 65424633159703) (lf 53332690051161) (lf 3383707) (lf 128657893703776)))) (node (node (node (lf 1220741) (lf 31339772813353) (lf 1153045214564843680) (lf 3178785)) (node (lf 118208171548823) (lf 8338874188302428700867) (lf 7047258153) (lf 3359067)) (node (lf 1351717) (lf 14832738507) (lf 1144045712428351662) (lf 1089553)) (node (lf 12819226791) (lf 118211594469526) (lf 139104127525053) (lf 13422362664))) (node (node (lf 630801) (lf 499755) (lf 1876069) (lf 3195179)) (node (lf 48930482233353) (lf 1468220762355195910) (lf 9224444023324234498218) (lf 3359079)) (node (lf 1368103) (lf 16040714439) (lf 974947) (lf 17046741118)) (node (lf 12148170899) (lf 8389402717) (lf 141304358985919) (lf 16644472884))) (node (node (lf 139273) (lf 103915929829532) (lf 1062977070778040484) (lf 3522875)) (node (lf 12684894365) (lf 44535120453701) (lf 8389501005) (lf 3539313)) (node (lf 89464347790445215167578120) (lf 712787) (lf 7852564533) (lf 16912449543)) (node (lf 99517816152213) (lf 140202833862871) (lf 3162371) (lf 128656283091016))) (node (node (lf 10268876947) (lf 4228358177) (lf 128108608413863) (lf 3408201)) (node (lf 88521357631641) (lf 1044949476249747592) (lf 1957999) (lf 3441021)) (node (lf 4094042157) (lf 52232775720983) (lf 139654890217706) (lf 16912449553)) (node (lf 93696104703966975552176150) (lf 53332287299617) (lf 3293453) (lf 126459138850916))))) (node (node (node (node (node (lf 1597575) (lf 128658296356966) (lf 1597575) (lf 1597575)) (lf 101717107859607) (lf 12986944727638820388896) (lf 3326223)) (node (lf 12147957909) (lf 1441185969646010400) (lf 1044962122311188646) (lf 3162443)) (node (lf 1008894837821472912) (lf 113263389532354) (lf 140203773485287) (lf 3383707)) (node (lf 15906218155) (lf 103367511432038939215151174) (lf 1711436585663037500) (lf 109961363914776))) (node (node (lf 188423) (lf 3825639449) (lf 7181492323) (lf 3309861)) (node (lf 118209782210711) (lf 13490495683) (lf 136904835915977) (lf 3408225)) (node (lf 10773132750418941878276) (lf 14832738501) (lf 7315529777) (lf 12214255621)) (node (lf 3288703017) (lf 48934106505241) (lf 1153060608667254972) (lf 15704342568))) (node (node (lf 1679533) (lf 499757) (lf 107598382910851810972958756) (lf 3473717)) (node (lf 101715094462613) (lf 127007486189767) (lf 1941613) (lf 3539303)) (node (lf 127005338427555) (lf 5436448841) (lf 679987) (lf 327687)) (node (lf 33538661834789) (lf 139103322218701) (lf 140204578693311) (lf 123157516910646))) (node (node (lf 1319057) (lf 516151) (lf 61029808136231) (lf 3473729)) (node (lf 990895282853224596) (lf 99135754527527676485877768) (lf 130307900350669) (lf 3506547)) (node (lf 7181017131) (lf 14430134419) (lf 7986798679) (lf 1187880)) (node (lf 828761849185206420) (lf 140202699579551) (lf 3326211) (lf 126458199326806)))) (node (node (node (node (lf 873787397950718084) (lf 138554169589866) (lf 873787397950718084) (lf 873787397950718084)) (lf 855785096552530086) (lf 141302345490593) (lf 3227927)) (node (lf 47832447000599) (lf 13356277955) (lf 7047274597) (lf 3359063)) (node (lf 12013838499) (lf 5167996997) (lf 140203773485231) (lf 3506559)) (node (lf 8707709976289488486564) (lf 103367511432038939215052822) (lf 14020088509751603462204) (lf 126454038577176))) (node (node (lf 1237127) (lf 136901614297269) (lf 15369789603) (lf 3375401)) (node (lf 7896026205551489900678) (lf 13758963909) (lf 1925227) (lf 3514795)) (node (lf 125905692565667) (lf 14027448519) (lf 1657385143260282928) (lf 15033171973)) (node (lf 11879678096) (lf 6376104011) (lf 1720444884563640414) (lf 100067638165556))) (node (node (lf 1433735) (lf 8389107757) (lf 128108474425541) (lf 3424567)) (node (lf 101715094446217) (lf 127008023109831) (lf 7315742765) (lf 3457387)) (node (lf 1035923583015338118) (lf 123709085573321) (lf 2056371) (lf 13422362631)) (node (lf 93091568025198314593337364) (lf 1135030266232406172) (lf 1153061708313116862) (lf 16644489270))) (node (node (lf 12013707411) (lf 140200551833775) (lf 108203214755541699262988326) (lf 3178821)) (node (lf 12819095703) (lf 128107132035271) (lf 139104127590605) (lf 3252619)) (node (lf 129204361715875) (lf 14832672917) (lf 17181909224) (lf 13422362641)) (node (lf 34638307680295) (lf 1144037465621381278) (lf 3482023) (lf 139652339056726)))) (node (node (node (node (lf 303109) (lf 139654889193596) (lf 303109) (lf 303109)) (lf 855784546461073558) (lf 1153045214564942032) (lf 3473689)) (node (lf 100615582834835) (lf 14161600707) (lf 7047274537) (lf 3490135)) (node (lf 15235080355) (lf 6241755205) (lf 1144045712696983726) (lf 1089543)) (node (lf 11745452199) (lf 122609976533143) (lf 141304224653533) (lf 139648178307096))) (node (node (lf 684626317392527492) (lf 136351858458776) (lf 15772442819) (lf 3506473)) (node (lf 31338296188951) (lf 8412634141899923931268) (lf 13355938164705535475754) (lf 3424613)) (node (lf 1026915284114751620) (lf 14966972619) (lf 958563) (lf 2031621)) (node (lf 450611) (lf 1558297154291384394) (lf 14093884494345342271550) (lf 125356405981236))) (node (node (lf 1695919) (lf 68723570810925) (lf 128108474179749) (lf 3359035)) (node (lf 828750302635278472) (lf 8486466157489772093574) (lf 8389501029) (lf 3457393)) (node (lf 57727649128485) (lf 1008921229322158224) (lf 137454121795762) (lf 15435874311)) (node (lf 101716973740197) (lf 69825498701911) (lf 141304358969569) (lf 123158724870216))) (node (node (lf 1220629) (lf 139650796011678) (lf 128108608643239) (lf 3227975)) (node (lf 1318945) (lf 1044949476249747652) (lf 1067481769849749676) (lf 3375485)) (node (lf 3020251173) (lf 120960373522580) (lf 17114833147) (lf 15435874321)) (node (lf 93694038668630720082395158) (lf 53332690051153) (lf 3178765) (lf 16644833376)))) (node (node (node (lf 1351813) (lf 3825655849) (lf 1153045214430625952) (lf 3211553)) (node (lf 118209782161559) (lf 1613893) (lf 57731139051561) (lf 3391835)) (node (lf 29140078370853) (lf 15906480331) (lf 7449976937) (lf 10200743941)) (node (lf 16040452263) (lf 122060220711062) (lf 1153060609606910172) (lf 14362001448))) (node (node (lf 630789) (lf 417835) (lf 64328745918501) (lf 3309867)) (node (lf 84628054252196339615170568) (lf 1468229559387742214) (lf 8781713157805590528170) (lf 3408231)) (node (lf 56628540153895) (lf 16040845519) (lf 974931) (lf 139271)) (node (lf 12282388643) (lf 8389369933) (lf 141304358887647) (lf 138550545711156))) (node (node (lf 270353) (lf 138551150149804) (lf 1044961022799544484) (lf 3350935)) (node (lf 14832378013) (lf 48933703852101) (lf 8389500973) (lf 3359091)) (node (lf 89464347826474012186542088) (lf 1761491) (lf 1675407238955302964) (lf 17046683655)) (node (lf 103916265447573) (lf 123710025162911) (lf 3187075) (lf 138551887888456))) (node (node (lf 10537312403) (lf 4228259873) (lf 127008828350631) (lf 3424585)) (node (lf 123705863954585) (lf 1044949476249731208) (lf 7449960551) (lf 3473789)) (node (lf 7315267629) (lf 65426915254295) (lf 2072701) (lf 17046683665)) (node (lf 93696104730989123407757334) (lf 12986944728738600517712) (lf 3326221) (lf 128658162139236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7240cc2ad06e9 0x17b437e481b813e 0x207e301804a903b 0x12c2f086f50c05) (w 0x20862b384688c07 0x161a411c2c90731 0x209e26b882584a6 0x1594414c26d0b61)) (q (w 0x13b427580489057 0x20be383864a905b 0x1774418c6f30bed 0x2419c0010082) (w 0x11aa41ac5df0bba 0x178c2fc483789fe 0x143402c45f98082 0xc7c02448398a1e))) (q (q (w 0x20ee25e84c5031a 0x241ec13508c1 0x155a2f1c5e30bc2 0x4fc0fc483f8862) (w 0x210e04781fa9083 0x1182422c5ef0d71 0x180c0004847823a 0x1b0e36c86c28c07)) (q (w 0x10bc2ab48498ca2 0x213618f859e9097 0x1af4427c7070c5d 0x1fca429c15b10a3) (w 0x156c412485589fe 0x215e0d08058904b 0x1bdc42cc7070d91 0x109426484b690b7)))) (q (q (q (w 0x215e19e885690bb 0x19be34386f30cdd 0x2132343c35f0735 0x2041b9484d863a) (w 0x21862eb857290bf 0x35406c80e90209 0xdd400782a70072 0x7942aa81bd0376)) (q (w 0x8cc2ec859b079a 0x108c2224863810e 0x219e38386bc90cb 0x21a60da824d0399) (w 0x129c24385510739 0x8bc109486b8592 0xf44343486d8372 0x21c61af839c90df))) (q (q (w 0x21ce2f286050095 0x1cc243ac0950c1e 0x108421485490aba 0x21de1c382b9090e) (w 0x18b60a188730c59 0x72c392886d0e6d 0x5c00a864110e7 0x21ee435873690f3)) (q (w 0xafc30286ef0ced 0x21ec39582e50096 0x58c31b85f10d06 0x6400b80130e26) (w 0x21ee39687330e32 0x21f643584a10e55 0x23c396887b0e6e 0x4f405c80b7011a))))) (q (q (q (q (w 0x1bc4385487f8e66 0x21fc31648818d26 0x21fe0d587190e26 0x18c42f5864310e5) (w 0x5c00a801302c6 0x8f411f80b7011a 0x21fc09f84970e4e 0x1a0a11ec13d0356)) (q (w 0x128c2b7423f8be2 0x195c140824090e7 0xafc172867b0bea 0x12c30285e50cee) (w 0x1c6400c80130e26 0x21ec39b886b0e56 0x7c40f9813f0e66 0x4f405c80b7011a))) (q (q (w 0x18da05cc72d047a 0xb2443841f1847e 0x12a43dc72b0cef 0x72a43fc7190e26) (w 0x6d400b8015048a 0x1794302887e9107 0x2e404ac0950c1e 0x17d432b40b98e26)) (q (w 0xa0443c82410bcb 0x9fc4368725036a 0x1c92140c13d0e4e 0x752302c86d1106) (w 0x18120e5c1cb0a76 0x58c31885eb0c86 0x23c39387370502 0x23400b80130172)))) (q (q (q (w 0x2e611e813d016e 0x23409f887d0e65 0x1cb443a813d0e6e 0xa0605c87190e26) (w 0x1cec307c5d70add 0x914397824104d2 0x19042fa865701f2 0x21b43928605036a)) (q (w 0x23c3938737027a 0x8f405c848d0502 0x112205cc0b7011a 0xef42c4423d8846) (w 0x181637886d48503 0x191a32bc7070e09 0xae41ce4875908a 0x21f62ec857290f3))) (q (q (w 0x192205cc0b90e41 0xb9439546498be6 0x2216122824090ff 0xe6a443c4fd0909) (w 0x222e1af888987ba 0x16ca446c3d10735 0x17ac35f488f87aa 0x7e441786409123)) (q (w 0x5c00a81b303a2 0x4c0d581589127 0x6dc0fc4895802e 0x18bc2fa864b112f) (w 0x128c2ba4895912a 0x226e24685749133 0x1cba44ac8950e41 0xc8c1a9489d81f2)))))) (q (q (q (q (q (w 0xe7c20d832f0592 0x227e2eb83dd083a 0x57c450c48d0add 0x1ccc44f889c9147) (w 0x22542b285690e76 0xe6a44ac0f70e36 0x140c2d8489d87be 0x229e0da81d0914b)) (q (w 0xcbc2b782ef05a5 0x10741cd839f06ca 0x1c12454c5d707ba 0x22940af884f909e) (w 0x4c1178575091a 0x225404a48ab802e 0x2e405b808d0e26 0x190244ac72d0e6e))) (q (q (w 0x190c44148ad8cae 0x128c24148af8bd6 0x1bec37c48b18852 0x1cec44f88a89167) (w 0x1c5407c872f04d2 0x1cb407b808d0e36 0x12244ac8950e6e 0x1c1c36f489f89e2)) (q (w 0x18d2454c5490c82 0x9242c448b58bde 0x6e41178210916f 0x5c00988a29173) (w 0x190c2f586310bb2 0xf642d948a38e42 0x22f615a80489177 0x176445fc22f0ae5)))) (q (q (q (w 0x230445387249183 0x228e00b80151146 0x16c414285230b0d 0x17b438286630dfa) (w 0x199a453c5f50bd6 0x18d414288c38bde 0x1c840af81ab118b 0x5c0098575091a)) (q (w 0x1912463c22f0492 0x72c3208643114e 0x229e00b801504a6 0x158c45388c70e49) (w 0x231e39785d70e76 0x2326246815f0e41 0x190c2f586310ade 0x72a465c0170026))) (q (q (w 0x22fc39288cb04a6 0x1cdc4518739118e 0x2e405b8017002a 0x1cbc44a808f0e4e) (w 0x22ac39948a381f2 0x8bc2ba84a30e42 0x15642ad87310e4a 0x175c2ec873b0e72)) (q (w 0x9742d348c78a6a 0xd4c022804709de 0x106c20f84a90662 0x157439883c30ade) (w 0x233638d88bf0e4a 0x1ce42ad88bf0e49 0x228c39b88c7119a 0x1c9c05c80b701ee))))) (q (q (q (q (w 0x3e43978895011e 0x231e134873a9147 0x1c940e588cb0bae 0x5c00a87371172) (w 0x228c13e82650e5e 0x1c9c05c80b7011a 0x2de07c8895011e 0x1cda05cc5d30e6d)) (q (w 0x16cc1ea872f0bb2 0x9f405c873a84fb 0x149c1d984b4912b 0x109c14584050802) (w 0x16439a85130e66 0xf9c1f2872f1072 0x173427e83d107ba 0x1c6c38a85770b96))) (q (q (w 0x228e0d581629073 0x232e24680170026 0x233e2b788cd8e42 0x1cdc30b85ef0c6a) (w 0x18442fa8705112a 0x23461248286912b 0x234e30a85ed0cca 0x1ce246ac54d0735)) (q (w 0x7d40f9889511a6 0x1594135827c91a7 0x20e213ec0b90e76 0x9ac44b483984ce) (w 0x9f441c873b0aca 0x92413382869073 0x21be43785b291af 0x18542f6866511ad)))) (q (q (q (w 0x192c46988390e72 0x18442fa87050d92 0x18542f686a90cca 0x20e613288d08d93) (w 0x7d444a88d38e72 0x99430a85ed0cca 0x235e1328896912b 0xae4164848d10fd)) (q (w 0x1cdc1af839d0ade 0x4c46b85690e66 0x234c393827d0032 0x199434086c9112a) (w 0x17b42f7864b0e0a 0x184430a86170bea 0x23400a80130186 0x9f63938221016e))) (q (q (w 0x1c82364c88b0e5d 0x21ac43fc733027e 0x1cbc1d4872b10d7 0x4f439b85d7112b) (w 0x235e09f873291a7 0x225246cc245050d 0x21ba44ac13d0bb2 0x1984437c5f50e0a)) (q (w 0x225439c88d111b7 0x884469873b0e6e 0x164289887e912b 0x172c2e6833f07ce) (w 0x21fe38d87150aee 0x19942f68633119d 0x21fc39c8249050e 0x233243fc2210e6e))))))) (q (q (q (q (q (q (w 0x1cdc2b7886f0c5e 0x21fc39d886f8442 0x3cc13b487f912a 0x1a1a44ac0b90d0e) (w 0x88441c48cf8b86 0x1cb444a87390e4e 0x1cb4467873b11b6 0x21ae09e886a9073)) (q (w 0x21ac39583a90d91 0x20e439b886f0e76 0x2340fa81f310fe 0x1cb413e8727016e) (w 0x192c383866083eb 0x9240fc82870c97 0x151423946c9836e 0x17b432786c103f2))) (q (q (w 0x1ccc2d985030e16 0x1a1c15c82c907a2 0x1cbc1d4872b10e2 0x2e605c85d90e76) (w 0x1ccc1e882c9073d 0x1ce2239c8a50b66 0x88439b80b90d92 0x1cbc1d4887a8173)) (q (w 0x1ccc39b873b0bae 0x1cb405c85690aca 0x230c14540b98e4e 0x1c840af81ab0c6a) (w 0x5c009856f091a 0x1c9c05c82210e6e 0x23413e81f504ce 0x2e6393872d016e)))) (q (q (q (w 0x18ba0fac6af0c31 0x1bec35a427d905e 0x18d637d86428c33 0x1b2600b80131191) (w 0x25241cc6350cc5 0x25638980b903da 0x16205cc3bd0801 0x18d4309486f833a)) (q (w 0x5400980c30396 0x195c3524613802e 0x120a44ac5af10ff 0x14442e448c38592) (w 0x6ac39048c987ca 0x1c142fa86610516 0x233e2eb873b0b66 0x1124468c6190c61))) (q (q (w 0x6ac2ae842302c6 0x12a439087330e62 0x15bc392848d094e 0x6400b8013117e) (w 0x175c46388ce91a7 0x1cdc397872b11a6 0xe941d3837d0176 0x2ee047872706fe)) (q (w 0x1ce245dc5631175 0x22ec39d85d30492 0x158c2d948c7850e 0x91430948cf87ae) (w 0x199446388bf0e4a 0x17d438286150bda 0x4c00a80c30c22 0x231c1158720918f))))) (q (q (q (q (w 0x156426b844a918f 0x14dc22548db8e62 0x108c2374447888e 0x237621184688897) (w 0x2ec46348df8a06 0x2dc04a808f0e4e 0x23861e98386918f 0x8ee113823b0c25)) (q (w 0x1c92471c81d0c89 0x231c13288b90476 0x2ec0478727011a 0x116a04ac0b7012a) (w 0x5c11e40b78566 0x25439b40bb8032 0x8ee4718588812b 0x67413c41d583aa))) (q (q (w 0x1bc4319423d81e6 0x18e62f98638918f 0x15d2472c8d10175 0xef41ff48e7845e) (w 0x23ae14782d291d3 0x17ac25186b511b5 0x57c45586310e66 0x99409e848d0e42)) (q (w 0x22e4436822f0aea 0x1ce400c80170026 0x175c39d85630bb2 0x16cc1c282e49157) (w 0x17d42f887050d06 0x64009862f0c6e 0x1c1c33d43858ac6 0xd2c20246838d7a)))) (q (q (q (w 0x12c2f4860691b7 0x181e43d87328bd3 0x155a43dc2530e71 0xaec23448ed8856) (w 0x23c605d873091df 0x239639988e50e61 0xe4479c0f701ad 0x1c1433284730516)) (q (w 0x18bc31985f50bda 0x4439081ab02c6 0x1c6c38a80170026 0x123404a871f011a) (w 0xdca239c56504d6 0x44043835f10c6 0x8cc2b9871b0e2a 0xf9c06f810491eb))) (q (q (w 0xd7c34380d306e6 0x1cec1198861010e 0x23438d847301a7 0x25438f82330aea) (w 0x23c6478873291ef 0x6ac1f980fb0515 0x18cc2f686650bb6 0x5c009872102be)) (q (w 0x16a424680950e32 0x129c47286c88c67 0x34a364c48d0952 0x177c30e88f50c66) (w 0x21b43068265027a 0x23dc39380931172 0x15cc046871b0e26 0x25438f82330aea)))))) (q (q (q (q (q (w 0x22e439340d38e5a 0x79a319c26504d6 0x125c45147198312 0x15d2472c0170026) (w 0x25438f88f58466 0x17d431788cd11ef 0xdfc13585b30e0a 0x1caa1bec0d306fa)) (q (w 0x4f439786c90746 0x1c9c43688ab0aea 0x1c7c119808d06fa 0x15ca1bec0d3012a) (w 0x21b4393437f8466 0x1c84399813d027e 0xe8c39584a70d92 0x1cec430872f0aea))) (q (q (w 0x8cc046837f06fa 0xdf606980950e3e 0x1c1425388a50e65 0x18bc1c285f50e56) (w 0x18cc39081ab02c6 0x23400b80130ac6 0x34c1be88f7091a 0x129c46b86c881a7)) (q (w 0x1c8404380d50072 0x23438d87150022 0xdf604a871f0466 0x35c06a80db0209) (w 0x9c409e86c90072 0xdf439388b910da 0x23dc069873b10c2 0x23438d87150022)))) (q (q (q (w 0x34e04a871f0466 0xe41bec08701a9 0x1a3e383868e8c67 0xde42ac88630e71) (w 0x4425482f50e62 0x15d4043871b0e2a 0x21c06a80390466 0x23438d87150022)) (q (w 0x218e04a871f0466 0x1bc434940d381a6 0x233644083869157 0x25438f80d306fd) (w 0x159413585b281a7 0x1ce4129828091af 0xf4446b873b0ba6 0xa1247cc68711ef))) (q (q (w 0x1cec12981ab04d6 0x1cbc2ec85d70e72 0x1c1433186fd11f2 0x19142fa85eb0bda) (w 0x6cc0e886410c86 0x5411887270e42 0x34c392808d002e 0x75247cc0950e3e)) (q (w 0x23da0eac017002a 0x17d42f687050dfa 0x6cc0e886410c8a 0xb8a47bc017002a) (w 0x190c2f5867d0696 0x177c34d83ad1106 0x4c38980930c1a 0xe7415c848d0032))))) (q (q (q (q (w 0x1cb4046809506be 0x34c392857511ee 0x23439b868711f2 0x183404943ad8e5a) (w 0x1a6c39d85df08e6 0xeb439783ab10c2 0x1cb447c85750e26 0x742049c737012a)) (q (w 0x84c2f781b10c8e 0x21ac05d87270d72 0x1b243988733027a 0x5c00a84a9094e) (w 0x22bc33e43ab891a 0x12341d5872b05ca 0xd7c1ce85750572 0x23e404980190026))) (q (q (w 0x34c392808d0e5a 0xf5c46b40938e6e 0x174c43d82848757 0x4c0d5815903e6) (w 0x121439943ad802e 0x4f409f84fd0842 0xe0c44985b10a92 0xeb439d88d704d6)) (q (w 0x1b7c38286310cc6 0x190432185f50bd6 0x1c840d9856b03a2 0x54118856d0e4e) (w 0x1c9404a871f002e 0x1bec318438381a6 0x2ec46888e488e7 0x129c39087310e66)))) (q (q (q (w 0x1cac2ba848d0952 0x1c822efc3830746 0x198c1d5873b075a 0x17d42f587050c62) (w 0x6cc0e886410c86 0x34c3928017002a 0x94c1de81d4875b 0xe140af41d58e72)) (q (w 0x4f436487210e56 0x4c108821304ca 0xe16246808d002e 0x9a42fa8705119d) (w 0xe140d881d10c82 0x15d40ea85d30e76 0x34c3928017002a 0xeb439385df0706))) (q (q (w 0x158c13488a683ab 0x17642eb87390e76 0x1c9404981d50e5e 0x181a049c73701a6) (w 0x18bc0b188e50942 0x235c0d587050bea 0x4c11887270e42 0xf4404a871f002e)) (q (w 0x4120eac08d0d0e 0x35c06a80db01da 0x7542ba84a90072 0x1c6c38a80110d0e) (w 0x75604a871f011a 0x13f422d84c70a5d 0x21dc24282b307fa 0x1ccc09e872b0852)))))))) (q (q (q (q (q (q (q (w 0x23940ac828b0942 0x1b44370869302c6 0x17ac2f6862f0cc2 0x1c14384870b0bea) (w 0x1c841d5826b0356 0x4c118856d0e4e 0x18ba0acc3d7002e 0xaec47283870d1e)) (q (w 0x1cac39087330746 0xdc21c1c4a90946 0x15d21c2c45b0b2e 0x1cb41eb81590706) (w 0x176439d872f03aa 0x156c39887390ba6 0x14d429c853b0aba 0x1c9404a871f0126))) (q (q (w 0x15ba049c73701a6 0x190c2f586311196 0x1c9c39081b303a2 0x15cc00b80150462) (w 0x25438f80d30e4a 0x17d435e846e82b3 0x1ccc31781d5827e 0x123425188cb0572)) (q (w 0xe0e1af856f073a 0x1ccc31782bb03a9 0x12a425188cb0e56 0xe0c396856f091a) (w 0x23411887270e42 0x1cc42b980950e3e 0x56429a85370aba 0x1cdc06987250126)))) (q (q (q (w 0x34e10f87208127 0x123425484a711e1 0x17ac35a863302b3 0x1c840d5815d0c62) (w 0x34c393886d027a 0x1c5400b80130022 0x25438f808d0e36 0x1cdc10c8575091a)) (q (w 0x1bda009c7250126 0x8642ba40958cae 0x75604a858481a7 0x4c1c1c2250e41) (w 0xe0c39240138126 0x24c39b801310c6 0xe0e10c85728027 0x4e39b80930026))) (q (q (w 0x122049c4310905 0xae424543ad8312 0x177e20780d687fb 0x1a022f5c1490425) (w 0x155410845ed8db2 0x2141e283788c0f 0x190e2a883748c67 0x30a340c2c70905)) (q (w 0x117a349c229006a 0x126c3d1469b8852 0x12743ec46b58942 0xc1a35cc6b50f3a) (w 0xc8422d46c9909a 0x1c40544713864a 0x42c10381e6909b 0x984021825e90c7))))) (q (q (q (q (w 0x98613485b484bf 0x20ca435c8750889 0x59c1db88778606 0x220e15d838690f7) (w 0x180a2fbc5f70081 0x16e3a0871b00b6 0x18a238dc1b303f5 0x17823a0c0411062)) (q (w 0x1786000862b0dea 0xe2a302c6050c29 0x13442c3462b87a6 0xee414f83769063) (w 0x229e13381fa9127 0x11aa457c2a10885 0xd2c29948cb8a0a 0x23461a58528919f))) (q (q (w 0x23c611781b903c5 0x7ea40ec81d0d6d 0x99c0fc48f7836e 0x158c1eb85ae91f3) (w 0x11a247ec50111f7 0x17cc33548ff8a0a 0x19ae2bb859e8be7 0x236a447c269111d)) (q (w 0x52424348db81f2 0x240e0a4848a9203 0x16ba482c3bd0b09 0x6ac29549078a02) (w 0x242e047838a9213 0x7fa486c1ab02c1 0x15ac485490f84d6 0x1a5c35786529217)))) (q (q (q (w 0x233c2f886da9223 0x244e0b884c48be3 0x1c2c48ac6f10d81 0x193e378864e922f) (w 0x246e0fc89198e16 0x1b8248ec26b11ae 0x152423588919122 0xd2c1ff491f827e)) (q (w 0x248e09f846a9243 0xbf2492c0f90801 0x14aa493c2c9094e 0x48c432492982a6) (w 0xa7c1ba492b8aba 0x24be04f8870925b 0x233a2f8c5f10d59 0x17be2f784c70dae))) (q (q (w 0x732498c0771259 0x109c2344933836a 0x8c406b493589fe 0x24e645986a6926f) (w 0x16ca49dc4010b12 0x17d4382893d84d2 0x2542c445f58dee 0x250604380d8927f)) (q (w 0x1c144a1c7070da1 0x11c24a2c5290e0b 0x1a3c3524947922e 0x242c4a5c4011293) (w 0x11cc37c494d81f2 0x8ee11d81cc88e7 0x208a37cc4cb0b09 0x1abc356494f86be)))))) (q (q (q (q (q (w 0x254621284448d5b 0x9ac4a9c91103f5 0x255604782211216 0x140c15d88cd0b5d) (w 0x255e2648950919b 0xe624acc2690b61 0x1b6436b495b86be 0x17224afc53112bb)) (q (w 0x156c2c449618aee 0x128c242496384a6 0x259e132820e92cb 0x199a490c3a31241) (w 0x70c2ab496992ba 0x25b6361869492d7 0x155a4b7c38708d2 0x25ce21489718372))) (q (q (w 0x19524bac6c308d1 0x193c0fd46558cda 0x1bc433f49778dfa 0x258c10d89768cff) (w 0x25d438649798366 0x1856378861492eb 0x111235bc6f10d6d 0x156424d8585103a)) (q (w 0x25f628385c892f7 0x110a4bfc1e108bd 0x6ac2994981891e 0x261626885849307) (w 0x25ba4c3c5d312c1 0x21d40e6496f8ace 0x180637986009313 0x22462a4889108d1)))) (q (q (q (w 0x262e2118425100d 0x25ae005800d12d5 0x24aa4c6c0ef0741 0x180a4c4c1231312) (w 0x263e39687510ee2 0x264613883e70b99 0x21ba4c9c35f06e5 0x1b842a4486f8062)) (q (w 0x26560db88f88dc3 0x132c2944997843e 0x26661a584ff092a 0x8f24cdc0f304f1) (w 0x155410882130b86 0xe6a11ec39d073e 0x41407680eb0c0e 0x8f42b9460781b6))) (q (q (w 0x27c30380d705e2 0x11c12e423d8462 0xf240244607808a 0xf2c024499d878e) (w 0x9a4142499f879a 0x1c2c2d849a18356 0x16c2360c6c10de2 0xe9c1c6497592ea)) (q (w 0x10d448049a3811e 0x25164a2882a9203 0x9d613b805304e9 0x9de07780f30d0d) (w 0x14d404789531345 0x121a4a9c53b0a72 0x13da4d2c429058e 0x85a4d3c0450086))))) (q (q (q (q (w 0x158c3f349a98292 0x158c3e949ab9016 0x15ac3f749ad8f8a 0x24224d6c9ad0aca) (w 0x140c23549af893a 0x111a4d8c4230ac2 0x11c27a49b38546 0x139425e44f389e6)) (q (w 0x26d645986d289eb 0x26e629589b78b0e 0x14a435ec9430d79 0x26ee16083989287) (w 0x10624dec5050b5d 0x2542c349bf86a2 0x2706382852a812b 0x242a338c6f50ce1))) (q (q (w 0x26dc29449c38a8e 0x1b5c36c86aa936f 0x271614f82e08daf 0xe1a4e3c4cb0b0d) (w 0x17f24e4c3d906ba 0x17322fec0410d46 0x180402546a387ba 0x180637d86ca8097)) (q (w 0x121a322c6f10c89 0x1b3a365c13d0572 0x1c142d846cf8db2 0x272e167848a8db3) (w 0x273607c8227050d 0x4a42ee86f30c41 0x4d22eec4230002 0x7c09c4135803e)))) (q (q (q (w 0x4de00f81368273 0x53a010c021056d 0x19c082414f8062 0x7e00f813a820b) (w 0x532058c02f0161 0xc40a8413b8062 0x2b601780ac829b 0x2aa057c02f015d)) (q (w 0xbc05440ab805e 0x54601988568153 0xda084c0670211 0x19c0834037805a) (w 0x19e0338102820f 0x6b2081c069035d 0x74045406980d2 0x22e0358352803b))) (q (q (w 0xd620d6c06b06a9 0xb401c41af80d6 0xe601982d2805b 0xb5215bc03305ad) (w 0xcc16842d38066 0xb5601982d885a3 0x2132035c06b06ad 0xcc47542d7805e)) (q (w 0xd4e254857485b3 0xd321aac57b107d 0x64152434d80c6 0xa8e00c82a2854b) (w 0xaf215fc02b057d 0xa40a142bd8056 0x50601481408287 0x49a094c0170251))))))) (q (q (q (q (q (q (w 0x5c0954127802e 0x1e600a80788257 0x24207dc05f01f5 0x156c4344091804e) (w 0xd66249892a86af 0x2692426c1bf1351 0x123c4d84857894a 0x20c62ac883090d3)) (q (w 0x237a431c1bf10c5 0x15ac4d148df8ac2 0x177600b85dc91d7 0x180a413c559104d) (w 0x9c301492b8052 0x26262ae89889347 0x25ea48ec5651239 0x15ac4aa497b89ae))) (q (q (w 0x62f3800092ab 0x1022f3c5fb0081 0x1b942a440418bfe 0x17fe36f85488bf7) (w 0x152236fc6e30a91 0x1bac2af45498dce 0x1b96374855e8dc7 0x1a5a2afc6ed0abd)) (q (w 0x19b430d46978d5e 0x1976336865c8c37 0x17fa336c7070d39 0x1bec32c45ff8e0e) (w 0x1a7637d869e8cb3 0x1b7a34fc6fb0dc1 0x1bcc30646af8de2 0x18a637986288c1b)))) (q (q (q (w 0x188a31dc6f30c75 0x1bd431e46238dea 0x1a2637a86888c7b 0x1892305c6ef0c15) (w 0x1bbc37246258dde 0x632f80008dbf 0x3a020c65f0081 0x144007402f805e)) (q (w 0x197e38a800e80a3 0x3a011c023001d 0xcc00740318062 0x136026800e8067) (w 0x3a027c04f001d 0x1d8400746e18e86 0x3e3a6800e8dcb 0x162001c00300b1))) (q (q (w 0x1c02c4005800a 0xde00d8036800f 0x197a00dc01b0059 0x1c5c011402d8022) (w 0x16638e86e08047 0x3a32fc73d0dc9 0x123c46f400f8e52 0x1b9624989888dc3)) (q (w 0x1b9e20186d70a65 0x7e4374c64b0509 0x6dc133821f027e 0x1bb60c181348dd7) (w 0x1bbe07c822b0519 0x1312375c5690dd5 0xa12378c4bb030e 0xdd2379c267043e))))) (q (q (q (q (w 0x8f443880d505da 0x8f62ba835f013e 0x6d411281230399 0x1bd6253857485db) (w 0x79c0f28189026d 0x1e32383c0810df7 0x1e9238ac7c90462 0x48c1ab4729891e)) (q (w 0x1bb608686ec8e7b 0x1d0e25d86f109f5 0x1d3601980310915 0x70c01780310429) (w 0x161426b87b68ec3 0x6f438348df92c6 0xaac3a147078012 0x29410849898522))) (q (q (w 0x6f41b18556934b 0xdd407183709353 0x26c41e783709363 0x46418384c4939f) (w 0x1cf43d749d1801a 0xef43f849d38f92 0x275e04280e693ab 0x276626584d70ffd)) (q (w 0x276e115821f0f09 0x276c3cd82210f01 0x6e032801a93bb 0x7940f581bb026d) (w 0x155c08881e280cb 0x127440049df8376 0x215642a87f493c3 0xbe24f1c4330905)))) (q (q (q (w 0x3c405549e5854e 0xd8421b855693cf 0xfb402a83e893d3 0xfb60dd855687d3) (w 0xd417349eb8872 0x14c1f749ed8696 0x27c6212844293df 0x20124f9c811100a)) (q (w 0x27ce4f9881109a2 0x24f446b85610f95 0x27de1de87f493eb 0x232e21385611195) (w 0x1aa4fcc9830f01 0x26643c349fb8662 0xbc1ce49fd8f1e 0x1bc40b849ff8066))) (q (q (w 0x15c19b8a01898a 0x28160a3848a9407 0x281e0cd819f0235 0x1fea504c2b508c1) (w 0xd244194a0b877a 0x283e1248284941b 0xcec17e4a1184ce 0xf9c0034a138662)) (q (w 0xa3c1ce4a1587ca 0x5ac2604a1786ea 0x1fec1e987ee9433 0xf541ec87e29437) (w 0x9141764a1b9436 0xbb445685b285db 0x1cdc3014a1d84d2 0x287e3bd87378eb6)))))) (q (q (q (q (q (w 0x28863da83d30f65 0x1c22511c0010cf1 0x6fc0a74a258d3e 0x1d243b48602944f) (w 0x12c30e4a298e4a 0x20142b187e48c3b 0x216443d84b69457 0x1d943014a2d8cda)) (q (w 0x1822517c7470e42 0x6ac3754609906a 0x1fc41e987e48dd7 0x18c02f8404906b) (w 0x28ce253856e9463 0xa1251ac34b05cd 0x8c42b94a378356 0x24f40db8a249473))) (q (q (w 0x18263048078944b 0x1a7a51dc42908b5 0xab414e4a3d86ba 0x18240e74a3f86c2) (w 0x29060d588ce8c13 0x7ea521c33d05a1 0x12a43ed4a4584da 0x8941424a478946)) (q (w 0x9a4524c2450356 0x1c44526c5f31497 0x25ba528c93d149f 0x5f44194a538576) (w 0x1d7c39d860282fb 0x17cc3884a558efe 0x2966254856e94af 0x248252dc8810b5d)))) (q (q (q (w 0x47434d4a5d9292 0x14044064a5f853e 0x73c12185a694c3 0x264c1b8807708a6) (w 0xd2c5234a6386be 0x5400b81d094cb 0xab419c86c894cf 0x61423084bd0986)) (q (w 0x10ac2bc85a10312 0xd2c3ee4a6989e2 0x232e09f88ca94d7 0x1394534899f0b3d) (w 0x1c344ac4a698af2 0x1bba537c6c314db 0x50c0b04a718356 0x29ce04f82108287))) (q (q (w 0x117c22d818b0269 0xeec1a283fe94eb 0x29de12281ce868b 0xd7c53cc09f0735) (w 0x112449881d094f7 0x20ca498c6190c6a 0x14a253ec7770eae 0x1a1a53fc34b0a02)) (q (w 0xffa540c3d1011a 0x53a541c34b0752 0xb3416583ef00a6 0x185a165c39d0736) (w 0x47c4194a858bda 0x128c28187f2950f 0x2a2e41685a09513 0x14a2546c123088d))))) (q (q (q (q (w 0xba2547c4d90692 0x13a42304a91806a 0xc0184a938856 0x23c3c04a95800e) (w 0x2a6641c81ce952f 0x55e29481570a5d 0x92e125811f1265 0x118254dc5010ffd)) (q (w 0x1840b14a9d853e 0xb3c54a4a9f80ba 0xb241ce4aa18292 0x17fc35984449547) (w 0x2a9e13387d2954b 0x7ec2d9808d1119 0x5c2446c64d0e12 0x10ac22e4aa98226))) (q (q (w 0x2ab628087f49557 0x1eea557c42908b9 0x140c3dc4ab18a02 0x2ad621287ba9567) (w 0x1dcc39787530c05 0x2ae636185fa956f 0x20ca55dc2ad06e1 0xacc1b84abd8496)) (q (w 0x2b0603b8992957f 0x7041b8828f0061 0x8444388215037e 0x17b41704ac3813e) (w 0x108c249844885c3 0x10439f80008893 0x1cfe1af83748083 0x2da562c3bd12c5)))) (q (q (q (w 0xc644194ac78852 0x2b2e1d889629593 0x6fc0e082cb0ec1 0xd7c04f82150422) (w 0x92407c82868597 0x2912566c2690ec3 0x5e41204acf836e 0x5a20bcc24f0b0e)) (q (w 0x13942d2463d8c7a 0x2b4e25288c295a3 0xac0128a350e9d 0xd415f82e6946b) (w 0x2b5632c8662857f 0x2a4256bc145041d 0x52c2454ad9853e 0x101418a840095b7))) (q (q (w 0x2b7e01a82e495bb 0x155a1fec13d07f9 0x14a2570c1bf0872 0xfba571c347099a) (w 0x9144e64ae58676 0x130a573c269139b 0x2a42574c4610dda 0xcbc0d64aeb8696)) (q (w 0x2bbe1a2883295db 0x17e2578ca4f111d 0x23ca579c2290496 0xe8c1c58405011a) (w 0x27c49b4af586ba 0x2bde25388c2926f 0x1e8c3cf84231479 0x1bd41a9823d0f4a))))))))) (q (q (q (q (q (q (q (q (w 0x182211ec7670462 0x6d412286098436 0xe7413b8ae48ecf 0xd7c53d82cb013e) (w 0x1e741a58af50f3e 0x1e6c118823d0036 0x17cc57387810ece 0x1c4432288ab0d5a)) (q (w 0x16cc38587090e1e 0x1d1c3918721036a 0xf545788a1f04d2 0xe3c347867a847b) (w 0x1c8e0318a0c8597 0x14ba3b3c8ab0721 0xd7c50d4a0d92ba 0x2b9647181ce947b))) (q (q (w 0x1932578c8e312c5 0x140431e4af59166 0x92c12085b1103e 0x198432286590cae) (w 0x2ada125c6650cc6 0x187407d423d847a 0x18f62bc8ad08c3b 0x2a72568c35f06e1)) (q (w 0x17cc3584a9d823a 0x136426d883295f3 0x8f452a4afb8a66 0xacc321845e847b) (w 0x24e420346438952 0x2b1e2528ac695fb 0x19c42fc81211365 0xa4418d80208ce3)))) (q (q (q (w 0x2bfe09f88969367 0x2c0611580f90515 0x161a581c4a308b9 0x24e42c24b05849e) (w 0x135c4948864960f 0x137c2c3492990d2 0x20ca127c24f1613 0x69c2994b0b8542)) (q (w 0x8f611e8a28961b 0x2b5a587c4dd1065 0xea415f4ad7837e 0x2b361158acc857f) (w 0x2c462348543070d 0x2b4a589c245146d 0x9c1c64ad38852 0x15e45454b158056))) (q (q (w 0x2c5e1e189929517 0x1dd258cc0db083d 0x227a58dca9f0246 0x184298489f89de) (w 0x48c0af4b1d80c6 0x2c7e01280290eaa 0x1072590c8450bf5 0x92c5894b238686)) (q (w 0x241c28188068497 0x1d5c3014b258b5e 0x1dac3014b278eee 0x255a594c74b0e4e) (w 0x1dc58b49578246 0x298e1e18a629657 0x106c20f83310115 0x2cbe24e8956965b))))) (q (q (q (q (w 0x82542ca851521 0x2cce1758b31851e 0x2cd64c983750782 0x1ce43be875d0c05) (w 0x2ce60c6825c966f 0x298e2ec8a630add 0x125c281895f0ccd 0x1f9c13481ab1626)) (q (w 0xf0c20b834314c6 0xf442ec8873036a 0x73c59587e492bf 0x257c0da824505da) (w 0x36c00e495f87b2 0x2c5c343841b00da 0x2c4a531c5d90786 0x31420d4b1384d2))) (q (q (w 0xf0c58b868714c6 0x198c58940c58bb2 0x17641c1895f0c6a 0x914112824a92bf) (w 0x257c3ae877d04d2 0x287c0da823d14a2 0x15bc179808a8497 0x107c20d83310642)) (q (w 0x257e2ec83c306f2 0x73c143807701ee 0x1c442f9870b0c8a 0x91413481b50b66) (w 0x1e7a531c5d90706 0x298c1e883d9018a 0x8f450f824b0f56 0x92e0f882e2818b)))) (q (q (q (w 0xb8e3aa87751065 0xeda531c65d0e05 0x20ca595c6f70cda 0x1d143014b3b877e) (w 0x1c0c2f98b12967b 0x31452882251596 0x2b2e0bb8168818b 0x72589c0c5145d)) (q (w 0xf643f24b3f80da 0x174174876e9683 0x21d42244b4380c6 0x2d1619e82d88893) (w 0x2d1e1ce833b05b1 0x2d260028007005d 0x28062a785531401 0x22f241bc427106d))) (q (q (w 0x22f61b9837501ca 0x161a5a5c6bd0a55 0x110c42286ff02fa 0x14a4295834705ba) (w 0x123c21184d70ab2 0x2b420bec02b0a06 0x110c2c2829f0772 0x1b5436986b71166)) (q (w 0x135c2ac8b1d0ee2 0x2c2a5a6c48f0846 0x110c05d85870302 0x1b4c35b88b310ca) (w 0x108c26b85590daa 0x161a585c02b091e 0x195c37f85b104f6 0x5f405d86b3108a)))))) (q (q (q (q (q (w 0x135c2ac8b0b0a56 0x2d342818561091e 0x49a0bec2bb0a06 0xc5c2fe8627104a) (w 0x16142c38b1d0302 0x219422180bb1252 0x1adc48a88b312ba 0x156438587090e1a)) (q (w 0x140c247842309ae 0xaf41eb834c824f 0xfdc1a649298626 0x211437f8585062a) (w 0x1a2c33c89290886 0x2c74294804b0bd2 0x123c21184d70ab2 0x49c2d7817d0056))) (q (q (w 0x20ca18ac5030ac2 0x8bc10745e98056 0x71c3b587690cf3 0x1abc3bd81b103de) (w 0x178c33a82bd0702 0x4f418b81810bd2 0x2ec43485850b0e 0x245445988650886)) (q (w 0xc5436a86d30d6e 0x135c2ac802b02fa 0x9942d7848f0846 0x140c2b081270b62) (w 0x161c13d852a8177 0x1afc48a88b30daa 0x49c2d880bb08d2 0x108c24785610a06)))) (q (q (q (w 0x161a05dc4d70ab2 0x49e2ac825709c6 0xa8a0becb210885 0x3844af41b1861e) (w 0x3b403341c781ba 0xc940f7c417083e 0x168c0c681c70092 0x7320e3c3c30b3e)) (q (w 0x1adc32284450a8a 0xa8e124858684f7 0xe0626b83158ab2 0x19c61a686710d19) (w 0x15742128b2112ad 0x24a630c86d28d1b 0x22cc1c04957935e 0x6cc4bb882492bf))) (q (q (w 0x48c13d497784d6 0x2c2e2ac8253044a 0x1932590c2490dd5 0xa3c16a4b4d8d3e) (w 0x117407283ac969f 0x1221d6c5a10b3e 0xb525a8c25904b6 0x7fa5a9c297065e)) (q (w 0x19540b080c104fe 0x1a5434c88b50c36 0xaec24c803511d6 0x9fe09f808f0ace) (w 0x11ba5aac68305cd 0x25b62b3838d12da 0x8cc5abc08703c9 0x13a4273804896b3))))) (q (q (q (q (w 0x2546092895096b7 0x220a410c4ff1041 0x3b408248838ace 0x2d7e57c828696bb) (w 0x24825b0c5ff0ded 0xcfc1f54b07960e 0xbec57682fe96c7 0x2d9e074810496cb)) (q (w 0x210a5b4c0d901aa 0x443014b6b8ad6 0x2552008c71d0e2e 0x1994142471787b2) (w 0x48c24e81ab04f6 0xaec21388208e3b 0x2db60d586f29043 0x4125b7c1ab02b5))) (q (q (w 0x9ac0fc4b71813a 0x2dd61e9892096e7 0x247a5bbc5d512c1 0x1a3248fc4ff084e) (w 0x15342e4468d893a 0x2dee32a81fc96f3 0x2c225bec3471065 0x2b942c3425784ae)) (q (w 0x8d42b94b098ab6 0x2e0607480b096ff 0x23625c1c5010b61 0xa1246cc21b04ce) (w 0x7e40a98b8584a6 0x191432785f3039a 0x6cc10d870b0e22 0x258a0a9c25304d6)))) (q (q (q (w 0xa125c3c6631166 0x17840a0417b82f6 0x94408f81cc8bc3 0x2e2e1a585309713) (w 0xee420b4b8d8356 0x2e464598662971f 0x2e561428b938b0e 0x156c0d582531371)) (q (w 0x2e6632b8958972f 0x8f25cdc19d029d 0xaec4b64b9d8ac2 0x2c1e1e98b0692db) (w 0x1c8a315c35d0c55 0xf641c54b9f84a2 0x29c10b4ba186ba 0x9140da86e49747))) (q (q (w 0x694090815a8dcb 0x2e9e1ae88e0974b 0x241a5d4c5d90add 0x141c2e54bab87b2) (w 0x2bc65788356975b 0x163a5d7c1211065 0x1754335458f84a6 0x2ec61eb83fe8cd7)) (q (w 0x8c02c802d0c05 0xb609b81e88047 0x5c202cc4310915 0x135c4324bb38306) (w 0x2ed60c2817090cb 0x27fa5dbc31b060d 0x16ba5dcc0110aaa 0xca40104bbb87b2))))))) (q (q (q (q (q (q (w 0x20b6008882c977b 0x12241dc0111075 0x4441e40498022 0x2676008899c907b) (w 0x1d324cfc011133d 0x44019474d8022 0x27fe00889fe8067 0x142018c0110061)) (q (w 0x4401740518022 0x136008804c805f 0x29a2027c011009d 0x4454a4a698022) (w 0x2a860088aa0952b 0x71a561c0111585 0x4445e41c78022 0xeb600883ac917b))) (q (q (w 0x2d6a545c0111515 0x4444f4b5b8022 0x2d260088b48913f 0x20ca008c01116a1) (w 0x15a457f4b518352 0x1bac3d74aff8fce 0x1e3a5dfc7990f72 0x7e40fd813f011e)) (q (w 0x267a5e0caff0ad6 0x13fc3dd4bc380b6 0xbfc5a982fa978b 0x84c07780aa96a7) (w 0x7e25e3c555041e 0x279a5e4c1b30436 0x1d8c2fe4bcb80e6 0x5c2234bcd8e3e)))) (q (q (q (w 0x23e43e84bcf8032 0xc003800e91f3 0x22ba007c76d000a 0x168a270c55909c2) (w 0x1db62bc882d04b6 0x22be19580e50091 0x294a5e8c42f08c1 0x15644dc4bd3874e)) (q (w 0x2f5e119803697ab 0x2c46433868f1621 0xca45ecc18d0091 0x78c22e845f01c2) (w 0x2f6e0dd842f03ce 0x79c0f180e117b1 0x1bcc56a824097b3 0x16c256ac267036e))) (q (q (w 0x2e6c1084bdd8ac2 0x17cc1424b9b8426 0x12d25f0c71117bf 0x15ec5d64be38992) (w 0x48c43582ec975b 0x2d3c17f486b893e 0x21c1b94b4f85fa 0x35c03680b097cb)) (q (w 0x1c42ab40d781b2 0x19344214be780e6 0xa4c0104be98d3e 0x211437f858497d7) (w 0x1c3447d4bed8886 0x135c5f64bef8d86 0x2fc6268844497db 0xb525f9c5d50b45))))) (q (q (q (q (w 0xa6401c4bf58532 0x12542138bd28533 0x2fe60d5828c97ef 0x228a421c26b1085) (w 0x1284451c0350456 0x2ff6251857097f7 0x8561088a270429 0x2432513c2310ae9)) (q (w 0xab44c44bff806a 0x94c0d981ce9313 0xebc25a4c018ab6 0x301614a80389807) (w 0x26ba603c3d511ad 0x301a36cc5010db2 0x1b042354c098e16 0x9ac2118493027e))) (q (q (w 0x136c2fb4c0b8aca 0x303e0858136981b 0x1114121811d03c5 0x156426884251062) (w 0x19e60dc86789823 0x233a609c4a70905 0x25740b18a910882 0x1aa435588c70cfe)) (q (w 0x3e40d5834b080a 0x305624f80350456 0x152260bc00b0039 0xd840104549836a) (w 0x18aa60cc37906e6 0x6cc0fe4c1b874a 0x23de13388f6983b 0x2b4260fc10d026d)))) (q (q (q (w 0x1b1a56cc67f15b2 0x4f44434b7b96f6 0x308608a813a910f 0x2c22611c24916d9) (w 0x128453f4c25849a 0x309e004801c94ff 0x58a614c29b060d 0x23a2615c0350456)) (q (w 0xd7c2ab48e987aa 0x54e2ad8152985b 0x24ca617c5950bb5 0x9942d84c318c8a) (w 0x30d611883529867 0x21ba54ac0051529 0x143a6486f80b6 0x30de02d8003000e))) (q (q (w 0x4345d946818d02 0x2ed608c8bb49767 0x2aa2602c3351809 0x10b451f4aa9832e) (w 0x1662838058947f 0x2812176c55d05d9 0x158c5d04a05886a 0x2f762828bdc9743)) (q (w 0x2612410c4951041 0x109c47f49858ab2 0x280e19f8a0291ff 0x2542561c35f1585) (w 0x8945c449518aba 0x21962ac88649713 0x95a2c7c55b0b1d 0x89437242578ab6)))))) (q (q (q (q (q (w 0x2dce2b28b728dcb 0x29f25f1c42517c5 0xd8450b4a7d8e66 0x27462a989d0942f) (w 0x25da4c4c2931311 0x157413d49778436 0x210e2b1884284f7 0x2fda588c5671621)) (q (w 0x7145894bf789fe 0x30e601586029627 0x2eba13fc21f04fd 0x15645f64c3b802e) (w 0x2f5626b8bd497db 0x1c72062c5a90189 0x15a448f471d844a 0x24c62ae8930923f))) (q (q (w 0x145a338c0630ce1 0x269228ac51500ae 0x158447f45178382 0x26962ae8b2e91ff) (w 0x2192269c4d312a1 0x153c4e84865891e 0x25de2b2897692a3 0x210a0a9c56502a5)) (q (w 0x16a458949d18442 0x9fe1d3827e9627 0x1c7250ec55d1439 0x125c48f471d8aba) (w 0xc40178216923f 0x28540028003001e 0x2a52007c05b07ce 0x29c1cd4a9580b6)))) (q (q (q (w 0x30f60cf8a94965f 0x146261fc0ef02a1 0x143c2e54c418342 0x311628685c89887) (w 0x9bc6214c4787ca 0x312655c89349887 0x1ee2625c48f08d1 0x108c4c04bc5978a)) (q (w 0x312e2118c4a9303 0x2d2602d80031691 0x313611082670ec1 0x1722627c7af0f06) (w 0x314602d85cd187e 0x2efa629c0ef04e5 0x8943cd4c558492 0x274c3cd4c578436))) (q (q (w 0x2d865b0858493a7 0x1eba453c21b114d 0x22cc1514c59836e 0x31762fa82a298b7) (w 0x121262fc33b10dd 0x2e6437b4c618296 0x14f424d8bec9733 0x319639183fe98c7)) (q (w 0x2fb2633c95d0a55 0x22c20b4c69853e 0x9b40db820098d7 0x31b614a83068403) (w 0x17da051c0a30099 0x6a4142463b8c76 0x18a43104c6f84aa 0x1edc05d87be8c53))))) (q (q (q (q (w 0x31ce162839898e3 0x1eea63ac4a50909 0x36c0334c778996 0x31ee28985d098f3) (w 0xb4463ec00b0155 0x85a63fc05300ae 0xcd46364c81814a 0x4fc24c846e98db)) (q (w 0x1c3428188fa9907 0x62c02448fb8d86 0x116c22f89b10656 0x321602d82b3157e) (w 0x1db602d876d0b3d 0x130421c819902e1 0x66c0b84c878976 0x8a644c4c30976))) (q (q (w 0x322e02d8003000e 0x122646c3a31105 0x323e02d83c1078a 0x278c648c19f0275) (w 0x2a2649c553090e 0x26d42944c9580da 0x121c61f8484992f 0x12f261fc05b0426)) (q (w 0xa8a64cc05b105a 0x3941314c9b9722 0x2d5c0f38189193b 0x32861b380a8993f) (w 0x3ac1cf82ef0839 0x17240d0827318a6 0x7ea629c3dd0d46 0x328e2b489351092)))) (q (q (q (w 0x106c20e83230115 0x329e2ad8b12994b 0x14d4281849512e9 0x14d452249758a6e) (w 0x19946114ca98a76 0x1f1c09f87f29957 0x32be2a281fc995b 0x267e02d899f09f1)) (q (w 0x7a2658c3d10b99 0x10945f84cb38316 0x327e0438c9e97e3 0x37c5ab855506e5) (w 0x220a65ac08701ba 0x122265bc35d07a6 0xc00380050066 0x205a54ac05b152a))) (q (q (w 0xb1c2444cb99176 0x20b602d882c9977 0x12241dc05b1075 0x16c0a8404980b6) (w 0xde02d803682a3 0x28524cec05b1339 0x16c0034a1580b6 0xe02d8002800f)) (q (w 0x29a2002c05b0009 0x16c5504a6980b6 0x71e02d81c69543 0xeb245ec05b1179) (w 0x16c54543ad80b6 0x2d6e02d8b5a9517 0x4244fc05b113d 0x16c5ed401180b6)))))))) (q (q (q (q (q (q (q (w 0x2f6602d8bd897b7 0x22ba5ebc05b17ad 0x156c3db405b80b6 0x6040bd48af8ab2) (w 0x12444f8a0882f7 0x154427a4a098aa2 0x2240f444f58a9a 0x227c2d24cbd8aaa)) (q (w 0x15340f48cbd06d6 0x96c5044cbf8aaa 0x172a504ccbf04b2 0x12941684cbf8a26) (w 0x7a2660c48b090a 0x330e2aa812d04b2 0x19aa662c1870b41 0x5bc0024cc78786))) (q (q (w 0x332e09884609993 0x290e2428a43090d 0xbb42ae84231151 0x33360d58b009153) (w 0x8f24c7c35f131d 0x21d439e4ccf915e 0xf2c008473d934a 0xde2668c5a10b3e)) (q (w 0x334e44f845301c2 0x2fce1e1857717e5 0x73266ac231006d 0x2aa266bc2851072) (w 0x15342a884c50de2 0x258c0bf8ac899b3 0x199437e8b85104a 0x50431481289593)))) (q (q (q (w 0x38419480488283 0x197a314c99315a2 0x100a5c2c1bd0376 0x5dc0a04cdb912a) (w 0x5de162839e8283 0xb1650a83650741 0x28560998bd908c1 0x337628885131691)) (q (w 0xdca66fc13103cd 0x152c2424ce1991e 0x31ee0a5826f18f6 0x338e21a8433005d) (w 0x11406d808b0831 0x12415a837099cb 0x15ec28685d099cf 0xbc2a689ba99d3))) (q (q (w 0x29461e81450ba2 0xa02675cb4904de 0x9243b086631166 0x52c55083a099db) (w 0x319e2658c6699df 0x10d400285111395 0xc0194cf18292 0x26e2679c2cd059e)) (q (w 0x2f7c3814cf58356 0xe841b3804c99ef 0x14c4268481058a 0xb161f380a704e2) (w 0x120628585091691 0x5ee0bd81a502c5 0x69600180070cbd 0x122a67cc301076d))))) (q (q (q (q (w 0x1ab42024cfb859a 0xa1e129828699fb 0xba5d1c2711745 0x320466e8ce319f6) (w 0x337267fcba3042e 0xb340194cdd814e 0x32ee2888cba9a03 0x340e13880a1042d)) (q (w 0x323c1b98ce50039 0x34162bb855699cb 0xdc2683c3e116ed 0xee41b84d098816) (w 0xdd44d8801c9a17 0x9bc1388006803b 0xc0a58c80800f 0xe5c5024c818382))) (q (q (w 0x33fe0a5821719fe 0x154c0df8d010915 0xf94640814b19fe 0x27b43fc4c8187ce) (w 0x292267fc7ab0f2a 0x13244ab4d0d9722 0x12946424957934a 0xf8c2e84d0f8852)) (q (w 0x48c2224d1184e2 0x7040df80229a27 0x14f429a8d129a2b 0x345e043873e9a27) (w 0x2d2268cc57b0ba1 0xe641cd82cf013a 0x6f40dd8d009a37 0x31262138c489a3b)))) (q (q (q (w 0x347e1908327083d 0xf7c1ed80050349 0xe6c19d8298834b 0x34862a88429073a) (w 0x12fa691c01b01b1 0x80225fc4c10a96 0x31e420c42018aca 0x1f3c2b587ea8983)) (q (w 0x1f2c4cc87c69a4b 0x1f2a693c7c30f9a 0x1f9a694c7c50ace 0x34a6694856b0ad2) (w 0x1ff2695c5671355 0x262e4c587ff084e 0x33324d5c5611355 0x10d42ab4d2d94ae))) (q (q (w 0x1fcc1eb87e69a5f 0x1fb41eb87f89a63 0x26ac3f74d33902e 0xaec47f49ab9a56) (w 0x1f943fe87d91a57 0xbac1cc4d358ffe 0x32b665687a09a6f 0x155a69cc42708d5)) (q (w 0x1ec269dc48b022a 0x1ee43d987bb1042 0x34fe35e89989a7b 0x1ed43e088fb1a79) (w 0x1247dc7b90f66 0x46a6a0c27104de 0x33343c24d438a9e 0x17cc6664d458f36)))))) (q (q (q (q (q (w 0x15842b287ca9a8f 0x31606287bc9a93 0x352e0d081990979 0x16cc2d885031a61) (w 0x2f7448b88ca9a63 0x1e8c3fe87ff0f92 0x3536264880e9197 0x200a5f8c55917e1)) (q (w 0x2b326a6c9d91a9a 0x152c6a14acd94ae 0x353e2ed85729a87 0x3546409855b0f79) (w 0x6ac27f84cb1371 0x354e3e6879b0492 0x35243e985691015 0x355e12987b69aab))) (q (q (w 0x3566022804704c5 0x161a4f9c9f3102d 0x158c3f54d5b93b2 0x4fc41b4d5d902a) (w 0x1c76129871c9abf 0x24f26b0c28f05a1 0xbac6b04acd959a 0x200c2ae87be85d7)) (q (w 0x359611e8d63915e 0x9ca6b3c1b903cd 0x15844044d6980ae 0x33fc3ef4d6b902e) (w 0x35b665387b299ff 0x1fd43e38d5f0f41 0x2bfc3cf4d6f8fe6 0x2ac43e04aff8f8a)))) (q (q (q (w 0x35c658987be9563 0x3143d44d73902e 0x132c5a540c5902a 0x2f725a5c1ab09fe) (w 0x28646434bdd922e 0x129c28e4a198342 0x20042ac8812990f 0x202437587aa9aeb)) (q (w 0x176c45f4d778fa2 0x298e53182409af3 0x359a6bdc2451aed 0x6842e44d7d845a) (w 0x1fb441088089aff 0x7a26c0c80f0fbe 0x122a6c1c0e301ca 0x1be43dd4d8589fa))) (q (q (w 0xaec4ba4d8792c6 0x6ec0de89fe9b13 0x363662a87be9b17 0x298e1248a6312c5) (w 0x1eca6c7cd6d0fdd 0x1f043dc87b11b12 0x364627f8b969b13 0x2d226c9c4cb0f99)) (q (w 0x64c0c74d9581de 0x140440341938332 0x313c3da4d978a06 0x1efc4e68794989f) (w 0x48c3df4d998ff2 0x27cc40e89849b37 0x27ce4028811102e 0x3643838b8101a9))))) (q (q (q (q (w 0x2e0613687d08e0f 0x2f2a6cec14b042d 0x155410b820f045a 0x31660da8c589b3f) (w 0xba6d0c2670fa1 0xe742ab80a50872 0x10e40b684c29b47 0xe7403689fe9b4b)) (q (w 0x20042ae87bc9b4f 0x36a641287b49003 0x14726d5c0bb0f91 0x66c2614dad80a6) (w 0x1b40174daf8976 0x1d326d9c4391b63 0x1e8a3a6cc37140a 0x36de2958db58356))) (q (q (w 0x85a518ca310ee5 0x2bfa6dcc555028a 0x1e926ddc7c504ce 0x242c3c84dbd97f2) (w 0x23bc3eb4dbf8fd2 0x2141b94dc18fe6 0x371658987ba9b87 0x14aa6e3cc790835)) (q (w 0xcec01c4dc98996 0x83c06382169b97 0x373e68a85569b9b 0x265a6e8ca5712b1) (w 0x140c4ac4997827e 0x2e665cc88b69ba7 0x2f522fac5f5116d 0x99c3e54dd58356)))) (q (q (q (w 0x1f746af879c9baf 0x155c08886fa9bb3 0x4460dc822f1ace 0x1126091844905d9) (w 0x1ee26edc10f0aad 0x37763fe87a505da 0x377e2b6823103dd 0x202c3d68b210fa5)) (q (w 0x201c37587a69bc3 0x246c4154de38f9a 0x20ac10e891a9bcb 0x1f445c0813f0a06) (w 0x316440487ab0f7e 0x379e524879a9237 0x1c4432785f3114e 0x37a613489590e16))) (q (q (w 0x232e3e4826d1195 0x83a6f5cdb11735 0x378440b4ded8296 0x1f442818c0a9bc3) (w 0x302e40488030f56 0x1e9a6f7cdaf0a39 0x94c4e34bf997f2 0x37ce13587ca9be3)) (q (w 0x1eaa346c1b30d19 0x9fc3cb4d9b9b36 0x1eb43f087ef0fa6 0x51c0024df59016) (w 0x241c28089c09bef 0x37e613587cc9383 0x147464384a31365 0x37ee2278556990f))))))) (q (q (q (q (q (q (w 0x1f226fec8d70f99 0x241c6fe4dff91ae 0x27c454687a69bfb 0x1ffc6f887b6951b) (w 0x2a344f887ba9c03 0x2a347008802951b 0x1c2c38486b71166 0x26ac5924e019a9a)) (q (w 0x381635689209c07 0x2fc2585cb0b0df9 0x65c2454e07903a 0x265c3e14e098336) (w 0x130a705c79d0fb6 0x108c4774e0d830a 0x38464b187ba9c1f 0x1fa43e2813f1a71))) (q (q (w 0x2a9a709c79f0fce 0x3a46524e1584d2 0x1416282896e9c2f 0x1fb20eac1d50b61) (w 0x20da4b7c7df0576 0x25744cc4e198d86 0x16bc2818df29c37 0x6d41204df38b66)) (q (w 0x131c4234e1d849a 0x18d4459882506ae 0x11542738bd8908f 0x10b42178dea9c3f) (w 0x37ae0dc846103ce 0x33d204bc097005d 0x1b3c3864cf58492 0x28560238a149c43)))) (q (q (q (w 0x25640d58c670e19 0x294160803298cf 0x1e8c49187c88067 0x38960918bf09c47) (w 0x11ba0c1c183183d 0x2c1260fc02b0052 0x442d244e389c6 0x17c030828a960b)) (q (w 0x134c40e81269c4f 0x1dc415d82e6824f 0x101a40ec06300ba 0x1ed2714c06300be) (w 0x6d43d94e2b836a 0x38be05d87ec9c5b 0x7924ddc9bb1b15 0x111a06ec0db01ba))) (q (q (w 0x18045f14d8b853e 0x38ce48b86e09c63 0x1c2c71ac64f13a1 0x38e604c802e9c6f) (w 0x27a271dc82f03fd 0x9bc2e54e3d83b2 0x1ddc40e876e9c7f 0x390e5d984609c83)) (q (w 0xaec4cb88491905 0x20ec0c282629c8b 0x15402985189c8f 0x392e1248de29c93) (w 0x39363db84230f71 0x2f8a727c26716d5 0x1546b44e5189fe 0x394e27f87e69ad3))))) (q (q (q (q (w 0x39563fa80f90f21 0x395e3f48b6b0f21 0x201c3e689970f4d 0x13c409784609cb3) (w 0x24244da858a9cb7 0x8743de4e5d8492 0x1eac72287d09cbf 0x2c0544e458fbe)) (q (w 0x398e37e85869cc3 0x304630c88b31821 0x155c5cd84371b61 0x8bc4f581b90222) (w 0x399e08580309ccb 0x1c1e04382330e0d 0x1bea734cc970b09 0x4046914e6b9b62))) (q (q (w 0x20da736c2330106 0x22e409e826517ba 0x2d542344e6f90da 0x1e8459087c696ab) (w 0x11442268dea9ce3 0x365c27f8810889b 0xfb621783ec88a3 0x14726f5c32b09f5)) (q (w 0x1546d64e73832a 0x39d628188049b5b 0x1eda73bc503102d 0x2ae44774e79994e) (w 0x2e765ce87c09573 0x2bfa374c6e91791 0x2bfe6948e131092 0x1e4273dc7231305)))) (q (q (q (w 0x295c5734e7d8992 0x2c4436885309cff 0x3a060c585a09623 0x3a0e3db89af0f31) (w 0x3a163db84c90f75 0x1ecc3cf89570fd1 0x8a43cb4e878fca 0x3a2e61c83869d13)) (q (w 0x3a363d68acf0f35 0x229a747c1890091 0x19a453cac90c9e 0x105c06f8e9181d2) (w 0x8847274e93883a 0x8bc2b84e4f836e 0x6dc10d88a69d2b 0x3a5e3258e4e914f))) (q (q (w 0x174274cc2670f09 0x8cc1a94e9b9ad2 0x36bc5d984c29d3b 0x86c11087829767) (w 0x1e7c24b8afe9d3f 0x22041d54aff8fce 0x2f6e0988bda9d43 0x3a8e24a84970f39)) (q (w 0x35c640b8d6b1ae1 0xce1cd80330731 0x1f5c3d88ae70f0d 0x3a9e2728aaa9d4b) (w 0x3aa602f80610519 0x2eda02dc18d00b5 0xe545e54bb78522 0x2f2e0dd8cde872b)))))) (q (q (q (q (q (w 0x396a0d2c3dd0349 0x52c5504cdf885e 0x2b3e2b28ace9543 0x311a64cc5791931) (w 0xe8c65b4c478af6 0x267e195899e996f 0x31ca63ac42918e9 0x10d44814c7386be)) (q (w 0x18a60c686289207 0x11424cbc569132d 0x15844de445188ca 0x26ee2aa89ba937b) (w 0x322a612c1b51849 0x346494c8b800a 0x320e2b48c829927 0x334a72dc56711dd))) (q (q (w 0x15a46af459d8b3a 0x248e2b4892299a7 0x138a6afc5671c1d 0x22bc46f44e38ab2) (w 0x21ae2ae886a91bf 0x348a007c3e5001d 0x10d469d4d2386a6 0x32062898c809a77)) (q (w 0x321a707cd510479 0x10a42264c878672 0x298e0da8a62889b 0x380a709cd291c25) (w 0x15846e94e038b52 0x1ba610d86e89ba7 0x34c2466c5631199 0x352448d4d319356)))) (q (q (q (w 0x35262b08e6e9237 0x2ae2722c5671c89 0x9ac4534ab98ace 0x22362b2888c914f) (w 0x19c2700cd631c01 0x6d46f44671979e 0x352c18f8c6c9bd3 0x122c61b8199098a)) (q (w 0x172c0798c3790de 0x175c2e4843107c2 0x30da737c5070af6 0x2eb446485c907ce) (w 0x232628384310af6 0x310a3b6c5790ed9 0x16c3144c378af6 0x310e0e08d028c53))) (q (q (w 0x334a63dc51318f5 0x12446af4cd3892e 0x32061378c808923 0x71a226c44f0899) (w 0xea460a41c78bb2 0x1b6626486d8982b 0x34c2675c0a719d5 0x14046334d038b52)) (q (w 0x229e2b288a698cf 0x155a698c0ff0835 0x140df8d411b72 0x357e19281ac800b) (w 0x36e6005800d0385 0x1f4a755c83905d9 0x2042756c7971216 0xb82757c80509ca))))) (q (q (q (q (w 0x248a170c695053e 0x3ac624789af0d7a 0x393a759c13d0cf1 0x1f24488c90b1222) (w 0x33343c14eb58f1a 0x24547094eb78be6 0x36ae6d587d09d73 0xa32745c8ab1d15)) (q (w 0x14ba75dc52b12d2 0x22cc4ae858f07ee 0x94c14686630cce 0x2bf657e858e87ef) (w 0x2dca4f6c2bb13d9 0x2d442984ebd8a8a 0x94c5384ebf8696 0x2e2e24a8b8a9d83))) (q (q (w 0x13e2761c6bd1211 0x26e2762c0450086 0x1ffc24b81ab09fe 0x3b1e3fe87a31006) (w 0x3ac25fcce5517f1 0x203c3e887ab09fe 0x2b9657285889d93 0xc601780310425)) (q (w 0x7a765c86f0425 0x62400f4ecd8316 0x3b464ae86509d9f 0x3b4e3e484c90f99) (w 0x1e6276ac21b0e35 0x26ba76bc21b043e 0x3b6e3d28ed98992 0x1e9a5eecbdd11fd)))) (q (q (q (w 0x1fd43ee8791182a 0x395453584049dbb 0x255c3d54edf8fea 0x1f6a770c80f0f7e) (w 0x3a8e75187a50942 0x3b8e436886f1171 0x3b963e489970f45 0x14a41a58e710ff1)) (q (w 0xbec19081ac9ce3 0x265c3e84ee785fa 0x265c3d04ee98f56 0x246449e4eeb8f8e) (w 0x29ca776c8171dd2 0x3bbe04f82311d96 0xb8a778c32b09f1 0x1de441942e38e62))) (q (q (w 0x248a779c7350eb2 0x67c2624ef5922a 0x1ee463887c09def 0x3be66a68ec698e3) (w 0x1e543d5827f0fa1 0x3bee3f688090fbe 0x3bf60d9821b15c9 0x36ae3e98dab0f95)) (q (w 0x3bfe22f818b08b5 0x16c2780c49517b9 0x2ec3c64f039b2e 0x12ac2b74f058f1e) (w 0x3c260068a749e0f 0x2e5a04ac0950b65 0x4fc6f24f0b892e 0x1eac73b8ed70366)))))))))) (q (q (q (q (q (q (q (w 0x202440b87d10f7e 0x3c3e0d5879a9e1b 0x94c0d5813f0dd1 0x202c3e987c10f5a) (w 0x1eac36c880e8dd3 0x2422788c8171006 0x3c143ca4f13892e 0x3c56197841c9e0b)) (q (w 0x121a78bc23310c1 0x120a78cc485067a 0x120a78dc339066a 0x379261ec487187a) (w 0x2ab43fd4f1d84d6 0x324e1618c92955b 0x3c7e3db81b30f91 0x1f543eb88fd0fb9))) (q (q (w 0x1eac34687be9e43 0x16c2346c8030fa2 0x146a710c4b51c42 0x5442424f238342) (w 0x1eb2792cc3d10de 0x9ac7884f27946e 0x3cae54d88049e53 0x1f42796c5010fb9)) (q (w 0xe62794c8171e52 0x3b844014f2f859e 0x3cc6205856e9dc3 0x66e0cb819b0909) (w 0x1212799c40d0add 0x1f8279ac1950322 0x120a79bc8050936 0x16ba79cc33b067e)))) (q (q (q (w 0x193c76a493f927e 0x3cf66da82849e77 0x41279fc9b51305 0x8cc37a4f4181ba) (w 0x1fe460a87949e87 0x13127a2c7ab0fbe 0x116c6a64f478a16 0xb4461e4f49898e)) (q (w 0x23c5bd8c829e97 0xaec2b3813f0446 0xe9424b89ec96f7 0x320e4a18e5a93db) (w 0x9fa572c55b15c9 0x2e322a3cb7b0a8e 0x3b2440146bd8d7a 0x3b264a4840496f7))) (q (q (w 0x35344c58b7b1011 0x3a5e74b8c4c96f7 0xdd27a6c5590fc9 0x70c4f44f4f80fa) (w 0x2fb20e1c00b001a 0x135c3e44f51893a 0x3d562158c849ea7 0x41406d80df06e5)) (q (w 0x3d6635b88649eaf 0x3be66b18d571df1 0x3d6e75189830f49 0x312a77ec2531df9) (w 0x26643d34f5d8ad2 0x3d860df884a9ebf 0x17427b1c2250f01 0x6d466b4f6584de))))) (q (q (q (q (w 0x1efc0d58123048a 0x3d9e6b187ab1006 0x3a6a7b4c1bf1a5d 0x3e43c64e9b8a22) (w 0xbb443a89a49ed7 0x393c3258b0090eb 0x1fb43d587950356 0x1ec27b6c7f90fa2)) (q (w 0x1f1a7b7c7b5119e 0x2db43ce4995932a 0x25a45b64f718f86 0x3dd648487aa9ee7) (w 0x13621984350099 0x202259cc9a71671 0x11727bbc7b9049a 0x227c02485a50312))) (q (q (w 0x10bc097845c9ef3 0x1f7424887fe9ef7 0x188c40f44918fd2 0x150c495846e8c47) (w 0x201a7bec2bb11d6 0x2e4463744918922 0x4f42254f7f849e 0x4cc5494f81842e)) (q (w 0x1eec4e387be9f07 0x10cc21a804e9f0b 0x203c2128802809f 0x3e2648a8cd29f0f) (w 0x216e25a885b1ab5 0x3e2e25284291dfd 0x2022037c06f0045 0x32ca7c6c80311ba)))) (q (q (q (w 0x36d43774cb380b6 0x3e3e3f8878d0f46 0x122a7c8c4d70f55 0x3e4e4378f251666) (w 0x2c6e3b48b1b0ec9 0x9bc0a281bf042d 0x3e5e7ab80d09f2b 0x2ce62d18b390b3d)) (q (w 0x1fc43da89a50f41 0x21d43cd4f998fea 0x233a7cdc7c90f5e 0x24443cd4f9d9252) (w 0x10a46604f9f8f02 0x17e412382849983 0x3afa2fcce2716a2 0x99c3e34ae395c6))) (q (q (w 0x27864f087a89d7f 0x1f227d0c0f90f0d 0x99c3e64fa384ce 0x133c0d3852a9f4b) (w 0x6a4267852a834f 0x3e9e21a86fa8353 0x9c400380030061 0x1e09f81608007)) (q (w 0x1fca018c1130275 0x17e440f4eeb9dd6 0x20244b187b89f53 0x1f6c5c687a49f57) (w 0x1af635e89229f5b 0x33327d7c6970719 0x86c0fb4fb192d2 0xa541684fb384ce)))))) (q (q (q (q (q (w 0x379e6f387ae852b 0x162a6d0cda11ed9 0x3db61248c231722 0x1a8a7dac5130b91) (w 0x143c7b246a39afe 0x3ede099845c9ecb 0x227a7dcc4290aad 0x3eee5f9866b01c2)) (q (w 0x4c4644831d0091 0x10ac5ad84610266 0x143428380389913 0x2d2428789509f7b) (w 0xf941f38071005e 0x3d25a4c399073a 0x1eba7dfc5bf0b82 0x193c5644fc1904a))) (q (q (w 0x6ac5c382849593 0x155455d4b8784a6 0x12f418f84c49f87 0x4642a7855312a2) (w 0x3df624a8f7c92a3 0x16842cf83c70021 0x214c4914fc58bb2 0x362429c21f027e)) (q (w 0x32d60448233196a 0xab44d84fc78036 0xde25c2c555170a 0x359c0f2845701ca) (w 0x3f26044822f11ce 0x22cc26383b10b15 0x4c4326891108ba 0x197c5b583a70946)))) (q (q (q (w 0xd8c0db87ef1bea 0x264c2a8835b06c2 0x39445e8817154e 0x10c02282430022) (w 0x1f4c11087e10112 0x3f1c3cb8b851f92 0x2a9e1b1865e8763 0x37d61bc8373055a)) (q (w 0x15ba553c361154d 0x26c422b8fcb8bb6 0x37d45e18c8f154e 0x2e141d881e90262) (w 0x2a9a1d8c0890086 0xacc32189b10262 0x10721d8c0890762 0x8a321c333067e))) (q (q (w 0x155414e407b80f6 0x3c41f54aa78aa6 0x37d65548ef6970b 0x242477bc70512b1) (w 0x4415783789f9b 0x3f3e5ac80870b36 0x5da7e8c05b19a1 0xbc400d417787b6)) (q (w 0x3f5615c88b09fa7 0x48c24e84d704f5 0x117c08e81ca84f7 0x2afc1bc855100ee) (w 0x42c5214fd78566 0x3f6e48887d29fb3 0x3f7633d868f196d 0x1227efc0e9020d))))) (q (q (q (q (w 0x22ac7be4fe19ef6 0x30327bec569122a 0x37c5b34c0d89b2 0x2d9e06c80d506f2) (w 0x306a7a7c3631e9d 0xe7260dc08f0ad6 0x2c6e5c6871b96 0xd7c1ba801d00da)) (q (w 0x2c1e580209fc7 0x3f9664a80a906e6 0x3c47f3c2d912b5 0x2d1c3434fe980aa) (w 0x15740e74b4786be 0x1f1c1358ed49fd7 0x1c2c4ac4ed58f6a 0x2a6446c4fed8c9e))) (q (q (w 0x3fbe7f48c949533 0xe741cc80f11fc9 0x2a045674fe586be 0x193c7f8c565127a) (w 0x3fce33086570cca 0xe6253bc55d14ed 0x3cec3854ff581e2 0x16ba79dc8d704d6)) (q (w 0x2a627fbc8171cee 0x3b2a54cc1b3048a 0x206c0df833b04ee 0x8c453d8ac3013e) (w 0xb6402a8c949587 0x9242c54ecb968e 0x3fee70a88969ff3 0x24963c489250fc5)))) (q (q (q (w 0x225a7fec2490fa1 0x19fc5484b4d969a 0x270e4e189d09fff 0xafe33f8a23057d) (w 0x1c2c32788ab1385 0x288e30d80c09387 0x40061d589191c9d 0x235a801c3bd0fd9)) (q (w 0x270e40b8d331386 0x1f8a699c0ef0cf1 0x282c40b5003a006 0x13c0288a94a00b) (w 0x1f42026c435009a 0x393c3c5404f9386 0x23c3e440518f8e 0x14e42ac838b0f1a))) (q (q (w 0x13e02787949387 0x1004354864f1c9d 0x31b425d4a9581f2 0x40261ea8816a00f) (w 0xf3a805cc1b0f19 0x135c38e500d8086 0x2f9419383ce8e3b 0x403e1af8cb51a2e)) (q (w 0x23325f7cbef1cb5 0x40461d383d906ba 0x2fbc1eb85431199 0x233628184950746) (w 0x243417384671715 0x1aac463867f12ba 0xd407c84070d52 0x2e2e0d584950696))))))) (q (q (q (q (w 0x3f0a4f6cfdd13d9 0x155c4ff82ad1912 0x27fe1af89a907da 0xdd47e1c2b5079d) (w 0x1182809c35f1326 0xd84156837700b6 0xa447068048a02b 0x16c0728437064e)) (q (w 0x405e06f80668523 0xbfa80cc417083a 0x121a80dc459006e 0x10a44588c919922) (w 0x326e64d8a10a03b 0x24dc53980eb1e81 0x3627a0c2330372 0x32d404380d516e2))) (q (q (w 0x34047fa40d98466 0x2dc60dc81bb05ae 0x30f2586c4cf1619 0x1f4261ec39701e2) (w 0x26fa47cc8f9036e 0xe5442f49bf8782 0x13a1cac0f10156 0xfcc3f68795074a)) (q (w 0x193c3858cb8809f 0xdd4193899290bf 0x15948048eec9feb 0x20243fc87d1102e) (w 0x1f7c1a582be9ddb 0x15bc5198665091a 0x1d7439c85db199a 0x1e5440b826b0ff2)))) (w 0x3bb423287ab06f6 0x13e3fc804f0fa2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447574532),(1,631411686762739092706796355746),(2,631424986238126017978182123670),(3,732891939128536614101915607048),(7,77077249216667869783638070),(8,139101912670389),(9,188421),(13,1638537),(14,945863685968167058),(15,125356406571173),(16,1026932878649893058),(17,13020446866),(22,68915708509054978382643348),(23,106663500767378),(24,100067236470951),(25,8191322758109136871586),(27,1245321),(28,1035941177416278210),(32,224855228514308),(36,13691617436),(37,26105479174),(38,8781695141208124833938),(39,76776087826061566940479612),(40,11437990232082212454487),(44,1148547113099509926),(45,15906611389),(50,8412562075508719059092),(51,88521290514584),(52,1450158),(53,123159329751240),(55,106664641708181),(60,18522243093),(61,873797844385079445),(69,114912791199944),(72,152837887819799),(73,1071985919501590726),(74,314474553264303625318252920892),(75,873798943896707223),(81,968380583385489559),(84,819742003801809042),(85,963857191877664914),(86,963870386017198226),(87,963870386419859607),(88,963870386419851410),(91,1062977070778040521),(92,12987070831177568550944),(93,69827377815653),(98,1144050656874512500),(105,16712007737),(107,64684320570944889677881480),(108,9187487473233535639688),(110,828761849185181853),(125,158336117121048),(129,1450156),(130,123156108132508),(131,123156108132504),(132,123156108116120),(136,75567051231399206819635348),(147,4612167960768899620909),(148,1315106069726691365),(149,1315106070263595045),(154,98967590576290),(155,125355869642914),(156,125356406513826),(157,100067236438178),(160,3763586174641670250533),(161,6004321182859828947092691524853768),(166,126456052433063),(167,126455515504802),(168,131404995747998),(169,14130777986337360748585),(171,13577299093588237688869),(172,13135203304895010471941),(187,1013428127551529110),(188,114859537981681790452383789),(189,792371089490496879792197279752),(190,2393611567964845825529315490037810),(193,15302221989),(201,8707723493685574607012),(205,1044962122311000235),(210,1013432526134689918),(211,13577299093040092520489),(212,1657385143193370669),(214,123159329751244),(215,123159329734856),(216,178125917454405),(225,1126029112546607284),(227,1139548161390157976),(229,11363464596172608667668),(234,314474553264303626418704318526),(247,9445746396615687766168),(248,2695465),(250,3514649),(256,1396185707164516374),(266,8486358059002946240662),(285,309520072064585049300930019364),(286,1144037462734979188),(287,3514697),(293,89766579389481654870900744),(295,208915598835757),(299,208915598319661),(303,16912982196),(304,210015244632158),(314,17047216310),(315,14429970591),(317,127244054655354699497513001),(318,2548009),(319,31133049957880832020783129),(320,1711436585662947388),(323,11806479191216153337888),(328,9224430504276464787645),(330,963883583579685063),(332,1035952722691031239),(337,208915598835820),(338,178127595208773),(347,1035945575865450695),(350,179226167279687),(354,77077839584549566758051999),(357,99438502518291394397257750),(360,963883583378350274),(361,1035945575462789314),(362,1035945575865442498),(363,819753549076562071),(364,1035941177416278213),(368,103672657517542238421852230),(369,125351037075500),(373,1049456374747553989),(374,169331569106985),(394,208915598770277),(418,12986944728738331992137),(422,1513262256791060552),(425,136904567234744),(426,1148547113099608242),(427,1387177408465379364),(428,13134568225872584024105),(446,828761847507370120),(447,140754199945369),(448,25502392421),(449,17181909049),(450,77682819007702244307648708),(458,8228238766452373651607),(469,1720444883154165815),(470,633901773896640339969205616844),(472,9372067511657896845438),(500,139653010940118),(502,1126025815018348707),(507,2535573579909677812471926071099424),(510,1071983720074371111),(547,13134568226422339960868),(548,4280108551392136175657),(549,108203214755541699464314918),(550,8597214187470238179509),(552,139653681111143),(569,3121449),(576,1076489519061254295),(584,886435798775308944917094318186),(607,1071986469458493610),(608,68010268698597895953383573),(617,13134563722822712467501),(624,107599010100150317097787465),(625,208915598712877),(633,138554371817700),(634,9335124487216333217962),(642,21103664908435791838282698514500304966),(650,139654017663206),(651,968378385838825619),(675,31133455808768451767771161),(676,15790944415629657653301),(687,1837536825540640820),(711,1711436585126035509),(718,1139541013490868413),(750,3800475159739217780742),(751,77681785949476976015360136),(752,459389154841640964),(753,26373832708),(754,3383611),(755,1783467236833492996),(756,342312607295864836),(757,8523224525002509672598),(758,3481929),(759,15680799872945920483376),(760,13023887761979814256688),(761,3547457),(762,4686036009554618859612),(763,1747438439814529028),(764,118788768035652150826680324),(765,15643370463039981240370),(766,1823999633479827460),(767,15237542093418371104818),(768,3416427),(769,1073790980),(770,3023129),(771,13758865588),(772,6247269378149745373585345316175876),(773,3252501),(774,3186967),(775,140204444549345),(777,26598581893041405328302085),(778,3449113),(780,3416421),(781,3547417),(782,432363707780169734),(785,19663028230),(786,3252517),(788,15906562237),(789,12618104424505583263766),(790,459396851423117318),(793,123708212748441),(794,3416373),(796,3547433),(797,1346618072978554884),(798,1139539913710731452),(801,1153052911347556512),(802,3449141),(804,3547445),(805,2629943),(807,3449143),(810,3547447),(811,3383679),(812,3416379),(814,3547451),(815,1144020968852832382),(821,1148557009039925468),(822,3383643),(823,2711877),(824,7220805245384278297737947089797161),(827,127008023060630),(828,1121500773102297254),(831,3449161),(832,71939646596776409353797790),(833,2941257),(835,14899929238),(836,3219787),(838,623990695286975251352960983122),(839,3383639),(841,693273021061307823869334331412),(843,3514711),(845,1044962122512498852),(846,3416411),(847,15385116046008047517746),(849,77380661420837475853197487),(854,3514721),(855,15532689998597723930674),(858,15301681225),(859,3449189),(860,15302459497),(862,272378244514564326115212976169),(864,1616862093134118974),(865,3481959),(868,9445872513897794724034),(869,1044962122310148135),(871,3481963),(875,3023201),(876,4686004478308906418217),(879,1787997229639565364),(880,1612358492500041798),(881,1819522427031158836),(882,486445391383273513),(883,267426484136043858984283013152),(884,628943059907026580867126313022),(885,56628875812905),(886,12080996517),(887,11806353089326538367001),(888,9224444022773874507949),(889,1441184869798772777),(890,136904701452472),(892,1711436585663029340),(893,8412544059460740726932),(898,3137905),(899,75264044950178665644368008),(905,1044961022799651021),(906,9187505471133934075928),(907,38386641791579700427374617),(908,6973698021711395790996),(909,93696104730989123407880214),(910,563005482919698473),(913,436893697028702212),(916,126450884452392),(923,2031632),(926,4612167959116612280361),(927,14430011540),(928,1328603674469072900),(929,623997346445266223230250221770),(934,589329282504779927391449628818),(944,11806479210458009501721),(947,127243796369427315324141590),(950,1153060608600146101),(1024,136354744139893),(1036,125908175839380),(1037,968389381894627481),(1038,99139812883294132015538193),(1039,26306805766),(1040,1612347497383649353),(1041,1040453574143393993),(1042,208915598770229),(1043,208915598712885),(1044,1720444884563640375),(1045,210015244632119),(1046,139104127639708),(1047,3383607),(1048,1711436585059000380),(1049,342297762009759748),(1050,1026943874704900191),(1051,13208400240362920927270),(1052,2629941),(1053,75566645434563579096678556),(1054,71335072983970160288563362),(1055,1126029114962755762),(1056,767558491468922935149192429609),(1057,93696436884972440864047129),(1058,3481957),(1059,126038966321532126752079925),(1060,2941239),(1061,1126025815018324131),(1062,1040435979809480854),(1063,3137833),(1064,2941225),(1065,272378244514564303023790956580),(1066,1053968771675185248),(1067,1040457421897146534),(1068,3383659),(1069,38884543575618494592177053263647555644),(1070,1630363545429123114),(1071,11475018866699480522814),(1072,140204444491960),(1073,6752323574330410852500),(1074,1603350193733672996),(1075,3383655),(1076,1612358492500041766),(1077,3984951637364596711465),(1078,1121496924677259414),(1079,113262516822174),(1080,14430027926),(1081,140754200355045),(1082,58830650515497),(1083,3947941025936226435076),(1084,118211594076231),(1085,7017978670445036369236735538806788),(1086,139104932864184),(1087,3137889),(1088,3137879),(1089,103366958029716727928602697),(1090,1414164371411976234),(1091,1044962122310475815),(1092,1148541614467727510),(1093,140202833797270),(1094,1030031100196445177233518551090),(1095,210015244697697),(1096,2393611568569308744343829332148274),(1097,115458653790277),(1098,1589840495369896030),(1099,11437512784544570728486),(1100,136904701681848),(1101,16711614569),(1102,1013428127752511638),(1103,139104127590556),(1104,17181909097),(1105,10920940906132227260441),(1106,1720444884563583038),(1107,314474550939730097970090131460),(1108,35667112162819390719803433),(1109,3449175),(1110,3137845),(1111,125356406186101),(1112,1121527164602982598),(1113,3416445),(1114,3481897),(1115,208915598835804),(1116,1121500773102297238),(1117,210015244443710),(1118,1031439776073744532),(1119,140754199961781),(1120,1139547610023387317),(1121,8781695141208057897161),(1122,1337603178216489008),(1123,3449129),(1124,1153061708111864023),(1125,70730646976650492236333156),(1126,572013784035156041),(1127,13577290084191100805168),(1128,13577299093589848760393),(1129,9445854472559705653253),(1130,138003609215126),(1131,210015244501047),(1132,175925551865888),(1133,12986944728738331959321),(1134,108203214782563847118823494),(1135,1711493214806974556),(1136,103367511445549738097262662),(1137,3121461),(1138,1333122118308929541),(1139,136904768413877),(1140,12987079853770187407440),(1141,103366367679854926216224793),(1142,1126029114828538034),(1143,886400735498763035597200875593),(1144,1121499673590669476),(1145,828746454143139873),(1146,136904768397465),(1147,1396180759429439510),(1148,93701048998870220475400230),(1149,628944270603931833339567570996),(1150,1720444883825336407),(1151,13208440772759567261766),(1152,1044962120432017571),(1153,1071983718196240547),(1154,1711436585663037537),(1155,1720444884563615838),(1156,1657385143260479529),(1157,103366625961301253300871193),(1158,10920940896786378440712),(1159,93696437024584029312434198),(1160,3468384250458863493145),(1161,619041959399944847107084877986),(1162,3449191),(1163,3137895),(1164,3137847),(1165,9298194941131547992188),(1166,4685896363877215911974),(1167,35062796835971865197821993),(1168,12986944728738600509513),(1169,108202919607636519910039593),(1170,871577495398697195137036648534),(1171,9187518998432739565704),(1172,3023205),(1173,2617376772),(1174,14094073925),(1175,118210789040281),(1176,8458284770975044420168262655295524),(1177,11363716799950966136868),(1178,13208400240362920927302),(1179,9187446923243293974664),(1180,3121505),(1181,309520072249205632218914324512),(1182,210015244697694),(1183,314474553264303626417764794428),(1184,828761847977156744),(1185,1616852746614145104),(1186,4685968450061844742199),(1187,115759001155155279460483110),(1188,2892119),(1189,12654903335411828588576),(1190,240188780772721991280060981273),(1191,127008492937417),(1192,1071985917756334243),(1193,289704266022895523335074406425),(1194,314465182982266348834113601561),(1195,495454789661270057),(1196,210015244697710),(1197,14899929286),(1198,3481969),(1199,27985420389),(1200,1153061709319880926),(1201,208915598639157),(1202,9187550532427633672358),(1203,828762948696850495),(1204,3023169),(1205,9224389965832370176180),(1206,2109625644049796111800783471951894),(1207,9298122893429356421191),(1208,1126024165750923445),(1209,9224412494276874133685),(1210,4685999972508376809534),(1211,4686036004052966744086),(1212,37783285708923811433717782),(1213,4612140935871996698660),(1214,9445881521098995851486),(1215,70126147164355531449475221),(1216,13134604257418516668484),(1217,1657384043480219689),(1218,1711436585059000412),(1219,1148557009912447198),(1220,9298285043914112540867),(1221,128658297356387),(1222,8191322758108935610527),(1223,1728598),(1224,9445881521097653280927),(1225,14765711508),(1226,93700015981198792729231398),(1227,170431214968873),(1228,13577366647034436395081),(1229,139652943569070),(1230,139103322218668),(1231,130307833176236),(1232,1441221703773913129),(1233,1543634948),(1234,1603340297994412073),(1235,130307833233565),(1236,137454121558163),(1237,139653413519479),(1238,139652339515511),(1239,1657385143260454953),(1240,14094467229),(1241,125357950304453),(1242,3121521),(1243,37783212003037601944174652),(1244,37783212003037601944010800),(1245,999917328266600627),(1246,1720444883825385566),(1247,1013431975708008608),(1248,38387748690813462359294000),(1249,56829121659850904240735695283354796119),(1250,99139185693987379016704070),(1251,1711436585663029308),(1252,12618144968447101689926),(1253,8781690634858913194150),(1254,1441205211233689625),(1255,1135030265494208708),(1256,11437553330685045260313),(1257,93095700645378154624909366),(1258,1026943868732211293),(1259,990895282853224601),(1260,128658162294893),(1261,100065759141929),(1262,12215058489),(1263,9224317896142966136995),(1264,16644866153),(1265,1071984270166769859),(1266,936859236700807304),(1267,1004420374849577106),(1268,137454725652658),(1269,1126029113553232035),(1270,3800466176181677662233),(1271,1144037465621381295),(1272,107598678076774687773073476),(1273,5152356031837896849611900964274244),(1274,1720501513707577438),(1275,1053965466496483421),(1276,13577488244774198181912),(1277,123160269299912),(1278,911193389528049968857140174872),(1279,75566534727077540820066460),(1280,8781708636060866953378),(1281,9224430507026988785826),(1282,1071983718196175011),(1283,8818561578617231671459),(1284,1139536613967569060),(1285,1144037459111157853),(1286,1914090322020401200),(1287,1441220604396503088),(1288,1441220603993841712),(1289,1044957722989633672),(1290,69219341984065531151794349),(1291,118210587443348),(1292,9224435015573009064111),(1293,139653010866271),(1294,4686004475009901699113),(1295,248),(1296,1008923976355536948),(1297,130869466852459754039721992),(1298,38387748726837310904746039),(1299,136904768413849),(1300,1474612),(1301,1144039664039944292),(1302,562164749229097570219685738810010436157444),(1303,40),(1304,1585390220445679633),(1305,140754200355017),(1306,12101964889460054884359),(1307,1441185969646010409),(1308,140754199961753),(1309,1062977070912282820),(1310,139653010841695),(1311,125907638993091),(1312,13577290084191100805161),(1313,70126220951341722899071142),(1314,93696437024584029312532502),(1315,1121524415688654920),(1316,175926021627945),(1317,175930383704105),(1318,238052790673449),(1319,210564999979049),(1320,572022030170759209),(1321,2231322579063310946033274303692873),(1322,2080894),(1323,3137857),(1324,140754200338633),(1325,1544804499096191070),(1326,12654903335411828580425),(1327,1044962122511458341),(1328,136355146358895),(1329,563000535117373482),(1330,9187528013321461309521),(1331,11363716797751741530117),(1332,140754468823269),(1333,1053952271081807953),(1334,233104988881006),(1335,197370860978286),(1336,1441205211099373593),(1337,7932955736791659724953),(1338,8560320698773868544162),(1339,11363649243757330972692),(1340,999917328870596761),(1341,122060220588185),(1342,126450682921004),(1343,111225861363988196437336105),(1344,14429184023),(1345,12986944728738600394777),(1346,695753737396680979931659051033),(1347,22971546112217694292983812),(1348,75264229485196483270402144),(1349,1153060608599883932),(1350,881484036772988555007718367300),(1351,13577299091390624178253),(1352,812120101089506725772176728089),(1353,1058471819668201636),(1354,29319919527920164950958105),(1355,684594975807438871),(1356,4279896856919875518484),(1357,1053967665653997668),(1358,1062975421307985957),(1359,10920940896786378424337),(1360,8523364145387386757278),(1361,1040449725517078678),(1362,2393611567964845825529315489890340),(1363,909835989534924979),(1364,11544125607),(1365,1062978720246833316),(1366,1144042963245850720),(1367,1062977070912282788),(1368,1144042960293060660),(1369,1035926878865449012),(1370,1053941275630002228),(1371,1835104),(1372,2353031892268108333498499408142386),(1373,125908847050947),(1374,6247269382985485545527061094907908),(1375,125908847050953),(1376,14765711381),(1377,75263749806792479216001177),(1378,208915598680117),(1379,129757876101321),(1380,770036485655017984006213910532),(1381,163834346430501),(1382,38388006990260992337059865),(1383,1396185707231764502),(1384,14765711556),(1385,1071983720276877513),(1386,270246217433563177),(1387,855785096552505507),(1388,8539439201738238939217150706262041),(1389,8781690634857772146863),(1390,12986944728738331992096),(1391,812120101089475198925517692953),(1392,1126029113553248419),(1393,7464199113295060534021025393852420),(1394,37782326334113491792052244),(1395,1441221706256916505),(1396,619041354937048563787398414516),(1397,812120101421584147895967621145),(1398,123159329734855),(1399,7139648369266013069690484497104900),(1400,563000534714720292),(1401,7971749580360959183497379451109380),(1402,3121463),(1403,9187550532427432255689),(1404,2892097),(1405,911155304711952479933169713156),(1406,309517654397557393561749987360),(1407,579425459516211988989116661816),(1408,11806353090426049994777),(1409,9187541525228378931364),(1410,9335178530961013440693),(1411,37783211994024354570231881),(1412,37782916629923850497703956),(1413,115154796490757797417754665),(1414,13577285580590332354601),(1415,4612176934977100890116),(1416,2231322579063163345058536637382704),(1417,69826908160053),(1418,12618104419557713788935),(1419,139103322169492),(1420,9445746396615687774357),(1421,10921499411314121310225),(1422,202317522337809),(1423,89468922835185321613008903),(1424,68726389399593),(1425,1153045214564450385),(1426,14094366441079263117406),(1427,15435874308),(1428,1490998),(1429,1715923141249351754),(1430,9445746396615419691168),(1431,999917328870596767),(1432,1026932878649909445),(1433,1049464071194730693),(1434,70428341721277888735010964),(1435,2064508),(1436,77380587633866129220010164),(1437,4612104877383062962180),(1438,83564494454788),(1439,810733705035440277),(1440,1026938371308290143),(1441,12101964889459450740753),(1442,1076486768202145989),(1443,1035946125218586774),(1444,631420452360492119442897518771),(1445,13245325253707731623977),(1446,2393611564941719444090022309281830),(1447,70126184003807081819349128),(1448,342300510788829188),(1449,70126184003808730751205512),(1450,19608344260406572436250161416688418824),(1451,846777897163571353),(1452,1121499673456427161),(1453,130307900350620),(1454,123160268906652),(1455,1589804757349236768),(1456,309520677413154768028051324978),(1457,1076483471210889374),(1458,8560298168681439461512),(1459,8265024151714182365320),(1460,8264970093125491130504),(1461,93694961032856553415655449),(1462,175925887426601),(1463,10920940896786378440740),(1464,571993285661097734228594057362),(1465,11437553313642615029798),(1466,1585320401323089993),(1467,1148557009174143198),(1468,1153061708313116883),(1469,9298212981921558216828),(1470,2988701326904075010052),(1471,1153058406019793048),(1472,1135007170179334207),(1473,1720444884563615806),(1474,1008928926440472727),(1475,4612100383681724981289),(1476,11363716796102272720937),(1477,255044967938511257852405162009),(1478,13577299091390355546153),(1479,1153045214564843613),(1480,3121473),(1481,1445724207648178236),(1482,37783211994005110969008176),(1483,4612181473767006314537),(1484,4686036009554618990684),(1485,8486331036855090561174),(1486,9371954894724815183924),(1487,3579033175408131489796),(1488,1540300897455366166),(1489,9408807852129016660127),(1490,89464348029144242225225766),(1491,12618104424505583263814),(1492,139104932921569),(1493,1720444884563615831),(1494,1153061708111863998),(1495,30528181035036517274271748),(1496,106390158035981836896362576),(1497,9224435015574619766949),(1498,103915862737067),(1499,13826089157),(1500,968380584526364818),(1501,1720444884563640407),(1502,1067478469435760834),(1503,1035927981933428788),(1504,6288116494233228545185136960225321),(1505,16980353196),(1506,1053968768722395188),(1507,64685316704144714168991890),(1508,11437512784544503603238),(1509,1031425481885638804),(1510,1824041417069395992),(1511,1603340847951945733),(1512,1062975419295498403),(1513,2231322579063310946032724212260889),(1514,4612181471567781789744),(1515,136901614280841),(1516,8744675526429528965284),(1517,1044961019980849315),(1518,4685954937063872184382),(1519,1950092727538876464),(1520,1724912746170351664),(1521,1630363545429123146),(1522,120960373399705),(1523,137454121312403),(1524,19608465940004077581156766140342878233),(1525,1026945523302072517),(1526,4612154448320549060676),(1527,314470019275912684102467903561),(1528,13134644789265474297892),(1529,140204712927420),(1530,1035952723227951303),(1531,32342566127356713823182873),(1532,96722699654286716575383608),(1533,1333105624627839001),(1534,1153058409308528824),(1535,89464347903043452390391833),(1536,11363757330148522106900),(1537,109411845445267746617811037),(1538,126457461932231),(1539,210015244525623),(1540,230905965453367),(1541,9298194966420449648764),(1542,1747456585581592580),(1543,125355869659301),(1544,1032497610030232486351093956709),(1545,9187550532427432140998),(1546,3726679203735130152985),(1547,878300893853974677),(1548,1026941675011375252),(1549,1540284404713578521),(1550,93696104703966975753502742),(1551,13208400238713586335751),(1552,100067572039847),(1553,175930249502761),(1554,563009330807742484),(1555,810737553594581141),(1556,116012302827723),(1557,89464347903039054343864345),(1558,137454121836722),(1559,1157564759057105085),(1560,15532680960609324802084),(1561,1720480069539774574),(1562,1121522214787014809),(1563,1153061708111470767),(1564,4764860420),(1565,3726584599003481112582),(1566,70126220951346671708127383),(1567,574474002033287802400930152614),(1568,1076488969238724799),(1569,1148518521434792083),(1570,9445881521098995777743),(1571,1153061708111732943),(1572,292188912068190231887702704178),(1573,13208400242012121243718),(1574,1441220606745305113),(1575,96722330530269454285119540),(1576,9445881521098123174039),(1577,633902378359536632635680432310),(1578,1035927981933961268),(1579,12214280245),(1580,12215287859),(1581,229256563949676),(1582,4686036009554618974302),(1583,1004412131129745566),(1584,8781695141208057634991),(1585,4612222002314556809284),(1586,871539107576435633691048329220),(1587,4686036009554014961705),(1588,7268580172176368091228),(1589,77379554490089513860825288),(1590,13691871431),(1591,1441220604396503085),(1592,9372081023009689075764),(1593,122060220784841),(1594,1071983720276762790),(1595,1053941277240696884),(1596,88521290481813),(1597,9408884439713913954479),(1598,963877533245440151),(1599,7896107292886314451095),(1600,9408879931715770310831),(1601,272379453477299947440639180873),(1602,1044961022799659209),(1603,76775977100566077621444782),(1604,75566534727074790765928604),(1605,13825851550),(1606,103366958043230825345597513),(1607,15101305004),(1608,72241878051680066446213282),(1609,8560329692229160845491),(1610,819742003801809045),(1611,1715931938416296016),(1612,9335124487216131555484),(1613,4612208495361549328432),(1614,138553297707180),(1615,9298154409834480812185),(1616,7933050311282644942999),(1617,2170475350251322772960522405298198),(1618,9445746397715065536672),(1619,69827377938485),(1620,11437553347177786826774),(1621,230905830891561),(1622,1035951071812124711),(1623,93696104897622309620465686),(1624,1153061709118160991),(1625,8744752085973725454484),(1626,1121495823554912392),(1627,1540287703919812681),(1628,14094456525166236852286),(1629,9408884439712907468966),(1630,950362887616233629),(1631,9445881521098727080111),(1632,71939609694274465945895078),(1633,9335002860335821774996),(1634,9445872513896586518699),(1635,140204713017569),(1636,1058459173606678686),(1637,8707894651363544965283),(1638,1441205211233591321),(1639,9371972933316875624566),(1640,1153060609606910133),(1641,1612347497383387177),(1642,136901614297225),(1643,287220829678273770093497679908),(1644,1071985918092066983),(1645,314472437348885818448208855072),(1646,9408915964910835785879),(1647,1139536612960870563),(1648,123709152395412),(1649,127008827957394),(1650,4564091869675275043375479822418066),(1651,1031445275041169564),(1652,1148547112495603902),(1653,631416523351560355849295945879),(1654,4612208489314638037017),(1655,571995401465880107155968999574),(1656,77077544364569200577241246),(1657,8523364145386782736542),(1658,4612208496464551018537),(1659,1715905546915610672),(1660,1558357077809397842),(1661,8781690634858913095846),(1662,15827743316089602965536),(1663,6653254339484773011377285245894726),(1664,1040449724778561682),(1665,14094348423388057296958),(1666,1148557008368713906),(1667,1148557009174143183),(1668,1157548814259339460),(1669,14094467165),(1670,209461126275113),(1671,127008962658505),(1672,9408965508355698647199),(1673,107598788757237480561221673),(1674,13020618931),(1675,118210654806169),(1676,1148548762635583678),(1677,8523395679382683369625),(1678,1040449724778717363),(1679,1153045213423902880),(1680,1031449123667640470),(1681,9187509974187832975508),(1682,136353804632183),(1683,911194599560998528318778089526),(1684,126458199982199),(1685,108203546810446375008526409),(1686,1724931987757932569),(1687,1126026914529951907),(1688,9445746397716004724889),(1689,9187302806956109193367),(1690,7261682063567330876760837795414116),(1691,8597182655677521797317),(1692,108203214782565496453390374),(1693,9224444020573777477795),(1694,108207494967681382668992564),(1695,13245325253707664465993),(1696,1148531167496429731),(1697,1130496976099770531),(1698,11806735945875688243254),(1699,1950111969126457369),(1700,616549454598763710637639794791),(1701,9224435015574619676847),(1702,138554170441837),(1703,1144052860529148088),(1704,138555109572725),(1705,70728875625312369072988214),(1706,139653413257335),(1707,1026919679476400189),(1708,16913113277),(1709,14020579463684779049020),(1710,139654621479031),(1711,130307161989326),(1712,963883583378350277),(1713,138553767395445),(1714,9372081021909909012598),(1715,828762948898160788),(1716,13893099702),(1717,1144052859253260407),(1718,7896017181307992719446),(1719,886435798775290912920895815776),(1720,9372081023006467391604),(1721,9372080995514918551668),(1722,138555109965941),(1723,1135033562149388348),(1724,9372081033454781128885),(1725,1135033562149388341),(1726,824258248618221716),(1727,9445881521098123108527),(1728,108208159068491231755042940),(1729,995395035397914781),(1730,1040455772025438319),(1731,14020579437296499982428),(1732,628943061087708303263361646644),(1733,13134969048988400787492),(1734,1135033562149847092),(1735,9371909858729145581654),(1736,37782916841619424618651689),(1737,1053942376752324662),(1738,113262516879511),(1739,128658296529007),(1740,96723363737088766369562686),(1741,1135006070466191397),(1742,8523251546600273993878),(1743,67405510600343111440179366),(1744,9298167937126104236156),(1745,619041051967638313395102867634),(1746,9224435015573008916643),(1747,7933045816481526595733),(1748,14020534401300226211936),(1749,9372081023009689092150),(1750,139654017630367),(1751,9224435015574619766959),(1752,106663500767381),(1753,1058470720022175893),(1754,15301640241),(1755,13577830519445658599524),(1756,107214598996147),(1757,11438017271274175905848),(1758,11806952091167528255520),(1759,6937163505070396479972924734455863),(1760,59487618320241413441401022964531200087),(1761,120960373203097),(1762,8633886944255905005674),(1763,77379554490089510639173781),(1764,13577366648683972329520),(1765,8486470663288422678678),(1766,7010587004609114611861),(1767,1126024165751013559),(1768,176480140050542),(1769,25636626535),(1770,4612181471567781789737),(1771,126456051843135),(1772,886435797668008844055861067831),(1773,1126024165750775971),(1774,1387235144369602662),(1775,616564567795137668498136162460),(1776,1144052859253735550),(1777,1053968768856571964),(1778,314472437348728171568046686246),(1779,1441251948396789814),(1780,6715186864861521289238),(1781,1135037413527888044),(1782,8523251547150365376687),(1783,5152351081589192621469306923368650),(1784,1711436585663029301),(1785,14094348400292474568798),(1786,75566534713553545113993383),(1787,1040444774828761246),(1788,1053942376886517823),(1789,9224421501476128989362),(1790,14094366414690984050782),(1791,14094339393093219680350),(1792,115763945441081562302840900),(1793,14094366441085101662302),(1794,15827743316089871458377),(1795,14056981992950951878692),(1796,1040455772025512107),(1797,11438017263577594773576),(1798,75566571647587285131042989),(1799,9372081032905025290358),(1800,14020579437296499900508),(1801,886435798775245876924085239894),(1802,17047142463),(1803,77379554490081816876408983),(1804,15680263946240000843814),(1805,15680295471437325279305),(1806,1414199006632255530),(1807,71637525831346041698820274),(1808,314472437348935365191338115134),(1809,7261667193775690864698633392783458),(1810,107599010113662765448470569),(1811,175926021652497),(1812,1585320401323098129),(1813,123157382692915),(1814,117659824472115),(1815,9298122853295772704854),(1816,1878061524934500426),(1817,1724948483184304198),(1818,15532730515048565719065),(1819,14130777965446639796249),(1820,968380583385440407),(1821,124825944586065824656441366),(1822,9224430489982008205461),(1823,9445881521099196784815),(1824,99140403674553777119756305),(1825,8707894651363544907947),(1826,76169706153074430642503767),(1827,76171551079744411880890524),(1828,131407344877727),(1829,1053968768856727658),(1830,1035953270701187124),(1831,170430141227033),(1832,1630361895893246026),(1833,1035945569489346646),(1834,1053965468308422689),(1835,6288126397753543026389018359554098),(1836,11438035294468778672234),(1837,108202919607636519910301769),(1838,4612181473767006634025),(1839,1116991667460038697),(1840,878301993499820183),(1841,1891580570757857340),(1842,619045283945966816031891972277),(1843,106663836426386),(1844,37783212003037601944272976),(1845,68915929883496311449469079),(1846,9187491968586825834649),(1847,1148554809949610209),(1848,7464550723630175556388541311017033),(1849,1144045712428351665),(1850,1144039657127600228),(1851,1144052852139614311),(1852,8412526015371860164708),(1853,911156513748529118000921493508),(1854,1053925883004100632),(1855,1724948482781257753),(1856,9445872513896586518693),(1857,13577830557928699822132),(1858,1053967669210751028),(1859,8634103164870935298134),(1860,9371630605860870725673),(1861,1042381179858353073484579602436),(1862,93701122785843212617842710),(1863,112162870960284),(1864,88521156264087),(1865,9445746397715199361175),(1866,1153058409375260853),(1867,563003285574180889),(1868,100065759191064),(1869,9408965504507206820022),(1870,1121522214786998425),(1871,98966247514167),(1872,1544804497686716471),(1873,15436677225),(1874,96722330611334247577804872),(1875,1139539913912131748),(1876,175925887434769),(1877,176478394687529),(1878,6937213013000561428338879849226322),(1879,9372085530450761433188),(1880,33249445000048517101051945),(1881,1121500773102297127),(1882,564555669647186481034843316306),(1883,130872861485750617435963433),(1884,1042416243725203791561374892118),(1885,33249445004529573921423392),(1886,11437553337282182176806),(1887,123157516910655),(1888,11806479210457405399065),(1889,1616852746614145065),(1890,138554371817629),(1891,623992510446808272756236124220),(1892,12654903335411560087584),(1893,569517405213673166895515369621),(1894,130307430187173),(1895,125357010616485),(1896,3023159),(1897,1053967669344968758),(1898,767590530918259750261352038422),(1899,12080062519),(1900,1657385143193346089),(1901,13577839526644846215269),(1902,70730425489604324071612510),(1903,871580518082397317853055008856),(1904,9298212980818824888430),(1905,9187406390848056967318),(1906,1396241241025077348),(1907,8560298169780951105672),(1908,1396254435164782695),(1909,1396242343355924576),(1911,75263565298804501731590297),(1912,1135037413930541228),(1913,128649974612012),(1914,127243501266566929411661865),(1915,202868419117166),(1916,76170960747901404778045540),(1917,623991300930566783265626095698),(1918,4612208486565389180948),(1919,1044961022799544493),(1920,4685954936512103104574),(1921,14094366441079263117374),(1922,9298194966418436382744),(1923,1153058409241411784),(1924,8560320698773868667060),(1925,4612181473766939205673),(1926,628949710769930929289705734206),(1927,12214255665),(1928,76776087758509767660585022),(1929,1657385143260471337),(1930,9445746397715132637344),(1931,1148554809278111897),(1932,1044962122311262374),(1933,1044962122311262411),(1934,38387748699792620778831910),(1935,1026920782679015475),(1936,115461049858347559952572488),(1937,1144045712696787135),(1938,8560329705973794463902),(1939,11807060190752858931256),(1940,76776087758509771552948342),(1941,1144042963514286180),(1942,1053952272491208776),(1943,1040453574143393999),(1944,1121523865665396957),(1945,1121523865665396945),(1946,1044962122311016623),(1947,1144039663100477545),(1948,1044962122311393487),(1949,4686004471158993756182),(1950,11806943082868896137272),(1951,1715930838636036137),(1952,75263897380730225351139464),(1953,1121523314298626201),(1954,76170591677870156565749854),(1955,75566534736084739202343082),(1956,9298212983020935741549),(1957,574474002033391397288128561310),(1958,1026938371174211670),(1959,13154590867),(1960,4612140935871996657705),(1961,1026920778988101686),(1962,1058473471150538953),(1963,123159396491422),(1964,1896084169512755236),(1965,13577839576122936574032),(1966,13208364209366677110839),(1967,111229809043778964923424808),(1968,1126025815018365091),(1969,83566709350424),(1970,9408965506706229878959),(1971,9298185932829022994488),(1972,1126026914529992867),(1973,1026904284635865121),(1974,563009333223677993),(1975,911191576139446638356893958192),(1976,1441261844135739452),(1977,202863922307113),(1978,13577938613533431136360),(1979,1135033562014990397),(1980,626473226302449032197855346844),(1981,1062977070777606307),(1982,1042376646128207530002818924548),(1983,563013729256931373),(1984,59486806922339536241802651587056541766),(1985,1058471819668267181),(1986,114857251076344197847416884),(1987,1135035764259651683),(1988,1896074273907728425),(1989,1040457421494452397),(1990,7261726629408744745081686582952006),(1991,11806943151044657184828),(1992,138545780793384),(1993,4827785482884357980795315523412126),(1994,1148518522038804630),(1995,67707594242583055626829960),(1996,13135135748153364873312),(1997,1026920782679072822),(1998,13171461714569490669616),(1999,55011733026050784476413992),(2000,900803494867959841),(2001,125356540198975),(2002,128655075131455),(2003,69823878820460729025839252),(2004,96716869753523502124679172),(2005,14020660529581274218588),(2006,111229661807600196060495969),(2007,129661647981634975909330966),(2008,1661881592974745625),(2009,11437229052819841269782),(2010,9445881521098727342255),(2011,8707908163813707784365),(2012,1126026915805282482),(2013,9408979014206778736789),(2014,9408915967108852539586),(2015,9482775003194067247254),(2016,14020345250115876651062),(2017,9298190460624416841884),(2018,9335178538108912935093),(2019,1121506270526021785),(2020,9187509973639486652573),(2021,1144052860529213664),(2022,4686004479958643965993),(2023,77682819084248041789997209),(2024,9445872513898801242293),(2025,15637995657),(2026,1121527164602982471),(2027,762641190346931586011935211573),(2028,574474002033391393989190787235),(2029,628928550730768538600334835737),(2030,1481740908763996233),(2031,123156108083351),(2032,8707908163812231241884),(2033,8486470657790595989656),(2034,626466576583121233447369490584),(2035,8486502191234996043973),(2036,8486470657790662926487),(2037,93091014622876103306788884),(2038,170982581911662),(2039,569517405213664151447910146197),(2040,14094708706404605558839),(2041,1445773686409199671),(2042,118211594526868),(2043,115461787854161814374637662),(2044,208915598770268),(2045,93701122785843212617965606),(2046,138550679412790),(2047,1042376948396587456903413833753),(2048,572010484828921881),(2049,1135030265761734742),(2050,1144052858850623581),(2051,75566645439072129009680583),(2052,1144052852139499615),(2053,103371569976950531444891703),(2054,1135030266232406189),(2055,76171514123194871542128776),(2056,572013783363952665),(2057,9298190460624013852820),(2058,8449626706489828999316),(2059,121506840690840),(2060,9445746397715199410328),(2061,71637415132855657200656536),(2062,75264192600718288650420386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247215fc3c306e5 0x150c13f4eed87b2 0xf6452d427f8a8e 0x2c4a2a3c5631742) (w 0xf446524a5b8aba 0x1a5c060838b01ee 0x3dc591501f83ea 0x22a60da88a89647)) (q (w 0x3bd2810c57b0b91 0x16c46f2870b0a8a 0x20b42d24545827e 0x13942158ae89deb) (w 0x408e27f8f1295d3 0x40963ec84c90fb9 0xe7a351c3dd0d45 0x23d47a0809f1fa6))) (q (q (w 0x3e41d484069fa7 0x30ac54e8a90a04f 0x156426b8904953b 0x290c14b8486a053) (w 0x40b65098ee6a057 0x40be16484a7129e 0x20b427580891831 0x1f341d28a94a063)) (q (w 0x33343c64a958f22 0x40d611781e4a067 0x173281bc10701cd 0x40e66b485cb067e) (w 0xc1a75aceb50fc9 0x12f425f83c7086e 0x2a2a1e3c5790cd6 0xf262bc85a30792)))) (q (q (q (w 0x172a81dc2711915 0x123c3e5503d8af6 0xc9c1d6503f8f92 0x41062cf845b075b) (w 0x2afc1bc855112fd 0x29645eb82ff0822 0x25fe25483530566 0x17b448686cb05c9)) (q (w 0x1412365c4a1116a 0xf84622450587b2 0xd7455c4c459916 0x7142eb8b7e9573) (w 0x41161e185a2a087 0x9c0148c1d0e95 0x2e9e2b38ba6a08f 0x41261f383e51915))) (q (q (w 0xe6c15c835b1121 0x327c5f24891873e 0x2e8264fc54f0a9a 0x4ea440c8bb1102) (w 0x405c20b4ba18216 0x153c06e8066a02f 0x2c6658c81ee81bb 0x82005c00b0039)) (q (w 0x224024504b8c0e 0x15341b88373055e 0x29ce1168a72a09b 0x2782827c9191175) (w 0x152c21485cb0bae 0x32041378c6107d6 0x123402b805318f6 0x1ae466a8ee6a0a3))))) (q (q (q (q (w 0x9c4050847f0422 0x152c6458d111886 0x13421489e10aa6 0x136828848d0866) (w 0x310e2ba8cd51425 0x1bd2688c48d0ba2 0x32ec68890518406 0x10a44f0804d0d72)) (q (w 0x1eaa026c48d0a96 0x1e82688c803093a 0x1e02829c7f1093a 0x3b0282ac78d093a) (w 0x1e7c760c9631722 0x1fb480187890f66 0x1f2c727878ea0af 0x1c7c3b18b3ca0b3))) (q (q (w 0x1e44737878e967b 0x36a282dc4250846 0x361e6a68d87077a 0x8a4c6c0f31319) (w 0x34041ce505d86ca 0x146a82fc5550376 0x21ba830c4851e32 0x2636680848b131a)) (q (w 0x244a831c3d90fd9 0x322a489c0570a12 0x2f3c39850658a16 0x20141ea87f0a0cf) (w 0x41ae36b852ea0d3 0x244a836c18b09f5 0x2dc482f49138862 0x4de0c5813696e3)))) (q (q (q (w 0x1db42cf832509ed 0x1e4227bc99d082e 0x2dc282fc7970a02 0x2dc62148fb91352) (w 0x41be04483c506e5 0x116c09982b50091 0x32cc4cf507188ba 0x3a420c4cb386e6)) (q (w 0x322c839c3df11aa 0x339e6478ce6a0eb 0x30f61ce8c3d0731 0xb3483bc39907b6) (w 0x281c24250798866 0x68a83dc435028e 0x322c0a38cc90a16 0x41f607480e68347))) (q (q (w 0x2cac482507f8156 0x7b47754b2b877a 0x16f461650818c9e 0x8ac486813d041e) (w 0x8bc226878b006a 0x1f1c7a081b9117e 0x6c25088c72102 0x155a840c4a305b6)) (q (w 0x4740f1835f185e 0x8bc226878b1856 0x6c7a081b9117e 0x3af44914c2b85b6) (w 0x30ac3e38cad043e 0x245432788c70356 0x2a2425187f30942 0x4aa615d0810ff6)))))) (q (q (q (q (q (w 0x53c33c46238c46 0x8bc5cd805301de 0x265c3d64cad8372 0x202275ec80b0fa6) (w 0x1b400e4ff79fee 0x1b603f8022803b 0x1fe67383731576 0x1ec4840c34b204d)) (q (w 0x2eea841c7830f6a 0x2ec3ed50858a06 0x32da843c7df0fb2 0x15c13c4a5d94ba) (w 0x3f8432f508980aa 0xdc455d82b516b6 0xb3c79c895a8cbf 0xdf6119837c9fc3))) (q (q (w 0x39604280e506e5 0x131282ec36720b9 0xc7c183508b866a 0xd94846c4bd098a) (w 0x14244e5508f8aa2 0x12f419c84c29397 0x2d32848c54d0aa2 0x21244914b4d836e)) (q (w 0x425682e839aa127 0x425e07580e9042d 0x28e284cc5d90b3d 0x11ec22e509b8bb2) (w 0x399e00680091cce 0x121c5218d611e11 0xab40114f099e32 0x2edc19c84f4a13b)))) (q (q (q (w 0x3a9c22d8bb30dda 0x13d62a6842b09ca 0x427e5db83390979 0x116c22e8bb30dda) (w 0x2e245be50a18856 0x6ac322895d0a66 0x128441286fd0dfe 0x1d7c39d82b30fc2)) (q (w 0x156c3d681b50efe 0x209440b4b89898e 0x191406981cca147 0x117c08e90a30dfa) (w 0x93485084c71712 0x71427a88170ab6 0x13d62a681b50856 0x73432388b517f5))) (q (q (w 0x3d543f081b50452 0x117408e87ad09ea 0x2e26126855b0856 0xdcc042807d0cbd) (w 0x1e5c1128af10772 0x4743d684f51712 0x428232fc42b08ba 0x71432f88170af2)) (q (w 0x21474481ce8cbf 0x323c2ed4b8980ee 0x1bf43228b8906e6 0x205c2ad824d104a) (w 0x131c7578b5b09d2 0x12bc2b787ad0cbe 0x13d627a81b5087a 0x205c3fd9005160d))))) (q (q (q (q (w 0x14d429b8e208cbf 0x396c48b8bba960f 0x322a5c4c5370a6a 0x2d7c84043e387c6) (w 0x3a2677b8b8c96bf 0x92413488c51145 0x2316250822b0356 0x420407c83af0809)) (q (w 0x172c7248b629d5f 0x2d8e2bb85d30b9a 0x29fa41bc92b106d 0x226253fc8fd0e0a) (w 0x12845c64ef78466 0x401609e8f08971b 0x3eda1f1c3e107c5 0x13c44ce4fb789e2))) (q (q (w 0x19aa278c5a10b46 0x1754278466b933a 0x227c335499d8aee 0x26764ce825904b6) (w 0x14dc2678167096d 0x30263278c08a147 0x42960dd81bd0045 0x4d2604cc0916e5)) (q (w 0x213c45150a7885e 0x194c0478faea153 0x14d43c580510f8e 0x3c6c5db4faf8a72) (w 0x1394753845b1766 0x11ac7d650ab8af2 0x3bac4248d6ea15b 0x3a262508e88a15f)))) (q (q (q (w 0xe641cf80551941 0x23b2650d02d1dce 0x264464548ed8af2 0x188a4c8cc47186e) (w 0x16c7e2417b82f6 0x3ea311c76d0792 0x41746cf40fb8166 0x3ea2623c9711eca)) (q (w 0x257433288cf099a 0x367e13386510c9e 0x3ea65ba86d71719 0x2d7a858c3d31299) (w 0x42025afc0f90442 0x295c58045f18be2 0x120a859c269111e 0x15e477a4c919922))) (q (q (w 0x12dc11c8ccc9deb 0x1b4c36e86010be6 0x14dc27f90231d76 0x22a11cc1ab01f2) (w 0x9e485ac41900aa 0x37c635499b9336 0x58a635cca5008a 0x54c46385f302f6)) (q (w 0x37fc135870b0e22 0x6ac3ba87550f92 0xd1c17141538456 0x25740b18533023e) (w 0x209437e86ff118e 0x6ac0a9886d0f6e 0x50a0a9c22b006a 0x231c32b88d70e82))))))) (q (q (q (q (q (q (w 0x92414286650cc2 0x54c26f84dd04d2 0x1a1c1ce83d108fa 0x1dd4398846506be) (w 0x201411580350356 0x11e41cf41438f1a 0x22242eb83dd16f2 0x58e68f8b3282a7)) (q (w 0x2c5c1e18c7906e2 0x200c2ec835f113a 0x12ac3ec81530286 0x37fa0a1c4ad0d72) (w 0x281c10b811d2152 0x322c0a3874d0342 0x155482e836506ce 0xf441ed83df0aa2))) (q (q (w 0x20140a1839f073a 0x54c35c878d0fb2 0x16d20a1c4ab095a 0x2f8c3688657076a) (w 0x127448486d30c02 0x12847b7417b8992 0x30f21b3c1ab0f62 0x129c1648823067e)) (q (w 0xeb61d6859e895b 0x1fd22dac3d90fcd 0xba3a0c7cd180e 0x6d43e0402f8142) (w 0x1ecc372879e8143 0x172c07989608e9b 0x2ad655a87b69047 0x1e7a03ac0750045)))) (q (q (q (w 0x34ae3d3879d1a56 0x37fe176883915cd 0x3ad63f2835d1d69 0x1f6a7b7cfdb0f2d) (w 0x1f643d8879d1152 0x2c9e3998b269fb7 0xdd2854c35d0fdd 0xe747f280f1192a)) (q (w 0x99c5a64fe58732 0xe6a08002969b 0x83c4f38009029d 0xe9c4aa49e78422) (w 0x42e61ec87aca16f 0x1e0a85dc3a70f15 0x42f63c6878105da 0x1eca2a4c55d0a91))) (q (q (w 0x240a85fc7b90ace 0xfac81c8a030676 0x2eb4283897d01e6 0x3404648497d8862) (w 0x4282501c1b9037a 0xd7c2ba88ed03ae 0x75e27285791d4e 0x130c25e8053190d)) (q (w 0x2ee40df81190152 0x10ac1568b4700e2 0x26c46444bad8946 0x174c5d68ad11fc6) (w 0x15e41af8a6911da 0x2eb60eb84a309ca 0x30145748b450975 0x2d16272842b0af2))))) (q (q (q (q (w 0x1b54463867f1539 0x2a761a581ab171a 0x240a602c5611625 0x322a643cd41059e) (w 0x423a644c50d0a1e 0x423e82e854d1992 0x1e543fc90810fbd 0x430e5248780a183)) (q (w 0x31ac03350c5939a 0x8ac3cc50c7994a 0x3d8c3c150c9844e 0x3c143cb4f63a192) (w 0x1e646ea87b69e0b 0x198c5254dd58492 0x43360758ca4a197 0xccc80b50cfa18e))) (q (q (w 0x434686390178c86 0x434e3dd817b0f6d 0x3a0286acdd31011 0x7e2a6801f1d9e) (w 0x209c129827b0df9 0x9ac66b4e81844a 0x174c46450d78366 0x436e0648ca4a1b3)) (q (w 0x151286ec5651625 0x1e643e08ab304d6 0x3c722a2c56908ca 0x53278ec5690a06) (w 0x247c3dd50df833a 0x3e744d2491f8f32 0x3e7625081ab0992 0x438620289491215)))) (q (q (q (w 0x278a79dc5651e75 0x10d401150e3859a 0x29043f050e58866 0x3423fdc7fb0f5a) (w 0x280a873c39b16ba 0x12b44614a038376 0x1f1c1e987c4895b 0x43ae13587c0a1d3)) (q (w 0x3a7c3c282270f5d 0x3cdc70388309d3f 0x381e4088805102e 0x23fc1e882b912b5) (w 0x156440b49bd937a 0x3d343f64f37900a 0x43b60438b689e9b 0x3992877c2310de9))) (q (q (w 0x3cc79250f18af6 0x34041cb884ca1e7 0x43d623e86789a03 0x3c6479c820d19dd) (w 0x7044c64cef9e4a 0x3cc7778151037e 0x263640d82cf14f2 0x3bba28bc5171a01)) (q (w 0x145c079898d0aa6 0x8c453c881b059e 0x15542f5905c8a2f 0x145e118809f0a2e) (w 0xe722f5c3b91581 0x263687284750132 0x364560c4131281 0x338a680c23317ca)))))) (q (q (q (q (q (w 0x129c55184ad0132 0x2a8e2e9856e8133 0x338e2bb8e6f12f9 0x2a960d981231549) (w 0x192777c0851de9 0x2141bc406584b6 0x2b1c1598597113e 0x168c1e68a8a9e4b)) (q (w 0x2b265648bc89517 0x26cc4c48bbd0975 0x1d9e3b3870a9793 0x35f2872c09f168d) (w 0x345c0584d7d810e 0x8cc4a080e91e9e 0x34041bf4f4f86fa 0x3a3c0f34d0186be))) (q (q (w 0x1c1c0de82b516ae 0x3a47a78d010162 0x6c65a894106fa 0x1221bec0870466) (w 0x42441834707996a 0x2f0c2768da502da 0x3a3e1b0854d0796 0x106c20f83e10115)) (q (w 0x3d3e1e6889e8837 0x154c10981171735 0x322c2848680a1ef 0x43e627a87c08a13) (w 0x1fb287dcca70f05 0x43f640b8d730ac6 0x205c6b985650fa1 0x3ba448c90d4a1ff)))) (q (q (q (w 0x140c2da50d59012 0x440e1ea87a0a203 0x193c32b88bb1b75 0x44162c386fd0dee) (w 0x36ec70585031cb5 0x441e751864f122a 0x3554883870b1149 0xe9c48848a59c2a)) (q (w 0x1f9c3c787db220f 0x14dc45285b50f96 0x32f410c8243220a 0x114c22c835b0aea) (w 0xde44c9906f21aa 0x131c1e2897f1cda 0x16d670a83b10112 0x1e3c3f981ab2165))) (q (q (w 0x114c4d848a58f4a 0x382a736c35f0ade 0x140c327895d1ce2 0x39b4681870b0e1a) (w 0x29647e38ea3114a 0x355470a85b50bb6 0x3f221d8c3b1098e 0x2d6c27283b10372)) (q (w 0x16d645588e08763 0x1f127e4c4971305 0x1312882c3d904d6 0x15ec0b88c8b0a1a) (w 0x9bc6fa8c4682e3 0x1cc011829b02e2 0x387c5ed8cad1736 0x15ec2ab84e9045e))))) (q (q (q (q (w 0x3f1a039c42b0762 0x8a0b8cb5b1d3a 0x33a214dc9a913d2 0x26a60d683311ad2) (w 0xec42bd8bdb0535 0x46c82e4bdb8856 0x12e45a7901b029a 0x155c67485d10a1e)) (q (w 0xdc03983b10af6 0x423a623c42b02e2 0x284c2df8b4f07ce 0x15ec2ab8c4714b2) (w 0x26a42158171006e 0x311e27383b100e6 0x2d3a674cc230f01 0x311c6b48037185a))) (q (q (w 0xec42bd84e71352 0x183c215817100e6 0x33d43c04b4f8762 0x172c28783e2988f) (w 0x37d62eb857b0b9a 0x46a80dc60f0761 0x53414d908f8262 0x10ac2bd850f0972)) (q (w 0xe8c15d88e0829b 0x3bac7058dbb20b2 0x12e6694864f1156 0xaec1de90bb1f5d) (w 0x1fcc6eb87609f5f 0x400c7b88faf0f1e 0x199437e85870b16 0xd7c1218d770972)))) (q (q (q (w 0x406c14d8131197a 0x131c5ed8219169e 0x155c1ad8b5b09ca 0x1cc21583b10af6) (w 0x3cc664417182e2 0xa6c2e585c9098a 0x155c81c8c29029a 0x15b4273842b0af6)) (q (w 0x1cc1d881711c3e 0x1e1c4a687c280e7 0x1e7a0a6c7d70faa 0x5c63f687e71642) (w 0x1f121d8c1ab1935 0x99c676417182e2 0x2d6c04488188ec3 0x6ec0de80230aaa))) (q (q (w 0x220c82c407380e6 0x277432788ab1b76 0x1fe1e2807e837b 0x15ec61b82711889) (w 0x8d4080841a9107 0x220c43083c514b2 0x2d6c27385d71bea 0xee41bc441b80e6)) (q (w 0x1c0c0e7858d00ee 0x93432d865d0c8a 0x34232ec55b1c3a 0xe948584861810a) (w 0x1e1c3e183bd129b 0x415c3f14b4f8fae 0x2b65f380ac97b7 0x12e4124855b1cc5)))))))) (q (q (q (q (q (q (q (w 0x2f6c1ae8efb1b1a 0x36f225cc4c71ec6 0x17cc7058eeb196e 0x1bf4381864f1156) (w 0x35ec124855b0b0e 0x114c2ba82191b1a 0x131c07b80df06f2 0x106c25c80851a52)) (q (w 0x2f9e2728b5b00e6 0x382c77583a30c55 0x35ea622c8ab0c9e 0x1bf46c683b91ff2) (w 0x23412f8c4501ce 0x6c2638be710c2 0x106c25c80851a52 0x12e62728b5b00e6))) (q (q (w 0xd2c7e489b50b1d 0x1ecc3cf90030faa 0x12e43f687e30fce 0x106c03984e5098e) (w 0x31b47de84c48973 0x1c45dc8b490232 0xd7c4d88b47055a 0x139c21584b9185a)) (q (w 0x131225cc57b16b6 0xbdc63682d5067a 0xd7c1b0810d1352 0xacc7aa8a7508be) (w 0x139c21584b90952 0x12e620d857b00e6 0xacc01b8b531ea9 0x420a4d4cc350952)))) (q (q (q (w 0x36625f3d0c115e2 0x1ac445985f31ff2 0x1e525f3cbe70d4e 0x1eac3fc87df13da) (w 0x30943da4c459012 0xee40738077077a 0x1744132825f17ce 0xc1c02a8337020e)) (q (w 0x1e82083c57b098a 0x33b63da8be7972e 0x156c2c38c310df9 0x1e0c4f687b09863) (w 0x30c46bbc7b90f32 0x41c27e824919da 0x2f6c08e810d188a 0x131c215845f1ec6))) (q (q (w 0x1cc5ad84e709ca 0x41e0118ea30836 0xd2400b874f16a1 0x30c44dc80630696) (w 0x3a8c6bb855b136e 0x13f467682491ec6 0x15b44f3410d9d46 0x14c13885cb0ba2)) (q (w 0x172c2b682149863 0x156c1e98b2a842b 0x231c4864ced9aee 0x36a401a8d998dfa) (w 0x33b43d087d70f16 0x2f1c1a0813d0602 0xd6c751856d0b86 0x38ac32e4bc79ec6))))) (q (q (q (q (w 0x179470e465d8f6a 0x35dc2ad85870dee 0x80c08d81650cba 0x9941248bc70ae6) (w 0x2ac7ca8005042a 0x2f6c622810d1862 0x8c2aa857b1ec6 0x11541b082d306c6)) (q (w 0x1394263842b020e 0x106c4d481af00e6 0xd841b184b909ce 0x2141188b66800b) (w 0x6c20d8b5b000a 0x2eda002c4b91352 0x174410b8cd9066e 0x40da083c5550af6))) (q (q (w 0x97c83f810704e2 0x8c45ed8c45021a 0x114c1b4836d0aea 0x2d6c2638363000a) (w 0x139425c89a900e6 0x70484e40058836 0x142ab8ae11362 0x12e42bd8b5b0856)) (q (w 0x26c41568bb8800b 0x30b41af81bf0382 0x2d6c21584b9000a 0x3e43ca40058af6) (w 0x26d446741078ff2 0x1e6c52087c2821b 0x1f9c24b879e8383 0x163c4da8f5a842b)))) (q (q (q (w 0xcde25487b914ca 0x106e3e58b6d0f49 0x296411a86330bb5 0x145ad82b306a6) (w 0x1e6a22ac4e500e6 0x43ac3d744b99e16 0x17965c088168b1f 0x4402319cd550dd1)) (q (w 0x195c1e885b10d0e 0x94c37b808d012a 0x19762ad882512ee 0x3b5c32e85450f71) (w 0x1f2c2818b968cbb 0x355432e87af0f36 0x38546aa8f0d0c66 0x1cc26384551d46))) (q (q (w 0x1fb222ac4e5000a 0x12a427a4633988a 0x1dc0508b0889eb 0xf141bc8253044a) (w 0x26c41af87ef0cbe 0x2d6c26390f908a6 0x139440b855b0f5a 0x1cc3e084f50fc2)) (q (w 0x26ac11e40a1800a 0x156c6bb87b489eb 0x26ac3198d6d09ea 0x15d227aca391cda) (w 0x18ce1af89b108a6 0x13d232ecb890fd9 0x28403985db14b2 0x13945ad800508aa)))))) (q (q (q (q (q (w 0x2acc47787b089eb 0x161c29b855b0f72 0x1c2c38489151166 0x3a8c4d58d8f127a) (w 0x81c08d46e98492 0xf6c22c8b471992 0x1ba43198ad107be 0x28403984c707a2)) (q (w 0x2d6c00284f5078a 0x18ce22a81bf0856 0x339406d832f0831 0xd7c4c98ac312b6) (w 0x1ba2477c009078a 0x1ba64d58d8f07b2 0xd7c03f863311dd 0x1cc27484c70dd2))) (q (q (w 0x1422a84f50142 0x1c147ba463396b6 0x18cc4048e771ba6 0x1405084c71d46) (w 0xd7c55f400589ca 0x13d41e280051352 0x1fb2002cb5b08aa 0x20243ef87952022)) (q (w 0x20943d840a1902e 0x13d61de908088ab 0x41a319c26716bd 0xd2c5ba8405077a) (w 0xef47fc46e987a6 0x25de1ae87b291df 0x3fda4d4cb91189d 0x1fb2561cd6b2012)))) (q (q (q (w 0x3d92570c7f907a6 0x15ec02b805307d6 0x39dc2f285b09613 0x405c5bb4b5f902e) (w 0x228c3ef45d58baa 0x8ac5c54b678f56 0x2dbe1158b6e96ef 0x1e943c788a30fb5)) (q (w 0x2c600480b09147 0x2a2055c0090155 0xd8c01140098012 0x1c603880228153) (w 0x8a03ec07d0045 0x20401140a5814a 0x2061b080a88047 0x29ca054c3611575))) (q (q (w 0x156c6f843638372 0xce82e803294e7 0x2eea55dc3c31f75 0xd9483c4b818ac6) (w 0x2ee60dd908e9717 0x3eca5ddd05d1b4d 0x158c5d54bc7836a 0x21062b488409757)) (q (w 0x1fa421c1b71085 0x1584842407f8102 0x30c68528e6a97b7 0x3642512c5651449) (w 0x156c77e4c45892e 0x33260f68ffa989f 0x2e1a54cc21b1531 0x14040bd4b87844a))))) (q (q (q (q (w 0x33962b48dd882f7 0x3ac2676cd151b45 0x15946f24d6b8846 0x35de2bf8ef89adb) (w 0x1412641c4951905 0x86c86b4505884e 0x368e1d290e09b23 0x228a11dc55b0475)) (q (w 0x157455248a39d46 0x216e257885a954b 0x1822564c21b1591 0x15a474546098aba) (w 0x36a660f88329b4f 0x36f62518a650fe5 0x155a6e9c34b0ff1 0x11dc0a48dd98102))) (q (q (w 0x174c2bb85ca88ef 0xcbc1ed895a9bcb 0x3c42404df18116 0x398e7bd807c9c57) (w 0x80263fcc7f042d 0x193c32b882b110e 0x8062a586fd0dee 0x2241b983cd0af9)) (q (w 0x39ae2a6854b20e2 0xad41568e630091 0x152c042889f08b6 0x39b65ad90709cc7) (w 0x36c214cc4750531 0x260a745c433086a 0x1274391804b181a 0x3bae1f185cc9d63)))) (q (q (q (w 0xf441cb8d850b5d 0x282409880809b0b 0x3284206895a9413 0x249c25382c911ce) (w 0x7a2206c0371466 0x341c1e34ef9a14a 0xf1e1e4866b030a 0x35b2335cb0b1049)) (q (w 0x8940d9826b027e 0x1541988dc69617 0x3846ef83318116 0x175c7834dc78b4e) (w 0x3bf614f8fe29bbf 0x1db65458fd10ed9 0x252e1e9894b196d 0x23403b8b4706e9))) (q (q (w 0x71a783c0c10186 0x31444ad4f0b8aee 0x175c1ee888b18a3 0x25264a48cb69117) (w 0x8a4a5c3bd1295 0x140c5854f5b885a 0x118c02390a69617 0xacc6af81ad016e)) (q (w 0x357e0528b46835b 0x37d27b2cfe3055a 0x64403448839106 0x6460b6818f1a86) (w 0xb927cac4a9016d 0x2fea1fec16107fa 0x10a445a86cb14be 0x155a52fc22b006a))))))) (q (q (q (q (q (q (w 0x2d4457d4fafa14a 0x4d257dc49b0696 0x12844c14fb38216 0x3ef61908df09f77) (w 0xd7c568906f03de 0x2fe54280be9f93 0xdcc0f780770686 0x7ba542c03520de)) (q (w 0xd8401080450642 0x8a542c29f150a 0x2a8410b4fd193d6 0x3fee07780aa9fef) (w 0x11dc804c20f10da 0x2b441b8854d0102 0x405e473822f0372 0x3da42ab84330045))) (q (q (w 0x5b46a14f698372 0x406e647857d025a 0x8bc0dc81492011 0x21b40778c7ca013) (w 0x40de11781b9041e 0x12408285d91ab1 0x62465a89410136 0x35f45ac801b01aa)) (q (w 0x1bd40dc8a39010e 0xd744a6409b845e 0x131c27e81d49283 0x47409e845d12ca) (w 0x10a42518bfb121a 0x4c403f494d806a 0x1fe22e90710266 0x4cc22c8c8f06f1)))) (q (q (q (w 0x1c14484507183c2 0x41fe7a1837ca0f3 0x6b2792cf251465 0xacc17d82ff058e) (w 0x297c35550858946 0x25f284ed081211f 0x176c519497d9192 0x42c62ec8a32a14f)) (q (w 0x173a61fcc3f041d 0x134417150bb87c6 0xb3468a44d589aa 0x43861e08992a1af) (w 0x43ae1ed83df1915 0x29410684330915 0x3204007420d9206 0x158c4e4400f83da))) (q (q (w 0x8c41178fe29393 0x8b61168b56a203 0x2cba884c32717d5 0xf6c6394b2f87be) (w 0x443671c90e6a217 0x1f643ce866b0f61 0x13862708832a21f 0x1d643bc87350c05)) (q (w 0x2cac2598b60a223 0x3fe2259c3bd06ba 0x256438488b30766 0x2e02595c2691c42) (w 0x2d8648487058e0a 0x28ae2d48a2b1cf1 0x1e7c35b849d1a25 0x2c4c41285630dfa))))) (q (q (q (q (w 0x432430e4d1389ae 0x9a40d582850512 0x1d2438185f30492 0x28ac68987990ed2) (w 0x158c6b282a307e6 0x28ac26b8d130f66 0x28ae6b185a921fa 0x145c1248f631341)) (q (w 0x17cc2d48c710f32 0x308c3d749a18e06 0x17cc3cc89a11a27 0x237a4d0c7bd0e06) (w 0x1c944d084e31676 0x138e3db87690e92 0x268613783b10f5d 0x8c40a58c7f15b5))) (q (q (w 0x2ebe5d78bf09677 0x17fc0be86b30542 0x2cec62c87af0ad6 0x268465f854b0a9e) (w 0xf8c3d9851306ba 0x1da43a4872507ba 0x123451987b10f76 0x3a143db85730432)) (q (w 0x183c3cc8e6f156a 0x2cee2eb8873115e 0x2d3263fccbf1dd5 0x175c63f4b4d827e) (w 0x32fe09e896498ff 0x22a6b2c4cb2045 0x15ac5f44e218e26 0x2dae0db8b6a97d3)))) (q (q (q (w 0x13dc85884ed0a31 0x3c5c1f18961219e 0x22fc2bb90391f8a 0x3c5c78544ed8bae) (w 0x14663278caa89ef 0x1e341ee87e51c9e 0x1e8c45f87c91e2e 0x258627b88030bae)) (q (w 0x36d461189690a55 0x173c27e8cab8f46 0x1f246fa89d912c2 0x175c307848d117e) (w 0x1f924b0c4f71006 0x28cc72790cf07ba 0x1bac33287fd0c9e 0x1e346b482491846))) (q (q (w 0x1e8c45f87c91e2e 0x13dc40189610bae 0xd7444587e489ef 0x13fc43b885a9117) (w 0x1dd43ff89d91316 0x86c7bf87310eaa 0x137431d485b8ffa 0x1bf4120882502d2)) (q (w 0x86c7bf86af0cb6 0x2c3c41241698ad2 0x17740e6463b8dfa 0x222c0b4863b0c8a) (w 0x1bac42d84af0af6 0x1cc43aa87750ffa 0x1f2410d8f7f1e3e 0x5a627b88af0f6e)))))) (q (q (q (q (q (w 0x39bc4ec8db51935 0x355c4578fa302d2 0x13dc3db87c90436 0x17761e18b3882d3) (w 0x175c77287fd1cde 0x5a4401857709ee 0x3ec14141698c9e 0x178c30f8db5046a)) (q (w 0x86c398875507e6 0x19942eb85730f92 0x13dc3db8fa3048a 0xbcc1bc40fb82d2) (w 0x3c2c4014169883e 0x3ec44184f71aee 0x18ee63f861f8bae 0x12344ec8cf50f45))) (q (q (w 0x15dc3078d631006 0x13dc07d85d71106 0x28e431d465b89fa 0x18ee07d85d70cb6) (w 0xdd4175848b0c3d 0x85c63e80ab1b62 0x15342a590bb00a6 0x172c51c860f0a9e)) (q (w 0x18ec2e783dd01f6 0x52c76342eb8bae 0x358c40189d905d6 0x220c31d90bb1bca) (w 0x1edc07d82450bae 0x358c76342eb89ee 0x173428885771a9a 0xbac02b83e12176)))) (q (q (q (w 0x3ec12285d71106 0x19a175c4f70f6e 0xccc20b80df1472 0x322c1f185d70c86) (w 0x3ec175826f04e2 0xf866868a7280cf 0x19c4c388030f46 0xbac132826f07c6)) (q (w 0x175c07d88830ffe 0x1efa033c4f70f6e 0x3a047c340fb9676 0x39bc6a6835d154a) (w 0x1cf43f442eb80ce 0x15ac17544f78fda 0x123410c80fb09ee 0x37941ee860f0ae6))) (q (q (w 0x39bc03385d70b9e 0x2a9438e8f8685d7 0x183c2468d4d06ba 0x9942b58e6f00ce) (w 0x18ee2bb85dc8c3f 0xbac73785d70c3e 0x1a7c3318c228c3f 0x18ec6b187bf0cb7)) (q (w 0x175c30f8ab506ba 0x322a30fc56b1cde 0x3cbc6b187bf1342 0xd7c74280ef130e) (w 0x1ecc307815307ba 0x436c821463b9cde 0x54c1ee835f1e5e 0x175c51985730c1e))))) (q (q (q (q (w 0x216c43a87e890b7 0x187c1c1863b1cde 0x7b403385d705d6 0xa84269883285d7) (w 0xd742ff817d0d66 0x157442d879f0ad6 0x28cc3ce848d03da 0x1d1c3b287210bae)) (q (w 0x183c3d384250992 0x19c17587991cde 0x49c35b84e085d7 0x3c2c3d582a30dfa) (w 0x10943a387650e42 0x28e43cc855d0992 0x12343d3879d0f36 0x39bc2eb860f1466))) (q (q (w 0x134e7cd87cc824f 0x2f7a270c2eb1cde 0xa8c2e7870304ca 0x1efc07d81ab0492) (w 0x353443a80fb8bae 0x19c0938e6f1ac6 0xbac2eb85730432 0x208c71f8c8a8c3f)) (q (w 0x203a31dc5771a0e 0x18ec30f87bb1d02 0x175c175812709c2 0x3ea093ce6f00ce) (w 0x18ec7b187991a9a 0x14ec0da8c591472 0x3ee2eb8e6f024e 0x1234093cbc51ba9)))) (q (q (q (w 0x220c0da87bf0c1e 0x316431d80fb0bae 0xd3c25542eb8bae 0x42ec1388c8b2032) (w 0x13443a644e187c6 0x13463f387e90fda 0x1bdc22288271b35 0x187e2b385ff0d66)) (q (w 0x201c404873d0f49 0x1efa39ec35d0c3e 0x1cf639e8127824e 0x173c1ee84d11a9a) (w 0x123410c84e104de 0x358c30785731472 0x19c441863b1316 0x138617580fb0bae))) (q (q (w 0x35344c58d630e79 0x1ebc1ae891e8e7b 0x20dc3d3474d8f72 0x111458d81230f4a) (w 0x1acc31786c30032 0xd742ff85fb02fa 0x34a46a6898b1ac6 0x1234033874d06f6)) (q (w 0x183c2eb85730432 0x328c3e840199ac6 0x23415c8f77101e 0x23541cc81cd06ae) (w 0x17245bc864904ca 0x11141ee86bb0b9e 0x328a0bec12309ee 0x23413283990572))))))))) (q (q (q (q (q (q (q (q (w 0xf7444885cf16f2 0x1e9c3cf856909fe 0x49a0e6c7a50f36 0x353400c81cd02fa) (w 0xbac07d80671316 0x15cc10c848d09c2 0x666b1860f0bae 0x1efc3cc84d71341)) (q (w 0x10841ae8b4c82fb 0x12f440487ed0fa2 0xf7469484c709ae 0x15ec2e483e30332) (w 0x20220e6cdf50bae 0x7360e68e810dca 0x3e44211835d0c3d 0x5f40e687a50f3e))) (q (q (w 0x15ec2e483dd07c6 0x19c6b180191bea 0x123427082eb01f6 0x183c2eb85730432) (w 0x40407081688033 0xf241e3882d00b6 0x138400c82350c1e 0x15dc2ee85d70ae6)) (q (w 0x12aa00cc5d70032 0x6600c860f01f6 0x3ee2e78d69219d 0x1e020b4cf0b0fd9) (w 0xa140d5879b16d6 0x1bf4381864f0be6 0x15fc0b883810492 0x37d41338d5282fb)))) (q (q (q (w 0x15640be82651bae 0xbbc077901882fb 0x173c5bc839911aa 0x7362eb83dd18a6) (w 0x4fc4078e190ca1 0x1eac3e8857b1dd2 0xbae4c385c91012 0x1b0c6698f0b101d)) (q (w 0xd5e0db8bc10ca2 0xd5c1e3cf0b0f55 0x175c3b687aa89c3 0x154408d808089ef) (w 0xbcc1bc837103b2 0x10e401144098812 0x2edc85284c503d2 0x90c20482f913ca))) (q (q (w 0x4741c580bd0506 0x2dbc486808f06ba 0x188c3f687950356 0x1a5c332844b0572) (w 0x194c32788b50d86 0x13dc09f8bc10ca2 0x9941e88bd709c2 0x6642e390df1ad2)) (q (w 0x8640be82eb07c6 0x129c78b81cd1a52 0x22fc307848d0ae6 0x202205ec5d7036e) (w 0x5f405e82eb9e16 0x3c5c0e680670432 0x183c2468573094e 0x2f62eb8019117e))))) (q (q (q (q (w 0x5f405e8f0b0fa1 0x3c5c0e680670432 0x183c2468573094e 0x2f62eb8019117e) (w 0x1eac3e8826706ad 0x2f46fa8de51012 0x19c25381cd02fa 0x183c24688bf1e2e)) (q (w 0x642eb85730432 0x7361ae8be8817b 0x244421283a70fb9 0xd5e13381b717d2) (w 0xd5c82d865b0f01 0xd5e2ac81b70ad6 0xd5a204c3b10f3d 0x15644ec840906ba))) (q (q (w 0x12ac07d83d11cde 0x19c30785730432 0x6445f80bd1e2e 0xd743f643578bae) (w 0x441c3ca44099e16 0x3ec1e88f0b0fbe 0x10242eb88bf017a 0x5a400c8f1706ae)) (q (w 0x2ca400c8f1706ae 0xd5e00c85d7117e 0x2f41ab83dd01f5 0x175c00c8f17117e) (w 0x54c70b8c8a8033 0xf746ef85130a22 0x2f62eb80190c1e 0x54e72480ef1be9)))) (q (q (q (w 0x10741abc0c92031 0x1a8c2a6839905de 0x15cc1ee81531916 0x183c25385d70032) (w 0x35046294153817a 0x54c46a90950b9a 0x2f41ee860f0bae 0x5dc1ab864282a7)) (q (w 0x2f40a98055069e 0x642eb83dd0ae6 0x54e0d08d94817b 0x134439e81b5024d) (w 0x5de8498996824f 0x5f43e888090f56 0x262c0938f17117e 0x15cc519848d0432))) (q (q (w 0x37d42e685770c1e 0x6427e80670bae 0x22fc6b442ef817a 0xd5e6208127069f) (w 0x20243d5842302ed 0x135c4db44d18fa2 0xd0c26885590492 0x220c13980eb083a)) (q (w 0x2f427e806706ae 0x28cc00c82ef0342 0x15cc10c860f091a 0x28e42ea43578bae) (w 0x175c6208e491ad2 0x8d41e18d30883b 0x13b420e888304e6 0x175c2b98a3306ae)))))) (q (q (q (q (q (w 0xbbe00c82ef0342 0xd5e59c83b910f5 0x1342093c5dd024d 0x3c5c45f817d1e16) (w 0x144c05e84fd00ce 0x123400c82ef07c6 0x175c2b982190c1e 0x15cc2468219024e)) (q (w 0x171428785130c1e 0x19c2eb82ef07c6 0x12ac093c0bd0032 0x154866417d8c1e) (w 0x31fc177c3e31916 0x175c0be85130a22 0x8d2270c1270032 0x3294645909701fe))) (q (q (w 0x49c289851108f6 0x183c00c85c50a9e 0x5f42eb84e10ae6 0x12dc7d28e5681ff) (w 0xdd40ef818f02ca 0x1114221811d053e 0x1bfc35b864f0d9e 0x163223dc2190dfa)) (q (w 0x15640db847b0492 0x138672e879a88f7 0x323c20b832106e1 0x11ec27044178092) (w 0x393c80f865288f7 0xd42b583a7011e 0x1eac3f687d10f2a 0x22fc05e87df0812)))) (q (q (q (w 0x17342bb85730432 0x3c5c0938511219e 0x5f428983e301fe 0x2e3a270c5d70032) (w 0x105c023847b0116 0x33d43d3441798d6 0x13842ac8417084a 0x15342bb8d4d09e6)) (q (w 0x1a41f190cf0b9a 0x5f473785130a22 0x22fc3078573091a 0x2f409380ff1e2e) (w 0x175c033801909fa 0x2c9c21391108033 0x19e2eb801910e6 0xb944b1831715e5))) (q (q (w 0x17b437b8641103e 0x203c2ad85fb0bfe 0x8bc3dd81b51e16 0xd41d3827f0f9a) (w 0x1f743c8835d0576 0x15cc3ac87790e6a 0x183c254848d0bae 0x3112034c5670032)) (q (w 0x2d2c41040bd8996 0x2d54591869281ff 0xd41d381c907a2 0x3c2c3ca8b6717ee) (w 0x13fc2b381b51892 0x1b1c31c86c503ea 0x123425480ff1042 0xaec2eb80190c1e))))) (q (q (q (q (w 0x10742e6412780d2 0x2fdc2bb863b07a2 0x21cc5bf87830f7e 0x3bea0bec5d70032) (w 0x49c0be88bf133a 0x175c43980ff0812 0x6430784a9091a 0x1f0a093c06700d2)) (q (w 0x372445f86d51f12 0x13fc0d580bd0f62 0x5f478587de82fb 0x12342eb8069024e) (w 0x19c00c860f0952 0x22fc75c86d480cf 0x5a405e87b31b92 0x19c3f48e530356))) (q (q (w 0x183c24685d710e6 0x29cc1e340678032 0x23ac3cd822f0f32 0x1afc36288b30d2e) (w 0x1e0441082bb06ba 0x19c3cf879d0f4e 0x183c25485d70ae6 0x29cc17540678032)) (q (w 0x15cc11787b91166 0x1a62eb801910e6 0x20242658b7d1f75 0x1b4c451811f1e16) (w 0x8bc3dc80690c62 0x1ddc39987570ae6 0x21cc3d284a90fb6 0x1a600c860f0bae)))) (q (q (q (w 0x1f2c82c864b1421 0x1a45bf899d1df6 0x201c3d2835d0356 0x12a443980670fce) (w 0x642b982190c1e 0xcbc80c40678bae 0xd7c5978399218e 0x6430784a90bae)) (q (w 0x3924868406987ba 0x19c1ee806901f6 0x183c25485d710e6 0xf8c86740678032) (w 0x142158d691a96 0x19c6fa88830af6 0x183c25485d710e6 0x3c5465240678032))) (q (q (w 0x2bfa034c3dd0732 0x36ea07dc7e91ca6 0x86466986c70caa 0x1e7c43987e70ae6) (w 0x175c0338a390f8a 0x352c17741278032 0x15ec002842b2072 0x183c25488731bea)) (q (w 0x642eb80671472 0x5a409387e882d3 0x5a60b49110824f 0x5f6663859d17e5) (w 0x2f42ad8ab90f39 0x1e6205ec42709fe 0x391405e87b101fe 0x3164246842702fa))))))) (q (q (q (q (q (q (w 0x21cc0938169164e 0x28e41bf860f0952 0x2f600c85d700ce 0xd7c44480c900d1) (w 0x15cc2548067017a 0x662eb80190c1e 0x329c3dc85450f5d 0x38546aa8de11e1a)) (q (w 0x15cc10c8b1700cf 0x193c52240698032 0x2f66aa8df30e16 0x28e4251848d00d1) (w 0x20f2034c573018e 0x22e0458325008e 0x6420f83c300cd 0x49e51c84a3091a))) (q (q (w 0x22c09380cd0e7d 0xf6c16c8039001a 0x1a41cd839d1a42 0x128c1af85730432) (w 0x22e2ef839a80d3 0x37846b98b1318a9 0x4fc78e41279aaa 0x1e643d78ed702d3)) (q (w 0x1794786417d8f72 0x1ebc76b85448393 0x156c093427f8f72 0x646aa81c904fe) (w 0x27c093c4a3091a 0x1a42ec856d0116 0x19a034c01b06be 0x8645d480191d46)))) (q (q (q (w 0x32420c40678aea 0x68c2be408b8736 0x1f447f98a488193 0x385461288170f56) (w 0x15942508fcc8347 0x1ec43cc87af0f82 0x131c4b284fd0346 0x339c6458f7b028e)) (q (w 0x1dc042807d07be 0x86451389930116 0x2e2c1af9077059e 0x2ea400c85750852) (w 0x1efc2508e5c8117 0x1f42175c7b10f32 0x2e1c52488171fe6 0x229c3cd42ef9c2a))) (q (q (w 0x1eb43b287470f56 0xbac0d1801505de 0x51c263896509fa 0x27471c8c8b1ef6) (w 0x102c647839b011a 0xb3c710808b0772 0x19c21490771716 0x15d42b78a270432)) (q (w 0xd7c00c80691752 0x274c4468f2680cf 0x1c0c45986450be6 0x43743db40698dfa) (w 0xa8c26b88050e2a 0x385487f824900d2 0x8646b180b318b2 0x645d48575144e))))) (q (q (q (q (w 0x19aa034c06706be 0x1f243cd87af09ae 0x358c86e84e28117 0x1f0438e87ac8347) (w 0x43fc04581a3100a 0x358c24680191c2a 0x1a403384ab0a2e 0x107c7de8ad080d3)) (q (w 0x176458b83c3019a 0x1a603485d90ae6 0xe04045cb911845 0x205c40287d30f5a) (w 0x1f442b28f2885df 0x2ccc4ad4317902e 0x104c20583c11a46 0xd7c5f28d17010e))) (q (q (w 0x1a41bf823311ea 0x1a1c7488418878f 0x3221eec35f20de 0x50c3d140c984ea) (w 0x155c08180c88287 0xe5c14c80391dc6 0x8c1ee83db07be 0xf0419090a51326)) (q (w 0x64599828f008e 0x3262ec835f078e 0x4294011901b0aad 0x64166847d0207) (w 0x12ac23a85d906be 0xd7c064837506e2 0x1f7c5ff87aa8193 0x8043288ff9116a)))) (q (q (q (w 0xc5214cc56503fe 0x1f243e88ffd19ee 0xa6478743dd8532 0x80418a429987ba) (w 0xa643c687850f2a 0x4f40c884c705de 0x34bc70a901b0afa 0xdd40ef81e10046)) (q (w 0x323c3438021011a 0x641dc840b0782 0x239c2ec835f078e 0x429435c85750432) (w 0x41d469742019716 0x784011832120f6 0x80456889930042 0xd7c5c582cf214a))) (q (q (w 0x264a100c0c90aea 0x22da14ccad11d96 0x3fcc459841b12ea 0x6dc8438249111a) (w 0xd7c70a8de121aa 0x80414c83b91b56 0x32447385750432 0x17641e380190572)) (q (w 0x3a2c0a9848a8193 0x239c255814b1bda 0x264c64a822f0372 0xf6c1ef840b1916) (w 0xf1c0648399073a 0x841ba40c986be 0xa6664a8e610403 0xd7c1cc839d07be)))))) (q (q (q (q (q (w 0x11f40818374862b 0xc545998475059a 0x22fc1e083c30956 0x64064856f1f92) (w 0x1f02064c35f078e 0x8d2081cc2509c6 0x15cc06483dd878e 0x68e0d18f528813)) (q (w 0x40a20bc35f1669 0xf0c7b3814309ae 0x50c0b18ad08287 0x34541cb821704ca) (w 0xb3c166847d194a 0x102459784ab18f2 0xf1c00c841700ee 0x8642b780c906be))) (q (q (w 0x347c6f841438ae6 0x2b444c98c79083e 0x309c5dd4163878e 0x36d44dc4409982e) (w 0x63c6c2824318c6 0x13cc70089f3221e 0x142c0ca8ee11a9a 0x2b6c704813909fa)) (q (w 0xa7c0108beb001a 0xf0c6b1840906ea 0xee41e08c8f078a 0x6410384ab02c6) (w 0x12342b980c9078e 0xf6c645839d0ade 0xd7c0a1839907be 0xc5464a90e0832b)))) (q (q (q (w 0xe641ce83df032a 0x50e1af83c70286 0x142c7708d4d0205 0x3d8c2558adb09fa) (w 0x20e4142410380ee 0x9141348227039e 0x3a043d64195836a 0x1e9218ac817100a)) (q (w 0x65220bc0bb1d02 0x358c20b87a30356 0x31c478283151ae2 0x32545f58103187a) (w 0xf6c1ef80451916 0x641cc839d0812 0x50c2ec8d6306be 0x3244c9807715a2))) (q (q (w 0x27646124103878e 0x5440cc8f67097e 0x1764550821704ca 0x43fc0d18c2482a3) (w 0x17646b1801902a2 0xd7c44e899300ee 0x138c3df41519ec6 0x1f020a8c5d902a2)) (q (w 0x2ef44d98151062a 0x50c2ec801900de 0x2d1c1af889d19e6 0x840228c271b62) (w 0xa3c4c983c70192 0xdd2081cad10206 0x1a1c4ad8b3f1662 0x40c20583c1078a))))) (q (q (q (q (w 0xd7c1e380c90286 0x2d6c0b584be8207 0x202427e880f19e6 0x1c2c5af85b11706) (w 0x6cc2b281fb0c9e 0x39ca0a1c5e50fa2 0x12fc0c7833d0902 0x298c5788165023a)) (q (w 0x5465ad825f1c2a 0x1c2c6c9864f0e35 0x365c2ad8f0303aa 0x22620b5cd551c2a) (w 0x3c043dc4195846a 0x5ac3d8858f0f76 0x25d45cc416b8572 0x38543d88ab30f72))) (q (q (w 0xae4046816b02a2 0x50c3df416b9aaa 0x24d20a1c08d02d6 0x54437e8811122a) (w 0x1f044058963092a 0x35540a188170fc2 0x28c0528e9f032a 0x65416c40a38572)) (q (w 0x3bca004c00900aa 0x1f7446784dd09be 0x50e3d384970356 0x1e642d4849704fd) (w 0x212442041518f72 0x15cc2ec8d6282d7 0xd2c6d141a39132 0xb6609e8cc883ab)))) (q (q (q (w 0x3ee40a3806f1f2d 0x41242df85bb12ca 0x21cc214839b07ce 0x1f0a1e0c09900ce) (w 0x3d6a20dc79b171a 0x227c1b7846119be 0x10765e18133079a 0x429423dc2ad08c1)) (q (w 0x4cc20e81e90aa6 0x10761e68bc3113e 0x1072270c42f1eb5 0x429212ccbc304b2) (w 0x40d220ec553202a 0x154404c44e38372 0x6b2276c4a71186 0x12a417f82fb065e))) (q (q (w 0x245c43444f38566 0x10740f544f797b6 0xab4852441d83ce 0x4cc45e837503ca) (w 0x28c4ad41e5883a 0x6464783c51e62 0x28e15682b30772 0xd2c07c84cb15f9)) (q (w 0x1ee440387db0752 0x27f2285c7f30f1e 0x25742f98d27189a 0x15164b186ff0e06) (w 0x420c3d88e1b0d55 0x2d422a2c50b0a8a 0x94c73489b9068e 0x1f5c3da84950ab6)))))))) (q (q (q (q (q (q (w 0x15143b9872f0ea6 0x151628584cb09fe 0x1eec840893912c5 0x16363c887f50fba) (w 0x16341af8fb90a89 0x16fe35690828a8b 0x3fe408e870115e2 0x132c2a2854b08ba)) (q (w 0xf3c7628e9f0b1a 0xacc1dc857f0146 0x29415a830900e2 0x13fc73840a3855a) (w 0x349c28584cb19ca 0x25742f9812717f2 0x1bf437f8703122a 0xacc2bf896304a6))) (q (q (w 0x28a4251848d1d3e 0xee415680a50146 0x26c460b8db08147 0x28e1af80a306ea) (w 0x49e25184a91fc5 0x11c195813508c5 0x26c40938f31079e 0xc261af839b06e2)) (q (w 0x10c762813508b9 0x142e2518f31079e 0x22746458d9d0329 0x1bc7dc85bb0bb6) (w 0x21cc879850b06e6 0xad45a38d210946 0xcec18482b3055a 0xc261af839b073a)))) (q (q (q (w 0x28c0548db106e5 0x28e1af857f0612 0xc12184c50117c5 0x128c51d450b8cde) (w 0xe741ef8e608a8b 0x20221b2c3650732 0x3da408845c59cee 0x2042be8f688b8f)) (q (w 0x8bc6be90091ace 0x1114712811d1562 0x261437e86b70206 0x129c40b84cb091a) (w 0x3cac2128f370f5a 0x2044228880b0946 0x18c433e83fc8bab 0x8c14f82ab17d6))) (q (q (w 0x402480b8c110df6 0x8ac55881b9045e 0x204427e83150356 0x3cac228880b102e) (w 0x1fbc1d387ad006a 0x381a1fec7970fc2 0x8b46be8243023a 0xff418a8ab10372)) (q (w 0x12342ea83b90206 0x114440584a3094e 0x2ac42be85c687fb 0x25ec3f7812306be) (w 0x205c2658a0b0cbe 0x129c3f08f370f5a 0x202c2518f2b084a 0xff61fe881108a2))))) (q (q (q (q (w 0x175640484ff101d 0x1e943ab87331cf5 0x1adc4ae8bf10242 0x215481486fd0dfe) (w 0x202c3fe87a50032 0x17546cb848d09fe 0x175e2548d4d094e 0x193c3e685691cb1)) (q (w 0x12a43ff90290dfa 0x1e422efc4a7100e 0x1e9c0d586ef1afa 0x1eec2ef88f10486) (w 0x17cc2228359023a 0x40a437e87030d6e 0x1e9c00c855910aa 0x175c40887ff100e))) (q (q (w 0x17544c58d97091a 0x175e2548d4d094e 0x1384227c44f06e9 0x1f6c27f87dc8bbf) (w 0x17fe2eb84aa8bf7 0x2dda228c4511015 0x3f1c876460f8752 0x25740a1461f8466)) (q (w 0x1eea0a1c9630dfe 0x183c3c881430c3e 0x6c27f87a713ee 0xcdc30f878e8287) (w 0x132c1de81ab0be2 0x21540a188070f4a 0x17fc00d84510032 0x12346cb85d50bf6)))) (q (q (q (w 0x32d487641438bae 0x17fe00d83378466 0x187e1a589b51f75 0x18ee3c687872052) (w 0x2fc44c181210e45 0x1bf437f86b712ba 0x1d3c39587d92052 0x6ac2ff863b0be2)) (q (w 0x17a467f463b877a 0x43041fa81210776 0x1ab47a2879517f6 0x1b6c19b88c70cfe) (w 0x1f7c1a58fbb0daa 0x18ec39c877d1006 0x1e021facd4d0036 0x1c0419b86ad2102))) (q (q (w 0x1e743d183bd2052 0xfd600d83f50f56 0x17a637e86b7175d 0x10947a889850542) (w 0x17a62f483808c77 0x1dcc246863b077e 0x128c3f887530e5e 0xfd43fc87d70f42)) (q (w 0x50c25185d7091a 0x443c08686f887eb 0x1f7c7ce87be821b 0x6ac086863b9006) (w 0xef431d410d9ac6 0x1dc627410d821a 0x1e7c28b873f0382 0x1ab48408b750f02)))))) (q (q (q (q (q (w 0x1bfc380829f12ba 0xef4482842517da 0x1eac3ce87a30f32 0x1ed2086cd63021a) (w 0x1fe43d087f11d02 0x175c24683f5021a 0x7060a184a31a9a 0x1fd4814834b1e7d)) (q (w 0x203c3ff87dd0f4e 0x35342eb848d0382 0x1fa20e0c1430946 0xb7c16e89c90206) (w 0xb7600c88110fba 0xb7422381211de5 0x22ac4ae8983068e 0x1f7437e86ff0d6e))) (q (q (w 0x353440787a70702 0xbba090c0191e56 0x175c090850107fa 0x128c0e08019091a) (w 0xf4c57741218286 0xe9c44041438752 0x1fea16ec08f0383 0xae4173867f0daa)) (q (w 0x1e5c7f280350752 0xd2c3d6801b1a02 0x1f0216fc35f0fc2 0x1eb416f82ef9f3a) (w 0x50a16fc7e10992 0x22ac4ae86a9161a 0xdf43cb8ead0d2a 0x26b41d18aa51562)))) (q (q (q (w 0xb7c50d87ef2152 0x1d7c2468aad0696 0x1eb4090877f0e76 0x109426484a70fc2) (w 0x204422884a31e56 0x2a141b843f58fa6 0x71c1d3808f0a9a 0x2a94558837d0f2e)) (q (w 0xe0c3f790a9135a 0x1eb424681030786 0x109426484a70fc2 0x204422884a31e56) (w 0xfd409085d90fa6 0xff660a87ac87eb 0xff2177c33705dd 0xee456c43fd87a6))) (q (q (w 0x1fec0d585f10daa 0x1e5c1d483fd0fde 0x1234556834b05de 0x129c3f087ad0036) (w 0x11442518f2b0992 0x21ac3e042ef9022 0xfd417785d9117e 0x3cac3f084c9084a)) (q (w 0x114425184a70f5a 0x1ed2177c1211022 0x1e0c0d585f110ea 0x2be486243f590ea) (w 0x1e843c087992102 0x175c26483f48baf 0x21d43d843f59dba 0xee476e83f50f3a))))) (q (q (w 0x240c04085c71672 0xf4400c848d0956 0x322c19d8de504ca 0x174c2bb88231c7e) (w 0x1e921fac43d130e 0x335a2ebc4ff10ea 0x18ee09181ab048a 0x15740da85d70f4e)) (w 0x129c45f8bc51ec6 0x37942e9826507ea 0x1fac12109fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27447574532),(1,77076621919279674402685102),(2,1121526615115612389),(3,732891939128536614101915607048),(4,41376866535840909819172935573592801431),(5,945863686975029400),(7,77077544400615590856155314),(8,139101912670389),(9,188421),(12,17114800353),(13,1638537),(14,7748515315451224580245),(15,9445872501803502174373),(16,1026932878649893058),(17,106664775925909),(22,68915708509054978382643348),(23,873798943896756375),(24,100067236470951),(25,999917328266616994),(27,1245321),(28,1035941177416278210),(32,224855228514308),(36,13691617436),(37,26105479174),(38,9408911461312013721705),(39,76776087826061566940479612),(40,11437990232082212454487),(44,1148547113099509926),(45,15906611389),(50,76472970634684755638198420),(51,75264081893224552181694617),(52,9187491976834438299801),(53,123159329751240),(54,106663500816533),(55,106664641708181),(56,106664641708183),(57,9187546031027096690869),(58,7748506307153129291924),(60,18522243093),(61,873797844385079445),(62,106663500783765),(63,8707908163813708144821),(64,1728674),(69,209465354149929),(72,152837887819799),(73,1071985919501590726),(74,314474553264303625318252920892),(75,873798943896707223),(76,9187518998432873783449),(77,1121523313090666649),(80,76776087740487677670260860),(81,616564870174143991352262852733),(82,968380584794800279),(84,15369732291),(85,963859941059395735),(86,9224389968030520770711),(87,963870386419859607),(88,963870386755453079),(91,1062977070778040521),(92,12987070831177568550944),(93,69827377815653),(94,5152301546756406251438560088834070),(95,141572087769837562967040231451475568656392),(98,1144050656874512500),(100,9187505493131885346997),(105,16712007737),(107,64684320570944889677881480),(108,9187487473233535639688),(110,9261094286850239217816),(114,115461405778073),(125,70730646913600094701338680),(127,37782879934619927488045097),(129,1121521666642075848),(130,123156108132508),(131,1135030261601239073),(132,123156108116120),(134,41875732759213373563477542928311451745),(136,75567051231399206819635348),(144,1135044011000406127),(147,75264229485191540099154072),(148,1315106069726691365),(149,1315106070263595045),(154,98967590576290),(155,130307430064290),(156,125356406513826),(157,100067236438178),(160,3763586174641670250533),(161,7139648367149839352427837600612356),(166,37222724812863853345955485342841323592),(167,126455515504802),(168,1035927981933977652),(169,131405465510039),(171,13577299093588237688869),(172,13135203304895010471941),(177,77380439947315851405361310),(180,4685936896273862246441),(181,108504892618946119511457833),(184,1135033564297347158),(187,4058752127208773836841),(188,114859537981681790452383789),(189,572015983326642217),(190,8486322028003144925234),(193,15302221989),(200,75868803102470049757429923),(201,8707723493685574607012),(202,9187519006127575957656),(205,1044962122311000235),(209,9187519003928686919797),(210,1013432526134689918),(211,13577299093040092520489),(212,1657385143193370669),(214,70126147155355480429764788),(215,123159329734856),(216,178125917454405),(222,8539463960239671172232563825197129),(224,4685864848026142711830),(225,1126029112546607284),(227,1139548161390157976),(228,76776087740470084141809782),(229,11363464596172608667668),(230,287231711006801504983753048089),(234,240188780588227521246807719961),(235,9335174026812435767511),(242,1031439775738273940),(247,9445746396615687766168),(248,2695465),(250,3514649),(256,8412661165696912736404),(262,71939609631215274062962839),(266,126458199351382),(278,846777347407757465),(284,2373309351018334143123960312963097),(285,37782326334113491792052260),(286,1144037462734979188),(287,3514697),(293,89766579389481654870900744),(295,208915598835757),(299,208915598319661),(300,139103590654133),(303,16912982196),(304,210015244632158),(314,17047216310),(315,14429970591),(317,127244054655354699497513001),(318,2548009),(319,9371981917426386010164),(320,1711436585662947388),(323,11806479191216153337888),(328,9224430504276464787645),(330,963883583579685063),(332,564564134046835575450806452375),(333,9224430507024169975970),(337,208915598835820),(338,178127595208773),(347,1035945575865450695),(350,179226167279687),(351,139103322128532),(354,77077839584549566758051999),(357,99438502518291394397257750),(360,963883583378350274),(361,1035945575462789314),(362,1035945575865442498),(363,819753549076562071),(364,11438125331822414331959),(366,4685864848026142957593),(367,23204159875854822945237606587504402027091388571745),(368,103672657517542238421852230),(369,125351037075500),(373,76169706144059535141863476),(374,169331569106985),(375,9372067514410165321839),(388,1630372891277959242),(394,1144052859119058997),(395,9372081025208712347772),(408,633893310308976780557361021077),(411,1121519464665522312),(418,12986944728738331992137),(422,1513262256791060552),(423,1153058407697604789),(425,136904567234744),(426,1148547113099608242),(427,258931324904025997077898912099588406185663203507224580),(428,13134568225872584024105),(433,968378385771700377),(434,8302003215953921753240),(435,111229440446709794720874537),(446,1121506270593327257),(447,140754199945369),(448,25502392421),(449,17181909049),(450,77682819007702244307648708),(458,8228238766452373651607),(469,1720444883154165815),(470,633901773896640339969205616837),(472,4612208495361549328425),(480,347129391166529698208226113267443824771208),(483,1121520016703422617),(484,1153060608600187068),(494,75263934274227718887751860),(496,563008781454581801),(497,140202833862830),(500,139653010940118),(502,1126025815018348707),(506,631424684301940616689441693797),(507,2535573579909677812471926071099424),(510,76771438579952421918285849),(516,7932991763387843281045),(518,9187518998432269639832),(523,1035897741673013301),(525,13577704458238644985910),(526,1031425481885646996),(547,13134568226422339960868),(548,4280108551392136175657),(549,108203214755541699464314918),(550,8597214187470238179509),(551,1049464622494138516),(552,1144042963648626799),(554,14020426314909169320008),(569,3121449),(571,9224421502573828522151),(573,1062975421309018276),(576,1076489519061254295),(584,886435798775308944917094318186),(598,75264192600716640524058825),(601,20771581045708182201913199242741735474),(604,55010736973939394388344885),(607,1071986469458493610),(608,68010268698597895953383573),(616,76170812957718853685411941),(617,1053967669345550390),(618,1026889441832951884),(624,125909316575381),(625,1121499673590669460),(630,9187550532426693943449),(632,9445872513899338408124),(633,9187509996180817215624),(634,1585335794821308441),(635,572013784303591462),(642,314469112581547967632357605446),(644,71032952232065437472768158),(645,178677753675851),(650,139654017663206),(651,1121523315238166681),(652,170982447177769),(674,1121526065091354820),(675,572017631721873430),(676,15790944407383320444981),(687,1837536825540640820),(710,579423645610964748874594205788),(711,1144014372990345268),(718,1139541013490868413),(730,127243796382938664297709638),(735,129665559195832892588261428),(738,1144052859253260399),(739,75567051244919903118352565),(746,1135035764393869423),(750,77380587633866129220051124),(751,1049464622494138549),(752,459389154841640964),(753,26373832708),(754,1144052856032034879),(755,1783467236833492996),(756,2535566151060663768951595437441028),(757,14429167637),(758,3481929),(759,15680799872945920483376),(760,32644834489262065592959001),(761,3547457),(762,4686036009554618859612),(763,1747438439814529028),(764,118788768035652150826680324),(765,1053968770064572488),(766,1823999633479827460),(767,1121519465940820121),(768,3416427),(769,1073790980),(770,3023129),(771,13758865588),(772,6247232239948566812177098342449156),(773,3252501),(774,3186967),(775,3800466178930456731673),(777,26598581893041405328302085),(778,3449113),(780,3416421),(781,3547417),(782,432363707780169734),(783,1715930838166216745),(785,77380587633874376027021493),(786,3252517),(788,15906562237),(789,12618104424505583263766),(790,459396851423117318),(793,3579082721601572495385),(794,3416373),(796,3547433),(797,35062575290381102175633449),(798,1139539913710731452),(802,3449141),(804,3547445),(807,3449143),(810,3547447),(811,3383679),(812,3416379),(814,5111697096845005181868756937007177),(822,3383643),(824,7220805245384278297737947089797161),(827,127008023060630),(828,1121500773102297254),(831,3449161),(832,71939646596776409353797790),(833,2941257),(835,14899929238),(836,3219787),(838,623990695286975251352960983122),(839,3383639),(843,3514711),(845,1044962122512498852),(846,3416411),(847,15385116046008047517746),(854,3514721),(855,15532689998597723930674),(858,15301681225),(859,3449189),(860,15302459497),(862,272378244514564326115212976169),(864,1616862093134118974),(865,3481959),(868,9445872513897794724034),(869,70619943367098308641162776524290859016),(871,3481963),(875,3023201),(876,4686004478308906418217),(879,1787997229639565364),(880,1612358492500041798),(881,1819522427031158836),(883,267426484136043858984283013152),(884,871585958248369380664449622089),(885,56628875812905),(886,12080996517),(887,11806353089326538367001),(888,9224444022773874507949),(889,1441184869798772777),(890,136904701452472),(892,1711436585663029340),(893,8412544059460740726932),(898,202868419051607),(899,9187397382548686577800),(905,1044961022799651021),(906,9187505471133934075928),(907,38386641791579700427374617),(908,6973698021711395790996),(913,436893697028702212),(916,126450884452392),(923,2031632),(927,14430011540),(928,14094366437784419295338),(929,623997346445266223230250221770),(944,4612208489314235375641),(947,115759001083088338164432918),(950,1153060609606901941),(1024,136354744139893),(1036,125908175839380),(1037,968389381894627481),(1038,99139812883294132015538193),(1039,26306805766),(1041,9445881522749269983391),(1042,208915598770229),(1043,208915598712885),(1044,1720444884563640375),(1045,210015244632119),(1046,139104127639708),(1047,3383607),(1048,1711436585059000380),(1049,342297762009759748),(1050,1026943874704900191),(1053,75566645434563579096678556),(1054,71335072983970160288563362),(1055,1126029114962755762),(1056,93695551328666912121307177),(1057,11437553330685112410137),(1058,3481957),(1059,126038966321532126752079925),(1061,1126025815018324131),(1062,1040435979809480854),(1063,3137833),(1064,2941225),(1065,272378244514564303023790956580),(1066,1053968771675185248),(1067,1040457421897146534),(1068,3383659),(1070,1630363545429123114),(1071,11475018866699480522814),(1072,720662262310944904),(1073,6752323574330410852500),(1074,1603350193733672996),(1075,3383655),(1076,1612358492500041766),(1078,1121496924677259414),(1079,113262516822174),(1080,14430027926),(1081,140754200355045),(1082,58830650515497),(1083,3947941025936226435076),(1084,118211594076231),(1086,139104932864184),(1087,3137889),(1088,572005537026654230),(1090,1414164371411976234),(1091,1044962122310475815),(1094,1030031100196445177233518551090),(1095,210015244697697),(1097,115458653790277),(1098,1589840495369896030),(1099,11437512784544570728486),(1100,136904701681848),(1101,16711614569),(1103,139104127590556),(1104,17181909097),(1106,8486511163794332237926),(1108,4353895527687913906217),(1109,3449175),(1110,3137845),(1111,125356406186101),(1112,1121527164602982598),(1113,3416445),(1114,3481897),(1115,208915598835804),(1116,1121500773102297238),(1117,210015244443710),(1119,140754199961781),(1120,1139547610023387317),(1121,8781695141208057897161),(1122,4686035984810573594649),(1123,3449129),(1124,1153061708111864023),(1125,70730646976650492236333156),(1126,572013784035156041),(1127,13577290084191100805168),(1128,13577299093589848760393),(1129,9445854472559705653253),(1130,138003609215126),(1131,210015244501047),(1132,175925551865888),(1133,12986944728738331959321),(1134,108203214782563847118823494),(1135,1711493214806974556),(1136,103367511445549738097262662),(1137,3121461),(1138,1333122118308929541),(1139,136904768413877),(1140,12987079853770187407440),(1141,103366367679854926216224793),(1142,1139539913710649522),(1143,208915598770273),(1144,1121499673590669476),(1145,828746454143139873),(1146,136904768397465),(1147,1396180759429439510),(1148,93701048998870220475400230),(1149,628944270603931833339567570996),(1150,1720444883825336407),(1151,13208440772759567261766),(1152,1044962120432017571),(1153,1071983718196240547),(1154,1711436585663037537),(1155,1720444884563615838),(1156,1657385143260479529),(1157,103366625961301253300871193),(1158,10920940896786378440712),(1159,93696437024584029312434198),(1160,3468384250458863493145),(1161,75566534736074293841854626),(1162,3449191),(1164,3137847),(1165,9298194941131547992188),(1166,4685896363877215911974),(1168,12986944728738600509513),(1169,108202919607636519910039593),(1170,871577495398697195137036648534),(1171,9187518998432739565704),(1172,3023205),(1173,2617376772),(1174,14094073925),(1175,118210789040281),(1176,8458284770975044420168262655295524),(1177,11363716799950966136868),(1178,13208400240362920927302),(1179,9187446923243293974664),(1181,309520072249205632218914324512),(1182,210015244697694),(1183,314474553264303626417764794428),(1184,436899747228737561),(1185,1616852746614145104),(1186,4685968450061844742199),(1187,115759001155155279460483110),(1188,1589827299820888137),(1189,37782732329133894082830368),(1190,1814661065408935947621875446315770524363331846858281918489),(1191,127008492937417),(1192,1071985917756334243),(1193,289704266022895523335074406425),(1194,314465182982266348834113601561),(1195,495454789661270057),(1196,210015244697710),(1197,14899929286),(1198,3481969),(1199,27985420389),(1201,208915598639157),(1202,9187550532427633672358),(1203,828762948696850495),(1204,3023169),(1205,9224389965832370176180),(1206,2109625644049796111800783471951894),(1207,9298122893429356421191),(1208,1126024165750923445),(1209,9224412494276874133685),(1210,4685999972508376809534),(1211,117659824447540),(1212,37783285708923811433717782),(1214,9445881521098995851488),(1215,1121522216397775029),(1216,13134604257418516668484),(1217,1657384043480219689),(1218,1711436585059000412),(1219,1148557009912447198),(1220,9298285043914112540867),(1221,128658297356387),(1222,8597223194671573516441),(1223,1728598),(1224,9445881521098995720375),(1225,14765711508),(1226,93700015981198792729231398),(1227,170431214968873),(1228,13577366647034436395081),(1229,628941550151812739260000616608),(1231,130307833176236),(1233,1543634948),(1234,1603340297994412073),(1235,130307833233565),(1236,115158449279392549199388724),(1237,139653413519479),(1238,139652339515511),(1239,1657385143260454953),(1240,14094467229),(1241,125357950304453),(1242,3121521),(1244,37783212003037601944010800),(1245,999917328266600627),(1246,115465624610297608277917799),(1247,1013431975708008608),(1248,38387748690813462359294000),(1249,56829121659850904240735695283354796119),(1250,99139185693987379016704070),(1251,1711436585663029308),(1252,1540300897455366214),(1253,8671010170416655884454),(1254,1441205211233689625),(1255,1135030265494208708),(1256,11437553330685045260313),(1258,1026943868732211293),(1259,990895282853224601),(1260,128658162294893),(1261,100065759141929),(1262,12215058489),(1263,9224317896142966136995),(1264,16644866153),(1265,1071984270166769859),(1267,4665506394781947418004091978498200),(1268,137454725652658),(1269,1126029113553232035),(1270,3800466176181677662233),(1271,1144037465621381295),(1272,107598678076774687773073476),(1274,1720501513707577438),(1275,1053965466496483421),(1276,13577488244774198181912),(1277,123160269299912),(1279,75566534727077540820066460),(1280,8781708636060866953378),(1281,8560329705974398361779),(1282,1071983718196175011),(1283,8818561578617231671459),(1284,139103590572213),(1286,1914090322020401200),(1287,1441220604396503088),(1288,1441220603993841712),(1289,1044957722989633672),(1290,69219341984065531151794349),(1291,118210587443348),(1292,9224435015573009064111),(1293,139653010866271),(1294,4686004475009901699113),(1295,248),(1296,1008923976355536948),(1297,130869466852459754039721992),(1298,4685995466161379754039),(1299,136904768413849),(1300,1474612),(1301,1135032464785703039),(1302,562164749229097570219685738810010436157444),(1303,40),(1304,1585390220445679633),(1305,140754200355017),(1306,12101964889460054884359),(1307,1441185969646010409),(1308,140754199961753),(1310,139653010841695),(1311,125907638993091),(1312,13577290084191100805161),(1313,70126220951341722899071142),(1315,1121524415688654920),(1316,175926021627945),(1317,175930383704105),(1318,238052790673449),(1319,210564999979049),(1320,572022030170759209),(1321,2231322579063310946033274303692873),(1322,2080894),(1323,3137857),(1324,140754200338633),(1325,69826908037173),(1326,3800466180031243804745),(1327,1052319159613538016908280143897),(1328,136355146358895),(1329,563000535117373482),(1330,9187528013321461309521),(1331,11363716797751741530117),(1332,140754468823269),(1333,1053952271081807953),(1334,233104988881006),(1335,197370860978286),(1336,1441205211099373593),(1337,208915598762037),(1338,8560320698773868544162),(1339,11363649243757330972692),(1340,999917328870596761),(1341,122060220588185),(1342,126450682921004),(1343,38387379751422889841729577),(1344,14429184023),(1345,12986944728738600394777),(1347,22971546112217694292983812),(1348,75264229485196483270402144),(1349,1153060609606901948),(1350,881484036772988555007718367300),(1351,13577299091390624178253),(1352,812120101089506725772176728089),(1353,1058471819668201636),(1354,579410950118638067581067165783),(1355,684594975807438871),(1356,522447796901773332),(1357,1053967665653997668),(1358,39216871107036401537580343634375811097),(1359,10920940896786378424337),(1360,8523364145387386757278),(1361,140204713124072),(1362,2393591759715180745846248884838441),(1363,909835989534924979),(1364,11544125607),(1365,1062978720246833316),(1366,1144042963245850720),(1367,1062977070912282788),(1368,1144042960293060660),(1369,1035926878865449012),(1370,1053967669210669108),(1371,1835104),(1373,1148557008570163349),(1374,6247269382985485545527061094907908),(1375,125908847050953),(1376,77681785940469778639691912),(1377,14094456525173350695009),(1378,208915598680117),(1379,129757876101321),(1380,2535593373046109737324814908047364),(1381,163834346430501),(1382,38388006990260992337059865),(1383,1396185707231764502),(1384,14765711556),(1385,1071983720276877513),(1386,270246217433563177),(1387,855785096552505507),(1390,12986944728738331992096),(1391,812120101089475198925517692953),(1392,1135030265761988703),(1393,7464199113295060534021025393852420),(1394,37782326334113491792052244),(1395,1441221706256916505),(1396,76473782521133970147016884),(1397,812120101421584147895967621145),(1398,123159329734855),(1402,3121463),(1403,9187550532427432255689),(1404,2892097),(1405,911154397869995815716998135812),(1408,11806353090426049994777),(1409,9187541525228378931364),(1410,9335178530961013440693),(1411,38387711806333064151908414),(1412,9408897946663968497839),(1413,572013781216305193),(1416,2231322579063163345058536637382704),(1417,69826908160053),(1418,12618104419557713788935),(1420,9445746396615687733397),(1421,10921499411314121310225),(1422,202317522337809),(1423,89468922835185321613008903),(1424,68726389399593),(1426,14094366441079263117406),(1427,1884262),(1428,1490998),(1429,38388006990268140102705250),(1430,9445746396615419691168),(1431,1013428127752708255),(1433,1049464071194730693),(1435,2064508),(1436,77380587633866129220010164),(1438,1245208),(1439,810733705035440277),(1440,1026938371308290143),(1441,12101964889459450740753),(1442,76473229096293760589422772),(1443,1035946125218586774),(1444,631420452360492119442897518771),(1447,554657590606130553312495943752),(1448,342300510788829188),(1449,70126184003808730751205512),(1450,19608344260406572436250161416688418824),(1451,846777897163571353),(1452,1121499673456427161),(1453,130307900350620),(1454,123160268906652),(1456,4685968450061844799529),(1457,631425893781167082972886253758),(1458,8560298168681439461512),(1459,89469808711283810716909593),(1460,8264970093125491130504),(1462,175925887426601),(1463,10920940888539839889433),(1464,75566387153118903494156440),(1465,11437553313642615029798),(1466,1585320401323089993),(1469,9298212981921558216828),(1471,1153058406019793048),(1472,210015244632151),(1474,1008928926440472727),(1475,563000535117373481),(1476,38387711806330864860323913),(1477,1044962122244219075),(1478,1657385142522028073),(1481,1445724207648178236),(1482,37783211994005110969008176),(1483,4612181473767006314537),(1484,4686036009554618990684),(1485,8486331036855090561174),(1486,9371954894724815183924),(1487,3579033175408131489796),(1488,100067236438181),(1489,9408807852129016660127),(1490,89464348029144242225225766),(1491,12618036870511172706374),(1492,139104932921569),(1493,210015244607575),(1494,76473745627645823600361624),(1496,106390158035981836896362576),(1497,9224435015574619766949),(1498,103915862737067),(1500,8449626698791972552867),(1501,968382784556253333),(1502,1067478469435760834),(1503,1035927981933428788),(1504,6288116494233228545185136960225321),(1505,16980353196),(1506,1053968768722395188),(1507,1396146124611698710),(1508,623997346445266223230250188997),(1509,1031425481885638804),(1510,1824041417069395992),(1511,1603340847951945733),(1512,1062975419295498403),(1513,2231322579063310946032724212260889),(1514,4612181471567781789744),(1515,136901614280841),(1516,8744675526429528965284),(1517,210015244574807),(1518,4685954937063872184382),(1520,1724912746170351664),(1521,1630363545429123146),(1522,120960373399705),(1523,67704458079893000790212661),(1525,1026945523302072517),(1526,4612154448320549060676),(1527,314470019275912684102467903561),(1528,13134644789265474297892),(1530,1035952723227951303),(1531,32342566127356713823182873),(1532,96722699654286716575383608),(1533,1333105624627839001),(1534,1153058409308528824),(1535,89464347903043452390391833),(1536,11363757330148522106900),(1537,109411845445267746617811037),(1538,69826773835829),(1539,210015244525623),(1540,4685909874676098023462),(1541,9298194966420449648764),(1542,1747456585581592580),(1543,125355869659301),(1545,9187550532427432140998),(1546,3726679203735130152985),(1547,878300893853974677),(1548,1026941675011375252),(1549,1540284404713578521),(1550,93696104703966975753502742),(1551,13208400238713586335751),(1552,100067572039847),(1553,175930249502761),(1554,563009330807742484),(1555,810737553594581141),(1556,116012302827723),(1557,69955674175121784652768273490076311593),(1558,137454121836722),(1559,1157564759057105085),(1560,8412589097106483200151),(1561,1720480069539774574),(1562,1121522214787014809),(1563,1153061708111470767),(1564,4764860420),(1565,3726584599003481112582),(1566,70126220951342273326072006),(1567,70126220951325229083672742),(1568,1076488969238724799),(1569,9187523506430346338487),(1571,45943793353852373189853208),(1573,13208400242012121243718),(1574,1441220606745305113),(1576,9445881521098123305111),(1578,1035927981933961268),(1579,12214280245),(1580,12215287859),(1581,229256563949676),(1582,4686036009554618974302),(1583,1004412131129745566),(1584,8781695141208057634991),(1586,871539107576435633691048329220),(1587,4686036009554014961705),(1588,7268580172176368091228),(1590,13691871431),(1591,1441220604396503085),(1592,9372081023009689075764),(1593,122060220784841),(1594,1071983720276762790),(1595,1053941277240696884),(1596,88521290481813),(1597,9408884439713913954479),(1598,963877533245440151),(1600,9408879931715770310831),(1601,33249445000046867095617609),(1602,1044961022799659209),(1603,77077802691061419875950755),(1604,140203773485214),(1605,13825851550),(1606,103366958043230825345597513),(1607,15101305004),(1608,8560329705973257519266),(1609,8560329692229160845491),(1610,819742003801809045),(1611,1715931938416296016),(1612,9335124487216131555484),(1613,4612208495361549328432),(1614,138553297707180),(1615,1135045107156164761),(1616,574471886007320150871052058760),(1619,69827377938485),(1620,11437553347177786826774),(1621,68913383899507629964951607),(1622,9187514477239113891999),(1623,93696104897622309620465686),(1624,1153061709118160991),(1625,8744810648712001241236),(1627,1540287703919812681),(1628,14094456525166236852286),(1629,9408884439712907468966),(1630,950362887616233629),(1631,9187550532427633672231),(1632,71939609694274465945895078),(1633,9335002860335821774996),(1634,9445872513896586518699),(1636,11438125304880218693670),(1637,8707894651363544965283),(1638,1441205211233591321),(1639,9371972933316875624566),(1640,1153060609606910133),(1641,1612347497383387177),(1642,136901614297225),(1643,287220829678273770093497679908),(1644,1071985918092066983),(1645,314472437348885818448208855072),(1646,9408915964910835785879),(1647,1139536612960870563),(1648,123709152395412),(1649,77380661434361469747388630),(1650,108207494832512914197905463),(1651,1031448023820239004),(1652,1441235452031328280),(1653,631416523351560355849295945879),(1654,75566534664018348803113143),(1655,574474002033395903086175117470),(1656,77077544364569200577241246),(1658,4612208496464551018537),(1660,1558357077809397842),(1661,8781690634858913095846),(1662,15827743316089602965536),(1664,1121514516863197320),(1665,14094348423388057296958),(1666,1148557008368713906),(1668,1157548814259339460),(1669,14094467165),(1671,127008962658505),(1672,138553766936681),(1673,11806735961270729998377),(1674,13020618931),(1675,118210654806169),(1676,1148548762635583678),(1677,8523395679382683369625),(1678,1040449724778717363),(1679,1153045213423902880),(1680,1031449123667640470),(1681,9187509974187832975508),(1682,136353804632183),(1685,886435798184886985933623975976),(1686,1724931987757932569),(1687,1126026914529951907),(1689,9187302806956109193367),(1690,7261682063567330876760837795414116),(1691,8597182655677521797317),(1692,108203214782565496453390374),(1693,9224444020573777477795),(1694,108207494967681382668992564),(1695,13245325253707664465993),(1696,1148531167496429731),(1697,1130496976099770531),(1698,11806735945875688243254),(1699,1950111969126457369),(1700,616549454598763710637639794791),(1701,9224435015574619676847),(1702,138554170441837),(1703,1144052860529148088),(1704,138555109572725),(1706,139653413257335),(1708,16913113277),(1709,14020579463684779049020),(1710,139654621479031),(1711,69521167628621113042854050),(1712,963883583378350277),(1713,138553767395445),(1714,1657393389530570793),(1715,828762948898160788),(1717,4058770141607484645417),(1718,38387453335714659312222246),(1719,886435798775290912920895815776),(1721,9372080995514918551668),(1722,138555109965941),(1724,9372081033454781128885),(1725,1135033562149388341),(1726,100617461989529),(1727,9445881521098123108527),(1728,108208159068491231755042940),(1729,995395035397914781),(1731,940910600817627900929834459252),(1732,628943061087708303263361646644),(1733,13134969048988400787492),(1734,1135033562149847092),(1735,9371909858729145581654),(1736,38387674687635794682052644),(1737,1053942376752324662),(1739,128658296529007),(1740,14056887389317002215432),(1743,423329044983701853010595678956002234908676),(1744,9298167937126104236156),(1745,240188780588227525095098417177),(1746,9224435015573008916643),(1747,8539149487198449816577431746772996),(1748,7261394823392441142172082740789252),(1750,139654017630367),(1751,9224435015574619766959),(1752,106663500767381),(1753,1058470720022175893),(1754,15301640241),(1755,13577830519445658599524),(1756,107214598996147),(1757,11438017271274175905848),(1758,9187528013329648631889),(1759,6937163505070396479972924734455863),(1760,59487618320241413441401022964531200087),(1761,120960373203097),(1762,8633886944255905005674),(1763,23386847580522515220575303386558670754279679262869),(1764,13577366648683972329520),(1765,8486470663288422678678),(1766,7010587004609114611861),(1767,1126024165751013559),(1768,176480140050542),(1769,1135030259721838665),(1771,126456051843135),(1772,137454121533602),(1773,1126024165750775971),(1774,1387235144369602662),(1777,1053968768856571964),(1778,1148557009912447166),(1779,1441251948396789814),(1780,6715186864861521289238),(1781,1135037413527888044),(1783,5152351081589192621469306923368650),(1784,1013428127685771464),(1785,14094348400292474568798),(1787,1040444774828761246),(1788,1053942376886517823),(1789,9224421501476128989362),(1790,14094366414690984050782),(1791,4685927911614461583385),(1793,14094366441085101662302),(1794,15827743316089871458377),(1797,11438017263577594773576),(1798,75566571647587285131042989),(1799,9372081032905025290358),(1800,14020579437296499900508),(1801,886435798775245876924085239894),(1802,17047142463),(1806,1414199006632255530),(1807,71637525831346041698820274),(1808,8560320698774741172424),(1809,7261667193775690864698633392783458),(1811,175926021652497),(1812,1585320401323098129),(1813,1076489519061786775),(1814,117659824472115),(1815,9298122853295772704854),(1816,1878061524934500426),(1817,1724948483184304198),(1818,15532730515048565719065),(1819,14130777965446639796249),(1820,968380583385440407),(1821,124825944586065824656441366),(1822,9224430489982008205461),(1823,9445881521099196784815),(1824,99140403674553777119756305),(1825,8707894651363544907947),(1827,76171551079744411880890524),(1829,1053968768856727658),(1830,1035953270701187124),(1831,170430141227033),(1832,1630361895893246026),(1834,1053965468308422689),(1835,6288126397753543026389018359554098),(1836,11438035294468778672234),(1837,108202919607636519910301769),(1838,4612181473767006634025),(1839,1116991667460038697),(1841,9335183032362221117589),(1842,619045283945966816031891972277),(1843,72242025625634307268993187),(1844,37783212003037601944272976),(1845,76776050874032125279772853),(1846,8671014675666288681116),(1850,1144039657127600228),(1854,1053925883004100632),(1855,1724948482781257753),(1856,68726255165481),(1857,13577830557928699822132),(1858,1053967669210751028),(1859,8634103164870935298134),(1860,4686004479957905514537),(1861,127008827957397),(1862,93701122785843212617842710),(1863,1139539913173786787),(1865,9445746397715199361175),(1866,1153058409375260853),(1867,563003285574180889),(1868,100065759191064),(1869,9408965504507206820022),(1870,1121522214786998425),(1872,1544804497686716471),(1873,15436677225),(1874,96722330611334247577804872),(1875,1139539913912131748),(1876,175925887434769),(1877,176478394687529),(1879,106389051190798419734634521),(1880,911154397869851682936736235524),(1881,1121500773102297127),(1882,68916667744236112423141464),(1883,130872861485750617435963433),(1885,33249445004529573921423392),(1886,1396255537898111102),(1887,123157516910655),(1888,4612122918172334825497),(1889,1616852746614145065),(1890,138554371817629),(1892,12654903335411560087584),(1894,130307430187173),(1895,125357010616485),(1896,3023159),(1897,1053967669344968758),(1898,767590530918259750261352038422),(1899,12080062519),(1900,1657385143193346089),(1901,13577839526644846215269),(1902,70730425489604324071612510),(1903,871580518082397317853055008856),(1906,1396241241025077348),(1907,8560298169780951105672),(1908,1396254435164782695),(1910,4685864838679824318502),(1911,9335110968168361959573),(1912,1135037413930541228),(1913,128649974612012),(1914,1139539913106489500),(1915,1121523316177674393),(1916,873801693950935188),(1918,8486470657789522018373),(1919,1044961022799544493),(1921,14094366441079263117374),(1922,9372081023009688846360),(1923,46527645339058588313168018255405850632),(1924,574474002144125909323960713382),(1928,76776087758509767660585022),(1929,1657385143260471337),(1932,1044962122311262374),(1933,1044962122311262411),(1934,4685936896273862246438),(1935,1026920782679015475),(1936,115461049858347559952572488),(1937,1144045712696787135),(1938,9335174024613210955929),(1941,1144042963514286180),(1942,1053952272491208776),(1945,1121523865665396945),(1946,1044962122311016623),(1948,1044962122311393487),(1949,572008833413980182),(1950,11806943082868896137272),(1952,75263897380730225351139464),(1953,1121523314298626201),(1955,75566534736084739202343082),(1956,9298212983020935741549),(1957,574474002033391397288128561310),(1958,1135032464785186902),(1959,139104127590621),(1962,1058473471150538953),(1963,123159396491422),(1964,1896084169512755236),(1966,13208364209366677110839),(1967,111229809043778964923424808),(1968,1126025815018365091),(1969,12080840761),(1970,569521637007448636211825229976),(1973,1026904284635865121),(1974,563009333223677993),(1975,628928551690143348919909408850),(1976,1441261844135739452),(1977,202863922307113),(1978,13577938613533431136360),(1980,626473226302449032197855346844),(1981,1062977070777606307),(1982,1042376646128207530002818924548),(1984,59486806922339536241802651587056541766),(1985,1058471819668267181),(1986,114857251076344197847416884),(1989,1040457421494452397),(1990,7261726629408744745081686582952006),(1991,11806943151044657184828),(1992,138545780793384),(1993,4827785482884357980795315523412126),(1994,1121526064957112521),(1996,13135135748153364873312),(1998,3948058148667421794345),(1999,55011733026050784476413992),(2000,900803494867959841),(2001,125356540198975),(2002,128655075131455),(2003,69823878820460729025839252),(2004,4058720595963330240553),(2005,14020660529581274218588),(2006,111229661807600196060495969),(2007,1126024165751013557),(2008,1661881592974745625),(2009,98967590592677),(2010,9445881521098727342255),(2011,9335097462319832539309),(2012,1126026915805282482),(2013,1657384041869549609),(2015,9482775003194067247254),(2016,14020345250115876651062),(2017,9298190460624416841884),(2020,77379554481079565424173208),(2021,1144052860529213664),(2022,4686004479958643965993),(2023,77682819084248041789997209),(2024,9224430498228949393557),(2025,75263897412273015063224473),(2026,1121527164602982471),(2027,762641190346931586011935211573),(2028,574474002033391393989190787235),(2029,69521647243957678541258824),(2030,1481740908763996233),(2031,123156108083351),(2032,1044962122311327951),(2033,8486470657790595989656),(2034,626466576583166270543221932184),(2035,8486502191234996043973),(2036,8486470657790662926487),(2037,93091014622876103306788884),(2038,170982581911662),(2039,569517405213664151447910146197),(2040,14094708706404605558839),(2041,1445773686409199671),(2042,118211594526868),(2043,571993285255309899204398399638),(2044,208915598770268),(2045,963875334557728919),(2047,1042376948396587456903413833753),(2048,572010484828921881),(2049,1135030265761734742),(2050,574474002144125909323960713255),(2051,75566645439072129009680583),(2052,75264155630643657657573528),(2053,103371569976950531444891703),(2054,1135030266232406189),(2055,76171514123194871542128776),(2056,572013783363952665),(2057,9298190460624013852820),(2062,75264192600718288650420386),(2064,1153061708313223390),(2065,1657384043681734697),(2066,1053967670552928328),(2067,12986944727638283460633),(2068,208915598712929),(2069,70126220951341723637317798),(2070,8560298179126799941768),(2071,9187519003381011652744),(2072,76473302905787505150853301),(2073,96722477969070070983802921),(2075,75263528355776758612803736),(2076,1153061709118300342),(2077,1148531167496429742),(2078,1153061708313223358),(2079,1035953270835454006),(2080,77380587633867229000147170),(2082,1153060609606820028),(2083,11437801045707048001543),(2084,140202699579566),(2085,8412616125851945640116),(2086,1130524466239414444),(2087,170982581657662),(2088,9187518990735017173159),(2089,125359358812256),(2090,125354526973976),(2091,76170591740935946390741078),(2092,11438017253679976726615),(2094,14430134434),(2095,1144042958414012440),(2096,76775423666717570974990502),(2097,1135024762365378655),(2098,1076489519061647518),(2099,1603406818918072325),(2100,1144039664710877279),(2101,1589831148849725488),(2102,1135037413527748773),(2103,123709152469149),(2104,8744788138960470057125),(2105,9261278955879062438047),(2107,70126220951347771219787974),(2108,1724939137671036969),(2109,8560329679583434801315),(2110,8117414156583860101268),(2111,1121523313023557785),(2112,1585320401322975257),(2114,75264155698220193398816904),(2115,9298194966421657608264),(2116,17047347391),(2117,75566645434563580304875690),(2118,75566645434563580237725866),(2119,874055793956443257322806255641),(2120,1062978718837366954),(2124,9335178538108912935132),(2125,1139547610023387289),(2126,4706091025559919639710134727680025),(2127,75566571647587285198217386),(2128,9224435015575022641332),(2129,1630367393921196077),(2130,13020602547),(2131,9372081033455251226825),(2132,139652339056723),(2133,9335110974768318030050),(2134,61151749478257106167769610336835739686),(2135,70730646958636093122871392),(2136,1139547610426384585),(2137,4686004472807791337497),(2138,68010268698595699748765855),(2139,314465182945350337740755320857),(2140,139644352782376),(2142,1387234041636519960),(2143,1035945574119956532),(2144,106394770294016794883489884),(2145,1441235447803453464),(2146,1441235450152337461),(2148,12080062489),(2149,228706941837353),(2153,579424853798675886681163726889),(2155,1040449724778733747),(2156,9408979025202566193367),(2161,1071984270166909123),(2162,8486470657790663123097),(2163,554662125110989806095536652424),(2164,1008923976489754678),(2165,123710025162926),(2167,1121523314298642585),(2168,631424684338820618780883214517),(2170,75264229494189942858244277),(2171,1035952721214496918),(2172,76775977082551131100840062),(2173,6641512483506176835608),(2176,75264118741668456721490103),(2177,123153825914920),(2178,963870384339017791),(2180,1026945524442923205),(2181,123709488226505),(2182,4543792128910630484619933699440776),(2184,1917034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a43fe84ff0ffd 0x28244b845d7894e 0x240c0404643889a 0x8bc32184ab0b8e) (w 0x208c71f8c8b0676 0x190e4c385d30aee 0x43141dc8e050cd1 0x1f943ec87b71672)) (q (w 0x19a2325c4a30fe2 0x431407c83a319fa 0x194e1a587e70f1e 0x1e9c3f489ed0f21) (w 0x17ec42a865309fe 0x175c321864b178a 0x9941e8801907ea 0x174c2bb8e3f2092))) (q (q (w 0x48427e8de5130e 0xbbc09085d31472 0x174c2bb903887eb 0x15dc411898707d6) (w 0x6427e85d78ba6 0x17ee09082ef07ea 0x190e212856b1549 0x3467ab807d01a1)) (q (w 0x1f0c3d8835d0c85 0x1e743ec87d5204a 0x25a437946438fba 0x1e8c6da8245119e) (w 0x29043a388328c97 0x419c5468b1b0542 0x191c422895d116a 0xa86325855d14ee)))) (q (q (q (w 0x1e843fa88750fe1 0x1cc429c83568c97 0x73c12087ff0eaa 0x196434e8b1b14ee) (w 0x199433188c70c8a 0xa1429182a08cb7 0x123432582450cb6 0x9944c383d10032)) (q (w 0x2f0c0ba84fd1bca 0x4842bb85d31672 0xdd403b84d31452 0x86411a898d1f26) (w 0x2ce41af83cb0ae6 0x128c1fa882318b2 0x17ec2e9857707ca 0x13f41778de5130e))) (q (q (w 0x11d47d742a18242 0x3f921c9c2cd0726 0xdfc1c98a0520ba 0x128c1fa82a10727) (w 0x41242e98577094e 0x13f417789870bf6 0xe4c3d842a18242 0x1f743ce87d910ea)) (q (w 0x129c2fd90490542 0x261c2e985770946 0xfd409084fd05de 0xbbe4ae8fba8543) (w 0xa8459384ff2221 0xe4e1ea8edc8543 0x36444ae82511d61 0x1d643a087cd0e1a))))) (q (q (q (q (w 0xfcc0d587790e6a 0x371223ac1230aba 0xe4c19b8ab10aba 0x128c795801b07e6) (w 0xa846cb84a70b52 0x1e4442187cc8727 0x1c2c11988bf0c9e 0xf6450e893d1562)) (q (w 0x40c2b987e90432 0x129c1c987f50bb2 0x4842d484a31e56 0x4861508d970f4e) (w 0x1fa408185171db9 0x15942d585630f9a 0x128c79584a70242 0x140415085a91b2e))) (q (q (w 0x10a465f41218542 0x11d40d98a9b123a 0x8cc3d387cd1562 0x13f42ba82190462) (w 0x2ea455683d50a02 0xa862d48d970242 0x1c442f98ccd0f4d 0x3b7a1c9c7411bf2)) (q (w 0x3b741d48a9b211e 0x417c5568d971e5a 0x11d628087a70b52 0x48c463862d02b5) (w 0x1bbc5cf840482b7 0x12740ad86650d52 0xe9455890851e56 0x11d481787e911ce)))) (q (q (q (w 0x1e9c01b81ab0456 0x1de439a875908ca 0xe4c0f68e5507aa 0x16a455682a120be) (w 0x4842808d971752 0x176c090856e82b7 0xa862d4815b07e6 0x92a1c9c0231f4d)) (q (w 0x4743d38bfb006a 0xae422e8f2d053e 0x22c42148ac70a8a 0x356c26385210a3e) (w 0x365c09084fd104a 0x14040ad880f04a6 0x3bcc1348c6e8497 0x92c38185f3077e))) (q (q (w 0x417c0ad880f1562 0x14042ba82190b52 0x10d4011424b8242 0x93c77944758866) (w 0x283c33188b3077e 0x8bc6fc87a70356 0x8640ad880f0496 0x92e09085010aea)) (q (w 0x2dcc290c27d1219 0x1e9c09e84a1006a 0x8bc4b28f2d0f9a 0x2a6c558842912fe) (w 0x13f429d85590ab6 0x16a482f815b101e 0xa843fa85750432 0x148e0908d970a02)))))) (q (q (q (q (q (w 0x12844a684730b09 0x25fc03f8f2d098e 0x16a482f815b101e 0x37e4291824b0432) (w 0x8bc3e685650f4e 0x365c15087f50aea 0xa2a150c5010242 0x17cc48681ff016a)) (q (w 0x1bf438188c70c9e 0x35347958585093a 0x13f4242813d0542 0x16a482f815b101e) (w 0x37e4291824b0432 0x6ac11787cd0aca 0x365c28085750f4e 0x24b45f640b58242))) (q (q (w 0x10d47958023093a 0x10842a884290866 0x203c2d487a7016a 0x92c6cb850102b6) (w 0x293438140b58a46 0x2ac4291824b1c22 0x56c40785a9016a 0x2d628087a70a02)) (q (w 0x4f43e68df91591 0x3bdc4b28a271562 0x365c2d484fd0852 0x203c3bc87350eb2) (w 0x2d4090850102b6 0x48447a8ab08497 0x92c54d42a18b52 0xa843e68e810aca)))) (q (q (q (w 0x2d42ba82310f4e 0x484280815b101e 0x41cc83d8c8a816b 0x223a0adc36f0046) (w 0xdc817424b9cfe 0x11ce04680748543 0x14942e883d10805 0x3e4143828d04ca)) (q (w 0x1ab42f984fd04a6 0x258c11387010e06 0x29cc4fb42878f76 0xef442a452392c6) (w 0x151609085748a4b 0x14941178f6d0f95 0x13fc05a84510032 0x3b045e245ab8996))) (q (q (w 0x14943c785450b56 0x2d4228801910aa 0x326a2a2c4ff0f4a 0x2f1410c87cb0ab6) (w 0x151447a85750462 0x132c09087a50356 0x1e9a2a2c80709fe 0x6429288551d82)) (q (w 0x13fc3c880b508a2 0x2f144738de28a4b 0x13fc09082490a4a 0x15d41188e4a8a4b) (w 0x151427f81210a4a 0x14960908aa289ff 0x2d422884ff0baa 0x2d4292881088a3))))) (q (q (q (q (w 0x1ffc56987dc89ff 0x203c4fb90292102 0x19a445986ad09fe 0x1fd422884fd0cc6) (w 0x1e4405a88110032 0x13fc7d28b0089ff 0x1fd411787a70356 0x1e4405a88110032)) (q (w 0xa1c2a588c28a4b 0x1fd427e89f70b1a 0x9944e642878f22 0xa1c4078de509fe) (w 0x13f43c885250f76 0x643fa84510242 0x2e1a143c0b51022 0x2a8c40789f71f4a))) (q (q (w 0x145c11987a70f76 0x4844088019050e 0x1f0a143c451016a 0x99c3cd8fc10c3e) (w 0xa144b4836689ff 0x28bc26581ab07c2 0x145c10c824909fe 0x8cc27e845109da)) (q (w 0xd9e14384cb0032 0x1ed43d0855b0761 0x86426583670f8e 0x8cc2288517050e) (w 0x37dc71c43678032 0xb3c1af83c1013a 0x200c21488b1090a 0x1f7c3df87ab1f3a)))) (q (q (q (w 0x48487183670ff2 0x13b400d8233050e 0xd9e00c84fd08a2 0x19c1d8c5db10e5) (w 0x2d41b387c1062a 0x8cc27e845109da 0xd9e0a38e38862b 0xf861f78c8b0d0e)) (q (w 0x2e842ab859108b9 0xb3c1f080531842 0x201421488b1090a 0x1f843d6835f1f3a) (w 0x2a8c2b78aad0f82 0x13b411983151752 0x13f487180b50a2e 0xc5614384510242))) (q (q (w 0x7c617381f11219 0xea425080350696 0x12143f082b9027a 0x10a456988b10f5a) (w 0x1f847ce87ac87c3 0x14965d482a089ff 0x2ab41f084ff1e55 0xa1c10c87c10f2e)) (q (w 0x114418a85251752 0x2a8c27e8121016a 0xb7c79544ff8242 0x2ab43f083e10d6a) (w 0x13fc1178aa30f2e 0x48427e8ba90a4a 0xa1c10c8451016a 0x102c4c942df862a))))))) (q (q (q (q (q (q (w 0x230c33b894f1d16 0x51c011823487c3 0xf7c0d289931542 0xdbc20c41a58816) (w 0x325408580e90d36 0x221efc2071b62 0xdd408a8f7b1966 0x1c4659807e8013)) (q (w 0x264c64780090146 0x694343820707be 0x22c42428fe11c42 0xd7c1f081030852) (w 0x2d440b8fcb0ade 0x114409084fd21c6 0x3db2004c2df062a 0x367c0fb40a38996))) (q (q (w 0x3a640db81ab0942 0x1d143c387850f02 0x6963c587630e3e 0x19945088ccd0ff1) (w 0x99c0db81f70c9e 0x12842f841f78356 0x364c3e387c3077a 0xf7e0d581f70fa2)) (q (w 0x1e6c12483bd0c65 0xf7c3d5879d0f42 0x23410381a507bf 0x6418a82870432) (w 0x121409e8af705be 0x24228812109fa 0x2a848528234834b 0x1a1c2dd83e7185a)))) (q (q (q (w 0x438c2418485034a 0x2418a845109fa 0x820d2c1210ade 0xdd41938037205e) (w 0x6423f8bbb1326 0xa1e21a842906be 0xd7c4c9910906e9 0x30944d48d8687c3)) (q (w 0x1f421f3cd631a9a 0xf9c08387bf1532 0x1a1c6b185c3001e 0xf8403b8db10046) (w 0x10d414384890592 0x15bc0d285530852 0x114409084fd21c6 0x2400c83150432))) (q (q (w 0x42043c8400985be 0x15d2007c7dd0fea 0xe4a004c1210012 0x6962a984350866) (w 0xa1e22f810b14e9 0x1fbc8548a1b1b45 0x2405a834b01f2 0xb841c342df955a)) (q (w 0x22c478482b9050e 0x20148548a1b0852 0x1e5c19b8ab11f3a 0x13f43e989ad05be) (w 0xd2c40884510242 0x2ab400487ef0746 0x1f843d684a10036 0x4f40f842df816a))))) (q (q (q (q (w 0x423c40241f18572 0x3e450d83fd080a 0x1eb416f8a270f2e 0x2ab43f7834b0746) (w 0x114405a81210fc2 0x7c424242df8012 0x128421488b103e3 0x12840f8848285c3)) (q (w 0x420403b889283e3 0x8fc35680c31522 0x3e41d4834b03ea 0x7d611580350942) (w 0x2c046a682651bc9 0x7d436d86691f76 0x8ac17081f10aa2 0x48427e81ab006a))) (q (q (w 0xc561d4834b08a2 0x34121c9c4cb1209 0xe4c3d58de50412 0x5241c380810a6a) (w 0xf4c24184850572 0x994862420986ba 0x13243cc810d1bca 0x10a402687a30b8e)) (q (w 0x17cc104854b0aa2 0x1a9c35888ab1166 0x1e7c1e984050d52 0x2407c83150f4e) (w 0x13f40908451144e 0x1222026c3a90696 0x15c464582030676 0x37942e9826f01e6)))) (q (q (q (w 0xbbc355410d930e 0x1e541d186e90996 0x1343c887810f12 0x43451380090696) (w 0x13f4090845105be 0x1adc2e38f98809b 0x7c436a854b0aa2 0x8ac01a8fbb05c2)) (q (w 0x7c6513878b0f42 0x1cbc3b985e90fe1 0x80e3d084a10ea6 0xa8c04685350719) (w 0x6e44b985bd0422 0x2043da822f1d2a 0x1a5437f814914e6 0x22c452f84850572))) (q (q (w 0x7c41a382030852 0x1e8426583a706ba 0x1fe43fa87e30f16 0x4345138009009a) (w 0x13f4090845105be 0xedc12a8876809b 0x1a9c459869d0b16 0xd7426583bd0802)) (q (w 0x1f7c1d280f907a6 0x1cac3b787870faa 0x1343eb87dd0e9e 0x48427e8a27021a) (w 0x13616f800908a2 0x7c63f2855d0f65 0x80e4ae8fbb0f3d 0xd2c26586f90dfe)))))) (q (q (q (q (q (w 0x1f543f187ed2006 0x14e41ae82098fd2 0x2416f804d0bae 0xe8c37442e189fa) (w 0x193c356805105df 0x17da18ac6fd0e02 0x20c44c28255077e 0xae402588b10fe2)) (q (w 0x1d4c397877311d6 0xd1c7dd87a08677 0x297c3d0438d8996 0x20c412a883287cf) (w 0x25741c683e70fe2 0x1e2c1d3833b0d2a 0x1cbc3a987f50f8e 0x175c5a783150ee6))) (q (q (w 0xb8427e812108a2 0xcee026800905be 0x22ac4708fd51385 0x2a5437c86a90a6a) (w 0xe8c1e983bd05de 0xb845a783150676 0x2416f804d0bae 0x75218ac4fd08a2)) (q (w 0x1f445708795020e 0xc540eac7f90fbe 0x13400484fd0bae 0x1d218ac2e105be) (w 0x1edc2a8855300f6 0x22c424189e3022e 0x40a404682b90912 0x22cc1c583870a46)))) (q (q (q (w 0x2dd435486a71156 0x1ee1d183d3077a 0x15ac4598d931209 0x2dd403d86a70a6a) (w 0x4841708315077a 0x1ee27e8451009a 0x156c19dc37d0f61 0x12cc0d9833a8717)) (q (w 0x132c2b583d30716 0x13403d87dd0f86 0x1eaa03dcab7062a 0xcee34a895d1f76) (w 0xe2e3e8856b0d19 0x17b428f89c51e91 0xae41c386950676 0x23d41c584291162))) (q (q (w 0x2b846e983a30ad6 0x1fe440787df0fa2 0x1342eb831500f6 0x484228800905be) (w 0x82203dc2e109fa 0x1aaa104c7ed0ab6 0x23d43c490810406 0x132c1a582090f66)) (q (w 0x1f543f187ed2006 0x1342eb807b0fd2 0x13f4090800905be 0xa340c08d8a809b) (w 0x18642f9883305fe 0x1a4434c83bb0686 0x306c4a08da30356 0x1e5408387ab1a22))))) (q (q (q (q (w 0x1fe43df8f4317ae 0x200c3be875d0e72 0x1a3203dc6f50432 0x1f442b5807b038a) (w 0x484228804d1a9a 0x1ee407800915c2 0xacc040810b0d35 0x80e63a81819a1e)) (q (w 0x484228804d00f6 0x13f4101407b89fa 0x82602684510242 0x3d0c3cb83a51edd) (w 0x132424e8aa50f82 0x286c79587ad084a 0x204455687d3135a 0x1340048451016a))) (q (q (w 0x2403d85d70412 0x3caa03dc35d09fa 0x8bc55884f310ea 0x43bc01b88110dea) (w 0x2d4228804d0f5a 0x21d4401420980f6 0x33543d587bf09e6 0x203c08686f5045e)) (q (w 0x13f403d8209021a 0x1ee02684510242 0xb0c0a48d151bb1 0x43627e8483090a) (w 0x154c10b847f2059 0x8246218b848413 0xdc00485d1021a 0x13427e812121de)))) (q (q (q (w 0x29c485e410d88a2 0x1adc32285f31f32 0x22bc6c386fd0e06 0xbc12488b90302) (w 0x318434082c30292 0x4342a58483090a 0x484877807b0afe 0xbe228804d09fa)) (q (w 0x9c464590511975 0x1144090802f04de 0x13422890a7009a 0x1e12017c07b0afe) (w 0x17cc0288a711422 0x92437e87030c9e 0x43603d81ab116e 0x1f1c3f885591935))) (q (q (w 0x353401789dd0356 0x484228804d0406 0x82603d857f09fa 0x15643c689410f91) (w 0x80c10483bd021a 0x114409084fd13ba 0x436017807b009a 0x1f243ff856b0965)) (q (w 0x82645788351e3e 0x260c5f883491875 0x1bf437f86b712ba 0x1eec1de849d0b0a) (w 0x82474087690e92 0x80c7a18d4d115e 0x24228812109fa 0xbc03d857f009a)))))))) (q (q (q (q (q (q (q (w 0x132c64d4209821a 0x1fd43e3855b18ae 0x4347a182090f6a 0x13422881ab005e) (w 0x6cc259402f80f6 0x1e047a187990ab6 0xf4c265856b1282 0x80c3d1410d877a)) (q (w 0x100435388b32052 0x43bc3c083a501f2 0xf4c1de810d0f36 0x13f401787a70f42) (w 0x1ec02684510242 0x132c7b6879e805f 0xbc3f183bd0fd2 0x8bc37a407b8012))) (q (q (w 0x1ec3e290ef20ae 0x1f8c02684510afe 0x1fb2026c02f0012 0xbc3f7804d1546) (w 0xbe00480b50242 0x640908ba9102d 0x3582026c0b5005e 0x6452a407b80ae)) (q (w 0x19a2086c0b5005e 0x7d436d420983ea 0x15d4067873e84e3 0x13ca16fc4a90566) (w 0x176c52c42e1806e 0x15c02983f0862b 0xd2638285308677 0x13f405a90070905)))) (q (q (q (w 0xe2e503851c816b 0x1c443cc85f3146d 0xe3613489591626 0xbcc0f780cd083d) (w 0x153415f837101c2 0xbce1e190990b4e 0x12f42618339060d 0x714653891a860f)) (q (w 0xeee2bc86228673 0x43e21f3c5d914d1 0xa621f8c8050946 0xd7c4ad839d01e2) (w 0x3c464a8ff48533 0x3e411580c087fb 0x11460638b46883f 0x401223fc08703c9))) (q (q (w 0x2ac61844898852 0x13fe7ac86fc8967 0x2e9a28ec32305f1 0xe9435488ab1872) (w 0x6e464990a48a3f 0x18c431a82ec8a47 0x129c1af84ac8a4b 0x15c64d6823c8a8b)) (q (w 0x2da27fc4ff2051 0x10ac254831509ca 0x16362548ba8862b 0x1bb422d909f0985) (w 0x16ae2158ea709ca 0x1bb415882a9060d 0x17566f784ba8553 0xac61a882b105fd))))) (q (q (q (q (w 0x10ac22e82a908b5 0xb24480905c8553 0x44142d84351895a 0x10e418344ad8b5e) (w 0x1f41ba45d7801a 0x25644278bfa8bd3 0x17ee31381288bef 0xdcc1ba82910041)) (q (w 0x187e2bc876c8523 0x188e22d8eff09f1 0x8c02482c10a39 0x2b441ba89b1006e) (w 0x79228ec0811a2e 0x27a4011462786de 0xa9c60b83748c5b 0x192e1eb87708c67))) (q (q (w 0x196e4c988bb0ee1 0x1dfc00c8ac50ee5 0x73c11287648cbf 0x198432b865b00ee) (w 0x9a44b182890772 0x17c030877b0cbe 0x22cc126855b036a 0x209c2fd465b8c6a)) (q (w 0x74c11280170bfa 0x2c0a0e9c55b039e 0x29cc56545fb8856 0x24cc11380788cd7) (w 0x179c31f860b0cd6 0x9340e980150bfa 0x6d40bc865b0c6a 0x209418c8e1d0ab6)))) (q (q (q (w 0x22cc4b1865904d2 0x5e62a8844e80f3 0x59412082811d7d 0x1dc1bc82b5060e) (w 0x27dc21583b90152 0x315c0e741d38b12 0x271c4fb857b03a6 0x20942c48019098e)) (q (w 0x9342ad81b514aa 0x1e432c86351166 0x44c4b3824083a7 0x42c230422782ca) (w 0xc1c00182b5041e 0x15ec68a82272122 0x85a001c0810856 0x12413280e71fbe))) (q (q (w 0x594089816d0482 0x211c03b82b5060e 0xc10c8231039e 0x373c61680811612) (w 0x271c4fb857b0856 0x97c32c8635036a 0x345441284c7038a 0xee400c857f0152)) (q (w 0x93403c8a550b12 0xe0e988b30ab6 0x1fc2073c07914a9 0x22cc41284d7158a) (w 0x39e07380190006 0x1cda0e7c06d06ed 0x1fb20e9c0e70cb6 0x2e043a843079392)))))) (q (q (q (q (q (w 0xcd437889128633 0x155c82e829705a2 0x122c2408212852f 0x128c3bd43358862) (w 0xe64715839c889f 0x162621882cd0916 0xa0a2fec2a706e9 0xae417386850be6)) (q (w 0x90c13280ef066a 0x23c433c822f10da 0x17402f80630372 0x21c3b1433580c2) (w 0x17c342861b0186 0x30a305c07700ba 0x13f43b1852d0c0a 0x110415c848b06fa))) (q (q (w 0x1dc3058b4305ce 0x18402e805f00c6 0x1dbc08e83350862 0x13f45ea877c8187) (w 0xb9c15c848b0c3e 0x10c4030805d00c6 0x7cc14146058ede 0x1a1430d85f30182)) (q (w 0x8cc2b687630c0a 0x17402f80c303ce 0x47419a876b00c2 0x7ce24684a70ede) (w 0x18402f82670505 0xa0e12186850be6 0x76c141892d1685 0x1dac12181f30aaa)))) (q (q (q (w 0x129c3b7811d066a 0x13f44a241f3891a 0xae4245805914aa 0x18c5a182e70882) (w 0x1663b7843100ba 0x192a141c5d90791 0x174c5188a550b12 0x1df414187730c3e)) (q (w 0x17b445986ab0702 0x155485280590cfa 0x7a202cc4a7091a 0x7cc02c811d0186) (w 0x2a7c08e83350ed6 0x1234030805d02c2 0xec01e844f05c6 0x1663bd84a70ede))) (q (q (w 0xae424584fd1639 0x231c11f86d505ce 0x17403180590c6e 0x129c3b7848d0862) (w 0x16b452a40598ef6 0x17641458b1d1462 0x18402f861f0ba6 0x1df426b85328187)) (q (w 0x1ab433386d50186 0x58431b88b5118e 0x1740318059027a 0x113c171848d00c2) (w 0x1663bd803b007a 0x30e3b485251635 0x113c171848d00b2 0x30a02cc03b007a))))) (q (q (q (q (w 0xf422782e3091a 0x17641dd41f38076 0xcd619b8762847f 0x110611f87730752) (w 0xe8c3b1900f0ee1 0x1daa2d6c7730752 0x90c135860591e2 0x2a7c2c3828b023a)) (q (w 0x1b7446388b30be6 0x295429986d50da6 0x156426b85ad0032 0x1640f984410efa) (w 0x1dec253876f0036 0x1234030805f00c6 0xec01e844f05c6 0x14cc62d86d280b3))) (q (q (w 0x1234030806309ae 0xf422782e30ab2 0x1620f9c77d0076 0x8ac19a4441844a) (w 0x129c00d84410ed2 0x315c3b4433580b2 0x176411f8f631472 0x1640f9877b066a)) (q (w 0x127421e80c280b3 0x100c57c8e268187 0x174c52a83d504d2 0x18c2d285a10772) (w 0x99c30241f380be 0x2a7c145811d066b 0x1b5436e88c70be6 0x18c0f984c70a66)))) (q (q (q (w 0x2c720f9c06100be 0x231c4ae8161110e 0x18402e86650cce 0x7ca220c0590862) (w 0x1dcc2208ea90486 0x12742bc80c3047e 0x1643bd80d30ef6 0x7ce21890aa8187)) (q (w 0x2ecc18d8bc31609 0x3edc272845b0af2 0x1640f9431b9d4e 0x198a061c0c30eea) (w 0x894146877b01ce 0x1da4030805f04a6 0x18c2227c0c30efa 0x196c369460583a6))) (q (q (w 0x11041248ea88c17 0x1dba220c0c30efa 0x1274250877512fe 0x113c02c80d30882) (w 0x80c28383148883 0x12843ba876f0c7f 0x4272325c059093a 0x16b419b8763077a)) (q (w 0x1dcc31f876f0036 0x30c3be844f00b2 0x257c36940598882 0x16417184d70a66) (w 0x18c01d84410c96 0x30c3be8061007a 0x90c75440598ef6 0x123455787748187))))))) (q (q (q (q (q (q (w 0x14bc58e84c70992 0x3bcc086806100c6 0xcd2220c03b007a 0x1b742f98e270186) (w 0x1dec02c84410456 0x110219ac0870ec6 0x90c754866712ba 0xcd40f381e90432)) (q (w 0x2c0a19ac0590ef6 0xf426384d50852 0x8945c98ea8889f 0x14ba26ac55b04a6) (w 0x184031810d0c16 0xf4779844f00b2 0x16419a87690076 0x155c2c8856e889f))) (q (q (w 0x182e251842906be 0x1dc45d58aa30efd 0x10a4251845d0c16 0x1adc32b89a50eea) (w 0x3bcc22086d50da2 0xcd43b4803b007a 0x1dec227877d00b2 0x174c126877c866b)) (q (w 0x195c7eb8b810efe 0x1b5436887690c8a 0x8641bc852f03c2 0x1dec0868a330dea) (w 0x2b1c77f84c7133e 0x16403080630566 0x1dc425283350852 0x604243424d8592)))) (q (q (q (w 0x93612684a50852 0x18c46386d50a61 0x34c54f444f80c2 0x434250844f0c17) (w 0x9343b7877b0946 0x93619a811d00b2 0x1dfc3b983d51381 0x15cc03085d30bb2)) (q (w 0x2fc4222877d0a6a 0x132429686d50d6e 0x864069848d021a 0xcd408e806100c6) (w 0x3bcc12682e3084a 0x34e01d803d00b2 0x1b5408684c90a59 0x1840318a9f118e))) (q (q (w 0x113e01d803d1de6 0xcd408e80d3093a 0xec01e824d05c6 0xdf2069c77b00b2) (w 0x6e43bd82190dea 0x93606982250ed2 0x1dac12682230ec5 0x34c11287690372)) (q (w 0x1df42519040849b 0x131c26484cb0eea 0x1dcc1668364866b 0x17cc7278ccd0ee2) (w 0x429436a86dd0c9e 0x6e43b582670ec6 0x148c3b7436581a6 0xd94296848d0942))))) (q (q (q (q (w 0x184031810d066a 0xec01e80591de6 0xcd6069854f0aa6 0x1dea296c2a706e1) (w 0xd942974335866a 0x18c3bd810d0996 0xf402c8ef300c2 0x159485943658076)) (q (w 0x174c2ec877f0ee6 0xd943be877b00c2 0x6e43b58763066a 0x41fc3bd433581a6) (w 0xcd606981b9066a 0x3aa209cc10f0271 0x110436e85f3048a 0x16419a8769049a))) (q (q (w 0x174c1d6424d8ef6 0x3bcc26584d486cb 0xcd43b4803b007a 0x15943b5444180b2) (w 0xab41ea8d1519b6 0x17641dc877f0ee6 0x1df41d68f7906ca 0x116402380430882)) (q (w 0x43c2518a75026a 0x4344ab824d0eea 0xf4779805f00c6 0x34c2a785530076) (w 0x1643bd83350ed2 0x19ec34789c880b3 0x4d608e815c81a7 0x18402e821d000d)))) (q (q (q (w 0xec01e805914fa 0x21944948532800f 0x184031812309ae 0xf402c8a7d092e) (w 0x1814305421d8076 0xf402c8a7d092e 0x8743ba84a90076 0x131c555810c849b)) (q (w 0x18403185330a62 0x8641298ea8866b 0xcd436e85f306a6 0x29f424b824d023a) (w 0x12a401d803d00b2 0x390210ec21d0eea 0xe32126cb431dfa 0x1dfc12985610a06))) (q (q (w 0x9341d487730032 0x156c0e287630452 0x125c10e867f0ede 0xec01e805914fa) (w 0x24dc4d88b5c86cb 0xd7c8728a79078e 0x1dac1b2821d0036 0x29f424b88c7000e)) (q (w 0xd9601d803d00b2 0x643bf85030691 0x1dca1c6c06100c6 0x1dc41c6881d0746) (w 0x87433f876f06ca 0xf402c8a7d092e 0x140c32f421d8076 0x87436a86fd0a62)))))) (q (q (q (q (q (w 0x29f424b806100c6 0x87601d803d00b2 0x1d8c10f8fd30ed5 0x17441328ccd0516) (w 0x1dcc1de840307a2 0x140c3bf80190af6 0x1b5429884fd021a 0x17c03186650d52)) (q (w 0x16453e849700c2 0x8743b4803b007a 0x1dbc00d85ac86cb 0x1dd42158f94875b) (w 0x135626384d70883 0xa2c3ba821906a5 0x1b7445985f32052 0xeb426a85330da6))) (q (q (w 0x100c1e885d104ca 0x18402f8063080e 0x15ec3b983bd0afe 0xcd408e8a9e8807) (w 0x125c1a984a90432 0xec01e805914fa 0x118219ac365118e 0xb9c14f8467026a)) (q (w 0xcd43b783ad1686 0x14cc3ba84c70856 0x1aac459895d2052 0x13f408684030d4e) (w 0x15fc030805d00c6 0xf402c8a7d092e 0x231c10e87690076 0x4d63b983650cfe)))) (q (q (q (w 0x8bc0b0813f0ed5 0x125c030805d0432 0xec01e805914fa 0x39a219ac21d0ed2) (w 0xb8c26b8559026a 0x29f424b806306a6 0xcd401d803d00b2 0x1dcc1de8365118e)) (q (w 0x257409a85308807 0x100c1d68e290d56 0x15fc0308063077a 0xf402c8a7d092e) (w 0x1dcc10e87690076 0x1ab41d688e8826b 0x2c743ba86db06a6 0x4d43bf85030176))) (q (q (w 0x125c2bf80630ee6 0xec01e805914fa 0x231c19a821d0ed2 0x3acc0b0413586ca) (w 0x994135822b0ed6 0x195c1e385b10ec6 0x2c743ba86d106a6 0x1dfc2b085030176)) (q (w 0x231c19a81350032 0x125c030805d06ca 0xec01e805914fa 0x29f209ac21d0ed2) (w 0x58601d803d071a 0x5843b983ad1295 0x125c2bf805f0ede 0xec01e805914fa))))) (q (q (q (q (w 0x4d43b8821d0ed2 0x135c220877882c3 0xf4c37384c70996 0x18402f8063077a) (w 0x25fc3ba43358ee6 0xcd400c877f0176 0x1da409a877102c2 0x16453e8497043a)) (q (w 0xd2209ac03b007a 0x140c24b806100c6 0x16401d803d14fa 0xbca0b0c0190efe) (w 0x48c22782830c52 0xf41718a7d092e 0x8645d480590076 0x16340b087710ae6))) (q (q (w 0x58609a877d0bb2 0x23047798e1502f5 0xb8c0b08769047e 0xec00c858d0efe) (w 0x58609a877d007a 0x1da210ecc330cf1 0x4f43b5821d14b6 0x158421188691246)) (q (w 0x1b4432b86d5122a 0x29f42818497163a 0x87601d803d00b2 0x1dd418a83d51649) (w 0x2c743688657043a 0x125c2d485610a06 0xec01e805914fa 0x2c6a0b0c1610ee6)))) (q (q (q (w 0x28e43b188bf2192 0xb8c21189230ed6 0x1b54463891514b2 0x16453e8497163a) (w 0x1dfc2e9803b007a 0x87609a877d02c2 0x6d4091855d19ad 0xb8c3b482430432)) (q (w 0x296430f8a8b0ae6 0x15dc030803d0076 0x3794132810d0ba6 0x5843bf821d09fa) (w 0x288a0b0c1350efa 0x9345a38685011a 0xea44f687711fc6 0x125c02e805f0ec6))) (q (q (w 0xec01e805914fa 0x29ea10ec1610ede 0x1c202876b07a2 0x1a142f686390d56) (w 0x1dfa02fc05f00c6 0x1dac2b98b0b0ba6 0x1cfc1ce892f018e 0x2d0c173829f0572)) (q (w 0x174031835f00be 0x29f409a877d092e 0x1dbc01d803d00b2 0x3f74720405d82c2) (w 0x29f424b805d0ee2 0x1dbc01d803d00b2 0x3b47ab405d82c2 0x17e1af8a7b126e))))))))) (q (q (q (q (q (q (q (q (w 0x1c317882f132d 0xe8c3b8805f0ed6 0x16453e849700ba 0x6c3b7803b007a) (w 0x872003c3f302c2 0x1da400387630452 0x22477a810c800f 0x19a44c985310186)) (q (w 0x183c0fa83b90db6 0x27b4115877106be 0x18c00385ff0ec6 0x4d43be849700c2) (w 0xec01e805914fa 0x1e1f981610ede 0x3f245bf80a7168d 0x1dc41e38ad102c6))) (q (q (w 0x125c03080630692 0x1dfc28183c302c2 0xec01e8a7d0032 0x1c3b985d900b2) (w 0x1e3bd81350efa 0xad415680111df1 0x40aa01dc25906ee 0x10d42f4403d8aa2)) (q (w 0x1e003876480b3 0x313202ed0491a35 0x1d0a030c6b10be6 0x417461e406398da) (w 0xbdc34d810b0666 0x10a416488c3090e 0xe8c51a40c3894a 0xf641c840ed8e9e)))) (q (q (q (w 0x643af813586ba 0x1a5c09a41618ea6 0x295428184710d8a 0xa4013802b0032) (w 0x4d63ad848d0ace 0x1a3c23785431629 0xe8c076867b10ce 0x12a43a781350ea6)) (q (w 0x12342b380290056 0xf4c1c840ed8eb6 0x1b1434b802706ba 0x159c07687550896) (w 0x5840158029091a 0x1b1434b875b004e 0x159c07687550896 0x3b60158029091a))) (q (q (w 0x1d7c50d876717b5 0x9c01585d90ba6 0x15bc1ae856706f6 0x1d4a076c75b01da) (w 0xf641e98a550032 0x12ec1de8cf8826b 0x58600c857b0ea6 0x58410ec5030ebd)) (q (w 0x109c27e8759000a 0x11bc23887550842 0x1a5434e86c30896 0x1d7409a83910d22) (w 0x9c015875b01da 0xd742b384650052 0x3b424b874681db 0x1d141b1874a81db))))) (q (q (q (q (w 0x16c4115821f04ca 0x1b0c31c870d121a 0x140c24b84710d8e 0xa4012802b02c3) (w 0x8fe3a380ed0ea2 0x1d4474e801b01b1 0x1d2a06cc01901da 0x20bc4738c1f195e)) (q (w 0x1d3c31784a910ce 0x1d14115860f121a 0x643a9849701b2 0x94013823f0ebe) (w 0x1d3a11fc7470052 0x1d4c3a283530c1e 0x1d2c00c80d9045e 0x8fc2b085690ebe))) (q (q (w 0xef43a940d98e8e 0x15840b0423f8032 0xac06c823f0ebe 0x3b43a88029004a) (w 0x251c4ac40d98e8e 0x1d7c28184970ac2 0xac06c875d0ba6 0x243206cc7470052)) (q (w 0x894238816190a2 0x940158503092e 0x3643a487470052 0x36644b1424d8ac2) (w 0x1d4c1de8497044a 0x1d7c2e980190eba 0x1d1c06c8749049a 0x1d1a06cc029004a)))) (q (q (q (w 0x1bf435b84d706b2 0x1d4c2e9875d2052 0x93606c87550032 0x38487885511c8d) (w 0x1d24478822f1ace 0x243a5857b049a 0x112c236856909fa 0x13fc37e811d122a)) (q (w 0x1d743a9848f2052 0xa401585d30032 0x108c076875108ca 0x21a2004c0d90eaa) (w 0x1d54014850314de 0x243af856101b2 0x24343a340098eb6 0xa401285730432))) (q (q (w 0x1b1c31c875b0012 0x1d6c004857281b3 0xa0e06c8c1e849b 0x172c2e48d4b2091) (w 0x11c427e821d0af6 0x1d643aa800501b2 0xa0c21084270846 0x2423280290056)) (q (w 0x228407687510eb6 0x24c206cc75b0012 0x48c58f863106be 0x93410c822f0e92) (w 0x14f43aa87470926 0x3642b4874b0a82 0x48e3ad80ed0ea2 0xb9414f81270add)))))) (q (q (q (q (q (w 0x8bc20f86170bda 0xea401280270056 0x643a98a390e8a 0x1d1c24c85610ebe) (w 0x1d3c06c85690e96 0x3b43a8812314b2 0x1d6c2b9875b0012 0x22643ab40098012)) (q (w 0x10343a740d98012 0x194445a890d0942 0x9c2b2826b03fe 0x8cc10c8029004a) (w 0x3643a380090eae 0x1d7c00c81f681db 0x8cc3a2874701da 0x36410c8029004e))) (q (q (w 0x193c5e341238afe 0xa401389630dfa 0x8fc3a581230e92 0x258c2f58c00824f) (w 0x411c32688b30c6a 0x1d24093875f0aca 0x1d2c06c82190246 0x49e79d87488247)) (q (w 0x174c3af80ed07aa 0x2ea43a9874b004e 0x1d5c25181230eba 0x1d5c251856f0012) (w 0x21cc3ab40ed8012 0x297c30b41238012 0x9401383a9083e 0x128c21483510e9e)))) (q (q (q (w 0x1d5c28b87450e8e 0x1d620fbc0ed0012 0x13f42408b970996 0x34542508485042e) (w 0x41dc3ae8cef1542 0x1d4c2ec8b2f1716 0x1d1c3a4812303ee 0xd44117874f06be)) (q (w 0x10a425180d901da 0x18ba06cc0090eae 0x24342b2826b1c76 0x23d447389db0e96) (w 0x940138e810e92 0x3b606c87550052 0x3b43a484a70191 0x1d743a3849d1d02))) (q (q (w 0x1d5c00c85d90ebe 0x3b606c87550012 0x13f43a784ed0e89 0x243448488cf0456) (w 0x1bf437f88c712ba 0xa401281ab120a 0x3b43a980090eae 0x12743ae84d70ab2)) (q (w 0x48e3a380d90eaa 0x3643aa8c150e8d 0x1d7c076875307aa 0x24320fbc1230ba6) (w 0x1d1c10f8c07109e 0x7dc3a285170e96 0x1d5c01480250936 0x1d4c06c87550012))))) (q (q (q (q (w 0x48c2e9875f01da 0x3d0c093874a83ef 0x243ab80270a2e 0x1d7c076875307aa) (w 0x7dc3a781230ba6 0x1d2c66a902e824f 0x49c20687491e76 0x7dc3a784a70aea)) (q (w 0x243ab802707aa 0x174c3af80ed0ea6 0x149458f40ed8246 0x3643aa8747093e) (w 0x1d2c10d8a330e9e 0x1d2400487570a2e 0x18da091c0ed06fe 0x40c486875303ea))) (q (q (w 0x127c014802506be 0x28cc3a780d90eaa 0x8ac004875701da 0x36609187450e8e) (w 0x28d4076c4a10e8d 0xe8c1c486950bda 0x643a9835d026a 0x3643a880270056)) (q (w 0x1284486412385b6 0xa401287470456 0xac1c78695116a 0x48c3af8563004e) (w 0x1d441ec80d90ea2 0x49e091875f01b2 0x1d240fbc09b06f9 0x385444041ff9d02)))) (q (q (q (w 0x3643a880272136 0x48c3af81270e8a 0xb6c0ff8754843b 0x1d1400487570e8e) (w 0x7fe10e875d024e 0x1d2c486827d1839 0x3bdc51382190e92 0x9c0ff84a31132)) (q (w 0x1d7c2b18029004a 0x128406c87510246 0x1d5c09387450e8e 0xb2c51a41278012) (w 0x1284093875307ae 0xb6c013802b0e8e 0x1d44091875f0ac6 0x158c49e412781b2))) (q (q (w 0x48c3af80d90ea2 0x48c3af83d90cae 0x1d2a091c0d90ea2 0x87c08e87491afa) (w 0x18bc486815d044a 0x3b43a381ab0246 0x9409383a70e8a 0x3b606c87510052)) (q (w 0x258c3aa83b91fad 0x42c43ae8e8104a6 0x1d1c32086f7094e 0x243ab86f50432) (w 0x107a091c0ed0e9e 0x1d240918753074a 0x289c3a388e70e8a 0x3643a88025004e))))))) (q (q (q (q (q (q (w 0x1d5c076874f094e 0x3cea091c6110012 0x49e3a8802707b2 0x24344bf849d0ea9) (w 0x1d247a189dd0e8e 0x9400c875f024e 0x3b43a780d90052 0x1d2c31780090eae)) (q (w 0xe9406041278246 0x9401380f90442 0x174c562875c804b 0x3041d5875e8183) (w 0x7f4327870b1466 0x3d0c3a481b30436 0x49c3a980250e8a 0x9c091874b0ad6))) (q (q (w 0x1d4400487570052 0x1bdc076874f01b2 0x13f418c40258c22 0x195c25380d90406) (w 0x1d3c00c875f004a 0x306004875701da 0x1d24473890f0e95 0x3043aa87471d02)) (q (w 0x1d742b186f50432 0x9c00c8ba90ebe 0x129c06c87510052 0x243ab80ed0e9e) (w 0x1d2a014c025105e 0xe942b58745144e 0xd7409a83890722 0x3643a880270056)))) (q (q (q (w 0x1d5c076874f094e 0x1d4c012868f0012 0x1b5448440098052 0x4cc3138460804b) (w 0x26004875a804f 0x42942aa80870bf9 0x1c00486028053 0x3064e590648057)) (q (w 0x195c417893d1d79 0x3b66a0820e81b3 0x83a091cc8f2099 0x200a093c2131ff6) (w 0x126472d413589a2 0x7fe800878682bb 0x2ee3d280bb0f45 0x24aa0c5c18b17b1))) (q (q (w 0x1c4d14213800e 0x88600385e6843b 0x12e00380090095 0x8fe0048007103d) (w 0x2126c0090bc5 0x2439140018012 0x1c004883284fb 0x1c0048abc8507)) (q (w 0xb2e0038c388593 0xb9600480071459 0xb9e004800716a1 0x1822179c0071b51) (w 0x1c6d342f78012 0x240038ae2862b 0xcd600485f88633 0xd4600480070c39))))) (q (q (q (q (w 0x17821acc0071ef9 0x2454343638012 0x246324365800e 0xe360038c0c8713) (w 0xe3e00380091d61 0xeb6004800715f5 0x100e003800910ed 0x50e00480070285)) (q (w 0xd5a220c0070a3d 0x1e72003c0070012 0x1e7c3d287812022 0x1e8c58587b68013) (w 0x23c44043578ffa 0x113e26e82828897 0x1e220ffc1ff0fa9 0x41643f34467a102))) (q (q (w 0xaa600282a888db 0x2a0a238c0130055 0x1fc2240c503112a 0x9ac0e04493a002) (w 0xe6a0e0c08f0fae 0x6645dc439b9c72 0x235224dcc8b10de 0x8c24d80ef01e6)) (q (w 0x22b40e5449b8a96 0x1ea472f87ce893f 0xaf4126867489a3 0x13564ec8584857b) (w 0xea276c0c706e9 0x298227fccbd0112 0x9a45ee451f821a 0x202424a880f12de)))) (q (q (q (w 0xc3c15245258fbe 0x13fc22c8376854b 0x282412c837089ff 0x150e58282b50a83) (w 0xa322d6c4390985 0x3c416b45cb85ce 0x178e070825c8bc3 0x227c504808909fd)) (q (w 0x179e1598ae889ff 0x339c1bc8c270101 0x11615a8047008a 0x96444f825b09fd) (w 0x15ec5d9846084b7 0x332c04044ff8856 0x4c422f45eb8aa2 0x32122fcc5510102))) (q (q (w 0xacc2fc837509c2 0x17f6312822089c3 0x5760ae868315bd 0x1f7a137c26f2075) (w 0x12343d584a109c2 0x323c31f899e8c07 0x2e02302c429016e 0x10f428383f1149e)) (q (w 0x10a42a287ed0f7e 0xbfa1f8c20309fa 0x3b141928c27019e 0x18141bc83f10c46) (w 0xacc05b8f8b14ea 0x10a424684a10fbe 0xfc644c87ab0c06 0x204a301c37b03a9)))))) (q (q (q (q (q (w 0x1eaa1f8cd1107e2 0xfc61f88809092e 0x123427084970f31 0x33c1bc46098ab6) (w 0x42147c580370c0a 0x138430487b90c17 0x12342ba855b0566 0x1e6425087b08c13)) (q (w 0x17e40f083748c2f 0x1234751869b0c2e 0x1fca30ec48d0aea 0x12843d046258932) (w 0x184203462f8fae 0x1e6c07c83a9077a 0x101e250834b0f02 0xd547b684cb0fb9))) (q (q (w 0x1f0c3ea83bd06be 0x18bc2038b4f0f3a 0x239c11990a50bb6 0x18741568ea30c2e) (w 0xfc42ad85390c12 0x101e24685750ade 0x3fcc3278e4f0fa9 0x1f0c0d58a110cca)) (q (w 0x3e7a304c7870f3a 0x41bc4c783d9074e 0x1e0421485391cda 0x7a45dc80228c63) (w 0x35b40c68187027a 0x9ac318851f09f2 0x41c430484a10f36 0x239c11990a500fe)))) (q (q (q (w 0x185c15a82ad0852 0x156c29d861d1d46 0x12342ba821907e2 0x1826203801914aa) (w 0xbfc30ec0cf006d 0x1c344ae852f0686 0x13f43028b8106f2 0x80c7c584c70f66)) (q (w 0x6ac3dc8ac70186 0xacc2708799092e 0x101c00c8a550c12 0xfc42ad848d0aea) (w 0x324403d8ba08187 0x117415681311486 0x1f9a03dc42908b6 0x1f5a203c7d50932))) (q (q (w 0x12843ea44998c4a 0x189615d89528c13 0xf3a061c0c3143d 0xb3451f46319b06) (w 0xd7c0a4803c8c7f 0x1234473464b8102 0x1fc232dcd751ac6 0x14644e8465f9282)) (q (w 0x15643e4853b100a 0x275432f45199e9a 0x1464335c0190cbf 0x125c3fe840d1e9a) (w 0x226c119878d0d72 0x1f246ba8d630f46 0xfc406185590cb6 0x415424987c88187))))) (q (q (q (q (w 0x15d447388050466 0x12345d487e51546 0x414c800879a87e3 0x12743cf465b893a) (w 0x19bc32d90548cdf 0x15d44738a550466 0xfc42468ba91546 0x196e24e872887e3)) (q (w 0x196c3f890330f45 0x1034134903f1fe6 0x1ae4473821914aa 0x15bc2ba88f50ba6) (w 0x27842468ba907e2 0x12743cc43f18186 0x20d46d1466f8aba 0x1e3233ac7f101f2))) (q (q (w 0x1fc429a86778496 0x295433787b71752 0xeaa340c48d1546 0xd7c04c4683949e) (w 0x2cc38a86830fca 0x15d43fe8a550d02 0x1ae43d184971546 0x2ea433787f10f6e)) (q (w 0x30c24683f11002 0xb7e16f84f287e3 0x17cc14282510805 0x4343ee85b10e22) (w 0x14d416f81d70e56 0x15d410c8ba907e2 0x12345518a5504d6 0x1f520ebc0c30356)))) (q (q (q (w 0x1e72128c2151e4a 0xfc412882df03ae 0x75e061848d1752 0x94683089ef0d0d) (w 0x35b479d813d011a 0x7cc7f0810d2206 0x1284751879f0852 0x14ec13581d705b6)) (q (w 0x29542ba821907e2 0x30c2468ba91546 0x128416f87c283af 0x1234513879b0f8a) (w 0x185c792817c8943 0x2a8c52a8a270a76 0x75c250417d891a 0xfc40be848d1752))) (q (q (w 0x337c040417d8186 0x75e1bc83751786 0x128615984f3019e 0x1c344ae891d0835) (w 0x3c240868dfd027a 0x18bc21481f307ae 0x5f41bd84a11d46 0x15d4551821914aa)) (q (w 0xfc429d8535144e 0x5f6061848d1752 0x1dc4ac8245093d 0x164c22e8373023a) (w 0x29541568dcf0b22 0x14d4551856f070a 0x3d8c11a864b0852 0x4345d4803709e6)))))))) (q (q (q (q (w 0x2b9c861449f83e6 0x1c442f9866f84d2 0x185c24f85748d03 0x5f401b84f31d46) (w 0x30c2468ba907e2 0x127e835840482fb 0xfac6458d7f0b99 0x1f1c0478ed487d7)) (q (w 0x39aa346c78b0fc6 0x96c2a185790aee 0x30c246817d04b2 0x3a9a061ca1f07e2) (w 0x428c201417d9766 0x256438483f18c02 0x96412d85428d27 0xab40408fae8a87))) (q (q (w 0x1a5e22e845b0262 0x227c5e1810f039d 0x73e22d8eff08be 0x1a52351c64b1b9d) (w 0x3d8453a46b592ba 0x192a362c4290a86 0x2ea451386c505c2 0x3c9411a42e18a86)) (q (w 0xd840858a4306a6 0x73a362c4290102 0xb8436285571b72 0x3bfc22f8bc315a2) (w 0x73e50f85430852 0x287c170c2350ae9 0xacc15686a30a86 0x358222fc429039e)))) (q (q (w 0x324406890e700aa 0xdbc2cb8f7b00e2 0x10a45d483cd1786 0xacc00d856f055a) (w 0x1c46e18f7880e3 0xad450f855708be 0x73c15982ad0d46 0x35b46f340718852)) (q (w 0x12b43888e150be6 0x16ac52a8219021a 0xf45518575027a 0xab4351807106be) (w 0x10a42a181cf0566 0x1c650f853b0a6a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3350532),(1,1878137949180108853),(2,1121526615115612389),(3,3858377410531431392995996953540867659235942404),(4,8486466154188015394856),(5,945863686975029400),(7,106394106211230141339484252),(8,139101912670389),(9,188421),(12,17114800353),(13,1638537),(14,7748515315451224580245),(15,9445872501803502174373),(16,1026932878649893058),(17,106664775925909),(18,1891572323883745321),(19,584376917884796159568075202733),(20,110513066762393),(21,4),(22,68915708509054978382643348),(23,136904902967407),(24,100067236470951),(25,999917328266616994),(27,1245321),(28,1035941177416278210),(29,9335083941072569925780),(30,8560329699377060315302),(32,224855228514308),(34,8449622216635170848920),(36,13691617436),(37,389),(38,136904902148207),(39,76776087826061566940479612),(40,11437990232082212454487),(44,8523418194631101792409),(45,15906611389),(46,9408879927317388181657),(47,9187487473233669857416),(48,1589839394448531481),(49,623997346445266223230250221767),(50,76472970634684755638198420),(51,75264081893224552181694617),(52,9187491976834438299801),(53,123159329751240),(54,106663500816533),(55,106664641708181),(56,9335178528762728587381),(57,9187546031027096690869),(58,7748506307153129291924),(60,229256698241077),(61,584377824763664342274167718069),(62,106663500783765),(63,8707908163813708144821),(64,1728674),(69,209465354149929),(72,152837887819799),(73,1071985919501590726),(74,314474553264303625318252920892),(75,873798943896707223),(76,9187518998432873783449),(77,1121523313090666649),(80,76776087740487677670260860),(81,563008783467864105),(82,968380584794800279),(84,15369732291),(85,963859941059395735),(86,9224389968030520770711),(87,963870386419859607),(88,963870386755453079),(90,5071218966387665412332807552753775),(91,1062977070778040521),(92,12987070831177568550944),(93,1035953267144630312),(94,5152301546756406251438560088834070),(95,141572087769837562967040231451475568656392),(96,72241988732144509844242590),(97,7852597323),(98,1144050656874512500),(100,9187505493131885346997),(105,1481754102299549766),(107,64684320570944889677881480),(108,15238154645645493715038),(110,9261094286850239217816),(114,115461405778073),(115,229264885522485),(118,77076621887753926919635107),(125,70730646913600094701338680),(127,37782879934619927488045097),(129,1121521666642075848),(130,123156108132508),(131,1135030261601239073),(132,123156108116120),(134,16712024175),(136,75567051231399206819635348),(144,136904903041135),(145,1130527215018483884),(147,64684320575458385446854808),(148,1315106069726691365),(149,1315106070263595045),(154,76170813164916323321233512),(155,130307430064290),(156,125356406628517),(157,100067236438178),(160,3763586174641670250533),(161,106389051186290969735798788),(166,37222724812863853345955485342841323592),(167,126455515504802),(168,1035927981933977652),(169,131405465510039),(171,13577299093588237688869),(172,13135203304895010471941),(173,22929894136529865015166425064040334380617929359509),(174,149741523498488979853632658754136342601753),(176,13245230650073781944328),(177,77380439947315851405361310),(180,4685936896273862246441),(181,108504892618946119511457833),(184,1135033564297347158),(187,4058752127208773836841),(188,128108474425492),(189,572015983326642217),(190,626473226450050009684435026122),(192,1044962122512539815),(193,15302221989),(197,8744675526429528965293),(200,75868803102470049757429923),(201,8707723493685574607012),(202,9187519006127575957656),(205,1044962122311000235),(209,9187519003928686919797),(210,1040456873483370677),(211,13577299093040092520489),(212,1657385143193370669),(214,70126147155355480429764788),(215,123159329734856),(216,178125917454405),(222,8539463960239671172232563825197129),(224,67707225168058652677300249),(225,1126029112546607284),(227,1139548161390157976),(228,76776087740470084141809782),(229,11363464596172608667668),(230,287231711006801504983753048089),(233,27985420341),(234,5111721881942731663948710186508370),(235,139103590449300),(242,1031439775738273940),(247,9445746396615687766168),(248,1026938374865199190),(249,1139539913912148197),(250,15828252224495756320793),(251,1121523314231517337),(255,64684910731629113526255671),(256,8412661165696912736404),(257,1071984270167023817),(260,11843755504574493171737),(262,71939609631215274062962839),(265,319492),(266,126458199351382),(270,188420),(272,217708402933764),(275,777481962011231151309237747762),(278,846777347407757465),(284,2373309351018334143123960312963097),(285,37782326334113491792052260),(286,1144037462734979188),(287,392),(293,572022030372085785),(294,3219460),(295,208915598835757),(296,42207735524492335489011516053308883094),(299,208915598319661),(300,139103590654133),(301,139104127590581),(303,16912982196),(304,210015244632158),(311,140201558532279),(312,13614642935650610126873),(314,17047216310),(315,14429970591),(317,127244054655354699497513001),(318,53331750125572),(319,9371981917426386010164),(320,1711436585662947388),(321,5100634116),(323,8560320698773868544167),(328,619041052447253662610488795284),(330,963883583579685063),(331,5071191731404532763042662936101026),(332,68916704736829846500851864),(333,9224430507024169975970),(336,9187519003381011652760),(337,208915598835820),(338,178127595200581),(340,619045283945975824331933556916),(344,8560320698224716882056),(347,1035945575865450695),(350,47283832414212),(351,139103322128532),(354,77077839584549566758051999),(356,93091568097255908631191556),(357,581636),(360,963883583378350274),(361,1035945575462789314),(362,1035945575865442498),(363,819753549076562071),(364,11438125331822414331959),(366,4685864848026142957593),(367,75264081888720952621432985),(368,1121523862779363480),(369,125351037075500),(370,8376907545761727842981900853067780),(371,5100675076),(373,76169706144059535141863476),(374,169331569106985),(375,106394770293990402913132617),(377,886400735277397600362803068932),(379,762601591790596534689587200004),(387,103372455699904091619262534),(388,1630372891277959242),(394,1042376646386529518625174773764),(395,9372081025208712347772),(396,111225234170184441417768964),(397,9335110974768183787701),(408,633893310308976780557361021077),(410,14500582035602069192708),(411,1121519464665522312),(412,9298194941127991148597),(413,139652943757487),(418,12986944728738331992137),(420,4685968447861680635952),(422,1513262256791060552),(423,1153058407697604789),(424,6442721304),(425,136904567234744),(426,1148547113099608242),(427,8486529193586004361271),(428,127243242935572208252297220),(433,56077777690628),(434,342302711490060292),(435,69823399056491076132216983),(446,1121506270593327257),(447,140754199945369),(448,25502392421),(449,17181909049),(450,77682819007702244307648708),(452,106389051217826615440801796),(453,628945781761215354425767657635),(454,213312571482116),(455,13577258555141861482500),(457,1711436585663029345),(458,8228238766452373651607),(461,8191322758108666937497),(469,1720444883154165815),(470,13577258555144009228292),(472,9372081033455251267808),(477,9445872513349985247413),(480,347129391166529698208226113267443824771208),(483,1121520016703422617),(484,1153060608600187068),(494,75263934274227718887751860),(495,5111746643765831920537998775754774),(496,1026945524040269972),(497,140202833862830),(499,1139547610694852833),(500,139653010940118),(501,77380661420836925560438942),(502,1126025815018348707),(504,15385111539110489186308),(506,9187532519125547991151),(507,2535573579909677812471926071099424),(510,67405547489335905501773975),(513,58828905611268),(515,8486466154184860942377),(516,7932991763387843281045),(518,9187518998432269639832),(523,1035897741673013301),(525,13577704458238644985910),(526,1031425481885646996),(527,84628386437713650757320712),(544,13023865240132715225092),(547,13134568226422339960868),(548,4280108551392136175657),(549,4685869359322351722521),(550,8597214187470238179509),(551,68726791962628),(552,69521167628621112438628501),(554,14020426314909169320008),(563,106393368017151390911217737),(566,11438017271274176446566),(568,23),(569,7748506307153129275415),(570,127008828203157),(571,9224421502573828522151),(573,1062975421309018276),(575,1031439775738273945),(576,314472437090631401416275075097),(580,70126220964852521781067815),(584,886435798775308944917094318186),(585,68917036431391018933739545),(588,8486511190181134729257),(589,621515118657461635403404976277),(591,272379453219004992514030960672),(592,626472923960291132353923154073),(598,14094276342698436640878),(601,564565342603648250461996384407),(604,55010736973939394388344885),(607,1071986469458493610),(608,68010268698597895953383573),(616,136351657132089),(617,1053967669345550390),(618,14020579463684779049052),(624,127558718398645),(625,1121499673590669460),(630,945863686303719575),(632,9445872513899338408124),(633,9187509996180817215624),(634,1585335794821308441),(635,572013784303591462),(639,9408902456311916609732),(642,314469112581547967632357605446),(644,71032952232065437472768158),(645,178677753675851),(650,139654017663206),(651,1121523315238166681),(652,5152356030023991863562421141839897),(654,7933005282984496300194),(655,15704514671),(656,11474343218997664989192),(657,1044962120633327795),(658,76170960747893709538844796),(662,120960373563587),(672,139103590449333),(673,139105000005813),(674,1121523315976626377),(675,572017631721873430),(676,15790944407383320444981),(687,1837536825540640820),(696,9371954913420942671988),(708,8671010164369006289062),(710,1139547610292166857),(711,1144014372990345268),(718,1139541013490868413),(725,9335178530412063137972),(726,9224435015573008892067),(730,127243796382938664297709638),(735,129665559195832892588261428),(738,1144052859253260399),(739,75567051244919903118352565),(741,11806258513734900383748),(746,628949106528620769134520156362),(747,9224435015573143109795),(750,77380587633866129220051124),(751,1049464622494138549),(752,1004402784475480215),(753,103915929829525),(754,1144052856032034879),(755,76473782521133970147057844),(756,945863686907773081),(757,1062975420302393525),(758,3481929),(759,15680799872945920483376),(760,32644834489262065592959001),(761,3547457),(762,4686036009554618859612),(763,38387748699801965688029209),(764,1044961021792911541),(765,9187541527427536429220),(766,161083554103300),(767,1121519465940820121),(768,3416427),(769,623989487025247445970150154322),(770,75264192600718290194079916),(771,13758865588),(772,963880278467199017),(773,5050894465311410052457843182215348),(774,3186967),(775,3800466178930456731673),(777,26598581893041405328302085),(778,3449113),(779,109963243233332),(780,3416421),(781,3547417),(782,12416360585),(783,140754468823221),(785,76170960756909156876255428),(786,289709102242696326714522787865),(787,8449604196738566389941),(788,15906562237),(789,12618104424505583263766),(790,9224430482284956893333),(791,123158724943968),(792,76170591772474339868688548),(793,7748537841697577730200),(794,3416373),(796,3547433),(797,35062575290381102175633449),(798,1139539913710731452),(799,1040457422434025667),(801,579424855053383286056549154888),(802,3449141),(804,3547445),(805,1044962121304572087),(807,3449143),(809,4665484093119643058313315809214517),(810,3547447),(811,3383679),(812,3416379),(813,15435898981),(814,5111697096845005181868756937007177),(815,68917036422383819678998553),(821,631424684080093253411075973145),(822,3383643),(823,1441235452165890101),(824,7220805245384278297737947089797161),(826,4624944051451401797078783785099289),(827,68914380100254301235716149),(828,1121500773102297254),(831,3449161),(832,1724962228690231349),(833,4685909891718528278569),(835,14899929238),(836,3219787),(838,6288101638953864456743798164078688),(839,3383639),(841,38387748731347508474241028),(843,9224435013925553848501),(845,1044962122512498852),(846,3416411),(847,15385116046008047517746),(849,75566424055620296810971319),(854,3514721),(855,15532689998597723930674),(858,3023191),(859,3449189),(860,15302459497),(862,272378244514564326115212976169),(864,1616862093134118974),(865,3481959),(868,9445872513897794724034),(869,70619943367098308641162776524290859016),(871,3481963),(875,3023201),(876,4686004478308906418217),(879,1787997229639565364),(880,1612358492500041798),(881,1819522427031158836),(885,56628875812905),(887,11806353089326538367001),(888,9224444022773874507949),(890,136904701452472),(892,1711436585663029340),(893,8412544059460740726932),(899,9187397382548686577800),(905,1044961022799651021),(907,38386641791579700427374617),(908,6973698021711395790996),(944,4612208489314235375641),(1036,125908175839380),(1037,968389381894627481),(1041,9445881522749269983391),(1044,1720444884563640375),(1045,210015244632119),(1046,139104127639708),(1047,3383607),(1050,1026943874704900191),(1053,75566645434563579096678556),(1054,71335072983970160288563362),(1055,1126029114962755762),(1056,93695551328666912121307177),(1057,11437553330685112410137),(1061,1126025815018324131),(1062,1040435979809480854),(1065,272378244514564303023790956580),(1067,1040457421897146534),(1068,3383659),(1070,1630363545429123114),(1071,11475018866699480522814),(1072,720662262310944904),(1073,6752323574330410852500),(1075,3383655),(1078,1121496924677259414),(1080,14430027926),(1081,140754200355045),(1084,118211594076231),(1086,139104932864184),(1087,3137889),(1090,1414164371411976234),(1094,1030031100196445177233518551090),(1095,210015244697697),(1099,11437512784544570728486),(1100,136904701681848),(1103,139104127590556),(1106,8486511163794332237926),(1108,4353895527687913906217),(1109,3449175),(1112,1121527164602982598),(1113,3416445),(1115,208915598835804),(1116,1121500773102297238),(1117,210015244443710),(1119,140754199961781),(1120,1139547610023387317),(1122,4686035984810573594649),(1123,3449129),(1124,1153061708111864023),(1125,70730646976650492236333156),(1126,572013784035156041),(1128,13577299093589848760393),(1129,9445854472559705653253),(1130,138003609215126),(1131,210015244501047),(1132,175925551865888),(1133,12986944728738331959321),(1134,108203214782563847118823494),(1135,1711493214806974556),(1137,3121461),(1138,1333122118308929541),(1139,136904768413877),(1140,12987079853770187407440),(1142,1139539913710649522),(1143,208915598770273),(1144,1121499673590669476),(1145,828746454143139873),(1146,136904768397465),(1147,1396180759429439510),(1148,93701048998870220475400230),(1149,628944270603931833339567570996),(1150,1720444883825336407),(1151,13208440772759567261766),(1152,1044962120432017571),(1154,1711436585663037537),(1155,1720444884563615838),(1156,1657385143260479529),(1157,103366625961301253300871193),(1158,10920940896786378440712),(1160,3468384250458863493145),(1162,3449191),(1164,3137847),(1166,4685896363877215911974),(1168,12986944728738600509513),(1169,108202919607636519910039593),(1170,871577495398697195137036648534),(1171,9187518998432739565704),(1172,3023205),(1175,118210789040281),(1177,11363716799950966136868),(1178,13208400240362920927302),(1181,309520072249205632218914324512),(1182,210015244697694),(1183,314474553264303626417764794428),(1185,1616852746614145104),(1186,4685968450061844742199),(1188,1589827299820888137),(1191,127008492937417),(1192,1071985917756334243),(1193,289704266022895523335074406425),(1194,314465182982266348834113601561),(1195,495454789661270057),(1196,210015244697710),(1197,14899929286),(1198,3481969),(1201,208915598639157),(1202,9187550532427633672358),(1204,3023169),(1205,9224389965832370176180),(1206,2109625644049796111800783471951894),(1207,9298122893429356421191),(1208,1126024165750923445),(1210,4685999972508376809534),(1211,117659824447540),(1212,37783285708923811433717782),(1214,9445881521098995851488),(1215,1121522216397775029),(1216,13134604257418516668484),(1217,1657384043480219689),(1220,9298285043914112540867),(1221,128658297356387),(1222,8597223194671573516441),(1223,1728598),(1224,9445881521098995720375),(1225,14765711508),(1226,93700015981198792729231398),(1227,170431214968873),(1228,13577366647034436395081),(1229,628941550151812739260000616608),(1231,130307833176236),(1235,130307833233565),(1237,139653413519479),(1238,139652339515511),(1239,1657385143260454953),(1240,14094467229),(1241,125357950304453),(1242,3121521),(1244,37783212003037601944010800),(1245,999917328266600627),(1246,115465624610297608277917799),(1247,1013431975708008608),(1251,1711436585663029308),(1255,1135030265494208708),(1256,11437553330685045260313),(1258,1026943868732211293),(1259,990895282853224601),(1260,128658162294893),(1261,100065759141929),(1262,12215058489),(1263,9224317896142966136995),(1267,4665506394781947418004091978498200),(1268,137454725652658),(1269,1126029113553232035),(1270,3800466176181677662233),(1272,107598678076774687773073476),(1274,1720501513707577438),(1276,13577488244774198181912),(1277,123160269299912),(1279,75566534727077540820066460),(1280,8781708636060866953378),(1281,8560329705974398361779),(1283,8818561578617231671459),(1284,139103590572213),(1286,1914090322020401200),(1289,1044957722989633672),(1290,69219341984065531151794349),(1291,118210587443348),(1292,9224435015573009064111),(1293,139653010866271),(1295,248),(1296,1008923976355536948),(1298,4685995466161379754039),(1299,136904768413849),(1300,1474612),(1301,1135032464785703039),(1303,40),(1305,140754200355017),(1308,140754199961753),(1310,139653010841695),(1311,125907638993091),(1315,1121524415688654920),(1316,175926021627945),(1317,175930383704105),(1319,210564999979049),(1320,572022030170759209),(1321,2231322579063310946033274303692873),(1322,2080894),(1323,3137857),(1324,140754200338633),(1325,69826908037173),(1326,3800466180031243804745),(1327,1052319159613538016908280143897),(1329,563000535117373482),(1330,9187528013321461309521),(1331,11363716797751741530117),(1332,140754468823269),(1333,1053952271081807953),(1334,233104988881006),(1335,197370860978286),(1336,1441205211099373593),(1340,999917328870596761),(1343,38387379751422889841729577),(1344,14429184023),(1348,75264229485196483270402144),(1349,1153060609606901948),(1351,13577299091390624178253),(1352,812120101089506725772176728089),(1353,1058471819668201636),(1355,684594975807438871),(1358,39216871107036401537580343634375811097),(1360,8523364145387386757278),(1361,140204713124072),(1363,909835989534924979),(1364,11544125607),(1369,1035926878865449012),(1370,1053967669210669108),(1371,1835104),(1373,1148557008570163349),(1375,125908847050953),(1376,77681785940469778639691912),(1377,14094456525173350695009),(1382,38388006990260992337059865),(1383,1396185707231764502),(1384,14765711556),(1386,270246217433563177),(1387,855785096552505507),(1390,12986944728738331992096),(1391,812120101089475198925517692953),(1392,1135030265761988703),(1394,37782326334113491792052244),(1397,812120101421584147895967621145),(1398,123159329734855),(1402,3121463),(1403,9187550532427432255689),(1404,2892097),(1410,9335178530961013440693),(1411,38387711806333064151908414),(1412,9408897946663968497839),(1416,2231322579063163345058536637382704),(1417,69826908160053),(1420,9445746396615687733397),(1424,68726389399593),(1426,14094366441079263117406),(1427,1884262),(1428,1490998),(1429,38388006990268140102705250),(1430,9445746396615419691168),(1431,1013428127752708255),(1433,1049464071194730693),(1435,2064508),(1436,77380587633866129220010164),(1438,1245208),(1439,810733705035440277),(1440,1026938371308290143),(1442,76473229096293760589422772),(1443,1035946125218586774),(1444,631420452360492119442897518771),(1447,554657590606130553312495943752),(1449,70126184003808730751205512),(1450,19608344260406572436250161416688418824),(1451,846777897163571353),(1452,1121499673456427161),(1453,130307900350620),(1456,4685968450061844799529),(1457,631425893781167082972886253758),(1458,8560298168681439461512),(1459,89469808711283810716909593),(1460,8264970093125491130504),(1462,175925887426601),(1463,10920940888539839889433),(1464,75566387153118903494156440),(1466,1585320401323089993),(1469,9298212981921558216828),(1471,1153058406019793048),(1472,210015244632151),(1475,563000535117373481),(1476,38387711806330864860323913),(1477,1044962122244219075),(1478,1657385142522028073),(1482,37783211994005110969008176),(1483,4612181473767006314537),(1484,4686036009554618990684),(1485,8486331036855090561174),(1486,9371954894724815183924),(1489,9408807852129016660127),(1490,89464348029144242225225766),(1492,139104932921569),(1494,76473745627645823600361624),(1496,106390158035981836896362576),(1497,9224435015574619766949),(1498,103915862737067),(1502,1067478469435760834),(1503,1035927981933428788),(1504,6288116494233228545185136960225321),(1505,16980353196),(1507,1396146124611698710),(1508,623997346445266223230250188997),(1509,1031425481885638804),(1510,1824041417069395992),(1511,1603340847951945733),(1512,1062975419295498403),(1513,2231322579063310946032724212260889),(1515,136901614280841),(1516,8744675526429528965284),(1517,210015244574807),(1518,4685954937063872184382),(1520,1724912746170351664),(1521,1630363545429123146),(1522,120960373399705),(1523,67704458079893000790212661),(1525,1026945523302072517),(1526,4612154448320549060676),(1527,314470019275912684102467903561),(1530,1035952723227951303),(1531,32342566127356713823182873),(1532,96722699654286716575383608),(1533,1333105624627839001),(1534,1153058409308528824),(1535,89464347903043452390391833),(1537,109411845445267746617811037),(1538,69826773835829),(1539,210015244525623),(1540,4685909874676098023462),(1541,9298194966420449648764),(1543,125355869659301),(1545,9187550532427432140998),(1546,3726679203735130152985),(1547,878300893853974677),(1548,1026941675011375252),(1549,1540284404713578521),(1552,100067572039847),(1553,175930249502761),(1554,563009330807742484),(1555,810737553594581141),(1556,116012302827723),(1557,69955674175121784652768273490076311593),(1558,137454121836722),(1559,1157564759057105085),(1560,8412589097106483200151),(1562,1121522214787014809),(1563,1153061708111470767),(1566,70126220951342273326072006),(1567,70126220951325229083672742),(1568,1076488969238724799),(1571,45943793353852373189853208),(1573,13208400242012121243718),(1574,1441220606745305113),(1576,9445881521098123305111),(1578,1035927981933961268),(1580,12215287859),(1582,4686036009554618974302),(1583,1004412131129745566),(1587,4686036009554014961705),(1588,7268580172176368091228),(1590,13691871431),(1591,1441220604396503085),(1592,9372081023009689075764),(1593,122060220784841),(1594,1071983720276762790),(1595,1053941277240696884),(1596,88521290481813),(1597,9408884439713913954479),(1598,963877533245440151),(1600,9408879931715770310831),(1601,33249445000046867095617609),(1602,1044961022799659209),(1603,77077802691061419875950755),(1604,140203773485214),(1605,13825851550),(1606,103366958043230825345597513),(1607,15101305004),(1608,8560329705973257519266),(1610,819742003801809045),(1611,1715931938416296016),(1612,9335124487216131555484),(1614,138553297707180),(1615,1135045107156164761),(1616,574471886007320150871052058760),(1619,69827377938485),(1620,11437553347177786826774),(1621,68913383899507629964951607),(1622,9187514477239113891999),(1624,1153061709118160991),(1625,8744810648712001241236),(1627,1540287703919812681),(1628,14094456525166236852286),(1632,71939609694274465945895078),(1633,9335002860335821774996),(1634,9445872513896586518699),(1636,11438125304880218693670),(1638,1441205211233591321),(1639,9371972933316875624566),(1640,1153060609606910133),(1641,1612347497383387177),(1642,136901614297225),(1644,1071985918092066983),(1645,314472437348885818448208855072),(1646,9408915964910835785879),(1647,1139536612960870563),(1648,123709152395412),(1649,77380661434361469747388630),(1650,108207494832512914197905463),(1651,1031448023820239004),(1652,1441235452031328280),(1653,631416523351560355849295945879),(1654,75566534664018348803113143),(1656,77077544364569200577241246),(1658,4612208496464551018537),(1661,8781690634858913095846),(1664,1121514516863197320),(1665,14094348423388057296958),(1666,1148557008368713906),(1668,1157548814259339460),(1669,14094467165),(1673,11806735961270729998377),(1674,13020618931),(1676,1148548762635583678),(1678,1040449724778717363),(1679,1153045213423902880),(1680,1031449123667640470),(1681,9187509974187832975508),(1682,136353804632183),(1685,886435798184886985933623975976),(1686,1724931987757932569),(1687,1126026914529951907),(1689,9187302806956109193367),(1690,7261682063567330876760837795414116),(1691,8597182655677521797317),(1692,108203214782565496453390374),(1693,9224444020573777477795),(1694,108207494967681382668992564),(1695,13245325253707664465993),(1697,1130496976099770531),(1698,11806735945875688243254),(1699,1950111969126457369),(1700,616549454598763710637639794791),(1702,138554170441837),(1703,1144052860529148088),(1704,138555109572725),(1706,139653413257335),(1708,16913113277),(1710,139654621479031),(1711,69521167628621113042854050),(1713,138553767395445),(1714,1657393389530570793),(1715,828762948898160788),(1717,4058770141607484645417),(1718,38387453335714659312222246),(1719,886435798775290912920895815776),(1721,9372080995514918551668),(1724,9372081033454781128885),(1725,1135033562149388341),(1726,100617461989529),(1728,108208159068491231755042940),(1729,995395035397914781),(1732,628943061087708303263361646644),(1734,1135033562149847092),(1735,9371909858729145581654),(1737,1053942376752324662),(1744,9298167937126104236156),(1745,240188780588227525095098417177),(1746,9224435015573008916643),(1750,139654017630367),(1751,9224435015574619766959),(1752,106663500767381),(1753,1058470720022175893),(1754,15301640241),(1755,13577830519445658599524),(1756,107214598996147),(1757,11438017271274175905848),(1758,9187528013329648631889),(1759,6937163505070396479972924734455863),(1760,59487618320241413441401022964531200087),(1761,120960373203097),(1762,8633886944255905005674),(1763,23386847580522515220575303386558670754279679262869),(1764,13577366648683972329520),(1765,8486470663288422678678),(1766,7010587004609114611861),(1767,1126024165751013559),(1768,176480140050542),(1769,1135030259721838665),(1771,126456051843135),(1772,137454121533602),(1773,1126024165750775971),(1774,1387235144369602662),(1777,1053968768856571964),(1778,1148557009912447166),(1780,6715186864861521289238),(1781,1135037413527888044),(1784,1013428127685771464),(1785,14094348400292474568798),(1789,9224421501476128989362),(1790,14094366414690984050782),(1791,4685927911614461583385),(1793,14094366441085101662302),(1797,11438017263577594773576),(1798,75566571647587285131042989),(1799,9372081032905025290358),(1801,886435798775245876924085239894),(1802,17047142463),(1807,71637525831346041698820274),(1809,7261667193775690864698633392783458),(1814,117659824472115),(1815,9298122853295772704854),(1816,1878061524934500426),(1817,1724948483184304198),(1818,15532730515048565719065),(1819,14130777965446639796249),(1820,968380583385440407),(1822,9224430489982008205461),(1825,8707894651363544907947),(1827,76171551079744411880890524),(1830,1035953270701187124),(1831,170430141227033),(1832,1630361895893246026),(1835,6288126397753543026389018359554098),(1836,11438035294468778672234),(1837,108202919607636519910301769),(1838,4612181473767006634025),(1841,9335183032362221117589),(1842,619045283945966816031891972277),(1843,72242025625634307268993187),(1845,76776050874032125279772853),(1846,8671014675666288681116),(1850,1144039657127600228),(1854,1053925883004100632),(1856,68726255165481),(1857,13577830557928699822132),(1858,1053967669210751028),(1859,8634103164870935298134),(1860,4686004479957905514537),(1862,93701122785843212617842710),(1863,1139539913173786787),(1865,9445746397715199361175),(1867,563003285574180889),(1868,100065759191064),(1869,9408965504507206820022),(1870,1121522214786998425),(1872,1544804497686716471),(1873,15436677225),(1874,96722330611334247577804872),(1877,176478394687529),(1879,106389051190798419734634521),(1882,68916667744236112423141464),(1883,130872861485750617435963433),(1885,33249445004529573921423392),(1887,123157516910655),(1889,1616852746614145065),(1890,138554371817629),(1892,12654903335411560087584),(1894,130307430187173),(1895,125357010616485),(1896,3023159),(1897,1053967669344968758),(1899,12080062519),(1900,1657385143193346089),(1901,13577839526644846215269),(1902,70730425489604324071612510),(1906,1396241241025077348),(1907,8560298169780951105672),(1908,1396254435164782695),(1910,4685864838679824318502),(1911,9335110968168361959573),(1912,1135037413930541228),(1914,1139539913106489500),(1919,1044961022799544493),(1921,14094366441079263117374),(1922,9372081023009688846360),(1923,46527645339058588313168018255405850632),(1924,574474002144125909323960713382),(1928,76776087758509767660585022),(1929,1657385143260471337),(1932,1044962122311262374),(1933,1044962122311262411),(1934,4685936896273862246438),(1936,115461049858347559952572488),(1937,1144045712696787135),(1945,1121523865665396945),(1946,1044962122311016623),(1948,1044962122311393487),(1949,572008833413980182),(1950,11806943082868896137272),(1952,75263897380730225351139464),(1953,1121523314298626201),(1955,75566534736084739202343082),(1956,9298212983020935741549),(1957,574474002033391397288128561310),(1958,1135032464785186902),(1959,139104127590621),(1962,1058473471150538953),(1966,13208364209366677110839),(1967,111229809043778964923424808),(1968,1126025815018365091),(1969,12080840761),(1970,569521637007448636211825229976),(1973,1026904284635865121),(1974,563009333223677993),(1976,1441261844135739452),(1977,202863922307113),(1978,13577938613533431136360),(1980,626473226302449032197855346844),(1981,1062977070777606307),(1984,59486806922339536241802651587056541766),(1985,1058471819668267181),(1986,114857251076344197847416884),(1989,1040457421494452397),(1990,7261726629408744745081686582952006),(1991,11806943151044657184828),(1992,138545780793384),(1994,1121526064957112521),(1998,3948058148667421794345),(2000,900803494867959841),(2001,125356540198975),(2004,4058720595963330240553),(2005,14020660529581274218588),(2006,111229661807600196060495969),(2007,1126024165751013557),(2008,1661881592974745625),(2009,98967590592677),(2010,9445881521098727342255),(2012,1126026915805282482),(2013,1657384041869549609),(2015,9482775003194067247254),(2017,9298190460624416841884),(2022,4686004479958643965993),(2023,77682819084248041789997209),(2024,9224430498228949393557),(2027,762641190346931586011935211573),(2028,574474002033391393989190787235),(2029,69521647243957678541258824),(2032,1044962122311327951),(2033,8486470657790595989656),(2034,626466576583166270543221932184),(2035,8486502191234996043973),(2036,8486470657790662926487),(2037,93091014622876103306788884),(2038,170982581911662),(2039,569517405213664151447910146197),(2040,14094708706404605558839),(2041,1445773686409199671),(2042,118211594526868),(2043,571993285255309899204398399638),(2044,208915598770268),(2047,1042376948396587456903413833753),(2048,572010484828921881),(2049,1135030265761734742),(2052,75264155630643657657573528),(2053,103371569976950531444891703),(2054,1135030266232406189),(2056,572013783363952665),(2057,9298190460624013852820),(2062,75264192600718288650420386),(2064,1153061708313223390),(2065,1657384043681734697),(2066,1053967670552928328),(2067,12986944727638283460633),(2068,208915598712929),(2071,9187519003381011652744),(2072,76473302905787505150853301),(2075,75263528355776758612803736),(2076,1153061709118300342),(2078,1153061708313223358),(2082,1153060609606820028),(2084,140202699579566),(2085,8412616125851945640116),(2086,1130524466239414444),(2087,170982581657662),(2090,125354526973976),(2091,76170591740935946390741078),(2092,11438017253679976726615),(2094,14430134434),(2096,76775423666717570974990502),(2097,1135024762365378655),(2099,1603406818918072325),(2100,1144039664710877279),(2102,1135037413527748773),(2103,123709152469149),(2107,70126220951347771219787974),(2108,1724939137671036969),(2109,8560329679583434801315),(2110,8117414156583860101268),(2111,1121523313023557785),(2112,1585320401322975257),(2115,9298194966421657608264),(2116,17047347391),(2117,75566645434563580304875690),(2118,75566645434563580237725866),(2124,9335178538108912935132),(2125,1139547610023387289),(2126,4706091025559919639710134727680025),(2128,9224435015575022641332),(2129,1630367393921196077),(2130,13020602547),(2134,61151749478257106167769610336835739686),(2135,70730646958636093122871392),(2136,1139547610426384585),(2137,4686004472807791337497),(2138,68010268698595699748765855),(2139,314465182945350337740755320857),(2140,139644352782376),(2143,1035945574119956532),(2144,106394770294016794883489884),(2145,1441235447803453464),(2146,1441235450152337461),(2149,228706941837353),(2153,579424853798675886681163726889),(2155,1040449724778733747),(2156,9408979025202566193367),(2161,1071984270166909123),(2164,1008923976489754678),(2165,123710025162926),(2167,1121523314298642585),(2168,631424684338820618780883214517),(2170,75264229494189942858244277),(2171,1035952721214496918),(2173,6641512483506176835608),(2176,75264118741668456721490103),(2177,123153825914920),(2181,123709488226505),(2182,4543792128910630484619933699440776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34626982d920c1 0x20b428480fd13ad 0x24f4385864f01a2 0x28f452a85510a6a) (w 0x166410c8ba91546 0x41ec2b78575046a 0x3f676680810aaa 0x121422384fd1b6d)) (q (w 0x330c0f48c0f023a 0x1c3407e86b712ba 0x2ef42cc893d0e16 0x15542a88535098e) (w 0x28f452a83610102 0xa7c2b78ba91546 0x130a07ec36906da 0x1964068824102ca))) (q (q (w 0x41ec38587090c9e 0x2d476784ad1c2a 0x14ec29a82af0022 0xd7c04085550aa2) (w 0x15d410c8aa314aa 0x2d61b485a50486 0x38544ca88970835 0x1c2c386864f12ba)) (q (w 0x44c261810d1bfa 0x3f405a803d027a 0x1c406183010a6a 0x29541af80810aa2) (w 0x8645d48aa3147a 0x3bba05aca1f0aea 0x3a3c14283790486 0x6ac38887bb0be6)))) (q (q (q (w 0x163c3cc85b30db2 0x295404085350aba 0x1edc34187f081fb 0x8d407e87c90f46) (w 0x28f452a835f03e2 0x15d410c8ba91546 0x73e80587c881fb 0x91c27e827d0691)) (q (w 0x4f45b681ab090a 0x210c44b871f0f02 0x17cc0288d4505b3 0x263c38587110c9e) (w 0x3f41198e15127a 0x295451e8219016a 0x30c29a8aa30aea 0x15440388a1f1752))) (q (q (w 0x43a460a87c2816b 0x3f63e487850f36 0x1e2c3d080350a41 0x117e4ee87d7132a) (w 0x134e3e4855d0f5d 0x14263f8855d0f69 0x14241d290c30f05 0xe44046884d04ca)) (q (w 0x1c4445585f3070e 0x295451e85af0e16 0x121415c8aa309fa 0x40240a4890103e2) (w 0x2041af80b5144e 0x2ea429c85350aa2 0x295205ac071143e 0x14d4290caa32166))))) (q (q (q (q (w 0x289c5d485090f1a 0x1a0e2ae8db50f46 0x1e0c3cc81ab0a41 0x2ea428485350d06) (w 0x148650f8071144e 0x1e643d883d51829 0x1482341c7b70f06 0x2d40388a1f0b8e)) (q (w 0x1e2446d87d48a43 0x155c6108f188d8b 0x8c03a46e580ae 0x1b942a984350866) (w 0x80203ac055015e 0x10cc01183730796 0x6ac2f840af886a 0x324414783748403))) (q (q (w 0x155c85285210376 0x1b9e05a8071015e 0x155c37381d90ae9 0x2d450f8071015e) (w 0x14d41c389248dcf 0x1b643f446e98a72 0x111a376c7e50f3e 0x1440e783a51cfa)) (q (w 0x7a408e86e90dda 0x1ab414f83b90b36 0xdcc35b864f1156 0x1c2c38782b906ea) (w 0x10c46fe8ee70046 0x385450d80750866 0x2a8c2ab8d2f14aa 0x1b9c2068a330a46)))) (q (q (q (w 0x2ea40618535006e 0x287c29080b500e2 0x2b3a03aca1f11ea 0x37f4385864f08e6) (w 0x10d4219843100fa 0x295426985350aa6 0x16940c78bc2886b 0x14ac2ae8db4831f)) (q (w 0x2db43d144739d06 0x3a140c7855d0486 0x3cd40cd8473098e 0x193c4ae85f301a2) (w 0x37f4385870d0e22 0x8642698535021a 0x14240f883d70aea 0x4e45518a551752))) (q (q (w 0x336c293828a81a3 0x9d404680f501ee 0x17cc1c884731c2a 0xae41dc88ab12ba) (w 0x1694385870d0e22 0x322c5da84ad090e 0x36bc26184fd1842 0xfa429c85350976)) (q (w 0x155c372830101a2 0x14240f883d7086a 0x15d410c8ba914aa 0x148403a80b51546) (w 0x3d60618a1f00e2 0x3d42cb8dc31059 0xf5c21a855701a2 0x148405a80c303e2)))))) (q (q (q (q (q (w 0x15bc03880750a12 0x2a8c52a85750432 0xe72068ca1f1752 0xdcc5de80c7059a) (w 0x3d604c859715a2 0x31c1ce82cd2095 0x26456883730b4a 0x4546d282508273)) (q (w 0xb3401085e909da 0x10d42ab8fe1187a 0x4e41e58bc307aa 0x2954068809901ea) (w 0x15d4551856f0432 0x142429080b50602 0x287c5d4807100ea 0x1e8c2ae879880e3))) (q (q (w 0x3461878282816b 0x148403a807105c1 0x16bc52a4071943e 0x345411a40758a6a) (w 0x15d47dc863f00ba 0x3d2401240f586be 0x144c07a8f090566 0x259427e80c30602)) (q (w 0x1c46b18a1f0852 0x29541ea80748273 0x13f43858139031f 0x358c50f842912ca) (w 0x182c1a9413980e2 0x63a128cf090566 0x259409c84fd0a0e 0x1c43858d630852)))) (q (q (q (w 0x156c3cc4139943e 0x1c409c818f8f56 0x131427e81568273 0x100c40784e91552) (w 0x47408f845d098e 0x2a44342863902be 0xc0411480350752 0x1ce409e84290186)) (q (w 0xfcc0c087df1ba6 0x99c524415780e2 0x55c3ca8a270fa2 0xa7c0c786d50f7e) (w 0x287c09c8665050e 0x55e0388d630852 0x1ecc1af8dcf1a25 0x10a414382ad16ea))) (q (q (w 0x6042ad87b1077a 0x1aa4332818f02ae 0x4e60388d630272 0x257446884550fbd) (w 0x1c2438684c71166 0x41841ea85af2142 0x30c29a80f514aa 0x13f4180835f190a)) (q (w 0x358c50f842912ca 0x144c2ed40f580e2 0x15bc1f9896501ea 0x1c46b18429143e) (w 0x3b147d9845c81eb 0x66c8098f470086 0x3d408a8c2100de 0xd7c7dc863f1b9e))))) (q (q (q (q (w 0x1c41f98d630852 0x14c7a540f58602 0x22cc477411580ae 0x14d448486d311f2) (w 0x131c6b188b109fa 0x407473385750432 0xb44458813d031e 0x6042148287055a)) (q (w 0x3a6c2ed41579ac6 0x1a8c0ab8f390ade 0x30c0c08287055a 0x193c1f98d630852) (w 0x3d450f80710272 0x10a450f80f504a2 0x3d61f980711ac6 0xab408a86a31841))) (q (q (w 0x4e60c08429050e 0x55e3fc855b0f69 0x321431f86a307b9 0x10a4180835f0aea) (w 0x1c407a81571ac6 0x4f4776415f943e 0x10a429d87af1e12 0x86400c8a551ac6)) (q (w 0x55c0af87b30346 0x60650f807101ea 0x373c78482ad050d 0x358c21481810c96) (w 0x63a0c0c07102be 0x80c26384fd16c2 0x30c3d981811f2a 0x57c52a8d630852)))) (q (q (q (w 0x287c07a81570032 0x13f45b0418180e2 0x10a47ca8203098e 0x66e00c8a551ac6) (w 0x5243e890631239 0x3c2409e81391bb2 0x156c3f6818f0336 0x57c0d182190302)) (q (w 0x3d40ab801914aa 0x30c29d8d630852 0x2dc207ac071143e 0x206209ccd0106be) (w 0x57e2ab90a503b2 0x263c6b68b610f35 0x13f42838a551c2a 0x7a40c684f919b2))) (q (q (w 0x42c09e82b506da 0x1554040803d0bf2 0x15d4473821902be 0x1c406183010a76) (w 0x4e42148697098e 0x287c07a84e10036 0x1e3432f87c8807b 0x3d3429c81d50ab2)) (q (w 0x1e8a0afc35f0273 0x6062ac878d0a32 0x1e543e89063216d 0x6452a81810fbe) (w 0x3d3429d853902be 0xe34223415f86be 0x7f4025829f02aa 0x186c32a82ff083e))))))) (q (q (q (q (q (q (w 0x1a4434c83430c32 0x41c1d28c1b1b46 0x14e429a87f915c2 0x23c39c80c30a76) (w 0x235a0aac7950fa2 0x6452a90631c6e 0x1e543e887ab02aa 0x5567a6853b1006)) (q (w 0x6043c6866b0f91 0x3d340af81550ab2 0x19ac0c0415f86be 0x15643e4878d1e9a) (w 0x260c2c08f8e8337 0x7d41a586db0cd2 0x40c3ec81d58fe2 0x1e343d1819b081a))) (q (q (w 0x10fc5fd42038ab2 0x7d436d86371306 0x3242114c7f91ba6 0x254c21889eb0572) (w 0x40c2f283171e9a 0x200c3ef82290032 0x552128c7ab0fa2 0x80c3ca8251081a)) (q (w 0x8645eb823302be 0x3d401e857511ce 0xf60618a1f00e2 0x6452a906312a9) (w 0x14e47a683a70c06 0x8cc3ca84a30a76 0x129c3ef822f0fa2 0x40c1144071807a)))) (q (q (q (w 0x1eac3ef807106be 0x129c06188030f2a 0x1c601e84a30466 0x1e341af810303a9) (w 0x3d62ac87d90f46 0x57e3f8834b0ce9 0x6452a8b4112a9 0x3d47a683a702be)) (q (w 0x15643c687c90fb2 0x30c29d853900e2 0x8bc01e84a70946 0x57c3f240718466) (w 0x24243d0415f8f92 0x393c328895d11a2 0x3f607e87c683ab 0x80660a83af0401))) (q (q (w 0x57c0ea87e30f3e 0x26ba0afc0c30a72 0x1e743eb8c1b0d6a 0x57e0af87d50fb2) (w 0x1b742f98335047d 0x1e1c3c888d10606 0x57c3c5871f1d32 0x94607e810d0186)) (q (w 0x34742ab4275838e 0x9d41af8fe5015e 0x1c430f8cd1098e 0x8642b6822f0466) (w 0x1c601e84a70946 0x171c2ab8d1d1fc9 0xd2c3c340af86be 0x30c0af85290f16))))) (q (q (q (q (w 0x2f0c818415f81fa 0x57c27e86f10976 0x94449e870d12ba 0xcdc180853513ba) (w 0x4024040415f8036 0x286c0af42518b8e 0xee45ba415f94aa 0x1bb4812837100a2)) (q (w 0x14d424584bb051e 0x132472b4275898e 0x7ac1108bb30dbe 0x2c145e1836f02ea) (w 0x11e455382ab0022 0x7142ab90a504ea 0x57c18884c70afe 0x332409e870f0d5a))) (q (q (w 0x1c2c32781fb0026 0x277452a8a1b127a 0x385407e853b0a6a 0x2bc12883010ba6) (w 0x176419b84a3034a 0x129c00d80710ae6 0xeb43c34221807a 0x263c04780510f1a)) (q (w 0x25740fd80130442 0xc44385870d0c9e 0x3f450d815f127a 0x2bc12889dd1c2a) (w 0x174c2ec833714aa 0x129c00d853b0a6a 0x15cc01e84a3034a 0x66c6d0405180e2)))) (q (q (q (w 0xb743ef40af84a2 0x6042f287950fa2 0x944057801914aa 0xaac14c40af9e9a) (w 0x155c85282cd154e 0x694057835f0b8e 0x129c038805103ee 0x14601e83010946)) (q (w 0x21c23f8bcb0101 0x1460288a1e80e3 0x11c1e58ef502e5 0x57e0118372815f) (w 0x35320b9c1bb1a5d 0x28020c0c4c70b5a 0x26342ab41a58a0e 0xf2c1b941bb86be))) (q (q (w 0x10cc02c807d17d6 0x190a02cc5571a5e 0x3a3c284810d1f52 0x2d46b183b90786) (w 0x1ffa110c08103e2 0xde213ac7bb0aba 0x168c5de818d0bc6 0x1641b082210b3e)) (q (w 0x129c06182350376 0x128c0288d630ada 0x8043c14059807a 0x127a0ddc7b70f62) (w 0xea407c85f1075e 0x1f643c68db50696 0x2d406181bb0aba 0x2e344b48a708377)))))) (q (q (q (q (q (w 0x13242d0878d0486 0x9d40dd84c7204a 0x6ee05a8d63021a 0x5b474785e31831) (w 0x376476786070236 0x6ec2188a8b107e 0x8c423b81c70a12 0x358c2b684a700b2)) (q (w 0x16601e84a300a2 0x181c14880e1182d 0x71c28481bb1516 0x15546b182311a2a) (w 0x20b4706825c8377 0x2e32072ca8b01ca 0x8063ec8b6d12d2 0x15742648f731d05))) (q (q (w 0x88612180b50402 0x3ed40f8827704e5 0x1c1e883d31962 0x419c25b8c0714aa) (w 0x1adc34e86010cae 0x242436a86d30da2 0x14dc11085a1098e 0x134c05a80c30a72)) (q (w 0x8d40728275021a 0x154c2aa84a70376 0xc046b1856d00b2 0x1e028803d0946) (w 0x39400385dd0a11 0x154c2aa81bb046a 0x129c180856d00b2 0x14401e84a31ac6)))) (q (q (q (w 0x2344798782800f 0x17cc5678a4b0516 0x42cc38587110c9e 0x9ac0d58535180e) (w 0x358c2b985d314aa 0x2d400d84d31dae 0x19da02cc1a30a12 0x39629a86830aba)) (q (w 0x6ee3ec855d0f61 0x13ac41680851831 0xbc21884bb0b2e 0x7c41a5834909fa) (w 0x295402c80e50a2e 0x68c2b985090ba6 0x358c0618301000e 0x129c0dd80b50356))) (q (q (w 0x287c028803d0946 0x14e429b8a52800f 0x146023900c807b 0x166216809721ed) (w 0x31ca04bc13f1811 0x8ac11c40e587ca 0x8862818b608347 0xc341a6804b0d15)) (q (w 0x9ce4ae85030a52 0x168a13bc34b1d5d 0x14aa145c5a11e9e 0x183c3c842d185ce) (w 0x201c6f187a71472 0x12c464142dd8fba 0x1afc32c82410696 0x30c29d85371cb6))))) (q (q (q (q (w 0xb9c395840285cf 0x4341bd8b6304ca 0xee416e8bc302ea 0x2964534828b0486) (w 0x1c50f80190ba6 0x5d43968402861b 0x90c1dc82dd1786 0x174c52c8a690516)) (q (w 0xc361868007143e 0x357a18bcc510d0d 0xcd61af91011ec2 0x1bac1a6c7210805) (w 0xe343938402871b 0xc041cb8a3f066a 0xc5c2b98a59000e 0x3484230438d943e))) (q (q (w 0x5d4186838d168e 0xee416e8bc30312 0x29a414582430b3e 0x1c50f85d314b2) (w 0x1c3998402861b 0x2f0c0ba82dd061a 0x2964003859f0772 0x174c145824314d2)) (q (w 0x310441142dd943e 0x645b185d307d6 0x1f6c32987b8861b 0x1e2411c879e871b) (w 0x1fa21c8c0c305ce 0x14dc1a583911906 0x1e7411c87868723 0xe4606183910fba)))) (q (q (q (w 0x287c0868007071a 0xf4c3f3438d9ec6 0x3d8c1c68391072f 0x99418690391472) (w 0xb74263862916c6 0x296400c8543000e 0xa2c1218a69021a 0x2f4a16eca1f0ba6)) (q (w 0x40e451c878b076a 0x14e429b830d0fc6 0x1fcc08685d30186 0xe3650f8019000e) (w 0xcd619a82ad2201 0x1f5c1c68573215e 0x174c52c8a6905ba 0x1c06185350032))) (q (q (w 0x17c7b242dd943e 0x6c19a85730bb2 0x13ca1c6c35f1ec2 0xe341a9858d19aa) (w 0x13cc16f8036871b 0x3fa416b43918b1a 0x3f8c1708dfb168e 0x3f9a1dac39106be)) (q (w 0x4346f443cb87de 0xf760a88535168a 0x193c20d8ed71951 0x1c2c368810d215e) (w 0xcfc49e80d9098a 0xf2c1ee895b07a2 0x38e4217884b0232 0xab45a3808d013a)))))))) (q (q (q (q (q (q (q (w 0xd7c52a80c30a6a 0x150c1c683b50722 0xb7450f80070602 0x1f4216896a867f) (w 0x2b441ba8bc319be 0xe341da835f067e 0x1a450f80070a86 0x1c1c68391076a)) (q (w 0x4262034c543143e 0x17645d484f10b3a 0x16642b7433f8786 0x396c672438d8b3a) (w 0x35bc709841b1f5a 0x14dc29a85ab021a 0x10ac0be43b5867e 0x150c06183b482fb))) (q (q (w 0x1c344ae870b122a 0x286c00385351be6 0xb7452a8069067e 0x154405b43b5943e) (w 0x37043f143cb957e 0x19bc1eec5370a6a 0x289c1f2c9150be6 0x23ec1da870b0e22)) (q (w 0x5f408683cb1c06 0x1c061856f0b36 0xcfc50d8a550a86 0xe3403482dd0602) (w 0x292c69543b5943e 0x17cc1e5c3dd1f5a 0x1c34388891512ba 0x43452a8e030e16)))) (q (q (q (w 0x30c254833f11f6 0xcfc50d8543000e 0x287c1da806905ba 0x89c70a824087d3) (w 0x16bc6ec87090cb2 0x15b427e8165176a 0x29a46d784bb0986 0xe341da83e90856)) (q (w 0x286c52a853b0a6a 0xb741808a1f067e 0x1a32113c24300d2 0x17cc0a880d7218a) (w 0x1c446e782690c9e 0x28fc040801b0e16 0x5b42b681050b5e 0x2f0c02a84fd067a))) (q (q (w 0x12ec261817d079a 0x13942f3863d0baa 0x29542a185350856 0x35e145833f1436) (w 0x6ac472827d0a61 0x30c7d68d2b044a 0xf740038a1f021a 0x1c06184a911f6)) (q (w 0x5f650f810d14aa 0x24843f4872d0631 0x1cac20187dc871b 0x43406183dd071a) (w 0x1c344ae870b122a 0x286c701870f0d5a 0xed650f8a55000e 0xed427984a1006d))))) (q (q (q (q (w 0x2f0c0ba817d0aea 0x231c2a185a50772 0x1c344ae870b122a 0xcfc50d80d71c06) (w 0x89c03480070602 0x5f650f82dd14aa 0x12a45a9861d06f1 0xed61598353157e)) (q (w 0xfa646889090f39 0x131c2cb83b507ba 0x1c3448a895d02fa 0x35c0868e030e16) (w 0xcfc50d82270516 0xc0416e8a5500d2 0x1a650f80070186 0x2a3c35b906705a1))) (q (q (w 0x34d41ee870d12ba 0x286c701870b122a 0x132424840d78186 0x1c2c48a8d3501ae) (w 0x1a400380c31c06 0x287c50d8a55021a 0x5f6398840281af 0x11cc0d382278992)) (q (w 0x9d408680c3016a 0x1c344ae8069143e 0x3f3a145c0071c06 0x12ca168c37f0052) (w 0xb7633c903701de 0x3a3219fc22f1a92 0x132436c9067043a 0xcfc4658e1513ba)))) (q (q (q (w 0x87609e8a550a6a 0x6ac19fd0b30fe9 0x14d410e87910f4e 0xb44452846b14aa) (w 0x1adc32789150516 0x286c06b8e030e16 0x1c06185370a6a 0x287c52a810d00d2)) (q (w 0x269c1bf825c81af 0x411484c81c7031a 0xb8a10ec3c30bb2 0x25740d384730992) (w 0x2d429a8b250e1a 0x15743dc41a784ea 0xf540d3425d8ffa 0x30c13a85090606))) (q (q (w 0x87452a810d000e 0x3a320d3ca1f00d2 0x38544ee88cb0db2 0x422432786791cb2) (w 0x23449e83ef0e16 0x256c1ce83d101e2 0x11a423582b9027a 0x22941af810d0a6e)) (q (w 0x14d45378a550a6a 0x30c145ca55021a 0x87406b81a7000e 0x17fa06bca1f00d2) (w 0x69c06b82d185a2 0x35e50f8069043a 0x8e4368871f05c9 0xd3429c85371212)))))) (q (q (q (q (q (w 0x35ac3e641a78186 0x69e0d387ff0f4e 0x3b6c11cc2e50da1 0x69c3fe8733100e) (w 0x2f0c0ba85390a6e 0x18a485785a30772 0x33441bf88bf098e 0x87408680c30a6a)) (q (w 0x1c1e885730432 0x287c2e9831700d2 0x419c17241a781ae 0x11cc36a86d10d6e) (w 0x5d411385390a6e 0x30c59c83b91786 0x174c18b83d1021a 0x1a40d3827501ae))) (q (q (w 0x3ec423941a7943e 0x14243c18227816a 0x1574113878c869b 0x1f5a113c509069a) (w 0xd3c113434d87a6 0x9942e9810d0186 0xc34034821d16c6 0x1c50f80d7034e)) (q (w 0x5ae0b58cd2844f 0x2d410c84d304ba 0xdfc2b98a3904ea 0x133c0be425d8a76) (w 0x131c66882750992 0x2d8c132825d044e 0x87406b85d3034e 0x1a60348a1f000e)))) (q (q (q (w 0x295206bcdad04f1 0x5f627e85031bca 0x1a24126803f0609 0x1a4257803f847e) (w 0x17cc66687a480d3 0x69e3c787f30e22 0xd5a10ec2dd10d9 0x89e26981510aba)) (q (w 0x15d415782f50e0d 0x32741bc423f8466 0x79c11fc189047e 0x12ac014c02916ae) (w 0x358c1198575010e 0x1c61198070849b 0x348c1ba80df1f85 0x1f4216883c84f3))) (q (q (w 0x376c5e842af80e2 0x11c19582af085e 0x9e4071836f079e 0x16b46d78e4281c7) (w 0x64c56b4279800a 0x103c28a83411916 0x36945b48019082a 0x64e06a80e90086)) (q (w 0x9bc2e085c30681 0xef463b8e5c855f 0x2b8458842dd8ab6 0x25bc3f681ab0746) (w 0xb743ef8dd31012 0x83c55485d7021a 0x55c2ed81af055e 0x97c0c980490202))))) (q (q (q (q (w 0xad422984570162 0x3a416985550102 0x3544c9837306f2 0x1c40c783011a46) (w 0x15d42b983530036 0x287c034824d0152 0x35ea058c0c3000e 0x373c080cd8d0ab6)) (q (w 0x156c69e4193885e 0x242436a89151b02 0x131c54981af821a 0xabe217812f08c2) (w 0xb9a169c00509fd 0x203c40487ed048a 0x99416e87bf0fbe 0x1ac4fd83330ba2))) (q (q (w 0x4340d784c7065a 0xdb4157804905a6 0x55c2ed819306be 0xd4c038818f0602) (w 0x2c403e80850ae6 0x287c034824d0152 0xd22035c0c3000e 0xcb41a1898f0356)) (q (w 0xc04230812f0092 0x1f42178085031e 0x1ac00c8a550152 0x434058836d00e2) (w 0x30c0038069049a 0x2d843d94193943e 0xb4e32e8808855f 0x131c157855b0fbe)))) (q (q (q (w 0x19c0c7810d0326 0x1ac00c8a5506a6 0x30c003824d00e2 0xdb413c8069143e) (w 0x2c403e842f0602 0x287c034824d0152 0x156c0e44193800e 0x64c6e781c982a2)) (q (w 0x10bc035801914aa 0x14d405480b100fa 0x287c034824d00e2 0x14d40e4406b800e) (w 0x156c63b82ea8163 0xcf45008525021a 0x376451f82b700ae 0x2c47b0805900fa))) (q (q (w 0x104c0338a551a46 0xd4c03880e30032 0x41202cc3b90ae6 0x35406f80e90826) (w 0x1ac02c836b1a46 0xc041a985730036 0x287c0038069049a 0x19e0588a5480b3)) (q (w 0x19a035c55b18ed 0x1af43ef40b18032 0x1425d8f9509fa 0x63c18085370856) (w 0x93403880b102ae 0x1f4400388090186 0x287c02c823100d2 0x37e08686bc81ab))))))) (q (q (q (q (q (q (w 0x47423180511de1 0xacc25482df076a 0x37c0d587df10a6 0x20243e880d5021a) (w 0x2c40ab818f0a6e 0x93403880590462 0x287c061800700d2 0x2c42ad8d8c8163)) (q (w 0x93403880590462 0x1660348a1f000e 0x6ac058c24915a9 0xd40b040d582ca) (w 0x20243ef813f1246 0x130c27e80d50f2a 0x10ac00284bb1f2a 0x1c06183010a6e))) (q (q (w 0x1a402c81ed13b6 0x35409a40df943e 0x30c18084bb09fa 0x1a406f81ed000e) (w 0x7a41218ad481ab 0x154c21b84390046 0x60c0b281ab1ac6 0x295400c8da081c7)) (q (w 0x37ac1948c0b15a2 0x3540c384fb0162 0x164003816501c6 0x37c0d58a1f03da) (w 0x156440440b180d2 0x27547b640d58ffa 0xdca071c4c70ab2 0x8c09b81e900b6)))) (q (q (q (w 0x15442a984370872 0x200c6b584fd098a 0x646b184c701c6 0x276c09f8f1d14aa) (w 0x18c202dc1ed0a76 0xdd44298327023a 0x10dc01184fd06e6 0x16b425f85510aa6)) (q (w 0x295400c805b0986 0x2c406a813f1e3a 0x14dc06f8d630356 0x1c06183010a76) (w 0x7b44ed8069143e 0x15643c6405b80b2 0x353476189228163 0x13ca06fc53701aa))) (q (q (w 0x5da071c4a909c2 0x16c50f810d0a6e 0x13d43ed41058186 0x4d600c80e30fe6) (w 0x1ab409a882914a9 0x242436886db0cae 0x2024403878f0996 0x16c08680df020a)) (q (w 0x287c00380c30a6a 0x16e02c803700d2 0x36b416b833d0739 0x1425d85570baa) (w 0x15643d140df8856 0x2ccc14c41058f56 0x18413b4135864e 0x16c08241378752))))) (q (q (q (q (w 0x234654416180d2 0x1c2c15c864f073a 0x9ac3d38f0317ba 0x1e8400c8a5501be) (w 0xc0429a835f026e 0x27743d287810186 0x7b450f80590f3a 0x4de02d800702c2)) (q (w 0x295400c82ef0f41 0xd6431286a904d6 0x27743ce81370f3e 0x1c3c087a50e42) (w 0x1a402d81ed00b2 0x12a42704137943e 0x5dc09b87aa82ef 0x16c0348a1f02c2))) (q (q (w 0x5867f48b46826f 0x1a402d8137031d 0x2fd45a98c8480b7 0xacc17d82ff065e) (w 0x104419183ce826f 0x4dc1af8ad11362 0x12a43d78cd505fe 0x29641a981770566)) (q (w 0x32744ef41878ab6 0xd7c11780510a3a 0x2cac52a419395a2 0x14dc29a81930032) (w 0x35342ac81210ffe 0x29520e4cd6311ce 0x45c33c8b2b0b86 0x7241538d370876)))) (q (q (q (w 0x155c3ff81211a9a 0x14dc29a835f1cca 0x239c45f81b90ab2 0x45c69941c99ac6) (w 0x32b463e41e98156 0x43dc0f4824d8046 0x6e411785570222 0x4844a18d388223)) (q (w 0xc945ec41218ffe 0xbe41a181210b5a 0x44c431818106da 0xb54107813d0216) (w 0x14d4055805501de 0x6e411780d50186 0xd8404088e7006e 0x15643e481c90222))) (q (q (w 0x1a402d81871ac6 0x1c50f80590602 0x22cc4ea858a80ab 0xa1452a86630032) (w 0x90c6da822b0442 0x44c13288f10302 0x15443688b90216 0x7247a681110102)) (q (w 0x3543e4878d020a 0xc042ac81871ac6 0x16403480070186 0xba02aca1f00b6) (w 0x6ac75d84fd1c8e 0x295400c81070456 0x3841af8f4d09ee 0x359c2ab81810486)))))) (q (q (q (q (q (w 0x42c08b811311e2 0x1e540618301027a 0x1eac003880900b2 0x358c0dc822f1006) (w 0x287c02d80550fa2 0x394076411780d2 0x2ac1af8e651e22 0x19e4436826501de)) (q (w 0x1640038535022e 0x1f446b181b9045e 0x287c02d806900aa 0xcc6848192822f) (w 0x2e6c61881110526 0x22fc08b80811bb2 0x1c6b1822f0372 0x1a402a87d100b2))) (q (q (w 0x38a019ca1f00b6 0xbfc09b8ad10822 0xcc52c82b30952 0x16450f8007006e) (w 0x34540528b9a8067 0xab44b88fe280ab 0x20419a8055085a 0xab44b8800a81c7)) (q (w 0x740bc400b885a 0x373c6fd8b9b0bbe 0x2042ba800b1a2a 0x2e0038a1f00b2) (w 0x12ec51f833d056d 0x7621580051b9e 0x1f7c3f68ae117a5 0x14e429b87951012)))) (q (q (q (w 0x4340d7806b0223 0x1ecc07f87b880d7 0x3fe2ad87b10f76 0x7403580190142) (w 0x38c005822f031e 0x1c06183010102 0xcc02c8069143e 0x6401781108017)) (q (w 0x25bc1d3850514aa 0x20243ef880f0fda 0x63a00ec5390f2a 0x2854131406b81fe) (w 0x2f2c0f1808906da 0x74035822f0262 0x16403480070186 0xd7c0df842f0066))) (q (q (w 0x7650f800b1ec2 0x49a035c22f1795 0x143413740e3837e 0x41f405540ff81ae) (w 0x1ac12f80ff042e 0xad41b683690092 0x130c5d9811308c2 0x146d284bb1b5e)) (q (w 0x3d840df835f003a 0x1c180800b085e 0x2e02c8069143e 0x17ac27e829f02b9) (w 0xc0429b80050976 0xaec217879b0186 0x1f141d380070f96 0x1ebc50f83ed06be))))) (q (q (q (q (w 0x1e1403487d10ab6 0x16c00587c300b2 0x27b43e3401d8066 0x1f342828a550032) (w 0x1f1415d83a7003a 0x30c29c83ed06be 0x1e6c3e187cb0f0a 0x1a43e8855b0f5e)) (q (w 0x1c02c8033143e 0x183a00ec05b0016 0x643e38049877a 0x245432b89bc80d7) (w 0x242408bc6d50da2 0xc0406f87cd1b26 0x140c00e80810186 0x1f0c3cd806b14aa))) (q (q (w 0x1e1403487d10066 0x2c3e58a1f00b2 0x1f1200ec05b000e 0x1ac52a801d2022) (w 0x1e6c3e187cb0f0a 0xcc50f80690fa2 0x16c005800700b2 0x1f242ac87d08017)) (q (w 0x1ae4f5862c803b 0x1aac4ae89990ffe 0xd7c61683e12102 0xfcc2ac89d50fb2) (w 0x3d344a48b7481bf 0x358c1f989d501be 0x37e2ac87d901aa 0x295473a8b891e99)))) (q (q (q (w 0x37c3f880190192 0x30c2ac878d0fb2 0x1c06a803300b2 0x16c00e81b9143e) (w 0x37e034800b1ac6 0x17140648b891c5d 0x287c061801914aa 0x1f7c00380d51ac6)) (q (w 0x1a406f88030066 0x27a467641218016 0x3e3446882b91a9a 0xd7c6b181b90a6a) (w 0x49c035802e824f 0x1aa4355891512ba 0xd7c61683e104ee 0x4843ef87f90752))) (q (q (w 0x740dc80590f2a 0xcc0058d6300b6 0x37c0618007143e 0x1aa4177405b80d2) (w 0x16c7a68cb71156 0x1fe4005800701aa 0x37c3ef80590242 0x223a003c0690066)) (q (w 0x3c1c29a86110cae 0x41c01a83a90456 0x15343ca87df0ff2 0x3cc62f400b800e) (w 0x235443688b9073a 0x30c07a40338a9a 0x358c0038033013e 0x30c114810480b3))))))))) (q (q (q (q (q (q (q (w 0x27c3ca88030a9a 0x1f7c0038d630066 0x1666b180c900b2 0x2d42848e890375) (w 0x21fc13b405b8a6a 0x440c3d383a9120e 0x1ae744878100d3 0x1ac3c585f70f41)) (q (w 0x1f64134817a80d7 0x47403587dd0f3a 0x22fc2ca81e300d7 0x6c02f805b045e) (w 0x15dc081810d14aa 0x153c29a80590af2 0x42cc3974059800e 0x6ac8518041179a))) (q (q (w 0x14d44ac87090c02 0x29ac3fa40418622 0x292c2af86e30082 0x25742f989090a62) (w 0x25640d5870d0e22 0x1e82020c0c30a6a 0x1043c0879d00d2 0x6c21e853500be)) (q (w 0x15e4086857f00b2 0x1a6003857714aa 0xf0c2ec8b2f02c5 0x1a6003854d00d2) (w 0x81c6a1816d0af9 0xab422b8b471abe 0x15cc0b18fe3191e 0x6443988bf0ade)))) (q (q (q (w 0x27e2a68b2f078e 0xab4052812f0321 0x153459f825f06ea 0x8bc01340c989d2) (w 0x15342a584e90192 0x203c2ad87ba8193 0x1a1c064857c81bf 0xf1c64783c50816)) (q (w 0x164034809f0032 0x3fdc01c409f800e 0x3262a78409167e 0x8bc011849b15ad) (w 0x41e5b3879481e7 0x156c87d88c50f61 0x47438588c7020e 0x5140b7811b127a))) (q (q (w 0x30c29a80c900da 0x322c003854f0a96 0x1425f406d831e 0x6740cc81a112ca) (w 0x322c2be80f300da 0x37c420c83d107b6 0x2b440548c79056a 0x2cbc52a809f1326)) (q (w 0x152c1808019078e 0x1a402c80070a9a 0x156c1de85be80db 0x14d449e800b0e1e) (w 0x1a40368157031e 0x29542ed88730017 0x27e034806d00b2 0x1e54064c3a91539))))) (q (q (q (q (w 0x15bc22982dd0fbe 0x27c2bd85bb021a 0x1c2a580c307a2 0x55c02c818f15a2) (w 0x1ec204fc06900da 0x1e0a079c7df0ab6 0x2fa083c7950ab6 0xd2c08380350752)) (q (w 0x27c343808d01e6 0x30c0c78f6302ae 0x264c03b806d00d2 0x32204fcad1053e) (w 0x2fe003854b0186 0x291c3ee84cb0345 0x2fe06180bf0fbe 0x1e4426583bd1cb9))) (q (q (w 0x2fe06180bf0f2a 0x16456888e708a6 0x1a42ed857b021a 0x1c04f88bf00da) (w 0x132c61580248243 0x4843fc87d70fea 0x43447380590186 0x27c45f85db0af6)) (q (w 0x96003806d00d2 0x1e9c3d28d3f1269 0x943d5879d0f42 0x15ec2dd895b0572) (w 0x8bc45f88990bb6 0x1c0618535013e 0x96036806900b2 0x27e2bd895d1ebd)))) (q (q (q (w 0x22642ed86ab0f4a 0x1e8411788bf2102 0x63c3d587810f3a 0x285477880be8243) (w 0x152c11788e70c4e 0xee4090854f0a9a 0x164034806d004a 0x3eb205fc10d000e)) (q (w 0x1aac36a90c11332 0xa7c54885ed0cfe 0x49e1d4834b1fc6 0xea409384a32139) (w 0x2fc079810701be 0xee409080c3021a 0x164034806d004a 0xf5400540bf800e))) (q (q (w 0x29542ed8873117e 0x1a402c80070af6 0x3a005c0bf00da 0x1aa436a857b1aca) (w 0x226461585db0fe6 0x55c11788e7117e 0x48400587f90fae 0x16400380250772)) (q (w 0x2b0a005c06d00d2 0x17b432b86ab11d2 0xd2c1d48a910cf6 0x1b402f800a804b) (w 0xff44ad400b8036 0x1662a6839d0532 0x7e477485591f45 0x4fc23786c70caa)))))) (q (q (q (q (q (w 0x14ec29b853501aa 0x1a6082801d0186 0x1741e0836712c9 0x18fc43985db0b72) (w 0x1c2a6854b0602 0x12c4442406d8202 0x42bc72c8e0b11a2 0x30c29d853504fe)) (q (w 0x398c4c940bf9c2a 0x2fc43984a30b26 0x1c34327865912ba 0x29542d8870b0e12) (w 0x15e42bb810d1c2a 0xf1c003853500da 0x1b6005837d0036 0x1ee4491826d0d81))) (q (q (w 0x14d419c87af1566 0x2952080c18f0a6e 0x15e42bb810d1d12 0x358c05a85090376) (w 0x1c29a837d00da 0xdd2036c3c70016 0xa2a090c993026a 0x86403485790aee)) (q (w 0x40c06184ab0aea 0x2c03680590572 0x106c22f4127800e 0x4be29d85351ada) (w 0x3c42e80410f45 0x2bc01083710772 0x784011811b02ca 0x4184090808903be)))) (q (q (q (w 0x23446a83ef00a6 0x15342a5841b159e 0x49c16782cd0a9e 0x1c2c327857f00b2) (w 0x1c3c35687090c02 0x1c344ae812f027a 0x43470a853512b2 0x86452a80070af2)) (q (w 0x30c005806d0206 0x1e840bd87f480a7 0x15e470a80530fe2 0x2954081800b000e) (w 0x14c07a804e80a7 0x40c036800b0186 0x200c1148794809f 0x41407a80538fbe))) (q (q (w 0x1534061804f0aee 0x13e081806d000e 0x15dc082820300a5 0x2c003854d0186) (w 0x14e093810300da 0x15e40f1810d00d5 0x153c29a85db185e 0x15cc003806d0206)) (q (w 0x13e0298a55009e 0x14e3fc85590fe1 0x1f6202cc0b10f29 0x2d1a057c7df0ab2) (w 0x339c50a80b19fde 0x15cc0f285db0112 0x153c2a6854b1132 0x3bfc0588cb281eb))))) (q (q (q (q (w 0x153c2a5807f1cda 0x4862a6906f19ce 0x23405e83d11d25 0x131c83c41278b52) (w 0x3e0c2308df3021a 0x49c46a8b4707a2 0x14ec29a81210ada 0x3d4111854b0186)) (q (w 0x4cc005806d0b52 0x41bc67380471be2 0x4be003804f0a9a 0x39b477f815b1965) (w 0x18fc2518fe100fe 0x11c0998df1025e 0x152c180906f19ce 0x13c003854f0a9a))) (q (q (w 0x264c6c19012825f 0x115c5a38161192a 0x118419583ce826b 0x26c41b8837503c2) (w 0x176c439856f026a 0x15342a580f5025e 0x1b400580070a9e 0x20aa097c5a9009e)) (q (w 0x140c49186c30e1a 0x1e3a0adc0c30a6e 0x5762d4815b0762 0x152c2518e6d0af9) (w 0x1c2a6906f0b52 0x58c0b4878e82c7 0x14ec097815d13ba 0x4be027806d0016)))) (q (q (q (w 0x15b44ba812710f1 0x37c40b181210f4a 0x277407a804704d6 0x153429d906f19ce) (w 0x13c036800b000e 0x3d6097879d0b52 0x18409a8d0b204d 0x153c2a685db0ade)) (q (w 0x1e841a587810f56 0x3d41d885a90f3a 0x1b40058007025e 0x264a030c5a9009e) (w 0x3c42408c950772 0xae41ce895b07a2 0xec43e5850316aa 0x14d43e3834b0752))) (q (q (w 0x1c2a680c30a6e 0x17f207ac7850b52 0x2fec484812b0622 0x1c2c38688c712ba) (w 0x14d428189590243 0x3f32097c7270186 0x1fc73684c7021a 0x5d409787cb0946)) (q (w 0xd407a906f19ce 0x1843c287c30f36 0x15342a580c30a6a 0x714036800b000e) (w 0x1e12030c04f087a 0x1e5203fc9dd07be 0x1fc4ee83df19d2 0x1fc0fe864f0cca))))))) (q (q (q (q (q (q (w 0x2594343813d011a 0x14d443985b90b76 0x64027854b0a76 0x29544ee80070af6) (w 0x1fe005806d00c2 0x14d44ae86c32159 0x7d43d240f58a6e 0x1b6c48a846b0f1e)) (q (w 0x396426588d10daa 0x3d43288e0b11f2 0x153406185370a6a 0x3eb207ac9dd000e) (w 0x1e3c3d287db04e2 0x4be003854d0186 0x396477484cb11dd 0x1b54369864f1166))) (q (q (w 0x3d7c3ce41358a6a 0x4d420d813f0f56 0x1fc85780f5025e 0x295400c857b021a) (w 0x1c061853500c2 0x2c2030c06d0016 0x15044c98e6b0946 0x15e42bb825904b6)) (q (w 0x2c003804f00c2 0x164c5bf404f80da 0x2d1c0b08c951326 0x1c036804f1fc6) (w 0x133c17140618016 0xd2c18189450992 0x14240dd84d304ea 0x295403084a30206)))) (q (q (q (w 0x15e42bb82e1021a 0x1b400580070186 0x156c3d74061809e 0x6546b1407f8fa2) (w 0x219c4918faa81eb 0xba433e867b1166 0x55c08683a90696 0x40452a80190af6)) (q (w 0xd400380c30a6e 0x264c1dc807f031e 0x2d1c0b0829f192a 0x41c07980f51fc6) (w 0x2c036804f00c2 0x13e2d480668017 0x17943f6885f03f1 0x8642d4853b0a6a))) (q (q (w 0x2c784813d0aea 0x13c25180070a96 0x413c0fc40619ac6 0x1842ad87b30b1e) (w 0x15d47848219027a 0x1c2a5853b0a6a 0x13c25185a90016 0x7043f1404f9ac6)) (q (w 0x1c2c49e40618f16 0x14e429a890b1156 0xb62033c3a307ae 0x1c44251864f0be6) (w 0x9ac1d5878f0e16 0x2774033878102b6 0x1c2a580c30a6a 0x19c249805880cf))))) (q (q (q (q (w 0x2c2ac806103fe 0x1e7c1048ccc80c3 0x1e24003854d04d6 0x19e00587d50f8a) (w 0x242c6df871f0631 0x1c2c38688ab12ba 0x15e4086826d0b6e 0x1c06185390a6a)) (q (w 0x242a036c3a307ae 0x1b403087951d42 0xfcc00585390746 0x1f7a036c06707ae) (w 0x1b403383f300c2 0x3d42bc8f2081eb 0xe9448588ab0e16 0x1c29c806d0f0e))) (q (q (w 0x19c1eb83f30016 0x1ab41d9892080db 0x15e43e688fd0e1e 0x2b3207ac3d7000e) (w 0x1f443cd83d70a6a 0x1b43c287c301ea 0x484256406780ce 0x1c9c06185350a06)) (q (w 0x12b2036c55b0ab2 0x297c736870d021a 0x5d403687cb0946 0x1fc837879b19ce) (w 0x152c29a87d1003a 0x1e141d380070a9a 0x3b4c7e6879a80db 0xf645e987cb0946)))) (q (q (q (w 0x1b42bc8ba9021a 0x14d43c287c30f8e 0x1c06185390a6e 0x2742036c0670016) (w 0x3d629d85351fda 0x14ec29c83a70e2d 0x1b43c38101967a 0x19c03087f88243)) (q (w 0xf6405e406180da 0x14ec73689dd0946 0x153483785a90a96 0x3ad41d387d8817b) (w 0x16a42be80bd1682 0x156465c408f811e 0x38d43858e15011e 0x1c29d804f00c2))) (q (q (w 0x48403685a90016 0x23e327884280c3 0x15cc2db82190e16 0x1f5c13685d907b2) (w 0x1842bc8101021a 0x1c29a806d0242 0x84c0fc406180ce 0x17642b9826d0432)) (q (w 0x1b6396853b0a6a 0x2fec095804b0c41 0x41bc3cf8ce702ea 0x3d3402785590ab6) (w 0x231c327806d0fda 0x1e24003854d0e16 0x1843f187d50f8a 0x1f9a025c0670016)))))) (q (q (q (q (q (w 0x4342818e6d0946 0x3d34027906f095a 0x1c2a6854b0a6a 0x12c03387e30f8a) (w 0x2562030c00b00c2 0x12c0308579021a 0x2cb2025c0070a6a 0xdc42b980cd1a3e)) (q (w 0x15341e185d9057e 0xdf4027807e80c3 0x12c0038061009f 0x13e027804a80c3) (w 0x15e4086806100b5 0xdca033c007009e 0x21cc25185931cc6 0x2fc033806d8a9a))) (q (q (w 0x1c0258579021a 0x193c02785a900c2 0x257438486590e16 0x4341be84ad0e1a) (w 0x14d4025804f0af2 0x34f2025c00b000e 0x17cc02d806d0796 0x1c34388891512ba)) (q (w 0x43450d85af0e16 0x30c29a85790bb2 0x28e42d4800b000e 0x2e243dc404f8096) (w 0xb4c2ad8d8f00b7 0x1712030c5a90a6a 0x128c0308ab30ab6 0x289c02780f31ac6)))) (q (q (q (w 0x12c2d4800b0186 0x1862d485c4809f 0x186030855b1565 0x30c2ad805b0f65) (w 0xb4c03080f30016 0x184079800b0186 0x3d8c3658a6c80b7 0x128c0c780350a6a)) (q (w 0x41c1d3854b1ac6 0xa7c003855b0f66 0x297c3338a4a80c3 0x1843f687bf074e) (w 0x358c251818f020e 0x19ec347830680c3 0x30c3f683a715be 0xe9c0698ade80cf))) (q (q (w 0xae4033855b0f66 0xa7c03084fd1162 0x128c0c78f09050e 0x41c0798d6300b6) (w 0x2c003854b0186 0x293c4ac405b809e 0x18605a826921a6 0x43429a85d910e6)) (q (w 0x1ab40a1878c80cf 0xd24264817f0026 0xd2c53f85470e1e 0x7c413a83a30b5e) (w 0x43406185350a12 0x102036c5a91436 0x13c005806d087a 0x15e4033810d0afe))))) (q (q (q (q (w 0x1e82020c00700b6 0x1043c087990496 0x15e4033804f0a6a 0x1ec2020c00700b6) (w 0x1043c387d70496 0x15e4027853500ce 0xe32020c00700b6 0x17cc1ee8ea50766)) (q (w 0x1c4448a895d0d5a 0x24f4385870d0e1e 0x30c29a8ba91436 0x43402785a90016) (w 0x104003805b0af2 0x1c2c1f2871080cf 0x1b60868535127a 0x2c0618a1b11f6))) (q (q (w 0x1c2bc804f0b52 0x371a03fc04100b6 0xdc4255804508a6 0x17641e182bf0ae6) (w 0x104033807f0a9a 0x12c003804f00b6 0x138c2ca88be8083 0x21b481b80e31b62)) (q (w 0x9a40d3846b027a 0x14d449e870b122a 0x10411780c30a6e 0x286c2bc810d0096) (w 0x17fc00585a9000e 0x104117887d0082 0x279c26040458096 0x36b41c5833301ae)))) (q (w 0x61401184bf140e 0x23c45ec82ad0c4e 0x11c0998a150afa 0xc0425581e519ce) (w 0x16a4005854f0a96 0x41bc0258045045e 0x1c4003854d0082 0x27c4ab0082)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3350532),(1,1878137949180108853),(2,1121526615115612389),(3,16778174539),(4,8486466154188015394856),(5,1121514518137970763),(7,106394106211230141339484252),(8,139101912670389),(9,188421),(12,17114800353),(13,1638537),(14,1135032462637703222),(15,9445872501803502174373),(16,1026932878649893058),(17,106664775925909),(18,42208100602882004489050056433298907161),(19,584376917884796159568075202733),(20,76171514019595037682376852),(21,4),(22,68915708509054978382643348),(23,136904902967407),(24,100067236470951),(25,9261387039519192555670),(27,1245321),(28,1035941177416278210),(29,9335083941072569925780),(30,289711218490205076404858183753),(31,868427),(32,9187379367597401088075),(34,76473745605111876638646347),(36,4612149942520220295193),(37,9187379368696912715851),(38,136904902148207),(39,616564567979627622831429165131),(40,138553499295917),(41,1135032465456275552),(42,8486470654491255824546),(44,1135032460624437272),(46,9408879927317388181657),(47,9187487473233669857416),(48,70730572973471178110705774),(49,623997346445266223230250221767),(50,76472970634684755638198420),(52,623991301446994516796905144376),(53,38884543820756011842234272394456711243),(54,2776761319732349247989336677242403314238996533),(55,106664641708181),(56,136904567070873),(57,9187546031027096690869),(58,1720514703484895326),(60,229256698241077),(61,584377824763664342274167718069),(62,106663500783765),(64,1728674),(69,209465354149929),(71,15532730515048632868889),(72,152837887819799),(73,1071985919501590726),(74,314474553264303625318252920892),(75,38387195238923614336466985),(76,9187518998432873783449),(77,1121523313090666649),(79,1052326111674402197861118320680),(80,76776087740487677670260860),(81,563008783467864105),(82,968380584794800279),(84,15369732291),(85,963859941059395735),(86,9224389968030520770711),(87,1135032463845662792),(88,69521167628621112237293717),(90,125356406120488),(91,1062977070778040521),(92,12987070831177568550944),(93,1035953267144630312),(96,72241988732144509844242590),(97,7852597323),(98,1144050656874512500),(100,4787215711308154484567912034410521),(104,41236316913668),(106,1135033565236338790),(108,15238154645645493715038),(110,9261094286850239217816),(111,1135035761038368874),(113,7896035226495579611288),(114,140202162643145),(115,229264885522485),(118,77076621887753926919635107),(121,1135017069340696648),(122,4685999976357606907929),(125,70730646913600094701338680),(126,68917036823259168472498230),(127,8818602139602254225582),(129,1121521666642075848),(130,138553766879272),(132,123156108116120),(134,16712024175),(136,41875347376095512391249420887035592808),(138,70126220951341722899071151),(139,13614665470143703613543),(145,1130527215018483884),(147,348487363595977001807543428823004916146226),(148,1315106069726691365),(151,569512869970592837956423917643),(154,913675919953358518987336245345),(155,8560325204023971487880),(156,623990696836654917717631107189),(157,100067236438178),(160,3763586174641670250533),(166,37222724812863853345955485342841323592),(167,126455515504802),(168,1035927981933977652),(169,131405465510039),(170,23021427546558861865733283597579205295470593794104),(171,1135030263480229984),(172,13135203304895010471941),(175,990907379763028130),(176,1035946125218586783),(180,4685936896273862246441),(181,32342565983224481504968745),(184,1135033564297347158),(185,1126026914529976483),(187,136904567234741),(190,1139547607673987175),(193,15302221989),(197,8744675526429528965293),(199,138550545653800),(205,623997043844781837212856590453),(210,77077692010589829987680418),(212,1657385143193370669),(214,70126147155355480429764788),(216,178125917454405),(221,1026930678283804744),(222,8539463960239671172232563825197129),(225,1126029112546607284),(227,1139548161390157976),(229,11363464596172608667668),(230,287231711006801504983753048089),(231,103371570112087107769737303),(233,27985420341),(234,554630387044854907573276958745),(235,139103590449300),(242,1031439775738273940),(247,9445746396615687766168),(248,1026938374865199190),(249,1139539913912148197),(251,1121523314231517337),(255,64684910731629113526255671),(256,564561108263848246321915289641),(257,343046002763475959254396696469108406788200),(260,11843755504574493171737),(262,71939609631215274062962839),(265,319492),(266,126458199351382),(270,616563056231872637259308384408),(272,4685959440663499694121),(275,8486529194689072980085),(278,846777347407757465),(284,7484481523201054344328221796483076),(285,37782326334113491792052260),(286,1144037462734979188),(287,623997042848545066692973371540),(294,5050889508411620883443560907726997),(295,208915598835757),(296,619045283798383848544567468184),(299,208915598319661),(300,139103590654133),(302,633900564380497891179436613694),(304,210015244632158),(311,140201558532279),(312,13614642935650610126873),(313,1052287420772311149054354088008),(314,1053967669210816618),(317,127244054655354699497513001),(318,53331750125572),(320,1711436585662947388),(321,5100634116),(323,8560320698773868544167),(328,619041052447253662610488795284),(330,963883583579685063),(331,5071191731404532763042662936101026),(332,68916704736829846500851864),(333,9224430507024169975970),(336,9187519003381011652760),(337,208915598835820),(338,178127595200581),(340,619045283945975824331933556916),(344,8560320698224716882056),(350,47283832414212),(354,77077839584549566758051999),(356,93091568097255908631191556),(357,581636),(360,1139547609956262041),(364,239480747441719321852893272600318756650285858560606263),(366,579410344659653627029561810985),(367,75264081888720952621432985),(368,1121523862779363480),(370,8376907545761727842981900853067780),(374,169331569106985),(375,106394770293990402913132617),(377,886400735277397600362803068932),(379,762601591790596534689587200004),(388,1630372891277959242),(390,631425893818128127314141823182),(394,1042376646386529518625174773764),(395,1153061709118423255),(396,111225234170184441417768964),(397,9335110974768183787701),(408,633893310308976780557361021077),(410,619045283761494864547672432823),(411,1121519464665522312),(413,139652943757487),(415,579423642917460865642167345177),(418,12986944728738331992137),(422,1008916274069823560),(424,6442721304),(425,136904567234744),(426,1148547113099608242),(433,56077777690628),(434,342302711490060292),(446,1121506270593327257),(447,140754199945369),(448,25502392421),(449,17181909049),(450,77682819007702244307648708),(452,106389051217826615440801796),(455,13577258555141861482500),(456,9335174023512759804084),(457,1711436585663029345),(458,8228238766452373651607),(459,1035945568885284959),(461,8191322758108666937497),(469,1720444883154165815),(470,13577258555144009228292),(477,9445872513349985247413),(483,1121520016703422617),(484,1153060608600187068),(494,7261672158233111292366605316325472),(496,1026945524040269972),(497,140202833862830),(499,1139547610694852833),(500,13577704418656092225633),(501,77380661420836925560438942),(504,15385111539110489186308),(506,9187532519125547991151),(507,2535573579909677812471926071099424),(513,58828905611268),(515,8486466154184860942377),(516,7932991763387843281045),(518,9187518998432269639832),(523,1035897741673013301),(526,1031425481885646996),(527,84628386437713650757320712),(544,13023865240132715225092),(548,4280108551392136175657),(549,4685869359322351722521),(550,8597214187470238179509),(551,68726791962628),(552,69521167628621112438628501),(563,106393368017151390911217737),(566,11438017271274176446566),(568,23),(570,127008828203157),(571,9224421502573828522151),(573,1062975421309018276),(580,70126220964852521781067815),(588,8486511190181134729257),(604,55010736973939394388344885),(607,1071986469458493610),(616,136351657132089),(618,14020579463684779049052),(625,1121499673590669460),(633,9187509996180817215624),(645,178677753675851),(651,1121523315238166681),(655,15704514671),(662,120960373563587),(674,1121523315976626377),(676,15790944407383320444981),(696,9371954913420942671988),(708,8671010164369006289062),(730,127243796382938664297709638),(739,75567051244919903118352565),(741,11806258513734900383748),(747,9224435015573143109795),(751,1049464622494138549),(752,1004402784475480215),(759,15680799872945920483376),(761,3547457),(762,4686036009554618859612),(765,9187541527427536429220),(768,3416427),(769,623989487025247445970150154322),(770,75264192600718290194079916),(772,963880278467199017),(774,3186967),(775,3800466178930456731673),(777,26598581893041405328302085),(778,3449113),(779,109963243233332),(780,3416421),(783,140754468823221),(785,76170960756909156876255428),(787,8449604196738566389941),(788,15906562237),(789,12618104424505583263766),(791,123158724943968),(793,7748537841697577730200),(794,3416373),(797,35062575290381102175633449),(801,579424855053383286056549154888),(802,3449141),(804,3547445),(805,1044962121304572087),(807,3449143),(810,3547447),(811,3383679),(812,3416379),(813,15435898981),(822,3383643),(823,1441235452165890101),(824,7220805245384278297737947089797161),(828,1121500773102297254),(831,3449161),(832,1724962228690231349),(835,14899929238),(841,38387748731347508474241028),(845,1044962122512498852),(846,3416411),(847,15385116046008047517746),(854,3514721),(855,15532689998597723930674),(859,3449189),(860,15302459497),(865,3481959),(866,871574472567639326149634097238),(868,9445872513897794724034),(871,3481963),(875,3023201),(876,4686004478308906418217),(880,1612358492500041798),(885,56628875812905),(886,70730573126593565441048638),(887,11806353089326538367001),(890,136904701452472),(892,1711436585663029340),(893,8412544059460740726932),(905,1044961022799651021),(908,6973698021711395790996),(944,4612208489314235375641),(1037,968389381894627481),(1041,9445881522749269983391),(1045,210015244632119),(1047,3383607),(1050,1026943874704900191),(1053,75566645434563579096678556),(1055,1126029114962755762),(1056,93695551328666912121307177),(1057,11437553330685112410137),(1062,1040435979809480854),(1067,1040457421897146534),(1068,3383659),(1072,720662262310944904),(1078,1121496924677259414),(1080,14430027926),(1081,140754200355045),(1094,1030031100196445177233518551090),(1095,210015244697697),(1100,136904701681848),(1103,139104127590556),(1106,8486511163794332237926),(1108,4353895527687913906217),(1109,3449175),(1113,3416445),(1115,208915598835804),(1116,1121500773102297238),(1117,210015244443710),(1119,140754199961781),(1120,1139547610023387317),(1122,4686035984810573594649),(1123,3449129),(1124,1153061708111864023),(1125,70730646976650492236333156),(1126,572013784035156041),(1128,13577299093589848760393),(1129,9445854472559705653253),(1132,175925551865888),(1134,108203214782563847118823494),(1135,1711493214806974556),(1137,3121461),(1139,136904768413877),(1142,1139539913710649522),(1144,1121499673590669476),(1146,136904768397465),(1147,1396180759429439510),(1149,628944270603931833339567570996),(1151,13208440772759567261766),(1154,1711436585663037537),(1156,1657385143260479529),(1158,10920940896786378440712),(1160,3468384250458863493145),(1162,3449191),(1164,3137847),(1166,4685896363877215911974),(1168,12986944728738600509513),(1169,108202919607636519910039593),(1171,9187518998432739565704),(1172,3023205),(1175,118210789040281),(1177,11363716799950966136868),(1181,309520072249205632218914324512),(1182,210015244697694),(1183,314474553264303626417764794428),(1191,127008492937417),(1192,1071985917756334243),(1195,495454789661270057),(1196,210015244697710),(1197,14899929286),(1198,3481969),(1201,208915598639157),(1202,9187550532427633672358),(1204,3023169),(1206,2109625644049796111800783471951894),(1208,1126024165750923445),(1211,117659824447540),(1212,37783285708923811433717782),(1214,9445881521098995851488),(1215,1121522216397775029),(1216,13134604257418516668484),(1217,1657384043480219689),(1220,9298285043914112540867),(1221,128658297356387),(1223,1728598),(1224,9445881521098995720375),(1225,14765711508),(1227,170431214968873),(1228,13577366647034436395081),(1229,628941550151812739260000616608),(1231,130307833176236),(1235,130307833233565),(1237,139653413519479),(1238,139652339515511),(1239,1657385143260454953),(1240,14094467229),(1241,125357950304453),(1242,3121521),(1244,37783212003037601944010800),(1245,999917328266600627),(1247,1013431975708008608),(1251,1711436585663029308),(1255,1135030265494208708),(1260,128658162294893),(1262,12215058489),(1268,137454725652658),(1269,1126029113553232035),(1272,107598678076774687773073476),(1274,1720501513707577438),(1276,13577488244774198181912),(1279,75566534727077540820066460),(1281,8560329705974398361779),(1284,139103590572213),(1286,1914090322020401200),(1289,1044957722989633672),(1290,69219341984065531151794349),(1291,118210587443348),(1292,9224435015573009064111),(1293,139653010866271),(1295,248),(1296,1008923976355536948),(1298,4685995466161379754039),(1299,136904768413849),(1300,1474612),(1301,1135032464785703039),(1303,40),(1305,140754200355017),(1308,140754199961753),(1310,139653010841695),(1316,175926021627945),(1317,175930383704105),(1320,572022030170759209),(1322,2080894),(1323,3137857),(1324,140754200338633),(1325,69826908037173),(1326,3800466180031243804745),(1329,563000535117373482),(1330,9187528013321461309521),(1331,11363716797751741530117),(1332,140754468823269),(1335,197370860978286),(1336,1441205211099373593),(1340,999917328870596761),(1344,14429184023),(1348,75264229485196483270402144),(1349,1153060609606901948),(1351,13577299091390624178253),(1355,684594975807438871),(1360,8523364145387386757278),(1361,140204713124072),(1369,1035926878865449012),(1370,1053967669210669108),(1371,1835104),(1373,1148557008570163349),(1376,77681785940469778639691912),(1382,38388006990260992337059865),(1383,1396185707231764502),(1384,14765711556),(1390,12986944728738331992096),(1394,37782326334113491792052244),(1397,812120101421584147895967621145),(1398,123159329734855),(1402,3121463),(1403,9187550532427432255689),(1404,2892097),(1410,9335178530961013440693),(1411,38387711806333064151908414),(1412,9408897946663968497839),(1417,69826908160053),(1420,9445746396615687733397),(1424,68726389399593),(1426,14094366441079263117406),(1427,1884262),(1428,1490998),(1431,1013428127752708255),(1433,1049464071194730693),(1435,2064508),(1436,77380587633866129220010164),(1439,810733705035440277),(1440,1026938371308290143),(1443,1035946125218586774),(1444,631420452360492119442897518771),(1447,554657590606130553312495943752),(1452,1121499673456427161),(1453,130307900350620),(1457,631425893781167082972886253758),(1458,8560298168681439461512),(1462,175925887426601),(1463,10920940888539839889433),(1466,1585320401323089993),(1469,9298212981921558216828),(1472,210015244632151),(1475,563000535117373481),(1476,38387711806330864860323913),(1477,1044962122244219075),(1478,1657385142522028073),(1482,37783211994005110969008176),(1483,4612181473767006314537),(1484,4686036009554618990684),(1485,8486331036855090561174),(1486,9371954894724815183924),(1489,9408807852129016660127),(1490,89464348029144242225225766),(1492,139104932921569),(1494,76473745627645823600361624),(1496,106390158035981836896362576),(1497,9224435015574619766949),(1502,1067478469435760834),(1503,1035927981933428788),(1504,6288116494233228545185136960225321),(1505,16980353196),(1507,1396146124611698710),(1508,623997346445266223230250188997),(1511,1603340847951945733),(1515,136901614280841),(1516,8744675526429528965284),(1517,210015244574807),(1520,1724912746170351664),(1521,1630363545429123146),(1522,120960373399705),(1523,67704458079893000790212661),(1525,1026945523302072517),(1526,4612154448320549060676),(1527,314470019275912684102467903561),(1531,32342566127356713823182873),(1532,96722699654286716575383608),(1534,1153058409308528824),(1535,89464347903043452390391833),(1537,109411845445267746617811037),(1538,69826773835829),(1540,4685909874676098023462),(1543,125355869659301),(1545,9187550532427432140998),(1547,878300893853974677),(1549,1540284404713578521),(1553,175930249502761),(1554,563009330807742484),(1555,810737553594581141),(1556,116012302827723),(1558,137454121836722),(1559,1157564759057105085),(1560,8412589097106483200151),(1562,1121522214787014809),(1563,1153061708111470767),(1566,70126220951342273326072006),(1567,70126220951325229083672742),(1571,45943793353852373189853208),(1573,13208400242012121243718),(1574,1441220606745305113),(1578,1035927981933961268),(1580,12215287859),(1582,4686036009554618974302),(1587,4686036009554014961705),(1588,7268580172176368091228),(1590,13691871431),(1591,1441220604396503085),(1592,9372081023009689075764),(1594,1071983720276762790),(1595,1053941277240696884),(1596,88521290481813),(1597,9408884439713913954479),(1598,963877533245440151),(1600,9408879931715770310831),(1602,1044961022799659209),(1603,77077802691061419875950755),(1604,140203773485214),(1605,13825851550),(1606,103366958043230825345597513),(1607,15101305004),(1611,1715931938416296016),(1612,9335124487216131555484),(1614,138553297707180),(1615,1135045107156164761),(1616,574471886007320150871052058760),(1619,69827377938485),(1621,68913383899507629964951607),(1624,1153061709118160991),(1627,1540287703919812681),(1632,71939609694274465945895078),(1634,9445872513896586518699),(1638,1441205211233591321),(1639,9371972933316875624566),(1642,136901614297225),(1646,9408915964910835785879),(1648,123709152395412),(1649,77380661434361469747388630),(1651,1031448023820239004),(1652,1441235452031328280),(1653,631416523351560355849295945879),(1656,77077544364569200577241246),(1658,4612208496464551018537),(1661,8781690634858913095846),(1665,14094348423388057296958),(1666,1148557008368713906),(1674,13020618931),(1676,1148548762635583678),(1681,9187509974187832975508),(1682,136353804632183),(1685,886435798184886985933623975976),(1686,1724931987757932569),(1693,9224444020573777477795),(1699,1950111969126457369),(1702,138554170441837),(1703,1144052860529148088),(1704,138555109572725),(1706,139653413257335),(1708,16913113277),(1710,139654621479031),(1711,69521167628621113042854050),(1713,138553767395445),(1714,1657393389530570793),(1715,828762948898160788),(1718,38387453335714659312222246),(1721,9372080995514918551668),(1724,9372081033454781128885),(1726,100617461989529),(1732,628943061087708303263361646644),(1734,1135033562149847092),(1737,1053942376752324662),(1750,139654017630367),(1751,9224435015574619766959),(1752,106663500767381),(1753,1058470720022175893),(1754,15301640241),(1756,107214598996147),(1757,11438017271274175905848),(1758,9187528013329648631889),(1760,59487618320241413441401022964531200087),(1762,8633886944255905005674),(1764,13577366648683972329520),(1765,8486470663288422678678),(1766,7010587004609114611861),(1767,1126024165751013559),(1768,176480140050542),(1771,126456051843135),(1772,137454121533602),(1774,1387235144369602662),(1777,1053968768856571964),(1778,1148557009912447166),(1781,1135037413527888044),(1784,1013428127685771464),(1791,4685927911614461583385),(1799,9372081032905025290358),(1802,17047142463),(1807,71637525831346041698820274),(1809,7261667193775690864698633392783458),(1814,117659824472115),(1816,1878061524934500426),(1817,1724948483184304198),(1822,9224430489982008205461),(1827,76171551079744411880890524),(1830,1035953270701187124),(1832,1630361895893246026),(1836,11438035294468778672234),(1841,9335183032362221117589),(1842,619045283945966816031891972277),(1845,76776050874032125279772853),(1846,8671014675666288681116),(1850,1144039657127600228),(1856,68726255165481),(1858,1053967669210751028),(1859,8634103164870935298134),(1860,4686004479957905514537),(1862,93701122785843212617842710),(1867,563003285574180889),(1870,1121522214786998425),(1873,15436677225),(1874,96722330611334247577804872),(1877,176478394687529),(1882,68916667744236112423141464),(1883,130872861485750617435963433),(1885,33249445004529573921423392),(1887,123157516910655),(1890,138554371817629),(1892,12654903335411560087584),(1896,3023159),(1899,12080062519),(1900,1657385143193346089),(1901,13577839526644846215269),(1902,70730425489604324071612510),(1906,1396241241025077348),(1919,1044961022799544493),(1922,9372081023009688846360),(1924,574474002144125909323960713382),(1929,1657385143260471337),(1933,1044962122311262411),(1934,4685936896273862246438),(1937,1144045712696787135),(1945,1121523865665396945),(1949,572008833413980182),(1950,11806943082868896137272),(1952,75263897380730225351139464),(1953,1121523314298626201),(1958,1135032464785186902),(1962,1058473471150538953),(1966,13208364209366677110839),(1969,12080840761),(1973,1026904284635865121),(1976,1441261844135739452),(1978,13577938613533431136360),(1980,626473226302449032197855346844),(1981,1062977070777606307),(1984,59486806922339536241802651587056541766),(1985,1058471819668267181),(1986,114857251076344197847416884),(1989,1040457421494452397),(1991,11806943151044657184828),(1992,138545780793384),(1998,3948058148667421794345),(2000,900803494867959841),(2004,4058720595963330240553),(2007,1126024165751013557),(2008,1661881592974745625),(2009,98967590592677),(2013,1657384041869549609),(2015,9482775003194067247254),(2022,4686004479958643965993),(2024,9224430498228949393557),(2027,762641190346931586011935211573),(2028,574474002033391393989190787235),(2029,69521647243957678541258824),(2032,1044962122311327951),(2033,8486470657790595989656),(2034,626466576583166270543221932184),(2037,93091014622876103306788884),(2040,14094708706404605558839),(2041,1445773686409199671),(2042,118211594526868),(2044,208915598770268),(2047,1042376948396587456903413833753),(2048,572010484828921881),(2049,1135030265761734742),(2052,75264155630643657657573528),(2064,1153061708313223390),(2065,1657384043681734697),(2066,1053967670552928328),(2068,208915598712929),(2071,9187519003381011652744),(2075,75263528355776758612803736),(2076,1153061709118300342),(2078,1153061708313223358),(2084,140202699579566),(2085,8412616125851945640116),(2086,1130524466239414444),(2090,125354526973976),(2091,76170591740935946390741078),(2092,11438017253679976726615),(2094,14430134434),(2099,1603406818918072325),(2100,1144039664710877279),(2102,1135037413527748773),(2103,123709152469149),(2107,70126220951347771219787974),(2111,1121523313023557785),(2112,1585320401322975257),(2115,9298194966421657608264),(2116,17047347391),(2117,75566645434563580304875690),(2118,75566645434563580237725866),(2125,1139547610023387289),(2130,13020602547),(2136,1139547610426384585),(2137,4686004472807791337497),(2138,68010268698595699748765855),(2140,139644352782376),(2143,1035945574119956532),(2146,1441235450152337461),(2149,228706941837353),(2153,579424853798675886681163726889),(2155,1040449724778733747),(2156,9408979025202566193367),(2161,1071984270166909123),(2164,1008923976489754678),(2165,123710025162926),(2167,1121523314298642585),(2168,631424684338820618780883214517),(2170,75264229494189942858244277),(2173,6641512483506176835608),(2177,123153825914920),(2181,123709488226505),(2182,4543792128910630484619933699440776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1866953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354843850317dd 0x16e29b8f4d00a6 0x90c2c584cb007d 0x40dc0718db109c6) (w 0x14d4235813d10da 0x8bc00580c30a6e 0x1c2c48a804b0082 0x2ec201fc7091166)) (q (w 0x1f9c3ed8a650746 0x1ab41ee83bd007e 0x1d4385870f122a 0x16c03880a11436) (w 0x13c02280410186 0xa9201fc5a90016 0x1e3a033c30f0a16 0x16a40128789119a))) (q (q (w 0x140c3ed402580e2 0x2a242578067004a 0x1c4004803f021a 0x2c061805b087a) (w 0x239c02780450082 0x102012c04b0082 0x35e201fc04b11ce 0x2b045f240458b52)) (q (w 0x3ac0748210809f 0x266a02dc54f18f2 0xaac1b7814b0b52 0xc0481b847d053a) (w 0x1bec02d80230a96 0x15cc027854f2012 0xfc25180450a9a 0x8bc00580250036)))) (q (q (q (w 0x19e003804b0082 0x84463e83952169 0xdbc155805b00ce 0x8c81b847d053a) (w 0x15cc02790090df6 0x15342a58301008a 0x104117800b0a9e 0x128c003804b0036)) (q (w 0x23c2022c025007e 0x15cc00885d900d6 0x40dc23e829d0556 0x26c80486fb0046) (w 0x128c0228579021a 0x1041178025007e 0x152c18085350096 0x2c003854f0a9a))) (q (q (w 0x1b5414f8ffe8023 0xe8c4848c31053a 0x1640a4847d0696 0x3d3405781051a9a) (w 0x30c18084ab00a6 0x96003854d0a96 0x1e2c3f983a712d9 0x4ba01fc5390a6e)) (q (w 0x14dc01f83a312da 0x1e7a01fc0c30a72 0xfc3c487e30192 0xfe003854b0186) (w 0x11041d280f90171 0x1f543eb834d0fb6 0x63401f872b0f0e 0x93409888f104c6))))) (q (q (q (q (w 0x128c0f281110112 0x30c00d8337004a 0x15dc00c800b0a9a 0x4f42bd810d11ce) (w 0x16f4108808d0cf2 0x8bc0088a55117e 0x1b52012c0070a9e 0x120c46882b90b6a)) (q (w 0x21cc03d85b9098e 0x30c29c85350946 0x15ec09c810d0a96 0x2c00c802506fa) (w 0x1c0088a550aee 0x26646f1403f8746 0xfc0978249026a 0xdf42bd8603021a))) (q (q (w 0x1c00c8577004a 0xfe29c801114aa 0x1f1c3fa84cb03a9 0x14e4301803f0f16) (w 0xdf42bd810d0186 0x29542bb8019004a 0x28a01fc0070022 0x1fb43cf87e92006)) (q (w 0xfc5a740418f8a 0x941be80410c06 0x15dc00c800b0a72 0x1c0088a550af6) (w 0x1f5474b87d68017 0x1e2a012c7c30f0e 0xfc4369403f87a6 0x43416e8739171a)))) (q (q (q (w 0x3cc00c81570186 0x2c0c7857b01be 0x1c0088a550aee 0x152c2548c848017) (w 0x66c0aa40118a9a 0x2f5c119821911ce 0x2c0088d630aea 0x3ccc1f74041800e)) (q (w 0xbf450985bb01e2 0x1a415c839d12b6 0x8645eb80410a8a 0x152c2b788e70aea) (w 0x2c0088d630a9a 0x14ec0b44041800e 0x14d4537846a808b 0x12fa025c5030a6e))) (q (q (w 0x54c0cc857d0316 0x11c025813d0cf2 0x29c091910b1916 0x7411780331a9e) (w 0xc0452a822b008a 0x358c082854f0186 0x1c00884a701aa 0x19e2027c00b0082)) (q (w 0xcc13785bb19d6 0x15646554033917e 0xcc02dc01d16f6 0x15ec072810d1a9a) (w 0x442538d630186 0xce0058041000e 0x13c02c8233193d 0x2c0088d630066)))))) (q (q (q (q (q (w 0x1c646704033800e 0xdfc0438233185e 0x13e2a7854d16b2 0x8bc025813d0439) (w 0x1641158045003a 0x4140618a55009e 0x4425380d51ac6 0xcc0058041000e)) (q (w 0x3e3c2ac8f74803b 0x1b1c48a85f30daa 0x61408d813d08d6 0x8c09681e30486) (w 0x1441b88373054e 0x152c06185370a6a 0x3546b1854f0a9a 0x35340868019094e))) (q (q (w 0x44020801d0af6 0x2dea022c0070016 0x78c60786790336 0x16f4022904d193a) (w 0x446b1854f0ae6 0xcc0058041094e 0xce003801d0af6 0x3272022cd4d00b5)) (q (w 0xcc5f28b5900a2 0x15ec0868045045e 0x1534061801d0032 0x1c0088d630a9e) (w 0x760058041094e 0xce086853500c1 0x14d43d387210d25 0x15e42bb8a55021a)))) (q (q (q (w 0x7ba020c007003a 0x12e2ec83c320de 0x1fc202dc33f0f21 0x16c36c878d2166) (w 0x257429883430096 0x14d44ac81ab0e1a 0x13c086854d0186 0x15e42bb8a550066)) (q (w 0x1c0058011003a 0x15dc52a82690082 0x100a003c007003a 0x1c50f400b82ce) (w 0x140c24a8b88800f 0x10a47ec845c8023 0x15c2898cc0803b 0x12e7648c8c8083))) (q (q (w 0x30dc2e480ff0b99 0x15e07c893a809f 0x4dc17f841115a1 0x17a02dc4a90566) (w 0x2bb2030cc350036 0x116c17f82fb09ce 0x19c38984f880cf 0x19e77f845b05fe)) (q (w 0x1a627e90210219 0xd7c56889b1079d 0x2b44058899280d7 0x13f481e810c80eb) (w 0x2f244c48db280f7 0x1fe5688993168e 0x156426b81ab1729 0xe419e84ba8143))))) (q (q (q (q (w 0x325c7fc403998da 0x1fd41e987e88147 0x2e60038b068163 0x2f63d083d30f3d) (w 0x2ada05fc3970fe5 0xacc03340c387a6 0x10a46de857f006e 0x1bfc4ae9023017e)) (q (w 0x32605e84cb0df2 0x86412983510519 0x2cc7a183531442 0x1c0c2f9862f0192) (w 0x257481180bf0356 0x2f426586f90dfe 0x6ac11283f68193 0x29c412a827c81a7))) (q (q (w 0x34c5108e9d0f12 0xf4c1fc872d0c12 0x17cc2978dc90192 0x1be437f870312ba) (w 0x132c05e81ab021a 0x1bfc7fc40c98162 0x14dc00384b50d9e 0x2c4265810d0192)) (q (w 0x18bc36989088193 0x55c25a81770c02 0x95414140d38a6e 0x6ac08689b901ab) (w 0x35e05e80b10996 0x2fc159842900cd 0x35c24684970c5e 0x34c3978071006e)))) (q (q (q (w 0x2f408680b10996 0x3f5c31740d38afe 0x94c1128b97091a 0xebc1df80d31442) (w 0x132c06483b9077a 0x2c40868645017a 0x180460185848193 0x26bc21286d31166)) (q (w 0x132c06488350ab2 0x2c605e810d0162 0x127426b855919e9 0xbd41bc40c9817a) (w 0x21c2ba83370956 0x8ac874803f0136 0x9240508219043e 0x32427e85d104ca))) (q (q (w 0x15fc1e883b92006 0x3a0451080b10af6 0x32605e8a1b106a 0x8ac00d8337007d) (w 0x92433880a105b6 0x260c7408a210d6e 0x13f42e88265093a 0x161437f895d135e)) (q (w 0x20d426b85590192 0x2c42bd83d1017a 0x304a069c3d31436 0x260421080bf00c6) (w 0xd1c189834d17da 0x15ec35b857f0616 0x13f424e89830162 0x161437f895d135e))))))) (q (q (q (q (q (q (w 0x20d426b85590192 0x18e06980bd1436 0x1f8c1fc82490511 0x13f42e8826500c6) (w 0x25742f989af1306 0x3242c286ff0e06 0x20d42ac84d7093a 0x15ec05e81ab07a2)) (q (w 0x1f52031ca1b0162 0x3260bb807108ce 0x1e22069c6690d5a 0x34c66680d780e2) (w 0x2e1c51087e300c6 0x15ec1e885d104ca 0x2f42bf90030162 0x1bbc06b40df9436))) (q (q (w 0x2f412481ab01a6 0x1f8c2bf900300c6 0x14c41fc828c81a7 0x1bfc381895d0be6) (w 0x2884129822512c6 0x13f4283821501a6 0x15fc3f1900301be 0x2c405e8a1b0356)) (q (w 0xd1c7dd40b18186 0x16140298177069a 0xa0a061c57f09ba 0x30c7fc80d389be) (w 0x1b5405e872f0fc6 0x2c437e89631442 0x35e26f844e8187 0xf4c81480c91069)))) (q (q (q (w 0x1aa44b18a210186 0x34a061c0b10dfa 0x30c1de872f077e 0x34e06a85868193) (w 0xefc05886fd0192 0x35606183bd0e5e 0x1bf451082570505 0xef439783bf0162)) (q (w 0x346408640df8186 0x18bc132890909fa 0x160c0bb822b050a 0x1c406480d5007e) (w 0x286c0d583d101be 0x2c436a8665017a 0x30c1de857f2006 0x14c26b80d2807f))) (q (q (w 0xefc397803f106a 0x2c437e80c3077a 0xfa45f3403f8afe 0x33d2029c1d30da6) (w 0x14c3cc87b505ba 0x322c04e868680a7 0x12ec6d7850d2092 0x2b44023831d1bd6)) (q (w 0x2762bd801900d6 0x2745e481611911 0x10e403e409d8af6 0x27604e83e1086e) (w 0x13f40358beb1791 0x2c600c802f0af6 0x12ec4f584370045 0xc9c18e8fe306ea))))) (q (q (q (q (w 0x1fc0288deb0162 0xbc2bd84fd06be 0xd420f402f8032 0x61461484c280ff) (w 0x391c1318bd90a1a 0x23c40f380e11ab2 0x2c62a881b90af6 0x41b2061c10b029d)) (q (w 0x170426284bd063e 0x15ec0c180c30cf2 0x43c405890f10aa2 0x32600c82a08163) (w 0x4234018c1970061 0x121424182c70586 0x34e21885070af6 0x123c35f82bd11b9))) (q (q (w 0xab450a40d58ad2 0x41bc1178ce700aa 0x38cc2d7405586be 0x29e440d83d10572) (w 0x249c2538f3281bf 0x132074d02f129e 0x1e6a049c4fd0126 0x13240038fcd144a)) (q (w 0x416472c8e230612 0x1c2432789150c02 0xd741ec85b70e16 0x132413940eb9316) (w 0x25744658edb0612 0x1c3432786011cb2 0x3c62db870b0e12 0x1b641cf808d1d19)))) (q (q (q (w 0x24543708e590572 0x256438588cb0c9e 0x201a080ce151aaa 0x4043fe87a50db2) (w 0x3ac07d80f107a2 0x8d41dd8e15021a 0x123416d8a5507e6 0x15cc10c8ba90952)) (q (w 0x648588d550bb2 0x15840198b1281d7 0x12bc4608ba90952 0x1ff2019c01914aa) (w 0x12a4858803312ae 0x6452a85011752 0x12bc13490d28067 0x295401980f18a02))) (q (q (w 0x23045d484a90032 0x4062bc81c68067 0x201c13a85611b89 0x42c400c8a550066) (w 0x3ac4608ba90952 0x3012019cb370202 0xcc3cc87a5016a 0x42c452a80eb1182)) (q (w 0x2cdc5d484a90032 0x35545898a548067 0x29540a882270032 0xcc1bf909b0032) (w 0x17648588ba90952 0x2d045284033966e 0xdfc52a87a30f6e 0x426c00c83c7135a)))))) (q (q (q (q (q (w 0x443d240eb8bb2 0xf645288b130f3a 0xf9c70a80fb02a2 0x26b41bf8a5510e6) (w 0x86484d8019078e 0x2f8207dc5d90ae6 0x1eec1e488bb0486 0x1e6407887b30356)) (q (w 0x26b42ec8e1514b6 0xf1c1bf801914aa 0x17642b982192136 0x12da075c0fb01d6) (w 0x1acc42c84b50016 0x128c4d58b128017 0xc8419840f194aa 0x15341b883731632))) (q (q (w 0xcc07581c70786 0x422019cb370bb2 0x114c4d340db81b6 0x1e02075c0e10b4e) (w 0x3f3437687a12002 0x22fc7f280fd135a 0xca45de8b33182e 0x15bc2468033098e)) (q (w 0x9a459b810d06da 0x305c82540fb94aa 0x15cc07d85a703be 0x15bc2bc80eb0aee) (w 0x357c47d40fb966e 0x90c0ef8bbf184e 0x128c05484530b4e 0x15dc2bc80eb01f6)))) (q (q (q (w 0x2cdc2b9856f0066 0x114c60b8bbc81fb 0x168c2cf81df01c2 0x3f4080c5730ade) (w 0x1b407840fd966e 0x3ec2518b471436 0x123407e81c5167e 0x3ac019857714aa)) (q (w 0x2cdc080856f0af2 0x77c0708c2680db 0xdc42a680810b46 0x1b659b857300da) (w 0x386255897d1671 0xaa2075c11f0805 0x4232078c4a90af6 0x159c3c440fb8226))) (q (q (w 0x8341d040fd8f1e 0x9bc64382cf20ba 0x2e8c86b83a08203 0x322c42682c520ba) (w 0x14442898cdd04de 0x4266409048820f 0x123425189d907d1 0x128c08684d5136a)) (q (w 0x1f645c687a28223 0xe6a08fc3e909ae 0x121487185bb028e 0x17408885130ade) (w 0x1762bd854d0a96 0x3c4a088c1cf0fc9 0x109c22e87a7098e 0x1abc4ae811d0842))))) (q (q (q (q (w 0x94c37e86ff0476 0x12e2090c1b312c6 0x3c408681211b26 0x1d843c040f18952) (w 0x48e0ac872a8243 0x6cc135821b1119 0x1e0413d878c8257 0x1f94740879e825b)) (q (w 0x28ac52a412f8f66 0x92410f80a0826b 0x4e63f287c50f3e 0x432a0a1cf1b0529) (w 0x29543d280038006 0x29542ad8c050032 0x158465341478032 0x29520a5c01914aa))) (q (q (w 0x52c3fe8019082e 0x335402d4147828e 0x2d2202dc35314b2 0x15ec21585570072) (w 0xab4159835f000a 0x2140eb4039856a 0x51c019414b913e 0x22cc1278282829f)) (q (w 0x54e1df8bdb0e12 0xeda0aac1b9107d 0x10bc7bc40eb81d6 0x1f40428e63056a) (w 0x1f6054837306e2 0xc32054c2350de9 0x2040af4157a072 0x1e642b18ca682b3)))) (q (q (q (w 0x4c434d415b8f3e 0x32120aec2b30102 0x129421481490102 0x5262528429187e) (w 0xe4c0d988e303a1 0x1f3c3fb880d0f7a 0x57e6a884d11026 0x32c0af83e3137d)) (q (w 0x188c613871305fe 0x2dc06980411d8a 0x3e2c7d9811d0852 0x1dc25282b30d36) (w 0xac406589be8083 0x3b14311833b184e 0x20421480b70a36 0x3ecc63a885706be))) (q (q (w 0x3e2c252869b02ba 0x309451440cb8566 0x34946a880411ae6 0x10a405b84c709a2) (w 0x1dc1af83610102 0x2d6a020c4a502ba 0x33c06680c710c2 0x641a980cb046a)) (q (w 0x57421480b70082 0x2d6c0af4041894a 0xdc0678353010a 0x10a405b804100ce) (w 0xacc34d815d023a 0x1e4a020c077094a 0x1f3c40a87eb01ea 0x2d946928abb018a)))))))) (q (q (q (q (q (q (q (w 0x52c27780a9006e 0xd7c21480b70082 0x5747d98c7509fa 0xacc7c584a50d36) (w 0x6ac506870c8083 0x30940ad87b31702 0x3b142838a55166e 0x2a610c84fd098e)) (q (w 0x6b405481c7046d 0xdc61382ff0686 0x215c1af80810a9a 0x31d4020814900ee) (w 0x3e2c34d815d1f66 0x129421480b70566 0x9bc79140a98aaa 0x2a40428dcd16b6))) (q (q (w 0x155421480b70082 0x5747d98c7510ae 0xacc7c584a50d36 0x2054124893e8083) (w 0x141c6ae8813147a 0x35441dc8c8f133e 0x2dc51381d706f2 0x31d427e835f0852)) (q (w 0x129434d815d1f66 0x21602082b31f16 0x75c1bc8c8f00cd 0xacc7c584a50852) (w 0x19e0208085006e 0xd7c6928c8f1c1d 0xde4302899f0a0e 0x31d4020806703ae)))) (q (q (q (w 0x10a405b815d1f66 0xacc7c584a50d36 0x1062528429190a 0x19e040852d02b1) (w 0x34ec08c908b12a1 0x141c2bd843906aa 0x2a6216847a810b 0x2c1205bc08d11ed)) (q (w 0xddc01d82b508b2 0x305c21d8dd88077 0x5c0e540c5984e 0x125401e4015802a) (w 0xea403f40178746 0x258c3cc87830f62 0x1c2c38486151166 0x88408b87e2807b))) (q (q (w 0x1fcc3d084cb1aca 0x3594004407f8fea 0x1584592870d12ba 0x2954751807f07aa) (w 0xe74046803c818f 0xae4063835f1af2 0xef42ed8a3911fe 0x1584592870b122a)) (q (w 0x2954751807f07aa 0x1c3c356800f0afe 0x176c51c8561164a 0x1fc1ea83bd0afe) (w 0xeda01eca551d46 0x241429c807f800e 0x31e459869d077a 0x1e8a065c31d139d))))) (q (q (q (q (w 0x33632d87fd092e 0x1fcc3f184271b81 0x2e343ea40cf8fea 0x29743d840d38f3e) (w 0x2e343cc40f58f66 0xc7425d41178f62 0x4661b889cf0656 0x5263f28b750fb1)) (q (w 0x306c35784250f21 0x3e820a5c8ab06ba 0x5661ff84010696 0xdd4010828f0531) (w 0x1e7a0aec35f1fea 0x8d20afc7811836 0x58608186f50132 0x4ea064c0990191))) (q (q (w 0x10a400e8f09022a 0x4561af8dca803b 0x4ee3ff80710f21 0x4ea09bc4a9026d) (w 0x74c0638c770996 0x1fd475f816a8277 0x99c0b5416383da 0x59e2e98383036e)) (q (w 0x39643ee8ed11719 0x6dc0f6816302ce 0xe0c08680190ad2 0x58e5908b370ba6) (w 0x57411a8e3d1fa1 0x12ac5518575013a 0x1ba04ec35f0af6 0x118408789ff0386)))) (q (q (q (w 0xe461689b106ea 0xd7c04e842b000a 0x174c54540058af6 0x1437581710486) (w 0x1be0f681630af6 0x2762bb85d302ad 0x400c087c4cb0145 0x12541a5809d166e)) (q (w 0x1f8c3f481ed021a 0xbda0abc7d50032 0xd2c08741638c8a 0x2cdc08687a71d46) (w 0x643d08b37077a 0x2b442288074821f 0xc620b3c35f06e6 0x2340fd865112ba))) (q (q (w 0x16840c480a9022a 0x59c1e68bc3113e 0x3a8c255821904ce 0x15cc3d387a10e42) (w 0x43c2bb85d31546 0x43400c81b703da 0x1bc0ab879d0ad2 0x2a4002879e8153)) (q (w 0x2aca037c06f03da 0x256409e84fd12ca 0x19844638657121a 0x6ac13482850cca) (w 0x1ec487d8617006a 0xcc65382490f32 0x43aa01ac01914aa 0x5b408d8419028a)))))) (q (q (q (q (q (w 0x387c06e8055004e 0x6e447389711132 0x4cc2158b2f045e 0x9e1af906f19ce) (w 0x1d4093856d0c4d 0x2ca42518b47036e 0x37c40138e6d1f06 0xd48378ce7008e)) (q (w 0x295408183c70856 0x54201ac35f0032 0x25fc020814700b6 0x156019801914aa) (w 0x15fc00c814718e1 0x9a4050405b8066 0x3a2054c7990f6e 0x4d41af816119aa))) (q (q (w 0x15fc00c805b0dea 0x199202dc0550066 0x284611878d011e 0x210c57a8380811f) (w 0x23e04787810f46 0x3a47f98c230175 0x154019801914aa 0x16c1178b2917ae)) (q (w 0x374047813881bb 0x8cc02a803314aa 0x16c1178e151652 0x37601982490032) (w 0xa142b08e751ba1 0x2ec05081ab0ffa 0x1bd4087c24904d2 0x6452a805501ba)))) (q (q (q (w 0x21c11f40dd8066 0x3c140dc8d7d045a 0x2ec10f822b1652 0x16c06e82190dea) (w 0x15fc00c8a5500aa 0xf6404a40558066 0x1643c484d70ac6 0x2ca4515809b0f1a)) (q (w 0x40c2bf821f0456 0x9a410c85750956 0xcc124801914aa 0x3e4485c809480b7) (w 0x1e7c08287a30ac6 0x2954134824900b6 0x40c019857f0032 0x7dc047405b80aa))) (q (q (w 0x26b409c8ca70152 0x9a402a81031652 0x295402d810f0492 0x3cf2047c0190066) (w 0x317438884d70be6 0x9a42b183d91176 0x2843f240958492 0x231c5ff40bb8f3e)) (q (w 0x1c2c08280af00b2 0x4f405d88bb012a 0x402437d8023206e 0x28ac11781b90136) (w 0x9a4124810f011e 0xcc2bf801914aa 0x16c02a86b90206 0x37c4013857c80b3))))) (q (q (q (q (w 0x339c22680470aae 0x41bc0dc88e7045e 0xd7c019857f0032 0x3044b24027878e) (w 0x2e2c6e78aa10afa 0x11e251842920ee 0x10a44ac8e6d0a3d 0x3fcc3f386570946)) (q (w 0x9245b686eb0cc2 0x16403889dd0066 0x2ca42b2898f20de 0x2c1a02dc01914aa) (w 0x22cc4e384cb0806 0xd4446810d0f4e 0x15402d879f0e42 0x2774019824904d2))) (q (q (w 0x339c0ba81b700e2 0x2ca42b2898f20de 0x16e02c801914aa 0xa14047c5031ba1) (w 0x6ac11589ab0fce 0x239c3cf87890946 0x154038805b004e 0x6452a826900b2)) (q (w 0x1eea013c0330492 0x29540198c67006a 0x131c2fd40358032 0x15841518f850f72) (w 0x47445980350a6a 0x1e0c14288c50cc6 0x185c3d983c71ec6 0x15fc00181ab0f62)))) (q (q (q (w 0x2954134805900aa 0xe01982490032 0xd7c0a78b2f008d 0x15fc00c879f0f32) (w 0x4ac59440358066 0x1e6401a835f00f2 0x6452a80030f3e 0xe01380590066)) (q (w 0x2db433086571175 0x6452a82691652 0x2e62013c0330492 0x140c008803582a6) (w 0x8ac3c3871f0f1e 0x22ec38885f3050a 0x6ac01388e70946 0x158c019824904d2))) (q (q (w 0x46038801914aa 0x6452a84a30011 0x239c2258b288013 0x1e743c083a70012) (w 0x6452a837b04d2 0x16402a801100e2 0x362401a40098006 0x86444c8ab30f72)) (q (w 0x22ec38885f3050a 0xdec019824904d2 0x1c9400c8a550ac6 0x329c004815b0356) (w 0x164001837b0ac6 0xcc00c8a5500aa 0x2b3c54b8dba8007 0x2659481b71782))))))) (q (q (q (q (q (q (w 0x1fcc3d084490fe1 0x1e348348acc8023 0x379200cc7f10f46 0x23c459b80c3033e) (w 0x90c124867914aa 0x3334377826504d2 0x140c74440278356 0x35c05140338ac2)) (q (w 0x15ca01ac34b077a 0x25c2023c22f0ba6 0xbc22683f50af6 0x2cdc1af8575006a) (w 0x1c7c0198a55008e 0x2c9c75180270f0e 0x8bc00d80031e82 0x1aac04f8970806b))) (q (q (w 0x15d484084ab0bbe 0x11c59b83bd06be 0x1e043ce822f164e 0x11e00d80031e82) (w 0x1c3c35691030809 0x29542b0850312b2 0xd2c1d480f9008e 0x2c9c01a879d0f02)) (q (w 0xd600d80031e82 0x15cc2b783350955 0x39c3318bf8808f 0x9240298c770996) (w 0x15ec2bb807b166e 0x3a8c2b98047040a 0xc02f8fe3168e 0x132c5fc40478036)))) (q (q (q (w 0x156001810d00a6 0xe4017811f0021 0x156c33186d300aa 0xa7c751800301ce) (w 0x4659b82491fc6 0x1ed43d880490f05 0x174c59b80110f32 0x6c001805f008e)) (q (w 0x12ac2ba4011964e 0x8647b18061005f 0x4459440398006 0x3d8c1bd8b2700de) (w 0x167c26389f8808f 0x12c1dc895d01f2 0x32dc1a58a5d0d2a 0x1261e9835d0746))) (q (q (w 0x1ab40d48add05e5 0x199c334891512ba 0xf4c1228a710cca 0x109c07c83a50ace) (w 0x29a408687dd0f62 0x1e7439587871fb6 0xd742bb85d30092 0x15a024cea30ace)) (q (w 0x1e1c079804b874a 0x2cdc12483bd14ba 0x167a024c3d30092 0x174c1dc86670bde) (w 0x6ac3078a710aee 0x1e24203824520ae 0x1243cf87b30faa 0x29a2024cb270006))))) (q (q (q (q (w 0x74c59b80558ba6 0xe1c5fb86910fea 0xe9c15d856706ba 0x1b1c2f98a4880af) (w 0x13c0348265019e 0x2cdc2bb85d30b9a 0x1fc402b83d1007e 0xd742b384991152)) (q (w 0x1e843eb87b50f16 0xc02487e30fe6 0x15840478a4a8093 0x15e26d8282809f) (w 0x38c202cc003156d 0x9345cd405b800e 0x3eba034c1b90df6 0xd7c21885890af2))) (q (q (w 0x2ca44ee88f680e3 0x16431586990caa 0x40242148dd880f3 0xdec03c81b904a2) (w 0x1b4c02d814a80f3 0x132408689af0daa 0xab434d405b836e 0x155c01d90a503ba)) (q (w 0x128c2148a0904b2 0x1ee02d87808077 0x56203cc47100f1 0x29542bb8b37077a) (w 0x22ac354870b0b5e 0x18aa047c05907a6 0x104086808f08e2 0x2442047c07900b2)))) (q (q (q (w 0x1ec3c8409586ba 0xdec75a8b29012a 0x1ee047805907a6 0x1b5435b8bcf0055) (w 0xc76e84c907d2 0x1ae4086805907a6 0x1f641388b8c812b 0x43402c80950f46)) (q (w 0xef42bb8b36812b 0x1e1c7448fa914aa 0x1bd408680950f02 0x1534047807b045e) (w 0x2ca203cc05900f2 0x104117878d00b6 0x1e443c087870dea 0x16403c83a50746))) (q (q (w 0x1e604d907e80b7 0xef462382490095 0x1ae42bb8b371a9a 0x1bd402c83d30b8e) (w 0x4024040810d045e 0x8bc44c807906f6 0x158c2b58a551652 0x12e03c805b0a6a)) (q (w 0x6402dc5590be9 0x176c2b183bd17fa 0xd542bc8a55166e 0x6e480480810536) (w 0xf4c1bd8003045e 0x12c218807900b2 0x22dc045812080f7 0xef44ee819b0117)))))) (q (q (q (q (q (w 0x1e41bd8059166e 0xb62047c07b1652 0x1e425389dd20aa 0x193c2b5804b0862) (w 0x22ac60d87110be6 0x2ca402c83ab0e16 0xd141d6409580f6 0x1c7c04a81ff0746)) (q (w 0x257435681111836 0x1c2c386870f1156 0x174c52a8e150756 0xf4c1bd808f0c3e) (w 0x2ca4025807900b2 0x308c0af408f80f6 0x1aa435888ab0be6 0x7cc59b802505de))) (q (q (w 0x2ca404784a30082 0x164001804b00f6 0x2ca2025c07906f6 0x864117819b0ec2) (w 0x1643c486f50082 0x10347a18b370096 0x22c594407b9e86 0x2cdc02c83bd13ba)) (q (w 0x23dc54083b68117 0x1994331864f0d3a 0x23c6268ce8811f 0x22c29a8539000e) (w 0x2cdc02c83bd1652 0x239c47a808f93ba 0x2cdc101808a812b 0x2541af84a3091a)))) (q (q (q (w 0x1ec00d8003066e 0xef41ea805a8137 0x159402c80030032 0x26a00ccb2914aa) (w 0x43d202dc0031af2 0x15cc2e383990b7a 0x8bc02d810906be 0x16e04a84a30136)) (q (w 0x1ac42f98a710f3d 0x9243c483a90d8a 0x16c3ea803f00f2 0x1640018b3700f6) (w 0x26b4859405b8096 0x1ee02c81ab0b52 0x1e7c03d80790f11 0x15e46ec407b8096))) (q (q (w 0x195c130810d0862 0x40246668a1b0cc2 0x1ec0dc80790f12 0x16c00185a904d2) (w 0x1ee025879f00b2 0x2ca436e82671a8d 0x28cc45f878901a6 0x15dc4be810d00f2)) (q (w 0x1e7c03d8a550ba6 0x16c02580590006 0x40941d4878c8097 0xfa40ac800f0992) (w 0x1c34387895d0d5a 0xee452a83d51056 0x11d40ec806d1a0a 0x15cc45f8b2902ba))))) (q (q (q (q (w 0x15fc02c80030c3e 0x1e420686b906be 0x3b72036c04b00b6 0xd2c2988db50992) (w 0x1ee35c83e9204a 0x1ec368865704c1 0x103402c800307aa 0x174c52a804b00f2)) (q (w 0x280a036c05b00da 0x5542ab8fe508fa 0x1b403884310af2 0x16c1af8079081a) (w 0x1b5c0ac406d8096 0xb34011407180f6 0x5cc2e3815d1fca 0x39aa03cc35f081a))) (q (q (w 0xec2b78d050b22 0x128c501831b06be 0x12c02d806d0852 0x429407d82968077) (w 0x24c8718485059e 0x10c457b85790afe 0x1e2036c4fd021a 0x10c457b8579175a)) (q (w 0x12c01d84fd021a 0x42940f1407980b6 0x60c1208cfb0486 0x2ca40db81650062) (w 0x10c04180648063 0x1c2432c80311932 0x29542b283d5127a 0x145c2e98b291c2a)))) (q (q (q (w 0x1e4251823306fe 0x13f4086843100da 0x16402d804b0076 0xee00182d08063) (w 0xec00185db06fd 0x21c11980288077 0x10e6ac82908053 0x15cc2e980290035)) (q (w 0xc119803b066e 0x7ac2aa80428053 0x8a01dc41d03ce 0x27a45ec81850bae) (w 0x15ec6ac81db04c6 0x3efc64440438112 0x12c4c481188097 0x154c2aa90a5015a))) (q (q (w 0x10c47881e3000a 0xc4001803b01b6 0xdc201dc57b0052 0x115c5d980810196) (w 0x15ec039842b0262 0xc01d85750956 0x6f4354403b8062 0xfc177835d0746)) (q (w 0x8bc002802502e2 0xc402c80030076 0x27d2002cb370052 0x2201dc0091232) (w 0x277401d40099232 0x176a01dca551c2a 0x23a002c003000a 0x10e0028029117e))))))))) (q (q (q (q (q (q (q (w 0xfc01488bf0075 0x140188b370006 0xef452e404b8086 0x2be4013405b80b2) (w 0x1e1c3ce814d02b2 0xfc018835d00b6 0x16e02c83bd0006 0x2ca40128a5d00dd)) (q (w 0xfc0188b27117e 0x2cdc02c83bd0006 0x10c00280290096 0xbe117802e800b) (w 0x6e40178a0911d9 0x2f401980be805f 0xbc594803b03fe 0xa401880590006))) (q (q (w 0x1430f85d314aa 0x15d471e8022805f 0x27ac2558e6502ba 0x15e4017835f175a) (w 0x160148031000a 0x1c2c3d189150dc1 0x229415c893d012e 0x29546aa8ca107aa)) (q (w 0xc30f85d30ada 0x277401b803100b2 0x2ca40db8029000a 0x14464e802c8047) (w 0x27a47e886fb0046 0xd7c4f580670006 0x17844384023800a 0xb685289bb0582)))) (q (q (q (w 0x15ec2bc8019166d 0xa4002802d0046 0x8e2548f548033 0x399487885791a9d) (w 0x8c0188003045e 0x8c00c802d800a 0xea00cc00506be 0x57a011c003007e)) (q (w 0x193c455846d132e 0x22da017cb2900b2 0x1a8437e83b7000e 0xef40b8835d005e) (w 0x1640018b37007e 0x38540048d02805f 0xc30f85d314aa 0xa44ee80190062))) (q (q (w 0xc40148019005e 0x36b42e980b08013 0x20ec07f88b90156 0x5146b388f10112) (w 0x1534071810b0226 0x22fc01680690aa2 0x6409b8009045e 0xa40188005006e)) (q (w 0x1340668922800b 0x22da004c98b0afe 0x1b0c0048b37077a 0x210432686511166) (w 0x6dc002803100b2 0x2ca413389dd1652 0x39647288ee48013 0x1afc36386010caa))))) (q (q (q (q (w 0x2ca42b480050062 0x6424b89228033 0xc4002898b021a 0x2600480071652) (w 0x43401880450115 0x2dc438402d800a 0x1b3404e82b90c9e 0x645f18a551896)) (q (w 0x15a401880070172 0x140868b2904ce 0x6c45f140198992 0x19cc30c86010886) (w 0x640e6800101aa 0x43432d84c9005a 0x1e8c3c087a704ce 0xb6c4ee80090e42))) (q (q (w 0x6dc01880051316 0x25a401340019652 0x256c05580688013 0x19e484480ef07de) (w 0x11a409e82b910da 0x24f4385891508d6 0xc52a83d50ac2 0x8bc018898b00b2)) (q (w 0xeda00cc005021a 0x5d41ad806301a2 0x356413189cf00d6 0xa7c6b388f10112) (w 0x15642228443023a 0x19b42f990671f1e 0x1bf437b87030d6e 0x35341de82490b16)))) (q (q (q (w 0x123400c85d3166e 0x411788bf11ce 0x144c580590006 0x2476d40018062) (w 0x144038059021a 0xc43fe80310f4a 0x2601880010f1e 0x201c0868fb11db1)) (q (w 0x1e3c0048dd70f4a 0xc402c80010ffa 0xc45934001800a 0x60bb80008013) (w 0x34c65b80270f0d 0x25742f980351a56 0x1c3438888ab122a 0x4342b0893d0e16))) (q (q (w 0xf5400080311d46 0x1445f85d314aa 0x660188b2700b2 0x1e043ce83b92101) (w 0x36409f80750d4a 0xf546b688a50076 0xc52a8e151aaa 0x4018810d00b2)) (q (w 0x2ca40db89dd000a 0x1bc59340278032 0x2ca4013809d06f6 0x400280310032) (w 0xf4c52e80248033 0xc594806f06f6 0x9659b8059077a 0x2974013c3a50f0d)))))) (q (q (q (q (q (w 0x41bd83d300b6 0x6459b8059077a 0x1e7c3078788805b 0x132c007402f8faa) (w 0x19a44ae86ad07d2 0xb401780350cce 0x3a8c002810d0006 0x1641de80010062)) (q (w 0x40128019166e 0xc459380190062 0x401e8022801f 0x3c0188b37000a) (w 0x600480030032 0x3fcc09f8c4d0f01 0x2ca470a81b71ada 0x42b988bf0432))) (q (q (w 0x3c52a85db0012 0x1402c8003021a 0x1f52000c019166e 0xa400040058752) (w 0x17cc53887988003 0x1a9c358813b03a6 0xef40388159087a 0xc59b8249007e)) (q (w 0x26086800100b2 0x1ec43c18271022d 0xc038400f8f32 0x69200cc10d00b2) (w 0xd5404284830286 0x8e2188b090a0e 0x415c012c3a3004d 0x15bc2e980230012)))) (q (q (q (w 0x1640018a270c96 0x353402940098002 0x4340008003166e 0x9400287888047) (w 0x1fa47ce87e4800b 0x963d987d50f3e 0xee401283d30031 0x8c2e9857701c2)) (q (w 0x1424680010006 0x26cc08c401980b2 0x2144be81a50ba6 0x15ec584850706aa) (w 0x128c00180190862 0x61466240198012 0x38400f8bc30236 0x38c2b6897d0046))) (q (q (w 0x15342aa808108ee 0x400180190aa2 0x6600484a3091a 0x5243d88e810f39) (w 0x4bc38086ad16ea 0x174c59b83bd11be 0x2425180191472 0xe22004c00100b2)) (q (w 0x4b45338125074a 0x3d8c02c81b50476 0x1c0435686fd0c8a 0x237c38185f31f1e) (w 0x6600180010492 0x7e3cc8a710f05 0x17cc12480590032 0x4bc00088df0e06))))) (q (q (q (q (w 0x2cdc6b1803f077a 0x43bc51980410ba6 0x402c80030012 0x16cc69687828013) (w 0x8f405a826914a2 0x402c83d30ac6 0x1f9200cca550006 0x1ecc3c4879f1bfe)) (q (w 0x43bc02080198032 0x2452a800100b2 0x295400c80588047 0x3aac52540198002) (w 0x963d9879f0fca 0x257429984d90759 0xd2c39287b70e1a 0x6ec52881ab0b66))) (q (q (w 0x158c11e80b504d2 0x16435c802507a6 0x2452a80030002 0x2bac3c140258046) (w 0x19bc75287990c2e 0x1c2c388867f0be6 0xf4c0008003127a 0x1452a856300b2)) (q (w 0x824337400580b2 0x1ecc3c487d50f3e 0x3c24143829f000a 0x128c2148a270c96) (w 0x2452a8023004a 0x1f92002c00100b2 0x199409b864505da 0x91452a8a710092)))) (q (q (q (w 0x1ecc3c4879f009e 0x1400080590fce 0x84c5b74009806e 0x1ab40668add06ca) (w 0x184c3328669118e 0xf4c07c83a514e2 0x1e32011c059048a 0x8c3c780fd1152)) (q (w 0x14024835d026e 0x240008f63006e 0x26ac340893c8047 0x172a012c05914aa) (w 0x1abc356866515ba 0x3e41d284230a92 0x1e043d180b50ace 0xd7409b87210f4a))) (q (q (w 0x91401280490046 0x3d8c01b8005036a 0x16400483d30002 0x15dc5458b628047) (w 0x90c1248b370ba6 0xc66686ef04ca 0x2e92012c1ab00b2 0x1ab456e82f30426)) (q (w 0x199433488c7122a 0x4dc3db8e4d004a 0xf4c7b180370092 0x1ee424b90bf0e4a) (w 0xe9407c8799000a 0x16400080230f06 0x4dc6c440098012 0x295400c8b9d04d2))))))) (q (q (q (q (q (q (w 0xc01187b90012 0x2601b80050002 0x1c943db8a8f00ad 0x6ac52885030a56) (w 0x7c405a8ddd07a6 0x1914246800100b2 0x340c386895d0e16 0x5a00cc00304d2)) (q (w 0x1e743cf80bd0a06 0x30d46c48a490f4a 0x340c38885f30032 0x29544d5823d04d2) (w 0x289c00080590006 0x3d200bc0050012 0x46b1855b186a 0x2cdc1de8003007e))) (q (q (w 0x48c015401980b2 0x22dc37e86b714ba 0x348a011c059077a 0xa3457280f700ee) (w 0x1e7c09781ab044a 0x17cc0118e2d0f66 0x8c400c88b70e06 0xc01f80010492)) (q (w 0x2c9c02c8b37077a 0x289c51c80170ba6 0xb22002c0050012 0x199475d8645099a) (w 0x11247c787ff1ed6 0x2629c82450356 0x3a1476c892913e1 0x14e400487b70f76)))) (q (q (q (w 0x8e476c40099ec6 0x5e3db87bb1d0a 0x198c357869d00fd 0x9147c740198cca) (w 0x6d400c88a90047 0x11944c58009002e 0x132400589f08013 0x243d387a3016a)) (q (w 0x43400080590006 0xdd414f84651316 0xf343198d15018a 0x2ce41e888d30772) (w 0x28e44c883171ec6 0xd7c00085d30aee 0x260028465019a 0x1edc38880df1d6d))) (q (q (w 0x9a4281804f0b62 0xc52a823d016a 0x2e002800100b2 0x2c55180090955) (w 0x26002835f08ca 0x1ec43ce804f14a9 0x240308391008e 0x119400280010006)) (q (w 0x11c079823c8013 0xc030803709e6 0x42005c0050002 0x4600280010072) (w 0x289c02f82f1125d 0x3e0200cc0050006 0x102459f8d150572 0xa7c4d883750c66))))) (q (q (q (q (w 0x108c1af848f17da 0x39413780191f1e 0x1c0c48a85f30022 0x333c1de82810dfa) (w 0x92400280590006 0x11940058d63166e 0x7a004c0010012 0xa7c1ba8077184a)) (q (w 0x3e3c24784d717da 0xef414087030be6 0x402c80030492 0x132422487a68017) (w 0xbb43d3401f9d0a 0x1aec17286490f76 0x7e00f84430d66 0x191434e80eb1265))) (q (q (w 0x91401186650cc6 0x7c3db87a30ffe 0x34540628375053e 0x2ce41dc83cd0c66) (w 0x5f44c888d31962 0x2cdc06685d30aee 0x9bc01b84f30016 0xc1af80e50032)) (q (w 0x3d8c00284650002 0x14f429a80010032 0x158452a80110a7e 0x42004c00908ca) (w 0x2e00482db08ca 0x3c4ac8a572189 0x158402f850304d2 0xc00d800b14aa)))) (q (q (q (w 0x2416d835f00b2 0xe72004c0050002 0x373c16685890416 0xd7c2188579107e) (w 0x19bc52b82608017 0x29541ea8a5500b2 0x2c086800f00b2 0x3a41af800100b2)) (q (w 0x2e0028517006e 0x2a40e986630cdd 0x2cdc2ed824910e6 0x16428b8f630016) (w 0xc52a80050002 0x2c9a005c009164e 0x15b463d40098012 0x153c6788aa101da))) (q (q (w 0xb3c16680a7014a 0x1a1c08085d10b9e 0x24084810712b6 0x89a002c0050016) (w 0x176c11a83910132 0x8f41af856f0aea 0x145948a550aca 0x89a004c0030002)) (q (w 0x8f400484a70952 0x40018a550aca 0x2862004c0051652 0x2a2c6f286c90c52) (w 0x412412e850f0386 0x99c2b98317046a 0x12a46b185d30aee 0x145948001094e)))))) (q (q (q (q (q (w 0x358a005c00901ca 0x15d4551823505be 0x1400080030016 0xd7c064400b8012) (w 0x196c2118c68801f 0x1dc3d287a306ea 0xef457282df170e 0x2cdc0458d8d0492)) (q (w 0x316402c80030ba6 0x3b5c133835f0016 0x145948009001e 0x58c3d140118002) (w 0x25e437586fd0026 0x9241de828118aa 0x164000826718b2 0x660028b290ad2))) (q (q (w 0x2ca412286eb145d 0x2a2c3dd401f800a 0x2efc3cc824302d6 0x6459b8577003e) (w 0x3b5c133800b18b2 0x29645948009001e 0x442b982350166 0x1e9200fc001000a)) (q (w 0x7c3dc87fd0c76 0x99c76b801114b2 0x2ca4004800b001e 0x26000800518b2) (w 0x80452a90d90219 0x195c1768b371fe2 0x1984322864f03a6 0x16452486650cc6)))) (q (q (q (w 0x86c12282670012 0x2e59380051652 0x29542bb805d166d 0x256c04683d11e76) (w 0x36e41668a171bb2 0xdd41dc8021001a 0x41b983e11fea 0xd7c00480051652)) (q (w 0x13241f4400d80b2 0x174c464810d0f4e 0x3fc41c08a55166e 0x257432b882f0dfa) (w 0x2ca432386410c8a 0x3e02c8009000a 0x3fac03b800d02b9 0x1ae405a87a3001e))) (q (q (w 0x91410d800b164e 0x40028c591652 0x924050400b8012 0x360028b2904ce) (w 0x2c007c0011451 0x188430680908017 0x31bc0a08129178e 0x198c11d8a6316da)) (q (w 0x74c1de87610c9a 0x462c80590ab6 0x2ca410d824504ce 0x3dec8864011800a) (w 0xdbc5e183cd0b2e 0xb841c2807d0036 0x30f41668011166e 0x21cc25184291fc2))))) (q (q (q (q (w 0xdec00280010006 0x2c21e835f0012 0x3c72005cb27001e 0x91431a80150426) (w 0x316476b8151111a 0x2954133835f0002 0x241bd846500de 0x260028b290016)) (q (w 0x1400080030ae1 0x15404e400b8012 0x3d72007c009000a 0x108c34f86bf0596) (w 0x2d43d1872106ba 0x208c27e86eb0f3e 0x40e454583eb0486 0x174c2bb800f013a))) (q (q (w 0x4004800318b2 0x14594856908ca 0x640788f70801f 0x3a5c52e86631dae) (w 0x156c1de81d306ba 0x36340b88249007e 0x11942b4800f166e 0x140018b2900b2)) (q (w 0x2c9c007c0010012 0xee44908642802b 0x3a1c59c86b907a6 0x15dc6718a33021a) (w 0x74c3568b370ba6 0x1402c86630cd2 0x6600a80010012 0x91400c8b6d145d)))) (q (q (q (w 0x5a00cc0051652 0x43459c8ab50772 0x2cdc2e9857719c6 0x1edc4bb8799001a) (w 0x3b5c00c87251442 0x2400280031652 0x1eca006c0150002 0x1a9c7b88b750022)) (q (w 0x7426380c70cc6 0xab4124803f077a 0x3c242e98287166e 0x104251842910e6) (w 0x3c00a800d087a 0x1400080590006 0xc541b1400d8012 0x17cc1db88d907f6))) (q (q (w 0x1c44009879f0d3a 0x3cec528870b0e12 0x1641ea888f1812 0x295400489ad18b2) (w 0x3400580070a72 0x40028b291dae 0x1042518488800f 0x1c5108151123a)) (w 0x316459480031dae 0x29540048001000a 0x3801a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2039989),(1,2040037),(2,2039991),(4,2040023),(5,17047691380),(6,2089209),(44,2039904),(90,125356406120488),(248,1026938374865199190),(455,13577258555141861482500),(469,1720444883154165815),(761,3547457),(1198,3481969),(1238,139652339515511),(1295,248),(1320,572022030170759209),(1322,2080894),(1428,1490998),(1462,175925887426601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1866953 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x17cc5b68247071d 0x1c4439287b712ba 0xf4c1d58a510e1a 0x2c00181f1016a) (w 0x1640068a55135a 0x2400080051652 0x143e 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h32 h33 h39 h45 h56 h60 h64 h84 h106 h108 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u109 := (R u45 Z2276 45)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z4150 u60 60),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1348,(R Z2458 u64 64),Z3382⟩,⟨(R u106 Z457 106),(R u32 Z1601 32),Z2639,Z3656⟩,⟨Z778,Z1852,(R u56 Z2808 56),Z3878⟩,⟨(R u6 Z1074 6),Z2181,Z3176,(R Z4015 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1381 32),Z2488,Z3488⟩,⟨Z512,Z1705,(R u56 Z2666 56),Z3737⟩,⟨Z858,(R u70 Z1944 70),(R u56 Z2862 56),(R Z3905 u84 84)⟩,⟨(R u71 Z1156 71),(R Z2222 u123 123),(R Z3206 u122 122),(R Z4040 u84 84)⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u29 Z1450 29) u61 61),Z2560,Z3563⟩,⟨Z552,Z1774,Z2750,Z3787⟩,⟨(R (R Z921 u17 17) u23 23),Z2005,(R u57 Z2922 57),Z3940⟩,⟨(R u121 Z1258 121),(R u106 Z2366 106),Z3246,Z4062⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1530 u93 93) u96 96),(R Z2592 u122 122),Z3614⟩,⟨(R u70 Z676 70),Z1820,Z2770,Z3835⟩,⟨Z976,(R u121 (R u106 Z2098 106) 121),(R u57 Z3010 57),Z3978⟩,⟨Z1309,Z2416,Z3319,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1359,Z2463,Z3412⟩,⟨(R u106 Z466 106),(R (R u32 Z1611 32) u64 64),(R Z2645 u123 123),Z3663⟩,⟨(R Z791 u96 96),(R (R Z1903 u69 69) u109 109),Z2844,Z3882⟩,⟨(R u70 Z1100 70),Z2192,(R (R Z3181 u61 61) u64 64),Z4022⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1389,(R u121 Z2516 121),Z3498⟩,⟨Z521,Z1722,Z2687,Z3760⟩,⟨(R Z868 u17 17),(R u70 Z1950 70),(R (R u56 Z2880 56) u64 64),Z3910⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2241,Z3211,(R (R Z4045 u60 60) u84 84)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 (R u29 Z1485 29) 32),Z2565,Z3570⟩,⟨Z559,Z1780,(R u56 Z2754 56),Z3801⟩,⟨Z939,(R u56 Z2025 56),(R (R u57 Z2929 57) u61 61),Z3947⟩,⟨Z1289,Z2371,(R Z3258 u123 123),Z4070⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u29 Z1538 29) 32),Z2615,Z3618⟩,⟨(R u71 Z717 71),Z1825,Z2786,Z3845⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R u106 Z2148 106),(R u57 Z3014 57),Z3983⟩,⟨(R Z1320 u122 122),(R Z2429 u109 109),Z3328,Z4127⟩⟩⟩,⟨⟨⟨⟨Z35,Z4161,Z35,Z35⟩,(R Z1371 u123 123),Z2475,Z3432⟩,⟨(R (R Z496 u9 9) u15 15),(R u65 Z1673 65),Z2650,Z3718⟩,⟨(R u65 Z828 65),(R u6 Z1915 6),Z2849,Z3886⟩,⟨(R u71 Z1142 71),Z2196,Z3186,Z4027⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1411,(R u121 Z2525 121),Z3509⟩,⟨Z526,Z1731,Z2710,Z3764⟩,⟨Z880,(R u71 Z1993 71),(R (R u56 Z2884 56) u64 64),Z3925⟩,⟨Z1216,(R u45 (R u13 Z2280 13) 45),(R (R Z3233 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1492 32),Z2571,Z3577⟩,⟨(R Z575 u108 108),Z1794,Z2758,Z3826⟩,⟨(R Z949 u84 84),Z2048,(R u121 Z2942 121),Z3959⟩,⟨Z1293,Z2382,(R Z3263 u123 123),Z4075⟩⟩,⟨⟨(R u65 Z408 65),Z1579,Z2619,Z3633⟩,⟨(R u71 Z730 71),Z1835,Z2797,Z3861⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3100 u122 122) u123 123),Z3995⟩,⟨Z1336,(R Z2434 u109 109),Z3337,Z4140⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1375,(R Z2483 u108 108),Z3437⟩,⟨Z504,(R u65 Z1682 65),Z2657,Z3724⟩,⟨(R u65 Z835 65),(R u6 Z1925 6),(R Z2855 u120 120),Z3899⟩,⟨(R u71 Z1150 71),(R (R Z2217 u108 108) u123 123),Z3199,(R Z4032 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),(R u29 Z1430 29),(R u121 Z2532 121),Z3515⟩,⟨Z534,Z1746,Z2730,Z3780⟩,⟨(R Z895 u84 84),(R u71 Z2000 71),(R u57 Z2917 57),Z3935⟩,⟨(R u121 Z1246 121),Z2329,Z3239,Z4057⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1525,Z2586,Z3591⟩,⟨(R Z579 u108 108),Z1798,(R u56 Z2765 56),Z3830⟩,⟨Z972,(R Z2063 u120 120),(R u57 Z2951 57),Z3969⟩,⟨Z1298,(R u45 Z2394 45),Z3302,Z4106⟩⟩,⟨⟨(R (R (R Z443 u9 9) u14 14) u42 42),(R (R Z1584 u93 93) u96 96),Z2626,Z3651⟩,⟨(R u32 Z758 32),(R Z1847 u108 108),(R Z2803 u120 120),Z3874⟩,⟨(R u6 Z1067 6),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3136 121),Z4005⟩,⟨Z1344,Z2444,Z3373,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1353,(R Z2459 u64 64),Z3384⟩,⟨Z459,(R u32 Z1608 32),(R Z2641 u123 123),Z3658⟩,⟨(R Z786 u96 96),(R u45 Z1860 45),(R u56 Z2811 56),Z3879⟩,⟨(R u70 Z1089 70),Z2183,Z3177,Z4016⟩⟩,⟨⟨Z88,Z1383,(R u57 Z2490 57),Z3489⟩,⟨Z513,(R (R Z1715 u33 33) u42 42),Z2675,Z3756⟩,⟨Z860,(R u70 Z1946 70),(R u56 Z2863 56),(R Z3906 u84 84)⟩,⟨Z1158,Z2228,(R Z3207 u122 122),(R Z4041 u84 84)⟩⟩,⟨⟨(R u70 Z277 70),Z1481,Z2562,Z3564⟩,⟨Z553,Z1775,Z2751,Z3789⟩,⟨(R (R Z924 u17 17) u23 23),Z2011,(R u57 Z2926 57),Z3941⟩,⟨(R Z1263 u93 93),(R u106 Z2367 106),Z3247,Z4065⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1531 u93 93) u96 96),(R Z2593 u122 122),Z3615⟩,⟨(R u70 Z677 70),Z1822,Z2771,Z3837⟩,⟨Z977,(R u121 (R u106 Z2100 106) 121),(R u57 Z3011 57),Z3979⟩,⟨(R Z1317 u122 122),Z2418,Z3320,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1362,Z2464,Z3415⟩,⟨Z468,(R (R u32 Z1612 32) u64 64),(R Z2646 u123 123),Z3689⟩,⟨(R u65 Z821 65),Z1905,Z2845,Z3883⟩,⟨(R u70 Z1102 70),Z2193,(R (R Z3182 u61 61) u64 64),Z4024⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1392 32),(R u121 Z2519 121),Z3500⟩,⟨Z522,(R u106 Z1724 106),(R (R Z2696 u84 84) u120 120),Z3761⟩,⟨(R Z870 u17 17),(R u70 Z1951 70),(R (R u56 Z2881 56) u64 64),Z3915⟩,⟨(R u56 (R u32 Z1181 32) 56),(R (R Z2246 u42 42) u60 60),Z3228,(R Z4046 u84 84)⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R u29 Z1486 29),Z2567,Z3572⟩,⟨Z564,Z1783,(R u56 Z2755 56),Z3803⟩,⟨Z942,(R u56 Z2028 56),(R u121 Z2939 121),Z3949⟩,⟨Z1290,(R u106 Z2372 106),(R Z3259 u123 123),Z4071⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1541 32),Z2616,Z3619⟩,⟨(R u71 Z720 71),Z1828,Z2787,Z3848⟩,⟨Z1034,(R u106 Z2150 106),(R u57 Z3015 57),Z3985⟩,⟨(R Z1321 u122 122),(R Z2430 u109 109),Z3331,(R Z4129 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4165 u60 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1372 u123 123),Z2477,Z3433⟩,⟨(R Z498 u9 9),(R u65 Z1676 65),Z2651,Z3719⟩,⟨(R u65 Z830 65),(R u6 Z1918 6),Z2850,Z3895⟩,⟨(R u71 Z1144 71),Z2207,Z3187,(R Z4029 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1417,(R u121 Z2528 121),Z3510⟩,⟨Z527,(R u106 Z1733 106),Z2712,Z3775⟩,⟨Z889,(R u71 Z1994 71),(R (R u56 Z2885 56) u64 64),Z3927⟩,⟨(R u57 Z1220 57),(R u45 (R u13 Z2285 13) 45),(R (R Z3234 u61 61) u64 64),Z4053⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1494 32),Z2579,Z3578⟩,⟨(R Z576 u108 108),Z1795,Z2760,Z3827⟩,⟨Z952,(R Z2060 u120 120),(R u121 Z2943 121),Z3963⟩,⟨Z1294,(R u45 Z2383 45),Z3291,Z4076⟩⟩,⟨⟨(R u65 Z409 65),(R (R Z1581 u93 93) u96 96),Z2620,Z3641⟩,⟨(R u71 Z732 71),Z1837,(R Z2800 u120 120),Z3866⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3999⟩,⟨Z1339,Z2435,Z3339,Z4141⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1376 32),(R Z2484 u108 108),Z3439⟩,⟨Z506,(R u65 Z1684 65),(R u56 Z2659 56),Z3725⟩,⟨Z840,(R u70 Z1938 70),(R Z2856 u120 120),Z3900⟩,⟨(R u71 Z1152 71),(R (R Z2219 u108 108) u123 123),Z3200,(R Z4033 u84 84)⟩⟩,⟨⟨(R u6 Z256 6),(R u29 (R u13 Z1431 13) 29),Z2537,Z3517⟩,⟨Z537,Z1754,Z2747,Z3783⟩,⟨(R Z897 u84 84),(R u71 Z2002 71),(R u57 Z2918 57),Z3937⟩,⟨(R u121 Z1251 121),(R u45 Z2331 45),Z3240,Z4058⟩⟩,⟨⟨Z315,Z1526,(R Z2588 u122 122),Z3593⟩,⟨(R u70 Z670 70),Z1799,(R u56 Z2766 56),Z3831⟩,⟨Z973,Z2064,(R u57 Z2953 57),(R Z3973 u60 60)⟩,⟨Z1301,Z2413,(R (R Z3314 u96 96) u120 120),Z4107⟩⟩,⟨⟨Z450,(R u32 Z1589 32),Z2627,Z3652⟩,⟨(R (R Z761 u14 14) u15 15),(R Z1849 u108 108),(R Z2805 u120 120),Z3875⟩,⟨(R u6 Z1069 6),Z2170,(R u121 Z3142 121),(R Z4009 u60 60)⟩,⟨Z1345,Z2448,Z3375,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1354,(R Z2460 u64 64),Z3385⟩,⟨(R u106 Z460 106),(R (R u32 Z1609 32) u64 64),(R Z2642 u123 123),Z3660⟩,⟨(R Z789 u96 96),(R (R (R Z1875 u5 5) u33 33) u39 39),Z2817,Z3880⟩,⟨(R u70 Z1091 70),Z2188,(R (R Z3179 u61 61) u64 64),Z4017⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1386 32),(R u57 Z2493 57),Z3491⟩,⟨Z516,(R (R Z1718 u33 33) u42 42),Z2676,Z3758⟩,⟨Z863,(R u70 Z1947 70),(R u56 Z2869 56),Z3907⟩,⟨(R u32 Z1174 32),Z2230,(R Z3209 u122 122),(R Z4042 u84 84)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 (R u29 Z1482 29) 32),Z2563,Z3566⟩,⟨Z554,Z1777,Z2752,Z3791⟩,⟨Z935,Z2022,(R u57 Z2927 57),Z3943⟩,⟨Z1269,(R u106 Z2368 106),Z3251,Z4067⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1534,Z2594,Z3616⟩,⟨(R u70 Z679 70),Z1823,Z2784,Z3839⟩,⟨Z1004,(R u121 Z2104 121),(R u57 Z3012 57),(R Z3981 u84 84)⟩,⟨(R Z1318 u122 122),Z2425,Z3322,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4159 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1365,Z2469,Z3422⟩,⟨Z474,(R (R u32 Z1613 32) u64 64),Z2647,Z3690⟩,⟨(R u65 Z824 65),(R u6 Z1909 6),Z2846,Z3884⟩,⟨(R u70 Z1103 70),Z2194,(R Z3183 u61 61),Z4025⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1404,(R u121 Z2522 121),Z3501⟩,⟨Z524,(R u106 Z1727 106),(R (R Z2699 u84 84) u120 120),Z3762⟩,⟨Z876,Z1952,(R u56 Z2882 56),Z3919⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),(R (R Z2247 u42 42) u60 60),Z3231,(R Z4047 u84 84)⟩⟩,⟨⟨(R u71 Z308 71),(R u29 Z1488 29),Z2568,Z3574⟩,⟨Z565,Z1786,(R u56 Z2756 56),Z3805⟩,⟨(R Z945 u84 84),(R Z2033 u39 39),(R u121 Z2940 121),Z3950⟩,⟨Z1291,(R u106 Z2374 106),(R Z3260 u123 123),Z4072⟩⟩,⟨⟨(R u65 Z396 65),(R u29 Z1547 29),Z2617,Z3620⟩,⟨(R u71 Z721 71),Z1829,Z2788,Z3849⟩,⟨Z1037,(R u106 Z2152 106),Z3096,Z3986⟩,⟨Z1322,(R Z2431 u109 109),Z3333,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4166 u60 60),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1373 u123 123),Z2481,Z3434⟩,⟨(R (R Z500 u9 9) u15 15),(R u65 Z1679 65),(R u56 Z2653 56),Z3721⟩,⟨(R u65 Z832 65),(R u6 Z1920 6),(R Z2853 u120 120),Z3896⟩,⟨(R u71 Z1146 71),Z2209,Z3188,Z4030⟩⟩,⟨⟨Z161,(R (R Z1422 u84 84) u96 96),(R u121 Z2529 121),Z3512⟩,⟨Z532,(R u106 Z1736 106),(R Z2721 u61 61),Z3776⟩,⟨(R Z892 u84 84),(R u71 Z1997 71),(R u57 Z2914 57),Z3929⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u45 (R u13 Z2291 13) 45),(R (R Z3235 u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1496 32),Z2580,Z3579⟩,⟨(R Z577 u108 108),Z1796,Z2762,Z3828⟩,⟨Z954,(R Z2061 u120 120),(R u121 Z2944 121),Z3965⟩,⟨Z1295,(R u45 Z2385 45),Z3293,Z4103⟩⟩,⟨⟨(R Z417 u77 77),(R (R Z1582 u93 93) u96 96),Z2623,Z3644⟩,⟨(R Z735 u77 77),Z1841,(R Z2801 u120 120),Z3868⟩,⟨Z1057,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4001⟩,⟨Z1342,Z2436,Z3341,Z4142⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1377,(R Z2486 u108 108),Z3469⟩,⟨Z507,Z1687,(R u56 Z2660 56),Z3733⟩,⟨Z845,(R u70 Z1940 70),(R Z2857 u120 120),Z3901⟩,⟨(R u71 Z1153 71),(R (R Z2220 u108 108) u123 123),Z3204,(R Z4036 u84 84)⟩⟩,⟨⟨(R u6 Z257 6),(R u29 (R u13 Z1436 13) 29),Z2541,Z3519⟩,⟨Z545,(R (R Z1768 u33 33) u39 39),Z2748,Z3784⟩,⟨Z898,(R u71 Z2003 71),(R u57 Z2920 57),Z3938⟩,⟨(R u121 Z1252 121),(R u45 Z2332 45),Z3241,(R Z4060 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1528 u93 93) u96 96),(R Z2589 u122 122),Z3596⟩,⟨(R u70 Z673 70),Z1800,(R u56 Z2767 56),Z3832⟩,⟨Z974,(R u57 (R u45 Z2076 45) 57),(R u57 Z2955 57),Z3975⟩,⟨Z1303,Z2414,Z3317,Z4108⟩⟩,⟨⟨(R u106 Z451 106),(R u32 Z1590 32),Z2630,Z3653⟩,⟨Z766,(R Z1850 u108 108),Z2806,Z3876⟩,⟨(R u6 Z1071 6),Z2177,(R (R Z3155 u93 93) u109 109),Z4011⟩,⟨Z1346,Z2453,Z3378,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1356,(R Z2461 u64 64),Z3390⟩,⟨(R u106 Z463 106),(R (R u32 Z1610 32) u64 64),(R Z2644 u123 123),Z3661⟩,⟨(R Z790 u96 96),(R (R Z1900 u69 69) u109 109),Z2843,Z3881⟩,⟨(R u70 Z1093 70),Z2191,(R (R Z3180 u61 61) u64 64),Z4020⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1387 32),(R u57 Z2499 57),Z3495⟩,⟨Z519,(R u106 Z1721 106),Z2681,Z3759⟩,⟨(R Z866 u17 17),(R u70 Z1949 70),(R u56 Z2875 56),Z3909⟩,⟨(R u56 Z1176 56),Z2232,(R Z3210 u122 122),(R Z4043 u84 84)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 (R u29 Z1483 29) 32),Z2564,Z3568⟩,⟨Z556,Z1778,Z2753,Z3792⟩,⟨Z937,(R u56 Z2023 56),(R u57 Z2928 57),(R Z3945 u84 84)⟩,⟨Z1274,Z2369,Z3253,Z4069⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 (R u29 Z1535 29) 32),Z2613,Z3617⟩,⟨(R Z682 u77 77),Z1824,Z2785,Z3840⟩,⟨(R u29 Z1013 29),(R u121 Z2106 121),(R u57 Z3013 57),(R Z3982 u84 84)⟩,⟨(R Z1319 u122 122),Z2427,Z3327,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1370 u123 123),Z2471,Z3425⟩,⟨Z484,(R u65 Z1670 65),(R u56 Z2648 56),Z3716⟩,⟨(R u65 Z826 65),(R u6 Z1912 6),Z2847,Z3885⟩,⟨Z1105,Z2195,(R Z3184 u64 64),Z4026⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1405,(R u121 Z2523 121),Z3508⟩,⟨Z525,(R u106 Z1730 106),Z2700,Z3763⟩,⟨Z878,(R u71 Z1991 71),(R (R u56 Z2883 56) u64 64),Z3923⟩,⟨(R (R (R Z1215 u84 84) u96 96) u120 120),(R u45 Z2278 45),(R (R Z3232 u61 61) u64 64),Z4048⟩⟩,⟨⟨(R u71 Z309 71),(R u29 Z1490 29),Z2570,Z3575⟩,⟨Z567,Z1789,(R u56 Z2757 56),Z3806⟩,⟨(R Z947 u84 84),Z2042,(R u121 Z2941 121),Z3955⟩,⟨Z1292,(R Z2379 u109 109),(R Z3262 u123 123),(R Z4074 u60 60)⟩⟩,⟨⟨(R u65 Z402 65),Z1578,Z2618,Z3632⟩,⟨(R u71 Z729 71),Z1831,Z2796,Z3854⟩,⟨Z1043,(R u106 Z2161 106),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3991⟩,⟨Z1333,(R Z2432 u109 109),Z3335,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4167,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1374 u123 123),(R Z2482 u108 108),Z3436⟩,⟨Z503,(R u65 Z1681 65),(R u56 Z2654 56),Z3722⟩,⟨(R u65 Z834 65),(R u6 Z1923 6),(R Z2854 u120 120),Z3897⟩,⟨(R u71 Z1148 71),Z2214,Z3198,Z4031⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z1427 u84 84) u96 96),(R u121 Z2531 121),Z3514⟩,⟨Z533,Z1742,(R Z2722 u61 61),Z3778⟩,⟨(R Z894 u84 84),(R u71 Z1999 71),(R u57 Z2916 57),(R Z3933 u60 60)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R (R u45 Z2297 45) u61 61),(R Z3237 u61 61),Z4056⟩⟩,⟨⟨(R u71 Z313 71),Z1499,Z2583,Z3589⟩,⟨(R Z578 u108 108),Z1797,(R u56 Z2764 56),Z3829⟩,⟨Z964,(R Z2062 u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3967⟩,⟨Z1297,Z2388,Z3296,Z4105⟩⟩,⟨⟨Z421,(R (R Z1583 u93 93) u96 96),Z2624,Z3645⟩,⟨Z739,(R Z1846 u108 108),(R Z2802 u120 120),Z3873⟩,⟨(R u6 Z1063 6),(R (R u106 Z2168 106) u122 122),(R u121 Z3132 121),Z4003⟩,⟨Z1343,Z2437,Z3372,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1380 32),(R Z2487 u108 108),Z3470⟩,⟨Z510,Z1693,Z2663,Z3735⟩,⟨Z856,(R u70 Z1941 70),(R u56 Z2860 56),Z3903⟩,⟨(R u71 Z1155 71),(R (R Z2221 u108 108) u123 123),(R Z3205 u122 122),(R Z4038 u84 84)⟩⟩,⟨⟨(R u6 Z260 6),(R u29 (R u13 Z1445 13) 29),Z2559,Z3524⟩,⟨Z551,(R (R Z1772 u33 33) u39 39),Z2749,Z3786⟩,⟨Z907,(R u71 Z2004 71),(R u57 Z2921 57),Z3939⟩,⟨(R u121 Z1257 121),(R u45 Z2337 45),Z3245,Z4061⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1529 u93 93) u96 96),(R Z2591 u122 122),Z3613⟩,⟨(R u70 Z674 70),Z1810,(R u56 Z2768 56),Z3833⟩,⟨Z975,(R u121 (R u106 Z2093 106) 121),(R (R Z2972 u42 42) u60 60),Z3977⟩,⟨Z1307,Z2415,Z3318,Z4111⟩⟩,⟨⟨(R u106 Z454 106),(R u32 Z1595 32),Z2636,Z3654⟩,⟨Z772,(R Z1851 u108 108),(R u56 Z2807 56),Z3877⟩,⟨(R u6 Z1073 6),Z2180,Z3158,Z4013⟩,⟨Z1347,(R Z2456 u64 64),Z3380,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
