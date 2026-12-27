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
private def s1866953 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 12416639157) (lf 1071984270166999206) (lf 3440993)) (node (lf 12147990677) (lf 127007083520195) (lf 140203773485287) (lf 15435874309)) (node (lf 1315079681447600132) (lf 1728595) (lf 141304224653501) (lf 128655075131446)) (node (lf 11879702699) (lf 123710025162911) (lf 3277079) (lf 11879702699))) (node (node (lf 1613957) (lf 8389107765) (lf 16712016101) (lf 3391851)) (node (lf 7896026205551489900678) (lf 99135754527523827993837576) (lf 1657385143260282928) (lf 15033171975)) (node (lf 161635054706694) (lf 1761367) (lf 141304358985919) (lf 16644751446)) (node (lf 434227) (lf 12986944728738332016672) (lf 3375413) (lf 434227))) (node (node (lf 630789) (lf 139650796011678) (lf 9224435015574619766954) (lf 3449251)) (node (lf 828750302635278472) (lf 7315497035) (lf 1728691) (lf 15301640209)) (node (lf 15637880997) (lf 53332287348761) (lf 141304291852512) (lf 138553901154406)) (node (lf 103915996995733) (lf 15772475619) (lf 3350935) (lf 103915996995733))) (node (node (lf 663569) (lf 14161633475) (lf 130307900350669) (lf 3539327)) (node (lf 1318945) (lf 14027448519) (lf 16712007864) (lf 139648178307096)) (node (lf 7315234859) (lf 68725987057741) (lf 3383707) (lf 7315234859)) (node (lf 93696104730989123407855654) (lf 1062977070778040484) (lf 3195211) (lf 93696104730989123407855654)))) (node (node (node (lf 1335443) (lf 12416622745) (lf 1908841) (lf 3539297)) (node (lf 1252047977019793414) (lf 118211393151171) (lf 140203773485231) (lf 17046683653)) (node (lf 12148056227) (lf 1728659) (lf 1153060609606910140) (lf 117661166649416)) (node (lf 11745452199) (lf 140202699579551) (lf 3473689) (lf 11745452199))) (node (node (lf 319495) (lf 103915929829532) (lf 59930564976683) (lf 3375473)) (node (lf 31338296188951) (lf 110514274869385) (lf 958563) (lf 2031623)) (node (lf 15503581351) (lf 103367511432038939215151174) (lf 140204578824415) (lf 126458870415456)) (node (lf 12148170899) (lf 1013431976714698912) (lf 3522869) (lf 12148170899))) (node (node (lf 1679533) (lf 4228259873) (lf 8389501035) (lf 3391869)) (node (lf 14832378013) (lf 7315628109) (lf 7852564533) (lf 16912449553)) (node (lf 1044936279761125512) (lf 1549287205854838808) (lf 3219847) (lf 139653681234026)) (node (lf 846777897163571348) (lf 15772442787) (lf 3473729) (lf 846777897163571348))) (node (node (lf 10134659219) (lf 1459208065542299652) (lf 139104127590605) (lf 139269)) (node (lf 1008894837821472912) (lf 14966972619) (lf 139654890217706) (lf 123157382692916)) (node (lf 4094009381) (lf 139103322218701) (lf 3244301) (lf 4094009381)) (node (lf 100617327796375) (lf 1892455) (lf 3408215) (lf 100617327796375)))) (node (node (node (lf 1089541) (lf 516157) (lf 7047258185) (lf 3457381)) (node (lf 118208171548823) (lf 7896134315035445444742) (lf 1144045712696787118) (lf 1105937)) (node (lf 125906229436579) (lf 14832787605) (lf 2089087) (lf 128656283091016)) (node (lf 16040452263) (lf 1144037465621381278) (lf 3309861) (lf 16040452263))) (node (node (lf 1368199) (lf 1564735) (lf 13355938164705535279146) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 1044949476249747592) (lf 811091) (lf 10200743953)) (node (lf 127005875364007) (lf 103367511432038939215052822) (lf 1153061709118423230) (lf 139653010145376)) (node (lf 1482805) (lf 1859683) (lf 3473719) (lf 1482805))) (node (node (lf 1433759) (lf 1441185969377509408) (lf 8389501029) (lf 3506557)) (node (lf 990895282853224596) (lf 15906480331) (lf 8523800631) (lf 109961363914776)) (node (lf 7181017131) (lf 761931) (lf 3293443) (lf 7181017131)) (node (lf 1499191) (lf 107598678076773038304280612) (lf 3178821) (lf 1499191))) (node (node (lf 945853788350218387) (lf 13758963909) (lf 1067481769849749676) (lf 12080021509)) (node (lf 12013838499) (lf 16040845519) (lf 1711436585662906428) (lf 16644472884)) (node (lf 15906218155) (lf 1135030266232406172) (lf 3211535) (lf 15906218155)) (node (lf 855785096552431766) (lf 108203214755541699262988326) (lf 3539287) (lf 855785096552431766)))) (node (node (node (lf 565253) (lf 499757) (lf 136904835915977) (lf 3457383)) (node (lf 118209782210711) (lf 48933166964805) (lf 7315529777) (lf 12214255623)) (node (lf 125906229502117) (lf 14765670548) (lf 1720444884026638398) (lf 123159664394326)) (node (lf 11879702701) (lf 53332689952801) (lf 3260711) (lf 11879702701))) (node (node (lf 7379382255801213173892) (lf 8523341879) (lf 9224444023324234498250) (lf 3424627)) (node (lf 101715631349911) (lf 181426532745291) (lf 2056403) (lf 12215001142)) (node (lf 12416589991) (lf 122060220809366) (lf 141304359002337) (lf 138553766936676)) (node (lf 93091568025198314593337364) (lf 15504023779) (lf 3359035) (lf 93091568025198314593337364))) (node (node (lf 1187857) (lf 15235326147) (lf 8389500973) (lf 3408255)) (node (lf 12819095703) (lf 14832738501) (lf 141303956185273) (lf 126454038577176)) (node (lf 95669055742114) (lf 1810525) (lf 3449251) (lf 95669055742114)) (node (lf 30239992635415) (lf 130307766132933) (lf 3408201) (lf 30239992635415))) (node (node (lf 10537312403) (lf 1630279) (lf 7449960551) (lf 13422362629)) (node (lf 15235080355) (lf 12396644407632368042000) (lf 141304224768237) (lf 117659958689846)) (node (lf 12684992677) (lf 69825498701911) (lf 3227925) (lf 12684992677)) (node (lf 31339772813337) (lf 131407277777095) (lf 3440987) (lf 31339772813337))))) (node (node (node (node (lf 1204359) (lf 136901614297269) (lf 1044962122311188646) (lf 3473761)) (node (lf 6641530511650192507012) (lf 118211393167559) (lf 131407411994831) (lf 15704342533)) (node (lf 1315106069726666756) (lf 712787) (lf 141304224522429) (lf 16644489270)) (node (lf 11879702695) (lf 140202833862863) (lf 3375385) (lf 11879702695))) (node (node (lf 1105927) (lf 8389107757) (lf 15638241481) (lf 3441003)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 1657385142991847472) (lf 15301640199)) (node (lf 12282290339) (lf 52232775720983) (lf 141304358887647) (lf 138552827412566)) (node (lf 450611) (lf 12986944727638820388896) (lf 3391797) (lf 450611))) (node (node (lf 1207006484530069508) (lf 139650795946142) (lf 9224444022773874507946) (lf 3187075)) (node (lf 828750302635262088) (lf 5436448837) (lf 137454121795762) (lf 15435874321)) (node (lf 15637717129) (lf 48934106505241) (lf 3162371) (lf 139653412798566)) (node (lf 99517816152213) (lf 15504007363) (lf 3375425) (lf 99517816152213))) (node (node (lf 1319057) (lf 8338874188302428700867) (lf 130307900350637) (lf 57349)) (node (lf 6509830169) (lf 14966989007) (lf 17114833147) (lf 100067638165556)) (node (lf 3288703013) (lf 15101305037) (lf 3178761) (lf 3288703013)) (node (lf 93696104730989123407855638) (lf 1044961022799544484) (lf 3391821) (lf 93696104730989123407855638)))) (node (node (node (lf 1597587) (lf 16711622837) (lf 7047274597) (lf 3375461)) (node (lf 10256777044238889312262) (lf 127007486173379) (lf 140203773452495) (lf 17046741118)) (node (lf 15369281699) (lf 14430134467) (lf 1153060609606779068) (lf 123158724870216)) (node (lf 12819226795) (lf 1144037465621446862) (lf 3522841) (lf 12819226795))) (node (node (lf 581639) (lf 138551150149804) (lf 61030076801099) (lf 3408241)) (node (lf 48930482233367) (lf 128107132035271) (lf 958547) (lf 16912449543)) (node (lf 15503646887) (lf 103366625961301253300994070) (lf 140203773386943) (lf 128657893703776)) (node (lf 12282388643) (lf 1153045214564941984) (lf 3359031) (lf 12282388643))) (node (node (lf 918828892453732484) (lf 1441185969646010416) (lf 7315742797) (lf 3416479)) (node (lf 12684861589) (lf 100344827939109294114947140) (lf 1675407238955302964) (lf 17046683665)) (node (lf 1044936280432230536) (lf 6376104011) (lf 3227907) (lf 16913465468)) (node (lf 828761849185206420) (lf 8634112179769926238370) (lf 3506497) (lf 828761849185206420))) (node (node (lf 12013707411) (lf 13490495683) (lf 139104127590573) (lf 1187845)) (node (lf 1008894837687255184) (lf 16040714443) (lf 2072701) (lf 125356405981236)) (node (lf 11879686315) (lf 139103322218653) (lf 3293453) (lf 11879686315)) (node (lf 855785096552530086) (lf 108203214782563847118798918) (lf 3424599) (lf 855785096552530086)))) (node (node (node (lf 73733) (lf 1414164371881738282) (lf 136904835916005) (lf 3359079)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 1144045712428351662) (lf 10200743943)) (node (lf 12148121765) (lf 14161584277) (lf 1720444884563640414) (lf 16644636744)) (node (lf 16040583343) (lf 1843297) (lf 3162407) (lf 16040583343))) (node (node (lf 1630343) (lf 516151) (lf 138004750246123) (lf 3506545)) (node (lf 84628054252200188107210760) (lf 1044949476249731208) (lf 811059) (lf 12080021521)) (node (lf 8486322024707295297670) (lf 103367511432038389123694614) (lf 1153061708313116862) (lf 126459138850916)) (node (lf 33538661834789) (lf 6913040483) (lf 3506487) (lf 33538661834789))) (node (node (lf 1695903) (lf 1441184869865881632) (lf 7315693645) (lf 3539325)) (node (lf 10805829783) (lf 14027432133) (lf 7986798679) (lf 117657945423896)) (node (lf 163834346438699) (lf 6376022091) (lf 3326211) (lf 163834346438699)) (node (lf 31339772698647) (lf 107598382910851810972958756) (lf 3211591) (lf 31339772698647))) (node (node (lf 1220629) (lf 15369576645) (lf 1135037413930401964) (lf 12080685108)) (node (lf 15235063971) (lf 5436448841) (lf 1711436585126035516) (lf 138550545711156)) (node (lf 11879686309) (lf 1826911) (lf 3244303) (lf 11879686309)) (node (lf 855784546461073558) (lf 108203214782563847118569510) (lf 3178841) (lf 855784546461073558)))) (node (node (node (lf 1122437) (lf 1024061) (lf 16712016103) (lf 3506535)) (node (lf 6715326495144419672198) (lf 99135754527527676485877828) (lf 7047094321) (lf 12214919222)) (node (lf 8412526040113556504708) (lf 14094467220) (lf 14093884494345342271550) (lf 125358687682646)) (node (lf 97318457409680) (lf 12986944728738600517712) (lf 3162411) (lf 97318457409680))) (node (node (lf 368657) (lf 140200551833775) (lf 9224444023324234498218) (lf 3473779)) (node (lf 101715631349909) (lf 113263389532354) (lf 2056371) (lf 13422362641)) (node (lf 12416508041) (lf 118211594469526) (lf 141304358969569) (lf 139653278580836)) (node (lf 93091568007182266614972436) (lf 15772459235) (lf 3391803) (lf 93091568007182266614972436))) (node (node (lf 139273) (lf 13624729795) (lf 68726792429645) (lf 3441023)) (node (lf 14966579351) (lf 15906480325) (lf 17181909224) (lf 128653061865496)) (node (lf 128654538793122) (lf 6510321741) (lf 3482023) (lf 128654538793122)) (node (lf 34638307581975) (lf 128108474179749) (lf 3424585) (lf 34638307581975))) (node (node (lf 12147925139) (lf 56630687899719) (lf 8523735147) (lf 14362001413)) (node (lf 12013887651) (lf 123709085573321) (lf 141304224768221) (lf 123157516910646)) (node (lf 15906218149) (lf 8523604055) (lf 3162391) (lf 15906218149)) (node (lf 3825655833) (lf 128108608413863) (lf 3318163) (lf 3825655833))))) (node (node (node (node (lf 1335431) (lf 16711622839) (lf 1071984270166769830) (lf 3490145)) (node (lf 1237015) (lf 127007486189767) (lf 131407411994799) (lf 2031621)) (node (lf 1315106070263537668) (lf 1761491) (lf 139104127525053) (lf 138550679928886)) (node (lf 12819243183) (lf 140202833862815) (lf 3408153) (lf 12819243183))) (node (node (lf 73735) (lf 139100905971885) (lf 16712016073) (lf 3457387)) (node (lf 18143619768341) (lf 99135754527527676485861384) (lf 1657384043480219696) (lf 15435874311)) (node (lf 15503515811) (lf 65426915254295) (lf 141304358887615) (lf 139652339056726)) (node (lf 12282405043) (lf 141302345490653) (lf 3424565) (lf 12282405043))) (node (node (lf 1417373) (lf 4228358193) (lf 1941613) (lf 3219847)) (node (lf 10805813397) (lf 6241787981) (lf 8389566565) (lf 15704342545)) (node (lf 828759099600830600) (lf 53332287234073) (lf 3187075) (lf 16644915306)) (node (lf 101716973625493) (lf 15504007331) (lf 3408193) (lf 101716973625493))) (node (node (lf 1450129) (lf 1613893) (lf 139104127639757) (lf 1105925)) (node (lf 725166411895472272) (lf 16040730831) (lf 16980599019) (lf 109963242962996)) (node (lf 4094042157) (lf 16980386013) (lf 3178765) (lf 4094042157)) (node (lf 93696104703966975552176150) (lf 1062975421309026468) (lf 3178833) (lf 93696104703966975552176150)))) (node (node (node (lf 1597603) (lf 136901614280857) (lf 57731273498697) (lf 3391845)) (node (lf 1252047979033059334) (lf 127008023044291) (lf 140203773452463) (lf 139271)) (node (lf 99517413499043) (lf 14430134419) (lf 1139548160517701820) (lf 125357748158536)) (node (lf 16040452267) (lf 1008928926440472734) (lf 3178789) (lf 16040452267))) (node (node (lf 1122439) (lf 138551150149788) (lf 13355938164705535475786) (lf 3441009)) (node (lf 48932092846103) (lf 128107132035269) (lf 958515) (lf 17046683655)) (node (lf 127005338427555) (lf 103367511432038939215151126) (lf 1153061709118554334) (lf 16644833376)) (node (lf 12282388627) (lf 1153045214564843680) (lf 3408183) (lf 12282388627))) (node (node (lf 18119524358) (lf 1441185969646010400) (lf 7315742765) (lf 3441021)) (node (lf 14832345237) (lf 13758980293) (lf 8523800679) (lf 98966247473176)) (node (lf 1044936280432214152) (lf 778333) (lf 3252619) (lf 17047683198)) (node (lf 846776247694688404) (lf 1876069) (lf 3522881) (lf 846776247694688404))) (node (node (lf 12013723795) (lf 13758931139) (lf 1135037413930598604) (lf 1089553)) (node (lf 11208532131) (lf 14966972615) (lf 1711436585663037532) (lf 126455917625396)) (node (lf 11611234469) (lf 16980353229) (lf 3326221) (lf 11611234469)) (node (lf 855785096552530070) (lf 108203214782563847118798886) (lf 3473751) (lf 855785096552530070)))) (node (node (node (lf 172037) (lf 1548349) (lf 128108608659657) (lf 3408231)) (node (lf 118208171532435) (lf 1646665) (lf 7449976881) (lf 12080021511)) (node (lf 15369347237) (lf 14832672917) (lf 1720444884563640382) (lf 138551887888456)) (node (lf 1450033) (lf 53332690051161) (lf 3211559) (lf 1450033))) (node (node (lf 9740205138888510980100) (lf 1040447) (lf 131407546245323) (lf 3359091)) (node (lf 84628054252200188107194376) (lf 1663051) (lf 13651122103079349665842) (lf 12080783412)) (node (lf 12416508069) (lf 122609976533143) (lf 1148555359906676926) (lf 128658162139236)) (node (lf 93089501971846011145191444) (lf 7181475939) (lf 3522871) (lf 93089501971846011145191444))) (node (node (lf 1695919) (lf 13356277955) (lf 7315693613) (lf 3359103)) (node (lf 12819112095) (lf 14832771277) (lf 7986798647) (lf 123155503644696)) (node (lf 129204361732267) (lf 778315) (lf 3350935) (lf 129204361732267)) (node (lf 65424767508503) (lf 107598678058756990325784612) (lf 3342663) (lf 65424767508503))) (node (node (lf 151734215417860) (lf 15369609413) (lf 1135037413527748780) (lf 12214255621)) (node (lf 11476983971) (lf 6510223437) (lf 14020088509751603462204) (lf 139650057355316)) (node (lf 12685025453) (lf 6510338135) (lf 3326223) (lf 12685025453)) (node (lf 1515577) (lf 108203214782563297027211302) (lf 3359067) (lf 1515577)))) (node (node (node (lf 1220741) (lf 8389107765) (lf 15638257865) (lf 3539303)) (node (lf 7895918115861830975622) (lf 99135164195684672269221896) (lf 1657385143260479568) (lf 13422362631)) (node (lf 1368103) (lf 120960373522580) (lf 14093884494345342271550) (lf 126458199326806)) (node (lf 1466419) (lf 12986944728738600517664) (lf 3195179) (lf 1466419))) (node (node (lf 630801) (lf 140200551833759) (lf 8781713157805590528170) (lf 3342709)) (node (lf 828750302635278484) (lf 128656552321218) (lf 1859795) (lf 14362001425)) (node (lf 15637733513) (lf 122060220711062) (lf 141304224751841) (lf 128658296356966)) (node (lf 93091568025196665124454420) (lf 15369789635) (lf 3440955) (lf 93091568025196665124454420))) (node (node (lf 270353) (lf 14161600707) (lf 68726792429613) (lf 3473791)) (node (lf 14966841503) (lf 15906611405) (lf 140754200363192) (lf 16644243480)) (node (lf 1417261) (lf 8389402717) (lf 3514795) (lf 1417261)) (node (lf 65424633159703) (lf 130307497435301) (lf 3457353) (lf 65424633159703))) (node (node (lf 10537345173) (lf 1468220762355195910) (lf 8523735143) (lf 15033171973)) (node (lf 8338730055520019054755) (lf 123709085556937) (lf 141304224768189) (lf 125356540198966)) (node (lf 15906349229) (lf 123710025162959) (lf 3211543) (lf 15906349229)) (node (lf 3825639449) (lf 127008828350631) (lf 3375457) (lf 3825639449))))) (node (node (node (node (lf 1597575) (lf 136901614297241) (lf 1071983720075411622) (lf 3514795)) (node (lf 47832447000599) (lf 127008023060679) (lf 140203773485263) (lf 16912449541)) (node (lf 11611185315) (lf 1728707) (lf 1153060609606910172) (lf 139650191573046)) (node (lf 16040468655) (lf 140202699579599) (lf 3424537) (lf 16040468655))) (node (node (lf 188423) (lf 139100905971869) (lf 1925227) (lf 3506539)) (node (lf 48929945346069) (lf 128106595147973) (lf 974965) (lf 15704342535)) (node (lf 12282355879) (lf 52232641470535) (lf 141304358756543) (lf 125359358771296)) (node (lf 12148170915) (lf 1153045214564942032) (lf 3473717) (lf 12148170915))) (node (node (lf 1679517) (lf 4228325425) (lf 7315742821) (lf 3375485)) (node (lf 12684894365) (lf 6241755205) (lf 8389566517) (lf 2031633)) (node (lf 1044931881714614408) (lf 1549291054346977304) (lf 3195139) (lf 138554169589866)) (node (lf 846777897163571364) (lf 15772442819) (lf 3440961) (lf 846777897163571364))) (node (node (lf 1712273) (lf 55530505183301) (lf 139104127639725) (lf 1089543)) (node (lf 1008894837821505680) (lf 13893198023) (lf 17114816747) (lf 117659824472116)) (node (lf 7315267629) (lf 15101304989) (lf 3195149) (lf 7315267629)) (node (lf 101717107859607) (lf 1062977070777794724) (lf 3359063) (lf 101717107859607)))) (node (node (node (lf 873787397950718084) (lf 16711622809) (lf 7047274569) (lf 3424613)) (node (lf 118207768879251) (lf 127008023109831) (lf 1076488969238724782) (lf 1187847)) (node (lf 125905692565667) (lf 14832787653) (lf 1153060608667254972) (lf 126457259802696)) (node (lf 12819226791) (lf 1144037465621446814) (lf 3227941) (lf 12819226791))) (node (node (lf 1237127) (lf 138551150084252) (lf 13355938164705535475754) (lf 3457393)) (node (lf 84626873552489231146975240) (lf 128106595131529) (lf 974947) (lf 17046757502)) (node (lf 127005875298467) (lf 103367511405016791359471638) (lf 1153061709118554302) (lf 138553498501216)) (node (lf 819754100241744018) (lf 1153045214430625952) (lf 3424567) (lf 819754100241744018))) (node (node (lf 1302663) (lf 1441185969645944864) (lf 68726792478821) (lf 3473789)) (node (lf 14832607389) (lf 14832738507) (lf 8523800663) (lf 100065759117336)) (node (lf 1400875) (lf 761939) (lf 3285391) (lf 139654889193596)) (node (lf 846777897163456660) (lf 107598678076773038304280644) (lf 3547567) (lf 846777897163456660))) (node (node (lf 14161207443) (lf 15369543875) (lf 1135037413930598572) (lf 10200743941)) (node (lf 11476967587) (lf 16040714439) (lf 1711436585663037500) (lf 128654940913716)) (node (lf 12684992683) (lf 16980353181) (lf 3162383) (lf 12684992683)) (node (lf 828762948696850582) (lf 108202919607636519910162470) (lf 3490135) (lf 828762948696850582)))) (node (node (node (lf 303109) (lf 499765) (lf 15638257893) (lf 3424615)) (node (lf 118209782145171) (lf 44535120453701) (lf 7449747505) (lf 12080701492)) (node (lf 15369412773) (lf 14765670596) (lf 1720444884563509310) (lf 139651399532616)) (node (lf 401453) (lf 53332690051153) (lf 3227943) (lf 401453))) (node (node (lf 13490135177) (lf 8523341879) (lf 138004616011947) (lf 3391859)) (node (lf 101715094462613) (lf 7181279307) (lf 2056419) (lf 12214255633)) (node (lf 15637733541) (lf 122060220809414) (lf 141304359002361) (lf 16644866148)) (node (lf 93091568025198314593337380) (lf 7181492323) (lf 3178809) (lf 93091568025198314593337380))) (node (node (lf 927837191354318982) (lf 13624713411) (lf 8389501005) (lf 3383707)) (node (lf 14966595743) (lf 15906513101) (lf 7986667575) (lf 125354526933016)) (node (lf 129204227498147) (lf 1558297154291384394) (lf 3416479) (lf 129204227498147)) (node (lf 34638307680295) (lf 107598678076773038304034852) (lf 3375433) (lf 34638307680295))) (node (node (lf 10268876947) (lf 8412634141899923931268) (lf 1957999) (lf 12214902838)) (node (lf 12013854883) (lf 6510223433) (lf 14020088509751603462204) (lf 109963377180726)) (node (lf 15906250925) (lf 8523620447) (lf 3178773) (lf 15906250925)) (node (lf 3825655861) (lf 128108608643271) (lf 3391835) (lf 3825655861)))) (node (node (node (lf 1351813) (lf 8389107757) (lf 136904835899593) (lf 3359083)) (node (lf 7896026202252887867526) (lf 99135754491495030974873608) (lf 1657385143260479536) (lf 14362001415)) (node (lf 161631833481222) (lf 14765555860) (lf 141304358985951) (lf 128657222615126)) (node (lf 3691421747) (lf 12986944728738600452128) (lf 3309867) (lf 3691421747))) (node (node (lf 368645) (lf 105015575691422) (lf 9224444023324234301610) (lf 3252619)) (node (lf 828746454143238280) (lf 5167996997) (lf 1859763) (lf 15033171985)) (node (lf 12416491657) (lf 53332287348809) (lf 141304291885280) (lf 16644882534)) (node (lf 93091568025198314593222676) (lf 15369789603) (lf 3522875) (lf 93091568025198314593222676))) (node (node (lf 401425) (lf 15235342531) (lf 139104127639781) (lf 3506559)) (node (lf 999903581619609750) (lf 8707854109071898132676) (lf 17181909176) (lf 138548666662936)) (node (lf 3020251173) (lf 8389369933) (lf 3547567) (lf 3020251173)) (node (lf 93694038668630720082395158) (lf 1062977070778040516) (lf 3490121) (lf 93694038668630720082395158))) (node (node (lf 12147957909) (lf 118210990497987) (lf 69826438324327) (lf 15301640197)) (node (lf 1351717) (lf 941365585509941392) (lf 141304224653533) (lf 126456051843126)) (node (lf 8707709976289488486564) (lf 140202833862871) (lf 3227927) (lf 8707709976289488486564)) (node (lf 1405154423445291032) (lf 1071984270166999238) (lf 3408225) (lf 1405154423445291032))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cfe39b840b0e7d 0x3c3a8c1090395 0x1304183830900fe 0x1d56137831a8ea7) (w 0xcea3abc12b0805 0x49420147598126 0x96412b84388eb7 0x1d7e2ac864c8ebb)) (q (w 0x15c23b0c5710099 0x1d8e02685470c8a 0xcda3b2c4d307d5 0x8842774767850e) (w 0x14523b5c4510ed3 0x1d5a3b6c4d10472 0x1194025476f897e 0x184c1f5446588ce))) (q (q (w 0x1dce32b85aa8ee3 0x10c2a186430ac9 0x150c00047758002 0x15242b347778a8a) (w 0x121c02b45678086 0x10841ef47798912 0x15242a380008ef7 0x1dfe04381e28efb)) (q (w 0x23c0c55b0c21 0x18c430c47638ec6 0x141a3c1c5b10c33 0x11e4394478585a2) (w 0x1da626387688f0f 0x187a3c4c19300ad 0x1e36323878b8cae 0x1e3e092841b0805)))) (q (q (q (w 0x78a3c4c2ef0f11 0x16bc0dc824d014a 0x15842ac85a10b86 0x1e460cf86550cb6) (w 0x1e123c9c3050671 0x14ec26f4785859e 0x73c089804a8f2b 0x834281836f06da)) (q (w 0xecc1e8479780fe 0x1e6e16c804a8f33 0x6da3cec6570c25 0xcea3cfc1a1043a) (w 0xa1c20c8403097a 0x69410181ee8f43 0x1e961b987928f47 0x1323d3c3050675))) (q (q (w 0x1eae2a687a98ae6 0x1eac2cb47ad8afe 0x1eae14384028b2f 0x1ebe2f586410cb5) (w 0x1576150855d0bbd 0x1e9a2efc41309b5 0x1ece33c87b1850e 0x1ed633486630099)) (q (w 0x5c00a82170369 0x15cc3da47b78342 0x1536046857f0a9a 0x6fa2b9c5610b71) (w 0x3a0dac1b5095a 0x199400881ad0356 0x16e629d84da8aff 0x13c23dac3b307a9))))) (q (q (q (q (w 0x195c32a47b986ba 0x11f43c885148f77 0x1a1c34484c70442 0x82c29e853b0ce2) (w 0x38c33e84e109b6 0x131c11087908f7b 0x19c434386890a2a 0x82c29e853b08ee)) (q (w 0xee427084db0802 0x13823dfc0e30cfa 0xec420147c18416 0x184415083d504f2) (w 0x169c2ab855b0bb2 0x5400981bb0b46 0x19c42648019002e 0x19e43df867f0f82))) (q (q (w 0x169e3de86810f42 0xcea308c7bb0bad 0x12d4150830104f2 0x15842ab86350bb2) (w 0x4c1ea860b0c1a 0x137a1eac019002e 0x1a1c10587c38a7a 0xf5426484c50ce2)) (q (w 0xecc071867d0f8b 0x106c33c867f0d02 0x1a142d384250842 0x2140ec81dd03b6) (w 0x19ec08e80ab0152 0x153c2cc811e8b4f 0x169c046c08d0b02 0x10243de454f8cc6)))) (q (q (q (w 0x1efc208867e8b03 0x160434087a10cf2 0x76c3428409023a 0x19ec054808503ba) (w 0x236331808d0a9e 0x47a2a7c55f0b51 0x165e33486630b2e 0x165a2ccc2a10cf1)) (q (w 0xce2046c08d010e 0x169e182859786fe 0x145a2d4c3730671 0xecc1ea47a186ee) (w 0x109421086790cfe 0x6ec33887c10b02 0x7842d585610b42 0x18521eac017002a))) (q (q (w 0x1efe30683ed0aae 0x16821eac1a307a9 0x67c0dd81e10ee6 0x1f023e3c017002a) (w 0xf5434087c98836 0x7821eac7c70ce2 0x104c27047c78346 0x1f3620484e08f97)) (q (w 0xbfa3e7c0e30cf9 0xeac170828705aa 0x14ec1bf83ad067a 0x1f4e20484da8fa3) (w 0x1a2434087d10f9d 0x19ac1ea84d109aa 0xe0419c43d581c2 0x1f5e23e85148fab)))))) (q (q (q (q (q (w 0x7bc2bf828d0edd 0xa4a2bfc12b0836 0xc2c17084db0556 0xdfc1d68339067a) (w 0x8142bf47d98a76 0x198c1ea854c8aff 0x23405580a9010a 0x19fa1eac67b0d0a)) (q (w 0x109421086790f8a 0x160407187bd0cfa 0x2a404286630a9a 0x129c342867b0156) (w 0x2ae1ea84ad0952 0x19c429e84c70d0d 0x106c3e787c109b6 0x155c2d187b68b03))) (q (q (w 0xee420983fe8f7b 0x2ac2c086808f8b 0x1922055c68507aa 0x1f443ec43d58c96) (w 0x38c33e82350d12 0x384042866b0cca 0x2ae05586850cf6 0x13c22c0c46b0095)) (q (w 0x80c0f646498436 0x81426f47cf834a 0x145a3ecc53d0fa3 0x9d402547db86f6) (w 0x1f7e10184de8fbb 0x1454125849509dd 0x156432a85c50c9a 0xfc23f0c5610aae)))) (q (q (q (w 0x9ec1d9865d0c32 0x1a0433f86790fae 0x133c0958421084a 0x1f8e204853b0d12) (w 0x1e8c3f2c20309c2 0x168c3f085a48fcf 0x5411081b50b42 0x1f9c33847e1802e)) (q (w 0x1a2426787e10fcf 0x1a1c3e8867d0a76 0x2a404286850fb2 0x2ac0438675011a) (w 0x1f9a054c0e30cfa 0x1f9e29e8687098e 0x12423482290a1d 0x107c17182ff008e))) (q (q (w 0xd9426d83ab075e 0x1f7c33884c90cfe 0x1f7c338450f8cd6 0x1f9c2878687098e) (w 0x38404280a90d0a 0x2ac0438675011a 0x1a22046c0e30cfa 0x1f4429d80a9846a)) (q (w 0x19d4046867d0d0a 0x23607180ab010e 0x1a12055c5370d09 0x145c1bb867d0a7a) (w 0x384055868881c3 0x12641a8842c8a1f 0xedc12883a1073a 0x15c341848d0d02))))) (q (q (q (q (w 0xe241c3867d0ef2 0x14c423b837306fe 0x19ac33284e30a5e 0x19fc26481ba8933) (w 0x1de610584210ce2 0x5c00a84df09b6 0x1a142c285570b46 0x160c2b086550a1e)) (q (w 0x1f9e10d824c8a1f 0x1fa62c385590b8e 0x1a1a3f5c4b90671 0x7740ed850f0fd2) (w 0x8dc07047e983b2 0x386055868909a2 0x1f1a24cc2330931 0x126434484d1046e))) (q (q (w 0x8cc126449981c2 0x1e9428b47ed8436 0x15642e387ec8f4b 0x1fa424c86870b0e) (w 0x158432a861f0b56 0x156430085c70b06 0x8c43f344998b0e 0x143c3f6c6870fd3)) (q (w 0x15642e381d903ba 0x1f1a287c2310b0e 0x10242cc47ef8462 0xcec26d8279050e) (w 0x13543408685060a 0x38400c80130fde 0x126428787ed0cea 0x16ac32a85c70bba)))) (q (q (q (w 0x16242b085590ab6 0x4c05a85830b0e 0x7ec0468085002a 0x169c33e40e18cea) (w 0x143e21287c08933 0x19f41a2855b8cf2 0x6d433886850a76 0x9342e285570b46)) (q (w 0x5405586870436 0x9322c4c1fb002e 0x170c3388599842e 0x195421285610f82) (w 0x19e43c983730a2e 0x7ec29e867d068a 0x1e923f6c5890d12 0x170c3d2c5610caa))) (q (q (w 0x1fb434387e70fdf 0x7ec2c486890d0a 0xd1421286788b13 0x14c426d837f0cfa) (w 0x82c26f47e789c6 0x168c0da86710fdb 0x86c12685c50aae 0x5434287e70d0e)) (q (w 0x1de23f3c1fb002e 0x1e9400b80150b42 0x7ec34284db09be 0x16243f386890ef3) (w 0x1e4c06e82408b13 0x149c3c942418156 0x19d40fd87e88f4b 0x1fbc33d82410d0e))))))) (q (q (q (q (q (q (w 0x90633d87a50d12 0x109433c83450931 0x1de4344849989b6 0x76c2c482410d0a) (w 0x23404281d903ba 0x76633d80e10cea 0x7762d586570b85 0x68c10d81e1049a)) (q (w 0x78425983f48483 0x196c2ac85af0c2e 0xdcc340851708fa 0x1e9c3c98279050e) (w 0x1a2433e83450cf2 0x1a1a055c0ab0a7a 0x7ec34280ab0482 0x19f41a287b28157))) (q (q (w 0x1a0434286890a76 0x19ec05584d509a2 0x82c33840ab8cea 0x15642d781e1033e) (w 0x137c1b985170cb6 0x90634281fb0f26 0xfd634484990d09 0x13441fa42418482)) (q (w 0x19d433d80ab0482 0x21407081d90466 0x2ae33a867b011a 0xa92070c64b0c19) (w 0x64009840905ee 0x90632585a283b3 0x7442a642a58b8a 0xe72055c6630156)))) (q (q (q (w 0x63c02b43f586ba 0x12662668680831f 0x16122a6c4c70f71 0x4c05a81b50482) (w 0x17f22c2c017002a 0xffa2c4c5130f76 0x143c33845ab850e 0x15842e1824d0442)) (q (w 0x1a1c34485170caa 0x14ec054853d0a76 0x1a1433e86790fa2 0xd041a18323015a) (w 0x2a60438675064a 0x1a1a056c4cf0fb5 0x2b434485370436 0x133c28b4323849a))) (q (q (w 0x85c2c2477986f2 0x171c19187df0ce2 0x158432a85870ab2 0x4c00a80b50b06) (w 0xc8e0958400816b 0xecc23e840b07d9 0x8540e381170cfe 0x19f41bc83f48f4b)) (q (w 0x1f9432a85610bfa 0x16740a947b3823a 0x12cc1db85490426 0x126c02683ed0ae2) (w 0x19f41bc847d0742 0x93c3d986870a7a 0x17f42dd86170f4a 0x15842ab85590b86))))) (q (q (q (q (w 0x198c32a86590cb6 0x133c0fa803f0cd2 0x1a0408e8671034a 0x4ac34087d70256) (w 0x2d40fe86710f46 0x184428a403f899e 0x19e413d847d0542 0x13743408409084a)) (q (w 0x7f433887a30256 0x133c0fa80190026 0xf4c25483d68937 0xf5e1d983f087a7) (w 0x1a0433c867f04f6 0x47409584250842 0xecc1f544b38812 0x126a2b8c47d0a93))) (q (q (w 0x19d405480b5007e 0x21404680ab010e 0x17f41ba83f4807f 0x126e1ba832887eb) (w 0x158430984b30f81 0x4ac34084d307ea 0x19f40fe86710f46 0x2d429b853b0d0e)) (q (w 0x9ec2ae861a87eb 0x134c33c84b38966 0x13743408409084a 0x7f433887a30256) (w 0xfd40fa80190026 0x21405a803f0d12 0x21c33a808d0152 0x8442c2403f8156)))) (q (q (q (w 0x1d7c2d240b583fa 0x1f3c05a86708423 0x19d4042803f0462 0x23405580a9010e) (w 0x23613983de807f 0x2a600c80170f69 0x13c201fc03f0d09 0x2d60df80ab8422)) (q (w 0xa4a0dfc7bb0c15 0x17640ec43f584aa 0x8c408e87e283b3 0x1f3c3d1820309c2) (w 0x161626480a88abb 0x19e434084d30965 0x64009850f0836 0xbdc1d044b38812))) (q (q (w 0x1342aa85748b3b 0x15d613d83ea8aab 0x1a0405481bf0fad 0x1024210841b0cfe) (w 0x19a626882370c23 0x13143d2c4210cfd 0xfc337820d09c2 0xc143cb83188f67)) (q (w 0x137c335801100fe 0x19bc3d98687041a 0x32407347b3807e 0x1e4c05e83190712) (w 0x8343ca807f060a 0x19ac33480bd8d12 0x19bc10684e1010a 0x18423dac7b3007e)))))) (q (q (q (q (q (w 0x2f4042857f0932 0x1ed433a87cf0462 0x83427080850cd6 0x19ec3d9803f0cde) (w 0x15fe3ce860a8933 0xecc23e87bf0151 0x184433f868103b6 0x76e20484210836)) (q (w 0x8c411b87cf0ce9 0x1ed610684e08f67 0x76c3dfc03f0cde 0x19e2192c499064a) (w 0x138433e8425067e 0x21419286750aba 0x126401f866f041a 0x157610684de864b))) (q (q (w 0x1e5433e833f0ab5 0x8342ae83250d12 0xc9624c803f0cde 0x21426787b30c21) (w 0x76224cc4990f7e 0x1a0433c80a901c2 0x108420d850f0cfe 0x1a243ca867d0812)) (q (w 0x19bc10687bf0932 0x179a0ecc325007e 0x1e5c34343258cae 0x1d4c33f8319098a) (w 0x1994008807f0842 0xfc337820d0cd6 0xfc33787b50933 0x19042f541d983b2)))) (q (q (q (w 0x179e3d783288ab7 0xfc33781d90ab9 0x134411b851683b3 0x1a1c11087b88bd7) (w 0xdcc2f586890a6e 0xfc107866e8ea7 0x5c00a80b48f2f 0x19543268752816b)) (q (w 0x16842d285610ab2 0x5c00a819f0376 0x176417b829e8ea7 0xd243db85a30aae) (w 0x22c2bd85450be6 0x102400c80130cc6 0xfc182833b04f2 0x13843a9867b010a))) (q (q (w 0x1e4c3cb81d90ce2 0xa7e33d80850d0a 0x1514334857b0115 0xd1c3ca85f30d12) (w 0x1384331829f0cfa 0xa7e342803f0f2e 0x19e415087bd0bb1 0x138413c8409084a)) (q (w 0x6400983050676 0x21433d8797053e 0xa7e34281d90ce2 0x1382150c3790bd5) (w 0x1dac3d24347884a 0x1a2429b868709c2 0x156432a864d0542 0x6ec2d085a50ac2))))) (q (q (q (q (w 0x19c400b8015033e 0x2d21a4c79703b2 0x2d6343822106ba 0x2140f682310c21) (w 0x19543bc41ed899e 0x6ec2d082350ac2 0x14dc34481ed033a 0x5c00a84e1016a)) (q (w 0x19d43cb81d90ce2 0x8d43f040b58692 0x14ec3438689099e 0xa7c05a867d0a7a) (w 0x2d634281d90ce2 0x83c0f6c42109c1 0x2d4264867f053f 0x764338803f0cde))) (q (q (w 0x83c26f40b58d0a 0x2d401f866f03b3 0x76c05e40b58d0a 0x19bc042866b03aa) (w 0x16dc0ff40bd807e 0x2f4045857b0a8a 0x19c4270803f0cc6 0x19ec34280b503ea)) (q (w 0x2a42bf83f0807f 0x1a0433c83b304f6 0x108420d850f0cfe 0x22e20481d503a6) (w 0x12cc33c833f0cf9 0x8c408e850f0fc6 0x22c33a87cf0f46 0xfc0fa84e1010a)))) (q (q (q (w 0xfe33880b50d0a 0x1382045c7bb0c8d 0x22c27640bd83ea 0x128c123861083a7) (w 0x19f423e84cd05ee 0x1a1c29b853d0d12 0x1564315864d0ed6 0x2a4306860f0aae)) (q (w 0x109433f86810cf2 0x2f420484210836 0xfe05a8685007e 0x126433884c90f49) (w 0x2d4342803f017a 0xfc0fa84de807f 0xf7a01fc685016a 0x18c42ee40b5888a))) (q (q (w 0x75625e831a817b 0x12d20edc28507fd 0x187c31a842d06a6 0x7fe27a86470ac2) (w 0xaea123c3b907c5 0xa1c38943498f0a 0xd4e39b84110e7e 0x126616b82d307bd)) (q (w 0x26a259c12b0295 0x114115454580da 0x8d428c422b845a 0x155e15b8774845b) (w 0xca22d1c15106ae 0x159402145b784f6 0x19ac02c87628acb 0x67c0f140598d1e)))))))) (q (q (q (q (q (q (q (w 0x195c26987708bb3 0x9ec17b849d0c52 0x165432285468bbb 0xdd419645478002) (w 0x183622784ee8be7 0xf3a308c23303c5 0x11fc1f6461f84ce 0x19a617b84a48cc7)) (q (w 0x71a335c2f70939 0x183a347c203034a 0x68c0f147538ebe 0x1dc611981e08ebf) (w 0x1e1626783790a25 0x11fc1f5479588f6 0x157e2af85cc8f2f 0x16722e6c2350f41))) (q (q (w 0xd74276459d81c6 0x1e9610584dc8f43 0x12ca3d9c47b0a25 0x21c19647b7840a) (w 0x192c31b47bd89ae 0x181c2d947bf8bd2 0x56422145b38bde 0x1f8e1e084388fc3)) (q (w 0x196c30bc6410c2d 0x16be32085ae8fcb 0x17ac0f087e78cb6 0xbdc1cd47e9846e) (w 0x1fc6071839c8fdf 0x6da3f9c1a1036d 0xedc1f547f5833e 0x81c06047f788f2)))) (q (q (q (w 0x1fee1ea85fe8ff3 0x19543fec2350a2d 0x13c22b0c6470ac2 0x195c31447ff8116) (w 0x127432ac6551003 0x194c2a781b69007 0x17f619285fc8a9f 0x38c3de8805873a)) (q (w 0x2ae05581b6900f 0x6e2404c78d085d 0x15662ac80730b4a 0x13b2405c5c50499) (w 0xc143b3480d8892 0x18163038604901f 0x78a408c7e703c5 0x1ef411b88138b66))) (q (q (w 0x144a40ac08703f6 0x179e23e827b0bce 0xf8a40bc2350a29 0x20661dc8117082e) (w 0x18ba40dc305066d 0x138c296481d8c62 0x88426384f0903f 0x208e20984009043)) (q (w 0x144a412c4770871 0xcfc3f748278fca 0x15c43f285168fdf 0x130a2b8c40b099a) (w 0x17b2414c25f035e 0xca41f5882b8c32 0x20be30c83ea905b 0x78a2dac5cf0b69))))) (q (q (q (q (w 0x176a418c64d0b5e 0x7dc41845db8c82 0x8dc419c19f1042 0x20be417865c906b) (w 0x183a2c3c6410b0d 0x102c1e7460f8c82 0x20e622784ec906f 0x207a41dc19f0efd)) (q (w 0x134c416483d8a6e 0x12d43df8328905b 0xf3a41fc3030f7f 0x15ba2bfc3eb0afe) (w 0xed439e456f8c86 0x1af43b148418766 0xc62421c67b0d3e 0xc40c74845860a))) (q (q (w 0x18de31b84b4831f 0x12723b8c1a30ee1 0xbdc23c840f0892 0x212606e8242908f) (w 0x212e02380490451 0x4fe0a0813f0565 0xace1b4836b0095 0xda61b7836d0095)) (q (w 0xcba1b5c82f0a29 0x1db2417c0870686 0x3743c9476d9006 0x204c417480381b2) (w 0x12b425584a7010e 0x11c02284709027 0x213609781f288e3 0x213e3a184cf0e39)))) (q (q (q (w 0x214637c84cf0e0d 0x214426884d70e49 0x214e09581ea90a3 0xecc266847d07d9) (w 0x11b4024846e90ab 0x11be1ea862a88db 0x184a42bc49f09de 0x200624e86139002)) (q (w 0xcea42cc42109b9 0x11fc289485b84fe 0x217e04584ee90bb 0x46a430c655093d) (w 0x1cc0dc486381de 0x219e1ea85e890cb 0x7e40f285b30661 0x21a60cf84d7010e))) (q (q (w 0x18be31786310c05 0x15aa435c44909dd 0x14c22b5c0430bf6 0x15bc026486d86fe) (w 0x15be3258620809b 0x18922d2c6410b49 0x95420146218c62 0x38c0fe824c8c4b)) (q (w 0x21be0b5819a8c63 0x40c2a186430b19 0x46a2a1c3b30002 0x8413b411b803e) (w 0x4ce01881328043 0x66a073c06301cd 0xbc04f419b80ca 0x28601780a0813f)))))) (q (q (q (q (q (w 0x26a04ec02f0139 0xcc3c4409b805e 0xb6016803884ef 0x3a201cc06301d5) (w 0x18c07240e980c6 0x7600e808280c7 0xa4a033c06705fd 0xcc14840838066)) (q (w 0x3ae017854481cb 0x21ba148c03307e9 0x5b4431406580ca 0xbfe20f84e08527) (w 0x1e3a009c0130069 0x18417c4035878a 0x9a600c826885f3 0x47a13ec02b04f9))) (q (q (w 0xa4090411f8052 0x40e00b81028243 0x402082c0170209 0x5403a4101802e) (w 0x226013808880eb 0x21321fac4c70f3d 0x102c42a45458356 0x1836262860c8f13)) (q (w 0x150a3c7c4d7105d 0x13143b54543802e 0x1e7e01487628ed7 0x15fa417c0270ec5) (w 0x13443f4457f8766 0x205626b88148fd3 0x23c8c1f90f21 0x1544000454b8a96)))) (q (q (q (w 0x62a980008aa3 0x10a2a9c5690085 0x178c16540438ada 0x15a631d84b48597) (w 0x12d22b6c6350969 0x18f426544b58c72 0x178e30385ee8997 0x16fa2c5c5cf0b15)) (q (w 0x195c2fa45bf8b9e 0x15b632b856c8b9f 0x17da2ddc64b0b75 0x192c16545ef8c96) (w 0x17d632586368597 0x15ea25ac6410969 0x190c2c9457b8c86 0x166e321859a8b27))) (q (q (w 0x15e22f0c6450bc1 0x18fc2c745798c7e 0x152e31f854a8b1f 0x22a8c5fb0aa1) (w 0x170402140018b82 0xbe017800e8087 0x3a2e0c665001d 0xc400740238046)) (q (w 0xce019800e8063 0x3a027c04f001d 0x1a5c00745f78d22 0x181e357800e8bf7) (w 0x15a007c69b001d 0x1402b40038006 0x1e0038056800b 0x4e02d80250025))))) (q (q (q (q (w 0x19200dc01b0059 0x7c149402d8302 0x15e00885c0803f 0x17da011c6670045) (w 0x19cc2fd405b8cda 0x606345860680cb 0x1292007c677001d 0x110a149c39f0c5e)) (q (w 0x13820b8c43902e2 0xb7418f45c18832 0x10e40b8847505b6 0x10e40b884748bef) (w 0xcc01884068bf7 0x1c841a086dc8c0f 0x9b42fd46358e5a 0x33418b45fb84ae))) (q (q (w 0xdc418b46378636 0xaec22146398c6e 0x1c9a07dc00d01f6 0x114439a463b86ba) (w 0x3cc0e3463d8892 0x1caa079c1a70986 0xf0c1ff463f8f0e 0xc1c1e384c28c83)) (q (w 0xe3c029838a8c87 0xf240d384c28717 0x124c1fc833a871f 0xbc41c8805101b6) (w 0xed41e7438b8716 0x210422783ce8c8b 0x195e23c842c8c97 0x1ff42f584cd0dfd)))) (q (q (q (w 0x19ce1ae872a8ccb 0x198e1db84cd0cc5 0x19de36c88470da1 0x1a2e019802f0675) (w 0x1a46221817102b1 0x3f2096c12d080d 0xf9234bc18d0322 0x21c198469b84ea)) (q (w 0x8cc10d824a8d5f 0xb8c17682b08f0f 0xe1c1c480068563 0x21561ae872c909b) (w 0x1c92431c155087d 0x1c62437c73106ea 0x21be437837706f6 0x1a1635486850ec5))) (q (q (w 0xdd437348718d8e 0x196243ac6e910e7 0x1acc3b148778bea 0x15da338c6710d2a) (w 0x1342e845778eee 0x1c9c1ba871a8ba3 0x1cb41ba872090f3 0x18402e83a090f7)) (q (w 0x21fe20c84da90fb 0x137a151c2f70545 0x15dc03a4881840e 0xc1c13782628aef) (w 0x15de2bb81b884c7 0x78a441c2ef01c9 0x9ec41648858472 0x5960b28774910f))))))) (q (q (q (q (q (q (w 0x1b2c35686890ec5 0x222e2af86609113 0x136a446c7790c62 0x1ebc289488f883e) (w 0x224e2fe87ee9123 0xe6a3a2c47b0e89 0x5c0dd48958c0a 0xbac1a441bb802a)) (q (w 0xf9421d844104de 0x1394284817902de 0x1c421a4c46b0776 0xda4283489785ee) (w 0xd26272845f0692 0x226630c865d102d 0xce244dc2170371 0x227e182889d8126))) (q (q (w 0xa6614c82970735 0x1dd2450c0e30165 0x1e4a451c6c30d4a 0xe6a452c373010a) (w 0x1422453c2f7068a 0xbd424e48a988ca 0xc01842f588a6 0xa940dc48ab800e)) (q (w 0x78c3d68088915b 0x6ac0d681808f5b 0x22c61198706915f 0x78c28b80850b51) (w 0x5622d4c5ad0cb2 0xeec1f040f581ea 0x22d623d872a9167 0x1bba45bc2790535)))) (q (q (q (w 0x11f437648b988f6 0x19f435087629177 0x18642b448bd8d7e 0x23061378316917f) (w 0xf9a461c273062d 0x1cc42248c584e6 0x1944302839c918f 0x10c34680009193)) (q (w 0x10e182831a8003 0xd74410468d84e6 0xc6425e83e09197 0x233e1648774919b) (w 0x1921a6c34d1041 0x1ad40018007000a 0x1ad6071824c80cb 0x68c44248d18436))) (q (q (w 0x13bc0b0821291a7 0x161c3004161843e 0x94151869c91ab 0xb141ce42a38056) (w 0x112c24e48d78742 0x85c318444b85e6 0x1fe246dc23511b3 0x10642d547f98126)) (q (w 0x15de0fb857691bb 0x233246fc3250bad 0x1cc07f8359088a 0x20843fd839a919b) (w 0xc0418d48e186ba 0x8440dc48e380e6 0x846108882091cb 0xc5a473c5a50371))))) (q (q (q (q (w 0x237c14d48e9860a 0x23ae2af860891bf 0x129422984550ee9 0x9cc0ea83e288a7) (w 0x1fec1d141d5883e 0x1ad611a86b488ab 0x23b612b82cd0041 0x13b2477c21f09dd)) (q (w 0x116427748f18ff6 0x99c3ba421f843e 0x23d622b877491e7 0x9ec1f584b10651) (w 0x9c19748f7867e 0x139445448f98056 0x23ee1b288449153 0xeba47ec44b0ee9))) (q (q (w 0x11a42c048ff818a 0x18402f84a288d3 0x15a63c085688b03 0x24061c0837d1155) (w 0x144c3d9847d0e79 0x20be41781e29207 0x1b0e36186a50ec5 0x1a6433a86b70ec5)) (q (w 0xebc1718066920b 0x95401049078756 0xd8c153c2a71213 0x1d8a485c8450636) (w 0x243634386c90d56 0xb4c26d82ad00cd 0xc7c1d783ab05c6 0x1dd2156c53d06ca)))) (q (q (q (w 0x194a487c6a30d82 0x173c1ab45bf8b7e 0x1a4c3b145cf8c8e 0x244e0af81529223) (w 0x1c6a48ac0690039 0xbb4148491786f6 0x1c01749198676 0x12fc348491b800a)) (q (w 0x33c3ee46918976 0x5223eec3190636 0x13ba48ec12b040a 0xf3c3c0864f02ca) (w 0x127424f82f3052e 0x102c1d98451098a 0x23a20b2c02b08fa 0x13b4132829786b2))) (q (q (w 0x18ac30783d5079e 0x13142c086bd0c5a 0x247e20583b308a2 0x2a4277816911e5) (w 0x183c1ea8799079e 0x1144262862d0c56 0x23ce015840b0766 0x193c28a824509dd)) (q (w 0x2a430587810f76 0x1314479849f02ca 0x11f4266840b08a2 0x59613d847d123e) (w 0x15ac2c887690201 0x13bc2c08169058e 0x1e641e780a909da 0x197430783d5103a)))))) (q (q (q (q (q (w 0x1144262865b0cb2 0x23ce23e840b0766 0xb0c13e837905f1 0xb141cb82f88587) (w 0xf3c3c0864f09da 0x15542f285d50586 0x13142c0849d009a 0xac20583b308a2)) (q (w 0x1334479851302ca 0xac3ba42c388fa 0x1acc10181ea858b 0x6740eb81b30d6e) (w 0x9f419384b50d8e 0x5a4162877d0ba6 0x13b4277811d058e 0x1e641e780a90f12))) (q (q (w 0x18ac307861707aa 0xac0b282c30c5a 0x102c1d98451098a 0x23cc28a82310a26) (w 0x127a0b2c47d099a 0xf5431684ef048a 0x5941f586150c2e 0x133423e88f30a2a)) (q (w 0x114426283b30816 0x5a62b483ce82cb 0xab20d9c2bf04d1 0x18a0ebc0c70196) (w 0x9161d383af01ae 0x5f40eb804b05ae 0x75e1b285070a16 0x1314134c21b09dd)))) (q (q (q (w 0x384315427d88a2 0x67c4188768855b 0x45c1f042bf846e 0xb162fa85ac8587) (w 0xb5e26482730e75 0x141c11282270f35 0x89c02542f98a12 0x1fc0e44327844a)) (q (w 0x118c230804a8aab 0x160623c87648ad3 0x39a2dbc4d30b6d 0x23ac12640d781ae) (w 0x15b62b686468ba7 0xe322eac8f10fdd 0x34c07345e585e2 0x1dfa3b2c0c3017e))) (q (q (w 0x443b1479b89ae 0x2052008c66d0cce 0xedc2c0466786f6 0x14c041458184f6) (w 0x60c0cd466d81d6 0x1eb240ac149029a 0x8dc0f047738ee6 0x20c61ba87ee8f5b)) (q (w 0x13ba478c4b90a59 0x1382479c4c711ca 0x11ec28a491f8836 0x7dc11985989243) (w 0x248e110824a8b33 0x24962e283d51041 0x1dd2493c0851065 0x151c090492982be))))) (q (q (q (q (w 0x24ae1ea85c48a8f 0x66a496c7bb102d 0x106c48e492f830a 0x17561ba85d4923b) (w 0xcb22f9c3030be5 0x7ca498c30306f6 0x14f426d49338132 0x84610883f4926b)) (q (w 0x1d8a27bc22109ed 0x8e011805b00ae 0x1e6202bc16d02b1 0xb3415d405b88a2) (w 0xb361bd851282db 0x11923ccc2db0041 0x4402544658022 0xace00882b28097))) (q (q (w 0x181a1b4c01106d1 0x4401946078022 0x1a2e008868a8067 0xba018c0110061) (w 0x44027402f8022 0xd260088348809f 0x75a455c0111155 0x443ee41d78022)) (q (w 0x22a600888a88fbb 0x11a22b4c0110ad1 0x4448d44698022 0x240600889009237) (w 0xbe2193c011064d 0x65c3ba40118022 0x24de02c836885f3 0x20b449cc4790ddd)))) (q (q (q (w 0x1b94373840f04f6 0x24f6065801c9277 0x24fe0cf81f703c1 0x6600c801707a5) (w 0x203c3d880db0135 0xc003800e87a7 0x187a007c6b9000a 0x100222dc4c508b6)) (q (w 0x89c285461f8252 0x12a35cc4e508ca 0x221a4a0c2dd019e 0x5f402549438686) (w 0xf8c06582db128b 0x251e0e581c707c2 0x25124a4c1a7077e 0x25160e581c70196))) (q (q (w 0x10b24a5c4cd0a29 0x1fc18c494d888e 0x1bc03684c2929f 0xc0c43b87da80df) (w 0x17d42d6877e8fb7 0x254612c802090ef 0xf3c3c0864f09d9 0x254e495824c8f03)) (q (w 0x255630c865d0f09 0x15fa3c0c4510f01 0x14e4285457f888e 0x97e12f808292af) (w 0x1dfa3abc4170ead 0x99405a477f846e 0x11640cb849e816b 0x256610384e088b3))))))))) (q (q (q (q (q (q (q (q (w 0x16da2fdc26f0bf5 0x6e24adc30306f6 0x25762638221033e 0xfb24afc25b0105) (w 0x1f9428d49618766 0x2596005801c92c7 0x7922f9c3410be5 0x8cc3af4967833e)) (q (w 0x25a609181ea8ebf 0x25ae42280690f25 0x25b603f82090395 0x724b7c21d11e5) (w 0x98415d49718012 0x25ce18284c284c3 0x8843fac1f70fe9 0x81c17f4975898e))) (q (q (w 0x22ae00288aa92ef 0x181a0c7c059031d 0x1640018007000a 0x3bc02b41db83b6) (w 0x3be173895e80af 0x98a07ac18901e9 0xf140964189877a 0x98e2678930825b)) (q (w 0x1602303c47f1295 0x131441c4581881e 0x1e5e1db87969073 0x16a357c4d70d5d) (w 0x131c27b405b898a 0x20ee26b883a89ef 0x25323d6c4d10f59 0x1a044514931876a)))) (q (q (q (w 0x192e262864a9147 0x17ea07dc4bf01f5 0x7dc15f425984b2 0x17ee267877e857f) (w 0x23da3bfc02b0ec5 0x13143c048f789a6 0x1e5e26687968f03 0x20ea02dc40b00b5)) (q (w 0x109c325483b83f2 0x3ee25d80fa8c97 0x17ea15fc4d1057d 0xbc0f9494b83f6) (w 0x14001800f0062 0x3e02c8389109a 0xce2455c0591155 0x644455494d8132))) (q (q (w 0x25e606c827692bf 0x1b7a4bdc193091d 0x49c0f5497d8f7a 0x22fe45f87f692ff) (w 0x20da49cc9390dd9 0xc48d48378766 0x8cc468491b80b2 0x1b8c366898183f6)) (q (w 0x14c44bc852c9307 0x36411f498580b2 0x15b62b684ec930f 0x1b8a308c1f70c21) (w 0xf5413449898346 0x1584134498b8cb2 0x2636176818e8ac3 0x205a496c92d0c8d))))) (q (q (q (q (w 0x19c1d3498b9316 0x96e12d82ba931f 0x1924c8c095009d 0x1592032c37d0702) (w 0x99c14d459b8b36 0x65c125499385e6 0x164c2c649958446 0x1bac0b286f28b27)) (q (w 0x26661418336932f 0x1bba4cdc4150801 0x314031499d8892 0x2686005809c933f) (w 0x7ca34bc10b0d2d 0x10743d549a3812e 0x96e173825a8f57 0x134c2c0882b0661))) (q (q (w 0x1e12198c27b0686 0x1e1630c865d08fa 0x18dc16e817b0095 0x9cc46183df07c6) (w 0x1ae4283482b80b2 0x62c0ac46b980b2 0x10e40c681588317 0x1c01141598882)) (q (w 0x1e224d2c0590006 0x258e266847d12c6 0x133428d87e512c1 0x269e19f85b692c3) (w 0x1641b183670095 0xcbe46f832e9353 0x1e4c46fc0690135 0x11be237849c9357)))) (q (q (q (w 0x7bc20189790801 0x119421d497980b2 0x24ac13449ad80b2 0x26c6067822e935f) (w 0x35419e82ab0759 0x14b40c9823f130e 0x78a4c3c37f10da 0x1e0e26a87f70f06)) (q (w 0xeac1d682d500cd 0x11f4207836a9367 0x22121b5c4a9094e 0x251a442c4ad094e) (w 0x11ca4a3c059022e 0x7321b4c05906d2 0x130418c49b582f6 0x1fc06380c90aaa))) (q (q (w 0x72c084802e936f 0x26e626083070612 0x26ee18183750b6d 0x10124dec0ad0e9d) (w 0x16423249bf850a 0x12e02c804a88cb 0x6a13bc05904ed 0x164159401b80b2)) (q (w 0x213602c884c8567 0xa003c059000d 0x164002400380b2 0xd2602c8348800b) (w 0x1f720ebc05903ad 0x16445447dd80b2 0x15a602c85689153 0x2402234c05908d1)))))) (q (q (q (q (q (w 0x164193490180b2 0x4602c8010864f 0x25124a4c0591291 0x1644a0494580b2) (w 0x131426386ea80b3 0x1efe13d87be9283 0xed4306844f1011 0x12c234869a889f)) (q (w 0x2040e6469b897a 0x11a428649c18982 0x12e40e689c10622 0x89c34d43118982) (w 0x14ba188c311044a 0x220c201469b891a 0xc1442148838802 0x11fc41386629087))) (q (q (w 0x270e08583e28cc7 0x1424283836d064d 0xf64065831e938b 0x81427043d988d2) (w 0x255a4e4c425138f 0x3d24abc36509c6 0x12e425e844302e2 0x20840b388ce9397)) (q (w 0x171c32689230ed2 0x4842c9810282cf 0x32c16d804a8243 0x7ba065c84511d2) (w 0x69c0c045938256 0x3c40a348cf8352 0x16241cf492381ee 0x4860af8120939b)))) (q (q (q (w 0x246a4e7c2830679 0x72a4e8c48b091a 0x26a418c49d38222 0x275e20e840493ab) (w 0x27661e283c3005d 0x11c06280670751 0x12c13a831693b7 0x694100897e93bb)) (q (w 0x139c243853492ff 0x5240b9819a93bf 0xf543dc49e18296 0x278e10d88d10b8a) (w 0x164a009c5630025 0xca2b1c1a50402 0x164e146828f0006 0x27960d2820110a5))) (q (q (w 0x279e24284831235 0x1e00180070301 0x1d5a4f4c28d080d 0x88412647578772) (w 0x24ce11e893293d7 0x27444ec89e9005d 0x24ce49981f31346 0x26fa4f4c28d0065)) (q (w 0xe9418b49bf8916 0x1074140876e93db 0x213409381f08edf 0xc6c31b801c909b) (w 0x27c60d5804e93df 0x6b400181311345 0x24cc19a812c93e7 0x101a096c13103e6))))) (q (q (q (q (w 0x4b425f81ab13d2 0xe241c389f30262 0xee420a882a825b 0x6b40d580228263) (w 0xe241c3891a880f 0x275a20ac80f0f62 0x105c2004933850e 0x1fc02149d78772)) (q (w 0x27ce273853493d3 0xc9c4fac113039d 0x1fc18c82d9126e 0x2d414d49f793d2) (w 0x2d640e80bd093a 0x27ca14dc2651031 0xedc45f49f38902 0xb4c16c83ae917f))) (q (q (w 0xdf4002800693f3 0xbb412f40078702 0x12f41dc833b0672 0x10fc25b843c93f7) (w 0x1bfc42386fa887b 0x1bfa21fc6f70e02 0x1c724fec6f909a6 0x27f64fe84d709aa)) (q (w 0xf3a4ffc3790e4d 0x134c42741bf837e 0x1cd41db87329403 0x133442748419082) (w 0x280e33b86da909f 0x1c72502c3c50985 0x1c6a503c72906f2 0x213c39249ff93fe)))) (q (q (q (w 0x9ec3cb484f9402 0x1cd438d87330e1a 0x1bb446c86d89403 0x16043724a098e52) (w 0x282e37686e70dde 0x1b9c37486f50f0a 0x8ec00247858dda 0x12ec07e4a0d847a)) (q (w 0x133426886fe941f 0x145423e8a069423 0x111c3a34a138a2e 0x283a50ac63d0e72) (w 0x14fc26f4a0f896e 0x1c140438330942f 0x1d1c3a087230dbe 0x13543a143318e2a))) (q (q (w 0x1baa508ca110e0e 0x1241174a198442 0x18f42774a1b808e 0x287e10481c8943b) (w 0x246c04b82890065 0x1bca144c3391036 0x1472510c7390992 0x1b7c23f883b0fce)) (q (w 0x1c1437987230e82 0x2504510447f8e8e 0x288e0d281ca9443 0x1bd211fc055047d) (w 0x1f9430348b99172 0x28964a881588c0f 0x289e39b84c50e95 0x13a514c53f0fbd))))))) (q (q (q (q (q (q (w 0x16fc109404f80e2 0x14b60c9852c8b7f 0x1c5439185810e81 0x8045114a2b8e8e) (w 0x208440686ee9447 0x28be13d836a945b 0x16fe10d85bf1041 0x1bb43728a2f0dcd)) (q (w 0x11243804a2f8dea 0x28ce06c891a9463 0x13e25f83c9009d 0x28d623e847b0e79) (w 0x1c1251bc9830dd1 0x6844c44a398472 0x25c1e4802e9313 0x110251dc33b0986))) (q (q (w 0x1a2a51ec3c902ae 0x1bc251fc33b00d2 0x1ba2378c7370992 0x59437e4a418ed2) (w 0x291608981c69487 0x3f24f8c1ad13e1 0x6342204a47820e 0x1a40174a498872)) (q (w 0x1afa526c3c91497 0x16dc37f487d90fa 0x1ef436d4a4f8dee 0x1ef436c4a518e3e) (w 0x15d43854a538e3a 0x8040e34a558e52 0x267c1d54a57834a 0x296e176808294b3)))) (q (q (q (w 0x205a52ec4070985 0x24b43244a5f88fa 0x24b611986fe8c93 0x1bbc423861307d5) (w 0x131c37286ed0dd2 0x1832309c4a9094e 0x21aa325c64b0ea6 0x8dc37f47538442)) (q (w 0x1124404886a94c3 0x1ecc23d88609013 0x298e11b870090c3 0x1c0a532c5eb0e01) (w 0x213c4814a67846e 0x29a60b784409207 0x1bba535c3b30ae9 0x8d44584a6d9042))) (q (q (w 0x29c606989b294df 0x1452539c7f70e8d 0x9ec39141d383a6 0x219c4104a758e2a) (w 0x299e533874c90cf 0x298253bc81d108d 0x29e628b851308fa 0x29ee10e81a10425)) (q (w 0x127253ec6210cb9 0xfc244bc72b112e 0xf3a53fc02b0052 0x2140584a818592) (w 0x117622e88ee9507 0x25a2477c3270a19 0x59439149698356 0x31406381c8950b))))) (q (q (q (q (w 0x11041758492818f 0x119c0168199135a 0x5e40ba81448333 0x119e2d7894a82eb) (w 0x8240618143039d 0x35406c80c0935b 0x195e1db86568183 0x123e0298051091d)) (q (w 0x1e6a163c2c71501 0x14c11f4a818466 0x2a1e23c871c847f 0x1b6a511c1171445) (w 0x1b6a544c72b01c6 0xf92545c71f0f36 0x26a546c46b021e 0x11bc2764a8f8016))) (q (q (w 0x28d423c87489523 0x130c07c81749527 0x1e0a079c1a701e6 0xb7423a40f983f6) (w 0x2a5e0c38492952b 0x1d3a54cc47d0e75 0x1aec3d44a9b88fa 0x165408f83f104f6)) (q (w 0x6453f854b0efa 0x9a4326860f0c2e 0x47e26984510766 0x1bba2a5c88b11b5) (w 0xca22cac6eb088e 0x83c2704a9d8efe 0x192e206864a953f 0x1842473c8e702cd)))) (q (q (q (w 0x1cc20b3c1670b5e 0x1cbc393872902ca 0x2a8e06980629543 0x2a060d181fb1501) (w 0x86c11989290425 0x15ce13486470ae6 0x59e0d181f702cd 0x1b3a494c1dd1501)) (q (w 0x15c2204aa58466 0x7ec36640579492 0x1ebc1504aa783ee 0x252608889489553) (w 0x2aae46c81dd1075 0x1b42529ca530dfd 0x2ab638586e511b6 0x94a459c45f1165))) (q (q (w 0x162557c05d00be 0x95c0b6405982fa 0x274e0d389d282db 0x2a32003c37f000d) (w 0x13444694a8d877e 0x26ee19f89ba91a7 0xda234bc3bf0d2d 0xee44cd436985ba)) (q (w 0x266618289989337 0x2a4a065c17d0195 0x133442e4a9387d2 0x18460cf861090bb) (w 0x26924b7c1a112dd 0x10444c94005800a 0x269618289f69327 0xf622bac4d30ae9)))))) (q (q (q (q (q (w 0x12f402743d98a0a 0x14162698a6a809f 0x3a22ec4c508b9 0x1334331400f870e) (w 0x276e06689da8cc7 0xa22096c48d0259 0x133c3ed4289860a 0x16fe0d085be8fb7)) (q (w 0x297a481c5111205 0x133c2f349f7899a 0x284e4278a128bcf 0x16a20b3c23702cd) (w 0x27f423f45a989a2 0x15ce0d1857288ff 0x20ba52fc0190ee9 0x6b44d1482f89a6))) (q (q (w 0x1ae627286b8835b 0x2692065c0590195 0xf1c02749a38412 0x10362068504809f) (w 0x75a096c23b0259 0x144450941d78a7a 0x59e26881668a0b 0x6ba2b9c0170ae5)) (q (w 0x1b3a4d2c00b001a 0x117c3a44a1383fa 0x38c4644a6b8e76 0x1ef42d98a809193) (w 0x2ac636b86fd0b67 0x5340a481830265 0x1c12559c1171292 0x2a1438d4a439486)))) (q (q (q (w 0x2a762ad8a9c956b 0x20ba55bc425153d 0x20be0cf823703ee 0xe8428d82490945) (w 0x2ae632d862d0c02 0x207427b83970941 0x94c2e285c907aa 0x115427b43978442)) (q (w 0xd861b082f888ab 0x128a009c0130165 0xe8a250c2f705f2 0x82c4a344f791d6) (w 0x11423945c98842 0x28d428d4473808e 0x239647284f08a37 0x23ae017803103dd))) (q (q (w 0x29e255dc1870295 0xf823ffca110ffe 0x21745314abd822a 0x146e28d8a610a36) (w 0x1c0242ec11507cd 0x176255fc6fd088e 0x181c3cb4ac183ee 0x1ccc33187348c0f)) (q (w 0x1e5e10288588cc7 0x2aca42cc8ab13c1 0x16a2455c4210416 0x26c42d4ab387aa) (w 0x26448d485b8d16 0x243e33f890e9587 0x1a0c35386c50ee9 0x1bb44cb86f4958b))))) (q (q (q (q (w 0x67c0fb88e4932f 0x1c1c52186fe91cb 0xf8c0bd83de9487 0x2b1e207860682f7) (w 0x1b5a564ca350a29 0x1c72565c6d902ca 0x217c28b4ab5956a 0x217e17e82448a2f)) (q (w 0x1b7a566c3b7085d 0x2a9c5094acf9596 0x100417784029427 0x100c4af83fe95a3) (w 0x22d645a873095a7 0x2b56375819f0df9 0x1c2438587950e21 0xc4019840295af))) (q (q (w 0x10b453e85148063 0x63c13b840094fb 0x20ec370418f95a6 0x2b6639286f50e0e) (w 0x1c6c37e883b0dad 0x2b6e1d284da9077 0x60e0c381830801 0x2b7639d84110e2d)) (q (w 0x2b7e17682f107fd 0x39a570c5af1581 0x8342e040c7818e 0x8144bc885281cf) (w 0x121430f4ae38256 0xab6156849c890b 0x136a30fc8010ae9 0x2aac3914801884a)))) (q (q (q (w 0x1cbc38286df0de6 0x2b962fe83a09557 0x260208fc4c5023d 0x6c45549299252) (w 0x1c141198aaa95cf 0x2ba6262871a9557 0x2aea575c0770635 0x190a42cc85912be)) (q (w 0x6be005800d035e 0x19a24afc3bb1055 0x17fc31583a306c2 0x183c02d436185ee) (w 0x239611088e480b7 0x281255dc12b13c1 0xf541b04a058356 0x2bb6094840486c3))) (q (q (w 0x1bea577c12913ad 0x104439b47718ee2 0x2bce2c983fe95e3 0x12c286817907c1) (w 0x103439a4af588d2 0xfc257bc71f0e22 0x9ec3c784b10f3e 0x2bde57b873c95f3)) (q (w 0x87e10f892b1329 0x2bee38c840d0e4d 0x21ae377886b0de5 0x20ee37e82331075) (w 0x2bf63a383b50e71 0x287257fc2a9028d 0x8a3c6c42d0f1a 0x108c4e14b0180d6)))))))) (q (q (q (q (q (q (q (w 0x1ce42a487409387 0x26d602c89b49607 0x25ba41dc83b0dd5 0x4ac4df4b0583fa) (w 0x2c1e20e8aec937f 0x6740cf81f30dfd 0xf0420d848483e7 0x86610c85669613)) (q (w 0x1c4a225c44b0941 0x494568456795e2 0x38c3684713878a 0x2c2e11986fc95e3) (w 0x275a586c2330e01 0x113424f4b0f8256 0x24b45044b11832e 0x8cc0fb81de9413))) (q (q (w 0x21b6296886c83bf 0x1eca589c4170585 0x6fe1da8447037e 0x3ea3d9c3b90985) (w 0x1b4017891b0912 0xcdc19d83870712 0x148c29280de805f 0x3ee3b486e281bf)) (q (w 0x1b842d785c70c61 0xe82292c6f515b2 0x2be2318c0b111aa 0x83c48f48d5881e) (w 0x8344db80c29237 0xc240c049b78102 0x14fc26d4181860e 0xb9417883ac95f3)))) (q (q (q (w 0x214c0958978962b 0x1c9258bc4bb096e 0x3040634ab5956a 0x31e20d8ae28183) (w 0x50c0f580c10185 0x1fc4b684e1026e 0x1372060c1a5040e 0x1644e240c38836)) (q (w 0x81e11088e6826f 0x2132473c37d139d 0x9e43e2484d8a4e 0x236455b86e0938b) (w 0x20dc2238748939f 0x4e43d587430332 0x13fc109814f02fe 0x149449b850306de))) (q (q (w 0x3fc0398ab70632 0x16942dd81b70372 0x273c2e385c50c1e 0x1cc40fa88b1042e) (w 0x99426d893509c2 0x22bc0ce82730e76 0x130c46786f505ae 0x235209cc42504d6)) (q (w 0x149626a86170ab6 0x24ca3d5c30915d5 0xe4415882f10276 0xf4c3d8880f012a) (w 0x21c2a381e48277 0x14f409d872510a2 0x1d0c2048add1002 0x1ab43448837079e))))) (q (q (q (q (w 0x13241e685af0c1e 0x814383819f0dc2 0x111c1da81f50e9a 0x21c26b85f28563) (w 0x1e4c52d833a87a7 0xc6c4f780690016 0xdb401045f3860a 0x237c04d83190016)) (q (w 0x36c148881a8d13 0xc1434488af80a6 0x235648c8792919f 0x82c10285f3119e) (w 0x137c0ec84210836 0x2466182880109b6 0x18c246ac30511a9 0xd1417b81fd01c6))) (q (q (w 0x1cc438b86e10dea 0x222e44588d88c63 0x8d439486ed0a32 0x24ce11a89608a33) (w 0x28d449985190db1 0x130c27286310cc6 0x46c0a2811d03d2 0x844a8819b001a)) (q (w 0x1cc00e8047008a 0x7a604b80850036 0x18c633189330a31 0x85c39384c90371) (w 0x1ba2331c1fd11b6 0x2ab43318933914e 0x1694302855f12c3 0x1ff432d865f0cc2)))) (q (q (q (w 0x296e51a8519099a 0x6fe26684c9037d 0x85c55788fd0e55 0x24cc00a81fd11b6) (w 0x2074302855f155a 0x1ff432e865f0cc2 0xa428c8a5b099a 0x1b6a28cca350c62)) (q (w 0x1b3436c86d7037e 0x183c41b41bf8a32 0x229c26484470c02 0x1d0c37086f50e92) (w 0x6fc398873b0e2e 0x574261875d033a 0x13ec27f802112a2 0xc641ac836d126e))) (q (q (w 0xe2c1c8805503d2 0x102429e853706e6 0x264132891909b2 0x109420d88d5119e) (w 0x21120dfc3050842 0xa9c023836d003a 0x233c04b81bf1036 0x109420d88d50842)) (q (w 0x1541218968837f 0xce12a82910066 0xe444b480551091 0x7a60d2826d11d6) (w 0x7a41938a450095 0x69429e88450102 0x25c04c8033066e 0x109426c841b11aa)))))) (q (q (q (q (q (w 0xce18289190a6e 0xcc49b85031489 0x235446781bf034a 0x246426c84250842) (w 0x3e438340338836 0x3e63a187491162 0xfac39488a70e1d 0x196c32f86170c0a)) (q (w 0xddc39441bf8cca 0x205c32d861707d6 0xd6407c8a35037e 0x29bc30340f99422) (w 0x3e437086d90db6 0x51413c81991082 0x14406d81331036 0x14f429b808501d6))) (q (q (w 0x3cc31b84210812 0x295c27d83050036 0x29140ce84bf0226 0x17cc48c84d90a06) (w 0x23a449b841b084a 0x29bc2b840eb8066 0x3e637086d90dae 0xa4a0ccca35037d)) (q (w 0x1d2407182f7088e 0x664398873b0e2e 0x56c0bf819501f2 0xe4421c80511082) (w 0xbb41c5827901de 0x3ac3c9833b06e6 0x291452b84bf1422 0x13ec27f80f30226)))) (q (q (q (w 0x17cc1ac89370a06 0xc1400d803311d2 0x1084204853d0a6e 0x106c48c84d9084a) (w 0x6e43b985a08067 0x1c1c264821703ee 0x1b2c39d86f51162 0x3ae4c48a110d5a)) (q (w 0xc140d78a3d0d15 0x56e414868a81e7 0x29843768ac10dfd 0x196c2d7861707d6) (w 0x2144208199902e 0x3404182ed0f26 0x3ac0798a3502b6 0x284420483050642))) (q (q (w 0x13ec07782790a6e 0x12415388e909fe 0x218412489cc81d7 0x2afc37d837705ee) (w 0x145411b8a630dee 0x10c03980ea82b7 0x12405182a70f56 0x99414b82988147)) (q (w 0x185c302864507d6 0x127431686330c1e 0xbdc3a48a93088e 0xba407940eb8766) (w 0x11423284e50722 0x1bd426480ea81e7 0x1cc439d87170e86 0x2afc5318ac081d7))))) (q (q (q (q (w 0x2b020cec595088e 0x1b9437b81af846e 0x6760ce866a837f 0x7a637481af0df5) (w 0x67437581af0df9 0x20740df81e9033b 0x146c32d865d0b5e 0xdcc07980eb146a)) (q (w 0xcdc042808f0122 0x14f418280a30676 0x28e29b8a110812 0xdcc1ca88b71035) (w 0x176c3dd851b02b6 0x67417b862d0c52 0x28d450881bf03d2 0xfac530851481d7))) (q (q (w 0x146c1b9881b04f2 0x16c42d786190cb6 0x284442080eb146a 0x1394425850c81d7) (w 0x111c156883681e7 0x1d2417b8a930992 0x1cec38b87430dea 0xb6c07980eb0e62)) (q (w 0x235403e80850096 0x24dc474884504ca 0x102429e85370146 0x200c09e81f08147) (w 0x18dc06b83910ff2 0x227c3ac88d505da 0xcc4d180a30126 0x108421284d90836)))) (q (q (q (w 0x246429e8537060a 0x17cc46788d48067 0x18440ee89ce8147 0x1cc437a87071162) (w 0x1b8c46d86ce81af 0x157c0f488d301d7 0x3ce32d86610b5e 0x14f41b980d70ffa)) (q (w 0x4f604285371422 0x1bfc37e840b0331 0x205a0adca1111a6 0x56c0ccc5af0cb6) (w 0xf2c431847702b7 0x13fc26180d70762 0x254036800309f6 0x14f4182800912d6))) (q (q (w 0x266404285371422 0x56a001c81b04f2 0x28f442080d7146a 0x7418c84fb09fe) (w 0x284429e83050d16 0xc04280a30a6e 0x96c13c826b0096 0x28c138813d1036)) (q (w 0x130c1e484708007 0x205a04ac36f0a1a 0x35c079ca3501e6 0x254272815b9422) (w 0x237c028819b1246 0x21144b5893d1496 0xaa4001804506de 0x14dc182813d1036))))))) (q (q (q (q (q (q (w 0x9ac0fa89190a7a 0x1f0427082050146 0xe0428033153e 0x198a04ac0eb0df5) (w 0x157c32d85a51312 0x3e450887fd0cc2 0x3ac2b886ea81d7 0x19842af8a6f1412)) (q (w 0x171a075ca110ffa 0x85c4e7804f0ab2 0x1bd445882d70272 0x262427283050e62) (w 0x13c27f84388273 0x4e2027c4e50632 0x28c3d3827901d6 0x13c039879306e6))) (q (q (w 0x124c138825b060a 0x1e4c29e839100a2 0x28c3d382830a6e 0x102c549857e809f) (w 0x1d0c37a874905ae 0x1c9a09cc2650e76 0x28241ce83eb0816 0x18142af831906b2)) (q (w 0x1cc05280a70c2e 0x28d432d865f0cc2 0x4e433280f901d6 0xdcc027884102b6) (w 0xc3d3879304f2 0x28440fa853d060a 0x81405189190a6e 0xcc54f87c109c2)))) (q (q (q (w 0x13e45685988007 0x1c1c07182170992 0x1cc439d86e10dea 0x9e41b9898901d6) (w 0x2c0348a3f0f26 0xc6c4f780730012 0x14f429b83050006 0x7d43e08a9f1232)) (q (w 0xe01984e1040a 0x23a449b84ff10b9 0x1842034c0331232 0x1c1c071859903ba) (w 0x3cc39886e10dea 0x24dc08a88b31422 0x22bc46f40a3810a 0x23540518845014f))) (q (q (w 0x14dc001806904e6 0x1f0454f89190a7a 0xcc270820503ea 0x22cc24889d68007) (w 0x42c389812500a2 0x2af2051ca4b11be 0x66a075c93709fe 0xe44345892300a2)) (q (w 0x11ac27c80790f66 0xee418283e108d2 0x1e434540f384de 0x3cc08a810b0096) (w 0x28c3c9833b05da 0x9d413780eb108a 0x6c18280690772 0x81429e80030276))))) (q (q (q (q (w 0x2a7c48c853709c2 0x2408d40698066 0x28e0238049003a 0x28c01089510c49) (w 0x36c34440a3826a 0x3ae182833b066e 0x3ce532847b0459 0x16bc2af87ad0129)) (q (w 0x2624079865b0cc2 0x166415885c6812b 0x1bd4383874901c6 0x254398873b0dc2) (w 0x4741fe84c309ca 0xe44028819b028e 0x744b5806b06e6 0xa3c01080470092))) (q (q (w 0x99405180eb04aa 0x1f0418288e9108a 0xc09d801b03ea 0x14dc27082050a7a) (w 0x1a40198a9f1232 0xbdc27b8598803b 0x1bd438380e3068a 0x25639887170dc2)) (q (w 0x13443fe88a511a5 0x170c3dd85c70b5e 0x1bec1bb88a68147 0x181405186f70d9e) (w 0x844f740eb8b96 0x206c3c9828d00da 0x1ac4f740f9860a 0xcec14680210636)))) (q (q (q (w 0x3e456f839101b6 0x226a035c3050986 0x1b3436b80f98992 0x197c2d2860512c2) (w 0x25407580f30cb6 0x292c3c983731312 0xf144a8831b00e6 0x13ec03583c10786)) (q (w 0x1a400e835906da 0x7d410280030276 0xcc2708a9f0f82 0xc1448c85370a7a) (w 0x8dc570865a8007 0x85c027401d8bd6 0x14c46f4033833e 0x13ca027c8d50522))) (q (q (w 0x1fc438c40698436 0xb143e3406b8da6 0xa843f38a80812b 0x1c641ae872281d7) (w 0x1bec54086d48273 0x1b5c04386fc8277 0x4f625584c5065a 0x18040adc5af1501)) (q (w 0x1d3a0cec0e3073a 0xf4c36b41af86ee 0x7760228370837f 0xdc20f8c4e70fc5) (w 0x25542ba422d85b2 0xdec18185e68493 0xa4e36782838686 0xf9214bc8950cbd)))))) (q (q (q (q (q (w 0xc1c137831d00b2 0x95c534804a8533 0x16406783c705b2 0x95e10281ec80b3) (w 0xeb4154c0c900c5 0x1a5c56142ad874e 0x6b401881ab0a8a 0x105c1dc8ad1161e)) (q (w 0xc63ab828d0256 0x2b4a0d6c9af0f0d 0x251a158c33501b6 0xb40a242c5834a) (w 0xecc3ed401f803e 0xc6c16c884485af 0xe2e1b28318866b 0x8dc0fb819f040d))) (q (q (w 0xdec4484207898e 0x51a1c8c4cf04c6 0x5dc0cd416b82d6 0x1c342238710872b) (w 0x11961bf886c8797 0xe8e07183450745 0x124626284510f41 0x100e441825d0805)) (q (w 0x1b64394859d0e1d 0x1c041a0819c893b 0x80c0e4419d8db6 0x34607480d089e7) (w 0x8fc29782f10a61 0xbc6558871a81d3 0x1c0224ac49504a5 0x82c17f44f7840a)))) (q (q (q (w 0xbdc1ae8a9089f3 0x14661b2850a89f7 0x9c01489670d31 0x6660cc88d28a37) (w 0x15161c483870009 0x118c12d818b0885 0x96a221c4e708c2 0x10ec21c818b0092)) (q (w 0x27c20c5c4e70886 0x9dc06c81ef051a 0x2c3c018812b0eae 0x8f44df80048063) (w 0x1ebc131423b8476 0x1fc1c5423d815a 0x9de15483a684c7 0x2b2154c8ff0489))) (q (q (w 0x2c1c00243a78fce 0xe1e1c38389050e 0x1b621c4c205123d 0x2442221c6ff1502) (w 0x29022acc66f0d62 0x15c650a8a2d06ba 0x8a21ac43507fd 0xdec391457f8616)) (q (w 0x15424187e08b2b 0x6600c867e8b43 0x16c639d83770e4d 0xf04168825b0869) (w 0x10d61e085a085a3 0x1b6a2d0cadf15a5 0xc622e5c6e108f6 0x12a2edc08106ce))))) (q (q (q (q (w 0xf841ef811904ea 0xc644da83688bcf 0x181e4d489dc86d3 0xac619d82b1066d) (w 0x41e083816b148d 0x8c25e82731385 0x21620b5c309060e 0x1e82312c9e100a2)) (q (w 0x8a2e7c35d0b9e 0xc64460862d80f2 0xbdc1d146078c0e 0x1b3437486e50747) (w 0x18ce317839a8c63 0x6a322c47d0599 0x5943874663868e 0x35a332c7150e1a))) (q (q (w 0x24d410786e1010e 0x109400188510e4a 0x138428789c90e0e 0x224c4dd40d7884a) (w 0x14c02a82428d13 0xa3c56f881a80ab 0x1f406783188487 0x33e186857e80fb)) (q (w 0xce204ac1a30129 0x14f4283428f819e 0x15fe3b4874e861b 0x95c326815b0e0d) (w 0x22cc1f084450afe 0x1c9414f810b0dc2 0x56e1dd83050302 0x2b6442289a90e61)))) (q (q (q (w 0x1c1c53780731302 0x6c40fa82050372 0x1b8410e84c70342 0x16943a7829f03da) (w 0x7e437041818b5e 0x194c2af81808aff 0x118c3a787690c9a 0xf34213844514d6)) (q (w 0x84414f857e8303 0xc641ac836f0e9e 0x42c025802300f2 0x9d413780ff022a) (w 0x1c1c0c083df07c2 0x1e60ad83bb04ae 0x56e00683c51105 0x60625384a914f9))) (q (q (w 0x129c2ba87e50599 0xe14002457f8952 0x174e2e983a28d17 0xe8c071834b0741) (w 0x14bc24785e48d2f 0x179627185370a62 0x1a2a389c2790ead 0x11ac159468b8706)) (q (w 0x8a159c5090a16 0x2052235c1a70352 0x2c4c0a68177022e 0x5361dc820b022e) (w 0x201a14bc2970ff9 0x7ec2e9473186ea 0x3244c745d381c6 0xcf23abc9b3008e)))))))))) (q (q (q (q (q (w 0x14ec1bf88f107f2 0xdec38e433d8b2e 0x14bc06e881e87f3 0x1b9c54086cc8ebb) (w 0x8a3b9c83b0992 0xc0c178407180e2 0x222c2f542f18e36 0x1c6436986e70df2)) (q (w 0x1a0436147ab94de 0x1eb618187248d87 0x1d8a3d7c3030df1 0x1f6e35d86790d3a) (w 0x1b9a04ac2330129 0x35a3f0c6ed09a6 0x198a3f1c8010a6e 0x2a7c331c8ab0416))) (q (q (w 0x36c42d47e58842 0x9fc10283370676 0xc2c006800b068e 0x121c24480048017) (w 0x1cbc1d1871484ff 0x1d5c03147f18dbe 0x2b3c37040639366 0x130425e80c68eaf)) (q (w 0x35606a89b2818f 0xb9413b47f980c6 0x27dc3a04277962a 0xe842fe87bc85cb) (w 0x30e10780c2900f 0x190200ec4d10039 0x82c3a84641851a 0x20560c181468ea3)))) (q (q (q (w 0x1da41108a130a9d 0x12cc0b9811a8a9f 0x281400d881f923a 0x106c1028b17068e) (w 0x1bec1ba86f89053 0x212611b86f49077 0x2a9c36781fd0dc5 0x106c102881e9097)) (q (w 0x8dc1108516903f 0x1cec262874e90a3 0x216e574872290b3 0x2be23b2c07f0ec9) (w 0x3740c7485d8006 0x21861ac88c6831f 0xac2431c821040e 0x23c4ec42b1851a))) (q (q (w 0x21b629b84da811f 0x222e285836f1151 0x23b412c87990871 0x22464db804a8f33) (w 0xeac1d7838300cd 0xeae1b784688707 0x76e002848303b5 0x76a03cc0790de9)) (q (w 0x11f41fc41db890a 0x224e10581ec8907 0x1be244ac3430b65 0x277a44dc37b046e) (w 0x1224345489f847e 0x14ec27385310a5e 0x22b61dd85c89153 0x1bec36a85b30e31))))) (q (q (q (w 0x22de11989e29163 0x13042b480810ea9 0x22b40d381a90046 0x1d561b386068353) (w 0xcb42db80870da1 0x16de4fe8a53149e 0xd74456c3410e61 0x231e38586d10dee)) (q (w 0x1b7a037c06f013d 0x1b8a04fc72f01c6 0x28e43a748cf9092 0x14543c9848291b7) (w 0x21428b87bb06e6 0x1da415f82210c8e 0x15fc3914483898e 0x23ae0b5895e8a2f))) (q (q (w 0xa0c39148f18842 0x1d3c3a087150dbe 0x23fe3b486cc91fb 0x23fc1a187690dc9) (w 0x19642ad83d50b6e 0xdec4fe8a790cb6 0x1be411b84828b6f 0x120e4fe85b70dce)) (w 0x117c22288fd00f2 0xc1418088f10352 0x16de2108257053e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,16980582615),(2,13825851550),(3,1013432526134689918),(5,1121514518205718680),(7,77077249216667869783638070),(8,9445872513899807940789),(9,960726098539779364298474856470),(12,1603406818918072325),(13,13423018121),(14,572008833413980182),(15,8412544058910515183752),(16,1026932878649893058),(17,13020446866),(22,1450155),(23,631420452360492119442897518771),(24,1040457422433878199),(25,4279896856919875518484),(26,136904701427875),(28,123156108116120),(31,188421),(33,14430011540),(37,13691617436),(38,26105479174),(39,569517405213673166895515369621),(42,17047347391),(43,9224435015574619766949),(44,9224430504276464787645),(45,1896084169512755236),(49,77379554490081816876400792),(50,8302039254095782854708),(51,114912791199944),(52,208915598770268),(53,871577495398697195137036648534),(55,9224389968030520770711),(56,7748506307153129291924),(58,18522243093),(60,76775977082551131100840062),(62,115461405778073),(65,1035941177416278210),(68,152837887819799),(69,3137917),(70,1062977070778040521),(71,1040456322921996439),(74,35667591764654508487401510),(77,819742003801809042),(78,963857191877664914),(79,1135030261601239073),(80,963870386419859607),(81,1445773686409199671),(83,569517405213664151447910146197),(84,13134604255219493412869),(85,309520072064585049300930019364),(86,210015244443710),(90,70619943362146549295817617253090271302),(94,3481929),(96,1121519464799969433),(97,140754200354969),(99,136904701534391),(101,15906562237),(103,14430134434),(104,67707963312575267887841428),(106,77379554490081816876671135),(107,1144053410284773502),(111,9482775003194067247254),(112,3416421),(114,963883583378350274),(115,1121523314298626201),(116,1153061709118300342),(117,572010484828921881),(119,126457461932231),(121,1720503712730832990),(122,11544125607),(124,11363649243757330972692),(125,14020345250115876651062),(128,160532187676709),(129,160535408902181),(130,160535408967717),(131,70126036267705661419446408),(141,1026919682631049378),(143,60450903135180878997282870),(144,459422140459180069),(150,9408879931715770310831),(152,127008962658505),(153,1035927981531652258),(155,9445872513898801242293),(156,1135030265761734742),(157,11437990232082212454487),(158,56829121659850904240735695283354796119),(159,936859236566507685),(166,9187523510829869080712),(172,75566571647587285130903714),(173,8560329699376321839267),(176,114859537981681790452383789),(178,69827377815653),(179,314474550939730097970090131460),(180,2393611567964845825529315490037810),(181,15369658569),(182,13826089157),(184,9224444022773874507949),(186,851281496253972616),(189,1044961022799544493),(192,38387711806333064151908414),(193,1044962122311016623),(196,125907638993091),(197,631421359792812173850775642274),(199,8560329705974935437503),(204,4686004479955153903638),(205,11879694508),(206,579410950118638067581067165783),(212,1121526615115604149),(214,4612208495361549328432),(215,1144052852139499615),(217,178125917454405),(218,11363464596172608667668),(221,11363716797751741530117),(223,103371569976950531444891703),(233,314474553264303626418704318526),(234,1121522214786859156),(235,1139548161390157976),(236,17181909145),(237,8671014676765800472734),(238,1135030266232406189),(239,11437229052819841269782),(244,767590530918259750261352038422),(246,16711983288),(248,9408911464061330055370),(249,69520245138269195536343091),(255,170160791926438952717994361940140217565234),(259,314474550939730096870578503684),(264,563000534714720292),(268,1769956439092232196),(271,563013729256931373),(277,16912982196),(278,1135030266232348828),(285,9408884439712504733879),(286,572005537026654230),(287,13893099702),(288,3416373),(289,1044962122311327951),(290,9445746396615687766168),(291,1044962122512498852),(292,314470019275912684102467903561),(299,16711983287),(300,9298285043914112540867),(301,13691871431),(303,1035952722691031239),(304,116012302827723),(305,1139534414877204633),(308,208915598835820),(315,77380071012435476188741784),(318,25502392421),(319,140203773485214),(321,572013783363952665),(324,8191322743263917785246),(327,122060220416150),(328,1035941177416278213),(329,55011733174677818516774966),(331,38387748641266718827282512),(332,8449626706489828999316),(333,127008962420805),(335,16711983257),(336,1720444883154165815),(337,12101964889460054884359),(338,2629941),(339,1049464071194730693),(340,9445746396615687733397),(342,9445746397715199410328),(344,70126220951342273326072003),(345,9445872513899338408124),(351,4686036004052966744086),(353,1062977070778040501),(354,8560320698773063262389),(355,107598678058756990325989453),(357,126034501605920164077453380),(358,1720444884563640407),(360,1067482319874220235),(363,38387674881315869708238898),(370,1720513611556708476),(376,68916667744236112423141464),(378,13577299091390624178253),(380,342300510788829188),(383,136904567234744),(390,9335178538108912935132),(392,1139536613967569060),(401,1071984270166999223),(402,3383639),(403,139101912670389),(407,19608222526330032975485147415493246998),(408,5111746645579737239928076581699678),(410,118211594526868),(414,77078208528447039115813014),(419,16711753912),(420,140754468823269),(422,208915598663733),(425,1117018066343485545),(432,518611098565702115670946869986910216962052),(436,8744810648712001241236),(437,4685999972508376809534),(449,77380661308244735181783200),(451,9408911461311745548489),(452,16711999671),(453,139103322128532),(455,1126029113553232035),(456,572017631721873430),(458,15906250926),(459,2535573579909677812471926071099424),(465,1585320401322975257),(467,170982581657662),(469,139104127590621),(485,1053967670552928328),(489,1540284404713578521),(490,3416445),(491,108203214755541699464314918),(492,1139541013490868413),(506,1387177408465379364),(508,1035945570563047519),(513,70126220951341723637317798),(515,13020618931),(518,13208364209366677250121),(522,1148544913002537134),(538,75566534736074293841854626),(542,1071986469458493610),(543,911194599560998528318778089526),(545,11438017253679976726615),(549,7464199113295060534021025393852420),(551,4612181473217049231402),(553,911155304711952479933169713156),(554,309517654397557393561749987360),(556,1657393389731905581),(557,107599010100150317097787465),(558,208915598712877),(562,9445881521098324631727),(563,15532730515048565719065),(564,139104127590556),(565,13020602547),(566,138554371817700),(567,1715931938416296016),(568,130307833233565),(569,138554371817629),(575,343043510440666782149828685862393736839230),(577,38219645809702541283912236788110688338),(578,1058473471284887727),(583,131407344877727),(584,208915598712929),(586,11806416166660161863712),(588,1044961022799651021),(589,103367511445549738097262662),(590,871579309156577703223611867224),(592,7464199112388107820317429404319748),(601,8560329682882506653832),(602,15532689998597723930674),(613,1837536825540640820),(633,9187325326054764462228),(635,1121524962491711542),(636,136904567234741),(637,37783212003037601944313929),(642,14094348423388057296958),(647,16711753909),(651,5111697096845005181868756937007177),(652,1153060609606820028),(653,11437801045707048001543),(658,1042376646128207530002818924548),(662,9445881521098123108527),(673,463925190397829126),(674,140202699579566),(675,56077710311428),(676,108203214782563847118823494),(677,1724948482781257753),(678,1711436584387575861),(679,3691844252222540107908633405571108),(680,27179139076),(681,1783467236833492996),(682,846777897163571353),(683,3947941025936226435076),(684,1245208),(685,3449175),(686,140754199945369),(687,3547457),(688,4686036009554618974302),(689,127005875413142),(690,1747438439814529028),(691,136354744303721),(692,130307900350620),(693,1823999633479827460),(694,309520677413154768028051324978),(695,3416427),(696,940910600817627900929834459252),(697,309520072654952916702843764742),(698,108202919607636519910301769),(699,6247269378149745373585345316175876),(700,3252501),(701,3186967),(703,38387711806330864860323913),(704,1612347497383649353),(706,13134550211474074542085),(707,3449113),(708,1589840495369896030),(709,3547417),(711,3252517),(713,8523364145386782736542),(714,1135024762365378655),(715,1148541614467727510),(716,175925551865888),(717,1346618072978554884),(718,12986944728738331959321),(720,8560329705974935371934),(721,7017978670445036369236735538806788),(722,3449141),(723,140202833797270),(724,1030031100196445177233518551090),(725,8781695141208057897161),(727,3449143),(728,1144039664710877279),(729,3468384250458863493145),(730,3547447),(731,76775977091559979690533075),(732,140204444549345),(733,3416379),(735,563000535117373482),(736,136904701452472),(740,1121522216464720050),(741,1144042958414012440),(742,210015244697697),(743,37783211994024354704408650),(744,21810511878),(745,29319845655361181729611801),(746,37783211994024354570231881),(748,93696104730989123407880214),(749,123709152469149),(750,272379453477299947441310326857),(751,140754200355045),(752,3219787),(753,3514711),(754,631425893781167082972886253758),(755,8707908163813707784348),(757,210015244501047),(759,3416411),(761,8486470657790595989656),(762,15385116046008047517746),(763,623997346445266223230250205332),(765,93696436884972440864047129),(766,2892119),(770,3514721),(771,8449622216635506327714),(774,1711436585059000380),(775,3449189),(776,1396180759362314262),(777,38884584385575219698855839812211769414),(779,3449191),(780,3481959),(783,272379453477299947440639180873),(784,3481963),(786,8818588615608762679432),(790,106663500816533),(791,3023201),(792,106393737168251280975167540),(793,13614134027244725272656),(794,1117015867252736089),(795,14094467229),(796,1135030265494208708),(797,1026943868732211293),(798,128658162294893),(799,1053968771675185248),(800,1071984270166909123),(801,137454725652658),(802,1720444884563583063),(804,4686036009554618990684),(805,569490200951205041681006624828),(810,3137905),(811,1630362445917511754),(817,9187514502527948595352),(818,9298194966421657608264),(819,38386641791579700427374617),(820,13577290084191100805168),(821,13577299093589848760393),(822,569512871704933597644015730839),(824,1474612),(825,1053965466496483421),(827,911193389528049968857140174872),(834,2031632),(836,3800466180031243804745),(837,140202833862830),(838,125908511432852),(839,1121499673590669476),(840,8781708636060866953378),(843,106389051190798419734634521),(845,9445881521098727080111),(855,103366625961301252495564825),(858,11806488217657130024985),(860,1153060608600146101),(865,1884262),(888,136354744139893),(905,127008962437191),(920,29319845722928921511911449),(927,136354878750825),(930,136355146358895),(936,1121495824964280468),(937,1711436585663029301),(938,8449622211135397970077),(939,9372081023009688846360),(940,968389381894627481),(941,1044962122311188643),(942,9445881522749269983391),(943,1396180759429439510),(944,26306805766),(945,1073790980),(946,8264970106869587845256),(947,1040453574143393993),(948,208915598770229),(949,208915598712885),(950,4685968450061844742199),(951,1040442027928903859),(952,93700015981198792729231398),(953,767591741024680021946532798519),(954,342297762009759748),(955,26105397252),(956,1720444883154165822),(957,1121526064957112516),(958,26373832708),(959,4764860420),(960,4612154448320549060676),(961,2170475350251322772960522405298198),(962,628944270603931833339567570996),(963,1441220603993841712),(964,1612358492500041766),(965,3383659),(966,38884543575618494592177053263647555644),(967,103366367679854926216224793),(968,948297737684203803399936188441),(969,14899929238),(970,1720444883825336407),(971,140754200338615),(972,623997346445266223230250188997),(973,93694961032856553415655449),(974,3383655),(975,2617376772),(976,1711436585663037537),(977,1121496924677259414),(978,140754200363189),(979,14430027926),(980,26575241222),(981,5152286701149370913002752091865174),(982,139652339056723),(983,117659958665270),(984,127008023060630),(985,1126026915805282482),(986,136904768397465),(987,9187523510826782032008),(988,1711436585662947388),(989,3383679),(990,103366625961301253300871193),(991,19608465952386802962853477523147792434),(992,16712007861),(993,139104932864184),(994,1121527164602982598),(995,11437512784544570728486),(996,16711999669),(997,136904701681848),(998,16711614569),(999,1121500773102297238),(1000,17181909175),(1001,17181909097),(1002,1013428127752511638),(1003,1720444884563583038),(1004,139104932864183),(1005,1638472),(1006,1031439776073744532),(1007,140754199961781),(1008,1035945574119956532),(1009,139104932667518),(1010,1121522766421868725),(1011,3137847),(1012,4685896363877215911974),(1013,138003609215126),(1014,17181909173),(1015,12986944728738600509513),(1016,106394770294016794883489884),(1017,11363716799950966136868),(1018,11363716799950899028004),(1019,13208400240362920927302),(1020,77379554490081816876671128),(1021,3121505),(1022,210015244697694),(1023,5152301546756406391083136503742524),(1024,17181909193),(1025,14429970591),(1026,12654903335411828588576),(1027,1967626490881175816944385316356121),(1028,37783212003037051785543722),(1029,1873531533873578016),(1030,1711436585663029340),(1031,127008492937417),(1032,115759000938956105846243350),(1033,289704266022895523335074406425),(1034,70126220951320280140382344),(1035,210015244697710),(1036,127008962543797),(1037,14899929286),(1038,3481969),(1039,75264155693694052373643400),(1040,208915598639157),(1041,9187550532427633672358),(1042,9224435015574619766895),(1043,1616862093134119006),(1044,75264155693708895982092440),(1045,1044961022799659209),(1046,2231322579063310946033274303692870),(1047,767561211552129657505629470724),(1048,1585320401323089993),(1049,37783285708923811433717782),(1050,38388006990258240940843030),(1051,13134604257418516668484),(1052,1711436585059000412),(1053,1008923976489754678),(1054,1148557009912447198),(1055,292188911736103794318655406130),(1056,128658297356387),(1057,1728598),(1058,14765711508),(1059,13577366647034436395081),(1060,1144013265626914868),(1061,100067638968377),(1062,636378257441902131917115285654),(1063,139653413519479),(1064,314474553264303625318252863541),(1065,1040435979876753586),(1066,136354475253853),(1067,37783212003037601944010800),(1068,1144052859119059061),(1069,1135032464785186902),(1070,1144051210120855767),(1071,77379554481074067932938392),(1072,14429167637),(1073,7707848001992534181128183434231812),(1074,93092785762510957781098546),(1075,188574633525301),(1076,232759326963731764562383650841),(1077,114857251076344197847416884),(1078,140204713124072),(1079,139653010866271),(1080,248),(1081,963869282814124084),(1082,1008923976355536948),(1083,19608465940004077581156766140342878233),(1084,1026943874704900191),(1085,136354475982943),(1086,1585390220445679633),(1087,140754200355017),(1088,140754199961753),(1089,70126220951341722899071142),(1090,11437553347177786826774),(1091,2231322579063310946033274303692873),(1092,2080894),(1093,1153060609606901948),(1094,38386973832962032418594841),(1095,140754200338633),(1096,9187397382548686577800),(1097,16711983285),(1098,3468379744109853073433),(1099,911194599339529463560217116776),(1100,197370860978286),(1101,963870384339017791),(1102,999917328870596761),(1103,1148547112495603894),(1104,84628386437721897094529032),(1105,126450682921004),(1106,14429184023),(1107,12986944728738600394777),(1108,1148554809949561022),(1109,9187514502527948595336),(1110,3579082729299630284825),(1111,8486470657790662926487),(1112,554661821846499188572158623826),(1113,1139539913912131748),(1114,1144042963245850720),(1115,4612208489314235375641),(1116,1144042960293060660),(1117,1035926878865449012),(1118,1835104),(1119,292188912068190231887702704178),(1120,125908847050947),(1121,125908847050953),(1122,1062977070777835684),(1123,554657590606130553312495943752),(1124,14056855885013754511385),(1125,208915598680117),(1126,8560320634445524934677),(1127,1144014372990345268),(1128,11806479210458009501721),(1129,1396185707231764502),(1130,1035946125218586774),(1131,12986944728738331992096),(1132,1441205211233689625),(1133,1144052856032034879),(1134,9187550532427432255689),(1135,819742003801809045),(1136,4612122919274195583029),(1137,13154017301),(1138,4612208486565389180948),(1139,1013428127551529110),(1140,14765711556),(1141,129208187396297),(1142,125357950304453),(1143,9335178530961013440693),(1144,136904970117321),(1145,37782916629923850497703956),(1146,4612176934977100890116),(1147,7261949422343466637974875094573129),(1148,12618104419557713788935),(1149,139103322169492),(1150,76776087740487677670260860),(1152,8302039254095380144290),(1153,14094366441085101662302),(1154,1490998),(1155,9445746396615419691168),(1156,1026932878649909445),(1157,70428341721277888735010964),(1158,2064508),(1159,125351037075500),(1161,163834346430501),(1162,810733705035440277),(1163,1026938371308290143),(1165,16711999641),(1166,1121523313090527368),(1167,16711999672),(1168,1720444884563615806),(1169,1044933531653136520),(1170,176480005619765),(1171,45641561907946016458858549),(1172,563003285574180889),(1173,3121473),(1174,126456051843135),(1175,12819243180),(1176,1630363545429123146),(1178,139104932921569),(1179,16980353196),(1180,1053968768722395188),(1181,38884259807594391916412533128089452596),(1183,11437512784544503603238),(1184,125356406186101),(1185,2231322579063310946032724212260889),(1186,8744675526429528965284),(1188,1044961019980849315),(1189,11437553330685045260313),(1190,999917328870596767),(1191,120960373399705),(1192,1026945523302072517),(1193,1715905546915610656),(1195,140204712927420),(1196,136904768413849),(1197,12618144960200764481609),(1198,11363757330148522106900),(1199,1058473471150538953),(1201,4685936921015491215398),(1202,878300893853974677),(1203,93696104703966975753502742),(1204,104465954168995),(1206,99517749035161),(1207,563009330807742484),(1208,810737553594581141),(1209,137454121836722),(1210,1387177408398270500),(1211,1121522214787014809),(1212,574474002033287802400930152614),(1213,1076488969238724799),(1214,6937208052172427477921447029653559),(1215,104465887043759),(1216,1441220606745305113),(1217,96720780994744668453085236),(1218,9445881521098123174039),(1219,633902378359536632635680432310),(1220,12215287859),(1221,4686036009554618990700),(1222,1004412131129745566),(1224,968380583385489559),(1225,12101519024299509882950),(1226,1441220604396503085),(1227,9372081023009689075764),(1229,1071983720276762790),(1230,1053941277240696884),(1231,88521290481813),(1232,963877533245440151),(1234,107214598996147),(1235,103366958043230825345597513),(1236,15101305004),(1237,8191322742713088147605),(1238,8597029514595137691796),(1240,138553297707180),(1243,1121495823554912392),(1244,950360688592871572),(1245,1540287703919812681),(1246,14094456525166236852286),(1248,950362887616233629),(1250,1121527164602982471),(1251,16712007863),(1252,16711753911),(1253,1071985918092066983),(1256,1148549312122437783),(1257,1031425481885638804),(1258,123709152395412),(1259,130857387729062),(1261,8302034745549695197333),(1265,4612208489314638037017),(1266,127006345191605),(1267,1076489519061254295),(1268,118210654806169),(1269,11806479191216153337888),(1270,1157548814259339460),(1273,1148547113099706558),(1274,846777897163530388),(1276,1153045213423902880),(1277,1031449123667640470),(1278,126458199982199),(1279,8412724221584354345055),(1280,7261682063567330876760837795414116),(1281,911194599560890415535616696344),(1282,1126026914529992867),(1283,8486511197879192567903),(1284,96722552080350624540196966),(1285,108207494967681382668992564),(1286,1148531167496429731),(1287,1130496976099770531),(1288,139653413257335),(1290,138554170441837),(1291,1144052860529148088),(1292,1026919679476400189),(1293,16913113277),(1294,14020579463684779049020),(1295,846776247694598292),(1296,138553767395445),(1297,125906363785364),(1298,41543162098845817585492204413221437602),(1299,138555109965941),(1300,9372081033454781128885),(1301,108208159068491231755042940),(1303,628943061087708303263361646644),(1304,1053942376752324662),(1305,113262516879511),(1306,128658296529007),(1307,96722330530269454285119540),(1309,619041051967638313395102867634),(1311,7933045816481526595733),(1313,9372081023009689092150),(1314,846777897163571373),(1316,9224435015574619766959),(1317,106663500767381),(1318,1058470720022175893),(1320,6937163505070396479972924734455863),(1322,59487618320241413441401022964531200087),(1324,77379554490089510639173781),(1326,1126024165751013559),(1327,881445952805698023394239447046),(1329,1053942376886517823),(1331,139654621216831),(1334,14020579437296499900508),(1335,17047142463),(1336,77379554490081816876408983),(1337,886441239088602736193809735750),(1338,9298122893429356421191),(1339,15680295471437325279305),(1340,14094348400292474568798),(1341,1414199006632255530),(1343,13208400238713586335751),(1345,84630378686081858195890196),(1346,9298122853295772704854),(1347,1035945569489346646),(1348,1053965468308422689),(1349,6288126397753543026389018359554098),(1350,1139536612960870563),(1351,878301993499820183),(1352,37783212003037601944272976),(1353,139653681111143),(1354,1135037413527888044),(1355,1144045712428351665),(1356,1144039657127600228),(1357,1144052852139614311),(1358,1042381179858353073484579602436),(1359,16712007833),(1360,9372081023009689436256),(1361,88521156264087),(1362,100065759191064),(1364,1544804497686716471),(1365,76170591740937047781867644),(1366,96722330611334247577804872),(1367,175925887434769),(1369,943375297446468557990579855410),(1370,9372081023009689354326),(1371,16711753881),(1372,8518926505971050495403140542300240),(1373,8560329682882506637448),(1374,1062977070778040493),(1378,128649974612012),(1379,4685954936512103104574),(1380,14094366441079263117374),(1381,8486529178192841777176),(1382,13355938164705535516714),(1386,1026920782679015475),(1387,115461049858347559952572488),(1389,1121523865665396957),(1393,9187523510829667770546),(1394,12654903335411560087584),(1395,75264118804718850565120152),(1398,1071984270166769839),(1399,130857387729071),(1400,900803494867959841),(1401,589329584920792353122892923038),(1402,626473226302449032197855346844),(1403,886435798775308944917094318186),(1404,1144052860529213664),(1405,886433985165155486512920133705),(1406,1135035764259651683),(1407,70125114025090762927292580),(1408,106664641708181),(1409,7261726629408744745081686582952006),(1410,563009330606186516),(1412,136904970133679),(1413,125356540198975),(1414,128655075131455),(1415,130857387729079),(1416,1657385143193370669),(1418,1153052911347556512),(1419,1130531065322471607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec47bc40f11ed 0x23fe37f86f70df2 0x23fc3e389811549 0x4744e5877108ee) (w 0x156c30b855f028e 0x194c130819b0b5e 0x13bc02980510c9a 0x131c115821b01a2)) (q (w 0x1cc2068c9fd0036 0x1b9c366835d068a 0x66e37186e50dd2 0xcba068c30101a2) (w 0x9ec2078345010e 0x1cbc36f872305ee 0x3443a087050e2a 0x27f40fa85b70b72))) (q (q (w 0xc4c187825703da 0x8c08583e304ca 0xc141848307053e 0x117c22283bb0602) (w 0x6a4231856908c2 0x1752068c8f10842 0x1b3436884c706ba 0x3ec207836084c3)) (q (w 0x1a6433a86ff0dee 0xd0407189290d6e 0x8cc2e940fb84c2 0x4e438486d304c3) (w 0x2aac10d80fb0df2 0x117c0d488f1088a 0x1da4292864c81f7 0x1bec38586d50e32)))) (q (q (q (w 0x1cbc33e86bf0e52 0x117c22280fb0dd2 0x27a07dc8f10352 0xbdc41883a106ba) (w 0x95c07d430f86ea 0xc4e18186e681f7 0x23f403c896f0906 0x95c2dc80731096)) (q (w 0x111407d83670632 0x10840d4856908be 0x1e614f80d111e2 0x139c4b9866d005d) (w 0x237c1c0881a81f7 0x21741b38845009e 0x95c13788d501f6 0x34403c8a9f0be6))) (q (q (w 0x15a423083bb11e2 0x28da03cc4210352 0xdd439140d19256 0x236c28a40fb8e5e) (w 0x272197c74f1536 0x2404d409d8012 0x26e18480228013 0x8a036c06d0045)) (q (w 0x25c011407780ee 0x8e03d8022812f 0x101a03dc3070135 0xc1c460409b8ede) (w 0x7c624081f0860f 0xb32184c4c70ea5 0x69c3a842cd899e 0xd860678a3e834f))))) (q (q (q (q (w 0x17ea0efc1a103bd 0x1ec3aa43a18346 0x120e266864488c3 0xca267c4c711c9) (w 0x1ec303403383ee 0x14961f4864a89df 0x187a203c4071475 0x103c2ee45b7881e)) (q (w 0x17761a088068bab 0x1ffa055c4c70155 0x109c3c645fb8a22 0x187e28887aa8c0f) (w 0x15da2a7c1b10a9d 0x135454e45778992 0x192e03d84c28c8b 0x14be29b84e30a5d))) (q (q (w 0x19c170837d1035 0xf8421b80fc85c3 0x12ec25b810b024a 0x14c1588990886f) (w 0x2bca158c4b9096e 0x10dc25b82b113ce 0xac620b84b7090a 0x20418c836f09d1)) (q (w 0x105e25c84b70bce 0x97a21bc5690bcd 0xf1452543f787ee 0x1a2c29843c38786) (w 0xc44088807a890b 0x19b623581cc8623 0x19c02982e314b1 0x19d621083e085c7)))) (q (q (q (w 0x1ae2398c53b03b1 0x26ea09bc88b026e 0x75a35cc375100a 0x261440d475189c6) (w 0x169e29d837f0b4e 0x1ae22fec5fd1375 0xef4011475386ba 0xb145118949077b)) (q (w 0xbdc17c8452858b 0xb4c17044538822 0x11c169824485c3 0x1dbe1c780228eab) (w 0x283a04ec0d90139 0x26a4274810d02ae 0x1e8c06c89a0821b 0x55e10181a503d6))) (q (q (w 0x11823b8c3031159 0xf842f381190222 0xc610280308bcf 0x33a3c6c53f10fd) (w 0x16823adc4bd0eb6 0xcec19b8091011e 0x1d6c19d408f8eb6 0x1f1e1b188448f57)) (q (w 0xca23f3c7e70541 0x1ffe181835d10ce 0x3e0e8812d001d 0x13c2096c33f0ffd) (w 0xb644a847ff92a6 0x201e1c0894c900b 0x1a9c36286830ec5 0x173c215856c90cf)))))) (q (q (q (q (q (w 0x1a2215c35d0606 0xb322b6c3d506a2 0x106c19145cf8caa 0x195621285b88647) (w 0x18e29d81d900c5 0x121629d869b0909 0x1a6e37783b71275 0x21da033c49900cd)) (q (w 0x14ec3f6449989ae 0xc0c2d3871a90ef 0x11e42ab86068b4f 0x1b0439a863d1082) (w 0x7dc10f867f0d46 0x115c2cd46078e66 0x1934109876902a6 0x7dc10f84b50b7a))) (q (q (w 0x23d43b4415389aa 0x150c0db44578c9a 0x169c0a984570b4a 0x1ccc303842709ce) (w 0x2b5433f86a30d82 0x1bac37e81f7043e 0x16e20dbc8771282 0x2c2c0db821f8836)) (q (w 0x1d420dbc8771432 0x6dc39c853b03b2 0x115e29d87d0836f 0x115c4c441b7836e) (w 0x14cc11f87f88a87 0x1dac3a886de8b37 0x132425a84990c9a 0x1d4439145a78466)))) (q (q (q (w 0x1af433d88bf02a6 0x7d42dc84090b4e 0x13241d9853b09be 0x2520a9c233042e) (w 0x9ec35e867b0f3e 0x14ec26f81f502a6 0x1b4204ac4c90766 0x8cc04a87090932)) (q (w 0x132429d84df03ea 0xd0c3df40958766 0x25437b86cf0df2 0x2564fe84c90766) (w 0x153c307845b0ae5 0x1c8c228876b0c9a 0xc0c38486bd0d3e 0xdfc04a87510f5e))) (q (q (w 0x13240ec859b06e6 0x102422b8543043e 0xecc32a853b0b72 0xc0c44a4095836e) (w 0x166c1b9837f0dce 0x1b8c29d81d90d9a 0x25432a86e508ae 0x1b641b98894812b)) (q (w 0x14ec18181d90b36 0x195438784570dfe 0x18a0a9c21f012a 0x165c29980d9047e) (w 0x54c38e837f060a 0x87c29d8655012a 0x3f403d409588ae 0x25643b809481fb))))) (q (q (q (q (w 0x261403184e7091d 0xc142cb833705de 0x54e29d809506fe 0x122c19e8a710009) (w 0x16e41bf8153091a 0x22a20a9c53b012a 0xab206cc48f01b2 0xaac1d680b98172)) (q (w 0x1423284b9066e 0x25426f837f01b2 0x54c2dc84190a76 0x14c4506898681b3) (w 0x14ec06c87eb051e 0x3660a9837f0b72 0xbec47380b91629 0x137c0a980d900a6))) (q (q (w 0x2e604a853b06fe 0x8fa06cc1931465 0x103437c41538fbe 0x64e0cf81f30dee) (w 0x64c25a88e30371 0x185c1e78a0b04ca 0x13d4326860f0b4a 0xcc44d4817f042a)) (q (w 0x1d4450a846d1442 0x102423b81b706b2 0x644295837303ea 0x1224420818d030e) (w 0x81405089fd0282 0xe1429d84df0b72 0x25434587310172 0x27e41c141f38caa)))) (q (q (q (w 0xc0418c8317133e 0x182c3ce8192847f 0x13244fe83cf02d2 0x12f426080fc82d3) (w 0x28540b48265062e 0x25423b81b70ea2 0x1cc442084090172 0x16e432a8141040a)) (q (w 0x1a6a07ec53b09be 0x1bb437386cd0686 0x7cc11f80fd0dca 0x63439882050142) (w 0x1a2c29584890322 0x2e404a8373070a 0x28629d84df0caa 0x1cc43fc805304ed))) (q (q (w 0x14c429d8655012a 0x352050c53b0142 0x1214345800500a6 0x14ec050848d0916) (w 0x18a050c655012a 0x1954398848f04ee 0x28404a852909ce 0x14ec3f6821f0a76)) (q (w 0x18c21085b880c7 0x8dc559876880c7 0x9940214095833e 0x23cc3078073079e) (w 0x7dc22883b30c9a 0x68439d874304fa 0x1a8c33f88628087 0x16a422883d50d82))))))) (q (q (q (q (q (q (w 0x29bc02181f7012a 0x27b2021c1a103a2 0x1d6444e837d0522 0xc1410d80431486) (w 0x265c0ec8a210812 0xa7c0318a9f0836 0x185c3cf87888087 0x1b243a082e50cb6)) (q (w 0x10c3a787390d0e 0xa7c0318a9f0836 0xebc17088e88087 0x14f447d83650176) (w 0x10e021853d09be 0xd8c0f682a71035 0xc144a789e9074a 0x10c2ae820d0f6a))) (q (q (w 0x1e4c55183a88087 0x20a04ac3050bb6 0xb4c04a837d0836 0x10c153825506c6) (w 0x8c08684c2812b 0x18c14683fb08d6 0x662050c53d060a 0x6b205cca3503f6)) (q (w 0x2e43a7885903f6 0x2e65218a11142a 0x124c1ca802d0879 0x4cc0a281950172) (w 0x1d5c0418113001a 0x14c02883f70142 0x18c26c801b1356 0x1e4c04289a90a7a)))) (q (q (q (w 0xa22016c36304b6 0x29140ba81270246 0x26a40168807034a 0x2544f6831b062e) (w 0xc14021801b09b2 0x9b404b402d8f82 0x51408981090096 0x80c093897f030a)) (q (w 0x27b4002884511be 0xcec1be8381074a 0x10c00d802d066e 0xc6a016c3050bb6) (w 0x14646f8a8f0042 0xc1419b833b0702 0xb601687ec812b 0xb4021841b0be5))) (q (q (w 0x1d5415340a189b6 0x136c02180a1062a 0x284182890a8143 0x25c41b040a189b6) (w 0x237c3e340b992ca 0xcec1c087d1012a 0xc1402180a1066e 0x6e4152824a812b)) (q (w 0x68410b823503fa 0x284582874e8143 0x6540c3843d142a 0x5144cb8757003e) (w 0x6c26c841b024e 0x46c4e380731442 0x237c23a8021001a 0xe040238045000a))))) (q (q (q (q (w 0xcdc19d80b906fa 0x25429e830500c6 0xb442288e911da 0x25bc37a401f8086) (w 0x3e437940458e9e 0x16941ea82690e72 0x114079865b0cb2 0x2c244258a151312)) (q (w 0x1f541b985930712 0x25c4525879311aa 0x7c12a8021008e 0x18c474884500e6) (w 0x14f451083050086 0xc6a00fc02d012a 0x1e4c40d89151212 0x7c1d2836306ce))) (q (q (w 0xc14021802d012a 0x15a40aa843c803f 0x1d0423b87470b26 0x196c19785151242) (w 0x67c26881e30b5e 0x2a5a022c8db0e0a 0x10f40bf82ef13ce 0x16fc108814f01fe)) (q (w 0x11e2b4822b14de 0x196c51885af0bb1 0x28d42638ac903a6 0x51a04aca1114de) (w 0x60c09480a1822a 0x2e620983b90b26 0x233c3778ac70dd9 0x25613c80950dca)))) (q (q (q (w 0x22ec376836b0c91 0x2540238a6f0dca 0x2565088279010a 0x21404a80450de5) (w 0x1d2430b87f6808b 0x208420780470c9a 0x1d3c38b86f50e86 0x212c05c8a11008a)) (q (w 0x9e400d8991012e 0x248c0928106808b 0xa4420983e102ee 0xefc00d800900a6) (w 0xbdc2ee4009821e 0xf9454683bc808f 0x4641b78469062a 0x9bc1f24053926e))) (q (q (w 0x14c0e684bf08d6 0xdbc49b84690232 0x2561df83bc80a7 0x14e49b822500a5) (w 0x35625f829908d5 0x1aba079c1a509e5 0x20a207cc27b0686 0x3540e740fd818e)) (q (w 0x9bc23540d58396 0x4643ee831b0392 0x11440d410781aa 0x18c4d4836715b6) (w 0x116137827306b2 0xbdc071844908a9 0x1bb439e870f068a 0x19da086c7290db2)))))) (q (q (q (q (q (w 0x20742af843f1302 0x43e410864f0ca6 0x18c43728a770c05 0xbe2087c10d021e) (w 0x884548885705e6 0x1c2c374840f098e 0x43c35f867d0d42 0x43e086844908f2)) (q (w 0x1bbc1d187fb1041 0x46636d872b0e22 0x46418287b3021d 0x8443028630821f) (w 0xf8403480ff0ca2 0x464224810f096e 0x1141b884731096 0x1b4139835909d6))) (q (q (w 0x9bc04b8275057a 0x259452540458842 0xc14022831b0c6e 0x104c20f85f2808b) (w 0xf9c09f89fa812f 0xdc416e82d50ef6 0x18dc04b84e115b6 0x25e1828339062e)) (q (w 0x14fc2a2852315dd 0x2e2087c41315b6 0x1ecc28f853f0faa 0xc643168b010096) (w 0x235400d85df021e 0x25c139826f04ea 0x25e18283390676 0x1141838a4b0631)))) (q (q (q (w 0x11618284eb012e 0xcdc19d8381151d 0x2a6c3a040978616 0x1d0423c87468173) (w 0x4665498742821f 0x46e10689b70ec9 0x48e04383430479 0x49e39984790e69)) (q (w 0xe3429b84e301d1 0x14dc271875d107a 0x1b0c23c88668267 0x246c51a41418836) (w 0x3ac42e871e828b 0x24ba0a7c5110e02 0x52c0f5881f0226 0x6c25f83c50292))) (q (q (w 0x2724191812b161e 0x5142e5814f040a 0x50423b8935116a 0x51623d8a350a22) (w 0x208c09ac13507c1 0x1da450e84450772 0x88451a814108ee 0x52623d81450e8e)) (q (w 0xd7c56282351329 0x22e40a486530abe 0x7d428881450e8e 0x82c0a0847b09c2) (w 0x22e20a4c14109c2 0x5143a384c70416 0x50423d84e10a22 0x53e0a087c08297))))) (q (q (q (q (w 0x81c41980a513d5 0x157c27b84d1046e 0x53c45c8a6d0ca6 0x13840fa814b0292) (w 0x1b1434186a70282 0x14442e581450e8e 0x51651a891b08f6 0x1c20a4c54b0b99)) (q (w 0xdcc1cf4071810a 0x94c11884970a6a 0x11dc11080e313d6 0xc24339414b83fa) (w 0xd7431f414f9042 0x272449689e282ab 0x24e408684c703fa 0x464031863f02aa))) (q (q (w 0x50454f86d9028a 0xb12086c1410f82 0x260424a870103ea 0x53c49c80690436) (w 0x1b6c0aa81411512 0x124409386090abe 0x18fc23c85ff07aa 0x49e0a2811900c6)) (q (w 0x7f44f189c91619 0x18fc1d18711098e 0x4640318155024e 0x5a623c86db028a) (w 0x1c440b4850f1271 0x554093863f0746 0x1b6c0a2811900c6 0x4340a08a9f08f2)))) (q (q (q (w 0x43c0a0886c821b 0x4360a28119021a 0x21b40a0893510b9 0xe94422410f8282) (w 0x16ac3d8880f0786 0x1e09480068233 0x34c12383150751 0x79c52588df01da)) (q (w 0x49e004831a81a7 0x11403683690bcd 0x34c42289a9024e 0x19c003879303ce) (w 0xee43e284010486 0x136c1828119003e 0x19040a2874f15f2 0x83c086814108ee))) (q (q (w 0x11cc09a4007821e 0xc6c16c83710042 0x10040878063108a 0x50423b864111ba) (w 0x1160038305021a 0x100402281251495 0x4340a084770c82 0x19e0948544808b)) (q (w 0x11dc20080450f26 0x1160a08007021a 0xc141fe8067066d 0x2114402831a80cf) (w 0x3442b840d3860a 0x3465108a1512de 0x27c37980330e09 0x2884293800f01a2)))))))) (q (q (q (q (q (q (q (w 0x1cc52580230f26 0x19c202828701a6 0x11425f83b9078a 0x50423b864109b6) (w 0x18c10781f5021a 0x1d9a003c10f000e 0x1c270400f870e 0xbb441e40078282)) (q (w 0x7ac0b9892e8067 0x4ac10284b3097e 0x1772022c91d0646 0x1c1c39287ad10de) (w 0x6c37080e3008a 0x4340a084771236 0x1c5c45a800705ee 0x6c0224067828a))) (q (q (w 0x11dc0a0810d12b2 0x1c6c26486e681a3 0xe8c48d86d2821f 0x4e440686510c0a) (w 0x1c7c38487190e46 0x4cc2558303024f 0x434003806701a2 0xcfc187413588ee)) (q (w 0x16bc302813b02ab 0x159209dc64d0ca2 0x183441c822306be 0x9e402687c50e4e) (w 0x1a8433e86bf0f1e 0xb1c22e8a5e82d3 0xec426284111072 0x9e43e283ff0e4e)))) (q (q (q (w 0x5ce22486a10d7e 0x264c13288190e4d 0xadc179835f0596 0x88c3ba41758892) (w 0x5d40a687270c1a 0x17b407080bd02e6 0x1b541a181690bd2 0x19f4350872b0df6)) (q (w 0x53c0cd801b0d7e 0x43409988c70276 0x19c09a84770282 0x4f2070c0d1000e) (w 0x129c2ad849b138a 0x5540ce880d0c02 0x38419f837506ba 0x4cc09a88c70276))) (q (q (w 0x434003806701a2 0x27c02340e188ee 0x1c5438280fb0dbe 0x4cc07080478e5e) (w 0x19c068800708ee 0x246c08640e1826a 0x131c09340e181c2 0x53438d41278e46)) (q (w 0xe8c2ff83d50922 0x1b9c3da801b0da6 0x1c643918139024e 0x34409980e10e12) (w 0x504086800700ce 0x143c379406788ee 0x2adc2f4897c81a3 0x3440cf84c90bea))))) (q (q (q (q (w 0x34639c870509ae 0x3441a08ab70dbd 0x3ec397806715fa 0x3b412340d1800e) (w 0x266c098827300f6 0x43403380d101c3 0x14ba068c4770282 0x35a076c83d031e)) (q (w 0x3440998067028a 0x3461818477000e 0x34206bc23b13c9 0x2032068c0671392) (w 0x1c0441d86cf1192 0x67c21541278682 0x81404d88528267 0x1704033409b8476))) (q (q (w 0xdd40994135821a 0x135c36d86cd0892 0x38451041339252 0x83c09988bc81c3) (w 0x13ac09a820b01c2 0x504086806701a2 0xd74093413388ee 0x82c07081330d9e)) (q (w 0x11dc04d8135041e 0x19c003810d0282 0x1e3445e80d109d6 0x19c08680d109d6) (w 0x88411987fe81a3 0x11dc070c6e701c2 0x1c64071835d09d6 0x2adc369850f03f6)))) (q (q (q (w 0x344033810d0282 0x26c37c4127800e 0x19c0868141024e 0x34400381450e4a) (w 0x19c436872280cf 0x5140a080d10e4a 0x18c4444067800e 0x2aea04dc14500ce)) (q (w 0x34602284b3030e 0x128a086c4491315 0xbac15d41278b9e 0x142099c43b0882) (w 0xc1440d833b01b6 0x36c46f833480a3 0x2de05b88d4826b 0x1932083c07f020d))) (q (q (w 0x2ad202dc49100b6 0x226c28a413b86f6 0xf24099413d8a26 0x1644081400d801a) (w 0xc6c02c80208267 0x139409b40598632 0x5063218022826f 0x5360b281ed0d81)) (q (w 0x5a642280ad0d79 0x1b2c03188cb0d7d 0x6f407f867482e7 0x1b140b483bb00e6) (w 0x1dac18487bb0d82 0x111412783590b86 0x5cc3b482351042 0x68402e805f0d8e)))))) (q (q (q (q (q (w 0x9041ea821d098e 0x15ac3b5813282d3 0x4ce26381bd002e 0x1d20b9c3091225) (w 0x15e40b987f303fa 0x542b585530b3e 0x5a4120821d0266 0x29ec26381a102c2)) (q (w 0x16ec11a87690592 0x219203ac3d51042 0x4ce270831903ea 0x13c41fa88cd0371) (w 0x108427081f50ed2 0xf5410e84c70342 0x1d444441618482 0x1144465872682e7))) (q (q (w 0x18c0b083d50ed2 0x18b418e416182e6 0x131c42a84f082e7 0x5d60b083d5043a) (w 0x5a60b081690d09 0xb120bfc3b30e35 0x1f411641858842 0x1fc2aa894f0636)) (q (w 0x4542774187841e 0x1184025418d8216 0xf8413a810b022a 0x14f426e418f87be) (w 0x64e166869e8323 0x39417381710869 0x33e26180cf04ba 0x1242072c26b0635)))) (q (q (q (w 0x1144334862b07aa 0x25e146809682e3 0x49a0ccc221155d 0x44c4ea412788fa) (w 0x1ea0cdc07f12da 0x66c0cec96d0212 0x1afc1ba887c8337 0x25604a83e2835b)) (q (w 0x4c20dbc16b1185 0xc9c336413182d6 0x14c18e827504de 0x73625e8402837b) (w 0x74e139816b0c6d 0x6620f3c91f0d8d 0x7d410586b3124a 0x1afc1ae81e70d8e))) (q (q (w 0x79e36586c700c6 0x1b2c0f3886d0d91 0x1af20f3c6c70836 0x171c2d7894b0006) (w 0x1adc11b819f04a2 0x83c10286b30d62 0x17c02e81f50416 0x1ada0f9c1e70d8e)) (q (w 0x1af400d80eb01a2 0x246c42e85c10d62 0x79c28886c70836 0x106c0f981910d7e) (w 0x1d42e240d18d8e 0x17411b81f713d6 0x3460f380d10d92 0x1b1c06883890d6d))))) (q (q (q (q (w 0x3443e086b281a3 0x228a068c6c70836 0xec01e80d1029a 0x137c363414d8d8e) (w 0x7b40b2890e8323 0x18c29e86cb0d92 0xec01e80d11146 0x243a0c8c1910d8e)) (q (w 0x108436486bb02e2 0x138400183470812 0xf401d81910d7e 0x13c20b8c6c700be) (w 0x6e4039884506b2 0x171c2e285a507aa 0x7d426382210332 0x1acc10286b7033e))) (q (q (w 0x5c636381710416 0x1b1c0b880030d91 0x17c030812682e3 0xec01e80d11146) (w 0x76202fc1710d7a 0x64636381278a6e 0x64436587cd00bd 0x1aca0c8c6c7041e)) (q (w 0x1adc4498087003a 0x1aec20589c90d82 0x228c141837b00be 0x1af401d803d01a2) (w 0x64435886c702e2 0x1aec2fe81ac80bf 0x14dc35f88010682 0x1ac402f86cb00c6)))) (q (q (q (w 0x34445186c70322 0x5c435e803b007a 0x17c0a686c880bf 0x646363820f029b) (w 0x1afc35d833f0ea5 0x6443658063156e 0x34445186c700ba 0x5c435e803b007a)) (q (w 0x646358805f0d92 0x82c1ea88210d65 0x228c241814d0cb2 0x1af401d803d01a2) (w 0x1b2c02f86c902e2 0x1aea0a6c6c700c6 0x59414186c1036e 0x344451814d06b2))) (q (q (w 0x5c435e803b007a 0x1b2c0c8805f0d92 0x1aea0a6c6c700c6 0xd0435b86b91392) (w 0x1afc1ba85dd06ba 0x1740308303029a 0xf406888a30d8e 0x1b240b886bd0076)) (q (w 0x199201dc19100be 0xf644489970a1e 0x15142c9880313e5 0x1761e0848107fe) (w 0x96c21d804901e9 0x139c261869105a2 0xf04240840107fe 0xffc01980ec80bf))))))) (q (q (q (q (q (q (w 0x9c415d85f68067 0xc6c4788281050a 0x4b403986d100f6 0x135c3e486cd099e) (w 0x1b3c36f837506ba 0xcc27386d30daa 0x1004584812500ba 0xf0419183ff04f2)) (q (w 0x186031841b0902 0xd143e480e10e11 0x34607181fb0836 0x386304855f1301) (w 0x8c40c5885b13c5 0x384035837313e6 0xcc1ae877101a2 0x1004584812500ba))) (q (q (w 0x106c24083c107fe 0x1ae03081fb00c6 0x1ba44b381750b59 0x1c6404384d70f92) (w 0x49402e81fb00d6 0xf04200811d1612 0x184031841b0902 0x1e8422281f080d7)) (q (w 0x126c1ab84a7056a 0x17fc2ad83d50bde 0x38c1a0839d0c02 0x20ec37d86f906ba) (w 0x49402e806b0f5e 0xffc13c84011612 0x106c24083c10646 0x16ca035c06100c6)))) (q (q (q (w 0x3ec38283030682 0x18403587230e5e 0x1004092805d00c6 0x12040198b090646) (w 0x17a019c41b0782 0x2c242e080cf0982 0x100409283ff09ce 0x83c20d83c10902)) (q (w 0x58432c40338066 0x25e41e181c880bb 0x4ac4f282010ac6 0xcfc151405f834a) (w 0xdec19940618d3a 0x18c356806b8606 0x178c03540cf8d42 0x222423e83f30c36))) (q (q (w 0xa4013802b00c6 0x1ae354840909a6 0xc941f884b111f1 0xcfc03085d70f3a) (w 0x107c34e806b0d42 0x102426980290056 0xdd419940618d52 0x186c2f180270606)) (q (w 0x134c03086a307ae 0x33c01580290812 0x186c2f186a9004e 0x134c03086a307ae) (w 0x136c01580290812 0x18c35040618d52 0x1ae1bd83751112 0x196c190847d0325))))) (q (q (q (q (w 0x9c1bd83330ab6 0x33e015830309a6 0x3464628115126d 0x1a74076c50f0d29) (w 0x1aac1ae87ef1042 0xf5430080610a6e 0xccc35085e90ab6 0x1ab4354806b00c6)) (q (w 0xac2698303019e 0x82c0c24061804e 0x1a3434e40cf8fca 0x181405783a300e6) (w 0x7f432686510b0e 0x38c06786951042 0x9c2dc86a106ba 0xc35583e9004a))) (q (q (w 0x1a7c2108a9f0d26 0x90409940af80c2 0x20d42d6822106b2 0x7d434c851b033e) (w 0x9c270830504ae 0xc35584c70842 0x1a7c05786ad099a 0x33c34a40af80c2)) (q (w 0x1a82057c3e9015e 0x20a067c06306ba 0xce407ac2ed109a 0x2adc04983050676) (w 0xd740a58693040a 0x194c2af86510c0a 0xf5c26a869907d2 0x185c1f7800709ce)))) (q (q (q (w 0x14dc35584910c9a 0xecc01580630d42 0xa405786a30816 0x61a096c0610d3e) (w 0x1a741d18693060a 0x80c0d286a1068e 0x135434c812d0d2a 0x194430b860507ae)) (q (w 0xd7420584910c9a 0x14dc03186ab0d42 0x18434f80290056 0x1e22030c0af0d46) (w 0x1a8c014847d1132 0x18435684cd015e 0x2bc35440618d52 0x1843f68694815f))) (q (q (w 0x18426f412d8d52 0x81428d41338d52 0x16d4354813303ea 0x4b60968a7f0c3a) (w 0x4b41d980af0d45 0x2be35480610fa6 0x18426a87d10d31 0xa72030c6a9015e)) (q (w 0x9401582f70536 0x1a92057c0610d4a 0x82c096c0610f96 0x19342d781de8267) (w 0x1a5401480271042 0x33e06786990266 0x904410886112b9 0x134428d85ad07aa)))))) (q (q (q (q (q (w 0x4cc34a80cf0d5a 0x33e34c812d03ea 0x4cc1bb801d0d29 0x1a6401385370d5a) (w 0x33c35589350d42 0x136c03086a50826 0xc403086a50826 0x1a52067c0610d4a)) (q (w 0xe243e48699057e 0x114403086a5004e 0x18c29e86ad0d56 0x2be2096c0cf0d46) (w 0x104427d80070066 0x33c3518451098a 0x1a8403086a50836 0x3a003c6ab025a))) (q (q (w 0x2c4c8853f13a2 0x23c3ad87ab006a 0x106c003869d050e 0xc09680610d4a) (w 0x2e48d8692800f 0x1a94003841b09b5 0x7f4450400780c2 0x2bc14f86950d26)) (q (w 0x162c15184110d46 0xcac2f685f1017a 0x1a84181806b067e 0x94013802b00c6) (w 0x3e14a80070d3e 0xa443483890d31 0x1c34f80610d4a 0x1f2435240358056)))) (q (q (q (w 0xdec01a869500c2 0x3c35680070d3e 0x3e03086a50016 0x1a9400783430015) (w 0x2e003869f00c2 0x3e00589c90d39 0x1a7c013837b0039 0x1c03186ad01da)) (q (w 0x3c34c800b0d3a 0x7ec1a080b2806b 0x96012802701c6 0x23e29b88cb0d55) (w 0x21fc04782a10d59 0x7dc0f285af0cb6 0x1a4c0738695033e 0x135c01a86a1004a))) (q (q (w 0xa4013800f0d32 0x1c34f80610d4a 0x160c323800b0d3a 0x1a4c4ac8698801f) (w 0xcac199834109ae 0x9c015830300d6 0x1a7420c80070d3e 0xc9403086a50016)) (q (w 0x1aa401a86a1001e 0x130403f80e4800f 0x1c3b1400b88d6 0xf040ed400f8076) (w 0x2740f54025883a 0x253c31a402783de 0x3e420686d68053 0x1b42015c6170ab6))))) (q (q (q (q (w 0x3ac366403581d6 0x1ae01d879e80c3 0x23e003803b0b45 0x13601d80070099) (w 0x276003803b0f51 0x2be003803b0ec1 0x1df2059c0070eed 0x1c2a840bd800e)) (q (w 0xec0038774819f 0x39e01d877e81cb 0x3b6003803b05f1 0x3e6003803b02cd) (w 0x15da096c03b105d 0xec2504133800e 0xec322414b800e 0x1c01d844a829b))) (q (q (w 0x1c01d820682cb 0x5c6003854682cf 0x114a0bac03b0431 0x155a0c5c0070076) (w 0x17420c8c03b000e 0x2c0a003c0070076 0x165405c8a75104e 0xd0c1c8403b8e82)) (q (w 0x1c3c38e86d9010e 0x1c8c0b386e68327 0x5fc38e41678cf6 0xd601a870882ff) (w 0x229a0ccc4430e39 0x1c9a0d6c47d0b12 0x39c2a441c981d6 0x270404081bc81cf)))) (q (q (q (w 0x76e04d8744837b 0x6f60de83dd0639 0x9d41888053062d 0x2c50f41e591de) (w 0xa1c2468aec83cf 0x10242b3873f082a 0xc4404081bc83d7 0x14c234822708d2)) (q (w 0x7be10082c4837b 0x16ec109815101c9 0x8cc34384ad0b8a 0x4940ad41f18e0a) (w 0x7ce190804682b7 0xadc10b81f10b31 0x18c019809f0e8e 0x7c63a583890e0a))) (q (q (w 0x1fa405281210369 0x84c2cc8355003a 0x1bcc25680a3042e 0x2860bb80a0803b) (w 0x16a412085bb0039 0xf341f484ad060a 0x236c3a787050dbe 0x1f2c0fa81f10712)) (q (w 0x763a586f3053e 0x236c00e81230e45 0xa7c36f81f10e9e 0x4c438a83890e0a) (w 0x1f2400ec74b0de6 0x1f2451041238e96 0x1ce2091c74b0246 0x4fc46241778816))))))))) (q (q (q (q (q (q (q (q (w 0x4fe13982dd05aa 0x1d3c147859508fd 0x8cc1b8806313da 0x18dc48a8971027e) (w 0x23c40b5831b062e 0x1c14207871504e6 0x5dc449829f04ae 0x102427084db0e82)) (q (w 0x1bb2091c74b0246 0x1b944dd83290e26 0x1b8c30089c90ab6 0x1b9c4398771073a) (w 0x1b3407184ab094e 0x157c51b4177853e 0xd7436683a30c12 0xdc20f8c4c70dd2))) (q (q (w 0x9cc47481d3027e 0x138412b81f10dca 0x74e2638409053e 0x7c6373834102ed) (w 0x1b34374835d03a6 0x252a0e9c29f098e 0x81e2568201874e 0x83e19c89db1229)) (q (w 0x83c03281291029 0x103c37683b90486 0x634422801b0dca 0xc1414f84091186) (w 0x1ecc15881da80cb 0x103c03685150dda 0x1b94004826f0cb6 0x78c0ea831b0b5e)))) (q (q (q (w 0xce440d8085122a 0xd9c4d48adb022a 0x81c373830500ca 0x95c0fa86e3119e) (w 0x74c031888909c2 0x1b3420484ad094e 0x2614f8123098e 0x82c287818515cd)) (q (w 0xa7c00480658f92 0x1b613d88128013 0x21c2091c15b00f5 0x1c419640098012) (w 0x74e146818880e3 0x1ec182812f0399 0x18ec3b88726825f 0x7560e4873a839b))) (q (q (w 0x2451387c11441 0x10243e040098812 0xda42a0801083b7 0x12dc25f838b0636) (w 0x36c2d083c3004a 0x159c39f880f0f62 0x76c204835303d6 0x5d40574011860a)) (q (w 0x460088008804b 0x1b7206dc07f03cd 0x1c0c53380db0402 0x12b42b3873f00be) (w 0x1c840ed85110812 0x1c20bac1db0022 0x196c4b6855b0212 0x21ec136877908d6))))) (q (q (q (q (w 0x98c014831d0e5a 0xdb439084ab094e 0x672014c07f046a 0xe72014c0290982) (w 0x1de432f860506a2 0x1cb443d863501c6 0x1c636e82350e42 0xbf4122850105bd)) (q (w 0xa4038856704e2 0x5d4193822706da 0x240ed8011056a 0x1c0c3b886dc8053) (w 0xc9c396805f01b6 0x17e1ac836d06ca 0xdc4a789b9017d 0x4a01bc07f0412))) (q (q (w 0xf4c2f8858b009a 0x7ec396863501c6 0x4e39086dd010e 0x14e4193822710bd) (w 0x1c0c01b801312ae 0x1cfc208805f01ae 0x1c84014874d0ace 0x10240ed87370022)) (q (w 0x3ac44440118012 0x21b437186cd021e 0x1b944e48ab70006 0x24d426486e90822) (w 0x75436b40138812 0x272455b886d0dfa 0x21e42ee4029926a 0x1bf401bc72701c6)))) (q (q (q (w 0x56c36b801b103e 0x103c17b87331236 0xc08780290e1a 0x24d400987270956) (w 0x2400886f10812 0x1429685308023 0x10244364013871a 0xd44418405f8012)) (q (w 0x12ac30f88b1155a 0x7a2038c86f1112 0x1b5438c86fb010e 0x1b8c03086e6810f) (w 0x21c19f807080c3 0x157c55682570c3e 0x197c33085af0c0a 0x129c43787fd0cb6))) (q (q (w 0x17c444829f0006 0x2420489350022 0x1c6316831880bf 0xee43db81831575) (w 0x230c27f80d0817f 0x102402f888f02d6 0x105a02fc0110012 0x6f40f284e509c6)) (q (w 0x24204805f00a6 0x22ca004c8710022 0x22c034401180ae 0x14c0de81e480bf) (w 0x24dc078817280a7 0xf7c0bd83e308d2 0x35e0978a5c8117 0xa2c102812b0c49)))))) (q (q (q (q (q (w 0x297400d8189161e 0xee40bd89371186 0x1ea06dc0c712b2 0x269404540eb8216) (w 0xf8c06d80eb0986 0xad443880530772 0x220c07b80708117 0x9bc13a8af50986)) (q (w 0xc1dc808b04e6 0x11a455e407190e2 0xee4038836f126e 0x1c4182812280e3) (w 0x1ba2038c08b04e6 0x43c01484c900c2 0x24d448d815b0f82 0x21b4444830500f6))) (q (q (w 0x22e0df86fc8053 0xa6038802910e1 0x36e37e84c90dc5 0x3ae39384c90dd1) (w 0xa643880c70051 0x281440f89c90035 0x21c403889590052 0x15406c80448053)) (q (w 0x27942b1801b0a6e 0x2564014850f0f4a 0x1674384402990e2 0x1f0443840458da6) (w 0xbdc319866a80ab 0x36648d8870818f 0x18426481c90dad 0x3ac06d85371112)))) (q (q (q (w 0x13243664061821e 0x22e06d808b07a6 0x364001806109b5 0x24d4038802900aa) (w 0x86c130402990e2 0xc441586e30dca 0xd7436681f1060a 0xa7c1dc801d098e)) (q (w 0xc601488711442 0x15639784c70dd1 0x131c371856d0b51 0x29bc0c7801d088a) (w 0x20ac0e981f501ae 0xad4256830509c2 0x18c4448a210772 0x21c4014803100aa))) (q (q (w 0x81c14f86cc80c3 0x222451086e3119e 0x15403086e700c6 0x95c43880290062) (w 0xc643880291442 0x288401884c70039 0xa643887c90052 0x131436b81cd0df9)) (q (w 0xc1442d84ab008e 0x1c9c17b80368063 0xa201bc6fd0e36 0x274c03d40298836) (w 0x21c2023c07f020e 0x8c18c40298052 0x1c610489f480c3 0x35e38684c90dc9))))) (q (q (q (q (w 0x36625584a9110d 0x1a5a078c04903b9 0x140c03840f785ee 0x342083c07f126e) (w 0x346211836f08d2 0x42e28483ab0a15 0x362091c0ed093d 0xc38f8375067e)) (q (w 0x36604d87110e7a 0x84c17b84290b6d 0x12a42ba86150b76 0x642095c009095a) (w 0x1794118812b0cf2 0x24dc0ae809b0642 0xd24085821501b2 0x21c40318537111e))) (q (q (w 0x642095c0090052 0x36449b815d0cf6 0x21c429b888f0692 0xc09580090052) (w 0x4ae43885370a0e 0x4ac01486810321 0x141c49b815d01b2 0xd2444780290012)) (q (w 0x1d7206cc8710a6e 0x179429b801312f6 0xdd438e412b80c6 0x4ac3cb80e8825f) (w 0xd2401480d90196 0x32e43885370216 0x220436a83551285 0x12a4095871901d2)))) (q (q (q (w 0x26c29b80090956 0x21c403180290e52 0xd24065870b0006 0x21c40318537111e) (w 0x36600188708197 0x24d415983d90619 0x136a0adc3650a7a 0x5920b9c3d90a02)) (q (w 0x22145458035007e 0x20742d784ad046e 0x5d6004865b0cba 0x5d437c82930ded) (w 0x5d40c986fe82eb 0x5d601488710136 0x21a008c3bb0021 0x7d4029829f02ea))) (q (q (w 0x29e432d85af09c2 0x56c4378029094e 0x21c4065888901b2 0x230c25e808c810f) (w 0x129c52a8718811b 0x95c04341758952 0x136c2818011011a 0x10844388173056a)) (q (w 0x1084008408790e2 0x19ec0b2401188be 0x1c42046c7ef0e3e 0x5d404686790322) (w 0x196c30b809b0012 0x197c302865d103a 0x2224014886f1206 0x24dc0ae80d110e2))))))) (q (q (q (q (q (q (w 0x56c008850d06b2 0x32c04380d9056a 0x95c37b417390e2 0x1c2433c870f025a) (w 0x6dc3c281750cd6 0x20740b9844509fe 0x196c32e85af0c2e 0x42c008809b1206)) (q (w 0x3640ad886f010e 0xad402980cb1112 0x4643880290012 0xbd430780190245) (w 0x28040ba865d103a 0x21bc481865b0c2e 0x111c57b40198012 0x196c30b8a010032))) (q (q (w 0x4401480091206 0x21c443788890136 0x21c44e4808a8033 0x43c55b801101d6) (w 0x240c32d855b0022 0x6428788710052 0x66438888910de 0x5f4238855d0451)) (q (w 0x14f428c830d03ae 0xc00c405386ca 0x66438801100a6 0x1bb44a1880101ad) (w 0x21e25584a90d9a 0x1b5c4a188010e19 0xdd404384c90e66 0x12ac254810f01d6)))) (q (q (q (w 0x22e317866a810f 0x21a065c3750e15 0x14dc04d800902a6 0x4ac00880530bca) (w 0xa4438801901b2 0x21c400c853703b2 0x2f402082b88023 0x4421380af0bc2)) (q (w 0x281c1a0849c8023 0x1814001850f0e3a 0x6636c87290cbe 0x2242020c3450089) (w 0x8342708271055e 0x14c4d8831e80a7 0x2c2aa81cb02f2 0x26c406489ac8017))) (q (q (w 0x17a029c0f106e2 0xec53c80590c7a 0xb444480710276 0x129c02980631352) (w 0x6941ac820d09c2 0xc6c16c89510c96 0x69c55b807b0632 0x11a029ca2100fe)) (q (w 0x145c3a04047841a 0x2414f805280bf 0x14e00888710052 0x1c639984c50e81) (w 0x6b2043c4c50dad 0x1c9c25385b10c76 0x2352057c889098a 0x211447480731506))))) (q (q (q (q (w 0xb6415380508193 0x15145248a7281b3 0x1e4c13c82ed04be 0x1cc05880850676) (w 0x3c454a80d90636 0xc42c386170192 0x3dc27087230c02 0x27c1a28a1703e6)) (q (w 0xad425584a70e5e 0x1c443881d10012 0x1b7c0fd87150052 0x216a018c01100a6) (w 0x18c01688db00da 0x1b7c38a81fb0062 0xa403881d100a6 0x21c4008850f0416))) (q (q (w 0x1b411b88888063 0x12ac01b885b00c6 0x3da01bc1fb03a2 0x7c393834501c2) (w 0x131436b870d006e 0xa4038850f0062 0x198c438801100a6 0x74402988710052)) (q (w 0xeec03c88248063 0x186451580378aea 0x1c8c53a878f0bda 0x2415a84ab0952) (w 0x1b7c0188a2110e2 0x1c54014874100a6 0x15c1f0409f8022 0x2352058c3bb00f2)))) (q (q (q (w 0x113407240c9915e 0x1cbc1a280c70582 0x1a1c004837315b6 0x1d1c04d87150dbe) (w 0xad451084210162 0x237c42283590022 0x14c2f988d50192 0x27c0e880290062)) (q (w 0x14d446d40e190e2 0xa443c182ef0462 0x1d1c070881b04f2 0x17cc46a80850162) (w 0x1d0437981f9013e 0x2415a84ad0dbe 0x10840e880530052 0x21c400880311442))) (q (q (w 0x1e0c0318848813f 0x26c37684ad0c26 0x31a070c4c70dde 0xdcc56d8055068a) (w 0xd6407082791036 0x237c04d899d108a 0x3240fa80b1010a 0xad42f984e111aa)) (q (w 0x10840e880290012 0x1b3443880111442 0x27c26386e500a6 0xdc50540b18062) (w 0x9ec3c785ed0c32 0x1b3437280b10dce 0x12a404f84c70dda 0xa400482b50956)))))) (q (q (q (q (q (w 0xc4510805310e2 0xf5403440378022 0xb341bd865908fe 0x1e4c222823702ce) (w 0x18c56d88c51112 0x1cc48a8371022a 0xc6c1ac813f0096 0x9cc461809b0c6e)) (q (w 0xdc0b582ff12be 0x7440188a210842 0x14c00888710052 0x13e410286e28063) (w 0x288201bc4c705fe 0x4401b809f8a1e 0x1c1201bc8710062 0x4443880371392))) (q (q (w 0xd740bb40378062 0x95c43840b1898e 0x1c8c07d8942818f 0x12a436f87410e2a) (w 0x6ac01340eb8956 0x131c45586e2804f 0x6c43880110e0a 0x31c0148053006e)) (q (w 0x131438240c78062 0xe3c0a040fb8dfa 0x207442387350217 0x25cc06983a30c06) (w 0x131431d870d060a 0x17f441841158726 0xe4c31d811510b6 0x131438680711442)))) (q (q (q (w 0x2a642bf885a822b 0x1c9c031802d1112 0x131436b870d022a 0x1c401b80530012) (w 0x3ec0d288710052 0x440638a210062 0xb42bf8a84822b 0x2403188890172)) (q (w 0xa40388a2110e2 0x45439c80370e2a 0x101a096c0c70022 0x19ac13c8a150c86) (w 0x28840d284a71606 0x42c033413f860a 0x180c30b881d027e 0x25cc06980f70c02))) (q (q (w 0x1c543978345060a 0x69402986df025a 0x31c510803101f6 0x240148871006e) (w 0x552018c011022a 0x216c4dd855b0c02 0x31c01480710062 0x1c54029812d0e5e)) (q (w 0x460088037022a 0x1f3c19d80dd1319 0xa625c87eb0f46 0xc626280af0e19) (w 0x14844b4897f0511 0x2640168a290a3e 0x288410187df0052 0x132a014c0030022))))) (q (q (q (q (w 0x131c37240018002 0x131c366402d8e2a 0x95c01440378dbe 0x14409a881a8053) (w 0x2882029c4b90676 0x10c001829f030e 0x10e00884bb0972 0x9e405a860301ed)) (q (w 0x139c28f809b1036 0x15457c834505ee 0x10c01b84b70012 0x288421084db005a) (w 0x275a04cc0030022 0x118c2198461024a 0x12dc0c7856900f2 0x26443c940af8842))) (q (q (w 0x4940948901000a 0x2bc27440b58486 0x44510809900c6 0x36418d40998006) (w 0x6bc0d640af908a 0xf43ab8aa10062 0x7c0d884a71112 0xc5c1ac800300e2)) (q (w 0x14c3e080af009e 0x1f2425b84bb0b92 0x12e402180290132 0x1a43f840318022) (w 0x185430d83d50c0a 0x139c50a809b07d6 0x13c18b83590062 0x7c0388279015e)))) (q (q (q (w 0x17243e487c100a6 0x12a425380030132 0x12ec25c84b70012 0xa602180290022) (w 0xc639784c50e4d 0x1c3201ec0870dbd 0x2352021c715098a 0x131c371404f814e)) (q (w 0x1b439140538e0a 0x28bc26381f90e82 0xa414f80370472 0x1b60168a210a22) (w 0x81a043c29f1441 0x131c3738511119e 0x7404380370052 0x1722036ca2100da))) (q (q (w 0x44043c4bb096e 0x2640e4803c8133 0x216a053c06d098a 0x12ec25b84eb0b92) (w 0x2057c0290022 0xadc3b68447089a 0x139438f809b05ee 0x240d880af0e46)) (q (w 0x1c2437c867b0022 0x21bc30f40018052 0xe4c28880290002 0x294433781648003) (w 0x19742ad881d0f7a 0x26c11c851d0cb6 0x2425584a709ca 0x2be19f83790022)))))))) (q (q (q (q (q (w 0x29c36f8aa90f79 0xa4255833f015e 0x2be00083790726 0x41c980a70e29) (w 0x139456b40a7815e 0x1ef42ad865b014e 0x12ac05786d10682 0xde41c980290022)) (q (w 0xd443f740a78002 0x1c043ca865f0c0a 0x2be1bc801109ca 0x31e07d808700a5) (w 0x405386f7015e 0x31c00840018022 0x250c20d86fe814f 0x139449a809b06f6))) (q (q (w 0x1b3c37b86fb014e 0x4400484ab0952 0xd0c33340a78002 0x2be2ac84ad0956) (w 0x1c32063c0a70da2 0x21c48b82f10686 0x21c26289bc810f 0x1b4233865b14de)) (q (w 0x14440148011095a 0xe82043c0c7014e 0x14740fa865b0b5e 0x8e429e837b09be) (w 0x1394057809b0e16 0x129c05380c7010e 0x782043c0010022 0x137c11c81f500d6)))) (q (q (q (w 0x19ec25684a70a7a 0x136026858c80d7 0x1ac42d85c900d9 0x12ec25b865b0b5e) (w 0x21c38c86f90022 0x1c72035c0010052 0x26c23e84370826 0x216c03685db027a)) (q (w 0x4425c84b7094e 0x1ac00087190df2 0x205a000c029010e 0x1ac00084e50136) (w 0x241a000c011094e 0xc5c26f80bb13f2 0x12e41b2853d0716 0x14e036805280d7))) (q (q (w 0x4425d806b0336 0x12e40c3406b8002 0x400880530976 0x1324505405380d6) (w 0x2414f891b1402 0x44272802900d7 0x196c30b800100a6 0x253c083855c80db)) (q (w 0x1b409e40878972 0x14c272809b010e 0xa400884a70002 0x196c30b806a8003) (w 0x144429e886f0a26 0x44272809b0052 0x14e25380011102 0x2882035c57f0dd9))))) (q (q (q (q (w 0x14e000805304ae 0x22ea036c5110171 0x1b9a036c06d098e 0xa400484c700d6) (w 0x2402f806d005a 0x17e036802d0052 0x288402f841315c5 0x400884bb096e)) (q (w 0x81420d8b1680bf 0x1b6008800100d7 0x5d455683510119 0x185c40e86050abe) (w 0x196c32e865f0cc2 0x129c49a886f0ffa 0x14c28880290012 0x4402f84e50136))) (q (q (w 0x1084500405380da 0x129c3fe865b0c2e 0x2443787850992 0x4427285110052) (w 0x1f64029806d00be 0x1f7a029c00100be 0x9c52580f309fa 0xfb408e87a302ae)) (q (w 0x1ff432d86170032 0x80c00484a9094e 0x139404d800100a6 0xa4288801110de) (w 0x1f0c02980010182 0x6600080530406 0x4ec0cd89431595 0x216c03886650076)))) (q (q (w 0x2425584a9094e 0xee28880110976 0xea02fc09900a5 0xa402f807108fa) (w 0x92201dc01900a6 0xc4038866508fa 0x242e484a910b6 0xa400884bb096e)) (w 0x1ac01d801900a6 0xc0110002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121506266901815371),(1,16980582615),(2,13825851550),(3,325),(4,7852597323),(5,76171514019595037682376852),(6,9224435015573143109795),(7,4),(8,16778174539),(9,77380661420836925560438942),(13,13423018121),(14,76170850062906970856136779),(15,1121521666642075848),(16,1026932878649893058),(17,106664775925909),(18,5100773380),(19,7896035226495579611288),(20,1121514518137970763),(21,8539458989738507274861716036984887),(22,1135017069340696648),(23,631420452360492119442897518771),(24,1135032465456275552),(25,140204444573927),(26,64684910731629113526255671),(27,1135006072345370648),(28,123156108116120),(30,1135032460624437272),(31,188421),(32,7139938079274101359817802390249497),(33,1135032463845662792),(34,871574472567639326149634097238),(35,136904567070873),(37,13691617436),(38,293),(39,69521167628621112237293717),(40,68916704736829846500851864),(42,1135030263480229984),(43,9224435015574619766949),(44,619041052447253662610488795284),(45,563006585048932388),(46,210573187850293),(48,990907379763028130),(49,17114800353),(50,136904567070872),(51,136904902967407),(52,208915598770268),(55,9224389968030520770711),(56,1135033565236338790),(58,229256698241077),(59,106663500783765),(60,1121526615115612389),(61,1728674),(62,115461405778073),(65,1035941177416278210),(68,152837887819799),(69,13023896771378562211913),(71,104576031423286145467113476),(74,8560320682280187363477),(75,8523409190180558913688),(77,16712024175),(78,396),(79,1135044010597490805),(80,8744801651957569994888),(81,1445773686409199671),(84,13134604255219493412869),(85,37782326334113491792052260),(86,210015244443710),(88,616563358463309494627959840856),(89,3186692),(90,70126220951347771219656871),(91,69521167628621112438628501),(94,3219460),(95,75264192600718287710904456),(97,140754200354969),(100,1035946125218586783),(101,1008916274069823560),(103,3317764),(104,139103590654153),(105,1026945524040269972),(106,1031425481885646996),(107,1026930678283804744),(108,576948975233134506429841326232),(109,1026920782679154742),(111,9482775003194067247254),(112,2776761319731862385956257715252901797199011862),(114,5100634116),(115,108203214782563847118823428),(116,1153061709118300342),(117,41875347376095512391249420887035592808),(118,5100675076),(119,126457461932231),(120,138553499295917),(122,42706621948559177211712131425008803990),(124,4686035974915774136324),(126,9187519005577887252632),(128,160532187676709),(129,160535408902181),(130,160535408967717),(131,1157564207287672985),(134,4686036009554618990699),(135,1026938374865199190),(140,77682265605381132465660105),(141,1121519464665522312),(143,60450903135180878997282870),(144,459422140459180069),(145,13577299093589848588292),(147,140204713123993),(149,631425893818128127314141823182),(151,1035945568885284959),(152,15504023753),(153,762601591790596534689587200004),(155,140754468823221),(156,1135030265761734742),(157,76776087740495375190974559),(160,9224430482284956893333),(162,136904902172783),(164,572022030372085785),(165,111225234156669792835674116),(166,1042376646386529518625174773764),(167,1711496516294647861),(172,75566571647587285130903714),(176,229264885522485),(179,76170222652902943381446676),(180,27985420341),(182,13826089157),(184,6845423620),(191,1035953272982888534),(192,38387711806333064151908414),(194,1121522213646164149),(195,76171514123192122763264153),(197,13577258555144009228292),(198,125909182677157),(199,1062977070778040545),(200,58828905611268),(204,11438017271274176446566),(205,123707206287513),(206,116010624893081),(211,136901345697940),(212,1121526615115604149),(217,178125917454405),(218,11363464596172608667668),(219,15369732297),(221,11363716797751741530117),(228,68917036431391018933739545),(235,1139548161390157976),(236,17181909145),(239,1396146124611698710),(246,16711983288),(247,127558718251189),(255,170160791926438952717994361940140217565234),(291,1044962122512498852),(299,16711983287),(300,9298285043914112540867),(301,13691871431),(303,1035952722691031239),(318,25502392421),(319,140203773485214),(331,38387748641266718827282512),(335,16711983257),(336,1720444883154165815),(340,9445746396615687733397),(351,4686036004052966744086),(353,1062977070778040501),(363,38387674881315869708238898),(369,633893310308976780557361021077),(378,13577299091390624178253),(383,136904567234744),(393,117659824447540),(410,118211594526868),(419,16711753912),(420,140754468823269),(422,208915598663733),(451,9408911461311745548489),(452,16711999671),(455,1126029113553232035),(459,2535573579909677812471926071099424),(485,1053967670552928328),(490,3416445),(506,1387177408465379364),(508,1035945570563047519),(551,4612181473217049231402),(556,1657393389731905581),(565,13020602547),(567,1715931938416296016),(569,138554371817629),(584,208915598712929),(590,871579309156577703223611867224),(602,15532689998597723930674),(615,563000534647611412),(635,1121524962491711542),(636,136904567234741),(637,37783212003037601944313929),(642,14094348423388057296958),(647,16711753909),(658,37782879930115227409481788),(674,140202699579566),(678,1711436584387575861),(685,3449175),(686,140754199945369),(687,3547457),(688,4686036009554618974302),(695,3416427),(701,3186967),(703,38387711806330864860323913),(704,1612347497383649353),(706,13134550211474074542085),(711,3252517),(716,175925551865888),(722,3449141),(724,1030031100196445177233518551090),(727,3449143),(735,563000535117373482),(740,1121522216464720050),(742,210015244697697),(745,29319845655361181729611801),(746,33249445000046867766763593),(757,210015244501047),(759,3416411),(761,8486470657790595989656),(762,15385116046008047517746),(765,569507428882103400534677094460),(770,3514721),(775,3449189),(776,1396180759362314262),(779,3449191),(783,554661821846625320150265217110),(784,3481963),(795,14094467229),(796,1135030265494208708),(798,128658162294893),(801,137454725652658),(811,1630362445917511754),(818,9298194966421657608264),(820,13577290084191100805168),(821,13577299093589848760393),(824,1474612),(836,3800466180031243804745),(839,1121499673590669476),(858,11806488217657130024985),(865,1884262),(939,9372081023009688846360),(940,968389381894627481),(941,1044962121573097670),(942,9445881522749269983391),(943,1396180759429439510),(949,208915598712885),(951,9224430498228949393557),(953,767591741024680021946532798519),(960,4612154448320549060676),(963,1441220603993841712),(965,3383659),(968,948297737684203803399936188441),(969,14899929238),(972,623997346445266223230250188997),(973,93694961032856553415655449),(976,1711436585663037537),(979,14430027926),(988,1711436585662947388),(996,16711999669),(1000,17181909175),(1003,1720444884563583038),(1005,1638472),(1008,1035945574119956532),(1009,139104932667518),(1010,1121522766421868725),(1011,1400689309610860599),(1012,4685896363877215911974),(1014,17181909173),(1018,11363716799950899028004),(1022,210015244697694),(1028,37783212003037051785543722),(1029,1873531533873578016),(1032,115759000938956105846243350),(1035,210015244697710),(1037,14899929286),(1038,3481969),(1040,208915598639157),(1045,1044961022799659209),(1046,2231322579063310946033274303692870),(1048,1585320401323089993),(1051,13134604257418516668484),(1053,1008923976489754678),(1055,292188911736103794318655406130),(1056,128658297356387),(1057,1728598),(1058,14765711508),(1059,13577366647034436395081),(1061,100067638968377),(1063,139653413519479),(1064,314474553264303625318252863541),(1069,1135032464785186902),(1070,1144051210120855767),(1077,114857251076344197847416884),(1079,139653010866271),(1080,248),(1082,1008923976355536948),(1084,1026943874704900191),(1087,140754200355017),(1092,2080894),(1093,1153060609606901948),(1094,38386973832962032418594841),(1097,16711983285),(1099,911194599339529463560217116776),(1102,999917328870596761),(1103,1148547112495603894),(1106,14429184023),(1109,9187514502527948595336),(1115,4612208489314235375641),(1117,1035926878865449012),(1118,1835104),(1128,11806479210458009501721),(1129,1396185707231764502),(1130,1035946125218586774),(1131,12986944728738331992096),(1132,1441205211233689625),(1136,4612122919274195583029),(1140,14765711556),(1141,129208187396297),(1142,125357950304453),(1147,886468435344656947932553732169),(1154,1490998),(1158,2064508),(1165,16711999641),(1167,16711999672),(1171,45641561907946016458858549),(1172,563003285574180889),(1176,1630363545429123146),(1178,139104932921569),(1183,11437512784544503603238),(1186,8744675526429528965284),(1191,120960373399705),(1192,1026945523302072517),(1197,12618144960200764481609),(1201,4685936921015491215398),(1210,1387177408398270500),(1211,1121522214787014809),(1216,1441220606745305113),(1217,96720780994744668453085236),(1220,12215287859),(1226,1441220604396503085),(1227,9372081023009689075764),(1230,1053941277240696884),(1235,103366958043230825345597513),(1236,15101305004),(1245,1540287703919812681),(1252,16711753911),(1278,126458199982199),(1279,8412724221584354345055),(1281,911194599560890415535616696344),(1284,96722552080350624540196966),(1288,139653413257335),(1290,138554170441837),(1291,1144052860529148088),(1293,16913113277),(1296,138553767395445),(1298,41543162098845817585492204413221437602),(1313,9372081023009689092150),(1316,9224435015574619766959),(1318,1058470720022175893),(1329,1053942376886517823),(1335,17047142463),(1347,1035945569489346646),(1348,1053965468308422689),(1354,1135037413527888044),(1359,16712007833),(1370,9372081023009689354326),(1371,16711753881),(1372,8518926505971050495403140542300240),(1380,14094366441079263117374),(1381,8486529178192841777176),(1382,13355938164705535516714),(1394,12654903335411560087584),(1395,75264118804718850565120152),(1400,900803494867959841),(1405,886433985165155486512920133705),(1407,70125114025090762927292580),(1416,1657385143193370669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x216c0218a150ba9 0x1f2404d80710062 0x12ec25b84a90b92 0x139c27180630052) (w 0x6600880011112 0x1b4438489290e15 0x7407540318dee 0x26c0588a210012)) (q (w 0xdc1a284e70052 0x18c02a802d053e 0x222427180191442 0x20aa000c0110002) (w 0x2625c84b7083e 0x660088001013e 0x36c0018ab70ee5 0x205c32d85af1392))) (q (q (w 0x2224287809b094e 0x2400c84e509c6 0x642000c0110002 0x4438400982a2) (w 0x11f4207857e8003 0x195c0048acc8023 0x2b944d340198c42 0x185c2ad88f6803b)) (q (w 0x23a431b83708053 0x13c422402d860a 0x964526403b91d2 0x23a442288d50f32) (w 0x195c00381b28087 0x1c8c248871a800f 0x20c1778438809f 0x11bc034405384b6)))) (q (q (q (w 0x1cac1ba871e80ab 0x1ae000818080bf 0x392036c12f0e51 0x10b440482b702be) (w 0x17c224809b095e 0x25d432786210442 0x20ec0cf81f70376 0x19342d284c70712)) (q (w 0x21bc0198875029e 0x40c059858c80e3 0xb6c025815d0107 0x21e412383e108e6) (w 0xd2c0ff83b1076a 0x3fc02f809b09d6 0x10c40af80828097 0x6ec038804b1262))) (q (q (w 0x18840fb8975033e 0x53c326864f0b4a 0x21d422484c70442 0xcc02f809b0836) (w 0x12e43783891076 0x414111815f089d 0x1f2402540718202 0x1c654380708097)) (q (w 0x93a041c4590201 0x88c0b184a50732 0x11dc29a82310202 0x1c402f84e70106) (w 0x194c2af805b06e6 0x193c40e809d0b1e 0x102c1e684eb009e 0x21bc228804b00da))))) (q (q (q (q (w 0x22f202dc1b10e32 0x3a02dc05b06ea 0x1dac326860f0152 0x131402d88750816) (w 0xf8202dc04b00da 0x40a038c3bb00f2 0x1884566815f009a 0x7bc573404d8c9e)) (q (w 0x20e43a84f9153e 0x26c036804d029e 0x108407f807100be 0x1124025805b10f2) (w 0x12c07f807100be 0x13602d88790842 0x20e21084c70105 0x38c0fe80ed072d))) (q (q (w 0x21c2878874810f 0x1c2415b8ab70da6 0x207431088470cae 0x17c22487a10c9e) (w 0x21e4041806d0136 0x1c6433d804b00b6 0x25d412b883a810f 0x21d4410864d0b4a)) (q (w 0x21c1dd80790586 0x10842758139009a 0x136025805b10f2 0x21e02d825710f1) (w 0x3fc1db807100bd 0x20ec0cf87f5096a 0x20c21085a5010e 0x134c181805b10f2)))) (q (q (q (w 0x884025806d009a 0x21c326834c810f 0x195c1a584ec810f 0x23622486230c9a) (w 0x185c2c082ff0195 0x45c038805f011a 0x13404388750416 0x16c43c84210106)) (q (w 0x1e4a025c04b00da 0x121c2a280050122 0xb3c54a84391492 0x18c01688e90092) (w 0x32413f404989ce 0x12627380490f32 0x34c1e383c900ed 0x25443cc40498092))) (q (q (w 0x139c23b802d805a 0x8a026c06300ce 0xc6c21c838f078e 0x16e16c82cf0be6) (w 0x10c0788a95009a 0x19c2738477060a 0xc1402d404d80c6 0x11140318043005a)) (q (w 0x562016ca1509ce 0x3bc12f80f1071e 0x32440d88e90be6 0x121c24480050a8a) (w 0x111450a84e7005a 0x234a002c30500c6 0x109449a402d8fce 0x14f40ec4043921a)))))) (q (q (q (q (q (w 0x10b4004842e80b7 0x204428e40098f16 0xcdc19d8373010a 0xb8a02fc0631112) (w 0xc5c18c82a905a6 0x16c0eb83650972 0x10e486853d0086 0xe1a01cc0c50071)) (q (w 0xa1c3ad83370a46 0x2b2202dc41b10fe 0x13dc53186db0f22 0x19c0a2810c80cf) (w 0xa7c12b81ed1422 0x131c03188890442 0x1e41dd818e80cf 0x19e03380778842))) (q (q (w 0x7c09d805d0ff9 0x2224266806709d6 0x1e443eb405d80c6 0x2adc5218acb046e) (w 0x131c275805d1392 0x222426680670442 0x7c38e405d80c6 0x8d40b08659015a)) (q (w 0x17403380631112 0x1e4c1fc40839392 0xafc428808506e6 0x20c50886ff08a2) (w 0x131c033805d0e66 0xba02ec0631112 0x139c1dd84c300a6 0x9bc139830500f2)))) (q (q (q (w 0x71404a402f84ea 0x138418285f30636 0x19e074812a80a7 0x23aa030c07b00c1) (w 0x5c0da40838846 0xa457d4017802a 0x1612043c6170642 0x1b4a046c67f0816)) (q (w 0xd5a048c33f068a 0xd743d084ab0002 0x18e204ac3d50bde 0x246c07e4099859e) (w 0x1b9c34486e4813b 0xb741678438813f 0x1c32053c3170c72 0xdc2057c71b1062))) (q (q (w 0x2c618c831b04da 0x11422384110115 0x11638f871b0e12 0xe6c1ce82f715e1) (w 0x8412a80508117 0x8618283350636 0xd74028c5ff0115 0x6740c340b3812a)) (q (w 0x138c29b80668173 0x4e4224805480cf 0x103c17b8067121a 0x1c6438f81d10136) (w 0x19aa05dc70900c6 0x306034864f103a 0x17cc4ce892711a9 0x74450a87e5053e))))) (q (q (q (q (w 0x302062c233121a 0x26c26a80c5081e 0x306486835d121a 0x193c40e8b1101c9) (w 0x103c02a806905e6 0x149439340558892 0x23a401d8265053e 0x1cac33e805506b2)) (q (w 0x744486821b0182 0xea02ac09b00c6 0xc1418c88e9016e 0x1560018054816f) (w 0x2dc21080d90be5 0x137c26d81d90416 0x1a400c864e816f 0xc486835d0892))) (q (q (w 0x15438886790e16 0x6603180bb0136 0x126001829f0091 0xbe210802f00a5) (w 0xe3c3b783c702b1 0xc541b885f3059e 0xbc0108a95019a 0xc024803b01e2)) (q (w 0xbe2738063060a 0xee02584510165 0x9342e3834f0969 0x4dc10a810f0ba6) (w 0xec48685371116 0x1b4c1a280e303f6 0x8cc38484e70346 0xee38d80630e32)))) (q (q (q (w 0x99c40e80ed0cd1 0x13c22887810c9e 0x76429b890d0272 0x13540bf871b0076) (w 0x1c64384840f0cf6 0x74400c802f00c6 0x5b4174889e8077 0x108403883df00ae)) (q (w 0x139c01d83bb00f2 0x265a00cc1d10032 0x10c275806300ba 0x1d43cd86cc8077) (w 0x2b432d86590b5e 0x29bc4c4884b0093 0x10c12b829f120a 0x122027c0631112))) (q (q (w 0x2414537898903ea 0xec04e891f1236 0x18c4448043009e 0x256c13e87328093) (w 0x196c2ad84eb0cca 0x8d4056865907aa 0xc641ac85fa809f 0x1ccc26081a50022)) (q (w 0x1d5c13e819b00fe 0x19641ea804f0686 0x1994190813b015a 0x1f2410d82350a1e) (w 0x18c44480491126 0x2ad2008c04309d6 0x1f242878893003e 0x12602184eb00c6))))))) (q (q (q (q (q (q (w 0x1d407c80a51015 0x19ec37386d302ce 0x86c27580631112 0x11dc02f404f8086) (w 0x13c00f82870232 0x7d426d84d11086 0x106c4828a6f1312 0xec04e891f1236)) (q (w 0x4402480631112 0x267403586ee803f 0x4c404188bb10d6 0x214070403b89d6) (w 0x103c46a886b04f2 0x1bb4029807700be 0x1b9421084eb1176 0x1d410d83d50076))) (q (q (w 0xa7c425804f0b52 0x29bc48284d11086 0x222400f82571312 0x44024804300c6) (w 0x51c4d4818c80a7 0x25c0c780b50142 0xec00d80530772 0xf5403a8787032a)) (q (w 0x13c42180a30b52 0x241453789891096 0x7c12b8421053e 0x222400880490436) (w 0x137a008c04300c6 0x14dc1a4401f8a6e 0x10e00888bc8077 0x1260088003142d)))) (q (q (q (w 0x17bc3af88a506ad 0x13e2e385c50b5e 0x960fd80250d69 0x14e008853f0ab9) (w 0x69c083807b129d 0x14c02ac07f03b2 0x17630a80e680a7 0x2e03f820d0015)) (q (w 0x1ec02cca1b00b1 0x2c0a181a7039e 0x1fc02384df0a6e 0x14c273811b09c2) (w 0x162005c011041a 0x3540e581cf0982 0x5bc0068022808f 0x7041178643128a))) (q (q (w 0x3604084e71436 0x29a011c0df04fd 0x11ac037802304b2 0x71c01784bf0982) (w 0x11c01c800d0d1e 0x139c00587c90022 0x1ec04c8316801b 0xeec08883db00ae)) (q (w 0x502011c4e70352 0x2a54512402f8386 0xc6c18c88ed05b2 0x44c084807b005e) (w 0x3427384e10046 0x4429f820b0022 0xd74344400d8fda 0xbd401240238086))))) (q (q (q (q (w 0xdd44ff867b0da6 0x1b4a012c0430022 0x94015802f8082 0x157c0cc847d081e) (w 0x19842d7881d0c0a 0x141432d865d0cbe 0x24144558a6f006a 0x6c3e480430022)) (q (w 0x181401740259112 0x1ff432d865f0052 0x9c030402b88fa 0x258c045811d06b2) (w 0x8d4384870d0682 0x197c302802b0da2 0x69432183770ffa 0x213c105818509ca))) (q (q (w 0x4dc29b80251112 0x10c3e4800d0016 0x1c7419f849c804f 0x197c30280270e1e) (w 0x4442783770ffa 0x222400587c90086 0xc00681370a6e 0x1b42005c50f001a)) (q (w 0x24a438e400d8682 0xf441f40278db2 0x9ec27581a31252 0x12c42089fd067e) (w 0x6c45580110062 0x2414013800b0a1e 0x2222017c0430f92 0xbc42d80190ac2)))) (q (q (q (w 0x13ac025863d004e 0x241400580430022 0x27f4287801b1156 0x19c01240278f92) (w 0x2c3e48027121a 0x2c4408040258a1e 0x1644305862907a2 0x48a004c0cf0012)) (q (w 0x15bc302862b11ae 0x2400089310c4e 0x19e4388870d01c6 0xc0c416827b0da2) (w 0x2642081b106ea 0x1c2200fc20b003d 0xe741a08027868a 0x17fc3158a0301c6))) (q (q (w 0xd740c28a15012a 0x4400f890d0096 0x143c00587c90086 0x10a00fc0250416) (w 0x256c24e402586ee 0x22017c091008a 0x1c241e5840b0682 0xbc38786d10e1a)) (q (w 0x10c008809b00ca 0x181432d855b0a1e 0x222401287fd0cbe 0x2c3e4801f109e) (w 0x1c3400388368013 0x10b400084fb0e1e 0x183c40e8621112e 0xd74034864d0c9e)))))) (q (q (q (q (q (w 0x138448680050812 0x19442080490006 0x143c10580090136 0x2c3e480430022) (w 0x11ac03e80b0800f 0x15405c81cf00f6 0x138403f8143034e 0x1c10680110236)) (q (w 0x2619f800c800f 0x2e00480270da5 0x28842638977013d 0xd74008804b000e) (w 0x2432006c043121a 0x62a00fc53711c2 0xa5c32e881d06b6 0x7c444884f0ffa))) (q (q (w 0x1c3c39982f7067e 0xa7c340806d0e3a 0x10c00881d91236 0x106c05f809c803f) (w 0x52a013c205000e 0x9c361402f85ea 0x1bb44e4801f0036 0x14200dc389000e)) (q (w 0x2434025835d02d2 0x10c00580110a6e 0xac0a486d08017 0x2224427804306ee) (w 0x7e00d83891392 0x272400f800b0fa1 0x19a413380ec8017 0x2a422887810e12)))) (q (q (q (w 0x2bc30783b3023e 0x20842ff862b0c9a 0x2434006835d02d2 0x27240e880430a6e) (w 0x102414f81d90036 0x1c6a006c00b153e 0x7e23e8709005e 0x8d406b82d70e19)) (q (w 0x2074046801f1376 0x196c32e860f0ab6 0x222442783770ffa 0x2a7c14f8409001a) (w 0x272400380430016 0x2e0d0801b0712 0x1b32006c2351119 0x2434071853703b2))) (q (q (w 0x21d41898023003a 0xbdc373833f0022 0x2ae200ec043000e 0x7444488bb0052) (w 0x1b9419f840f05ee 0x2c3f086e710ea 0x444e483890036 0x1f6a005c0070086)) (q (w 0x124005401b9392 0x3d426f401d840a 0x8140498759113a 0x13451084fa803f) (w 0xc12b890d000a 0x1c182801f0086 0xfa4207800b052a 0x1b0a002c01d0036))))) (q (q (q (q (w 0x2172002c0050712 0x2602005c011084a 0xdc425835d009e 0x40018ab7121a) (w 0x1c02184a70956 0x1e9a000c005120a 0x2140ca831b15fe 0x18443c38073023a)) (q (w 0x6e407f8233127e 0x28244c183f509aa 0xc141a38a9f03ea 0x144c489050022) (w 0x16bc2d2842500b6 0x1ee4329855f0c9a 0x1f8c003890d0436 0x10c000800b0a22))) (q (q (w 0x246c09987328003 0x5403985a50042 0xd743dc84cf0c9a 0x28840b485c511a2) (w 0x1c4c48003121a 0x7dc10b82330002 0x2e0218005120a 0x2c00ac0070ce1)) (q (w 0x16342bd80888017 0x2654090810303be 0x16b42e280ab0b7e 0x131c0b4835d116e) (w 0x8cc00389890086 0x1448281f7042e 0x6c001890c8037 0x5400583cd0642)))) (q (q (q (w 0xc29f80b68017 0x4400583e90032 0x41908005120a 0x1401d80668003) (w 0x5340b840038002 0x2406881b68017 0x243414f83030016 0x196401f87e902d2)) (q (w 0xdd4150802d0cb6 0x540fb80071312 0x2600289050086 0x4008829f0c3d) (w 0x9400280070012 0x5c423e80868013 0x1b5c32d8ab70e1a 0x19fc0e482a10fd2))) (q (q (w 0x2624008871b13fe 0x540fb8001000e 0x2400289050086 0x10c00681328013) (w 0x16940038989002e 0x1448281f7042e 0x15f2005c0150012 0x17ac3c88089017a)) (q (w 0x169411984d1002e 0x234c00484c9042e 0x241400a81f70b5e 0x10c1bb800b000a) (w 0x2432d85cc8013 0x14482804309a2 0x409386d28013 0x1534093890c8017)))))))) (q (q (q (w 0x10c00a82170c9a 0x172006c0091112 0x13241d9840b0bea 0x3436b866f1412) (w 0xc0c26b89890006 0x8cc2e388d90016 0x4c3ae8477120a 0x2434271853701d2)) (q (w 0x14008864d0a9a 0x5410b80070002 0x600488890086 0x19bc047835b01c9) (w 0x401980c31512 0x14dc00583750606 0x92c0cb854d121a 0x193410988d90b32))) (q (w 0x26242de85c70bf2 0x540fb82170466 0x440048889120a 0x60218007000a) (w 0x85c2d28017001d 0x241400a81f70002 0x871000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z951 84)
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
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R u84 Z1403 84),(R Z2642 u123 123),Z3760⟩,⟨(R u106 Z466 106),Z1775,Z2843,Z3927⟩,⟨(R (R Z866 u17 17) u20 20),Z2064,Z3199,Z4072⟩,⟨(R u71 Z1139 71),Z2415,Z3427,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1494 32),(R u84 Z2688 84),Z3803⟩,⟨Z525,Z1823,(R (R u56 Z2883 56) u64 64),Z3963⟩,⟨(R (R (R Z921 u17 17) u20 20) u23 23),Z2170,Z3241,(R Z4129 u60 60)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z2460 u64 64),Z3563,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨(R u6 Z260 6),(R (R Z1583 u93 93) u96 96),Z2751,Z3861⟩,⟨(R Z578 u108 108),(R u6 Z1915 6),(R u121 Z2944 121),Z4001⟩,⟨(R u84 Z992 84),Z2230,(R (R Z3315 u96 96) u120 120),Z4156⟩,⟨Z1301,(R u121 Z2525 121),Z3613,Z1301⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u65 Z1684 65),Z2785,Z3886⟩,⟨Z739,(R u71 Z1991 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4031⟩,⟨(R u6 Z1067 6),Z2343,Z3341,(R u6 Z1067 6)⟩,⟨Z1344,(R Z2589 u122 122),Z3663,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1415 84),Z2647,Z3764⟩,⟨(R (R Z496 u9 9) u15 15),Z1783,Z2847,Z3937⟩,⟨(R u84 Z873 84),(R u121 (R u106 Z2100 106) 121),(R Z3206 u122 122),Z4103⟩,⟨(R u71 Z1148 71),Z2427,Z3436,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1528 u93 93) u96 96),Z2710,Z3826⟩,⟨Z533,Z1829,(R u57 Z2916 57),(R Z3973 u60 60)⟩,⟨(R u84 Z931 84),Z2191,Z3251,Z4141⟩,⟨(R u121 Z1252 121),(R Z2483 u108 108),Z3570,(R u121 Z1252 121)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1595 32),(R u56 Z2755 56),Z3874⟩,⟨(R u70 Z674 70),(R u6 Z1925 6),(R u57 Z2955 57),Z4011⟩,⟨(R u84 Z1001 84),(R (R Z2247 u42 42) u60 60),Z3320,Z4161⟩,⟨(R Z1318 u122 122),(R u121 Z2532 121),Z3617,(R Z1318 u122 122)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1715 u33 33) u42 42),Z2796,Z3899⟩,⟨(R Z790 u96 96),(R u71 Z1999 71),(R (R Z3155 u93 93) u109 109),Z4055⟩,⟨(R u6 Z1074 6),Z2369,Z3375,(R u6 Z1074 6)⟩,⟨Z1362,Z2594,Z3718,Z1362⟩⟩⟩,⟨⟨⟨Z35,(R u29 (R u13 Z1431 13) 29),(R u56 Z2659 56),Z3780⟩,⟨Z507,Z1794,(R Z2856 u120 120),Z3941⟩,⟨Z880,(R u106 Z2150 106),Z3211,Z4108⟩,⟨(R u71 Z1155 71),(R Z2432 u109 109),Z3495,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1534,(R Z2724 u61 61),Z3830⟩,⟨Z550,(R Z1850 u108 108),(R u57 Z2926 57),Z3979⟩,⟨Z942,Z2195,(R Z3260 u123 123),Z4146⟩,⟨Z1269,Z2488,Z3577,Z1269⟩⟩,⟨⟨(R u71 Z311 71),(R (R u32 Z1612 32) u64 64),(R u56 Z2764 56),Z3878⟩,⟨(R Z682 u77 77),(R u70 Z1941 70),(R u57 Z3012 57),Z4020⟩,⟨(R u29 Z1013 29),(R u45 (R u13 Z2285 13) 45),Z3325,(R u29 Z1013 29)⟩,⟨Z1322,Z2563,Z3632,Z1322⟩⟩,⟨⟨(R Z417 u77 77),(R u106 Z1730 106),(R Z2802 u120 120),Z3907⟩,⟨(R u65 Z826 65),(R u71 Z2004 71),(R (R Z3181 u61 61) u64 64),(R Z4060 u60 60)⟩,⟨(R u70 Z1093 70),(R Z2379 u109 109),Z3384,(R u70 Z1093 70)⟩,⟨(R Z1373 u123 123),Z2618,Z3724,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 (R u29 Z1483 29) 32),Z2681,Z3789⟩,⟨Z519,Z1801,(R u56 Z2875 56),Z3949⟩,⟨Z889,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3235 u61 61) u64 64),Z4124⟩,⟨(R u84 Z1190 84),Z2444,Z3503,(R u84 Z1190 84)⟩⟩,⟨⟨Z189,(R u29 Z1547 29),Z2747,Z3837⟩,⟨Z559,(R (R (R Z1875 u5 5) u33 33) u39 39),(R u121 Z2940 121),Z3986⟩,⟨(R u84 Z982 84),(R (R Z2219 u108 108) u123 123),Z3293,Z4151⟩,⟨Z1292,(R u121 Z2516 121),Z3589,Z1292⟩⟩,⟨⟨Z315,(R u65 Z1676 65),(R u56 Z2768 56),Z3882⟩,⟨(R u71 Z729 71),(R u70 Z1949 70),Z3096,Z4026⟩,⟨(R (R Z1051 u69 69) u93 93),Z2329,Z3333,(R (R Z1051 u69 69) u93 93)⟩,⟨Z1336,Z2579,Z3653,Z1336⟩⟩,⟨⟨(R u106 Z454 106),Z1746,(R u56 Z2807 56),Z3915⟩,⟨(R u65 Z834 65),(R Z2033 u39 39),Z3186,Z4067⟩,⟨(R u70 Z1100 70),Z2388,Z3415,(R u70 Z1100 70)⟩,⟨Z1378,Z2626,Z3737,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1405,(R Z2644 u123 123),Z3761⟩,⟨Z468,Z1777,Z2844,Z3929⟩,⟨(R (R Z868 u17 17) u20 20),(R u57 (R u45 Z2076 45) 57),Z3200,(R Z4074 u60 60)⟩,⟨(R u71 Z1142 71),Z2416,Z3432,(R u71 Z1142 71)⟩⟩,⟨⟨Z88,(R u32 Z1496 32),(R u84 Z2689 84),Z3805⟩,⟨Z527,Z1824,(R (R u56 Z2884 56) u64 64),Z3965⟩,⟨(R u84 Z926 84),Z2177,Z3245,Z4130⟩,⟨(R u57 (R u29 Z1229 29) 57),(R Z2461 u64 64),Z3564,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R Z1584 u93 93) u96 96),Z2752,Z3866⟩,⟨(R Z579 u108 108),(R u6 Z1918 6),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4003⟩,⟨(R u84 Z993 84),Z2232,Z3317,Z4157⟩,⟨Z1303,(R u121 Z2528 121),Z3614,Z1303⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1687,Z2786,Z3895⟩,⟨(R u32 Z758 32),(R u71 Z1993 71),(R u121 Z3132 121),Z4048⟩,⟨(R u6 Z1069 6),(R u106 Z2366 106),Z3351,(R u6 Z1069 6)⟩,⟨Z1345,(R Z2591 u122 122),Z3672,Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1416 84),(R u56 Z2648 56),Z3775⟩,⟨(R Z498 u9 9),Z1784,Z2849,Z3938⟩,⟨(R u84 Z875 84),(R u121 Z2104 121),(R Z3207 u122 122),Z4105⟩,⟨(R u71 Z1150 71),(R Z2429 u109 109),Z3439,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1529 u93 93) u96 96),Z2712,Z3827⟩,⟨Z534,Z1831,(R u57 Z2917 57),Z3975⟩,⟨(R u84 Z933 84),Z2192,Z3257,Z4142⟩,⟨(R u121 Z1257 121),(R Z2484 u108 108),Z3572,(R u121 Z1257 121)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u32 Z1609 32) u64 64),(R u56 Z2756 56),Z3875⟩,⟨(R u70 Z676 70),Z1926,(R (R Z2972 u42 42) u60 60),Z4013⟩,⟨(R u84 Z1002 84),(R u45 Z2278 45),Z3321,(R Z4165 u60 60)⟩,⟨(R Z1319 u122 122),Z2537,Z3618,(R Z1319 u122 122)⟩⟩,⟨⟨(R u65 Z402 65),(R u106 Z1721 106),Z2797,Z3900⟩,⟨(R Z791 u96 96),(R u71 Z2000 71),Z3158,Z4056⟩,⟨(R u70 Z1086 70),Z2371,Z3378,(R u70 Z1086 70)⟩,⟨(R Z1370 u123 123),Z2615,Z3719,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u29 Z1450 29) u61 61),Z2675,Z3784⟩,⟨Z510,Z1795,(R Z2857 u120 120),Z3943⟩,⟨(R u84 Z882 84),(R u106 Z2152 106),(R (R Z3232 u61 61) u64 64),(R Z4110 u60 60)⟩,⟨(R u71 Z1156 71),Z2435,Z3498,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 (R u29 Z1535 29) 32),Z2728,Z3831⟩,⟨Z552,(R Z1851 u108 108),(R u57 Z2927 57),Z3983⟩,⟨Z950,Z2196,(R Z3262 u123 123),Z4147⟩,⟨Z1274,(R u57 Z2490 57),Z3578,Z1274⟩⟩,⟨⟨(R u71 Z312 71),(R (R u32 Z1613 32) u64 64),(R u56 Z2765 56),Z3879⟩,⟨(R u71 Z717 71),(R u70 Z1944 70),(R u57 Z3013 57),Z4022⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R u45 Z2287 45),Z3327,(R (R (R Z1027 u5 5) u17 17) u23 23)⟩,⟨Z1330,Z2564,Z3644,Z1330⟩⟩,⟨⟨Z421,(R u106 Z1733 106),(R Z2803 u120 120),Z3908⟩,⟨(R u65 Z828 65),(R u56 Z2023 56),(R (R Z3182 u61 61) u64 64),Z4061⟩,⟨(R u70 Z1095 70),Z2382,Z3385,(R u70 Z1095 70)⟩,⟨(R Z1374 u123 123),Z2619,Z3725,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 (R u29 Z1485 29) 32),(R u84 Z2682 84),Z3791⟩,⟨Z521,Z1820,(R u56 Z2878 56),Z3950⟩,⟨Z896,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3236 u64 64),Z4125⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z2456 u64 64),Z3517,(R (R Z1213 u96 96) u120 120)⟩⟩,⟨⟨(R u6 Z256 6),Z1578,Z2748,Z3839⟩,⟨Z565,(R (R Z1900 u69 69) u109 109),(R u121 Z2941 121),Z3991⟩,⟨(R u84 Z985 84),(R (R Z2220 u108 108) u123 123),Z3296,Z4152⟩,⟨Z1293,(R u121 Z2519 121),Z3591,Z1293⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u65 Z1679 65),Z2770,Z3883⟩,⟨(R u71 Z730 71),(R u70 Z1950 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4027⟩,⟨(R (R Z1056 u69 69) u93 93),(R u45 Z2331 45),Z3335,(R (R Z1056 u69 69) u93 93)⟩,⟨Z1339,Z2583,Z3654,Z1339⟩⟩,⟨⟨(R u106 Z457 106),Z1754,(R u56 Z2808 56),Z3919⟩,⟨(R u65 Z835 65),Z2042,Z3187,Z4069⟩,⟨(R u70 Z1102 70),(R u45 Z2394 45),Z3422,(R u70 Z1102 70)⟩,⟨(R u32 Z1381 32),Z2630,Z3756,(R u32 Z1381 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u84 Z1410 84),(R Z2645 u123 123),Z3762⟩,⟨Z474,Z1778,Z2845,(R Z3933 u60 60)⟩,⟨(R (R Z869 u17 17) u20 20),(R u121 (R u106 Z2093 106) 121),Z3204,Z4075⟩,⟨(R u71 Z1144 71),Z2418,Z3433,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1525,(R u84 Z2693 84),Z3806⟩,⟨Z528,Z1825,(R (R u56 Z2885 56) u64 64),Z3967⟩,⟨(R u84 Z928 84),Z2180,Z3246,Z4131⟩,⟨(R u121 Z1246 121),Z2464,Z3566,(R u121 Z1246 121)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1589 32),Z2753,Z3868⟩,⟨(R u70 Z670 70),(R u6 Z1920 6),(R u57 Z2951 57),Z4005⟩,⟨(R u84 Z998 84),Z2241,Z3318,(R Z4159 u60 60)⟩,⟨Z1309,(R u121 Z2529 121),Z3615,Z1309⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1693,Z2787,Z3896⟩,⟨(R Z786 u96 96),(R u71 Z1994 71),(R u121 Z3136 121),Z4051⟩,⟨(R u6 Z1071 6),(R u106 Z2367 106),Z3372,(R u6 Z1071 6)⟩,⟨Z1346,(R Z2592 u122 122),Z3689,Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1417,Z2650,Z3776⟩,⟨(R (R Z500 u9 9) u15 15),Z1786,Z2850,Z3939⟩,⟨Z876,(R u121 Z2106 121),(R Z3209 u122 122),Z4106⟩,⟨(R u71 Z1152 71),(R Z2430 u109 109),Z3488,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1530 u93 93) u96 96),(R Z2721 u61 61),Z3828⟩,⟨Z537,Z1837,(R u57 Z2918 57),Z3977⟩,⟨Z937,Z2193,(R Z3258 u123 123),(R Z4144 u60 60)⟩,⟨(R u121 Z1258 121),(R Z2486 u108 108),Z3574,(R u121 Z1258 121)⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R u32 Z1610 32) u64 64),(R u56 Z2757 56),Z3876⟩,⟨(R u70 Z677 70),(R u70 Z1938 70),(R u57 Z3010 57),Z4016⟩,⟨(R u84 Z1003 84),(R u45 (R u13 Z2280 13) 45),Z3322,(R Z4166 u60 60)⟩,⟨(R Z1320 u122 122),Z2541,Z3619,(R Z1320 u122 122)⟩⟩,⟨⟨(R u65 Z408 65),(R u106 Z1724 106),(R Z2800 u120 120),Z3901⟩,⟨(R u65 Z821 65),(R u71 Z2002 71),(R (R Z3179 u61 61) u64 64),Z4057⟩,⟨(R u70 Z1089 70),(R u106 Z2372 106),Z3380,(R u70 Z1089 70)⟩,⟨(R Z1371 u123 123),Z2616,Z3721,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1481,Z2676,Z3786⟩,⟨Z513,Z1799,(R u56 Z2863 56),Z3947⟩,⟨(R u84 Z884 84),(R u106 Z2161 106),(R (R Z3233 u61 61) u64 64),Z4111⟩,⟨Z1163,Z2436,Z3500,Z1163⟩⟩,⟨⟨(R Z164 u20 20),(R u32 (R u29 Z1538 29) 32),Z2729,Z3833⟩,⟨Z553,Z1852,(R (R u57 Z2929 57) u61 61),Z3984⟩,⟨(R u84 Z979 84),Z2214,(R Z3263 u123 123),Z4148⟩,⟨Z1290,(R u57 Z2493 57),Z3579,Z1290⟩⟩,⟨⟨(R u71 Z313 71),(R u65 Z1670 65),(R u56 Z2766 56),Z3880⟩,⟨(R u71 Z720 71),(R u70 Z1946 70),(R u57 Z3014 57),Z4024⟩,⟨Z1034,(R u45 (R u13 Z2291 13) 45),Z3328,Z1034⟩,⟨Z1332,Z2565,Z3651,Z1332⟩⟩,⟨⟨(R (R (R Z443 u9 9) u14 14) u42 42),(R u106 Z1736 106),(R Z2805 u120 120),Z3909⟩,⟨(R u65 Z830 65),(R u56 Z2025 56),(R Z3183 u61 61),Z4062⟩,⟨(R u70 Z1097 70),(R u45 Z2383 45),Z3390,(R u70 Z1097 70)⟩,⟨Z1375,Z2620,Z3733,Z1375⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u29 Z1488 29),(R u84 Z2683 84),Z3792⟩,⟨Z522,Z1821,(R (R u56 Z2880 56) u64 64),Z3955⟩,⟨Z898,(R (R u106 Z2168 106) u122 122),(R Z3237 u61 61),Z4126⟩,⟨Z1216,(R Z2458 u64 64),Z3519,Z1216⟩⟩,⟨⟨(R u6 Z257 6),Z1579,Z2749,Z3849⟩,⟨(R Z576 u108 108),(R (R Z1903 u69 69) u109 109),(R u121 Z2942 121),Z3995⟩,⟨(R u84 Z987 84),(R (R Z2221 u108 108) u123 123),Z3302,Z4153⟩,⟨Z1294,(R u121 Z2522 121),Z3593,Z1294⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1681 65),Z2771,Z3884⟩,⟨(R u71 Z732 71),(R u70 Z1951 70),(R (R Z3100 u122 122) u123 123),(R Z4029 u60 60)⟩,⟨Z1057,(R u45 Z2332 45),Z3337,Z1057⟩,⟨Z1342,Z2586,Z3656,Z1342⟩⟩,⟨⟨(R u106 Z460 106),(R (R Z1768 u33 33) u39 39),(R u56 Z2811 56),Z3923⟩,⟨Z840,Z2048,Z3188,Z4070⟩,⟨(R u70 Z1103 70),Z2413,Z3424,(R u70 Z1103 70)⟩,⟨(R u32 Z1387 32),Z2636,Z3758,(R u32 Z1387 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1411,(R Z2646 u123 123),Z3763⟩,⟨Z484,Z1780,Z2846,Z3935⟩,⟨(R u84 Z872 84),(R u121 (R u106 Z2098 106) 121),(R Z3205 u122 122),Z4076⟩,⟨(R u71 Z1146 71),Z2425,Z3434,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1526,Z2700,Z3808⟩,⟨Z531,Z1828,(R u57 Z2914 57),Z3969⟩,⟨(R u84 Z929 84),Z2181,Z3247,Z4140⟩,⟨(R u121 Z1251 121),(R Z2482 u108 108),Z3568,(R u121 Z1251 121)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1592 32),(R u56 Z2754 56),Z3873⟩,⟨(R u70 Z673 70),(R u6 Z1923 6),(R u57 Z2953 57),(R Z4009 u60 60)⟩,⟨(R u84 Z1000 84),(R (R Z2246 u42 42) u60 60),Z3319,Z4160⟩,⟨(R Z1317 u122 122),(R u121 Z2531 121),Z3616,(R Z1317 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1705,Z2788,Z3897⟩,⟨(R Z789 u96 96),(R u71 Z1997 71),(R u121 Z3142 121),Z4053⟩,⟨(R u6 Z1073 6),(R u106 Z2368 106),Z3373,(R u6 Z1073 6)⟩,⟨Z1356,(R Z2593 u122 122),Z3716,Z1356⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1421 84),(R u56 Z2653 56),Z3778⟩,⟨Z504,Z1789,(R Z2855 u120 120),Z3940⟩,⟨Z878,(R u106 Z2148 106),(R Z3210 u122 122),Z4107⟩,⟨(R u71 Z1153 71),(R Z2431 u109 109),Z3491,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1531 u93 93) u96 96),(R Z2722 u61 61),Z3829⟩,⟨Z548,Z1841,(R u57 Z2920 57),Z3978⟩,⟨Z939,Z2194,(R Z3259 u123 123),Z4145⟩,⟨(R Z1263 u93 93),(R Z2487 u108 108),Z3575,(R Z1263 u93 93)⟩⟩,⟨⟨(R u71 Z308 71),(R (R u32 Z1611 32) u64 64),Z2758,Z3877⟩,⟨(R u70 Z679 70),(R u70 Z1940 70),(R u57 Z3011 57),Z4017⟩,⟨Z1004,(R u45 (R u13 Z2283 13) 45),Z3324,Z4167⟩,⟨(R Z1321 u122 122),Z2562,Z3620,(R Z1321 u122 122)⟩⟩,⟨⟨(R u65 Z409 65),(R u106 Z1727 106),(R Z2801 u120 120),Z3903⟩,⟨(R u65 Z824 65),(R u71 Z2003 71),(R (R Z3180 u61 61) u64 64),Z4058⟩,⟨(R u70 Z1091 70),(R u106 Z2374 106),Z3382,(R u70 Z1091 70)⟩,⟨(R Z1372 u123 123),Z2617,Z3722,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 (R u29 Z1482 29) 32),(R u84 Z2677 84),Z3787⟩,⟨Z516,Z1800,(R u56 Z2869 56),Z3948⟩,⟨(R u84 Z886 84),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3234 u61 61) u64 64),Z4112⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2437,Z3501,(R u56 (R u32 Z1178 32) 56)⟩⟩,⟨⟨(R u84 Z187 84),(R u32 Z1541 32),Z2735,Z3835⟩,⟨Z556,(R u45 Z1860 45),(R u121 Z2939 121),Z3985⟩,⟨(R u84 Z981 84),(R (R Z2217 u108 108) u123 123),Z3291,(R Z4150 u60 60)⟩,⟨Z1291,(R u57 Z2499 57),Z3581,Z1291⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u65 Z1673 65),(R u56 Z2767 56),Z3881⟩,⟨(R u71 Z721 71),(R u70 Z1947 70),(R u57 Z3015 57),Z4025⟩,⟨Z1037,(R (R u45 Z2297 45) u61 61),Z3331,Z1037⟩,⟨Z1333,Z2567,Z3652,Z1333⟩⟩,⟨⟨(R u106 Z451 106),Z1742,Z2806,Z3910⟩,⟨(R u65 Z832 65),(R u56 Z2028 56),(R Z3184 u64 64),Z4065⟩,⟨(R u70 Z1099 70),(R u45 Z2385 45),Z3412,(R u70 Z1099 70)⟩,⟨(R u32 Z1376 32),Z2623,Z3735,(R u32 Z1376 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u29 Z1490 29),Z2687,Z3801⟩,⟨Z524,Z1822,(R (R u56 Z2881 56) u64 64),Z3959⟩,⟨(R (R (R Z919 u17 17) u20 20) u23 23),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3240,Z4127⟩,⟨(R u57 Z1220 57),(R Z2459 u64 64),Z3524,(R u57 Z1220 57)⟩⟩,⟨⟨(R u6 Z259 6),(R (R Z1581 u93 93) u96 96),Z2750,Z3854⟩,⟨(R Z577 u108 108),(R u6 Z1912 6),(R u121 Z2943 121),Z3999⟩,⟨(R u84 Z991 84),Z2228,(R (R Z3314 u96 96) u120 120),(R Z4155 u60 60)⟩,⟨Z1295,(R u121 Z2523 121),Z3596,Z1295⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u65 Z1682 65),Z2784,Z3885⟩,⟨(R Z735 u77 77),Z1952,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4030⟩,⟨(R u6 Z1063 6),(R u45 Z2337 45),Z3339,(R u6 Z1063 6)⟩,⟨Z1343,(R Z2588 u122 122),Z3658,Z1343⟩⟩,⟨⟨(R u106 Z463 106),Z1774,Z2817,Z3925⟩,⟨Z845,(R Z2060 u120 120),Z3198,Z4071⟩,⟨Z1105,Z2414,Z3425,Z1105⟩,⟨(R (R Z1399 u20 20) u60 60),(R Z2641 u123 123),Z3759,(R (R Z1399 u20 20) u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
