import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2441057 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 136901614297257) (lf 1826911) (lf 98967321215016)) (node (lf 84628054252200188107210760) (lf 116561924366530) (lf 7583899689) (lf 138552827412566)) (node (lf 99517145063587) (lf 14966972615) (lf 141304224751857) (lf 99517145063587)) (node (lf 12819226791) (lf 53332287332377) (lf 3457353) (lf 12819226791))) (node (node (lf 1695903) (lf 8389107771) (lf 1843297) (lf 109963242962996)) (node (lf 837756402579759250) (lf 127008023044291) (lf 139104396091565) (lf 131957099724906)) (node (lf 127005875298467) (lf 1008921229322191048) (lf 3547567) (lf 127005875298467)) (node (lf 3691405347) (lf 136903762043033) (lf 3391835) (lf 3691405347))) (node (node (lf 46732801187861) (lf 1135011022027194524) (lf 843875) (lf 109963645616186)) (node (lf 4228112407) (lf 936859236700815496) (lf 1153054011731837104) (lf 4228112407)) (node (lf 828759099802157192) (lf 121510330671253) (lf 3277083) (lf 828759099802157192)) (node (lf 101167217803412) (lf 12765570287955625001034) (lf 3506547) (lf 101167217803412))) (node (node (lf 47832447049751) (lf 1441184869865881632) (lf 15503769766) (lf 131954818023496)) (node (lf 123705863954589) (lf 14027432139) (lf 2072811) (lf 123705863954589)) (node (lf 15906218155) (lf 118761685827734) (lf 3424567) (lf 15906218155)) (node (lf 3825655849) (lf 68725718556701) (lf 3539325) (lf 3825655849)))) (node (node (node (lf 13020446866) (lf 136901614280857) (lf 53332690001999) (lf 116559507521576)) (node (lf 101715631349897) (lf 56630687899719) (lf 1071986469458493610) (lf 138553095848026)) (node (lf 98967590576290) (lf 53331750412365) (lf 141304157634784) (lf 98967590576290)) (node (lf 7583703087) (lf 66526963769417) (lf 3342673) (lf 7583703087))) (node (node (lf 3422724115) (lf 4094074925) (lf 12986944728738600452128) (lf 126455917625396)) (node (lf 10805813403) (lf 1035945575865442498) (lf 132507192058063) (lf 138554572243056)) (node (lf 1384489) (lf 5704933443) (lf 3260685) (lf 1384489)) (node (lf 1482805) (lf 136903762026697) (lf 3408225) (lf 1482805))) (node (node (lf 117108257235091) (lf 4228341791) (lf 7181492323) (lf 123157785346106)) (node (lf 14966595743) (lf 1663051) (lf 1153054011597390000) (lf 14966595743)) (node (lf 58827831861283) (lf 118761551593620) (lf 3178801) (lf 58827831861283)) (node (lf 11437233557518980268054) (lf 1810525) (lf 3408249) (lf 11437233557518980268054))) (node (node (lf 100615985504407) (lf 13624713411) (lf 991335) (lf 117661971955796)) (node (lf 123156108132508) (lf 15906480325) (lf 1925307) (lf 123156108132508)) (node (lf 12684992677) (lf 53332287348821) (lf 3391803) (lf 12684992677)) (node (lf 3825639449) (lf 139103322218715) (lf 100065759117336) (lf 3825639449)))) (node (node (node (lf 13423018121) (lf 1531963) (lf 123710025195679) (lf 126455112319016)) (node (lf 7969822190145161576584) (lf 12027736546106405347394) (lf 8389501035) (lf 136354475212896)) (node (lf 96218610196643) (lf 62128917192777) (lf 3195139) (lf 96218610196643)) (node (lf 132503030833321) (lf 123709622509781) (lf 3490133) (lf 132503030833321))) (node (node (lf 10403111059) (lf 68723570810909) (lf 141302345490649) (lf 102266795671606)) (node (lf 12684894365) (lf 99135164195684672269221896) (lf 1076488969238724782) (lf 2064508)) (node (lf 101716705222823) (lf 6107586627) (lf 3244303) (lf 101716705222823)) (node (lf 11363446580124630417428) (lf 123709622395033) (lf 3424613) (lf 11363446580124630417428))) (node (node (lf 117108525703317) (lf 34638576148511) (lf 6644342821) (lf 138550948364346)) (node (lf 12819095703) (lf 981897982156300482) (lf 2039929) (lf 12819095703)) (node (lf 1053944579064430763) (lf 12617996333166656897094) (lf 3375413) (lf 1053944579064430763)) (node (lf 104465954168982) (lf 51133398294605) (lf 3539321) (lf 104465954168982))) (node (node (lf 118209782145171) (lf 5704818755) (lf 7584145449) (lf 128657088397396)) (node (lf 93469629776035) (lf 6376005711) (lf 208915598770268) (lf 93469629776035)) (node (lf 4228259887) (lf 53332287348809) (lf 3375425) (lf 4228259887)) (node (lf 66524279119897) (lf 121510733455517) (lf 117657945423896) (lf 66524279119897)))) (node (node (node (lf 1679533) (lf 11584825526706189451290) (lf 122610245099679) (lf 138549740404776)) (node (lf 50031738707987) (lf 127007486189767) (lf 139104396091627) (lf 131956831289446)) (node (lf 127005338443943) (lf 132506252353743) (lf 3326211) (lf 127005338443943)) (node (lf 3959857203) (lf 136904298930391) (lf 3424599) (lf 3959857203))) (node (node (lf 46732801122323) (lf 139100905971885) (lf 8302034753247350751392) (lf 126456051843126)) (node (lf 14832607389) (lf 119311039013063) (lf 141303419363505) (lf 14832607389)) (node (lf 828759099802173604) (lf 12544200349672429731908) (lf 3375385) (lf 828759099802173604)) (node (lf 103916265447573) (lf 9150593986187843141784) (lf 3482023) (lf 103916265447573))) (node (node (lf 954848893111279762) (lf 105015844126878) (lf 1892455) (lf 119860189937736)) (node (lf 53328528793625) (lf 6241787981) (lf 17181909176) (lf 53328528793625)) (node (lf 4094009381) (lf 122610110881943) (lf 3506485) (lf 4094009381)) (node (lf 3825655861) (lf 53332555767837) (lf 3391869) (lf 3825655861))) (node (node (lf 963870386419851410) (lf 117111478853827) (lf 925737) (lf 119861129461846)) (node (lf 29140078370853) (lf 14966989007) (lf 1711436585126035516) (lf 29140078370853)) (node (lf 11879702695) (lf 48934106505241) (lf 3547567) (lf 11879702695)) (node (lf 101717107974313) (lf 139103322218701) (lf 128653061865496) (lf 101717107974313))))) (node (node (node (node (lf 1335443) (lf 136901614297241) (lf 53332690034775) (lf 100066832859176)) (node (lf 84628054252200188107194376) (lf 1630279) (lf 59930565173291) (lf 1753174)) (node (lf 99517413499043) (lf 16040714439) (lf 141304224751841) (lf 99517413499043)) (node (lf 16040452263) (lf 66526426865737) (lf 3490125) (lf 16040452263))) (node (node (lf 1695919) (lf 33539064504365) (lf 53332690051153) (lf 116560312827956)) (node (lf 981886983818403986) (lf 127008023109831) (lf 1135037413930401964) (lf 136355146301546)) (node (lf 127005875364007) (lf 1080987069898670284) (lf 3383707) (lf 127005875364007)) (node (lf 3691405331) (lf 123709622493385) (lf 3277149) (lf 3691405331))) (node (node (lf 10182836931263069331474) (lf 1564735) (lf 876643) (lf 116560715481146)) (node (lf 10805829787) (lf 972888033719779464) (lf 1085498367919390896) (lf 10805829787)) (node (lf 1400875) (lf 120960776315076) (lf 3211559) (lf 1400875)) (node (lf 103366241058964) (lf 12765570287405265141786) (lf 3539315) (lf 103366241058964))) (node (node (lf 87421443301523) (lf 5033746499) (lf 130857387475110) (lf 136352864600136)) (node (lf 123705863954585) (lf 13758980293) (lf 2072795) (lf 123705863954585)) (node (lf 11879686309) (lf 999917878962077846) (lf 3506487) (lf 11879686309)) (node (lf 3825655833) (lf 105181121517887267174711324) (lf 3383707) (lf 3825655833)))) (node (node (node (lf 40134926082057) (lf 136901614182553) (lf 52232909938767) (lf 117659019165736)) (node (lf 6789122479188201341064) (lf 47834057990211) (lf 1941613) (lf 1785946)) (node (lf 1368103) (lf 53331750412361) (lf 141304157569248) (lf 1368103)) (node (lf 7583703081) (lf 53332287234073) (lf 3375445) (lf 7583703081))) (node (node (lf 1812127763) (lf 4094074909) (lf 12986944728738332016672) (lf 136351522422836)) (node (lf 10537361557) (lf 1646665) (lf 132507192058031) (lf 1966192)) (node (lf 97318121824421) (lf 5704933395) (lf 3293453) (lf 97318121824421)) (node (lf 33538661834773) (lf 119311307448473) (lf 3440993) (lf 33538661834773))) (node (node (lf 117108525670547) (lf 4228309039) (lf 7181459523) (lf 126456320278586)) (node (lf 10671579287) (lf 58829979623499) (lf 811059) (lf 10671579287)) (node (lf 10994736874783114616866) (lf 120960574849172) (lf 3211569) (lf 10994736874783114616866)) (node (lf 105015777091751) (lf 53332555817045) (lf 3424633) (lf 105015777091751))) (node (node (lf 118208171548823) (lf 13624729795) (lf 843849) (lf 119860995244116)) (node (lf 123156108116120) (lf 15906611405) (lf 1794235) (lf 123156108116120)) (node (lf 15906218149) (lf 48934106603593) (lf 3440955) (lf 15906218149)) (node (lf 8120639541) (lf 123709890977949) (lf 102264782405656) (lf 8120639541)))) (node (node (node (lf 147339658756124) (lf 34638576115739) (lf 123710025162959) (lf 128654135607336)) (node (lf 7969822190145161560200) (lf 118210990497987) (lf 68726792478797) (lf 138553498501216)) (node (lf 100616656707747) (lf 12396716465226540220488) (lf 3219847) (lf 100616656707747)) (node (lf 97318457409704) (lf 119311441764553) (lf 3539285) (lf 97318457409704))) (node (node (lf 84672462880915) (lf 103916399665325) (lf 141302345490641) (lf 109963377180726)) (node (lf 14832378013) (lf 114912455614661) (lf 1974385) (lf 14832378013)) (node (lf 101716168335497) (lf 6107586579) (lf 3293455) (lf 101716168335497)) (node (lf 11363464594523139899412) (lf 136904298930329) (lf 3359083) (lf 11363464594523139899412))) (node (node (lf 117110136316053) (lf 105015911309471) (lf 892997) (lf 1523770)) (node (lf 14966579351) (lf 1053955576194228418) (lf 206716306915384) (lf 14966579351)) (node (lf 1053944579064422562) (lf 12617996333166656897046) (lf 3391797) (lf 1053944579064422562)) (node (lf 101167352037526) (lf 68725718605909) (lf 3187075) (lf 101167352037526))) (node (node (lf 118209782210711) (lf 5704851525) (lf 6912811049) (lf 136353669906516)) (node (lf 1351717) (lf 5302214727) (lf 208915598770236) (lf 1351717)) (node (lf 4228243499) (lf 66526963769431) (lf 3408193) (lf 4228243499)) (node (lf 3825541145) (lf 123709890928845) (lf 119856968712216) (lf 3825541145)))) (node (node (node (lf 13691617436) (lf 855787295844155546) (lf 1008928926708908190) (lf 1376296)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 132507057873101) (lf 136354877866086)) (node (lf 127005875314855) (lf 132505178579145) (lf 3416479) (lf 127005875314855)) (node (lf 3557187619) (lf 123709622509721) (lf 3490135) (lf 3557187619))) (node (node (lf 29139004497941) (lf 139100905971869) (lf 9445746397716005126304) (lf 136351656640566)) (node (lf 4228128799) (lf 119310502125705) (lf 132507191877809) (lf 4228128799)) (node (lf 792726454291169416) (lf 12544200349672429731860) (lf 3424537) (lf 792726454291169416)) (node (lf 103915996881045) (lf 1794139) (lf 3359091) (lf 103915996881045))) (node (node (lf 1237015) (lf 1441185969646010416) (lf 131407143297191) (lf 123158724870216)) (node (lf 6509830175) (lf 7315529805) (lf 140754200232120) (lf 6509830175)) (node (lf 7315365933) (lf 122609976533143) (lf 3522869) (lf 7315365933)) (node (lf 31339772813353) (lf 68725987057741) (lf 3416479) (lf 31339772813353))) (node (node (lf 1253401) (lf 117111747289283) (lf 991305) (lf 123159664394326)) (node (lf 3557105701) (lf 16040730831) (lf 17249050845) (lf 3557105701)) (node (lf 12819243183) (lf 66526426882073) (lf 3490115) (lf 12819243183)) (node (lf 101717107974297) (lf 139103322218653) (lf 136349643374616) (lf 101717107974297))))) (node (node (node (node (lf 1597587) (lf 101716973658265) (lf 53332690034767) (lf 102265856147496)) (node (lf 119307280507029) (lf 47833655337027) (lf 59930564976683) (lf 123159932829786)) (node (lf 99517413531813) (lf 16040845519) (lf 141304224686305) (lf 99517413531813)) (node (lf 16040583343) (lf 48933972287513) (lf 3408207) (lf 16040583343))) (node (node (lf 13825851550) (lf 33539064504349) (lf 12986944728738600517712) (lf 117659824472116)) (node (lf 1946378261) (lf 963883583378350274) (lf 1957999) (lf 138554169589866)) (node (lf 819750800968704162) (lf 5839167571) (lf 3178765) (lf 819750800968704162)) (node (lf 3959840803) (lf 136904298930389) (lf 3318163) (lf 3959840803))) (node (node (lf 10182981046451145187346) (lf 4228341815) (lf 811075) (lf 117660227125306)) (node (lf 10805829783) (lf 972891882211819656) (lf 9445818464107209818288) (lf 10805829783)) (node (lf 58827831877675) (lf 990910679573102740) (lf 3309863) (lf 58827831877675)) (node (lf 11437260579666835947558) (lf 14967087323) (lf 3252619) (lf 11437260579666835947558))) (node (node (lf 100615582834835) (lf 97322144410151951708749891) (lf 130857387475110) (lf 138551887888456)) (node (lf 123705863938201) (lf 14027432133) (lf 2072763) (lf 123705863938201)) (node (lf 12685025453) (lf 122060220711062) (lf 3522871) (lf 12685025453)) (node (lf 8120639543) (lf 123709890978005) (lf 92369177608216) (lf 8120639543)))) (node (node (node (lf 110512261243017) (lf 1116994424628740264) (lf 123710025195735) (lf 119858042454056)) (node (lf 7969714099905612644488) (lf 56630687883331) (lf 7584194667) (lf 126458870415456)) (node (lf 56628540153895) (lf 62128917192783) (lf 3162371) (lf 56628540153895)) (node (lf 11216124826914795126824) (lf 66526963769369) (lf 3391829) (lf 11216124826914795126824))) (node (node (lf 10134659219) (lf 8389107765) (lf 12986944727638820388896) (lf 138550545711156)) (node (lf 12684861595) (lf 5436416071) (lf 131407411994799) (lf 138555109113976)) (node (lf 101716168335525) (lf 6107619411) (lf 3162383) (lf 101716168335525)) (node (lf 11363464596172608782372) (lf 136903762026649) (lf 3490145) (lf 11363464596172608782372))) (node (node (lf 117110136283283) (lf 4228309023) (lf 811045) (lf 128655343566906)) (node (lf 12819095707) (lf 58829979639883) (lf 679987) (lf 12819095707)) (node (lf 96218878664867) (lf 1761367) (lf 3244337) (lf 96218878664867)) (node (lf 105015777091735) (lf 53332555817037) (lf 3449251) (lf 105015777091735))) (node (node (lf 118209782161559) (lf 111063963566275) (lf 843817) (lf 123159530176596)) (node (lf 11208532131) (lf 8707854109071898132676) (lf 138554170359994) (lf 11208532131)) (node (lf 15906349229) (lf 66526426882133) (lf 3522875) (lf 15906349229)) (node (lf 31339638497305) (lf 121510733455565) (lf 109961363914776) (lf 31339638497305)))) (node (node (node (lf 1417373) (lf 11584834534455804051498) (lf 123710025162911) (lf 131952670539816)) (node (lf 50031738724379) (lf 127007083520195) (lf 8389533805) (lf 1835104)) (node (lf 127004935774371) (lf 123709085573321) (lf 3227907) (lf 127004935774371)) (node (lf 131953275027628) (lf 136903762043093) (lf 3359063) (lf 131953275027628))) (node (node (lf 1220629) (lf 103916399665309) (lf 141302345474265) (lf 116560447045686)) (node (lf 12684861589) (lf 119310502125765) (lf 141303419363565) (lf 12684861589)) (node (lf 101716705222821) (lf 1744981) (lf 3277077) (lf 101716705222821)) (node (lf 11363464596172608667668) (lf 136903761928345) (lf 3457387) (lf 11363464596172608667668))) (node (node (lf 117110136348821) (lf 105015844192430) (lf 565285) (lf 116561655005256)) (node (lf 14966841503) (lf 1053962173398221003) (lf 141303956054201) (lf 14966841503)) (node (lf 7315234859) (lf 12617969311018801217558) (lf 3424565) (lf 7315234859)) (node (lf 104465886920854) (lf 53332555767885) (lf 3219847) (lf 104465886920854))) (node (node (lf 819742003801809042) (lf 5704884293) (lf 991345) (lf 138552693194836)) (node (lf 29139809902627) (lf 100949364644900102929465414) (lf 208915598639164) (lf 29139809902627)) (node (lf 4228243495) (lf 53332287348761) (lf 3440961) (lf 4228243495)) (node (lf 8120639529) (lf 139103322218709) (lf 123155503644696) (lf 8120639529)))) (node (node (node (lf 148439304618014) (lf 1548349) (lf 1008928926440472734) (lf 100067638165556)) (node (lf 120407194837147) (lf 118211393151171) (lf 132507057873069) (lf 138553901154406)) (node (lf 100617059360931) (lf 132506252353741) (lf 3449251) (lf 100617059360931)) (node (lf 3557187603) (lf 136903762043081) (lf 3539287) (lf 3557187603))) (node (node (lf 46731190542357) (lf 851282596235411612) (lf 9445746397715736690848) (lf 138550679928886)) (node (lf 2080595991) (lf 114912455598217) (lf 132507057660081) (lf 2080595991)) (node (lf 828755251310133384) (lf 12544182333624451366932) (lf 3490073) (lf 828755251310133384)) (node (lf 103366442524836) (lf 52232909905947) (lf 3391859) (lf 103366442524836))) (node (node (lf 47830433718291) (lf 1441185969646010400) (lf 15973802182) (lf 126457259802696)) (node (lf 6509830173) (lf 7315497029) (lf 16711876792) (lf 6509830173)) (node (lf 11879686315) (lf 122060287959238) (lf 3359031) (lf 11879686315)) (node (lf 31339772813337) (lf 68725987057693) (lf 3441021) (lf 31339772813337))) (node (node (lf 84628054252200188107210772) (lf 117111747322053) (lf 991273) (lf 126458199326806)) (node (lf 3557138469) (lf 13893198023) (lf 16980484285) (lf 3557138469)) (node (lf 16040468655) (lf 53332287332425) (lf 3342663) (lf 16040468655)) (node (lf 136901614297269) (lf 139103053717709) (lf 138548666662936) (lf 136901614297269))))) (node (node (node (node (lf 1597603) (lf 136901614280873) (lf 53332690034719) (lf 109962437656616)) (node (lf 119307817394327) (lf 47834058006599) (lf 13355938164705535475786) (lf 128657491050586)) (node (lf 94569275629730) (lf 1712209) (lf 141303956250849) (lf 94569275629730)) (node (lf 1450033) (lf 66526426865689) (lf 3244369) (lf 1450033))) (node (node (lf 1812111379) (lf 68723570860085) (lf 12986944728738600517664) (lf 123157382692916)) (node (lf 4093878293) (lf 1035941177416278210) (lf 132507192090855) (lf 1917034)) (node (lf 1035923583082487970) (lf 6107603027) (lf 3195149) (lf 1035923583082487970)) (node (lf 3959840787) (lf 123709622493337) (lf 3375457) (lf 3959840787))) (node (node (lf 99516071190675) (lf 4228341807) (lf 811043) (lf 119859250413626)) (node (lf 12819112095) (lf 972891882211803272) (lf 1153054011731607728) (lf 12819112095)) (node (lf 58827831894059) (lf 120960776315028) (lf 3309867) (lf 58827831894059)) (node (lf 11437260579666835947542) (lf 999920078253801626) (lf 3375481) (lf 11437260579666835947542))) (node (node (lf 118207768879251) (lf 13356277955) (lf 925799) (lf 1638472)) (node (lf 88521290514584) (lf 14832738501) (lf 1925339) (lf 88521290514584)) (node (lf 15906250925) (lf 1777753) (lf 3359035) (lf 15906250925)) (node (lf 3825639465) (lf 123709890977997) (lf 98966247473176) (lf 3825639465)))) (node (node (node (lf 11275534473) (lf 1116994424628641944) (lf 123710025195727) (lf 123156577386536)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 68727060930667) (lf 128657893703776)) (node (lf 10847144907794660253730) (lf 62128917192781) (lf 3187075) (lf 10847144907794660253730)) (node (lf 132503030849705) (lf 66526426767385) (lf 3424597) (lf 132503030849705))) (node (node (lf 10403094675) (lf 68723570810925) (lf 141302345490653) (lf 1474612)) (node (lf 10805813397) (lf 5436416009) (lf 1080995317913600174) (lf 2031736)) (node (lf 92919941079177) (lf 5839151171) (lf 3211535) (lf 92919941079177)) (node (lf 11363464596172608782356) (lf 136904298930377) (lf 3514795) (lf 11363464596172608782356))) (node (node (lf 99516339658901) (lf 34638576148527) (lf 7315677253) (lf 131953878499386)) (node (lf 14966579355) (lf 120410282221763) (lf 203416228479026) (lf 14966579355)) (node (lf 102815948431523) (lf 47834326425623) (lf 3309873) (lf 102815948431523)) (node (lf 104465954168998) (lf 68725987057755) (lf 3506553) (lf 104465954168998))) (node (node (lf 118208171532435) (lf 1613893) (lf 7584145481) (lf 126458065109076)) (node (lf 11476983971) (lf 5436465223) (lf 2072701) (lf 11476983971)) (node (lf 8707709976289488486564) (lf 48934106603545) (lf 3350935) (lf 8707709976289488486564)) (node (lf 66524279119913) (lf 139103053766869) (lf 116558433779736) (lf 66524279119913)))) (node (node (node (lf 1679517) (lf 11584834534455804051482) (lf 122610245099727) (lf 136350717116456)) (node (lf 50031738740763) (lf 118211393167559) (lf 8389500973) (lf 128658296356966)) (node (lf 100617059377319) (lf 132505178595529) (lf 3260675) (lf 100617059377319)) (node (lf 3691421747) (lf 123709622509769) (lf 3408215) (lf 3691421747))) (node (node (lf 29138736029715) (lf 139100906021045) (lf 9445746397716005191888) (lf 123157516910646)) (node (lf 14832345237) (lf 110514274869385) (lf 141303419363537) (lf 14832345237)) (node (lf 101716705222793) (lf 51132995510293) (lf 3326229) (lf 101716705222793)) (node (lf 103916265447589) (lf 8265118743802991411352) (lf 3285391) (lf 103916265447589))) (node (node (lf 810733705035423890) (lf 105015844192414) (lf 1603340847549022244) (lf 117661166649416)) (node (lf 8191210140627843104918) (lf 1053962173398212802) (lf 17181909208) (lf 8191210140627843104918)) (node (lf 3288703013) (lf 12617996333166656798742) (lf 3473717) (lf 3288703013)) (node (lf 1515577) (lf 68725987057749) (lf 3375485) (lf 1515577))) (node (node (lf 963857191877664914) (lf 112713432342723) (lf 925769) (lf 1736788)) (node (lf 3557072931) (lf 14027448519) (lf 1711436585126035516) (lf 3557072931)) (node (lf 11879702699) (lf 66526426882121) (lf 3522881) (lf 11879702699)) (node (lf 8120639513) (lf 123709890928797) (lf 126454038577176) (lf 8120639513)))) (node (node (node (lf 1433759) (lf 4094124085) (lf 1004422578034032798) (lf 102266661453876)) (node (lf 120407194820755) (lf 127007486173379) (lf 139104396091597) (lf 1884262)) (node (lf 127005338427555) (lf 132506252353737) (lf 3514795) (lf 127005338427555)) (node (lf 3959873587) (lf 119311441666201) (lf 3359067) (lf 3959873587))) (node (node (lf 46732801155093) (lf 1135011022429847708) (lf 9445746396616225063072) (lf 1490998)) (node (lf 4228112411) (lf 972891882211819716) (lf 1153054011731837136) (lf 4228112411)) (node (lf 828759099802173576) (lf 12544200349672429617172) (lf 3522841) (lf 828759099802173576)) (node (lf 103366442524820) (lf 50033349713947) (lf 3424627) (lf 103366442524820))) (node (node (lf 47832447000599) (lf 1441185969377509408) (lf 15973802150) (lf 128656283091016)) (node (lf 6509830169) (lf 100344827939109294114947140) (lf 140754200232120) (lf 6509830169)) (node (lf 12684992683) (lf 122060287959190) (lf 3408183) (lf 12684992683)) (node (lf 66524279136309) (lf 68725718556749) (lf 3506557) (lf 66524279136309))) (node (node (lf 84628054252196339615170568) (lf 112163609419970) (lf 598057) (lf 136353804124246)) (node (lf 95119098552483) (lf 16040714443) (lf 1153060608667254972) (lf 95119098552483)) (node (lf 16040452267) (lf 66526963769429) (lf 3424585) (lf 16040452267)) (node (lf 101717107875993) (lf 139103053717661) (lf 1245208) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ace0f281eb0c39 0xd8235ac1f50c05 0x14742ee46b780da 0x1aee297801c8d73) (w 0x7428885d50a5d 0xa6c1ae46bd8002 0x1b0611684f28d7f 0x1492361c5e30ab9)) (q (w 0x4009850d0ba6 0x143628680008d8b 0x149e00985130a4d 0x154c0d7452f8a5e) (w 0x17c0e346c78a36 0x1b2e0c280248d93 0x16ce2eb85e30b65 0x1b362218491090d))) (q (q (w 0xd7a365c3030d95 0x111400046cf872a 0x6b2289c5130a22 0x1182368c199044e) (w 0x141c26b46d38536 0x74a36bc3990dab 0xe4c1b046d983fa 0x102c14783508db7)) (q (w 0xa6c36d428f865a 0x159e29185668817 0x13d236ec3a509ad 0x81c26e46df879e) (w 0x1b8e2ed858c8dc3 0x1644372c5af0ab1 0x1642374c1b10dcf 0x7e40e9451f8a3e)))) (q (q (q (w 0x146c2e484d28dd7 0x14842ad451b8b1a 0x1bb61ce84d68ab7 0x74a377c39509ad) (w 0x7f426e46f18236 0x1bd62ed85d88de7 0x9ec1a146f78b92 0x1bee11084f48df3)) (q (w 0xcf237ec1fd03a1 0x7f426c46ff864a 0x1c0e1d484dc8e03 0x15c228ec51d0b95) (w 0xd0a2b8c55d0bc6 0xa6c1b145cb84fa 0x1c1e1ca86e08e0b 0x6a29ec5af0a79))) (q (q (w 0x10341af47098942 0x154e2ed85528e17 0x604012470d8ae6 0x1bae08d86ea8303) (w 0x117a387c29b08b9 0x1ae42c747118236 0x1ae635c85548e27 0x13d2384c49f0e11)) (q (w 0x80426e47158d72 0x1c6613382a68e2f 0x16a238dc4cd0679 0x13722c6c58d0bb6) (w 0x136a38ec2090742 0x178c2ca471f8412 0x16662e685988e43 0x1172391c3a109ad))))) (q (q (q (q (w 0x16e42c047258952 0x446088813c8b03 0x12fa393c1e509a5 0x1172394c4c902fa) (w 0xec421e472b8532 0x11ac23686068e5b 0x197423f86108e5f 0x11fc30a472f8e5e)) (q (w 0xe5433b47318cc2 0x11fc33347338d06 0x11dc23c86068e6b 0xb9c14047318e62) (w 0xe741d7867a8e6f 0x196c1cc86568e73 0x12ac09247398e72 0xa84092c45d08c2))) (q (q (w 0x2741e3473b800e 0x1c961518724813b 0x47e255811f08bd 0x6ba39ec11b027d) (w 0x8b427a473f807e 0x1d0e24884f08e83 0x14323a2c28906a1 0xfc19d450d8a1e)) (q (w 0x1d1e0f884d28a1f 0x6b2292c5250025 0x1d260f58199043e 0x1bfa3a5c21f04b9) (w 0xec0d746ff807e 0x5640ab82608e9b 0x566297801c82af 0x133a288c5d50a21)))) (q (q (q (w 0x1244279452f833e 0x1d3e01a81c08bab 0x15762ae85e30a71 0x71a3a8c50109b1) (w 0x1d5602f8753848a 0x7023abc19f038d 0x14842bb475981e6 0x15de09084608a43)) (q (w 0xcea232c12108c9 0x81c26c475b864a 0x1d7e19283388ebb 0xd4a3b0c2730671) (w 0x1c842e3476380be 0x1d9e06f84268ecb 0x165429185a7084d 0x148e02f80df06a6))) (q (q (w 0x16562cb85db0b79 0x158e2cd85af0ac5 0x158228dc51b0675 0xc4421245618b9a) (w 0x1dae01f81b08ed3 0x13723b6c3810ecd 0xe74162476f873a 0x14c10747718536)) (q (w 0x3ec0d6420d841a 0x1dd637a85a88ee7 0x1dde2f0855b0359 0x169a3bcc4f501f6) (w 0x89c27a45a78e42 0x1df610184dc8ef7 0x13c23bfc48b0985 0x16bc2d64781891e)))))) (q (q (q (q (q (w 0xab615684248b5b 0x71a298c5310039 0x1b940d747838ac6 0x45422f45918b22) (w 0x1da61b887688dcb 0x159219fc273067d 0xe4c35f45658af2 0x15fe2e6857e8f0b)) (q (w 0x16c229dc5cd0a75 0x17342c745b18b9a 0x13c438983388b1f 0x6b23c3c49504e6) (w 0x9a416947898332 0x14b62e9852c8f17 0x14be29785950ec5 0x165622084430d2d))) (q (q (w 0xd1a2e9c46b0cad 0x65c3184697872a 0x59411e478d8332 0xdf419387608f1f) (w 0x1954235866e8ec3 0x1e4e103872e8f23 0x7122dec5bd099d 0x1e560f0819f048a)) (q (w 0x194a326c2210c99 0x2d402c479789d6 0x1d7a3ccc1c1037a 0x35412c475f86d2) (w 0x10ac17783508f37 0xfec00d42ef8812 0xff400d43f987f2 0x94c36543fb87fe)))) (q (q (q (w 0xbdc18184c28f3b 0xde41aa479f854a 0x7c12a47a180be 0x4840ea425584ae) (w 0x1e8e08d81ce84af 0x19aa3d2c4690cdd 0xed426e47a7865a 0x176c2ec84f28f53)) (q (w 0x1eae1e784f08bb3 0x19aa288c5110001 0x123c27947ad879e 0x1ec619683508f5f) (w 0x14ae00985a50a55 0xf761ee823109e9 0x6a296c52d0039 0x17223d9c49b093a))) (q (q (w 0x11ec32a47b58bb2 0x15562e685548f6f 0x134a3dcc00d0125 0x16e42da47b58f6a) (w 0x16e60ee86c88b6b 0x13223ddc00d0589 0x9023dec4c105f6 0x7a412e42418032)) (q (w 0x5740ca47bf81be 0x1f0e3cb868a8f83 0x23c5c2e30f15 0x145c00045158a2a) (w 0x628c80008a2f 0x72009c5290025 0x15ec132401d8a66 0xb7e2c182de84cb))))) (q (q (q (q (w 0x133a17ac58505e9 0x16fc26745198b76 0x14ce2e084ce8a53 0x166a267c5c3099d) (w 0x16bc132457b8b5e 0xb7e2d782de84cb 0x15b229fc5790a7d 0x178c2cf456d8af2)) (q (w 0x14662f185188af3 0x16822b4c5db0ad1 0x176c2de45838bb6 0x14a62e685288b0b) (w 0x145a28ac5c50a29 0x16dc00945178b6e 0x762d2801c8027 0x229bc56f0a6d))) (q (q (w 0x5dc3e040018ade 0x6640f3877282ef 0x6fc0b481068adf 0x3ec368459b8382) (w 0xd3e1a781c88b3f 0x1a4433f83750bf5 0xdcc1c685f08b43 0x16be03881d08b4b)) (q (w 0x2de1a480b70685 0x169433d837b0be9 0x7cc0f085e88b4b 0x180c0f185e483e7) (w 0x16942d045b783e6 0x1de06980768b43 0x1a8220ec01f0839 0x17522d2c4950922)))) (q (q (q (w 0x16f635385bb8442 0x3c22dfc4910d4d 0x186a0bfc17f0306 0xf3c34545c188fa) (w 0x17c1ab45c38d2a 0x1716234867c86af 0xc36187830d02b1 0x914187c22104b5)) (q (w 0xbe418082c48b9b 0xd2413383608bb7 0x7160cf81c48bc7 0x1a5434184030d15) (w 0x15be10f856e8c07 0xce2350c5c10d5d 0x143429283d504ea 0x111c02080390446))) (q (q (w 0x16140d88789088a 0x1b460cc86e30aa6 0xbcc14880010af9 0x133c2ad856e8003) (w 0x110c270868e8523 0x15f623e861085e7 0x1a9a3b9c3a909ad 0xa44358844309c2)) (q (w 0xa4630d8199065a 0x18ba3e0c0990d89 0x80c26d42918522 0x1a7a3e3c3ad0f8b) (w 0xa4434547c988da 0xc0c15242918d06 0xda41b886548f97 0x19b41b5865a8f9b))))))) (q (q (q (q (q (q (w 0x25c35e47cd8f9a 0x6b204bc3330662 0x74207cc22301f2 0x62c12d422380da) (w 0xc14069841a8317 0x96e3c2840b0e1e 0x112e22583310b09 0x1a6a35ec06d06bd)) (q (w 0x11b423f866304b6 0x1f3e148847d0dde 0x11a4303825b0c21 0x1f3c377861708f6) (w 0xccc28a47cf8522 0x143e1c0850e8fa3 0x14323e9c47f0cb1 0x143a194c3290656))) (q (q (w 0x7b4195c03f0dd2 0x3e60cc80f88dd3 0x3ec37487230bfd 0xf2c193861b0332) (w 0x3ec36846e98cee 0x7bc1bf84d30b92 0x1a2c19386e90d5e 0x1f3c148861b0cee)) (q (w 0x154417985188523 0x1a4c30781990ade 0xa443368685064e 0x129c22e42918f9e) (w 0xa46148862e85e7 0xa442b7c4e30d61 0x1b4623e86088523 0x26a356c47d0d59)))) (q (q (q (w 0x1ab430c46e9804e 0x6bc05282168d5b 0x1c8e02081ae814b 0x36e10f80db04b9) (w 0x6ba3e7c32506a5 0xfc3df870d8e1a 0x1f5e1bf84d28fab 0xd823ecc2a30049)) (q (w 0x923edc39f0536 0xd963ec8365082e 0x1f6a3eec47b0c0d 0x11e435547df80da) (w 0x1f8e122863e8fc3 0x1f523f2c3250d05 0x111c28947d5843e 0x17742aa859e8a27))) (q (q (w 0xf5c3f4c77b0fcf 0x1a5430d87eb83ce 0x150404d47ed8522 0x3e40d78013004e) (w 0x3d436240278332 0x52a3f7c78901f2 0x159c05244838906 0xf742ee85d70aaa)) (q (w 0x14ca052c199044e 0x52c241848504ca 0x2fc013414b82e6 0xac42118350804f) (w 0x8642b5857f0b32 0xcbc142814b004e 0x199c01b800b0fde 0xeb41d4826f0bfe))))) (q (q (q (q (w 0xd1c1a5868306ce 0x14ac01a85470d2e 0x1e2407c81af01ea 0x1f8a013c3c90332) (w 0xac205fc3ad0f8a 0x20207ac30b050e 0x3d205dc0c10176 0x2ec12386bb08a6)) (q (w 0x1ccc1d486670016 0x2fc2ff84d706ce 0x14f424b86770a4e 0x9c2ab85590b02) (w 0x1dec1ee84f307b6 0x11f435783bb044e 0xa443f386770c36 0x9e3f6861b0d2a))) (q (q (w 0xae05e802b0135 0x20403f80d90dd1 0xd9c1d486670016 0x18fc3e385ff09ae) (w 0x4c2a0802b038e 0x1dec279815507b6 0x14f42f08217042a 0x15642ad86c30ace)) (q (w 0x11f4357859f0aa2 0xa441138027014a 0x186c34a83bb0332 0x17fa013c7ed0cee) (w 0x7b431f86af0f8e 0x9c015c1db03de 0x9e3f6861b0cee 0x1eb203fc0b30125)))) (q (q (q (w 0x1fac34a409b87ae 0x2ee1b98682814b 0xac30d85c30fd1 0x9c30d80a50cee) (w 0x37c12e40278522 0xe34269402b8442 0x9e013862e814b 0x1d3205ec1990fa9)) (q (w 0x183a05fc199044a 0xbc02b40c188fa 0xb6421340d98156 0x48c22f40f58856) (w 0x52e10f87be81f3 0x5c27382fd05a5 0x36402b8267078e 0x5561ca86970686))) (q (q (w 0x1df20b9c2f70645 0xe7435f41db875a 0x7be192835083db 0x137205ec1e90179) (w 0xb40aa4219875a 0x6ba0aac6cf0d2e 0x1bd42af42258d72 0xa161f7834684cb)) (q (w 0xce2143c3930685 0x14043f04291864e 0x9c35886a10c36 0x16f427385c2804f) (w 0x167c2ad85e10ef6 0x186c01381e70c36 0x9a4171827e804f 0x9e013862e84d3)))))) (q (q (q (q (q (w 0xce2158c3970d7d 0xfd41a342d987a2 0x1054209802485c7 0xc2e1d784d685ef) (w 0x9fa1e8c3e5068d 0x140c26b43db84ce 0x108e0f4873e87bb 0x1672229c56d0bc1)) (q (w 0xc1425844838a7e 0x125e0168056890b 0x19fa295c47f0e71 0x1c6229fc38f06f2) (w 0x1dea2a0c3610602 0x129c22f45478bba 0x15fe13e82868adb 0x160608d82010279))) (q (q (w 0x5d60e381750391 0x16122cec1fd039d 0x39a2cfc4470336 0x119c34f40c98192) (w 0x1afe07d861a8d73 0x186a363c6c70abd 0x1aaa374c69f08da 0x17c2ff473988ce)) (q (w 0x1d3619685288e7f 0xcf2154c2670551 0xc941b7803f0b22 0xc9c1e5850e8b23) (w 0x15962b284ce8ef7 0x1df611c823b0035 0xd1a3c4c053037d 0x14642eb47ad8722)))) (q (q (q (w 0x9d413886c48f7f 0x10b43ba84f88f8b 0x163421344f9845a 0xb0c0b982c68b1b) (w 0x23c06280e882e7 0xecc26e40938126 0x14cc2bd87a08eeb 0x136e10584da8f8f)) (q (w 0x143622284470a19 0x1b8c2c2844f0671 0x1f56253870e889f 0x13c219bc3370361) (w 0x1d02227c6f5089e 0x6b23f3c4d30dee 0x1da2114c0fd0452 0x92406d47698806))) (q (q (w 0x92628c85c681b7 0x1e0e02f87830ec5 0x134a3f4c4910f69 0x11340d847eb86da) (w 0xcf422a81b0889b 0x14cc267851f0ab6 0x134c3b2835488ab 0x89611284f2899f)) (q (w 0x1d0219fc385067d 0x147e0d785550bba 0x1d96116803f07ae 0x1d2e0ec82450e95) (w 0x71a115c22b0e45 0x65c0ec824d00c2 0x71e1c184d280c3 0x118a391c3d70e81))))) (q (q (q (q (w 0xf4c19d47ed8232 0x140426b47ef864e 0x1fce1e984f48fe3 0xbc621682f10625) (w 0x6523fac6f50ae5 0x100c1a9417b82f6 0x133428747f7865a 0x13623fcc3d70eca)) (q (w 0x37c03e47fb8a06 0x1ffe20c835e8ffb 0xa24196840306a1 0x200e281830a9003) (w 0x6c2402c05f00f9 0x41a0d8c0f70336 0x201e0df81c3040e 0x9fa224c4490a51))) (q (q (w 0xf64213480985d2 0x34c03a480b81ba 0x117a406c7850816 0xe8c21b480f8232) (w 0x12ac17b4811863e 0xe5c22e835d1027 0xcc43e848158536 0xbac05c801a8fa3)) (q (w 0x205e1ca834285d7 0x20661038209001d 0x6a40dc16d0035 0x6f440ec233046a) (w 0x6f405a881a903f 0x13341a7481b8382 0x208610084d8869f 0xaa616282a9058d)))) (q (q (q (w 0x892411c053068d 0xf5c3c04825845a 0x209e3fa825c8f03 0x20a60e0802d0f31) (w 0x6ba415c22109e5 0x41a416c22d032e 0x7a43fc482f81da 0x20c600280568ff3)) (q (w 0x7222dcc1970b71 0x20ce0cb85dd0ac2 0x97413081710319 0xeac02987b882e3) (w 0x9143ab4835840a 0x20de1b987f68eaf 0x137241cc20b09b1 0xd3c3b1483b8416))) (q (q (w 0x20f611384f2869f 0x20fe02982050381 0x210601f81dd035d 0x15a421c2270449) (w 0xf5c3af48458006 0x87401a81be908f 0x185c08d869a9093 0x212e1c882e28d37)) (q (w 0x2426c4ab101d 0x7a43b2400184c6 0x1d9623c861084c7 0x92427c07306bd) (w 0x34436548518306 0xb14172828090a7 0x119c35442818586 0x215e235866490ab)))))))) (q (q (q (q (q (q (q (w 0x1ff2363c6c70d91 0x143a3fec03f03d2 0x16361c080df0b1a 0x26c33683d30d09) (w 0x11b423386148137 0x1a143b286988d0b 0x78c122802a8d0b 0x18742f3861f0ecb)) (q (w 0xc601880a090b3 0x1d4a050c7bf09e1 0x67c30e475383b2 0xe641ae485b8c3e) (w 0x217e08a813c90bb 0x218606980d503a1 0x22431c185039d 0xdac3c3486580c6))) (q (q (w 0x4dc0074787864a 0x1bc00441378552 0x219e23d86208553 0x13c2434c29706b9) (w 0xbf422e486b87a6 0x21be05780e690db 0xb42018c0cb0061 0x6a065c2fd04d6)) (q (w 0x1d2168c3f307ee 0x214c22f42fd805a 0x3a429c1d308c2 0x21c616082bf076a) (w 0x70a05cc0b9047d 0x138c345487382d6 0xfc41f6801a90eb 0x12a414c846287db)))) (q (q (q (w 0xc9412487ea87e3 0x15f6234857c8493 0x18442fb88350cb9 0x70a337c6290cde) (w 0x562106c1bd041a 0x1f2c23041598596 0x32421b42cb88be 0x7942f440c9887e)) (q (w 0xea438b47cb83ee 0x20d61ca835c8fd7 0xd1a43bc18f0985 0x41a43cc3a705a2) (w 0x41e3cc8059002a 0x4fc09e81630329 0x1e660fc87a2832b 0x131c25f81670325))) (q (q (w 0x12a4255802482cf 0x21ee06f86948957 0x21f61c383830bd9 0x15a43fc2a10011) (w 0x21a2440c349016e 0xe6c1af48698726 0x114c10b488380da 0x1f7623e87dc88a7)) (q (w 0x1f02442c29b08c5 0xdcc1a84095812a 0x1cb21b9c32d0806 0x40442f472d863e) (w 0xb04170826c8f83 0x157c1a7427784ee 0x94435d42c18b2e 0xe042f8424f849e))))) (q (q (q (q (w 0x17d2128c67b0cd2 0x19b2170c36906de 0x94417085ef06ea 0x1a5405d86ae84a3) (w 0x1a5442386768177 0xda434142e18d06 0x190a1a7c6950cee 0x9fa35dc645064a)) (q (w 0x55441a485f800e 0x221e23a86aa82ab 0x1694352848d0d51 0x222e1c685fe9113) (w 0x8fe00b8019047d 0x223632f83830ce1 0x199c447c46b0d3d 0x224e44386ae9123))) (q (q (w 0x199c44ac4770d55 0x7ac0ec863a912f 0x226e1be867a9133 0xa9244ec205037d) (w 0xa74004489f84ce 0xd7c1ae802500e2 0x87c10b429d8722 0xc41e348a18332)) (q (w 0xddc1b686548063 0x18bc2d2883c9147 0x1a7a41ec6530d62 0x1aaa452c61b08e2) (w 0x20740e148a78d72 0x22ae0cf82489153 0x334456c0330011 0x7ec0e048af81a2)))) (q (q (q (w 0xe1c1b685f09163 0x22d60fc81c09167 0x22de33a83250d01 0x17fa45cc3eb0035) (w 0x1a5433b862f0b1a 0x22ee01386528b1b 0x1932313c8590c4d 0x1cda326c4f50e86)) (q (w 0xe04339473787ca 0x17b2348c6910bf6 0x216a1bbc5f106ee 0xbfc3c5478d8f1a) (w 0x216e07f80f090b3 0x2245ec20f0b35 0x91431a48bf805a 0x230e2b0856a9183))) (q (q (w 0x22cc334837b0bdd 0x19cc1b785fa9167 0x6f2459c8b30cfe 0x7ac31748c583f2) (w 0x1f963f28676918f 0x194c35885a51055 0x19241eb86428b4b 0x1f8c32948c98ca2)) (q (w 0x23361d388229197 0xddc29f837b0cad 0x884116861e86ef 0x8843a0861e8a7f) (w 0x4343ca48cf89ea 0x195c44d8668821b 0x99437d47958f9a 0xc41af4265821a)))))) (q (q (q (q (q (w 0x20bc11f81bc8063 0x1076011841c8f9b 0x184e351847d0c25 0x1eba44dc3d70ce1) (w 0x53c07847af845a 0xbe418284c4829f 0x1ad60f286b491a3 0x196a3a2c3250e89)) (q (w 0xe2433648d38706 0x7e40df48d58caa 0x236622186a491af 0x1992347c89b0d1d) (w 0xf5c31a489b88ee 0x11fc30c48db8c6e 0x104401248dd8cca 0xc1425748df881e))) (q (q (w 0x1aa644d86a891c3 0x181c32e810d0c65 0xdfc469489b8c82 0xf9c45c48d391aa) (w 0x19541eb865a87cf 0x19400448b98cca 0x7d40fb85e480cb 0x17bc1c786548bcb)) (q (w 0x2a4073438f90fa 0x141427f40a98186 0x235618d82ec90fb 0x208a471c6fb0c81) (w 0x3943dc48238756 0x1ee61d88205009e 0x23961c683870cd9 0x238a473c0670011)))) (q (q (q (w 0x1a3a471c6651172 0x16ee32688c90b76 0x2312347c68f0d49 0x2b400d46a5820a) (w 0xbfc16940ad82d2 0x20ac1228452918b 0x1f1a229c19f0442 0x11fc30547c7833e)) (q (w 0x4362b8810c8c17 0x23a60b181650385 0x23ae33b82730ccd 0xd0a476c8bf0b35) (w 0x1a0a477c3e5074a 0x199a3c3c6670f0e 0x11ac33348f188ee 0x11b6236860491e7))) (q (q (w 0x186a47ac4790c35 0x1efa47bc66708fe 0x1f9437d8441033e 0xaa47cc6b10c7e) (w 0x2f431748fb83c6 0x139c2dd48fd8bfe 0x24060cc826291ff 0x162481c3a11075)) (q (w 0x23ca017c02f0156 0x161c1894059876a 0x69c28a82ef085a 0x9d413880df034a) (w 0x1a0c3f285ff0142 0x16b42df82e10ca6 0x17742ef858f0b32 0xaac27385950c9a))))) (q (q (q (q (w 0x13741b38059076e 0x19da02cc4b30cee 0x1ac402c80ab87ae 0x70411f80ac80b3) (w 0x2242017c02f037e 0x16426e80ad873a 0x186a02cc6950d3e 0x11b41eb863f04ca)) (q (w 0x69e0fe82070cee 0x22ec3fc820b0bfd 0x233c2ee858f0c5e 0x1640d3867707ae) (w 0x1ce434f86950d62 0x23ec31a40598d3e 0x14843b241a79182 0x141c26c42658bc2))) (q (q (w 0xa243e342ef80b2 0x199c34185ff0c7e 0xebc3c8446d8fca 0x110423647918daa) (w 0x1f1e02c83af0766 0x1324263849d0961 0x39c010801f026e 0x10f421b80b307ce)) (q (w 0x11b4059c507063e 0x99c39b40e78882 0x10dc04482c7058a 0x226283831f0e5a) (w 0x157c044846b1135 0x824105878d0b0a 0x11043c8832501ce 0x4de05985d281cf)))) (q (q (q (w 0x82c044860b0cad 0xbbc3e380e7026e 0x1e4c31440e780b2 0x19742fb82730b22) (w 0x19f40eb83af0766 0x16142738594826f 0x22439743e78abe 0xf9c36485f70416)) (q (w 0x9140cf8325026e 0x39c31c867d0442 0x164177879103ae 0x1b8c37f861e81cf) (w 0x1e843028597040e 0xdbc139828908e6 0x19041d780b2826f 0x191432585eb026e))) (q (q (w 0x181423f8640826f 0xecc1058089048b 0x39c35d8631026e 0x39e02c82ef0f22) (w 0x80402c83af0e5d 0x141c26b82ef01ce 0xe6426b40e780b2 0x39e02c850701ce)) (q (w 0x1ce209bc4950d55 0x78c3aa40e781ce 0x39c34f4289833e 0x89c0ee859081cf) (w 0x22405942ef833e 0x215c28383af09be 0x1a7402c88550d3a 0x1b5442a408981ce))))))) (q (q (q (q (q (q (w 0x39c04483990d3a 0x15c4144405980b2 0x18d42f7802b0113 0x17bc0f1866d0cd2) (w 0x10b2059c8c10c6a 0x112435340e7861a 0x179a186c5dd0fca 0x1c7a1f3c1d903c6)) (q (w 0xecc26d443d8766 0xfc0ee86c68893 0x1a5448085fe88db 0x127631786b10ca6) (w 0x11c633084710c0d 0x11c4239846f0c29 0x11c624e867688df 0x18fc30d810d0055))) (q (q (w 0x43634a85ff1196 0xc8626487bd0641 0x18fc0cf85650511 0x1a0c32985ff0fca) (w 0x127610487a888e7 0x1a7a02cc4e300b1 0x5b417544db88d2 0xbae268837682db)) (q (w 0x1d121bbc3711001 0x48c1b2436b86d6 0x16560cb875286cb 0x1ff22e9c1991085) (w 0xe941ee45eb8702 0x11b60cb846c8c0b 0x1eea305c0590d5d 0x16ea30ac3b1063e)))) (q (q (q (w 0x139c0cc84ef061a 0x140441c430d8ca6 0x15ba314c6b10c3f 0x7a42f4430d861a) (w 0xc36186869e8c6b 0x4dc283831f0e51 0x20ac012848b0cce 0x14642bd85d706d6)) (q (w 0xc940cc86b10a66 0xdae21185fe826f 0x100433b81370d05 0x182c186840f0822) (w 0x4de34f865309c6 0x4dc186c4410d3d 0x23e2207c6af026f 0x182e358869507ae))) (q (q (w 0x49c415812b0efd 0x20a42cb80ed0dea 0x13741b383b506a6 0x238a093c32500b6) (w 0xd4c2cb86f508d6 0x1a0c19281270f2a 0x1bf402d859d03fa 0x9417c83050d62)) (q (w 0x18bc30586fd01a6 0x138c20e879b0802 0x158c144412780b2 0x49c39c42f98ec6) (w 0x1a7c329840f0cee 0xa242ae8804824f 0x1aba1a9c0df03c6 0x10f42394127824e))))) (q (q (q (q (w 0x1ce428387010a0e 0x103e34f862f0882 0x16fc1eb81970141 0x1a543f286b10c7e) (w 0xed441d443d8cee 0x17ac24187ce88e7 0x62412f436986d2 0x1c8c35841898496)) (q (w 0x11c031803284bf 0x158e285875c80c7 0x14522f5c8f50d55 0x13ac09341a38346) (w 0x6040e9412789a2 0x1844240865c8c17 0x912237c46f0d32 0x60437e4027804e))) (q (q (w 0x23f434a42458db2 0x120632988cb0cee 0xb1416182e50645 0xc8e28088208587) (w 0x13d427984910d1d 0x184623f86648923 0x132425f817d0325 0x11c448188ba8cbb)) (q (w 0x198609384eb09c6 0x7f4122835909b9 0x13ac02c8419082e 0x1b82122c661024e) (w 0x2b63308127015a 0x75c358810d0ca5 0x1a7c448839d09ba 0x138c12280ad0e3a)))) (q (q (q (w 0x2b627581270cc2 0x4360c78117027d 0x1b4101860b0445 0x63e01f81b2824f) (w 0x6ce0cb81d90a3d 0x422111c1971081 0x594264424582d6 0x13ac09b840e882f)) (q (w 0x16209bc0ad09a2 0x2b409b840d09d6 0x2b6283844880b3 0x118209bc3e70c69) (w 0x21b2207c45f0606 0x214422e444985fe 0x8043d144c988c2 0x137415d813e8c17))) (q (q (w 0x11740c184ae8c6b 0xa64438466188c2 0x604365845e8d33 0x62c30d41818992) (w 0x1a9c221843c8317 0x5c120443d8c5e 0x18fc2dc85fe8483 0x117234ec6830c5e)) (q (w 0x117a35dc301060a 0x920bcc17d02f2 0x81c31a46c7823e 0x41e083859a8c6b) (w 0x1b2e224826b0991 0x46c10088530f45 0x12b6256880e8db3 0x11ba37fc22d0359)))))) (q (q (q (q (q (w 0x15c4015446f8402 0x1bfc313402b8d92 0x17742f085550a42 0x2243b246278f1a) (w 0x1b261d486e08113 0x176611085d90abd 0x1bd42cc82c106ad 0x8b40d942c18bba)) (q (w 0x65608d81948dff 0x134a38fc26b08b9 0x11ec32f47298f96 0x11a439386388cbf) (w 0x64408281408e4f 0x9b614a826c8283 0x1cb606f81e31009 0x18aa2d9c5b30d99))) (q (q (w 0x21ca315c8990d66 0x7a42e9416d82da 0x464006813a8d67 0x14be221852e8d9b) (w 0x19d239bc47b0c81 0x1d1633986710fd2 0x2ce32180b30ce9 0x190a3a9c1eb0fcd)) (q (w 0x11a434647559056 0x9260cb82488d1b 0x9221eac3d50a49 0x92622181df83be) (w 0x23942f7837f0be9 0x99613286fa8eff 0x2821aac57b06a9 0x21c22bdc19f0886)))) (q (q (q (w 0x1efa3c8c2950db2 0x78c2fd47938886 0x1e8628288108f2b 0xcbc204828b06a1) (w 0x150c2a28511003a 0x120c3fb428b821e 0x1f601a87c300fa 0xcb4197c3cf0a45)) (q (w 0x13ac3e186b10c06 0xd46210834d09ca 0xd343458603065d 0x55c073432f8842) (w 0x16a4355822b0312 0x1404203855b0a42 0x163419585930dc6 0xf2c3bd83810d62))) (q (q (w 0x19dc21080df04c6 0x39e31781970bfe 0x165402d870b0901 0x87c21185510d86) (w 0x17fc33b84eb0ca6 0x626317863f032e 0x19dc19380e709ad 0x8b41e981b281cf)) (q (w 0x39c34a83dd0d62 0x17fc01f81d70d16 0x19dc100863f0416 0x1a0a073c2070c5e) (w 0x194c10f846d0312 0x18fc33b820b0bfe 0x13ac46582070c5e 0x1374073c20101ce))))) (q (q (q (q (w 0x6ce193868a8313 0x8ae3d1811b10a5 0x4f2131c29504ed 0x1e4089c1010226) (w 0xa5c14040798012 0x404088802500f2 0xc9433c4079800e 0x11241694277864e)) (q (w 0xdd42ae872c8503 0xf2c33a43dd8b72 0x26e04d86890d26 0xcd41d6873f0e65) (w 0x1afc1d78716880f 0x13ac345877b0d2a 0x18fc0cc81b50ca6 0x19dc1118423007e))) (q (q (w 0x88e2aa858f03d2 0x62c211c4730bfd 0xb2a0c5c21f0296 0x18fa236c00701da) (w 0x1394329448185f2 0x120e116821f0d62 0xdac01f83850e35 0x15162aa858f0bfe)) (q (w 0x19dc2a280ad11ed 0x151624182ab11d6 0x225c33b837d0d2a 0x151444a437d8556) (w 0xf5c31485fe8a8b 0x156e19e8339007e 0x89c2aec7510d61 0x17fc3b5818f03ae)))) (q (q (q (w 0x13ac0c486530742 0x13343f283270d16 0x155439a861b0ab6 0xdf444a85450d2a) (w 0x163c33b82ab11d6 0xcfc1ec83d4831f 0x6241d085ff007e 0x156c33b87e50652)) (q (w 0x3ec07b80fd0c36 0x22542a28695031e 0x23ac33b858f06fa 0x11ec357418f8556) (w 0x1a2a0c7c18f06fb 0x4cc44243d58e9a 0xa1420d85db060a 0x102c3c2802d00de))) (q (q (w 0xdc145406f901a 0x1cb403081c902ea 0x1bc341805f06ea 0x1dcc1d485030d2a) (w 0x115c34f80f7112e 0x158429d85b108ce 0x65c09485ff0b32 0x11d435782010c7e)) (q (w 0x1aac246844303ae 0x1be28086ee80c3 0xd1c00283fd04fd 0x1b3a0bac2fd00ea) (w 0x62a142c3950a82 0x194c46585950ae2 0x1aac34a862f0c7e 0x1c343a5418b89ca))))))))) (q (q (q (q (q (q (q (q (w 0xc084428b843e 0xf6600b801900ae 0xd841ae80d302e9 0x1d2c030857482eb) (w 0x18fc353865301be 0x138434a85ff0c5e 0x1bc40b826f09ca 0x137410085030dc2)) (q (w 0x13ec48186ef072a 0x20b435840618dde 0x10aa037c62f0c7e 0x1ba041c083055e) (w 0xe5426e81d7006a 0x37c04142af80c2 0x1a5433385ff0716 0xe5426e81d7006a))) (q (q (w 0xabc2ac85ad0a7a 0x99c00b827e8107 0x1b3c016888100ae 0xe540418401106a) (w 0x1d4069835c80af 0x9fc00282670bc6 0x15c1a3834905ce 0x30c0744057872a)) (q (w 0x65c14540838162 0x18842e986408163 0x135c28386948187 0x10541cc835e81d3) (w 0xabe11084f68517 0x19ea233c7e30389 0x1e9a246c5f10ece 0x1d7447b44f784ee)))) (q (q (q (w 0x150628384d7075e 0x18322a2c31d0cb9 0x9cc33245598fa6 0x16563f7833d0b27) (w 0x19a22dcc5bf0d61 0x1bea13bc4f704ee 0x23ac32982e10e26 0x23742f1c3d709ef)) (q (w 0xedc3f880e90166 0x178c33b460d8a82 0x8243a886950d62 0x19b22f1c5410c1a) (w 0x15ca306c67b064a 0xf5c3b2819f089e 0x944358863f0ca6 0x150434a40b38166))) (q (q (w 0x18a405985fe8c53 0x15043f285e3093a 0x180c24086828167 0xf2c291464184a2) (w 0x191432186310c8e 0x17fc30182510c82 0x18dc17c86488c63 0x180c2ff86310cf6)) (q (w 0x127412880b309c6 0x2ce2a087e50bc6 0x1ec12885230c7d 0x9dc30186290d06) (w 0x13ac27285410136 0x1d0c33840b38166 0x17fc24e873484a3 0x17ba059c0b30c36))))) (q (q (q (q (w 0x1ac40d3c3d7034e 0x11fc45c45758aea 0x7cc0e2810b0da6 0x2cc38e86190c7a) (w 0x139c24841f38a82 0x69c2b982210dea 0x23242ba856103e6 0x18a42a080b30e3a)) (q (w 0x17fa0f9c4eb1196 0x996329863f04ca 0x119c08586d30c21 0x186431e865103c6) (w 0x78e2b082650bfa 0x78c2ee864d0d61 0x1c7427581f309ce 0x1dc20f1c6290166))) (q (q (w 0xce421688eb060e 0x17742ef858f0b5a 0x13a42dc41f38cee 0x1bec278865304cb) (w 0xe0406f832703e6 0x1ac433b85ff0d16 0x150431481e30136 0x78e059871d001e)) (q (w 0x78c3f8839d11ed 0x14ac3f843818166 0x183c05981e3069a 0xf2c2ac44918a82) (w 0x138c3f8839d0cee 0x2ce24880b303c6 0x1541a5885f100d 0x13fc2508709093e)))) (q (q (q (w 0xb941a544918a02 0x6e427e877d0cba 0x14041d484910472 0x64a248c7510fe2) (w 0x1974172832102f2 0x2cc1e4834a82f3 0x64474832085cb 0x99c092417982f2)) (q (w 0xb940bc8809000e 0xea42a084d90372 0xd4c32941798166 0x13ac31f87330bfe) (w 0xeb41b383350d16 0xd43588695079e 0x5e426a81c105cb 0x15041e480b30922))) (q (q (w 0x14ae00382ca89fb 0x6ec0b4859b105e 0xe540bc84d509fa 0x4920bcc0b30752) (w 0x3b40b1816b0f3e 0xd2a076c2cb105e 0x1c092826705ca 0x15041e4849101da)) (q (w 0x3b605983950752 0x1b0c144807d0385 0x37c00580810a72 0x17fc33384070b6e) (w 0xcd431f861b0e66 0x1a541d483ad06ce 0x1504059817901da 0x13ac20c80308017)))))) (q (q (q (q (q (w 0x9a439286c70ab2 0x13402a8009101a 0x82439d8697102e 0x2c07483cf09ba) (w 0x1f0a018c3c90166 0x17fc1ba863f06a6 0x8241a380350d06 0x3a41e7803109ba)) (q (w 0x1ac41e480b30016 0x2e1e480b30922 0x17fc018c0890ca5 0x81c3a886b10d06) (w 0x1f62a0800b0d2a 0xf3c040c4eb0d15 0x1d4434a807d0d62 0x18fc2a0800b040e))) (q (q (w 0x2ce46d863c80fb 0x1b8403e83ad0155 0x1e4c2dd40ab8016 0x2ac30684e70d1e) (w 0x13ac46480b3033e 0x150410387510136 0x2c370807d075a 0x2c10387510d62)) (q (w 0x2c103855c80fb 0x14840d386948157 0x232405588ff0bc2 0x240c1ca809b09d6) (w 0x81c370875100fa 0x1da005c5410016 0x1bf409088ed000a 0x7f420e879b0b3a)))) (q (q (q (w 0x166c016810680ef 0x484068859c805b 0xb60fe802d0d8e 0x1414080190f99) (w 0xb40e98121020e 0x8ac1e384e70892 0x1d4404d84eb005e 0x15041e4800b03fa)) (q (w 0x10641b281d2805b 0x8ac016807706b2 0x1d4404d84eb0de6 0xb62a0800b03fa) (w 0x1ac434785b30b75 0x24135845d094a 0xf1c03184e70592 0x48c090879b04b2))) (q (q (w 0x7f41e481d30dfa 0x166a031c09b09d6 0xe840fe81c108da 0x96203bc49d0de6) (w 0x1bf40318123019a 0x1bcc03b808503a6 0x1b6404d84eb03fa 0x7f43a88541005a)) (q (w 0x1b64005402d8016 0x1de2e186b080c7 0xb4381806311ed 0x23da005c00b03fa) (w 0x16dc015402d8e06 0x1ac434185ff0ca6 0xae46586950c7e 0x18dc2fa82890c91))))) (q (q (q (q (w 0x1f6196832e80c7 0x13d2016c6d90059 0x14ec37a872d1092 0x37c21385ab0b52) (w 0x1a0c358863f0bfe 0x8641b387510016 0x21601684dd072a 0x18fc2ff80810061)) (q (w 0x180c35883bb0d06 0xe543a88541010a 0x1a54016821909ba 0x13a4353402d8a82) (w 0x1bd437d86530e86 0x21600580318b52 0x17fa04dc3f10049 0x1ac4042842701be))) (q (q (w 0x2c3a884dd06ce 0x13c2055c5410d2a 0x1d7c2c785dd04ca 0x1a5433b88eb09ee) (w 0x1d44016800b0a82 0x2ce055849d069a 0x1c842d482ad03dd 0x164c3af858b0dc6)) (q (w 0x2cc34986750cca 0x2c2a080ab093a 0x1d4401684dd06ce 0x1bec19387c28157) (w 0x16a42c786f50672 0x23ac06f84270b56 0x1a0c38e839d0bfe 0xb405586b106ce)))) (q (q (q (w 0x1a5400584dd0ea2 0x13a432140b38a82 0x16a437a86fb04a2 0x1c742f780df084e) (w 0x2cc33686750cd2 0xd9c00585410156 0x2ae3a8802d09ba 0x110c01a875908ad)) (q (w 0x17cc343833f04e6 0xa42059c66b0cb2 0x163c059873311d6 0x1ac427885dd0b62) (w 0xe7427483670b72 0x13ac301834d0e3a 0x1d4426e800b0a82 0xb4a059c0ab005a))) (q (q (w 0xf1c3c8869909ce 0x5a405c83070456 0xbc0df842d047e 0xa2431f80850382) (w 0x194c137803501be 0xd9c423875b0bfe 0x2ac05986950802 0x2c26e8751005a)) (q (w 0x17742af858f0a82 0x1a0c32986fb0dea 0x137401680b3076e 0x1d442a086b10016) (w 0x21424e84f6810b 0x1504358800b005a 0xb433b80b30ea2 0x2e60a38214810b))))))) (q (q (q (q (q (q (w 0x115c19f80f30e9d 0x110c2ee85b10b1e 0x199c4758653055e 0x16e435386b10bfe) (w 0x1c741ce867709ce 0x1d4401680b3010a 0x1bea042c00b09ba 0x194c19380df03e6)) (q (w 0x4433b868b0bfe 0x180c358871d073a 0x2ac0598695010a 0x13743a88367005a) (w 0x16e2016c00b0a82 0xd5c14184f105e6 0x16ac2cc837509de 0x109c31f85a90dea))) (q (q (w 0xb40fe800b01be 0xb410485ff06ea 0xb410485fe810b 0xc1c3b886668157) (w 0xc421384290716 0x214055868301be 0x2e01688190016 0x186c34187850e69)) (q (w 0xb410381fd03c6 0x2e005840109de 0x18fc329819f0055 0xac10883508057) (w 0x18fc0058375069a 0x81c0fe85410bfe 0x1a54277802d0412 0xe941e8400b8a82)))) (q (q (q (w 0xc6014844e8057 0x10c0d5850d0b09 0x149400985350062 0xce40ad80a705ba) (w 0x1b8c19387f309e2 0xdbc17c40318dea 0x1a0c33b85ff0ca6 0x3c445740858c7e)) (q (w 0x6bc0a180a7806a 0x87c0cc80f3042a 0x15a42a982430e92 0x1ac25540ab8396) (w 0xe02059c7db0e1e 0xd82074c02d03fa 0x3b635d84c901a6 0x41e1ad80d30991))) (q (q (w 0x1ac03386c70011 0x19dc1eb86b08247 0x56e0f287d6824b 0x5e616182fb0589) (w 0x1ac03380790011 0x19e1cf800d040a 0x1e638480551095 0x20ea0d3c3970e09)) (q (w 0x142c37741ab875a 0x72e103802c8377 0x78e02880e50119 0x148a0f9c5070db9) (w 0xc9c19542098806 0x57409d42118796 0xf7c24984f08433 0x37c1c5842c847f))))) (q (q (q (q (w 0x99624a87aa84a3 0x6fa135c5db0585 0xa4c033427383fa 0x28619380a080cf) (w 0x2202156c3a705c5 0x15400d42af800a 0xb0e1a1834704fa 0x192c31c82890bed)) (q (w 0xb842c7854685a7 0xcd42778695024a 0xb8608d856c85bb 0xc7c171c47b0ccd) (w 0xb9625386af098e 0x194c2e6857108cd 0x18fc27084e90d62 0x7940c382f98216))) (q (q (w 0xb8431f86af05ca 0x194a172c4a708be 0x79417c42fb89d2 0x117c0c382e10c7e) (w 0x230c10a42f9894e 0x50c0cf822108ce 0x13a424486531196 0x1174358863f0196)) (q (w 0x139c2b6810b094e 0x176423343078a0a 0x42c183848b05f6 0x141435881e50ada) (w 0x199a17dc2e10c7e 0xbec17243078e1e 0xc7426142e58d5e 0x1abc17c82e50936)))) (q (q (q (w 0x138428482e5894e 0x139c36f868a85f3 0x8842e685730dea 0x1ac4274863f0ca6) (w 0x13040c381e509c2 0xb8431f84a70d5e 0xbe617c82e50d2a 0x134c23d83070175)) (q (w 0x79431f42fb8d5e 0x172437a882a860f 0x13a4329830705f6 0xbe424584990d62) (w 0x1abc25382e105ca 0xbe6429879885cb 0x17ec33983850cc5 0x22cc14d82fb871e))) (q (q (w 0xcbe35d84c88657 0x22cc076c0ed06b9 0x1a42195c3670656 0xc0c1ae433f8efe) (w 0xc0e0bf88e1095e 0xd3602a83f7068d 0x198a1a9c0c50871 0xbac33f85fb06f2)) (q (w 0xd84083835c85d7 0xa841ae841306af 0xa5413c82be86b3 0x3fc10c885a857f) (w 0x139c06584888433 0x12e02580088197 0x1a54355831104a1 0x1a2c193858c84a3)))))) (q (q (q (q (q (w 0x165442487f286cb 0x16ac2d4858f0dea 0x61431a846286df 0x344082825902f6) (w 0x1bac3cc811b1052 0x1394042802d093a 0x21d2068c7a90ede 0x1a54068858d0796)) (q (w 0xcd426c87a90a06 0xf2c19a8364830b 0x200c239868b0d2a 0x61619a818500b2) (w 0x140435580d10d71 0x1dbc3418325066a 0x138c30140d1840e 0x140c103876f01a2))) (q (q (w 0x344364867681a3 0x612068c20709b2 0x1f9406888030c06 0x61627183350ede) (w 0x232c1b484eb0c05 0xfc34183dd00be 0x39c31f85ff073a 0xcd40c282010416)) (q (w 0x34431788030d2a 0x17fc02f818a830b 0x18434188030416 0xea426b81d90a02) (w 0x61433b87eb0c7e 0x19dc38180d10c5e 0xf2c34540d1830a 0x62e15588f0830b)))) (q (q (q (w 0xa6c007817908b9 0x199c068849d073a 0x18bc25984210316 0x84011825882f3) (w 0x96606883b68317 0xc962ee85610d39 0x7121b2c18f0ccd 0x43a0e2c19f0aca)) (q (w 0x142a087c441088e 0x136426e8369875e 0x3140ea43798402 0xdd403e4385818e) (w 0x1fd4130407d8d16 0x1a9c0c385d50717 0x37c44782e10e7a 0x199c0088695045a))) (q (q (w 0x1fac10086b10a0e 0x7a403d83231042 0x199c305837c871f 0xf5e08d8461052a) (w 0x177400883ad031d 0x16e425c882b0e7a 0x208410084dd0d62 0x18bc33382e10646)) (q (w 0xa541eb82530ca6 0x46c22f84ab08c2 0x118414a866706fa 0x7e417c42538236) (w 0x1ed2129c11b04a6 0x7e411542f98b72 0x2ae0eb80aa8647 0x6bc0a180f3014d))))) (q (q (q (q (w 0x15ac2a882150e92 0x66412185290a32 0xb6c24340a7843e 0xef41df82f5012a) (w 0x1ac443a80970662 0x17540a48145028e 0x159c2ee8217042a 0x155c2a885550b6a)) (q (w 0x25e14186a70886 0x4415d82b71101 0xcc07881510432 0x3cc01a8677115e) (w 0x25c3a481af06d6 0x66410f80ab014e 0x12943ce80cd0ca6 0x117c207884d0302))) (q (q (w 0x46c12181cd08c2 0x18bc17086a70886 0x80435781ff03ae 0xce12983230456) (w 0x25e35782f90d61 0x21d2053c3550a65 0x87c04b80a7065a 0x1a0c35384430332)) (q (w 0x133c19687c2812f 0x1cc341837b012e 0x118422f82830956 0xcc0ea805b0d5e) (w 0x75c10081ff0bfe 0x46c191862f0456 0x34c012403385c2 0x1e2c1e340738602)))) (q (q (q (w 0xc743be40978686 0x14141fc865d09fe 0x2ae135835c814f 0x21f2027c04f00fd) (w 0xc141ab407f87ea 0x3361ce829b03da 0x18ba0a1c1b30ced 0x2120a2c6530332)) (q (w 0x156a0a3c2770c06 0x19dc475836b0dce 0x8420a4c62f0d2a 0x20840a3415181f6) (w 0x51e18584d7073a 0x17fc30d81510ced 0x21d43178695028a 0x75c27284e3028e))) (q (q (w 0x51e280830b09b2 0x180c0a381fd0109 0x138c1ce830b04ee 0x140426b84d909ca) (w 0x135c2a083b6810b 0x16420a3c0850a02 0x17fc33b88eb0906 0x51c3178683028a)) (q (w 0x140426c81d709ca 0x87c0a44147810a 0x1e3431786530286 0x23dc26b83671042) (w 0xe6404284e509c6 0x51e28084d7028e 0x51c3ae80e90e5d 0x23da042c501010a)))))))) (q (q (q (q (q (q (q (w 0x135c04283b50c3e 0x139401340858a02 0x135c04283a50752 0xcb429740278a02) (w 0x1a9c32985ff0c7e 0x138427288750d06 0x194c24085fe828f 0x1a2c341832d0293)) (q (w 0x1364272802703fa 0xe9430183ad06ce 0x140426b8085072a 0x20840a3402789c6) (w 0xe941d68603004e 0x135c1b38085072a 0x1a2a013c50109c6 0xd22042c683065a))) (q (q (w 0xd840ba80d305fa 0xb340ac414786ba 0x5661e5876082a3 0x19da0bac1150da5) (w 0x1c4c2874185830a 0x1d8a0ccc5ff04be 0x1b2a0d9c42b0b4e 0xbfc25788c5003e)) (q (w 0x73438f8280839b 0x1ac4092857a839b 0x1a5432987e50c7e 0x158a0eac8890d4e) (w 0x138c02c81ed8396 0x112415286608423 0x10d41cc802f078e 0x141088431075e)))) (q (q (q (w 0x1d740e584eb09c6 0x1610380590dc2 0xf1a0e6c2cf0399 0x1f0400481cd005e) (w 0x10c41d784350022 0x1d740e584eb09c6 0x142c10380590dc2 0x138c02c81cb0eba)) (q (w 0xebc0c44005800a 0x8b409b8776805f 0x1bb447841378d82 0x736271850b0d56) (w 0x7360e683990311 0xfc23b81e90185 0xfc359864e8187 0x18bc33b85ff0186))) (q (q (w 0x222400284eb0d52 0xbc0ea40c389c6 0x138c0e680c306f2 0xebc238402f89d6) (w 0x1b52061c4eb0312 0x1406141cd875e 0xbbc31f40c389c6 0x17fc35888eb0d06)) (q (w 0x75633b862f0ca6 0x14ac108c1630211 0x80408d85810e7a 0x138c061801103aa) (w 0x30e002805909d6 0x7562c082110e79 0xbc27186d708e1 0x1627580050186))))) (q (q (q (q (w 0x1c3a017c20b0455 0x1ac3ff40c3819a 0xbc21e80cd8742 0x225c05681cb0956) (w 0xbe002805909c6 0x138c44b81cb0879 0x1dd402c8005019a 0x1dd2066c0050416)) (q (w 0x1c9421e42118416 0x84444b81cb09c6 0x16400280cd004a 0x164017880f0e22) (w 0xbe002820b0f52 0x36413488df078d 0x33601588ef07ca 0xd2401a88250c5d))) (q (q (w 0x13ac24588090f1a 0x846012829f0f3e 0xa9410ac89f055d 0x117409882110042) (w 0x1ac428581d708be 0x138c37081ab019a 0xbc26b84dd0402 0x10341f281548043)) (q (w 0x80437081ab00ae 0x203c010405789ba 0x142a010c02f00ae 0x4cc1628315062e) (w 0x35a066c29908c6 0x3ac27583c504aa 0xd0c1a480b7117e 0xc9205bc009013e)))) (q (q (q (w 0x20ac32940d79196 0x122c27580d702ab 0x142c05b82b30986 0x84626b84e30d62) (w 0x8441f28411012d 0x4c414a8009013e 0x30c22f845d022a 0x8440780cd004a)) (q (w 0x138c37084d70356 0x8601784dd0402 0x103446583251079 0x36442c83c709d6) (w 0xac47783e50a0e 0x80427186e10356 0x8401784d709ba 0x18bc2dc8136813f))) (q (q (w 0x13ac09d878d01e6 0xf14066c343056e 0x8040d586b10dc2 0x138c26e850b0972) (w 0x4c6017802109ae 0x8641f6809d0035 0x220442c827d056e 0x189c467409d8006)) (q (w 0x33409d83c901e6 0x13ac04e80b7056e 0x75c37084610262 0x12ac10081ab0d62) (w 0x142c25b82bf0972 0x135c27184dd013e 0xb1204ec02f0042 0x12dc04e813308b6)))))) (q (q (q (q (q (w 0x138c26e809f0a16 0x25a04ec02109ae 0x233a04bc34701b2 0x25c1e484eb01ae) (w 0x1a541ba82c0812f 0x2de2ff86830c7e 0x33631785b90d81 0x42c04b8401016e)) (q (w 0x118410a82ca812f 0x12a404e8057012e 0x138c04f86b10a16 0x8040eb86e10356) (w 0x8401784d709ba 0x33420388328043 0x18fc271862f0d62 0x14ac0c8810880af))) (q (q (w 0x187204bc13f027a 0x2761f385e903d2 0x6ac085811b00ae 0x75202bc021005e) (w 0x25c285409f8402 0x64190409789b2 0x2de09a82450212 0xe2a06bc4ab08c5)) (q (w 0x1a54066822d01be 0x4ec0c385ff0c5e 0x25c26a8897016e 0x14ac04f809d0d62) (w 0xe941ca84e300ae 0x6ac01083a90022 0x841d281ed005e 0x229c010c02f09c6)))) (q (q (q (w 0x15e0298092805f 0xba030c0610375 0x3540c0409389ce 0x21fc1ad8256812f) (w 0x1af406a8126813f 0x2de1d086b70546 0x1adc05b85af013d 0x27e10183a10d7a)) (q (w 0x1cc205bc7150359 0x65c3bc40d59206 0x22c2093c1e1045a 0x49434a413180a6) (w 0x4ce41588c8824b 0x1d209ac3750411 0xc05140758006 0x11e02380088007))) (q (q (w 0x22024c0490011 0x134004407180e2 0x1360e580e88013 0x1cb2051c3f50f41) (w 0x72c1c040e986ea 0x2c60ec80b0826f 0x16ea09ec3750365 0xd44329413f89de)) (q (w 0x4ce27781328303 0x1444298824f0171 0x1fba05cc19f0a2a 0x146a018c6e30062) (w 0x217201ec3e1007a 0x1dc414d80ab0866 0xe74370800f0dda 0x4d619681348157))))) (q (q (q (q (w 0xcda0d6c37b0f69 0xe6c35b41b388a2 0x756173827e8377 0x130a036c06d0de1) (w 0xa8c09141ed8956 0x1ac19741238542 0x1b2035c36106ba 0xf4c018406d83fe)) (q (w 0xb60fe802c8063 0x7f626087bd0961 0x5c18e82e70191 0x82641384f48407) (w 0x213a108c1fb0f11 0x104c4344215882a 0x11c032808e842f 0xec430a82c704ce))) (q (q (w 0x90e0068113063e 0x38c08081110049 0x19c0478091008e 0xa4c14b800d06ce) (w 0x15e102805680cf 0x6d413780350691 0x17742d8855508ae 0xe643708730811f)) (q (w 0x13741ab846e8223 0xd84209841505fa 0x3543d6839910ba 0x1ac42e9862e836b) (w 0x5ec0bb821b0ca6 0x46404e88890276 0x1f643988717095a 0x211445f82850516)))) (q (q (q (w 0x5c00c83d90482 0x3640da826704fe 0xe6440b87ad006a 0x1bbc28180d50022) (w 0xf6c1a4409d8222 0xfdc3678835092e 0x1bbc04e842f07e6 0x27606a83990222)) (q (w 0x10141e683090849 0x11a4172869e81ab 0x9ca06cc4d10b82 0x139c0024111843a) (w 0x862738020800b 0xd22088c0350221 0x180c09e411983aa 0x5220bbc683010a))) (q (q (w 0x23d20a4c5ff06ea 0x200c44b417b81a2 0x13ac2d241b58d62 0x13bc27883d30d16) (w 0x6d435386ab091e 0x1aac3c086b0836b 0x5ec33341d58d2a 0x86e355847702f7)) (q (w 0x90644b80d10d09 0x1a9c0da821b03a9 0x1cf40be8194836b 0x18fc100817d8e22) (w 0x17fc18880df027a 0x199c00886830c06 0x17ac06880610356 0x23d209ec6950d56))))))) (q (q (q (q (q (q (w 0x1aac09e808500c2 0x4f6120867709c6 0x994345802f11e9 0x6d409e86b10d2a) (w 0x6d433b86050d56 0x1aac3d7862e827b 0x4f609e86b10d4e 0x19dc2f586c9112d)) (q (w 0x136209ec13d036a 0x23c4370820706d2 0x1ac20cac6ab09de 0x1aac47a81950436) (w 0x1a2c3bd8422832b 0x17742c78677005e 0x1a540ca862f027a 0x14620dac7e10c36))) (q (q (w 0xbc0cb8443010a 0x6d403087eb0c7e 0x175c35387e10c36 0x225c0ca862f027a) (w 0x6d60c7862e805f 0x18bc2ff822d0445 0x20ec30d41d58d62 0x7541cc86ab08f2)) (q (w 0x4f42ee81b50cce 0x22920dac02f032a 0x1ae20eac4730186 0xd434b842f0f0a) (w 0x17ac38b877300de 0x7542ff839903d2 0x6d404e86ab0c5e 0x65409e85dd0aaa)))) (q (q (q (w 0x110c1ea406f805e 0x76411280350056 0x17ac38b863f032e 0x4f42ee83a5045a) (w 0x1ac435386ab091e 0x1a0c01781950c5e 0x88c211402b80de 0x65431786b1045a)) (q (w 0x17ac015813d0bba 0x1774015818f0cce 0xae0ca862f027a 0x1aac015889502f5) (w 0x7bc00083c08057 0xbe0cb85188003 0x17aa037c0270435 0xfcc064409d839a))) (q (q (w 0x27604e88f6827b 0x4f2017c02f0c7d 0x4443f7413d863a 0x194c275868b0fe6) (w 0x1bd43fc86fb0c5e 0x9c35886770dc6 0x194c113851e8223 0xddc018859682f7)) (q (w 0xdc434f80590d16 0x9c35886770d06 0x52427286b0831f 0x1a54301808500fa) (w 0x1f62ff86830c7e 0x1f40ca800b0add 0x23dc374849d013a 0x526270850a810b))))) (q (q (q (q (w 0xb438081b58056 0xb6374809d010a 0x2ac013800b0d61 0x23dc374802d093a) (w 0x2c27488ba8017 0x110c047402d813a 0xb435385b9019a 0x79c47b80fb0752)) (q (w 0x9c358822d0c36 0xb6005862f0bd6 0x1a0c1a786030001 0x16642bc868b013e) (w 0x17742eb84eb0332 0x18fc266819d0336 0x49c05b87411176 0x8b40168677024a))) (q (q (w 0x79c2f580270d62 0xaac04e869508b2 0x2c31780fb11ee 0x630d87c90c36) (w 0x2e38083690de5 0xb603b84f50d61 0x21622381a50a31 0x1e1420580d300e9)) (q (w 0x23e049800080eb 0x441c781410c5d 0xfb40ed87eb0bfe 0x804047803300b2) (w 0x232c104408f8002 0x18bc06f822d09d6 0x75c10582070bfe 0x41e488910e06)))) (q (q (q (w 0x1a5401386b1011e 0x86000802107ca 0x17fc01f81dd02f5 0x1ac427581450cee) (w 0xb72049c62f004e 0xecc1da83a111d6 0x62431786530126 0x19dc02c813709d6)) (q (w 0xf2401386b10042 0x86047863f0002 0x62401083b5112d 0x5e412c40938002) (w 0x23f405e875d0a16 0x19dc35580010d2a 0x1e1c358409d8bfe 0x2741f483af0732))) (q (q (w 0x1aac04783c91196 0x13ac32986770042 0x24c00080590312 0x199c18884f8811f) (w 0x37c3ae87730c5e 0x18434183750a16 0xf9434a80010792 0x23c1f786b1092a)) (q (w 0x6ac2ff80210d56 0x25a010c001011e 0x39c26f408f8d76 0x944026888e8127) (w 0x143178695030a 0x1633380010bfe 0x25e02c804d0329 0x1da4355804d031d)))))) (q (q (q (q (w 0x1a0c04b868b030a 0x1a54002807b0742 0x2252002c62f0cce 0x1d0204bc667004e) (w 0x177404b86b1024a 0x50c1b7409786ca 0x1bec32984eb0d16 0x1bd403786b1024a)) (q (w 0x18bc00282070b52 0x19dc1b38001012e 0x1360268562800b 0x2c3b681110b51) (w 0x13402c807d0c06 0x17fc09281990c5e 0xe741da80d10fca 0x1a540008677000a))) (q (q (w 0xea4448400586ce 0x6d43ae400b800a 0x2e000800b0396 0x136015814909b1) (w 0x80431f84e702ed 0x1aac0158311009a 0xea433383950002 0x141d685ff01be)) (q (w 0x2240c0402b8d2a 0x9c1c786b10c7e 0x17fc005862f0056 0x1419a83ad0e66) (w 0x1634a800106ce 0x41c780b10c7d 0x1c1c379807c8017 0x18fa015c001000a)))) (q (q (q (w 0xac317838f0dfe 0x1dc00086b10bfe 0xd441d804d804e 0x20ea02cc001000a) (w 0xba03ec001000a 0x153407b850d0fa2 0x9840ab818d0a92 0x92c0cb8521016e)) (q (w 0x82431f85d70bc2 0x7a41c7822d0e82 0x13406f862f006e 0x1dc03e85ff0056) (w 0x1a5409484e70d16 0x401386b10966 0xc2424982de8057 0x15242a5852d0a4e))) (q (q (w 0xd240c6815104de 0x934290826102ae 0xec2ef85e10496 0x1340168209016e) (w 0x4a4345807700b2 0x37c01586a70966 0x1411681e90d2a 0x18fc0cb80270d62)) (q (w 0x9e00085ff071e 0xd1c01a800b0f2d 0x37c31780270042 0x1b8434a80050bfe) (w 0x1441d8001000a 0x1400081890002 0x17 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2039976),(1,981886984288174235),(2,16711942361),(4,959373385405841557),(5,16712081632),(9,220457182003228),(14,222656339492894),(24,15385147557460872699928),(25,132506654793897),(30,309521583074398219282258567193),(35,873797844385079445),(36,959373384130699413),(37,959373384130732181),(39,66801121355909952204644488),(43,554662427453237772982267617416),(48,9187559535777658085545),(49,93700015999248379369226327),(50,873798943896707223),(51,37388898624462876556630497087651520601),(53,1040450275608412313),(54,1040449723704877209),(55,2072825),(56,968380584794800279),(57,122608902586519),(58,69823399142073763710132376),(60,76473450488745644479127733),(63,9335137998564702724284),(64,1531994),(65,123157987205275),(66,227054654545955),(71,15503974591),(73,1153058408301756585),(74,27505866598602031528951835),(77,8892371085554523357342),(80,37782916801080430097506354),(81,9335137992517187444937),(82,1693419986854805529),(83,76473450484242042569719976),(84,10805797016),(86,1121528813467279513),(89,1085494518219350169),(92,52174369245524134358627785199549923346),(93,136354475982937),(95,11363460092572981239833),(96,123156577591392),(97,136904701567177),(100,77379554481080115716653208),(101,8781713157804114108586),(104,139104932667561),(106,12986944727089064566861),(107,1085494517078212766),(108,16175161465),(109,11806353088777319522335),(115,1121515068699648169),(116,10330613578273650843668),(118,127008090284230),(122,12986944728738331992096),(124,130857387352239),(131,1040454123899175063),(134,8892159406476499427464),(135,1324112719359836199),(137,6789226077374068842632),(140,8154433775210545561748),(143,132506654728355),(145,8892371093252782366871),(152,959367338091905177),(153,114856217959600177449631837),(154,3579082731498989084697),(158,633898146196754209956684857496),(159,14020579461491594838141),(160,8892159405376853581960),(162,12483723315),(163,626462949805720937454579925144),(165,11806353090426788290585),(167,842268249215500451),(170,208919692550252),(172,1531277205727518793),(173,1693419986855043127),(179,9445818464105330491560),(182,1067474619869798548),(184,792373507637275007030577659936),(185,72543814291112455550042248),(186,1040449724912836771),(187,554663031952662717140528529433),(190,8855477588061859422344),(191,131403384914083),(196,136903694909609),(197,13893099706),(209,1787965339641208866),(211,8523409194030191943830),(213,136903493230745),(214,37783396461459591959871513),(216,1387139475112747028),(217,762600988545306953025147281458),(221,1013428126947401881),(226,29621708125842119395303462),(227,1693419986049638456),(239,4464553466435654311989),(241,68010047306115776165101704),(246,8892393620047616409758),(249,136905372737749),(254,77380144848957965541441710),(257,77380144799408472358166680),(262,74961259975859206752632996),(264,959370087005331609),(266,1013428677844066463),(267,1013428127954231497),(268,779215655409049736),(274,37782916629923850497703956),(276,1387139475112869933),(277,127005942538409),(287,1711436585058869325),(289,596755108429326495972593049753),(292,4464593998832300646453),(299,1040435979809480854),(301,8523404688231541416137),(305,1040444227354910856),(310,1040442578087477443),(323,990910129817329860),(324,1396163717200535577),(327,12618036867212637823055),(328,12544200351321898524740),(334,557140120994469054656531415198),(340,968380583385489559),(342,1139534415078301844),(344,1040455223880638665),(351,8523368656685273522371),(353,8117540287063193460908),(360,123709890928812),(361,93700237360177263883894871),(364,102762052371028396944760900),(368,1085496718316200105),(369,1638521),(370,1117025214511505577),(373,1117010368755073113),(376,58492846981491014125376546817803092000),(377,132506923622598),(379,123710025162926),(381,1117009269243445337),(382,819742003801809045),(385,72544367774506058138288291),(387,12214804537),(390,1884259),(391,11806479191216354689072),(401,127005875413161),(404,213860716535842),(405,1117019715409215577),(407,127008559906974),(415,1117015867118518361),(422,1013428677709832349),(423,123159665344601),(425,68010268698602297355395223),(428,1040455223477985475),(441,12618117935304666701894),(446,2031689),(450,100616455331999),(488,1013430327178862740),(490,1896135296467787826),(509,139103053717676),(517,1040449725718405270),(523,9445818463005818986669),(548,15503843531),(549,1878059874593038386),(550,11363640236558076231700),(553,563009331009085466),(554,242662847204281874212022796308),(562,1071983718196240547),(578,1076488969238864046),(582,871577495398697195137036648534),(587,810733705035440277),(597,132507192058014),(598,129208119845033),(621,1884281),(649,26374594578),(650,218257487577106),(651,220456510832658),(652,227055728476210),(654,3449209),(656,3547457),(658,213310356422684),(660,231453774987314),(667,3350805),(670,3514649),(671,102266662002749),(674,77380144848953016061362344),(681,3416373),(688,3449143),(690,170980635459634),(692,3416379),(694,132506923622566),(699,127006882062499),(702,15436415097),(703,990910129817362633),(705,3416411),(706,229254751731762),(712,215427259018350419494434127897),(714,841875396419801814003538870292),(719,229253677752355),(720,1117015867252736089),(726,3514721),(728,3449189),(732,16913350765),(734,208922913775675),(735,15704498285),(736,1376377),(738,126458199482454),(741,990910679573176521),(754,92369178271801),(757,1966248),(769,123159933796447),(777,136355146694762),(778,8892344063958369771673),(789,136351657132089),(806,1711496513744511068),(815,128656283213930),(823,569500778867573644611941629976),(838,126458870571104),(845,9150409311109021220904),(846,11437945196087818256446),(848,2031784),(850,846777347407716521),(854,138555109474428),(858,100066833408057),(859,972895730301067417),(864,208915598770229),(865,3383607),(866,2804202360970796040210),(867,1085494517615059102),(870,69822882466592219106410649),(872,116559507824724),(877,968391031363518614),(880,136903694655657),(881,3416405),(882,130857387237539),(890,3416445),(891,3121529),(892,990910679573176515),(900,139104396091548),(903,130857387614409),(907,136903694672041),(908,1035941177416278213),(912,3383639),(913,1711436584387780661),(914,132506655056079),(915,1693479915943305304),(916,1693453525650972760),(917,130857387548873),(923,109963646017594),(924,1966183),(930,623996741834678803559212351544),(931,1693419986250801177),(932,1387175209643450404),(937,563016480049528885),(938,14020480361403232649300),(939,1396148323836420118),(942,140754199945385),(950,12986944728738600493081),(958,139101912670389),(961,1906764406487333368679663697018905),(962,1040453574143418569),(965,128656686538949),(967,851282596235452572),(970,1116976278525124663),(978,126458065264724),(981,1711436585126076507),(982,1013430876867567764),(984,12617996334815991488582),(985,132507057873052),(986,4612231013361833705528),(987,116561655308372),(988,8301940156211544694937),(992,8523224523902394065032),(994,3136257265096450080786),(997,100065759666233),(1000,218259165700130),(1002,1085496718316462281),(1006,13423149177),(1007,1040449724912951449),(1013,1121513418693992617),(1014,1071983718196175017),(1015,12544348970109601751060),(1021,139104932864184),(1029,12986944728738332057629),(1032,77380144799411771899814089),(1033,8892407130847639757015),(1034,1085494518890553545),(1037,1067465274222354596),(1038,112162871140533),(1039,918837140670292132),(1041,990909029500231833),(1045,208915598770235),(1048,878300893853974677),(1051,12618117935304666701846),(1053,136903694557337),(1055,959366237774971033),(1061,1139534415213011092),(1062,132506654728361),(1064,131405465313438),(1072,122607896027295),(1073,1076461478293659814),(1074,873787398823288983),(1075,109963243364404),(1077,1711436585126027349),(1079,88521290481813),(1082,2072666),(1083,8892402629995650212009),(1084,1013427025690697876),(1085,15032655897),(1089,1013431976378949785),(1091,1966201),(1093,83571004678233),(1094,8634031099576356520025),(1096,1884360),(1097,2031856),(1099,1966280),(1102,846776247090618516),(1104,1414164371814653978),(1105,954873080286224471),(1107,1966310),(1108,918837140468826260),(1109,36573621997040880392273975),(1110,873787398487720084),(1113,1117010369560379481),(1114,824258248953856148),(1115,1135024768069632083),(1117,123157786034344),(1118,74960116246193741512245396),(1123,12080586809),(1125,12483739711),(1126,1013430876733087897),(1128,9445818463006825767088),(1129,1008922878186299481),(1130,72846488485888830205403332),(1131,846777347407683732),(1132,138554169589859),(1139,968380583385440407),(1140,99517682000020),(1141,14228717637),(1144,1638513),(1147,1638568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441057,get4 s2441057 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441057 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2010c6e10c5d 0xae00280278312 0x199c18884e302ed 0x18fc28580df01a2) (w 0x1c5c26b85ff00c2 0x2c355802b0356 0x160008695000a 0xae44b800b83e6)) (q (w 0x1400085070125 0x1a0c1168590805b 0xe6431f819703ba 0xb401985ff0c5e) (w 0x1aac28380ad0eba 0x143fd86b111e2 0x224401588eb0cee 0x1bc358402d8002))) (q (q (w 0x65c3418591045a 0x18bc2ff83990c7e 0x81c10580e70402 0x4475802d03ae) (w 0xae0158677000a 0xac00283af0041 0x2c39c40218002 0x144c2a1810e805b)) (q (w 0x17c1ea824b0392 0x1a7c06186830d3a 0xdc2b083d1005a 0x1b0411285dd006a) (w 0x76424a883b0bfe 0x1fac355863f032e 0x6a41d781290016 0x3443588021045a)))) (q (q (q (w 0x9c00080050056 0x6002802b075e 0x1600d82d10b95 0x435780d91125) (w 0x199c000837c8017 0x9e00088928043 0xae34a837f0ced 0x1a82016c2f1084d)) (q (w 0x9e41a1402f8002 0x20fc0828878806f 0xe0c334403b80a6 0x68a026c8a30cae) (w 0x104c44140598342 0xa6c1cf806a80bf 0x1be18284be80c3 0xb0a03bc20304fd))) (q (q (w 0xd0a03ec2d10746 0x11ec332407780ee 0x24e09984f08113 0x19f204bc27d05d9) (w 0x18c33d409d85a6 0x27e473835e80c7 0xd12055c5bf09e1 0x3e401240ad8756)) (q (w 0x2352058c7250956 0x2de1fe849f04fa 0x180a05ec009068d 0x742061c401078e) (w 0x31643780c7018a 0x1fa063c4a100fd 0x12a4083407980f2 0x33638787850816))))) (q (q (q (q (w 0x23607188650119 0x34614c83170589 0x814411804f00ad 0x134405d404f801a) (w 0x7fc03281d280af 0x41e1ff870881cf 0x1e1414d8419065d 0x17741de8528821f)) (q (w 0x1b12088c82b08a6 0x24201cc0390082 0x1512020c0e300d2 0x742a740698032) (w 0xd640388360803b 0x2461cb829b0aee 0x232092c47b0c65 0x1b3408a80250092))) (q (q (w 0x6a093c00d0276 0xd0c1a3827d0096 0x34e06983528097 0x19ca099c4a70985) (w 0x13a09bc6750ea6 0x1be405e404f8756 0x1eb420a82fc8287 0x130a0a4c7850816)) (q (w 0x2f20a8c4c10866 0x7fc1154157806e 0xde01b804a82ef 0x5ba025c0531139) (w 0x7ac114416f8322 0x37c06e804482f3 0x194c10f8171035e 0xccc2a685170a6a)))) (q (q (q (w 0x154c19387d10662 0x1162e885210b92 0x171c022830d0a31 0x2e406a8094808b) (w 0x1a9c06d80990896 0xb9431f821f1142 0x11401988cb0ca6 0x3f407b80fb0c36)) (q (w 0x16b42e485690966 0x134c2e885210b9e 0x199c03085fe812b 0x134c23d8057071a) (w 0x2e600086ae8133 0x1d5a06ac4e70d15 0x1a7a06ec19f0aca 0x1a5405c84690132))) (q (q (w 0x3f600086ac81f7 0x43e587950c75 0x2960fb80a482f7 0x2f600481190179) (w 0x198a08cc0010771 0x428441818002 0x626000863a830b 0x185a0c6c0010d45)) (q (w 0x4107418f8002 0x66600085a0832b 0x2ea0d0c0010d35 0x410640bb8002) (w 0x69600086128347 0x1d120d5c0011165 0x419f41b58002 0x72e00082fa8393)))))) (q (q (q (q (q (w 0xbaa0e6c0010655 0x417241d38002 0x76600088bc83ab 0x4da0edc0010c55) (w 0x404a41378002 0x5f4086809a8003 0x26e1e3868a812b 0x10408d800d0129)) (q (w 0x2e2020c00d0762 0x22340c64095918e 0x46e1fe857e821b 0x1caa0bec3a703c5) (w 0x7e4089418d8952 0x77617b829c8227 0x120f1c1fb0485 0xe1c01e40058746))) (q (q (w 0x4f600b813c807b 0x19a087c10f04b5 0xf943454067840a 0x7a61f5868a83cf) (w 0x1a2a0f5c40d0d15 0xfbc34541ef8822 0x7ee1dd82d683e7 0xa100c3bb05a9)) (q (w 0xeec20d40038776 0x81e1dd84ec8407 0x13a104c3bb083d 0x664246420b8076) (w 0x83e1938594841b 0x10e20d9c4cb0365 0x12aa0f4c0e503d2 0x3fc2618049011a)))) (q (q (q (w 0xafc0c8812702d6 0x185414c800d063e 0x6240f0818e81ff 0xe4c1a341278d6a) (w 0x62609e877c82d7 0x12fa037c31900dd 0x2c20f0c3190952 0x29a058c391042a)) (q (w 0x29e11c81b70456 0x31421d88610411 0x62424b41b78382 0xe4428283610376) (w 0x105a0c4c84b016a 0x62438c8005063e 0xe444258343016a 0x12fa05ac50509fe))) (q (q (w 0x21c06241bb863e 0x1bc45a843b086e 0x7f40fc83190256 0x8c0fc81cf03a2) (w 0x13943be818b00d2 0x161a034c50509fe 0xe6c1ac406f8a2a 0x21e1cd82f7013e)) (q (w 0x35204fc3ab0685 0xf4c05040c5879e 0xf8c00985a28143 0x4ae13c826c8027) (w 0x62e2dc86c10d61 0x49c10581e50249 0x682092c0b902f6 0x60c431412788d6))))) (q (q (q (q (w 0x29c03484bf0962 0x1a2053c50509fe 0xe4405381b703c2 0x75c18e849f027a) (w 0x138443a8505024a 0x1c22034c3f5119a 0x1df40df84ff00aa 0xfd40eb850500d2)) (q (w 0x6c08285e480d3 0x8440df81bd00aa 0x2e409281d70efa 0x5c0028896814f) (w 0x6603480a70032 0x186a034c27d0159 0x1a447b40ad83ea 0x60e05383fd00a6))) (q (q (w 0x20c045812f01cd 0xd2c13d8065115a 0x14c10881830202 0x6409281d70262) (w 0x50a032c0a707fa 0xff400881190226 0x7dc234866e8107 0x6a419a85e50252)) (q (w 0x8ac155801701d6 0x179400c80a70106 0x75c09280b900ca 0x11ec0fb85ec802f) (w 0x19405380170236 0x50c00d40178172 0x14e02980688033 0x1a0a032c47b0cb5)))) (q (q (q (w 0x4140ec40698806 0x20e0e181030386 0x9a045c267028d 0x841d182c3018e) (w 0x3a431f40a787ea 0x139403185ff0d06 0x14f42e386c3006a 0x2e439480a70b9e)) (q (w 0x229a063c0a70332 0x802073c5eb0646 0x1a0a074c1fb04c6 0x15dc06182830f62) (w 0x3a409580090006 0x1540c68323001e 0xc4a001c7210332 0x3d402e828d00de))) (q (q (w 0xdcc042828f0856 0x1a406f832d106e 0x17fc34186530d3e 0x1c842d680030d2a) (w 0x66415585c70b9e 0x39c43a84d30966 0x66401080b9002e 0xe05384e5018e)) (q (w 0x17633d80690419 0xfec037c6a50b81 0xe05c80c70006 0x841fa8149114d) (w 0x534078407980f2 0x85410b8025023a 0xfd40ab810300f2 0xc08d801b0726))))))) (q (q (q (q (q (q (w 0xd7203cc0550042 0xaf415b84c3090a 0x5bc077814d0276 0x68c45387090322) (w 0xe4c0ab810300ea 0xc143811b0036 0x119203ac0550042 0x21618188a70536)) (q (w 0x214053c0cd0af9 0x55c08180750d4a 0x46c00d83930172 0x1d601080550006) (w 0x229c1c9829b01d9 0x80c1b140858042 0xa4c011801f05fa 0x5fc1c9800902a6))) (q (q (w 0x6440b781fd0982 0x13ec2be80cd020a 0x21408380cd09ca 0xc08d801b0172) (w 0x7cc010807900aa 0xe4c0b9401f80ea 0x1d41a0800f014e 0x46c00d801f0d4a)) (q (w 0x1e401080550006 0xe8c1a340038172 0x11a404e401f87ea 0x4b42e384610d86) (w 0x8e0cc819509a6 0xad401188d7005d 0x6fc1a3834b0386 0x7c05c801709ca)))) (q (q (q (w 0x840b580210006 0x4d431f40238006 0x16b4031805d0bfe 0x134c2e385cf0d86) (w 0xf2405c801709ca 0x2e4037819903e6 0xfec0108003003e 0x33c101405d8046)) (q (w 0x1b6c1af88ad052e 0x70c041810300e2 0x1741c9834904f2 0x7c01181f307f6) (w 0xba001c0210006 0xe27080030096 0x17fc32982890d05 0x14010401f8c7e))) (q (q (w 0x8e001823b0472 0x14842ff887b04b9 0x84c1e1404b8ba2 0x2dc03485190592) (w 0x9c34a8443065a 0x46c32986830d4e 0x171c025858309c2 0x2e400b84d30b92)) (q (w 0x46c0cc8237043a 0x8c001877d0042 0x14c010401790ea 0xc3be83fd002e) (w 0x171c361869c8007 0x232c00181db09a6 0x22c03b401783a6 0xe441fa83430a0a))))) (q (q (q (q (w 0x8c00b80b88047 0xd1a00bc89709ca 0xc7c064843f015e 0xe8c01385050047) (w 0x3c200bc3f5002e 0x2344262804910a2 0x57c0b48279055a 0x1fc04f823d0f1e)) (q (w 0x10fc07280e30e12 0x141427280a3063e 0x5c1d38021004e 0x8a00bc3f50006) (w 0x8e28283f50746 0x6ea024c0270042 0x38c3848209060a 0x28c18f843f01ca))) (q (q (w 0x21d41d3850507ea 0x12601380490042 0x12f43ee81170275 0x62400a807f0212) (w 0x99c418843f03ba 0x1dc4378011000e 0x5c10a884b0a0a 0x1241c88343004e)) (q (w 0xa9a025c00307ea 0x1adc02f82670162 0x14e1c883f50686 0x63c09384bd0275) (w 0x5423f807f0212 0x20c421f81810312 0x44025800704ce 0xc029807710de)))) (q (q (q (w 0x85442580270a0a 0x1241c88343002e 0x144384400787ea 0x2440118217016a) (w 0x124003884b07ea 0x4a003c017004e 0xba009c42701ea 0x18fc26d80158066)) (q (w 0x102400e4017832e 0x2fc0098171048e 0xeac2ff80df0296 0xcd427781f3068e) (w 0x2ec00080db043e 0x22ec09486950d06 0x173c2d680270966 0x5e43a485d10a42))) (q (q (w 0x154c0d780350172 0x87c00380fb0b92 0x51404a862f0ca6 0x2cc44540138006) (w 0xd1c0f980450002 0x4a434a80130726 0x5e401384b31176 0xd405c874901ee)) (q (w 0x3ec2e48553035e 0x18bc329821f000e 0x13940018145012a 0x9d416c40018042) (w 0xbdc1584003864e 0x194a003c29b0fda 0x110c0f284e51156 0x19dc341863f0d4e)))))) (q (q (q (q (q (w 0x1a009c4e10002 0x195400ec2b11026 0x8623e847b0c12 0xa6c0d3841501ad) (w 0x16c08581c70cce 0x161406e81c50b92 0xc9c0cf81e50886 0x19dc31f86a70ca6)) (q (w 0x4c013800110ea 0x138426d84e51196 0xdb42e240138172 0xd600a80268047) (w 0x4e05c84db0026 0x1622022c061069d 0xb3418980430a6e 0x18fc01984da8087))) (q (q (w 0x37c2c3802c8093 0x18431f85ff00b2 0xbc33384b30066 0xb634a806909b6) (w 0x1db41e080430849 0x12cc0d4802d1016 0x1a541bf83cb064e 0x5c31740298052)) (q (w 0xce419d82710052 0xf2c0ac80030b0a 0x160c2d68875064e 0x9c2e485cf0dc6) (w 0x1a541bf86a70886 0x5e00086770026 0x5c017815b0091 0x4c00086770d2a)))) (q (q (q (w 0x627080b9004e 0x167c22280390899 0x154c371800302f2 0xe26584d30b92) (w 0x1152009c3a3058d 0x1f1200bc387007e 0x5c01e819b033a 0x19d411681b48053)) (q (w 0x22dc0cb8016805b 0x431e88d90bfa 0xcf40d980288073 0x1b8c01f81b10652) (w 0xa626985c90aa6 0x17e42f882490bd1 0x2ac1ef85250052 0x8bc11885c90dea))) (q (q (w 0x16fc0ed87b509a6 0x19dc0ed81ab0072 0x1fbc06a40398c5e 0x76c26985c90dc6) (w 0xe40ea85c0807b 0x219a00ac0b9002a 0x22201cc0150122 0xa429240438002)) (q (w 0x1bd432f823f0156 0x1ed42e4822f0462 0x1262df81f10e8e 0x124025c47b0bd9) (w 0x1f72024c0910086 0x1edc048804905c2 0x5404881cb0072 0x1260f582b08073))))) (q (q (q (q (w 0x16fc23d886b0c42 0x219a028c0010c5a 0x172437a80510faa 0x188c2f3838709a6) (w 0x14601c81db002a 0xc9c0f582b10111 0x23642fe8197002e 0x12a00bc0010c7a)) (q (w 0x7ac29282b10052 0x1bd4055886b07be 0x1ed42e4822f0462 0x76c00b85bf09a6) (w 0x5c40a81ca802f 0x5e0288039002a 0x1724371820f01a9 0x17f4332803f038e))) (q (q (w 0xf2014c0010faa 0xc406a403d807e 0x17b40e3803f8b92 0xe40ed8029007a) (w 0x5c3ea81cb00a2 0x40164017802a 0xa400e81ca8053 0x1eda00ec47d0c12)) (q (w 0x14400b801d0faa 0x2e400a803903b6 0x5e1e98752802b 0x1804310804103b5) (w 0x134c23e847b03ae 0x18940598620803b 0x3f2016c36d0706 0x7fc02040398002)))) (q (q (q (w 0xf600081df0c7a 0x236400080390112 0x431780150d02 0x14611687b48083) (w 0x10431780538b7e 0x1660f5835e8083 0x16e00080610111 0x16a018c0310b91)) (q (w 0x18bc463804100a6 0xdb43414041802a 0x65c050805880a7 0x1b403586330246) (w 0x16fc221847d0c0e 0x14c0598665021a 0x18bc02083670706 0x72020c001002a))) (q (q (w 0x10400a807b007e 0x5401680010c5a 0xf400180d4803b 0x7446380150072) (w 0x1a0445b80890082 0x5c06a40038002 0xe001801d0082 0x129c25686e5010d)) (q (w 0x2cc02087dd002f 0x14c001c0150006 0x5c23e8606803b 0xc1c1801d0166) (w 0x2e433b80150082 0x1ac2001c0b909b6 0x1140e440158002 0x1b0400585be802f)))))))) (q (q (q (q (q (q (w 0x172437a862f002a 0x2cc346400b89a6 0x2c0e4834f06fe 0x31409b400b8006) (w 0xc33686230052 0x76000800b0cea 0x2c00e80170f49 0x192005c8c70006)) (q (w 0x172437a80430e46 0x2c469886709a6 0x1eda001c8c70006 0x221c05c80030016) (w 0xaa425540038172 0x2134039400b8816 0x9f400d81e902fa 0x3407f8615058e))) (q (q (w 0x4a00bc3a3063e 0x2c0034013863e 0xe8c18f82bf02ea 0x2e0878056800f) (w 0x76341800705c5 0x1a5404c86f70f55 0x72014c0010d62 0x62c2ee8529065a)) (q (w 0x18fc22181970052 0x75401985bf0d4e 0x18bc00186b10d56 0xd0a00ec001005e) (w 0x26c06a84490f16 0xa60f384390152 0x16fc2ff853f0359 0x17040ea80170102)))) (q (q (q (w 0x1aac35880490d06 0xb8c0008003003a 0x16fc05d8050802f 0xc2e081d5019a) (w 0x5c35586b10c5e 0x1a7c23a82e30002 0x4251400388d2 0x760008184802f)) (q (w 0x2e2000c001040d 0x2cc0e440038006 0xa016c34f11a6 0x62001c0b9118e) (w 0xc082810105a2 0xce03386148033 0xe600183a302ad 0xd2201ec3230005))) (q (q (w 0x59c00482b90566 0xbcc07c8121052a 0xc25382e10ada 0xfc2df8154807f) (w 0x15c26985c90dea 0xfe00e84db019a 0x134c2e486f5027d 0x136c3ef87d5039a)) (q (w 0x5740654041807e 0x130425f81930636 0x129c17082f301f2 0x1bd4049848b027e) (w 0x10402b84d30b92 0xfe00e84db007e 0x16f2020c0cd09b5 0x172437a865301b2))))) (q (q (q (q (w 0x106020805709a6 0x177428e802d09a5 0x136c3ea84db027e 0x61c187402d8082) (w 0x136c09f84a70982 0x174429088cb003a 0x1bd4049848b0ca6 0xb402b84d30b92)) (q (w 0x82200ec03f0082 0x2044064843f01c2 0x95a016c3a3063e 0xe140698439011e) (w 0xc7c01c81210d8e 0xd426d403f8746 0x1061e98676806b 0xb44474816d0265))) (q (q (w 0x129c37280390012 0xc18f83a3057e 0x6440b081508087 0x1408a84ab01e2) (w 0xd3401c81ef0032 0xe8c01d81e70052 0x92022c003063e 0x1e0a012c4ab10ee)) (q (w 0x110c1bd832d0222 0x194c34186a7033e 0x1462df88cb0c7e 0x17fa029c6e50071) (w 0x1c021804500a2 0x136c00e80350076 0xd343d940078006 0x68a021c0030746)))) (q (q (q (w 0x4cc03e816502c6 0x10e001831f0086 0x206c0f7816503d9 0x654014827d0346) (w 0x23341a180050206 0xe8c0f3834d0072 0x10c0008003063e 0x136c00e8035000e)) (q (w 0x10e0ea84da800f 0xa5401280470119 0x3430a87c101a2 0xc18f83b1040a) (w 0x74024801e804b 0x134c2e386c3006a 0x7e26d8007039a 0x193400f83d30ea9))) (q (q (w 0x73426985c90dea 0x10c2df8025003f 0xd6003801d09b6 0x50416382e9002d) (w 0xc7c1d88205001a 0x10c00f80178006 0x7426d80350916 0x1e443802f000e)) (q (w 0x225c00380430fb9 0xe24333401d800e 0xc7413f401f80ca 0x23340f583430052) (w 0xd9c00f835903ce 0x136c39b82210f6a 0xc00e85bf000e 0x74c0f388cc803f)))))) (q (q (q (q (q (w 0x1cda014c00300ae 0xa43da80358442 0x742df8007003e 0x13ca000c01d0002) (w 0x7e2df86f5006a 0x234c01083830ccd 0x7c2e484d3009a 0x7400384db0002)) (q (w 0x600a8007112e 0x2b2003c0330005 0x40eb84db0456 0x5a000c001060e) (w 0xc3dc80250f66 0x760408000802f 0x2aa00fc4e90001 0x8a010c4d30dee))) (q (q (w 0x5c01d87a5000e 0x5dc26d40078006 0xc1c01880fa8047 0x13c01186770056) (w 0xb8c001801d00f6 0x1b8c2e487268047 0x1e9400383d30522 0x9bc00b81e30076)) (q (w 0xc7c1d8800d058e 0xb8c011801d0006 0xa003c02f002a 0x40c001400d8202) (w 0x8e11a8002802f 0xa012c2330005 0x70c0014029837e 0xbe0dc80028057)))) (q (q (q (w 0xa018c0550005 0x20740014033903e 0xee4548002806b 0xa022c34d0005) (w 0x55c00140098012 0xe05e8002808f 0x12003c007004d 0x9e015814f0062)) (q (w 0xb4425c84bb086d 0x47c10c813b05ee 0xc00c81150dca 0xe1c88359008a) (w 0x25c00d80310075 0x7ec0a7802d096a 0xafc00681150952 0xe8c18f803900a6))) (q (q (w 0x406680430d2a 0xf3c1e484db000e 0x136a00dc01d05c6 0x12e409c400b8016) (w 0xdc029802f022a 0x4f41f98019068a 0xd4012802304fa 0x8e26d80070002)) (q (w 0x11c0068115004d 0x3601184db0002 0xac0048115029d 0x341fb82d10032) (w 0x2c18f82bf0046 0x5ec00f802106ce 0x136c0038001007a 0x1c025400b8036))))) (q (q (q (w 0x19400181d2801b 0x340fb80a50042 0x7c05585dd0a3a 0x1c00d800b0022) (w 0x104010400389b6 0x1c26d81cd02f6 0xc00e8043007a 0x302001c88709b6)) (q (w 0x7c02b8021079e 0x7400180070bca 0x69422184568017 0xac2ee80f30b62) (w 0xd41e4834109e2 0x344137827d007e 0x33400583a30026 0x17ac00784db0002))) (q (q (w 0x1c00f85bf0fba 0x5c002400d8006 0xcc01480310012 0x4c15f827d006a) (w 0x33400583a3063e 0x136c000800d032a 0x1f742f58007001e 0xf4c00e40018006)) (q (w 0x73436885e50042 0x136c003801f0002 0x5c80150006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h63 h64 h114 h123 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2441057 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1410,Z2382,Z4032⟩,⟨Z552,(R (R Z1744 u66 66) u114 114),(R u52 Z2666 52),Z4130⟩,⟨Z873,(R u71 Z2002 71),Z3301,Z873⟩,⟨(R u71 Z1153 71),Z2236,Z3656,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1485 32),Z2435,Z4051⟩,⟨(R Z627 u69 69),Z1786,Z2794,Z4158⟩,⟨Z939,(R Z2059 u72 72),Z3339,Z939⟩,⟨(R u57 Z1231 57),Z2259,Z3735,(R u57 Z1231 57)⟩⟩,⟨⟨Z440,(R Z1533 u96 96),(R u57 (R u50 Z2490 50) 57),Z4078⟩,⟨(R u7 Z703 7),(R Z1848 u116 116),(R Z2907 u116 116),(R u7 Z703 7)⟩,⟨(R Z1003 u116 116),Z2161,Z3446,(R Z1003 u116 116)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2297 u61 61),Z3840,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z493,(R (R u32 Z1613 32) u64 64),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4109⟩,⟨Z769,(R u70 Z1935 70),(R u125 (R u121 Z3136 121) 125),Z769⟩,⟨(R u70 Z1093 70),(R (R Z2220 u105 105) u123 123),Z3575,(R u70 Z1093 70)⟩,⟨(R u32 Z1380 32),Z2348,Z3879,(R u32 Z1380 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1417,Z2387,Z4037⟩,⟨Z570,Z1754,(R Z2749 u113 113),Z4138⟩,⟨(R (R Z896 u66 66) u114 114),Z2013,(R (R Z3313 u96 96) u127 127),(R (R Z896 u66 66) u114 114)⟩,⟨(R u32 Z1172 32),Z2240,Z3696,(R u32 Z1172 32)⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1492 32),(R Z2459 u64 64),Z4057⟩,⟨(R u70 Z661 70),(R Z1798 u67 67),Z2838,Z4163⟩,⟨Z951,(R u57 Z2072 57),Z3376,Z951⟩,⟨Z1269,Z2263,Z3759,Z1269⟩⟩,⟨⟨Z451,(R u32 Z1537 32),(R u57 Z2499 57),Z4082⟩,⟨(R u71 Z721 71),Z1852,(R Z2911 u116 116),(R u71 Z721 71)⟩,⟨Z1022,(R (R Z2167 u105 105) u122 122),Z3545,Z1022⟩,⟨(R Z1346 u59 59),Z2329,Z3859,(R Z1346 u59 59)⟩⟩,⟨⟨Z506,(R u65 Z1673 65),(R u52 (R u50 Z2649 50) 52),Z4113⟩,⟨(R (R Z789 u72 72) u96 96),(R u70 Z1950 70),(R u125 (R u121 Z3149 121) 125),(R (R Z789 u72 72) u96 96)⟩,⟨(R u70 Z1100 70),Z2224,Z3591,(R u70 Z1100 70)⟩,⟨(R u32 Z1387 32),Z2358,Z4017,(R u32 Z1387 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1428,Z2412,Z4042⟩,⟨Z578,(R Z1769 u3 3),(R u50 Z2758 50),Z4144⟩,⟨Z925,Z2028,Z3319,Z925⟩,⟨Z1202,Z2250,Z3713,Z1202⟩⟩,⟨⟨(R u65 Z405 65),Z1500,Z2467,Z4063⟩,⟨(R u70 Z673 70),Z1821,(R Z2858 u127 127),(R (R Z4167 u63 63) u127 127)⟩,⟨Z982,(R u57 Z2081 57),Z3385,Z982⟩,⟨(R Z1293 u58 58),Z2267,Z3778,(R Z1293 u58 58)⟩⟩,⟨⟨Z460,Z1546,(R u50 Z2551 50),Z4088⟩,⟨(R u71 Z729 71),(R Z1900 u69 69),Z3052,(R u71 Z729 71)⟩,⟨(R Z1054 u69 69),(R Z2191 u59 59),Z3563,(R Z1054 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2334,Z3864,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z516,(R u50 Z1701 50),(R u52 Z2654 52),Z4118⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1967 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1118 7),Z2228,Z3614,(R u7 Z1118 7)⟩,⟨Z1391,Z2362,Z4022,Z1391⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1453 u61 61),Z2421,Z4046⟩,⟨Z599,Z1778,Z2781,Z4154⟩,⟨Z931,Z2045,Z3327,Z931⟩,⟨(R u57 Z1223 57),Z2255,Z3719,(R u57 Z1223 57)⟩⟩,⟨⟨Z431,Z1525,Z2483,Z4071⟩,⟨(R u70 Z679 70),Z1830,Z2894,(R u70 Z679 70)⟩,⟨(R Z999 u116 116),(R Z2138 u58 58),Z3432,(R Z999 u116 116)⟩,⟨Z1307,Z2274,Z3830,Z1307⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1584 u96 96) u127 127),Z2594,Z4104⟩,⟨Z746,(R u6 Z1920 6),(R (R (R Z3100 u116 116) u122 122) u123 123),Z746⟩,⟨(R u6 Z1074 6),Z2203,Z3569,(R u6 Z1074 6)⟩,⟨(R u32 Z1376 32),Z2342,Z3874,(R u32 Z1376 32)⟩⟩,⟨⟨(R Z526 u67 67),Z1721,(R u52 (R u50 Z2660 50) 52),Z4123⟩,⟨Z856,(R u71 Z1993 71),(R (R Z3184 u58 58) u64 64),Z856⟩,⟨(R u71 Z1142 71),Z2232,Z3620,(R u71 Z1142 71)⟩,⟨Z1403,Z2369,Z4027,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1411,Z2383,Z4033⟩,⟨Z553,Z1746,Z2707,(R (R Z4131 u63 63) u127 127)⟩,⟨Z876,(R u71 Z2003 71),Z3302,Z876⟩,⟨(R u71 Z1155 71),Z2237,Z3677,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1486,Z2437,Z4052⟩,⟨(R Z631 u69 69),Z1789,(R Z2804 u114 114),Z4159⟩,⟨Z942,(R Z2061 u72 72),Z3341,Z942⟩,⟨(R u57 Z1232 57),Z2260,Z3746,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z442 u2 2),Z1534,(R u57 (R u50 Z2493 50) 57),Z4079⟩,⟨(R u71 Z714 71),(R Z1849 u116 116),(R Z2908 u116 116),(R u71 Z714 71)⟩,⟨Z1004,(R (R Z2164 u105 105) u122 122),Z3500,Z1004⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2302 u61 61),Z3841,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z501,(R u1 Z1653 1),(R (R Z2645 u116 116) u123 123),Z4110⟩,⟨Z772,(R u70 Z1938 70),(R u125 (R u121 Z3137 121) 125),Z772⟩,⟨(R u70 Z1095 70),(R Z2221 u123 123),Z3578,(R u70 Z1095 70)⟩,⟨(R u32 Z1381 32),Z2354,Z3881,(R u32 Z1381 32)⟩⟩⟩,⟨⟨⟨Z161,Z1421,Z2393,Z4038⟩,⟨Z574,Z1757,Z2753,(R (R Z4139 u63 63) u127 127)⟩,⟨Z898,Z2016,(R (R Z3314 u96 96) u127 127),Z898⟩,⟨(R u32 Z1181 32),Z2241,Z3707,(R u32 Z1181 32)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1493 32),(R Z2460 u64 64),Z4060⟩,⟨(R u70 Z664 70),Z1799,Z2839,(R (R Z4164 u63 63) u127 127)⟩,⟨Z978,(R u57 Z2074 57),Z3378,Z978⟩,⟨Z1275,Z2264,Z3760,Z1275⟩⟩,⟨⟨Z454,(R u32 Z1539 32),(R u57 Z2505 57),Z4084⟩,⟨(R u71 Z723 71),Z1860,(R u57 Z2927 57),(R u71 Z723 71)⟩,⟨(R Z1027 u5 5),(R (R Z2168 u105 105) u122 122),Z3546,(R Z1027 u5 5)⟩,⟨Z1353,Z2330,Z3860,Z1353⟩⟩,⟨⟨Z507,(R u65 Z1679 65),(R u52 (R u50 Z2650 50) 52),Z4114⟩,⟨(R (R Z791 u72 72) u96 96),(R u70 Z1951 70),(R u125 (R u121 Z3150 121) 125),(R (R Z791 u72 72) u96 96)⟩,⟨(R u70 Z1102 70),Z2225,Z3593,(R u70 Z1102 70)⟩,⟨(R u32 Z1388 32),Z2359,Z4018,(R u32 Z1388 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1440,Z2413,Z4043⟩,⟨Z579,Z1774,Z2761,Z4145⟩,⟨Z926,(R Z2034 u8 8),Z3320,Z926⟩,⟨(R (R Z1210 u72 72) u96 96),Z2251,Z3715,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1512,Z2469,Z4065⟩,⟨(R u70 Z674 70),Z1826,Z2859,(R u70 Z674 70)⟩,⟨Z985,(R u57 Z2083 57),Z3388,Z985⟩,⟨(R Z1294 u58 58),Z2268,Z3801,(R Z1294 u58 58)⟩⟩,⟨⟨Z463,Z1572,(R u52 (R u50 Z2553 50) 52),(R (R Z4089 u63 63) u127 127)⟩,⟨(R u71 Z730 71),(R Z1901 u69 69),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u71 Z730 71)⟩,⟨(R Z1056 u69 69),(R Z2193 u59 59),Z3564,(R Z1056 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2335,Z3866,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z519,(R u50 Z1707 50),(R u52 Z2657 52),Z4120⟩,⟨Z845,(R u7 Z1971 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z845⟩,⟨(R u7 Z1124 7),Z2229,Z3615,(R u7 Z1124 7)⟩,⟨(R u32 Z1392 32),Z2366,Z4023,(R u32 Z1392 32)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1475 u89 89),(R Z2432 u127 127),(R (R Z4047 u63 63) u127 127)⟩,⟨(R Z602 u5 5),Z1780,Z2782,Z4155⟩,⟨Z933,Z2049,Z3331,Z933⟩,⟨(R u57 Z1225 57),Z2256,Z3722,(R u57 Z1225 57)⟩⟩,⟨⟨Z433,Z1526,Z2485,Z4074⟩,⟨(R u7 Z694 7),Z1834,Z2895,(R u7 Z694 7)⟩,⟨(R Z1000 u116 116),(R Z2140 u58 58),Z3434,(R Z1000 u116 116)⟩,⟨Z1312,Z2276,Z3833,Z1312⟩⟩,⟨⟨Z474,(R (R u32 Z1609 32) u64 64),Z2639,Z4105⟩,⟨(R u32 Z749 32),(R u6 Z1921 6),(R (R Z3101 u122 122) u123 123),(R u32 Z749 32)⟩,⟨(R u6 Z1077 6),Z2214,Z3570,(R u6 Z1077 6)⟩,⟨Z1377,Z2343,Z3875,Z1377⟩⟩,⟨⟨Z527,Z1724,(R u52 (R u50 Z2661 50) 52),Z4124⟩,⟨(R u50 Z860 50),(R u71 Z1994 71),(R u125 Z3187 125),(R u50 Z860 50)⟩,⟨(R u71 Z1144 71),Z2233,Z3629,(R u71 Z1144 71)⟩,⟨Z1404,Z2371,Z4029,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1415,Z2384,Z4034⟩,⟨Z557,Z1748,Z2710,Z4132⟩,⟨Z882,(R u71 Z2004 71),Z3304,Z882⟩,⟨(R u71 Z1156 71),Z2238,Z3682,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1487,(R Z2456 u64 64),Z4053⟩,⟨(R u6 Z638 6),(R Z1794 u67 67),Z2806,Z4160⟩,⟨(R Z945 u67 67),(R u57 Z2067 57),Z3372,(R Z945 u67 67)⟩,⟨(R u57 Z1234 57),Z2261,Z3756,(R u57 Z1234 57)⟩⟩,⟨⟨(R Z443 u2 2),(R u32 Z1535 32),(R u57 (R u50 Z2496 50) 57),Z4080⟩,⟨(R u71 Z717 71),(R Z1850 u116 116),Z2909,(R u71 Z717 71)⟩,⟨Z1013,(R Z2165 u105 105),Z3505,Z1013⟩,⟨(R Z1344 u59 59),(R u125 Z2305 125),Z3854,(R Z1344 u59 59)⟩⟩,⟨⟨Z503,Z1661,(R (R Z2646 u113 113) u123 123),Z4111⟩,⟨Z778,(R u70 Z1944 70),(R u125 (R u121 Z3138 121) 125),Z778⟩,⟨(R u70 Z1097 70),(R (R Z2222 u105 105) u123 123),Z3579,(R u70 Z1097 70)⟩,⟨(R u32 Z1382 32),Z2356,Z4015,(R u32 Z1382 32)⟩⟩⟩,⟨⟨⟨Z187,(R Z1423 u96 96),Z2409,Z4039⟩,⟨Z575,Z1760,(R u50 Z2754 50),Z4141⟩,⟨Z907,Z2019,Z3317,Z907⟩,⟨(R Z1186 u8 8),Z2242,Z3708,(R Z1186 u8 8)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1494 32),(R Z2461 u64 64),Z4061⟩,⟨(R u70 Z667 70),(R u52 Z1805 52),Z2845,Z4165⟩,⟨Z979,(R u57 Z2076 57),Z3382,Z979⟩,⟨(R Z1291 u58 58),Z2265,Z3762,(R Z1291 u58 58)⟩⟩,⟨⟨Z457,(R u32 Z1540 32),(R u52 (R u50 Z2545 50) 52),Z4085⟩,⟨(R u71 Z726 71),Z1866,(R u57 Z2928 57),(R u71 Z726 71)⟩,⟨Z1031,Z2170,Z3547,Z1031⟩,⟨Z1354,Z2331,Z3861,Z1354⟩⟩,⟨⟨Z510,(R (R Z1687 u105 105) u113 113),(R u52 (R u50 Z2651 50) 52),Z4115⟩,⟨(R u65 Z821 65),Z1952,(R (R u125 Z3155 125) u127 127),(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),Z2226,Z3596,(R u70 Z1103 70)⟩,⟨Z1389,Z2360,Z4020,Z1389⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1450 u61 61),Z2415,Z4044⟩,⟨Z590,Z1775,(R u50 Z2764 50),(R (R Z4146 u63 63) u127 127)⟩,⟨Z928,Z2042,Z3321,Z928⟩,⟨(R (R Z1213 u72 72) u96 96),Z2252,Z3716,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z421,Z1513,Z2473,Z4066⟩,⟨(R u70 Z676 70),Z1827,Z2887,(R u70 Z676 70)⟩,⟨Z988,Z2117,Z3417,Z988⟩,⟨(R Z1295 u58 58),Z2269,Z3806,(R Z1295 u58 58)⟩⟩,⟨⟨Z466,(R (R Z1582 u96 96) u127 127),(R u52 (R u50 Z2557 50) 52),Z4102⟩,⟨(R u71 Z732 71),(R Z1902 u69 69),Z3097,(R u71 Z732 71)⟩,⟨(R u6 Z1067 6),(R Z2194 u59 59),Z3566,(R u6 Z1067 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2340,Z3868,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z521 u67 67),(R u50 Z1710 50),(R u52 (R u50 Z2658 50) 52),Z4121⟩,⟨Z847,Z1979,(R (R (R Z3181 u58 58) u61 61) u64 64),Z847⟩,⟨(R u7 Z1127 7),Z2230,Z3616,(R u7 Z1127 7)⟩,⟨(R u32 Z1393 32),Z2367,Z4024,(R u32 Z1393 32)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1481,(R Z2433 u127 127),Z4048⟩,⟨Z610,Z1783,Z2783,Z4156⟩,⟨Z935,Z2051,Z3333,Z935⟩,⟨(R u57 Z1226 57),Z2257,Z3724,(R u57 Z1226 57)⟩⟩,⟨⟨Z434,(R Z1528 u96 96),Z2486,Z4075⟩,⟨(R u7 Z697 7),Z1838,Z2901,(R u7 Z697 7)⟩,⟨(R Z1001 u116 116),(R Z2141 u58 58),Z3437,(R Z1001 u116 116)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2289,Z3835,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z478,(R (R u32 Z1610 32) u64 64),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4107⟩,⟨(R u32 Z755 32),(R u6 Z1924 6),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u32 Z755 32)⟩,⟨(R u70 Z1086 70),(R (R Z2217 u105 105) u123 123),Z3572,(R u70 Z1086 70)⟩,⟨Z1378,Z2345,Z3876,Z1378⟩⟩,⟨⟨Z550,Z1730,(R u52 (R u50 Z2662 50) 52),Z4126⟩,⟨(R u50 Z863 50),(R u71 Z1997 71),(R u125 Z3193 125),(R u50 Z863 50)⟩,⟨(R u71 Z1146 71),Z2234,Z3651,(R u71 Z1146 71)⟩,⟨Z1405,Z2372,Z4030,Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1416,Z2386,Z4036⟩,⟨Z560,Z1751,(R Z2721 u61 61),Z4135⟩,⟨(R (R Z894 u66 66) u114 114),Z2011,Z3307,(R (R Z894 u66 66) u114 114)⟩,⟨Z1163,Z2239,Z3691,Z1163⟩⟩,⟨⟨(R u1 Z373 1),Z1488,(R Z2458 u64 64),Z4055⟩,⟨(R u6 Z650 6),(R Z1795 u67 67),Z2833,(R (R Z4161 u63 63) u127 127)⟩,⟨(R Z947 u67 67),(R u57 Z2070 57),Z3373,(R Z947 u67 67)⟩,⟨(R u57 Z1235 57),Z2262,Z3758,(R u57 Z1235 57)⟩⟩,⟨⟨Z450,(R u32 Z1536 32),(R u57 (R u50 Z2497 50) 57),Z4081⟩,⟨(R u71 Z720 71),(R Z1851 u116 116),(R Z2910 u116 116),(R u71 Z720 71)⟩,⟨Z1019,(R (R Z2166 u105 105) u122 122),Z3524,Z1019⟩,⟨(R Z1345 u59 59),(R Z2324 u105 105),Z3858,(R Z1345 u59 59)⟩⟩,⟨⟨Z504,(R u65 Z1670 65),(R u52 (R u50 Z2648 50) 52),(R (R Z4112 u63 63) u127 127)⟩,⟨(R (R Z786 u72 72) u96 96),(R u70 Z1949 70),(R u125 (R u121 Z3148 121) 125),(R (R Z786 u72 72) u96 96)⟩,⟨(R u70 Z1099 70),Z2223,Z3589,(R u70 Z1099 70)⟩,⟨(R u32 Z1386 32),Z2357,Z4016,(R u32 Z1386 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1426 u96 96),Z2410,Z4040⟩,⟨Z577,Z1763,Z2755,Z4142⟩,⟨(R Z921 u3 3),Z2025,Z3318,(R Z921 u3 3)⟩,⟨Z1196,Z2243,Z3710,Z1196⟩⟩,⟨⟨(R u65 Z399 65),Z1499,Z2464,(R (R Z4062 u63 63) u127 127)⟩,⟨(R u70 Z670 70),(R u52 Z1818 52),(R Z2856 u127 127),(R (R Z4166 u63 63) u127 127)⟩,⟨Z980,(R u57 Z2078 57),Z3384,Z980⟩,⟨(R Z1292 u58 58),Z2266,Z3763,(R Z1292 u58 58)⟩⟩,⟨⟨Z459,Z1545,(R u50 Z2547 50),Z4086⟩,⟨(R u71 Z727 71),Z1883,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z727 71)⟩,⟨Z1035,Z2185,Z3550,Z1035⟩,⟨(R (R Z1370 u89 89) u123 123),Z2332,Z3863,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z513,Z1693,(R u52 Z2653 52),Z4117⟩,⟨(R u65 Z830 65),(R u7 Z1965 7),Z3158,(R u65 Z830 65)⟩,⟨Z1105,Z2227,Z3613,Z1105⟩,⟨Z1390,Z2361,Z4021,Z1390⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1451 u61 61),Z2419,Z4045⟩,⟨Z596,Z1777,(R u50 Z2771 50),Z4153⟩,⟨Z929,Z2043,Z3323,Z929⟩,⟨(R u57 Z1220 57),Z2254,Z3718,(R u57 Z1220 57)⟩⟩,⟨⟨Z424,Z1514,Z2482,Z4069⟩,⟨(R u70 Z677 70),Z1829,Z2893,(R u70 Z677 70)⟩,⟨Z994,Z2135,Z3420,Z994⟩,⟨Z1306,Z2271,Z3823,Z1306⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1583 u96 96) u127 127),(R (R u50 Z2566 50) u58 58),Z4103⟩,⟨Z735,(R Z1904 u69 69),(R (R (R Z3099 u116 116) u122 122) u123 123),Z735⟩,⟨(R u6 Z1069 6),(R Z2195 u59 59),Z3568,(R u6 Z1069 6)⟩,⟨Z1375,Z2341,Z3873,Z1375⟩⟩,⟨⟨(R Z522 u67 67),Z1720,(R u52 (R u50 Z2659 50) 52),(R (R Z4122 u63 63) u127 127)⟩,⟨(R u50 Z854 50),(R u71 Z1991 71),(R (R Z3182 u61 61) u64 64),(R u50 Z854 50)⟩,⟨(R u71 Z1139 71),Z2231,Z3619,(R u71 Z1139 71)⟩,⟨(R u32 Z1394 32),Z2368,Z4026,(R u32 Z1394 32)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u32 Z1482 32),(R Z2434 u127 127),Z4049⟩,⟨Z619,Z1784,Z2793,(R (R Z4157 u63 63) u127 127)⟩,⟨Z937,Z2054,Z3337,Z937⟩,⟨(R u57 Z1229 57),Z2258,Z3733,(R u57 Z1229 57)⟩⟩,⟨⟨Z437,(R Z1531 u96 96),Z2487,(R (R Z4076 u63 63) u127 127)⟩,⟨(R u7 Z700 7),(R Z1846 u116 116),(R Z2906 u116 116),(R u7 Z700 7)⟩,⟨(R Z1002 u116 116),(R Z2143 u58 58),Z3439,(R Z1002 u116 116)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2294,Z3837,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z484,(R (R u32 Z1612 32) u64 64),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4108⟩,⟨(R u32 Z758 32),Z1926,(R (R Z3103 u116 116) u123 123),(R u32 Z758 32)⟩,⟨(R u70 Z1091 70),(R (R Z2219 u105 105) u123 123),Z3574,(R u70 Z1091 70)⟩,⟨Z1379,Z2346,Z3878,Z1379⟩⟩,⟨⟨Z551,(R (R Z1742 u66 66) u114 114),(R u52 (R u50 Z2663 50) 52),Z4129⟩,⟨Z872,(R u71 Z2000 71),(R Z3210 u122 122),Z872⟩,⟨(R u71 Z1152 71),Z2235,Z3654,(R u71 Z1152 71)⟩,⟨Z1409,Z2374,(R (R Z4031 u63 63) u127 127),Z1409⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
