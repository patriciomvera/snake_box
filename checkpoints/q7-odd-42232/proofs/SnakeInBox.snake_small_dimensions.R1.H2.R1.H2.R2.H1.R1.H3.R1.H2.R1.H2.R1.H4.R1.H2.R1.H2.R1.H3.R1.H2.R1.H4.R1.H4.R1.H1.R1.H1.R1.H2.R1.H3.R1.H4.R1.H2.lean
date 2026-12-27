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
private def s2474192 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422641224) (lf 286739) (lf 286739)) (lf 4228259887) (lf 122610110881991) (lf 3408153)) (node (lf 927837191354318982) (lf 3825639465) (lf 53332555817037) (lf 3424613)) (node (lf 18143619768341) (lf 97322144410151951708749891) (lf 15973802182) (lf 1015813)) (node (lf 1335331) (lf 14832771277) (lf 1153054011731607728) (lf 98966247473176))) (node (node (node (lf 303109) (lf 131955757547606) (lf 303109) (lf 303109)) (lf 132503030833321) (lf 66526426882121) (lf 3506485)) (node (lf 10403094675) (lf 136901614280873) (lf 53332690034775) (lf 3408249)) (node (lf 50031738724379) (lf 954875284410613892) (lf 925769) (lf 14228185172)) (node (lf 774711505958748292) (lf 1712209) (lf 1711436585126035516) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 136354877866086) (lf 110512261243017) (lf 110512261243017)) (lf 11363464596172608782356) (lf 119311441764505) (lf 3547567)) (node (lf 117110136283283) (lf 33539064504349) (lf 1843297) (lf 1089543)) (node (lf 12684861589) (lf 127008023044291) (lf 13355938164705535475754) (lf 1106044)) (node (lf 26940786663461) (lf 5704933395) (lf 3162371) (lf 123157382692916))) (node (node (lf 1679533) (lf 101717107859607) (lf 136903761928345) (lf 3359063)) (node (lf 84023517438318590189256710) (lf 4228309023) (lf 843875) (lf 14227767301)) (node (lf 14966579351) (lf 972891882211819716) (lf 61030076833871) (lf 14362484822)) (node (lf 10994520702001000833058) (lf 119311307415701) (lf 3244301) (lf 12214829110)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 122060287959190) (lf 3162395)) (node (lf 401425) (lf 66524279119897) (lf 68725718605853) (lf 3391851)) (node (lf 84628054252196339615170568) (lf 42336097181763) (lf 130857387475110) (lf 10201653272)) (node (lf 11208532131) (lf 15906611405) (lf 2039929) (lf 116558433779736))) (node (node (node (lf 1351813) (lf 15435874394) (lf 1351813) (lf 1351813)) (lf 3959857203) (lf 66526963769429) (lf 3424567)) (node (lf 46730922074131) (lf 1116994424494424216) (lf 53332690001951) (lf 3539321)) (node (lf 10404368998033204142098) (lf 56630687899719) (lf 598057) (lf 1106010)) (node (lf 56628540203047) (lf 101553901283135817486237712) (lf 2105535) (lf 123156577386536))) (node (node (node (lf 237585) (lf 1015914) (lf 237585) (lf 237585)) (lf 103366442524820) (lf 136903762043081) (lf 3408201)) (node (lf 117110136348821) (lf 4094074925) (lf 12986944728738600452128) (lf 10200743941)) (node (lf 2214846491) (lf 8486466157489704943750) (lf 7584194667) (lf 11275477032)) (node (lf 92919941079177) (lf 6107586627) (lf 3227907) (lf 136351522422836))) (node (node (lf 647185) (lf 101167352037526) (lf 9150593986187708924056) (lf 3539287)) (node (lf 118207768879251) (lf 12819292319) (lf 7181492323) (lf 737285)) (node (lf 2214846489) (lf 972891882211803272) (lf 132507192058031) (lf 15033573472)) (node (lf 7315234859) (lf 120960776315028) (lf 3211535) (lf 737338)))) (node (node (node (node (lf 1597575) (lf 14227947604) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 1777753) (lf 3408169)) (node (lf 1450129) (lf 66524279021593) (lf 68725987057693) (lf 3506545)) (node (lf 119307280507017) (lf 46734412161093) (lf 843817) (lf 12080701492)) (node (lf 3557072931) (lf 5302214727) (lf 17181909176) (lf 126454038577176))) (node (node (node (lf 319495) (lf 1015898) (lf 319495) (lf 319495)) (lf 3691405347) (lf 66526426865689) (lf 3391803)) (node (lf 46731190542357) (lf 11584834534455803985946) (lf 123710025162959) (lf 3391869)) (node (lf 4093878293) (lf 113812943986883) (lf 61030211084363) (lf 15436144742)) (node (lf 127005338443943) (lf 132505178579145) (lf 1958111) (lf 136350717116456))) (node (node (lf 1286289) (lf 1499191) (lf 136904298930389) (lf 3260753)) (node (lf 7822230220957885309060) (lf 8389107741) (lf 141302345490641) (lf 12080021509)) (node (lf 4228112411) (lf 40136939708425) (lf 68726792478765) (lf 12215001142)) (node (lf 828755251310133384) (lf 48933972369429) (lf 3449251) (lf 116560447045686))) (node (node (lf 1433745) (lf 3825655861) (lf 52232909840411) (lf 3277151)) (node (lf 100615985488019) (lf 1441185969377509408) (lf 7315677253) (lf 15435874309)) (node (lf 6509830173) (lf 58829979639883) (lf 16040911023) (lf 1187946)) (node (lf 7315365933) (lf 1761367) (lf 3178773) (lf 16107044922)))) (node (node (node (node (lf 873787397950718084) (lf 14362034262) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703085) (lf 48934106603545) (lf 3244337)) (node (lf 3422724115) (lf 101717107875993) (lf 123709890928797) (lf 3506547)) (node (lf 7969822186296669536392) (lf 112713432342723) (lf 8121016393) (lf 1105978)) (node (lf 95119098552483) (lf 14966989007) (lf 208915598770268) (lf 10201563160))) (node (node (node (lf 1368199) (lf 136354475212896) (lf 1368199) (lf 1368199)) (lf 1482805) (lf 66526426767385) (lf 3375425)) (node (lf 83418980732527781374738436) (lf 4094124085) (lf 15101321375) (lf 3506557)) (node (lf 12684861595) (lf 127007486189767) (lf 61030076801099) (lf 16107233392)) (node (lf 127005875364007) (lf 8855446076609906966672) (lf 17249018097) (lf 109963242962996))) (node (node (lf 1417349) (lf 11437260579666835947558) (lf 136903762026649) (lf 3424597)) (node (lf 47832447000599) (lf 4228341815) (lf 9445746397716005191840) (lf 475141)) (node (lf 10805829783) (lf 5436416009) (lf 1957999) (lf 13422960712)) (node (lf 58826892337187) (lf 12544182333624451366932) (lf 3178761) (lf 126456051843126))) (node (node (lf 1695879) (lf 3825655833) (lf 12765561280206010400794) (lf 3440993)) (node (lf 6715326495144419672198) (lf 5033730115) (lf 1603340847549022244) (lf 16107044869)) (node (lf 725166411895472272) (lf 6241755205) (lf 132507191877809) (lf 16644186232)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3211543) (lf 117661166649416))))) (node (node (node (node (node (lf 548883) (lf 131954818023496) (lf 548883) (lf 548883)) (lf 11879702695) (lf 119311441649815) (lf 3424537)) (node (lf 1187857) (lf 3825639449) (lf 68725987057755) (lf 3457381)) (node (lf 31338296188951) (lf 13356277955) (lf 15973802150) (lf 1089660)) (node (lf 2617548835) (lf 15906513101) (lf 1153054011597390000) (lf 100065759117336))) (node (node (node (lf 565253) (lf 136353804124246) (lf 565253) (lf 565253)) (lf 797232803100295312) (lf 48934106505241) (lf 3522869)) (node (lf 84672462880915) (lf 136901614280857) (lf 53332690034767) (lf 3424633)) (node (lf 50031738740763) (lf 1630279) (lf 925737) (lf 14362001415)) (node (lf 1368103) (lf 62128917192783) (lf 1711436585126035516) (lf 116559507521576))) (node (node (node (lf 6198790635083801870468) (lf 15436054630) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11363446580124630417428) (lf 123709622509769) (lf 3457347)) (node (lf 99516339658901) (lf 68723570860085) (lf 53332690018337) (lf 1187845)) (node (lf 14832345237) (lf 127008023109831) (lf 13355938164705535279146) (lf 10200743953)) (node (lf 2751782949) (lf 6107619411) (lf 3187075) (lf 126455917625396))) (node (node (lf 918828892453732484) (lf 105015642742935) (lf 8265118743802991411352) (lf 3408215)) (node (lf 84023517546408279781031942) (lf 34638576148527) (lf 876643) (lf 14228168788)) (node (lf 14966841503) (lf 936859236700815496) (lf 61030076833839) (lf 737297)) (node (lf 1417261) (lf 121510330671253) (lf 3260685) (lf 13422362682)))) (node (node (node (node (lf 1597573) (lf 14227816532) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 118761685827734) (lf 3277083)) (node (lf 663569) (lf 3825541145) (lf 68725987057749) (lf 3457387)) (node (lf 84628054252200188107210760) (lf 46734143692867) (lf 925799) (lf 11274616839)) (node (lf 93469629776035) (lf 5436465227) (lf 206716306915384) (lf 117657945423896))) (node (node (node (lf 1613957) (lf 868442) (lf 1613957) (lf 1613957)) (lf 3557187619) (lf 53332287332377) (lf 3506487)) (node (lf 46731190509587) (lf 33539064487963) (lf 52232909938767) (lf 3187075)) (node (lf 1946378261) (lf 56630687883331) (lf 8121098313) (lf 15033171975)) (node (lf 100616656707747) (lf 114912858317001) (lf 17248936159) (lf 126455112319016))) (node (node (node (lf 368657) (lf 136355548954736) (lf 368657) (lf 368657)) (lf 101167217803412) (lf 119311441666201) (lf 3162443)) (node (lf 6641530511650192507012) (lf 4094074909) (lf 12986944728738332016672) (lf 10201636888)) (node (lf 2214846487) (lf 1646665) (lf 68727060930667) (lf 12080021521)) (node (lf 101716705222823) (lf 6107586579) (lf 3260675) (lf 12080611380))) (node (node (lf 647199) (lf 855785096552431766) (lf 52233044189267) (lf 3359067)) (node (lf 100615985504407) (lf 105015575691422) (lf 7181459523) (lf 1089626)) (node (lf 53328528793625) (lf 1663051) (lf 16175194319) (lf 15435874321)) (node (lf 3288703013) (lf 118761551593620) (lf 3244303) (lf 15033172026)))) (node (node (node (node (lf 1335443) (lf 131955623329876) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 53332287348821) (lf 3162411)) (node (lf 1712273) (lf 101717107974313) (lf 68725718556749) (lf 3359091)) (node (lf 6789122479188201341064) (lf 5167980613) (lf 8121098343) (lf 12214255623)) (node (lf 29140078370853) (lf 6375989323) (lf 140754200232120) (lf 10201415704))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 3691405331) (lf 66526963769417) (lf 3440955)) (node (lf 46732801155093) (lf 11584825526706189451290) (lf 15101321431) (lf 3416479)) (node (lf 6241624093) (lf 118210990497987) (lf 61030211084331) (lf 868359)) (node (lf 127005875314855) (lf 132506252353741) (lf 1958079) (lf 11275305000))) (node (node (lf 1417361) (lf 31339772796951) (lf 123709622493337) (lf 3342673)) (node (lf 1237015) (lf 68723570810909) (lf 141302345474265) (lf 12080685108)) (node (lf 6375858207) (lf 48933703852103) (lf 8389533805) (lf 475153)) (node (lf 828759099802173576) (lf 51133264076821) (lf 3514795) (lf 117659958689846))) (node (node (lf 1695889) (lf 31339772813337) (lf 12765570287955625001034) (lf 3318163)) (node (lf 118208171532435) (lf 1441184869865881632) (lf 892997) (lf 15436128358)) (node (lf 6509830169) (lf 58829979607107) (lf 1974385) (lf 16107044881)) (node (lf 11879686315) (lf 52232641372183) (lf 3195157) (lf 16643981370)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 53332287348809) (lf 3375413)) (node (lf 5570207763) (lf 136901614297257) (lf 123160135041180) (lf 3539315)) (node (lf 7969822190145161576584) (lf 117111478853827) (lf 8121016361) (lf 13422362631)) (node (lf 99517145063587) (lf 14966972615) (lf 208915598770236) (lf 98967321215016))) (node (node (node (lf 1630343) (lf 15033401440) (lf 1630343) (lf 1630343)) (lf 33538661834773) (lf 123709622509781) (lf 3408193)) (node (lf 99516071190675) (lf 4094124077) (lf 14967038159) (lf 3539325)) (node (lf 10805813397) (lf 127008023060679) (lf 61030076801067) (lf 16643981319)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 17249018081) (lf 116560312827956))) (node (node (lf 1679493) (lf 11437260579666835947542) (lf 136904298930377) (lf 3473749)) (node (lf 47832446984211) (lf 4228341807) (lf 9445746397716005126304) (lf 1089594)) (node (lf 12819112095) (lf 99135164195684672269221896) (lf 62129856929895) (lf 14227767313)) (node (lf 58827831877675) (lf 12544200348022960848916) (lf 3211529) (lf 12214681654))) (node (node (lf 1433759) (lf 8120639543) (lf 12765570287405265141786) (lf 3490145)) (node (lf 7895918115861830975622) (lf 5570601027) (lf 1892455) (lf 16107217008)) (node (lf 1008894837821505680) (lf 7315497029) (lf 1153054011731837136) (lf 1015825)) (node (lf 12684992677) (lf 12617969311018801217558) (lf 3227927) (lf 13422510152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136352864600136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 122609976533143) (lf 3490073)) (node (lf 139273) (lf 8120639541) (lf 53332555816989) (lf 3506533)) (node (lf 48932092846103) (lf 111063963566275) (lf 15503769766) (lf 1187847)) (node (lf 6644097059) (lf 14832738501) (lf 679987) (lf 10201022488))) (node (node (node (lf 1122437) (lf 14362312790) (lf 1122437) (lf 1122437)) (lf 1080961229026328720) (lf 66526426882073) (lf 3359031)) (node (lf 1220629) (lf 136901614182553) (lf 53332690034719) (lf 3449251)) (node (lf 50031738707987) (lf 47833655337027) (lf 991305) (lf 14362402902)) (node (lf 56628540153895) (lf 62128917192781) (lf 2105583) (lf 117659019165736))) (node (node (node (lf 7379382255801213173892) (lf 16107044970) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11363464596172608667668) (lf 136904298930391) (lf 3162439)) (node (lf 117108525703317) (lf 68723570860077) (lf 12986944728738600517712) (lf 1089553)) (node (lf 14832607389) (lf 7896134315035445444742) (lf 13355929156955920744490) (lf 10201735192)) (node (lf 3288670247) (lf 5839151171) (lf 3195139) (lf 12080463924))) (node (node (lf 253969) (lf 104465954168998) (lf 9150593986187843240088) (lf 3424599)) (node (lf 87421443301523) (lf 34638576148511) (lf 811075) (lf 14362001413)) (node (lf 8191210140627843104918) (lf 972888033719779464) (lf 16175194343) (lf 1187930)) (node (lf 3288703019) (lf 120960776315076) (lf 3326221) (lf 14227767354)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 999917878962077846) (lf 3522845)) (node (lf 1187977) (lf 8120639529) (lf 53332555767837) (lf 3285391)) (node (lf 84628054252200188107194376) (lf 46734412128323) (lf 991335) (lf 11275395112)) (node (lf 1351717) (lf 5436465223) (lf 141303956054201) (lf 10201284632))) (node (node (node (lf 73735) (lf 16107044954) (lf 73735) (lf 73735)) (lf 3557187603) (lf 66526426865737) (lf 3522871)) (node (lf 46732801122323) (lf 11584834534455804051498) (lf 52232909938719) (lf 3219847)) (node (lf 2214830101) (lf 56630687948871) (lf 8121098281) (lf 15033491552)) (node (lf 127004935774371) (lf 132505178595529) (lf 17248936127) (lf 11275157544))) (node (node (node (lf 630801) (lf 16107143280) (lf 630801) (lf 630801)) (lf 103366241058964) (lf 136903762043033) (lf 3457357)) (node (lf 7822122132367603810436) (lf 8389107765) (lf 12986944727638820388896) (lf 11274616837)) (node (lf 4228128799) (lf 44535120453701) (lf 8389501035) (lf 12080783412)) (node (lf 828759099802173604) (lf 1744981) (lf 3326211) (lf 12214288438))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 52233044189259) (lf 3391835)) (node (lf 118208171548823) (lf 1441185969646010416) (lf 7181459491) (lf 15033171973)) (node (lf 6509830175) (lf 50033081294923) (lf 16175194287) (lf 15436226662)) (node (lf 7315267629) (lf 120960574849172) (lf 3260687) (lf 15435874362)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 7583703087) (lf 48934106603593) (lf 3309867)) (node (lf 1543675923) (lf 101717107974297) (lf 68725718556701) (lf 3391859)) (node (lf 7969714099905612644488) (lf 5704851525) (lf 7584145481) (lf 12214919222)) (node (lf 3557105701) (lf 7449862223) (lf 16711876792) (lf 131951596797976))) (node (node (node (lf 1122439) (lf 15033253984) (lf 1122439) (lf 1122439)) (lf 3959840803) (lf 53332287234073) (lf 3522875)) (node (lf 46732801187861) (lf 11584834533905444192282) (lf 123710025162911) (lf 3441021)) (node (lf 85837127663781805736280084) (lf 127007083520195) (lf 59930565173323) (lf 1106026)) (node (lf 127005338427555) (lf 132506252353737) (lf 1827007) (lf 100067638165556))) (node (node (lf 1679505) (lf 34638307581975) (lf 136903762026697) (lf 3375445)) (node (lf 47830433718291) (lf 12684984476) (lf 9445746397716005191888) (lf 12214255621)) (node (lf 86441664369572614550798358) (lf 5973286983) (lf 8389501005) (lf 1187898)) (node (lf 828759099802157192) (lf 12544200349672429731908) (lf 3547567) (lf 12214550582))) (node (node (lf 1302663) (lf 66524279136309) (lf 12765570287955625000986) (lf 3375457)) (node (lf 118209782145171) (lf 1597507) (lf 892965) (lf 868357)) (node (lf 88521357631641) (lf 12175328513094859710530) (lf 7584211025) (lf 16107315312)) (node (lf 12684992683) (lf 12617996333166656897094) (lf 3227925) (lf 1015866)))) (node (node (node (node (lf 73733) (lf 126458199326806) (lf 73733) (lf 73733)) (lf 91882494582086001678942224) (lf 66526963769431) (lf 3391797)) (node (lf 1812127763) (lf 136901614297241) (lf 121510263619740) (lf 3252619)) (node (lf 7969822190145161560200) (lf 117111747322053) (lf 6912811049) (lf 13422878792)) (node (lf 99517413499043) (lf 16040714439) (lf 208915598639164) (lf 100066832859176))) (node (node (node (lf 40134926082057) (lf 15435907174) (lf 40134926082057) (lf 40134926082057)) (lf 29140480991253) (lf 119311441764553) (lf 3440961)) (node (lf 117108257235091) (lf 4094124061) (lf 14967038111) (lf 3383707)) (node (lf 12684894365) (lf 118211393151171) (lf 61030076604459) (lf 16644104312)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 17248952545) (lf 117659824472116))) (node (node (lf 1417373) (lf 11437233557518980268054) (lf 123709622395033) (lf 3490133)) (node (lf 47832447049751) (lf 4228341791) (lf 9445746397715736690848) (lf 13422362629)) (node (lf 14966595743) (lf 110514274869385) (lf 62129856929871) (lf 14228267092)) (node (lf 58827831894059) (lf 12544200349672429617172) (lf 3178765) (lf 131953610063926))) (node (node (lf 1695903) (lf 31339772715033) (lf 1810525) (lf 3514795)) (node (lf 7896026205551422750854) (lf 5033746499) (lf 56631493189671) (lf 16643981317)) (node (lf 1008894837821472912) (lf 100344827939109294114947140) (lf 1153054011731837104) (lf 1187964)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 3326231) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 13422788680) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 122060287959238) (lf 3522841)) (node (lf 270353) (lf 31339638497305) (lf 68725718605909) (lf 3359083)) (node (lf 84628054252200188107210772) (lf 1613893) (lf 130857387475110) (lf 10200743943)) (node (lf 6644129827) (lf 15906480325) (lf 203416228479026) (lf 109961363914776))) (node (node (node (lf 1220741) (lf 15033172058) (lf 1220741) (lf 1220741)) (lf 3691421747) (lf 53332287332425) (lf 3408183)) (node (lf 29138736029715) (lf 833265998702641304) (lf 53332690001999) (lf 3506553)) (node (lf 10404224882845128286226) (lf 47834058006599) (lf 991273) (lf 737287)) (node (lf 56628540137507) (lf 62128917192777) (lf 2105567) (lf 11275026472))) (node (node (node (lf 7379454313395251101828) (lf 16643981418) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103366442524836) (lf 123709622509721) (lf 3342663)) (node (lf 117110136316053) (lf 68723570860061) (lf 12986944728738600517664) (lf 1187973)) (node (lf 1302559) (lf 8486430125394151096454) (lf 1941613) (lf 11274616849)) (node (lf 89462576903014139050622984) (lf 5839151123) (lf 3219847) (lf 131953475846196))) (node (node (lf 385041) (lf 104465954168982) (lf 9150562459341049888920) (lf 3490135)) (node (lf 100615582834835) (lf 12819292335) (lf 811043) (lf 14362386518)) (node (lf 1318945) (lf 972891882211819656) (lf 132507192058063) (lf 15033171985)) (node (lf 3020251173) (lf 990910679573102740) (lf 3162383) (lf 14362001466)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 122060220711062) (lf 3408159)) (node (lf 1319057) (lf 8120639513) (lf 68725987057741) (lf 3482023)) (node (lf 101715094462613) (lf 5704818755) (lf 843849) (lf 12080021511)) (node (lf 29139809902627) (lf 6376005711) (lf 17181909208) (lf 123155503644696))) (node (node (node (lf 188423) (lf 16643981402) (lf 188423) (lf 188423)) (lf 3959873587) (lf 48933972287513) (lf 3359035)) (node (lf 29139004497941) (lf 11584834534455804051482) (lf 12913153249393488019486) (lf 3375485)) (node (lf 6241394717) (lf 98531217785703672605851654) (lf 7583899689) (lf 15435874311)) (node (lf 100617059377319) (lf 132506252353743) (lf 17248805055) (lf 131952670539816))) (node (node (node (lf 9887797121271134814212) (lf 16644014200) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 846777897163456660) (lf 123709622493385) (lf 3178833)) (node (lf 7822230220957683957892) (lf 8389107757) (lf 123710025179345) (lf 11275378728)) (node (lf 2080595991) (lf 48933166964805) (lf 68726792478797) (lf 12214255633)) (node (lf 792726454291169416) (lf 51133264076883) (lf 3416479) (lf 109963377180726))) (node (node (lf 1302673) (lf 1515577) (lf 52233044189211) (lf 3440987)) (node (lf 118209782161559) (lf 1441185969646010400) (lf 811045) (lf 15033475168)) (node (lf 2214830105) (lf 58829979623499) (lf 16040911055) (lf 868369)) (node (lf 4094009381) (lf 990910679573102740) (lf 3293455) (lf 868410)))) (node (node (node (node (lf 1597603) (lf 14228095060) (lf 1597603) (lf 1597603)) (lf 3288703017) (lf 66526426882133) (lf 3178801)) (node (lf 1812111379) (lf 136901614297269) (lf 123709890928845) (lf 3424627)) (node (lf 7969822190145161576596) (lf 5704884293) (lf 7584145449) (lf 475143)) (node (lf 3557138469) (lf 14027448519) (lf 140754200232120) (lf 136349643374616))) (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 66526963769369) (lf 3350935)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 15101321423) (lf 3473789)) (node (lf 10537361557) (lf 118211393167559) (lf 59930565173291) (lf 16107044871)) (node (lf 127005875298467) (lf 8265082710607389065360) (lf 140753462083774) (lf 12080070708))) (node (node (lf 1286277) (lf 93694038668630720082395158) (lf 119311307448473) (lf 3391829)) (node (lf 47830836387863) (lf 1564735) (lf 8302034753247350751392) (lf 12214902838)) (node (lf 10805829787) (lf 5973352521) (lf 15906472108) (lf 13422362641)) (node (lf 1400875) (lf 12544200349672429731860) (lf 3383707) (lf 123157516910646))) (node (node (lf 1433735) (lf 3825655849) (lf 12765570287955624935450) (lf 3408225)) (node (lf 118209782210711) (lf 4765294659) (lf 565285) (lf 1089642)) (node (lf 123705863954585) (lf 5436448837) (lf 13577312605488510795824) (lf 16643981329)) (node (lf 11879686309) (lf 103366625961301253300994070) (lf 3277077) (lf 116561655005256)))) (node (node (node (node (lf 172037) (lf 14362165334) (lf 172037) (lf 172037)) (lf 132503030849705) (lf 53332287348761) (lf 3424565)) (node (lf 10134659219) (lf 101716973658265) (lf 1826911) (lf 3375481)) (node (lf 1269787) (lf 918844288368394372) (lf 991345) (lf 14227767303)) (node (lf 99517413531813) (lf 16040845519) (lf 1711436585126035516) (lf 11274764328))) (node (node (node (lf 79791760605864921497911300) (lf 131956831289446) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11363464596172608782372) (lf 136903762043093) (lf 3522881)) (node (lf 99516339626131) (lf 8389107771) (lf 1008928926440472734) (lf 1105925)) (node (lf 14832378013) (lf 127007486173379) (lf 13355938164705535475786) (lf 1015815)) (node (lf 1384489) (lf 5704933443) (lf 141303956250849) (lf 12080332852))) (node (node (lf 1679517) (lf 11437260579666835849238) (lf 136904298930329) (lf 3539285)) (node (lf 84022336846697872777953286) (lf 4228309039) (lf 9445746396616225063072) (lf 13422862408)) (node (lf 12819095703) (lf 119311039013063) (lf 62129856929839) (lf 14362001425)) (node (lf 58827831861283) (lf 121510599237781) (lf 3195149) (lf 136351656640566))) (node (node (lf 1695919) (lf 66524279136281) (lf 53332555817045) (lf 3539297)) (node (lf 1253401) (lf 6644392003) (lf 131407143297191) (lf 16644087928)) (node (lf 1008894837687255184) (lf 14027432133) (lf 1085498367919390896) (lf 92369177608216)) (node (lf 3288719403) (lf 12617996332616565440534) (lf 3375385) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205441184131071 0x10a420b881a90a3 0x202420e880c90a7 0x20fa428c85110a6) (w 0x212a429c50d0a3e 0x214e42988410a16 0x215613d82850f69 0x215e20e84210ff9)) (q (w 0x215c40d84330ff1 0x2166146879c90af 0x20da42dc0c707d5 0x6cc282485d8a3e) (w 0x3bc205485f8676 0x218e0d6850490c3 0x1664432c5d10d69 0x21a62f4806c90cf))) (q (q (w 0x1b42e286ad0bd1 0x69c0d4886b800a 0x21be18a87fc90db 0x166a438c33b080d) (w 0x21d62a98873859a 0x177243bc6bd0c49 0x21e602785c10d56 0x1704002487b800a)) (q (w 0x13c2e385de90fb 0x21e22f4c5e90bbf 0x195243cc005032e 0x142c419487f8bae) (w 0x18741204881906e 0x21bc40648838b9e 0x21fe43f866090df 0x96a442c1a504b1)))) (q (q (q (w 0x14843fe488781b2 0x222e35986a09113 0x20ca446c50b106d 0x834040488f8ab6) (w 0x1a1e35e8686841b 0x153429f48918d5e 0x15242a0489389c6 0xe74106489589c6)) (q (w 0x7fe0ff81e0841b 0x121cec43f0811 0x171e2e385c509ca 0x225e2dd845f0b25) (w 0x226611482c3047d 0x163a44dc33b0a09 0x227e222889d8b7e 0x1872450c29704d1))) (q (q (w 0x15942c0488b9116 0x229621e840a9147 0xfd2453c3bd07b1 0xcb61e184ab065a) (w 0x90a454c33b1149 0x18ba455c021003e 0x11442c7462f8bae 0x22be241859c915b)) (q (w 0x195a458c2a10b29 0x19f431048b38d66 0x196a45bc65d116b 0xf6432dc6830d1e) (w 0x22e62e9865c8d07 0x162a45dc29304d1 0x22f632b85cf0d42 0x188a45fc50d0de1))))) (q (q (q (q (w 0x1a7c2c546238baa 0x1022460c6250bae 0x1b32461c43b0966 0x11242c748c58a4e) (w 0x163a464c5b9118f 0x7c45348cb887e 0x6cc13448a78046 0x233e14b8594919b)) (q (w 0x1652468c29b1199 0x1ac42ce48d3887e 0x235e24188d58b9e 0x1a8446cc6b30d61) (w 0x237624583dc91b7 0x161c30d86bd0d25 0x238615f859c91bf 0xf62471c29704cd))) (q (q (w 0xa5c2c848e58776 0x8c00f88e491cf 0x99c14988c491d3 0x23ae22a8594918b) (w 0x18f2476c4110b1d 0x1822477c6a30d4a 0x174435146098d56 0x23ce21a86dc91e3)) (q (w 0x23d6452833b117d 0x18e631286bd0c71 0x1b7247bc31d07c9 0x10c421c86e111ea) (w 0x12cc19d840c91eb 0x10ac21786ed0dba 0x19f430248f98dc2 0x23ca47ec6a711f7)))) (q (q (q (w 0x230c20586ed0676 0x23ce20888f90822 0x1872453c8a70dd1 0x23fe31d88f98d66) (w 0x19742ce85d30d71 0x240e2e886789203 0xf741d38659099a 0x241e1378590920b)) (q (w 0x1802484c2090101 0x74086824511f2 0x22ea485c021003e 0x6cc45f490d8366) (w 0xa2436686d11176 0xcec28042918522 0x243e2dd858e917f 0x109420f86fd0dda))) (q (q (w 0x6cc28149118822 0x245647486e09227 0x23a248bc8650cb1 0x187a480c48b1202) (w 0x1044458486590ca 0x246e432859c9233 0x1b44166891d848a 0x120c28886cd1162)) (q (w 0x1bc437687010dd2 0x8400f88f30b76 0x1b94082841101a6 0x10442ca410591da) (w 0x247e14d859491e7 0x1bf437280d311e9 0x1662082c911020a 0x120c37448f58aa6)))))) (q (q (q (q (q (w 0x1b82488c49f098e 0x19e4488839d11ba 0x180c2e785d10cae 0x1c040b9810d0c02) (w 0x7c00e85bb0dda 0x1b9408280d30046 0x248618183469223 0x195c1ee848b0e01)) (q (w 0x5cc08686010b9e 0x248e011801f003a 0x1bb2488c9110b1d 0x10fc37084451246) (w 0x244637281051222 0x19da491c26f0b29 0x2412492c6570d66 0x16e438086f90916))) (q (q (w 0x112436e8023003e 0x1114376843f0dc2 0x244408189071246 0x1c02081c6e5020a) (w 0x1b444858905859a 0x5cc36a88cf1217 0x1c0415f86d89223 0x18f413382d705de)) (q (w 0x7c08686030ba2 0x24442c68173003a 0x16ec376458d8daa 0x11d22c6c58d1223) (w 0x242a493c3c30942 0x2414122490b91ce 0x19742e986211253 0x1b8447386d111d2)))) (q (q (q (w 0x242c0b986ed08a2 0x16342c78021003e 0x36436a80d3020a 0x143c36e458d8206) (w 0xafc48086e108aa 0x1bc448887010db2 0x228414586cd0366 0xe9c265490b9246)) (q (w 0x242c14186d09247 0x24ae16182ae9217 0x9bc082890b0b21 0x40c06c86d50b1a) (w 0x229c370410381a6 0x7c46e458d9186 0x163437648a78046 0x195c302810d02e6))) (q (q (w 0x1a8435385cf0ba6 0x34c00f801d0b16 0x1bf414786e5020a 0xebc37c458d8206) (w 0x166c23e854b09b6 0x1c0437a82bf0b3a 0x1b6404084b70b52 0x1b0c35f82e905ce)) (q (w 0x231449486d08d7f 0x59c0b986ed0d7e 0x18743588605021a 0x1a8435385cf0ba6) (w 0x8400f801d0b16 0x40c37e810501a6 0xa442c680d90daa 0x1bf42c680d90daa))))) (q (q (q (q (w 0x1652081c0d30206 0xa461518105889a 0x163637281030d92 0x1b24302c2a30b29) (w 0x131235fc4110206 0x192433b835b07e6 0x122c1d386570b9e 0x118437086dd11d2)) (q (w 0x1c0437c859508b2 0x7444b85b90dda 0x40c36482a30046 0x164435f858d0047) (w 0xd6e08186c90546 0x19921f9c6bd0cc1 0xb34457458d8d4a 0x8400f891c8c93))) (q (q (w 0x40c08286c88ccb 0xb3424586648d7f 0x95448282ec8ccb 0x16e437c821b038e) (w 0x184431d8021003a 0x89c121861d0b9e 0xa7415286d50d9a 0x40c3648021003e)) (q (w 0x71e2ca835b0da2 0x116437086650e01 0x1b4408186c9038e 0x71e37e891106b6) (w 0x40c364844d0b1d 0x104422c891484ab 0x18842e9865d0b1e 0xa7436a82270486)))) (q (q (q (w 0x1b942c88021003e 0x1b241ad86d104aa 0x71e37e81c70206 0x104422680230dc9) (w 0x1bf408186c90b2a 0x8e36881c704de 0x1bb438082cd1201 0x104422c845f0dc2)) (q (w 0x1b2435f86e50b2a 0x1bf4011826f0206 0x1bf40e38907038e 0x71e15185908047) (w 0x197427c85d30d09 0xd6e0d1850284ab 0x140a2e9c8b30d41 0xc8c28446118aca))) (q (q (w 0x199625084c68c3b 0x9a2342c5670a01 0x9ec2c546bf8356 0x225e20b88e88dab) (w 0x1402462c2850b15 0xce428048dd8aca 0x15ac1d685809203 0x143c28887a0920b)) (q (w 0x1ffc29487aa920f 0x1eba488c9071217 0x1f3248ac8030a52 0x1b7a48ec2270452) (w 0x14a43ac49298a52 0x24c2ab8582925b 0x1db2497c05300aa 0x142c40e49318aca))))))) (q (q (q (q (q (q (w 0x24d62b485809267 0x245429085230f41 0x24de1c28320922b 0x24e6224845b1035) (w 0x24e43fe84450ff1 0x14142b481ba9277 0x24f600b83410a02 0x15a42b380f70101)) (q (w 0xd0449e8501081e 0xe261c48556927b 0x2012342c3430d09 0x15cc29088530676) (w 0x25060d981d2927f 0x21ea325c6ab0c95 0x484092837306de 0x76c0ef847508e6))) (q (q (w 0x251629087589287 0x16724a3c0b30481 0x22e41eb4949859a 0x147c3ba494b8d72) (w 0x253e2a68598929b 0x21f24a8c32907e9 0x14943ac487d8b86 0xf5a4aac44312a7)) (q (w 0x25661dd89578166 0x162a433c8670d45 0x1774027495b8512 0x25760d9826c8bbb) (w 0xbba4afc50d0ed9 0x2cc47249618572 0x1d743b0874511cb 0x115422484610e9a)))) (q (q (q (w 0x7543bc87590542 0x234286850f09ee 0x195c0c684110122 0x2596113825a92c7) (w 0x7ae0f781eb05e5 0x14c2b285570afd 0x7be049809100aa 0xbca2f4c5e900d9)) (q (w 0x1ab42e2496782e6 0x5bc05781068b8b 0xfec1a8810892d3 0x25ae0f7877486a3) (w 0x258c3b6896d8a3e 0x1d74472876092df 0x14843ac84550892 0x1d72472c6570822))) (q (q (w 0x112421f8759062a 0x25a418985dc92e3 0x17042ff87590b86 0x1d7400285d708aa) (w 0xbec1dd83c70c4a 0x1d8406c858704ba 0x7bc3ba88e512e2 0x1d140c88197044e)) (q (w 0xa8415287510e9a 0x7540d181b304de 0x1db44b78779039e 0x244046808312c6) (w 0x138c20887050d86 0x20e34a818d0ee2 0x166a17dc22f0b0d 0xbec3aa43138a9a))))) (q (q (q (q (w 0x1db22e0c77109c6 0xeec2e045c392d6 0x1154224875d0ec2 0xa5c3a885290eb2) (w 0xf64052824a8b83 0x1af42ff46c38776 0x115449646258c4a 0x1b0e20886c30eba)) (q (w 0x1b0c3b084491259 0x195c0c684f70b82 0x1d240ca874d0d2a 0x112c4a945c18106) (w 0x170429387788caf 0x96a041c0830e92 0x1b0e06c85c185b2 0x162a382c3c510f9))) (q (q (w 0x149c3a481d504de 0x1a840c68091011a 0x239620880830b9e 0x24b6048808d03a9) (w 0x1d524b1c22f04b5 0x68c113825905b2 0x1d2414d81cf0ea2 0x634048808d032a)) (q (w 0x70c12c496984de 0x1d443aa82d9045e 0x1d3415082970e92 0x173c313826f12d2) (w 0x20e47287790106 0x14c02882d5048d 0x1d240ca874d031a 0x16820e1c18d125a)))) (q (q (q (w 0x20c0e148e5922e 0xc5434184f88107 0x11443ac875d0776 0x18fa0e1c41108b6) (w 0x15343be45d58baa 0x5cc491463f8ee2 0x248e28f87788d07 0x1d82496c94d0ef1)) (q (w 0xf720e1c4450386 0x254c3bc465b8cb6 0x25ae0db850492d3 0x170a4b7c1b70a11) (w 0x196a4b9c51f0a1a 0x25c43ae84f90916 0x70c3b48411087e 0x25c61dd83d68cb7))) (q (q (w 0x1d6429085b90ee9 0x25c44bac75d08aa 0x166435a85d10cb2 0x25de32d87610822) (w 0x1da44bb848b12e9 0x1dc427180830386 0x25de150859092eb 0x1d643a4845501a2)) (q (w 0x160c3ba85210a46 0x155c4b9877912ea 0x1b1c07f863f0efa 0x24402a805300a2) (w 0x25c2029c0a50126 0x1d64245831504aa 0x196c23087690ec2 0x1d82068c4110386)))))) (q (q (q (q (q (w 0x174432c89710cae 0x104424585990d6a 0x1da422e89528387 0x34606887790386) (w 0x1d7422c845712d1 0x1df4271854d01a2 0x1dc405280530e8a 0x23443a840538106)) (q (w 0x19841fc80d301b2 0x148428785c281a3 0x122c3be41c38eb2 0x3442eb865512e2) (w 0x142c3a4876d0776 0x1d1422d87690a46 0x70c22a875d08c2 0xfcc30d40d18822))) (q (q (w 0x89c12183f904ab 0xa843a8874d01b2 0x9bc28887490536 0x16e40f785910eda) (w 0x20c20880d10eea 0x1d741dd84610e8a 0x2502041c1c308aa 0x346048808d0536)) (q (w 0x1da404184a10ec9 0x1312041c1c308b6 0xeec1ea41c38942 0x170e18a83d483df) (w 0xfe212ac2550481 0xfcc34f463f81b2 0x196e18a87588caf 0x131a363c173098d)))) (q (q (q (w 0x175e33085d70cea 0x198606c817307f2 0x1a8a468c2b70b39 0x5cc2c584c71206) (w 0x14424e4903851e 0x1acc34a495380aa 0x19f431549758cc6 0xa3c2c549798cce)) (q (w 0x3bc08d497b8862 0x22f645e83d692fb 0x1312314c6a50c51 0x2606213897f874e) (w 0x16524c1c42b0d8d 0x11241b349858892 0x24c04689878676 0x262e289876c9313))) (q (q (w 0x126a4c6c50b0ed9 0x263e02880550966 0x8fa481c4371205 0x15424d4991844e) (w 0x65411f499380a2 0x265e46c8676932b 0xb344ccc4c70b3a 0x267629387489337)) (q (w 0x267e35d8623047d 0x219a4d0c59d032a 0x1ac42cc48678aa6 0xfcc33a45cf8b9e) (w 0x24be048892e9347 0x16724d2c94d0b4e 0x187c4ca49a78586 0xf0c31f45d18ba2))))) (q (q (q (q (w 0x163c22884be9353 0x1de44a9807300de 0x254e2d3898f134a 0x24b24c7c29d0b29) (w 0x1502496c5bb0b7a 0x152c2cc49a59122 0x19ee33e867a9357 0x24c2295c52b0ee9)) (q (w 0x196a498c5810a32 0x14ac3ac465b88ba 0x1d6404980911262 0x134e4c984d3089e) (w 0x25322f5c5eb00d9 0x134c24e49ad8aca 0x1272269c05100aa 0x154269877908a2))) (q (q (w 0x902269c99300a2 0xf5232ec65d116a 0xc8c1fa45d38ba6 0x264e0d68502916b) (w 0x147c4d7c5bd0ee9 0x14402a849b09ba 0x254c04984d3011e 0x126c26e85bb0ef2)) (q (w 0x134c047805100aa 0x25fa028c9530126 0x257c3bc44d38836 0x25fe18a83dc92bf) (w 0x96a316c6410c59 0x21c24d8c6b50c52 0x14443a449b3887a 0x252413889b0936b)))) (q (q (q (w 0x1a9430149b1844e 0x26de29187488c07 0x26da340c6a50d01 0x1a9432c49b981a2) (w 0x166448b83d48cb3 0x26f62a983151377 0x8fa4dfc10112e1 0x15943ba49c18452)) (q (w 0x9c01583ec9387 0x161c4ba83f4938b 0x20bc22a87fa938f 0x179e35585e69393) (w 0xdc41b781dd0bd1 0xbec4ba863e9397 0x1384271883c85f7 0x273628787f892eb))) (q (q (w 0x170a4e7c43f07d1 0x274621385c3877a 0x274e013802b07d5 0x16024eac5b90b1d) (w 0x203a4ebc21f0ada 0x24224ecc7f70a1e 0xd3426249098072 0x1a542c3434f869e)) (q (w 0x8bc16c82588d2b 0xeda4eec27713b7 0xafc3f743838706 0x91c0a080cc93bf) (w 0x104c0f749e18496 0x36421183fa93c7 0x279e0db826c93cb 0x19124f4c1b304c9)))))))) (q (q (q (q (q (q (q (w 0x143440746458d56 0x27b61e1880a93d7 0x42a4f7c50b1025 0xccc20548fd91fa) (w 0x14140d1825c93e3 0x27d6230859493e7 0x1ac635986b10b35 0x16624fbc0d90f11)) (q (w 0x118408d49f98906 0x11842cb49fb8082 0x17162e2800493fb 0x202a4ffc8d90cc5) (w 0x152c2cd4a018906 0x2bc16982409407 0x179e2f3806c85a7 0x1a82502c3c31011))) (q (q (w 0x14943fb46b18d62 0x1a263598688940f 0x187a504c51f1025 0x10408e461f8d4a) (w 0x1044351858a9417 0x1ac42c546a38d4a 0x1a2a506c54b0d63 0x1484409468b8d1e)) (q (w 0x28461398886941f 0x1422509c04106cd 0xa0c1774a158686 0xa40d04a1782e6) (w 0xc7e015831e8343 0x6f2190c02b0641 0x23c0bd41bd8072 0x896048822482f7)))) (q (q (q (w 0x6ea07ec03701f9 0xdc07d41bb8072 0x3e601b80f881f7 0x7fa106c03b0419) (w 0xd402241e583ca 0x5fe047817e808b 0x5f2021c0350085 0x23c0bc417d811e)) (q (w 0x7fe048822282f3 0x332067c027019d 0x9c06540cd804e 0x88e04983b88197) (w 0x11a1dbc093076d 0xec1a34047806a 0xd1601d8344868f 0x24da1a4c03b0691))) (q (q (w 0xec49043b98056 0xe0e04983829243 0xfa05bc01f016d 0x22c1d4403f803a) (w 0xcbe019832e8753 0x38a06fc02f01bd 0x7c05c40e3805e 0x876044821c8173)) (q (w 0x2312070c02f01c1 0xa944fd48c5883a 0x27ee15289fc926f 0x24f2436c03110d9) (w 0x1724002493d8022 0x172e2e580048b93 0x13a002c5cd0009 0x178402745cd8bc6))))) (q (q (q (q (w 0x13e2f2804e8bc3 0x1b22f1c5ed00d9 0x183409a406d8bde 0x5563078154826b) (w 0xdf2180c6430601 0x1a4c2c3437d8c9a 0x17b634b85868bcb 0x161a2f7c6990b0d)) (q (w 0x1a3c18045878d36 0xdf6347837c8603 0x181a306c67d0ccd 0x190431a46078c82) (w 0x4d632081348c1f 0x179231ac6bd0cd5 0x1acc31845e58d7a 0x1906359866c8c63))) (q (q (w 0x17b2321c6b30d29 0x1aac30945ed8d4a 0x17ce35685f28c27 0x17ea2fac69d0be9) (w 0x1a742e445fb8d3a 0x193634686508b93 0x17322e5c68d0b95 0x1a342f145cd8d1a)) (q (w 0x1b6339806c8bc7 0x122fec6370bf9 0x18dc02740058c6e 0xde01b8018809f) (w 0x6203cc0790031 0xe400c4035806a 0xee01d80188073 0x6203ac0750031)))) (q (q (q (w 0x1ca400c407780ee 0x194638c80188c6f 0x62333c70d0031 0x1c2400c466b8e62) (w 0x19ce38880188cdb 0x6233ec71d0031 0x1cf400c468d8e6a 0x1a4e39680188d1f)) (q (w 0x6234ac7410031 0x1c8400c46978e2a 0x1a6e39280188d33 0x20200cc7390031) (w 0x3c040400d801a 0x460088080801f 0xfe042802d007d 0x10a022c0250089))) (q (q (w 0x940234043804a 0xd60128034808f 0x1942040c6eb0c6d 0x1b3c33346378db6) (w 0x199e379866a8ca3 0x19ca335c6cb0cd9 0x1b7c33e466d8da6 0x19f637b868c8ce7)) (q (w 0x1a4a346c6ff0d1d 0x1c0c34a468f8dde 0x1a5636b86968d27 0x1a6a34bc6e30d31) (w 0x1bec00c46998dce 0x1a6e31c82ec8033 0xb6413b81a504b2 0xa2c179469d845e)))))) (q (q (q (q (q (w 0x9dc17646a582e6 0xa044ca46ab85b2 0x7ec0d046ad8452 0x1af612582490d67) (w 0x65444c46eb8182 0x1e0414e87b48def 0xec01c85088e07 0x1bdc432859a8e13)) (q (w 0x1f2237bc2c30aa6 0x1c363e087bd083a 0x20e4411841f0f2d 0x1bae00986ea8e23) (w 0x1c5620e84370f15 0xf9238cc0f504cd 0x1e3a0a1c3eb0286 0x1c5638a881b084a))) (q (q (w 0x1e0a38ec41f098d 0x1dfa390c28b04ee 0x1c86390879d04f2 0x11a392c8eb1229) (w 0x223c41a4047811a 0x1c4638a87108e53 0x20e43cb84351009 0x1ff421b87868e2b)) (q (w 0x10cc21c878e8e5b 0x92a38ac7150e5a 0x2112396c029004e 0xc4a398c5530a9a) (w 0x156c29f4735857e 0x20d4241882a8e73 0x1d060b984c88e7b 0x1e543c885150f0d)))) (q (q (q (w 0xec01b840a911f 0x15c24d89c4932b 0x6d4284405b80b6 0x28662a687da93fb) (w 0x20721fec0d907f9 0xe8c2f44a1b8a1a 0xafc17643a3874a 0xe6c1b343a585b2)) (q (w 0x12f400843998732 0x120c4174a1d8976 0x8bc12c4a1f9072 0x1ab615c86ac9443) (w 0x288e14682850f35 0x2022512c3c307f1 0x289e406880b0942 0x28a63df84a10f79))) (q (q (w 0x2072515c5270f4d 0x149c3d24a2d89c2 0x28c6270880e945f 0xf52519c5111081) (w 0x143234a35862e 0xcc1c88005865e 0xc540568004946f 0x138401983d512e2)) (q (w 0x28da002c4e709ca 0x164251cc4e109ce 0x250c2a04a3b853a 0x20ba343c6350d0e) (w 0x11842c74a3d8a4e 0x290610d869c947f 0x202521c5270f55 0x1d94008800d001e))))) (q (q (q (q (w 0x22c04384ca8ecb 0x291e22a858e948b 0x164a524c12510f5 0x17da525c459053a) (w 0x190a526c0b90b96 0xa041764a4f89c6 0x106c3fb4a518436 0x10543fe4a538826)) (q (w 0xab2529ca53101a 0x18ce319866f1286 0x21aa337c92507a9 0x29561e583c90246) (w 0x99a52bc21b0d49 0x3bc2044a5981de 0x17a252ec44114b7 0x172252fc76b0e5e))) (q (q (w 0x10ac4ab4a618796 0xefc1e0887c92af 0xc5432c83d494c7 0x299e285882c94cb) (w 0x29a63d98527109d 0x29ae008800d0071 0xb04536c0b50481 0x5b417742c18452)) (q (w 0xeec1fc4a6f8572 0x285c47f824094e3 0x13ac2f64a738166 0x138c40f4a75877e) (w 0x29e6214858a94ef 0xefe1df830d07a9 0x102a53dc4e3108d 0x1eba53ec44b0676)))) (q (q (q (w 0x14943d04a7f8a3e 0x2a0e0778a7c9503 0x171a542c2b914e5 0xefc2e245c789ce) (w 0x5cc3c043bf8bba 0x2a2627187c4950f 0xefe2f383bf10d1 0x2a2e1e080ad07ad)) (q (w 0xfe2546c5270e75 0x21ea547c3c7013a 0x23ec0844a91831e 0x149c3bb4a938c42) (w 0x2a5e0778118952b 0x7c00e81030211 0x10fc22c878a8207 0x2a6e05283e89533))) (q (q (w 0x2a7604a83c707f1 0x2a7e35c867b098d 0x1a32550c43712b5 0x3c3284aa3801e) (w 0x54c2538868954b 0x2a9e09f811c82a7 0x131a500c48b1401 0x3c3364aa98202)) (q (w 0x2aae3a6800d0022 0x2ab615f817305dd 0xab2557c4370b15 0x7a6162859b03d2) (w 0x2912162c2291509 0x29162c586a70cf6 0x1402542c1b90a05 0x68c30e4ab18682))))))) (q (q (q (q (q (q (w 0x2ace09084748c3b 0x2aca55ac2b9142d 0x236c4d34ab3890a 0x88a55bc48b14f2) (w 0x13842f64ab9872e 0x2af622c898e9577 0x19d2528c2b914a1 0x112443846758c6a)) (q (w 0x2b0614e89f4957f 0x29c2561c3bb07e9 0xa0c1624ac581a6 0x2b1e288883e858b) (w 0xe8a564c4590b29 0x265c26243a38116 0xfd2565c483134e 0x148c39b4acd878a))) (q (q (w 0x2b464328240959f 0x189a432c865134d 0x13ac2e44ad391b2 0x2b5e1de83d495ab) (w 0x2e256cc5d50cfd 0x6945104adb82e6 0xa2c0b982f095bb 0x2b86291879a95bf)) (q (w 0x1ee2571c50b0f85 0x265c2cc4ae58a5e 0x25c45548a7095cf 0x2aa632c858d0cf6) (w 0x163432c89bf14e1 0x21c62218870937f 0x2ba629185271095 0x2bae019802f07f5)))) (q (q (q (w 0x2bb6047809309b9 0x23c049895309bd 0x12c4535495395da 0x29fc3d84aed896a) (w 0x116c2c74a7f95d2 0x251e141894695d3 0x1aea577c8b90bdd 0x18d42394af18c1e)) (q (w 0x181c3344af38d5e 0x2a4c3644af58216 0x7c00e80231156 0x8e32b858a803b) (w 0x902549c5530f5d 0x10c4059895b1116 0x2bde1de84749117 0x208a49dc5291275))) (q (q (w 0xda57cc4390846 0xd9257dc00f0022 0x8b41204afd8082 0xa6c0e84aff814e) (w 0xc941fd4b018366 0x22dc1eb4325878a 0xf1616184870482 0x21e245bc29704c9)) (q (w 0x3434748798322 0x5e2347c769001e 0x5bc1794b0382ba 0xafc5204b0585a2) (w 0x220e4418626960f 0x17b2584c41912b1 0xed41b34b0b8786 0x2cc32e83d8961b))))) (q (q (q (q (w 0x255a587c3bb0832 0x2c4e1de8b1188fe 0x92258ac62d0b0d 0x2c661518b17818e) (w 0xbba58dc15d02f5 0x21fc4ab4ad995b2 0x2c7620983bb0c7e 0x168a58fc5e50d5d)) (q (w 0x2c8616684cd132e 0x24942634b2382e6 0x104c0b98959164b 0xd9455c8368964f) (w 0x4640ac817a9573 0x95431f4b29823a 0x9561dd84190166 0x199a595c315161d))) (q (q (w 0x86c3554b2d8a16 0x2cbe29180188d57 0x174431e4b318b7e 0x2cce29186508ba3) (w 0x6259ac5110ca1 0x9454b4b2d965a 0xa942c94a97804e 0x7541018224966f)) (q (w 0x164012802903a2 0x1394273887c9673 0x464076817a9677 0x15c0138025023a) (w 0x2cfe54b8698967b 0x1b7a5a0c3b506d1 0x162c3464b438a4a 0x190c27883d4968b)))) (q (q (q (w 0x149c3284b479166 0x23645a385989693 0x162c46d8948968f 0x122c4e286969697) (w 0x2c004800708fa 0x65c164823e969b 0x2d4625084d2969f 0x10225a9c1cf0d9d)) (q (w 0x4c44b84b558896 0x4b44b841338266 0x4be09982ef025e 0x29ba099c2891115) (w 0x142c00c4a6f85ba 0x9d439686d296af 0x179434f4b5984de 0x2364468824c96b7))) (q (q (w 0x29e455b86a10da6 0x2346013802916b2 0x27925acc0b30789 0xfc0844b5d8652) (w 0x1a5c23e89c496bf 0x240038ab7134e 0x274a4e2c6ef0016 0x271434b86b50d46)) (q (w 0x2c004800711a2 0xef45ac46a38982 0x27162a686b091a3 0x2d0a55bc275156d) (w 0x2cac36f4b5988ba 0x117c22d86e70cd6 0x2c0048007088a 0x2d8627089c69657)))))) (q (q (q (q (q (w 0x162a5b1c41113a5 0x13dc1214b65882e 0x161c45c862307b2 0x195c1fd44f78bde) (w 0x2b442cd48b98b16 0x424312825c96cf 0x25fe217897e8c4b 0x163c2df88750031)) (q (w 0x1c30f86b50d26 0x2da6222800b0012 0x2400382cd0d25 0x2da41204b6b8016) (w 0x1b5c113827116d6 0x11144e986e30166 0x59c2dd84d896d3 0x127c31088fb020e))) (q (q (w 0x2cc20c82550482 0xac01383ef0dc6 0x1b9c06c822704e2 0x95616686d716d2) (w 0x2cc20c865d12b1 0xfbc1f5869687df 0xac013825508fa 0x2da4373822704e2)) (q (w 0x2c34982cd0dae 0xd4212ac0070012 0x186c31083f311f6 0x2cc1dd8b0f0482) (w 0x114422d86e30dbe 0x1a4c16682550822 0x9c40058009000e 0x2da437380d9044e)))) (q (q (q (w 0x10fc4e942558dae 0x18a444386e686a3 0xbbc34b863d06a2 0x1b5c113827114e6) (w 0xb3412a86ef02e6 0x1c004800b0d26 0x21a419383fc8c43 0xc940c185c502a6)) (q (w 0x163457f823f04ba 0x1b0400d861f0c52 0x54e06c82270d8a 0x25240c1cb4d0ddd) (w 0x1b9c36f81530d6a 0x274c1a8841108aa 0xb3412a86ef04e2 0x1c004800b0d26))) (q (q (w 0x1b5c31082e105be 0xc9635a894882a7 0x122c193c2410c3e 0x1a5a1fec2cd0166) (w 0x1bbc34983fd02a6 0x2c004800704aa 0x54e36b822704e2 0x285c12ac2d90c6d)) (q (w 0x256c35485d5059a 0x54c34684370dae 0x1a4c0058009000e 0x18860058009000e) (w 0x34c06c88c30d31 0x2400386931362 0x188437786d70016 0x2c00482548cbb))))) (q (q (q (q (w 0x19744adc6d7000e 0x222e166888a8cbb 0x10c404083bd1179 0x9c432e86e30166) (w 0x1c0a9868d0dae 0x172232ec00b0012 0x113c5a14a73861e 0x11f4015802707ce)) (q (w 0x1a34349888b0d2e 0x24138822702a6 0x1bbc32e80070016 0x8fa0a9c6d70c42) (w 0x1ad430f85ed09de 0x3f2310c2cd1292 0x46408e865d82b2 0x222e0138025000e))) (q (q (w 0x2bfe01580251681 0x147c29286fb0ce6 0x1a340058009000e 0x2c3e0058009000e) (w 0x1c069825504b5 0x89c138800b0012 0xb644b042558dae 0x59c08a496184e2)) (q (w 0x162c47782ee9683 0xa40e28b5291df 0x71610881a3004a 0x2a42536c2cb14d9) (w 0x37412d4a918326 0x376113827105c2 0x1c3468b59161d 0x54c365800b0012)))) (q (q (q (w 0x174616685d0961f 0x1b2c587845f121d 0x14343464b0f82a6 0x2d36216858a9687) (w 0x2d6631d88d91291 0x34c32881c104ad 0x45411f82ed054a 0x187c31485d5167a)) (q (w 0x1bfc35a86bb089a 0x122c4ad86a31292 0x1a4c36d86e3059a 0x2c004800700b6) (w 0x89c1388027004a 0x1bbc0a986cb0dae 0x16e587805702f6 0x199a351c9d30d2d))) (q (q (w 0x122c4a4495b8a22 0x45458d8408967b 0x9c01284411637 0x9458d4b6980ae) (w 0x16c0768057004e 0x2c6e0a986cb161e 0x1a3436d8ab70d25 0x2da43718b1b089a)) (q (w 0x24003805b01da 0x54c36586d70016 0x2d4a02dcb0f0dde 0xa417682110382) (w 0x68c35485d5004a 0xb6434f88771442 0xae435088f91382 0x269a55bc6d704e2))))))))) (q (q (q (q (q (q (q (q (w 0x79c43d4b1b8916 0xab4188830b16a7 0x4bc0f789c1030a 0x187c2f6862f0baa) (w 0x1ad435786bb0cb2 0x1b0400d848b134e 0x104c1dd82b90d8a 0x288412d80db0d26)) (q (w 0x9c40058009000e 0x1b7c36b82d9044e 0x2adc46286ff08c2 0x16c3738b0f0dde) (w 0x1a4a097c1530d96 0x4bc31388d91636 0x1bbc0058009000e 0x95408a412f961e))) (q (q (w 0x23bc34f816710ee 0x9c401380250b16 0x1b5c16c81530d96 0x2d044b041858572) (w 0x122c4d885d101a6 0x1bfc15286510d26 0x104c097888b030a 0x940058009000e)) (q (w 0x1b2c1138271004e 0x1b9c58786ef02a6 0x16e36b82d900b6 0x1c00580090d46) (w 0x28840e282ec825f 0x1a7c35488770baa 0x104422c868d0b16 0xae402d8697025e)))) (q (q (q (w 0x2c004800705b2 0x1b5c0a986cb04e2 0x4be0d8850680b7 0x2c004805b0c6d) (w 0x11644e9405b800e 0xef424383d682a7 0x716243859c830b 0xb5212ac4190c7d)) (q (w 0xa4126805900ae 0x16602d86d3004e 0x16e266838f0751 0xfea2e8cb490d19) (w 0x236431d46a392f2 0x6f2445c59b0daf 0x5e426e41bd8412 0x26c6102822491df))) (q (q (w 0x74255bc3bb07f5 0x1bcc29386cf0366 0x16401280290a1a 0x2c0258dc26f161f) (w 0x2d0602c80250052 0x2400384a10101 0xa0433640818016 0x24003800b0e5a)) (q (w 0x16e459c4b6984de 0x2dae367826f0b22 0x2db602c844d152d 0x2c6c37f8b6916d5) (w 0xf0c25083f88dff 0x2c3e587868c9637 0x2da600580070012 0x164e22885bb0b25))))) (q (q (q (q (w 0x1ae433d8081098d 0x269c31b408182e6 0x1c0c1808116d7 0xd44373800b0012) (w 0x19b42c986930dde 0x2da40a9866b0e5a 0x20600580070012 0x255a0a9c9971291)) (q (w 0x2ca21a8c3fd0b0a 0x9e02b8027004a 0x15e16b82c50db5 0x1a4c1a8c48b06a1) (w 0x41c30088b307fb 0x5cc02b826701a6 0x20437186ff0166 0x2c396866d00b2))) (q (q (w 0x2daa02bc009000e 0x122c4f186590d6a 0x1b9c36f83150d26 0x1b2c5b6802708c2) (w 0x20437184c100ae 0x1c005872d0cda 0x13d443940278012 0x196431186b5048a)) (q (w 0x19ac05983d90cbe 0x165c595845f0b0a 0x1cb433682cd062a 0x1bbc00480070016) (w 0x1bfc04086e3004e 0x19cc22d859680af 0x2c004800700ae 0x2cca02bc0270dde)))) (q (q (q (w 0x15c2df80191672 0x1bbc00480070016 0x240038693004e 0x5cc08340198016) (w 0x2c00c8b0e804f 0x21f200cc009000e 0x1b0400d822d0456 0x20607b826c80af)) (q (w 0x41e06b84ad14e1 0x2c00480071669 0x8b414d8b42845b 0x2400380590032) (w 0x12841fa422d8016 0x91227ac3290786 0x2d7a2c9c2c9032e 0x177c43e85db01aa))) (q (q (w 0x1b14360801b0bba 0xfc0b7810c81ab 0xc3c02b85d90bba 0x16141ec8317062a) (w 0x15e05986c50036 0xd8c37d85790a0d 0x147c339833b039e 0xf641dd85250d32)) (q (w 0x2c00480070052 0x1640d9802b004a 0x110c37740299166 0xcec086836502e6) (w 0x3542ed8699007e 0xc5418785df0ce6 0x29b40c88029062e 0x22cc47c80570486)))))) (q (q (q (q (q (w 0x2c004801b000e 0x2cc362802b004a 0x1bfc2c5401b8d9e 0x16400c829b0d1a) (w 0xa60058009000e 0x1a8435388fb0035 0x1b3c14d868d0052 0x1640058009000e)) (q (w 0x8b437980190dfe 0xcec22483648037 0x1bba02bc02b004a 0x148c37d83b507fa) (w 0x19cc015802506d2 0x2c0038009062a 0x1a4a06ac6ff0036 0x256406a845b0306))) (q (q (w 0xc5433980570dce 0x1bcc0058009000e 0x3fc0df82a9045a 0x35600d80190472) (w 0xeec34c80571251 0x5be0058009000e 0xaa40b780d507b1 0x6411c80ff037e)) (q (w 0x8b437980b30036 0x188c356863681ab 0x1c00d80d50cbe 0x2cba00dc00b0012) (w 0x19cc22d8369076a 0x85c35285290dde 0x1a8401486510552 0xb242c988f90c76)))) (q (q (q (w 0x2c00480070036 0x6437f802b004a 0x6e059823901fe 0x24003854d0cf9) (w 0x11544e940258016 0x1c5a086511252 0x23c45a2800b0012 0x1bfc0058009000e)) (q (w 0x21ca014c22d0de6 0x1a4c01280290d6a 0x2c004801b0d2e 0xa4c2e8401b800e) (w 0x1c00d86d3052e 0x16400c800b0012 0xa7414c85d08037 0x1c00c801b0d96))) (q (q (w 0x6602c800b0012 0x1a5a00dc8651131 0x24005801916c6 0x15c4ad4025800e) (w 0x10bc20c86730d32 0x24003829d0cd6 0x9400c80590016 0x240038b308053)) (q (w 0x2cfc365402b8016 0x24003842f082a 0x15e20880590016 0x1044014802b0b2d) (w 0xa745b640298032 0x10ac20986cb0d32 0x1640058009000e 0x19cc57f8b568057))))) (q (q (q (q (w 0x2d0414d866700ae 0xac37780290d9e 0x1640058009000e 0xa601280190822) (w 0x1a6454b82991691 0x1b2c02c8411082e 0x1a3400c80250862 0x2c00480070052)) (q (w 0x2614d8596800f 0x136a005c2290c6d 0xc3c43c401982ce 0xb342d14025862e) (w 0xae1c3831e8053 0x278202bc00700c5 0x1c3844059800e 0xee003803a80c7))) (q (q (w 0xe206ac0071329 0x1c03c4039800e 0xde003803680f3 0x1da03ac00700e9) (w 0x1c5354077800e 0x60e0038afa82df 0x2b32003c00715d9 0x8642f4421785ee)) (q (w 0x207456e87e6845b 0xaa62ad87c48487 0xb263dc85150f8d 0xbde0b8848d098d) (w 0xe1e113827104b1 0x19aa1fec22716c1 0x1d140078011001a 0xcd40db803a8af3)))) (q (q (q (w 0x1a522c9c5030a02 0x1d44007800d0022 0x168e0d885028b2f 0x17461da844f09a9) (w 0x10a2edc3c914c1 0x15a335c2a10546 0x92c123814103fa 0x9a40de82668283)) (q (w 0x7f614d8590837b 0x2672123c0c707d1 0x27c07e466d8366 0x2d9a07ec11d0236) (w 0xa640e946a5859a 0x1b06048808d0366 0xb343b4841d0d61 0x16043be85470b7a))) (q (q (w 0x24c04885650afe 0x9bc14f8aab129a 0x15fe038806f00e6 0x23c046806f01f9) (w 0x26741f882510afe 0x190c313888681fb 0x1b1622289528aff 0xbba365c48b1355)) (q (w 0xa840e946cf8dae 0x1b6e2a589ba8da7 0x1cc36fc4870ec9 0x1d52371c07100de) (w 0x195c5b246e791c2 0x92c04f80588caf 0x1bce10d82f28ddf 0x166a37dc31106f9))))))) (q (q (q (q (q (q (w 0x255426b46ff857e 0x1443b08093011e 0x26f2384c7610966 0x1db44c48759085e) (w 0x1b142df87750a16 0x1d9424383bd0efa 0x1cc3b087090ef2 0x1d143be807100de)) (q (w 0x1c26433877c8d8b 0x16ec396c97b0ef1 0x1c264d787450e12 0x1c22432c0b30489) (w 0x1bc03880730dbe 0x1b8c37346df8efa 0x1c2635088d90efa 0x1b8c3738a650d69))) (q (q (w 0x10643be845b0eb2 0x254c36283bb0e8a 0x1d14384872d0dbe 0x24c04888a28d8b) (w 0x24c04889308dbf 0x117c3bc845d0eb2 0x1d6429586c512a6 0x254c22f845d0ef2)) (q (w 0x12cc26b452b8d8a 0x24c047876100a2 0x1de4208841700a3 0x1d42047c52b0b76) (w 0x1db43a486d50d82 0x22cc289852d0d42 0x16f43ba86c503de 0x23c29585bb0ef2)))) (q (q (q (w 0x1d842238050811f 0x14432d808e80a3 0x1b043a4408f8d8a 0x262c07e87510a5a) (w 0x1de42de8775011e 0x14ac36280510b76 0x23e10a822c80a3 0x1463be86e300a1)) (q (w 0x3f6249831107a9 0x8b616884950b39 0x25a224ac5cf0cc5 0x1d744a98451089e) (w 0x89c120405180a2 0x24b402844d7859a 0x14ae230894480a3 0xd42296c1890341))) (q (q (w 0x7c417943518506 0xc0c19041ed83da 0x89c508465b86ce 0x36445487608d83) (w 0x18444a646c581a6 0x163c2d285028dc7 0x1b9e371877908aa 0xfec27186430cc5)) (q (w 0x14141dd83230ee2 0x1c263ae89890ec2 0x10ac38486e30ef1 0x1443b486e70eba) (w 0x23436946e38346 0x18443ba89b70122 0xcec1fd87608123 0x24449146d38646))))) (q (q (q (q (w 0x1dd437182270e9a 0x1d82371c1a30c22 0x1b8c0d180d91136 0x18444dc87748dc7) (w 0x1b9e30887751246 0x1b8e0d186e30ea2 0x1d6429089c30a05 0x1b7a371c1a30dc6)) (q (w 0x1de43ba86df8b72 0x1dc2384c5250a42 0x18a412e472d8a92 0x1b1443a82270d6a) (w 0x34415087511556 0x1b8c038806f00e6 0x23ac13786df0eea 0x26dc38487590efa))) (q (q (w 0x972037c6df0eea 0x2abc3b44073844e 0x1d523a4c27900a2 0x21dc12e8755845e) (w 0x9e436287490d3e 0x1c243ac86e30ea2 0x1b9a362c06f0ef2 0x1bc3bc86c50cda)) (q (w 0x20c32d836880df 0x23402a89890ec2 0x25b43bc40838126 0x2cc38487590106) (w 0xda232dc06f0eba 0x22fc19a84650642 0x24c04680550a02 0x122c2e7446580a2)))) (q (q (q (w 0x364369877d0cc6 0x1da421580d10ea2 0x26243b083bb00a2 0x1bc3ae87090eb2) (w 0x34636f87750e5a 0x1af22e7c7550ea1 0x140c0db829700a6 0x18ac2e7825c80a7)) (q (w 0x364369860d04f2 0xda406880530ea2 0x15428083350642 0x10ac3718093011a) (w 0x196c3a680510ed2 0x1d644c487610776 0x146037875d0e12 0x1642029c2970d79))) (q (q (w 0x1d34068c2a10b4a 0x6ea2d2c0510cb6 0xd8c190801700a6 0x23403880550a0a) (w 0x13fc04840538126 0x196c3a685a500a6 0x1bc0288083014a 0x1192028c7090eb2)) (q (w 0x1c243ac80ff135a 0x146028877900de 0x14e009818900b1 0x257a02ac0511319) (w 0x16e4497405180a2 0x14602a877500a2 0xbbc17982010439 0x1be16c896280ab)))))) (q (q (q (q (q (w 0x1de2038c1ab04c9 0x107458d408392e6 0x24636b86aa811b 0x1d14049c2a50b21) (w 0x26dc232c08300a2 0x11944da45a58eea 0x20c2d286df0eda 0x144295874488cb)) (q (w 0xa942ca452b8106 0x14ac02887450b4b 0x20c23285b90eea 0x11942dc8775136e) (w 0xb0c2cd40518106 0x31c14f824a8107 0x14ae15f86aa88cb 0x173e05982730481))) (q (q (w 0x1ae232dc2c316cd 0x6f2336c6b51552 0x6f602c86ef0026 0x1b16077829504d1) (w 0xb34369c2711321 0x1b8e24589e28dbf 0x5ba373c6070cbd 0x144484416f801e)) (q (w 0x4400780628ddf 0x2404031c051001a 0x1cb64de87ce8e13 0x3c00680110ccd) (w 0xe5c1b4466780a2 0x15a42d1474586ca 0xbfe17f8a388e93 0x41a3a6c2fd146d)))) (q (q (q (w 0x1bc452f41078832 0x1d5611488d08ea3 0xf123acc419137d 0x8401243c58452) (w 0xf161de83c4804b 0x1eaa002c3bb0009 0x28042cc475d8a46 0x5be028816e8ec3)) (q (w 0x5ba3b4c0f70811 0x57c106420b8416 0xd9c1bf83208edb 0x34349432186ca) (w 0x1dc6028800f0022 0x221a3bac50b1099 0x116c1b047799106 0x219e15c87f48efb))) (q (q (w 0x46243cc63f0f31 0x5ec0be813b0082 0x2cc141802682fb 0x220e0d78264804f) (w 0x10ac0b98b2512ad 0x228e07684089137 0x234628585210ffd 0x20fc47cc50f1005)) (q (w 0x203424388269213 0x142c3d749239402 0x1d7441f49298a22 0xaa43e1475d9252) (w 0x340c142a98f8e 0x142c401418380a2 0xb6455649298a1e 0x1e043db892d84f2))))) (q (q (q (q (w 0x154c3f8492f8f6a 0x25162a987c69263 0x1fb24a6c1950f3d 0x16624a9c7f10a16) (w 0x25661dd8955963e 0x256e270848b0aa6 0x70a2e0c2710b81 0x8bc3da41c38826)) (q (w 0x14843dc495f8f6e 0x25a6222840692c7 0x1d24b6c1ad03a1 0x5dc26e40e581ca) (w 0x1ad432c81ee92e7 0x3ce07980749313 0x1f0a4c5c5250f71 0x147c3e3498d8a1a))) (q (q (w 0x23642a986fe9323 0x26464c887c8932b 0x16624cec337080d 0x5407d49ad890e) (w 0x26d607a826c935f 0x17e24dbc5230f4d 0x144c41445f38be6 0x17e6291879e8a27)) (q (w 0x15a4dcc41b12a1 0x26ee02884970932 0x9a4282876d0a05 0x44552476d80a2) (w 0x112c07c49bf80a2 0x10a4e1c407081e 0x1441b1836108c2 0x278636b86fe93a7)))) (q (q (q (w 0x5160fd814505a9 0x20ca508c5bf118d 0x1a3251bc7d7034a 0x12f425d800f143a) (w 0x12ec006468d80a2 0x1a36028868d097a 0x287602880111545 0xfaa51cc13d162d)) (q (w 0xa644be4a5f8882 0x298619c850692fb 0x2d6c5b24a658ace 0x14402b4a6b8776) (w 0x836028820c80af 0x10a022c0510089 0x14449e404380a2 0x460288010927b))) (q (q (w 0x3a006c0510019 0x144003400f80a2 0x5060288140800f 0x290a028c0510cd5) (w 0xca44e3466b8a1a 0x29b628f88209487 0x138c189854d1349 0x2a5e1b785e894e3)) (q (w 0x237a551c5230f49 0x2b7a46fc6ad09c2 0x6e41324aa58436 0x70a557c2e71553) (w 0x19be23f83150cde 0x1352566c45513a9 0x1e0a26fc4df1606 0x50256ec28f04f6)))))))) (q (q (q (q (q (q (q (w 0x115448f41418526 0x2bee21f840695db 0x60a23cc48708f1 0xfa257fc56f0ae2) (w 0xd12581c4531376 0x6e43844397872e 0x23644fc4b0f8a06 0x2cae350854d164b)) (q (w 0x164066805d0341 0x220e149888280b3 0x74c0e881f70449 0x2ab446b863a844b) (w 0x120c4cc48d7857e 0x38e04a80e2965f 0x2cc6207834300c5 0x44006800f0d31))) (q (q (w 0x3c2b78a148d33 0x3401d4a15836e 0x27a2599c3410686 0x13fc2074b358526) (w 0x7fa27fc4bd01ee 0x2ce62c0857b03f2 0x2cfe2b385690305 0x14225a0c36b0609)) (q (w 0xb341774b438682 0x2061748080968b 0x2d26218842d0f0d 0x26d457f8b43006d) (w 0x2bfa4dac08104da 0xd0401d4b4381ee 0xba4075826a96b7 0x29862b78a6096bf)))) (q (q (q (w 0x2d8617480f104d9 0xb9c2d98b330a11 0x2d7a284c081136a 0x6bc13545b38532) (w 0xfac0a180ca96bf 0xb9c17480108197 0x267621e899c96c7 0x2da607784470811)) (q (w 0x20c5b5caf1055d 0x10144fe4b6d8586 0x6e60dc826d136a 0x18a4dac5271501) (w 0x12ec2da85b10372 0x1b5c52845b1897a 0x12f425d81828b6b 0x29224fec9b31152))) (q (q (w 0x31c52f4a498242 0xd0c076818294bf 0x91a540c4070812 0x8dc2f24b6f8882) (w 0x128420e83f496e3 0x8dc2e44b738786 0x25b60cd896c96eb 0x7bc1ea83bd1031)) (q (w 0xb8c172886896ef 0x210c243882885c7 0x2024215878a85cb 0x10643c74b799036) (w 0x107c4064b7b8826 0x2de65bc8b7b0f12 0x213a5bdc5230f45 0x210a5bec84d0a3e))))) (q (q (q (q (w 0x2dfe403884d0a2a 0x2e063f383bb0fc9 0x208251bca370f51 0x33a5c1c8130776) (w 0x33e08c811b0276 0x1fc209dc2291255 0xb9c007492b8a16 0x15244264b8585d2)) (q (w 0xd122a4c7311092 0x18416a4b878802 0x1cc42cd4b8980be 0xa1413887de9717) (w 0x2e3e213881a971b 0xea5c8c3030689 0x101c0c180f5067a 0x25364a687b6867b))) (q (q (w 0xaba5c9c07f05d5 0x1b225cac2290572 0x90c3d241038206 0x105c3fb42438fa6) (w 0x8a45b64b978842 0x14ce29982ac96db 0x2e6641d841d1049 0x92a5cdcaf10559)) (q (w 0x105c3c54b9d852a 0xa4c1254b9f8862 0x2e8e28a88209743 0x2e6e15f8b9b134d) (w 0x1f2c3f086c10f31 0x24bc3e04ba5904a 0x16744a789de974f 0x1bac32e81189753)))) (q (q (q (w 0x10ac40a465d823a 0x1e1a375c8390f2e 0x257a5d5c78b0842 0x27c06a495f923a) (w 0x7d41264bad8816 0x1f020cec19d0316 0x142c3ee41f58106 0x2ebe2b8812e849b)) (q (w 0x1f1a5d8c50d1085 0x62a5d9c7f1134e 0x27c01b4bb58332 0x2ee611787de976f) (w 0x1f725ddc2d90fa1 0x26e43fb4bbd85b2 0x26e64078809101a 0x2efe3e789510fb1))) (q (q (w 0x1f9c3e982d90485 0x1bce37987aa8487 0x2e7c40484250f11 0x205420c8796973f) (w 0x1e8a5cfcb9f1046 0x1e425e0c78914ae 0x1f925e1c81d0c7e 0x2f163fa87eb0916)) (q (w 0x1fe25e3c453048d 0x2be65d58af9084a 0x43e132810f04d9 0x277c2a588e10fe1) (w 0x60a136c59d0b32 0xb343db4bab81d6 0x25243db4bc9857e 0x27725e5c59d057e)))))) (q (q (q (q (q (w 0x22cc0f749dd834a 0x1fe45c78808979b 0xb643ec4b8f94a6 0x1eac35687c2979f) (w 0x1e7c28887ec97a3 0x2f56245881097a7 0x17aa5ebc2cd1405 0x26945014ad595aa)) (q (w 0x9ec42c49a58a96 0x2f661dd895090b3 0x1e8a5edc42d0ff9 0x20325eec7bb032a) (w 0x1fba5efc7f70866 0x138c4244be18a9a 0x2f565ea883497c7 0x1eca5f2c521100d))) (q (q (w 0x2fa64038be78a52 0x1eca5f2cbe51099 0xa1c00d4beb8a46 0x1fc43e38795032a) (w 0x1b7a143c7af109a 0xe9c3fb4bed8c3e 0xb343e44bef901a 0x2f7c2148bda97e3)) (q (w 0x28760068a1c97b7 0x20925efc56b0b6d 0x25225f9c8070652 0x8a415649ff93fe) (w 0x39c01b4bf58586 0xa34147877e81cf 0x1f8c21687e497ef 0x1e2421c87f697f3)))) (q (q (q (w 0x344df4b499692 0x2fee21b8742937f 0x13325fec5550b31 0x1f025ffc08b010e) (w 0xbb2600c7eb0452 0x1a3a601c2b9050a 0x1954584468f8022 0x301e11485e4980b)) (q (w 0x2dc65318b7110f9 0x2da604c457048d 0x9d44b243c18782 0x303614287c29817) (w 0x303e21b84311019 0x1faa012c0ad0049 0x3a401b4c1191c2 0x2f1439a8bd481d3))) (q (q (w 0xbac2db47359752 0x2f1603e807f0ad6 0x190a5eac6ad0f45 0x1bfc3f84c13845e) (w 0x56c0af811a982b 0x1ce62748738982f 0x1f443da89570f05 0x4e402b4c198fae)) (q (w 0x1f45c9413983f6 0x1f6c4ee87ac9727 0xb645b54c1b907a 0x2dae11782bf0dfe) (w 0x924acc48b12b1 0xb641624025816a 0x307620b8812858b 0x307e0af801501f1))))) (q (q (q (q (w 0x31c15184590cb9 0x308628787e28cbb 0x1e7a34dc69b070d 0x2bbc1ea4c238a22) (w 0x309e29187a8984b 0x30a627083151849 0x2f2c615c91706a1 0x308e1508c22985b)) (q (w 0x332617c44d0b49 0x4e2050c0a1026e 0x284124824b1712 0x25242708b1e8143) (w 0x4de28787fc819b 0x1fb209cc5210f0d 0x1bdc3d14c319842 0x1f8a37bc7bb1026))) (q (q (w 0xd82619c79f0a52 0x20821b0c3230742 0x9e436149339266 0x25c5a946c3845e) (w 0xafc16c8b6b055a 0x2d4e37f86af0c5e 0x1e0261ac6390d85 0x2cda61bc27104f2)) (q (w 0x9cc3bc4c3988be 0xf1c38242738166 0x200c28b87a0878f 0x147428a87ae8e0b) (w 0x27dc40447058e0a 0x4a630481288ef3 0x1f8a4fbc50b0f21 0x30f63f88c3b8a42)))) (q (q (q (w 0x20243c486c30fa1 0x2f0e5e187d8987f 0x1b4a620c5210ff1 0xa8c4fa4c438572) (w 0x311e58f8bca988b 0xbca624c16d098d 0x269a625c0870112 0x3136114848b163e)) (q (w 0x2be25c3c39b170d 0xed43be4af98b12 0x13d620d84f48efb 0x2f62627c4b316d1) (w 0x89c2e04bd9882a 0x196e114865a8b83 0x9a0e1c47f0385 0x15c40dc40278856))) (q (q (w 0x2e6e1148b9a8373 0x19ba34dc2710d35 0x8bc5a9466f8776 0x11e61de847896a7) (w 0x6e2628c5711509 0x89c13941b985ce 0x19be209866e84e7 0xf5a5a9c02116a5)) (q (w 0x284a629c0b5091a 0x2752509c45d076a 0x1ab43bf4c5588c2 0x315e15c8229128e) (w 0x1b4c12081911499 0xa0c3c14a4d84e2 0x44007867298b3 0x245c2cc4673801a))))))) (q (q (q (q (q (q (w 0x15f262ecb0918b7 0x317e2c083838706 0x2d7a630c9790d81 0x5cc54f4b5f8532) (w 0x31962f880b698c7 0xbdc263887d02e6 0x2bac10b8237046a 0x19ec47486e312e2)) (q (w 0x1ae432c858d0bda 0x122c1dd88e10d6a 0x25e43614c678826 0x89c4aa4c698c7e) (w 0x31b61138b1e98d7 0xbc2637c4610b49 0x295a178c2df042a 0x36c1fd4c71859a))) (q (q (w 0xeec245866098e7 0x31de613883698eb 0x1ffa63ccbeb1099 0x16e44bb4c7b9252) (w 0x8cc1188a7298fb 0x29ce32c85ed07aa 0x9a263fcaef12ad 0x9a201bc0370072)) (q (w 0x3bc35f4c818dde 0x189605986248d7f 0x1f3a4b2c27112c9 0x9dc3cd4c838a42) (w 0x14bc3ff4c8584e2 0x1c16382883f0f56 0x1eea082c29d0209 0x222441b496592ca)))) (q (q (q (w 0x1e2413c87d0990f 0x1f0415c89469913 0x322e3f5880d0f1e 0xd9c1b2837f0445) (w 0x109c21a87888447 0x1fdc2158786991b 0x30ac4a44c8d991a 0x35407c89f09857)) (q (w 0x323e2a687c493e3 0x1ee2615c48b1855 0x27743d44c918a3a 0x74a649c7eb0fae) (w 0x296264ac21f035e 0x3206077829d1902 0x1bd4399876f0bd1 0x1bd647a8bb28bd3))) (q (q (w 0x1dbe1138271064d 0x173a126c24d0fb1 0x75c10745cf844e 0x2ece1dd8254841f) (w 0x30e264bc4e90a81 0xca41fe4c398b7e 0x316661b8c5887fb 0x140264cc50f0ccd)) (q (w 0x27a2105c5050416 0x258c3e34c9b8536 0x327e01d8504993b 0x83428140398072) (w 0x17b2106c20b0dde 0x8f634084f9047a 0xe6e1cd839f0a01 0x328626784d10b1d))))) (q (q (q (q (w 0x328e10382030a05 0x2e0e4108b8307e9 0x1402652c66307e9 0x204a653c56f067e) (w 0x18a654c80d1782 0x16435e40638aca 0x1fc4297879e80b3 0x14843f84cab8fc6)) (q (w 0xa6c3b689e8995b 0xb3411f4caf8366 0x32ce22c858e9963 0x2cda5e8cbd10fd9) (w 0x32c45d34cb588b2 0x1ad435d861f0baa 0x30d44964ba792be 0x20dc41087f11963))) (q (q (w 0x22c265bc7950fba 0x2b4c3614cb988aa 0x32f622c86049977 0xfa265fcad10051) (w 0x9c45684cc1827e 0x2b461668029044e 0x1f1c3b7c2cd0edd 0x14544004cc38fba)) (q (w 0x331e140877e998b 0x32fa112c1b30449 0x2132664c227059a 0x16e42c84cb7996e) (w 0xb6461a8aa49997 0x20943d987f50f32 0xbba61ac83b0fc2 0x15344274ccd82e2)))) (q (q (q (w 0x7d43f54ccf908e 0x1f3c35587a083eb 0x334e56e858a99a3 0x1ffa5afc2e716bd) (w 0x200266ac50d0a4a 0x1b543ec4cd78a1e 0x67c0ea4cd98a1a 0x143c4024cdb8442)) (q (w 0x335e66b883c99bb 0x1f143e38a030f95 0xde41bb84c499bf 0xd761ae81ce86ef) (w 0x1fc20b5c16b0745 0xde642687c70586 0x224629f88911715 0x21565c688550f91))) (q (q (w 0x259e3f589670f09 0x3252549ca930f65 0x1ec2670c2990082 0x2bf2519c66b1466) (w 0x6cc5304afd88ae 0x338e2868c0c94c3 0x206a672c10b0e85 0x206a673c80d12e2)) (q (w 0x20cc40687fd17b2 0x33a6292880297b3 0x2e0e401834f1705 0x83a675c4e3180d) (w 0xa5c557420f8422 0x96430e8ac299db 0x1f8a30ec6290b1a 0x271440b4cef8a4a)))))) (q (q (q (q (q (w 0x2d2a4e2c8151022 0x13846334b4b850a 0x33ce286883299e3 0x26fa048c2bf0121) (w 0x177a4dfcaab1176 0xccc4e14cf58576 0x33de28f8ce89387 0x270a67cc5211009)) (q (w 0xc5440249c3802a 0x33e628f8cf899f7 0x33a667c8ce91095 0x33f6291851f0f61) (w 0x1f6a67fc1730f0d 0x1c8a3f7c7ef05b2 0x2ade019802f156e 0xba45b1800d006d))) (q (q (w 0x324e649883296c7 0x18425aac0ed16a9 0x10a43c74d01835a 0x1f42607cc0f0f12) (w 0x18c45ca496592ca 0x340e2ba84cc972b 0x30fa1fdc60d07f5 0x1f943e887790d46)) (q (w 0x1b5c2cf46a39012 0x204c3d182bf0a56 0x1de640b87e50fa2 0x1f925f6cbed0d69) (w 0x105c53646f78dee 0xafc3db4a6d9412 0x9661ad82589a0b 0x19f20ebc1d71129)))) (q (q (q (w 0xd6e008800d001e 0x173e3c285cf0f6d 0x19f60c1816f137d 0x30ea4dfc2790f2d) (w 0x2052683c58f08b6 0x52c12d4cfb99f6 0x196c3e4414d829a 0x121c1f74d098fe6)) (q (w 0xbb2685c283059a 0x3436166821b16b2 0xa8c22c8a390239 0x4c443d411d8192) (w 0xb6c56f4a398132 0x6cc3b642138426 0x6ac0e849e993d2 0x11fc4184d0f8336))) (q (q (w 0xeac1b14d119246 0xef41dd88189a27 0x345468883d69a2b 0x441988d129a23) (w 0x2a7c4fc43198632 0x20c423f86648663 0x233a54fc817104a 0x2dda689c91508c2)) (q (w 0x200c409831508fe 0x345e208846108b2 0x20fc58d80d31199 0x31bc40184f50836) (w 0x344e3318d13053a 0x344c4598d170b29 0x1e3a689c29d07e2 0x345e64687fd085e))))) (q (q (q (q (w 0x20c441d847f102d 0x107c58d4d199246 0x12cc26a4d1b81b2 0x5d406181129a3b) (w 0x1b9c086417581d6 0x348615f859e9a3f 0x206a49acca31269 0x27b2691c78b0d8e)) (q (w 0x159c59c49ed9a2a 0x349e18a88069a4b 0x34a6418854d1055 0x202250cca190fc1) (w 0x34924f6c9ed1a2a 0xd161a2839700fe 0x116c4bb889f11ba 0x1e9a1cbc5bf0b1e))) (q (q (w 0x2b4c189489f8a52 0x24d465085b69a2b 0x159428181bb0412 0x25dc1cb80170b7e) (w 0x1bfa0ddc5bf11ce 0xeec40643978d6a 0x18a412c4ca19036 0x349629487fc84b3)) (q (w 0x2bd2695c1bb1a31 0x5cc68d803d01b2 0x1f844188807104a 0x2bd63cc87b31076) (w 0x1624241889f1391 0x34b636187ea913f 0xc8c46e4d2f90ee 0x18b469649e593ca)))) (q (q (q (w 0x206c1e189e50cd2 0x1f5c3c788270ffa 0x232c2088af5113e 0x2754566826f0546) (w 0x6ec6958ccb0b72 0x27c02c489f98fa 0x120c40c409f8d7a 0x332a4f2c81b104a)) (q (w 0x227e44f8d2b852e 0x34b63eb8d2d0f1d 0x27a692cd250f51 0x27e45b88e30312) (w 0x6260db876d04c9 0x33d2532ca650305 0x7741564cf5857a 0x17602e849a9a63))) (q (q (w 0x163468d8d290b31 0x1f3433b88d90cf2 0x131c33b88d911c2 0x332c14b889f02e6) (w 0x253c3c9449b883e 0x253e66582a3113e 0x141c59c82030b01 0xfd426283230742)) (q (w 0x1ad435c858d0cf6 0x1e3420883c3129e 0x126c2dc89d50aca 0x332c15182a1113e) (w 0x1e1c2e187888407 0x231c46584110cb2 0x16e44ea86b50f1a 0xa8c44f878b129e)))))))))) (q (q (q (q (q (q (w 0x1044631449b9996 0x80c24d8ba913aa 0x1840ff4203913e 0xd7c62f81ff876e) (w 0x2e4c106807b1672 0x27542b285b711ba 0xa8414b81bb0b72 0x80e101849f1996)) (q (w 0x27543578d2f1275 0x1f5c3d4878f1822 0xa5c44f81bb0406 0x80e66582a30542) (w 0xdd21dbc4a10fa9 0x25c23c8af70726 0x2645a340038006 0x8ec59d86428937))) (q (q (w 0x17342fb849b016e 0x7c4098837b0bba 0xef40e2859907aa 0x14fa24dc8d91166) (w 0x5e2283c3710ac2 0x135426e8179827e 0x22fc0768b3e8ac3 0x27841d245c394fa)) (q (w 0x1fec290882c913f 0x253e05883d69277 0xe6c10581610815 0x10140b0820a93c3) (w 0x328c2b4838294fb 0x7fc59c4383926a 0x11642d241ff98be 0x30461c289ce967f)))) (q (q (q (w 0x143450e4ca387d6 0xa1433e86949a5f 0x342c586d5051a 0x327a33ec011001e) (w 0x340b7800f0022 0x15e264ccc990d2b 0x1a3c34c8b3f083e 0x14443288367076a)) (q (w 0xd419086950cce 0x3c008800d0076 0x229464c86730822 0x60c64c86730642) (w 0x44006803b006a 0x345ab8411001e 0x1a54333800f0022 0x194634a86671a5e))) (q (q (w 0x3c006829d006d 0x1d5434940378022 0x3c00687650c6e 0x15e414186510022) (w 0x5bc4508aab006e 0x116c58640378306 0x3401b86968d27 0x35201bc00f0022)) (q (w 0x128452140d5887e 0x199c33984e90786 0x2c566835b0eca 0x2aac328868f00c6) (w 0x1a640c1816f1142 0x3c008803701aa 0x16fc456400b801a 0x2e01b800b00c7))))) (q (q (q (q (w 0xec01a84490641 0x19cc0078011001a 0xc8433940379932 0x3401d80351932) (w 0x19820b7c00f0022 0x1d9423f81838942 0xeec0b784610af2 0x1a4c34786510d2e)) (q (w 0xec01a8c990ce6 0x1a640078011001a 0x19cc566800b0b2e 0x35401b400b9932) (w 0x44007800d0016 0x2c01c8b2c8017 0x2e008800d001e 0x55201ac22911bd))) (q (q (w 0xb7425680d7172a 0x73a01bc12302d2 0x15341ad403983e6 0x1bfc31b403b8ee2) (w 0x19f435088d90076 0x1dc40058a1d0ca2 0x360078011001a 0x3e0b984350999)) (q (w 0x2742008c55313f1 0xe64111403b924a 0x10fc19d89b301ab 0x55614b88ea81af) (w 0x198201dc03b1301 0x20ac3ed841f0786 0x107c33041698f26 0x73e14b824882df)))) (q (q (q (w 0x1e1a0f9c92507ad 0x14843fd4321862a 0x8fc62b8bdc86b7 0x321ccc2390572) (w 0x142c41444cd85d2 0x1ddc4fd87568af3 0x162a2cbc7430e8e 0x107426345bf884a)) (q (w 0xc403987128c6f 0x3b44544073805e 0x25f40ae817c8ca3 0x5760208a5b01de) (w 0xb9c1748a610019 0x199e1de89548cc3 0x32339c9351671 0x2f1420484dd02b2))) (q (q (w 0x19f61da84430966 0x347426e807b02f1 0x5e61da84b30cfa 0xd1c49080150195) (w 0x16f425985b68197 0x19f62b288be868f 0x12cc24c80f711dd 0x2962347cd1d1186)) (q (w 0x8bc3e94693852a 0x10944d446958fce 0xcec097800c8d2f 0x200a34cc4bb097a) (w 0x149c29287af14c2 0x340d98b608ecb 0x212c29387650f5e 0x29845b0800c8ecb)))))) (q (q (q (w 0x1d9467c8cfd0366 0x1524198884c8ecb 0x266a198c82d02e6 0x107c25081730906) (w 0x1f1c3ca8837109a 0xfd23b8c82d1042 0x128400886b50b1a 0x148c3bf48df8786)) (q (w 0x23bc20f88de91df 0x26dc6138aa311bf 0x25f62dd877117d6 0x1bdc46f889b0f79) (w 0x309c47789ed1a32 0x1dc422a8beb136e 0x16dc574849f0b1e 0x238c137829d12fa))) (w 0x1d9417480f104ce 0x24542c988bf0e12 0x1404191891318a2 0x1e3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57495804322383866304505198210952896531),(2,56494198007217252920441580942581473284),(3,8302039254095380144290),(4,1153058408301519017),(5,136903023509662),(6,13825851550),(7,12986944727638283460633),(8,1711436585461620827),(12,9445746397716005126177),(13,4612100382032457539620),(14,45943608760281156022583301),(17,188574365057080),(18,25692219556204164505796614),(19,10330613577174004998166),(20,1711436585126035509),(21,130305551278274),(26,463915845555757097),(27,3357699267021869670425),(28,6383343657959659176072),(29,34155733495852522453770313),(31,145140367032329),(33,11275534473),(34,13423018121),(35,13423149193),(39,15089778950057228369924),(40,136901614280841),(41,7822248249101296885912),(42,792373507637275007030577659936),(43,13691617436),(44,64079857656638373778096274),(45,58492846981491014125376546817803092000),(46,123160135041197),(49,136905372737749),(54,14942214005766452543494),(55,1396148323836420118),(56,855785096552456355),(57,1396215943801511943),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,118209782268063),(65,1711436585125765173),(70,12618117935304666701846),(71,2292105426830165765949484571869188),(72,14056981996246466486313),(73,140754199847065),(79,5050844935316688594571682599182488),(80,954864288220274840),(91,10182836931263069331474),(92,10182981046451145187346),(101,569517707924774943317057503384),(102,4612149939772045303858),(103,534854176828936405283429826696),(104,136905238159529),(106,72543814322644250011418760),(107,616566683636700941232385892488),(110,1396163716932083743),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965461),(114,873787398823288983),(115,873798943896707223),(116,968380583385440407),(120,131957369135287),(121,968380583385489559),(124,819742003801809042),(125,963857191877664914),(126,102763306749625409194270793),(129,1261091464453488645),(130,136903627563161),(131,12617982821817884336153),(135,855784545655660693),(142,9187437914944326279304),(148,14351972229807048187922),(151,1071983718196175017),(153,4464494904794943995929),(154,130869614444426742494085140),(155,123158724927584),(156,109961364250648),(157,11585118262331840045082),(160,8744675525879773077668),(161,118761551593629),(162,14832607397),(166,11437233557518980227103),(169,194072191664181),(170,1121513418693992629),(174,554662427527114829517802512537),(180,55011733080098928277028951),(181,18777313034753681551416683047986184196),(183,29319919527919614859599897),(186,55617340025842873998188680),(188,633898146196754211055928262808),(189,123156108132508),(190,554662427010529426012456075414),(191,123156108116120),(193,240188176272918695818054524953),(194,12544348970109601751060),(196,127005942538403),(206,815246651451269268),(208,94569275629730),(220,1040454123898986671),(221,1121528813870391477),(222,569516497928940579173858312344),(225,12986944727088997507152),(226,1711436583985127484),(227,140754199945369),(231,1121499673590669460),(235,1630397080936497259),(242,1342104578082299938),(244,114859537981652103437107245),(245,1441182670104338464),(246,1441211807900737568),(247,12544200349672563974212),(249,13023815695588878073876),(250,14020534401300226211936),(254,140754199961769),(255,633898146676405580821526069416),(257,1121528813870030973),(261,127007419056286),(262,127007418998942),(263,8781505959233354866731),(265,11806353088776715444249),(267,12617996333166656790595),(270,11216124826914795126824),(273,72543814291113555061686408),(274,72544072401402752723656840),(278,208915598581789),(286,127243427452557489923858453),(289,93700237486278054523879480),(291,990910679572979865),(294,131956831862838),(298,103366625956796554161872921),(300,127248224204984408925986866),(310,208923316428892),(313,26297272802366881110859801),(323,8855247895682689663068),(328,136903627546777),(340,1080990366486618164),(352,11363577187812761837597),(354,3579051188707263946777),(356,1080973873812135988),(361,93091900048575593386844185),(369,118477608298068373619736582),(370,126450683060309),(376,11806425144722022850592),(379,12986944728738332057629),(381,242664660703714292890232872985),(383,3652793136153727483908),(384,128451984265228652957433923),(393,208915598762044),(396,7564070400960079577224),(399,112163609419970),(400,900803494062628888),(402,230905831194677),(403,37782326334113491792052244),(406,12618036867212637823055),(407,12027736546106405347394),(408,72539681684451108498112537),(414,549710667369892238125945831575),(418,633898146418106124494716813480),(419,1085498367181250750),(420,1035945575865442498),(423,106389051217826614434390085),(424,12544348973407935045657),(429,13422698586),(430,60755865127082347388518564),(432,972888033584619591),(443,12986944728738331992133),(444,131953475846205),(446,128452353245149422426865732),(449,77380144826434468236034223),(451,1396149973036736550),(452,15906611372),(459,230905831325755),(460,762635143467024413033241157682),(461,15503974607),(462,1121518367436087446),(465,2292152470062705267505270049783812),(466,11806479189566885912624),(468,12396716465226540220488),(475,819708464871432246),(476,121510263562434),(479,254426609642326730393683722865885989214686525366779908),(480,83419017873729301931819029),(482,309512516130751096919064748052),(483,14351958748145626693636),(503,227807264501303328064137478169),(505,3383639),(509,15827702779844263198742),(510,255044061096568095640163639349),(562,959366237774971033),(572,12765709898993914953754),(586,188574633656412),(589,567611759077766511590030671506994486099972),(614,113262516953262),(617,106389641527148872808980553),(619,11363757330148522106900),(623,77379554481080115716653208),(634,12618036870511374032969),(635,242662847204281874212022796308),(639,8818584116956870533279),(643,109411771653785653128945743),(644,1040449723704852642),(649,126451958292570),(661,11806479219253901189161),(662,94569275646117),(665,777459896384585245913946480690),(676,1966189),(688,77379554490087314971410584),(700,15435964506),(703,242662544862056434120058617881),(707,237501088940082),(710,3449175),(715,9445273437279678038033),(721,130857387286697),(722,136903694557337),(728,127008560046263),(729,824251651682721945),(730,14056927925013391515689),(735,1693419986183716889),(736,1396148323769294870),(737,1085494518219350169),(738,14499438098204019703812),(739,1769969080590188548),(740,14647012050793696116740),(741,14794586003383372529668),(742,14794631044877875544068),(743,93093929622786858522460215),(744,77380144799411771899814089),(745,13909259411126936551492),(746,3547457),(747,12654903335411828588576),(749,14647124667723489001476),(750,14315015698961427202052),(751,14499483139698522718212),(752,14610163604140780027908),(753,14794640053176776130566),(754,227055728476210),(755,14351918195407746891782),(756,32039412254162035220398108),(757,14610172612439680614406),(758,231453774987314),(759,235302065684530),(761,2285845),(762,3252501),(764,11275214906),(765,3252503),(766,3350807),(769,3449113),(770,136903694655641),(771,3547417),(772,3186971),(774,3514711),(775,3547451),(776,16175128742),(777,3186987),(782,573075055113204351490041394429361341784114),(783,3449141),(784,4612100394676841259058),(785,3547445),(786,14623232097116294079490277806277050376),(788,3449143),(790,3547447),(791,3383611),(792,3416379),(793,38365611197765780921311502653806152128594427559940),(794,3383643),(795,106389936675054052161806368),(796,2629943),(799,103366625961301253300871193),(800,3416411),(801,229254751731762),(802,3187015),(804,1711436584387829813),(805,3187019),(806,3285329),(808,8523364153085176045721),(811,1544801198480728120),(812,3449173),(813,4612172439626495467540),(814,616558824954601489610138919048),(816,1040442027660468393),(818,106389051208818866430599200),(819,37782916801080430097506354),(821,15436415097),(822,943339629854987689638083862553),(823,3579078225700204445769),(825,9445818464106874273960),(826,2892123),(829,3514721),(830,132506655056073),(832,3449189),(833,106389641527148872540430361),(834,132506655056079),(835,37726237701609613682603340368872850858710633857028),(836,3416427),(837,3481963),(838,1117015317564211320),(839,633893310161429854513788280984),(841,968378385771700377),(842,117659958689843),(843,103367622112505030739681305),(844,8781690633209645703337),(845,2287666511357753557030),(846,3800299527601094262825),(849,529902416597881771360871137350),(850,4612172437977026674708),(853,11806425146921314607145),(854,169328750534697),(856,4612231013361833705528),(857,103915124465826),(862,828761848514101396),(863,7932928714643200041113),(864,11437373172956055117849),(865,1396163717200535577),(866,968374537346662553),(867,12986944728738600517657),(869,14020088508102268952661),(871,1715905546915610656),(873,1387141674270367780),(874,206716306915383),(875,3121473),(877,309519165923766793322745184324),(879,1387177408398270500),(881,12544348973408069525572),(883,2793753),(885,9150593983434902667353),(887,113262516822174),(889,792351144575886188716407324704),(890,1711499811876741212),(893,1052281677784286588168489746505),(895,208915598770235),(897,9187311813598091051032),(898,131956832010408),(902,9150593984536293089332),(904,1117015867252736089),(906,1117015866313211993),(908,968378385838825619),(910,106389051217826615373594649),(912,100066833662009),(914,1121528262906282152),(916,1035951067181736032),(918,4056932568687735204706883541286966),(920,16107151469),(922,208922243399805),(924,13355951675504417628234),(926,123153691787357),(928,12986944728738600452121),(930,972891332455989384),(932,132506654728361),(934,30830375736082308503060484),(936,569483248557709473859642834972),(938,309512516130751096919064748057),(940,127242910916704578211946521),(942,16108011688),(944,1711484415022825569),(948,999917878961954975),(950,1040436529632567462),(951,563000534647611412),(952,8855446079356940779632),(954,16107143271),(956,72543371416112501738930260),(958,9187564039926101622980),(1015,12214681663),(1064,1117015867253227609),(1065,16644964582),(1066,136351657132089),(1067,1008923977697927257),(1068,100066833408057),(1069,972894630655205529),(1070,131956428709984),(1071,1040449724912951465),(1072,972895730301067417),(1073,127006881947811),(1074,93090424327065744601022489),(1075,8321998901),(1076,14462598659850004201478),(1077,1582191371073917402547305542893572),(1078,2089281327771555914135819929124868),(1079,1008922878186094661),(1080,1040455223880638665),(1081,208915598770229),(1082,208915598811189),(1083,3383607),(1084,846796930627561380968932196407),(1085,1541626551262151142884897198227460),(1086,14351864145614343290884),(1087,2810197),(1088,131956832206944),(1089,855784546662473897),(1090,93695551328666912121307177),(1091,93694961032856553415655449),(1092,123158725009504),(1093,176480005750844),(1094,131956428562528),(1095,1080990367829131288),(1096,594249001847615632919595925564),(1097,1630371791967707210),(1098,1630365194897940522),(1099,1531290399598616581),(1100,11363757331797856657444),(1101,29319919527918515347955737),(1102,136905372737752),(1103,4612172439626495483952),(1104,1121496924677259414),(1105,999917878961758361),(1106,968391031363518614),(1107,12544348973408136634373),(1108,1040449725718405270),(1109,1387139475112869893),(1110,140754200305877),(1111,1711436584387829820),(1112,136903694655657),(1113,3416405),(1114,12618469214426132832338),(1115,1121500773102297254),(1116,36573253062157757671997462),(1117,824258248953872534),(1118,36573400640615597048528916),(1119,130857387614409),(1120,170982179012664),(1121,123709488275606),(1122,1693419986855059509),(1123,140754200223945),(1124,136905372655817),(1125,140754200223957),(1126,1040432681274646678),(1127,136903694672053),(1128,15436677233),(1129,136903627808952),(1130,229256563753020),(1131,37782510941169116273639449),(1132,3416445),(1133,3121529),(1134,16175128774),(1136,208915598639163),(1138,1535796199658586172),(1139,140754199961781),(1140,1531272257656758277),(1141,136903493492920),(1142,17181909081),(1143,92369178206232),(1144,3449209),(1145,16711614553),(1146,208915598811228),(1147,990910679573176521),(1148,131954818023527),(1149,3514649),(1150,113944505377854945593835528),(1151,2629941),(1152,130857387548873),(1153,544988887534764057),(1154,1153054009651175600),(1155,13423149159),(1156,131956832010352),(1157,126457260343398),(1158,1040432131384615062),(1159,16711950552),(1160,15436677288),(1161,130857387352233),(1162,16107765928),(1163,3121493),(1164,136901345747033),(1165,169882935853116),(1166,12214247475),(1167,136903694672041),(1168,1035941177416278213),(1169,123159530414173),(1170,2892117),(1171,12765583798754507153434),(1172,16107765863),(1173,16106971194),(1174,11806479210457808166937),(1175,96720780994744668453085236),(1176,131949784834106),(1177,131956832125014),(1178,1153054011261845679),(1179,9187383865151929393302),(1180,1121515617716535382),(1181,16107765850),(1182,8892371097102147149992),(1183,1117010918443516017),(1184,8523224525002375504008),(1185,470968576149796767899684002923542193684484),(1186,1080962875004919860),(1187,11363577188362316300313),(1188,208915598639157),(1189,14056833363716612964372),(1190,98967321264165),(1191,102762089264516544363470873),(1192,103366958029716727928602697),(1193,16108011578),(1194,4612172461069388365874),(1195,102762273749971679968665625),(1196,37782916801083178608140338),(1197,37783101291041913840508978),(1198,1040435979809530006),(1199,12215287859),(1200,1441184320042999840),(1201,109963243298868),(1202,93699573259375107755196438),(1203,96722330395095488457539632),(1204,1121520017173307590),(1205,127006882062499),(1206,8523224523902394065032),(1207,1071983718196240547),(1208,12544200349672563974164),(1209,77379554490087314971418777),(1210,1884259),(1211,140754199945385),(1212,2810167),(1213,206716306890777),(1215,12544200348022356516884),(1216,106389641527148872808964169),(1217,12986944728738600493081),(1218,136903627710648),(1219,9187518998432739565704),(1220,14056833363716747206724),(1221,109963243364404),(1222,126455917781044),(1223,136903694672025),(1224,136355549446196),(1225,130857387237539),(1226,229256563925051),(1227,3121505),(1228,37782510954696409776357408),(1230,999917329072120009),(1231,14056689230934203318308),(1232,37782326334113491792052265),(1233,2892119),(1234,37783101322572609528234026),(1235,1711436584052023349),(1237,1711436585461702748),(1238,1711436585126027349),(1239,963877533245440151),(1240,131954214576300),(1241,1040453574143418569),(1242,13423149177),(1243,11275214938),(1244,6937153604574684619672273482842194),(1245,123709890928812),(1246,37783101241497370002866249),(1247,1116976278525124663),(1248,11363464597822077575204),(1249,8191322753160931885214),(1250,9150539872065089404984),(1251,29622150964808873643917362),(1252,977398225181556808),(1253,145655974531940526278660140329232427433988),(1254,117661166788694),(1255,1121517267924459668),(1256,12544222869869992517705),(1257,9187415407944057520296),(1258,16712081624),(1259,1153054009718071465),(1260,126458065911892),(1261,1396148323836420134),(1262,1396172513293557801),(1263,8389476413),(1264,1040454123966357702),(1265,12544222869869724082244),(1266,123159664369750),(1267,1040435979809480854),(1268,127005942538409),(1269,126458065264724),(1270,14363033683),(1271,131955623256148),(1272,534855084150499426909029597330),(1273,93700274307639331088908310),(1274,136902688047257),(1275,126454038667288),(1276,1711436585126076507),(1277,1153058407294771353),(1278,1040449725718405294),(1279,188574633525301),(1280,116556621946973),(1281,1711436585461702716),(1282,963886874597425235),(1283,116561655308372),(1284,131955623403604),(1285,65289410679062857581273236),(1286,37783396483988587092082744),(1287,131955623100489),(1288,1121528813467656393),(1289,8892344063958369771673),(1290,8523364136590689722526),(1291,11806353090426855399449),(1292,12214706230),(1293,126458199482454),(1295,1117015861279785053),(1296,11437260581316170539046),(1297,98967321780281),(1298,12617996334815991488534),(1299,1008923978503020628),(1300,963869282814124084),(1301,11275280474),(1302,126458199302230),(1303,117659019452502),(1304,126458065084500),(1305,16644882600),(1306,12544200349672429731917),(1307,8486511180289757937703),(1308,12629004750034642023317240070635831300),(1309,140754199961753),(1310,16643735593),(1311,140754200109209),(1312,4169428064409286533161),(1314,4464548966684518973457),(1315,140754200207561),(1316,15121510078609214046209153087049875460),(1317,1153058408100192409),(1318,3434429106416349445111423792840035259767635972),(1319,229255355711538),(1320,11806425148020826218537),(1321,1008922878186037335),(1322,15121652085187000624538223610226065412),(1323,11806425167262346715161),(1325,999917878961954969),(1326,999917329071923353),(1327,968391031027835033),(1328,1040445326866440361),(1329,14351949740946371952644),(1330,72846303932862655343345815),(1331,16106971226),(1332,16644374652),(1333,4464553466435654320178),(1334,1080981572541161561),(1335,11806353088777319522335),(1336,563010433741979690),(1337,69958675637457903765516631982135623684),(1338,1896074272699867186),(1339,14362107990),(1340,1693419986855043128),(1341,16643981411),(1342,1040454123899175063),(1343,16644964520),(1344,8523395679932774727833),(1345,1040449724912951449),(1346,130857387352239),(1347,810731502320386081),(1348,12080406580),(1349,12544200349672429494291),(1350,16643334151),(1351,12617996333166656446483),(1352,12629004730224578821920678820347691012),(1353,131952670515240),(1354,16643334161),(1355,145655974592827369775372087065332959723524),(1356,1121515618521759768),(1357,120960776314901),(1358,12617996333166656397331),(1359,106393368287382212295983136),(1360,1693419986854780953),(1361,117659019386966),(1362,11806425167262480932889),(1363,66801121355896757796634760),(1364,1040435979876753583),(1366,96718677692072014039679001),(1367,127005942538415),(1368,130857387614403),(1369,104575662488404121520398365),(1370,11806353090426788290585),(1371,1540348726211158023),(1372,72543814291112455550042248),(1373,231454110531634),(1374,136903493345433),(1375,1121523315708190921),(1376,136902688039065),(1377,12617996333166656921670),(1378,12618253041644019048533),(1379,131956831289385),(1380,136903493353625),(1381,309514329740868485289634914357),(1382,136905372639433),(1383,16106463239),(1384,4612172457768370216980),(1385,3121463),(1386,17780432595306561345418996226648489988),(1387,12544200351321898524740),(1388,1589804757349236768),(1389,83419460600080225227939858),(1390,100065759666233),(1391,11806353090426049994777),(1392,98967321714740),(1393,126455917715508),(1394,900818889104326697),(1395,194072191795292),(1396,140754200305865),(1397,1540279456911474695),(1398,1121513418693992617),(1399,187473309876274),(1400,3121467),(1401,14056842373115293614154),(1402,4543789650007794669984438729506872),(1403,12765570287955625025562),(1404,963880281621602393),(1405,1121518367436087494),(1406,7859218307790176329881),(1407,131407142961303),(1408,9187518980837935972488),(1409,1013427025690697876),(1410,11806479187917081387033),(1411,4612194981814089474089),(1412,12544200349122673680409),(1413,1896069325300359218),(1415,1071983718397567134),(1416,102762273745468080341295129),(1417,12544222869319833788441),(1418,170980635459634),(1419,959370087072440473),(1420,1121513417821560985),(1421,12618009845614873600022),(1422,240188780772717486579110027289),(1423,209463542431794),(1424,309517654397557393561749987360),(1425,309517654397557393561749987353),(1426,1878069771338784859),(1427,29319919527919615060910105),(1428,67707815720607179921850504),(1429,1697925786176856155),(1431,37782510954695860020543520),(1432,71939609662749816162336918),(1433,8523364145386782736542),(1434,1040435979809628329),(1435,1153058408301404313),(1436,9445818464105330491560),(1437,1751954682080706564),(1438,1711436584387780661),(1439,136903493230745),(1440,108864806084683),(1441,1076487318964461719),(1442,11806479191216153337888),(1443,126035128795223068785655858),(1444,954873082366861401),(1445,563016480049528885),(1446,1693419986049638456),(1447,1387139475112869933),(1448,106389641527147773230243913),(1449,1393943589519678536846289103611853534897766406),(1450,999917328266420377),(1452,176480005619765),(1453,1040449724778561682),(1454,103366957998188231062380569),(1455,824254950418882710),(1457,7600918847064515133602),(1458,1693419986183954488),(1459,37782916629923850497703956),(1460,1013431976378949785),(1461,563009331009085466),(1462,4612172441275964235802),(1463,990910129817165977),(1464,8377598313280522735265044985069572),(1465,12618117935304666701894),(1466,119988322832710093093519364),(1467,12544749791026193539140),(1468,1008923978503487577),(1469,116559507759188),(1470,16644964476),(1471,131956832010364),(1472,117661971931194),(1473,3925396701100518350877989037523556178131091525),(1474,113262516953251),(1475,1004422027338637506),(1476,1679549),(1477,208923316428860),(1478,136351656124469),(1479,1008923978503880793),(1480,963883583378350277),(1481,13893099702),(1483,954873080286224471),(1484,1008923972597653593),(1485,4612100383681926307882),(1486,824258248618221716),(1487,1117010369560379481),(1488,824258248953856148),(1489,1080981565226008649),(1490,93699647046351407157313598),(1491,943378016496783763041392459812),(1492,25502392412),(1493,927842140230459543),(1494,7969961822627082551445),(1495,127006881996969),(1496,15436054649),(1497,12617996332616766644249),(1498,779216205366214819),(1499,106663500767381),(1500,1116992771199557683),(1501,954863182198333499),(1502,1080963973643755579),(1503,6937153597319948578877451872649270),(1504,792345704409873569320385806396),(1505,6937153601551189208745129422815314),(1506,1153054010657857718),(1507,1013430876733087897),(1508,12080619581),(1509,208919289897052),(1510,15384998937023834923076),(1511,1035927976698961979),(1512,1387235141148278886),(1513,15436415034),(1514,11364149204890700701749),(1515,1711436585461702709),(1516,846820508370933181112338088030),(1517,1008922878186299481),(1519,1153054010657857726),(1520,8389500986),(1521,1015907),(1522,16107765884),(1523,11275305033),(1524,13423149180),(1525,11275305073),(1526,1715940181196316708),(1527,8265096218101628436561),(1528,1116991672023973949),(1529,963880279742406727),(1530,11585118262331840045098),(1531,92369178271801),(1532,954873080286224442),(1533,684613670324084753),(1534,208915598639181),(1535,1585320401323098129),(1536,123157382692915),(1537,11806461176817845182512),(1538,15200531495736849113113),(1539,1860040527677186101),(1540,990909029500231833),(1541,11437526295343385714710),(1542,1035926878462722105),(1543,1008922874965074009),(1544,9187446939738988650644),(1545,1878054926186668087),(1546,1711499808185647212),(1547,7969853728537095381128),(1548,6896573926458951659654898766200886),(1549,11438017253681050501179),(1550,8855391985029557723223),(1551,878306942912757911),(1552,13422616634),(1553,1121498024188371002),(1554,29622077177831479294066738),(1555,123156577525856),(1556,31133234452349765762490418),(1557,563003285439946777),(1558,54406274005576487344185369),(1559,136903627448473),(1560,15436677178),(1561,13423149114),(1562,67707741924630282831364209),(1563,98966247514167),(1564,1121528813467279513),(1565,13422698554),(1566,16107765818),(1567,93699647181460495489728571),(1568,117661166870614),(1569,1387141124514553892),(1570,136902688022681),(1571,6641390870371104342066),(1572,12986944728738600517663),(1573,175925887434769),(1574,37782547861691507384213557),(1575,123709488029849),(1576,15503646895),(1577,102762273731957281459183645),(1578,136905372541081),(1580,819754098428944437),(1581,187475122028636),(1582,37782916774056083151298585),(1583,77380144857959665627627696),(1584,12654858281820885524505),(1585,14056855885013754511385),(1586,14314907603774008893458),(1587,309514632083017363638647742516),(1588,28413003779759010004525081),(1589,37782916801080429493280821),(1590,1715925339601297461),(1591,136902687924377),(1592,96718677764148849128316953),(1593,103366404595866019574505491),(1594,309514329740854973941332500505),(1595,131956429095008),(1596,16107503740),(1597,131956832010312),(1598,136905372377257),(1599,242665567545643949252132880409),(1600,9187446935889221238937),(1601,109963377516598),(1602,98967321255991),(1603,131956429357152),(1604,954863186761908281),(1605,93095553206533555581878322),(1606,954873082366664793),(1607,98964436000820),(1608,900818888433238057),(1609,11438017276771734716512),(1610,8892159406476499427464),(1611,13355938164705535516714),(1613,1121523313560445097),(1614,131954818580532),(1616,1008923978503028819),(1617,9187451444438664585364),(1618,15348114456075670536262),(1619,15503843523),(1620,792354168956916454197981511740),(1621,131954818482234),(1622,16106725434),(1623,136904701305001),(1624,4612122915423958523929),(1625,140754200207513),(1626,1153058408100077721),(1627,8855446079357074997360),(1628,1121513418693976233),(1629,1715919290743840793),(1630,136903493329049),(1631,309517654212945820042580606996),(1632,972894628306198676),(1633,72542264602437240679530516),(1634,109958746947687),(1635,756688304107593752),(1636,37782916774039038707802132),(1637,16712081592),(1638,11806353090426855424029),(1639,16643981421),(1640,792342078148995617089089142843),(1641,1693453525650972760),(1642,15436677241),(1643,15436677226),(1644,1693479915943305304),(1645,8892159405376853581960),(1646,136352864600167),(1647,1711499811876208692),(1648,8892235967670164725913),(1649,126455917781049),(1650,693292364427837485997824811016),(1651,841866934456118285616611524628),(1652,16644964552),(1653,1860045475479511093),(1654,1121523313090666671),(1655,13422764090),(1656,309516143240291881925116125236),(1657,126458870571104),(1658,14499483149046451929092),(1659,16107765881),(1661,1117009269243183173),(1662,16644374641),(1663,900803494867959841),(1664,132506654679203),(1665,106389641590200916859617312),(1666,98964435607604),(1667,1153058408904925242),(1668,74960042206989475637559316),(1669,37782289562238477230555161),(1670,37783101241483074405310505),(1671,6789226077374068842632),(1672,841866934456118286166098878484),(1673,5050914257843157575931106899484759),(1674,170982447603772),(1675,8265096218104245723221),(1676,15034122333),(1677,12618009845614806229017),(1679,103064173001323283021463560),(1680,1711436585126035515),(1681,871577495398697195137036648534),(1682,123158725460064),(1683,109959484973125),(1684,893018),(1685,136905372393653),(1686,11437990232082212454487),(1688,94904624722236330264117295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474192,get4 s2474192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164e4a486d718e1 0x27943c587bd0f4a 0x1b0c3c846d7904a 0x1e4a37bc7ed0fb2) (w 0x2ebc4fe470989c6 0xed423347658676 0x32233c4db09b2 0x20ba26cc5690ace)) (q (w 0x22722b4c815090e 0x121c5bb48df88be 0x1e403b800c91c7 0x147c416407580ea) (w 0x102419d846880ef 0x121c4724079881e 0x10bc4024469830a 0x23965a48797102a))) (q (q (w 0x82a4becb9f0676 0x2784203420b8736 0x25f6208897d173e 0x204a375cc0f0dd5) (w 0xfa24cdc7950862 0x2012064c0c90932 0x2be441187970846 0x102c53e84068933)) (q (w 0x278620384b11353 0x10944104a1d8682 0x34244274a438f2a 0x66401c8bb494b3) (w 0x120c57989f88073 0x2be648b81849557 0x2e3c5ec8d111371 0x2c362c6865913da)))) (q (q (q (w 0x1ee4007c3a7001d 0x2cb63e387810f82 0x95225ec4bd0019 0x206c3c78b0910fe) (w 0x274440142558f82 0x20fc01d87fe90ff 0x24ee1de893a8077 0x5f403e83490445)) (q (w 0x1040678937002a 0x138417d40cf88c2 0x88e166886482fb 0xd2668b88c716f1) (w 0xef441288cb102d 0x2c5451048658786 0x2bcc2cc4937845e 0x2d264cb8b5095e7))) (q (q (w 0x17ba5abc29313d1 0x12e400643fb87f6 0x2b6656c800e8973 0x3c0b9846d0995) (w 0x12de25b84b888db 0x101a05fc0bf00e9 0x30c55340d581aa 0x12e6222890e8187)) (q (w 0x5ae263816b0989 0x2a9e0b9827915b1 0x1e2256cc5f90fe1 0x15343d643218642) (w 0xacc11a8b7496c3 0xb6c2f5886919ea 0x8dc43d42b385ba 0xad415d82bd046a))))) (q (q (q (q (w 0xa9a11bc2b30562 0x10345a18aff01da 0x231c19d85ab0b2a 0xe7c4d442b18892) (w 0xace224833b157e 0x20243e88a3105f5 0x173c3f242b58fca 0x31a43c042bb8f9a)) (q (w 0xaf63de87c11452 0x1fa43f184a107f9 0x1edc3f387ed0fd6 0x28e051807485bb) (w 0xbee3cf82290f35 0x1fb21cfcb130f15 0xf0c16e43fd8a3a 0x25d432142dd8fce))) (q (q (w 0x1f4c1e187d48b9f 0x2e5616c893696eb 0x1ee25b1cb8516c5 0xc5419087fb1626) (w 0x1faa5d7c3d5079a 0x2a5a5dac785086a 0x11fc4e84a9786e2 0x1e04621878497b3)) (q (w 0x2c443e14bdd8f06 0x2c463c888291066 0x101c205816113e1 0x261422483330536) (w 0x21fa00ac017002a 0x4e623f8b130272 0x25be5c2834312dd 0x20ec40b82c50fe9)))) (q (q (q (w 0xb163cc87e10f96 0x1e6441d800f100d 0x265c0e249f1909a 0x1eec59687cb1a0a) (w 0x1dfa596cd190f7e 0x6a528cab514a2 0x1e343c08785090e 0xa0c145879a956b)) (q (w 0x2e146638780970b 0x255c19083d4970b 0x2be44a44321991a 0x30a2621c923181f) (w 0x145c3cd4c29884e 0x132c4d1863e98af 0x268e662883c8c7f 0x267a638c9771229))) (q (q (w 0x267e43982cd18b2 0x22fa62cc45b1139 0xedc3e942b38566 0xa0c3da43b78fae) (w 0x2ca264ccc370f06 0x2c4c4094c9f818e 0x165423084550f2a 0x200c4fc86b50cb2)) (q (w 0x7942a24cc5905a 0x185c3098b3b0322 0xb8416f821d152e 0x29c5a282f303d6) (w 0xb3449686d3015e 0x1e543ee8cc302e6 0x331413782a50536 0x187c34585d5108a)))))) (q (q (q (q (q (w 0x27e435a86b70d76 0x6fc11c882d0906 0x7963b987370df2 0x279a0f5c18d1601) (w 0x16210ecb5b080a 0x32bc45b8719036e 0x58c6404059852e 0x1134430834314b6)) (q (w 0x58c38c821c82c7 0xa742268a5b10c2 0x87615888be82c7 0x8fa158c3411351) (w 0x30bc48a44059236 0x278c40946138566 0x19642c6867b1706 0x344c35a86b90cba))) (q (q (w 0x200c023841b0b3a 0x12843e38c451162 0x213424186131042 0x7942788c468c2f) (w 0x2cfc40989d113c6 0x20841e186ad0f5e 0x196411482390c26 0x185c4a486b50c3e)) (q (w 0x20dc24187f1057e 0x796416884d0b76 0x238435a865910fd 0x79423084591026) (w 0x16ec41b84830fe2 0x26820f2c82d109a 0x2452278c2cd044e 0x7960f28a3f0126)))) (q (q (q (w 0x11cc09582f910f5 0x794563461388ea 0x9dc27846178f5e 0x185e637861689e3) (w 0x23e232ec61900a9 0x7960f2883f0c2e 0xcba30bc0c71739 0x128441646458c8a)) (q (w 0xeec2e98b648d5b 0x2ed43f145d3882e 0x1be624589568da7 0x31a2172c2e5101d) (w 0x235c40647198846 0x205c40587e50f12 0x218666887e28f5f 0x2064404894b13f1))) (q (q (w 0x2c1c3d2487b904a 0x22de412881d0fce 0x1f5c3c78c691035 0x22dc3e9491b8fd6) (w 0x2ef446b882c916f 0x213441b87f10f2a 0x255e16c88d69297 0xfe44a880d90f0d)) (q (w 0x60a1fccbc3177e 0x1f3c2418183883e 0x25463fe87fb0f0e 0x26a641d81730f31) (w 0x20c43ea8bed0051 0x345c40640298f7e 0x7943ca49e7991a 0x1dc60f28770958f))))) (q (q (q (q (w 0x20c441d84a11049 0x2c1e23f8c489603 0x2cee13c80b31991 0x103619b844b0819) (w 0x2d163d384870f45 0x1e243c681c50f31 0x3ee00980fa96b7 0x1d2009c01301f1)) (q (w 0x2f403a40bb8176 0x3d607a8074817b 0x214203ac0c100e9 0x13a428340c191da) (w 0x88e141822281f3 0x3432283cc011915 0xf341a448ed8502 0x28e600f8a388693))) (q (q (w 0xfe231fc41f0c7d 0x23a400243f987e2 0x2e0e1e68d10800b 0x2bd25cecc99174d) (w 0x8e44cf4af58e42 0x21ee4f6887a933f 0x2132309c01f0c25 0xf5a5d3c83b074e)) (q (w 0xd4c1ea4bb59a3e 0xac4079434d869a 0x110c4f0407d80fa 0x17b41cb42b18676) (w 0x211c2a587f3045e 0x20bc1e1884b109e 0x2bc0ed89ca86a7 0x1f2401b889114e2)))) (q (q (q (w 0xa4c5e48a590f2e 0x27a42ac826f0532 0x138c1a987df1226 0x1cec3bb885319fa) (w 0x152c41787f30dfa 0x208c425884f108e 0x17ac1718d30806f 0xb8e11785c90b8a)) (q (w 0x129441c82b119d1 0xd4e429882f006e 0x12bc0c284c30269 0x171433882c70156) (w 0x77443485e3152e 0x11c41b8837303b6 0xdbc1b882368157 0x11c4055813586e6))) (q (q (w 0x20bc37e873b0eee 0x2ae1f8884f108e 0x15142af855d15a9 0xc8c18042378a86) (w 0x177c20384eb061a 0xefc43484110b8a 0x201437d8a48858f 0x20e429f82b109d6)) (q (w 0xb1c2518395071e 0x48411b81db03ba 0x1ddc0558479024a 0x211c2a586fd0e76) (w 0x20bc1de884b109e 0x4d2055c49f0d16 0x13b40ef854508e2 0x1ddc42983530156))))))) (q (q (q (q (q (q (w 0x20bc3f986fd0e76 0x196435d8815006e 0x18bc35b868b0d6a 0x15a42cc86af0c6a) (w 0x212c42788470a96 0x156449f85008157 0x20541de84ed0d0e 0x4d63bb873b0dfa)) (q (w 0x17242f5855f1129 0x212c427854b026a 0x1cec37e89430d16 0x11d409281230eee) (w 0x18d4239837106e6 0x4d64238815077a 0x4d4420855b192d 0x1a2c31a80ab1286))) (q (q (w 0xef42cc86b70d5e 0x1cec3bb88150ad2 0x152c41787f30dfa 0xdc425884f108e) (w 0x20c5788bf48157 0x33a43b28cfc826b 0x212c01b80ab10a6 0x1edc4af8d0a806f)) (q (w 0x6ec1fe879e8157 0x1f943c280ab18fa 0x2ba4228845f0fc6 0x1fd412887e913aa) (w 0x572055c4b90fce 0x6120aec2990896 0x1f9a163c8b30936 0x1faa186c4a11192)))) (q (q (q (w 0x1f9a186c30d18b2 0xd4e508877d116a 0xe2c1d4864d0c15 0x1fac58384c5024e) (w 0x11cc04b812b06a6 0xc5c3f1830d08ea 0x6141ea8307062a 0x19642c686350cf6)) (q (w 0x15cc35a86af0d72 0xc363f28487077a 0xc093806b06e9 0x15341de847508e6) (w 0x192c304847305f2 0xdec3a981f10bba 0x167409883d50b32 0x1b641de847f07ae))) (q (q (w 0x35426889688007 0x10c46389870676 0x1a035c4491162 0x1e3628b69035e) (w 0x1f9c098c5b91195 0x1e140b984c70942 0x120c4e887e5167e 0x1fcc35c867b0cb2)) (q (w 0x1f920f8c6b50a4a 0x7c44e886d3167e 0x196426087e90906 0x1f8c35a85250fe6) (w 0x1fd44398cad03e3 0xc3218bc7e30f6e 0x254c2dc8c550692 0x1fa43f284871796))))) (q (q (q (q (w 0x1fb461187f50982 0x116c487430d9862 0xc36618830d0fd6 0x1e143f381730cc9) (w 0xd2620884610892 0xc342c885b91255 0x19b4008430d8fda 0x1f321a9c4a1090e)) (q (w 0x175c27a4375931e 0x104416e437b8942 0x2b342c780ab1196 0x1f344a985b918fa) (w 0x2ae5e987e9061a 0x308216ec5b903f9 0x265c007438b95da 0x2aa1cac011071f))) (q (q (w 0x1fb41868bd30716 0xc36241837a8157 0x196446c86410005 0x11fc4c086790cee) (w 0x25341114003884e 0x1fd424387e88717 0xf643738108872f 0xf664588caa8213)) (q (w 0x1fac3f484830fe9 0xe5c3f288ad07fb 0x3ea1cbc3fd0b76 0x3ee13288a102be) (w 0x19dc46c89310b3d 0x1fa43fa84a1098a 0xe5c1ef8249056e 0xe9c21f87e70822)))) (q (q (q (w 0x332c3f884510fd6 0xf7e14b88eb0fc6 0x3ee14b81b701f5 0x994450815f135d) (w 0x14bc3f843fd852e 0x1e7c14b84279996 0x1d41fe80ab0366 0x10fc1ef80fb07da)) (q (w 0xa5c47587e3119e 0x15a1efcabd0156 0x11c0fd811d1712 0x23ac59f86171632) (w 0x304418f4047852e 0x22c40d0801701f6 0x92c12481fb11d6 0x26c44a04017852e))) (q (q (w 0x10fc07d86b3166a 0x92412581fb002e 0x11c02283df1996 0x5e055829711d6) (w 0xf7c00b83e107b1 0x5e14b8ccb11d6 0x23ac665845107b1 0x23ac21387e2808f)) (q (w 0x60e1e18182823b 0x1f9c1cb81a18fd2 0x4743cf88b1087e 0x1fac3c280170f9a) (w 0x35c6554047808e 0x2ac2b981a10fce 0x4763c287eb072e 0x4743f882030fe9)))))) (q (q (q (q (q (w 0x14400b87cd0156 0x2b6200bc0470542 0x5c0dd80470542 0x1fd200bccbd0156) (w 0x1edc1cb87cd09e2 0x2af459f879f002e 0x1462dc87f0808f 0x148c0288a471865)) (q (w 0x7c449840518f3e 0x26ca08ec7f5062e 0xe8c3f38741093e 0x2b343f487f10306) (w 0x2e7417082d3032e 0x47457687cd12be 0x17544b38a170402 0x1ae435d861f0cf6))) (q (q (w 0x1c5c3f589490d6a 0xa0c1cb80ab0db2 0x1443db80470f0a 0x5e00b87f51792) (w 0x5e00b8451121d 0x2ac1018c2d0f6d 0x1fd400b87e5072e 0x1463c280478fd6)) (q (w 0x2f2411181eb0575 0x2c2432f86231866 0x6ec22287b70fce 0x2ac3c2804500a2) (w 0x1fd400b87e5072e 0x4761018bca80a3 0x1ad43fa83970156 0x1f9418a86e30cb2)))) (q (q (q (w 0x1f9c3f587f5002e 0x1f8c028845f089a 0x1e1422d804680a3 0x11a028c05108c2) (w 0xdd2023c051113a 0x16943cf41eb80a2 0x1443fa839709e2 0x11e023878503d6)) (q (w 0x2ac02382030f6d 0xacc61d40478fea 0x14602387f10156 0x1445c084ef0479) (w 0x2b4420286b5004a 0x24c45e4827110ea 0x1f941cb87530e2e 0x8e402387f1002e))) (q (q (w 0xa028c7f5044e 0x1f943fa87e90942 0x1fac02387f1002e 0x1f9c2ca87e308be) (w 0x1edc14882a3188a 0x16ec683400380a2 0xe5c3f381a10fd6 0x11c00187850fe2)) (q (w 0x1edc0358c3a80a3 0xe5c05589311676 0x11c3f880170fca 0xc3fa80510f0a) (w 0x1460238c3c8007 0x17e2055c0b31885 0x1f3402387f10536 0xe2c3db41eb8006))))) (q (q (q (q (w 0x1f9422d891f119e 0x1f340288ac10f0a 0x166435a861f0006 0x1fd41cb80471262) (w 0xd242ca4003802e 0x1fa400187eb03d6 0x24c42cc86b90cf6 0x14402383970fea)) (q (w 0x5e16681c48007 0xd04028c385063d 0x26e04d8ada83d7 0x7c621d8343080d) (w 0x1e4a100c4b70b6d 0x332c66742238a9a 0x9bc2a4823d851a 0x8f43d9424b96c2))) (q (q (w 0x8f613785490496 0x2042125c54d1001 0x153440f42bb8a9a 0xd262a68834862f) (w 0x82a1bac0ef1199 0x3b6205840701da 0xb1a105c29906e9 0x2b3439842c7890e)) (q (w 0x2cc2d2822286eb 0x112419383750576 0xdd624182c30452 0x10d43aa81310575) (w 0xdd41258c2f0446 0x1fbc34d43758e62 0x244c0d182111432 0x14d42b286110afa)))) (q (q (q (w 0x12842f6847312ea 0x120c39885470786 0x22bc35786350d6a 0xa0c111438b9a52) (w 0xc5a1bacc2f06ea 0xb0c11483750716 0xdd669487310b72 0x26821c5c54d1079)) (q (w 0xb0c1148d290906 0x8f61ba823d16c2 0x1cc41bac5651225 0xee61dc84d4872f) (w 0x15ea1ecc5650e61 0xed42a383d90b7a 0x8f400143d98e62 0x120c4ff83f487bf))) (q (q (w 0xf7c64743e18786 0xf7e1a487311a56 0xf641ef8527199d 0xf66125839716c2) (w 0x321efc52916c1 0xf621f6c4b1096a 0x92a1cbc39707be 0x10742198317117e)) (q (w 0x92c32884d887b3 0xf6411183170576 0x10dc20e84290866 0x120c69443d98e62) (w 0x1b5435088d91752 0xf661cb8a1907b2 0x15f410883a517c1 0x9ec39885bd0a8e)))))))) (q (q (q (q (q (q (q (w 0x96431e43df8692 0x2864117827b07be 0xf642b28be1072e 0x28645f082d90e62) (w 0x9bc1f74259872e 0xb0c46f85910446 0x257c18b8047090e 0x6ec25c82bb191e)) (q (w 0x16e4694839700c6 0xf663988259199e 0x9bc1cb89571431 0x323c66581c70446) (w 0xf641a48047047a 0x96466785b91a52 0x8f61c580478e62 0x174212cc3b50b05))) (q (q (w 0x143411e438b9376 0xf6625d84bc872f 0x24421efc0bd0231 0x14445b043ef98fa) (w 0x109e287823c87fb 0x167223cc4a11a51 0xa5458b449b8d9e 0x12f625a8768895f)) (q (w 0xc0c05d80e70231 0xed422e8a1306d2 0x327a08cc0411a1e 0x2d5400644c3853e) (w 0x5ba268c3d9133a 0x286418b834908f2 0x323c47388c715d2 0xef424384270496)))) (q (q (q (w 0x333c39885b91a52 0x2cc6074479872e 0x11e6694848708f2 0x333c23c8acd0575) (w 0x109c1258731072e 0xd2425c831688f3 0x2b3415d842b0832 0x1cc41cb8ccf08f2)) (q (w 0xff215dc4270496 0x88c213824b18de 0xe5c667823d0576 0xc1c05283ea8447) (w 0x1a0430f84f9048a 0xb3443981950d6a 0xa94151879d0e06 0x1f6c2718ac904de))) (q (q (w 0x88c07f8459157a 0x144410187d88497 0xeda15dc2a70f3a 0x131c069849f073a) (w 0xd64301867b0216 0x27e459086b50d72 0x1f5421a81730906 0x2b343e780630fae)) (q (w 0x9bc15d82a10f6a 0x332c12587830446 0x2aac29c89548497 0x1ef215dc4830786) (w 0x168441082c30376 0x2ddc32c86b50a42 0x10442438427062a 0x202440c845b0ff2))))) (q (q (q (q (w 0xc5e001844508a2 0x2e521a4c445104a 0x143c40e41a5834a 0x111422d87f90692) (w 0x69428e87ce8693 0xc4f6826f09d2 0x31f43ce43598b22 0xe5e001895f045e)) (q (w 0x1e743aa89770f69 0x1f843c187d50fa2 0xcb40f383be87fb 0x36c5fa82c1090e) (w 0x1e043a1878d17ba 0x1bc0d481a7174a 0x30fc5ca82d90d86 0x36e575800312ee))) (q (q (w 0x36c3bf8b5d0f41 0x15ac006814707fa 0x40c24f85b70ada 0x18b4307826f07f2) (w 0x195430d85ff0c1a 0x17942f785870b22 0x27b42088359072e 0x36e27484fb0006)) (q (w 0x1e9c3d18d0b0efd 0xa6c3cd87b305f6 0x27c0de4103852e 0x301c602409f8f36) (w 0x1e8c3bf8b45013e 0x27b408182dd0f66 0xd2422f844508a2 0x16ec2c8409f8006)))) (q (q (q (w 0x1fdc6858786828f 0x1e34059880a834f 0x14740d388068353 0xae430d82410352) (w 0xa5c6488229180e 0x36c04f814704de 0x117c2dd84fb09d2 0x111422889ed08b6)) (q (w 0x24d204fc0030692 0x159410085b7099e 0x26242d040db8b76 0xafc0d3c23d062a) (w 0xb9440787ff1086 0x114422d83490006 0x335c04f80db0822 0x23e204fc45b01b6))) (q (q (w 0xde42d040db88b6 0x245432c89770d6a 0x200c023831516ee 0x2134409882d090e) (w 0x16ec04f80db107e 0x1114228845b0822 0x164414d8be6813f 0x18b419189f281b7)) (q (w 0x2f8c0dec58707f6 0x8bc06c859104de 0x201c3cc80db0fc2 0x116c22f84110b76) (w 0xd24222845113da 0x15cc22d8b7f0006 0x116c63840db813e 0x79e2dd809f0ae6)))))) (q (q (q (q (q (w 0x1e1a11ec52f0efd 0x1fec3dc87f70eaa 0x40c17dc52f0583 0x117c208814704de) (w 0xc1a4845108b6 0x40e0f380db013e 0x1e9c3d187550efd 0xc445a941478f36)) (q (w 0x1b6c05a8a75030e 0xf1435a813512aa 0x2d6c55a854b090e 0x1e4c3a187070f1a) (w 0x280a09ac2d904e6 0x61e4088c3f15a6 0x4d43c08cbb19bd 0xbec1fe8bc9030e))) (q (q (w 0x27b4208826f0582 0x4d64af85730006 0x11142dd81030b22 0xd24228845b08be) (w 0x27e0f380db013e 0x20a440787550f21 0x25d461240db8f86 0x1f641728315045e)) (q (w 0xc4f687ff101e 0x1e1c36187ce8207 0x1f3a0c3c6270a1e 0x8bc2e741e79826) (w 0xc081818713da 0x1114228845f08b6 0xc5447142fb8822 0xbec3e887d50fc2)))) (q (q (q (w 0x13840c388b303ce 0x116c22f84110206 0x1114001845113da 0x61e24388e08207) (w 0x1ffc40782e5034d 0xb745bf82bf1252 0x15ac59c41a78006 0x10440d38705075e)) (q (w 0x342dd845108b6 0x27c08182e705d2 0x207422d89cc8207 0x6f2081c4450206) (w 0x1f7442280d909c6 0x2f920d3c8210f2a 0x257c13781a7026a 0x69c620841113da))) (q (q (w 0x117c20885bb04de 0x111422889ed08b6 0x16ec2c8895f0206 0x2a2406c81bc826b) (w 0x9cc41241a78f7a 0xc5a0dec2d710ce 0x69c0de82b904e6 0x27b422f84110d46)) (q (w 0xc16b844508a2 0xc8c665826f12be 0x40c09a85650a02 0x14a41fe41a7813e) (w 0x10442dd81a70f9e 0xc228845b08be 0x69e09a8ccb04de 0x69c3c18709126d))))) (q (q (q (q (w 0x332c281826f0346 0x27b422f81350aca 0x27c16b844508a2 0xb0209ac1030006) (w 0x2e145f481470a52 0xba4006856f1226 0x1144208813505ce 0xc04f845b08be)) (q (w 0x16ec638409f8206 0x40c04f81bb08b6 0x40e2da8bd6813f 0x1e6209ac3c30afd) (w 0x243a0d3c8070e32 0xdfc1f2409f813e 0x6ee02b89bb09aa 0xe2003c6bf000d))) (q (q (w 0x2c4c3e341bd835a 0x1f2a0f3c82d158e 0x1ef43e08a2918ea 0x1eec208844908b6) (w 0x18fa139c8eb0b2a 0x14bc3e342e5874e 0x9cc3dc8ccb05f7 0xa9c3da879b0f02)) (q (w 0xc461c181fe84e7 0x128458d81010c6d 0x12b42f54317886e 0x152c59043498956) (w 0x1ffc21a83a702e6 0x20cc3c887c3107a 0x1f140a9800e86b3 0x54e3c988351002)))) (q (q (q (w 0x252c241829b050d 0x8e40f2826f105a 0x1ea21bcc09f106e 0x24ec1eb437f8a5e) (w 0x19dc46c8010877f 0x21342ad8848878b 0xd4c3c843f99086 0xde414b87c687f7)) (q (w 0x1cf41ca882a86f3 0x1ffc2ad8800872b 0x27c1ca872887fb 0x120c1c744198ab6) (w 0x20a404f872913f2 0x25e4443438f8832 0x1efc3c087b51a36 0x1f746308d1a8833))) (q (q (w 0x11e61fe880288bf 0x208225cc47f10fd 0x2b1c416883708be 0x133e035891488bf) (w 0x236431885330b3d 0x2ef415f892d0c76 0x2b1c3f887dd045e 0x20b404f88370906)) (q (w 0x12e2275c845109a 0x204c13686b50cb2 0x20b424188d30892 0xa5c04f8837109a) (w 0x1fc2299c4eb119e 0x190423985311a42 0xf0c263867711b2 0x104429988210942))))))) (q (q (q (q (q (q (w 0x2b1c0b984eb119e 0x20dc422884d0906 0x1dc2298c82d013e 0xde44694533813e) (w 0x1ad432c83511026 0x1f1c29984eb1292 0x20dc42684830a62 0x13ae563809f105a)) (q (w 0x13aa298c6991365 0x2f5c39e45338a42 0x156c41445359292 0x150e394873d0906) (w 0x15162ca84490e09 0x112448f8bcf11ad 0xaa41ac82830006 0x20a404f87290a86))) (q (q (w 0xd66617879109d6 0xa844c2838f08f1 0x1e442a5835909d6 0x1fb21acc4eb0ab6) (w 0x13ac35d85d50a56 0x151414b80110fb2 0xd643d585930552 0x27c39485430f22)) (q (w 0xaa6275855b1052 0x1eac1acc52309d5 0x14cc63783fc871f 0x1fb21c7c4eb071e) (w 0x131c33b88d91a42 0x5cc40e841f0942 0x152c1c787910552 0x1ca42a1883d1052)))) (q (q (q (w 0x13aa154c4eb013e 0xaa61fc82a90a16 0x212403583951001 0x13ac04f88350552) (w 0x22fc0a9438f8f26 0xe3c42485590e7a 0x54e275809f0552 0x212439e87ef11d9)) (q (w 0xa9415187ad0f8a 0x13ac04f815302c6 0x14bc3e741538552 0xc16c879d071f) (w 0xfe629787a6872b 0xdf2081c10315c9 0x23c31782e30612 0x77c0a481250242))) (q (q (w 0x227c35b86af0a7a 0x2f5c5cd8b6d0936 0x1e743cd8483074e 0x1d1c38587a70f42) (w 0x2f241ca81030d9a 0x58c2ae826f0006 0xa942ac82a9117e 0x54c275854b0546)) (q (w 0x27c15284eb184e 0x201c29787b2811f 0x22fc15284eb011e 0xfaa047c5590552) (w 0x22fc4e7805180a2 0x10fc15485591562 0x52611e87868207 0x18f41d28aa51075))))) (q (q (q (q (w 0xb6411782570c52 0x2a9a0a9c38f0436 0x1e7415f848305b2 0x1ecc3d387a10f52) (w 0x2edc0d6814902a6 0x9bc06982610206 0x22fc04f808f09d6 0x2ac400185030346)) (q (w 0xe72081c2a90ab2 0x40e46581030b4e 0xa8404784cf0551 0x156407882a68293) (w 0x3c604781490552 0x2c8a0a9c699157d 0x279c40b878917de 0x1ad42cc89f084af))) (q (q (w 0x98645986590cee 0x321c12b893b0641 0x3c40a98c9d04c2 0xaa427585590a92) (w 0x27c0818d19011e 0xefc3bc408f8292 0x5941308b330362 0x16a468c854904ce)) (q (w 0x28c05280bf02fe 0x140c46980530142 0x2e1c22684450822 0x140420188bf1562) (w 0xaa404785910ab2 0x95c09c81a880a7 0x32641628c870d4a 0x2cb413382610452)))) (q (q (q (w 0x16a42a48d190006 0x234c029859109d6 0x113422288bf011e 0xaa42ac85010806) (w 0x13aa029c08f0b2a 0x152c4fc408f8a5e 0x19dc46c87a70f66 0x1e943d384a10996)) (q (w 0x14c0b9808f0f5a 0xe9c2ac82a91226 0x13ac11e843509d6 0x15641548abd1226) (w 0xaa448984eb06fe 0x54454b408f8ab2 0x11cc56f8b05059e 0x19042ea859f08ea))) (q (q (w 0x131c33b867f11b2 0x12841e1854b0906 0x107c0b9821b0516 0x1e843fd88070abe) (w 0x1b743ab87870ff2 0x23c3fe88010e36 0x13ac2ac8abd1226 0x70a047c0530552)) (q (w 0x1b2c35c867b0aea 0x1fdc3fc87fb100e 0x2d2436540bf9002 0x1e8c3d287a70f66) (w 0x2122078cd190a5e 0x2fc0788811137a 0x1b6a05fcd19171e 0x20d4078c80d10de)))))) (q (q (q (q (q (w 0x13ac68c80bf1076 0x23c4898b8f13da 0x23e2ac82a900a6 0x2fe3fc86830f15) (w 0x3c3d28b3f0f15 0x26ac35c867b0a5e 0x1fe440d882513ca 0x2cfc1fc4103903e)) (q (w 0x32c43f441398ff6 0x4e40a8c78d0293 0x40c1e188271062 0x14c04789ed16ea) (w 0x14844a8416589d6 0x5fe04784eb02ca 0x2c043cc89a905c9 0x5fc41d88070fc2))) (q (q (w 0x13ac0b2808f00a6 0x120c1e28b5082ff 0x34644de880a8353 0x5fc20d81a90272) (w 0xfd209cc4eb02ca 0x8cc118858d0e9a 0x27e415d8aab0d6a 0x32f43dc41a98942)) (q (w 0xaec0d48227171e 0x1f3c3fd854b0942 0x13ec09c88010dba 0x13ac1548053011e) (w 0xdfa09cc17f02ca 0x14c0bf8b8f167e 0x86e27581390ffa 0x140411b832318e5)))) (q (q (q (w 0x13b429c853b01ba 0x17b4314858d0d16 0x14d411386b50d6e 0x3c206ec54b0ab2) (w 0x1f041518ac91a32 0x20d43eb821b01ba 0x4e43b386ed0e56 0xaa4047816502fe)) (q (w 0x2cfc40b408f89d6 0x20c45d38c790cde 0x5fc047883b100e 0x3764de8808811f) (w 0x27944128103171e 0x14c0b2808f0ff2 0x374412408f89d6 0x31bc3cc40dd8ff2))) (q (q (w 0x3c63f08b1d18f2 0x1f2c62281830f31 0x20ec40b8d1901e2 0x2faa078c8310fc2) (w 0x21e2081c7cb1972 0x31e43218c6f0cc6 0x40e3f08103044e 0x107c3cc85a518f1)) (q (w 0x2f8c07884550206 0x14c580883b011e 0x2f3433140f189d6 0xf0c41841039586) (w 0x198459a40f181e2 0xadc52b87b30273 0x17544b880a5039e 0x19e433f87cb0cb2))))) (q (q (q (q (w 0x205c68c8a9f164e 0x2b043cc841f1602 0x2bb45f541659076 0x3c456089a902ca) (w 0x23c02982a909d6 0x1e0c63189aa81e3 0x1e320bfc7db076e 0x5bc2a586c90352)) (q (w 0x107c0bf41a982d2 0x8de11382ba8437 0x60c3bf8c450f36 0x8f624184a10a96) (w 0x107c0b983c5098d 0x8f43ce8ac10efe 0x1ea43d384a10906 0x23c27583590f5a))) (q (q (w 0x138c636423d81e2 0x209c1e188350a6a 0x1ad43148d2c84af 0x1f0465c89231356) (w 0x31bc41a87d704ae 0xaee3308c9a84af 0x23c15484eb04ae 0x54212bc23d01e2)) (q (w 0x2de40bf81a90942 0xaec1a584fb18de 0x13ac475892313da 0x8f412b80f100a6) (w 0x6820a8c2a9011e 0x128411b417f9962 0x1e4c3c687810a96 0x89c54d8b668343)))) (q (q (q (w 0x11542a587bf059a 0x11f4500873d0906 0x13ac12b81a102fe 0x54415082a504de) (w 0x5fe04780f1047a 0x1f543c184830435 0xaec0a882a502fe 0x23c02982a909d6)) (q (w 0x3c612b823d01e2 0x126c0a8c2d90005 0x206424187bd059a 0x5fe13c881b02e6) (w 0x2de435c867b1a05 0x5cc0bf8cb90ec2 0x120c40f854b0f16 0x23c637881b1032))) (q (q (w 0x5fe02980f109d6 0x3c40bf83590f49 0xadc52b417f80a6 0x1aec05285d5039e) (w 0x23ac208876110f6 0x1e2c3d28297119e 0x1f4c56082bb0dae 0x13ac2a5848302fe)) (q (w 0x206c40f808f0552 0x209407880531032 0x14e04f805301e2 0x244c4a082070449) (w 0xecc24b84de811f 0x5cc145810a81e3 0x68605281ce82ff 0x2b0a0d4c2551019))))))))) (q (q (q (q (q (q (q (q (w 0x104c18384c506c2 0xdb443441cf93c6 0x13940928a490b8e 0x86e05e83ea840f) (w 0x8de5548bab04cd 0x8d627382350bc9 0x4a11ec4a5160d 0x5864d988a902c2)) (q (w 0x2b0a12bc3030a01 0x20a154c47305fe 0x1422162c8d90446 0xba44b78b3104c6) (w 0x12cc1a382e585ce 0x1cec37e886a8613 0xd8622388a286b3 0x23da1b6c0f50145))) (q (q (w 0x131a1bfc0571376 0x222c625405b80b6 0x2ffa1c7c2cd0502 0xe56209848b15ce) (w 0x1dec101838f0e95 0x148c3b9877b0a9a 0x19c03480490bd2 0x2a54025804d00ca)) (q (w 0xece18d83e4871f 0x1341c785110ea1 0x19c02580690092 0xb34625438f80ca) (w 0x11940cf8b02877f 0xdd43b543c5818e 0x1d1c28f87730a1a 0x9ec3a783f9871e)))) (q (q (q (w 0x1116250876287fb 0x2912232c0d319c9 0x132e222847987fa 0x132a267c0d31815) (w 0x15943b544cb883a 0x137e28f87730a1a 0x15ec3a98547113d 0xff404484df0b7a)) (q (w 0x1dcc1da83f90e9e 0x1dec29287570a3e 0x3b45fd847887f3 0xcec4d9843d093e) (w 0xfe43b384cb0ebe 0x14943ab850d0ed6 0x103c225846489bf 0x1a9c24f88fb080e))) (q (q (w 0x1d6c214858b08f2 0x132c3af833b09be 0x1d5c1fe8085010e 0x1d9c286876b0a4a) (w 0x23cc5ff408587f2 0x152c2bb86910cf6 0x22c02585590bd2 0x19c032804d0092)) (q (w 0x27c3b3808900d2 0x1d3a044c0850eee 0x1d0c3af81831226 0xe3c3a38b3f11a6) (w 0x1ddc04f87670ec6 0x14843b943f9810a 0x1d7c2a9839487fb 0x1d6c1fe8757130a))))) (q (q (q (q (w 0x1d9c241808907f2 0x1d8c0428777013e 0x2d641df40898ee6 0x1d1c13782a10e96) (w 0xe560428777071e 0x120c1ca8ccb0111 0x1ddc04f87670ec6 0x1d42044c77b010a)) (q (w 0x12402680890a1e 0x194033804b00d2 0x26143bb43958eae 0x16721cac395010a) (w 0x2943ad89cf08fa 0x187c46c8241128e 0xb341df863d0c76 0x89c152874304de))) (q (q (w 0xa843a5829b0e9e 0x1d1c0428777072a 0x33a1cac77b071e 0x2cfc3a340cf958a) (w 0xefe0428777071e 0x33a186c41b0619 0x163423088b10b72 0xdec33c87570b2e)) (q (w 0x1d9c22284130386 0x1d7c043808b013e 0x1240268751072a 0x194033804b00d2) (w 0x121c1c78747054a 0x2143bb80890ec6 0x1d0c1df875b0ef6 0x21404f8776819f)))) (q (q (q (w 0xadc0d0874a877f 0x1d6c2ce8b131706 0x196446c875715da 0x1d3c33c867706f6) (w 0x18fc24184c9083e 0xf0c1df8767088a 0xe3c3a380870116 0x2243a880850eee)) (q (w 0x12c0348049009a 0xe543af806500ce 0x1263b180cf0ef6 0x2a02025c4931469) (w 0x60c412404d87b2 0x20ec41887e10f32 0x134c00887fa80cb 0x163443788d90cf2))) (q (q (w 0x19e1fa81030cc6 0x372034c72d0fc1 0x28a43e0406780ce 0x1fe42168808810b) (w 0x8442c04087972e 0x226162863b1806 0x1cea045c50b0e6d 0x27c39540cf8a1a)) (q (w 0x1be438341038942 0x27ec39f870f0e3e 0x1c6c3858977159a 0x142c28785110e6e) (w 0x198c459809f0e56 0xcc067810307fe 0x68639383c3005e 0x684045c5b90115)))))) (q (q (q (q (q (w 0x22c06741a1819e 0xade25d8bde8117 0x10dc0b988fd0b15 0x1c6a1bdc02d005e) (w 0x684391850f118e 0x54a045c0cf0116 0x218c00a80f315fe 0x1c6c19d80ed0816)) (q (w 0x1cbc291870b0a42 0x16e439b40158116 0x30ac3874015802a 0x1cbc29087370406) (w 0x1c6c39f871f0116 0x10fc22684490e0e 0x5604f872b002a 0x1c2a067c5210e6d))) (q (q (w 0x113459b80f38a52 0x54e00a88c70e36 0x1c7c113842f0c49 0x1c3c46587131932) (w 0xb40178977195e 0x54463871b0062 0x54c383808b0e5e 0x54463871b01e6)) (q (w 0x1c2c63e80ce802b 0x424059870f0a52 0xeec016802f062a 0x54391871f082a) (w 0x9bc66580ce8063 0x40c39340318062 0x1b8c32a83f307ee 0xeec01780330e7e)))) (q (q (q (w 0xc5400a8723082a 0x30e439b40cf8e3e 0x1cac29485210e16 0xc60188707019e) (w 0x19a430381730215 0xf0c081870707ee 0x332c3938cb304de 0x18c395841b0b72)) (q (w 0xb401780330e6e 0x148401880150e46 0x1c2c62c8ace8063 0x5fa031c0310e36) (w 0x1c1c031872b083e 0xbc5768abd0e16 0x1c6c00a8723005a 0x1c1a031c5ff0062))) (q (q (w 0x1c6c01780271582 0x18c38f85ff0062 0x5fc15d870a804f 0x9c3878c450e0e) (w 0xb4017872b0826 0xc438d80150e46 0x1c7c2ff808b0e5e 0x154c39b402780c6)) (q (w 0x1cfc3878c5910e6 0x1c6c013845b119e 0x42a013c6af0062 0xbc0b98279083e) (w 0x192439f402d805a 0x1c1c622870f0e4e 0x1c4c04f872b005a 0x1c6c00a8723004e))))) (q (q (q (q (w 0x9e2ff86af0062 0x1c9c1e1810307fd 0x54391802f0066 0x1cea00ac02707e6) (w 0x2d8a013c0150a4a 0x2cd438d8aaf14c2 0xa14385870f004e 0x1cec045872f051a)) (q (w 0x39a013c26f002a 0x9c5b2402d994e 0x105c55b860d0d4e 0xfc438f80150e76) (w 0x105c32b8ab6804f 0x9ec1f880150e76 0x5439d80270e26 0x149438d40278e3e))) (q (q (w 0x3b2018c0150e76 0x29e2031c33b0896 0x1c9c38f873f1656 0x18c383827f0e66) (w 0x217c38980150e76 0x1cbc01387230062 0xac439540cf8116 0x22c3978031019e)) (q (w 0x168a013c0270e46 0xc6223804d0ae2 0x1c2c067c0151519 0x13645874027804e) (w 0x5428f873a81e7 0xafc50687368207 0xa3c399873f0612 0x2d0c38d87070872)))) (q (q (q (w 0x230c1588a5d0e2e 0x9c00a873b0966 0x132084c08b0e5e 0x9c2208a5d0372) (w 0xdea085c08b0e5e 0x1cac0858707051e 0x42600a873b0212 0xa3c212802315d5)) (q (w 0x1c8c1e180150e76 0x992011c7270212 0x1c2c0d982990cc2 0x22e4210871b019e) (w 0x5439d802f0066 0x1c9c1e1808b0e5e 0x8c38381090e46 0x66c016800c8213))) (q (q (w 0x185c45d85b3155e 0xa14385870f0366 0x1c1c084826f051a 0x9c00a873b0046) (w 0x1cba011c08b0e5e 0x1c8a016c08b0c22 0x1cbc2088421009a 0x42600a873b0116)) (q (w 0x1c4c13d88c100e5 0x42e00a873b0046 0x1cfc38b82d70111 0x1cac2de8201076a) (w 0x13438d872316e6 0x6c408584110212 0xcc3938565005a 0x18ac306808b0e5e))))))) (q (q (q (q (q (q (w 0x8c389827b00e6 0x40c39b80150e76 0x10741e188b8805b 0x5439d802f0066) (w 0x297c0f58b6e8067 0x1c8c031844101da 0x9c045872f0066 0xcc1e2872a8067)) (q (w 0x9c016870f0e4e 0x1cec011871304f6 0x238438b402d802a 0x1c5a019c62711b2) (w 0x11f4019807380de 0x8c389827b005e 0x1ca019c0150e76 0x8c389827b005e))) (q (q (w 0x2eb2017c0150e76 0x1c6c0b0833b143a 0x104421c872307d2 0x18b4354858b0b7e) (w 0x22c3978033005e 0xb4383837b0e56 0x1cec011871304f6 0x1cfc3858027002a)) (q (w 0x10a445e4015819e 0x2082011c3bd08fe 0x3a408b4027983a 0x112c203402d8176) (w 0xce5dc87f2805f 0x20ca039c525100d 0x1244364089826e 0x2ee02485dc8117)))) (q (q (q (w 0x13a067c0490bc1 0x1242e6404f8092 0x54024806c81db 0x12400a85e680db) (w 0x5402485ea8207 0x5402488688213 0x4de00a887c8217 0x54e00a804914a9)) (q (w 0x58602480150c65 0x172a0d0c0150b89 0x541d141b9802a 0x9fe00a8a6283d7) (w 0x1a1a1bdc0150bb5 0x921c7c0150092 0x2dc2012c049002a 0x545394395802a))) (q (q (w 0xeee00a8a4c8747 0x28e21dfc015078d 0x2a421e3c0150092 0x5aa1fbc049002a) (w 0x124309416b802a 0x5454b43f9802a 0x12417143fd8092 0x12416342e3802a)) (q (w 0x1241a442c7802a 0x1241034349802a 0x1241ac4015802a 0x36413e825e8093) (w 0xd6609b80ba840f 0x20743fc851d0f49 0xb2e1658ccc87ff 0x20720dcc1b90c15))))) (q (q (q (q (w 0x1964002440f8dee 0x73e33d81ce800b 0x33a217c0e90811 0x11ec23b837b090a) (w 0x208c250882e8873 0x153c05d44459072 0xcc2f244478aa2 0x3bc5af868c88cb)) (q (w 0x1e44212881c88f3 0x209421d883a88f7 0x1364542800c890b 0xb9c26644c98d0a) (w 0x1ff428e883285cf 0x1e1c2908ac68997 0x1f1c5de845e899b 0xaf615e87b488bf))) (q (q (w 0xfa226cc6ad1041 0x18402e44df80ea 0x139625d899c80bb 0x1ff2236c3a708d9) (w 0x1f3c3c387f91962 0x7740ed83fc89d7 0x1426090812307fb 0xa2c0bf80e30219)) (q (w 0x159c53e40e382e6 0x43645f89b31152 0x1ee03f807b097d 0x20b203fc50d1051) (w 0x1964192417f91ea 0x12fe16683268517 0x20642c2898504de 0x2cc1458b0907ae)))) (q (q (q (w 0xa2c418452f9062 0x2cc29787fb12fe 0xf5c2c282408517 0xb3419286590c3e) (w 0x209a297c0b30506 0xa2c2158533813e 0x148463e882c8517 0x14ee14587bf0a73)) (q (w 0x12a425382f10211 0x9e40b783a30baa 0x1f5427186b50d76 0x1ba409c882b1752) (w 0x11244f688191232 0x5cc63e882d079a 0x1fec458845b104e 0x15e414587bf0a76))) (q (q (w 0xa2c3df8c7d105a 0x24c3c6416f9062 0x31bc3fd428b82de 0x5be0b7878d0a42) (w 0x5be0b785b91059 0x116e35a89a70005 0xd6a0b7c16f0515 0x20b40b7880b1972)) (q (w 0x27242ca428b98fa 0xe4c036435b8b12 0xb4c0f586150e82 0x24b4170819103c2) (w 0x138c4d28893044e 0x20ac02987d50052 0x1fec10a821915da 0x5cc0078a1705e6)))))) (q (q (q (q (q (w 0x154c37482cd0506 0x187c59f878d105a 0x19ec35b868b0d6a 0x5fc35d85d50d72) (w 0x5bc405828b0f7e 0x2cfc3c6400f8a66 0x16e400788308053 0x11440a48826801f)) (q (w 0x232c2c787d51032 0x1e34036c1fd1062 0x5bc405800f196a 0x1ad429a882c801f) (w 0x9bc26b861f0b72 0x29448f85950faa 0x11f421f89cf1062 0x52629984c1001e))) (q (q (w 0x2ea0b7c5b914cd 0x65c0c885ed077e 0x12444cf84e30d6a 0x20ac0238535091e) (w 0x3fc00786e91062 0x20b43ea82270982 0x32bc0a488190a66 0x11e2dc816f1052)) (q (w 0x1efc150853906b5 0xa6014806d008e 0xa4007809f1a31 0x19642c681ce801f) (w 0x20c2014c6b50d72 0x30468c880b0a5e 0x1e3456688c7013e 0x14a43fd85b918aa)))) (q (q (q (w 0x3c4db882d0f4e 0x11c10187be808f 0x144441688291062 0x3e00787a7136e) (w 0x1b63d38047947a 0x1ac2060c5650ce5 0x282a0a4c2cf03da 0xeac1b4416f8532)) (q (w 0x7dc0e9417f863a 0x39c1ef41cf83a2 0x1d1418d81cf0356 0x10414c817f00ae) (w 0x3ac4ae8a1a82ff 0x10414c8411182e 0x73e2c4871110ae 0x74c102810f1651))) (q (q (w 0xa640bf800d035e 0x33040b7410f8082 0x215c4288411018a 0x43a0b7c5890e22) (w 0x1c4442b8411039e 0x28bc0b7858910a2 0xcd40de821a821f 0xe0402b850d103a)) (q (w 0xf940a18afd06d2 0x20920a1ca2f0082 0x3141f4847d097e 0xce41d6836682df) (w 0x5bc02e8056835f 0xc743e9822704ea 0xfa40de80bc80bb 0xc740b7805700ba))))) (q (q (q (q (w 0x89c13a80410636 0x1763e9850d103a 0x39408a81570145 0x6b402081af001a) (w 0x147c41086110362 0x17ec08440e58636 0x3960728a1a8213 0x50c07280a500b9)) (q (w 0x30c261405d945e 0x28bc020829f0187 0x43c02e870d048e 0x1c4442888570822) (w 0x30c604405d8b12 0x1ea4061c041053e 0x214442b84110a4e 0x17420e85890e22))) (q (q (w 0x31409f8a0a81cb 0x15c1c08368821f 0x75208ac8570822 0x18455c41438442) (w 0x86c19a8cf280c3 0x1840a18afd0332 0x107459483e3022a 0x1c44087804100ba)) (q (w 0x104442b858910a2 0x2e641e1862080c3 0x89c137847d104e 0x1c4403082990fae) (w 0x394386805d083a 0x6b467940618b12 0xc6c05e87a90072 0x1c4402083e907ca)))) (q (q (q (w 0x17420e87a900c2 0x104442b858910a2 0x1ea403083e88073 0x31402e841d0822) (w 0xe442b831d00ae 0x2f62c4871110a2 0x15c1b483b110b9 0x10405e83e7018a)) (q (w 0x21443d480610e22 0x107420888570b12 0xe6293803900ba 0x1f7202ec51f1485) (w 0xa94696406184f6 0x42407140bd9926 0x38e01e8213018b 0x1362072c4a1001d))) (q (q (w 0x154c41b41098aa6 0x39440f41098212 0x11c4448410f906a 0x45615f84e316d6) (w 0x50e61380e51545 0x4541db8caf06f2 0xc084800f0b22 0x1e92084c10f00a6)) (q (w 0x20720abc7a901ca 0x1dc20b7c83301ca 0x290465b41998a2e 0x6640e388e7076e) (w 0x4240b78003057e 0x25dc28587708333 0x4240b7819902ae 0x39446b878a8213)))))))) (q (q (q (q (q (q (w 0x6be16286268333 0x66440d87c11a5a 0xb642c8826f054a 0x7f41db800f12ee) (w 0xe7c40441b18006 0x28ec28380e51452 0x2f2c35a86590c3e 0x6f6473800f1246)) (q (w 0x1fe416d803d0189 0x129425181991532 0x31622a841101ca 0x111a0ccc19502ad) (w 0xabc37f82db0206 0x11bc244862f0d6a 0x2704202861b0c3e 0x206c25684ab0332))) (q (q (w 0x8a400e8601018a 0x9440ab8589058a 0x10440d88a4b170a 0xc00781bd0b1e) (w 0x239c04288e71792 0x5bc68a89dc803b 0xedc15f81570aca 0x31540e287ae810b)) (q (w 0x189c62f88d9159a 0x9dc34e89dd0422 0x31600182bf001e 0xa9c1048a3f03fd) (w 0x3140b782030a06 0x2f142c880850b6e 0x741db81510006 0x42424f81b102ae)))) (q (q (q (w 0x16b4135401d821e 0x89402281111226 0x31440d9891f0576 0xd62042c5b90536) (w 0xa062c0ad016a 0x14c0078549022a 0x2141db810f0b72 0x142c0b74085803a)) (q (w 0x742dc8821010a 0x424250888c8213 0x5bc007801d0b72 0xafc0014085810a) (w 0x43e26c88368213 0x16e408780850285 0xbc40814085803a 0x175414d85d90fc2))) (q (q (w 0x2ed432f8985007e 0x2c4c58084a3094a 0x10ac1de889b0166 0x20ec0078d19102e) (w 0xa0c0df834b013e 0x16dc20088dc807f 0x43e2dc85650b1e 0xe0c62f81cb03fd)) (q (w 0x159466586850a06 0x1f82088c5b9013e 0x2cc3e58297034a 0xf6137803d176a) (w 0xb7469383971849 0x1e644d4803d0f66 0x346440b8411089a 0x232c432858f0b22))))) (q (q (q (q (w 0x27c424800309d2 0x210c2dc8807001e 0x69a01ecbe50222 0xb742c887e1054a) (w 0x27c5808be50b72 0x3c01e88250786 0x106c57a41158006 0x45404f883b100e)) (q (w 0x18720a1c03d104a 0x14740b088430aca 0x346440b82b905b2 0x50c0e384590f96) (w 0x2c0438087e1045e 0x209420d800f0786 0x27c41d8807007a 0x4543d980031092))) (q (q (w 0x16e42c8826f0b1e 0xcfc1a2414397ca 0x159446e8a8503fe 0x271a0a8c5b9013e) (w 0x5444218bf309d2 0x50c47387cb0452 0xf0c5808be50b72 0xf4412841b001e)) (q (w 0x212404f883b100e 0x3a01ec1150006 0x45604f883b0306 0x1f2a0a1ca3f0079) (w 0x4543f088e7164e 0x2c0441281430f32 0x291c4638d19102e 0x50e01e809f1076)))) (q (q (q (w 0x50c2dc82bb18f1 0x2f8c3214161807a 0x1f8468d82270cc6 0x1f2c3cc883b02c2) (w 0x27c00788250786 0x16ac097804282c3 0x27c57d89fd01ae 0x87206bc33b0b72)) (q (w 0x1f2c0b080d7007e 0x1e642dc884d007a 0xfe0a1809f1352 0x213468c816500c9) (w 0xfc03588251352 0x27c01e81430b72 0x11544678c3480cb 0xfc03580651972))) (q (q (w 0x16e4426803d013e 0x31bc63c403f8286 0xfc032c1430b72 0x19401e403f807a) (w 0x210c4ea877480cb 0x142c1984143807e 0x226c3e588e70b72 0x205c4f681150fc2)) (q (w 0x115458088251a32 0x1e640a184110892 0xf404f883b00ca 0x1ba01ec03f1086) (w 0x1f5a01fc9610c72 0xa8c23140658352 0x16e466581110b1e 0x2241e68889106e)))))) (q (q (q (q (w 0x16e40498d248113 0x3a08ac889106e 0x3a0a1c3cd0156 0x50a0b0c3cd1886) (w 0x1f0408a878f13ce 0x192044c3cd0112 0xd7c06082bb18fa 0x16e42c78a3f11ba)) (q (w 0x248c65080850112 0x6e40934065879a 0x2a405882f90462 0x11cc23a825d05c2) (w 0x18b41038ce703de 0x1ea451b88b30c82 0x31a463e86630cd2 0x1f5c12a80d91766))) (q (q (w 0xf340078ca10dda 0x342a054c78f1036 0x2a414b87c11802 0x1644208878f04de) (w 0x206c04489d518aa 0x194491800f010a 0x22446485b9079a 0x22c463587c080cb)) (q (w 0x1f5c41a84e3184e 0xef403288370aa6 0x2a61e68923001e 0x22405482bb184d) (w 0x2eca054c065106e 0x2c63c78085092a 0x339c05282bb0d79 0x3ec2cc86b50cb2)))) (w 0x2c43eb8411052e 0x2a4224893908c2 0x154c1e689230112 0x58c065106e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2039866),(2,8539139583073672623729568777822261),(3,68010010282037535082619033),(4,1153058408301519017),(5,136903023509662),(6,13825851550),(7,2039898),(8,1711436585461620827),(9,819744752983539863),(10,16451042332821105475138180444626051076),(11,1711436583985127477),(12,9445746397716005126177),(13,4612100382032457539620),(14,9445854485206170312799),(17,4464548965035050205204),(18,382843905034723349),(19,8855401042257195696217),(20,943375599345746977926882713685),(21,130305551278274),(22,534855083892254027521979580569),(23,999917328266739865),(24,1040455223410499737),(25,136351656640563),(26,463915845555757097),(27,16644964472),(28,123159664599129),(29,4868347817744526730097136465829973),(30,2039932),(31,2176968032516986634262),(33,11275534473),(34,13423018121),(35,737321),(36,614054530138126393590352691218),(37,12544348968460132958285),(38,1040450275608215705),(39,1842014031989407748),(40,8154433775210545561748),(41,16712073327),(42,792373507637275007030577659936),(43,13691617436),(44,616563962963256941016599928984),(45,7140240110045289796713630539513888),(46,1080981568514629721),(48,1080963974248136761),(49,127008023060633),(50,9187564039371244699733),(51,2497974779170112794916891505387702036241989702),(52,495231026008323115795392118838),(53,75264487748615771623170200),(54,1376346),(55,1396148323836420118),(56,855785096552456355),(57,13422788729),(58,959373385405841557),(59,16107118682),(60,614088083216772623535688581270),(61,123160269340847),(62,8523368657781697798295),(63,15436030042),(64,118209782268063),(65,1711436585125765173),(66,1121519466879885407),(67,963886881912594521),(68,9187487464983439867989),(69,255039224581488759049782706180),(70,12618117935304666701846),(71,8855477588061859422344),(72,14056981996246466486313),(73,140754199847065),(77,83419460600107713354235925),(79,2040033),(80,954864288220274840),(81,873787398487720084),(84,75264155675697792114491477),(85,554661215280385832878762008601),(88,75264155675678550661005397),(91,10182836931263069331474),(92,10182981046451145187346),(93,1747438439814627332),(94,767598088475717963043547381847),(95,7139938079274101431877046232612950),(96,1153054011261845672),(97,67707815851236310006440089),(98,210472778704296257388619669508),(100,1013428677709832349),(101,569517707924774943317057503384),(102,4612149939772045303858),(103,1783467236833591300),(104,136905238159529),(106,72543814291118502864011400),(107,77682671429238357549981848),(109,4665479149823811454607180010315832),(110,529902417261788919828239269970),(111,10256632915856673923090),(112,10256777031044749778962),(113,3568500364134525667611283713198298766097235993),(114,136895707996247),(115,873798943896707223),(116,968380583385440407),(118,1805985234970443780),(120,633898146196754209956684857496),(121,1085494517279678622),(122,968380584794800279),(124,13355929156956256428111),(126,102763306749625409194270793),(129,213860246470686),(130,136903627563161),(131,12617982821817884336153),(132,16711131197),(133,215509513912350),(134,1085494518219448521),(135,1121528813870309566),(136,1121528813870309576),(140,596755108429326495972593049753),(142,14020647024833128800348),(148,14351972229807048187922),(151,1071983718196175017),(152,136905372655829),(153,4464494904794943995929),(154,242663753972343489486328840217),(155,1751936541212688388),(156,1040442027123581097),(157,11585118262331840045082),(160,8744675525879773077668),(162,14832607397),(163,4300316545168789663786949891522600),(164,96718677800172698546315296),(166,11437233557518980227103),(168,75264524642103369219367080),(169,225330175238654026754770034692),(170,1121513418693992629),(171,9187487472682906935336),(174,8265109729454964678809),(176,75263896975354025642205204),(177,1121523315238166681),(180,55011733080098928277028951),(181,479136349937748310583274581436438405128196),(183,9187514499781316362335),(186,55617340025842873998188680),(188,633898146196754211055928262808),(189,123156108132508),(190,255044061096568095639224115225),(191,534854479909036128417487224985),(194,12544348970109601751060),(195,1711436583985127483),(196,127005942538403),(206,815246651451269268),(208,1769950939722170372),(215,170982447210549),(220,1274554980711415812),(221,77379554490087315307069596),(225,12986944727088997507152),(226,1711436583985127484),(227,140754199945369),(235,1630397080936497259),(242,136905305038960),(243,102767882226755061339136085),(244,114859537981652103437107245),(248,8523409194030192042191),(249,13023815695588878073876),(250,14020534401300226211936),(254,140754199961769),(255,633898146676405580821526069416),(256,1153052361591603374),(257,1121528813870030973),(261,1040449723704877209),(262,127007418998942),(263,8781505959233354866731),(267,12617996333166656790595),(273,1024109),(278,208915598581789),(282,227054654545955),(283,8523323608043005337753),(286,12986944727089064615967),(289,93700237486278054523879480),(293,9187564033327756189750),(294,131956831862838),(299,130857387466947),(300,9445818463006959935664),(304,103069781568218795623678044),(310,208923316428892),(313,9187298302806860169268),(319,1751946989861617668),(323,8855247895682689663068),(328,136903627546777),(340,31608786469477161938561006630998973500714769334276),(344,127008694264009),(345,136904701567177),(346,4665484111256481818070450279432217),(347,1153054010188095678),(349,1121523314298642601),(350,4543789644567554622649531376295988),(352,4300366066397138537841834253049912),(354,229256563482677),(355,126035128790719469157810180),(356,1080973873812135988),(357,11806353090426586963997),(366,136905372393641),(369,427412432859333708665878816354712972050436),(370,8781690632659889807543),(371,13825990839),(379,12986944728738332057629),(381,1080962871514791977),(383,3652793136153727483908),(384,128451984265228652957433923),(388,8892402627248012320951),(390,37782732329135543350272032),(392,633898146676437115914925179048),(393,208915598762044),(395,7140254968045844315411494977347605),(396,7564070400960079577224),(399,112163609419970),(400,6896544212270124173208236199657525),(402,230905831194677),(403,37782326334113491792052244),(406,12618036867212637823055),(407,12027736546106405347394),(414,549710667369892238125945831575),(419,1085498367181250750),(420,1783477685348655150),(422,102762089251004096147169351),(423,106389051217826614434390085),(424,12544348973407935045657),(425,309519165554827408249061023769),(428,22972025741072761161400324),(430,60755865127082347388518564),(432,1013431976378753177),(438,7932973750639003910292),(442,132506654793897),(443,12986944728738331992133),(444,9187559514335033139312),(445,1787979085415464964),(446,128452353245149422426865732),(447,8302007727800288903324),(451,1396149973036736550),(452,15906611372),(453,77380144799411771429953708),(455,562164749229097570219685738814962668101636),(458,1022656044101626310457158811652),(460,762635143467024413033241157682),(461,15503974607),(462,1121518367436087446),(465,8539877397150623018251541990006788),(466,11806479189566885912624),(468,12396716465226540220488),(473,990910679573143747),(475,1008923976489754678),(476,633893310382795286448174571714),(477,419241834279339531873953099711918366670852),(480,83419017873729301931819029),(482,1013427026294808729),(483,22972025817643301749407765),(492,14967038126),(496,309514329740868485290104766517),(502,123710025162926),(503,1121528813803077813),(505,3383639),(507,188186835202940982906828505092),(508,470966416113736319603704212603372017197074),(509,38218388114595252139210765198510710869),(510,264946674236744958718098243588),(511,1035945575462535254),(514,37782326334113491792052260),(518,8191322756459869184150),(519,11438017271274176446566),(524,3691844252221506959610827910840370),(531,8389501001),(535,8191327264457073377433),(540,57491078444189398967406892503074553860),(546,1117015867252473951),(557,1891648741082628149),(559,616566683378401470060021284923),(562,15238127597655289512018),(563,42540326499454122751438858546780045464),(564,37782916769553033279799316),(566,871543943390390053052458016793),(572,74961629032338419833053304),(573,8486466127797655748697),(578,977398225450041430),(588,1117010368755073113),(589,4612100383681993441312),(599,959370087005331609),(603,15101321390),(604,102767550005180365070360661),(606,1013428677844066463),(612,1085494518219202718),(613,1035951073020084265),(614,1121528262033604632),(615,11437661435768269627445),(616,968391031363322009),(617,106389641527148872808980553),(623,8117540287062723698850),(626,118211795869897),(629,554661822510717114002929418299),(632,563000534647611433),(634,12618036870511374032969),(635,242662847204281874212022796308),(639,8818584116956870533279),(644,32342123319915156093493252),(649,126451958292570),(661,11806479219253901189161),(662,94569275646117),(664,8781690628811464974505),(676,1966189),(688,77379554490087314971410584),(710,3449175),(722,136903694557337),(728,127008560046263),(736,1396148323769294870),(737,1085494518219350169),(745,4464526444837890195512),(746,3547457),(754,227055728476210),(758,231453774987314),(761,2285845),(762,3252501),(766,3350807),(769,3449113),(770,136903694655641),(772,3186971),(776,16175128742),(779,959367338091905177),(783,3449141),(788,3449143),(791,3383611),(792,3416379),(794,3383643),(800,3416411),(801,229254751731762),(802,14352026299393808851010),(812,3449173),(813,4612172439626495467540),(814,980545229311931267331943366688),(819,37782916801080430097506354),(821,15436415097),(823,3579078225700204445769),(826,2892123),(829,3514721),(830,132506655056073),(832,3449189),(836,3416427),(837,3481963),(839,633893310161429854513788280984),(841,968378385771700377),(842,117659958689843),(843,103367622112505030739681305),(844,8781690633209645703337),(853,11806425146921314607145),(856,4612231013361833705528),(862,828761848514101396),(864,11437373172956055117849),(867,12986944728738600517657),(874,206716306915383),(879,1387177408398270500),(881,12544348973408069525572),(885,1117015867118518361),(887,113262516822174),(889,792351144575886188716407324704),(890,1711499811876741212),(895,208915598770235),(900,10201358360),(902,9150593984536293089332),(904,1117015867252736089),(906,1117015866313211993),(910,106389051217826615373594649),(912,100066833662009),(914,1121528262906282152),(922,208922243399805),(924,13355951675504417628234),(932,132506654728361),(940,127242910916704578211946521),(942,16108011688),(944,1711484415022825569),(946,1040449725718405289),(950,1040436529632567462),(951,563000534647611412),(952,9187559535777590706288),(983,8265096191711403032632),(1064,1117015867253227609),(1065,16644964582),(1066,136351657132089),(1068,100066833408057),(1069,972894630655205529),(1072,96721445086547316539195452),(1080,1040455223880638665),(1081,208915598770229),(1083,3383607),(1088,131956832206944),(1089,855784546662473897),(1090,93695551328666912121307177),(1095,1080990367829131288),(1096,594249001847615632919595925564),(1097,1630371791967707210),(1098,1630365194897940522),(1099,1531290399598616581),(1100,11363757331797856657444),(1101,29319919527918515347955737),(1103,4612172439626495483952),(1106,968391031363518614),(1107,12544348973408136634373),(1109,1387139475112869893),(1111,1711436584387829820),(1112,136903694655657),(1113,3416405),(1115,8486466144293484372054),(1118,36573400640615597048528916),(1119,130857387614409),(1121,123709488275606),(1122,1693419986855059509),(1123,140754200223945),(1125,140754200223957),(1126,1040432681274646678),(1127,136903694672053),(1128,15436677233),(1129,136903627808952),(1130,229256563753020),(1131,37782510941169116273639449),(1132,3416445),(1133,3121529),(1136,208915598639163),(1138,1117009269243445337),(1139,140754199961781),(1140,1531272257656758277),(1141,136903493492920),(1143,92369178206232),(1144,3449209),(1151,2629941),(1152,130857387548873),(1153,544988887534764057),(1154,1153054009651175600),(1155,13423149159),(1156,131956832010352),(1157,126457260343398),(1158,1040432131384615062),(1160,15436677288),(1161,130857387352233),(1162,16107765928),(1163,3121493),(1165,554661821846499188572158623826),(1166,12214247475),(1167,136903694672041),(1168,1035941177416278213),(1169,123159530414173),(1170,2892117),(1171,12765583798754507153434),(1174,11806479210457808166937),(1175,96720780994744668453085236),(1177,131956832125014),(1178,1153054011261845679),(1180,1121515617716535382),(1182,8892371097102147149992),(1186,1080962875004919860),(1188,208915598639157),(1189,8855446061762875359288),(1191,102762089264516544363470873),(1194,4612172461069388365874),(1195,37782510941167466804863001),(1196,37782916801083178608140338),(1197,37783101291041913840508978),(1199,12215287859),(1200,1441184320042999840),(1201,109963243298868),(1202,93699573259375107755196438),(1205,127006882062499),(1206,8523224523902394065032),(1209,77379554490087314971418777),(1210,1884259),(1213,206716306890777),(1214,1117019715409215577),(1216,106389641527148872808964169),(1217,12986944728738600493081),(1218,136903627710648),(1221,109963243364404),(1222,126455917781044),(1224,136355549446196),(1225,130857387237539),(1226,229256563925051),(1227,3121505),(1228,37782510954696409776357408),(1229,8855392002072592121945),(1233,126457259892842),(1238,1711436585126027349),(1241,1040453574143418569),(1242,13423149177),(1244,6937153604574684619672273482842194),(1245,123709890928812),(1247,1116976278525124663),(1248,11363464597822077575204),(1249,8191322753160931885214),(1250,9150539872065089404984),(1256,12544222869869992517705),(1257,9187415407944057520296),(1258,16712081624),(1259,1153054009718071465),(1260,126458065911892),(1261,1396148323836420134),(1262,1396172513293557801),(1263,8389476413),(1269,126458065264724),(1270,14363033683),(1271,131955623256148),(1274,136902688047257),(1275,126454038667288),(1276,1711436585126076507),(1282,963886874597425235),(1283,116561655308372),(1284,131955623403604),(1287,131955623100489),(1289,8892344063958369771673),(1290,8523364136590689722526),(1291,11806353090426855399449),(1293,126458199482454),(1294,1040455223477985475),(1295,1117015861279785053),(1296,11437260581316170539046),(1297,98967321780281),(1298,12617996334815991488534),(1299,1008923978503020628),(1301,11275280474),(1302,126458199302230),(1304,126458065084500),(1305,16644882600),(1309,140754199961753),(1311,140754200109209),(1315,140754200207561),(1319,229255355711538),(1320,792332405635386348856848900149),(1321,1008922878186037335),(1323,11806425167262346715161),(1325,999917878961954969),(1326,999917329071923353),(1327,968391031027835033),(1330,72846303932862655343345815),(1332,16644374652),(1333,4464553466435654320178),(1334,1080981572541161561),(1335,11806353088777319522335),(1339,14362107990),(1340,1693419986855043128),(1341,16643981411),(1343,16644964520),(1345,1040449724912951449),(1347,810731502320386081),(1349,12544200349672429494291),(1351,12617996333166656446483),(1353,131952670515240),(1358,12617996333166656397331),(1360,1693419986854780953),(1361,117659019386966),(1365,37782916796577929981739082),(1366,96718677692072014039679001),(1367,127005942538415),(1368,130857387614403),(1369,104575662488404121520398365),(1373,231454110531634),(1374,136903493345433),(1376,136902688039065),(1377,12617996333166656921670),(1379,136905304703000),(1381,309514329740868485289634914357),(1382,136905372639433),(1384,4612172457768370216980),(1387,12544200351321898524740),(1390,100065759666233),(1392,98967321714740),(1393,126455917715508),(1398,1121513418693992617),(1399,187473309876274),(1401,37782916783066031587999818),(1403,12765570287955625025562),(1404,14056981984153784983572),(1405,1121518367436087494),(1409,1013427025690697876),(1413,1896069325300359218),(1414,1042415034578023264546399698964),(1416,841868748213638504633485402194),(1417,12544222869319833788441),(1418,170980635459634),(1421,12618009845614873600022),(1423,209463542431794),(1426,1878069771338784859),(1430,72543814273095856607658036),(1431,37782510954695860020543520),(1434,1040435979809628329),(1435,1153058408301404313),(1438,1711436584387780661),(1439,136903493230745),(1440,108864806084683),(1443,126035128795223068785655858),(1445,563016480049528885),(1446,1693419986049638456),(1447,1387139475112869933),(1448,106389641527147773230243913),(1450,999917328266420377),(1451,127005875413161),(1459,37782916629923850497703956),(1460,1013431976378949785),(1461,563009331009085466),(1465,12618117935304666701894),(1468,1008923978503487577),(1469,116559507759188),(1470,16644964476),(1473,102766959772412154206658580),(1474,98967322034233),(1477,208923316428860),(1478,136351656124469),(1479,1008923978503880793),(1480,963883583378350277),(1481,13893099702),(1484,1008923972597653593),(1487,1117010369560379481),(1488,824258248953856148),(1489,1080981565226008649),(1492,25502392412),(1495,6896514495664552226008492948496466),(1496,15436054649),(1497,12617996332616766644249),(1501,954863182198333499),(1504,792345704409873569320385806396),(1505,6937153601551189208745129422815314),(1506,1153054010657857718),(1507,1013430876733087897),(1508,12080619581),(1509,208919289897052),(1511,1035927976698961979),(1512,1387235141148278886),(1514,11364149204890700701749),(1516,1531277205727518793),(1517,1008922878186299481),(1521,1015907),(1528,1116991672023973949),(1531,92369178271801),(1532,954873080286224442),(1534,208915598639181),(1536,123157382692915),(1539,1860040527677186101),(1542,1035926878462722105),(1546,1711499808185647212),(1548,6896573926458951659654898766200886),(1549,11438017253681050501179),(1551,878306942912757911),(1554,29622077177831479294066738),(1555,123156577525856),(1556,31133418937804901367488562),(1559,136903627448473),(1563,98966247514167),(1567,93699647181460495489728571),(1569,554661215280385832878762008596),(1570,136902688022681),(1571,6641390870371104342066),(1574,37782547861691507384213557),(1575,123709488029849),(1576,15503646895),(1577,102762273731957281459183645),(1578,136905372541081),(1579,810740299487567924),(1581,187475122028636),(1582,37782916774056083151298585),(1586,14314907603774008893458),(1587,309514632083017363638647742516),(1588,28413003779759010004525081),(1591,136902687924377),(1594,309514329740854973941332500505),(1595,131956429095008),(1597,131956832010312),(1598,136905372377257),(1599,242665567545643949252132880409),(1601,109963377516598),(1602,98967321255991),(1604,954863186761908281),(1606,954873082366664793),(1610,8892159406476499427464),(1611,13355938164705535516714),(1612,100067638968377),(1617,9187451444438664585364),(1618,15348114456075670536262),(1619,15503843523),(1620,792354168956916454197981511740),(1623,136904701305001),(1624,4612122915423958523929),(1625,140754200207513),(1628,1121513418693976233),(1630,136903493329049),(1631,309517654212945820042580606996),(1637,16712081592),(1639,16643981421),(1641,1693453525650972760),(1642,15436677241),(1644,1693479915943305304),(1645,8892159405376853581960),(1646,136352864600167),(1648,8892235967670164725913),(1649,126455917781049),(1652,16644964552),(1653,1860045475479511093),(1654,1121523313090666671),(1655,13422764090),(1656,309516143240291881925116125236),(1657,126458870571104),(1659,16107765881),(1661,1117009269243183173),(1663,900803494867959841),(1664,132506654679203),(1671,6789226077374068842632),(1676,15034122333),(1677,12618009845614806229017),(1680,1711436585126035515),(1681,871577495398697195137036648534),(1685,136905372393653),(1686,11437990232082212454487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3c0588c5d0f81 0x248c054893908c2 0x20dc2a98089079a 0x196032888100ca) (w 0x22604b812b024d 0x260c3dc8ac10f01 0x1ae432c867b13a2 0x25c05b40a98d6a)) (q (w 0xf5c23a898305ee 0x1ae432c86350cf6 0x2c61de86b50d5e 0x63c07e83f907a9) (w 0x2b432c86350326 0x1abc202877f0f0e 0xb3444d8c430d6a 0xef424583cd002e))) (q (q (w 0x2a1c4cc40178452 0xfda00bc48b002e 0x1e0400d8a8b18a6 0x8f4251830b01c6) (w 0x5c45383d501fa 0x1964301867b0baa 0x2f2c35a86b90d76 0xb045e483bd0916)) (q (w 0x1d8200bc3cd028e 0xf3419086590d6a 0x3c1de80650916 0x5e5c2801681f7) (w 0x3f622482dd1221 0x3ec1e688e71659 0x414224822301fa 0x223c2368c7a81f7)))) (q (q (q (w 0x19ec08489a31122 0x14c13086b90972 0x122c4ba82231752 0x1044082800f00ca) (w 0x3ee07d85b90892 0x4564fc89491289 0x2c4462b835111dd 0x45435a865903ce)) (q (w 0x3c1de80650916 0x3ec082891f119e 0xbfa07dc0fb13aa 0x104c56188e9151e) (w 0x31340014105945a 0x8e43b88981020a 0x19ec35a858d0cb2 0x18d423a84730d72))) (q (q (w 0x122c4ea81c50d5e 0x3ec04283bd00ca 0x233c5714115801e 0x260c5634115822a) (w 0x1ae433d8115024f 0x2144ea800f038a 0x424032848b01f6 0xaac4ba85e4822b)) (q (w 0x1ad423a80030b3a 0x274432a86590c6a 0x3c1de80650916 0x3192095c0fb010a) (w 0x2a741148ab3072a 0x2c342f68635046a 0xcac2ce86b50d5e 0x138446a86631586))))) (q (q (q (q (w 0x19424583cd0006 0x1044042800f077a 0x3ec3fc87ff01fe 0x454230812b0dba) (w 0x313405441098212 0xc06d88e109c2 0x3c1de80650916 0x4241e68411010a)) (q (w 0xa5c08a826f01f6 0x122c13640a98b22 0x36e05485b900ca 0x348c093875913ed) (w 0x1ad435c867b098e 0x42405485b901b6 0x3ec04281150822 0x274a054c0650916))) (q (q (w 0x2b0c3c383230576 0xf54183858d0eb2 0xe9c00783bd0cb2 0xe8426386b50152) (w 0x2de40428d23098a 0x122c35c867b079a 0xb7406040db80ca 0x2a406d81270b72)) (q (w 0x1ae433d84c50742 0x122c1e68b79010a 0x47413640db80ca 0x2a4032848b01b6) (w 0xb9c2b782e481b7 0x16667683d900b2 0x15c400684ff0101 0x323400b40818ade)))) (q (q (q (w 0x1940408003117e 0x32bc1f88251001e 0xf3405480db00b2 0xc1c19f8b40802f) (w 0x18d41ea80e708e6 0x1abc5c781b70cb2 0x8dc13382650d6a 0x16dc2dc826d1582)) (q (w 0xef4032848b079a 0x58c042829d001e 0x28ec2d480a9002e 0xb9c11b4081802e) (w 0x5c14e80810ade 0x28ec00b40818152 0xc4200bc0810b4e 0x2602040c5651726))) (q (q (w 0x2f242268861010a 0x19ec2ea81c70b1e 0x122c13686b90d76 0x28fc049808103ca) (w 0x19a040c065002e 0x202033c3cd171e 0xe4400240818b52 0x2ea455589590d6a)) (q (w 0x37403482270446 0x2e3c1de848b00ce 0x26043224005879a 0xe4417e867b0be2) (w 0x1455586b90162 0x122c1118ba900ce 0xf345c784fb077a 0x169c0da842e800b)))))) (q (q (q (q (q (w 0x15c42c785031562 0x12033c44d009a 0x3c0328067010a 0x1ec0ff4005802e) (w 0x43c04985b70736 0x140f285b90aca 0xa45d440058102 0x27540f2848b1546)) (q (w 0x214032800508c2 0x14031800518de 0xcec2dc80d4800b 0x2452014c8c70892) (w 0x1402180290222 0x101c2d586988053 0x10e46384490676 0x19e28080d10051))) (q (q (w 0x32342458261175d 0x15940338069879a 0x3c1de80650a02 0xa40218223000a) (w 0x100c05080a280cf 0xa84458896d014a 0x444130806907ae 0x323402280670682)) (q (w 0x122c01482230086 0x3c1de83cd00ca 0x9436f4029800a 0xf5460c89830f02) (w 0x196430f867b07ae 0x122c5d486b50d72 0x5c00783bd00ca 0xf340148b79010a)))) (q (q (q (w 0x7640764025800a 0x17c42fb8895026e 0xbe4058809702d2 0x348c17b812706ee) (w 0x229c1eb83d508ea 0x196434586350cf6 0x1ad435b86af0d72 0x31f40298ba91556)) (q (w 0x122c11180250472 0x5c00783bd00ca 0xf340148b79010a 0x23bc0934025800a) (w 0x2ea435c867b1306 0xa404280650916 0x10e1018025000a 0x2ac3c184f10efd))) (q (q (w 0x2de4012804304e6 0x122c1e680050052 0x1600b800f00ca 0x332012c5ed0649) (w 0x1e0c3c88781044e 0x3c1de80650916 0x31fa014c017000a 0x2de45e184e1123a)) (q (w 0x5c24583bd000a 0x19541f98085079a 0x3c01480651626 0xf345bc8c748087) (w 0x5c02187b50f7a 0xa603280850052 0x104c27a82c70cc5 0x28b411380248087))))) (q (q (q (q (w 0x222022c7d30f7a 0xea4626864f0c12 0xd3c1bb8391020a 0x1b8c23984750386) (w 0x163431a867b02da 0x1abc35c89990cb2 0xb340b083e10d6a 0x3c1de848b1292)) (q (w 0x1942098005010a 0x315402187b880cf 0x11403387c30da2 0x3c1de80650916) (w 0x79407f8017000a 0x2a2c17f40298052 0x6e2021c4131586 0x17b462680890456))) (q (q (w 0x131c10b80430296 0x2c6c239847509a6 0x229c1eb86e31516 0x19642c686350cf6) (w 0x4435a86af0d72 0x2b8c20983bd0916 0x21401485731266 0xa6002800f00ca)) (q (w 0x231c4af8c290f71 0x1f0c28587c70b72 0x3c1de80650916 0xa60148005002e) (w 0x19424585ed08b5 0x25d448e800f077a 0xa60148005002e 0xa2021c9570efd)))) (q (q (q (w 0x319a022c00507de 0x306c207824309d2 0x2382033c7210c52 0xc24580670d6a) (w 0x8e4002801700ca 0x231c0428c5518fa 0x11601485b9008a 0x19e02280050eb9)) (q (w 0x34c0528167022d 0x1a658d83d7098e 0x7943ca841302f9 0xef441f88210fba) (w 0x256a03dc003001e 0xd4c3c14081845e 0x22404083fa8113 0xec67880dc8103))) (q (q (w 0x2e3c1de848b079a 0x1ec0018239079a 0x140148045010a 0xee032800f002e) (w 0x19642c6867b00d1 0x22dc35a86b90826 0xa8c23085a504da 0x21403d83bd0916)) (q (w 0x5c0028029008a 0xee01d8065001e 0x21403d80810005 0x3c00b8005008a) (w 0xf3401d8b7900ca 0x348c4cb8186802f 0xf3401d8b79002e 0x3c04280030916))))))) (q (q (q (q (q (q (w 0x22c4033401780ca 0x234401480170892 0x14484403b800a 0x1d7201dc03b008a) (w 0x5c01d84491162 0x160028029008a 0x1200bc8ef158d 0x3ac08d4005813e)) (q (w 0x25412d402982ee 0x5fc670800c8077 0x1ad44788aa0808b 0x196421883313f2) (w 0x19e40780051085 0x25ac50e80f50815 0x20ba034c4430676 0xbba03dc00f0a4a))) (q (q (w 0x1a7c43b82e1029a 0xb8a040c6a90baa 0xdcc1b885ed09da 0x11d42398123024a) (w 0x1ad4357862f0c6a 0x24e29187dc8113 0x143e88acd0499 0xedc38e87d2812b)) (q (w 0x19ec04a8a4701ae 0x2b343ee80110d72 0x1f5424180050fa2 0x1e0c04f87d702e6) (w 0x1f4422c89d48023 0x1e7404987e1000a 0x143f04093854a 0x24c2ca40958fa2)))) (q (q (q (w 0x320c008809508b2 0x92c3e840118fc2 0x1f72049c7e1000a 0x1f3a008c0930022) (w 0x120c48140938a4a 0x1f7c3ea83b70f06 0x2563f087d70022 0x20ba04bc2630ed9)) (q (w 0x2ff2050c00f0a3e 0x14643fd40a38926 0x82c003882902ba 0xa143ea87a70f7e) (w 0x1b543c6826f051a 0x1ad4478897b0b16 0x1e007882f0146 0x3c417806300fd))) (q (q (w 0x2a616288308147 0x2c63f480ab8d42 0x10cc3c680a30ff5 0xa14058858b1542) (w 0x2312066c00f105e 0x20bc06688190156 0x20ba066c7e9001e 0x32068c00f00ee)) (q (w 0x16042b684b712e6 0x1fec3c683b5120a 0x104421084250b7a 0x2c4462858b104e) (w 0x356007882f050a 0x13241d783b50195 0x1f5407784bd0d1e 0x230c20380d3007e))))) (q (q (q (q (w 0x8e42de843b0966 0xfe007882f050a 0x206401f80cd104d 0x2584054863a807f) (w 0x313c41340a98faa 0x202c0998a790f1a 0x84406a8819007e 0x20c4162863b05e6)) (q (w 0x20bc14280ab0152 0xfe15c8229001e 0xed4054c5250ff5 0x33441385bd09ba) (w 0x20bc142858b0822 0xfc0588167001e 0x146c414403f905a 0x87c055c9350f4e))) (q (q (w 0x10843fd80d5076a 0x12dc40c80b10b16 0x33441385bd0966 0x3c4178285007e) (w 0x1e3201fc0a1105a 0x20bc01c843702ba 0x10cc3fd8827001e 0x286413800f105e)) (q (w 0x2c60078285105d 0x1efa022c4570089 0x115c06140b18162 0x3c13d882e8187) (w 0x2cd404b890c8197 0x143441480cb0faa 0x2c4137800f105e 0x25e007882f1456)))) (q (q (q (w 0x20b2058c57300ed 0x12dc2b685710a26 0x2aa065c00f105e 0x2ae3fd83b513ae) (w 0x3c41785af00f6 0x3c4178077096e 0x1efc441806c80f7 0xab40d1820e80db)) (q (w 0x8bc15f89db074a 0x35611186fe819b 0x1ec3f4803f00d9 0xb64066406d896e) (w 0x1a7c43b86a10c62 0x2aa066c6a90baa 0x1fa4066858b0842 0x206403d80cb1062))) (q (q (w 0x3442de84b70966 0x20bc03687d504f6 0xecc26f406d801e 0xed42de80c080f7) (w 0xe2c0fc85808157 0xed42de85650af6 0x20bc03b880b00da 0x3c417807f001e)) (q (w 0x1de007882f0152 0x206421880a30f19 0x20bc21687fb082e 0x62051c077001e) (w 0x238416c82ef08fa 0x1b41da87e9057e 0x1aa42ea86a111b2 0x20bc13d80a30b16)))))) (q (q (q (q (q (w 0x6641885bd001e 0xab4415853714d5 0xb5c15f86ff045e 0x20a42b285b70fd2) (w 0x18c446c806d0a32 0x9ec03b858b0d42 0x1b62de800f105e 0x20405d809d0251)) (q (w 0x8bc03781e9055e 0x1c3f482bf05b2 0x643fd806d1032 0x23643748831045a) (w 0x1a7c43b86a10c62 0x9ec03b80a30b16 0x1e416800f105e 0x661da84430ac1))) (q (q (w 0x20643fd806900fd 0x1dc4178417085a 0x1e00780070faa 0x1a8446c80d50fd1) (w 0x20c404b80070b16 0x20bc058800f105e 0x2843d34007801e 0x3c41785270b16)) (q (w 0xc4c415406d800e 0xafc03686a111b2 0x1b63f48831012e 0x1fa203bc9c301d1) (w 0x24b43f4403f807e 0x10dc2c586a90baa 0x209c3fd80c30f1a 0x1efc007882f000e)))) (q (q (q (w 0x1b43ea8525012e 0x20c4007882f007e 0x1fe007882f1456 0x9fc5a383c71179) (w 0x20646c85990aaa 0x112c016833306c9 0x60400080b71706 0x16c02081670102)) (q (w 0xc1c18a830f0ff6 0x1a9c33d88b30852 0x194c06785f50176 0x1ba41688555009e) (w 0x11c3d3829f059e 0x29e435088d90b32 0x20bc28f8007104e 0x1efc07f8097001e))) (q (q (w 0xf541e083dc8003 0x155406785f50002 0x1a8445988d90b32 0x248c53c82cf05a2) (w 0x202c21486e9012e 0x3c4178007104e 0xfc03f883101fe 0xb62aa88308003)) (q (w 0x206413d8d190ba5 0x20a403680630faa 0x149428684f30ff6 0x202c007882f000e) (w 0x1ac4418403f80fe 0x10a403687d504f6 0x1c413807f1016 0xfc000800f105e))))) (q (q (q (q (w 0x194c292805a8003 0x147c2cc802d009e 0x20c468c822d0292 0x5cc14784290dd2) (w 0x1a9c33d86a111b2 0x1e344bd86a90baa 0x20bc00388270002 0x603f880b001e)) (q (w 0xb9c07784bb0819 0x26401d40078d26 0xb61428b4e801f 0xee1b9836f06b1) (w 0x91201fc0030fe5 0x7d2010c01f0042 0x148c563404793f2 0x1b621f8ca2809f))) (q (q (w 0x126a03fcc2f1221 0x382040c14d05c2 0x3c50b80b90be6 0x1eec13889650596) (w 0x346c38485ec801f 0xea04bc58d0786 0xe9c67f40998322 0x27633b84c5098e)) (q (w 0xeea050c2231649 0x28431340a3844e 0x286001800113ba 0x1f02054c09f0995) (w 0x28405440b1835e 0x255c3c540a1807a 0x2cfc01e87bd04e2 0x206c3d28ba318fa)))) (q (q (q (w 0x27c00080030ff2 0x24b456340a18142 0x348435d85150baa 0x120c01e80030a92) (w 0x145441b40a9807a 0x4c404f80010152 0x325c28482ae8153 0x1abc345862f0e72)) (q (w 0xb6415f8d210d6e 0x200c01e84830a96 0x2a440086dd0ffa 0x8bc050813100a6) (w 0x14e0018001013e 0x107c0b98b2f0079 0xc3dc87870572 0xc3401e40a18942))) (q (q (w 0xf2054c00102e6 0xca4054878107c2 0x425080a10836 0x3292050c90b07fe) (w 0x16e401e801d058a 0x41e1809f0006 0x1f041e18034803b 0x28440d88330f52)) (q (w 0xd60018001013e 0xc16286050f81 0x1e3c002880d08b2 0x2cfc40640a1813e) (w 0x27c3c7803d000a 0x14ac4ea88368153 0x1440684590006 0x2af400840b78f52)))))))) (q (q (q (q (q (q (q (w 0x2a4050863b016e 0x1e3c01e8005101a 0x22c40fa40a1813e 0x246c313841111b2) (w 0x20dc2a58caf1a5a 0x41e180a101fe 0xf404288351036 0x104448d40a9813e)) (q (w 0x21405482dd13aa 0xf0c05080ff007a 0x2a604f881b0002 0x332c054809f1101) (w 0xa8405880bc816f 0x27c40d80030536 0x2a605b803d0152 0x258432d81010b81))) (q (q (w 0x9bc05088370aa6 0x18ec313829b0022 0xc15087c1058a 0x203421f89d5013e) (w 0xf404f80a9000a 0x14469880c8163 0x2c404f80a9007a 0x27c41b8c270153)) (q (w 0x54401a40b19996 0x2a405080ff054e 0x144068acd0162 0x246a05bc09f007a) (w 0xf0c3fe82970846 0x2140008acd016e 0x2c405080ff1036 0x27c01e8005101a)))) (q (q (q (w 0x2b3408889108143 0x2de101803c8163 0x1440680b10141 0x28604f80a9007a) (w 0x2a4050809f18ed 0x31f465c84cc8143 0x120c044859e8153 0x22611782bf0a96)) (q (w 0x5c058c3c318d1 0x440008003016e 0x2a205cc0a101ca 0xc00880b90162) (w 0x2a600080a101ca 0x32bc14b8d2b0e49 0x2dc02740a98152 0x104420f88b10efe))) (q (q (w 0x13e65e80a10152 0x31146548caf187d 0x19ec2ea8b510fee 0x1ad435c86bb0c52) (w 0x80c40982bf11c2 0x401e8d19000a 0x27c00183f1009e 0x255c000404f8142)) (q (w 0x9bc14b80110153 0xc404878b11d6 0xf4002804f0142 0x2dc03540b1988a) (w 0x1eba035cc450162 0x1404f80031776 0x24447040b1807a 0x27c001894b0086))))) (q (q (q (q (w 0x28424187210022 0xa4405b8001007a 0xa5c46980588087 0x235c00040598522) (w 0x234c3c48bbb1912 0xa4402c80430542 0xf400280a10006 0x2fc4ca86768087)) (q (w 0x2dc3c58821086a 0x1fe44048085197a 0xf4002806b0086 0x13c050809f0006) (w 0x15041fe853e8087 0x10e42408476809f 0x2de404284c680b3 0x19ec050878902e6))) (q (q (w 0x1400188e10d72 0x34644c2806b813e 0x3222048c09f007a 0x2c601e80b1000a) (w 0x236401e848311c1 0x8bc05088850c4e 0x2de39080030022 0x2eec05ccacd0eb9)) (q (w 0x2de0018043016e 0x10c05b80b90f45 0x27b451382b4816f 0x22c44c287890822) (w 0x27c05b82a11972 0xa5c04840b78086 0x2de05b809182aa 0x2dc05cc0050079)))) (q (q (q (w 0x255c41440b78002 0x2440088279007a 0x28400180b70f22 0x107c3c340918086) (w 0x10c0488910816f 0x1e44658881c8177 0x2fe21a87f8817b 0x223c0b984c7083e)) (q (w 0x120c2a48b250cee 0x463e803d010a 0x24402180a1013e 0x2e44ec40c18176) (w 0x30446980430122 0x32f4048c0bb0542 0x13d403f88088177 0x238400086b50b1a))) (q (q (w 0x1468c880f0fee 0xa8c4fa803d0176 0x27c00180430122 0x2cdc5ea40438142) (w 0x16e401e80050006 0x27b451389b880ff 0x1403f844d08c2 0xc01e82c50cc6)) (q (w 0x1ac07e80b080ff 0x238435a861f00fe 0x10c3dd8d190006 0x24601e8005013e) (w 0xa0c04880090731 0x16e403f80b10f12 0x238411486b50c3e 0x27c00187bb1a32)))))) (q (q (q (q (q (w 0x2601e80050086 0xaf201ac0430069 0x14c1e18329003a 0x7f400884eb017a) (w 0x104421f8459006a 0x456685b913aa 0x10c050809f0006 0x1e2a004c009007a)) (q (w 0x1aec04b85d5125a 0x13ac21385a10d6a 0x2f24001801112be 0x28400084830086) (w 0x16e44658cb3159a 0x54200ec03d013e 0x2b34465801d05ba 0x44200ec0090b72))) (q (q (w 0x120c14e806b0566 0x332c01e80a10002 0x7043d140098012 0x2c44ed83a5054a) (w 0x189c31d80090022 0x743dd82c50036 0x120c00280430006 0x9bc01e80a10002)) (q (w 0x6e48a80099996 0x1e2a00ec41b016d 0x5aa00ec01d017e 0x29440cb841f05b6) (w 0x8a420280171156 0x1ad430f8b850142 0x1aec2ea86b90cf6 0x2f2400480030dea)))) (q (q (q (w 0x295c3c040178086 0x2f2405080170f36 0x10c37a86bb0baa 0xf0c31a8ab30012) (w 0x120c37a8aa30d5e 0x2b0401e8771010a 0x27c00180010036 0x5e00480430142)) (q (w 0xd631d82c50079 0xc0008acb0079 0x32bc0b787ff074e 0x28404f8b3f003a) (w 0x20fc3e1801715da 0x5c65780090086 0x120c162809c80a7 0xc000803d010a))) (q (q (w 0x2bb4050801d013e 0x1dc400b8b3f002e 0xb240048043013e 0x10c00b8aed00a6) (w 0x187c1cc40178012 0x5c035803c803b 0x5c04f8d191582 0x1fdc0048a0e80a7)) (q (w 0x5e00b80b900a6 0x1fdc224891f16f5 0x14e00b80091026 0x120c55e850b050d) (w 0xf400480a10002 0x14c21f891f0086 0xd2c4834053802e 0x234c4f7405380a6))))) (q (q (q (q (w 0x14c14d80170012 0x2c1bc8aae80a7 0xe741a180f7007a 0x5c00485b115f6) (w 0x14c004883f1026 0x1bcc47f8bd08017 0x1ac14d88d280d7 0x2af43c881730506)) (q (w 0x28400187c30572 0x2c02980170086 0x3d46288a1480d7 0x2bec1ce834101ee) (w 0x1ae00b806b0b62 0x2e145e0801d0c79 0x8a415c8163195e 0x2c03587bb101e))) (q (q (w 0x10c050800300a6 0x2292005c0b9002e 0x34c10883eb06ba 0x17041d280a50346) (w 0x9040c682d9070e 0x2cfc137892f1132 0x257c008800311d6 0x18a430f84490016)) (q (w 0x22bc35d85d50d6a 0x10c01e8bc90002 0x20400740178142 0x2eec3dd82710482) (w 0x187c31485d5002e 0x120c45786b50d76 0x28401e80051792 0x10c005895f0022)))) (q (q (q (w 0x3e001800107e2 0x3c15980090eb9 0x49417a83ba801f 0x1b41f5813b063e) (w 0x7c052861f0c5e 0x22bc3b786b50d5e 0x2ab416580010906 0x257c01e82c50c76)) (q (w 0x10fc1e6800f0086 0x9c400182b905b2 0x5e050800b0022 0x1e6c021800905f5) (w 0x76021800f0f72 0xf464c80a90f01 0xc00b801d185e 0x2c00880430142))) (q (q (w 0x2c61780b0802f 0x3c00d4017802e 0xd4001400f802e 0x2bcc2738014802f) (w 0x2a4c2418c4716d6 0x86410a83c3007a 0xbb43d281570d9a 0xae400b8a6f0d56)) (q (w 0x321416c800112be 0x27c22f80a10022 0x10c00780030016 0x27c22f8ae10012) (w 0x10c00780030016 0x31bc4b140158012 0x19bc59f87ba802f 0x106463787b9074e))))))) (q (q (q (q (q (q (w 0x544af80a10002 0x2c008800305b2 0x243e3800f0f7a 0x5c61b401b8086) (w 0x10c00487c7002a 0x5e00d800b0022 0xae435a88af0079 0x2840018001002e)) (q (w 0x1e4c044803c8037 0x10c007809f08be 0xae430f80210012 0xf0c36080a101ca) (w 0x9c400d86290002 0x2c00882d9002e 0x294c1fa40098006 0x14140e883230082))) (q (q (w 0xa9459f89c1031a 0xae400a809f0012 0x284072858d0c3e 0x28840d180010786) (w 0x5c138801b0c52 0xc005801105b2 0x17b459f8a308013 0x10c4af83f50826)) (q (w 0x284072858d002a 0x2cfc033401d8016 0x257c00e85ed09fa 0x41e18043002a) (w 0x9c400d86291442 0x2c00882d9002e 0x1e4200ec0090006 0xf0c004801d1576)))) (q (q (q (w 0x416c895f0d82 0xc00d86290086 0x260058011002e 0xb643c58035142d) (w 0x2c00b82b90022 0x24050800f0006 0x1459f88088007 0x3c0048003007a)) (q (w 0x2c540374003802a 0x11424e4005845e 0x13541b4813f070a 0x117425b802909ba) (w 0x260208299076a 0xd1c15b856d0019 0x3e0018b7c8017 0x29a2008c5bd09b5))) (q (q (w 0xc53f40158006 0x6e1118046802f 0x11144278a1f08e5 0xc00088230786) (w 0x860018cdc803b 0x26fc3ef40298a1a 0x197201ac00315ba 0x27e43f5403d86f6)) (q (w 0x14343c840438dfe 0x11e1e18954808b 0x137a017c337005d 0x97a028c07500a2) (w 0x28ca029c08b05be 0xc42940678006 0x1b6001884080d7 0x1f22037c0030f2d))))) (q (q (q (q (w 0xc40a40758006 0x206001885080ff 0x2012042c0031045 0xc42740898006) (w 0x246001884a8117 0x211a04bc0030fbd 0xc37e409d8006 0x2860018838813f)) (q (w 0x1c42054c0030f61 0xc38a40b18006 0x2e6001870c816f 0x2e7a05dc0031321) (w 0xc5c640bd8006 0x3060018bf0817f 0x2712065c003199d 0xc67d40cd8006))) (q (q (w 0x34600186ea819f 0x25f2069c00311c9 0xc24c40d78006 0x3760018ce881b7) (w 0xda070c00308cd 0xc53d40378006 0x126001804881cb 0xca03cc00300f1)) (q (w 0xc23c40338006 0x3b6001846481d3 0x2152077c0030889 0xa1404540038006) (w 0x16f400440fb8f96 0x9bc466400999c2 0xa3c3c080eb1446 0x3f66718003050a)))) (q (q (q (w 0x288c00181b319c5 0x23c64a8a6481ff 0x1ee40208ce3119a 0x1e0407f80fd0a4a) (w 0x288c001826f051e 0x225c04f408f850a 0x3fe5fc803e81fb 0x22a080cc0d00d9)) (q (w 0x282403f41059732 0x43e4cd80908213 0x1b2088c4b506c1 0x184048411588f6) (w 0x2462b3890080c3 0xba08bc2931a1d 0xa5408c402f8976 0x7e00f80c48233))) (q (q (w 0x3c2062c44f06fd 0x9e44ab405f80be 0x46e2de817881e3 0x5d208ec4b103e1) (w 0xf140614127852a 0x46e221811a8253 0x2da2041c6af0105 0x3dc19e412b87da)) (q (w 0x15cc05d40f787b2 0x4ce4c580748263 0x1ee209dc98d00e9 0x162c21980b9117e) (w 0x1f2a05cc0750982 0x1a8446c80010036 0x130404785650172 0x2e605d813b00ea)))))) (q (q (q (q (q (w 0x17f406f8a8f08e9 0xe341e1832f0c8e 0x151c108889e8177 0x16043e580030f6a) (w 0x2ac1da83750af6 0x1edc2de85650266 0x2e43e081310f8e 0x24944c140b98276)) (q (w 0x4c62de820081bf 0x2a2099c5110151 0x1d405f82811226 0x4ee29480a8817f) (w 0x22209fc48d129d 0x7cc4c141438a52 0x1da0a3c3bd08fe 0x1de52d840916aa))) (q (q (w 0x309206fc0df07a9 0x19d42634149860e 0x260c050414b88e6 0x3a60748a5c829b) (w 0x7e1ed8301003d 0x15ea0a8c3410609 0x11c0424155876a 0x55e2438666808f)) (q (w 0x42a0aec765002d 0x9ec049410b894a 0x3bc13d83b68127 0x58e09c806a82c3) (w 0x596292828f0f0d 0x38a0b4c5250ff9 0x1f9a071c4a50946 0x5a0b5c7851a36)))) (q (q (q (w 0x724089416382c6 0x9a4174852d02f6 0x174669411384ce 0x1fc4675884480bb) (w 0x26e0b8809a82db 0xcec09783ed10e1 0x5be2718810825f 0x20743c88ce10255)) (q (w 0x3f607e86e48257 0xdb20b8c0630101 0xcec57b896b023e 0x33c1b5864102a2) (w 0x52c0528677060e 0x5cc0a3814d01be 0x28403f847f077a 0x1f4421487d681bf))) (q (q (w 0x147c030411f84f6 0x85c1a680ba80c3 0x2dcc04681c3062e 0x11fc1ea83d70942) (w 0x2ee251810a811b 0x200a085c3bd1409 0x204c087842d00c6 0x10dc41b4027804e)) (q (w 0x1a5c40d410f8f2a 0x1eea0a3c7d70f1e 0x1620a5c7890512 0x6840a9803b0176) (w 0x33202cc3c90796 0x13da05dc817059a 0x1fd414480b30452 0x2d2a066cbe30f32))))) (q (q (q (q (w 0x2e4066814d890e 0x34a066c001077a 0x2ea0a8c0bd0562 0x54405c80cd0296) (w 0xb0c57c85a0819b 0x32c01f84870166 0x334045807f00de 0x33600080b902a2)) (q (w 0x12dc0fc838909a9 0xed449a85810af6 0x52e2de856508ba 0x53605c814d0001) (w 0x201c603869f1699 0x133a0a9cbe30fea 0x1f3c20482d70c4e 0x313c2598347058a))) (q (q (w 0x1044216808701fe 0x41de8153029a 0x52c05c808f0aca 0x3340a58a07019a) (w 0xec1be801e81ff 0xd5c1aa80b5015a 0xf6c1ea8191032e 0x1adc340865909f2)) (q (w 0x33c16185a10d6a 0x274072803f0112 0x52c24383bd0196 0x22c03a807f0002) (w 0x7e06680ff013e 0x4ac3ec403b9762 0x2d2c1138431082e 0x88c335850d12aa)))) (q (q (q (w 0xef405c803b090e 0x335400f89750002 0xee00f89eb003e 0x612056c229007d) (w 0x41de808b15de 0x5241b440b5815a 0x144422e80a90082 0x138405a80b300de)) (q (w 0x121c1de83b500da 0x1d4056808b0002 0x8401d801f00fe 0x2ce01d801f00da) (w 0x2d601d80ad00e9 0x961e983d10049 0xc9c30d83cf0bc9 0x22c06080250482))) (q (q (w 0x138403f80b500ea 0x7c059803b00da 0x2a4004806e804b 0xec03a82810506) (w 0x1b401080250006 0x1ac200fc01f0076 0x1fd401182230476 0x342011c2291802)) (q (w 0x8c321402582e2 0x41de801b17c6 0x2e42c586a111b2 0x170c6794023803e) (w 0x8c06880810852 0x2ec3dd4023803e 0x944f5403b8046 0x23c00f80230076))))))))) (q (q (q (q (q (q (q (w 0x1cc59e81688047 0x262c2c586a111b2 0x23c00f802317b6 0x7c0118a06803f) (w 0x40568156803f 0x1d403f80cb01ca 0x7e00f80238116 0x121c28f80271695)) (q (w 0x7c00080b9001e 0x7c084801f00d6 0x22fc01c401f8046 0x832011c8f10b16) (w 0xd1c08e88c300fa 0x13042b28825090a 0x9e0a58798804b 0x162c2928425100e))) (q (q (w 0x941e18c070d3e 0x965f180010fea 0x162c34f8c070fe9 0x14c441281050786) (w 0x34040128525100e 0x21342b28be3002a 0x9605c8001003e 0xee00b80ab1369)) (q (w 0x1ad203ec01b0001 0x26d42b2807d0046 0x8e012803b002e 0x1fe201dcbc90b35) (w 0x16041da802b1562 0x26ec1e182210afa 0x13bc1f483eb0bda 0x187c32d8899014a)))) (q (q (q (w 0x160411085568057 0xed40a5815500be 0x162c208802b0fc6 0x257c01d86b511e2) (w 0x15942de822306ea 0x149401180b90002 0x26ca015c01f004a 0x5b4041403b8966)) (q (w 0xec41083c30fe2 0x7c01580dd0446 0xae01280b90002 0x14c405b87490099) (w 0x23c42c584110072 0x7c2b2807d0d6a 0x43c0318038809b 0x27e435a88f10b16))) (q (q (w 0x13441b80dd0446 0x401280230056 0x230c08a40238a3e 0x2414006817702b2) (w 0x12dc1c584dd0442 0x104466a83b513ae 0x88c166866b0d62 0x143403588430b7a)) (q (w 0x96011801f0172 0x28c09681910079 0xb340168ad10dbe 0x89c4aa83cb0792) (w 0xe42688ce10fb2 0x175466a87910b16 0x149c335861f11e2 0x88c35a86bb00ca))))) (q (q (q (q (w 0x147c41f89751752 0x210c41986f10906 0x9400080b90a1a 0x8e011801f079a) (w 0x18642f8809b00a9 0x65c0c8837b026e 0x3045b38405032a 0x1aec1e583c90baa)) (q (w 0x3940568ba912aa 0x7c1e685730196 0x42418075013e 0xdc01180a10116) (w 0x26444940258046 0x2bc30f868b047e 0x32fc35a86b7014e 0x5dc037402b8b42))) (q (q (w 0x24142ac800d0056 0x11f40f182210b02 0x12dc26a84dd0716 0x2241da844f13ae) (w 0x1b428880a90a1e 0x16f4000809f003e 0x27403a80ad004a 0x8c04580c10196)) (q (w 0x276c0d186108057 0xb601f8375012e 0xf605480ab0285 0xfc1628627005a) (w 0x1d404580250056 0x120c40640258046 0xb604780248057 0x1bc0748b0b0109)))) (q (q (q (w 0x2b405482830d6a 0x23c07d82810036 0x94001801f12ea 0x21ca00dc0b90002) (w 0x2141e18c070d5e 0xa0c274806f189e 0x40404e80cb007e 0x2e400d80fb011e)) (q (w 0xe01280030002 0xc0168565017d 0x121c4064003804a 0xda00dc9f90b32) (w 0x23c01140038006 0x7e11c80038006 0x6a011c0fd0dc1 0x1e42012c6a111b2))) (q (q (w 0x10a421b880f0186 0x1fb441982bf0d62 0x88c3358cd50a1a 0x7ec581402d8006) (w 0xc0638617095e 0x101c5e28920809b 0x114c2de84b314be 0x12f202ac003009a)) (q (w 0x45400cc0190886 0x59c1778bcf0232 0x1ac42ea841109ba 0x1fb437f82bf0d76) (w 0xed44eb84b70a1a 0xb42de866b19aa 0x1faa016c0030446 0x46a02fc7cd02d6)))))) (q (q (q (q (q (w 0x19625985bd0032 0xa016c02d1761 0xe2c1dc4007800e 0xda41818cdb096e) (w 0x1174509804113ae 0xc14f85bd076a 0xb6016806a80eb 0x293a03ecb570005)) (q (w 0x8bc41a814708d6 0x2544fc859900be 0x1a8434f88d907e6 0x162a02fc0390b16) (w 0x19f401c4025804a 0x10c35a88f10b16 0x206000802d0446 0xbac0ad838901c1))) (q (q (w 0x12dc09881f90716 0x5542c081390296 0x16f40558935025e 0xb404083b50aca) (w 0x1f400b40818006 0x2041c02d0102 0xb4111876500be 0x88c158802480bf)) (q (w 0x162a047c0d70002 0x574016409594da 0x15640eb40998102 0x6b40cd89930316) (w 0x305423e89df00f6 0x2364344826d1716 0x17c02e844f0d42 0x88c01680810252)))) (q (q (q (w 0x5c00180990106 0x18c047405d8102 0x25446d826c80bf 0x174084805f090e) (w 0x176040802d0002 0x92015c4870055 0xafc677402597b6 0x36c5c8885a80bf)) (q (w 0x1445588ca70a02 0x17402f86b10822 0xb468085650446 0xc404340818006) (w 0x17c358802502a2 0x88c02e802d0102 0x159418440258002 0x17401289b48063))) (q (q (w 0x52012c05d01ba 0x5603980030272 0x41e188bf1049 0x1a64203405d8aca) (w 0x1094013405f8676 0x104402f8825020a 0x1a84293858b0f66 0x2f8c2b2805d0c86)) (q (w 0x543f0822f00e6 0x3c01287f5005a 0xa3c022400f804a 0x31411081cc802b) (w 0x1ec06481ab0336 0x1f82012c003089e 0x2dcc50d402784f6 0x341d683630646))))) (q (q (q (q (w 0x16340208ce1024e 0x4e44f583d5060e 0xac39a86b50cb2 0xe400080c30216) (w 0x39a006c003000e 0x93c08980eb0632 0xb600182d500ae 0x294016800d19e5)) (q (w 0x1ad432c89eb030a 0xe406180010e6a 0x45c003813919c2 0x104007826f19b6) (w 0xc09c8bb10006 0x3352006c00302c6 0x374006802d86ea 0x24035400d801a))) (q (q (w 0x26001800d0272 0x260048cf7005a 0x1ad4478811f19b1 0x3c01382230086) (w 0x2343e8400d8002 0x2894129814f0fae 0x58423a811f0d2a 0x42c00780270056)) (q (w 0x2a3c154402d8002 0xb42f2816f14ee 0x584085802308ea 0x19ec00684fb00c6) (w 0x1ae432c858d0c6a 0x47c01586b50d5e 0x1d411180c30086 0x3c00480270002)))) (q (q (q (w 0x2403080030696 0x24c007400d801e 0x8da004c009001a 0x36079809105d2) (w 0x2442c826f0cd6 0x5c00489b5001e 0x3dc13340098012 0x139417380711106)) (q (w 0x4e400a40178006 0x3c004803517ee 0x3c00481650006 0x34c03280bc8013) (w 0x2f1c001400f81a2 0x8e14a8002802b 0xa013c2930005 0x924001402b833e))) (q (q (w 0xe60638002805b 0xa020c6bd0005 0x67400140458282 0x1765d0800280af) (w 0xa00fc01f18cd 0x30c001405f8192 0xe028800280c3 0x27a028c0090115)) (q (w 0x9401040638012 0x55c03f4025804e 0x9c21e801680d7 0x4cc004806d0042) (w 0x12200bc00900da 0x8d409181250ac6 0xf0c493838f06e6 0x5c04280ef003a))))))) (q (q (q (q (q (q (w 0x1abc31a84e9007e 0x166435b868b01f2 0x1b404e80a10906 0x18c00480cb0002) (w 0x77402c401780a2 0xab409081db03be 0x3b415f82d916d6 0x18bc274803f0066)) (q (w 0x1a2c07c86af0c6a 0x1b424185990d6e 0x240288063012e 0x240508001003b) (w 0x2400b809d0196 0x193c2b18102802f 0x12c11e805b009e 0x1bc0078173027e))) (q (q (w 0x1ad432c84e90ae6 0x1a2c07c86b90cf6 0x27424185990d6e 0x1fc2878001077a) (w 0x32c03680a1002e 0x3e004805100c6 0x1c04280ef003d 0x274274803f001e)) (q (w 0x5c03f850f0112 0x24028806d0142 0x284000809d003a 0x1b1a003c0090196) (w 0x3bc050806f0162 0x1bbc005400f8012 0x154017807700ae 0x17c0dd80390222)))) (q (q (q (w 0x1c2de84b30876 0x2c03280208017 0x2e004800700da 0x3b462780190051) (w 0x1fc2cd83bd0d5e 0x13a406580010016 0xafc259806d013a 0x2400385bd007e)) (q (w 0x11f400a400b80a2 0xfc35782bf0b42 0x13a4065804d01da 0xf0c003806d013a) (w 0x144000800b010a 0x9403640158012 0x8200bc009000e 0xac110804504b2))) (q (q (w 0x16f400b89bb092e 0x4cc004806d000e 0xfa00bc00900da 0x25c01a80d9000a) (w 0x13a400a806f002e 0x2141e1806d013a 0x1600480010016 0x51416a813d0021)) (q (w 0x29402e802d0056 0x9c01f82bf08d2 0x275c25b8075017a 0x1fc0108067076a) (w 0x2c065806d0002 0x14400385bd000a 0x1ac02840118012 0x26b403f40158012))))) (q (q (q (q (w 0x14a00bc00900a2 0x41c1968349061e 0x16341d183d51766 0x5c35a86590c52) (w 0xd406c80150466 0x1bc05e8011012e 0x121c010806700ea 0x13a4065800500fe)) (q (w 0xf0c003806d013a 0x18c000800b010a 0x50a002c0510012 0x2ac400140078b86) (w 0x18401980470882 0x142b283751a02 0x28424180e50196 0x2e00480510002))) (q (q (w 0xe401181890081 0xcc00380468023 0x120c00580a90022 0x32c00080050142) (w 0x1e028800901ca 0x3404001825707d5 0x140a585650072 0x52c044813b08a6)) (q (w 0x1e0048005000e 0x266430185d501c5 0x120c0b986b50d76 0x10c0548089016e) (w 0xc41ba810d0142 0x4037800507e2 0x1c15f82510196 0x2e0048051007e)))) (q (q (q (w 0x1440508483001d 0xdd401e40118012 0x35435c867b0022 0x2c003803f000a) (w 0x2e00480510002 0x4605080f1007d 0x1c04b800100de 0x5602880090016)) (q (w 0x230c1a38c1f0005 0x4d4042803b0876 0x5401f803305b2 0x4003806f006a) (w 0x25c07280050aca 0x2001c0090016 0x4602880090022 0x230c1a3815f0025))) (q (q (w 0xcc16c8135010a 0x2a413e8011007e 0x2c04b80031a02 0x1bc000856501ca) (w 0xe0048005000e 0xfc0198b1f01a9 0x24065400781ca 0x1e449e80f48017)) (q (w 0x35c4b580df093e 0x2a0c034833b00de 0x1403e80010006 0x8c00640118012) (w 0x19ec0558005001e 0x1fc24385990d72 0x24002807d0006 0x2c000801100a2)))))) (q (q (w 0x6c48b8bd8801b 0x24028807f0142 0x3c0188004801f 0x4005800d0112) (w 0x2b5a002c0090006 0x14042841518b6 0x2c0068089019e 0xc03f8001090e)) (q (w 0xef400380510012 0x24001807f0002 0x4803700a2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474192 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1118 7),Z2201,Z3433⟩,⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1386 32),Z2331,Z3778⟩,⟨Z528,Z1661,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3935 u126 126)⟩,⟨Z792,(R u70 Z1946 70),(R Z2910 u116 116),Z4016⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4128,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1202,Z2231,Z3569⟩,⟨(R u65 Z399 65),Z1416,Z2383,Z3859⟩,⟨Z590,(R Z1744 u114 114),(R u52 (R u50 Z2659 50) 52),Z3958⟩,⟨(R Z894 u114 114),Z2011,(R (R Z3183 u58 58) u61 61),Z4036⟩⟩,⟨⟨⟨Z187,Z4155,Z187,Z187⟩,(R Z1292 u58 58),Z2253,Z3620⟩,⟨Z457,Z1487,Z2435,Z3897⟩,⟨(R u70 Z676 70),Z1786,(R Z2722 u61 61),(R Z3976 u126 126)⟩,⟨Z952,(R u57 Z2074 57),Z3317,Z4055⟩⟩,⟨⟨(R u70 Z279 70),Z1356,Z2269,Z3716⟩,⟨Z496,(R u32 Z1540 32),(R u57 (R u50 Z2490 50) 57),Z3917⟩,⟨(R u71 Z730 71),(R Z1846 u116 116),Z2818,Z3996⟩,⟨(R Z1025 u5 5),Z2158,Z3375,(R Z4075 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),Z3441⟩,⟨(R u7 (R u6 Z318 6) 7),Z1391,Z2339,Z3803⟩,⟨Z551,Z1694,(R (R Z2646 u113 113) u123 123),Z3944⟩,⟨(R u65 Z821 65),(R u70 Z1951 70),Z3052,Z4021⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4134 u109 109),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1223 57),Z2235,Z3575⟩,⟨Z425,(R Z1427 u96 96),Z2389,Z3864⟩,⟨(R Z602 u5 5),Z1754,(R u52 (R u50 Z2663 50) 52),(R Z3962 u109 109)⟩,⟨Z916,Z2034,(R u127 (R u125 Z3241 125) 127),Z4040⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z4160 u117 117) u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1318 u89 89) u122 122),Z2257,Z3653⟩,⟨Z466,(R u32 Z1492 32),(R Z2459 u64 64),Z3903⟩,⟨(R u7 Z688 7),Z1798,(R u50 Z2754 50),Z3982⟩,⟨Z980,(R u57 Z2081 57),Z3321,Z4060⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1372 u89 89) u123 123),Z2275,Z3724⟩,⟨Z504,(R u127 Z1579 127),(R u57 Z2499 57),(R Z3921 u109 109)⟩,⟨(R u32 Z745 32),(R Z1851 u116 116),Z2839,Z4000⟩,⟨(R u6 Z1067 6),(R (R Z2166 u105 105) u122 122),Z3384,(R (R Z4081 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4118 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,Z2223,Z3509⟩,⟨(R u71 (R u70 Z344 70) 71),Z1395,Z2345,Z3831⟩,⟨Z562,Z1704,(R u52 (R u50 Z2651 50) 52),Z3948⟩,⟨(R u50 Z854 50),(R u7 Z1971 7),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4138 u109 109) u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1231 57),Z2239,Z3591⟩,⟨Z434,(R Z1452 u61 61),Z2413,Z3874⟩,⟨(R u6 Z650 6),Z1773,Z2703,Z3968⟩,⟨Z931,Z2049,(R u127 (R u125 Z3251 125) 127),Z4045⟩⟩,⟨⟨(R u70 Z271 70),Z1322,Z2261,Z3692⟩,⟨Z473,(R u32 Z1497 32),Z2469,Z3907⟩,⟨(R u7 Z700 7),Z1803,Z2762,Z3986⟩,⟨(R Z1001 u116 116),Z2121,Z3333,Z4066⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1376 32),Z2291,Z3754⟩,⟨Z512,(R (R u32 Z1612 32) u64 64),(R u50 Z2547 50),Z3927⟩,⟨(R u32 Z755 32),Z1866,(R u127 Z2850 127),(R Z4006 u117 117)⟩,⟨(R u6 Z1077 6),Z2170,Z3412,(R Z4086 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4123 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1178 32),Z2227,Z3547⟩,⟨(R u1 Z376 1),Z1409,Z2368,Z3840⟩,⟨Z577,Z1720,(R u52 Z2655 52),(R Z3952 u93 93)⟩,⟨Z872,(R u71 Z1993 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4030 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4144,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1269,Z2243,Z3614⟩,⟨Z443,(R u32 Z1482 32),(R u127 Z2418 127),Z3878⟩,⟨(R u70 Z667 70),Z1778,Z2712,Z3972⟩,⟨Z942,Z2061,(R u127 Z3295 127),Z4051⟩⟩,⟨⟨(R u70 Z275 70),(R Z1344 u59 59),Z2265,Z3710⟩,⟨Z484,(R u32 Z1535 32),Z2484,(R Z3911 u93 93)⟩,⟨(R u71 Z717 71),(R u52 Z1818 52),Z2806,Z3992⟩,⟨Z1011,(R Z2141 u58 58),Z3351,Z4071⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1381 32),(R Z2301 u61 61),Z3760⟩,⟨Z521,(R u1 Z1647 1),(R (R u50 Z2566 50) u58 58),Z3931⟩,⟨(R Z786 u96 96),(R u6 Z1923 6),Z2895,Z4010⟩,⟨(R u70 Z1099 70),(R Z2193 u59 59),Z3424,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4109,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1142 71),Z2205,Z3434⟩,⟨Z315,(R u32 Z1387 32),Z2332,Z3780⟩,⟨Z533,(R u65 Z1670 65),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3936 u126 126)⟩,⟨(R u1 Z795 1),(R u70 Z1947 70),(R Z2911 u116 116),Z4017⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4129,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1210 u96 96),Z2232,Z3570⟩,⟨(R (R Z417 u89 89) u105 105),Z1417,Z2384,Z3860⟩,⟨Z596,Z1746,(R u52 (R u50 Z2660 50) 52),Z3959⟩,⟨Z898,Z2019,(R (R Z3184 u58 58) u64 64),Z4037⟩⟩,⟨⟨⟨Z188,(R Z4156 u126 126),Z188,Z188⟩,(R Z1293 u58 58),Z2254,Z3627⟩,⟨Z459,Z1488,Z2442,Z3900⟩,⟨(R u70 Z677 70),Z1789,(R Z2724 u61 61),Z3979⟩,⟨(R u52 Z955 52),(R u57 Z2076 57),Z3318,Z4057⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1365,Z2271,Z3718⟩,⟨Z500,Z1545,(R u57 (R u50 Z2493 50) 57),Z3918⟩,⟨(R u71 Z732 71),(R Z1848 u116 116),Z2819,(R Z3997 u109 109)⟩,⟨Z1057,Z2161,Z3376,(R Z4078 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),Z3446⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1392 32),Z2341,Z3806⟩,⟨Z552,Z1695,(R u52 (R u50 Z2648 50) 52),Z3945⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1962 7),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4022⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4135 u109 109) u117 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1225 57),Z2236,Z3578⟩,⟨Z428,Z1434,Z2393,Z3866⟩,⟨(R u6 Z638 6),Z1760,(R u52 Z2664 52),Z3963⟩,⟨Z926,Z2038,(R u127 Z3245 127),Z4042⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4162,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1319 u89 89) u122 122),Z2258,Z3661⟩,⟨Z468,(R u32 Z1493 32),(R Z2460 u64 64),Z3904⟩,⟨(R u7 Z691 7),Z1799,Z2755,Z3983⟩,⟨Z982,(R u57 Z2083 57),Z3323,(R Z4061 u126 126)⟩⟩,⟨⟨(R u7 Z296 7),(R Z1373 u123 123),Z2277,Z3733⟩,⟨Z506,(R (R Z1581 u93 93) u96 96),(R u57 Z2505 57),(R Z3922 u109 109)⟩,⟨Z746,Z1852,(R u127 Z2840 127),Z4003⟩,⟨(R u6 Z1069 6),(R (R Z2167 u105 105) u122 122),Z3385,(R Z4082 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1168 32),Z2224,Z3517⟩,⟨(R u71 (R u70 Z345 70) 71),Z1403,Z2346,Z3833⟩,⟨Z574,(R u50 Z1705 50),(R u52 Z2652 52),Z3949⟩,⟨Z856,(R u7 Z1973 7),(R (R Z3101 u122 122) u123 123),(R Z4027 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4141,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1232 57),Z2240,Z3593⟩,⟨Z437,(R Z1453 u61 61),(R u127 Z2414 127),Z3875⟩,⟨(R u6 Z653 6),Z1774,Z2704,(R Z3969 u117 117)⟩,⟨Z933,Z2051,(R u127 (R u125 Z3252 125) 127),(R Z4046 u126 126)⟩⟩,⟨⟨(R u70 Z272 70),Z1325,Z2262,Z3696⟩,⟨Z474,Z1500,Z2473,Z3908⟩,⟨(R u7 Z706 7),Z1804,(R u50 Z2764 50),(R Z3987 u93 93)⟩,⟨(R Z1002 u116 116),Z2130,Z3337,Z4067⟩⟩,⟨⟨(R u71 Z303 71),Z1378,(R Z2297 u61 61),Z3756⟩,⟨Z513,(R (R u32 Z1613 32) u64 64),(R u52 (R u50 Z2553 50) 52),Z3928⟩,⟨(R u32 Z758 32),Z1869,Z2859,Z4007⟩,⟨(R u70 Z1086 70),Z2188,Z3413,(R Z4087 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4124,Z35,Z35⟩,(R u32 Z1181 32),Z2228,Z3563⟩,⟨(R u1 Z377 1),Z1410,(R (R Z2379 u109 109) u126 126),Z3841⟩,⟨Z578,Z1721,(R u52 Z2656 52),Z3955⟩,⟨Z873,(R u71 Z2002 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4145 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1275,Z2250,Z3615⟩,⟨Z450,(R u32 Z1483 32),(R u127 Z2425 127),Z3879⟩,⟨(R u70 Z670 70),Z1780,Z2713,Z3973⟩,⟨Z945,(R u57 Z2067 57),(R u127 Z3296 127),Z4052⟩⟩,⟨⟨(R u70 Z276 70),(R Z1345 u59 59),Z2266,Z3712⟩,⟨Z490,(R u32 Z1536 32),Z2485,(R Z3912 u93 93)⟩,⟨(R u71 Z720 71),Z1821,Z2807,Z3993⟩,⟨Z1013,(R Z2142 u58 58),Z3352,(R Z4072 u117 117)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1382 32),(R Z2302 u61 61),Z3762⟩,⟨Z522,(R u1 Z1649 1),Z2594,Z3932⟩,⟨(R Z789 u96 96),(R u6 Z1924 6),(R Z2906 u116 116),(R Z4011 u126 126)⟩,⟨(R u70 Z1100 70),(R Z2194 u59 59),Z3425,(R Z4104 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),Z2214,Z3437⟩,⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1388 32),Z2333,Z3782⟩,⟨Z537,(R (R Z1687 u105 105) u113 113),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3940⟩,⟨(R u1 Z808 1),(R u70 Z1949 70),(R u57 Z2928 57),(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4130 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1213 u96 96),Z2233,Z3572⟩,⟨Z421,Z1421,Z2386,Z3861⟩,⟨Z599,Z1748,(R u52 (R u50 Z2661 50) 52),Z3960⟩,⟨Z907,Z2025,(R u127 (R u125 Z3239 125) 127),Z4038⟩⟩,⟨⟨⟨Z189,(R Z4158 u117 117),Z189,Z189⟩,(R Z1295 u58 58),Z2255,Z3642⟩,⟨Z460,Z1490,(R Z2456 u64 64),Z3901⟩,⟨(R u70 Z679 70),Z1794,(R Z2725 u61 61),Z3980⟩,⟨(R u52 Z958 52),(R u57 Z2078 57),Z3319,(R Z4058 u117 117)⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1370 u89 89) u123 123),Z2272,Z3719⟩,⟨Z501,Z1546,(R u57 (R u50 Z2496 50) 57),Z3919⟩,⟨Z735,(R Z1849 u116 116),(R u127 Z2837 127),(R Z3998 u109 109)⟩,⟨(R u6 Z1060 6),(R (R Z2164 u105 105) u122 122),Z3380,(R Z4079 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1156 71),(R Z2221 u123 123),Z3458⟩,⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1393 32),Z2342,Z3823⟩,⟨Z553,Z1698,(R u52 (R u50 Z2649 50) 52),Z3946⟩,⟨Z845,(R u7 Z1965 7),Z3097,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4136 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1226 57),Z2237,Z3579⟩,⟨Z431,(R Z1450 u61 61),Z2395,Z3868⟩,⟨(R u6 Z644 6),Z1763,(R u52 Z2665 52),Z3964⟩,⟨Z928,Z2043,(R u127 Z3246 127),(R Z4043 u117 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4163 u126 126),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1320 u89 89) u122 122),Z2259,Z3675⟩,⟨Z469,(R u32 Z1494 32),(R Z2461 u64 64),Z3905⟩,⟨(R u7 Z694 7),Z1800,(R u50 Z2758 50),Z3984⟩,⟨(R Z999 u116 116),Z2117,Z3327,(R Z4063 u93 93)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1374 u89 89) u123 123),Z2278,Z3735⟩,⟨Z507,(R (R u32 Z1609 32) u64 64),(R u57 Z2506 57),Z3923⟩,⟨(R u32 Z749 32),Z1854,(R u127 Z2841 127),Z4004⟩,⟨(R u6 Z1073 6),(R (R Z2168 u105 105) u122 122),Z3386,(R Z4084 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1172 32),Z2225,Z3524⟩,⟨(R u1 Z370 1),Z1404,Z2348,Z3835⟩,⟨Z575,(R u50 Z1707 50),(R u52 Z2653 52),Z3950⟩,⟨(R u50 Z860 50),(R u7 Z1978 7),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4142 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1234 57),Z2241,Z3596⟩,⟨Z440,(R Z1454 u61 61),Z2415,Z3876⟩,⟨Z656,Z1775,Z2706,(R Z3970 u117 117)⟩,⟨Z937,Z2054,(R u127 (R u125 Z3253 125) 127),Z4048⟩⟩,⟨⟨(R u70 Z273 70),Z1339,Z2263,Z3707⟩,⟨Z478,(R (R (R Z1531 u93 93) u96 96) u126 126),Z2482,Z3909⟩,⟨Z709,(R u52 Z1807 52),(R u50 Z2770 50),(R Z3988 u93 93)⟩,⟨(R Z1003 u116 116),(R Z2138 u58 58),Z3339,(R Z4068 u109 109)⟩⟩,⟨⟨(R u71 Z308 71),Z1379,(R Z2299 u61 61),Z3758⟩,⟨Z516,Z1640,(R u52 (R u50 Z2554 50) 52),(R Z3929 u117 117)⟩,⟨Z766,(R Z1875 u5 5),(R u52 Z2865 52),Z4008⟩,⟨(R u70 Z1091 70),(R Z2191 u59 59),Z3415,(R (R Z4088 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4126,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1186,Z2229,Z3564⟩,⟨(R u1 Z379 1),Z1411,(R (R Z2380 u109 109) u126 126),Z3854⟩,⟨Z579,Z1730,(R u52 Z2657 52),Z3956⟩,⟨Z876,(R u71 Z2003 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4033⟩⟩,⟨⟨⟨Z161,(R Z4153 u117 117),Z161,Z161⟩,Z1277,Z2251,Z3616⟩,⟨Z451,(R u32 Z1484 32),(R u127 Z2427 127),Z3881⟩,⟨(R u70 Z673 70),Z1783,Z2716,Z3974⟩,⟨Z947,(R u57 Z2070 57),(R u127 Z3298 127),Z4053⟩⟩,⟨⟨(R u70 Z277 70),(R Z1346 u59 59),Z2267,Z3713⟩,⟨Z493,(R u32 Z1537 32),Z2486,Z3915⟩,⟨(R u71 Z721 71),Z1829,Z2809,Z3994⟩,⟨Z1019,(R Z2143 u58 58),Z3372,Z4073⟩⟩,⟨⟨(R u71 Z312 71),Z1383,Z2329,Z3763⟩,⟨Z526,(R u1 Z1653 1),Z2610,Z3933⟩,⟨(R Z790 u96 96),Z1926,(R Z2907 u116 116),(R Z4012 u126 126)⟩,⟨(R u70 Z1103 70),(R Z2195 u59 59),Z3430,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4111 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),(R (R Z2217 u105 105) u123 123),Z3439⟩,⟨(R u7 (R u6 Z317 6) 7),Z1389,Z2335,Z3801⟩,⟨Z550,Z1693,(R (R Z2645 u116 116) u123 123),Z3943⟩,⟨(R u1 Z811 1),(R u70 Z1950 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4020⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4132 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1220 57),Z2234,Z3574⟩,⟨Z424,(R Z1422 u96 96),Z2387,Z3863⟩,⟨(R Z601 u5 5),Z1751,(R u52 (R u50 Z2662 50) 52),(R Z3961 u109 109)⟩,⟨Z913,Z2028,(R u127 (R u125 Z3240 125) 127),(R Z4039 u109 109)⟩⟩,⟨⟨⟨Z190,(R Z4159 u117 117),Z190,Z190⟩,(R (R Z1317 u89 89) u122 122),Z2256,Z3651⟩,⟨Z463,Z1491,(R Z2458 u64 64),Z3902⟩,⟨Z686,Z1795,Z2753,Z3981⟩,⟨Z972,(R u57 Z2080 57),Z3320,Z4059⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1371 u89 89) u123 123),Z2273,Z3722⟩,⟨Z503,(R u127 Z1578 127),(R u57 (R u50 Z2497 50) 57),Z3920⟩,⟨Z739,(R Z1850 u116 116),Z2838,Z3999⟩,⟨(R u6 Z1063 6),(R Z2165 u105 105),Z3382,(R Z4080 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R (R Z2222 u105 105) u123 123),Z3462⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1394 32),Z2343,Z3830⟩,⟨Z556,(R u50 Z1701 50),(R u52 (R u50 Z2650 50) 52),Z3947⟩,⟨Z847,(R u7 Z1967 7),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4137 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1229 57),Z2238,Z3589⟩,⟨Z433,(R Z1451 u61 61),(R Z2407 u63 63),Z3873⟩,⟨(R u6 Z648 6),Z1769,(R u52 Z2666 52),Z3967⟩,⟨Z929,Z2045,(R u127 Z3247 127),Z4044⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4165 u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1321 u122 122),Z2260,Z3689⟩,⟨Z472,(R u32 Z1496 32),Z2466,Z3906⟩,⟨(R u7 Z697 7),Z1801,Z2761,Z3985⟩,⟨(R Z1000 u116 116),Z2118,Z3331,Z4065⟩⟩,⟨⟨(R u71 Z301 71),Z1375,Z2280,Z3737⟩,⟨Z510,(R (R u32 Z1610 32) u64 64),(R u52 (R u50 Z2545 50) 52),Z3924⟩,⟨(R u32 Z751 32),Z1860,(R u127 Z2849 127),(R Z4005 u117 117)⟩,⟨(R u6 Z1074 6),(R Z2169 u122 122),Z3388,(R (R Z4085 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4121 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1174 32),Z2226,Z3545⟩,⟨(R u1 Z373 1),Z1405,Z2366,Z3837⟩,⟨Z576,(R u50 Z1710 50),(R u52 Z2654 52),(R Z3951 u93 93)⟩,⟨(R u50 Z863 50),(R u71 Z1991 71),(R (R Z3103 u116 116) u123 123),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4143,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1235 57),Z2242,Z3613⟩,⟨Z442,Z1481,(R u127 Z2416 127),Z3877⟩,⟨(R u70 Z664 70),Z1777,Z2707,Z3971⟩,⟨Z939,Z2059,(R u127 (R Z3262 u123 123) 127),(R Z4049 u93 93)⟩⟩,⟨⟨(R u70 Z274 70),Z1343,Z2264,Z3708⟩,⟨Z481,Z1534,Z2483,Z3910⟩,⟨(R u71 Z714 71),(R u52 Z1816 52),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3991⟩,⟨Z1004,(R Z2140 u58 58),Z3341,Z4069⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1380 32),(R Z2300 u61 61),Z3759⟩,⟨Z519,(R u1 Z1644 1),(R u52 (R u50 Z2557 50) 52),(R Z3930 u117 117)⟩,⟨Z772,(R u6 Z1918 6),(R Z2883 u64 64),Z4009⟩,⟨(R u70 Z1095 70),Z2192,Z3417,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4127 u117 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1196,Z2230,Z3566⟩,⟨(R u65 Z396 65),Z1415,Z2382,Z3858⟩,⟨Z580,(R Z1742 u114 114),(R u52 (R u50 Z2658 50) 52),Z3957⟩,⟨Z882,(R u71 Z2004 71),(R (R Z3182 u61 61) u64 64),(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z164,Z4154,Z164,Z164⟩,(R Z1291 u58 58),Z2252,Z3619⟩,⟨Z453,(R u32 Z1485 32),(R Z2430 u109 109),Z3896⟩,⟨(R u70 Z674 70),Z1784,(R Z2721 u61 61),(R Z3975 u126 126)⟩,⟨Z951,(R u57 Z2072 57),Z3307,(R Z4054 u109 109)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1347 u59 59),Z2268,Z3715⟩,⟨Z495,(R u32 Z1539 32),Z2487,Z3916⟩,⟨(R u71 Z729 71),Z1830,Z2810,Z3995⟩,⟨Z1022,Z2156,Z3373,Z4074⟩⟩,⟨⟨(R u71 Z313 71),Z1385,Z2330,Z3764⟩,⟨Z527,(R u1 Z1659 1),Z2639,Z3934⟩,⟨(R Z791 u96 96),(R u70 Z1944 70),(R Z2908 u116 116),Z4015⟩,⟨(R u7 Z1113 7),(R Z2196 u59 59),Z3432,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
