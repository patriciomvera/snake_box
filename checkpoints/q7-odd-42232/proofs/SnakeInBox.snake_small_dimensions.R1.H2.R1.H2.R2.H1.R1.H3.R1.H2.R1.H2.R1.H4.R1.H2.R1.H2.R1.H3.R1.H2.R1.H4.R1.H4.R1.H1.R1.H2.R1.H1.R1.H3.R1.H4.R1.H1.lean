import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2475463 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1187847) (lf 548899) (lf 548899)) (lf 12685025453) (lf 129207314768067) (lf 17114718415)) (node (node (lf 1187977) (lf 105563317338136) (lf 1187977) (lf 1187977)) (lf 35737953558581) (lf 1794139) (lf 141304359002305)) (node (node (lf 981886983952629915) (lf 139650862661696) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311901) (lf 53332287299617) (lf 3178801)) (node (lf 55528894341157) (lf 141300197728441) (lf 1630362445917274154) (lf 3457387))) (node (node (node (lf 1351813) (lf 14630469639) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 35737953443865) (lf 1810525) (lf 9482770506746634698944)) (node (node (lf 8117414157133615939732) (lf 15033204832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472885) (lf 1859747) (lf 3277117)) (node (lf 1384489) (lf 42336097181763) (lf 62129722712165) (lf 3473785))) (node (node (node (lf 7379454313395251101828) (lf 10201735192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 16040714439) (lf 140754200363192)) (node (node (lf 10671562903) (lf 136351522422836) (lf 10671562903) (lf 10671562903)) (lf 1116998273120665752) (lf 15101305037) (lf 3227913)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 15235342503) (lf 3408201)) (node (lf 8560118009301034123400) (lf 13893165251) (lf 132507057873101) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 819217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387141674136010772) (lf 8855446076609906966672) (lf 2089087)) (node (node (lf 828750302635262088) (lf 119859250413626) (lf 828750302635262088) (lf 828750302635262088)) (lf 846779546229620890) (lf 15101321423) (lf 3424537)) (node (lf 1335331) (lf 864796144299262110) (lf 62129453998121) (lf 3408225)) (node (lf 837765199746654370) (lf 128106595131529) (lf 69826438324271) (lf 13422862408)))) (node (node (node (node (lf 1597575) (lf 10201653272) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 5167996997) (lf 62129856913457)) (node (node (lf 1204243) (lf 10201366552) (lf 1204243) (lf 1204243)) (lf 35737953558569) (lf 1558297154291458122) (lf 141304358904033)) (node (node (lf 4093878293) (lf 128656283091016) (lf 4093878293) (lf 4093878293)) (lf 95509714816837451367415836) (lf 12986944728738332016672) (lf 3424565)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 130307900334251) (lf 3342703))) (node (node (node (lf 581639) (lf 1106020) (lf 581639) (lf 581639)) (lf 16040452263) (lf 6375989323) (lf 1859763)) (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703129) (lf 68725718605901) (lf 3187075)) (node (node (lf 6375596055) (lf 138553498501216) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 59930162274341) (lf 3350935)) (node (lf 89462576903014139050622984) (lf 11953832472922519257092) (lf 68726792478821) (lf 3219847))) (node (node (node (lf 630813) (lf 12080783412) (lf 630813) (lf 630813)) (lf 8855301943827497320592) (lf 53331750412361) (lf 208915598770236)) (node (node (lf 18143619768341) (lf 12885426230) (lf 18143619768341) (lf 18143619768341)) (lf 1414164371881811994) (lf 139103322218653) (lf 3260685)) (node (node (lf 35736342732825) (lf 139654889193596) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 127558517047462) (lf 3539273)) (node (lf 58827831894059) (lf 57729796874311) (lf 139104396091597) (lf 1187973))) (node (node (node (lf 1302663) (lf 16107044881) (lf 1302663) (lf 1302663)) (lf 103915996995733) (lf 1605780) (lf 141304358887647)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026797) (lf 140202833862815) (lf 3162395)) (node (lf 12013838499) (lf 1581121) (lf 16175145129) (lf 3514795)) (node (lf 3288703019) (lf 1663051) (lf 140203907735787) (lf 819205)))) (node (node (node (node (lf 873787397950718084) (lf 12080701492) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 13758980293) (lf 111225344864161882050265136)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 122610379350219) (lf 141304224751841)) (node (node (lf 12684861595) (lf 139651399532616) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 141302345474209) (lf 3359031)) (node (lf 1368103) (lf 1450199766641705027) (lf 131407411765419) (lf 3457393))) (node (node (node (lf 1630343) (lf 16107233392) (lf 1630343) (lf 1630343)) (lf 62126769446959) (lf 7449862223) (lf 1040439)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 12839366271999406604316) (lf 3260675)) (node (node (lf 14966595743) (lf 16643981412) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 1603340847750348836) (lf 3506497)) (node (lf 89464347826477860678582280) (lf 918844288368394372) (lf 68727060930661) (lf 3441021))) (node (node (node (lf 1679505) (lf 12483436602) (lf 1679505) (lf 1679505)) (lf 12550824099) (lf 62128917192781) (lf 141304224653533)) (node (node (lf 84628054252200188107194376) (lf 819254) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399648923) (lf 1826911) (lf 3211535)) (node (lf 87046200935750735069642768) (lf 96114251527134608588390430) (lf 66528037642341) (lf 3457357)) (node (lf 129204361732267) (lf 48933166948361) (lf 1080994218401956012) (lf 11275378728))) (node (node (node (lf 1695903) (lf 16912449553) (lf 1695903) (lf 1695903)) (lf 846777897163571348) (lf 1818822) (lf 140754603065566)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 140202699612367) (lf 3211559)) (node (lf 12013887651) (lf 11806208975238511067168) (lf 136905372803273) (lf 3424613)) (node (lf 4094042157) (lf 58829979607107) (lf 16175194287) (lf 16107044869)))) (node (node (node (node (lf 303109) (lf 12885426183) (lf 303109) (lf 303109)) (lf 11879702699) (lf 14832771277) (lf 141303419363537)) (node (node (lf 12013756563) (lf 102265856147496) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 122060556427466) (lf 141304224555201)) (node (node (lf 14832378013) (lf 131956025983066) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 1153045214564843680) (lf 3391803)) (node (lf 11342766243) (lf 13624729795) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 16912539772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 13893198023) (lf 17181909224)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 16980353243) (lf 3482023)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 15638225063) (lf 3490115)) (node (lf 101716168335497) (lf 13490512067) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 918828892453732484) (lf 13422960712) (lf 918828892453732484) (lf 918828892453732484)) (lf 33538930286629) (lf 132505178595529) (lf 140754468831420)) (node (node (lf 101715631349909) (lf 16912449590) (lf 101715631349909) (lf 101715631349909)) (lf 102816351084699) (lf 69825498701855) (lf 3326223)) (node (lf 7084274890716363292816) (lf 140200686117039) (lf 66527500738601) (lf 3391835)) (node (lf 102816082649251) (lf 99135754527527676485877768) (lf 69826572574827) (lf 1089590))) (node (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 4228325431) (lf 66526963769417) (lf 140203706269886)) (node (node (lf 120409073901723) (lf 128655746220096) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 9371954918371161129118) (lf 3506473)) (node (lf 55528894275619) (lf 141300197744825) (lf 1925227) (lf 3178857)) (node (lf 11611234469) (lf 129207314784459) (lf 16040943823) (lf 16912449541))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105937) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 981897982156300482) (lf 17114718383)) (node (node (lf 1319057) (lf 109961363914776) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 52233044189259) (lf 141304358969585)) (node (node (lf 6241361947) (lf 119860189937736) (lf 6241361947) (lf 6241361947)) (lf 68723570810925) (lf 12986944728738600517712) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 131407546245347) (lf 3342701))) (node (node (node (lf 1613957) (lf 15033171975) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 5436465227) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 11275108392) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023593) (lf 53332555817037) (lf 9482770504547611443392)) (node (node (lf 2214846491) (lf 128657893703776) (lf 2214846491) (lf 2214846491)) (lf 139101174472877) (lf 15772442819) (lf 3309885)) (node (lf 26940786663461) (lf 55530236715075) (lf 68727060930667) (lf 3506553))) (node (node (node (lf 237585) (lf 11274616849) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 16040845519) (lf 140754200363192)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (lf 1531963) (lf 16980386013) (lf 3178765)) (node (node (lf 35736342749209) (lf 139654083887216) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211743) (lf 16040648871) (lf 3424585)) (node (lf 8560118009301034107016) (lf 1630403) (lf 132507057873069) (lf 1105925))) (node (node (node (lf 1302673) (lf 1187940) (lf 1302673) (lf 1302673)) (lf 11363464596172608667668) (lf 14832672917) (lf 8523735135)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 855786745484361882) (lf 17114603743) (lf 3473689)) (node (lf 2617548835) (lf 1144019871287689390) (lf 13282196226605859799080) (lf 3440993)) (node (lf 1053937981860438178) (lf 936859236700815496) (lf 13503584177088541343790) (lf 14630469637)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 5436448837) (lf 62129856716849)) (node (node (lf 1543675923) (lf 128653061865496) (lf 1543675923) (lf 1543675923)) (lf 35737953558553) (lf 1558297154291458074) (lf 141304358904001)) (node (node (lf 6241361941) (lf 131954818023496) (lf 6241361941) (lf 6241361941)) (lf 106115557187765) (lf 12986944727638820388896) (lf 3473717)) (node (lf 774711505958748292) (lf 9445602263833815416992) (lf 130307900137643) (lf 3375473))) (node (node (node (lf 1122439) (lf 15704342535) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 7449731147) (lf 1851570)) (node (node (lf 10268876947) (lf 138549740404776) (lf 10268876947) (lf 10268876947)) (lf 136902151184565) (lf 68725718605853) (lf 3195139)) (node (node (lf 6375858207) (lf 139653010145376) (lf 6375858207) (lf 6375858207)) (lf 7084401006900703232156) (lf 1603340847951945796) (lf 3408193)) (node (lf 89464347826477860678582308) (lf 13490495683) (lf 59930565189677) (lf 3375485))) (node (node (node (lf 9887797121271134814212) (lf 442385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550840499) (lf 62128917192783) (lf 208915598639164)) (node (node (lf 84626873552489231146975240) (lf 13422362678) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1414164371814563866) (lf 16980353229) (lf 3293453)) (node (lf 53328528777241) (lf 34638576148527) (lf 130857454583974) (lf 3162443)) (node (lf 58827831861283) (lf 57730333745223) (lf 139104396091565) (lf 10200743941))) (node (node (node (lf 1433735) (lf 16107315312) (lf 1433735) (lf 1433735)) (lf 103916265447573) (lf 14765555860) (lf 141304358887615)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026781) (lf 14967070927) (lf 3244315)) (node (lf 15235063971) (lf 96716463925156082222497824) (lf 16712016073) (lf 3539297)) (node (lf 3020251173) (lf 50032947060803) (lf 132507192090831) (lf 1089636)))) (node (node (node (node (lf 1089541) (lf 442375) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 14832738507) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (lf 66524279136281) (lf 122610379350171) (lf 141304224751809)) (node (node (lf 14832345243) (lf 123159932829786) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 1153045214564942032) (lf 3424567)) (node (lf 30239321546787) (lf 13356277955) (lf 129207851638955) (lf 3482023))) (node (node (node (lf 1122313) (lf 16643981319) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 14027448519) (lf 2039929)) (node (node (lf 10537345173) (lf 105565196386356) (lf 10537345173) (lf 10537345173)) (lf 106115288604825) (lf 12839492372788972978204) (lf 3350935)) (node (node (lf 10671579287) (lf 16912449636) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 13134568226422339960868) (lf 3522881)) (node (lf 89464347826477860678565896) (lf 1630279) (lf 62129722662989) (lf 3473789))) (node (node (node (lf 1417373) (lf 12885426193) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 62128917192777) (lf 141304224653501)) (node (node (lf 88520954929301) (lf 15704342582) (lf 88520954929301) (lf 88520954929301)) (lf 105015911276715) (lf 53332690034767) (lf 3244303)) (node (lf 106113677910169) (lf 96114251522628260181950494) (lf 62129454227529) (lf 3490125)) (node (lf 102815948431523) (lf 57729796874249) (lf 1135037413930401964) (lf 12080021509))) (node (node (node (lf 1695919) (lf 16912621692) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 1818774) (lf 140754603065534)) (node (node (lf 120409073885339) (lf 119859653066816) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 140202699612319) (lf 3408169)) (node (lf 15235113123) (lf 11806208974138999439392) (lf 136905372803241) (lf 3457381)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 140203907735759) (lf 16107217008)))) (node (node (node (node (lf 565253) (lf 12886007872) (lf 565253) (lf 565253)) (lf 11879702695) (lf 15906513101) (lf 141303419347177)) (node (node (lf 801725406134829203) (lf 105564391079976) (lf 801725406134829203) (lf 801725406134829203)) (lf 31339638497305) (lf 122060556427418) (lf 141303956250849)) (node (node (lf 12684861589) (lf 136354072559706) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 1153045214430625952) (lf 3440955)) (node (lf 11745435815) (lf 15235375299) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 17046683655) (lf 110512261243017) (lf 110512261243017)) (lf 91880723694654925561987088) (lf 14966972619) (lf 140754200363192)) (node (node (lf 1237015) (lf 12080414772) (lf 1237015) (lf 1237015)) (lf 864792845361676440) (lf 14832853149) (lf 3514795)) (node (node (lf 14966579351) (lf 138554169589866) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 16040927431) (lf 3178821)) (node (lf 6789194545579406164104) (lf 13893181639) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 253969) (lf 14630469649) (lf 253969) (lf 253969)) (lf 1387141674337476644) (lf 132506252353737) (lf 140754468700348)) (node (node (lf 720660063086346376) (lf 17046683702) (lf 720660063086346376) (lf 720660063086346376)) (lf 855787295844221098) (lf 69825364451359) (lf 3227925)) (node (lf 8264866511433774596240) (lf 140200686117023) (lf 57731139051561) (lf 3440987)) (node (lf 129204361715875) (lf 99135754527527676485861384) (lf 62129856929871) (lf 12482723845))) (node (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 34638307581975) (lf 53332287234073) (lf 141304359002361)) (node (node (lf 120409073868947) (lf 131954281152576) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977629) (lf 1843297) (lf 3522857)) (node (lf 29140078370853) (lf 141300197744817) (lf 61030076604459) (lf 3359083)) (node (lf 12684992683) (lf 120410416439491) (lf 16040943791) (lf 16912523388))))) (node (node (node (node (node (lf 1204359) (lf 1187975) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 1053955576194228418) (lf 1974385)) (node (node (lf 1450129) (lf 119856968712216) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 52233044189211) (lf 141304358969569)) (node (node (lf 2214830101) (lf 123158724870216) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 12986944728738600517664) (lf 3375413)) (node (lf 95119098552483) (lf 9445602264933595545776) (lf 131407546245323) (lf 3285391))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (lf 16040452267) (lf 6376005711) (lf 9445818464106941382832)) (node (node (lf 10182728842672787832836) (lf 128654135607336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 66524816023577) (lf 68725987057755) (lf 9482761497348356702400)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (lf 139101174472861) (lf 15772442787) (lf 3277119)) (node (lf 31339370061861) (lf 55530505150531) (lf 62129722712141) (lf 3539321))) (node (node (node (lf 368657) (lf 11275477032) (lf 368657) (lf 368657)) (lf 132504104607913) (lf 1712209) (lf 2072701)) (node (node (lf 711652314142883974) (lf 139650057355316) (lf 711652314142883974) (lf 711652314142883974)) (lf 34638710399003) (lf 15101304989) (lf 3195149)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 130857454813382) (lf 3457353)) (node (lf 1400875) (lf 1695943) (lf 139104127639757) (lf 1187845))) (node (node (node (lf 1433745) (lf 15704342545) (lf 1433745) (lf 1433745)) (lf 103916265447603) (lf 1802436) (lf 69826438225983)) (node (node (lf 50029859676187) (lf 12483067962) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 15101321375) (lf 3490073)) (node (lf 2885984291) (lf 1144019871287689374) (lf 16712081641) (lf 3473761)) (node (lf 1053944579064422562) (lf 1044945627757707400) (lf 13503584176538449985582) (lf 15033171973)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 1812111379) (lf 131951596797976) (lf 1812111379) (lf 1812111379)) (lf 66524816023607) (lf 12765570287955624935450) (lf 141304358772929)) (node (node (lf 6241624093) (lf 136352864600136) (lf 6241624093) (lf 6241624093)) (lf 106115557187757) (lf 141302345490653) (lf 3506485)) (node (lf 810740302977712260) (lf 4765294659) (lf 131407411962059) (lf 3408241))) (node (node (node (lf 1237127) (lf 15704580202) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 6375989319) (lf 1040505)) (node (node (lf 10537312403) (lf 139649252048936) (lf 10537312403) (lf 10537312403)) (lf 101716973658265) (lf 68725987057741) (lf 3219847)) (node (node (lf 10805829783) (lf 15704342628) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 1603340847951945764) (lf 3440961)) (node (lf 89464347790445215167578120) (lf 13758931139) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 1286289) (lf 1187894) (lf 1286289) (lf 1286289)) (lf 12148170915) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 84628054252196339615170568) (lf 14630469686) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105016045559979) (lf 16980353181) (lf 3326221)) (node (lf 53330676293661) (lf 34638576148511) (lf 130857051930790) (lf 3342667)) (node (lf 10994520702001000833058) (lf 48933703852101) (lf 1135039063399416012) (lf 10201636888))) (node (node (node (lf 1695879) (lf 16643981329) (lf 1695879) (lf 1695879)) (lf 103915996881045) (lf 14765555860) (lf 141304358756543)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311931) (lf 17114587355) (lf 3211553)) (node (lf 11476983971) (lf 11806208975238779568176) (lf 16712016041) (lf 3375461)) (node (lf 7315234859) (lf 58829979623499) (lf 17114734831) (lf 15704342533)))) (node (node (node (node (lf 73733) (lf 1105974) (lf 73733) (lf 73733)) (lf 7449468971) (lf 15906480331) (lf 13577312605488242360368)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 35737953542185) (lf 121510733373595) (lf 141304224686305)) (node (node (lf 10805813397) (lf 14630551642) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 1013431976714698912) (lf 3473719)) (node (lf 30239724216359) (lf 13624713411) (lf 1071986469458690250) (lf 3506545))) (node (node (node (lf 40134926082057) (lf 16644104312) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 14966989007) (lf 1693419987324829752)) (node (node (lf 12147957909) (lf 109963242962996) (lf 12147957909) (lf 12147957909)) (lf 136902151184553) (lf 15101305051) (lf 3416479)) (node (node (lf 12819095707) (lf 17046683748) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 16040927459) (lf 3547567)) (node (lf 101716168335525) (lf 1468216364241534982) (lf 62129722662957) (lf 3506557))) (node (node (node (lf 1679517) (lf 12886089792) (lf 1679517) (lf 1679517)) (lf 837768498751226002) (lf 101553310987325458780586000) (lf 141304224522429)) (node (node (lf 101715094462613) (lf 16107044918) (lf 101715094462613) (lf 101715094462613)) (lf 105015911276699) (lf 69825498701915) (lf 3260687)) (node (lf 123708011454623) (lf 106115691405487) (lf 62129454227497) (lf 3211601)) (node (lf 129204227498147) (lf 99135754527527676485877828) (lf 1135039063399170220) (lf 12080685108))) (node (node (node (lf 927837191354318982) (lf 17046683665) (lf 927837191354318982) (lf 927837191354318982)) (lf 846776247694688404) (lf 1622166) (lf 140754602934462)) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 17114587343) (lf 3424553)) (node (lf 1351717) (lf 106115691421881) (lf 136904835670185) (lf 3506533)) (node (lf 7315365933) (lf 12175328513094859710530) (lf 140203907735727) (lf 16643981317)))) (node (node (node (node (lf 1122437) (lf 13422362631) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 120960977551514) (lf 141303956250817)) (node (node (lf 14832345237) (lf 138553095848026) (lf 14832345237) (lf 14832345237)) (lf 106115557138605) (lf 1925347) (lf 3522875)) (node (lf 11745419427) (lf 1017924579749298371) (lf 1071985919098699946) (lf 3424633))) (node (node (node (lf 6198790635083801870468) (lf 17046757502) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494582086001678942224) (lf 16040714443) (lf 17181909176)) (node (node (lf 30238247673875) (lf 128654940913716) (lf 30238247673875) (lf 30238247673875)) (lf 1116998273120764072) (lf 139103053766861) (lf 3547567)) (node (node (lf 14966841503) (lf 139653681234026) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 16040927399) (lf 3342661)) (node (lf 8560081976655523119240) (lf 13893181639) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 385041) (lf 15033171985) (lf 385041) (lf 385041)) (lf 1387141674337476628) (lf 8265082710607389065360) (lf 1153060608667254972)) (node (node (lf 828750302635278484) (lf 105565599039546) (lf 828750302635278484) (lf 828750302635278484)) (lf 855787295844221082) (lf 15101321435) (lf 3277077)) (node (lf 8265006124671624773776) (lf 140200551866543) (lf 66528037642313) (lf 3277149)) (node (lf 129205167055019) (lf 128106595147973) (lf 62129856929839) (lf 12885991488))) (node (node (node (lf 401425) (lf 10200989720) (lf 401425) (lf 401425)) (lf 11437260579666835849238) (lf 66526963769369) (lf 141304359002353)) (node (node (lf 837756402579759250) (lf 136352327729216) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 53332690051161) (lf 3162411)) (node (lf 55528357437477) (lf 141300197744801) (lf 1630363545496281162) (lf 3391851)) (node (lf 15906218155) (lf 129206509461699) (lf 140203773485263) (lf 17046683653))))) (node (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 1053962173398221003) (lf 62129856946225)) (node (node (lf 1712273) (lf 123155503644696) (lf 1712273) (lf 1712273)) (lf 66524279136309) (lf 52232909840411) (lf 141304358969537)) (node (node (lf 4093911069) (lf 13422592072) (lf 4093911069) (lf 4093911069)) (lf 95509714830349899919622172) (lf 12986944728738600452128) (lf 3391797)) (node (lf 99517145063587) (lf 9445602264933595480224) (lf 131407546245291) (lf 3309935))) (node (node (node (lf 319495) (lf 819207) (lf 319495) (lf 319495)) (lf 12819226791) (lf 7449747535) (lf 9445818463007429755056)) (node (node (lf 10182836931262867980292) (lf 131952670539816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 66524279021593) (lf 53332555816989) (lf 3162371)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 57731139018789) (lf 3309887)) (node (lf 26940786647049) (lf 55530505183301) (lf 62129722712109) (lf 3187075))) (node (node (node (lf 630801) (lf 12080021521) (lf 630801) (lf 630801)) (lf 7084346957107568115856) (lf 53331750412365) (lf 208915598770268)) (node (node (lf 1253401) (lf 12482723894) (lf 1253401) (lf 1253401)) (lf 1414164371881812010) (lf 139103322218701) (lf 3244301)) (node (node (lf 53330676293663) (lf 139654620758136) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 130857454813350) (lf 3490121)) (node (lf 58827831877675) (lf 1646665) (lf 139104127639725) (lf 1089553))) (node (node (node (lf 1695889) (lf 15704662122) (lf 1695889) (lf 1695889)) (lf 101716973740181) (lf 1802388) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 128655343566906) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 140202833862863) (lf 3522841)) (node (lf 11476967587) (lf 1144019871287591070) (lf 16175145161) (lf 3490145)) (node (lf 1417261) (lf 1044949476249747592) (lf 16175194347) (lf 15033475168)))) (node (node (node (node (lf 1597603) (lf 12080021511) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 100344827939109294114947140) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 31339772715033) (lf 1558296054712582170) (lf 141304224751857)) (node (node (lf 10537361557) (lf 138551887888456) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 141302345490641) (lf 3522869)) (node (lf 810742502000967812) (lf 5033730115) (lf 131407411962027) (lf 3441009))) (node (node (node (lf 1368199) (lf 16107044871) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 7449731143) (lf 991287)) (node (node (lf 12147925139) (lf 12080037940) (lf 12147925139) (lf 12147925139)) (lf 136901614280873) (lf 68725987057693) (lf 3227907)) (node (node (lf 12819112095) (lf 16107044964) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 1603338648727093284) (lf 3473729)) (node (lf 89464347826474012186542088) (lf 13758963909) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 1417361) (lf 12482723857) (lf 1417361) (lf 1417361)) (lf 12148170899) (lf 62127843418185) (lf 1711436585126035516)) (node (node (lf 84628054252200188107210760) (lf 15033172022) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559963) (lf 9298167940976811278492) (lf 3162383)) (node (lf 53330676293657) (lf 69823216705591) (lf 1908841) (lf 3391821)) (node (lf 102816082665643) (lf 44535120437257) (lf 1135039063399415980) (lf 11274616837))) (node (node (node (lf 1433759) (lf 16644186232) (lf 1433759) (lf 1433759)) (lf 846777897163571364) (lf 14966907031) (lf 140203773386943)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 14967070879) (lf 3309861)) (node (lf 12013854883) (lf 11806208975238779568160) (lf 15638012073) (lf 3391845)) (node (lf 3288703013) (lf 58829979639883) (lf 16175194319) (lf 15704563818)))) (node (node (node (node (lf 172037) (lf 12482723847) (lf 172037) (lf 172037)) (lf 7449600047) (lf 14027432133) (lf 13577312604388730732592)) (node (node (lf 12013723795) (lf 11274731560) (lf 12013723795) (lf 12013723795)) (lf 35737953542169) (lf 122610245001371) (lf 141304224686273)) (node (node (lf 12684894365) (lf 128657491050586) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 1153045214564941984) (lf 3359035)) (node (lf 10846892702916925472774) (lf 15235326147) (lf 1071986469458690218) (lf 3539313))) (node (node (node (lf 79790579942186610048679940) (lf 16912449543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446957) (lf 16040730831) (lf 141303956185273)) (node (node (lf 12147990677) (lf 119858847760436) (lf 12147990677) (lf 12147990677)) (lf 136902151184537) (lf 14832853197) (lf 3449251)) (node (node (lf 14966579355) (lf 131957099724906) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 15638225095) (lf 3424579)) (node (lf 101716705222823) (lf 13490512067) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 1679533) (lf 13422362641) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 123709085573321) (lf 140754468831452)) (node (node (lf 101715094462601) (lf 16643981366) (lf 101715094462601) (lf 101715094462601)) (lf 105015911211163) (lf 53332690034719) (lf 3293455)) (node (lf 123708011454617) (lf 140200686117051) (lf 66527500738633) (lf 3359067)) (node (lf 129205167038635) (lf 99135754527523827993837576) (lf 1957999) (lf 442373))) (node (node (node (lf 1187857) (lf 17046839422) (lf 1187857) (lf 1187857)) (lf 846777897163456660) (lf 14899789974) (lf 1153061708313116862)) (node (node (lf 120407194820755) (lf 12885721152) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 17114587295) (lf 3457321)) (node (lf 55528088969251) (lf 141300197744829) (lf 1117024664621220008) (lf 3539301)) (node (lf 11879686315) (lf 129206375243971) (lf 17114718443) (lf 16644087928)))) (node (node (node (node (lf 1220741) (lf 13422878792) (lf 1220741) (lf 1220741)) (lf 16040468655) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 66524279119897) (lf 122060489179290) (lf 141303956119745)) (node (node (lf 14832607389) (lf 139652607492186) (lf 14832607389) (lf 14832607389)) (lf 106115557138589) (lf 1859779) (lf 3178813)) (node (lf 783718705347707014) (lf 1613893) (lf 1941613) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 10200743953) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783085) (lf 14966972615) (lf 16712007864)) (node (node (lf 10268893331) (lf 131953475846196) (lf 10268893331) (lf 10268893331)) (lf 1116998273120764056) (lf 139103053766813) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 136355548954736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956091) (lf 15637995687) (lf 3227975)) (node (lf 8560118005452542083208) (lf 1646791) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 647185) (lf 15033573472) (lf 647185) (lf 647185)) (lf 1387139475112755220) (lf 8855378520966094717072) (lf 139104060407996)) (node (node (lf 828746454143238280) (lf 109963645616186) (lf 828746454143238280) (lf 828746454143238280)) (lf 855787295844155546) (lf 140202833862875) (lf 3408153)) (node (lf 8265006124671490523280) (lf 140200551866527) (lf 66528037642281) (lf 3318163)) (node (lf 129205167022243) (lf 128107132035269) (lf 69826438324303) (lf 13422362629))) (node (node (node (lf 663569) (lf 102264782405656) (lf 663569) (lf 663569)) (lf 1515577) (lf 66526426767385) (lf 141304359002337)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 53332555800657) (lf 3309867)) (node (lf 55528894308389) (lf 106115557171361) (lf 1630363545496281130) (lf 3441003)) (node (lf 11879686309) (lf 129207314800843) (lf 140203773485231) (lf 17046741118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x252e143828d1165 0x23244a6c2a3112d 0x254614c88c8929f 0x16524a9c0b508d1) (w 0x1ec24aac397072a 0x256632389578d6e 0x1b424adc6d100c1 0xc03086ab0f52)) (q (w 0x257e1fd839c92bb 0x19224b0c3bf08e1 0x25962d8896385fa 0xffc4b3c4f10931) (w 0x171c2e2805892d3 0x1c463dd871092d7 0x12c35387a70d85 0x1494008496d8006))) (q (q (w 0x10042cd496f8a46 0x1a9c00149718a46 0x1ab635686c48d4f 0x1b4636886c58096) (w 0x1674104841500b1 0x94c00849738b2e 0xc6c4b5497584a2 0x12f625e805892ef)) (q (w 0x1dca4bcc51d0c55 0x3ec24d497b8d72 0xd7c27b867892fb 0x17cc33e867092ff) (w 0x260e168849a9303 0x424c2c4150cad 0x1a0c33849878a42 0x262e11580749313)))) (q (q (q (w 0x1eac3bdc7bb0ef5 0x16a44b1857d131b 0x26462d4857c931f 0x15224c9c5e70b39) (w 0x15fa4cac1990ada 0x110403a49978b42 0x11044c549998c06 0x1d2c3d3873a9317)) (q (w 0x83e10781cc9337 0x119a4c2c4131309 0x10842cd499d815e 0x267e08f84cf0826) (w 0x18e24d0c2f304b5 0x26962b289a38d36 0x1cfa4d3c3210715 0x26a6369873f8f32))) (q (q (w 0x26ae155869d0c75 0x11d23a3c6bb0e8d 0x1afc38b49ad877e 0x1c5e252864a8d7f) (w 0x1e744d7c79f0f1d 0x1ee63dd87b89363 0x18fa4d9c97b0e15 0x1a4c31e49b5855e)) (q (w 0x26e61918058936f 0x97c387c6bd0e1d 0x26f625a849a9377 0x11ca4dfc5d70a8d) (w 0x1a7c31c49c189c6 0x27163d787ac9387 0x132c32b49c78f36 0x272e2f686729393))))) (q (q (q (q (w 0x27362b682b50c75 0x6bc37bc6b90ded 0xbb432549cf8e16 0x274e300867093a3) (w 0xb724eac31705b9 0x15d44da49d78496 0x1e743cf872c93b3 0x1ba63d386e893b7)) (q (w 0x18e24eec6b70f39 0x1da437249df8ae2 0x27862e580588dcb 0x1d044f1c7af0edd) (w 0x279e155863c93cb 0x1c1a4f4c4dd08e5 0x27b639589eb8f5e 0xdba4f7c5650c71))) (q (q (w 0x1adc3b149f18e56 0x27d6113807493e7 0x15124fbc2f30e2d 0x13d44e949f9877e) (w 0x27f64f186f293f7 0x27824ffc9570e11 0x27fc32549e18b92 0x280e3cf86f49403)) (q (w 0x18e237dc6bd0df5 0x9fc31e4a058ad6 0x28263148596940f 0x1b62505c2f30591) (w 0xdc2359c0610d66 0xc2c13746d984f6 0x17b43384a0d8496 0x1b543c28724941f)))) (q (q (q (w 0x1c9611c81b28dab 0x97a508c2b10c79 0x1dce3b986b90e16 0x2622509c56b0c7d) (w 0x15043154a158bd2 0x28661d9854c942f 0x1d1250dc5ef0a89 0x12fc25e47458f26)) (q (w 0x242c2ad88a6897b 0x196419184bc943b 0xc9432d4a1f8cae 0x287650e892e9443) (w 0x288e488855b1269 0x228a512c5f10c49 0x241a513c5610aa6 0x2874513889d0aaa))) (q (q (w 0x15242f8819e943b 0x28a600783c30a8a 0x108402c84c90ba5 0x286e1e28a1a8ba7) (w 0x26e2515c9850805 0x25c06249b9864a 0x196426689e0945b 0x17244e44a2f8cb6)) (q (w 0x1a5e34b8a2f1372 0xcb619780530659 0x199a197c7a70e95 0x26cc296474b867e) (w 0xfc41f6896c9393 0x122c24480e701d6 0x1dc2518c1c70396 0x28ce295895992b2)))))) (q (q (q (q (q (w 0x191a51ac2fd0c95 0x1aa43534a378b52 0x1aa631688768d4f 0x12a51cc62f1099) (w 0x15bc2a246c38d86 0x28f6173836e9477 0xdc251fc0a304b9 0xdca520c1470686)) (q (w 0x1820f9c1f303de 0x53c1b946d18da2 0x1aae3d486aa9487 0x1ea62d085510a55) (w 0x19224d7c9af0dc1 0xe7c2354a458b52 0x29262958a478942 0x2132525c3a70a55))) (q (q (w 0x293e43b8a4d8c62 0x1832528c4530c2d 0x15b44224a5388a6 0x255e4ab877094ab) (w 0x195a35ec6bd0e65 0x19f432c47338cfa 0x2966202849e94af 0x21ca52dc2e50cbd)) (q (w 0x8e43074a5d8cae 0x12441cd840294bf 0x19c02885990b2e 0x29860b9862a8737) (w 0xe6c16681e102e2 0x19cc33886590cae 0x6c20b8c065009e 0x27cc3ce439b8472)))) (q (q (q (w 0x1f2428f89868f3b 0x1aec3ca4987900a 0xb4c0f046bb94a2 0x19402786730b3a) (w 0x14742ca49f38c52 0x1c4e3cf871294c7 0x29961df856b07cd 0x182533c0870102)) (q (w 0x159431249a99352 0x21c042868f14d3 0x29b62c782e294d7 0xec2537c17f0a59) (w 0x9ac3158469072e 0x99602887c904ca 0x27ba135c39f08d1 0x138c27684cf0cfa))) (q (q (w 0x21ba538c04d00a2 0x29c65388a739472 0x19ca53ac0af04e9 0x5c44334a778bae) (w 0xcdc53b860e94f3 0x1aee35d876694ef 0x1ae42cf879114a1 0x142c13287650cb2)) (q (w 0x31c0a7847b0576 0x9961b4885908a6 0x167c2d085d714f1 0x29e633d86170c2a) (w 0xf4432c859f0a65 0x5fc12d81b305ca 0x9944208a111092 0x18e42a7863d04fe))))) (q (q (q (q (w 0x8e443188590342 0x1dbc37a87650a06 0x1ad435b86b90e0e 0x29e43c6878f0f22) (w 0x19ec31c854f0472 0x99642c845310c6 0x27ca1e8c09d04d5 0xec41ca8979001e)) (q (w 0xe1c23485d10cde 0x97c172809d0cb2 0x14402787c904b6 0x2e21c3c0850106) (w 0xecc2348475011e 0x1d041ed83d9073e 0xd41c387070d6a 0x2124420817f08f6))) (q (q (w 0x99442a89e7056e 0x299c42c886308a6 0x217c268804d0f92 0x18f413f886b09c6) (w 0x99633d86390a9e 0x140a1c3c0e30915 0x18e2337c45308f2 0x21bc33d826514aa)) (q (w 0x133c538884d0c5e 0x14402684e309da 0x27143b042658942 0x9961328a4e8d73) (w 0x210437ac0b501c1 0x9fc14382931092 0x96a3b7c0830102 0x3124f9c7b70e1e)))) (q (q (q (w 0x18c40280d5011e 0x1ad43d6864694e3 0x219c2f4862294f3 0x29f6179864a94f7) (w 0x20c04082b10de9 0x2a060bf884494ff 0x1012541c62f10dd 0x3ec24f82e30b22)) (q (w 0x19e43158987001a 0x1440268591899e 0x2a1632a826500ce 0x17dc43387a910c5) (w 0x261c0578469073e 0x1dc4435886f0c56 0x128432587b10d6e 0x1a24132867910e6))) (q (q (w 0x19541728a850d0a 0xcd43468590950b 0x144027804d150a 0x164632a826500ce) (w 0x213419a86871505 0x13432a85910496 0xb6424f4591809e 0x18aa542c40112e2)) (q (w 0x2a2607d8a87930e 0x14b24c6c98d0afd 0x1c2412e4a8b8b42 0x18ac5428974951b) (w 0x20143e4858f0b0e 0x25d42ea8a848b1f 0x13c3e4858f05b6 0x163e132880500a2))))))) (q (q (q (q (q (q (w 0xeac295855310b1 0x2744318469073e 0x1adc384877104ba 0xa0417e864f0f62) (w 0x25d4125884d1092 0x128440287c90c56 0xb72542c8670b46 0x163c54286291512)) (q (w 0x21ac33c8855099e 0x1a0c343868510e6 0x1342c88a730cf6 0x29622c7c26500a2) (w 0x261c2c8c00d01f6 0x2a16132806700a2 0x1ad4145814f13e1 0x193c53f87ad1082))) (q (q (w 0x164c17082e5066a 0x3ec431849f0b62 0x21ac3528a8512de 0x1284402804f0f92) (w 0x217c439885504ca 0x2a0a35ac629009a 0xcdc13286b51312 0x163c42683570cd6)) (q (w 0x97404e84688cd7 0x192c3d886b70e12 0x127c17e8281072a 0x25d412582d51092) (w 0x20143e4866b0c56 0xd5c42a82650942 0x163e439858f109a 0x2a0a335c5a30c8d)))) (q (q (q (w 0x21342c786b58d0a 0x163c35a84ce8b1f 0x163e4268051009a 0x213235ac7690ecd) (w 0x1e7431a46b78ede 0x283a3b3c14f0a0a 0x21dc132876f8cfa 0x1b4c030479d8c5a)) (q (w 0x20c15589a68da7 0x1e4c3c847ad810a 0x269e23f863492df 0x151a4e3c9c70c69) (w 0x1a1452749f18332 0x146451c886f141f 0x20c0268051099e 0x219a542c265010e))) (q (q (w 0x167c2d486210bce 0x293a544c087010a 0x2112547ca850cf6 0x53c11c88410572) (w 0x2a4613f836f06da 0x1834549c96f0e5d 0xb941ba88551522 0x174422985a10cb2)) (q (w 0x15ac2fb885910ce 0xcdc431804f00a2 0x18e443585d70a9e 0x17b433886750c7a) (w 0x2a3c52688770ce2 0x2a14261885f04ca 0xdd612a862a809f 0x13c437879d1509))))) (q (q (q (q (w 0x6ec540825e8f3b 0x9340b48a711092 0x1ebc315870702de 0x23c3cd89870022) (w 0x11e42348635013a 0x25841e188590762 0x14435b847108e6 0x21404087c9100a)) (q (w 0x21bc3ce886b0aa2 0x218c261885f009e 0x19c2027ca8504ca 0x31423b41698bee) (w 0x3f235bc00d0786 0x164c17140998132 0x3404a8a588e0f 0x1d0e3cf87428f3b))) (q (q (w 0x2a3252cc3d90f62 0xd82540c7b10f3e 0x19e433886870b1e 0x18ac3ce849f0b1a) (w 0x28b404a8a4d10ee 0x19c0288a7f018a 0x11cc0328063100a 0x13c51c886f04ca)) (q (w 0x18ac28e879c8b1b 0x19c02880c508e6 0x163e2398063100a 0x2a1a3cec69d13dd) (w 0x994239858f017e 0xf0c4ba458f809e 0x99423887c9100a 0x2016343863c8f93)))) (q (q (q (w 0x17dc34383610cf1 0x1014526887702d2 0x3f412a849f001e 0x16342c780970f92) (w 0x134033805108e6 0x13c132806500c6 0x1b82027ca3910de 0x14ec31c458d8f3e)) (q (w 0x19ec132867108e2 0x13c51c886f149e 0x163e3cf8770809f 0x154c32389570a59) (w 0x183453c878c8dc3 0x1f2611c86168ee3 0x1a924bac67b0ce1 0x293e33c867106ae))) (q (q (w 0x11aa53cc5ed10d5 0x2782542c01f0046 0x1012543c01f0236 0x26cc12d4a8d872a) (w 0x1b3a547c17f0a56 0x27f40d746cf8f4e 0x3400783749523 0x2a5609c847686eb)) (q (w 0x11a2535c5ed14d5 0x19ca54bc01f0046 0x27d254cc5f506ba 0x106c22e49f5805e) (w 0x239c17688f89537 0x2a7e3418638953b 0x2a8602a80570655 0x2a8e26384c900b1)))))) (q (q (q (q (q (w 0x2a9626684cb00b1 0xd8e1b2806f06c5 0xd9609c813d08e5 0x824088898500b1) (w 0x12e432d849b0932 0x15402985d0954f 0x2aae2aa8a5e9553 0x173a0d1c1a30a59)) (q (w 0x25ca2e6c5cd00ae 0x173e17182db0222 0x1924556c9c50f19 0x2ac62d88aaf8c1e) (w 0x19e2559c5b10c91 0xedc2384ab589da 0x2ae61db8474956f 0x19e255dc1df05b5))) (q (q (w 0x7e416d4abd8bae 0x2b062528646957f 0x2b0e0b7816d05b5 0xb6a562c09d04b9) (w 0x282416d4ac783ba 0x12c35687029413 0x19aa564c23b0d5b 0x1aac0014acb894a)) (q (w 0x1b5636a80608d57 0x1e463c887930ec9 0x1b2a566c5a30c91 0x972365c04b0ebe) (w 0xc1412e410b8216 0xc143254acf8146 0x5042854ad1895e 0x138c33a4ad38706)))) (q (q (q (w 0x2b5e0fe81e295ab 0xb6a367c6cf00c1 0x170c02c4ad983ae 0x4dc16e45c18b82) (w 0x1df63d7877c95b7 0x1272384c79f0e11 0x1e4c3c0458b8b16 0x2b761c985488f03)) (q (w 0x165256fc51d0a99 0x2b861ff851d0bf2 0x10de30f84370c4d 0xdba313c0570669) (w 0x922571c14f052e 0x10445464ae583ee 0x636010818c951b 0x63a0c5c0210315))) (q (q (w 0x8c1d840218042 0x576041815c8047 0x67a0c7c0850491 0xb4062419f805e) (w 0x926018898a818b 0x83a0adc08302b5 0xac01f41e983d2 0x57e041815e807f)) (q (w 0x56201ec02b0079 0x21412341598106 0x7e00f80b8841f 0x118205cc08708bd) (w 0x21c22e4247810e 0xae01580408763 0x2a6a020c02d1459 0x1a4c3d6445d810e))))) (q (q (q (q (w 0x11860428ae488bf 0xda3d6c2ab1419 0x5401c4037802a 0xe62908994802b) (w 0xea222ac07f08a9 0xa41da43a98036 0x65e0138196876b 0x8ea0c1c0190305)) (q (w 0x5c053423b80fa 0x5e00b80a4814f 0x8f2052c07b02a1 0x14744c9415180fa) (w 0x262e0188998847b 0x5c24c9c24b13a9 0x2435b41718cf6 0x26560048a288d6f))) (q (q (w 0xa370c5b10dc1 0x1ac400146af8d5e 0x1ac6364804a8007 0x12a363c6c70095) (w 0x1b5c030404b8d9a 0x1b2639c839080c3 0x103a1c8c7370721 0x1d3c20746cd8ea6)) (q (w 0x1e4c3a8840e8daf 0x1b263b486c8881f 0x1b9a366c7690d99 0x1cd438e46e78e6a) (w 0x1cd63dd87568e3b 0x1d6238cc7af0e31 0x1ebc36b47378f5e 0xe463cf83908daf)))) (q (q (q (w 0x1b0237ec7a70df9 0x1e6436d46c18f32 0x1abe3cc86ae8db7 0x1ac2001c7850005) (w 0x1d7c03046b18f0a 0x12e394804a80c3 0x42016c02d0021 0x1f0c008406d80da)) (q (w 0xbe01780108e53 0x42018c0310021 0x1ac008406980d2 0x1ce6401801080d7) (w 0x423a7c80d0021 0x202400847519052 0x1d5e40880108ea7 0x423acc81f0021))) (q (q (w 0x20f4008475f905a 0x1e1641a80108ed3 0x423c9c8250021 0x205400847999072) (w 0x1e9e40d80108f3f 0x1d2008c8310021 0x1c03a4005800a 0x260048074800f)) (q (w 0x5201bc025006d 0x1e401b4015804a 0x5603c8014806f 0xf201fc01d007d) (w 0x74015403d803a 0xae10c8460803b 0x1ce2009c0130e51 0x1f443a740758f8e)))))))) (q (q (q (q (q (q (q (w 0x1ca63f5875088c3 0x1d5a39cc7cd0ea5 0x1f843ac474f8faa 0x1d4e3f7875e8ea3) (w 0x1e123abc7ff0ed1 0x1f9c3c947598fee 0x1da63fd87988ebf 0x1e9a3c2c7d90f3d)) (q (w 0x1fcc00847938fba 0x1e6628f89948023 0x1e4628387910c2d 0x23823cfc17d0a59) (w 0xa841b947a7894a 0x7f42ce47af829e 0xa241b647bb8b2a 0x5fc12d47c38672))) (q (q (w 0x62a3e6c2950f8f 0x1f461398271040a 0x1eec02c47d5815e 0x26823ecc4910976) (w 0x1eec2ea47dd82fe 0xbc2a647e18b2a 0x27fc32447e78062 0xbcc2d887dd0fd7)) (q (w 0x2c12787d48fdf 0xe541d687e08fab 0x99425b87d88fe7 0x1fde127862a8fb3) (w 0x1fee234811d08c9 0x1ffe46887dd115d 0x200e2d185b11259 0x2026150828910f9)))) (q (q (q (w 0x202444b828b10f1 0x76040801c9013 0x9c413b824d0315 0x15542af89308103) (w 0x204628f8544901b 0x249c447847b1219 0x241423e8882902b 0x11e423f88869037)) (q (w 0x18aa40ac8151036 0x934315481b8a46 0xf62412c525103f 0x24ba414c453006a) (w 0x200e40189370b52 0x231a416c52b0e51 0x14ac49a48318c62 0x20e609b80fc906b))) (q (q (w 0x20f649e85a91269 0xd3c4644835906a 0x129448b4995867e 0x53c28349999246) (w 0x28a6318887c93ab 0x28b6018802d08e9 0x2a6e21f843b0739 0x247a572c19d0a99)) (q (w 0x2342573c92b094a 0x21e2574c8d30b52 0x21f2575c2930522 0xa9e5758897054e) (w 0x2bae228844b0da1 0xdb2576c1df0b9d 0xf9a577c33905da 0x22578c435087e))))) (q (q (q (q (w 0x246a579c4f509ee 0x11d257ac927094a 0x166257bc4690726 0xb9c3e64af983a2) (w 0x2254143889695f7 0xa4414e88ae95fb 0xa744594afd95fa 0xa6444a4aff9136)) (q (w 0x25aa57fcaff0546 0xc9632b865b064a 0x1962580c2b70c79 0x1334265896b1372) (w 0x1ec2844b03864a 0x114c1ec4b0580fe 0x1b6e36d86c6960f 0x18ea584c0eb12d9))) (q (q (w 0xc36e4b0b8aca 0x8e45284003802e 0x190e15b8642961b 0x2c3e11c829506d9) (w 0x1c6c3ad8a31058d 0x24dc22989088e37 0xbbc0bd825a9463 0xbbe11c836c82f7)) (q (w 0x972226c44d0a05 0xf4412f4b1185ce 0x2c4e4f189eb0a5e 0x2c5622985d90c19) (w 0x140a58bc38d0769 0x151258cc45308f6 0x12e42334b1b8bce 0x12740488838963b)))) (q (q (q (w 0x2c7408d8059130a 0x195c1048a85154e 0x2a324c2c4b90cb6 0x25ac32c4a858876) (w 0x2c7e0bf8532954f 0xba590c03507b5 0xdba591c009000a 0x165a592c2e7028e)) (q (w 0x972593c52503aa 0x12fc5104b2993da 0x24bc2ec892c897f 0x1e403e81b29443) (w 0x240419c88da9657 0x12fc4b58a1e965b 0x287e0b681e0897f 0x2cbe49285d91245))) (q (q (w 0x22fa598c56713f1 0x1132599c8bd0bb2 0x1ad4282444d895a 0x1b6c00b4b358f6a) (w 0x2cde0038758802f 0x12c625886b10eb9 0x1d3a59cc11901c1 0x21240028009000e)) (q (w 0xbb40a7836e9677 0x19240f682c6967b 0x7142cb41ed85ea 0x28fe1788a3e967f) (w 0x42a5a0c3b307b1 0x5fc430410b85e2 0x94583881c9687 0x2c5c1ed4b078052)))))) (q (q (q (q (q (w 0x7a58bc03507b2 0x209a5a2c10f0122 0x9401381af02fe 0x2d2609b849c968f) (w 0x12725a5c5511145 0x39c2454b4d968a 0x2d46292862a969f 0xcfc5a9c2e715c5)) (q (w 0x2d3e2538b4e96ab 0x126a5a4cb490931 0x8a5abc467168a 0x2c3a5acc39307ba) (w 0x2d6e19f8b0f85ce 0x24ba5aec56b13f1 0x1fc5754b5f82fe 0x8d42db860e95d7))) (q (q (w 0x2d8e4ff8a7c96c3 0x1b1a5b2c6bd0ed5 0x1ae42834b678d82 0x1e7e3cf86c496d3) (w 0x2dae1ca84110045 0x2db6150814f06e1 0x192252dc4a114b5 0x185a17ac2f50b6e)) (q (w 0xbdc32545b7846a 0x11ec58b42f7895e 0x2dbe2b2863e962f 0x14625b8c2e705dd) (w 0x2a8a5b9c083010e 0x2dd61928aa70646 0x146a5bbc4c308cd 0x2dcc041808704ca)))) (q (q (q (w 0x2dce2c7852c84cb 0x18525bccb431655 0x18325bdc07f00fa 0x13245ba4b7d92de) (w 0x5fc5454b75864a 0x119a5bfc5551517 0xe4c0114b81896a 0x11a42608b589707)) (q (w 0x8241954b8588ce 0x18e41ef80b8970f 0x146c28b8435082e 0xf7e34884c308da) (w 0x1eda5c4c23106d9 0x1cd4244471d8e3a 0x16c44984b8b8f56 0x2e3e2d88616971b))) (q (q (w 0x7a5c8c69f1601 0xf6c42b4b93811e 0x151a5cac07f00f2 0x240164b978bce) (w 0x27c12e4b99800e 0x10b4095895a9737 0x147c2908752885b 0x2e7e09980c4973b)) (q (w 0x2c025d0c68d15a9 0x180433c4ba38d0e 0x1b142164ba589ea 0x16ec32440298052) (w 0x147458d43038606 0xea620483a8885b 0xf7e08b811b07bd 0xdfc098c13102b1))))) (q (q (q (q (w 0x16420d85130a36 0x195c32d820907be 0x5241b941598986 0x1e7c3aa41498602) (w 0x278c3c6430188aa 0x14ac22acaab07bf 0xc23aac5550bb2 0x1e7e315809304a2)) (q (w 0x2b5a58dc17f16e5 0x275e4eb82e10446 0x2b5e16e81fb05c5 0xc6418d841f00b1) (w 0x261425c865b0cae 0x16420f8656974f 0x2ea618c831b154a 0x2eae193832900b1))) (q (q (w 0x2eb615880b504e1 0xdba5d7c1810a59 0x10ec24e4bb196ca 0x2ed62ba863e9767) (w 0xbf428586b90c9d 0x37c096815c976f 0x8e43e14bb981c2 0x2ef63d886489777)) (q (w 0x18f23f5c7eb04b9 0x3040ae4bbf8572 0x2f0e34f89e69783 0x2f1609e813705bd) (w 0x2f1e2f984f50ce1 0x2cc25e4c14b0a15 0x7742cb4bcb8bce 0x137e26f8674979b)))) (q (q (q (w 0xdb25e7c67f0ce1 0x2c92083c371020e 0xc2c16d4b25867a 0x2f4e279849897a3) (w 0x1c825eac38f07e5 0x23407647218d62 0x3b62ef86ce811b 0x19025ebc19f0a99)) (q (w 0x1b825ecc69d0ae2 0x15b431f4bdb82fe 0xa0419c8a3c97bb 0x7741ae82e2947b) (w 0x2f86115836697bf 0x2f8e39589c51469 0x151a01bcb67006d 0x17a43524b678ad2))) (q (q (w 0x8e4229861497cb 0x2fa618b827497cf 0x19245f5c9c50e55 0x2aba5f7c36d17db) (w 0x63a5f8c23905fa 0x110c2ca4bf3843a 0x1a1431e4bf58932 0x1b5636a835297ef)) (q (w 0x18d25fcc4ef08e5 0x155458d4bfb8aa2 0x16ec17f864897fb 0x2ffe33e86728b77) (w 0x2f32600c5f70ce5 0x26825e6c51d0bf6 0x15cc4d14b6396c6 0x19062b986409807))))))) (q (q (q (q (q (q (w 0x25b2602c17f04bd 0x2dd24b6c17d02ee 0xbf432746998d32 0x2dd633f86568c9f) (w 0x62a34cca970d31 0x301e1388275055e 0x302628e85f70a99 0x196a605c11301fd)) (q (w 0x195a606c3210232 0x8b40de46958d2a 0x28b654b8a2c981f 0x2a5c016803108ed) (w 0x304e20f80229823 0x305608f811305bd 0x25aa4bbca9712ed 0x2a5c4b9496b952e))) (q (q (w 0x16654b805892e7 0x26e225eca970979 0x2a5c34b49b9952e 0x278654b89e08d2f) (w 0x28ba2e9ca970ba5 0x2a5c2e04a2f952e 0x173e54b85ce8b83 0x2a92551ca971545)) (q (w 0x2a5c3f34aa5952e 0xc654b80308fcf 0x1b2017ca97005d 0x2a5c016406d952e) (w 0x1a654b8068805b 0x1aa3ecca970fb1 0x2a5c576406b952e 0xc9654b832495db)))) (q (q (q (w 0x12fa591ca971645 0x2a5c0ac44bf952e 0x1e7e54b879e82b3 0x2a9a581ca971605) (w 0x2a5c5cc4aa7952e 0x2eae54b8baa9733 0x2e9a5d4ca971751 0x8dc3684a97952e)) (q (w 0x2ece5d9849a974f 0x16f602587830b79 0x1e0e00d80190a65 0x305e126824f1459) (w 0x25844d6813b0189 0x1400487849833 0x273260dc84d000e 0xbd45644c1d8d0e))) (q (q (w 0x19ca17ac2f7095a 0x30863018c1f86b2 0xd6c33a4c238d02 0x306c613c4f7184b) (w 0x30a634089fb1846 0x151a615c5b91495 0x163c2974c2d8336 0x25ac194865a985f)) (q (w 0x195c18d89e08653 0x14840174c318cb6 0x2cc42a58811017e 0x162017c3bf135a) (w 0x100a619c421023e 0x167433c841509da 0x30d60398221044e 0x30de15782b10079))))) (q (q (q (q (w 0x1e1261cc56d1369 0x1e2261dc25104a6 0xc5402c46b38d66 0x92c13783138626) (w 0x1e262d0857c862b 0x30f618b824b05b5 0x156c0bf89c915f5 0x30fe122861e9393)) (q (w 0x119a620c3990b29 0xbf43f54c43816a 0x311e1cb8c12988b 0x29ea624c3970045) (w 0x21c042859f0b52 0x312e4e2866a94f7 0x11ca626c0fb0939 0x2fac1b74c4f89f2))) (q (q (w 0x314e057846a98a3 0x972519c5b11465 0x16c44354c5585fa 0x31662d4852c98af) (w 0x2b8a62dc0fb05c1 0x13c2324c5d866e 0x261c04789ac98bf 0x119c0288c5f1892)) (q (w 0x19fc32d4987809e 0x31860a2850498bf 0x29de11c8a7706d9 0x1832631c4010931) (w 0xdb2212c4250862 0xbb4324443185fe 0xd4150872498cb 0x17b453447258ac2)))) (q (q (q (w 0x1452534c087010a 0x21c041804f09c6 0x14561188ba6810f 0x992043c0870d51) (w 0x21c4374265941e 0x299c437408784ca 0x11d45388bdc84cb 0x119423380230726)) (q (w 0x195a354c04f00a2 0x15945444a0f8b7e 0x119a533c5b110d6 0x14a45284a71803e) (w 0x1d0c4b781b31642 0x14243b187651406 0xa840a7823908a6 0x7a544c55b006a))) (q (q (w 0x279c0118ba7801a 0x14423384651602 0x1dca026c04f009a 0x18bc13240518506) (w 0x211460e886e84cb 0xa2c147829310aa 0x319e23e8bfa8ee7 0x196a132c2651099)) (q (w 0x96c43982e50d02 0x5fc52688770fba 0x31ae04e846698d3 0x2c84636c39f08c9) (w 0x114c23d874318df 0x21ba638c08710be 0x31c463388450d52 0x1684306878f13ba)))))) (q (q (q (q (q (w 0x17dc435886708a6 0x21c42f85d70bda 0x1dcc1328859009e 0x31c65268877109a) (w 0x319c01a8a5510dd 0x11ec3a189dd07b2 0xecc2a3884d0ee6 0x293443b8c710a9a)) (q (w 0x21642298191130e 0x2956043885f04ca 0x219c2d081a30c2d 0xd41ec874113c6) (w 0x217c435845308f6 0x1a1c02641a3810e 0x216422987c910aa 0x15b4422808710be))) (q (q (w 0x21dc0c889870a8e 0x5c4439404d949a 0x293443b859f14ce 0x15b442281a3009a) (w 0x31c42a683b30a8e 0x99442c8191130e 0x1364358a550f1e 0x14b20b8c6b30bc9)) (q (w 0x134541416382c6 0x1594541404d909a 0x261c6388547009a 0x151a026c84d0322) (w 0x1342a7855314f2 0x261c0c8826510b2 0x29a2026ca4d10ee 0x21bc43581a38d06)))) (q (q (q (w 0x293443b85570aa6 0x1ace12589788bcb 0x293443b81a314e5 0x5fc4e78c688347) (w 0x307459d8845006a 0x194031806708be 0x1dcc2f2804d009e 0x21dc51c886f109a)) (q (w 0xe8c4b6445f949a 0x12b417a852d0a56 0x191c17b8213017a 0x1ec4528860d04fa) (w 0x1c244bd896f0e22 0x1dc3e2870b0e0a 0x21c42f84531002 0x293460e8876817b))) (q (q (w 0x31a44f3884885eb 0x214422f8873017a 0x134027833706ae 0xda40d1886b0bca) (w 0x21dc42687730d0e 0x21bc17a8845149a 0x2a4454540bd9472 0x219c1558b3b02fe)) (q (w 0x18c0338c010712 0x1a1c042808300ca 0xbd44228a4d10ee 0x299c22f88728107) (w 0x20c1ab80bd10a2 0x1dcc17a8845006a 0x1345268877109a 0x21bc0d1886b0bca))))) (q (q (q (q (w 0x85c01440839472 0x185408483a703ea 0xf643d78b6d0c2e 0x1cbc3c780d11642) (w 0x1bdc50186e50e8e 0x8e454481b10df2 0x1dc3e282a1006a 0x217c0a7845308f6)) (q (w 0x1aa44224077810e 0x21bc041885500ee 0x17940d1886b1472 0x2162026c04d078e) (w 0x1192026c04d04ca 0x16c432340778756 0x2161ab86728107 0xdbc1b9821102a1))) (q (q (w 0x16c453d886a810f 0x14aa05eca4d10ee 0x26c45fd410998da 0xbf458d8bbc8347) (w 0x85e05a827483eb 0x134420804f1885 0xbd60ef859684cb 0x119a17bc0b508d5)) (q (w 0x1c84184445f8942 0x179618b865e8613 0x21aa0b3c1670315 0x19ec341887312ca) (w 0x1aa61418a8e8c2b 0x21ca388cbeb1775 0x21dc33d868318ae 0x2972390ca73149a)))) (q (q (q (w 0x13c2cf8721017a 0x1c864b787c8817b 0x29cc0268bbf1081 0x1f1631e8a728ee7) (w 0x2154396878f14ed 0x1f1413f82b716e6 0x1dcc422817f0aaa 0xb9405e804d1082)) (q (w 0x293443b804f0cb6 0x21ac1328b3b14e6 0x29ac033806500c6 0x1dce5398a4d10ee) (w 0x215413f809d1889 0x2104580863d08ce 0x2f4539804f009a 0x99459d877310e6))) (q (q (w 0x13e033806500c6 0x2152132cbfd1089 0x21dc02786870c2a 0x29cc53f8b3b149a) (w 0x194031804d1082 0xae45ee461580ce 0x29cc02688410ee7 0x2cec30a87b104ca)) (q (w 0x13c341886b14fe 0x1344208a73017a 0x18c0338a4d10ee 0x1a74321404d80ca) (w 0x18e0c889be809f 0x11ca032c16f033d 0x1922033c467011e 0xbf44f940bd85e6))))))))) (q (q (q (q (q (q (q (q (w 0x18561768bba84cb 0x2c523e2c2f30fd5 0x2c00f48018ac2 0x21164d886349083) (w 0x212626a84a50a05 0xbf4426c28104b5 0xc46188865a90a3 0x2c8a026c04d10c5)) (q (w 0x1344fa4855800e 0x2400387e690b3 0x1e4a42fc04d000a 0x13400380050012) (w 0x219e28e8b9c90c7 0x287a435c095173d 0xe3c1d4486f8442 0x21ce2908ae48753))) (q (q (w 0x1fca3b3c2a50ecd 0x1fc18047f3872e 0x13408780588603 0x25b62d58bae90ef) (w 0x1d523b3c47d0ecd 0x13442a47558b42 0x9224c3c22910ab 0x17fc33949b18272)) (q (w 0x13d42fe8670937f 0x2bec4f68b70939f 0xcd608d833493e7 0x2e624fac1d905b5) (w 0x23da50fc04d000a 0x28e62d888bb146a 0x293614583391679 0x22cc457887b1162)))) (q (q (q (w 0x19d44d8867094ab 0x25407e49b1809a 0x23a42d888e494bb 0x126408980fc94cf) (w 0x4e41b04a69893e 0xa0414a889694d7 0x1ffe3ff889694e7 0x29de472817f1131)) (q (w 0x262253cc4130809 0x154c51949898bda 0x29fe31888ae94f7 0x1a2541c6311189) (w 0xecc6044a8b8186 0x1224093808c951f 0xa4c457408d891e 0x2ac05f80dc824f))) (q (q (w 0xeee1dd8470891f 0x22f2548c0f305c1 0x4cc52e4ae58b46 0x2c56301867894bb) (w 0x100a591c56d0a8d 0x190259dc4390732 0x195a320c2b50d3a 0x782194c04d0652)) (q (w 0x16542cc85250446 0x2dc625b849c83c3 0x13426084c500b1 0x8a6114819e9733) (w 0x2e7631485491022 0x31256dc13d15b5 0x44c52e4b9f811e 0x1344b58596975f))))) (q (q (q (q (w 0x2c4154808097fb 0xaa65f58c648103 0x3116104820704ed 0x277a189c04d0625) (w 0x106405c4c578d36 0x11aa28cc5170a32 0x1d62634c41f0842 0x13dc27a800715e6)) (q (w 0x13d40024c6d809a 0x31b60268c6d09ee 0x2cde0268009166d 0x2eac32c820704e9) (w 0xa5c5cd4c71809a 0x46608c84669737 0x12dc02c4c73816a 0x166263ac04d0976))) (q (q (w 0xc42a54c778b7e 0x21540028009000e 0x4d46054c79809a 0x25da605c2e105b6) (w 0x1344b54977809a 0x25ce026897292d7 0x92202cc04d00b1 0x13401f4249809a)) (q (w 0xf6026803c807f 0x12f24c5c04d1315 0x1344dc44bd809a 0x1a5e02686969373) (w 0x174a4f0c04d13c1 0x13451745d3809a 0x2a1e0268a86945f 0x173a2e0c04d0b81)))) (q (q (q (w 0x13455145cf809a 0x2a960268aa49547 0x22579c04d15e5 0x1340024009809a) (w 0x1e0268006800b 0xc92576c04d15d9 0x13425f4325809a 0x26160268984897f)) (q (w 0x2c0a0acc04d02b1 0x1345534b03809a 0x2eae0268baa954f 0x2a5a5d4c04d1751) (w 0x13434c4a97809a 0x30c60268c308d33 0x30da18ac04d0629 0x1346194c37809a))) (q (q (w 0x30ce0e982da809b 0x31ee52285a91319 0x2a92618c67d1861 0x30c45178c7d8632) (w 0xfb43684c7f8cfa 0xc6c18c80589903 0xc3c18680588637 0xb8409a80fe9907)) (q (w 0x321e3018672990b 0x1a5bac4c316e9 0x17245d541db83b6 0x322611c8b6c8b93) (w 0x2c0a645c9c50e2d 0x26cc3ee4c8d8d26 0x132c5d54c8f96fe 0x2a7a648c6590cae)))))) (q (q (q (q (q (w 0x17246484c938ae2 0x4c428945c9945e 0xa4c46441318a36 0xa3443e4293854a) (w 0x2b52152c2931102 0x130c62f4c958cfe 0x2b6618c8ad898bf 0x96a64bc69d13bd)) (q (w 0x16264cc36d13da 0x126c24c80f307f2 0x46c20f80589937 0x19ca64ec46708ca) (w 0x17840764c9f86b6 0x276e4ed863481db 0x18aa650caf308ed 0xf046504ca38a3e))) (q (q (w 0x18043018a1e994b 0x2e665cc8466994f 0xb2654c56f0a95 0x63a655c5210a3e) (w 0x6fe0e081bf03fe 0xbb459e8c8b0e55 0x157c4ed8c8883ff 0x13d442a49db88fa)) (q (w 0x217c29b84769917 0x140184cad98f2 0x11dc657c3c3078a 0x1874101820e9963) (w 0x17c450f420f8c4a 0x17e450f4cb38bde 0x87431145f98bf6 0x146c27080b8996b)))) (q (q (q (w 0x32e61e1854c996f 0xdba363c73f0d8d 0xf0c018473f85fa 0x32f62d187c49977) (w 0x225b3c5ed16cd 0x14843154ca5994a 0x3306135852a997f 0x7a661c4a108c9)) (q (w 0x21a662c4690ff6 0x331e0a782fd12ca 0xb225ffc5f517fd 0xbcc05e8cc98e3a) (w 0x250441489289997 0x2c3a414c8ab1122 0x168422a4ccd97d6 0x194c090445596fe))) (q (q (w 0x30423941218166 0x17b42a28caf09ee 0xda4152862d11b6 0x225c0cc819b0ad2) (w 0x322a329c62f0546 0x2fc04d8477026e 0x147c2a087850152 0x66c0cc86530c52)) (q (w 0xda4152862d11b6 0xa8c44b8299115e 0x57406e46538c5e 0xcc206ec4e309ee) (w 0x3743b78679059e 0x9cc13881890222 0x32ec05480bf0136 0x151c2a586290a42))))) (q (q (q (q (w 0x22bc44b85690ca6 0x9fc14c82a3054a 0x18b431788db0bda 0x2fc23940dd86d2) (w 0x2ba45248a368663 0x2344057897911a6 0x278c4e2824f0c5e 0xcc443e89a70f36)) (q (w 0x18b446d876f11b2 0x18bc468855701ba 0x194e250899c8663 0x21f407180a90135) (w 0x1cdc32987670916 0x233423c86350f36 0x138c276846f119e 0x232c2ab833109a2))) (q (q (w 0x234431688db077e 0x194e12780dd0c5e 0x2a44cec0bf0135 0x1d9c245887d01c6) (w 0x17223b3c24f0c5e 0x129446c8a498cfa 0x18d43cd87370ece 0x13b446788cd08f2)) (q (w 0x232c19884d109c6 0x194c2a5854f0ace 0x18bc31688db0bda 0x148440f433181ba) (w 0x1e1240fccbb0ca7 0x1532667c5210a3e 0x17b43178ccf103e 0xcc4316862f11b6)))) (q (q (q (w 0x236457481f48663 0x138c344876f02d2 0x30ec315481f91a2 0x1e6c4f58afb118e) (w 0x207c46784790c6a 0x232c44b854f0786 0x2cc45b385470a9a 0x234431688db0bda)) (q (w 0x18bc19888af01ba 0x232c2ab8cc0903f 0x225c2b4854b077e 0x2742c787090f9a) (w 0xbf44b187eb0f62 0x18b446d85ed15d2 0xcc445780dd11a2 0x30ee40f851d0c5e))) (q (q (w 0x42c5a984a3002d 0x1af438d896d04ba 0x1e944ee89e313d6 0x204c42587d70f36) (w 0xba00bc2e70c5e 0x11f4465887d0ace 0x234400b863508f2 0x22428e88d301ba)) (q (w 0x233427188cf09a2 0xd74463833709da 0x1dbc27a84f7000a 0x236433e8673199e) (w 0x236c40f85ed1876 0x18bc19888af0c5a 0x152c1df88ca805f 0x17b4017854f0aae))))))) (q (q (q (q (q (q (w 0x18bc468862d11b6 0x13dc27a8a1e805f 0x322a085c961135a 0x66c085433189ee) (w 0x15642ab88971196 0x18bc468862d11b6 0x32bc238447d805e 0x155e01781990336)) (q (w 0x1c6e6678cbb0a89 0x155c38d80c308e5 0xbc2f685690332 0x155e317862d11b6) (w 0x1c6e2cf859715d1 0xbc0b7c16f0c55 0x271e23c89c6903f 0x30ee0cf82270cf1))) (q (q (w 0x236c01785ed103e 0x207e2ab862f0c5a 0x155c40f85211875 0x18b431788db0bda) (w 0x1cd43b34557805e 0x28dc0fa87ab115e 0x147466788d315d2 0x207e252862f11a2)) (q (w 0x1c6c46589c71581 0x225c46c881f1662 0x23340cd822117fe 0x13b419888cf10b2) (w 0x134427184f709ea 0x374017847d0aae 0x18b431788db0bda 0x327c1ac8c1a805f)))) (q (q (q (w 0x232434589fb0ce6 0x18bc46d85ed005e 0x68c528402f8c5a 0x2fc4d688cb08f2) (w 0xa8c11c89db10fa 0x128462940dd8aa2 0x22bc3d48767073e 0x1e6c00b89e30e6e)) (q (w 0x23542a8808917f6 0x5e23c862f005e 0x9c404d81110201 0xa9445780bf0152) (w 0x2a6464827f0532 0x232c080c3bf1951 0x225c05480170223 0x168446788cd01ba))) (q (q (w 0x234426884e309da 0x1474667867111a6 0x1bc01788d50c52 0x232411383370c06) (w 0x236c1ae88c706b2 0x19ba00bc62f0c5a 0x236c33884d11986 0x23541df88cb0c5a)) (q (w 0xf541cf862f005e 0x1e843d187450d6a 0x114c1d9854f0c6a 0x232c23c802f11aa) (w 0x254a054c62f077e 0x167c2cb41a3873e 0x278c3d4852b11a6 0x23440d183d50e82))))) (q (q (q (q (w 0x2a414c82a5115e 0xbc46a845308f2 0x232c1d9854f1192 0xbba054c62f077e) (w 0x138c338447d8546 0x153405488cf0aaf 0x89c30180170a8e 0x18b446d83590446)) (q (w 0x39c58440178c5e 0x2a44de88cc8153 0x163c29681eb02ca 0xe9c1d18c650f62) (w 0x204c42587d70b62 0xbc46a855d01c6 0x232c16382c90c5e 0x163c29589610d7e))) (q (q (w 0x16c463287b10f56 0x18cc32282ed0d4a 0xbc46a85511192 0x68c45741eb8c5e) (w 0x1c6e4648299054a 0x68c2348ac5115d 0x1af41b7814f10fa 0x18d43cd87a513d6)) (q (w 0x1544464839f0e36 0x11e4317802f11aa 0x234c28e85968ecf 0x154429587a90b3e) (w 0x207e317802f11aa 0x153466780bf08ed 0xf5431a83b3054a 0x1dd44bd87470f42)))) (q (q (q (w 0xbc46a8551103e 0x134c367481f8c5e 0x142c28484b309ae 0x1d740d1887d029e) (w 0x1b0c35888af0d6a 0xbac17382e90f46 0xe9c38d87670c6a 0x1f5c2298479103e)) (q (w 0x88c10688131096 0xbc46a85511192 0x7ac46c8bcf119e 0xd641ae88c711a2) (w 0x5c3368337044e 0x18bc31688db0c06 0x18bc46d86030222 0x11f2088c2270c5a))) (q (q (w 0x23641768a4517d6 0x168406e88cf0cfe 0x151c28e8ccf11a6 0x235431988d10aee) (w 0x4444b081a3912e 0x232446380170cda 0xcdc113835906ba 0x18bc46d8603005e)) (q (w 0x138c33c40178c5a 0x180c31986a50223 0xda400b862d11b6 0x29420f5c62f005e) (w 0x236a23ec479108a 0x18bc00b862d190e 0x68a0f5c1eb0967 0x884463854d077e)))))) (q (q (q (q (q (w 0x234c28e8597179a 0x180c46a859f0b42 0x2ff420341a391a2 0x11943fd839d0826) (w 0x1e142a683ab0442 0x21cc03980dd199e 0x8e423e88cb077e 0x233c0d1855f0546)) (q (w 0x12cc46881eb0cfe 0x236c3018017156a 0xbc46a88970c5a 0xa9c63340dd8c5e) (w 0x29bc457895310fa 0xe7c3d8858f13ba 0x23442d88a331582 0xbc46a88970abe))) (q (q (w 0x236c61488d9094a 0x2334467862f0c5a 0x23243018017156a 0x18bc31688db01ba) (w 0x138c34686768347 0x180c06e88c90346 0x5c316862f11b6 0x236c301811081bb)) (q (w 0x44631780170c5a 0xe7c457895310f9 0x27742958b7f18ce 0x23542d0855f0b1e) (w 0xd4a0d1c62f005e 0xb1436a41eb8e4e 0x14042458373024a 0x834409884b09fe)))) (q (q (q (w 0x180c00b8ab5119a 0xa8c06e862d11b6 0x233c22588970472 0x18bc01788d50222) (w 0x1845a781ea854f 0xc220f5c44b15d6 0xcf41b98505021a 0x2dfc0be81eb028e)) (q (w 0x18d43cd89e30a5a 0x1e3c3e48451054e 0x68c396875b0ec6 0x204c42587d70b42) (w 0x157c55a88cd041a 0xa8c08888cf01ba 0xbc46a88970472 0x5c33c84d10c8a))) (q (q (w 0x18b431788db0c06 0x15da0d1c62f11a2 0x8842a3854d077e 0x7ae28e86030b2e) (w 0xa9e2ce839508c9 0xefc6048221186a 0x167c328847d1196 0x68c469851d03d6)) (q (w 0x236c30186330d4a 0x444467855f0c5a 0x225c11c82a306d2 0x19cc317802f11aa) (w 0x5c31688db0c06 0x1c9c1a841a38c5e 0xfbc09281eb80c2 0x204c42584890916))))) (q (q (q (q (w 0x236425280dd041a 0x233c0d188c91852 0x5c55a88cd0222 0x18bc31688db0c06) (w 0x4ac21281ea824b 0x3024110859c8257 0x232c46983bf0a3a 0x1224337812507d2)) (q (w 0x25bc39a86b50256 0x2b043d987ab0f6a 0x157c10688131096 0xbc46a80dd112e) (w 0x232461488d9094a 0x233408888cf0346 0x236c3018017156a 0x234206ec62f0c5a))) (q (q (w 0x236406e81258b62 0x23540d188c91852 0x18b431788db005e 0x2b0435c866e81bb) (w 0x2e8426888cf094a 0x5c55a88cd0cf2 0x23642d881011196 0x3740cd88d11852)) (q (w 0x235431688db0c06 0x234a095c62f005e 0x1d0c3d483d5151e 0x310a0d1c5510b1e) (w 0x1d8c28181eb8942 0xa9438d88af0346 0x11e422988c90532 0x333c50c83d48347)))) (q (q (q (w 0x119c23280ab073e 0x1424250814f10fa 0x1e8c3a286b50a06 0x13440d186350f42) (w 0x233c22984790cf2 0x232c09588c90222 0x66c46885510202 0x236c301801701ba)) (q (w 0x18bc01788d50c5a 0x5340a78036802f 0xdbc52d850a806f 0x19e40d08337006e) (w 0x30242a283310aee 0xecc46c851d0bee 0x16c42d985b511a6 0x1ea41ea83db0b3e))) (q (q (w 0x18b446d86330a56 0xf1c00b884b0fae 0x1d143cd89e308a6 0x1af43d186b50f42) (w 0x232423c86350f4a 0x18bc01788d50aba 0xf140608a1e806f 0x21f406ec47108e6)) (q (w 0x19bc28584d1029e 0x1ad401b839f1986 0x232400b86350f46 0xbc46a84530aba) (w 0x9da01bc4790c5e 0x2a945d581118312 0x254c05a8467083a 0x157451988d90257)))))))) (q (q (q (q (q (q (q (w 0x18bc44b802f11aa 0xa9438d88af03d6 0xdc13f82990546 0x32ea01bc62f1192) (w 0x23420d1c24f049a 0x27e201bc62f006e 0x232a0f5c51d0bee 0x18b446d80370216)) (q (w 0x11c201bc62f002e 0x18bc46d88cf09c6 0x7d445742778c5a 0xa8e44b85b10533) (w 0x32546148037119d 0x306a162c62d11b6 0x11c2184c4f509ee 0xc2460d8331878a))) (q (q (w 0xd4631688db002e 0x114c1ad8abd0c19 0x269a1a9c55d006e 0x26c443e868d0526) (w 0x233c13b89c101ba 0x1ecc4ee896f06a6 0x2584465855d0f62 0x5c31688db0612)) (q (w 0x9de1a8802f11aa 0x234c5e983e90f11 0x17dc25088cd0efa 0x191c560878d0bae) (w 0x235413b83530cf2 0xc244b088cb005e 0x236c01b835b002e 0x330a13bc3510c5a)))) (q (q (q (w 0x14ac3238293873e 0x1e6c1a9c9e3138a 0x11fc34682a50c6a 0x374096887d0a32) (w 0x157413b88cf1382 0x236c18489611196 0xbc46a80170c5a 0x233a00bc35100e2)) (q (w 0xb1401b81391382 0xd4431688db1852 0x23642d88016806f 0x5e01788d5006e) (w 0x2342017c5f70cf1 0x127200bc62f002e 0x2fa201bcbb3151a 0x172c32c412d8496))) (q (q (w 0x107428d4277864e 0x4a406742c5882e 0x256a094c1450a0a 0xcca184c34b069a) (w 0x119a199c05500ae 0xc4c548434b8976 0x4340f884b0869b 0x18343248647089e)) (q (w 0x5c460410d8c1e 0xd4600b894483e3 0x1262167c2cf0cbd 0x125c23843d589d6) (w 0xf565d983d50872 0x1532227c017128d 0xbcc354416f82de 0x11e608780fc88a3))))) (q (q (q (q (w 0x11f611582230b2d 0x11fe49d85a11281 0x12c61ae835f000d 0x235a259c52508f9) (w 0x113c27fc0170c62 0x140631888d0889f 0x11fe401847f1265 0x8c02a80fd006d)) (q (w 0x157e037800f0016 0x8ac2af83dd10e5 0x16d611c88f68abf 0x126a259c4b30abd) (w 0x1a2afc13d026a 0xf561ea855f0966 0xf54259c251197d 0x172e41a894887ab))) (q (q (w 0x1d6223cc09108f1 0x252c4a8462d802e 0x235c14088fc8c5f 0x15b45eb462f8c5e) (w 0x19be0c6820a8c6b 0x4d4354c47908cd 0x332c46046d5806e 0xd44401801711d6)) (q (w 0x23a43e288be8e37 0x32bc50f84748e4f 0x2794590475989d6 0x1d7653b88b08eb7) (w 0x1d9e546839500d9 0xb5431583971459 0x1b541ea803701f6 0x1e6e03983608dab)))) (q (q (q (w 0x250a3d0c2e70591 0x243a3d1c93d0b46 0xb2447547a59052 0x207e59988c48f53) (w 0x252446287a30179 0x93c53a47a391de 0x119c04784749053 0x1421d8c4c908b)) (q (w 0x25f43b3849890e7 0x1b5428e847c8ecf 0x1aa6354849a9297 0x252c1ea855f0eb1) (w 0x30424a8c55f0d52 0xf544d3cc6312fa 0x166a4e3c9510daa 0x2dac24e82d70a3a))) (q (q (w 0xeac4398a2c85af 0x252c36a83d505ae 0xb5e2af8951138e 0x3f21eac31304e9) (w 0x2c022afc113026a 0x28cc49f46d58d26 0x127a439c931128a 0x2d64238455f8abe)) (q (w 0x254616b841d1297 0x2dac011800d0abd 0x276e1158cb4938f 0x32cc4eecc490a99) (w 0x10745ac84750ace 0x4f4275885905ae 0x5c43949e592a2 0xe7c2a789e510e7)))))) (q (q (q (q (q (w 0x279616b84b90942 0x8ac2b58b5913b9 0x13ac42c8475143e 0x4f416b841d16b2) (w 0x271a16bc9e512a2 0x274447b4951883a 0x202447e49c791ca 0xbb445949dd95fe)) (q (w 0x1c7416349e585e6 0x8ac3384a1994fa 0x29d633588e694b7 0x29f445f866b1179) (w 0x34200855e94ef 0x2a3e34389e68abf 0x235250cc9e51431 0xf52548c8d30b46))) (q (q (w 0x13b423843d58496 0x2bfe128818c957b 0x94c584c2511459 0x287a5d0c62b1667) (w 0x75c2cd4bb389d6 0x234414388ba979f 0x2bfe1258afe97a7 0x2ece2388bb308e9)) (q (w 0x22e25f4c2ab04e1 0x28dc54e4a5594aa 0x2ad254ec9c70c96 0x2a325fdc2d70bda) (w 0x2ffe24c86a900e2 0x230a07ec00501f9 0x107424c4c1b82fe 0x2362614cb6b0046)))) (q (q (q (w 0x255c51b4c358c62 0x24d449e89490b96 0x2fee5fd844e8b97 0x127461dc13708f1) (w 0x76c2cb4c678932 0x23c51641db8a4a 0x231a64fc4751917 0x21ca654c8dd068a)) (q (w 0x10f454648738942 0xdc61d8466996b 0x153c4398bff97fe 0x22e2439cbfb073e) (w 0x18bc0f84c3b817a 0x330626e84708c5f 0x32d633c8cb50931 0x3346301819b0a99))) (q (q (w 0x165c2a681d110dd 0x26b42778a1f0bf2 0xf7428e8ae108e2 0x21cc5fd83dd8aee) (w 0x17ec09b80fc99a7 0x30a42ca8b7100aa 0x2b8428e8b6b0046 0x16c405e40fd8ade)) (q (w 0x23a453e88be826f 0x21cc07e8cd294fb 0x2be62ff8af890e7 0xa7e143829f10f9) (w 0x2dc62ca82250b35 0x21ce43984b917fd 0xf72669c2c10fa1 0x3f64398bfb01fa))))) (q (q (q (q (w 0x23521eec5b51145 0x21722dac8fb0672 0xbf446e4873960a 0x8fe11f820a960b) (w 0x119a5fac3ff17e9 0x4cc23b4bfb8166 0x2cb659688ee99ab 0xb2572cae5117d)) (q (w 0x168c3074cd7812a 0x279458288b099b3 0x22c451a88dc960b 0x137a66dc64b13ca) (w 0x5fc5b144df8d0a 0x11462d8845099bb 0x235444b8b0f1191 0x3386633846699bf))) (q (q (w 0x15ac5b58023083a 0x176446a40fd81fa 0x33963aa879299c7 0x2bc316824b197d) (w 0x1d5a673c46701fa 0x219c394801119ca 0x18ac65f8bc308c2 0x137c05785650ada)) (q (w 0x92c16b839f1702 0x20b226fc0fd19ce 0x16c4229847b0eb6 0x1ca43b4875f0e72) (w 0x32fc00884610ea2 0x2bc2b585650ada 0xe7c2a784671886 0x3f467385e50496)))) (q (q (q (w 0x2afc1ea44df89be 0x10742318c750626 0x3f416b824b09be 0x1ca60ef82e289bf) (w 0x252239cc2fd1599 0x22aa3adc9410bb2 0x2634566475f9836 0x13b465a48678b46)) (q (w 0x10fc221854c931b 0xb5c4c6844e957f 0x18b4129862a931b 0x18b64c680fd0a3a) (w 0x1c60dc0f905c5 0x2f34316825103be 0x3f416b898d15c2 0x1044079805883bf))) (q (q (w 0x21a316c4990936 0x944394498d829a 0x2aee1288aba8e53 0x125e31484970e0d) (w 0x18aa383c56b16d5 0x127428e859b05b2 0x1c1e07e81df0e0e 0x43216cc2d90b35)) (q (w 0x11843d9878d1002 0x15b44bd89e30ea2 0x17642d1882d0ad6 0x1d43b480110eae) (w 0x153c24087530026 0x4e5428c4d073e 0x7640b98abf000d 0x4c1288ac305b6))))))) (q (q (q (q (q (q (w 0x4e5428b490aca 0x258c3c98ba314e1 0x168c416897b0f66 0x1d3c3b485650022) (w 0x1a008c54f0ea6 0x13c4008825113ea 0x12745a480f30026 0x461cf8a85189a)) (q (w 0x1d9c31682511865 0x137c16b865f0022 0x4638381df01fa 0x28b2009c6831531) (w 0x12741688075997e 0x1c1c07e8a85189a 0x260c65f410d8022 0x1c1c008810d0ece))) (q (q (w 0x2dc4004401181fa 0x234a086cb4917ea 0x110c31141738c62 0x67c55f41d9886a) (w 0x86e10d854c83bf 0x253c14682911135 0xc340e7823e88c3 0xc3618982da847f)) (q (w 0x153226fc4ed089d 0x1262311c221044a 0x137e008839509be 0x86616d82190709) (w 0x2bfc105821f0435 0x15b40e7862b05a2 0xe5c1c983ad00b2 0x2422186348437)))) (q (q (q (w 0x137c1c9800f0436 0x12740798b49072e 0x20e210dc011072a 0x137e24e8c670696) (w 0x137a316c4ef1765 0x9ba26fc395001a 0x137c00846358556 0x441ca84990436)) (q (w 0x9440e982e28023 0x2b5c1298a2c8437 0x124c63a821b8436 0x137e00882d701fa) (w 0x3162383cb1b0f61 0x2af4227474f92ae 0x137e2b284df0726 0x23544658a7b11b1))) (q (q (w 0x2dc42e585010c62 0x153c5ac8c490c5a 0x124420e84a1073e 0x4425c84ed09be) (w 0xeac10d80fc89bf 0x124c16b8c7509be 0x7ec2cd40fd8022 0x92c0fc830c8437)) (q (w 0x62413942d787aa 0x137e3848850861b 0x2302316c9951659 0x11c23a8c8fd05fa) (w 0x4420e8b5901fa 0x2407c849e8023 0x1d4e1fd800881fb 0x31d21fdc3fb00d9))))) (q (q (q (q (w 0x12dc1ea475795ae 0xffc2f585948ed3 0x1e4e0028b368bd7 0x259a400c25318b5) (w 0x31d424d43fb87f6 0x20e62298b7c905b 0x127a4a7c2f3058d 0x18c446a41138226)) (q (w 0x248c518860c92cf 0x5fc62c4983926e 0x59e0fc8166932b 0x197a0fcc2330861) (w 0x1f41b842339756 0x31d464d443180f6 0x14941288aec93eb 0x92c1a6805894e3))) (q (q (w 0x148c20087ba869b 0x6140ea820a94f7 0x2af60368404830b 0xc0a4cec0ab1339) (w 0x142a4abc96d12ae 0xb6a55fc07f00f6 0x88c16e41cf839e 0x14bc4d9884c9587)) (q (w 0x2ade55b8c168a5f 0x2672570cc4518e9 0x27d24cec0fb04a6 0x162c1a649f58f76) (w 0x3ec036434d81e6 0x2bb60eb88008b17 0x119a57fcb45006d 0x2bfc2324b37968a)))) (q (q (q (w 0x2fc0164b7d88ce 0x2fd62768670805b 0x43629184010219 0x1aa4f2c9e50c91) (w 0xe22619c35d14e2 0x124c3ab42b38566 0xb1c2cf8b3e8eaf 0xbb44e2871918ca)) (q (w 0x17ae2e085ea967f 0x311633e85e90ce1 0x25a24fac3ff13e9 0x44e1ff85eb0226) (w 0x126c2f5c47908d5 0x11ac09a847892d3 0x104c24f44798936 0xd86097836098b7))) (q (q (w 0x299c2d882ed11f5 0x271c64dc6470c96 0x32d61ff87ba938f 0x29d653b8a7514f9) (w 0x22fa53bc68d1849 0x1e6a53ec8fb05ce 0x12e44b4479b80e2 0x226452f88dc99cb)) (q (w 0xce46644ce791d2 0x1e4a664c2ed18ca 0x1e2a3c9c35906b6 0x2ebc24f4ce98ef6) (w 0xa0c4604baf8932 0x33b600680c499d7 0x322c3e84cef8272 0x33ce25a846499e3)))))) (q (q (q (q (q (w 0x31d267ac3830d41 0x314c12780af061a 0x33de14187ee861b 0x33e6141829b10f9) (w 0x23ba67dc631119d 0xf7c2964cfd9062 0x12fe34984be99ff 0x340645d85a11179)) (q (w 0x2202681c2b90c7d 0x190a682c281050a 0x1a144d846438d3e 0x21f2683c47308e2) (w 0x19e2684c8810672 0xa2c43d4d0b8f36 0x1a1c31d4d0d9a0a 0x1ec03e83729a1f))) (q (q (w 0x136104804c9a23 0x11925eac40917a9 0x13746834d138972 0x34361b48d0c9a0f) (w 0x3032316c2c30c59 0x82464e437d86fa 0x157e2af8c62981b 0x30ca53bc4e914ed)) (q (w 0x3c5ce4c338bfe 0xb5e02b82d6973b 0x275a089c4f10225 0x14c04049d78496) (w 0x31c602b8c708103 0x5ba64eca1f1959 0xd5410c416f8a42 0xd361a680588433)))) (q (q (q (w 0x331a180c7830601 0x105459d4cad852e 0x217c111859d08fa 0x19c427b88590a9a) (w 0x2fd428e8c0113f6 0x1346064cc78bee 0x4ae156812a981b 0x1d62040c31f0101)) (q (w 0x1a440ac431f89de 0x1d6623d8a8882b3 0x1e8250cc2571431 0x3c12a433d867a) (w 0x5e40014a89801a 0xe140884d04ba 0xd6434185f50ce5 0x2f6615b8bd89a2b))) (q (q (w 0x191a4dfc359137d 0x117430f4d17966a 0x10042ce445d8c4a 0x77461985231a33) (w 0x100407e4c338bfe 0x346e2ba8d0281fb 0x218e1ae835f10c5 0x30cc12980fb17bd)) (q (w 0x3476118860e9867 0x19d20a5c14b0a09 0x2b5c0f14d1f86be 0x34865b2850a83c7) (w 0x12f42f285c50699 0x1ac0348366869b 0xc5c1a68aed15b2 0x814400434d8496))))) (q (q (q (q (w 0x25220c5c1670316 0x2fac3d74801986a 0x2b66540864a8f5f 0x23520e0c21f0381) (w 0x87e46888d30b42 0x225a576cd01117d 0x234c46488d508aa 0xa2444a4d23915e)) (q (w 0x1c18f4d258502 0x22aa18fc4eb09de 0x230c47f894108aa 0x29e424d4d279276) (w 0x21540df4a79893e 0x34a6158863e90ab 0xf9c1f28417048d 0x2d461288b5087cb))) (q (q (w 0x2ae651680c51571 0x340a561cac305c1 0x21843684d2b8ae6 0x1b42696c7e9104e) (w 0x1fb63f6882b10ca 0x20ae02a80530ba9 0x3f2432c3570ce9 0x2b62697c06f00e2)) (q (w 0x7742e74d318502 0x151c22085489a67 0x10f421c85448883 0x15244c385449a6b) (w 0x5b460d8c789a6f 0x24aa0cec547033a 0xee45ce4b2f965e 0x306e22a8934973b)))) (q (q (q (w 0x34e628f85211821 0x18aa188c6930621 0xf044af4d3b8496 0x34dc1cc803092bf) (w 0x34f624c849b01f2 0x151a671cce31a45 0x92669b88590492 0xbbe48082ef1159)) (q (w 0x284a2c8cc5b0b21 0x1543134c5b856e 0x3ec2c8897c8c4f 0x288651089348b23) (w 0x348e0eb85c30b2d 0x250c4568aab1269 0x349e69389329a7f 0x89611082250a8d))) (q (q (w 0x24420f1c1e305c5 0x35064a189350aa6 0x350e21f84430a89 0x78a6a2c4530ee1) (w 0x1a6037806904a6 0xf20f1c36703c5 0xf042a240d781ae 0x2ab43e443c18c02)) (q (w 0x35261ae8b149a8f 0x6726a5c78d0f91 0x94400384b10c06 0xac4509419d8a42) (w 0x24a43ac889084a3 0x353647f88ab121e 0x11c26a7c5fb0b39 0x158444c4d518786)))))))))) (q (q (q (q (q (w 0x18e26a9c8df11d2 0x17ec6164d558d22 0x1a1c2798c248bf7 0x2dfc1ef860c984b) (w 0xc45d94c2d88a6 0x30940048005000e 0x274a612c6871842 0x30963438c2509e2)) (q (w 0x96a6abc5750c71 0x2a5c6894d5985fa 0x2dac623859c9ab7 0x29526aecb6b0b32) (w 0x1edc38486bd1ab2 0x4431f4d598f62 0xac457082b112a6 0x11a2570cc43016a))) (q (q (w 0x1fbc47b4d5f8156 0x21544c381c09ac3 0x3c12a881a8383 0x15545194255801a) (w 0x2c6c3c787c890ab 0x234444b84530b62 0x261e46788cb115e 0x462540ca810c9d)) (q (w 0x162a08ac15d022a 0xffc4fa849f0a46 0x34c208cc4f10bfa 0x235445f815d85fa) (w 0x13c4279800887ff 0x13ce14a887889e3 0x230a2c5c2e71931 0x22ac49988ed13e6)))) (q (q (q (w 0x79433749f591fe 0x2a0617e8a808cdf 0x342a64cc6831615 0xe644084d0b8c02) (w 0x19e409a8a79093e 0x358e2a98a529a63 0xdba6b2ca811169 0x2a0445c4d67829a)) (q (w 0x35ae0cd854a9ad3 0x18dc0088a970b99 0x1f9c27880fc952f 0x2d4461982530232) (w 0x3f64bc85f70a3a 0x12cc07e85911459 0x13b423883c3078a 0x29e402a8a5c8233))) (q (q (w 0x352a129cbaf080a 0x22c444a8453167e 0x34945408d691aca 0x33dc4594405930e) (w 0x237446488f71136 0x1c9a202c54f080a 0x101447d88d51a4a 0x236469289f4880b)) (q (w 0x274202894111fe 0x167c00e80e10942 0x31459186370d52 0x216412481db022a) (w 0x25c516833706ca 0x17dc4bc802f182e 0x1a0c08c82530a3a 0xf141e189b10cf6))))) (q (q (q (w 0x341c276847308e2 0x26cc5bf4119984a 0x13b44b041db95f6 0x24fa08cc119080b) (w 0x16a44a244f1802e 0x35123f3c9391262 0x24fc49889450aa6 0x261e23f890d124e)) (q (w 0xfee69a852107f5 0xfea1e0c51f0781 0x22d21fdc49912fa 0x26ce45c88bf14a2) (w 0x2af433c8415059d 0x2c2431585210a6a 0x147c4af8008859f 0x257e61d88e28a6b))) (q (q (w 0x1a924fac4790cf1 0x180c58a867106b2 0x261e00b898694bb 0xe645eb4a818bae) (w 0x29e424f800f0a3e 0x25a209ac071026a 0x1264039806f151a 0x24fc6a28944951b)) (q (w 0x2af600b890d124e 0x24fc584c5531261 0x1c6a58ac017121a 0x127c53480e3061a) (w 0x24c43708944861b 0x5d400b890d127e 0x148438dc1e50416 0xc362e6830d1a6a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3434452245617401493354962527109534862098350084),(2,113261375897747),(3,113261375938718),(4,113262785314974),(8,129758010237125),(9,1148554810351902895),(10,145140366901257),(11,121),(14,13423149193),(15,810733705035423890),(16,98967590576290),(17,112163609419970),(20,1927017100693637863179502787624964),(21,131954281685163),(22,106663500783767),(23,140203504943294),(24,109414427410578),(27,1053963273782206618),(28,136902486597795),(30,11275534473),(31,13423018121),(32,98416895131799),(37,15089778950057228369924),(38,15906611389),(39,1121528813937238169),(40,13171222995747935125524),(44,13691617436),(48,14942214005766452543494),(49,127558516334631),(50,98417969004711),(51,14899970195),(52,70729318639943150436868250),(53,106664373272722),(54,113812473921682),(58,13020577938),(59,14765596867),(64,869294245160394905),(65,1711436585461653596),(66,1153061708312879291),(67,6491123774564741343056225133461536),(70,856739739850376759401481732117),(76,837767947586076827),(82,10625756950164884652056),(83,1243022086335799314),(84,15121510078609214046209153087049875460),(92,1080978823360118984),(94,1711436585125765173),(98,86871620378770),(107,101716101095561),(110,14899593369),(118,117572721930475793989894150),(126,140203504918715),(128,130855373971622),(131,11806208975238511067165),(132,1603402420871561317),(133,17114407086),(134,1062978719441445059),(136,6936804533563641110676),(137,9408924974309852274895),(138,123158188531870),(140,17114800347),(144,636377653495523657421266567321),(146,68727060930614),(147,810714457205800985),(148,7140101456227233525095251621126152),(149,139100369002649),(150,1139513522209980564),(152,77379554481075716596400280),(154,589330189051629228719177269407),(155,14020088508101865988149),(164,96718677547953526690521113),(165,106389051217826615440678937),(168,11216124826914795126824),(172,9335174029560744714392),(173,1008894837821505688),(174,4612100385330925314068),(175,1008911880453062808),(177,13134568226422339723299),(179,11476992165),(180,140754603040990),(183,15973531811),(184,311994441502471184922318077958),(185,15704514666),(189,11363460092572981370921),(193,10773348923201055662114),(194,71335294173751263377039523),(197,8080516169785152913555),(198,98967322140834),(199,1080969475564880044),(203,1324083581899038754),(206,77077581276084391761961118),(207,95668787273890),(209,13356146867),(223,594281343638898662748470952072),(224,4868370110340477774517897425830024),(231,7010609527555859275949),(236,9445818463006825767088),(237,34156102462244348481675305),(239,8338932737844752744610),(240,71939794188730202729169068),(241,5152311453301249071173424431480986),(244,1342104578082299938),(245,140203505025225),(246,14020939695025891532845),(248,16644472884),(249,11806208971939237896224),(250,37782916828106973918961705),(252,96718677547956825762406441),(255,309514329630070912962005499929),(263,633898146676441610717519790248),(267,846776247694688409),(268,77378373745328265700458671),(269,8707921672961711906989),(271,131957099700278),(274,127558516859051),(276,131402915176610),(281,1139540462862434485),(285,11215908654132681343016),(286,132506923385002),(287,8707732500335073534116),(291,1080987069898670284),(292,1044959372189884574),(296,136902688022681),(297,70730351788226114873671831),(298,129205704016052),(306,14056981969857986076708),(309,1212485),(315,1153060609002479789),(329,761925),(332,445696197059565005937603690537),(335,83571004350517),(337,445709193639355695755686322230),(338,105563317805113),(339,8781708649257758122154),(340,1445724207110955067),(345,77378373754329416634466457),(354,1153045213423902880),(359,347130055841384725113421019232185668034706),(363,855786745685713044),(364,71335294344902343807885467),(375,6491000004743129523869415578763320),(378,8781713157805590405283),(379,120959433875609),(384,484580037182980160021047407897793823842332),(385,1711436584655953965),(388,118477608298068373619736582),(390,56998266262762254857100304667389882162779497131162274899614699041903417720894),(392,1139547609687924923),(393,112162871140533),(394,918837140670292132),(397,139101912670395),(399,14967070894),(402,1153060608600146113),(404,1153060608600146101),(406,1135012671898730676),(407,3187019),(408,1818831),(409,1135019818724311220),(410,9298023808193998979221),(414,11584848044704527540250),(421,14698127508),(422,5152358508019875140169342958084258),(424,16913465468),(425,1878069771338842213),(432,864796144299262113),(433,139650863194298),(434,1564831),(442,124257901691060),(446,9334921801040624099485),(451,1558330689530331227),(456,1896056129751384131),(461,732894659248564768110910160904),(468,178125917454405),(472,1008921229322191048),(474,179225630400578),(477,14899863753),(480,140203303493827),(488,565269),(490,918837140468826260),(494,864783495015989297),(495,3023205),(498,72544109475047531433476232),(509,77077581289602889373311163),(511,72542190567755818167967764),(514,17114554569),(519,128452353245149422426865732),(530,13577312604388730855503),(534,132506923630790),(536,1441187619047669777),(539,9445818463007429746864),(544,127558517121190),(550,106390084249006641569701961),(551,2081016),(552,2535581006341135157495995430248489),(554,34156213169750180115161129),(558,633898146676441619514552549552),(559,1212509),(560,105564391546937),(572,8191345281054740570298),(574,1062978719843868847),(575,138554573144173),(583,101165808427155),(587,71032767728592055201939643),(600,1148531167496462499),(601,1532067),(606,139103053766828),(607,1139547610694770881),(623,15532721495754683097124),(632,16644964464),(633,6198790591647723200536),(639,2031743),(640,1040484),(650,18776927656597554358921924727409786884),(652,77380107905923623541080224),(663,257522056057354327554997526564),(666,986396083621314718),(683,140754603065569),(687,8670969634170376544442),(709,19647332230746031970975780),(710,3449113),(711,3449189),(712,8634076146023695605907),(730,1080969471201894459),(731,111225344855152482161369129),(733,1711436584656052269),(734,2271899778577775211282198008299524),(736,132507057873052),(740,140754468872373),(741,76776087758453691225178180),(742,138554573168874),(743,71939757254703061325463722),(745,1067481769648562348),(754,1139540462862295221),(757,990899682644574363),(764,131407411396759),(765,1058473470948925609),(778,96718677764131257345040425),(785,124258102927531),(787,1135019818925662388),(790,139650862145595),(791,136352328220729),(794,9187347846801680384164),(800,136905372475561),(801,1121523865665151129),(807,14020088505352482988085),(809,1482915),(821,1711436585461702748),(823,39216972425023949205077171292744253602),(842,1139543212715417820),(843,16980517057),(844,139103993340097),(851,14351864145614343290884),(852,999920078253670558),(853,14499438098204019703812),(854,11252856182725641633796),(855,14647012050793696116740),(856,14794631044877875544068),(857,15772115125),(858,3514721),(859,122058878206104),(860,3121505),(861,106691873031597623897301040),(862,3547457),(863,3383611),(864,3252489),(865,14315015698961427202052),(866,14499483139698522718212),(867,12064512921968861904900),(868,1932084926770348099),(869,14942204997467551956996),(870,129661279064764051601571908),(871,14351918195407746891782),(872,1582216129875072045039775274549252),(873,14610172612439680614406),(874,139104932602009),(875,126034501605920164077453380),(876,792301272253495174285400211479),(877,10219838514597906743300),(880,4612194980716792586276),(882,3514649),(883,3547417),(884,3186971),(890,828761847977156744),(891,3481897),(893,3547433),(894,3186987),(899,14056905430107817418793),(900,3449141),(903,3547445),(904,115154353575221052337217577),(905,3449143),(907,1711436584387829820),(908,3416379),(909,23021416407076627975533246584019086124994587279452),(910,3121467),(912,128452537784660947901095977),(914,89464679944441726964629529),(915,594267440548985490276962730004),(916,1058450378587398298),(921,1148557009375559900),(922,3383643),(923,3416411),(924,14020088508102268690485),(927,96718677547956825762471968),(929,3449161),(930,3481929),(931,3514697),(933,14093884489946221781051),(935,14056981992950951878692),(936,9150449850652828827709),(937,986399931912011934),(938,38387564218865824685367337),(939,8228243272801384358066),(940,279804977834532940315026071577),(941,9372081028500267327595),(942,837768498012176421),(943,9297969753449839763493),(947,70730351792736861527957666),(948,8154447271714501197972),(951,140204713058526),(952,37783101322573159686963280),(953,16711491737),(957,3383659),(958,3416427),(960,3481963),(961,1603340847951945733),(962,106663500726326),(964,13355951676603929239626),(968,2292179711696774801765023678332960),(969,9408956483562110443640),(972,132506722001064),(973,113812339941562),(974,16712081601),(975,1017922930213347477),(976,11584848046354197815322),(977,940911205944674543591455359102),(978,446492340950471451380434478338919046512710),(979,8043618154394042474554),(980,94909827262544455701856282),(982,1121502422638174372),(983,115153763279410692893253657),(988,3383679),(989,1071985919098699949),(993,96716463916148333144834089),(994,4612172439626495467540),(995,11363649245956555579433),(996,111225344855152482161532969),(998,11363649248705603084329),(1000,6789217068525479542932),(1002,101167217836179),(1004,8781708649257959661787),(1006,93091900251240875556249641),(1008,76171182144862937689981130),(1011,1135043461243666541),(1013,4612172440176251281428),(1014,579387977797812130688010534940),(1015,37783101282013821784203305),(1017,9298240007917838835907),(1019,15168086163),(1021,1605789),(1023,93093929694866442725818422),(1024,17047715964),(1025,131957099831405),(1026,140204444229816),(1028,92369177813049),(1030,136347026006057),(1032,130857454584003),(1034,1117015866313211993),(1037,15772180658),(1039,9372026982009962094644),(1042,15772065955),(1044,103366241058963),(1045,138554573168797),(1046,122060488933530),(1048,12483289146),(1050,107603769945603031427776580),(1052,128452537793670347789967433),(1054,1144042956669296749),(1056,810737553594581141),(1058,14765572243),(1060,106390158162085375443140688),(1062,11363487116369903132708),(1064,11363757335096324431908),(1066,4612194980716792545321),(1068,113262516822174),(1071,1071980969953968286),(1073,9408767324681045237824),(1074,1153061707239137467),(1075,4612194985665601437738),(1077,10403119255),(1079,102266125508775),(1081,1585390220445679633),(1083,112161730027669),(1189,128108004475077),(1190,756671262214266934),(1191,11585118262331840045098),(1192,67103537435890781596934330),(1193,13154820249),(1194,1071986469458452675),(1195,4612167960768899620909),(1196,196271215050844),(1197,14462598659850004201478),(1198,1582191371073917402547305542893572),(1199,114856217842503288603115616),(1200,1818825),(1201,1711436585125814325),(1202,14020088508101866037301),(1203,16107167856),(1204,8191345281054740529310),(1205,139104127639708),(1206,13134563722822712467501),(1207,3481969),(1208,1062978719374139562),(1209,8781708649255677542556),(1210,1148557009912447198),(1211,1139541013624758459),(1212,1925298),(1213,3481957),(1214,999920078253678739),(1215,140203705983135),(1216,1148557009375445199),(1217,7464521016093097188125774514569320),(1218,140754468692154),(1219,623996742056138886410104848476),(1220,140204444623070),(1221,140203773190302),(1222,53175285961244032673358975059657818141),(1223,37782990628594068243357749),(1224,13356005719799457685578),(1225,1139515171880214682),(1226,107599010113662765448470569),(1227,13355951676603929239594),(1228,8634085152667758051421),(1229,2711877),(1230,120409073852563),(1231,623992812530671267157087068330),(1232,11363757331797856657444),(1233,136905372795105),(1234,16712081633),(1235,8670969634721742938274),(1236,12064521930267762491398),(1237,1121528813937238197),(1238,1646742),(1239,3023129),(1240,1153061707239186583),(1241,7464521013069897105300571191410736),(1242,136904768397481),(1243,139104932602040),(1244,139101912703165),(1245,1950089428534067220),(1246,123709958086810),(1247,1153061708111552687),(1248,17114603670),(1249,136904768757953),(1250,3416445),(1251,14020606465495427686492),(1252,32644723700696387932299305),(1253,140754603090110),(1254,140754200043689),(1255,140754603040975),(1256,1711436584052072507),(1257,140754602934479),(1258,106389051217826614904102937),(1259,71637488735172821102379162),(1260,136902688022697),(1261,9445818463005819003055),(1262,9150449850655714771001),(1263,140754200436937),(1264,139104396091548),(1265,3416421),(1266,14020390286112150356027),(1267,140754200043701),(1268,15101288598),(1269,3416373),(1270,2629941),(1271,17181909233),(1272,1071984269830987939),(1273,279804976653797196712353636393),(1274,77077802650531773887840442),(1275,14020088499305101877301),(1276,130857454813385),(1277,17181958351),(1278,2924841),(1279,3121461),(1280,169882935853116),(1281,3449129),(1282,17181909193),(1283,17181909049),(1284,71939794188723605458084010),(1285,11585118262331840045082),(1286,869297544769216676),(1287,1153060609002922204),(1288,140754199945369),(1289,16711753912),(1290,1148554810352296158),(1291,13356122279),(1292,58033051441885882312204330),(1293,132506722255055),(1294,131954818482281),(1295,113261375897751),(1296,1144046262451822692),(1297,1144024264971460649),(1298,9445818460806795624623),(1299,92366560895049),(1300,10201587736),(1301,9445872496305608679618),(1302,13020446866),(1303,140754468872380),(1304,8855491107651666583633),(1305,4612194982366664163396),(1306,1711436584052072501),(1307,1711436585059000412),(1308,114855037223830736052527196),(1309,1071980969618620585),(1310,11806208973589176557600),(1311,11363460092572981239833),(1312,96717644530285399425548319),(1313,96717644530287598515912729),(1314,1711436585059000380),(1315,9932873797),(1316,140204713058485),(1317,13134568226422340034633),(1318,96718677692073663307112473),(1319,631425591512845717163984273595),(1320,111225344855152483302449200),(1321,111225344864161882050404425),(1322,792349332072929287970629853236),(1323,1148557009375559868),(1324,115154021637421513050734600),(1325,1153061707239121071),(1326,77078319276470423518953647),(1327,111225344864161882050142249),(1328,11946778787),(1329,130857723322570),(1330,136903157948552),(1331,1080966173539803194),(1332,8191340768108593004690),(1333,864796144299262103),(1334,72241988714110318246510746),(1335,13134568226422339837993),(1336,1071985916682657955),(1337,92363339276341),(1338,114856808354489731648561244),(1339,140202833617055),(1340,8634076146023695663258),(1341,1071985918628880557),(1342,8855301945472603103291),(1343,12080635956),(1344,623996742056161409907411189852),(1345,139650056773684),(1346,128657827389637),(1347,1139543212782231701),(1348,107214867431603),(1349,106663500832919),(1350,8634076146574323826863),(1351,140204444229813),(1352,1080992561818869814),(1353,3023169),(1354,122059079803039),(1355,75264487762136467318022329),(1356,1153061708514156719),(1357,1017936125225369795),(1358,14020579443897663463516),(1359,140204444623080),(1360,923343489412317364),(1361,139103322218668),(1362,16980353196),(1363,1153060608599883932),(1364,131957302050973),(1365,111225344864161881848815657),(1366,3121521),(1367,37783101322573159686701104),(1368,37783101322570960462118960),(1369,1711436585461653564),(1370,140203706245310),(1371,122059281047731),(1372,905312596147765394),(1373,1058450378654703779),(1374,5111781310923520714454235513421916),(1375,1585320401323098129),(1376,1711436585126076507),(1377,846779546229661850),(1378,1387190602873372725),(1379,8670825501939333480623),(1380,1541621601013594069809542570573828),(1381,14020088508102268952667),(1382,1711436585461702716),(1383,11363757330148387692569),(1384,1711436584387518493),(1385,58489946790063844411320230496732643408),(1386,140754602959038),(1387,855786745484386458),(1388,4612100382582213353492),(1389,1004406083547447455),(1390,1044959371585937574),(1391,130857655910566),(1392,136903895982233),(1393,96717644530288698296016921),(1394,8855491096657825472564),(1395,9371954915616207380573),(1396,128651249950774),(1397,2292152470062705267505270049783812),(1398,1080992565509857332),(1399,96718677547955176495046704),(1400,1044957722989633672),(1401,140202699415726),(1402,9150593986731625611357),(1403,13087457428),(1404,9408902456310104449197),(1405,11363649248705535975465),(1406,98967321780281),(1407,70730278001244871293337749),(1408,140754200043673),(1409,140754468823233),(1410,864793395117137981),(1411,99139296414993015154343943),(1412,1116958685869711433),(1413,140754200436920),(1414,911158025053409143213663985705),(1415,96718234826099056934559785),(1416,11363487115820214427668),(1417,15385052987364108312612),(1418,136355549610089),(1419,6653437518339012305655446888587289),(1420,106389641527148872808865817),(1421,15532644956004581548073),(1422,16980336788),(1423,107598382910851808959569961),(1424,812120101089506725772176728089),(1426,96717644530287048760139807),(1427,1071986469458256035),(1428,1445688469493293076),(1429,10920940896786378424337),(1430,1144019870951653439),(1431,9372026982012914884704),(1432,132507124908233),(1433,13020651699),(1434,14056855885013754511392),(1435,120958359920792),(1436,8154289629232989634696),(1437,119860459299015),(1438,792319407653467451461401509913),(1440,99139259480963673854910472),(1441,29139809902609),(1442,98966449619093),(1443,10920940896787183771655),(1444,120960977551519),(1445,756671265435885608),(1446,8117553791813352095893),(1447,12765583799854018551837),(1448,15772115107),(1449,96717644530288698228908057),(1450,96718751479049958145302553),(1451,999920078253621400),(1452,128106796474565),(1453,96718751551107552183230505),(1454,136905171419337),(1455,1080925486777180197),(1456,111225787599531549472956457),(1457,4612100382032457539620),(1458,2892097),(1459,1148550411298611366),(1460,14056855885013754445856),(1461,13624737989),(1462,96717644530288697490612249),(1463,16712081592),(1464,1062978719843958959),(1465,1896074823731028004),(1466,140204713017569),(1467,16980385940),(1468,10920940896787183771665),(1469,1657386792662138897),(1470,1053963273782067352),(1471,13134590746069744132137),(1472,15101288596),(1473,112163609436357),(1474,128108205760660),(1475,8744621485983115149468),(1476,96718234826099057001693231),(1477,1715923141249425482),(1478,1116961435118608493),(1479,111225787599528250737033264),(1480,136904298733721),(1481,810733705035440277),(1482,12101964889459450740753),(1483,1085496718383661222),(1484,15100903572),(1485,11363487116369768685587),(1486,1044945627556241576),(1487,86871620378773),(1488,15168192699),(1489,140204444229785),(1490,17114456254),(1491,878300893853974677),(1492,1153060606049755323),(1493,139101912670389),(1494,1121499673456427161),(1496,13023694084103609974816),(1497,120409812222110),(1498,136902688047273),(1499,2535568624824790168057856701931552),(1500,67706930276891641863372936),(1501,96718234826097957422948393),(1502,230905831325756),(1503,140754199847065),(1504,8265006124671490531479),(1505,136904298733749),(1506,1004406083547381919),(1507,140754603090127),(1508,106389051208817216625811481),(1509,132506923581641),(1510,129758144192687),(1511,8707921672961711890605),(1512,7121298999197572677802),(1513,98964167491641),(1514,1486237360290619461),(1516,1121528811856863385),(1517,37783101282031964866912297),(1518,16711614633),(1519,9408897926320587399322),(1520,1144045709878091934),(1521,1445724206037213237),(1522,636378258511961931172651204800),(1523,911158025127196119508502192169),(1524,9187347846801680384148),(1525,3121473),(1526,176480005750844),(1527,37782916652445147639250992),(1528,309519166034519324153791029289),(1529,1080969476504428716),(1530,140754603065563),(1531,140204444491960),(1532,14698143894),(1533,14765236377),(1534,9335124487216131555484),(1535,1053963273782206650),(1536,140754603040958),(1537,136905372737705),(1538,11363649243757330898964),(1539,75262569062031781549850772),(1540,140203504746662),(1541,66801195160903945496641682),(1542,1941693),(1543,8560050449808729636913),(1544,122058811130002),(1545,130305551278274),(1546,995399983804268701),(1547,13020602547),(1548,13490126994),(1549,628911625289750655913362366505),(1550,140204444229801),(1551,1153061708312879279),(1552,140754602696879),(1553,140204712665263),(1555,140754602696863),(1556,999919527222878402),(1557,13134644787616005333065),(1558,18777576772945729477207423857900036137),(1559,1896072624506175524),(1560,1148557009375428795),(1562,16912474236),(1563,136901614280841),(1564,16711590057),(1566,1139515171880214698),(1567,77380144857966264442167465),(1568,8781713157805590503619),(1569,14765432985),(1570,1148557009375551710),(1571,130307363242181),(1572,124808261599429),(1573,1878069771674411100),(1574,990912328102273171),(1575,9371954915621576360086),(1576,14056711752231344865312),(1577,120959433875603),(1578,11363757335096391540756),(1579,136905372737737),(1580,13134644789265474297892),(1581,136902688120985),(1582,96721112662291393035018265),(1583,140204712927420),(1584,106389051217826615440695321),(1585,1058467972988494019),(1586,1711436585125814331),(1587,990912328102264981),(1588,15906480276),(1589,1802261),(1590,1148554259388022904),(1591,812155160528607393022594064409),(1592,9445872475962764271764),(1593,99516608127129),(1594,14832853164),(1595,9335137999664885350570),(1596,1071984268488851614),(1597,4612181473217049231402),(1598,139103053521083),(1599,140204713058491),(1600,145655974592827369775372087065332959723524),(1601,112163139592379),(1602,539799590273130441112164728978),(1603,140754602672303),(1604,96718234970215894479085593),(1605,106663500767381),(1606,139104932946113),(1607,309519165923807309774526521385),(1608,140754468831413),(1609,140204444623049),(1610,140204712927422),(1611,136905372541121),(1612,140204444623032),(1613,114856808165338543607816284),(1614,1071978770930712734),(1615,108864671596693),(1616,1148526769718280342),(1617,1597618),(1618,1148525119041421462),(1619,140203772854423),(1620,864793391559860282),(1621,15234949266),(1622,517282373005819896148130615910190171881497),(1623,109413085233310),(1624,999894785660797078),(1625,132507191459991),(1626,8781708649257691111597),(1627,633897843965330835345006723232),(1628,130857051906214),(1629,13355991186),(1630,37783101309035419548426260),(1631,1458339),(1632,15101288646),(1633,1605725),(1634,107764220362898),(1635,17181958379),(1636,4612172442925231693850),(1637,4612172441275964235802),(1638,115154353575222151848828969),(1639,15234908214),(1640,1148542163082404009),(1641,614076294603413206336730759316),(1642,122059079540891),(1643,106663500800151),(1644,111225787599531549674766384),(1645,14020390289414376366172),(1646,37782658519623656108630057),(1647,792354167776126616816608264245),(1648,120960977551546),(1649,4868357718849867385759292491341878),(1650,9335052420823987470494),(1651,7464521003397973985507378178359354),(1652,3023211),(1653,9150395774467387613225),(1654,107212988154007),(1655,107215202746519),(1656,58639691468378040452792471),(1657,15101288644),(1658,42706601720624073555328153030495699104),(1660,83566709350441),(1661,15033426016),(1662,17047175226),(1663,1661887643107762212),(1664,1053941276435390516),(1665,136904768299161),(1666,864774695164502069),(1668,864774695567187992),(1669,1148539964663267514),(1670,810731500172943415),(1671,1148554809747972280),(1672,1441187618913452049),(1673,16980336836),(1674,1148554810351952047),(1675,37782916796577930048897056),(1676,8781708649257691013290),(1677,136902687924377),(1678,111225344864161882050142255),(1679,1153061707239088287),(1680,11843246595068828188704),(1681,8892402629447102455981),(1682,810740296265965623),(1683,623994323982949552891488075886),(1684,136904768397465),(1685,136905372278937),(1686,30226023524740091458338844),(1687,8670969634170376511647),(1688,631421359755932194304557695135),(1689,71939757254703061325463727),(1690,127558517121227),(1691,1044959372189941918),(1692,15235530898),(1693,15168135349),(1694,4706078644048445072645948743893138),(1695,911200644558779240672947699777),(1696,1144046260170244201),(1697,127558517252303),(1699,115154353768900026979328041),(1700,140202632241327),(1702,41875225622210118322929122830229217374),(1703,1058470170803429546),(1704,1818819),(1705,8855337977571915407418),(1706,139104932921569),(1707,140754200109225),(1708,63309027034433033198929363650665185316),(1709,17181941979),(1710,1071985917353828522),(1711,13154590867),(1712,475406758186701406196835196969),(1713,111225344864161881849077833),(1715,96717644530288698296041501),(1717,1071984267951988905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19be00587d50cdd 0x29a403685211a69 0x14d463c830d0cde 0xd6c1bb837906f6) (w 0x4642e68a5d0d4a 0x1b633c83370ce2 0x241a186c0711a61 0xd6c42f45358aba)) (q (w 0x12e465a8a5d0d4a 0xbc28e811918ea 0xbc23c85f70ce2 0x1c3008a4e8abb) (w 0x3e43a98c11059e 0x126408c8d4912fa 0x27d2167c4ed0936 0x3354354466f89da))) (q (q (w 0x2dac167866f0a76 0xb3e27684990936 0x13b42508a81149d 0x19be08c82cf0972) (w 0x32741e2816f0e35 0x1a941ad837706f6 0x31d42508ab517ea 0x4642768a5d0b9a)) (q (w 0x175c55e416f8972 0x12e423f866f02de 0x153c08c82cf0942 0x94c2588ab482df) (w 0xf141e1898b0062 0x26f466080950266 0xfea129c4ed13d2 0x25fc5278c790972)))) (q (q (q (w 0xb3e2768d490232 0x126c69e80f90339 0x128425c8986833b 0x18042c88d39033a) (w 0x13b408c82cf0bae 0x2a320cec25302de 0x46464e8a5d0972 0xb3e276830d04a6)) (q (w 0x3394250806d18e9 0xb3c1e08c2908f2 0x5bc2768ab5061a 0x11ca036c19d04a6) (w 0x126c5b589690266 0x5be0ce84ed0932 0x94c03684a11501 0x1b60b784b90232))) (q (q (w 0x327207bc0f714f1 0x13b46a4897f0662 0x11e20b7c06d0bda 0x2ad4276849916d6) (w 0x676036816f0bda 0xf0c53c80990c55 0x216425d84ed0a9a 0x13b46854099956a)) (q (w 0x29e4048846884a7 0x94c04c851f1a72 0x6744a88bf50d16 0x5bc03685ed156a) (w 0x15a409a409989da 0x2ad404c806f061a 0x1b6276806d0bda 0x27a44de81390bd5))))) (q (q (q (q (w 0x157c614855d096a 0x1b4276802f01fa 0x4d623c802e8133 0x22a44758cdd1181) (w 0x277400b8931128a 0x4bc2b482bd091e 0x304464e86210fee 0x165c593847d03ee)) (q (w 0x31d425b85c10762 0x30a409a84a10976 0x3f42af85f70232 0x1a242768c45005e) (w 0x264345851d0226 0x196a036c06d198e 0x2aa45c340999752 0x147c290806a81fb))) (q (q (w 0x44e125875680d7 0x4661d4899b17a9 0x29e209ac35d039d 0x1b20b7c4390732) (w 0x49c43d406d880a 0x290c46e4127853e 0x15320cec8e310fe 0x73e42c824916b2)) (q (w 0x210a0fbc559114d 0x127a124c84716f2 0x1a2c338416f82de 0x196c07e865684a7) (w 0xa7e2b78d6a81fb 0x234445781db112d 0xb3e5bf88f6857b 0x23aa186c3df14a1)))) (q (q (q (w 0x15b42fd4377802e 0xbb4388437b8a3a 0xf7e17486c48783 0x145436282e906d9) (w 0xa344a642e98862 0xfee2a88534851b 0x238c467833911e9 0xfec584890c880b)) (q (w 0x20345a588a887f7 0x24fc0fb892e88f3 0xce446941f788f2 0x41c174447991ce) (w 0x123e29087d088fb 0x67a129c5ed04a5 0x2f9433a449982da 0x11f44ad449b8cf2))) (q (q (w 0x127e0cc8b6688fb 0x1932258c0f914f1 0x13b6176861517d6 0xaca26fc4df0f61) (w 0x296c56a415382a6 0x14d62d888f68567 0x16022a8c28b111d 0x2f44574559839a)) (q (w 0x2f445b455d918e 0x95c66d455f91c2 0x2f8c1b6459186d2 0x1622f5c2fd0472) (w 0x9c418a80b7040e 0x131c5d543158496 0x131e34886590cae 0x188619086930cb1)))))) (q (q (q (q (q (w 0x2dc1588c7301c1 0x195c20d851a8c9b 0x1aa659a8ac08cdf 0x3242388c6290739) (w 0xc64551471b809a 0x52a3a9c6590cae 0x16c45b9414b894e 0x2a8a3eac17f0aaa)) (q (w 0x402406c65b0b8e 0x13e457884430372 0x258404780c3163a 0x18e2061cc19135a) (w 0x25362b9885f8d1e 0x344a8c4cb0045 0x25a65cf80c508ce 0x2d324c3c56d0c71))) (q (q (w 0x231a4c5cb1d0972 0x22bc43e88c916aa 0x2ca451e499b919e 0x2c01049bd85ce) (w 0x8602a8057003e 0x840118c4915b9 0x4ec4b441b5836a 0x1d2a4b4c47508e2)) (q (w 0x235446488c70bb2 0x266a3a5c1730c62 0x27a635e89dd8c62 0x6f23e0c74b0f82) (w 0x13e4037818f142e 0x15c00f80670126 0xe4c1e2802300aa 0x2dac4c581b512d2)))) (q (q (q (w 0x1a4c4a6846508ce 0x1a44061803f136a 0x340c4c3867b0c7e 0x348451e40678ada) (w 0x23bc0a7847b08a6 0x244444988c511b6 0x63e4a189011256 0xf0c04b80231989)) (q (w 0x33120dac47108e6 0xf0c01184690126 0x350c27c813b08ea 0x63a0dac62b036a) (w 0x134427c8adb0f82 0x322c64f8473078a 0x147c2908c4908d2 0x19540da86290a3a))) (q (q (w 0x19c25084cb0972 0x18fc68189b50186 0x19ec34986910ada 0x231a033c94d130e) (w 0x1c2445788c91622 0x30e4ee872d0c62 0x24044628c551291 0x6d617e8c34831f)) (q (w 0x6d43e0c6311191 0x1cb4384818f04ba 0x1c240c78a7f013a 0x9724a6c09d0e5a) (w 0x2740c78a7f036a 0x19c31f827f056a 0xad404e818f0f82 0x262e033863f04fe))))) (q (q (q (q (w 0x16e425786ad1959 0x1f5c425887d119e 0xc0c3188963146a 0x68453f85010f82) (w 0x1b0a181c63f056a 0x112425786cf0b76 0x142428283430682 0x11ec0a78ae3089a)) (q (w 0x224c46288db05fa 0x240449589351222 0xc0c3fe883b10ea 0x18fc13f82b5129a) (w 0x1ec438686b500ce 0xdba181c98b0e12 0x23fc0a78345036a 0x24a444888d91186))) (q (q (w 0x19c4a683031292 0x6d631f82b504fe 0x7c1c980550045 0x11c4239808f198a) (w 0x11c200fc1b509a2 0xe4c57b80c50276 0x11a420e8023001a 0x7e00f808f88ce)) (q (w 0x128466d89e90f6d 0x30e061809d08ce 0x6d646784d51199 0xb7204cc4c30131) (w 0x26d2181cad7066a 0x139423943358ae6 0x23341a288f28893 0x24742d48916889b)))) (q (q (q (w 0x20f44a445b9922a 0x1c3657488d88d5b 0x20f6596862d1951 0xc24a6c6311291) (w 0x10b428e88250fee 0x18c447740318aca 0x277631888cc9317 0x1d24f4c6311255)) (q (w 0x27d62338075815e 0x12842b28799182e 0x314c5b58c4c942f 0x290e125862b199e) (w 0x285e2b289b5142d 0xf7a527cae71291 0x72416343df85d6 0x20f459e87c094b7))) (q (q (w 0x1edc35e8a290cc2 0x179c62080308f83 0x2a742cf842d0a3a 0x285c2b289ab0c8e) (w 0xc43e088308063 0x15944d58cfb0063 0x2dbc158827f134a 0x2bc0c587688f83)) (q (w 0x92c65f87851486 0x62e3188d3b0a3e 0x2ba40a7847b1a2d 0x18c446481b51196) (w 0xac44d286b31452 0x2dbc15787c10316 0x33ec2b289ab142e 0x269467d418b934a))))))) (q (q (q (q (q (q (w 0x13e40898030836b 0x152c09d884510b2 0x26b460c84590c32 0x26ac5328961077e) (w 0xac413f89a50aca 0x19840c589ef186e 0x133a018c1b516de 0x2a7c449411380a6)) (q (w 0xc45b782b10aca 0x6d62b28a9e8317 0x11ec2228a651221 0x24f2222c5050a0e) (w 0x274451b88ef0d66 0x53c2228761138a 0x62c0da8901126a 0x30dc50b85651356))) (q (q (w 0x11a2222c03116de 0x24f41cf851d0f3e 0x274451b83d711de 0x1b7c37189c50e8a) (w 0x2ec23d8035019e 0x11cc4888a230766 0x53c3cc896108e2 0x26ac4808935115a)) (q (w 0xabc13f8a170aca 0x1114268803116de 0x111426889890316 0x62c54f892a8317) (w 0xc64d285650062 0x13e20c5cb731779 0x107426744459536 0x193457089531886)))) (q (q (q (w 0x216c03688748c33 0x1b8e15b8b6e8dbf 0x10741ca821b00b1 0x86e026811f0a46) (w 0x26b459880c11965 0x8a611485488ed3 0x2f02154c2a915dd 0x186406f80e10d26)) (q (w 0x37e158864d016a 0x34da2a4c5a70b6d 0x119a2d3c46f0276 0x2b0a2dbc469083a) (w 0x13ac4358a1f0082 0x13ae238847509de 0x1e1631f85730d41 0x18f23cfc2b9177e))) (q (q (w 0x17e468c47858f0a 0x1194248839c8f83 0x14c0eb8bfc8923 0x1c0048a2c908b) (w 0x25dc4064005800a 0x264b5865e800f 0xaca003c0070ea5 0x11ec28542b389c6)) (q (w 0x16c45604753829e 0x21666138004901b 0x1a1c435c9bf139e 0x258457883e49357) (w 0x26fe1df856b07cb 0x92c18b8c851879 0x302c0fe8aa4942f 0xc5c32c865b0496))))) (q (q (q (q (w 0x14c08e8c06943f 0x275c0488c70823b 0x2c08e8aa700b2 0x196432d84210496) (w 0x12e450f411d862e 0x47618b865b023a 0x2a940e98ca31459 0x92c18b84b91816)) (q (w 0xd9c035862a83a7 0x30f41708a1701f2 0x92c18b805303fa 0x179408e867b0d26) (w 0x107c43b406b83a6 0x119243bc46508ce 0x2dc23349d7883e 0x275c2e84a1f92d6))) (q (q (w 0x4742f2868f143e 0x301a035c06b03a6 0xc5c4c9809105ae 0x74e035800b0496) (w 0x3134629834d1509 0x19ec34984b912fa 0x1ac006800b023a 0x1cc04a8c4e85af)) (q (w 0xd940b3836705c2 0x92c18b882900ce 0x47433d86930d22 0x1ae0e9806b05ae) (w 0x2a9a039c2ab136d 0x18e204ac65b0992 0xd8428c411d8d0a 0x114c252877083a7)))) (q (q (q (w 0xd86261865a869b 0xd9e27b84f50009 0x1672264c7350f55 0x47c267468f90de) (w 0x19de27186769053 0xa7c002497d8d12 0x264e27a84f7077e 0x250250fc68d1841)) (q (w 0x19ec0a7847f0d52 0x2464687863b11f6 0x155444f463b80da 0x15a40cf46a9922a) (w 0x290e28e8b969453 0x29d42af84a512bd 0x3bc24e455f88fe 0x257e2c2854481df))) (q (q (w 0x2a5252ec5d9127d 0x1e0c3f44a69827a 0x105459d895e94eb 0x1a3c604495f8a3a) (w 0x34da347c51d0bee 0x77c0024a799a86 0x224c2ec888a83bf 0x2dc26284669503)) (q (w 0x11d42d38470951b 0xf0c23884e10b4f 0x1bc0e04a958a3e 0x2e2c56041bf837e) (w 0x2b451641c1894a 0x2a6e35a8b18815b 0x22d454ec4530ea5 0x22fc43d88b91166)))))) (q (q (q (q (q (w 0x2af63008004956b 0x19c433a822b06be 0x2b762ff83668457 0x19d464384f70009) (w 0xd7400244f793f6 0x27ec27b8ae986be 0x2bde2098b3a95e3 0x6aa584cbe71201)) (q (w 0x120d5c2390aaa 0x19c43398a99027a 0x167420a84029647 0x92c1704b2d8b2e) (w 0x1aac1d286c49663 0x2cd63488656874b 0x33c068808b014d 0x18f42b886a08117))) (q (q (w 0x13a400240a78c7e 0x2cf65d88a9c89d3 0x2a740a784830a11 0x2d2e2b08be6967f) (w 0xacc57889fb03a5 0x74e5028c9509c6 0x2ce2159c4e709d1 0x13426340b18162)) (q (w 0x11f2026c329012a 0x1cb45288a410b4a 0xce438a871312de 0x53c1458b3c88fb) (w 0x139e35d8a9c898f 0x12114c2290a89 0x18f2274c67506b6 0x115453f415982b2)))) (q (q (q (w 0x2440878a168b4b 0x92c18b812d05c2 0x7142d288d9118e 0x18c43c6877d132e) (w 0x1e3c2c7852d02ea 0x43e2d0855514be 0x212c40983df12b5 0x28dc08781c90592)) (q (w 0x120426d8483090e 0x265c3c18719138a 0x1e2c3dc86670852 0x1e243aa84090c62) (w 0x1e3c2c7878d0efa 0x43e2d0855514be 0x26ca042c6870109 0x8e430288b50ac2))) (q (q (w 0x258422185a68907 0x225a243c56b077e 0x136e45788d10f8e 0x169e339813d0ce1) (w 0x28b2333c99b11b5 0x159442f409b8136 0x1c565cf84688d77 0x11c423a89690276)) (q (w 0x1ee605487a08f17 0x1f1e43f847b11c5 0x32020acc6bb02b1 0x32ec114485f87de) (w 0x19ec578424f849e 0x343468288b292d3 0x11d409d8ab89337 0x3c00683b708e2))))) (q (q (q (q (w 0x45c65b85169367 0x1aec3488aa30cb6 0x17f42ff8004822f 0x17f62d1834c8a2f) (w 0x22444948a9d121d 0x225250bc94111fe 0x226a55cc8b30542 0x2ae655c829b052e)) (q (w 0x2ae444084f310f5 0x2ae6097851889e7 0x146259cc631112d 0x556038815509ca) (w 0x1ec2192c6930649 0x331a28cc9650faa 0x146449047d58cf6 0x27bc34189e8967b))) (q (q (w 0x146446849e9924a 0x1a4435d81d2969b 0x16841868b7e83a7 0x28b2186c5610472) (w 0xc3448883ab0966 0x2d1449a8773115a 0x119458e803701f6 0x12e403688c51256)) (q (w 0x2d566ad869105ae 0x2ce42ec84550a01 0x22542d288ba9673 0xe4c53c856d1672) (w 0x12cc3b38a2d0a3e 0xb5c07d8b550bb2 0x12e4232803701f2 0x16964b38942806f)))) (q (q (q (w 0xdc35d8b3980da 0xdc0b9893c806f 0x1445bf403780da 0x27447b8ce302fe) (w 0x22cc03384671136 0x23e435d88fb05ae 0xc4403680371202 0xde25c8bff0972)) (q (w 0x46c102826d0655 0xde01b8d1280a3 0x8ca102c3c31021 0x28b2119c0551552) (w 0x2442136c51f0a42 0x240449588ad161a 0xc465498b4a85af 0x18a4127c24d049d))) (q (q (w 0x3403880f69023 0x121c4fc40f789de 0x2aa60608bf889df 0x7c26e84b516ad) (w 0x30e43b9856d00da 0x13740cd810089bb 0x9b407b80048203 0x115c22c86a081ef)) (q (w 0xef42a581b907ce 0x4fe1b1813e8373 0x4040dc80f709dd 0x15b431c806d09ba) (w 0x4065ee82b5006e 0x1ab44b141b9890e 0x13721b1c901118a 0x17bc07b41b98372)))))))) (q (q (q (q (q (q (q (w 0x12d457f40f78be2 0x3dc3508b8119e6 0x18e415a81010372 0xdc0368c3917ba) (w 0x232207bc7730ada 0x266c43e88af052e 0x221c14288ce8203 0x35043a78a448373)) (q (w 0xf9e49e89351292 0x18e431f82b50d41 0x116605a8bb888af 0x12c0f484d7169d) (w 0x1cec39e86fd0d9e 0x242c2ba81ea890f 0x17be5da890a89bb 0x1bf40bc81e90b01))) (q (q (w 0x54442f8701125e 0xdcc0f983430682 0x293442680a30e7e 0x23541ff814f05fa) (w 0xae415a888d11f6 0x137449b85ef04fe 0x1edc38487810d7a 0x129456087b10f66)) (q (w 0x68412b806d1232 0x1376434882f0fe2 0x26b22f7c06708ad 0x284c08e89bf01ae) (w 0x35e00b893f0ad6 0x250445f847f09b9 0x4740338c39124a 0x24fc2b580d703d6)))) (q (q (q (w 0x1f3206bc3c7002e 0xbf451a81eb93fe 0x16922f8c4a509bb 0x99451a40d781ae) (w 0x14dc05f847484cb 0x280412d426d84da 0x443e085cc8e77 0x11d45d984910c46)) (q (w 0x12cc5d08cbb1aa2 0x9b44db8aa9133a 0x1bd2248c2b70c7e 0xac462180df0a22) (w 0x2fe05f8caa8a23 0x1bd62b589ad09de 0xbf439d8b5f114d 0xa043428925094a))) (q (q (w 0x1b448c868711f6 0x22fc46a89410b4a 0x1cf631c8d031a52 0x1cf43a7c67b0c71) (w 0x584054473d8b4a 0x1afc6af8a2d0f42 0xe7c1d383a30b56 0x2bec29789c90e0a)) (q (w 0xcdc53e88fb02fe 0x2e8c45f89371512 0x331c31584f711d2 0x1fc433d89691422) (w 0x242c46a8869105e 0x1bd42d2806d1232 0x229c497826d0a9e 0x23a22d5c73d0ada))))) (q (q (q (q (w 0x1ddc38789a115e2 0x24dc141817f132a 0x23545088cc7117e 0x229c497854f0b4a) (w 0x16ac4a0873d0ada 0x1f060bf82648f43 0x22fa3e6cd3b117e 0x1ec43848afb01be)) (q (w 0x12943e688e91936 0x1a1447d89250512 0x16ac4a087a10d0e 0x9b449788a7003a) (w 0x1b448c873d0ada 0x37e46a86f50b4a 0x12e458e80b30011 0x133455345ab806e))) (q (q (w 0x2a9432b473d8cb6 0x1e8639e831912ee 0x16523e0c2890f81 0x1f365b587f31826) (w 0x74288c5111421 0xd2e059834a92ef 0x1a3e28e87bb0d1d 0x28b23e3c7c711bd)) (q (w 0x24623fbc7f71036 0x223447d85b503fe 0x16d64a0892511d2 0x220444d828f1191) (w 0xce40ff48099012 0x294c52f88f09337 0x23fc0a78890933b 0x2ab452849c99252)))) (q (q (q (w 0xd9c68f800493ff 0x29f657984709403 0x2a9e44b8b0d1195 0x233447984df0c9d) (w 0x223226fc8b7123a 0x2fac52a464f81be 0x31600580c4911b 0x3fa005c00b01fd)) (q (w 0x224516400d801a 0x2460488a2c8113 0x28b204bc0971459 0x3ec51640938126) (w 0x2ae0558a2c81f7 0x28b207ac0f51459 0x2bc51640f181e2 0x3fe25f8036815f))) (q (q (w 0x1a225fc5f714c5 0x17dc347406981ea 0x1a3e60b8cf081eb 0x17aa4dec2811379) (w 0x176408745eb852a 0x28b60808d58821f 0x295649484531281 0x11c2531c67b0ce5)) (q (w 0x2e605c843309c2 0x296a219c13b0bf1 0x1abc35586d30612 0x2f438e894e8613) (w 0x147c2908c8a8bf3 0x14ac0bc83a48d57 0x1364630471d8a5a 0xf94287847089b3)))))) (q (q (q (q (q (w 0x2814532856b077e 0x276452dc03d0a1f 0xdde0e9837693b3 0x141426a8a9f11dd) (w 0x12943b9887f029e 0x23ac2b687b50d6a 0x1b467e4a65802e 0x299469587c69553)) (q (w 0x23ac27d8aa911c2 0x1e9c3a94a65802e 0x1dcc477887f00da 0x23a422988c70c62) (w 0x23ac3da86b514ca 0x22c44768963002e 0xec5b547a791be 0xcac00882010386))) (q (q (w 0x2c74670896b00a2 0xdc2d584b91a26 0x30a028c34b0572 0x19042b981011346) (w 0xca2061cd2b066a 0x56238dc73d0e36 0x26c42384aa98d0a 0x203435c8a9c9363)) (q (w 0x82408b896a8d73 0x239c04a8aa1166a 0x1a440e988ef0eaa 0x22c446e851911da) (w 0x305c31541179132 0x1d562b584ee83a7 0x1814579c56d0bdd 0x2c7601e89be95ff)))) (q (q (q (w 0x1f225a7c6050342 0x303432d4b558ac2 0x1294476867b0cae 0x238c250806d11c2) (w 0x23b232dc8c71316 0x2c7c47385b10d32 0x45c385897b16fe 0x119404e839f04be)) (q (w 0x1284458875d08ce 0x153c50289a511d2 0x226431e827f11ca 0x45e32d86390ada) (w 0x4c405cc4170171 0x1a665e18465151a 0x18e42b6811712ee 0x196c4d284a1140a))) (q (q (w 0x2a3641280ae822f 0x231c08b86851315 0x1a440ac41178cb6 0x2c7e150839a8cb7) (w 0x2d5e4638bf71315 0x237411c8a6709cd 0x33f433d868711da 0x23a443f81170ac2)) (q (w 0x2d5c47188df16de 0x30e444c4b579426 0xe6a5abc63d16ae 0x280c35e80cf0db2) (w 0x2a743b1876b0b1a 0x237c6a987c7006a 0x45c3028239137e 0x21fc471814f1132))))) (q (q (q (q (w 0x1aec01888ec8db3 0x9fc46386d911d2 0xaac46e82af186e 0x50c1b846d996ae) (w 0x1a1433b47c78686 0x19de2eb8337107a 0x102e08b840b10a9 0xd44ad81950735)) (q (w 0x7e420583010d8a 0x52421387c70cee 0x25bc35e8ce70f92 0x1ecc3db858f1406) (w 0x299c2aa89c70f62 0x1f6c427881711ca 0x13ec43f88c7022e 0x226446e88e90472))) (q (q (w 0xaac157827f11da 0x65636c89a516ae 0x2384473810f11c9 0x261419488ef107a) (w 0x22642618aa90d22 0x2d5c15588dd055e 0x65436c89a511d2 0x6561288976821f)) (q (w 0x2392087c10f0ee6 0xc0608b81f98f82 0xc0447683771315 0x1dcc44c810f1162) (w 0x239a180c8dd118e 0x19ec472830d198e 0x1aec474883111de 0x1dcc44c810f1162)))) (q (q (q (w 0xc0447188dd11be 0x7e60fc88ec8603 0x231c08b88dd0602 0x1dcc44c810f1162) (w 0xc045d1898a8603 0x19ec4c54301918e 0x7e41808a05118e 0x231c1808c5b11ba)) (q (w 0x226408788b1022e 0x1c1c32341f98ee6 0x22c447685b1022e 0x239444c8555021e) (w 0xdde15a8bdc8603 0x1e7447443018602 0xfac04643018602 0x1c8c37486a70d96))) (q (q (w 0x28c04f83070e3e 0x231c0c9825b04be 0xa6c3ed884f102e 0x6bc0d982351162) (w 0x1ddc39a86fb0e1e 0x23943ae8b7f0eda 0x354c44c80350536 0x273447088e711be)) (q (w 0x3fc58188e9140a 0xc0432286bb0d26 0x43c458811706d2 0x2d3a04fc1f910fe) (w 0x1c9446f856b1aaa 0x27c46e86bb11d2 0x64e37d81f910fe 0x64c4768b0504b5))))))) (q (q (q (q (q (q (w 0x27c46e82970e1e 0x43c45881f910fe 0x45c2c888ec8327 0x27c46e810f1162) (w 0x2a744df88de8603 0x7e443f811711c6 0x1aec474809f11ba 0x1edc3b583010cb6)) (q (w 0xf444c81f90326 0x64e087875d03f2 0x2994533430180ce 0x2582183c8ed0f4e) (w 0x2bac4ea83eb89a2 0x2b3c0c08c9311d2 0x231c516883d0686 0x6745718211060e))) (q (q (w 0x1edc38486b50d7a 0x238c2c887b10f6a 0xa5c08b87db102e 0x23940fc887f11ba) (w 0x23b458281931162 0x27e04f810f0602 0x15b404f811d19f9 0xadc31f409f8326)) (q (w 0xf941bb803c821f 0x45e50283bf0d3e 0x318a0c9c6911409 0x1074011419d89a2) (w 0x335c099800c83f3 0x34099800a801b 0x4ce34e8b0a801b 0xc062d785a91a59)))) (q (q (q (w 0x11c406080bf14f1 0x130423340bf88ea 0x1ab4318870c860f 0x200c35d89ef0d06) (w 0x109e2f6897e8817 0x1f9a2c8c2b30ce1 0x102e32280170816 0x1a0c11584351645)) (q (w 0x34545e388588457 0x16be0a085068b53 0x15cc19a8d2b003d 0x19de0088cf2803f) (w 0x4c36ccbc71401 0x314432546e98d06 0x1c7e20e8c488e1b 0x22d2391c2ad08b1))) (q (q (w 0x241c44e88f103ea 0x22bc2ad81f48ebb 0xae415888c9112e 0x102c4658b6f056e) (w 0xa6444b47a791a2 0x258a14cc2b90562 0x225c45782fd03d6 0x23245b782b90562)) (q (w 0x102c46887a717b2 0x1e9e01882ba83d7 0x3b436783ef131d 0x158c07b8779119a) (w 0x212c46988d10c66 0xd1c1a481a11026 0x181434d88cf15c6 0x1af41e382fd10fa))))) (q (q (q (q (w 0x22bc46489630f6e 0x236c4f7840b055e 0x3b60f587a71926 0x141405d84d108e5) (w 0xd1e2c686b5019e 0x2edc3d887b507a6 0x11ec0a784a51582 0x269407b88cf119a)) (q (w 0xabc45780ed1196 0x21f4205827f0f4e 0x18fa076c8c903d6 0x1562076c0ed0a9e) (w 0x1a9c38e838f147e 0x1c0438182110dfa 0x5e4571808706e6 0x1e0435e852b1736))) (q (q (w 0x1edc2c7870916e6 0x255c4b187b10f66 0x233a043c2fd029e 0xabc45780871346) (w 0x181420581a10ae6 0x1f5c42588d311a2 0x23240f5887d1026 0x1e9c5b7827f01da)) (q (w 0x21e3ce81eb16de 0x22ba076c68515a9 0x84667c887b051e 0x1ce21a4c0d90cdd) (w 0x16c4632438f999a 0x4762b5811c8ab3 0x2ae22b1c6850aad 0x3b4159800500e2)))) (q (q (q (w 0x1a142f686030c02 0xbba076c11d0ac6 0x1c2435e87ff0c62 0x24d208ec7b10f6e) (w 0x27942d882ef8a02 0x20f44008b05023a 0x47613f80df013e 0x2a542b1c51d1741)) (q (w 0xf9a337c47f0c03 0x22b417e817f0c02 0x23221f3c901118a 0x28741f386310532) (w 0x340c08e866f05de 0x3b44e18d550c7e 0x4760768d551002 0x231414cc5191159))) (q (q (w 0x200406f8901126a 0xa8c46442ef81da 0x2004177863111a2 0x3b408e854f01be) (w 0x47608e8b910ada 0x36428d80b908c9 0x18f43488b770986 0x252a05cc11d0d22)) (q (w 0x310c4a9850d0982 0x2e605c8a111a52 0x14dc06cc3c303a5 0x8c03a8468823b) (w 0x27d454a8c170982 0x1d608e8a95182e 0x13942868b9f08cd 0x2e403a847108ea)))))) (q (q (q (q (q (w 0x33b4011846880eb 0x11d427282a3973e 0x130408e82ef88e2 0x2e403a86390d32) (w 0x1f1453f88c480eb 0x24c31543e79002 0x1fec29b83c31082 0x146e31c80750172)) (q (w 0x236c46284511285 0x492228c949126a 0x22b2092c9670c62 0x20041f3812508a2) (w 0xdfc32e8ba1013e 0x105c2b685370262 0x2d646098055058a 0x146c1cf839308c6))) (q (q (w 0x1d405c80ed013a 0x18f413f86390a9e 0x327a162c639170a 0xc1a1bfcba71082) (w 0x11d427282ef173e 0xb1605c82c508e2 0x240449a82991285 0x13945cf42999292)) (q (w 0x2e4233847108ea 0x27c09287c485df 0x18fc29b8ba11002 0x27434880ed0576) (w 0x13cc232839308ce 0x2312092ca7f0d3e 0x1a7c09283078532 0x1d4162869101da)))) (q (q (q (w 0x2312092c2ef0172 0x23fa1f3c9490f8a 0x27144f288c31622 0x1d2c3df87bd0e12) (w 0xac16f809f07ce 0x40423f81bd17e6 0x4942b6837b0336 0x11cc22484d1195e)) (q (w 0x8431388411916 0xe4c011805500ae 0x119c04e8b4505de 0x2e401f80ed08ca) (w 0x1d416286910d3e 0x2e4c5c184688043 0x1304262847308e2 0x1d416280210a1a))) (q (q (w 0x129427340218172 0x22ec33d88c30b62 0x22e403688b70c7a 0x158464c88bf01da) (w 0x22d464c88bf0472 0x2a0c43d88b31426 0x7c415d88af112a 0x19cc1ae83668057)) (q (w 0xdfc23440758ce2 0xf641cf83b30ff6 0x28c0a2885e8173 0x2b22092c0cd019e) (w 0x183430b81ef0426 0x23ec65e88b2837b 0x179c2cb42c591f2 0x135458c85a485df))))) (q (q (q (q (w 0x139467643e78ec6 0x1a20bc47108ea 0x256462c40078d22 0x112623f89371282) (w 0x9340f2822315a5 0x224c137820b08f6 0xc7411682ab141a 0x207c52882d715c2)) (q (w 0x5d40bf896f0d6a 0x114c37087b30f6a 0x19dc63a8b2f146e 0x153c23f85cd0942) (w 0x3dc45680371292 0x15ac4888a21127a 0x11920f2c06d1286 0x79401b85cd0022))) (q (q (w 0x88e2b5802083cb 0x23e2126c4d70a0d 0x24b44cc89170d72 0xac43268458863b) (w 0x2d5222cc01d08a3 0x2034231c453155a 0x131644488851106 0x5f45758343154d)) (q (w 0x31643e48c890292 0x1edc2c7896f0d7a 0x241c40687b10f66 0x139c40e89030fbe) (w 0x8e422c84c50542 0x131626b89a888b3 0x1ad44408b19162e 0x1ec43da84510e86)))) (q (q (q (w 0x214c40c880d08a6 0x116447b88f311e2 0x1b6c0454459803a 0x1e342c689c50b76) (w 0x53c01a847b0f1e 0x22142298b550542 0x1f8c4798903122a 0x12bc256845110b6)) (q (w 0x95c00e8459094a 0x128c01487a488b3 0x322427e817d094e 0x35344488725142e) (w 0x280c3a186b50d7a 0x1e3c3ca879708a2 0x243c47f845316aa 0x1fe4438891d1266))) (q (q (w 0xa623f801d08b2 0x114435a8a9d10f1 0x226c252880d0f6a 0x22ac44f889d1146) (w 0x22a014c01d0052 0x1b1436e895b0286 0x13960be83cd0d62 0x1af462c87c90292)) (q (w 0x1edc2c7858d12de 0x28dc1d387b10f66 0xd4150823910aa 0x14ac27287c88293) (w 0x163c2c6896f18b2 0xd415087b10f66 0x14ac1e6808a89cb 0x233a045c58f0b1a))))))))) (q (q (q (q (q (q (q (q (w 0x15b445082a10f8e 0x1cbc0458720879b 0x256c0a183cd0e5a 0xbfc35886c50dba) (w 0x12ac25484e5148a 0x153c15080350292 0x208c3f2885d04ae 0x228411c89211226)) (q (w 0x1144443408b8ada 0x24a448288f50116 0x153c2ed85dd0052 0x11fc2b5856d003a) (w 0x1ec41a387b48053 0xd423d8ac1094a 0x23ec49282a1029e 0x250448588a71232))) (q (q (w 0x27fc335408b8c9e 0xc3446141438eba 0x50c0a4c933121e 0x2f6c45941438472) (w 0x50c47b88ff11e2 0x23cc25288fe8287 0x245418688b685ff 0x5241a3c75d094a)) (q (w 0x5720a4c14305fe 0x25bc2348aa7013a 0x2b0451987b3073e 0x228c44d8895094a) (w 0xf360a488ab113e 0x248447a85191171 0xa41e689291142 0x15b42b5854f0116)))) (q (q (q (w 0x114c6a3402988fe 0x245c47c8923101a 0x24ec4968909114a 0x15ac2a78029126e) (w 0xa6111847f0ada 0x11ec58b81291351 0x254c0d381a51126 0x25bc35a881f14a2)) (q (w 0xe7c0bf858d0e86 0x114c3d887b30f6a 0x2cbc51b85cb0dc2 0x176c2ee802115ce) (w 0x20ec43a88ad1222 0x15ac2b6854f1286 0x1b42094ca2108fe 0x1ad461584d90296))) (q (q (w 0x11243da858f02fa 0x2b0426a847b07ce 0x288423f8b2f094a 0x8443487f1105e) (w 0x193c48588a71232 0x4a42ec85e10bbe 0x4a62b6856b0a9e 0x2afc1c684c50769)) (q (w 0xf645908b071632 0x1ec43da87430d6a 0xd422984a50cd6 0x69634386708297) (w 0xd9a0d3c29b191d 0x175c34381a51842 0x230a094c0290252 0x24cc2c78b7f151e))))) (q (q (q (q (w 0xe9c36341a59156 0x2c8458b838d947e 0x2c4c3bb87410e1e 0x230c3af821116fe) (w 0x21c43fc8549151e 0x11ec04f88ab1266 0x3b44948ba31122 0x21452a81a50f1e)) (q (w 0x243c3ad85db01da 0x153c2eb81291282 0x4a6014856d0ad6 0x191c26a8a9b0f69) (w 0x2f0c49143b5894a 0x2424547893d076a 0x248a1e6c937122e 0x21449e83b50042))) (q (q (w 0x22f414d87ef013e 0x245c48485d7079a 0x30121dac937125a 0x234c45e809d0506) (w 0x141c0a0851101c2 0x1ec43da87090d6a 0x2664518864709aa 0x7449e8b91165e)) (q (w 0xadc4968917114a 0x22941da888b1746 0x15ac01481291276 0x22f2014c47f0ada) (w 0x163c4528ae114de 0x2c62094c6470f62 0x1ad40948a810cc6 0x1b449e86470f6a)))) (q (q (q (w 0x11fc2a78cc3126e 0x15ac48485cd0022 0x1b4510893b0ada 0x19dc49141298052) (w 0x4a601485cd0252 0x4a42ec8b390051 0xb5a014c02903ca 0xf643a1878f00e6)) (q (w 0x1e2c01a847b0766 0x22b400e85111126 0x2d02094c91108a6 0x224c3c5803508f6) (w 0x1dd448087470daa 0x4a44628b7f061a 0x244422985a1115a 0xa42a78b2f0253))) (q (q (w 0x250c510856b0ada 0xe320f2c223127a 0x1c3c5908b1702f6 0x2dfc3ba87770e8e) (w 0x36a0bdc47b08a6 0x18f206dc1150156 0x226a111c0df0576 0x97412f82e702fe)) (q (w 0x294454987c284bf 0x228c47b83dd05ce 0x2dfc58688f885af 0x202c3dc889a871b) (w 0x9241d183a7071a 0x1bdc35f8a750a56 0x1c2c382897b12de 0x23d212fc2d704be)))))) (q (q (q (q (q (w 0x2284491892103b6 0x234c15e88c885af 0x23e42d0825e857b 0x97a1c6c8f711e6) (w 0x2c3c1b6889f0c0e 0xb5c1c682e71652 0xcdc07680370a9e 0x79c04f85d714c6)) (q (w 0xa433d80fd154a 0xb5e42f848884bf 0x1e340a681470e6e 0x8e42298b550f22) (w 0x3404423880f1166 0x22f444a88b9116e 0x58415e825f0fa6 0x11bc23480db013a))) (q (q (w 0x9b42a681cf0786 0x18f40f3827f0576 0x12841118aa50996 0x3b401b854f01fa) (w 0x15b400e84d10b4e 0x1d404f84f50ad6 0x89c611820d0cf6 0x794531897506ce)) (q (w 0x1e2a07ec0290bae 0x3f40b0ca11023a 0xa40f2867b0ad6 0x76c0b088b481fb) (w 0x242444e890711e2 0x27c61180fd1216 0x15b42b5807506ce 0x175c0f289750cf6)))) (q (q (q (w 0xd2418d40298052 0x2641b0815908da 0x266348863d0986 0x259a07ec1730051) (w 0xa601480fd0bb2 0x5ca07ec6930c71 0x2bc24741598bb2 0x5ce155863e82c3)) (q (w 0x73e28f8521015d 0x229a0acc15912cd 0xaac68741e5932a 0x271451b892e841b) (w 0x2464252872b0447 0xa43a7894100da 0x5644a180ed124a 0xabc0454227926e))) (q (q (w 0x242c23d847f0c76 0x2504252820d01ae 0x3b449280290e9e 0x5644a1806d1232) (w 0x1e1c2f1408b8c9e 0x22c26984d700c2 0x1b448c8869105e 0xa2c11383710426)) (q (w 0x3b4492814f11aa 0x250c10688fb0c9e 0x26fa045c02902b2 0x11ec31f890b186e) (w 0x83447d814f0a0a 0x35e32780ed124a 0x134406b82230ec1 0x129404583370cf2))))) (q (q (q (q (w 0x1b448c80ed124a 0x175c49b874f1282 0x22e01481591286 0xb5a06bc6870c71) (w 0x1af433c81f309a2 0xcdc1a083430e6a 0x1cec38687ab0f6e 0xbf40a78a350146)) (q (w 0xa1406b88fb07fe 0x21a43f8882f11aa 0x3b449284a50c9e 0x250445f806d1232) (w 0x250c04585d70e9e 0x22e014893702b2 0x182c33c84d10a0d 0x53c39f8373066e))) (q (q (w 0x258206bc5d705fa 0x35c478820d9326 0x1edc35a86bd0576 0x31c2eb866b0f6a) (w 0xa431f827f0116 0x25844c98b1c8447 0x3b42eb8223116a 0x1af406b4223818e)) (q (w 0x89e3da87b70d6a 0x9fc45e88f9146a 0xa423d863f0446 0xa5c113425f8116) (w 0x89e45e88f9146a 0x218a06bc29701ad 0x134433c8471078a 0x1af406b82231632)))) (q (q (q (w 0x19ac3da87b70d6a 0x22c25282270bae 0x2ad41f5850481af 0x312c3b0422381da) (w 0x35c459814f0446 0x22c063825f044e 0x15840a140d7894a 0x1dcc37a8895116a)) (q (w 0x22c43d88bd15ca 0x2e82111c0d7094a 0x97e01485d7040a 0x154c5288175181d) (w 0x220c01f82bb0dc2 0x7406d42bd9112 0x18fc23f82bd0ee6 0x11bc12f85210a82))) (q (q (w 0xf141df80051a92 0x1ecc4b780d70116 0x88c07684a5146a 0x175c014897f040a) (w 0x13441c382e281af 0x1cd46a4835d0442 0x11c206dcb330f56 0x35c2a580db06ce)) (q (w 0x28d42eb8029040a 0x266206bc223094a 0x1d3a06dca350e72 0x88e0ac893d0052) (w 0x88c49d880d1259 0x245c045872b138a 0x24f4076892300da 0xc74484422382b2))))))) (q (q (q (q (q (q (w 0xcdc531893b13b2 0x229411c822316da 0x1b447c85d7055e 0x56449e80ed1246) (w 0x89a12fc88b0116 0x222c491806d1332 0xcdc5a9809e844f 0x24ec53189690446)) (q (w 0x222c12f88bd044e 0x3b449188f90bae 0x88e0458159127a 0x266406b84790bd5) (w 0x229445e874f1276 0x248c11182b90562 0x23e403680ed122e 0x22c0ac8029127a))) (q (q (w 0x157423188ca8447 0x89e04f8339112e 0x227c2b083470285 0xae437a80d71206) (w 0x22c2d1806d0562 0x2a4c24140d78446 0x168c11c838f06da 0xc241d0840e8287)) (q (w 0x3ac07385150d7e 0x1eac2bd81cb0246 0x332c38682a90f66 0x129422987391432) (w 0x227c44e8897112a 0x50c3e788431016 0x35c04f8b05044e 0xae437a85db04fe)))) (q (q (q (w 0x168c076806d0562 0x228206bc2230116 0x22c06b88b9167a 0x35e07682b10572) (w 0x230c455830d1265 0x22c06b8929121e 0x1bd415c82b10446 0x15840a440d781da)) (q (w 0x23d4478889b0b46 0x1b407680d711fe 0xae415882230116 0xae40ac83070dea) (w 0xc3449a40d78562 0x23144808911115a 0x35c6aa874f165e 0x56437a82b90562))) (q (q (w 0x35e11180290116 0x244418685ef1159 0x35540338b1c8287 0x2cbc0a18a208293) (w 0x88c04588c51202 0x56406b81491aaa 0x50e014874f0052 0x244451381291441)) (q (w 0x50c157874f165e 0x5640148d550292 0x4a606b82230116 0x119a0a1c6a10c71) (w 0x26b44b086ab0a1a 0x18e401089f90293 0x4a401485d70286 0x7e60fc8468844f))))) (q (q (q (q (w 0x175c1028b5d08ce 0x11f413e425f8052 0x21e468482390ac2 0x1f2c403888310fa) (w 0xaa6443883f1102 0x1cb45778c891251 0x8e419c827d0e26 0x12942b084e6857b)) (q (w 0x233454888cf1196 0xaf611c82bd11b2 0xbb42528339098d 0x227c44e88a1112e) (w 0x116215ec2bd1156 0x23c444d85a30ac2 0xaa415e88ff11ea 0x97c64581990576))) (q (q (w 0x176c2ee827f0176 0x1b406b808b0446 0x6445ae812901da 0x8145d0809f0a8e) (w 0x88e11380290bae 0x18ac0cd8c170575 0x151c111847306ce 0x89c06b85d7040a)) (q (w 0x26fc01142238052 0x11a40cd841d007a 0x11c464f836708ce 0x97e29080ed0a82) (w 0xaa6233871f08d1 0x157a15ec2c511fd 0xb1623f87c5111a 0x272446189bd11b1)))) (q (q (q (w 0xc0c04f82bd058a 0x322c05784730cda 0xefc154809d0122 0x18a4290825f0a96) (w 0x175c10286390446 0x1b406b827f0052 0x18fc094822701da 0x2a7444540d78052)) (q (w 0x4a647c89091246 0x270a111c0290c7d 0x13aa113c0d70052 0x27c48f83d90766) (w 0x114c01a814b0e82 0x176c1a9847b0fde 0x2314456847f0bba 0x244459789491126))) (q (q (w 0x1a4c1c0893d1442 0x287411386390d0e 0xadc15582b5022e 0xa406b822304fe) (w 0x582014c08b02b2 0x22e31485210a3e 0x291a06bc0af04e1 0x3445908a9d013a)) (q (w 0x114c37287470d6a 0xd42b0814f08f6 0x306c46241598542 0x1cc20b0c8ad1202) (w 0x26fc644891102b2 0x34a461b883d1126 0x250c31f816100d6 0x58645689011256)))))) (q (q (q (q (q (w 0x158458481590f29 0x24ac4a189bf1222 0x17bc0b042239202 0x3f649e802901fa) (w 0x231422882231125 0x24f40148901061a 0x24d42b6801d115a 0x250c07e856b1222)) (q (w 0x1cc46241619256 0x22b44a1858f16fe 0x4bc1be815a8447 0xaac19083850716) (w 0xecc23a412f8d26 0x1d1c09283d90176 0xa6c5bf87750dca 0x8bc11a812f118a))) (q (q (w 0x1e3c3c48611045a 0x11ec01a82230efe 0x5843498b011126 0x244449a84530b42) (w 0x153c2b6856b115a 0x24f44a1802901fa 0x24ac43a87fd1076 0x1e8a07ec037123e)) (q (w 0x40f482c302e6 0x240437f874d07e6 0x2aac365804b0896 0x265c5b08cd90c1a) (w 0x278c3bd878d1322 0xe7c008852b0eda 0x3dc456855508ca 0x247c25084af095a)))) (q (q (q (w 0x24d42e6880d146e 0x24ac43a87fd0052 0x250c07e89490b46 0x284432d8001927a) (w 0x22b2008c0010d22 0x2e445df890103b6 0x231404c865b013e 0x24d400086910022)) (q (w 0x82008c93d1286 0x1ce4480869f140a 0x24f44a18001118a 0x1e32025c0111292) (w 0x34fc2aa809986a6 0x24d42d08029115a 0x25244808943127a 0x45e18c390022))) (q (q (w 0xd3449540018096 0x350403380211292 0x168448f8bb51222 0x250c014893501ee) (w 0x2402008c2af127a 0x24aa025c94314be 0x3f2092c94314a6 0x4be07e80210326)) (q (w 0x112c08c84870751 0x24ac0928cd90c1a 0x1eb404f81c91786 0x5d40bb817d0812) (w 0x25240258c59106a 0x265c3c48555025e 0x4445689350b42 0x20ec49e89430052))))) (q (q (q (q (w 0x1ec42c788750ffa 0x1cd43d9878112de 0x24d2008c0010f56 0x1ec42c7804b96fe) (w 0x231449e89430002 0x15d42f741198022 0x49208cc119115a 0xa408c89111a82)) (q (w 0x168c00087b312de 0x46649e89431292 0x274233850d12c1 0xa5c14c8d57031e) (w 0x231437a88931202 0x4be34f8a04824b 0x1ec43848021024a 0x46608c80110002))) (q (q (w 0x196a025c04b1159 0x46407e8691177e 0x163c49e89430096 0x4446280010f62) (w 0x227c2d88bf08003 0x100a008c91d11e6 0x12e2cb859b087a 0x315c462825113b1)) (q (w 0xa64321811681fb 0x3f462b856b1aaa 0x3f4302802081fb 0x3f44d2894281fb) (w 0x1aec018894881fb 0x2dbc3ce82ba8233 0x134458c41258232 0x27406680bb08e6)))) (q (q (q (w 0x1d941e1802308d2 0xf643a487450dce 0xecc092894308a6 0xd407e892b08f6) (w 0x224c46d828f1222 0xa8a092c8ad1446 0x56e23884750276 0x4942508b8308c9)) (q (w 0xc94527412582b6 0x428e8ba118ce 0x3440a789010f3a 0x2741eb87490dce) (w 0x119c1cf8b6b0726 0x224c23d84a108ca 0x5861d9892b1222 0x13443ce8b191285))) (q (q (w 0x2ec0a784731202 0x1b9c3b280cd01a2 0x119c3a48745013a 0x11ec1cf841d07ae) (w 0xecc49589111126 0x114c52c880c819b 0x1f0401888c482ef 0x5dc4a1879d1202)) (q (w 0x132c25b8949123e 0xecc0b080cd08ca 0xd407e892b08f6 0x224c46d828f1222) (w 0x4944568a23126a 0x4ec5cf85b6819b 0x494066847108ea 0x1374149852e819b)))))))) (q (q (q (q (q (q (w 0xbf449a8a2302fe 0x144446288db115a 0x1112092c01d019a 0x11d42eb813b0fe6) (w 0x247c1e1834d08e2 0x1fbc04f84911742 0x250c00089350b62 0x43c371854f04da)) (q (w 0x24ac32281251202 0x236c141891101fa 0x33428888c5115a 0x2cc4b54125803a) (w 0x4540ef80e1179a 0x11d4114813b0c6e 0x2e845a883c308e2 0x38628e86d50f42))) (q (q (w 0x27c08ac83d0b15 0x3f449a817f01c2 0x144446288db0506 0x1aec4a182390002) (w 0x252445686d51202 0x33600e80cd024a 0x14b207ec1590df1 0x4962d8817f0eea)) (q (w 0x27620b0cb9d182d 0x5de06682510232 0x8a431583b91665 0x428e80cd0ad6) (w 0x28141bc83811576 0x25243f7809f1426 0x231414d8935019a 0x44a188ad02ee)))) (q (q (q (w 0x325c4498001191a 0x3342b5810f019a 0x428e8754821f 0x2f2a0bec0cd0003) (w 0x3340be81db8a3a 0x14c41e88262819b 0xd8c3d8858f0e12 0x24d40bf80cd0d5a)) (q (w 0x252417e88ad052a 0x43c480817d0d76 0x12a066c177118a 0x11a2087c00f0a4a) (w 0x100404d41778156 0x3be08f811b01de 0x5f6527864b1291 0x3120c1c6ef0305))) (q (q (w 0x7a64b089ad0276 0x88e22584d30a05 0x89e3b38a850939 0x4fa117c6410199) (w 0x348c24a8005012e 0x29ec0af85fb0c56 0x14743dd8cb50fb2 0x8bc3b985c3164e)) (q (w 0x12ec25a80f70bce 0x1b4066857318ea 0x12d457980cc812f 0x4ca04bc06d012e) (w 0x16c4430413384fe 0x4fe43489c5017a 0x26843208b431085 0x21b44f5813f0266))))) (q (q (q (q (w 0x26f44254133802e 0x28d42508467013a 0x4cc429807b138a 0x1b2c4b281828267) (w 0xa5c00c81650c9e 0x4fe12e8261052a 0x253c09f809d08bd 0x7b409982f313d6)) (q (w 0x1c6419f8a0b0206 0x27144b18a35081a 0x4fe28e82ee8207 0x18fc233827f1589) (w 0x40c09f840a82bf 0xcfc2cf894f038a 0x40e38c89c512c6 0x249438b8b391231))) (q (q (w 0x27141798501026e 0x23243208896826f 0x596081817f0c62 0x27ac0b28c6b04c1) (w 0xbcc32584a1026e 0xd3c4684165938a 0x5943f485bd03da 0x4cc38c840b0af2)) (q (w 0x103456881370c0a 0x2714179864b017a 0x5fc32088a082cb 0x7b614188ce8307) (w 0x22842b9804f0371 0x24840c1825b03da 0xbcc09b816511ea 0x269409bc10313d6)))) (q (q (q (w 0x23ec29a80bc82cb 0x40e0b28103138a 0x4dc081869f140d 0xad431887fe82cb) (w 0x1a7c4f582570c7a 0x40e0b281370206 0x4de49289f71231 0x25c4f582f302bd)) (q (w 0x40c03680cd0ada 0x16c4601894282bf 0x24d406680bd02fa 0x40c4e282f30c8a) (w 0x3574232410382be 0x19cc19b894f038a 0x5963418c930bd2 0x16c449089f71229))) (q (q (w 0x192c2508165026e 0x57c076871905e6 0x40c4e280bd0816 0x192c00b8af4826f) (w 0x1b409b89c505e6 0x60e00b891a82bf 0x6e633983590b21 0x7b641987f512b9)) (q (w 0x8be34485e90aad 0x271405e840b02be 0x1a342fb81b882bf 0x2f45c6893e846b) (w 0x5c4e2815f026e 0x57c09b844e82bf 0x57e66b8476826f 0x147421683931741)))))) (q (q (q (w 0x1cac62e849684bf 0x63c20089eb1742 0x2d144d382fd093a 0x24ac19a8b51118a) (w 0x27404b86bb1292 0x1904480828b018e 0x25c23388db019a 0x63c3cf8892831f)) (q (w 0x63e06686410d76 0x170402c82430309 0x2b841a580ab065a 0x236a0c2c6410d76) (w 0x30e44624243937a 0x614449814f0486 0x23bc67083f90802 0x25c233809d031e))) (w 0x33432089011256 0x30b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144051210657538174),(1,3434452245617401493354962527109534862098350084),(2,13825851550),(3,1139547610694820027),(4,1139539913106489500),(5,981874339568910491),(6,119857237680279),(8,41875103907938200200091796684965363765),(9,1148554810351902895),(10,145140366901257),(11,121),(14,13423149193),(15,9372067518257852645545),(16,136905305628872),(17,112163609419970),(20,136905305702511),(21,864790095777169460),(22,106663500783767),(23,140203504943294),(24,136905372377213),(27,139104932937947),(28,136902486597795),(30,11275534473),(31,13423018121),(32,98416895131799),(37,71335294344911141041881258),(38,9445872513349985247413),(39,1121528813937238169),(40,626472923591212127444983423129),(44,13691617436),(48,14942214005766452543494),(49,127558516334631),(50,98417969004711),(51,16980582569),(52,8633950029289935356063),(53,139104932552885),(54,2089179),(57,139104932602037),(58,140754603065531),(59,14765596867),(64,869294245160394905),(65,1711436585461653596),(66,1148554810150625467),(67,1121528814070898742),(68,13020446739),(69,124806919266472),(70,856739739850376759401481732117),(71,13423018132),(72,106663500800149),(73,106664641708181),(74,1153060608600187068),(75,136904030511230),(76,1661896989225058405),(77,7158138430403755819156),(79,16711630906),(82,10625756950164884652056),(83,76776087826061568215875768),(84,15121510078609214046209153087049875460),(85,106663500783765),(86,106663500816533),(87,106664775925909),(88,8154289642427397644424),(92,6653076054354909100437654905331720),(94,1711436585125765173),(95,15570878617),(97,9187564018483476815997),(98,89620802109591),(102,139654688211070),(107,7158183478496469598370),(108,15168233653),(109,940905160282459663197761183797),(110,14899593369),(111,136905305038960),(112,626472924181652053540715307144),(118,17114800353),(119,4766908531723662293540040319647894),(120,873801142919995547),(122,1148547111153352890),(123,136904902926505),(125,986394983572717723),(126,89766911507436174972362777),(127,139104932815041),(128,105565197107257),(129,15385728608676704903221),(131,11806208975238511067165),(132,1603402420871561317),(133,17114407086),(134,1062978719441445059),(135,8707921668563799457955),(136,6936804533563641110676),(137,9298167940976811278509),(138,5152207464520058828261169853497380),(139,9187559540174764908696),(140,1144051210724483198),(142,15637995701),(144,636377653495523657421266567321),(146,129359674893747688357404713),(147,98966248038457),(148,7139987604130999008021501770023004),(149,139100369002649),(150,1139513522209980564),(151,136904298799297),(152,77379554481075716596400280),(153,1878069768050090001),(154,9408686257138100986029),(155,229256563482677),(159,132506990764202),(161,76776087826070366389534912),(164,141302479724745),(165,18270164417036605023811001780295451621421127901209),(168,11216124826914795126824),(169,77378373754329416634458265),(170,9445813953358340825247),(172,129661463554718937737666585),(173,112163609428120),(174,4612100385330925314068),(175,999907981947846811),(176,1044945626616717480),(177,13134568226422339723299),(178,6369308040231184717180696686714933),(179,11476992165),(180,140754603040990),(183,1053964373293850778),(184,311994441502471184922318077958),(185,136904768495797),(187,107765159968921),(189,84566413681392610167157996921317861077638799408889860),(190,114857324944409482079748156),(193,16644784218),(194,76775977109574377797279870),(197,4612172464368527048740),(198,98967322140834),(201,139104932864201),(202,136901345738905),(203,1324083581899038754),(206,1058466873409560671),(207,95668787273890),(209,13356146867),(210,8539525868728902775979432089624683),(211,309519165923807309774325096473),(213,732894659137884303668652851236),(218,17114800369),(220,1153061708313141441),(222,4103490942106170434016579903012271205191385092),(223,4868370110340477774517897425895560),(224,4612172460519766843466),(231,15235195029),(233,15168192693),(236,9445818463006825767088),(237,16175161545),(239,8338932719702408183966),(240,71939794188730202729169068),(241,5152311453301249071173424431480986),(242,7221132080898348267752014880743477),(244,13490217112),(245,9187564044870682124342),(246,5030334710891531416292169246457872),(248,16644472884),(249,11806208971939237896224),(250,37782916828106973918961705),(251,136355549347945),(252,121509458231444),(255,309514329630070912962005499929),(258,15973810371),(262,140203706097833),(263,633898146676441610717519790248),(264,98966247514153),(267,846776247694688409),(268,77378373745328265700458671),(269,1058467421688979645),(271,131957099700278),(273,106389641527147773230252111),(274,127558516859051),(275,70730278001244871763181722),(276,1044959371652825250),(277,9408961006406211346619),(279,140203907703009),(281,9335133493865227919517),(282,140203504967873),(285,11215908654132681343016),(286,132506923385002),(287,8707732500335073534116),(291,1080987069898670284),(292,10921283231934937759761),(294,106389051208818865893277727),(295,1044959370512064680),(296,136902688022681),(297,140203907596481),(298,129205704016052),(303,1085496718383423675),(306,4612100385330992422948),(309,1212485),(315,1153060609002479789),(326,92367097438265),(335,1071967225521758377),(338,105563317805113),(339,8781708649257758122154),(340,15235350676),(345,140202833862830),(359,107601482004391887077023785),(364,71335294344902343807885467),(372,35901702239992659190927823656884683787388370075652),(378,8781713157805590405283),(379,120959433875609),(383,9298140903428007370816),(384,309517956997884121699099852828),(385,623979815249778180857485541525),(390,279806791370849825647346753577),(392,97020466483683939853017129),(393,112162871140533),(394,8744675528628954923189),(397,139101912670395),(399,14967070894),(404,1153060608600146101),(407,3187019),(408,1818831),(409,1135019818724311220),(410,136905372377257),(414,11584848044704527540250),(421,14698127513),(422,309519166034519324155938824265),(424,16913465468),(434,1564831),(435,17114587310),(442,124257901691060),(443,16711688361),(445,136904969674921),(447,891811692736086165),(456,1896056129751384131),(461,732894659248564768110910160904),(466,65300373987152985935015287064147050500),(472,1008921229322191048),(477,14899863753),(480,115154796513254352259309609),(490,918837140468826260),(495,118779765975004035110010884),(498,8855482113652927545480),(509,136352864542825),(514,1008911882130292799),(517,15704498285),(519,128452353245149422426865732),(523,123708347277464),(530,13577312604388730855503),(531,140203907309727),(534,132506923630790),(536,1441187619047669777),(537,131407411929239),(539,9445818463007429746864),(544,127558517121190),(550,981890280406597695),(551,2081016),(552,9187487460589151920264),(554,34156213169750180115161129),(555,76776087826070366389534889),(558,633898146676441619514552549552),(560,105564391546937),(575,138554573144173),(584,9187559533027402408089),(588,95668988608679),(589,631425591512823191469131563198),(591,1148550411298611363),(600,70730351788226114873680031),(601,1532067),(606,139103053766828),(607,140203572158666),(611,2292152473388247490218667104722969),(612,3121499),(621,11364005089701014208566),(622,4612140932571649712169),(623,623987673341361087456377258020),(627,2292179711696774792747378056495129),(628,9445881505703886594222),(630,309519165960660268824035516457),(631,136904768766153),(632,16644964464),(635,17181958334),(639,2031743),(647,136905305432200),(650,18776927656597554358921924727409786884),(651,140203773485214),(652,4612194980714980483113),(680,9150269673678358126647),(683,140754603065569),(684,14020088508101866037307),(686,14020363264514386133046),(687,7707939643711617854788926981963901),(689,15772172475),(710,3449113),(711,3449189),(724,1153061709051470017),(725,1139547609620775065),(727,12987232960764153921616),(730,5111761499046967472995423289737272),(731,1679508),(732,1135035763588440154),(736,132507057873052),(740,140754468872373),(742,138554573168874),(743,71939757254703061325463722),(745,1067481769648562348),(754,1139540462862295221),(759,9372067517708633899177),(760,37782658542159247035506729),(764,4612172441275964235818),(766,309519166034514820556311453769),(778,96718677764131257345040425),(780,9298280532614279536776),(784,1139547610761666741),(785,124258102927531),(790,139650862145595),(791,136352328220729),(794,9187347846801680384164),(800,136905372475561),(807,136905304703000),(809,1482915),(819,792358400197195043305029828662),(839,7158165462447820128407),(842,1139543212715417820),(843,16980517057),(851,14351864145614343290884),(852,981877085327663194),(853,15234949269),(855,14647012050793696116740),(857,15772115125),(858,3514721),(859,122058878206104),(861,16980582641),(862,3547457),(863,3383611),(864,3252489),(865,14315015698961427202052),(866,14499483139698522718212),(868,1932084926770348099),(870,129661279064764051601571908),(871,14351918195407746891782),(873,14610172612439680614406),(875,126034501605920164077453380),(876,1153061708514156718),(879,8456454161),(883,3547417),(884,140204444623035),(890,16711753881),(891,3481897),(893,3547433),(899,14056905430107817418793),(900,3449141),(902,37782326356634788933599264),(904,909835989534924979),(905,3449143),(906,107762743967895),(908,3416379),(909,140754468823221),(910,4382581011548450427458792370138170240649969668),(911,124809402450117),(913,67706930263387990008209544),(915,594267440548985490276962730004),(916,1058450378587398298),(921,1148557009375559900),(922,3383643),(923,3416411),(925,4612100382582213353508),(926,140754468823228),(930,3481929),(931,3514697),(935,140204713124072),(936,9150449850652828827709),(937,106389051208812818109833241),(938,16711958729),(939,8228243272801384358066),(940,279804977834532940315026071577),(943,9297969753449839763493),(948,132506319397017),(951,140204713058526),(952,37783101322573159686963280),(953,16711491737),(957,3383659),(958,3416427),(960,3481963),(961,1603340847951945733),(962,76776087826061567611830441),(964,13355951676603929239626),(965,139101644308632),(969,9408956483562110443640),(972,132506722001064),(973,113812339941562),(974,16712081601),(976,140754468823227),(980,94909827262544455701856282),(983,115153763279410692893253657),(994,4612172439626495467540),(996,111225344855152482161532969),(998,76171182144862937689948357),(1000,6789217068525479542932),(1002,140204713124075),(1006,93091900251240875556249641),(1008,76171182144862937689981130),(1011,1135043461243666541),(1013,4612172440176251281428),(1014,579387977797812130688010534940),(1015,37783101282013821784203305),(1017,9298240007917838835907),(1019,1058470169394167970),(1021,1605789),(1026,140204444229816),(1028,105564391800889),(1030,14020088508101866299483),(1032,127555496992936),(1034,1117015866313211993),(1037,15772180658),(1042,15772065955),(1044,9298167940976811278525),(1045,138554573168797),(1046,122060488933530),(1052,128452537793670347789967433),(1054,139650863153215),(1058,9335124487216131694765),(1060,106390158162085375443140688),(1062,11363487116369903132708),(1064,11363757335096324431908),(1071,17780270328602092265278209970992627716),(1074,1153061707239137467),(1075,4612194985665601437738),(1077,140754603040961),(1079,102266125508775),(1081,1585390220445679633),(1083,130306893250715),(1190,139654889177143),(1192,1139532215182991554),(1193,13154820249),(1194,1071986469458452675),(1195,4612167960768899620909),(1197,14462598659850004201478),(1199,1067482319874113739),(1200,1818825),(1202,14020088508101866037301),(1204,140204713124027),(1205,139104127639708),(1206,13134563722822712467501),(1207,3481969),(1208,1062978719374139562),(1209,8781708649255677542556),(1211,1121506270526111897),(1212,1925298),(1213,3481957),(1214,1148550412104376510),(1215,140203705983135),(1216,1148557009375445199),(1217,7464521016093097188125774514569320),(1219,17181909161),(1220,140204444623070),(1222,53175285961244032673358975059657818141),(1224,13356005719799457685578),(1225,1148548761830105257),(1227,13355951676603929239594),(1229,309514329630070911312536723481),(1230,7464421968192137669240746486276137),(1231,623992812530671267157087068330),(1234,16712081633),(1237,140204444573889),(1238,1646742),(1239,3023129),(1240,140754602934423),(1241,13490479256),(1242,136904768397481),(1243,139104932602040),(1244,139101912703165),(1245,1950089428534067220),(1246,2398342472200383365140),(1247,1121528263644618888),(1248,17114603670),(1249,136904768757953),(1250,3416445),(1253,140754603090110),(1254,140754200043689),(1255,140754603040975),(1256,1711436584052072507),(1257,140754602934479),(1258,106389051217826614904102937),(1259,15906603213),(1260,1121528262100951192),(1261,9445818463005819003055),(1262,14630772826),(1263,140754200436937),(1264,139104396091548),(1265,3416421),(1267,140754200043701),(1268,1121519460034543671),(1269,3416373),(1270,2629941),(1271,17181909233),(1272,1071984269830987939),(1273,279804976653797196712353636393),(1277,17181958351),(1278,2924841),(1281,3449129),(1282,17181909193),(1284,71939794188723605458084010),(1287,1153060609002922204),(1288,140754199945369),(1289,16711753912),(1290,1148554810352296158),(1291,7140032174809002039936242764709980),(1293,132506722255055),(1294,131954818482281),(1295,140202833617071),(1298,9445818460806795624623),(1299,92366560895049),(1300,1085495614979236002),(1301,9445872496305608679618),(1303,140754468872380),(1305,4612194982366664163396),(1306,1711436584052072501),(1308,114855037223830736052527196),(1309,1071980969618620585),(1310,11806208973589176557600),(1312,96717644530285399425548319),(1313,132506923630758),(1314,1711436585059000380),(1316,140204713058485),(1317,13134568226422340034633),(1318,96718677692073663307112473),(1319,9372081019710482661469),(1320,111225344855152483302449200),(1321,111225344864161882050404425),(1322,9298240000213807407177),(1323,1148557009375559868),(1325,1121528262100844696),(1326,9150665994297548857451),(1327,111225344864161882050142249),(1328,11946778787),(1332,13289119903),(1333,864796144299262103),(1334,72241988714110318246510746),(1335,13134568226422339837993),(1336,1071985916682657955),(1337,92363339276341),(1339,140202833617055),(1342,140201021694126),(1347,1139543212782231701),(1348,107214867431603),(1349,106663500832919),(1350,129205636866197),(1351,140204444229813),(1353,3023169),(1355,75264487762136467318022329),(1356,1153061708514156719),(1358,106389641527147772022104089),(1359,140204444623080),(1360,923343489412317364),(1361,139103322218668),(1362,16980353196),(1366,3121521),(1367,37783101322573159686701104),(1368,37783101322570960462118960),(1369,1711436585461653564),(1370,7140002459411470432600196339433524),(1371,122059281047731),(1373,1058450378654703779),(1374,140203772985502),(1376,1711436585126076507),(1377,846779546229661850),(1379,8670825501939333480623),(1380,1541621601013594069809542570573828),(1381,14020088508102268952667),(1382,1711436585461702716),(1383,11363757330148387692569),(1384,1711436584387518493),(1387,855786745484386458),(1388,4612100382582213353492),(1389,1004406083547447455),(1390,140203773485279),(1391,130857655910566),(1393,96717644530288698296016921),(1396,140201558532283),(1397,2292152470062705267505270049783812),(1398,1080992565509857332),(1400,17181958331),(1401,1144051210657726633),(1402,9150593986731625611357),(1403,121510666264775),(1404,9408902456310104449197),(1405,11363649248705535975465),(1406,98967321780281),(1407,1144051209583534193),(1408,140754200043673),(1409,140754468823233),(1410,864793395117137981),(1415,96718234826099056934559785),(1417,15385052987364108312612),(1418,136355549610089),(1421,15532644956004581548073),(1423,732894659248564759864371519496),(1424,812120101089506725772176728089),(1425,9445881516151394648251),(1426,96717644530287048760139807),(1429,10920940896786378424337),(1430,71939757254718455763452074),(1432,846779546430947482),(1433,13020651699),(1434,1139547610761928924),(1435,120958359920792),(1437,119860459299015),(1439,58488323967009384977272709015541391385),(1442,98966449619093),(1443,10920940896787183771655),(1444,120960977551519),(1445,111225344864155832655814697),(1446,4612194960923032985641),(1448,15772115107),(1450,111225344855139287552237609),(1453,96718751551107552183230505),(1457,4612100382032457539620),(1458,2892097),(1459,1148550411298611366),(1460,14056855885013754445856),(1461,13624737989),(1464,1062978719843958959),(1466,140204713017569),(1468,10920940896787183771665),(1469,1657386792662138897),(1470,1053963273782067352),(1471,13134590746069744132137),(1473,112163609436357),(1476,96718234826099057001693231),(1479,111225787599528250737033264),(1480,136904298733721),(1482,12101964889459450740753),(1484,15100903572),(1487,86871620378773),(1488,15168192699),(1489,140204444229785),(1490,17114456254),(1493,139101912670389),(1494,1121499673456427161),(1501,96718234826097957422948393),(1503,140754199847065),(1505,136904298733749),(1506,1004406083547381919),(1508,106389051208817216625811481),(1510,129758144192687),(1511,8707921672961711890605),(1512,7121298999197572677802),(1513,98964167491641),(1516,1121528811856863385),(1518,16711614633),(1519,9408897926320587399322),(1520,1144045709878091934),(1521,1445724206037213237),(1524,9187347846801680384148),(1526,176480005750844),(1527,37782916652445147639250992),(1533,14765236377),(1534,9335124487216131555484),(1536,140754603040958),(1537,136905372737705),(1539,75262569062031781549850772),(1540,140203504746662),(1542,1941693),(1545,130305551278274),(1546,995399983804268701),(1547,13020602547),(1550,140204444229801),(1551,1153061708312879279),(1552,140754602696879),(1553,140204712665263),(1557,13134644787616005333065),(1558,18777576772945729477207423857900036137),(1559,1896072624506175524),(1560,1148557009375428795),(1564,16711590057),(1567,77380144857966264442167465),(1569,14765432985),(1571,130307363242181),(1572,124808261599429),(1578,11363757335096391540756),(1580,13134644789265474297892),(1581,136902688120985),(1583,140204712927420),(1586,1711436585125814331),(1588,15906480276),(1590,1148554259388022904),(1591,812155160528607393022594064409),(1594,14832853164),(1595,9335137999664885350570),(1596,1071984268488851614),(1597,4612181473217049231402),(1598,139103053521083),(1599,140204713058491),(1601,112163139592379),(1604,96718234970215894479085593),(1606,139104932946113),(1609,140204444623049),(1611,136905372541121),(1612,140204444623032),(1616,1148526769718280342),(1618,1148525119041421462),(1619,140203772854423),(1623,109413085233310),(1624,999894785660797078),(1628,130857051906214),(1635,17181958379),(1636,4612172442925231693850),(1637,4612172441275964235802),(1640,1148542163082404009),(1641,614076294603413206336730759316),(1643,106663500800151),(1647,792354167776126616816608264245),(1652,3023211),(1653,9150395774467387613225),(1654,107212988154007),(1655,107215202746519),(1658,42706601720624073555328153030495699104),(1663,1661887643107762212),(1665,136904768299161),(1672,1441187618913452049),(1676,8781708649257691013290),(1677,136902687924377),(1678,111225344864161882050142255),(1681,8892402629447102455981),(1682,810740296265965623),(1683,623994323982949552891488075886),(1684,136904768397465),(1685,136905372278937),(1686,30226023524740091458338844),(1687,8670969634170376511647),(1689,71939757254703061325463727),(1693,15168135349),(1700,140202632241327),(1703,1058470170803429546),(1706,139104932921569),(1707,140754200109225),(1709,17181941979),(1712,475406758186701406196835196969),(1713,111225344864161881849077833),(1715,96717644530288698296041501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x464462815d11b5 0x33432089011292 0x2740c7c6bb149e 0x9863b980cc8487) (w 0x1c3441e825f08d1 0x53c462829705fa 0x90c13088930232 0x15cc4958185149e)) (q (w 0x190448086bb1292 0x16b43664119819a 0x1c0c36786c5088e 0x54442f839f0e02) (w 0x1af41b981f308d2 0x1ed43db83410686 0x5f4386873b0146 0x247c5278243031e))) (q (q (w 0x6843fe883b10ea 0x53c08c893d0c0a 0x240417e82971256 0x236c35d89490c82) (w 0x2df2051c0cd1126 0x46446280a3012e 0x3343b980cd066a 0x39426b848c812f)) (q (w 0x1c0419786cf07ea 0x28e0f781bd0476 0x25e066809715e5 0x39604b8c030199) (w 0x204bc0970042 0x11d2000c09701ca 0xf0c2a684710866 0xeac23440978a3a)))) (q (q (q (w 0x466318887481cb 0x1b9c06880b5107d 0x27403c807b0e92 0x18444d780d082a3) (w 0x15344bb85d7107e 0x2e541ec85290766 0x1ec03f809d02a2 0x215c28e807d00f2)) (q (w 0x175c558887082a3 0xf641d9854d0e36 0x147403e807900fe 0x9ec1b5417d90ae) (w 0x1d2437386bd019e 0x18dc429883f02fa 0x54413982ab0562 0x21a403e807900f6))) (q (q (w 0x15ac0ba884b0aca 0xce41b5417d8a9e 0x21c20c2c07d00f6 0x61442983211566) (w 0x1d043a489c50d7a 0x9ac5ca418585ca 0x92c134884f030a 0x159443482e502fa)) (q (w 0x5f62a7856b1096 0x2e3a0c2c6310001 0x2520c7c07d00fe 0x25c60b40958d22) (w 0x5d40a88274837b 0x6c4595817d037a 0x153c0d0807d00f2 0x17402f80431a5a))))) (q (q (q (q (w 0x21a4022804700b6 0x5c436856b0aca 0x15342eb8b7a82a3 0x1d1c3c783d90766) (w 0x1fc0a886f91406 0x21a42a7851d00f2 0x21b42b588570aca 0x19940004151802e)) (q (w 0x5f61b88b7b10e6 0x1c6c429867b0d22 0x6f603e807b191a 0x1e3c0de8b8f10e1) (w 0x1bdc50186b50e5e 0x5440c881b10df2 0x153c03e807900fe 0x17402f80431a5a))) (q (q (w 0x21a4022804700b6 0x54600b886d0aca 0x1e84003867b02f9 0x32344298afb109e) (w 0x1cbc3c7818f10e2 0x1bdc50189eb0d6a 0x211c12486f30df2 0x68403e807b02a2)) (q (w 0x17c0218d2d0a9e 0x114023805b00ba 0x5c436856510d2 0x38457d884e800f) (w 0x11ec41f8c8d10a6 0x2a8a0a8c1a110ba 0x167c2cb8b3503f6 0x1fc5bd86170bae)))) (q (q (q (w 0x21c40a8809500fa 0x280c4f5878f031e 0x147442382490de6 0x17c0218d2d0a9e) (w 0x114023805b00ba 0x7442b856510d2 0x68400b886d0ad6 0x1a440264095800e)) (q (w 0x11ec228883e809b 0x1ce039804d10ba 0x217423d8619107d 0xdc41a2884a82a3) (w 0x430b87970d7a 0x5445e180ed10a6 0x25403988710b62 0x21a442b801d000e))) (q (q (w 0x5c43685650ad6 0x68403e807b00fe 0x17c0218d2d0a9e 0x114023805b00ba) (w 0x1ce144884a800f 0x214a04acbc310a6 0x25434f8847052a 0x256003827f0c7a)) (q (w 0x2540bec01710d9 0x305c0ce8872812b 0xa0c425418f82a2 0x18ac0c78847033b) (w 0x203442d86470942 0x1e343ca89c50d6a 0x215c00e85b114a2 0x21b42b2856b10d2)))))) (q (q (q (q (q (w 0x21c404a885d002e 0x153c28e81a100fa 0x17402f80431a5a 0x1c022804700b6) (w 0x63e0ce8006812b 0x214c040896b0c41 0x6841478289107e 0x1c0c788471096)) (q (w 0xa444254081812a 0x21b2003c007012b 0x290a003c0070102 0x1aec0be40818322) (w 0x2dec03181b0831f 0x165425e8af680c7 0x175c422865f0a8a 0x2dec42782e50b3e))) (q (q (w 0x1e3c57d8d110c2e 0x1bdc50189eb0e5e 0x1fc42382490de6 0x155428e81a100fa) (w 0x3234429818f10d2 0x6f6003801710da 0xcfc2838b650861 0x128433d800109aa)) (q (w 0x1ec03f865f0cb2 0x212a0f9c06b109e 0x1af41b882438672 0x7cc2cf86170f2e) (w 0x213c03e807b00fe 0x25bc03141f380d6 0x1e4396872f1406 0x18e003851d00fa)))) (q (q (q (w 0xcfc17281f30dbd 0x217403183711a22 0x6f4035804d109e 0x21a42aa807d00f6) (w 0x21b46468853031e 0x32344298073002e 0x136430801710da 0x290a031cb1b0f1d)) (q (w 0x2f6442b4073800e 0x156c429886d107e 0x6b414a829d0536 0x5fc03e80790352) (w 0x1704079895e831f 0x213c170823d0b2e 0x6440c786f30266 0x134438851d00e6))) (q (q (w 0x1c69685e7108e 0x16c02e805f0086 0x1bca039c045008e 0x2ccc0c7884f026e) (w 0x290c11e83990322 0x34b40268871085a 0x17402f8043000e 0x3ce022804700b6)) (q (w 0xc3c429829506d5 0x213c2e78973066e 0x1bcc37b81330e5e 0x4ce172807d00f6) (w 0x1cc0998081031d 0x10c0228d2d01e6 0x17c02e805b008e 0x13443880070a3a))))) (q (q (q (q (w 0x1262039c5e7108e 0x14740d08a43044a 0x18a039c073000e 0x10c69685550b62) (w 0x11c02d805d00be 0x211c0398869008a 0x155430b804d10e2 0x1cc4348d2d0b62)) (q (w 0x11c021807f008a 0x1f402f805d00b6 0x2182031c04d10e2 0x20643480738aaa) (w 0x13443880630062 0x156469d884e81e7 0x16c430b878d138a 0xc443480f31a5a))) (q (q (w 0x11c021807f008a 0x1f402f805d00b6 0x13403188710a3a 0x5f2026c17d10a6) (w 0x1c031804d02e6 0x1362d08860800f 0x18e03e807f0c26 0xc844388a451a59)) (q (w 0xa84137885305ca 0x16344e280d104fe 0x1e403d878f0f1a 0x10c02d80070fda) (w 0x11402f804700ba 0x34605a883f013a 0x1fb4302802900c5 0x11c02e804300b6)))) (q (q (q (w 0x21c2031c04500be 0x3ce43486bb0062 0x21b400380d100c6 0xc8431a40d1802e) (w 0x1af412184308267 0x214c03182a10f2e 0x1ac0998869109e 0x5c43680070d76)) (q (w 0x9ec03981b08267 0xa8406584311096 0x1f403c807b10a6 0x1af43c78a030b1a) (w 0xc443480630f2e 0x215a039c00710e2 0x2f0c31f81510ad6 0x34409980730556))) (q (q (w 0x27405a883f007a 0x1ce00b886d0342 0x25bc018806310d1 0x3444099872f10e2) (w 0xac41728853107e 0x9cc13a827f0556 0x1c00b886d00e6 0x11c021830080e7)) (q (w 0x1e602f805d00b6 0xbf414a8bed1a21 0x163c5bf886080f7 0xa430980cb8f1e) (w 0x1fb403e807f10d2 0x11c02e804300b6 0x1e74003804500be 0x1fb403c807b10a6))))))) (q (q (q (q (q (q (w 0x11c02e804300b6 0x1cc423804500be 0x32c03140d1800e 0x174021805b0fda) (w 0x211c022805f008e 0x1aec434800700e6 0x2dfa031c0d110e2 0x1146968b7913fa)) (q (w 0x17402d80470086 0x5f2039c86900be 0x9fc31f406380c6 0x168467f86108197) (w 0x153c2b288690052 0x5d403e807f0196 0x1c3f68d2d00c6 0x11c02e804300b6))) (q (q (w 0x1842065c04500be 0x1aec43480290b42 0x278c3c78c5910e2 0x1fc59586f31406) (w 0x10c02d87ed00fa 0x11402f804700ba 0x214c03d884681a3 0x1aec438869d0062)) (q (w 0x1aec438830113be 0x15542ad886910ae 0x5d43f680cb01a2 0x17c0218d2d00c6) (w 0x114023805b00ba 0x25da031c17d000e 0x21b413f81a11426 0x2560ce8847012a)))) (q (q (q (w 0x212c04a828f107d 0x21741e18416812b 0x305c3cb86bd1912 0x213c4258339107e) (w 0x215a065c0630496 0x18442a7856102c2 0x279c429804d0196 0x1f403f86050052)) (q (w 0x16c00387ed0342 0x17c023805d0086 0x5f40798063008a 0x18c43438874809b) (w 0x168c30980cb10a6 0x5f401888690052 0x1c3f6807d00fe 0x11c02e804300b6))) (q (q (w 0x134425804500be 0x5f433d811880c7 0x212c026806310e2 0x5c0ca886c809b) (w 0x2182026c1a1009a 0x20464b88570ab6 0x18c3ce807280c7 0x10c02d80070fda)) (q (w 0x11402f804700ba 0x5f40268847012a 0x1fb422a886080c7 0x11c02e804300b6) (w 0x134423804500be 0xa4434806310a6 0x1ce00b886d000e 0x1aec438807900f5))))) (q (q (q (q (w 0x214c00b886d00e6 0x1fb4026884700c6 0x11c0218045000e 0x1e02f805d00b6) (w 0x210a021c2fd1a21 0x5c4368007183a 0x2f74421404590ea 0x11e00b886d000e)) (q (w 0xabc4238be30085 0x21b4003884304fe 0x1b7c2528047002e 0x5c43680ed10ba) (w 0x10e022885310ea 0x21d4021874f10e1 0x210c00b886d0ada 0x18c44254007800e))) (q (q (w 0xad431f4007800e 0x1161b380dc8087 0xd9c6578365005d 0x66428e85f70a8a) (w 0x14742fb837b0a8e 0x28e432340478ada 0x16e59d87e0809b 0x1761af8adb005d)) (q (w 0x159c512821d1395 0x18e00b883280bf 0x92c432821906cd 0x18c440940738616) (w 0x1ee07680799076 0xa8440e86f5100d 0x280c4b7839b14a2 0x208456087b10f66)))) (q (q (q (w 0xda411c86a100da 0x1ec4118027004a 0x155441b85b10c0a 0x316c08b407d904e) (w 0x18c441d407f8ad6 0x1f440c88130d0e 0x1b41bb86a080fb 0xa402384568103)) (q (w 0x16c43028553069a 0x1ec411856d104e 0x329c1064095906e 0x26cc15a8a8b0d42) (w 0x18fc05f84750072 0x208404a881d077e 0x1f4405856d0102 0x1e201cc07b0c0a))) (q (q (w 0xe601c882f0d06 0xe601c867b00f1 0x33441b8969013d 0x27ac318885115f6) (w 0x156c5a3817f0de6 0x281440e88271016 0x284440788130502 0x2c0440c40798072)) (q (w 0x1e601c8bbf00f2 0x2d1c379817f1625 0x156c03c88070536 0xe4502881d104e) (w 0x202c01c89e7101e 0x261a03dc039139a 0x3f4411407d8072 0x27bc41780210736)))))) (q (q (q (q (q (w 0x209c2ad8027004a 0xa8401c8a05103a 0x1e4403807d1016 0x96031807b1032) (w 0x9e2b783bf017d 0xe660b80b501c9 0x1e6423a85210059 0x11d2031c769077e)) (q (w 0x14845454079801a 0x3c0cf407b8a3e 0x10ec27c8b2d00de 0x188c24c407d8b3a) (w 0x102c323407d80fa 0x199c0288cde8103 0x3fc31686bb115e 0x1c3614051813e))) (q (q (w 0x2fe00386c4812b 0x186012800700c1 0x32e00380250d9d 0x33601280070da5) (w 0x346012800712b5 0x1aba06ec0250d4d 0x9457540e5804a 0x9400380a881e7)) (q (w 0x9400385148153 0x3fe0038ac881fb 0xba2001c0250005 0x940b84119804a) (w 0x941d24133800e 0x1c1ef4151800e 0x1c012871c82c3 0x1c012885e82e3)))) (q (q (q (w 0x5ee003817a82e7 0x28a0bec00703d9 0x252003c025000e 0x37404a40258196) (w 0x63e17d8d668147 0x2bf44548ceb11ad 0x1ca407780588333 0x3e416e8ad707f2)) (q (w 0x67652e893881df 0x4f41718a6100d1 0x2ccc07c80710962 0x1d5c0778b4880d3) (w 0x1a4599813d0276 0x2ccc1b28ad680d3 0x1a607c8069105a 0x234a038c0d508d1))) (q (q (w 0x3be49c88bd050e 0x75c5e782091789 0x10042918b4918ea 0x11c2034c0691a5e) (w 0x1a40b7c31f02de 0x672034c06f01f2 0x3ec113406f8052 0x6761d7846481f3)) (q (w 0x1020d4c14701f9 0x158447d41ad8276 0x2a920d8c89b11e2 0x25aa0dec65f0416) (w 0x119a0f6c65117f6 0xab408841f3815e 0x312426584668223 0x23dc1888bba8417))))) (q (q (q (q (w 0x15c0894219920e 0x87627a83ba8227 0x442112c453167d 0x89e05a8aa50caa) (w 0x13e2121c9b108e5 0x71c0b94249978a 0x10fc07a425f8392 0x30041ab87930876)) (q (w 0x1e4c33a416982d2 0x1a0461189fb18da 0x9a61258bd084c3 0x12a135c7111665) (w 0x2a8419581fb04aa 0x9b632b8659023e 0x9ee2b085a11859 0x24620dfc03f037d))) (q (q (w 0x2041c9150106 0x1fec267428793ba 0x27542148060851f 0x73456780f30dfe) (w 0x2644526834302f2 0xa446684df10ce 0x11c1188237122e 0x53c3508ae306e6)) (q (w 0x1f8c1b482fd052e 0x246448a85b10c8a 0x1ec43848773110a 0x1ed435a87b30f02) (w 0x22dc04187b70d7a 0x23ca030c4fb1872 0x10e2b680610086 0x18648980ed050d)))) (q (q (q (w 0x19c48e40438086 0x113457140438086 0x1edc35e8d03110a 0x448982fd146a) (w 0x1a0c34d891d11e6 0x10c35d85730d3a 0x15b431c8c39116e 0x1ec406d89188087)) (q (w 0x43848683008e 0xad4479863118aa 0x2745ee88cd04fe 0x12840338467123a) (w 0x10e03084fb0086 0x22da030c67b0309 0x10e4c380431872 0x1f2041c6c10199))) (q (q (w 0xf0c04b84710a7a 0x16c411c8bee80fb 0x156c6498902812f 0x2464143889f122a) (w 0x2472066c0430d52 0x16a206dc6bb0062 0x5920e6c2870d06 0x2d8c38284a10d7e)) (q (w 0x59614a817f0fba 0x2c8c21a8565041d 0x28540b2809f1532 0x247414386830bd2) (w 0x73447989150d76 0x10c44f80db116e 0x5942dc81f482cb 0x36c45b81cd11e6)))))))) (q (q (q (q (q (q (q (w 0x227c48a86bb123a 0xb7a06dc0cd0086 0xb9458084a1166e 0x2b3404081c506ae) (w 0x1dec3d989970abe 0x443b6897b0d0e 0x10c44f825716fe 0xa1c0768645019a)) (q (w 0xa448b8919122a 0x1a1c039401181b6 0x2a3c45b40738556 0x297a008c2870022) (w 0xa400888f30132 0x16c40668043113e 0x4606d8919122a 0x27a04cc7af0c91))) (q (q (w 0x221404c82ed0d66 0x442d880ed1226 0x146445b8239050e 0x227c48a80db1232) (w 0x5ac4cf40998086 0x9cc3e8846d02ce 0x18fc01c83e1175a 0x114405a82b1003a)) (q (w 0x4432280ed0132 0x246428c88b7050e 0x227c48a88f301b6 0xa1c00889ab0086) (w 0x30841b382428023 0xa1c008891d0cf6 0x443ea891c8133 0x6544424165850e)))) (q (q (q (w 0x1af446683391912 0x168411c860f0f2e 0x22dc035809f019a 0x3b4489802908aa) (w 0x227c04c88f3050e 0x36c48c89150086 0x4448e8165122e 0x1c8a021c1830023)) (q (w 0xee01d82ad0162 0x2a9425c81d5021d 0x13344f0406b8996 0x2ac10581768133) (w 0xff412484708163 0x75c5e7804b1676 0x2674529889c8097 0x36e1ad8152819b))) (q (q (w 0x6444768cb91741 0x280c38481ab15f6 0x24ec28e82950f1e 0x43e4a08929061a) (w 0x3b40368413051d 0x1f242cf84bf08ca 0x14742fb87cd021e 0x230c3af830d1276)) (q (w 0x744998a2708a2 0x243c52a87731156 0x3b4494894106d2 0x43c5d188fe821f) (w 0x1d7c14d81ae821f 0x23fa0a9c8ab1186 0x6440a98a8f163e 0x1d141ec83b31812))))) (q (q (q (q (w 0x24a423d8a550dee 0x2504499855301da 0x54e02388ab006a 0x54c3b289ab142d) (w 0x43c448890f01da 0x9fc0bd88c282a7 0x1e241f7863d151e 0x2140d2809f0efe)) (q (w 0x24a403680110ff2 0x1a1c499855301da 0x11c2042cc1d1156 0x180c31c83670a76) (w 0x1d9450b8687010a 0x243c08788911282 0x54c014893b01da 0x54c014847f1072))) (q (q (w 0x24cc2a980ed1252 0x422042c941121e 0x1d1c63741098b42 0x224423d81090eea) (w 0x3b449484a10aa6 0x29544998c1d1156 0x24ea084c0ed1282 0x426343810910d6)) (q (w 0x14742fb87cd08c9 0x1e220a9c0850942 0x1e543be86b5044a 0xa423f860d0f1a) (w 0x42447f81531276 0x11ec52a806d0022 0x154c07689291122 0x2504487810f1266)))) (q (q (q (w 0x33b43474085810a 0x6d404240c5818a 0x4260148d26810b 0x212087c56b0109) (w 0xa7c01e4153940a 0x11c408589bf0cd2 0x5961df868301da 0x12620b3c153010a)) (q (w 0xee4596817b8442 0x17dc2a38545077a 0x346c084806d0a3a 0x54c3438683021e) (w 0x2534042816704a2 0x4ec062408591b2 0x2812062c47108ea 0x1fe03f81098d42))) (q (q (w 0x82087c1930109 0x71c051413b8d76 0x4ea0a9c3f107da 0x612087c085021e) (w 0x33b4652413b81da 0x153c20580cc82cf 0x15b40148081155a 0xefc34183e48307)) (q (w 0x23e20c8c56b140a 0x64e47881b10bfa 0xefc23886691325 0x1a1c27b41a5940a) (w 0x6be54c86d88357 0x6c643c899b1135 0x71e211842b0ee1 0x19620e6c55b0a55)))))) (q (q (q (q (q (w 0x260421d8599059a 0xd7400285f30b7e 0x31f461841d586be 0x187c2b383b083eb) (w 0x1dba105c5f513b6 0x1e6c1058005027a 0x7644c040998132 0x7d45508098827b)) (q (w 0x272c55282010b92 0xac426e88ae8133 0x346c44b88d1014e 0x29e3228c5b1192) (w 0x235428c8251115d 0x316c46480a71926 0x29e4688d1b112e 0x1e120ecc1651409))) (q (q (w 0x225c43e82b9008e 0x25bc35a8b55153a 0xd343d987b50052 0x232432284a5101a) (w 0x154c2d8860509f6 0x146445741f588a6 0x82e3b98977112e 0x114c0ac87950f91)) (q (w 0x92457988968493 0x44036820b10fa 0x181427d88c903ea 0x7d646585530b62) (w 0x4fe521817b027d 0x5fc0c5859f010e 0x232c69588970ab6 0x232415888af05fa)))) (q (q (q (w 0x1aec46c863f009e 0x9940bf88d08317 0x1a6c45788cf094a 0x18e4464827f0562) (w 0x225c466804f0c7e 0x13e35d88d91a56 0x6cc469803301c1 0x8e40d0855516fe)) (q (w 0xce46486bb11aa 0x2d4402889ed09b5 0x7b4172810d0156 0xac413f80370b56) (w 0x146233806d0572 0xae40f585c1027d 0xd2c02888d90d42 0x2ae31c82b700da))) (q (q (w 0x2354469806f08a9 0x2a24011817680df 0x1474277862b0096 0x132c552874f1aaa) (w 0x2344037865f00d6 0x232415c88970d76 0x18cc15888af056e 0x27a025c74f11b6)) (q (w 0x25ec37b8b5b0066 0x98c617870b0e5a 0x119c232809d073e 0x355415b88c904fe) (w 0x22bc0bf874f11b6 0xae444b85550562 0x195417286bb11aa 0x1bc0f6804b0c72))))) (q (q (q (q (w 0x225c3a788db11a2 0x22bc15b88c90572 0x18e435d86330562 0xcc25c80508067) (w 0x2352019c6391aaa 0x22bc027804b969a 0x225c15b88c90562 0x13e01988d90572)) (q (w 0x62a025c69b0095 0x2ac25088d1014e 0x13c036804b0d42 0x22bc31c803311b2) (w 0x225c15b88c90562 0x45446340338572 0x37a025c8c9115e 0x43c027c565169a))) (q (q (w 0x225c58088c90c72 0x14650888af177e 0x2c04464804f0c71 0x28444578bbf112e) (w 0x1cf4606826c809f 0xc3446987a10a3a 0x1aec6ad88d511a2 0x225c464804f11b2)) (q (w 0x2c0450888af177e 0x232a027c051119e 0x1152027c04f140a 0x14646a88d30052) (w 0x1be02786371425 0x1a44037801d01c1 0x8e433d817f0096 0x95c539836911aa)))) (q (q (q (w 0x13c35d88d100a2 0xcc31f404b912e 0x14642b288d48067 0xcc468804b11b2) (w 0xcc31b8bdd112e 0x28cc46c404b809e 0x11a42508227073e 0x153c2b988d51886)) (q (w 0x234405a804f0066 0x124403e4051832a 0x14745c88ba31742 0x12c464869d0066) (w 0x1be0278051115e 0x2354469802904f5 0x2e44467804f0d3a 0x232462d88cb112e))) (q (q (w 0x234402888af0096 0x1bc383855c80fb 0x225c46885b100fa 0x18dc4db88d90a9e) (w 0x232434e88d50066 0x13c02888af0096 0x13c019863717ba 0x840a487548067)) (q (w 0x12e2b689a50c72 0x21a027c66115fe 0x2364025801f03b6 0x198402788d50d76) (w 0x23640fa88d0809f 0x30740da88d500ce 0x233c02788db034a 0xaec31f404b8096))))))) (q (q (q (q (q (q (w 0x159446c80310f3a 0x13e02580330d76 0x23440fa81d90211 0x191446788d50066) (w 0x87c020897880a3 0x1d64268824908e6 0x2324019887d1196 0x225c4688555119e)) (q (w 0x143c02788d50096 0x13c0258033007a 0xcc0258a5a80df 0x13c037802100fb) (w 0x31404580d880df 0x21e155804b0066 0x9ec468408b80de 0x2c0c46788d30052))) (q (q (w 0x232c46c810f0d26 0x22bc46a804b112e 0xecc38a8474814f 0x1d1c59083d9073e) (w 0xd423d8453024a 0x2354468856110fa 0x12c44b8033115e 0x1bc465808b014e)) (q (w 0x84467408b809e 0x45a045c04f0116 0x13c019808b0ad6 0x15940aa406f80de) (w 0x22e4e1869f025e 0x2bc4466884911b5 0x49404f86b500d2 0x158423d80a70fde)))) (q (q (q (w 0x22bc10888d508a6 0x12c44b803310fa 0x1bc04588cf1196 0x29e4f788d1010e) (w 0x27c42480690021 0x1d043a281030eca 0x4405c83da8023 0x15842298087115e)) (q (w 0x1a7446c88db11aa 0x11ec05386930d0e 0xcc43e88cb006a 0x22c467804b112e) (w 0x325c08b401180de 0x4601980110ad6 0x1f435d803111b1 0xcc2b5863f0576))) (q (q (w 0x20f201ac0110096 0x147401783c31742 0x87c268878b1912 0x9243ac88d90e62) (w 0x84467805102b2 0x1bc019887d06ca 0x23542b080111192 0x232c0258897009e)) (q (w 0x235a008c8d1006a 0x1fda019c011002e 0x2b402c4035982e 0x12e2328467075e) (w 0x65a027c06d0085 0xacc352405182c6 0x14b412c864880df 0xee01d8c4280fb))))) (q (q (q (q (w 0x6e450f8a771579 0x1dc0f940878d1a 0x12e03b804a8117 0x307a03bc1a308e1) (w 0x1a2c12983670bea 0x10e40af8b30814f 0x149429185930876 0x308c4e984e88157)) (q (w 0x41412e40ad8d02 0x36661183668173 0x19ca070c357005d 0x40e2f4867d03aa) (w 0x11d2082c521093d 0x149417a4109805a 0x43e2ee8d1c821b 0x28a025caa50095))) (q (q (w 0x251a051c3f107da 0x27c47541158002 0x248c22a88a0822f 0x249447a89211172) (w 0x162407882e0824b 0xbf447a412f8a46 0x4fe56086491172 0x420a4c3130629)) (q (w 0x56600081558c62 0x1044235415f80da 0x164c59883130826 0x5de28b8be082c7) (w 0x2cc42cc8c690625 0x75c1668c068317 0x4e40b181770316 0x2d4469d8a8d0136)))) (q (q (q (w 0x2fa204dc24b1036 0x206c04d830b151a 0xd5c0c2409b8496 0x35431e41398022) (w 0xdfc57484f90a1a 0x1fec234847108ea 0xe541cc83fd08ca 0xb4c1b281770b3a)) (q (w 0x4e42b1881b0a46 0x25e204dc09b02be 0x11a204dc09b05aa 0x2e845fe8d230fe6) (w 0x119c60a80590a3a 0x104c2cc41398136 0x119c09c815f8842 0x148c04883028273))) (q (q (w 0xc4c18d8c830c52 0x58e5388a090b2e 0x18a4006805b08e9 0x25ac2e082db05be) (w 0x57c02c81630412 0x3609c809b182a 0x3431482a71665 0x206c04882e2801b)) (q (w 0x29c409c800d00b7 0x3ec171400d8136 0x346459940fb9036 0x29c400680fb0c52) (w 0x1fec02c400d8136 0x3ee2ca895507ee 0x56209cc42113ad 0x1643fd839314fa)))))) (q (q (q (q (q (w 0x18a459980fb0272 0x340eb81dd12f2 0x14c60a8876801b 0x2b7467a863c81f7) (w 0x11d423880d501a6 0xeac1c98b450042 0x44a069c46508ce 0xe4c01084710926)) (q (w 0xf0c13540d58756 0x80c06980d50227 0x3ec02c896b0b82 0x18ac69d8ba105be) (w 0x4e42c38585181a 0x34e006809b0b06 0x2f3c4b8839900f1 0xb6c16f86291666))) (q (q (w 0x206c2b1407983ae 0x26c069807905a2 0x1c4286863c81ab 0x133c23a8471082e) (w 0x2f3c4b8821b0732 0x35456b86291666 0x1e418c81d700ae 0x2f3a038c09b01a6)) (q (w 0x16c3148b33072a 0x75c038846508ce 0x16e0698b510136 0x206c29183f705b1) (w 0xfdc08940718122 0x16c02c881b075a 0x2ccc5368ba08123 0x16dc038809101ab)))) (q (q (q (w 0x3404d805b00b2 0x13e202dc0d316a2 0x2e6453e80c10886 0x11d4238834b0166) (w 0xe541c9815b16e2 0x14c02a85230756 0x3c406a40558ff6 0x2d44069805b00aa)) (q (w 0x42006c00d0136 0x19ec0ac40558276 0x4ba038c65700b7 0x257c6a740918c52) (w 0x26e28e81dd179a 0x152a069c3570355 0x3264312843f036e 0x4c591822b041e))) (q (q (w 0x15942f689890d06 0x22e42528ab48027 0x23c46b188fa81ab 0x3c6252815d11ee) (w 0x2740788c5511e9 0x25bc35a80d5011e 0x1ec43d987b50e12 0x594014840b027e)) (q (w 0x1b402180ed0026 0x1dcc080800d0022 0x15b431c8067010a 0x18e400f86a081ab) (w 0x2694010401f8ada 0x1434414401f803e 0x16dc0f184671586 0x1ec07b86ab19ae))))) (q (q (q (q (w 0x25844d689b30c52 0x35400f875503d2 0x1dcc00680670c72 0xd3200fc3770ada) (w 0x23c447a88fb0aa6 0x30e400f407b91ee 0x18ac0e7808e803f 0x65412589d9032a)) (q (w 0x4e0ac8013003e 0x4400980730309 0x226c16788f88027 0x22fc0f2892e80e7) (w 0x49450e80cd1306 0x3b637a816481ab 0x1ecc2c7896f01aa 0x2bc4042813f0f62))) (q (q (w 0x7c0ac896901a6 0x3401480550026 0x1194250804c81a7 0xaec54b89c501be) (w 0x35431e86390f1a 0x214014801f0d42 0x3401b807f0026 0x34c021806d00aa)) (q (w 0x31d407c8464809b 0x5bc23a823f0786 0x12440478b45173e 0x3401b85cd00d2) (w 0x4c00f84b3031a 0x1e3406680de80d3 0x13431e89e30576 0x287403481250d42)))) (q (q (q (w 0x10c036803700fe 0x154009801f01a6 0x612009c00d0052 0x4e00880130dd2) (w 0x167c18d84cb00e1 0x34009840b010a 0x2140308658803f 0x167c00680110816)) (q (w 0x1ea006c01f0026 0x156432740138b46 0x18fc00e89210ae2 0x4dc45c82b108a2) (w 0x23d4006809f138a 0x221a00fc055110e 0x27a201bc0550ee6 0x2284006809f0c2a))) (q (q (w 0xdc00f872b0022 0x7e02a88f5010a 0xa5400689f3013d 0x248402a88f51172) (w 0x228400f86bb0c9e 0x3402a840500aa 0x221c33d8a10809b 0x1340ac8055003e)) (q (w 0x5946ab401f806e 0x1f1408a809d011e 0x18cc49285b10c62 0x9fc490801f018e) (w 0x27c15788b90022 0x201bc055001a 0xdc2b98a9f0186 0x19c0424001801a))))))))) (q (q (q (q (q (q (q (q (w 0x25a000cbdd0002 0x2141768921080a 0x18f4341867b124a 0x2284150800d013e) (w 0x7c02a88f50002 0xc4042403782b2 0x18aa026c6bb0063 0x23c1338061839e)) (q (w 0x31c000803d0322 0x45401b8055003e 0x31c15d863302aa 0x601b8001003e) (w 0x7e036899b0085 0xde128804d13b1 0x2742026c0550285 0x27c2da81b10782))) (q (q (w 0x20240088055001a 0x1a60428001094a 0x23ec00080290325 0x1474127897880e3) (w 0x1b4021806900e2 0xc401b8085009a 0x312026c9b51a52 0x1c6026856d023a)) (q (w 0x18dc47d8cc70305 0xc401b807100d2 0x10c252804d0ada 0x1144042800100da) (w 0x1342b6801d00aa 0x15f200ec159006e 0x2842018c57f04be 0xf0c057403780b6)))) (q (q (q (w 0x2764329808f0f16 0x7401b801d0d76 0xde0a681a8803b 0x2adc1db81ad08e9) (w 0x33a4018404d982e 0x1a60da815880b7 0x1c60ac80ed1409 0x1ee08a87d50051)) (q (w 0x2bec04286310432 0x1cb43958709026e 0x1a40008633161e 0x27c173833900e2) (w 0x26f203fc011001a 0x193c047814f013a 0x27c03f80c381be 0x440348001001a))) (q (q (w 0x30c04f407f80e2 0x440348001001a 0x1dcc04740c380e2 0x10c252815d013a) (w 0x214318811500da 0x44038863300ce 0xdd401140c58002 0x3415485b708d2)) (q (w 0x332069c071003a 0x331c01488a50b42 0x156408a80850cf6 0x1c244b787b10c62) (w 0x3404f86330e16 0x4038801100d2 0x97404e80d2819b 0x31450e88a3019a))))) (q (q (q (q (w 0xb9c140807f0186 0x340088069013e 0x2c1404b407f80e2 0x3404f8339003a) (w 0x18c403d40c38022 0x18cc397896f1696 0x1ee00880690002 0x22f4576805b1695)) (q (w 0x22fc3e980010052 0x3404f801d00d2 0x24035809280b7 0x95406980b312d6) (w 0x10c02d851d0c56 0x290408382e50b56 0x30c042807b1776 0x349401588950472))) (q (q (w 0x3404f83390002 0x22d403488bf0022 0xae00e88bb00e2 0x17bc080801f10f5) (w 0x19c2b68773010a 0x3404f807f0056 0x1a400e800100aa 0x2744dd401f8022)) (q (w 0x1cc0bf80d30eee 0x23ec33d8cc711ee 0x22cc44d828300d2 0x564008801d003e) (w 0xac6b080848057 0x3404f889b0506 0x23ec00e88b30022 0x4a2015c01f00d2)))) (q (q (q (w 0x1d8417f80290026 0x4dc0368043008e 0x15b43b980850bde 0x22cc47d802b00ce) (w 0x402a809f003e 0x1c400e800d00d2 0x2140d389068003 0x4e45a800d013e)) (q (w 0x242c00980d90485 0x2e8c4418687151e 0xad444e89ab1212 0x27bc0008159100a) (w 0x1c400081590d0e 0x1c9c1a688b88027 0x4c006809f0f8a 0xa450e827f013a))) (q (q (w 0x3074402808f0816 0x1b40218ba31356 0x43ce802102b2 0x2b2006c013078e) (w 0x440c2801381b2 0x36000800d010a 0x340008a8f02b1 0x62401682c08003)) (q (w 0x9c413a839702d6 0x28a006c00108d2 0x23ac49c80eb01ce 0x12008c0010fea) (w 0x41a8401d8bea 0x3004037802e803f 0x31ec49840218002 0xa600089451272)))))) (q (q (q (q (q (w 0xa9446b855111f9 0x104c0f0402b8002 0xca45d5802d8ce6 0x40c2f482770cb2) (w 0x31da023c5bf0cfa 0x4f45fe85231456 0x47c195820103f6 0x16fc08185e900da)) (q (w 0x11e33e8a0f008e 0x11c191802d1371 0x19f42df8a0f14ae 0x23f2016c5e90206) (w 0x11e0008017014e 0x1561b3866d158d 0x147450d809b18f1 0x1b44bf81af0c36))) (q (q (w 0x286c002405b8bd2 0x238a033c51d0136 0x223a034cc651582 0x249c4a288eb03fe) (w 0x21bc11e406b8002 0x331c30d895f1486 0x16e03685c300b6 0x1c2457d81d31181)) (q (w 0x2bd445489d10f62 0x5c4a2893111d6 0x1b46048b670732 0x1474016822f008e) (w 0xb6000805b097e 0x15c59d8a290859 0xb4437822102da 0x17a428e859700da)))) (q (q (q (w 0x3022016c05b097e 0x25fc65780671452 0x1b4016810d179a 0x1232016c05b0bd2) (w 0x38c32583e90992 0x7745ef82e50b32 0x1b4021836700aa 0x2bc0fc81f28087)) (q (w 0x1560008576808f 0x223a02bc0011261 0x4460405b8002 0x1b6000890c80cf) (w 0x2512037c0010d49 0x449f40718002 0x1ee00088d680e7 0x24e203fc001057d))) (q (q (w 0x435140858002 0x24e00088fc811f 0x249a04dc0010fe9 0x4454409f8002) (w 0x2b600082c08147 0x7c2057c0011029 0x43d440b38002 0x316000844e8187)) (q (w 0x1d42066c00109fd 0x43f340d38002 0x36600084f081ab 0xfea06fc0010935) (w 0x458a40ed8002 0x3de000817c81e3 0x334a07cc00102d1 0x413040fb8002))))) (q (q (q (q (w 0x40e00081f68203 0x18ba083c0010331 0x4077410d8002 0x3be5e980568003) (w 0x672089c0170135 0x147c65c411d8996 0x6e00d8150823f 0x266a031c02700c5)) (q (w 0xe402641258516 0x4a63c18170809b 0x52a097c47b0449 0x64003413b8ac2) (w 0x3c1e18228800f 0x1204201400f8a3e 0x4f624084068033 0xcc2005c4810015))) (q (q (w 0x11ec09d413f89c2 0x1e00386168277 0xa3403d82890145 0x128c25380fc8287) (w 0x25fc6a480048297 0x15a0a8c4e3027e 0x55604280730b42 0x1a5c51780990e65)) (q (w 0x55406a859f0cfa 0x56e066811482b3 0x56a0aec0e901a1 0x5840ae415982b2) (w 0x920adc2c70596 0x2e82012c14d028e 0x159c03141478a42 0x142424282c880c7)))) (q (q (q (w 0x57605380c4829b 0x3520afc28500b5 0xe720b0c1590986 0x5620b1c51f0786) (w 0x3542cf81610d2a 0x10d412340d582aa 0x258401e83e30832 0xf62328953077e)) (q (w 0x91461f84370039 0x271403e401d8d16 0x9c083407d93c6 0x82409c85d482ab) (w 0xe0c26885ae8273 0xd6402241598cf2 0x2944116813902b2 0x1ed42eb896f0d6a))) (q (q (w 0x2034252834d0f66 0x13c039859f08a6 0x27a09cc10100e2 0x4042e68139046a) (w 0x1b4077810d04fe 0x4060aa80f1002e 0x32c07b80a10129 0x40406240f78136)) (q (w 0x49c0af80668203 0x57408641278066 0x15a080c1270202 0x12bc5b441398b62) (w 0xe6400c415595a2 0x2e94022833319a2 0x17e4116833702b2 0x71422984a514a2))))))) (q (q (q (q (q (q (w 0x12fc28e8597013e 0x1e343b0804f046a 0x16c40368553026e 0x19c08b807100e6) (w 0x2a413c8cca8033 0x255c61581790746 0x640008c590a56 0x41c086827f0bae)) (q (w 0x26c08081270066 0x1b42a980c5009e 0x16c405e87b10b1e 0x19c08b807100e6) (w 0x446654019802e 0xcdc4c889570396 0x8d41c480010052 0x8b404f81570d1a))) (q (q (w 0x9fc00c8aaf069a 0x3140278127021a 0x1e04036855305e6 0x1cc2d880bd0f66) (w 0x5c033811700e2 0x165a00cc01700ae 0x122a014c1dd0bfe 0x134406581550246)) (q (w 0x1cd433c870101fe 0x17742ed823b074e 0x294451987ab0bae 0x114c252880d069a) (w 0x1f43c68087013e 0x6841b4800112ae 0x1b4033809b020e 0x640868357009e)))) (q (q (q (w 0x3bc2d880ed018a 0x600b807100e6 0xd9c02186290051 0x175c03a867909a2) (w 0x1cc04f84a5069a 0x8d4027807100da 0x3bc07685b10002 0x404086801906ae)) (q (w 0x31400b807100e6 0x4009810c8003 0x49c0838027018a 0x6629089f08003) (w 0x1a2c06d85690039 0x9140808127018a 0x6083810d0002 0x18a4292852301ad))) (q (q (w 0x15f40a9857e803b 0xa62bc80d50136 0x2a94233811b0cbd 0x180c4c9403380b2) (w 0xca021c9610216 0x135c06840338ba2 0x50c230809280fb 0x2f619381108153)) (q (w 0x32e015812b0151 0x31a2006c1cf0019 0x18ac0fe8059039e 0xc5c12585e505b6) (w 0x24c19b8339022e 0x454524823300f6 0x194c04540d7819a 0x1ad4097878881b7))))) (q (q (q (q (w 0x294c3c687950efa 0x311c0e7846a81db 0x3284535867881df 0x334402a410186ce) (w 0x305c10283c30202 0x175c077862b0496 0x36c03680f101da 0x35402b80930cbe)) (q (w 0x29240398085009e 0x33408a805b013e 0x114c0a684c681b7 0x1b405787190d6a) (w 0x45c08e872b0e62 0xb9418b8bab06de 0x1ec06580d701b6 0x4545248073009e))) (q (q (w 0x24c02d814f019a 0x2a4c30b40d7813e 0x39c06880fd0232 0x310c06b40db81d2) (w 0x92c030812c81af 0x36c2bd848c81df 0x177429583a702b6 0xe9c20740db8bb6)) (q (w 0xbac26b817301fa 0x45c19c84c701b6 0x1cdc051818901de 0x176c11c858f0e32) (w 0x1d8c3b087650bba 0x114c54e80ed09ce 0x26c065806d01e2 0x35402b807b0126)))) (q (q (q (w 0x29240398085009e 0x128404f80cd022a 0x16c06b8aa503ce 0x3be09a810a81b7) (w 0x134315800d1359 0x35c552832701b6 0x194c0078046801b 0x112c041400f80aa)) (q (w 0x29043e4810f002a 0x1bec35e878d0366 0xe7c299877713c6 0xe410b846902ea) (w 0x40c11c800f078e 0x31c05a80bd0146 0x35c5528327001a 0x1ec04980cb013e))) (q (q (w 0x1cc06a808500ae 0x3606681151492 0x107c20d82f70261 0x317c33f82331756) (w 0x292400684c316ea 0x312006c0cd022a 0x244315400f9492 0x2dc05683d5030e)) (q (w 0x179400485c50292 0x3d200ac3170496 0x11ac6098b6b0726 0x26004865f016e) (w 0x1cc438c86b50299 0xb941b784c70e56 0x1b405784530012 0x27c02d814f00e6)))))) (q (q (q (q (q (w 0x13c08b807b0672 0x24412808a8013 0x23c04980cb002a 0x26007800d0e36) (w 0x145c00280ab0b31 0x17409a81d71a76 0x2a3413a40058496 0xf0c53440159036)) (q (w 0x5460b802f0d6e 0x6240de81d106ce 0x32241b880a3045a 0x1b454e876b0d7a) (w 0x1408b8339029e 0x1603d805b00e6 0x5400e81890159 0x1944002804d0c56))) (q (q (w 0x242508aa50caa 0x23c04f80930196 0x16007800d0e36 0x8c1c98af914f9) (w 0x25e2004c95316d6 0x132c32880090072 0x23c0028c43154a 0x16007800d0e36)) (q (w 0x1c6c002867f0189 0x10ec2384005801a 0x260b183c3027a 0x90a002c0170009) (w 0x36062867f09c6 0x3e1e983cf0a55 0x2f2200ac5b31495 0xedc135401d894e)))) (q (q (q (w 0x4f40778b330756 0x87463f804f0066 0x1f2011c11d0636 0x742848033817e) (w 0x11dc020862a8073 0x66c29f853906ce 0x294411681bb0386 0x5d401c876512de)) (q (w 0x114c00a852d12da 0x3b42ed85dd029e 0x135c0a54039809e 0x1e3454e850914a2) (w 0xe43ba89e30d6a 0x3b42eb85db12fe 0xfc02d807f029e 0x28c229809b009e))) (q (q (w 0x2cc049806d061a 0x51c0588ba08073 0x114301819b023e 0xfc0578038807f) (w 0xc3405180d501e2 0x2cc049806d010a 0x31fc0398057000a 0x5c006809f018a)) (q (w 0x66c01f81668073 0x25fc102811f00aa 0x31fc4bc85f71666 0x14242538032807f) (w 0xe2012c0250a16 0x1e2019c0c5007e 0x2d4402580530b8e 0x874011831b15d2))))) (q (q (q (q (w 0x8e0628033023a 0xce234895108cd 0x6c05f84a30dad 0xa407985db01a2) (w 0x35404280110392 0x3ac074877d0136 0x119a00dc11701ce 0x17dc28e85970ca2)) (q (w 0x27c02b801b198e 0xb1c0e280c3001a 0xb9c027807b0672 0x5c0498023022e) (w 0x1c6400280c50166 0x264c120845c8037 0x17b42b489fb06ce 0x1ca014c67d0ede))) (q (q (w 0x28c00680290036 0x60412e809d15f6 0xb9c4f5825b02f2 0x15c01181170126) (w 0x1406280b3002e 0x132c62483748037 0x9c23384690066 0x45c173825d013a)) (q (w 0x4a406840298146 0x30c2ed860901d6 0x25ec3c086bf0062 0x214014870b0e0a) (w 0xb9c02b809b01aa 0x8dc08b807b0672 0x9c01940298462 0x16c051825d013a)))) (q (q (q (w 0x2ff43288120804f 0xb1c07181c50b2e 0x9c38286bf0186 0x331c2fb851d04aa) (w 0x63c0a0805b0052 0x2eec51e8ae306da 0xb9c027807b0672 0x45c00d872b164a)) (q (w 0x31405980930046 0x3400b809f000a 0x8e19d8b888037 0x6e00b801b00e5) (w 0x2643998a8708cd 0x3400d867d145e 0x160028001018a 0x2e2006c0e90679))) (q (q (w 0x5c042401b85e2 0xa61df8ade804f 0xc60c082f91099 0x3fa019c2130265) (w 0x4c062403983de 0x17b42ab4005800a 0x174c28940138d12 0x189430e82b30406)) (q (w 0xb42b3845b00be 0x258201fc6890bda 0x14037404189c6 0x12e0028070808b) (w 0x37a00fc005003d 0x143e6404d800a 0x176002882a80a7 0x1aa010c0050041)))))))) (q (q (q (q (q (w 0xe8c0034005800a 0x132003c453002a 0x273c03a8ae915ba 0x10940e381c0809b) (w 0x84c003405f894a 0x12945198a5314a2 0x1eac39a87b312de 0x20343d8858f0a5a)) (q (w 0x10c03640078b62 0x29bc051805f000e 0x1ec43d9858f12de 0xb403985b1101a) (w 0x12c02780670af2 0x28406e400786d2 0x8ec18287010fd6 0x541d185dd01fe))) (q (q (w 0x10c0368a5314a2 0xda404d80a700e6 0x14ac025808512ae 0x14b40bc8a6f0146) (w 0x25bc033800701aa 0x2043d887b30b1e 0x13c2528057000e 0x5c04f804b018a)) (q (w 0xb40228cc6800f 0x1c044c68094802b 0x15a4102808901ba 0x1ae30285ed020a) (w 0x294401b824d01ed 0x1cc02f810f08a6 0x1b461583a300d6 0x28c56c809b0086)))) (q (q (q (w 0x1cec0bc81810be2 0x1ed435a87b312de 0x14ac04287b70d7a 0x28d43d8858f01aa) (w 0x12c04f804f094a 0x1c04980d3002a 0x12c062806700ae 0x10c0784007802e)) (q (w 0xb401bc103002b 0xde053803680bf 0xc08483b30721 0x33240c780050022) (w 0x26c08b8339149a 0x1c2406a809f0096 0x1b3401240038112 0x15f421783cb0792))) (q (q (w 0x1635a83f10d92 0x1241f686eb0119 0x46027806b01ca 0x142be82150b01) (w 0xc161801107e2 0x414102808900f6 0x10c03680f10bda 0x28c0c081790a4e)) (q (w 0x34c2f8873b15b2 0x1cd435e80370126 0x1eac3da87b70f02 0x21404087b10f66) (w 0x1c2a7805f01aa 0x129403380570136 0x27c02580c5009e 0x4c0624003802e))))) (q (q (q (w 0xa002c0010006 0x1e00080c5010e 0x9f2008c0450099 0x1bc405280510192) (w 0xc27d81290dda 0x1c4c2c787eb0a32 0x1afc00683390062 0x6c06980230f56)) (q (w 0x1c243db86bd147a 0x3ac03389650f62 0x1c049807b1992 0x1403980570b62) (w 0x33408a804f0096 0x33408a8015002e 0x1cc02b85190146 0x1c0498067000a))) (q (q (w 0x6fa006c0170096 0x30429d854300fe 0x4fc0a88ca708e2 0x4544e0804109c6) (w 0x14640518003019a 0x14039804b00ae 0x45c003809300ce 0x60008017001a)) (q (w 0xe0348ac111e9 0x28ec00c83b90069 0x42b7851d0bee 0x11c2608008800b) (w 0x1e000865308ca 0x2004c30b0001 0x9bc000400d8496 0x27)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,114856217869528184902221915),(2,140203504771241),(3,1053966021286199387),(4,12953559227),(5,734173611150237787),(6,1532083),(7,13134568224771730382857),(8,9408920470710090465467),(9,103366442500260),(11,121),(14,106389051204313616998440985),(15,124),(16,9408920470707942965422),(19,1917034),(20,130857655935142),(21,12886147129),(22,17114734827),(23,140203504943294),(25,4649079464412796297246),(28,188186230592479742650573094916),(29,8265046674112244949145),(30,8855446072211189178536),(31,140203907621065),(32,17114603721),(33,17114407081),(35,109964183380130),(39,2089050),(41,8855509141299683459269),(42,131957033337000),(43,983140),(44,13691617436),(45,10201530392),(46,16108069021),(48,12148162709),(49,16174882969),(50,98417969004711),(54,13422755912),(59,14899650739),(61,983094),(67,17114603713),(73,12885884992),(75,309519165702284252952962465833),(79,15033368672),(81,11275272232),(84,12886278201),(87,123158725328985),(98,254),(106,15704457325),(108,1966192),(112,1148547112495489211),(120,16107765865),(122,1148547111153352890),(124,1153061708111552632),(125,58035117864589986765144212),(129,16107503721),(130,140203907162275),(133,17114407086),(137,5),(139,12483231802),(146,37782510941170765541072921),(156,68727530725485),(157,272246665016362143782068421612678079127577),(174,1974465),(189,11476992167),(207,95668787273890),(224,4612172460519766843466),(230,13134568224771193471017),(239,8338932719702408183966),(258,15973810371),(262,140203706097833),(273,106389641527147773230252111),(282,140203504967873),(308,869299194237984938),(422,309519166034519324155938824265),(531,140203907309727),(544,127558517121190),(630,309519165960660268824035516457),(684,14020088508101866037307),(710,3449113),(711,3449189),(778,96718677764131257345040425),(809,1482915),(858,3514721),(862,3547457),(911,124809402450117),(937,106389051208812818109833241),(1030,14020088508101866299483),(1032,127555496992936),(1193,13154820249),(1207,3481969),(1209,8781708649255677542556),(1212,1925298),(1214,1148550412104376510),(1248,17114603670),(1305,4612194982366664163396),(1320,111225344855152483302449200),(1358,106389641527147772022104089),(1373,1058450378654703779),(1376,1711436585126076507),(1381,14020088508102268952667),(1389,1004406083547447455),(1396,140201558532283),(1432,846779546430947482),(1473,112163609436357),(1540,140203504746662),(1557,13134644787616005333065),(1569,14765432985),(1572,124808261599429),(1580,13134644789265474297892),(1624,999894785660797078),(1655,107215202746519),(1689,71939757254703061325463727),(1700,140202632241327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475463 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x200ac9530001 0x204400040199662 0x8e01d80008037 0x2012c0fb0001) (w 0x194c000403184d2 0xde0238000806b 0x201dcc430001 0xf4000404580ee)) (q (w 0x60308000807b 0xc2008c02d0021 0x119a018c35503ba 0x34cc01040478002) (w 0x8c10280368043 0x5742f68569020a 0xe7c0e64023818a 0x28c031801500da))) (q (q (w 0xc3d8858f0046 0x354027815d00ae 0x7c00b80c5005a 0x11c42608b828007) (w 0xfc271803b002a 0x18aa001c0c50006 0x18c01d80150e3e 0x3122001c003001a)) (q (w 0x1c023862b0982 0x352405d8cb0800f 0x141400784d1019e 0x10c03680af0ea6) (w 0x1ad42138001004a 0x1ed4006858f0b1a 0x53c56081170f62 0x15c04f84a5024a)))) (q (q (q (w 0xb406a804f00b6 0xac049807b018a 0x7c00b800302ba 0x25f467780368003) (w 0xc00080411382 0x601a80c50bda 0x5c09c400381b2 0xca007c003003e)) (q (w 0x142c5288223028a 0x16c057896f0d6a 0x129400a87b30f6a 0x27c4068453069a) (w 0x13c330800f0af2 0x14c078806d00ae 0x3142fb851d000a 0x400b801f0006))) (q (q (w 0x138c022862a800b 0x16062851d000a 0x6e002801b12f1 0xd641bc80650025) (w 0x1644b9802f040e 0x70402e841509a2 0x3d40bd83e90b2e 0x17dc28e83bf0052)) (q (w 0x1ec276809301f2 0x129408b80050146 0x15c2d8804f013e 0x7c0008017018a) (w 0x185403d40138006 0x24c2ac87b70d7a 0x140518013046a 0xc08b80c500ae))))) (q (q (q (q (w 0x6a009c01f002e 0x4c000800500aa 0x2b6c55d81de8027 0x24018835701c2) (w 0x3406280050a3a 0x31400980110026 0x17dc28e80208013 0x2411a8013001a)) (q (w 0x2a006c001018a 0x67c2cb801900ba 0x17dc027851d02f6 0x25c172835f06ba) (w 0x3419b80130152 0x8d404980050146 0x402b80c50012 0x2600f8003002e))) (q (q (w 0x302422083bd00a9 0x4c0068ae90012 0x4002851d018a 0x312004c027000b) (w 0x21c062400b809e 0x2c02b880d013e 0x3600b8003003e 0x4020820d0079)) (q (w 0x7401c4011818a 0x2bc229813b14a2 0x1b40438c2b013e 0x4e00a801100b6) (w 0x66081820d01e1 0x4a00dc001018a 0x6c62c852b073e 0x1ed42c7896f0d6a)))) (q (q (q (w 0xda400687b10f66 0x17742ed85d700ae 0xc007800b0226 0x31400b8009003e) (w 0x27c2528a32801b 0x15c0088041073e 0x5c001801f0016 0x5402d4011818a)) (q (w 0x28cc35a839f153a 0x15c56584a50f6a 0x2c00f8003002e 0x11400340098012) (w 0x24003c09f09c6 0x2c00b80c500da 0x175c0084009800a 0x5c00680930012))) (q (w 0x406285d70032 0x42c30180108013 0x10c081400d818a 0x3600080c5001a) (w 0x1b4078834d000d 0x3140008009001a 0xc00b800b000a 0xf003e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h59 h64 h91 h106 h107 h108 h114 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3940,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1097 70),Z1895,(R u115 Z2849 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4019,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1376,Z2276,Z3294⟩,⟨⟨(R Z630 u69 69),Z4101,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1497,Z2453,Z3545⟩,⟨Z863,Z1626,(R (R Z2725 u49 49) u61 61),Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3961,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),(R u70 Z1951 70),Z2908⟩,⟨⟨Z427,Z4040,Z427,Z427⟩,Z1392,Z2329,Z3314⟩,⟨⟨Z682,(R Z4140 u114 114),Z682,Z682⟩,Z1520,(R u121 (R u115 Z2529 115) 121),Z3602⟩,⟨Z951,Z1694,Z2754,Z3862⟩⟩,⟨⟨⟨Z190,Z3980,Z190,Z190⟩,Z1196,(R u71 Z2003 71),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u107 Z507 107),Z4060,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1426 u91 91),(R u106 Z2366 106),Z3353⟩,⟨⟨Z739,Z4163,Z739,Z739⟩,Z1539,(R u115 Z2636 115),Z3653⟩,⟨Z1002,(R u115 Z1784 115),Z2782,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4001 u114 114),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2061,Z3211⟩,⟨⟨(R Z579 u108 108),Z4081,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1479 u125 125),(R u107 Z2413 107),Z3434⟩,⟨Z792,(R Z1581 u91 91),Z2666,Z3759⟩,⟨(R Z1051 u69 69),Z1841,Z2821,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2866⟩,⟨⟨Z368,(R Z4025 u114 114),Z368,Z368⟩,Z1380,(R (R Z2297 u41 41) u61 61),Z3298⟩,⟨⟨(R u6 Z650 6),Z4108,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1506,(R Z2460 u64 64),Z3566⟩,⟨Z882,Z1638,Z2733,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3966 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),(R u7 Z1973 7),(R u121 Z2943 121)⟩,⟨⟨Z450,Z4045,Z450,Z450⟩,Z1413,Z2337,Z3318⟩,⟨⟨(R u7 Z704 7),Z4145,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,Z2560,Z3613⟩,⟨Z972,(R Z1715 u42 42),Z2758,Z3868⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3984,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1213,Z2016,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z528,(R Z4064 u91 91),Z528,Z528⟩,(R (R Z1451 u25 25) u61 61),Z2371,Z3376⟩,⟨⟨Z751,Z4167,Z751,Z751⟩,Z1544,(R (R u115 Z2644 115) u123 123),Z3660⟩,⟨Z1019,Z1805,Z2793,Z3902⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4007,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1301,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3245⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,Z1483,Z2418,Z3441⟩,⟨(R u65 Z826 65),Z1587,(R u115 Z2680 115),Z3763⟩,⟨(R u6 Z1060 6),Z1852,Z2834,(R Z3925 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3948,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2882⟩,⟨⟨(R u65 Z399 65),Z4030,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1384,Z2304,Z3302⟩,⟨⟨(R u70 Z667 70),Z4112,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1511,Z2477,Z3572⟩,⟨Z898,(R (R Z1661 u41 41) u49 49),Z2742,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1172,(R u7 Z1978 7),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,Z1417,(R Z2351 u42 42),Z3323⟩,⟨⟨(R u71 Z721 71),(R Z4150 u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,(R (R Z2566 u49 49) u58 58),Z3618⟩,⟨Z976,(R Z1742 u114 114),Z2764,Z3876⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3988,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1260 121),Z2025,Z3198⟩,⟨⟨Z553,(R (R Z4070 u91 91) u114 114),Z553,Z553⟩,Z1460,Z2382,Z3384⟩,⟨Z761,Z1559,Z2658,Z3675⟩,⟨Z1034,Z1814,(R Z2802 u114 114),Z3906⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4011,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1318 u122 122),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,Z1487,Z2422,Z3500⟩,⟨(R u65 Z835 65),(R Z1612 u64 64),Z2690,Z3778⟩,⟨(R u6 Z1071 6),Z1869,(R u115 Z2839 115),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3953,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z2893⟩,⟨⟨(R u65 Z411 65),Z4034,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1388,(R (R Z2323 u105 105) u125 125),Z3306⟩,⟨⟨(R u70 Z674 70),Z4136,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,(R Z2486 u108 108),Z3591⟩,⟨(R u115 Z928 115),(R u65 Z1679 65),(R Z2750 u125 125),Z3854⟩⟩,⟨⟨⟨Z163,Z3976,Z163,Z163⟩,Z1181,(R u71 Z1997 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z468,Z4055,Z468,Z468⟩,Z1421,(R u106 Z2361 106),Z3335⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,(R u115 Z2624 115),Z3629⟩,⟨Z985,(R u115 Z1775 115),Z2770,Z3880⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3992,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1280,Z2043,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z565,(R Z4075 u91 91),Z565,Z565⟩,Z1471,Z2392,Z3390⟩,⟨Z786,Z1569,Z2662,Z3735⟩,⟨Z1041,Z1824,Z2808,(R Z3910 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u59 Z1329 59),Z2240,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z622,Z4097,Z622,Z622⟩,Z1492,Z2432,Z3514⟩,⟨Z854,Z1620,Z2700,Z3793⟩,⟨(R u70 Z1089 70),Z1886,(R u115 Z2844 115),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1099 70),(R Z1900 u69 69),(R u115 Z2850 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4020,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,Z2278,Z3295⟩,⟨⟨(R u6 Z642 6),Z4104,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1499,(R Z2456 u64 64),Z3546⟩,⟨Z868,Z1634,Z2727,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3963,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2909⟩,⟨⟨Z433,(R Z4041 u114 114),Z433,Z433⟩,Z1393,Z2331,Z3315⟩,⟨⟨(R u7 Z688 7),Z4142,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1522,(R u121 Z2531 121),Z3603⟩,⟨Z952,Z1696,Z2755,Z3863⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3981,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,(R u71 Z2004 71),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u107 Z513 107),Z4061,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1428,(R u106 Z2367 106),Z3372⟩,⟨⟨Z745,Z4164,Z745,Z745⟩,Z1540,(R u115 Z2639 115),Z3654⟩,⟨Z1003,(R u115 (R u107 Z1786 107) 115),Z2783,Z3896⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4002 u114 114),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1295 u58 58),(R u106 Z2161 106),(R u59 Z3228 59)⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,(R Z1480 u125 125),(R u107 Z2414 107),Z3436⟩,⟨(R u1 Z795 1),(R Z1582 u91 91),(R Z2672 u51 51),Z3760⟩,⟨(R Z1053 u69 69),(R Z1847 u108 108),(R Z2831 u51 51),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,(R u6 Z1918 6),Z2869⟩,⟨⟨(R u1 Z370 1),Z4027,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1381,(R (R Z2299 u41 41) u61 61),Z3299⟩,⟨⟨(R u6 Z651 6),Z4109,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1508,(R Z2461 u64 64),Z3568⟩,⟨(R Z894 u114 114),Z1639,Z2736,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u106 Z451 106),Z4046,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1414,Z2339,Z3319⟩,⟨⟨(R u7 Z706 7),Z4146,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1528,(R (R Z2562 u49 49) u58 58),Z3615⟩,⟨Z973,(R u106 Z1721 106),Z2760,Z3873⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3985 u91 91),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1249 121),Z2019,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z548,(R Z4065 u91 91),Z548,Z548⟩,(R (R Z1454 u25 25) u61 61),(R u106 Z2372 106),Z3378⟩,⟨Z752,Z1545,(R (R u115 Z2645 115) u123 123),Z3661⟩,⟨Z1022,Z1807,Z2794,Z3903⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4008,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1307,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3246⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,Z1484,(R u107 Z2419 107),Z3445⟩,⟨(R u65 Z828 65),Z1608,(R u115 Z2681 115),Z3764⟩,⟨(R u6 Z1063 6),Z1857,Z2835,(R Z3926 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3949 u91 91),Z35,Z35⟩,(R u7 Z1120 7),(R u70 Z1940 70),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z402 65),Z4031,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1385,Z2306,Z3303⟩,⟨⟨(R u70 Z668 70),Z4132,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,(R Z2482 u108 108),Z3575⟩,⟨Z900,(R u65 Z1670 65),Z2745,Z3830⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z1174,(R u71 Z1991 71),Z3052⟩,⟨⟨(R u106 Z460 106),Z4050,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1418,(R Z2354 u42 42),Z3328⟩,⟨⟨(R u71 Z723 71),(R Z4151 u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,(R Z2567 u58 58),Z3619⟩,⟨Z977,Z1746,Z2765,Z3877⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3989,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),Z2028,Z3199⟩,⟨⟨Z554,(R Z4072 u91 91),Z554,Z554⟩,Z1465,Z2384,Z3385⟩,⟨Z771,Z1560,Z2659,Z3677⟩,⟨Z1035,Z1818,(R Z2804 u114 114),Z3907⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4012,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1319 u122 122),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z616,Z4093,Z616,Z616⟩,Z1488,Z2424,Z3509⟩,⟨(R u65 Z837 65),(R Z1613 u64 64),Z2691,Z3780⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),Z2840,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3954,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),(R u70 Z1947 70),Z2896⟩,⟨⟨(R Z417 u105 105),Z4035,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1389,(R (R Z2325 u105 105) u125 125),Z3307⟩,⟨⟨(R u70 Z676 70),Z4137,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,(R Z2487 u108 108),Z3593⟩,⟨(R u115 Z931 115),(R u65 Z1685 65),(R Z2751 u125 125),Z3859⟩⟩,⟨⟨⟨Z187,Z3977,Z187,Z187⟩,Z1184,(R u71 Z1999 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z474,(R Z4056 u114 114),Z474,Z474⟩,(R Z1422 u91 91),(R u106 Z2362 106),Z3337⟩,⟨⟨(R u71 Z730 71),Z4160,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1536,(R u115 Z2626 115),Z3632⟩,⟨Z998,(R u107 Z1777 107),Z2771,Z3881⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3997,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1291 u25 25) u58 58),Z2054,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z575 u108 108),(R Z4076 u91 91),(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1476 u125 125),Z2398,Z3415⟩,⟨Z787,Z1570,Z2663,Z3737⟩,⟨Z1043,Z1825,Z2809,Z3911⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1339,Z2241,Z3291⟩,⟨⟨Z625,Z4098,Z625,Z625⟩,Z1493,Z2435,Z3515⟩,⟨Z856,Z1622,Z2716,Z3801⟩,⟨(R u70 Z1091 70),Z1889,(R u115 Z2845 115),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2859⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4023,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,Z2280,Z3296⟩,⟨⟨(R u6 Z644 6),Z4105,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,(R Z2458 u64 64),Z3563⟩,⟨Z872,Z1635,Z2729,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3964,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2910⟩,⟨⟨(R Z443 u42 42),Z4043,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1394,Z2332,Z3316⟩,⟨⟨(R u7 Z700 7),Z4143,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1523,(R u121 Z2532 121),Z3610⟩,⟨Z962,Z1699,Z2756,Z3864⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3982,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1207,Z2011,Z3158⟩,⟨⟨(R Z521 u91 91),Z4062,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1431,(R u106 Z2368 106),Z3373⟩,⟨⟨Z746,Z4165,Z746,Z746⟩,Z1541,(R (R u115 Z2641 115) u123 123),Z3656⟩,⟨Z1004,(R u115 (R u107 Z1789 107) 115),Z2787,Z3900⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4005,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1296,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3231⟩,⟨⟨Z584,(R Z4083 u114 114),Z584,Z584⟩,Z1481,(R u107 Z2415 107),Z3437⟩,⟨(R u1 Z798 1),(R Z1583 u91 91),(R u115 Z2678 115),Z3761⟩,⟨(R Z1056 u69 69),(R Z1849 u108 108),(R Z2832 u51 51),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R u6 Z1925 6),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z373 1),Z4028,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1382,(R Z2300 u61 61),Z3300⟩,⟨⟨(R u6 Z653 6),Z4110,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1509,Z2464,Z3569⟩,⟨(R Z895 u114 114),(R u1 Z1644 1),Z2738,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,(R u7 Z1976 7),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u106 Z454 106),Z4047,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1415,Z2343,Z3320⟩,⟨⟨(R u71 Z717 71),(R Z4148 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,(R (R Z2563 u49 49) u58 58),Z3616⟩,⟨Z974,(R u106 Z1724 106),Z2761,Z3874⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3986 u91 91),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1251 121),Z2022,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z551,(R Z4068 u91 91),Z551,Z551⟩,Z1456,(R u106 Z2374 106),Z3380⟩,⟨Z755,Z1546,(R (R u115 Z2646 115) u123 123),Z3670⟩,⟨(R Z1025 u5 5),Z1810,(R Z2800 u114 114),Z3904⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4009,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1312,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3247⟩,⟨⟨(R Z601 u5 5),Z4088,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1485,(R u107 Z2420 107),Z3470⟩,⟨(R u65 Z830 65),(R Z1609 u64 64),(R u115 Z2682 115),Z3775⟩,⟨(R u6 Z1067 6),Z1860,(R u115 Z2837 115),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3950 u91 91),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),(R u70 Z1941 70),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1386,Z2311,Z3304⟩,⟨⟨(R u70 Z670 70),(R Z4133 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,(R Z2483 u108 108),Z3577⟩,⟨Z903,(R u65 Z1673 65),(R Z2747 u125 125),Z3831⟩⟩,⟨⟨⟨Z161,Z3974,Z161,Z161⟩,Z1176,(R u71 Z1993 71),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u106 Z463 106),Z4051,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1419,(R u106 Z2356 106),Z3331⟩,⟨⟨(R u71 Z726 71),(R Z4152 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,(R u115 Z2621 115),Z3620⟩,⟨Z979,(R (R Z1772 u43 43) u51 51),Z2766,Z3878⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3990,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1263 u91 91),Z2033,Z3200⟩,⟨⟨Z556,(R Z4073 u91 91),Z556,Z556⟩,Z1466,Z2385,Z3386⟩,⟨Z775,Z1562,Z2660,Z3690⟩,⟨Z1037,Z1820,(R Z2805 u114 114),Z3908⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4013,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1320 u122 122),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,Z1490,(R u107 Z2425 107),Z3510⟩,⟨Z845,Z1614,Z2693,Z3782⟩,⟨(R u6 Z1077 6),(R Z1875 u5 5),Z2841,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3955,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1144 71),(R u70 Z1949 70),Z2906⟩,⟨⟨Z421,Z4036,Z421,Z421⟩,Z1390,(R (R Z2327 u105 105) u125 125),Z3308⟩,⟨⟨(R u70 Z677 70),Z4138,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1518,(R u121 (R u115 Z2525 115) 121),Z3596⟩,⟨(R u115 Z937 115),(R Z1687 u105 105),(R Z2752 u125 125),Z3860⟩⟩,⟨⟨⟨Z188,Z3978,Z188,Z188⟩,Z1186,(R u71 Z2000 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z477,Z4058,Z477,Z477⟩,(R Z1423 u91 91),Z2363,Z3339⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1537,(R u115 Z2627 115),Z3641⟩,⟨Z1000,(R u115 Z1778 115),Z2776,Z3882⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3999,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1292 u25 25) u58 58),Z2059,(R Z3208 u125 125)⟩,⟨⟨(R Z576 u108 108),Z4077,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1477 u125 125),(R u107 Z2409 107),Z3417⟩,⟨Z789,Z1575,Z2664,Z3746⟩,⟨Z1045,Z1828,Z2810,Z3914⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4017 u91 91),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1343 u25 25),Z2242,Z3292⟩,⟨⟨(R Z627 u69 69),Z4099,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,Z2436,Z3517⟩,⟨Z858,Z1623,(R (R Z2721 u49 49) u61 61),Z3803⟩,⟨(R u70 Z1093 70),Z1890,Z2846,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1102 70),(R Z1902 u69 69),Z2863⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4024,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1379,Z2291,Z3297⟩,⟨⟨(R u6 Z647 6),(R Z4106 u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1505,(R Z2459 u64 64),Z3564⟩,⟨Z873,Z1637,Z2730,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3965 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2911⟩,⟨⟨(R Z446 u42 42),Z4044,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1395,Z2333,Z3317⟩,⟨⟨(R u7 Z701 7),Z4144,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2557,Z3611⟩,⟨Z963,Z1705,Z2757,Z3866⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3983,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1210,Z2013,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z527,(R Z4063 u91 91),Z527,Z527⟩,(R (R Z1450 u25 25) u61 61),Z2369,Z3375⟩,⟨⟨Z749,Z4166,Z749,Z749⟩,Z1543,(R (R u115 Z2642 115) u123 123),Z3658⟩,⟨Z1013,Z1799,Z2788,Z3901⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4006,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1298,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,Z1482,Z2416,Z3439⟩,⟨(R u65 Z824 65),(R Z1585 u91 91),(R u115 Z2679 115),Z3762⟩,⟨Z1057,(R Z1850 u108 108),(R u115 Z2833 115),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3947,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),Z1926,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z396 65),Z4029,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1383,(R (R Z2301 u41 41) u61 61),Z3301⟩,⟨⟨(R u70 Z664 70),Z4111,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,Z2469,Z3570⟩,⟨(R Z896 u114 114),(R u1 Z1647 1),Z2739,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3971,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1170,(R u7 Z1977 7),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u106 Z457 106),(R Z4048 u91 91),(R u106 Z457 106),(R u106 Z457 106)⟩,Z1416,Z2345,Z3321⟩,⟨⟨(R u71 Z720 71),(R Z4149 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,(R (R Z2565 u49 49) u58 58),Z3617⟩,⟨Z975,(R u106 Z1730 106),Z2762,Z3875⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3987,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1252 121),Z2023,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z552,(R Z4069 u91 91),Z552,Z552⟩,Z1457,Z2379,Z3382⟩,⟨Z758,Z1547,Z2647,Z3672⟩,⟨Z1032,Z1812,(R Z2801 u114 114),Z3905⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4010,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1317 u122 122),(R u107 Z2214 107),Z3257⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,Z1486,(R u107 Z2421 107),Z3495⟩,⟨(R u65 Z832 65),(R Z1610 u64 64),(R u115 Z2683 115),Z3776⟩,⟨(R u6 Z1069 6),Z1866,(R u115 Z2838 115),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3951,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z408 65),(R Z4033 u91 91),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1387,Z2317,Z3305⟩,⟨⟨(R u70 Z673 70),Z4135,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,(R Z2484 u108 108),Z3589⟩,⟨(R Z921 u51 51),(R u65 Z1676 65),(R Z2748 u125 125),Z3832⟩⟩,⟨⟨⟨Z162,Z3975,Z162,Z162⟩,Z1178,(R u71 Z1994 71),Z3096⟩,⟨⟨(R u106 Z466 106),Z4054,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1420,(R u106 Z2360 106),Z3333⟩,⟨⟨(R u71 Z727 71),Z4158,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u115 Z2623 115),Z3625⟩,⟨Z982,(R u107 Z1774 107),Z2768,Z3879⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3991,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2042,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z561,(R Z4074 u91 91),Z561,Z561⟩,Z1468,Z2386,Z3388⟩,⟨Z784,Z1564,Z2661,Z3733⟩,⟨Z1039,Z1823,Z2806,(R Z3909 u91 91)⟩⟩,⟨⟨⟨Z315,Z4014,Z315,Z315⟩,(R Z1321 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3262 u123 123)⟩,⟨⟨Z619,(R Z4095 u114 114),Z619,Z619⟩,Z1491,(R u107 Z2427 107),Z3512⟩,⟨Z849,Z1617,(R Z2699 u114 114),Z3783⟩,⟨(R u70 Z1086 70),Z1884,(R u115 Z2843 115),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3956,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1146 71),(R u70 Z1950 70),Z2907⟩,⟨⟨Z424,Z4039,Z424,Z424⟩,Z1391,(R (R Z2328 u105 105) u125 125),Z3309⟩,⟨⟨(R u70 Z679 70),Z4139,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1519,(R u121 (R u115 Z2528 115) 121),Z3598⟩,⟨(R Z945 u91 91),Z1693,Z2753,Z3861⟩⟩,⟨⟨⟨Z189,Z3979,Z189,Z189⟩,Z1191,(R u71 Z2002 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u107 Z504 107),Z4059,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1424 u91 91),Z2365,Z3341⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,Z1538,(R u115 Z2630 115),Z3645⟩,⟨Z1001,(R u115 (R u107 Z1780 107) 115),Z2781,Z3883⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4000,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1293 u25 25) u58 58),Z2060,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z577 u108 108),Z4078,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1478 u125 125),Z2411,Z3433⟩,⟨Z791,Z1576,Z2665,Z3756⟩,⟨Z1048,Z1837,Z2820,Z3915⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4018,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,Z2243,Z3293⟩,⟨⟨(R Z628 u69 69),Z4100,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1496,Z2446,Z3524⟩,⟨Z860,Z1625,(R (R Z2722 u49 49) u61 61),Z3805⟩,⟨(R u70 Z1095 70),Z1892,Z2847,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
