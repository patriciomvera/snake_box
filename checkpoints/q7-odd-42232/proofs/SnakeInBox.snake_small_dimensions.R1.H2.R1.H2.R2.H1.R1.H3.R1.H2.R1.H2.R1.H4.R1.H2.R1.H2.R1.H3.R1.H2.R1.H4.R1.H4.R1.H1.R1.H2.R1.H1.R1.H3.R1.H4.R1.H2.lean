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
private def s2475463 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 3288703019) (lf 1646791) (lf 68727060930661)) (node (node (lf 1319057) (lf 819207) (lf 1319057) (lf 1319057)) (lf 1532083) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 53332555816989) (lf 9482770504547611443392)) (node (node (lf 29139809902627) (lf 138555109113976) (lf 29139809902627) (lf 29139809902627)) (lf 12953575611) (lf 59930162274341) (lf 3244351))) (node (node (node (lf 1220741) (lf 1187845) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 128106595131529) (lf 1135039063399415980)) (node (node (lf 10182836931262867980292) (lf 12080021521) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846777897163571348) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 14832607389) (lf 12483067962) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 139103322218653) (lf 3244301)) (node (lf 10846892702916925472774) (lf 9371810785588751483038) (lf 127558517047462) (lf 3424585))) (node (node (node (lf 237585) (lf 15033475168) (lf 237585) (lf 237585)) (lf 11745452199) (lf 129207314800843) (lf 132507192090799)) (node (node (lf 1237139) (lf 16107044881) (lf 1237139) (lf 1237139)) (lf 1515577) (lf 1802388) (lf 141304358887647)) (node (node (lf 14966841503) (lf 123158724870216) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 140202833862863) (lf 3522841)) (node (lf 89464347826477860678582308) (lf 9445602264933595545776) (lf 16175145129) (lf 3440993))) (node (node (node (lf 1302673) (lf 10200743943) (lf 1302673) (lf 1302673)) (lf 91882494582086001678942224) (lf 13758980293) (lf 62129856913457)) (node (node (lf 50029859676187) (lf 128653061865496) (lf 50029859676187) (lf 50029859676187)) (lf 12953526425) (lf 51133398212635) (lf 141304358904033)) (node (node (lf 8264866511433774596240) (lf 131956428636256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971885) (lf 12986944727638820388896) (lf 3309867)) (node (lf 58827831861283) (lf 1613893) (lf 1630363545428901930) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 1646665) (lf 68727060930605)) (node (node (lf 1543675923) (lf 16107044871) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 14966989007) (lf 1851570)) (node (node (lf 4093878293) (lf 119858847760436) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 68725987057693) (lf 3195139)) (node (lf 55528357437477) (lf 12953575599) (lf 1603340847750348836) (lf 3440961))) (node (node (node (lf 188423) (lf 11274616837) (lf 188423) (lf 188423)) (lf 1433647) (lf 1044949476249731208) (lf 1957999)) (node (node (lf 12147925139) (lf 12885426193) (lf 12147925139) (lf 12147925139)) (lf 12416606359) (lf 132505178595529) (lf 141304224522429)) (node (node (lf 6375596055) (lf 138550948364346) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 1826911) (lf 3162383)) (node (lf 11342766243) (lf 11806208975238779568160) (lf 66528037642341) (lf 3162443))) (node (node (node (lf 1286289) (lf 15704563818) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 1053962173398221003) (lf 140203907735759)) (node (node (lf 84628054252196339615170568) (lf 16912449553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339638497305) (lf 14966907031) (lf 140754603065566)) (node (node (lf 53328528793625) (lf 136352864600136) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 14967070879) (lf 3309861)) (node (lf 89464347826477860678565896) (lf 9445602263833815416992) (lf 136905372803273) (lf 3539297))) (node (node (node (lf 1433735) (lf 12080021511) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 14832771277) (lf 111225344864161882050265136)) (node (node (lf 10404368998033204142098) (lf 139648178307096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622809) (lf 12765570287955624935450) (lf 141304224751841)) (node (node (lf 2617548835) (lf 15704342628) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 141302345474209) (lf 3375413)) (node (lf 129204361732267) (lf 11953832472922519257092) (lf 1071986469458690218) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 99135754527527676485877828) (lf 139104396091627)) (node (node (lf 12013707411) (lf 16912449543) (lf 12013707411) (lf 12013707411)) (lf 1387141674337476628) (lf 14966972615) (lf 141303956185273)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 16980353243) (lf 3416479)) (node (lf 99517145063587) (lf 140200686117023) (lf 16040927431) (lf 3547567))) (node (node (node (lf 1237127) (lf 12482723845) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 58829979607107) (lf 69826572574799)) (node (node (lf 6641530511650192507012) (lf 14630469649) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819259543) (lf 132506252353737) (lf 1153060608667254972)) (node (node (lf 10805829783) (lf 123158187999296) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 69825498701855) (lf 3326223)) (node (lf 11745419427) (lf 141300197744829) (lf 66527500738601) (lf 3359067))) (node (node (node (lf 1679517) (lf 16644087928) (lf 1679517) (lf 1679517)) (lf 35737416622121) (lf 5167996997) (lf 16040943791)) (node (node (lf 101715631349909) (lf 92369177608216) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023593) (lf 14899789974) (lf 140203706269886)) (node (node (lf 53330676293661) (lf 14630551642) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 17114587295) (lf 3309863)) (node (lf 6789194545579406164104) (lf 1450199766641705027) (lf 1117024664621220008) (lf 3457381))) (node (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 15906611405) (lf 141303419363561)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 122610245001371) (lf 141304224555201)) (node (node (lf 15235063971) (lf 17046683748) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 1153045214564843680) (lf 3522869)) (node (lf 129204361715875) (lf 13758963909) (lf 1941613) (lf 3539313)))) (node (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (lf 15906218155) (lf 114912455614661) (lf 139104127639725)) (node (node (lf 1220629) (lf 10200743953) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 53331750412361) (lf 16712007864)) (node (node (lf 12684894365) (lf 105565599039546) (lf 12684894365) (lf 12684894365)) (lf 102816351084699) (lf 15101305037) (lf 3547567)) (node (lf 810740302977712260) (lf 140200551866543) (lf 15235342503) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 13422862408) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 120410282221763) (lf 13503584176538449985582)) (node (node (lf 10671562903) (lf 819217) (lf 10671562903) (lf 10671562903)) (lf 104465954128022) (lf 8855446076609772716176) (lf 8523735103)) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 140202833862875) (lf 3408153)) (node (lf 1384489) (lf 106115557171361) (lf 62129453998121) (lf 3539291))) (node (node (node (lf 385041) (lf 17046741118) (lf 385041) (lf 385041)) (lf 62125695672361) (lf 7315529805) (lf 17114718383)) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622761) (lf 66526963769369) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 138553095848026) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 12986944728738600517712) (lf 3506473)) (node (lf 8560118009301034123400) (lf 13624729795) (lf 59930564976683) (lf 3391851))) (node (node (node (lf 270353) (lf 14630469639) (lf 270353) (lf 270353)) (lf 1482931) (lf 6376005711) (lf 141303419314385)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 122060489179290) (lf 141303419248833)) (node (node (lf 12013887651) (lf 139653681234026) (lf 12013887651) (lf 12013887651)) (lf 69823350956063) (lf 1859747) (lf 3506491)) (node (lf 1053937981860438178) (lf 1468216364241534982) (lf 68726792478821) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 3020251173) (lf 13893165251) (lf 62129722662989)) (node (node (lf 1450129) (lf 1106020) (lf 1450129) (lf 1450129)) (lf 1466531) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 68725718605901) (lf 9482761497348356702400)) (node (node (lf 55528088969251) (lf 139654620758136) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 1603340847951945796) (lf 3350935))) (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 936859236700815496) (lf 1080994218401956012)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 62128917192777) (lf 208915598770268)) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 16980353229) (lf 3260685)) (node (lf 1324083581899038726) (lf 1581121) (lf 130857454583974) (lf 3457353))) (node (node (node (lf 368657) (lf 819205) (lf 368657) (lf 368657)) (lf 12819226795) (lf 129207314768067) (lf 17114734831)) (node (node (lf 1302679) (lf 16107315312) (lf 1302679) (lf 1302679)) (lf 35737953542185) (lf 1605780) (lf 141304358887615)) (node (node (lf 8191210140627843104918) (lf 13422592072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 140202833862815) (lf 3277083)) (node (lf 89464347790445215167578120) (lf 9445602264933595545760) (lf 16712016073) (lf 3473761))) (node (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 91882494649641645491191824) (lf 14832738507) (lf 62129856716849)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 16711688377) (lf 52232909840411) (lf 141304358904001)) (node (node (lf 8265006124671624773776) (lf 136354475212896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971869) (lf 123710025212113) (lf 3178801)) (node (lf 10994520702001000833058) (lf 55530236715075) (lf 131407546245323) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 48933703852101) (lf 68726792429645)) (node (node (lf 1812111379) (lf 16107233392) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 13893198023) (lf 1040505)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 1414163272302936090) (lf 12839366271999406604316) (lf 3219847)) (node (lf 55528894308389) (lf 12953575583) (lf 13134568226422339960868) (lf 3473729))) (node (node (node (lf 319495) (lf 11275378728) (lf 319495) (lf 319495)) (lf 3288719403) (lf 1663051) (lf 69826572574827)) (node (node (lf 99516339658901) (lf 12886089792) (lf 99516339658901) (lf 99516339658901)) (lf 12819308711) (lf 132506252353743) (lf 140754468831452)) (node (node (lf 6375858207) (lf 139650460008506) (lf 6375858207) (lf 6375858207)) (lf 35738222026781) (lf 69825498701915) (lf 3211535)) (node (lf 11745435815) (lf 11806208975238779502624) (lf 62129454227529) (lf 3342667))) (node (node (node (lf 1417361) (lf 16107044869) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 1053962173398212802) (lf 140203907735727)) (node (node (lf 84628054252200188107210760) (lf 16912621692) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279119913) (lf 1818822) (lf 140754603065534)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 140202699612367) (lf 3162407)) (node (lf 97318121824421) (lf 1597507) (lf 136905372803241) (lf 3375461))) (node (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 1558297154224209946) (lf 141304224751809)) (node (node (lf 2885984291) (lf 16107044964) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 1153045214564942032) (lf 3391797)) (node (lf 102815948431523) (lf 11953940561512599404548) (lf 1071986469458493610) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686315) (lf 99135754527523827993837576) (lf 132507057873101)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 1387139475112755220) (lf 16040714439) (lf 17181909224)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 14832853149) (lf 3449251)) (node (lf 99517413499043) (lf 12819325103) (lf 16040927399) (lf 3424579))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 12175256455500821782594) (lf 69826572574767)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 12013854871) (lf 8265082710607389065360) (lf 139104060407996)) (node (node (lf 12819112095) (lf 12885721152) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 69825364451407) (lf 3227925)) (node (lf 11745419427) (lf 106115691389105) (lf 57731139051561) (lf 3391835))) (node (node (node (lf 1679533) (lf 16912449541) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 6241755211) (lf 140203773485263)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 14899789974) (lf 141304359002361)) (node (node (lf 53330676293657) (lf 128657491050586) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021037) (lf 9371954918371161129118) (lf 3408169)) (node (lf 8560118009301034123428) (lf 13356277955) (lf 1925227) (lf 3506533))) (node (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 132507192074417)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 122060556427466) (lf 141303956250849)) (node (node (lf 11476983971) (lf 131957099724906) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 1153045214430625952) (lf 3359035)) (node (lf 129205167055019) (lf 918844288368394372) (lf 62129722712165) (lf 3252619)))) (node (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (lf 11879686309) (lf 128106595147973) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 10201735192) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 62128917192783) (lf 140754200363192)) (node (node (lf 14832378013) (lf 109963645616186) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 16980386013) (lf 3383707)) (node (lf 810742502000967812) (lf 140200551866527) (lf 16040648871) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 14630469637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 129206375243971) (lf 16175194347)) (node (node (lf 10671562903) (lf 1187940) (lf 10671562903) (lf 10671562903)) (lf 101167016493206) (lf 14832672917) (lf 8523604031)) (node (node (lf 14966579355) (lf 138551351017536) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 15101321423) (lf 3424537)) (node (lf 31339370061861) (lf 141300197728441) (lf 66527500509225) (lf 3277149))) (node (node (node (lf 647185) (lf 1187847) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 7315497029) (lf 9372026984762365821102)) (node (node (lf 828750302635278472) (lf 119856968712216) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416622745) (lf 66526426767385) (lf 141304358969585)) (node (node (lf 106113677893785) (lf 139652607492186) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 12986944728738600517664) (lf 3522857)) (node (lf 1400875) (lf 15235342531) (lf 1630363545496281162) (lf 3441003))) (node (node (node (lf 401425) (lf 14630838362) (lf 401425) (lf 401425)) (lf 12550840499) (lf 6375989323) (lf 9445818464107210014928)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 1810525) (lf 9482770506747171700960)) (node (node (lf 15235113123) (lf 136355548954736) (lf 15235113123) (lf 15235113123)) (lf 69823216705567) (lf 15772442819) (lf 3522875)) (node (lf 1053944579064430763) (lf 13490512067) (lf 59930565189709) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 1630403) (lf 62129722662957)) (node (node (lf 1712273) (lf 15704342535) (lf 1712273) (lf 1712273)) (lf 1466515) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 4093911069) (lf 105565196386356) (lf 4093911069) (lf 4093911069)) (lf 1414164371881812010) (lf 68725718605853) (lf 3162371)) (node (node (lf 55528894275619) (lf 139654889193596) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 1603340847951945764) (lf 3375425))) (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 1044945627757707400) (lf 1135037413930401964)) (node (node (lf 10268876947) (lf 12482723857) (lf 10268876947) (lf 10268876947)) (lf 846776247694688404) (lf 101553310987325458780586000) (lf 208915598770236)) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 16980353181) (lf 3293453)) (node (lf 1324083581831888902) (lf 96716463925156082222497824) (lf 130857051930790) (lf 3490121))) (node (node (node (lf 630801) (lf 1089636) (lf 630801) (lf 630801)) (lf 16040452267) (lf 981897982156300482) (lf 16175194319)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 14765555860) (lf 141304358756543)) (node (node (lf 1318945) (lf 128656283091016) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 14967070927) (lf 3522847)) (node (lf 89464347826474012186542088) (lf 9445602264933595480224) (lf 16712016041) (lf 3490145))) (node (node (node (lf 1695889) (lf 11274616839) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 15906480331) (lf 13577312605488510992464)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 12416524441) (lf 1558297154291458122) (lf 141304358772929)) (node (node (lf 8265006124671624741008) (lf 138553498501216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084401006900703232156) (lf 141302345490653) (lf 3211569)) (node (lf 10994736874783114616866) (lf 55530505150531) (lf 130307900137643) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 44535120437257) (lf 68726792429613)) (node (node (lf 10134659219) (lf 16643981319) (lf 10134659219) (lf 10134659219)) (lf 33538661720085) (lf 14966972619) (lf 2039929)) (node (node (lf 6241624093) (lf 12080414772) (lf 6241624093) (lf 6241624093)) (lf 1414164371814563866) (lf 15101305051) (lf 3227907)) (node (lf 55528894341157) (lf 17114341567) (lf 15638225095) (lf 3506497))) (node (node (node (lf 581639) (lf 12080021509) (lf 581639) (lf 581639)) (lf 3288719399) (lf 58829979623499) (lf 62129856929871)) (node (node (lf 12147957909) (lf 13422362641) (lf 12147957909) (lf 12147957909)) (lf 12819308695) (lf 132505178579145) (lf 140754468831420)) (node (node (lf 86441664369572614550798358) (lf 109964048269376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311931) (lf 53332690034719) (lf 3244303)) (node (lf 11745435815) (lf 11806208975238511067168) (lf 62129454227497) (lf 3211601))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 1679437) (lf 17114718443)) (node (node (lf 84628054252200188107194376) (lf 17046683665) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279119897) (lf 1818774) (lf 140754602934462)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665325) (lf 140202699612319) (lf 3211559)) (node (lf 128105521160357) (lf 4765294659) (lf 132506789159081) (lf 3391845))) (node (node (node (lf 1433759) (lf 12482723847) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 14832738501) (lf 13577312605488242360368)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 122610379350219) (lf 141304224686305)) (node (node (lf 2886000675) (lf 16643981412) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 1013431976714698912) (lf 3424565)) (node (lf 129205167038635) (lf 13490495683) (lf 1062978719843958954) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 11611234469) (lf 99135754527527676485877768) (lf 132507057873069)) (node (node (lf 12013756563) (lf 17046683655) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 16040845519) (lf 140754200363192)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 139103053766861) (lf 3482023)) (node (lf 99517413531813) (lf 12819325087) (lf 15637995687) (lf 3178821))) (node (node (node (lf 1630343) (lf 12885426181) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 12175328513094859710530) (lf 69826438324303)) (node (node (lf 1252013892092182534) (lf 15033171985) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12819161239) (lf 8855378520966094717072) (lf 2089087)) (node (node (lf 14966595743) (lf 128655746220096) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 69825364451359) (lf 3277077)) (node (lf 1368227) (lf 141300197744825) (lf 66528037642313) (lf 3440987))) (node (node (node (lf 918828892453732484) (lf 16912523388) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 5436448837) (lf 140203773485231)) (node (node (lf 720660063086346376) (lf 102264782405656) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279021593) (lf 66526963769417) (lf 141304359002353)) (node (node (lf 87046200935750735069642768) (lf 131956025983066) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021021) (lf 1843297) (lf 3424553)) (node (lf 8560081976655523119240) (lf 13624713411) (lf 61030211084363) (lf 3539301))) (node (node (node (lf 1187857) (lf 13422362631) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 1695823) (lf 141303419363537)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 122060556427418) (lf 141303956250817)) (node (node (lf 12013854883) (lf 136355146301546) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 1925347) (lf 3391803)) (node (lf 129205167022243) (lf 1630279) (lf 68727060930667) (lf 3408249)))) (node (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (lf 12685025453) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 53331750395977) (lf 140754200363192)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 15101304989) (lf 3178765)) (node (lf 810742502202318980) (lf 17114325167) (lf 130857454813382) (lf 3375433))) (node (node (node (lf 7379382255801213173892) (lf 14630821978) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 129207314784459) (lf 140203907735787)) (node (node (lf 1253527) (lf 15704342545) (lf 1253527) (lf 1253527)) (lf 104465954029718) (lf 1802436) (lf 69826438225983)) (node (node (lf 12819095703) (lf 139650862661696) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 17114603743) (lf 3473689)) (node (lf 26940786647049) (lf 141300197728417) (lf 16712081641) (lf 3318163))) (node (node (node (lf 385055) (lf 1105937) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 7315628109) (lf 1974385)) (node (node (lf 828750302635262088) (lf 123155503644696) (lf 828750302635262088) (lf 828750302635262088)) (lf 16711622837) (lf 1794139) (lf 141304358969569)) (node (node (lf 123708011454617) (lf 15033204832) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 12986944728738600452128) (lf 3162411)) (node (lf 58827831877675) (lf 15235375299) (lf 1630363545496281130) (lf 3457387))) (node (node (node (lf 663569) (lf 15033171975) (lf 663569) (lf 663569)) (lf 12148170915) (lf 7449731147) (lf 9445818464107210014896)) (node (node (lf 981886983952629915) (lf 136350717116456) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405299277976) (lf 53332555817037) (lf 9482770506747171569856)) (node (node (lf 8338730055520019054755) (lf 138554572243056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732417495893935505438) (lf 15772442787) (lf 3277117)) (node (lf 1053944579064422562) (lf 13893181639) (lf 59930565189677) (lf 3506553))))) (node (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 1695943) (lf 68727060930637)) (node (node (lf 1204243) (lf 15704580202) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 14027448519) (lf 1859763)) (node (node (lf 6241394717) (lf 109963242962996) (lf 6241394717) (lf 6241394717)) (lf 1414164371881811994) (lf 68725987057741) (lf 3187075)) (node (lf 29140078370853) (lf 140200686117051) (lf 1603338648727093284) (lf 3408193))) (node (node (node (lf 73735) (lf 10201636888) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 1044949476249747592) (lf 1135039063399170220)) (node (node (lf 10537312403) (lf 12483436602) (lf 10537312403) (lf 10537312403)) (lf 846777897163456660) (lf 101553901283135817486237712) (lf 208915598639164)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 9298167940976811278492) (lf 3326221)) (node (lf 11342766243) (lf 11806208975238779568176) (lf 1908841) (lf 3539273))) (node (node (node (lf 9887797121271134814212) (lf 15704342533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 1053955576194228418) (lf 16175194287)) (node (node (lf 84628054252200188107210772) (lf 16644186232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023605) (lf 14765555860) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 17114587355) (lf 3178785)) (node (lf 89464347826477860678582280) (lf 9445602264933327044768) (lf 15638012073) (lf 3514795))) (node (node (node (lf 1302663) (lf 11275395112) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 16711622825) (lf 1558297154291458074) (lf 141304224751857)) (node (node (lf 1335331) (lf 139653010145376) (lf 1335331) (lf 1335331)) (lf 9298023808194401697964) (lf 141302345490641) (lf 3309873)) (node (lf 102816082665643) (lf 55530505183301) (lf 1071986469458690250) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 57730333810761) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (lf 1387141674337476644) (lf 16040714443) (lf 1693419987324829752)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 14832853197) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 140200686117039) (lf 15638225063) (lf 3522881))) (node (node (node (lf 1122439) (lf 12080685108) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 12147990677) (lf 13422960712) (lf 12147990677) (lf 12147990677)) (lf 12416508055) (lf 132506252353741) (lf 140754468700348)) (node (node (lf 10805829787) (lf 119859653066816) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 69825498701903) (lf 3293455)) (node (lf 1384615) (lf 11806208974138999439392) (lf 66527500738633) (lf 3342673))) (node (node (node (lf 1417373) (lf 16643981317) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 5436448843) (lf 16040943823)) (node (node (lf 101715094462613) (lf 17046839422) (lf 101715094462613) (lf 101715094462613)) (lf 35737953443865) (lf 1622166) (lf 1153061708313116862)) (node (node (lf 53328528777241) (lf 123159932829786) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 17114587343) (lf 3227943)) (node (lf 128105521225897) (lf 5033730115) (lf 136904835670185) (lf 3424613))) (node (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 122610379350171) (lf 141304224686273)) (node (node (lf 11476967587) (lf 16912449636) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 1153045214564941984) (lf 3473717)) (node (lf 102816082649251) (lf 13758931139) (lf 1071985919098699946) (lf 3506545)))) (node (node (node (node (lf 73733) (lf 3408255) (lf 73733) (lf 73733)) (lf 12684992683) (lf 99135754527527676485861384) (lf 139104127639757)) (node (node (lf 801725406134829203) (lf 17046757502) (lf 801725406134829203) (lf 801725406134829203)) (lf 11363464596172608667668) (lf 1712209) (lf 17181909176)) (node (node (lf 10805813397) (lf 139650057355316) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 139103053766813) (lf 3514795)) (node (lf 774711505958748292) (lf 17114325179) (lf 16040878279) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 12885991488) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 129206509478091) (lf 69826438324271)) (node (node (lf 10268893331) (lf 15033573472) (lf 10268893331) (lf 10268893331)) (lf 104465954128038) (lf 8855446076609906966672) (lf 8523735135)) (node (node (lf 10671579287) (lf 131954281152576) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 15101321435) (lf 3277079)) (node (lf 1433767) (lf 141300197744801) (lf 66528037642281) (lf 3490139))) (node (node (node (lf 253969) (lf 17046683653) (lf 253969) (lf 253969)) (lf 35737416605737) (lf 6241787981) (lf 17114718415)) (node (node (lf 828750302635278484) (lf 105563317338136) (lf 828750302635278484) (lf 828750302635278484)) (lf 12953526453) (lf 53332287234073) (lf 141304359002337)) (node (node (lf 123705863954585) (lf 136354072559706) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 53332690051161) (lf 3457321)) (node (lf 8560118005452542083208) (lf 15235326147) (lf 61030211084331) (lf 3359083))) (node (node (node (lf 139273) (lf 13422878792) (lf 139273) (lf 139273)) (lf 8855301943827497320592) (lf 5436465227) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 11275108392) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 120960977551514) (lf 141303956119745)) (node (node (lf 15235080355) (lf 138554169589866) (lf 15235080355) (lf 15235080355)) (lf 69823350956079) (lf 1859779) (lf 3440955)) (node (lf 837765199746654370) (lf 43435608825923) (lf 62129722712109) (lf 3424633)))) (node (node (node (node (lf 1122437) (lf 1105925) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 128107132035269) (lf 1135039063399416012)) (node (node (lf 10182728842672787832836) (lf 11275477032) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846777897163571364) (lf 62127843418185) (lf 2072701)) (node (node (lf 14832345237) (lf 123157785346106) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 139103322218701) (lf 3195149)) (node (lf 1368103) (lf 17114325151) (lf 130857454813350) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 15033171973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 129206509461699) (lf 132507192090831)) (node (node (lf 10671546515) (lf 15704662122) (lf 10671546515) (lf 10671546515)) (lf 104465551376534) (lf 14765555860) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 119860189937736) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 15101321375) (lf 3490073)) (node (lf 89462576903014139050622984) (lf 7121298999747529801888) (lf 16175145161) (lf 3408225))) (node (node (node (lf 9961593105864873607174) (lf 1187975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91880723694654925561987088) (lf 14027432139) (lf 62129856946225)) (node (node (lf 1269787) (lf 10201366552) (lf 1269787) (lf 1269787)) (lf 12953526441) (lf 52233044189259) (lf 141304358969537)) (node (node (lf 7084274890716363292816) (lf 128657893703776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472861) (lf 12986944728738332016672) (lf 3195179)) (node (lf 58827831894059) (lf 1017924579749298371) (lf 1630362445917274154) (lf 3342701))) (node (node (node (lf 1187977) (lf 15033491552) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 68725987057755) (lf 9482770506746634698944)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 11732696719070832476190) (lf 57731139018789) (lf 3162431)) (node (lf 1417261) (lf 13893181639) (lf 68726792478765) (lf 3539321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafa4c3c0ad0985 0x6bc2d049898b32 0x133a4c6c4011317 0x1c4c405498f817a) (w 0x25a4c9c6a31323 0x17a4cac0df0132 0x100426549978e56 0x266e19d86a49333)) (q (w 0x1a1c4c5499d8c02 0x9ec1a3831c9317 0x186430b8054933f 0x1c14400871c9343) (w 0x124d1c005008e 0x1c2c38f47058e0a 0x1cac38fc0470e17 0x26960bf817c8e57))) (q (q (w 0x17bc112846500a9 0xd544d049a78bd2 0x145628a80549353 0x1f424d5c5750d11) (w 0x3dc27a49ad8e2a 0x26c6090831c935f 0x26ce1cd85510da1 0x26d63e688090fe9)) (q (w 0x26de32486d50d91 0x1aaa4dcc31109e9 0x15e400949bb88ca 0x26fe36d86c8937b) (w 0x1f5a4e0c24b00e5 0x270e40287d7902a 0x17ba4e2c5f90bb5 0x17cc2ee49c78c76)))) (q (q (q (w 0x270624989c09393 0x272e3d488010f29 0x26ea115c22b03c5 0x11c42f649bb88c6) (w 0x2736090852708c6 0x1a4a4e7c333051d 0x274e2de89d18de6 0x275613c82dd0575)) (q (w 0x1e6a4ebc6430d05 0x1cb6396879b8fe6 0x1a3a4ecc4010b41 0x1c5c3d249db8ff6) (w 0x133a4eec7590f4b 0xb8c34b49df8802 0x1c6e38d877293c3 0x1d3a3b9c2e30d29))) (q (q (w 0xa0c009474f8fe6 0x1a9a4f2c28513c7 0x1fe43f449e789fe 0x205440949e98fee) (w 0x27ae4d6876e9027 0x1a5a4f6c2f30d31 0xb6415d49ef8dd6 0xd7402a49f184f2)) (q (w 0x1dc638c877093e7 0xae24fac6290b3d 0x1a4a4fbc27905ae 0x202440349f98dee) (w 0x27f629186aa93f7 0x1b2a4ffc40509a5 0xb7c15e4a018c86 0x171417b86949407))))) (q (q (q (q (w 0x281e1f784bc940b 0x1a9a504c7150ead 0xb7415c4a0b865a 0x195c3644a0d84f2) (w 0xe9c38a878a941f 0xa0415c47578eae 0x284e1a8831c9423 0xc724eec9dd082d)) (q (w 0x173c4f64a1584f6 0x1fdc3fc8788942f 0x286e38987f69433 0x1cfa50ec5c90d25) (w 0x287e3fe873f8f8e 0x1f32510c61d00a9 0x28963cf8a239012 0x1332513c2ef0d2d))) (q (q (w 0x20243b54a298a6e 0x1a5a516c7871457 0x16f43494a2f85ba 0x28ce38987c09463) (w 0x27c251ac24700e5 0xccc4f34a37835e 0x28ee200859c9473 0x1d4a507c54f141d)) (q (w 0x28fe2c38a3d9446 0x290614083970639 0x2842521c1af0b3d 0x26443b64a118702) (w 0x291e1c689f6948b 0x1a9a510c61b1441 0x204c3e54a49948a 0x1d563fc87549497)))) (q (q (q (w 0x7143adc7190eb5 0xd6c3574a4d8ffe 0x294616e8698949f 0x1a4a529c2791355) (w 0x128c2af4a558b86 0x2966199830694af 0x1c3e02f870f0e61 0xbae1758271077d)) (q (w 0x1cc613d8347053d 0x1a5a52dc25d0391 0x1dbc1494a5d85ea 0x1a623e8c7d10e2a) (w 0x18f44df4a5f8b86 0x29860d782ba937f 0xaea531c5750b39 0x19142ce4a65836a))) (q (q (w 0x1e8e3f687a294cf 0x1672534c5bf0b3d 0xd6c1504a6b87fe 0x29be1c686cc94db) (w 0x23ea28ac5170a29 0x332538c9470b66 0x1452539c2c9006e 0x29d635586ad06ba)) (q (w 0x25aa53bc35f0d5d 0x16cc4b84a7194e2 0x18943424a79929a 0x29ee025804d010a) (w 0x23da53ec6470d05 0x250a53fc5b90b56 0x29c453f88f10b5a 0x1914061807294e3)))))) (q (q (q (q (q (w 0x10142ce84d30c8e 0x15429086249503 0x101c5334a8388e2 0x2a164dd844494cf) (w 0x167a543c2df056d 0x27ca544c6470366 0x6bc0ec49f386be 0x2882546c2df1517)) (q (w 0x2a3e35786ad0a4a 0x2a3c4f9861b13f9 0x13c1b346ef8dde 0x20043d4436786d2) (w 0x1ea61ba86be86d3 0x268a4fec9eb0b09 0x38c0738431085a 0x7740f084e709ca))) (q (q (w 0x264e4c987ce9523 0xcec3534a938b06 0x2a5e1c683c6952b 0x1a8a54cc5a91185) (w 0x1c1c3824a9b8bf2 0x171c16a889e8e0b 0x2a7634588ce8e0f 0x1b2a54fc1af150d)) (q (w 0x1c740234aa1871a 0x2a8e2e3859c8e3b 0x21404186d513ad 0xb1c193828e954b) (w 0x2aa604e8290954f 0x2041638a971155 0x81c1d74aab8106 0x189433f4aad841a)))) (q (q (q (w 0x1340258643154a 0x17a557c0850106 0x2ac60a8872b8e56 0x1d34384c8030e11) (w 0x2740634ab3800a 0x16a42c14ab5829a 0x17e43524ab78be6 0x13ec1f084c49573)) (q (w 0x2af61f385829577 0x199255fc4a30cdd 0x9e414f4ac18946 0x26443e74ac385ba) (w 0x1c6638c878e9323 0x1aaa3c7c81d0752 0x1b543564ac58daa 0x2b2622384f8958f))) (q (q (w 0x1682565c68b118d 0x6d42d24acd836a 0x26d64da8584959f 0x20c03f82c11515) (w 0x2b4e19286b295a3 0x2a2a525ca4b0b09 0x2b56041807f05ce 0x199a56bc6ab1195)) (q (w 0xf742224ad984ba 0x1342f585e909da 0x5ec34443dd80ca 0xc3c0fb817915b7) (w 0x1b2435686ab07ba 0x5e6031804b0d96 0x71a1eec1530ab5 0x62c14b4add84ba))))) (q (q (q (q (w 0x28ce51987f695bf 0x217c41285771379 0x2afc38b87ee937b 0x17bc18981f68e2f) (w 0x1a1c031804b0d96 0x2b8605e80da8627 0x36a571c5750bcd 0x226a572c0bd05c2)) (q (w 0x170c2134ae785d2 0x21403f8ae98802 0x1cb6396805e95d7 0x1b9c576c5bd0d05) (w 0x108a577c0850106 0x62c2c24af187c2 0x2bd61f084c295e7 0x21404186430d01))) (q (q (w 0x1b545184af78daa 0x13429e85470a4e 0x2b444d4af98092 0xf840a988a30986) (w 0x16142c1855b0316 0x1c4438987cd0f82 0xb4434787f50fee 0x227c1c684d51156)) (q (w 0x17042d386cb115e 0x231c55286430b7e 0x13ec2f888bb15f2 0x149c36a88b70a52) (w 0x124026853d0a8e 0x14f42a3852715ee 0x1b2a3e6c049009a 0x5e445f4af78c52)))) (q (q (q (w 0xdc457b866682f3 0x1c5e38b87c495ef 0x17c42f9862902f1 0x5e6369866f0cda) (w 0x1f0c2ae815315cd 0x9740bc87eb0e2a 0x1b4c34985a70d2e 0x5e645784a31176)) (q (w 0xc4a38ac09915e9 0xfcc1ea89ab0022 0xf1426186230d8e 0xa4c19280990d5a) (w 0x1340258825051e 0x2c2189c0830102 0xfd426184cf011a 0x1e7c20b841507c2))) (q (q (w 0xdc189876b0e22 0x228c44d818b09ae 0x5e44558a2705f2 0x2bac45788bb0946) (w 0x22dc2948049104a 0x1a5c16088c30a7a 0x5e636986930b4e 0x1562189c2810635)) (q (w 0x1a223b5c4a309aa 0x2b9e00989bd0506 0x277c21180c107da 0x1fc42f88250802) (w 0x1b6454b4af9810a 0x227a54bc0830102 0x1b4c34b82e702f2 0xb4c54b88aa82f3))))))) (q (q (q (q (q (q (w 0x1c4c3fb868f0582 0x22bc2da876b0f82 0x5e446384d915f2 0x230c29e88b70a52) (w 0x10144f1868882f3 0x35405284cf137a 0x1f340bc889b017a 0x209429e85470a4e)) (q (w 0x1fc42f804d0092 0x154a0bcc4fb0102 0x19403085110a36 0x2f417480da8e27) (w 0x1f36040807f0ed7 0x1fde34c82e30dfd 0x201c35186011175 0x128c2ac87bf0e22))) (q (q (w 0x278e46588b71186 0x1a9c57cc9fb0f7d 0x228c0a9833b0ab6 0x1a6437a82dd1156) (w 0x135c4f185bd0d26 0x7224f1c8cb116e 0x26740c588110eb6 0x230c45d825d006e)) (q (w 0x169c2de88ab113e 0x228c16082e305ce 0x159451786970d26 0x22bc3e6889b13c6) (w 0x13ec34588c715d6 0x1c4c46588cf0a52 0x2b406e417982f2 0x278e2f886808e27)))) (q (q (q (w 0x1c4638888070d45 0x201e45f863d0d01 0x1a9a53dc08314f5 0xb8c1e34afb8666) (w 0x1b7c0418081071a 0xa940bf858495fb 0x1fc17a871295ff 0x270c2ee4b018102)) (q (w 0x2c0e2f985849387 0x1a22582c76d0521 0x3dc5644b078502 0x17d43514ac9801e) (w 0x1f163e387c49613 0x227a537c6d914dd 0x1a3a568c2d515a2 0x28ce0a9855b1466))) (q (q (w 0x21404185a713ad 0x2c2e3fa868e93af 0x1a3a586c7ed0fd5 0x3045734b0f89b6) (w 0x2b9e412885f080a 0x132a588c1a90b3d 0x2b9e0bc84cd15ce 0x17e433f863b117d)) (q (w 0x2c4e04280830be2 0x233a58ac7cd1135 0xa1407c4b179596 0x209442f89e49633) (w 0x1840248b1893cb 0x1e863fc87a09633 0x2c1258dc2790d11 0x28c2582c80b0ff2))))) (q (q (q (q (w 0x1fe439d4b1d8dea 0x1f3e3fc87ce8e77 0x1a8c58fc9910b09 0x1c443f34b218b56) (w 0x97433747118cca 0x2c9636986c89647 0x2a5a593c397057d 0x4745104a978582)) (q (w 0xf542234b298042 0x1ca640087289657 0x2bba596c13d09a5 0x942614aef8c86) (w 0xe643654b2f8042 0xcc51a4b318c96 0x2cce23584b2946b 0x2cd61c580b90571))) (q (q (w 0xe8259bc6db0d25 0xec415b4b398282 0x148402a43b18776 0x148c02a43bb8a3e) (w 0xe544e04b3b8a4a 0x9741ba83a6967b 0x2b362bc8acc967f 0x2d0609e81410999)) (q (w 0x2d0e028804f0c45 0x2b625a2c1b5057d 0x6bc15b4b478b5a 0x187c02986209693) (w 0xc6c08989a68c3f 0x27ec3f346218646 0x199c5a5c6a5134f 0x1be42588682969b)))) (q (q (q (w 0x2d461408b48969f 0x5825a9c6011699 0xc6a097c12f021e 0x13fc3514b55842a) (w 0x5d40b9831a96af 0x2d6604c829082eb 0x1c2e023870b0ec9 0x13fc584425f84be)) (q (w 0x1c26384800496b7 0x1f0a5a5cb4b0cc9 0x1fae2af87eb0fda 0x1c925aec5f50d49) (w 0xa42392c0470f7a 0x1a9a5afc09d0686 0xfaa5b0c5090686 0xfae20a8417079a))) (q (q (w 0x2d8e1df81450ac1 0x7e25b2c53d0d99 0x1ca402f4b678432 0x184c30a80548e53) (w 0x2dae09d831c96d3 0x1f621e1c10f0785 0x1fe43b647d99012 0x17962f284f68edb)) (q (w 0x16923eec7ed0fb9 0x193c2f347ed8aea 0x16925b6c4410aea 0xb141d44b6f880e) (w 0x11845954b7182a6 0x4be040812e9657 0x65a0ccc0230331 0x8c0cd41978046)))))) (q (q (q (q (q (w 0x9601283f28337 0x6720b1c08102c5 0x20c13b40238046 0x9de01a89c0833b) (w 0x8aa0b0c08102c1 0xbc01e422b8402 0xee017803a807b 0x57a0b2c08102c9)) (q (w 0x20c139415f8102 0x9d6041827484e7 0x12d2010c0210161 0x21425b40b1810a) (w 0x12ce04284b287e7 0xfa25ac0850971 0x171456a402f805e 0x12de0428b32807f))) (q (q (w 0x129a25cc2ef0e61 0x1f425244a780fa 0xfa600e83e8894b 0x6921fcc02d07f1) (w 0xac0d141a58056 0x68601581a08347 0x2820c7c01b031d 0x6404f40a18032)) (q (w 0x55603c8154813f 0x271a130c07b04c1 0x1ec13149c18aea 0x2d601480b484c7) (w 0x2a224e3c2c11555 0x1b544eb4a898af2 0x284e13d8a1293af 0x2d12555c2e11669)))) (q (q (q (w 0xd459e4ad58506 0x2ad61628ab49667 0x2c82540c00b1501 0x1c340024b218c02) (w 0x1c363918046800b 0x11a390c721008d 0x1cbc02f40478e4e 0x4b63a2812c80bf)) (q (w 0x1eda1e8c79307a1 0x1e443a047238f8e 0x1cbe3c8877a8e4f 0x1ec2096c7910259) (w 0x20243ba4741902a 0x1dd640487b28e8b 0x1d2a1e8c7f907a1 0x20043ae474b9002))) (q (q (w 0x1dee400877e8ebb 0x1cca3afc8030ebd 0x1fcc00247338fe6 0x1c363f1870c800b) (w 0x11a02fc7bd00bd 0xc400940478f06 0x1ae03580128063 0x4a3bfc81f0025)) (q (w 0xd400940338066 0x19e0338012806b 0x4a034c0690025 0x217c009478390ba) (w 0x1e4e43d80128f23 0x4a3d8c86f0025 0x220c00947b390ce 0x1ef643180128f6f))))) (q (q (q (q (w 0x4a3e3c86b0025 0x221c00947e390ee 0x1fe644b80128fe7 0x4a400c88f0025) (w 0x224c009480390fe 0x205643980129013 0x1ca009c88b0025 0x240394007800e)) (q (w 0x2e00580728013 0xea01ec01f0079 0x7c017403b803e 0x5600a877e803f) (w 0x1e42017c8230f05 0x20f43c94073904a 0x1e0e41987b08eff 0x1eda3c8c82b0f65))) (q (q (w 0x209c3de4793908a 0x1ece41787c68f63 0x1fca3dbc8390fc5 0x21643fc47bd9092) (w 0x1f8e42888008f8f 0x20223f9c8411005 0x20dc40a47f990aa 0x4e42680129003)) (q (w 0xeba401c5771501 0x17ba404c153059e 0xa3a40ac5e70432 0x12f240fc2c30316) (w 0x8840cb4823804a 0x273a412c2a30542 0xba446948278316 0x179c40a86269057)))) (q (q (q (w 0xd401985a4905f 0x20de52286a49067 0x20e61998601104e 0x2bec35186011219) (w 0xf541f7882e907b 0x210610985e8905f 0x1a22422c0c10571 0x47c25e484984fe)) (q (w 0x18044b4484d8986 0x1fc00f48518bea 0xa9c13e8196803f 0x5c414f48558542) (w 0x25b242cc27d0d12 0x167242ec5ad0b6e 0xfb4211485f8aee 0x239426b894890c7))) (q (q (w 0x136446c486792c6 0x136c46e486b9282 0x219e433886b09aa 0x1a22435c57b0d11) (w 0xdc20a486f84fa 0x17e44b548738946 0x1e4a428c85112e6 0x160c4b848778b06)) (q (w 0x21fe09d80f890f7 0x220e4bc85f912e1 0x13fc4a9487b90f6 0x54c2ae488792be) (w 0xd401884ce9117 0x124424683de911f 0x17bc40a81f69127 0x2a065b485e6912f)))))))) (q (q (q (q (q (q (q (w 0x2cd60fa8b690bd1 0x5f259ec1b30b49 0x5825a2c2450492 0x13fc4ad4b73826a) (w 0x126c3954b7592ce 0x7d43104b778942 0x223c1ed84ce8c43 0x1224248842696f3)) (q (w 0x153c2a8800a96f7 0x258c27f895696fb 0x2e06193881e96ff 0x1aac357835f1341) (w 0x2e0e17c869686bf 0x2c00380090efd 0x27cc356477f9166 0xd7c29285231342))) (q (q (w 0x1f403c855e9167 0x2e1e2518414970b 0x268a399c7330e41 0xba434b4b8981ce) (w 0x2e362de86949717 0x19b2385c70b04c5 0x121c2594b8f84a6 0x2e4e12e8abe9723)) (q (w 0xe9a34ec2f90d39 0x25125cac25d0586 0x6925cbc9730946 0x6960e481c702d2) (w 0xcbe1978187051d 0xe9a5ccc0bd0571 0x12742ac4b9b84ba 0x2a9a5cec4fd093b)))) (q (q (q (w 0x2f42664b9f82fe 0x161c38a82929743 0x19925d1ca231456 0x277a5d2c4a30c56) (w 0xf341fc4ba7817a 0x128c26b85589753 0x2eb631d859c9757 0x2caa5d7c5110981)) (q (w 0x26843564bb1891a 0x2ed60c5896c9767 0x105a5dbc18b0b15 0x1c0194bb9806e) (w 0x4d41e24bbb8016 0x145e28b8a76977b 0x24da53bc3751265 0x25a25dfc9350c56))) (q (q (w 0x7225e0c96b0c56 0x2eea5e1c07700f6 0x2eea5e2c1b5080e 0x2f140da84d30a8a) (w 0xa0c14287c6978f 0x2f2e0c589709793 0x145e28b89a114e9 0x257a53ac17303ed)) (q (w 0x25725e6c9610c56 0x16fc51d4bcf9702 0x243c315891097a3 0x2f5624c855e97a7) (w 0x1a92137c26f0d09 0x141c24e46859322 0x203c3e2855a893b 0x2f6600487e297af))))) (q (q (q (q (w 0x1c5edc0090f21 0x1c343dd4bdd8016 0x243d9450b8a16 0x1eee45180070016) (w 0xcb45efc1530751 0x2f8e22f84b297c3 0x2e3a5f2c37517c1 0x8141824be78c66)) (q (w 0x2aa2102c3350d4a 0x62c45c43318662 0x9c5c38874866b 0x2ea420b4aa9805a) (w 0x1e1a20bc037082a 0x23c0104b878e8a 0x62c4404ba98222 0x2fa6013802b038a))) (q (q (w 0x156a5f5c1b70b49 0x13da5f6c55f08ae 0x16a447b4bef8276 0x2fce5d484f697e3) (w 0x1a225fac0e309cd 0x2fe61418bf78afa 0x2dc25fdc4910aa5 0x2ffe1ba8bfd864e)) (q (w 0x1a225fac50117e9 0x2fbc2794c01850a 0x13045d484f497df 0xf4c20d80249807) (w 0x301e0a4872a980b 0xdd45cac3271729 0x2dde03e8b769813 0x302e12c86090ccd)))) (q (q (q (w 0x2572606ca4515f5 0x303e47a82c91072 0x19925e7c76d179d 0x1f22250c4a108b6) (w 0xdd45ef4c118e32 0xf54230802497bf 0xeb260ac4bd1827 0x2b4a60bc2cf02a6)) (q (w 0x2be43514c1989f6 0x14246034c1b8ab2 0x135c5d5849d0abe 0x135c20b4c078946) (w 0x30762de8698882f 0x24e25cdc3271735 0x160a60fc2cb0586 0x11c3d74c218be6))) (q (q (w 0x8b413144a5894a 0x15c2611c1c9038a 0xeea612c081010a 0x309e1af8bb306ba) (w 0x15ca614c51b0981 0x3094040808502f2 0x30963e7858482f3 0x19b2615c3351785)) (q (w 0x1992616c07d00f6 0x14ec5dd4c2f961a 0x14846134c318a7e 0x62c5814c2786be) (w 0x130261ac5ad1867 0xf4c0124c378a1a 0x130c28c8c049873 0x107c0584c3b8982)))))) (q (q (q (q (q (w 0x15bc24484670d26 0x1ba428d84c70ae6 0x1cbe3978810883f 0x30f6402874109c9) (w 0x199261fc60112d9 0x1bdc4f04c418c02 0x3116300866e9887 0x792623c6f71705)) (q (w 0x82101c16b0406 0x18ec2cf4c49811a 0x2400580309897 0x225e3438896989b) (w 0xa3a4d1c3e31345 0x313e19d82c50eda 0x75a628c09b0521 0x265a629c1af05ce))) (q (q (w 0x1ef262ac47f0256 0x2e0a62bc5770af2 0x195c3684c598dbe 0x315262ec54f18b7) (w 0xada016c02d0e3e 0x18343524c5585ba 0x15d45d64c5f8682 0x2400387f2975b)) (q (w 0x11441f44c61916e 0x318e1cb831a87d3 0x107e08c811d083d 0x15cc1dc813502bd) (w 0x107c02a846b0ad6 0x146c35586af044a 0xcfc0a683ae8773 0x107e51187e6829b)))) (q (q (q (w 0x18ac2c18c65968e 0xa1c01a4c678b5a 0x3092634c6890122 0x90c5b34c6b8316) (w 0xc8a50aca150642 0xc825b3c31d042e 0x12c42134c6d8432 0x15423786aa98df)) (q (w 0x31c61a983551676 0x31ce1b0836300a9 0xbd463ac0ad0541 0x31e60c6858498ef) (w 0x13da63dc13502c5 0x173c34c4c7d891a 0x320640586a498ff 0x1a5a41bc8370521))) (q (q (w 0x2ec0b14c8385f6 0x321637b8a268177 0xc7a643c541136d 0x2802644c1410276) (w 0x153c3644c8b871a 0x53c2b04c8d8c92 0x324631d8bd0991f 0x1b32649c1f30bd1)) (q (w 0x1b7c36545398a72 0x325e1e78432992b 0x10a23bec70d0ef9 0x115c2084c998962) (w 0x18d4394445787ce 0x327631589c89937 0x327e37a85c90d35 0x1a62650c18b1641))))) (q (q (q (q (w 0xcec1d34ca38b8a 0x7cc1cc8322994b 0x32a60f98322994f 0x1332655c5c10b3d) (w 0xe9a63dc0d518f6 0x128c3364cad840e 0xd441524caf84ba 0x32ce11683a69963)) (q (w 0x32ca0b4c169051d 0x27ec3c34cb38466 0xe9c65bc6a5196b 0x97419d8b4c9973) (w 0x322e3718c8a9977 0x2842514c0bd1451 0x32fe1708cbd817a 0x134a0cec23d0339))) (q (q (w 0x12542f34cc1856a 0x17146294cc389e6 0x331636a86cc98a7 0xafa663c3e30b0d) (w 0x6240e04cc98186 0x63414b4ccb84ae 0x16a43474337866e 0x333e2d68c6a999b)) (q (w 0x3346306833d0d49 0x1b2a669c6d50d95 0x19446494cd58c9a 0x30344e74c938aea) (w 0x335e2e589d0981b 0xa4a66cc5cb0d35 0xe045a84cdb830a 0x1bc46134cdd85be)))) (q (q (q (w 0x337e36b86aa984f 0x65a613cb2f184d 0x338615082a505e6 0x338e3f1868b0f8d) (w 0x33962ba864d0b49 0x3ea673c197053d 0x46c3574ce9822a 0x45c1df4ceb86b6)) (q (w 0x33be37686aa99db 0x134a447cb2f111d 0x33c65978031006a 0x26a2679c46f0049) (w 0x2cbc4d049a9965e 0x15659780549343 0x27ca28acb2f0a29 0x2cbc37749f3965e))) (q (q (w 0x28865978a208ddf 0x2a3a541cb2f1505 0x2cbc5b44a8f965e 0xeee59783ba96d3) (w 0x2de259dcb2f1675 0x2cbc4194b79965e 0xd659780349067 0x1aa019cb2f0065)) (q (w 0x2cbc018406b965e 0x19e59780668063 0x1a2540cb2f1501 0x2cbc3104069965e) (w 0x2cd65978b348c43 0x2f1a1afcb2f06bd 0x2cbc5dd4bc7965e 0x2f165978bc49777))))))) (q (q (q (q (q (q (w 0xee228bcb2f0a2d 0x2cbc63443b9965e 0x22ce59788b298d3 0x31325d9cb2f1765) (w 0x2cbc6184c4d965e 0x31ce5978c729863 0x1caa597cb2f18e1 0x275c54c4c7184b6)) (q (w 0x2a6656983a893af 0x54c66687ff0e32 0x2b4e57384d905a6 0x1241c6839706c9) (w 0x1c3d84cf58096 0x33de44d80090016 0x183a63ecc7d09e9 0x162a307c0470fbe))) (q (q (w 0x15ca3efc01d0036 0x223a67cc4b10df2 0x281267dc27d04fe 0xe3c3654cfd8dbe) (w 0x340636c8cff8cb2 0x1544681c3910d99 0x1264082872a9a0b 0x41624e85590ab6)) (q (w 0xdf61be877b0e39 0x167a24cc60b1579 0x1dee2e0849d835a 0x2af64d083630d5d) (w 0x341e238812100a9 0x1524f6c5c513d9 0xa7c684c34d069e 0x17cc2ed4d0b84f6)))) (q (q (q (w 0xd4413d831a9a1b 0x172c17386949a1f 0x62c4fe8b809a23 0x72c1df49fd8b66) (w 0xc740b9810f032e 0xb5c15382b70636 0x267a087c04f0702 0x43e1c0810f0222)) (q (w 0x20da0b9c0ad0981 0x2643dd81cb8676 0x19406d80d505e2 0x20403f806300c2) (w 0xf1c1c3836c9a27 0x345e1eb8cf29a2b 0x201a68cc3d70049 0x21404185f10bf2))) (q (q (w 0x346e07b84f6900f 0x2a4a68ec0a90989 0x18044614a938c02 0x348630586a29a3f) (w 0x1f3c691c5f90b09 0x349e07b83209a4b 0x277a694cae70979 0x34a468c89bd011a)) (q (w 0x26f657384c1009a 0x156a695c6d70d5d 0x1b5c54e4d2d8292 0x97457b83a69a5f) (w 0x34c622184f295ef 0x5e43748d2f118d 0x11e424186649a5f 0x34d619e83a69a67))))) (q (q (q (q (w 0x1ca69bc32d0d49 0x2c6604a8b19050e 0x296e01b82cf14b5 0xfc44f4d398b72) (w 0x2bb269ec2cf1a77 0x2bb604280830c86 0x204573853d0ad9 0x9546384d3f810a)) (q (w 0x3506174869898e3 0x22ac37286f7162d 0x34fc54e4b1782f2 0x34fe4de8b06953b) (w 0xc143a6875f0405 0x1afc11a862b034a 0x1d1440981c70392 0x1e243c387850eaa))) (q (q (w 0xdc2dc825d074e 0xfc58a889f1a7a 0x230c69788cb065a 0x2142b685290de6) (w 0x233c1ba808115ce 0x229c58b81790dba 0x2b445141799a7e 0x231a101c0990522)) (q (w 0x2b420bcc179153a 0x2bac46342358e0e 0x5e60bc88af153a 0x1c72383c6110d55) (w 0x5fc14f46058c0a 0x17e455c8585064a 0x230c2de8b12953b 0x9e462a4b138c02)))) (q (q (q (w 0xe845ff88a3162f 0x1ad40318061114e 0x31560bc88b70746 0x34be0e28ba30ea5) (w 0xafc3dd819f0316 0x18c0308065141a 0xc946734d3d806e 0x2f7c15781b51146)) (q (w 0x34fc4538c5517fe 0x2cc065873b0f12 0xb3c0a9804b1a7a 0x135c01f889f006e) (w 0x22dc58a8aeb115e 0x842604b1582f2 0x339e142827918ab 0xe823e6c7cd0092))) (q (q (w 0x2b9c3e68b151a7e 0x18c030868b118e 0x22ba3e6c3a30d6a 0x16c42d7889f131a) (w 0x22ba4c6c5a7137a 0xfc575889f0b66 0x1f363e6898d118e 0x2f5258ac10d0e3d)) (q (w 0x2e9c4574bd58a5e 0x22dc26c84d51136 0x8441d74d3d82f2 0x160455f4d438416) (w 0x1e8458681c91772 0x157c3e087c30eaa 0xb3c0a9825d0946 0x822c0c5b3006e)))))) (q (q (q (q (q (w 0x3c4114d45801e 0x2e0c51380209047 0x2afc0dd80c89a8f 0x1c9c3f480b30b16) (w 0x1e9c3d084cf1446 0x945dc84050f3e 0x130425e809907c2 0x171426b889f006e)) (q (w 0xbbc58086991136 0x232c589804d15ce 0x5e445b84a30dd6 0x22ac37a88c30b56) (w 0x2c4e57588af0f9a 0x1242608ae50041 0x2b9c411808100fe 0x13046a38b13009a))) (q (q (w 0x22ac024804d1046 0x2b2c5758ae70f9a 0x208e3218a688f9b 0x1eea534c4d91999) (w 0xdc415b82dd1866 0x1fc43e78719182e 0x27942f986670fd2 0x18a432683fb117e)) (q (w 0x167c2d0825d0b5a 0xfc2e188ab113e 0x18c030806515fa 0x208c4618179116e) (w 0x2b2e4de87cd119e 0x193445f8af1156d 0x230c042807f0b4a 0x26f43e688cf1046)))) (q (q (q (w 0x29a43fa8a230802 0x208c4618acb118e 0x22dc4de87cd119e 0x2b2c463823502f2) (w 0x2d22411c19f046b 0x22ac451838d04f2 0xb5416982cd113e 0xc941504acb8582)) (q (w 0x1c6406383a90132 0x54c3fe87ff0e7e 0xe3446188ab14d2 0x76415b85c106e2) (w 0x1fc4f882d90166 0x22bc26b819f0106 0x2b2c0bc88b71046 0x229a572c7cd119e))) (q (q (w 0x22dc1b8839717fa 0x34fc4534aeb82f2 0x5e445b8bfd15e3 0x1c840c685869627) (w 0x20842af8bed081a 0x16bc0bc88b700ea 0x984250871e881b 0x11e41d78aad0822)) (q (w 0xc9c553848308fe 0x1034095837f00be 0x1d2c3a787630f02 0x8cc0d1874d0ea2) (w 0x2cc0658ab51626 0x1f1438c8aeb057e 0x28ac58687a30e7e 0x1fec3fe87ff1446))))) (q (q (q (q (w 0x20840a98b0f0fea 0x135c0cf885b00ea 0x22bc2d78179116e 0x1f344678acb1046) (w 0x18444f8ae50f76 0x2a1a095c06500c6 0x233c09588ab071a 0x4ae44f819f0f9a)) (q (w 0x5a46598ab30341 0x1ffc515871918a2 0x230c1938a690fea 0x75416f85c11156) (w 0xf2c453819b03a2 0x279414082830f76 0x19444f812b04f2 0x18c030804b1042))) (q (q (w 0x22dc42d808300fe 0x233c565819f02f2 0x2e04453412b8f9a 0x19413c82810f76) (w 0x1aba0b4c06300c2 0x97446588c30daa 0xeb44538325065a 0xafc1b883970752)) (q (w 0x1c6406580b302d2 0x1ff43ff8a2b0e7e 0x2b9c0a98b0f0fea 0x5e445b84d7033e) (w 0x1f344678acb0b5e 0x208c457812b006e 0xc9436c86ae82d3 0x233c413828f1196)))) (q (q (q (w 0x28ac578818b0f9a 0xb5c3dd8acb15ce 0x1f34467838d056e 0x1840b488ab033e) (w 0x2c2c095806500c6 0x16bc0bc88b709ae 0x233c41188af1596 0x3140248ce70f9a)) (q (w 0x1804591412b95ce 0x1e8459287e91196 0x128c2c084150a52 0x167c1fa85bd1186) (w 0x135c0cf89bd0b4a 0x2bf44558179116e 0xdc2d987cd119e 0x4ac463803f113e))) (q (q (w 0x13020b4c823115e 0x1cec06681a18132 0x128c12e866d0fd2 0x5a431486431186) (w 0x54c2d982cf006e 0x2bf401f88ab113e 0x1f34467812b118e 0x208c45784d715ce)) (q (w 0x12f2095c179116e 0x68e5dc816987c2 0xe3466a42338f42 0x1f8458a83a886ff) (w 0x34cc368863906e2 0x96c2af85610a52 0x22dc03a882102a6 0x19bc46785d302f2))))))))) (q (q (q (q (q (q (q (q (w 0x103636d8aec84b7 0x16bc2d588c71186 0x276a23cc7cd119e 0xf84694447f935a) (w 0x1a042f884790b06 0x2143e688cf0c86 0x227c16a847f0106 0x21404186830b82)) (q (w 0x11e40bc88b709ae 0x233c20688c70c86 0x1cd405044838f9a 0x208428385090e1a) (w 0x12860bc88b700ea 0x22fc31cc27b1355 0x12845058a9b114e 0x714044818b1146))) (q (q (w 0xdc66580cb019a 0x1b5446584d70256 0x27ec0bc88b702a6 0x1cfc3fd8a090fea) (w 0x22ac1698b0f0ffa 0x233c20688c70dc6 0x120e23c84830f9a 0x120c44f85c11485)) (q (w 0x1f3446789bd0c86 0xdc521889e8907 0x18a42ce83f5082a 0x1fec58687a30cca) (w 0x135c4de8ad1161e 0x5e445b84a308f2 0x120c46188cb0c02 0x9e4141819a8943)))) (q (q (q (w 0xe3416f8a9f03a2 0x20c03f804b035e 0x12842e887cd119e 0x128634684090906) (w 0x157c31485290d91 0x1ff458687c50cca 0x54c1698b0f0ff6 0x180425088ab0e06)) (q (w 0x135c3e688cf1196 0x230c34684a308f2 0x12860bc88b70906 0x2b4c22b825b0c45) (w 0x1340d785a507ea 0x1c643d189bd0096 0x2c8c44f85610ffe 0x1b441b8866f04aa))) (q (q (w 0x1fec58686650c52 0x14a43e688cf0942 0x2c3c3fe87c50abe 0x54c26b847905a6) (w 0x22dc24188c30946 0xdc454c425582f2 0x17cc45f864d0da2 0x157c29482550be2)) (q (w 0x1ff43ff87c50e32 0x2b9c0a982d3161e 0x230c251847909ae 0x12840bc88b70906) (w 0x22fa12ac7cd119e 0x233c36c85f306fe 0x18a4550425b8f9a 0x1fec586825b0cca))))) (q (q (q (q (w 0x22ac54b86d9161e 0x1f3446784a104aa 0x120c46184a308f2 0x233a12ac179116e) (w 0x95446387cd15fa 0x84411b802c84b7 0x19bc336810907ce 0x2ee420a8809182e)) (q (w 0x1e943c587e9019a 0x1d6450487550e7e 0xdc12e8581038e 0x135c03a8821059e) (w 0x5e445b81530946 0x231c12d88ab1a76 0x11e424188c304aa 0x2c6434440758256))) (q (q (w 0x2a4c27f877f09ee 0x2cac01f889f0b5a 0x26f4031806100ca 0x230c5738179116e) (w 0x10a41f683e1081a 0x1b4c465808500fe 0x1d445785c30d26 0x130201fc7cd119e)) (q (w 0x17a42cf8a7518d2 0xfb4313803f0c9a 0x1a4c21484270da6 0x12c02685c3081a) (w 0x26f4042807f00c6 0x22bc57387cd119e 0x27944d5403f80ea 0x131413c8020809b)))) (q (q (q (w 0x13400783ed10d6 0x22bc57380c50092 0x288c2c3404d80ea 0x8461f684bc8257) (w 0x26f4108884900e5 0x190c2df867e80e7 0x30cc2c288c30be2 0x1f3446780850106)) (q (w 0x1cc3dd847f0316 0x6d40d7889f0b62 0x13445f82351596 0x19401f88c709b2) (w 0x5e445b806300c2 0x22bc57387cd119e 0x1b64527403f80ea 0x1a0c31e8a7a809b))) (q (q (w 0x1f3446780850106 0x1d61c386ca80e7 0xea41d7822f04c1 0x180440388c2845f) (w 0x230a11ac7cd119e 0xb44347407380e6 0x8de67a804d1156 0x288c0b4c1690b05)) (q (w 0x2b9c35782370fea 0x17c42e0889f0d96 0x20c04286430d02 0x2a942df88af09aa) (w 0x5e445b87cd119e 0x1fc1788712810b 0x8de01f889b0102 0x160c1f082030989)))))) (q (q (q (q (q (w 0x33343fa8a231456 0x19411b87bb138e 0xfc44d806300c2 0x5e445b84d51186) (w 0xc9404286ab0be2 0x233c57388c70d5e 0x26d466642038f9a 0x1f3446789c70316)) (q (w 0x2c8c4f48ccc846f 0x228c02688ab05a2 0x17c4101889f046e 0x2b9c25184d50d56) (w 0x21446187cd119e 0x1360bc88b7118e 0x21601f8ba71135 0x22ba101c1a7056d))) (q (q (w 0xf22026c04d010a 0x20402580491a2a 0xfc44d82e10106 0x3202042c7cd119e) (w 0x344a11bc33b18d6 0x227c01f889b017a 0x271c04288ab046e 0x18c03080650f76)) (q (w 0x232c11a87cd119e 0x95605682a4810b 0x5ca12dc9bd0d11 0x103601f889b15ce) (w 0x136463804d010a 0x169c2d489d700e5 0x231c3e688cf009a 0x1ce4c688c6809b)))) (q (q (q (w 0x2eb420289e504b5 0x2163e688cf155e 0x22ba12dc1f50bd1 0x22dc4de84d517a2) (w 0x230c463867102f2 0x28ac1474457809a 0x1cc463868f0fea 0x62c2e0889e88f3)) (q (w 0xb1c19d845708f2 0x18c03080650f76 0x233c37188ab118e 0x230c46580850f9a) (w 0x13ec2604085809a 0x216206808488af 0x1f3446780bd148d 0x1974381803f1136))) (q (q (w 0x11e60268179010a 0x1241b6838d077d 0x233c04180810096 0x21432e87030f9a) (w 0x32f423c804d02f2 0x1974381803f1136 0xb840268179010a 0x5e4042865d0e06)) (q (w 0x126026803f1136 0x1aca025c77d0689 0x5bc0cb408386a2 0x20403f80da810b) (w 0x1fe01f889b017a 0x704453819f164d 0x9745158a09154e 0x227c3fa87fb0316))))) (q (q (q (q (w 0xb6c172868f0f76 0x184032807f0582 0x1b54461807300c6 0x13402486d91156) (w 0x2f469e87cd119e 0x12601f889b118e 0x2794026c405099d 0xfc44d80bd0092)) (q (w 0x232c4ce88c28093 0x225a039c6d30db6 0x347c465407f87b2 0x1f3446786d30db6) (w 0x8d456b40818092 0x20657385f10102 0x226a0bccb0d1645 0x65e024803f1906))) (q (q (w 0x2bda11ac6970091 0x309445587890fd2 0x16b411a82c105f2 0x226c0cb889f0316) (w 0x1abc1928081007e 0x1243e688cf15ce 0x184461840d0f76 0x233c577806500c6)) (q (w 0x72a0cbc0490f9a 0x130445582c10132 0xfc44d8b830d2e 0x232c040804915ce) (w 0x18420687bb032e 0x227a0cbc06500c6 0x1cc45541cb999e 0x1f3446781970dbe)))) (q (q (q (w 0x226c0248b010f76 0x1940318061007e 0x8d617d8ca280e7 0x72c024803f1136) (w 0x2c043dd80731016 0x2040cb86db1186 0x233c01f889b0092 0x18c03080650f9a)) (q (w 0x26439f80cc807f 0x1860cf89f48093 0x20da031c3330d49 0x16e45d240658666) (w 0x206006802080e7 0x9e405e82db0575 0xdc16781c8832f 0xbee0a58ab08397))) (q (q (w 0x2eea01fc03f1175 0xfc51a43458012 0x10360d788fc86db 0x1c00580091065) (w 0x11fe5358479807e 0x24003800b1001 0x121c2144483807e 0x15d462b44a1884a)) (q (w 0x189e1208a748b53 0xfa2338c28118c5 0x15e459e43e9879e 0x1c0e323877a8db3) (w 0x20ba3a5c2d31465 0x44402a474f87ae 0xa144224751807e 0x1df62fe8c788ef7))))))) (q (q (q (q (q (q (w 0x319a3a5c4d90e95 0xc415f47818be6 0x2df400480070066 0xd123ddc03f0aa2) (w 0x30c2664345807e 0x92612483448f9b 0x1b2a3f0c13d04ed 0x194c36448078caa)) (q (w 0x201e1ce88069043 0x208e5c08a2d1735 0xdba417c13f0491 0xe406c4845823a) (w 0x5960b18165022e 0x216e242845f07e5 0x3132435c1ef0635 0x3e244bc03f000e))) (q (q (w 0x1804490489b8126 0x62c476489f924a 0x118c22348a39242 0x22ae2d58a92914f) (w 0x2f8a457c21304e5 0x2fc0334485890a 0x127c1f38410817f 0x22ee0788320916f)) (q (w 0x226a0afc11702bd 0x1964368489b826e 0x230e06082be917f 0x7e2463c5c713b1) (w 0x1112465c011087e 0x3362222c48b07b2 0x1aaa467c2f70dea 0x7da4c6c03f157a)))) (q (q (q (w 0x179c2f5857d0486 0x1c005878283ef 0x13da3c1c03f0012 0x23441249b58a1e) (w 0xa1400689d505ba 0x146428e8054937b 0x5045b549c7807e 0x276608a889a93af)) (q (w 0xaec2d087e10b3d 0x2c5ed47e1807e 0x26842f449db807e 0xe745ee49e5807e) (w 0x1b2c3648a0f0282 0xbb442a49e9807e 0x32d469b40ab8156 0x88c15342ed97ca))) (q (q (w 0x4841b54855844a 0xfc68449f58442 0x28d63798a1c9467 0x15bc2b884690161) (w 0x1b2c12482be949f 0xfc0058bd894d7 0x29ee11182a494eb 0x2a5e01f8c730d5a)) (q (w 0xf254cc2e51731 0x2a8601f81d1118e 0x46e056811b0981 0xfc289850f00a9) (w 0x2ab630885ea954b 0x168a557c2e515c1 0x1c0058009006a 0x168a558c03f068a))))) (q (q (q (q (w 0x2ace2df864507fe 0x161c084845b0e41 0x33a2084c28f0526 0x116e190831b0272) (w 0x26824d4c03f1351 0xfc02a49a1807e 0x9de01f827680ab 0xea01ec03f0079)) (q (w 0xfc28a403b807e 0x27ce01f89f28a2b 0x2882377c03f0ddd 0xfc5414a21807e) (w 0x2a3e01f8a8e9507 0x2ca2401c03f1005 0xfc5b44abd807e 0xeee01f83ba9597))) (q (q (w 0x2cea568c03f1665 0xfc5be4ad3807e 0x2e01f800a95af 0x22003c03f000d) (w 0xfc5404009807e 0x188601f86209503 0xd7a570c03f1669 0xfc5e3435f807e)) (q (w 0x2b9e01f8bc495cb 0xee228bc03f0a2d 0xfc45943b9807e 0x2bae01f8bb29167) (w 0x30c2576c03f1899 0xfc6394aef807e 0x2bde01f8b2e95e3 0x342a57ec03f184d)))) (q (q (q (w 0xfc6834b01807e 0x2c2e0f5831a807f 0xada106c20d1959 0x17e44e14b138702) (w 0x10b439549c39572 0xd541a98054962b 0xd2c1a4805486ab 0xc8409c80fa8693)) (q (w 0x15be33c856e8697 0x2233cc6590d95 0x186c5784b1983e2 0x2ca635786ab164f) (w 0x305a597c191053d 0x27ec4f34b3384ba 0x22ce37588b2966b 0x2bc259dc39d117d))) (q (q (w 0x2cf635686ab0a46 0x2cf22e4c5c9166d 0x1a62593ca8f164e 0x173e2e78b6985ce) (w 0xea5b5c51b1a55 0x28725bec2e905ce 0x28b41474b9b8dea 0x10f402a4ba5874e)) (q (w 0x2ece27a84f301e2 0x12f408e846f00a9 0xd5c02a4bbb8982 0x18dc64d4bc586b2) (w 0x2f662cb84ce978f 0x133a5edc3970da1 0x2f40db839515ce 0xb6c13c8b99032e)))))) (q (q (q (q (q (w 0x13605e804c97bb 0x2b941d0815b01f9 0x25c00f813901a6 0x13401980a3174e) (w 0x2f40db81af036a 0xb6c13c8b99032e 0x9e441240d397ba 0xb6c15d81af001a)) (q (w 0x56e05180b704f2 0x134a50cca190d1d 0x15dc3444bdd95ae 0x100e2018bdc97c7) (w 0xcc15c839f06da 0xaec0db815b036a 0x34e06982db04f2 0x56e32b8659112d))) (q (q (w 0x309e0db839d056d 0x225a069c0bd01a5 0x86c13a4b3b9676 0x167c0db847e9863) (w 0xdc526868e88ff 0x1c9c4084a4d85aa 0x1a3c50f80c89867 0x2bb250fc2d5006e)) (q (w 0x30415a81b718ba 0x15e42bb8030989b 0x101c2648b3a98af 0x56c6268c570b4a) (w 0x2cd43c34b3b8182 0x2cca59ac32d17c2 0x136626c85b71432 0x28660db8ae709a5)))) (q (q (q (w 0xafc0db8c5b0689 0xd125f0c2791676 0x2f840db8c4d8a9e 0x2f8613c8b3b057e) (w 0x1fe262dca0f06d9 0x136459a8013164e 0x120c0048cf70efe 0x27a463080070f06)) (q (w 0x1b1c2a7854715ae 0xe741cb837101a6 0xaec16089f1148e 0x2cec13c8be118b6) (w 0x33dc26c80128d8f 0x1c24189db0012 0x195c3218bdd18c2 0xb0436386c904ee))) (q (q (w 0x9e462d82bb13e2 0x2f841ce837101a6 0x134a241cb3b148e 0x136655884790b1a) (w 0x1b1426c840709a5 0xe7459d84830d86 0x195c5b7448397c2 0x1b1e0da85790012)) (q (w 0x101420380070069 0x17d412e8b4c8eff 0x1dfc2694783865a 0x2cec29e86c713b7) (w 0x120e2418be1073a 0x27a613c82d91691 0x1b3e32186e30d9d 0x1544061859b09a5))))) (q (q (q (q (w 0xafc2a886d10dc7 0x9e4241839f0186 0x19ec10f82728907 0x191c44b49f18d06) (w 0x193c44b4a478c8a 0x315c3444b3b8ca2 0x2f8613c8bdd8182 0x2b542cc88490f8d)) (q (w 0x9e42028be1057e 0x21245ee84d29093 0x2126345848304f2 0x291c5eecc570b49) (w 0x1dfa5f0c0c1056a 0x225c15d4c5b8012 0xdb413c82d70712 0x76c4d24c618716))) (q (q (w 0x25e42f989c90b0a 0xaec2d286291676 0x1f6451181b50af2 0x318e06084d2934b) (w 0xf7c51183e1156d 0x1332633c48f0fea 0x132c20287c70182 0x722634c68b0906)) (q (w 0x104a106c20d04ae 0x31ce01b8a1f0e2a 0x136c34787fb0f46 0x8f455042d385a6) (w 0x28dc0c8813d112e 0x31e62bc81b505b2 0xfd416980b30999 0x31e44808c61127a)))) (q (q (q (w 0x23a4424840718d2 0x132c200894d01a6 0x24042dd84830d16 0x10044a68c6918f2) (w 0x34c42484cb080e 0x2532169c68b0906 0x169c2dd8acd0802 0x50412580089093)) (q (w 0x31942c24c69892a 0x24f40bf8c798be6 0x2cec16b8b4512f2 0x2b5415b813f112e) (w 0x12544b8897f18d2 0x2b342d285bf0c52 0x6d416982790802 0x1a2c24188490af2))) (q (q (w 0x4fc52385d09937 0x2b342d28c6915aa 0x161a656c579036a 0x2bd42094cb395ea) (w 0x25c465987d30f4a 0x90c0be817f0536 0xafc15d81410012 0x32b41fa84070992)) (q (w 0x326c4a684db006e 0x9e434689011092 0x6d416980d311d2 0xa6e34584830af2) (w 0x27a42648c690b49 0x6d42bc829b146e 0x2c3e3429b85a6 0x12541258849800e)))))))) (q (q (q (q (q (q (q (w 0x3042674af58282 0x15dc656c7c71937 0x32f624488629967 0xf7a665c5771635) (w 0x32b2666c3e10856 0x1a2c241829b1996 0x25c02487fc995b 0x259c0a9813b161e)) (q (w 0x6dc577893d15ce 0x223c13c82bf13ee 0xdc2dd84db080a 0x240416a8401129a) (w 0x12fa024c4c9146e 0x104c06683e10132 0x1fec3fe87a30e7e 0x54c3a58b0f09f6))) (q (q (w 0x78421a44bf89b6 0x11dc38e83690e0a 0xc3427580ff079e 0x3f622a80df01fa) (w 0x83407e80a9012d 0x1e8c38c8413082a 0x1ffc3a287751412 0x215c58787f50ff6)) (q (w 0x136c0438895119a 0x24ac16a80370b76 0x259c29b868b12b6 0x1dfc49e8393097e) (w 0x1241b8814118c2 0x24042dd803705aa 0x10044478a37129a 0xfd420384c9080a)))) (q (q (q (w 0xb4c294829b195a 0x9e4069848311d2 0x8f434040498d16 0x62c51f81c481a7) (w 0x266207ec3e112e2 0x1f8454f420d997a 0xb4e0608c568537 0x101c44b43cf93be)) (q (w 0xadc061838917c2 0xe0418e44358576 0x120e16f8a6088ab 0xa140db83891185) (w 0x1d2e20285a4897f 0x10145e48a650f8d 0x1ffe05e84cf05c2 0xe2c1c4827708f1))) (q (q (w 0x24040598c7293ef 0x1e8c4fb8a87057e 0x136c2da868f0ff6 0x1f1c4a681b50af2) (w 0xfd420384050802 0x1ffc47482cd12fe 0x27de024868b122e 0x129251fc68d0ba1)) (q (w 0x199423b809d089e 0x1f9c686829314d2 0x288c3eb87710ff6 0x7fc3e587d5135a) (w 0x25c40118c350be6 0x215c0bf8a3f0812 0x245c166897f119a 0x113e34589010b4e))))) (q (q (q (q (w 0x132a252c79b0e41 0x113c5a28aed092a 0x169459d89790c52 0x1fd2227c68b18ae) (w 0x25344b88b0f134a 0x169c22782df118e 0xb344bf81b5159a 0x12448b87ff11d2)) (q (w 0x1a2c62b80c313ee 0x2bb46338b0e889f 0x231c1c4894d12e2 0x25e42d085a7153e) (w 0x30c62b85a51676 0x117c29b84488e43 0x83443183df10b6 0xec51f899907da))) (q (q (w 0x16842d28b3b0e42 0x30c3ff88e912fe 0xfe420a472198ae 0x1e8c38e8799093e) (w 0x6040c387050e12 0x293404e809b0ff6 0x136c50f8b0f006e 0x11d410685b7129a)) (q (w 0x6bc1a289010076 0xf2c390819f036e 0x2cc061844f0f8e 0x25fc44a88cd10ae) (w 0x245c3ff88e9059a 0x133c4fb80490d16 0x158c42d418193ee 0xfb443184bd07be)))) (q (q (q (w 0x1fd2227c03b147e 0x25c40bf8b0f1746 0x113c4638aa1129a 0xb3424a8aed047e) (w 0x16842d385a511d2 0xaa4265868b080a 0x12448b80c30566 0x1a2c5e484050d0e)) (q (w 0x2f2420284cf059b 0x60634587ff0302 0x67c227cbcb1499 0xe2c47482bf09b6) (w 0x16d464d877f1556 0x277c241894d1202 0x340608285097e 0x1a2c48b897f0302))) (q (q (w 0x136c22741818092 0x6dc5738aab11d2 0x245c2028bc9033e 0x10044a685bb0092) (w 0xe2462d444f8d16 0x422241c4070716 0x331c3be8585000a 0x288c51589790316)) (q (w 0x1fd40f889710136 0x136c587824d143e 0x23a4523826b02ce 0x2cc0618aed0f8e) (w 0x10d415f88c305c2 0x240416585bb089e 0x2f244a68483153e 0x215c20384050802)))))) (q (q (q (q (q (w 0x22544668049122e 0xe2c15f40058d16 0x191c00441098186 0x113e2bc85a50c8a) (w 0xed424489e30b09 0x230c6318a230766 0x25c403587f50316 0x25342d38577161e)) (q (w 0x191455985a30b4a 0x24041608049122e 0x10d417088e905be 0x1a2c0028109089e) (w 0x12fc5ee82be8767 0xecc42483890c8e 0x143458109089e 0xece06184ce8213))) (q (q (w 0x169432286471092 0x1a2c08486870506 0x32ca084c181000a 0x4240da8181000a) (w 0x263c47443b58d16 0x245c0c58a4d086b 0x10d2227c0490d16 0x25344b8844f09b6)) (q (w 0x60400285a70b7e 0x4240d78901033e 0xecc1a244358d16 0x6dc1da843514ce) (w 0x160c080050212 0x1362084cc6915e9 0x101c5688393072a 0xece2d789708303)))) (q (q (q (w 0xae404b80a505f9 0x2b9c3e381410276 0x1a340db81af036a 0x2f242668049000a) (w 0xed634584cf080a 0xc9c1488995060d 0xdc400383931256 0x24ac5cf817c886b)) (q (w 0x15e400483930486 0xb9400f80d4889f 0x2c3c2d381d481ab 0x354474803d05fa) (w 0x5fc1d48099028a 0x2a9c50d87870522 0x24ac3bb8745064e 0x1f1c1c9823d086a))) (q (q (w 0xb1c346844f0efe 0x12448b8005127a 0xaec200894d080e 0xed415f814106e2) (w 0x133426784051792 0xcec1d444358d16 0x30a40a28985097f 0x331c382456381aa)) (q (w 0x39c0aa89710e8e 0xc1c1d480e3024a 0x24ac0be832702fe 0x15e400483930486) (w 0x158c05287c702ce 0x23a44b38a2912b6 0xecc3478b0f09aa 0x26b438d87870fea))))) (q (q (q (q (w 0x10d43b787691456 0xaec15f83710282 0x10045e4894d076a 0x133c2668407080a) (w 0x24f4163889510ae 0x1243458917000a 0x101422787c6824b 0x4242d24155880e)) (q (w 0x1fd451581550996 0xab43f085a70d1e 0x315c06182c70562 0x33343e341558182) (w 0x25c45a28ab71a1a 0x1a3415b82fd039a 0x168405e80050092 0x225c59d89790c52))) (q (q (w 0x291c4bf84cb092a 0x30c0608c570b4a 0x1f64166868b024a 0x291c34787f51446) (w 0xb1c2d085a50b4e 0x30462b80bd0186 0x1449e812502aa 0xece3458049122e)) (q (w 0x1df455b8c511345 0x22dc4958979064e 0x9344b881ef03e2 0x233442b8591039e) (w 0xfd426d82c7112a 0x25c20e7c5b502ce 0x2d144bc817f1606 0x2ad40e7859f1676)))) (q (q (q (w 0x288c51587a30e7e 0x1a3c3fa87fb0ffa 0xbf4381897f0b6a 0x225c5e487c7056e) (w 0x5541d98407080a 0x24f4163868d09b6 0x2cc0248917000a 0x315c05e88e90186)) (q (w 0x556092868b0182 0x16fc08482cd056d 0x132c2d085a505fa 0x5544a68401118e) (w 0x2f400280490d1a 0x49434580c118ae 0x253401b80fc8213 0x217c44985a7197a))) (q (q (w 0xec3e384cb092a 0x6d457383451202 0x4240cf81b7035e 0x30c06088e918ae) (w 0x24f41638125017a 0x1243458917000a 0x1261cf8cc8800b 0x56c62b874b0061)) (q (w 0x3f602482bf1186 0xd2084c0c302b5 0x190c6554035880a 0x55605c82bc824b) (w 0x1a220adc4030015 0xfec4c541cf8af2 0x13ec25e41f18b8e 0x130c4268020858f))))))) (q (q (q (q (q (q (w 0xb363258cd28043 0xd1605e82e10579 0xe7c084827709a1 0x13621d9c6cd0d92) (w 0xad42d243b595da 0xed4035857702b6 0xe7c36186c70efe 0xd4269415b873a)) (q (w 0x56c368810915aa 0x1b442cd88c282b7 0x1dfa1dacc63050a 0x318c1da839d073e) (w 0x56c1d943b5801a 0x1b1c447415b876a 0x56c2a8865915ae 0x2bb45bc8478876b))) (q (q (w 0xed4365839d0d8e 0xed60ad854f0aa2 0xa14003839d14d5 0x153c2a883b50182) (w 0x6dc46143b582b6 0x1b62201c285000e 0x6dc15f80fd0992 0xa0c01a85a481fb)) (q (w 0x100c0db80fd0d0e 0x11e207ec5510a9e 0x1b0407e87bb0d0e 0x15442a783b50d8a) (w 0x25920adc15b076b 0x23fc473897d10e6 0x160ad80048807 0xc8c4eb821703f1)))) (q (q (q (w 0x319221ac13b0502 0x223a227cc350be6 0x2c9a26ac2850506 0x15e443744d98daa) (w 0x15442a7889689b7 0x31322b1c99913be 0x14f436445af8aa2 0x16de0718b888b6b)) (q (w 0x2b4c5788195054d 0x261c05684c108da 0x9fc13e8034854f 0x16ee20384ca84ff) (w 0x160c35183e1058d 0x1b42345ca2313f6 0x2cac27b468f8c9a 0x9ec65846c398fa))) (q (q (w 0xd8430e86ac8d8f 0x119c23685728c3b 0x156c09480ca8e43 0xb0c0e241298292) (w 0x144c26047478316 0x1e6e51988ba8f33 0x127c08682090a15 0x199c33286a50d46)) (q (w 0x8260028912821b 0x1aca3fac0051301 0x151427947fb86aa 0x122c27884ca8ffb) (w 0x260a278cc7d0ffa 0xb5c14f47fd800a 0x3e2424cbc50fff 0x90c2f4485b8222))))) (q (q (q (q (w 0x17cc4be486f8496 0x7bc0be487392ee 0x22ee2be886e916f 0x21ce428887312dd) (w 0x9402880f90d85 0x26560368011001a 0x92c4ca841b0db1 0x265612e89328db3)) (q (w 0x13d236cc8bb0db1 0x2245dc1410272 0x13c627888bb0db2 0x13c436cc287039d) (w 0x144029836a89e3 0x269643d89849347 0x25f24ebc8510d49 0x278e4b789771842))) (q (q (w 0x1f8a42dc08f10b5 0x9e453647e3800a 0x286e42d84c093ef 0x244a09cc6c30272) (w 0x133a50fc92700ca 0x28a62a2877f112e 0x240a512ca251771 0x9e415148a39146)) (q (w 0xc1c5c38bde947f 0x249c49c896311ca 0xf540354a4d800a 0xf5c4474a659656) (w 0x1b0c07b83150d12 0xc1a09cc13909e2 0x17d44bf4315864e 0x100c4a54a6992f2)))) (q (q (q (w 0x29ae5e989168807 0x261448b8a6900c5 0x123468d4a699256 0x29942794a6d800e) (w 0x15d44374a65935e 0x286c27a4a878272 0x13c445d8a289437 0x2a9e45d8a1b150e)) (q (w 0x13c469889af19e1 0x17b255acaa70272 0x304c27b83170aea 0xfb4536888e862f) (w 0x2a1c09c84f1062e 0x4e645d8aa7156a 0x278a18bca330549 0x13c651189fb0d46))) (q (q (w 0x25ea45dc6eb13c1 0x278e4b689811526 0x132a278c87309e1 0x4e42368a6d980a) (w 0x34e12580d2950f 0x291c553cd190b49 0x291e60284cf0b7e 0x15141b6813908da)) (q (w 0x278a55aca870282 0x169c55a89e3800a 0x4e428884fb07c2 0x170c6028aa6956b) (w 0xdb426788970496 0x4e42368c050a8a 0x4e655a8a870282 0x2a1e199832d1209)))))) (q (q (q (q (q (w 0x2122553c2db147d 0x2c24491484984f2 0x2ade16c8a3e956b 0x2bec4888b09121d) (w 0x2b5e11e81d095a3 0x225a576c6df144d 0x9ec18b4aef827a 0xa24143888e862f)) (q (w 0x225a581c68915eb 0x7b42f64b0f8a8a 0x90c11e8226964f 0x132c58784ce96f3) (w 0x286c0378b2a961f 0x1c07c4a1b89e6 0x2e1e0c5891481f3 0x304c012846d09e5))) (q (q (w 0x24825cfc5bf1713 0x264454d4a7794ee 0x25c44bc8985134a 0xafc0db8ae4934b) (w 0x21fc44d813b012a 0x304c0128051136a 0x2565cf81390b7e 0x13dc572c13b10b5)) (q (w 0x2c642f44b9f89e6 0x236046888e9793 0x56467c4bcb899e 0x2f7627d89e297a7) (w 0x1302247c48f1655 0x286e50d86c315ca 0x2541f085a717ba 0x2f86031890a97bb)))) (q (q (q (w 0x123e368848f09e5 0x17a42d281e90c4d 0x277c2a488971676 0x106c2ba8b6d0996) (w 0x2f7404a81e98ba2 0x194409d80f88837 0x2e242f389b500a2 0x2db42ba8c13004a)) (q (w 0x180403140f98b8e 0x249457d8910936b 0x2f7407c841a95f7 0x179c12285ec8837) (w 0x106c2888a1a97bb 0x25407c81e88837 0x265447b40958836 0x7a65c288b481f3))) (q (q (w 0x24621e1c1130785 0x8c40f2441b8676 0x1992185c30b060e 0xa7a105c66d0416) (w 0x330a4cac27905b2 0x24c0184c218882 0x31362fa86668127 0x33e15b80cf057d)) (q (w 0x240a62bc4d50d11 0x246220dca870836 0x1a9c5438903152a 0x14e636e853898b7) (w 0x28fc34481711049 0x160a630c27905ba 0x1bc42d4c639322 0x2e7c3618b2b10b7))))) (q (q (q (q (w 0x319e0db82b698cb 0x25a2639cb9f0981 0xb2441c4c9b80e6 0x942368c729957) (w 0x25604a85c31826 0x200245bc8b70011 0x9ec0e74cad8f02 0x130404a80a90fc6)) (q (w 0x24cc2fc89349963 0x4c65687c69967 0x32143c885a90f26 0x16f42e28689039e) (w 0xf8461b85390152 0x254658827b0272 0x135c51288768a73 0x1fcc3d886010946))) (q (q (w 0x1e443db87930ff2 0x16f42e281cf0026 0x13040b980a90b86 0x20c13d83e10b4e) (w 0x14e629c80951962 0x2a945198b55062d 0x9ec29c846d0976 0xc8a29cc0950272)) (q (w 0xcec5ae45a983ea 0x25f431589848f27 0x1fce5c388fe8f63 0x22512c1eb02f9) (w 0x22de2bc88b70366 0x123a5aac545050e 0x6d4512448f8a8e 0x1540f5831b0442)))) (q (q (q (w 0x1b0c07885d107e2 0x1692512c579050e 0x2d425c3c491092a 0xa1c5c388b7039a) (w 0x171c5c481a90af2 0x3dc2478ce3144a 0x25409c86c301ea 0x14c0118b54839b)) (q (w 0x170468d87e3004a 0x2e246098bef0a72 0x73604a81cd0b7e 0x15d43f182890d11) (w 0xc8a247c1cd012a 0xa1c0fa800901ea 0x7345b68c93091e 0x1520e6c0950272))) (q (w 0x13cc27a846101e2 0x16a614385a8891f 0x1a223f1c5c31825 0x13dc2ba85ed0632) (w 0xc6604a81cd0fc6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,121),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,106663500726277),(15,13423149193),(16,107764220362898),(17,98967590600869),(18,112163609419970),(22,1927017100693637863179502787624964),(23,106663500726289),(24,106663500767378),(25,106663836401810),(26,13355991186),(29,11275534473),(30,13423018121),(31,130306960498860),(35,15089778950057228369924),(36,140199679279263),(37,2515206976177037316018260806860804),(38,1597593),(42,13691617436),(47,14942214005766452543494),(48,127558516334631),(49,1711436585125765173),(50,4612172439626495467540),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,911162256478263255050549272617),(58,1153061708312879291),(63,589330490434425815846331203746),(64,810737553594581141),(65,1139540462862295221),(66,94569476980901),(70,106663500767381),(73,106663500800151),(74,8707912661913830965434),(79,1243008891927830546),(80,1243022086335799314),(85,58337607587423674300604569),(88,1080978823360118984),(90,152833727062034),(93,8265006124671490531479),(95,106663500832919),(103,855781796876591253),(105,9445818463005819003055),(106,7379530883386083295380),(124,864783495015989297),(126,1148548761830015151),(130,263409090149580398795993841135296989075763166640652292),(132,17114718359),(134,4237642504136405637113981189373637449480273924),(135,7121289991998317936797),(141,99516608127129),(146,1148550411298611366),(148,7140101456227233525095251621126152),(149,1878058225996693540),(150,130869688240410236721250326),(151,123156108107928),(156,1062977619862528191),(166,96718677547953526690521113),(170,855785095411523737),(173,255),(175,864779649745617045),(176,1008894837821505688),(177,1008911880453079196),(178,554657893206664477826278998166),(180,1603402420871561317),(185,14765432985),(186,855787295844130979),(188,128452537784660947901095977),(192,999908531502538902),(199,10773348923201055662114),(203,12148064409),(204,98967322140834),(205,98967590576290),(206,1080969476504428716),(208,1802261),(209,812155160528607393022594064409),(210,732949363141861793286708338696),(229,732891938021772498227228344345),(230,74962108728769473894981826),(231,1458339),(244,1585390220445679633),(248,110514006286505),(251,71939794188730202729169068),(257,855785096216912035),(258,14020939695025891532845),(260,16644472884),(261,13577312605488242360365),(262,932355637073436808),(264,14765596867),(277,1342104578082299938),(279,6491123774564741343056225133461536),(281,1042412007835688124153831170073),(282,16711491737),(283,37782916828106973918961705),(292,131405465313438),(298,846776247694688409),(301,8781713157805590405283),(303,1541621601013594069809542570573828),(304,11216124826914795126824),(305,11216124835161333678124),(311,77380144848956864553558189),(313,864788446912544936),(314,1080961229026328744),(315,131404995747998),(319,13356146867),(333,70126036335265703949312166),(339,1139511872942579865),(355,1605725),(358,1148557009375183023),(361,1859735),(373,72844901930781155104465056),(374,314474552895283151809292992537),(381,16118471665027722502496899308154044420),(389,777516413555760094552778883098),(393,104466222637226),(394,11584848046354197815322),(395,918837140468826260),(396,71335294376437438951760066),(407,11363460092572981370921),(408,11363460092572981239833),(410,29139809902609),(411,93091014645394101443600404),(418,106115624124569),(420,112163139592379),(421,539799590273130441112164728978),(426,139101912670395),(431,1153060608600146113),(435,1135012671898730676),(436,3187019),(438,113262516822174),(446,12628964190169310571134256116505116676),(447,140754603040961),(472,1157531219791331494),(473,17181958366),(474,2089183),(476,77380587629365827925909656),(477,139103322218668),(481,9445602264933326889115),(487,1859785),(488,1896056129751384131),(494,106389051217826615440973849),(500,178125917454405),(501,54504919585414888494110198018707881988),(505,1080987069898670284),(508,179225630400578),(513,446492340950471451380434478338919046512710),(518,136350650007592),(523,6653437518339012305655446888587289),(525,864793395117137981),(527,3023205),(538,70730388551099426396192927),(546,119860459299015),(551,34156213169750180115161129),(554,869298094726332570),(555,1212509),(557,66801195160903945496641682),(572,1071980969953968286),(575,1071984269831250078),(577,13356245183),(578,123159329726664),(583,8191345281054807646380),(588,13134644787616005333065),(590,1071984269831037097),(592,1044948926493917320),(594,12064512921968861904900),(595,12396716465226540220488),(601,1008921229322191048),(602,1080987069898653896),(603,1067476271016558792),(604,1121502422638174372),(607,96718677547956825762471968),(618,1589427),(620,140204713058485),(621,1482915),(632,126039814934830801486577732),(645,237712598388855283939478208516),(650,139103053766828),(651,1153060608600137921),(668,8707912661913830965429),(689,17114407086),(695,72846377827951733141807264),(704,2292162378420493914619087646171161),(724,1058450378587398298),(727,140202699243687),(730,140754603065569),(731,15121510078609214046209153087049875460),(733,1818831),(740,140204444623049),(743,16711753897),(754,8744815157811736830106),(770,960675626661704320010273554436),(775,2271899778577775211282198008299524),(782,1153060609002479789),(783,138554573168874),(784,71939757254703061325463715),(787,102266125508775),(796,15772115125),(824,140200350539946),(828,140754602672303),(834,196271215050812),(837,1878069771338842213),(839,140203504943294),(846,1153058409375342745),(865,1053963273782206618),(867,1139513522209980564),(871,1148550411030372542),(876,1532067),(881,140203772928159),(887,16980517057),(897,132506319184041),(898,14351864145614343290884),(899,1153060609002922204),(900,14499438098204019703812),(901,2271818061839579567226941136306180),(902,14794631044877875544068),(903,15089787958356128956422),(904,37783101322573159686963280),(905,828761847977156744),(906,565269),(907,106691873031597623897301040),(908,3547457),(909,3383611),(910,14315015698961427202052),(911,14499483139698522718212),(912,1153045213423902880),(913,3514715),(914,14942204997467551956996),(915,3547417),(916,14351918195407746891782),(917,1582216129875072045039775274549252),(918,12064521930267762491398),(919,3121467),(920,869297544769216676),(921,10219838514597906743300),(925,3449113),(927,3514649),(928,3383643),(930,3416379),(931,732891939054790169103742320648),(933,130857051906214),(935,9298240007917838835907),(936,112161730027669),(938,3449129),(939,10957658747848140193840),(941,3547433),(942,3186987),(943,3219755),(949,136899936329864),(950,3449141),(952,3547445),(953,140754200363201),(954,3416411),(957,12752191635),(958,13134563722822712467501),(959,109413085233310),(960,38387564218865824685367337),(961,309519166034514820554163707945),(967,14130498728526183071776),(968,873790697559441448),(969,14020088508102268690485),(972,14698127508),(973,66196215737755668879589533),(976,3449161),(977,3481929),(978,3514697),(980,14093884489946221781051),(984,9372081028500267327595),(985,873797294629208116),(987,900826588974825544),(989,9408843893571224748206),(990,1053948976305422442),(994,3514721),(995,1144020968852832382),(998,1818783),(999,3449189),(1000,1607815856853909524),(1003,3383659),(1004,3416427),(1006,3481963),(1007,1603340847951945733),(1008,8560307168732727623846),(1013,13614134027244456771616),(1014,130857655910566),(1017,9297969753449839763493),(1018,16913465468),(1019,77682855991273380330143968),(1020,1135013769598091388),(1021,1139540462862434491),(1022,17047683198),(1023,869298094323679396),(1024,873803891698974784),(1025,132506722222275),(1027,140754603040943),(1028,96717644530287597978984473),(1033,3383679),(1034,1071985919098699949),(1039,11363649248705603084329),(1040,1153061708111790287),(1041,279804976653797196712353636393),(1042,6789217068525479542932),(1043,93091900251240875556249641),(1045,1121498024120844312),(1047,1076482920313839767),(1049,1071980969148563602),(1051,4612172440176251281428),(1052,37783101282013821784203305),(1054,14020336212679246708795),(1056,8781713157805590323373),(1058,9298023808193998979221),(1060,112163139526820),(1062,1605789),(1064,131957099831405),(1066,1067454278904684692),(1068,103366442524835),(1069,113811936993429),(1070,136347026006057),(1071,130857454584003),(1073,936859236700807304),(1075,1117015866313211993),(1077,7010609527555859275939),(1079,1062978719843868847),(1081,138554573144173),(1083,107601556012066007086334020),(1085,107603769945603031427776580),(1087,1004404981955256466),(1089,1144042956669296749),(1091,8634085152667758051421),(1093,106389051217826614904102937),(1095,13020446866),(1097,1017936125225369795),(1099,113261375897751),(1101,102265051635863),(1103,1080966173539803194),(1105,837768498012176421),(1107,1053963822665654466),(1109,4612194980716792586308),(1111,864788446912536744),(1113,139104932946113),(1117,16980582593),(1119,140202632265903),(1121,104465551376531),(1123,124258304204966),(1125,7637866384454172639403),(1127,136905372475561),(1219,13154820249),(1220,1022426529572208790),(1221,127556637843625),(1222,1153060608600146101),(1223,1622169),(1224,3121509),(1225,196271215050844),(1226,103366241099940),(1227,14462598659850004201478),(1228,1818825),(1229,1711436585125814325),(1230,14020088508101866037301),(1231,869299194237984922),(1232,139104127639708),(1233,1135019818925662394),(1234,76776087758453691225178180),(1235,3121521),(1236,1139541013624758459),(1237,1925298),(1238,3481957),(1239,999920078253678739),(1240,8154316667325106069658),(1241,140203705983135),(1242,14020088508101865988149),(1243,1148557009375445199),(1244,8191345281054270775475),(1245,140754468577483),(1246,1121495824293216403),(1247,1148554810352296158),(1248,132506923385002),(1249,4612181473217049231402),(1250,13356005719799457685578),(1251,15101305004),(1252,13355951676603929239594),(1253,2711877),(1254,623992812530671267157087068330),(1255,11363757331797856657444),(1256,136905372795105),(1257,16712081633),(1258,136901345722518),(1259,1711499815500619836),(1260,121508518387863),(1261,999894785660797078),(1262,89766579425514300381888520),(1263,1646742),(1264,17181909185),(1265,9298276037805577306180),(1266,9335124487216131555484),(1267,1711436584387829820),(1268,12752167081),(1269,2924853),(1270,16711590057),(1271,139104932602040),(1272,633898146676441610717519790248),(1273,139101912703165),(1274,9298154414233064259749),(1275,1139516820946329748),(1276,136904768757953),(1277,3416445),(1278,32644723700696387932299305),(1279,14899765398),(1280,140754603090110),(1281,869299193029902486),(1282,140754200043689),(1283,14765629635),(1284,3481897),(1285,1711436584052072507),(1286,136901949825174),(1287,17181958351),(1288,106115422945430),(1289,1139515171880214682),(1290,586854307718535750471763902618),(1291,136902688022697),(1292,122056999157910),(1293,1053963273782206650),(1294,140754200436937),(1295,614074481177551579073395228692),(1296,139104396091548),(1297,3416421),(1299,140754200043701),(1300,1004423125105131678),(1301,3416373),(1302,2629941),(1303,17181909173),(1304,17181909233),(1305,112162871140533),(1306,136905372737737),(1307,12148088982),(1308,14020088499305101877301),(1309,130857454813385),(1310,2924841),(1311,101167217803412),(1312,140200350539930),(1313,130857454813353),(1314,3121461),(1315,8892380094404589043870),(1316,169882935853116),(1317,1724938037890949156),(1318,41210611604508805778773278520133484570),(1319,77380107905923623541080224),(1320,16712007861),(1321,1925301),(1322,17181909193),(1323,106389641527148872540430368),(1324,11585118262331840045082),(1325,732894659248600801855731433497),(1326,140754199945369),(1327,16711753912),(1328,101167016517782),(1329,130857656189126),(1330,70730351792736861527957666),(1331,132506722255055),(1332,940911205944674543591455359102),(1333,9372026982009962094644),(1334,128108004475077),(1335,140204712902849),(1336,131954818482281),(1337,693273021061307823869334331412),(1338,9150512897751291936888),(1339,864793391560163391),(1340,1144024264971460649),(1341,8744603467186022228116),(1342,9445818460806795624623),(1343,92366560895049),(1344,8892402629447102578844),(1345,1067481769648562348),(1346,9445872496305608679618),(1347,864790092890742843),(1348,132506721837219),(1349,1044936280432255112),(1350,1044941228234580104),(1351,140754468872380),(1352,57491281268285738268900803298793144324),(1353,4612194982366664163396),(1354,1711436584052072501),(1355,77380587426671405947003028),(1356,104465551401113),(1357,1711436585059000412),(1358,7708197118312872177192768889487461),(1359,106115624222889),(1360,68311098002772127777063064),(1361,1071980969618620585),(1362,14832853164),(1363,99516809420948),(1364,99139296414993015154343943),(1365,106114818760857),(1366,9335137999664885350570),(1367,92919471218824),(1368,1071984268488851614),(1369,132505044328614),(1370,114856586777354525418946618),(1371,99517145055380),(1372,1711436585059000380),(1373,9932873797),(1374,1139543212782231701),(1375,111225344855152483302449200),(1376,111225344864161882050404425),(1377,136901815607460),(1378,1148557009375559900),(1379,1148557009375559868),(1380,70730351788226115544768659),(1381,132507057873052),(1382,15570878627),(1383,130857051930787),(1384,114856808354486429422420027),(1385,16980353196),(1386,12752019606),(1387,57732997076640522871013512),(1388,111225344864161882050142249),(1389,11946778787),(1390,732894659248564768110910160904),(1391,93091014622876103306715156),(1392,72846562340430663319314588),(1393,130857723322570),(1394,122608030015637),(1395,109413085274270),(1396,136903157948552),(1397,1153060608599883932),(1398,140204444229813),(1399,113262516879511),(1400,139101912670389),(1401,13134568226422339837993),(1402,13020651699),(1403,1153060606049755323),(1404,3121505),(1405,114856808138313647308800092),(1406,139103993340097),(1407,881470134163235720087026335845),(1408,918837140670292132),(1409,15168192699),(1410,1715904447135522836),(1411,1851579),(1412,1711436585461702748),(1413,7010609527555859259555),(1414,3481969),(1415,120409812222110),(1416,1071984269830987939),(1417,869297544769192102),(1418,145655974592827369775372087065332959723524),(1419,136901949825190),(1420,1058459173606678686),(1421,1851573),(1422,16712081601),(1423,1715930838636208164),(1424,4612194980716792586276),(1425,111225344855152482161532969),(1426,1148557009912447198),(1427,8707921672961711890605),(1428,1153060609002799285),(1429,128656686538949),(1430,122059079803039),(1431,6936804533563976655011),(1432,1153061708514156719),(1433,96718234970215894479085593),(1434,309514329630070912962005499929),(1435,140204444623080),(1436,9371950397727291424942),(1437,131407411396759),(1438,140754468831413),(1439,792320012706673068035182886953),(1440,1564831),(1441,131957302050973),(1442,8818561578617231671459),(1443,111225344864161881848815657),(1444,104465954128041),(1445,37783101322573159686864956),(1446,37783101322573159686701104),(1447,72846562326919315621159088),(1449,37783101322570960462118960),(1451,1711436585126076507),(1452,1387190602873372725),(1453,14020088508102268952667),(1454,1711436585461702716),(1455,11363757330148387692569),(1456,1711436584387518493),(1457,58489946790063844411320230496732643408),(1458,140754602959038),(1459,855786745484386458),(1460,16712007849),(1461,140204712927420),(1463,130857052004518),(1464,96717644530288698296016921),(1465,1008928922883293336),(1466,9371954915616207380573),(1467,2292152470062705267505270049783812),(1468,8707723493685574607012),(1469,1044957722989633672),(1470,16711622793),(1471,9150593986731625611357),(1472,11363649248705535975465),(1473,140754200043673),(1474,1585320401457315857),(1475,124259780911270),(1477,17181909145),(1478,140754200436920),(1479,111225344864159681416126505),(1480,1008921229187940551),(1481,911158025053409143213663985705),(1482,96718234826099056934559785),(1483,8855491107651666583633),(1484,104465954128025),(1485,136905372541121),(1486,106389051217826065685258313),(1487,990912328102264981),(1488,1818777),(1489,15385052987364108312612),(1490,19647332235249631598346276),(1491,1646745),(1492,98966449619093),(1493,106389641527148872808865817),(1494,132506923630790),(1495,16980336788),(1496,128657827389637),(1497,8670969634721742938284),(1498,1116958681842655269),(1499,107598382910851808959569961),(1500,812120101089506725772176728089),(1501,130306893389996),(1502,77379480572492335946268831),(1503,8855491103255029473344),(1504,1080992561953103972),(1505,10920940896786378424337),(1506,112163139592373),(1507,117572721930475793989894150),(1508,71939794188743397875146910),(1509,108864671596693),(1510,8855491120847215517792),(1511,127247707088166044832276521),(1512,132507124908233),(1513,8892344074403931758751),(1514,106390158035979637269012512),(1515,14056855885013754511392),(1516,16040878230),(1517,140203706269883),(1518,1062978719843958959),(1519,792320012116377257676477235225),(1520,114856217815451453128179771),(1521,1597618),(1522,792320013149539043741067051033),(1523,111225861386504544165683241),(1524,10920940896787183771655),(1525,130857051930799),(1526,12986944728738331992096),(1527,120960977551519),(1528,756671265435885608),(1529,8117553791813352095893),(1530,12765583799854018551837),(1531,15772041379),(1532,1925283),(1533,9371954918371161071774),(1534,96717644530288698228908057),(1535,96718751479049958145302553),(1536,1851539),(1537,999920078253621400),(1538,128106796474565),(1539,32154429971678521008880133346533593942607945318404),(1540,96718751551107552183230505),(1541,111225787599531549472956457),(1542,4612100382032457539620),(1543,554647917096469155545944072217),(1544,2892097),(1545,13624737989),(1546,14765613256),(1547,96717644530288697490612249),(1548,139104059367485),(1549,37782916796577930048897104),(1550,16712081592),(1551,1116998264529788969),(1552,8707921672962920112335),(1553,50516667710399487297460785818942865416),(1554,1896074823731028004),(1555,140200082030767),(1556,16980385940),(1557,10920940896787183771665),(1558,1657386792662138897),(1559,15680241429891399876688),(1560,1080961229026295973),(1561,3121433),(1562,13134590746069744132137),(1564,112163609436357),(1565,128108205760660),(1566,1715923141249425482),(1567,1116961435118608493),(1568,111225787599531549473415248),(1569,16711950529),(1570,111225787599528250737033264),(1571,136904298733721),(1572,810733705035440277),(1573,1085496718383661222),(1574,111225787599531549674766384),(1575,15532721495754548740121),(1576,11363464596172608577555),(1577,136900540399752),(1578,990890884538237074),(1579,1851586),(1580,140204444229785),(1581,14020390289414376366172),(1582,17114456254),(1583,1711436584655953965),(1584,136901345738900),(1585,1715930838636208196),(1586,8634067138823836876949),(1587,104465954128047),(1588,131406606360739),(1589,15532644956004581548073),(1590,8744603470484557111450),(1591,8892375602350102462600),(1592,18776927656597554358921924727409786884),(1593,120960977551546),(1594,846777897163571353),(1595,1121499673456427161),(1596,279807698286607006094296686628),(1597,67706930150789202828230792),(1598,120960977592474),(1599,136902688047273),(1600,230905831325756),(1601,140754199847065),(1602,136904298733749),(1603,1148557009375469775),(1604,1004406083547381919),(1605,17114734785),(1606,140754603090127),(1607,106389051208817216625811481),(1608,132506923581641),(1609,129758144192687),(1610,1148554810150625470),(1611,12175256455500821782597),(1612,8892375602350102446216),(1613,7464506128469764497350117766537257),(1614,13356014728647979868202),(1615,1121528811856863416),(1616,37783101282031964866912297),(1617,16711614633),(1618,96718677547956825762471984),(1619,9408897926320587399322),(1620,8670825501388973662362),(1621,37783101282013821582778393),(1623,911158025127196119508502192169),(1625,1053947874310463552),(1626,3121473),(1627,176480005750844),(1628,37782916652445147639250992),(1629,309519166034519324153791029289),(1631,12953542809),(1632,122059079803047),(1634,1148557009375445182),(1635,13134550210372683980836),(1640,1711436584656052269),(1642,140754603040958),(1643,136905372737705),(1645,11363649243757330849812),(1646,12953542825),(1647,1148557009039925468),(1648,75262569062031781549850772),(1650,140203504746662),(1653,9445872482560035266717),(1654,58337681405931764137042069),(1655,1139543212715417820),(1657,130305551278274),(1660,8892344074403931758752),(1661,13020602547),(1662,140204444229801),(1663,140754602696879),(1664,140204712665263),(1665,1153061707239137439),(1666,140754602696863),(1670,13355951676603929239626),(1671,1139515171880214698),(1672,140754200436905),(1675,130307363242181),(1676,124808261599429),(1677,990912328102273171),(1678,120959433875603),(1680,1711436584656273485),(1681,13134644789265474297892),(1682,15532721518847716007972),(1683,8080520683831013228691),(1686,106389051217826615440695321),(1687,257522055614578416143938387976),(1688,1058467972988494019),(1690,96718677547956825762431021),(1691,1711436585125814331),(1692,89464679944441726964629529),(1696,16712007833),(1697,11806407135271382786080),(1698,878300893853974677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20343f380730219 0x26b451187b70f22 0x17d443b85c30b8a 0x1fe400987c70c56) (w 0x13743de8015005e 0x2ec468d83e10b4e 0x5ec5c38008802b 0xa1c0ba831b03de)) (q (w 0x2ec45f785bd002a 0x200462c8c54802b 0x21dc4d6880d1336 0x1fe42de80130bea) (w 0x4e2d387bd0f66 0x4c143886b0011 0x2fbc07880150a96 0xf845d88d1b09ee))) (q (q (w 0x123c1438b0a8027 0x4e4359801314ca 0xc640e680950a72 0x560e7888e8027) (w 0x2ec468d84f70622 0xbe0098319012a 0xbc53289b9039d 0x4e04a83190026)) (q (w 0x2fbc6108bdd0015 0x122424a8680805f 0x4361eb8b0680e7 0x9142d241758026) (w 0x15bc2b6417b8482 0x2e7c3cc887e839b 0x125432d424589ee 0xc662a48b0e8623)))) (q (q (q (w 0x9161ea800f0489 0x123e2a285490015 0x4a29cc2ef053d 0xf542798175048a) (w 0x7ac19140138026 0xa244474175850e 0x2a940bac17516ce 0x4c09c809509de)) (q (w 0xf56635880a848b 0x133c34482b3148d 0xf5c1e9846d0a92 0x278c122c013048a) (w 0x13ec1f085a70a22 0x1a441df456f8026 0xaa434b45ed878a 0x1e661a4831e8f23))) (q (q (w 0xefe1df80bd16e5 0x238c0c582c91819 0x25f44b589251222 0x326c4ae47b391f6) (w 0x252a3dbc8f71286 0x1edc54989650946 0x1ecc27887e70cca 0xef406e8beb0c52)) (q (w 0x21cc4d283bf178a 0x1e6437f8265003e 0x5ec3c886910dfe 0x133c3448bdd0b8a) (w 0x169c6028d190632 0x11b427d813907c2 0x14dc12284ef09da 0x12ec289856f0a8e))))) (q (q (q (q (w 0x9160098511154a 0x9141f681750129 0x4c2778139154a 0x24e419d8912812b) (w 0x301404a84ca8273 0x13e2009c01308da 0x98a04ac00b01ea 0x2a920bac7290ec6)) (q (w 0x1c53a424596ce 0x9961448d2684c7 0xc661ca83930011 0x11521dfcaa509e9) (w 0x128c61744558502 0xb2c16a88d289e3 0x1e4619983048adf 0x199205bc0b70061))) (q (q (w 0x1ef64b9895f172e 0x1f1e51189fb1539 0x34d2042c2150109 0x12b423947e384ae) (w 0x1e403d83ac88e7 0x1fe65528bb2895b 0x265c253814b0ab9 0xe541c982629003)) (q (w 0x15f4143862084c7 0x1eb63d688008c43 0x1e6e13d879b00a9 0xd340ca827b053d) (w 0x21ae2838d209003 0x21de3be899118bd 0x1582101c2830405 0xc6a43fc07d00f2)))) (q (q (q (w 0x5045de41e783ce 0x264611c8680916f 0x1aaa4dcc2870641 0x46415049e3957a) (w 0x21545524117822e 0x1fe640a87f88233 0x179607885e50f35 0x992035c0f700d5)) (q (w 0xcc438f426583da 0x20565d486c28f37 0x12f2512cba90981 0x1b2240ac4c1102a) (w 0x110c0174a478a8e 0x2a1c352402f8af6 0xe64310806894cb 0x18861ce86ca80d3))) (q (q (w 0x1fe2122c4ef0489 0x118c27c44ef8882 0x2b4455a8afa8ff3 0x2a1e3728d0294eb) (w 0x2a7649b83271221 0x15255ac1951329 0x276427c4abd8226 0x5fc69149d989e6)) (q (w 0x86c10e82a495a3 0x2c2e046882495f7 0x16125a8c50d0979 0x1bac28b4b55883e) (w 0x2db616e86948a2f 0x1a725b9cc631a6d 0x32d45f2469d8dee 0x2ffc46c4b899416)))))) (q (q (q (q (q (w 0x2e5e4a0892d120e 0xeaa045c08b0615 0x1ec1d74b9f84c2 0x89401f4bb380f2) (w 0x2ef62288c96807f 0x27da465c0711195 0x144425e49f785ae 0x2b862be8ae097bb)) (q (w 0x33aa573c1b715cd 0x9e408743b7876e 0x2b3e2bc8ace821f 0x2a1a5ddc2251775) (w 0x19540344a878a86 0x35606a80d680d3 0x319206bc3fd0419 0x9ec50a420d8976))) (q (q (w 0x2ae02780aa87fb 0x2a5a3ddc54f0f75 0x1b421a4a1580a6 0x3f632c80fc886b) (w 0x1520bac07b02e9 0x2e1408245e58bca 0x21bc2328444820b 0x169423c82430bde)) (q (w 0xeec594447986da 0x11e2437c6ed0c3a 0x335450786c90aa2 0x11e63268a470aea) (w 0x230a087c34f021d 0xfc5dd48c3850a 0xa9e17882a6948f 0x10d2055c3590155)))) (q (q (q (w 0xe7407e42f18282 0xd662a48a2881fb 0x16021dcc6e90771 0x874340443589ae) (w 0x1b6c32586ca8b03 0xbe464f4a29871e 0x1a0c25b867c952f 0x15ec22185ee896f)) (q (w 0x1a632a81f300d2 0x329a04ac4430129 0x1a6034828901ee 0x156a32ac14b0abd) (w 0xe6c366414f829e 0x128c638866c9653 0x2eee5b381f8970b 0x145404186170bc9))) (q (q (w 0xcc01889d48bcb 0xc61a885e504ca 0x1a9a019ccb51011 0xdb415d4265960a) (w 0x185e2f98b468bcb 0x15142a4800906b1 0x238421a88f886b3 0x2c164af8973128a)) (q (w 0x24ec4be844f11fd 0x13d2610c977122a 0x23b2453c4f9114e 0x1a62617c91b195e) (w 0x119c1f94c3785ea 0x2fda212c427084a 0x30c44b4287850e 0x31562fc890e97ef))))) (q (q (q (q (w 0x318e13481ab03b1 0x2f417485e51731 0x220445c872a8bcb 0x22f43954c659086) (w 0x25264bc847110a 0x66a64dc06d00de 0x87418d4c9f8446 0x1672653c2730426)) (q (w 0x259a124c5a10492 0x9ec3444bcd979a 0x32c6125865a995b 0x9241b682770b3d) (w 0x1fe63fc8ac8996b 0x26ba17cc2f914bd 0x15b23fcc0f70ff2 0x2f044b844198832))) (q (q (w 0x24045a389709593 0x30844b74cbd92fe 0x2eee5dd83229843 0x330e24884950b39) (w 0x2eea544ca890011 0x19e03680670512 0x2c8a664c6f50ee5 0x45c0b14ccb934e)) (q (w 0x333e17a8a5e999b 0x252c4b2843511cd 0x24d2669c93b11fe 0x19442f74cd5960a) (w 0x24942dc88ec99b3 0x1ba43494ce39236 0x33a63f08b4899cf 0x199224ec6510939)))) (q (q (q (w 0x33ae2518c35083e 0x4a678c61f0025 0x345c2f74cf59a2e 0x17be60985eb1826) (w 0xbd44c380130d31 0x5cc05682f50232 0x33de6098c728233 0x1aa681c5ad1525)) (q (w 0x110427784f90af6 0x2a035c54b0ca6 0x2342277c54b0a9a 0xa04122454b8586) (w 0x194e41c88ee8a9b 0x341e0c583271749 0x25bc49488231229 0x73a411c93b11fe))) (q (q (w 0x85419041cf8506 0xd3613d8317069a 0x168a684c1510751 0x13bc04a4d0b835a) (w 0x1a4144806b1066 0x26ac3268575050e 0x1a43fc888e80d3 0x132c20284070db2)) (q (w 0x14444d40698a8e 0x1ae4ec8447114e 0x1ac4d582b10d1d 0x132c203840500d2) (w 0x30d2034c547099a 0x25b2035cb8113d6 0x144bd4095800a 0x25b42fc8980850f))))))) (q (q (q (q (q (q (w 0x2f8448f428992ea 0x13be1998b4a888f 0x25244bd85ab12d9 0x2bdc3574547800a) (w 0x20ce16d82b88ff3 0x2ef21fdc3fb07bd 0x249244dc3e91396 0x272e4be89110666)) (q (w 0x229a0f3c39903cd 0x29ea245c48b07b2 0x202449949d9807e 0x257446f88f701f2) (w 0x180447d49eb92d6 0x16c447d4a7b91fe 0x2284615889c8b63 0x122e24584f895ef))) (q (q (w 0x25744858c3511e9 0x171c6854b4b92be 0x2f8661a8932977b 0x297a20fc41f157d) (w 0x171424e4d0b85d2 0xca438f449d8aea 0x21745f888fc8653 0x25ec2d8896a90bb)) (q (w 0x96433345b190ba 0x2e441945f78bee 0x21763178b8e9067 0x7e2419c2791065) (w 0x15e44124215842a 0x2fc60d48124971f 0x122453c0f5114d 0x1a4415b4d138dc6)))) (q (q (q (w 0x1882348c1b5159a 0xe5c366464b8c96 0x345e30089329a2b 0x210630a88410cf9) (w 0x347e48e80631211 0x316a67bccf70979 0x15262dc3a30516 0xa8458080af0446)) (q (w 0x147c578422384f6 0x1ba435686ab0a3f 0x8e411e831a9603 0x46c06e4d2184e6) (w 0x15ca08dc0af05ea 0x131a235c6ab08d6 0x34a65788d2787e2 0x1aa663b80ad0d52))) (q (q (w 0x1c7259ec03f1679 0xeea695c7050672 0x34ce35686ab06a6 0x30920a7c501029d) (w 0x34d60c585ad0c02 0xeea463c1af118d 0x181230cc6af0c32 0x1b9c34946038c06)) (q (w 0x34ee2e286928c0b 0x2fce5d7851117e5 0x1fe269ec5c516d1 0x211418e47f98a36) (w 0x1204105484596ce 0x1e543cb8729008e 0x34fe29f84cc8417 0x25444ac85f912a5))))) (q (q (q (q (w 0x220e44189849a8f 0x130400ac0a90029 0x352e2de8a509a93 0x225a6a6cb751309) (w 0xcac19448979566 0x353e02785268653 0x9ca59bc5bd166d 0x3202259c4b300a6)) (q (w 0x11b42934c25984a 0x46c08c898702e6 0x22c403488cc9903 0x2e640998ccc9aa3) (w 0x1dae17a82790ed6 0x36406e86eb0175 0xbd408d80ad1902 0x132409f82488177))) (q (q (w 0x12dc25989f081bb 0x1a642e586fe8493 0x13b41ef44b38d2e 0x7b44f244ed897a) (w 0x89466f4ccd809e 0x223a6a9cb6b0a36 0x1e00380090016 0x2d3a004c9a90c31)) (q (w 0x1aca005c2710b9a 0x2469945cd9342 0x337c28f86ac8013 0xa0415f451f8dae) (w 0x17cc4a246198702 0x135c2b04d339286 0x18045ab456182a6 0x341668280069aab)))) (q (q (q (w 0x10926abc6df06fd 0x170c212c99916f6 0xd2c6874b7b8802 0x2b4a1a5c27b06a2) (w 0x1abc13d845b0432 0x338210cc3510d5a 0x285208fc04f023e 0x2bac02a83fd011e)) (q (w 0x11c413d800d023e 0x47e1a886ad0d5e 0x1abc08f85110431 0x2f8c447411f86a2) (w 0x144422d8ad303d6 0x88a0f5c27b06a2 0x20c1a8805305ba 0x11bc25e421983d6))) (q (q (w 0x116e05784c08447 0x88c311446f9342 0x47c04186e708de 0x2ec208fc21903d6) (w 0x26bc68d8d1d0062 0x47c007800d0a22 0x7ae69e8c608063 0x27ba08fc11f0152)) (q (w 0x1484575421985de 0xe7c003446f8d5e 0x1b9e17388f88a43 0x20824d7c6dd0d25) (w 0x1c42410c0070a82 0x1aba50ac4a309fe 0x153c0034be38a36 0x4d40b24ce18aa2)))))) (q (q (q (q (q (w 0xe45d080bd155e 0x2004569808282cb 0x190c5e8480185b2 0x343e16d8b98955f) (w 0x1a109c21304e9 0x153c2a88401177a 0x153e3728cfe84eb 0x346e4b785ad11fd)) (q (w 0x34764a885ad11e5 0x312a540c5751501 0x13fc2234c4b8aea 0x111e4398a751a3e) (w 0x191e3238645000d 0x29d60d785c11895 0x12be30984af0cf5 0x2a02076c0ed09ed))) (q (q (w 0x144309867f08be 0x178c2ce445f8c76 0x170413881d28bc7 0x2a06315897a83a7) (w 0x16941b681411659 0xe140034b2d806a 0x119422285e2870b 0x18ac47044658aea)) (q (w 0x124c26545e391d2 0x124e5a283110cb6 0x196e057851d0981 0x132a5a2c1310ad9) (w 0x14ec6acc4cf01ba 0x356e2bb84050996 0x6cc58c86510499 0x7d44dc41b3800e)))) (q (q (q (w 0x45e08b81609373 0x2eaa053c0a7111d 0x128c2b04b198f8a 0x242c48289070ac3) (w 0x1a6aec91111a6 0x15440034d5f8cae 0x19e650786cd0cf2 0x19e41cd8399000d)) (q (w 0x118c2224679941e 0x262e4c58a60941f 0x358603780710741 0x132a657ccaf1279) (w 0x7026b1c4071986 0x32a20e0c25d0b5a 0x5040034ca98726 0x359636486cb1662))) (q (q (w 0x1c7a5b7c64f16dd 0x1a8a1f2c70907ca 0x4c415f4709987a 0x1ba435541318266) (w 0x359e3748b8a987b 0x18fe31f8641000d 0x32c06680890141 0x28617281548113)) (q (w 0x2d2453082d30fc1 0x1de20aac1af0b82 0x150c00342d38e46 0xdd43ab8a5a8a87) (w 0x16e4167825d065a 0x54c26f855e8c83 0x15042a147578ac2 0x5b60b685b68a83))))) (q (q (q (q (w 0x2634237803f1601 0x150e37886b0807f 0xa5a358c7170ac1 0xcde66d83371a56) (w 0x1d540e3819f13a9 0x313465d87e9121a 0x97443989691592 0x1c5e34f893312d6)) (q (w 0x61c24f837918c9 0x724337814d194a 0x20443aa8b0d0e32 0x266c318880b101a) (w 0x9744ea890d1976 0x61e49982cf006e 0x27543a6879b1219 0x1e243aa876d034a))) (q (q (w 0x248453b832d074e 0x17c430486071926 0x16540038229030e 0x133469f84cf0922) (w 0xdc12e88b91086 0x25c438b8933059e 0x24cc167803712d6 0x1644268418791be)) (q (w 0x69636e853d0d92 0x127e25e87211809 0x34fc614851b02be 0x6940c3896f0dd2) (w 0x133c2e88a711286 0x6961dc8696830f 0x2d2c48a86e91ace 0x197426f852b1536)))) (q (q (q (w 0x13ec6ae43b98ba6 0x2e84279850d1332 0x1afc29483b91212 0x1f3c1d1865d0372) (w 0x1f143f2881313f6 0x1f64686842b0fde 0x1422789130fce 0x16b42f98ad90fd2)) (q (w 0x234c4158b988773 0xc6c5a583251012 0x174c12e81b916a2 0x60c0f144d18502) (w 0x265c3af8c790312 0x1f644e48d0d085e 0x16b42f98ad90fce 0xddc1bc88691142))) (q (q (w 0x1e02303c44f0772 0x181c48484d107c2 0x244c48183b906e2 0x1fc438c87cf089e) (w 0x27240ed87e9000a 0x17cc56c87e70fb2 0x1c4c47343b98b5a 0xeac00f82cf028a)) (q (w 0x294419285c3074e 0x24a414082dd053e 0xd2a1d5c1b91302 0x1b1c190808f0222) (w 0x28ba047c27b06a2 0x23c493891f0dd2 0x1c6412e83b90756 0x27240ed80050fe2)))))))) (q (q (q (q (q (q (q (w 0x16140bf87e70fb2 0x16b456c87e90f9e 0xca44cb408f8be6 0xc86462888d0223) (w 0x2b0c45088690221 0x77c18383250642 0x14ac2718a9b011e 0x113c26e853509be)) (q (w 0x143ef874513f6 0x204c35f847b1392 0x34343c084510fca 0x16140bf87e70fb2) (w 0x16b456c87e90f9e 0x1b7c03a408f8be6 0x266424a8d5880eb 0x3312088c5c30802))) (q (q (w 0x223a166c2cd0a82 0xdd448e4097812e 0x192c2904321925e 0x2ffa166cc87059a) (w 0x30a21a5cb81145a 0xeae547851b13c6 0x247a23dc5bd0c09 0x692268c8d509ae)) (q (w 0x10bc58a41a588f6 0x138e369867889bf 0x239c4b285611295 0x23aa29ac97d1276) (w 0x23ba302c905059e 0x181630282c9058a 0x181446b854b11a5 0x181e411897c8a97)))) (q (q (q (w 0x202a325c133149d 0x11e233cc99d1a6a 0x107c61a46c78da6 0x107e2dc825d0be6) (w 0x223a38bc5111029 0x2ebc05286d9021a 0xc438b8511097a 0xd92018c5111436)) (q (w 0x43608e8221053a 0x217a018c03117b9 0x15e4447429d880a 0x2e4c4a647178aee) (w 0x1d3649e89671202 0x314c545821b0335 0x31fc0e7803d0337 0x28ea3cdc5c505ce))) (q (q (w 0x220c4cd41118222 0x66a40ac93d122e 0x168a0cdc5c505ce 0x1a142c548238c8e) (w 0x1a6417b86fe8b17 0xfc43a846858d26 0x2a9425e84c10d86 0x8ac2968bf48d87)) (q (w 0x1e5c3ae8729008e 0x291440f47518f2a 0x13fc3cac33b152a 0x30438b81108f2f) (w 0x20ae2e18401099e 0x8a42fc00512f6 0x2cec249802500a6 0x84173885f0186))))) (q (q (q (q (w 0x101434c82e914a2 0xd40da859f0506 0x144bd8d631ab2 0x31a456a40238e2e) (w 0x6d42cf8023099a 0x1c5c6b18d59006a 0x124e0a08cb48047 0x21ca4f1cc010045)) (q (w 0x2ffc4fe896119ce 0x1e1c0038393124a 0x230c0c58ba30282 0x15d42cc896b14e2) (w 0x1334267849113c6 0x24dc47180230182 0xb9c17182e911f6 0x294434c89110582))) (q (q (w 0x144bd885f128e 0xf9c0b6402392fe 0x161c6638315060a 0x14dc4d6871b12aa) (w 0x2e044b0876f0ed2 0x249412b8bff153a 0xe4c01b81c90e8e 0x1c47187530f0e)) (q (w 0xba40c58ba3126e 0xdc424181410582 0x26f446182bb1222 0x133426784910b2a) (w 0x222442580c1050a 0x169c42f89471182 0x25ec4b585c511f6 0x73c596416d800a)))) (q (q (q (w 0x1c5c0a080070496 0xd42648ad484af 0x5b438b86888a6f 0x2a72461c97f0046) (w 0x24944e586970dd6 0xa3c46182810552 0xf842c387d50ee2 0x24440c580210592)) (q (w 0x169c00381b7162e 0x238c267896b11f6 0x171412b8537131e 0x8c0b6800512f6) (w 0x14dc26780c312fe 0x25fc011816d04ae 0x62c1648d2e8043 0x2e7425283f884af))) (q (q (w 0x1e8c3e08413029e 0x1cf626b873d0e76 0x2f144248c310bd9 0x1cf406482cf126e) (w 0x264057805503fe 0x95c4888825022e 0xf7c1f7803707c2 0xacc47184d70796)) (q (w 0x223c05982b5055e 0x133c4c7896112aa 0x12342a28acf033e 0x12545c384070a76) (w 0x84037807108ea 0x251c460884b0a52 0x171447d85a710be 0x1c5c002897b12d6)))))) (q (q (q (q (q (w 0x864bf802302da 0x8c0b681cf0069 0x864bf80210996 0x9dc14182851659) (w 0x101c5d081410bca 0x1dec29b4023931e 0x8c34385e4806b 0x263c20380350282)) (q (w 0xa3a011c2e91742 0x15a438940719492 0x2ee17a81730176 0x2baa08bc6d30d25) (w 0x1aaa0b6c6af0a4a 0x5b41a989a915a6 0x1d3c67985e683ff 0x2b455342859826))) (q (q (w 0x2ee05d8a5c8a6f 0x134448d4569803e 0x30045fc888e89a3 0x201c1cf88208bcb) (w 0x2b0456c892c873f 0x1c5e36f89e08bdb 0x259449d815311cd 0x1d3e4d38abe8e7b)) (q (w 0x1dee6708b29000d 0x2352410c02311c5 0x238c46b88d1172a 0x3600680fa9093) (w 0x223a007c00f01f5 0x2444474087810e 0x3de07b888e8123 0x223a051c0a3111d)))) (q (q (q (w 0x30444740a5814a 0x3ce079888e8183 0x223a077c0ef111d 0x145c01840a98152) (w 0x7c60f884d481f7 0x343a28bc64d15c5 0xa04654485f84f2 0x19e0798066911f)) (q (w 0x1a42461ccfb1615 0x18ac04742838506 0x2594251897c811f 0x163e2c786888d23) (w 0x132a471c6d30d95 0x2c605884870a76 0x1e424d4c13f1675 0x232397c0630e5e))) (q (q (w 0xf924dec5770af2 0x272e2c28583030a 0xe7c40385410d99 0xb940b2439f8dae) (w 0x201e2988d2c82cb 0x132a4f1c099012d 0x170c20084250ace 0xec50dca5515d2)) (q (w 0x12ca50bca17145b 0x2cf44c644b385ce 0x2be42b04a4582da 0x33ec3444a499aaa) (w 0x4462e1811094b7 0x19bc31987290c05 0x16ac2518c71170a 0x14c629886548c07))))) (q (q (q (q (w 0x14bc21a802311a9 0x247c69e892111da 0x102401184d08cab 0xfd4671841094ef) (w 0x300c26583e113da 0x14a4295891d097a 0x8c46a81530abe 0x1fbc3d087c514ee)) (q (w 0x102432e84fb0fd2 0x12a208c91f0946 0x20246a1828d0d42 0x1d6c38c80cd1a72) (w 0xdc12e81530e4e 0x82c1f5404b859e 0x1e9c29884150c06 0xdc319804b0f92))) (q (q (w 0x23b46718c2f1646 0x197441888a510da 0x134469e84a30812 0x195448f840911aa) (w 0x2dea025c0230822 0x19740dc820b8076 0xa342e788ec851b 0x12e025891b1a16)) (q (w 0x24741f5c4fb19ed 0x2eda208c91f09fe 0x240c45185ad0fa2 0x248444f809907c2) (w 0x130425e82c105de 0x23b432e84fb14be 0x34f402589190822 0x21740a4837c8823)))) (q (q (q (w 0x1fa435f855f0bee 0x1e8c3d088130f86 0x14ac41888a50f3a 0x128c0d1862b123a) (w 0x197448d8ce309a2 0xd7c4918d3d11da 0x235448f80fb09f6 0x104449486eb1706)) (q (w 0x1bac52a804b1232 0x12c48c84111252 0x3ee2dc8b228097 0x1b4c3558a470d5d) (w 0x1a448e84ff1252 0x13521afc91f09f6 0x15d44d08689005e 0x1404494891d0062))) (q (q (w 0xdf627d80ff0a12 0x15d462b844318e5 0x13f4494891d0062 0x24ac1be804b0a0e) (w 0x12e48f84fb06be 0xd640db8c4b0419 0x130425e80231806 0x24746a585bd09f6)) (q (w 0x249423d892909fe 0x2482025c91f0096 0x23b4106c9290cf2 0x274c49282351ace) (w 0xd7e0258c431232 0x12c1bec6e90349 0xafa1afc90306be 0xd7c106441195ce))))))) (q (q (q (q (q (q (w 0x24644e989251206 0x12c69e88ed1886 0x1e045298922841b 0x249427d84bd07c2) (w 0x23b4621891913a6 0x248436e892b1a7a 0x12e025820d145e 0x73c34485770151)) (q (w 0x2b721afc279041b 0x1ba44d144d1859e 0x2e402a83bd02c6 0x364110811b0e26) (w 0x2b429b8c77003e 0x297c13c82351716 0xd7c0f540d985ba 0x12c1ea86a28237))) (q (q (w 0x46c48189290c02 0x58e49088ed0b5a 0x58c0f5c2f71945 0x58c58e892482c7) (w 0x339c14641639176 0x249469c891b0b86 0x23540b1891908f6 0xa3a146c75b0046)) (q (w 0x1dc414689290836 0x23540b18919058a 0xa3608d89030046 0x240c0258c5b1251) (w 0xbde0b189190236 0x247c2b08b7b1235 0x246401188d50096 0xdf423d892502c6)))) (q (q (q (w 0xa3440887c905ee 0x8c01d88ed0046 0x17920b1c11b1146 0x34f40b1428d8aea) (w 0x10940f5803a82c7 0xbde52a84010dee 0x29521dec9ed0f35 0x2952212c5c30fee)) (q (w 0x14a469845318dd2 0x17963f082b68abf 0xbea2fbc46d0049 0xbee2ac855b08b2) (w 0x24e0498137001d 0x3604981370019 0xb5c1c08a11133e 0x141444093821e))) (q (q (w 0x237a09bc5bd021f 0x243222cc8e10bf2 0x1bd45c6460398aa 0xe241c580068cab) (w 0x21cc60e810e8d43 0x17e44af47138582 0x17fc2fc8c648f3b 0x17fe3ce895c8bf3)) (q (w 0x3023cec40509a9 0x1f2620380c31512 0xa7406047d1880a 0xe4436747f78c8e) (w 0x2a942428c728723 0x154c11e8b790cfe 0x166415f8b411672 0x13342678bd9080e))))) (q (q (q (q (w 0x1b6c34385f10b7a 0x11ec51886f506ce 0x277c2bc85770182 0x6642bb82ff0182) (w 0xe4412446cf8af2 0x1c3218aaf0b5e 0x16742cf823b090e 0x1b3c321867b0cfa)) (q (w 0x214436d85f10b7a 0x9262e58b688477 0x2d64260439190a2 0x2e243c484fb0eda) (w 0x1a64174845917fe 0x1a7c44187130666 0x121e2de885088b3 0x121c145823b08b1))) (q (q (w 0x214211dc5550722 0x16f411d8cb31992 0x107433f423b90a2 0x191c11e8c63177a) (w 0x2d24530813d000e 0x6bc55981f10b7e 0x277c06187f68723 0x10762df8401159a)) (q (w 0x43a22cc69f021d 0x121e34f88510de6 0xe5415f859b099d 0x17fc11d81630502) (w 0x30c6a586031a7e 0x1a7c08788510c8e 0x17040d785a28b37 0x1b3e06084ce8b5f)))) (q (q (q (w 0x1414485bd053a 0x21442cd8acf0d3e 0x14ec29f80068b37 0xad42bb85a48e27) (w 0x180a3fbcacf0182 0xa246a581630476 0x20c6428869f000a 0x20c42ff89d3021d)) (q (w 0x217634f839310a2 0x21b6428869f026d 0x20c42ff89d1021d 0x2174003839510a2) (w 0x21b42cd869f080e 0xafc09b87d0821f 0x1354428869f15ce 0x4de087859b080a))) (q (q (w 0x17fc11d8b0702c5 0x11646a58d3f0c06 0x30c15f859910a2 0x101426a810f026e) (w 0x3f43dd410f8b36 0x4de13083ac81fb 0x341211dc5410d91 0x2d4222cca29191a)) (q (w 0x32343bd459b8026 0x180e16d8c748bff 0x1f323bdc46d1a31 0x8dc48347bb8a7e) (w 0x1f364a188f1125a 0x156c05985290999 0x1f4639d87c50196 0x132a34dc6f30d35)))))) (q (q (q (q (q (w 0x15dc06048318a52 0xb8c5088b0710a3 0x21b62ba8b0690bb 0x290a44fc6b50041) (w 0x297c67b48a38b8a 0x310c48584ff1212 0x299441e82e309f6 0x20f6486860102c6)) (q (w 0x18cc31886b7180d 0x1614560818911ab 0x20b44858425120e 0x180435a88a110d2) (w 0x243448888eb0b5a 0x2034586880b0f9e 0x2cfa416c80f0f8a 0x310c20d89050a96))) (q (q (w 0x23ac01188d3105a 0x204438c82ff1222 0x20f4104482d8412 0x82648882ff105a) (w 0x11aa416c6dd16c9 0xe642a040d181a2 0x34da235c6cb0d92 0x170c4d746c98c02)) (q (w 0x23b636e85b4907b 0x1502481c24b15dd 0x1bc32549198cb2 0x195c4168541000e) (w 0x23b436e86430cb2 0x19e4480464b907a 0x159428c8a6c8dbb 0x297461b8173130e)))) (q (q (q (w 0x61e0c388f6905b 0x20f62c6840514b5 0x146401280150985 0x33ec6a48d5b19f6) (w 0x169200ac83d1ab6 0x6dc63389bd1206 0x1c26082dd04f2 0x133c29d853f0aca)) (q (w 0x5651780150996 0x20f60328209122d 0x181c0c387b30c02 0x58c24f84fb0a36) (w 0x132415f83710726 0x1654527800709aa 0x1eec0af8407080a 0x30ec04c8c4305ce))) (q (q (w 0x1a4c00a80230c96 0x2c20c3c6970582 0x13040af85730e42 0x2f2a24fc023097a) (w 0x2d322b9cd450102 0xc9401088ab01f2 0x21cc30f87cd044e 0x18a4328823f1842)) (q (w 0x445f5817b0332 0x130c1f080251a32 0x271c28e851b0ae6 0xb9c24f84fb0a32) (w 0x54011864b1886 0x1c34985a70d2e 0x61c265853f0a76 0x21cc41e81628023))))) (q (q (q (q (w 0x1944658831f1842 0x152c5f5817b0c52 0x5ee2e28ba90132 0x24f44b886dd12fd) (w 0xaa43444187930a 0x1c68c817b0d32 0x14ec29f8051023a 0x192c26584cf0ae6)) (q (w 0x12f400886e90dee 0x5ee01180150982 0x58c2f5848700c9 0xe4c13b82430c0e) (w 0x1ba457382bf06e2 0x34fc26080990dee 0x243a032c6f70a96 0x8243c081631926))) (q (q (w 0x244448688eb122a 0x1ba437b8065120a 0x245a032c4bd07c2 0x304c37b8065030e) (w 0x1ba4325809119e6 0x23469f877f0022 0x5401280510102 0x5ec1e984c10046)) (q (w 0x130a032cd3d097a 0x13342658c491872 0x1942b285190a3a 0x4601180150022) (w 0x168a032c0230f35 0x100421382af0cea 0x14bc082409193be 0x1c41a0812902ea)))) (q (q (q (w 0x141c385410589ae 0x24d408288770a12 0x67c0e48c4b045a 0x95c39c87530f7e) (w 0x24b42d980371746 0x1bcc4988c1d0122 0x11ec2de893b0d26 0x21c441a88a90cba)) (q (w 0x8c01d854b11ae 0xa2c03288ef0316 0x21342b984c280cb 0x2ee420a83e107ea) (w 0x2740a484de820b 0x22a064c0c90196 0x1eca000c09f0002 0x8c4aa84ff05ce))) (q (q (w 0x192c4b0828b0d3e 0x2ea4422408b8042 0x5260348020813f 0x62c2d38b6911f5) (w 0x2a2a0bac5890b06 0x18ac686417b8b8e 0x72631d85e88333 0x1f042958bab0041)) (q (w 0x263748008845b 0x348a11fc35f18c1 0x21cc4b9897d1326 0x7f41218b6284af) (w 0xa7c11384d704fa 0x93c177873111d2 0x2afc3a6811906ae 0x62c58687c514d6))))))))) (q (q (q (q (q (q (q (q (w 0x2c84406880f02fe 0x2a945e68a9b0946 0x21cc30f84fb0b36 0x240401889850b4e) (w 0x253456489791a7a 0x7f6034897f0b86 0xc430f80130979 0x170c00841fd83fa)) (q (w 0x90e1c68c94844f 0x22e04582dd1221 0x221c4a98a491269 0x7c3b5427792d2) (w 0x128c4d380fa84fb 0x237c46d88d91aaa 0xd5e1928ac28553 0x348c404838d82fe))) (q (q (w 0x202c40887cf0e32 0x1ac449f89431aaa 0x9f612e827d0552 0x105c154c52d0e59) (w 0x1e843e288d71756 0x128c405880f0ed6 0x24b445488711aaa 0x7c13e8933125e)) (q (w 0x3344399808884fb 0x1fa43f3873b13f6 0xb3c0a9803709ae 0x254446d84a301f6) (w 0x22c441d892f127e 0x13fc28485070ed6 0x9f6145801f04fa 0x140427e802d0805)))) (q (q (q (w 0x14d459985570312 0x1c6466988e71a72 0x1dac3aa87a10f8a 0x3ec3f487ef0fe2) (w 0x25bc4a5893b0946 0x9f442988c912b2 0x2342016c873003e 0x203c3b587c50ac2)) (q (w 0x23dc47784ff1aaa 0xb447f88f311e2 0x51c044402d803e 0x1c3438f8735132e) (w 0x53407dc1890816 0x2c3438c8d231646 0x203440887cf0e76 0x340c54d83e71016))) (q (q (w 0x53601b82cf04ba 0x348c2c180fb1645 0x20343e7873b161a 0x3ee01b82cf1016) (w 0x1cec2c1840b0111 0x163c58b40898f9e 0x23d416783ad06e2 0x5e213ec1470b8a)) (q (w 0x9f43c4878b0112 0x1c7c39a8997028e 0x12c19e827b0e1a 0x140c07d86c91572) (w 0xb3c01b814d0a0a 0x20fc45a828b0b4e 0x9744ae894f10fa 0x2372025c5c511ea))))) (q (q (q (q (w 0x2504498804b0ed6 0x18b4317802d12ca 0x170c2e2801f0b4e 0x1f44407402d90e6) (w 0x135c5ab84ff1016 0x25841678153006e 0x251c47d8955126e 0x2c22025c82112fa)) (q (w 0x2452044c7cd0e9e 0x3ee4b7894b083e 0x2412044c25d0112 0x24cc49d892d1942) (w 0x13fc49d40898112 0x107c484414d925e 0x3ec3e684ff12a2 0x2342044c089029a))) (q (q (w 0x203c3e285610046 0x23c447784ff16ae 0x22604488ff11e6 0x257449886791215) (w 0xb4044896511ea 0x17142e185a70096 0x128c665402d90e6 0x254c49a895f1aaa)) (q (w 0x25dc4b4894511f2 0x170c2d3802d12e6 0xb611388730b8a 0x135c20b81290e59) (w 0x261c0de81bb11d2 0x2c343e28a6b157e 0xf840c5873b0f42 0x128c405880d101e)))) (q (q (q (w 0x2f3454d89a51642 0x18b4317801116ea 0x22544668901129a 0x170c2e285a712fe) (w 0x1caa025cac910e6 0x1f1424c8807029e 0x95c40787cf0312 0x2d5c29584d7045a)) (q (w 0x2b244398bcd09fe 0x44460884b1112 0x20844a388fb12aa 0x12c31586370c6a) (w 0x12e2e285c30b4e 0x21fc1e682a907f1 0x10545dc8aa91756 0x202c40787a10f8a))) (q (q (w 0xdc25184ff1612 0x12c31482428113 0x2bb448a404b805a 0x23fc4b787cf186a) (w 0xcc41f384a481f7 0x12c38b87b08253 0x2c64407404b805a 0x53627f86a30a56)) (q (w 0x25e40a68c8512bd 0x25cc4a9894515da 0x534008895e829f 0x20e40b1807512f2) (w 0x18a40a7890f0592 0x25cc4b48953128a 0x53c01188e0829f 0xb4025897711f2)))))) (q (q (q (q (q (w 0xb643985c50b86 0x23e408c8af3121d 0x12e351880b0f9e 0x12c2f186b71755) (w 0x25e4351880f0f8a 0x169c163897300d2 0x251430f801310e6 0x2b244bb85c50b86)) (q (w 0x257a025c02d00d2 0xb430f804b0b36 0x18ac0a4802c8097 0xb601681fd0096) (w 0x24f43b5841f122d 0x13ec119404b9176 0x1d3412e86b10fd2 0x23a426b88bb127a))) (q (q (w 0x169c5e684a30096 0x1714480801f005a 0x2b242f985c3129a 0xdf2025c97912fe) (w 0x12e016804b1ace 0x1b4c592862119c1 0x12e314804b005a 0x2ee420b832f0251)) (q (w 0x1f4c3ea87a50ee2 0x46626b84a3186a 0x4a64aa862b12a5 0x69426380d106a9) (w 0x1a5c28d87f917c6 0x8c58240d18dd2 0x170c2e286b70022 0x53e02586b51592)))) (q (q (q (w 0x12c0a7862b113d 0x53c45d8bbe829f 0x1a4a016c02d0096 0x53e016804b8dd6) (w 0x2f020bcc02d1a81 0x2dec3158bbf160a 0x5e4094852b0076 0x53c67386b5179a)) (q (w 0x672094c02d0062 0x76415b819b032a 0xf4343857903ae 0xb9c2e788a3035e) (w 0x18a40a781790252 0x1b9c34a4129805a 0x1bfc315802d0372 0x1ad409485550746))) (q (q (w 0x5e633c8bc0829f 0x53c47c812912ee 0x2db4535414f8c56 0xb41d186ff029e) (w 0x53e2aa81290d6a 0x2afa0cdc0a9171d 0x6962dc82590c12 0x2efc0ddc2ef0d31)) (q (w 0x23520dec02d029e 0x18ac45e8847110a 0x7f45bd894483fb 0x16b40c58c250682) (w 0x23e401d88731592 0x18ac09489771a7a 0x6f453585e30aaa 0x43c4bb41fd8d6a))))) (q (q (q (q (w 0x2172113c62b0252 0x89c03181630db2 0x29ac0fe87bf13f6 0x25dc0a78bbf037a) (w 0x53e35a862b0252 0x51e1bc8147097d 0x6f62bb85790151 0x29aa0fec02d14a1)) (q (w 0x27e45df81fd02f2 0x1ad4016814f12be 0x1b9c315812912ee 0x8c315802d0d32) (w 0x5d44b54129913e 0x251c21483e110e6 0x156c44584d7092e 0x22c5be8bdb0a52))) (q (q (w 0x203c3e787c50d32 0x24dc0a98a951016 0x13fc0fe89110486 0x25544b0811712fa) (w 0x20844bf80690c96 0x53e094802d0c52 0x198c36885290ab9 0x54c25f83af06e2)) (q (w 0x26620bac6290676 0x1c640ba417984ea 0xb1440788110f8a 0x5d64878935152a) (w 0x45a0fec29d1605 0x89e0948979005a 0x89c4bb8d5512d1 0x254c0a7878713f6)))) (q (q (q (w 0x25e4325895f00d2 0x9dc4a242278252 0xdc44718977142e 0x23e412e8227182e) (w 0x1a449a862905e6 0x4a44bc864b12be 0x5d2116c8e1029e 0x23844af8069110e)) (q (w 0xdc45fe816282eb 0x25dc47184e3044e 0x2384116890f02ea 0x192c4af89350c52) (w 0x8c0a7812912f2 0x89e69e890082eb 0x82a116c94d083e 0x2b22105cce71a7a))) (q (q (w 0x245c49e8bcd045a 0x82c6738175029e 0x45c01681290046 0x1a4a08bc2dd005a) (w 0x159426041298dfe 0x28ec4ef8999137a 0x18a409486930022 0x130a08bc117005a)) (q (w 0xabc2cf41298bee 0x2b9a0a7c02d0c52 0x167c0a784cd0aa2 0xb408b86290b3a) (w 0xec5bd8024829f 0x130426181ad08da 0x16642658bcb19c2 0x130a012c5790c96))))))) (q (q (q (q (q (q (w 0x3f20bac4c10ef6 0x5d404684cd0d8a 0x15e401285a30802 0xa74349814f0d0e) (w 0x45c011802d0c52 0x1a62012c02d0d32 0x9601282e3005a 0x1a1c2bc85770335)) (q (w 0x23604c8aba805b 0x1f140668bb90ac2 0x135c251873f0f4a 0xb3c01b85b902a6) (w 0x1fba08bc78d01fb 0x25342dc8caf01fa 0x24f44b3897f16f6 0x3504474803b029f))) (q (q (w 0x940258d3d1202 0x1dac0a788e88097 0x9449e841f122e 0x171400f890112f2) (w 0x12c2e1894d12e2 0x245a0a7c96712fe 0x25fc3e78c350432 0xedc0b0419b9202)) (q (w 0xd6c1e083c90266 0x133a099c6eb05de 0x32420a80b307ea 0x30d43e9873f0f4a) (w 0x96409989170592 0x3434334824f04a6 0xdc0cd87db0fd2 0x1bac5c188e909ae)))) (q (q (q (w 0x25c425185f3029e 0x17142e18901129a 0x25fc012804b0b4e 0x233442b889512f2) (w 0x12e018895b12ce 0x8ac17f81bb14d1 0x1d843d584330006 0x1c94023849b127a)) (q (w 0x302c6268665168e 0x1f5c3f389c51392 0x4c2c187cb1446 0x24042d684bd07c2) (w 0x13ec28485071a7a 0x187c6aa8a9b12b6 0x233442b802512e2 0x12c4c285f512ce))) (q (q (w 0xdf4023c97912fe 0x32602386e914ba 0x320c49e806b1201 0x3441be8163188e) (w 0x11c37480c9122e 0x1ae4bc897f12e2 0x24f437b8a550021 0x25fc02389170f26)) (q (w 0x326035898512f2 0x16b4099c68b0fcd 0x17cc0128901197a 0x24f44bf897912e2) (w 0x32144f6806b130a 0x24f2023c0c9008e 0x259a035c97f15b2 0x12a064c97f1582))))) (q (q (q (q (w 0x12e02580110a62 0x126c44d875107d1 0x259c0648c4d0cca 0x12e40b181df190a) (w 0x5fc0c1818908a2 0x26140358d2310f6 0x272468685ad0096 0x34f448089710be6)) (q (w 0x22544bc897f004a 0x202c3e788cd10ae 0x1d0440687dd161a 0x25c2025c047100a) (w 0x11c40587cf186a 0x12c48b897912fe 0x1bdc52a4047844e 0xe541c980068097))) (q (q (w 0x180465d406b8636 0x3264ac892f11e6 0x28d448b8ccf142d 0x61c34e82f6829f) (w 0x53c51a85c319ce 0x53c32e8010829f 0x53c4e9897e829f 0x3346198a94829f)) (q (w 0x24f42a5891702a6 0x11ec58e8d4b130a 0xdc0a7896709ae 0x13ec480894d11d2) (w 0x5862618099097a 0x5840c1c9ab008d 0x60a0b0c40509aa 0x4ac3cf418389aa)))) (q (q (q (w 0x25c453c818b0826 0x135c0c18d4b122e 0x23a401b814f12ce 0xf841fa8901129a) (w 0x32a095c16107a6 0x306a065c153059e 0x30424786011a9a 0x15d45678beb12e2)) (q (w 0x11c4c284a31676 0x278458e86eb12fe 0x53c4b3894d09ae 0x132c29484cf0186) (w 0x259c52b897e82c3 0x16f45d688148307 0x60c23d89851a96 0x1ce439d89fb0f82))) (q (q (w 0x58449e81530196 0x133c26580b30a52 0x53c4b384d70256 0x24044a688e9006e) (w 0x3f43ac412b8046 0x333c6a58a1681fb 0x53c21241618256 0x2e6c02388b30256)) (q (w 0x15d4088414f8256 0x3242023c12b008e 0x4ac02381838aea 0x162438a82968257) (w 0x61e40587cf0eda 0x62c0958883102a 0xcec48082c312e2 0x24f4023847b130a)))))) (q (q (q (q (q (w 0x11e0b08917029e 0x1a095c0a50985 0x2f415f81b70f76 0x3b42218096829f) (w 0x2612076c121023a 0x63a0b0cd4d0d4e 0x9e43ff41898e92 0x66e69e8046831f)) (q (w 0x3514261420b80d2 0xb0432a422787da 0x18c30088b88457 0x2272116c8c113f6) (w 0x8ac4e788cf066a 0x144628a2b045a 0x8b65c088b88457 0xa44160869b0965))) (q (q (w 0x22742e584c10132 0x1ad454a84fb045a 0x28ac4fd83330d3e 0x8ac4548005118a) (w 0x192c51c88b4845b 0x22e2119c8cd1aa2 0x8cc11688c1133a 0x14462822b1152)) (q (w 0x26740c4422b93f6 0x6c0b588210e4a 0xa4414a82c3058a 0x5ac04c845682d7) (w 0x8ac1998a2b0f22 0xdd452c8103040a 0x266c54a845d0e8a 0x15d40e4410393f6)))) (q (q (q (w 0x76c081810f02d7 0x266c1ba85f10f22 0xa32081c74513f6 0x25444eb8189805e) (w 0x18c2f8895d13ce 0x27ec19986a709f6 0x279c0a489548393 0xccc0e489b512c2)) (q (w 0x7943c8414993f6 0x21c074805d06f6 0x1d843a1830b17f2 0x6c0c287250e1a) (w 0x2d844f3822b0e8a 0xbc62f85d308ba 0x17c419986a709f6 0xa5200dc9fb00c6))) (q (q (w 0x13ec515801b0342 0x18c08783330d4e 0x3444479401b93f6 0xa3c14a80010592) (w 0xbe3a28a2b0666 0xbc0c588cf11e5 0x1c3437a87610e6a 0x6c41d892f0e4a)) (q (w 0x524081822b18be 0x1a9c22e8b6113ce 0x18c08785d30666 0x4c3b9401b93f6) (w 0x83c14a8099098a 0x254442186f50c1e 0x43c2e9801b1266 0x1974081822b1456))))) (q (q (q (q (w 0x17c45b089e70292 0x1a9c27d806308ba 0x23d2009c9fb0666 0x237200dc18b119e) (w 0x23d2017c2c91716 0x6c147802f1a22 0x4c49886f512ba 0x40c51583330292)) (q (w 0x18a00dc9d30027 0x40c4fd89371a2e 0x4e0098c430036 0x6e4b08a3912a9) (w 0x82a017ccc30925 0x335c4bf405d8026 0x11c03181610c02 0x27ec199869f12e2))) (q (q (w 0x12f2009c05d0026 0xdc43c881db0bde 0x1b6c2e4863d0d96 0x257451c8950808f) (w 0x13ec023801b0c02 0x192c3a283330d4e 0x27ec031810f00ba 0x145bf40138026)) (q (w 0x4c4fd83330d4e 0x144ab401b80d2 0x1b2c1c7823a80bb 0x1b8431e85b481d3) (w 0x18c087801b0293 0x30fc4bd401b93f6 0x27ec00d801300c6 0x180404a401b800a)))) (q (q (q (w 0x2564fd801300c6 0x6e04a801b0041 0xb2439a87610001 0x317c47e870d0e4a) (w 0x1d14002896d14ea 0x6414780130456 0x1a9c085845d0036 0x174c5158333052a)) (q (w 0x64fd8063021e 0x74a00cc0c1012d 0xa2200dc2df035e 0x1a7c5da88fd14ea) (w 0x25ec4fd80630002 0x60028013012a 0x18e5ee8c1317e5 0x179a04ac19b0ff9))) (q (q (w 0x6dc0518007087e 0x5862ba8593036a 0x15d42d28b3b0575 0x132c4d484ce8343) (w 0x7262ba84050b4a 0x27820e9c3ed0985 0x1c641d288a90762 0x6841fa84150f4e)) (q (w 0x27541928371027a 0x9e45618b1705ba 0x1ec03b807900fa 0x169c2e188ad02fe) (w 0x1ec03e8c4483cb 0x82e374846e840b 0x23142d381e51785 0x18a461641e5800a)))))))) (q (q (q (q (q (q (w 0x1fa420a83f50b4a 0x7943ac87550f4a 0x169c2ba807700fa 0x170c45685bd1182) (w 0x66a0f2c005118a 0xeb461681e90d7a 0x22a436986e9041f 0x1ec03c88b3148a)) (q (w 0x8b462288c8845b 0x1d543e2878b0fd2 0x67c0e387591412 0x1ec03b807d03ca) (w 0x16c0208c650b4e 0x10c022805700b2 0x1446285bd1182 0x24369820e83cb))) (q (q (w 0x22a45c088a503fe 0x1fa410288c91166 0x1d5451587c50f16 0x2bdc3a987591412) (w 0x1ec03c81e51142 0x10463285a70372 0x11402b805900b6 0x23142de88c10086)) (q (w 0x8c44c4009800a 0x83e45a84d703cb 0x17a461e82170775 0x30b433786290be2) (w 0x83c105807b00fa 0x1d543f482051192 0x31942d3857515ee 0x15c02c805b0082)))) (q (q (q (w 0x16f44608043008a 0x1446285c3115a 0xfa102c0090372 0x1dac44c420b8dd2) (w 0x86410588b509ae 0x135c6408898841f 0xe343524219916a 0x1f9c3aa89fb1786)) (q (w 0x2324300866f0fd2 0x7c0048205041e 0x16f42e188c1115a 0x1ec03e8005118a) (w 0x10463285a70372 0x11402b805900b6 0x2c1c45240098086 0x15d464288a91a6e))) (q (q (w 0x228416188a8840b 0x27ec34b82050dee 0x2304300866f0fce 0x169c03d807d0b7a) (w 0x10463280090582 0x11402b805900b6 0x1446242058086 0x8164648205041f)) (q (w 0x86467d855f03d1 0x4c14088a483d3 0x13ec34481e91142 0x1f146aa88b10d46) (w 0x2afc3f387ef13f6 0x2304456801f0c02 0x1446285bd0b86 0x1ec4648205116a))))) (q (q (q (q (w 0x31942d385750372 0x15c02c805b0082 0x792009c043008a 0x7a600481e58592) (w 0x7a4102cb1b1141 0x16444f241e98aea 0x2aac04281610342 0x2ac13c829f1342)) (q (w 0x2264450835b13ee 0xb4416a82cb1152 0x2416085750372 0x7a446240098026) (w 0x11ec10740098012 0x30b403081c68027 0x179c28a8a0e80c3 0x18a466686b30b3a))) (q (q (w 0x30b445283250be2 0x1fa45c08bb30cde 0x28243aa8a2b0f16 0x1f44508af70ea6) (w 0x16b42ba81b900f6 0x22cc45480131182 0x2ae0048005118a 0xdd42ae8c110959)) (q (w 0x13ec369819b0a56 0x1e403e86b30d5a 0x2b0a0b0c11f114a 0x1fa43aa8bc302fe) (w 0x1f40b085f10cde 0x2c34030416180f6 0x1dc3c4878b0eaa 0x186004857500f6)))) (q (q (q (w 0xdd419281611aa1 0x22d403083ad1766 0x2ac08f820b114a 0x23042d6807b00f2) (w 0x231445988a90026 0xb0c1024013800a 0x231445988a90026 0x4e45c8575000a)) (q (w 0x22b2030cc6b0fd1 0x22a44628899152e 0xb0c16582c90b66 0x1ec03b81bf0386) (w 0xf0c00640ab8316 0x8ac43688a482c3 0x312c0cf80ab0ea6 0x228400988c90012))) (q (q (w 0x180403040ab9172 0x16c0208c650b5a 0x10c022805700b2 0x232445080ab1182) (w 0x18042d6866f0026 0x10c05588c118ca 0x15c022804100fa 0x232403d805b00b2)) (q (w 0x16b445c40618026 0x1846a580ab9182 0x1b2465688a48343 0x180433787e713f6) (w 0x352c46081a118ca 0x114020807d0086 0x1ec02d805900ae 0x4c03088c90aea)))))) (q (q (q (q (q (w 0x83a009c20f1152 0x2403080130376 0xd6c5d988a88013 0x17cc45c4013864a) (w 0x18603d807d0cd6 0xd6c4648ab918c9 0xb3c14f88a9064a 0x1cec4fd80cd0582)) (q (w 0x1dc03c87e90fce 0x10402b8009192e 0x10c02d804500b2 0x1de05688990132) (w 0x325c32e802500c1 0x11402c804100ae 0x2302030c04300b6 0x1dc03cc0611a96))) (q (q (w 0x1de00288c50012 0x2b0a0d0c35b0a71 0xb3c3f887190026 0x68446088a900c2) (w 0x14462800908f6 0xb3c1ab8bb28027 0x1843f887191152 0x6860048d4b1182)) (q (w 0x1a6410c85c31159 0x4c0d082ef190a 0x2b444c803b00ee 0x4e00288c50372) (w 0x2ecc3c58b0d00f1 0xb0417783251152 0x231400982a3054a 0x17e2009c009000a)))) (q (q (q (w 0x16402b80450082 0x32dc5d9407780b6 0x22e203cc33b0586 0x6863f487cf186a) (w 0x1f446080250cd6 0x10402b8c9700f6 0x10c02d804500b2 0x1e44548b1d0012)) (q (w 0x10402b8c9700ee 0x10c02d804500b2 0x6ee00480131142 0x15c64b81a100c1) (w 0x16c02280590082 0x2400988a10086 0x6ec464847b1182 0x30ac51e8c348027))) (q (q (w 0x114020804318ca 0x230402d805900ae 0x4e009820e80c3 0x19a20d0c2c10d31) (w 0x230401285f316aa 0x1f40d085a70b7a 0x3194009817f00f6 0x10402b8009192e)) (q (w 0x10c02d804500b2 0x942f986688343 0x348c464847b1182 0x1d4c3aa8a230fd2) (w 0x325c03d807d1786 0x11402c804100ae 0x228203dc04300b6 0x1bd46a588a900f2))))) (q (q (q (q (w 0x17e450e847b1192 0x2304456847b1192 0x68403d85ad0b66 0x3194009817f192e) (w 0x15c02c805b0082 0x83c0048043008a 0x1ee13c88a08027 0x794462407d8596)) (q (w 0x4c03d801300fa 0x4e13c801280f7 0x2e6c45685b31171 0x2c74030407d8156) (w 0x15c0048c9700fa 0x16c02280590082 0x4c450807b0086 0x113c45c4061841e))) (q (q (w 0x1640208057192e 0x2284021805b008a 0x230403088a90026 0x144628009004a) (w 0x232403b807880f7 0x14462807b08f6 0x4c45080611152 0x1040218009192e)) (q (w 0x16c02c8057008a 0x9e41ad87fe8013 0x1061408b128027 0x33a2021c07f09a9) (w 0x3bc02a404583e2 0x1469e88c480af 0x1caa004c009113a 0x5e0048017004e)))) (q (w 0x33843bf8b410d1d 0x6a42ba864d0b3a 0x15d4326849d0b3e 0x11ec4ab40598b8a) (w 0x5b92aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,121),(3,13825851550),(4,17),(5,8892402623947866644649),(6,119857237680279),(7,981891931754954907),(8,136905305628872),(9,139101174407332),(10,136904298791093),(11,23576857594774246886965257),(12,873796195117645972),(13,132504104542372),(15,13423149193),(16,17047617648),(17,2039961),(18,136905305702511),(22,124806919266472),(23,127558517252287),(24,139104932937947),(25,115153763279410692893253657),(26,122608902717624),(29,11275534473),(30,13423018121),(31,9445872513349985247413),(32,106115422945446),(33,71939757133103671826301090),(34,8560307174230285688998),(35,6369308040231184717180696686714933),(36,140199679279263),(37,136904298799297),(38,1597593),(42,13691617436),(43,7527145383217088184475),(44,140204444573865),(45,1139530560546144346),(46,16644784218),(47,14942214005766452543494),(49,1139531115671224472),(50,75264524466415148351356981),(51,8633950029289935356063),(52,2089179),(53,927844889882149034),(56,4612100382582213353508),(57,9445818463006825767088),(58,1148554810150625467),(64,810737553594581141),(65,1139540462862295221),(66,11476992165),(67,13020446739),(68,18270164417036605023811001780295451621421127901209),(69,75264487690053032474550384),(70,6241689621),(71,314470926080948848466913116201),(72,9482711948953745039496),(73,119859720970421),(74,2080894),(75,7158138430403755819156),(79,623979815249778180857485525141),(80,855776849074315417),(81,873797844385079445),(82,106663500783765),(83,106663500816533),(84,106664775925909),(88,1080987619654467784),(90,152833727062034),(91,106663500783767),(93,136901345616008),(95,106663500832919),(96,13020446871),(100,41875103907938200200091796684965363765),(101,693275741697858322191322628104),(103,855781796876591253),(104,139104932864187),(105,9445818463005819003055),(106,900807896673206420),(107,113812943954056),(108,136901681389721),(110,1044959373330858135),(116,1153061708313141441),(118,4766908531723662293540040319647894),(121,873801142920011931),(123,986394983572717723),(124,864783495015989297),(125,8539525868728902775979432089624683),(126,89766911507436174972362777),(129,126039703745399675335172149),(130,54501999037275415350785268982598541320),(132,17114718359),(134,864795044787560597),(135,15704498285),(136,16711958729),(139,97020466425123950020599833),(140,84566413681392610167157996921317861077638799408889860),(141,2039989),(143,139104932552885),(146,1148550411298611366),(148,121509458231444),(149,107765159968921),(150,130869688240410236721250326),(151,123156108107928),(152,97867676262559),(153,1661896989225058405),(155,53175285961234361156103573687935238176),(156,9150449850652828827709),(163,792320013149394923604786012185),(164,140203907703009),(166,314474553079800149736623251481),(167,1013423178608165017),(170,132503500636329),(173,255),(175,864779649745617045),(176,77379296105051598582145175),(177,16711630906),(178,1008916830335869081),(180,1603402420871561317),(181,132506990764202),(182,140754468823228),(185,14765432985),(186,15235350676),(188,140203706097833),(189,905324691983769736),(192,999908531502538902),(193,16175161545),(195,115154169269909901625696292),(196,129758144463067),(199,106115490029732),(203,12148064409),(204,13356014728647979868234),(205,17047691390),(206,1080969476504428716),(209,812155160528607393022594064409),(210,111225787599524400567001129),(217,8670897560632144715934),(222,15235195029),(224,732894659137884303668652851236),(228,15772180646),(229,732891938021772498227228344345),(230,8892380105951139299488),(231,163),(233,13490479252),(243,9408686257138100986029),(245,16711688361),(248,13490348201),(251,71939794188730202729169068),(254,130857454813371),(255,140754468823227),(257,104465954054307),(260,623994321990593077399855259700),(262,12148162709),(264,14765596867),(265,1080961229026320552),(266,1053937981793280162),(273,15906603213),(275,905330739566051480),(279,6491123774564741343056225133461536),(282,16711491737),(283,37782916828106973918961705),(287,16711590056),(290,8228243272801384358066),(292,16712081577),(298,846776247694688409),(301,8781713157805590405283),(303,1541621601013594069809542570573828),(304,11216124826914795126824),(305,1117005970104868984),(306,4612100382582213353492),(311,77380144848956864553558189),(313,864788446912544936),(319,13356146867),(321,1157562006720987299),(322,76171182144862937689948357),(323,16644964464),(324,1135043461243666541),(333,70126036335265703949312166),(334,15973810371),(339,139100369002649),(358,1153061709319905505),(361,2842939),(373,72844901930781155104465056),(374,314474552895283151809292992537),(376,1053964920901877919),(379,9187559540174764908696),(380,136902688120985),(381,32154251543938362779916461161019725520770653274116),(392,9372026984762365960366),(393,104466222637226),(394,11584848046354197815322),(395,918837140468826260),(396,113262516986019),(400,8043645209528924586047),(404,118779765975004035110010884),(411,28135032809709213965315388573732459634530516516868),(418,106115624124569),(420,112163139592379),(421,314467298934392975925621104665),(422,7527113854721228750996),(426,139101912670395),(428,14967070894),(431,1482901),(435,1135012671898730676),(436,3187019),(438,113262516822174),(447,140754603040961),(450,927847638929727662),(456,1085497266058756265),(463,140204713009377),(469,140754468872417),(473,17181958366),(474,2089183),(476,3651148199583492332650509724237865),(478,16711491736),(479,122060488933530),(487,1859785),(488,1896056129751384131),(490,14056905430107817418793),(494,106389051217826615440973849),(498,65300373987152985935015287064147050500),(501,120409946538077),(505,1080987069898670284),(509,1017924579950624963),(510,71637488735172821102379162),(518,136350650007592),(520,896320791398039702),(524,68010268698594050414518432),(525,864793395117137981),(526,1974473),(527,279806791370849825647346753577),(538,279804977834532940315026071577),(546,119860459299015),(547,7707939643711617854788926981963901),(551,34156213169750180115161129),(554,106115490078874),(555,1212509),(556,1153061709051470017),(557,14765432989),(559,1085496718383489200),(562,1067482319874113739),(565,1153061708313141435),(569,72846488485888830205403332),(572,17181958379),(573,16980582641),(575,1071984269831250078),(577,13356245183),(578,123159329726664),(581,1053964373293850778),(588,13134644787616005333065),(592,1044948926493917320),(595,12396716465226540220488),(599,77380144857965714686615757),(602,1080987069898653896),(603,633898146676441619514552549552),(616,732894659248564759864371519496),(618,1589427),(620,140204713058485),(621,1482915),(623,17780270328602092265278209970992627716),(625,140204713124027),(630,8338932744443433353411),(631,309519166034519324154797711413),(632,128452537793670347789967433),(645,237712598388855283939478208516),(651,140203572158666),(655,1148557009039925429),(656,140201558532270),(664,139104932864201),(666,7140032174809002039936242764709980),(667,12148048025),(672,140202833862830),(673,9335115474518916210876),(675,136355549610089),(677,864790095777169465),(678,1004424227636887739),(679,140202833617071),(688,106389641527147772022104089),(689,17114407086),(692,1121506270526111897),(695,810731503931039785),(697,891811692736086165),(704,77380144857966262831521965),(709,37782916828106974120345636),(724,1058450378587398298),(727,132507124678825),(728,136355549347945),(730,140754603065569),(731,15121510078609214046209153087049875460),(733,1818831),(740,140204444623049),(742,1139539913106489500),(743,16711753897),(754,1044959370713383078),(758,7464421968192137669240746486276137),(767,1153061708514156718),(769,103366241173657),(770,864790095776391193),(779,111225344864161332093001769),(780,106115422797974),(782,1153060609002479789),(787,102266125508775),(796,15772115125),(799,132507192090782),(800,2576175538828431410424475598225433),(803,16175194270),(805,17114800353),(809,3894638629537421891186809117278261),(810,136905372475576),(813,15100977309),(824,140200350539946),(828,4612194980714980483113),(834,76776087826070366389534889),(837,1878069771338842213),(839,140203504943294),(840,9298240000213807407177),(848,13826007231),(852,77682819084248041789997209),(856,2292179711696774792747378056495129),(865,128657558937772),(867,140204713124075),(868,14020088508101866037307),(871,13289144482),(876,1532067),(881,140203772928159),(887,16980517057),(897,132506319184041),(898,14351864145614343290884),(899,1153060609002922204),(900,4612172458870365184074),(902,14794631044877875544068),(903,15089787958356128956422),(904,37783101322573159686963280),(905,15101321390),(907,17114800321),(908,3547457),(909,3383611),(910,14315015698961427202052),(911,14499483139698522718212),(913,3514715),(914,14942204997467551956996),(915,3547417),(916,14351918195407746891782),(919,4612172441275964235818),(925,3449113),(926,9298167925029462835233),(927,3514649),(930,3416379),(931,732891939054790169103742320648),(933,130857051906214),(938,3449129),(939,58488323967009384977272709015541391385),(941,3547433),(942,3186987),(943,3219755),(949,9187487460589151920264),(950,3449141),(952,3547445),(954,3416411),(958,13134563722822712467501),(960,38387564218865824685367337),(961,309519166034514820554163707945),(967,14130498728526183071776),(970,4612140932571649712169),(971,37782658542159247035506729),(972,7527140881267734954138),(973,136901278638232),(974,1630387),(976,3449161),(977,3481929),(978,3514697),(980,14093884489946221781051),(982,35810715198224682062466819711858944584239661842438),(987,7464506157789425626704522838376548),(989,1843359),(990,7464521016093097188125774514569320),(994,3514721),(995,1032497610030232486351093956709),(996,1085495066901364887),(998,495234050795078152159597756488),(999,3449189),(1003,3383659),(1004,3416427),(1006,3481963),(1007,1603340847951945733),(1008,8560307168732727623846),(1009,96718677547956825762406441),(1013,13614134027244456771616),(1014,130857655910566),(1017,9297969753449839763493),(1018,16913465468),(1019,130855172825239),(1021,1139540462862434491),(1024,1139540460647653545),(1025,132506722222275),(1033,3383679),(1039,11363649248705603084329),(1040,136905304703000),(1041,1085495066834026654),(1042,6789217068525479542932),(1043,93091900251240875556249641),(1045,2040009),(1046,136904298635417),(1047,1076482920313839767),(1048,1622111),(1049,104465752645785),(1051,4612172440176251281428),(1052,37783101282013821784203305),(1056,77380144857965714686623917),(1060,6490965342422693805180996773388312),(1062,1605789),(1064,15235039383),(1066,1067454278904684692),(1068,103366442524835),(1069,113811936993429),(1071,12752167065),(1073,936859236700807304),(1075,1117015866313211993),(1077,1711436584656314445),(1078,1925307),(1079,139104395993269),(1081,138554573144173),(1083,4612167960768899620909),(1093,106389051217826614904102937),(1095,129205167055002),(1097,1017936125225369795),(1099,8892235962721758331031),(1107,70730351788226114873680031),(1111,864788446912536744),(1113,139104932946113),(1115,9445737374571684036767),(1117,16980582593),(1119,140202632265903),(1121,7158165462447820128407),(1123,15168250025),(1125,932356736383549611),(1137,1148557009912447166),(1153,131405465510039),(1164,140203773403359),(1219,13154820249),(1220,1022426529572208790),(1221,1044943977550520470),(1222,1153060608600146101),(1223,1622169),(1224,77380144857966262831407275),(1226,103366241099940),(1227,14462598659850004201478),(1228,1818825),(1229,1711436585125814325),(1230,14020088508101866037301),(1232,139104127639708),(1233,1135019818925662394),(1237,1925298),(1238,3481957),(1240,8154316667325106069658),(1241,140203705983135),(1242,14020088508101865988149),(1243,1148557009375445199),(1244,1058449279075770522),(1245,140754468577483),(1246,15234949269),(1247,1148554810352296158),(1248,132506923385002),(1249,4612181473217049231402),(1250,13356005719799457685578),(1251,15101305004),(1252,13355951676603929239594),(1253,4382581011548450427458792370138170240649969668),(1254,623992812530671267157087068330),(1257,16712081633),(1259,1711499815500619836),(1260,8744752085973725454484),(1261,999894785660797078),(1262,89766579425514300381888520),(1263,1646742),(1264,17181909185),(1265,7158138430403755819029),(1266,9335124487216131555484),(1268,12752167081),(1269,792354168956826382205434232892),(1271,139104932602040),(1272,633898146676441610717519790248),(1273,139101912703165),(1274,9298154414233064259749),(1275,139101174407316),(1276,136904768757953),(1277,3416445),(1278,32644723700696387932299305),(1279,14899765398),(1280,140754603090110),(1281,869299193029902486),(1282,140754200043689),(1283,14765629635),(1284,3481897),(1285,1711436584052072507),(1286,136901949825174),(1288,106115422945430),(1289,1139515171880214682),(1290,309519166034519324155938824265),(1291,1121528262100951192),(1292,122056999157910),(1293,136905305432200),(1295,614074481177551579073395228692),(1296,139104396091548),(1297,3416421),(1298,120958359920792),(1299,140754200043701),(1301,3416373),(1302,1121528262100844696),(1303,17181909173),(1304,17181909233),(1305,112162871140533),(1306,136905372737737),(1307,12148088982),(1311,101167217803412),(1312,140200350539930),(1313,130857454813353),(1317,1724938037890949156),(1318,41210611604508805778773278520133484570),(1320,16712007861),(1321,1925301),(1322,17181909193),(1325,15168192693),(1327,16711753912),(1328,101167016517782),(1329,130857656189126),(1331,132506722255055),(1335,140204712902849),(1336,131954818482281),(1337,693273021061307823869334331412),(1338,16175161513),(1341,9298239969426475360296),(1342,9445818460806795624623),(1343,92366560895049),(1344,9150665994297548857451),(1345,1067481769648562348),(1346,9445872496305608679618),(1347,140202833617055),(1348,1085495067370872990),(1349,1044936280432255112),(1350,1044941228234580104),(1351,140754468872380),(1352,57491281268285738268900803298793144324),(1353,4612194982366664163396),(1356,104465551401113),(1357,1711436585059000412),(1359,106115624222889),(1360,68311098002772127777063064),(1361,1071980969618620585),(1362,14832853164),(1364,99139296414993015154343943),(1366,9335137999664885350570),(1368,1071984268488851614),(1369,132505044328614),(1370,103366241132713),(1371,99517145055380),(1372,1711436585059000380),(1374,112162871017627),(1375,111225344855152483302449200),(1376,111225344864161882050404425),(1377,136901815607460),(1378,1148557009375559900),(1379,1148557009375559868),(1381,132507057873052),(1382,15570878627),(1383,15973531811),(1384,13134824943146375118949),(1385,16980353196),(1386,12752019606),(1387,57732997076640522871013512),(1388,111225344864161882050142249),(1389,11946778787),(1390,732894659248564768110910160904),(1391,93091014622876103306715156),(1392,8892402629444485013660),(1394,122608030015637),(1395,13356032158),(1398,140204444229813),(1400,139101912670389),(1401,13134568226422339837993),(1402,13020651699),(1405,815249400968618132),(1406,139103993340097),(1407,881470134163235720087026335845),(1409,15168192699),(1411,1851579),(1412,1711436585461702748),(1414,3481969),(1415,120409812222110),(1416,1071984269830987939),(1419,136901949825190),(1421,1851573),(1422,16712081601),(1423,1715930838636208164),(1425,111225344855152482161532969),(1426,1148557009912447198),(1427,8707921672961711890605),(1429,128656686538949),(1431,6936804533563976655011),(1432,1153061708514156719),(1433,96718234970215894479085593),(1434,309514329630070912962005499929),(1435,17114800369),(1436,9371950397727291424942),(1437,131407411396759),(1440,1564831),(1441,131957302050973),(1442,8302034753246813479063),(1443,111225344864161881848815657),(1444,104465954128041),(1445,107603032030833776471711840),(1447,72846562326919315621159088),(1449,37783101322570960462118960),(1450,1661887643107762212),(1451,1711436585126076507),(1453,14020088508102268952667),(1454,1711436585461702716),(1455,11363757330148387692569),(1459,855786745484386458),(1461,140204712927420),(1463,129207784562854),(1464,96717644530288698296016921),(1465,37782916828106974120386619),(1467,2292152470062705267505270049783812),(1469,1121528263644618888),(1470,16711622793),(1471,9150593986731625611357),(1472,11363649248705535975465),(1473,140754200043673),(1475,124259780911270),(1476,314474552489432264189546004505),(1477,17181909145),(1479,8375650571313321672852),(1480,1008921229187940551),(1483,6490925730759509727213542756122683),(1487,53175285961234361156121588086444720160),(1488,1818777),(1489,15385052987364108312612),(1490,19647332235249631598346276),(1491,1646745),(1492,98966449619093),(1496,128657827389637),(1501,70729171052474814881349786),(1502,1071967225521758377),(1507,117572721930475793989894150),(1508,71939794188743397875146910),(1511,127247707088166044832276521),(1512,132507124908233),(1513,8892344074403931758751),(1514,106390158035979637269012512),(1515,14056855885013754511392),(1517,140203706269883),(1519,792320012116377257676477235225),(1520,107601482004391887077023785),(1522,792320013149539043741067051033),(1523,111225861386504544165683241),(1524,10920940896787183771655),(1525,130857051930799),(1526,12986944728738331992096),(1527,120960977551519),(1528,1148550411298611363),(1530,12765583799854018551837),(1531,13825851543),(1532,1925283),(1533,9371954918371161071774),(1535,96718751479049958145302553),(1539,32154429971678521008880133346533593942607945318404),(1540,96718751551107552183230505),(1542,4612100382032457539620),(1543,554647917096469155545944072217),(1545,13624737989),(1546,14765613256),(1547,96717644530288697490612249),(1548,139104059367485),(1550,16712081592),(1551,1116998264529788969),(1553,50516667710399487297460785818942865416),(1554,4612172464368527048740),(1555,140200082030767),(1556,16980385940),(1562,13134590746069744132137),(1564,112163609436357),(1568,111225787599531549473415248),(1572,810733705035440277),(1573,132506923630758),(1574,111225787599531549674766384),(1575,15532721495754548740121),(1576,11363464596172608577555),(1579,1851586),(1580,140204444229785),(1582,17114456254),(1583,1711436584655953965),(1585,8892375579808369025160),(1587,104465954128047),(1590,8744603470484557111450),(1591,8892375602350102462600),(1595,1121499673456427161),(1597,67706930150789202828230792),(1598,120960977592474),(1602,136904298733749),(1604,1004406083547381919),(1605,17114734785),(1607,106389051208817216625811481),(1609,129758144192687),(1612,8892375602350102446216),(1613,8670969634170376511647),(1614,13356014728647979868202),(1615,130304208838818),(1618,96718677547956825762471984),(1619,58035449946521208748359848),(1621,37783101282013821582778393),(1624,9372026984762365821119),(1626,1044959372189884574),(1628,37782916652445147639250992),(1631,12953542809),(1632,122059079803047),(1635,13134550210372683980836),(1636,136905372795073),(1642,39881586512052321653130922690618368094),(1644,1058470170803429546),(1646,12953542825),(1647,1148557009039925468),(1648,17114587310),(1650,140203504746662),(1653,18777576772945729477207423857900036137),(1654,58337681405931764137042069),(1655,1139543212715417820),(1656,9298240005718681542853),(1657,130305551278274),(1658,1049463522445557957),(1660,8892344074403931758752),(1661,13020602547),(1662,140204444229801),(1663,140754602696879),(1664,140204712665263),(1667,250083535267877561561594069033),(1668,96717644530288698296041501),(1669,16711753881),(1670,13355951676603929239626),(1673,140203773018271),(1674,140754602934459),(1676,124808261599429),(1677,1134999473396523113),(1678,981877085327663194),(1679,114855996481574404088496218),(1680,58035376159544913910137000),(1681,13134644789265474297892),(1682,15532721518847716007972),(1683,120960038019220),(1684,9335043403728658276500),(1689,1053952271551668296),(1691,1711436585125814331),(1693,17181909161),(1694,2039977),(1696,16712007833),(1698,878300893853974677),(1699,1135035763588440154),(1701,16712081589),(1703,9298167940976811278509),(1705,140204712927405),(1706,14020088508101866299483),(1707,140204444573889),(1709,15571099843),(1711,140203772985502),(1712,1144028117692047546),(1714,9445881516151394648251),(1715,139104932864153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152030c06f00d5 0x7b407980eb0876 0x26f4150406b83ea 0x27a416c8a370fc2) (w 0x280203bc279035e 0x1e62df8a7d047a 0x2e8203dc0051119 0x2944434407d8a76)) (q (w 0x5203fc8810cf2 0x19e403f88690b86 0x22444388d3d10ca 0x1bcc37486f71112) (w 0x342c43040159102 0x2b7455f82cf10ea 0x202c4068755161a 0x1bfc034887916ae))) (q (q (w 0xac01383a304ba 0x180432e801510fa 0x1fe44085ad1122 0x2ae2e182f905ed) (w 0x9425e85750509 0x1a8c56084fb0c52 0x1e7c3d089fb0fd2 0x5443e84d71552)) (q (w 0x224444086010cba 0x8c43040eb90ea 0x21c405580eb01df 0x197444085ad00fe) (w 0x1a40f586fe80ff 0x9402c868481d7 0x180432e85ab142a 0x5443e85c51102)))) (q (q (q (w 0x173c43a40f39122 0x2194075887901e6 0x1fe00a865d00fe 0x18ec2ba81fd02c5) (w 0x8dc3a9810f0206 0x16f401580270e8e 0x21c44408d4b10d2 0x3ae36d88950dea)) (q (w 0x3ac2d9882b10e9 0x34f443240eb9102 0x1fc44480eb01e7 0x10d4079407f9122) (w 0x21c423d88891102 0x5443e852b0dd6 0x3bc03f86d3112a 0x1a645be8b7a81d7))) (q (q (w 0x5407588750b86 0x2192075c07f08f6 0x1e9c39380cb077a 0xa443084d71552) (w 0x21c400a887d004e 0x44443a85ab0dd6 0x3ac43c80310aea 0x1fc23d88891102)) (q (w 0x62c5d140158046 0x21841648be90ea6 0x21d444085b30046 0x289c434801514aa) (w 0x545028865002a 0x1fe00a8d3a8053 0x4456e80fd10f9 0xac0138a311112))))) (q (q (q (q (w 0x295443a88810b66 0x1fc43282cf002a 0xa4438802310c2 0x191c23f401580f6) (w 0x262c5668850804f 0x10042e382df118e 0xae45b85708053 0x74a03dc15d19f1)) (q (w 0x84a03fccfb015a 0x3426740eb8472 0x15e405f40ef863e 0x34c13940bf8aee) (w 0x43c35140d38d02 0x540048a9081e7 0x446004871c8207 0x1c920aec0090e3d))) (q (q (w 0x2438641a18012 0x54004805e8353 0x54004870e80bf 0x2400a87288377) (w 0x540048996837f 0x71e00a87048387 0x142a0e9c01516ed 0x2460341e58012)) (q (w 0x245e341e9802a 0x242db41eb802a 0x243d641f5802a 0x2412f41fd802a) (w 0x2400a8336840b 0x2400a83e48417 0x84e0048328841f 0x86600480151395)))) (q (q (q (w 0x8ae004801509bd 0xbea08cc0090231 0x442004c0150012 0x71c0884015837e) (w 0x8b619c8d08838f 0x10f42d480ed00a9 0x3b607a831d16ce 0x8ce4c08ab912d9)) (q (w 0x19a11dca8112e9 0x229c0a0832315b6 0x90e57a80f500de 0x4fc12280ed17dd) (w 0x3b61218af50282 0xefc57a8b4116cd 0x2eea076c0f501da 0x8946444243872a))) (q (q (w 0x2fbc55281ed164e 0x3b464d84430af6 0xd6424584ca81db 0x1b407a80ed048b) (w 0xa04121800681db 0x8ee012823a8487 0x148212bc3f10979 0xfc42394259873a)) (q (w 0xfea12fc5230c36 0x2ffc42442758aee 0x10d213bc16306ea 0x23ac48389090a56) (w 0x2434488890511a6 0xa3605484c084fb 0x180a14ac9bd0981 0x64455b429784f2)))))) (q (q (q (q (q (w 0x346429184c08553 0xb1e0298d4e855f 0x1aa2165c4a30ead 0x77411542d180fe) (w 0x191406e42d583be 0x2f444cc89df0b7e 0xb9e4f9854281bb 0xbce2dc85f319d5)) (q (w 0x942dc85f51581 0xbde4a9894f12aa 0x236a17cc84d0a4d 0x45c49f42fb8046) (w 0xb7446d8a5f1666 0x36669e88f301b2 0x254406c8d071211 0x34f4479892f04ba))) (q (q (w 0x3660cd832102c6 0x24245c582d10ad1 0x23cc16782c311b6 0x3f40e541179a7a) (w 0x941dc40fd84ba 0x34f4479895112a6 0xbfc08f886d0cba 0x66c497811701b2)) (q (w 0xbcc52a893e81b3 0x34f447989511212 0x22cc4a98025144e 0x36632e80d90dd6) (w 0x1554479813305ed 0x180469e8d1d0cba 0x20c40f4411792a2 0x6945f383f50902)))) (q (q (q (w 0x1efc3f384151582 0x135c01b84a30f3e 0x20ec05d88db0d16 0x180469e8d1d11e6) (w 0x66c06c895912a2 0x2ee49f8d3d003e 0x45a08fc2ef14be 0x3644ac893f10da)) (q (w 0x347a055c65d0156 0x47c48480ab07aa 0x180469e8d1d11e6 0x2ae4a880d912b2) (w 0x19e452a80bb1211 0x2564055892f0dfe 0x23cc4a8865d01b2 0x2552055c5551a7a))) (q (q (w 0x2ae205dc0ab1a96 0x21b44a98d47030e 0x24240c582c30676 0x34f4479892f0176) (w 0x2ac02d895912a2 0x2c744aa40d98d1a 0x36606c80ab8156 0x2ac497834b05f5)) (q (w 0x3640b180bb1212 0x66c69e88f312a2 0x2ac068894e8157 0x78c00184328177) (w 0x11dc088875d06d2 0x3104229834304a6 0x6645848b5d189a 0x1f5c40687e71392))))) (q (q (q (q (w 0x21dc3e589ad1446 0x20ec68e862b186a 0xbfc0cd8d3d11e6 0xe4a880bb12b2) (w 0x25442d98a35127d 0x2552068cd3d11e6 0x2ac4a7800313a6 0xb743e3400392a6)) (q (w 0x9468e8b470fce 0x34f447989d312aa 0x351c4ac80ab129e 0x9ec4a889530176) (w 0x24ba06cc0031212 0xc48480d9190a 0x253a001c0ab129e 0xa06cc0ab105a))) (q (q (w 0x97465c41178c72 0x58422a411f8c02 0x5861718a110702 0x255433c892f0dee) (w 0x253c69e88f312a2 0x242405d89590156 0x18ec33e4187822e 0x7b469081998b7a)) (q (w 0x69614086f30636 0x1e245c58c4f11b5 0x12ac340824f074e 0xe541c9863f000e) (w 0x8dc2f881a506e2 0x58449782c30676 0x62c00180bb12b2 0x23cc4a881171212)))) (q (q (q (w 0x61c06886f31a7a 0x6620b0c0ab129e 0x27e20c3c6130dee 0x16f425741a58ce6) (w 0x1bdc0018187034a 0x5841a480ab129e 0x34743008c24830f 0x2ec4ac818712aa)) (q (w 0x254408b89090316 0x5841928d3d11e6 0xdbc089888e830f 0x664140821d194e) (w 0x34411b85f102c2 0x242433c89550de6 0x2544055894f022e 0x24bc0018d3d11e6))) (q (q (w 0x66605d8959030e 0x1c255858101a5 0x6641ca83930c7e 0x1bcc06882370be2) (w 0x61c497867912aa 0xc08b890902c2 0x23cc4a880bb12b2 0xe055894f1a7a)) (q (w 0x47c16780d911b5 0x23cc4a889d312aa 0xc84055894f1a7a 0x24bc0cd89590006) (w 0x9430b40bb86ce 0x2e04484803f12a6 0x1e243c5876d161a 0x97446d82cf074e))))))) (q (q (q (q (q (q (w 0x16c23d86e91ace 0x34f447989510d1a 0x24bc0b180ab129e 0xfe001819b0642) (w 0x2ee19280030176 0x1dc414782c113dd 0x254c0c58c350faa 0x16c1ad8afd1212)) (q (w 0x34f447989510d1a 0x2ec19280ab129e 0x18041ea89b480b7 0x23cc4a88d1d01a3) (w 0x34e00181631a7a 0x255405589d3129d 0x256448480d301b3 0x253c05d8c8500b6))) (q (q (w 0x19044ac405b8156 0x24bc374817f127e 0x32145178ac3142e 0xc0b18d3d11e6) (w 0x2ac4a7865d00b6 0x16e0cd802311b6 0x22ec01f8327125d 0x16c48480d312b2)) (q (w 0xe06c800302c6 0x25442d985c9127d 0x34744aa800311e6 0x1b6c22c403f9a7a) (w 0x1c6c023405b8006 0x209c606876909f6 0x27c2023c2c30316 0x2cc46b284890b7a)))) (q (q (q (w 0x18f44df804702c6 0x11ec4ac80030db6 0x242402d892f12a2 0x11e69e88f31a96) (w 0x24bc0238d47046d 0x25646a5890900b6 0x34f4479895108f6 0x289418f4047807e)) (q (w 0xe1c1928b8309f6 0x111c5ae80f303b6 0x1b7c3eb880d1392 0x30d406487cb135a) (w 0xfc69e88f30516 0x2544001864b0d3e 0x11c012895312aa 0x16c576890880b7))) (q (q (w 0x4cc56c405b8006 0x23cc012805b125e 0x2544300803f1a7a 0x1a9201fc04712aa) (w 0x18e40b140338066 0x253c46d8033065a 0xc01f86010c96 0x255433c890904ba)) (q (w 0x34f44798951008e 0x2140b889cc8067 0x31dc1518825098e 0x7c34c807f0842) (w 0xcc3b580ad05ea 0xc01f869f0c96 0x11c4aa86791212 0x34f44798951125e))))) (q (q (q (q (w 0xce001803f1aae 0x1b4c67f8ce10765 0xfe001803312b2 0xc01986c712b1) (w 0x24243698a2e80b7 0x24bc0018025089e 0x254469e88f3007e 0x16c4a9804712aa)) (q (w 0x174001c03312b2 0x75c10d81d88067 0xffc2548426807f 0x16e2928a20808f) (w 0xb7c0f881af0535 0x294157812a80bb 0x315a03fc57b0afa 0x1fe5d3807f009a))) (q (q (w 0x2ae2f68ac111e1 0x2eea05dc75f0385 0x2c0a064c06d0736 0x2e040cf89290e96) (w 0x1fa43aa876d0382 0x107c4bb85750586 0xbe2069c97d12ca 0x12f4325806908c6)) (q (w 0x34c59185f10a2e 0x25dc2ba864d050a 0x1dac48a87f3083e 0x23fc00f896f14fe) (w 0xe8c4a58691046a 0x34e325896512fa 0x34e0698c591275 0x24543f982c90389)))) (q (q (q (w 0x134449d40d991fe 0x33940cf80d915da 0x28243d1841507ea 0x192c4b284d70d22) (w 0xdc4be896f0b56 0x14d202cc05911fe 0x192c02c87c31aae 0x16606988e71296)) (q (w 0x2bb416081191229 0x1f6c686842f0d2e 0x214c03a80fb02c6 0x192c4b280690006) (w 0x23fc36f896f0b56 0x164426540fb99fa 0x3ec32c869319c2 0x25f43e185350dbe))) (q (q (w 0x192c4a580d311ce 0x13c402c802512ee 0x259402c802510e6 0x252c4b785ab0c96) (w 0x17cc0b4405992fa 0x1f4c3d281a281f7 0x16ac47384d701f6 0x23fc325896509f6)) (q (w 0x25f4348896f19fa 0xdfc4bb40fb8c96 0x12f207dc6df01f6 0x13ec2ba864d050a) (w 0xb2c686411780b2 0x1f9c3f787d90f8a 0x25dc01288730cca 0xc07d893b022e)))))) (q (q (q (q (q (w 0x239c26b869100d2 0x25bc2d5864b12ca 0x1644be894b01a6 0xdc0654003966e) (w 0x32e52a800280b3 0x2dec3608bbd0075 0x1b6c32584cb0ac6 0x342c06580030802)) (q (w 0x5041b640038006 0x12e0258b7a8197 0x1fdc350864f0621 0x277406c40d38712) (w 0x2e1c449819f07c2 0x3ee2bb88ff006e 0x6dc27681c919e1 0x15dc07d80070aa6))) (q (q (w 0x4fc06982830182 0x346c4b784cb099e 0x259426b869112fa 0xec025894b0022) (w 0xb8c34c89e111ce 0x12e0018023047e 0x120c2ca84d5056d 0xb8c34c804b080a)) (q (w 0x3f451787f28097 0x252c00889650dfe 0x8c473896f0006 0x24ec4be8d1b11fe) (w 0x8c01d804b1436 0xbc15f404b9a7a 0x2640cf84cd02ea 0x16453980d90166)))) (q (q (q (w 0x1f4c3ea873f0eb6 0xd2c49482810e7a 0xc4c28cc91276 0xdc6a5891512de) (w 0x1a4c048894b09ae 0x16f434c81b90076 0x239c02589d312ca 0x28ac10540038046)) (q (w 0x20453980870e72 0x130c42680991a8a 0x331c2c383e107ce 0x2444a584d70006) (w 0x18143f986930d32 0x352c49d873d122a 0x214c0dc803b1992 0x16f401188e712de))) (q (q (w 0xe02589d312ca 0x297a02cc2490095 0x12c2de8a550122 0x23fc00185b31296) (w 0x8c02c803b12de 0x42025c5310007 0x12e001804b08f6 0x20ba02ccd4519e5)) (q (w 0x34540208a11092a 0x1d603a86df05c6 0x2ce20387f709a5 0x1e7426940d384b2) (w 0x42400386e30092 0x17fa024c6570cb2 0x11f438840d99662 0x16cc2c140fb88ee))))) (q (q (q (q (w 0x55c05c80da81fb 0x17a445786808173 0x15dc0518b8e81b7 0x4544d841098af2) (w 0x1304261846d0a4e 0x356c3674117813e 0x46620085bf159a 0x12342f5830f0d59)) (q (w 0x1c3248611136e 0x26da095c39b0732 0x16c12c807380e6 0x16e5008ad3043a) (w 0x13041f880a700a9 0x4fc5a240a7897a 0x4fe31d867e8267 0xca0abc2b50fc1))) (q (q (w 0x2464366416180d2 0xa320b4c6d708d6 0x2a1c6af4187940e 0x3a637280e90a9e) (w 0xe120ccc60b02b9 0x232c02b41a38706 0x7b40358007086e 0x1254003405783e6)) (q (w 0x19fa035c24b0282 0xa320d2c67d0ace 0x2a417e41c18422 0x2d0c1b241cb814a) (w 0x29e10880a683af 0x3220ecc27f0995 0x9e415b40c98276 0x101c411413b85ae)))) (q (q (q (w 0x30c59d874a8417 0x1a8454f8a0309aa 0x8462ba81af16de 0x1b2a10dcd0119c1) (w 0x4ae31e86d50256 0x28a11ac57917e1 0x28e0da882513fe 0x19c0608a19057d)) (q (w 0x2c1c4d585790aee 0x15f412d423f8502 0x42c19c82908493 0x42e5f6855b0222) (w 0x71a053cad3014d 0x260a0e3c431085a 0x58c493424b8336 0x96e2d3869284a7))) (q (q (w 0x9fe0a583790751 0x242c4af844f11e9 0xa0e4b0893112ba 0x28b2142c6d31a29) (w 0x274c01180110b9e 0xa6e436810e8517 0x352c04986ff0d2d 0x24e145869f05ba)) (q (w 0x941418a150041 0x96c3cd87cd10da 0xcc37f8b8b14aa 0x1a7c14580930536) (w 0xaac105800684b7 0x16f434c83950726 0x16f46a08281022e 0xa2c049869f04b6)))))))) (q (q (q (q (q (q (q (w 0x241c61a88f0822f 0x2c3450a87bd0f6e 0x202c40680210f9e 0x96e538819b16ae) (w 0x93c0778ced0981 0x199c0ed84fb064a 0x1f9c64e86a313ae 0x26b451187d7101a)) (q (w 0x25744af8b4b0f96 0x1a642ca825b12c2 0x297c538886d004a 0xb8c1c080410caa) (w 0xa6c049811719ba 0x10614580330336 0x133426782f117f5 0x15dc436804b0182))) (q (q (w 0x10414086d90d12 0xba404f84c08083 0xe5c03a8a0d0572 0x12e020828109c6) (w 0x304049c3d70979 0xa0436c86890096 0x3be090836e8097 0xafc12089ab03f1)) (q (w 0x19c45208115001a 0x2eea08ac3970502 0x3419182411356 0x4840778b17141a) (w 0x192c14082c7022a 0x12c020839700ea 0x79c003400d8db2 0x7fc24a80c906a6)))) (q (q (q (w 0x1b4c471828515a6 0xa0402586d9001a 0x1532006c041072e 0x3b458784cb0726) (w 0x33d425e858d001a 0xa0400686890d32 0x12ec250404194be 0xab4003809718fa)) (q (w 0x3dc2e18b670726 0x89c5be828101da 0xba400686c3009e 0x12e36c804105ba) (w 0xe4c1228ba902e9 0x12c17482810d12 0x1d602082dd001a 0xb7403a809f02e9))) (q (q (w 0x12c02082e305d2 0x3401882810d12 0x88a006c2811356 0x119466c403188e2) (w 0x1062ba81f31926 0x12e4778be11269 0x85203ac0bb03c5 0xdd408f409f82de)) (q (w 0x2ee4758905121a 0x326145802311b9 0x58c4af80250f05 0x242a076c961001a) (w 0x257433c80ed14a6 0x1b6c36989610006 0x23d434c86970b4e 0x3b614589311a7a))))) (q (q (q (q (w 0x2e9412e8c1d12c1 0x46c48583270316 0x32469e88f5059e 0x24c4076819b06ea) (w 0xa2c4ae800d02c6 0x17c40b5895e8193 0xc144cd81db0bae 0xc19687771016)) (q (w 0x340b1837508f6 0x3b60068163179e 0x200c26587c90999 0x205c07686bf0a52) (w 0x16f46a5890b0002 0x2cdc0cd837511ea 0x24c469e847b0006 0x3b600681630516))) (q (q (w 0xa0a064c2dd0191 0x124069868f004a 0x324076828b076a 0x2f3c3c440d39a7a) (w 0x58c069819b1812 0x24c40768961001a 0x324145890b11ea 0x1a1c08440c99a7a)) (q (w 0x177416a85da81a7 0x3e42f98cd481db 0x2ac69984a30cda 0x13ec0c440ab94e2) (w 0x1e5401985f1021e 0x234446f879713fa 0x3be000878717fe 0x2e5c07780651265)))) (q (q (q (w 0x24414580010f0e 0x3504349803b0d32 0x32423d80030b7a 0x34f40cd800d02c6) (w 0xfac01940658236 0x234c1ba8b351712 0x1a640488065120a 0x350401d854b0d26)) (q (w 0x46c064800d02c6 0x34f42de847b0006 0x13aa032cb370336 0x22c613409183ea) (w 0x30c001800709aa 0x13345928407080a 0x1a41da80490996 0x25aa024c065001a))) (q (q (w 0x23ec024819b0696 0x24dc41089111a7a 0x46c064800d02c6 0x46c031404980ca) (w 0x72415984ce80c7 0x15d44d58c57080a 0x204c3d4804a8117 0x2ac3f487e50f9e)) (q (w 0x94019852b04fa 0x340b180630116 0xa2c0cd811b0192 0x8c69e803b1436) (w 0x9dc329402580ca 0x2ec000878713d6 0x152c01280030836 0x340b18d3d0046)))))) (q (q (q (q (q (w 0x66c032811b0192 0x960ad80490516 0x32ac478404993c2 0x8c69e894311b2) (w 0x1bac37a8003128e 0x340b189070092 0x126415811b004a 0x9458e85c50d09)) (q (w 0x19bc10081e88097 0x1adc35c86310e5e 0x23dc6208a7b0c66 0x29c434f882911a2) (w 0x43f387bf0812 0x124251800d02c6 0x12401b810480c7 0x18c06888df09ae))) (q (q (w 0x1e7c53880210946 0x12c01182090002 0x9458e80110d3e 0x340b180490812) (w 0x303c46e40638336 0x84104802300c6 0x340b1819b0096 0x10240128b1d0022)) (q (w 0x9438b869f0092 0x4610d8a6e801b 0x9400688bb0005 0x365aa8ac08007) (w 0xafa001c11b0005 0x8614081770632 0x1db406f89e30521 0x2ffc1938789149a)))) (q (q (q (w 0x3042d78181124e 0x15d42bc85770476 0x24e406286870d7e 0x8e00189630a56) (w 0xa941eb81710181 0x38c0e340258986 0x213c493897501ce 0xc3fa40498006)) (q (w 0x17a402b85e68097 0x25d44e1896c80af 0x308a031c0031302 0x118c0fb4065806e) (w 0x263457880ab8d96 0x4ac31e861d0d5a 0x2ab205dc6110daa 0x1cc4f2857b150a))) (q (q (w 0x4841b2821d042e 0x1844095863d00d2 0x1ce36a87070176 0x1cc1ae80ab13e5) (w 0x1b543088707158e 0x24e2039c63d0256 0x2ae00180051916 0x15d453380411561)) (q (w 0x1a44d980d90cee 0x2d5c48f40418c7a 0x189c4e040bb9a6e 0x11e433b84651896) (w 0x10603486150082 0x1db45c08a5b1225 0x2dfc47e8a0b1016 0x144c0896d124e))))) (q (q (q (q (w 0x1a4672812507b2 0x15d403981490156 0x1ce00180410a2e 0x11146708cc10da1) (w 0x1cc313824100a6 0x18f42ba85e900d2 0x2f6a034c0410a2e 0x18f40348c9319c2)) (q (w 0x4a414640418082 0xc2e840698152 0x2ae001896c80e7 0x244a062c00311c9) (w 0xc4a440c98006 0x39e001898081b3 0x1bea077c0030df9 0xc4bd40f98006))) (q (q (w 0x4260018974820b 0x24e208ac0030e01 0xc42741178006 0x47e00189628237) (w 0xbf2090c00311f9 0xc43341258006 0x4ae0018c1e8253 0x29320a4c0030819)) (q (w 0xc09c41638006 0x5ae00182628273 0xa1a0b7c0030511 0xc50f41718006) (w 0x5de001854682eb 0x16c20c0c0030465 0xc0e541898006 0x15dc06082be8007)))) (q (q (q (w 0x66e3438579036e 0x72605e82e50575 0x1704521868702a9 0xfc0ce8b488397) (w 0xfe0d781f102f6 0x134a0bdc4f90065 0x1354202874b00d6 0x6bc53082bd0d0e)) (q (w 0xfc631889680d7 0xfe0f885c714c2 0x32e54c80cb0391 0xfa0cec0bd00d5) (w 0x72a01fc1af0072 0x2e401f41c98c8e 0x1409040398072 0x2e636a82cc807f))) (q (q (w 0x95a0f1c0050235 0xb940ce41e78a46 0x7a62bb874a833b 0x11a02ec5c700b9) (w 0x14c1a640478b7e 0x7600e820e80a7 0xeaa0abc2b102ad 0x13540aa41f18dda)) (q (w 0x2c605884b482ab 0x3420a3c2c5028d 0x1f7c10c40d18b5a 0x2262dc808883ef) (w 0xca100c43d0065 0x151401942098886 0x8562208032841f 0xca10bc50d0065))))))) (q (q (q (q (q (q (w 0x10e401942198a92 0x87628880328437 0xca07ac0f50065 0x144c01940f181e2) (w 0x89e28780328447 0xca07bc0f70065 0x13cc019423389ea 0xce27b80328483)) (q (w 0x1122122c4dd0895 0x1374007425789ba 0x96e26e8552801f 0x5a2131c53b0b75) (w 0xab40ab4169872e 0x15e124805682af 0x217a044c4d70111 0x82a123c197048e))) (q (q (w 0x208a105c5c1035e 0xd8c03b41ad835a 0xe4442a80550c4a 0x179203bc2d914ea) (w 0x268a124c579036a 0xe4c1c880770c36 0x26f400388c30542 0x2acc0ab813d0aee)) (q (w 0x9e412482bb056e 0x39418340778b7e 0x344c003427786e6 0xed462e86d1117e) (w 0x2dc53080d284fb 0x15e42bb827905b6 0x4142f980aa816f 0xed405940d38212)))) (q (q (q (w 0x2b12059c2590cae 0x17c436a8a8f00b6 0xc1202dc0d302de 0x40e3a287750206) (w 0x175418282d309c9 0x40c40b86bf0bae 0x101c12d410386ea 0x2e840f5898f0246)) (q (w 0x205c5ff86bf018a 0x94c1ba811f0f0e 0xe9a12cc24b022e 0xf2c38c81550582) (w 0x98435f81f5103a 0x4840ef85d703c2 0x1d145c08305062a 0x4443b382591456))) (q (q (w 0x32408185010342 0x17ec2f9811f0236 0x45c12983750bfa 0xfdc1e841038496) (w 0x3940fa81c307c6 0xc1c2ec81df03c2 0x17ec2fe815d060a 0x9663ba8bf482ab)) (q (w 0x574130c0e50385 0x1c8c5fa828389d6 0x38c00a42858ef2 0x18dc2ea84e901ca) (w 0x4a41ee40158c6a 0x3740648297018a 0x206c3e28305064e 0x45c1ba87450d7e))))) (q (q (q (q (w 0x38e08f824b0a56 0x175400a85010505 0x1dd429586350c6e 0x364122825e802b) (w 0x40c0aa847515e2 0xf2c07283030386 0x24427586b302ba 0x77c0f084fb0a02)) (q (w 0x34c2f885e109ca 0x1dd43a282ff02de 0x5435f88190fb2 0x46c08485fb0bfa) (w 0x45c1ba811f0a56 0xc22048c05b0496 0x13ec27086b3064a 0x1a1c2bb80188207))) (q (q (w 0xc9c07180c9037a 0x1241828167064a 0x176408184e701be 0x1d143ba80150122) (w 0x17f42fd811b0be2 0x14ac0b7810901a6 0x45c1ba82ff023e 0x98200ac05b0496)) (q (w 0xa14182830d0426 0x18d431b85d70baa 0xdd400a88170d7e 0x4242fe85fb0236) (w 0x16c125852b022e 0x49c00b4015823e 0x1e1c06380cd045a 0x5e0a982c50e72)))) (q (q (q (w 0x1dd41488c1909c9 0x4a416280171456 0x6f405280c9018a 0x3044ef80970132) (w 0xa0458385770af2 0x47c125852b022e 0x72c090401781be 0x6606482c10256)) (q (w 0x8ba00bc5f1002d 0x1ee43b6871915be 0xce408084e50f6a 0x1d8c088850102a2) (w 0x284c0f580c90032 0x37c00b837106f2 0x17f42fd85f30236 0x47c295811701a6))) (q (q (w 0x18a40b7801504a6 0x16c12586370c6a 0x2c1a00bc1090baa 0x2464c780bd1312) (w 0x31ea04bc6b90495 0x4a40ce80a5003e 0x277c07f85010012 0x641d4401f8182)) (q (w 0x13ec3598083064a 0x4b405a84d70012 0x57439b81c30296 0x277c06c801f0352) (w 0x15dc2bc80c1010e 0x1dd438c87bf160e 0x45c08d85f10f72 0x25c275811f0a56)))))) (q (q (q (q (q (w 0x18d431b85d5002e 0x34c2fe85fb0c52 0x16c125852b0212 0x5bc00a8253023e) (w 0x1afc00c878e802f 0x48c1bc814b0c8e 0x20c0ae83250386 0x46c27d85010d66)) (q (w 0x4da00fc52b022e 0x45c06480190316 0xd4413d82548033 0x161c0bf8019010f) (w 0x135c205840f018a 0x1c6400481fd0aba 0x206c40e87cf0f8a 0x52c32386bf1032))) (q (q (w 0x1d9c0e1812306f2 0x45c08d81a102ba 0x662f8801f0a56 0x92c29580e109cd) (w 0x62c5cf4097823e 0x5fc04380c90672 0x102c20781290b0e 0x1d9c3d784a70812)) (q (w 0x157404b805f0376 0x1dd43e287190012 0x205c40d881d0f9e 0x14ac08d86bf1032) (w 0x45c08f81510496 0x21e140809080bf 0x21c58383cf0251 0x15e40cd81f8810f)))) (q (q (q (w 0x37c583832316ce 0x243df877509ce 0x17c1b88281010e 0x46c2f8801f0032) (w 0x34c2fe85fb0be6 0x92c29581170212 0x54129811f00b6 0x1a004c01702de)) (q (w 0x15dc2bc819b00ce 0x11d400ccb0702d6 0x2600a82530012 0x4840628251182d) (w 0x1bc203820b131e 0x1c6412583770032 0x241bb86bf103a 0x14ac00a8253002e))) (q (q (w 0x16c12580d3023e 0x82c0904009822e 0x1db400c881f00de 0x32408f8b710f12) (w 0x83c07b8242802b 0x8fc2bc819b0aee 0x45c00a8371160e 0x2942bc8b02802b)) (q (w 0x87426084bd07de 0x15e42bb80a4802f 0x5400b80c4803f 0x1acc192808306aa) (w 0x8742604015843a 0x2cac42d8232802f 0x2b94019405b9762 0x16c25e405f8482))))) (q (q (q (q (w 0x87400b805b80be 0x17c40048015002f 0x5ba004c16f01a6 0x2606980090dde) (w 0x48200ac2c90189 0x6e0bf818b0036 0x1be062819d0241 0x65c05e8b390145)) (q (w 0x9e416d885f048e 0x86410780068107 0x2a240f480c0810f 0x6bc6b080c31206) (w 0x2464f48a370b82 0x186036809f00c1 0xd2004c0090155 0xb844c78ba10906))) (q (q (w 0x1b61188074806b 0x5ba03ac0b304f9 0xf7a04bc0090a36 0x2204fc577080a) (w 0x262f8809719de 0x25e003864717d5 0xae2004c00902dd 0x34a051cc6717ee)) (q (w 0x12241f940098012 0x266401d842308d2 0x2ce25e89870802 0x2d662f818d163d) (w 0x2c42063c6010155 0x15ec2f340d38af2 0x2b8407b40df8412 0x2a206fc0f101be)))) (q (q (q (w 0xc1a070ccfb165e 0x46c07680490656 0x94c08480090bb6 0x8cc4dd8abc8093) (w 0x1aac35782250482 0x3b61f6827481c7 0x4544f984610979 0x1ad4294824101c6)) (q (w 0x53a071c21d0aaa 0x1aca07fc07d02d6 0x15456984c1023a 0x40e18082528203) (w 0x1302080c6230201 0x28fc150822115a6 0xe82091c2790582 0xaec0e8813d047a))) (q (q (w 0xe82093c1a70406 0xada096c2b515ae 0x9e4061812d0292 0xb040868a370242) (w 0x2b406282cf0242 0x7a2096c1170246 0x52415b8d611206 0xb0409680e1146e)) (q (w 0x314167812104f2 0x4b608b8123015a 0x3a09bc3611569 0x173407083fd00c2) (w 0xd444008859053e 0x48409b8ad3025a 0x2b4062803d059e 0x9e41608123015e))))))))) (q (q (q (q (q (q (q (q (w 0x24c070400f822e 0x9e434482c10542 0x49c10d80a880c3 0x24e13c810d00be) (w 0x90415d81ab010d 0xaa460983ef0182 0xd445788093098a 0xb04153803d00c2)) (q (w 0x1a24016821d04f2 0x3e13c82c1001e 0x3c030c27900e9 0x24e69482a0801f) (w 0x24c05781e700a9 0x3c09b8ad304f2 0x2b4c69340938582 0x2b414b822115e2))) (q (q (w 0x48416780c50a6e 0x3e08b800f0126 0x29840de85c702ad 0x2ab2049c2791692) (w 0x64409340a98c7e 0x1400740e184f2 0x960de8024801f 0x4a425187eb1581)) (q (w 0x47c08280d902ee 0x9601289de8247 0x4b6359845b1441 0x3940df81dd0221) (w 0x1afc0b18637060a 0x2f5400b852b04b2 0x1e343a288130f8a 0xdd45ef87870f0a)))) (q (q (q (w 0xd445788253089a 0x364094812d064a 0x3140a9811b001e 0x1364125811f022e) (w 0x79c57840178212 0x1aba00bc017025a 0x9e403a8017022a 0x1ea429580e28223)) (q (w 0x8ec5ef87851026 0x92a071c253064a 0x4441a880e300ea 0x47c13c8117001e) (w 0x5e0b98017018a 0x61c02a407590de 0x48409b89950322 0x2bc25e83e10f02))) (q (q (w 0x2dac12581091852 0x482057c0ab020a 0x49c02f8375011e 0xc4609851f0496) (w 0x12f40868299030e 0x41413c81171852 0x2ac1a8825315e2 0x1d40578109007a)) (q (w 0x2bc40f38117002e 0x5c08b8075015e 0x26457f401782e6 0x1f043e7873b019a) (w 0x4a401b85b30ab6 0xc6062811f01b2 0x14ac018802501b9 0x3140a984d90496))))) (q (q (q (q (w 0x2ad4090811f022e 0x2b4c1b080ab052e 0x5c27d851b043a 0x3e00782790012) (w 0xdd41298025160d 0x42413c824b011e 0x1ac406c80ab043a 0x2ad40c4812104ba)) (q (w 0xa5c062800f020a 0x47c27d8ad306c2 0x45c00480170a36 0x2b4693400f80c2) (w 0x3e529800e802f 0x132a012c4670161 0x27c2028257091a 0x3e002800e8063))) (q (q (w 0x1860198bb10465 0x131202dc05b0981 0x474089806180c2 0x1665a1805880eb) (w 0x17344dc804f014d 0xd4c04080a6809f 0x13e5d4804f023a 0x2bd40808c6d0d65)) (q (w 0x3054120408186aa 0x13146098032814f 0x2c600f8b06815f 0xfc40278ba90101) (w 0x30a405884bd07da 0xe4c208404f8a36 0x1443898c490ae6 0x2c1c0128d190ada)))) (q (q (q (w 0x12f43dd8281009e 0x160a027cc290a36 0x1e1c35f83a70cbe 0x1da451589ad1026) (w 0xc9c1ba82910ede 0x2ac0628253058a 0x45c12581050192 0x5dc2b68529000a)) (q (w 0x12f41f08099004a 0x1eec0af804f0a36 0x132a012c00f1852 0x19842c140518832) (w 0x1e1c35f83a70cbe 0x1da451589ad1026 0xc9c1ba82910ede 0x2ac0628253058a))) (q (q (w 0x45c12581050192 0x940288529000a 0x12f41f08099009e 0x1eec0af800f0a36) (w 0x7c65a40259852 0x2e840658ba700e6 0x30a405281b1019e 0x13543dd807d000e)) (q (w 0x146c25e898f07a6 0x75a00fc1f1004a 0x5a46a98cdf073e 0x146c00f80b916d6) (w 0x4740b6401f801e 0x18fa012c0591342 0xcc027c0df01ea 0x8043fd40518402)))))) (q (q (q (q (q (w 0x7cc08a80a90c22 0x6202cc21d03fe 0x21c02c820f000a 0x7c10e80a70432) (w 0xe5406089da8033 0x2c1c11f85770726 0x1f543ad874680b3 0x16cc01b8af3033e)) (q (w 0x45c09281210576 0x48a03ec0c50192 0x1f2040c0090476 0x304178825b0416) (w 0x242bb857900b2 0x54c0408b070502 0x3c06c8117018a 0x1408f852b0156))) (q (q (w 0x19a02cc019003e 0xf6c12d802102d6 0x2e844c780bd0922 0x7c0028059160e) (w 0x6604a886d0032 0x130425e8c1300bd 0x7a462b4021843a 0x6401040598aea)) (q (w 0x2fe402186888043 0x17e0d780588087 0x1db43e2877d0215 0x1e243c681eb0f9e) (w 0x58c0a98bff01ca 0x27f4090819d018a 0xc9c08d80090212 0x14ac08b825306ea)))) (q (q (q (w 0x263c0624067823e 0x4840db834b0086 0x94c02f80590aea 0x8c0a0825a8087) (w 0x30420380c5057e 0x34c2d1819d09aa 0x169c09081e91486 0x2403389fd0292)) (q (w 0x32435f86290086 0x94c08f852b06ea 0x8e007801f022e 0x1c645c08bff00dd) (w 0x8c40c881d0eda 0x47c12980c9022e 0x292011c00f003e 0x50406a804d15aa))) (q (q (w 0x2e84248825b026a 0x8c094898f017a 0x1ba011c01f01b2 0x1361618043858a) (w 0x45c06480ab0046 0x640078021000a 0xf3c5834019812a 0x82407640218032)) (q (w 0x35a011c9ab09aa 0x2a8c12d80c10076 0x2e9c1e780c3159e 0x1664ef89990802) (w 0x8410e802300b5 0x18a402c40238032 0x59406240598d7e 0x1c645c08bff0242))))) (q (q (q (q (w 0x16440c881d0eda 0x47c1ba80230a56 0x45c06480ab04a6 0x6400f800f000a) (w 0x323a007c0950042 0x9a425b40198a02 0x3e0ad800e803f 0x32c2010c0050211)) (q (w 0x6bc02240239ac2 0x36a022c5750b8e 0xa0407f40598b82 0x10e095804280b7) (w 0x30a437880250d55 0xd1409d851b097a 0x1a843dd8007036e 0x3122012c00f04c6))) (q (q (w 0x79c4ef82e71686 0x6dc09d8345004a 0x2bf413186a1000e 0x1eec614851b001e) (w 0x17e35080a2804b 0x3a033c2070409 0x2342ac406f8422 0x28ac3e285870526)) (q (w 0x7143a987591446 0x128c01b85a1033e 0x41406c80730252 0x2ac0c58189023e) (w 0x1f609080c50592 0x79c06b83f310c5 0xacc2694081880a 0x1cc03e85a10a52)))) (q (q (q (w 0x26ac62b84050102 0x32403f803b0aea 0x5f2037c06f000a 0x131426a80c1137a) (w 0x7ec1f0842b013e 0x99c2c185db15a6 0x7443e787d904da 0x2b040bf87e90fce)) (q (w 0x3640bb803d001a 0xa40ce8cdd00d6 0x414007814905be 0x42411d8009023e) (w 0x2ac03781b90496 0xf4545406b800a 0xf1a039c2df033a 0x3a03ec1590716))) (q (q (w 0x3406c40118022 0x8ec0bf800902ee 0x92c00982110052 0x9408f801100d6) (w 0x14055800f020a 0x17040148072801b 0x34007801384e2 0x1ae3b28c22801b)) (q (w 0x1ce2d980dd01b1 0x9403fc6ef001d 0xa3c08186be804b 0x1dc42948b070bba) (w 0x1f544cc83cf0fae 0x2bcc52580d90f96 0x8ec004810905e6 0x414012811f00de))))))) (q (q (q (q (q (q (w 0x92c0c5807f0312 0x3409082c90022 0x3600280c90156 0x34008c0350189) (w 0x27da006c005001e 0x36006800f06be 0x2c03e85971045 0x9c40d7805d05be)) (q (w 0x2a32005c5bf0df2 0x16d2007c2710b82 0xe2012c6e10c86 0x15aa005c2e50016) (w 0x19ec2a0821f1506 0x16fc25880790d06 0xe637086430082 0x13e0788acb009d))) (q (q (w 0x6bc0e4838b0141 0x3e16f800f007a 0x11c5a7826b000d 0x1ec5e9803b0c8e) (w 0x16fc64c406f8b7e 0x12c413789c680f3 0x1ee37c85bf00de 0x1f606e829513bd)) (q (w 0x18ec22f8b9114c5 0x1fe2f8810f027e 0x177c31a818500d9 0x21a036c9c50b12) (w 0x10044ef80bf035a 0x2062e080dd1332 0x210433e823904e5 0x264406d40878bd2)))) (q (q (q (w 0x179c04385bf090a 0x43c2ba863b0bd2 0x4c40a140878be2 0x3d40618219072a) (w 0x7c003408d8502 0x6bc04686470416 0x12142f3401f8b82 0x14f44cc408d8cf6)) (q (w 0x191c0ac802a812b 0x271c112821f0d06 0x16fc258806f00f6 0xde01b806a8057) (w 0x142035c21502f5 0xca028c2270c26 0x2bd402a82090446 0xd243cc831d03da))) (q (q (w 0x992019c051009e 0x1461998509013a 0x7da037c60d0331 0x202c04d818d0f9e) (w 0x1bc3528175184a 0x94c199811b00a2 0x14600680e70192 0x13c0d1820f00d5)) (q (w 0x341b540338066 0x1ae00680e6809f 0x3e2037c00d01dd 0x34025407b801a) (w 0x27e00689f48097 0x18a050c00d0301 0x170403f400d801a 0x14401b406384e2))))) (q (q (q (q (w 0x4840c58035018a 0xe8c08f860d00c6 0x1d4c06c80ab0cba 0x1ac06482530002) (w 0x6c6124037800a 0x94c199803700a3 0x2ac0c180c900d6 0xc940384037800a)) (q (w 0x15c090818b08aa 0x15d405585f100c6 0x1ac27f863b0306 0x6c2c24057823e) (w 0x15c5ab880b0f9e 0x32403580370066 0xce00280ab023e 0x1ac129833300a1))) (q (q (w 0xde00280c90156 0x32fc09080650189 0x19741d180050026 0x13ec3b3807d01b2) (w 0x20344358a9b0342 0x1f544d683430eb6 0xdc00d8d23184a 0xcc004810910ee)) (q (w 0x324055806b0236 0x36200dc005023e 0x4842d98073079e 0x14055801b0026) (w 0x8ec56080d88037 0x1f9c09082110052 0x180412580011072 0x94a019c06b020a)))) (q (q (q (w 0x2ac08f803319ba 0x4bc07583c4806f 0xa0465f84550636 0x62c61283250702) (w 0xcc12980370242 0x180403d811f0192 0x1ac055801b020a 0xa40bb4033800a)) (q (w 0x6e00d80330312 0x179c046848500b1 0xce31d85751926 0x17c411b8a750241) (w 0x45c03581830066 0x405082530212 0xde055806b13f6 0x1ac0908087046d))) (q (q (w 0x1d92028c1170156 0x27411787cf03ee 0x21dc0a9809b1016 0x424062899b106e) (w 0x6e453a819d0012 0x2ac01b878700a2 0x4e408b811f0192 0x6c037800500d6)) (q (w 0x60c01940378cba 0x522028c5f10012 0x169c2ba8c4b00e6 0x71c040801e80af) (w 0x314404e825300da 0x6740628be516e2 0x4842bf818d030a 0x1c6440f828f04fe)))))) (q (q (q (q (q (w 0x20443e7876d0fba 0x266c41b880b101a 0xdc02b80090212 0x47c06480ab0236) (w 0x1ac09c81170496 0x7e00d806f000a 0xddc0e984571115 0x3145b8809d0d76)) (q (w 0xa3c0ce8099031a 0x1f1438c827f106e 0x203c40881210eda 0x18044ce86791016) (w 0x45c09c801f020a 0x1ac08d824b0036 0x1408f80c90156 0xc4a00fc15b0037))) (q (q (w 0x6cc06040378702 0x2b9c13584d5057e 0x1a8404b8007080a 0x348c08485750f76) (w 0x62c413876f135a 0x2ac03580130242 0x7c13180050192 0x18640f780c080af)) (q (w 0x2fac0db824d080a 0x191c003819b04d6 0x15c12981a30f76 0x15e00f800504c6) (w 0x1c0cd87030249 0x16c3dd816b0146 0x36202cc28104c6 0x1be4090802b0b66)))) (q (q (q (w 0x14055800f00ae 0x692007c01f0232 0x3040ea84cd193e 0x17040ce80d3007a) (w 0x1c0db81e90232 0xae3dd864704c6 0xaec26381670005 0xc5426483e103ea)) (q (w 0x7340f28587198e 0x26b438d8c4b0fda 0x2430584fb020e 0x1f8c038876f0ed2) (w 0x62c5c089fd0b66 0x93c0a2802b0242 0xdd43c38ca50752 0x4e402c82530002))) (q (q (w 0x7a426a800f022e 0x3643238007036e 0x92c13181190f76 0x46c035801f0aaa) (w 0x9400280ab0192 0x89c02a4001803e 0xb2400840038446 0x4009803f0192)) (q (w 0x134064400f800a 0x40078005022e 0x15bc00a80c88003 0x4240bb8ad0801f) (w 0xb7c1338aa10f9e 0x484405821100ba 0x41403580d1136a 0x422008c1b70156))))) (q (q (q (q (w 0xc6c0ed81f3193a 0x30943e583250fae 0x4840c4818b15e6 0x441298cdd0502) (w 0x1eec35080070336 0x2ac01a82630c02 0x92c08280c900d6 0x5600d8001000a)) (q (w 0x5600a80e9003d 0xa45d3800f0241 0x13ba00dc015000a 0x337410882530476) (w 0x128c01a800f0242 0x32400d80d902ee 0x2ac300811f002a 0x92c0358001020a))) (q (q (w 0x42007c15b000a 0xa040db8253068a 0x1a8405180070d0e 0xb0406482630f76) (w 0x40028015001e 0x14cc07d8708801f 0x131c0e184fb042e 0x2d7c62883e1003a)) (q (w 0x8a40628583028e 0x6743e7876d0e32 0x20440c280070132 0x1eec41b81211016) (w 0x19e44ce8c25016a 0x7c05582630c02 0x3c09c81170192 0x4002810500d6)))) (q (q (q (w 0x5dc1e788c6800f 0x600380010312 0x14000815b0495 0x1406481170086) (w 0x1e0e08001801e 0x2b416d82491049 0x2ec5ab8930801f 0x16fc005800e8023)) (q (w 0x1da005c00104f2 0x3e00081af05b2 0x4cc2b6802f15a9 0x15e40da8a890262) (w 0x9e425885bf000e 0x165c33f40078002 0x12ec57d89d90d12 0x31bc0238007138e))) (q (q (w 0x16fc005803b00f2 0x400782790962 0x271c00b8054800f 0xf3c344400b8002) (w 0x13a007c00104f2 0xa840ca809f00ea 0xb640498ab7008a 0x1a200ac00104f2)) (q (w 0x2b2c04b84051792 0x15d4131865b0f76 0x200bc0010c76 0x1464018401b9636) (w 0x426d84bd00d2 0xf407080c0803b 0x6bc51b819d03d2 0x17a00fc00105b2)))))))) (q (q (q (q (q (w 0x2012c00104f2 0x98c01240298122 0x64c07b80528057 0x89c1f68055062e) (w 0x2b40b984c30446 0xe54419402f8002 0x9e2df80b7004e 0x1a8c07985f10065)) (q (w 0x9e01380008063 0xa5c110834f0015 0x2005c0010a6e 0x9ec0004033868e) (w 0xf613c80008077 0x201fc0ad0001 0xbac000404385ae 0x11e5198000808b))) (q (q (w 0x2026c9e90001 0x28dc000404f930e 0x1663e3800080af 0x2029c0530001) (w 0xb4000405b8a6e 0x17614b8000805b 0x202fc18f0001 0x1a40004063837a)) (q (w 0x1a605b800080cb 0x2035c1730001 0x764000406d8106 0x1ce059800080e3) (w 0x2c1a000c20d0001 0xc057406980d2 0x4bc022400380a6 0xdc042805e808b)))) (q (q (q (w 0x3dc00140378066 0x2c1c00081cf0aee 0x3dc03040038076 0x6c0e780630aee) (w 0x18600084c080bf 0xe0422a8045006d 0x12a019ccbf0066 0xcb413b404596e6)) (q (w 0xd401440758096 0xd4036807780d2 0x1b4017800280db 0x202c6928108805f) (w 0x364018886d0b66 0x2ac02d802702fe 0xd403780770242 0x47c01784ff00da))) (q (q (w 0x162a013c0050096 0x21b4263800907c2 0x11c0bf85b30a32 0x17402d80d9064a) (w 0x14025803f0016 0x1dc090802700da 0x192005c0050156 0x170411a8165053a)) (q (w 0x9e00580350c86 0x13c06c83e101f9 0x1f3c0138121174e 0xd405580111016) (w 0x2c020800902c2 0x30e2008c04b000a 0x1ac02784cb0a32 0x2c00880390a7a))))) (q (q (q (q (w 0x4c014400b80d2 0x10c016801a8023 0x21c17640138022 0x4c08b806f059e) (w 0x31408f80110242 0x12c129824b0016 0x4261401b800a 0x5c004804507c2)) (q (w 0x16cc01e811704a6 0x6c009800701b2 0x1405580110242 0x13fc2958bd68003) (w 0x144094800316ae 0x54c037824b083a 0x3140008033022e 0x14025811f0016))) (q (q (w 0x3dc02980548007 0x18c2bb82270446 0x22c58381cf00be 0x1a2428c8d18800f) (w 0x2004c01d00c2 0x5c004400b800e 0x2c00180010076 0x5c4000c15b083a)) (q (w 0x12c00280c68007 0x5ac026400b8006 0x22c0104011800a 0x310402c87e68027) (w 0x266406c81770946 0xac012811f041e 0x2ac01e824b0476 0xc009804b0086)))) (q (q (q (w 0x5e04580050002 0x13400a8023003d 0x203458686170242 0x8ec00b81170d92) (w 0x22c05582530496 0x4c00180050002 0x5dc50a40158096 0xac007811f01b2)) (q (w 0x2c02580030086 0x92c11d80050002 0x22c0028001002a 0x77403a8048802f) (w 0x343ee871b03c2 0x1b24196880d100a 0x2ac00b811706ea 0x54129824b0476))) (q (q (w 0x400980050116 0xda006c0030096 0x3200ac00d19ba 0x266406c4007800e) (w 0x47c3fb814d092a 0x440628263080e 0x1402b804d00d2 0x46001804b0016)) (q (w 0xcfc3ec822b1a19 0x1f9c1bb8379067a 0x97430b808f16a6 0x92c11d81210312) (w 0x78c00980030156 0x22c00280010096 0x2f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,241),(1,112),(2,121),(3,2080858),(4,1053966021286051931),(5,109),(6,2080954),(7,201),(8,102815679635547),(9,106),(10,2080961),(11,139649251762241),(12,106389051204313616998440985),(37,124),(39,1605785),(51,188186230592479742650573094916),(56,1818803),(57,1080987069361717416),(68,272246665016362143782068421612678079127577),(69,235),(74,17114603721),(85,983140),(98,10201530392),(108,13422755912),(116,17114603713),(139,12885884992),(143,15033368672),(148,123158725328985),(176,2089050),(187,16107765865),(188,140203706097833),(196,16107503721),(241,5),(293,17046683768),(588,13134644787616005333065),(688,106389641527147772022104089),(994,3514721),(999,3449189),(1290,309519166034519324155938824265),(1353,4612194982366664163396),(1375,111225344855152483302449200),(1414,3481969),(1453,14020088508102268952667),(1681,13134644789265474297892),(1706,14020088508101866299483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475463 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x5c00680110495 0x1400a8117000e 0x1a006c161000f 0x2ac6aa811f01d2) (w 0x14001804b001a 0x2540bc80728023 0x19a00ac0070002 0x128c0448abf0032)) (q (w 0x3a424c811f0252 0x13c00a80c501b2 0x6240bc8176802f 0x6e00080070033) (w 0x348c2c183e1002d 0x1f3c58687c50036 0x44405880d101e 0x18b431480ab0746))) (q (q (w 0x2c00681e30c5e 0x14009804b0006 0x13fc5494011800e 0x5404a83e1023e) (w 0xc025800d0156 0x31200ac007000a 0x1f141f08561009e 0x2d6c27f880f1526)) (q (w 0x12c00180050156 0x22009c013001a 0x2608f853d00e2 0x1400380d90026) (w 0x52009c08b001a 0x4408b80130c52 0x1c3148019000a 0x285400440118002)))) (q (w 0x4400780d902ee 0x3404580070002 0x2c0258003000a 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1322 91)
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
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),(R u115 (R u107 Z1780 107) 115),Z2764⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3965 u114 114),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1977 7),Z2909⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,Z2333,Z3315⟩,⟨⟨Z847,Z4165,Z847,Z847⟩,(R u91 Z1561 91),Z2560,Z3609⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z1841,(R Z2801 u114 114)⟩,⟨⟨(R Z446 u42 42),Z3983,(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1318 u122 122),Z2025,Z3178⟩,⟨⟨(R u70 Z679 70),(R Z4083 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),Z2371,Z3375⟩,⟨(R Z919 u27 27),Z1584,(R (R u115 Z2644 115) u123 123),Z3654⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3924,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),Z1892,Z2836⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4007,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1375,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3245⟩,⟨⟨(R u71 Z732 71),Z4105,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2416,Z3439⟩,⟨Z973,Z1635,(R u115 Z2680 115),Z3760⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3943,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1186,(R u70 Z1938 70),Z2866⟩,⟨⟨Z584,Z4027,Z584,Z584⟩,(R u91 Z1407 91),Z2285,Z3298⟩,⟨⟨Z787,Z4143,Z787,Z787⟩,Z1525,(R Z2461 u64 64),Z3524⟩,⟨Z1022,Z1693,(R (R Z2726 u49 49) u61 61),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1071 6),Z1799,Z2768⟩,⟨⟨(R u1 Z370 1),Z3971,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1261 121),(R u71 Z1993 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4054,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2345,Z3319⟩,⟨Z858,(R u91 Z1565 91),(R (R Z2566 u49 49) u58 58),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R Z1851 u108 108),Z2806⟩,⟨⟨(R u106 Z457 106),Z3989,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u91 Z1351 91),Z2043,Z3200⟩,⟨⟨(R u7 Z704 7),Z4088,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,Z2382,Z3382⟩,⟨(R u115 Z928 115),(R Z1610 u64 64),Z2658,Z3661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3930,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R Z1902 u69 69),Z2840⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,Z1389,(R u107 Z2214 107),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z746,Z4110,Z746,Z746⟩,Z1509,(R u107 Z2421 107),Z3495⟩,⟨Z977,Z1639,Z2690,Z3764⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3947,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1196,(R u70 Z1946 70),Z2882⟩,⟨⟨(R Z602 u5 5),Z4031,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1411 91),(R Z2300 u61 61),Z3302⟩,⟨⟨(R u1 Z795 1),(R Z4148 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,Z2477,Z3563⟩,⟨Z1034,(R Z1715 u42 42),(R Z2748 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),Z1820,Z2781⟩,⟨⟨(R u65 Z402 65),Z3975,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2002 71),Z3096⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,(R u106 Z2361 106),Z3331⟩,⟨Z873,Z1570,(R u115 Z2626 115),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),Z1869,Z2814⟩,⟨⟨Z468,Z3997,Z468,Z468⟩,(R u91 Z1360 91),Z2054,(R Z3208 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4094,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2392,Z3390⟩,⟨(R u91 Z935 91),Z1617,Z2662,Z3733⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3934,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1168,(R u6 Z1912 6),(R u115 Z2845 115)⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,Z1393,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z755,(R Z4133 u114 114),Z755,Z755⟩,Z1514,(R u107 Z2427 107),Z3505⟩,⟨Z998,(R (R Z1661 u41 41) u49 49),(R Z2699 u114 114),Z3780⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3953,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,(R u70 Z1951 70),Z2890⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1415,Z2317,Z3306⟩,⟨⟨(R u65 Z828 65),(R Z4152 u114 114),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,(R Z2486 u108 108),Z3570⟩,⟨Z1043,(R u106 Z1730 106),Z2753,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3883,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),Z1826,Z2788⟩,⟨⟨Z421,Z3979,Z421,Z421⟩,Z1307,Z2016,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4077,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1471,(R u106 Z2366 106),Z3339⟩,⟨(R Z895 u114 114),Z1575,(R u115 Z2636 115),Z3644⟩⟩,⟨⟨⟨Z187,Z3916,Z187,Z187⟩,(R u71 Z1139 71),Z1883,(R Z2832 u51 51)⟩,⟨⟨(R u91 Z506 91),(R Z4001 u114 114),(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 Z1371 91) u123 123),Z2063,(R u59 Z3229 59)⟩,⟨⟨(R u71 Z726 71),Z4099,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2411,Z3433⟩,⟨Z951,Z1625,Z2666,Z3741⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3938,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1176,(R u6 Z1921 6),(R u115 Z2850 115)⟩,⟨⟨(R Z577 u108 108),Z4020,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u91 Z1403 91),Z2242,Z3294⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,Z1519,(R Z2456 u64 64),Z3514⟩,⟨Z1002,(R u65 Z1679 65),Z2710,Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3961,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1967 7),Z2902⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,(R (R Z2328 u105 105) u125 125),Z3310⟩,⟨⟨(R u65 Z835 65),Z4161,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1544,(R u121 (R u115 Z2529 115) 121),Z3595⟩,⟨(R Z1053 u69 69),(R (R Z1772 u43 43) u51 51),Z2758,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1063 6),(R u115 Z1784 115),Z2765⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3966 u114 114),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1978 7),Z2910⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,Z2337,Z3316⟩,⟨⟨Z849,Z4166,Z849,Z849⟩,Z1562,(R (R Z2562 u49 49) u58 58),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),(R Z1847 u108 108),(R Z2802 u114 114)⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,(R Z1319 u122 122),Z2028,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z4085,Z686,Z686⟩,(R Z1480 u125 125),(R u106 Z2372 106),Z3376⟩,⟨(R (R Z923 u27 27) u51 51),Z1587,(R (R u115 Z2645 115) u123 123),Z3656⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3925 u114 114),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),Z1895,(R u115 Z2837 115)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4008,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1386,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3246⟩,⟨⟨Z735,(R Z4106 u114 114),Z735,Z735⟩,Z1500,Z2418,Z3446⟩,⟨Z974,Z1636,(R u115 Z2681 115),Z3761⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3944,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1187,(R u70 Z1940 70),Z2869⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,(R u91 Z1408 91),Z2291,Z3299⟩,⟨⟨Z789,Z4144,Z789,Z789⟩,Z1526,Z2463,Z3545⟩,⟨(R Z1025 u5 5),Z1696,Z2729,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1073 6),Z1810,Z2770⟩,⟨⟨(R u1 Z373 1),Z3972,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,(R u71 Z1997 71),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u6 Z651 6),Z4055,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1453 u25 25) u61 61),(R Z2351 u42 42),Z3320⟩,⟨Z860,(R u91 Z1566 91),(R Z2567 u58 58),Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1113 7),Z1852,Z2808⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,(R u91 Z1353 91),Z2045,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4089,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1484,Z2385,Z3384⟩,⟨(R u91 Z929 91),(R Z1611 u64 64),Z2659,Z3670⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3931,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R Z1904 u69 69),Z2841⟩,⟨⟨Z552,Z4012,Z552,Z552⟩,Z1390,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z749,Z4111,Z749,Z749⟩,Z1510,Z2422,Z3498⟩,⟨Z978,Z1640,Z2691,Z3775⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3948,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,(R u70 Z1947 70),(R Z2883 u64 64)⟩,⟨⟨Z609,Z4032,Z609,Z609⟩,Z1412,(R (R Z2302 u41 41) u61 61),Z3303⟩,⟨⟨(R u1 Z798 1),(R Z4149 u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,(R Z2482 u108 108),Z3564⟩,⟨Z1035,(R Z1718 u42 42),(R Z2750 u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1086 70),Z1823,Z2782⟩,⟨⟨(R u65 Z405 65),Z3976,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2003 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,(R u106 Z2362 106),Z3333⟩,⟨Z876,(R u91 Z1571 91),(R u115 Z2627 115),Z3625⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R Z1874 u5 5),Z2815⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,(R u91 Z1362 91),Z2059,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4095 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2396,Z3415⟩,⟨(R u115 Z937 115),Z1618,Z2663,Z3735⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3935,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,(R u6 Z1914 6),Z2846⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1394,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3291⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1516,Z2432,Z3509⟩,⟨Z999,(R u65 Z1670 65),Z2700,Z3782⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3954,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1210,Z1952,Z2892⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,Z1416,(R (R Z2323 u105 105) u125 125),Z3307⟩,⟨⟨(R u65 Z830 65),Z4158,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,(R Z2487 u108 108),Z3589⟩,⟨Z1045,(R Z1742 u114 114),Z2754,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3885,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),Z1828,Z2793⟩,⟨⟨Z424,Z3980,Z424,Z424⟩,Z1309,Z2019,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4078,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),(R u106 Z2367 106),Z3341⟩,⟨(R Z896 u114 114),Z1576,(R u115 Z2639 115),Z3645⟩⟩,⟨⟨⟨Z188,Z3921,Z188,Z188⟩,(R u71 Z1142 71),Z1884,(R u115 Z2833 115)⟩,⟨⟨(R u107 Z507 107),(R Z4002 u114 114),(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R u91 Z1372 91) u123 123),(R u106 Z2161 106),(R u59 Z3230 59)⟩,⟨⟨(R u71 Z727 71),Z4100,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R u107 Z2413 107),Z3434⟩,⟨Z962,Z1626,Z2667,Z3746⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3940,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,(R u6 Z1924 6),Z2856⟩,⟨⟨(R Z578 u108 108),Z4023,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u91 Z1404 91),Z2243,Z3295⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,Z1520,(R Z2458 u64 64),Z3515⟩,⟨Z1004,(R u65 Z1682 65),(R (R Z2721 u49 49) u61 61),Z3805⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3962,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u7 Z1973 7),Z2906⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2329,Z3311⟩,⟨⟨(R u65 Z837 65),Z4162,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1550,(R u121 Z2531 121),Z3596⟩,⟨(R Z1054 u69 69),(R u115 Z1775 115),Z2759,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),(R u115 (R u107 Z1786 107) 115),Z2766⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3969,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1988 71),Z2911⟩,⟨⟨(R u6 Z647 6),Z4050,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1450 u25 25) u61 61),Z2339,Z3317⟩,⟨⟨Z854,Z4167,Z854,Z854⟩,Z1563,(R (R Z2563 u49 49) u58 58),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R Z1849 u108 108),(R Z2804 u114 114)⟩,⟨⟨(R u106 Z451 106),Z3987,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1320 u122 122),Z2033,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4086,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,(R u106 Z2374 106),Z3378⟩,⟨(R (R Z924 u27 27) u51 51),Z1608,(R (R u115 Z2646 115) u123 123),Z3658⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3926 u114 114),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R u115 Z2838 115)⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,Z1387,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3247⟩,⟨⟨Z739,Z4108,Z739,Z739⟩,Z1506,(R u107 Z2419 107),Z3467⟩,⟨Z975,Z1637,(R u115 Z2682 115),Z3762⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3945,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1191,(R u70 Z1941 70),(R Z2880 u64 64)⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,(R u91 Z1409 91),(R (R Z2297 u41 41) u61 61),Z3300⟩,⟨⟨Z790,Z4145,Z790,Z790⟩,Z1528,Z2464,Z3546⟩,⟨(R Z1027 u5 5),Z1699,Z2736,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),Z1812,Z2771⟩,⟨⟨(R u65 Z396 65),Z3973,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1286,(R u71 Z1999 71),Z3052⟩,⟨⟨(R u6 Z653 6),(R Z4056 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1454 u25 25) u61 61),(R u106 Z2356 106),Z3321⟩,⟨Z863,(R u91 Z1567 91),(R u115 Z2623 115),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),Z1860,Z2809⟩,⟨⟨(R u106 Z463 106),Z3991,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u91 Z1354 91),Z2049,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z709,Z4090,Z709,Z709⟩,Z1485,Z2386,Z3385⟩,⟨(R u115 Z931 115),(R Z1612 u64 64),Z2660,Z3690⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,Z1905,(R u115 Z2843 115)⟩,⟨⟨Z553,Z4013,Z553,Z553⟩,Z1391,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z751,Z4112,Z751,Z751⟩,Z1512,Z2424,Z3500⟩,⟨Z992,(R u1 Z1644 1),Z2692,Z3776⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3951,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,(R u70 Z1949 70),(R Z2884 u64 64)⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,Z1413,Z2304,Z3304⟩,⟨⟨(R u1 Z804 1),(R Z4150 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,(R Z2483 u108 108),Z3566⟩,⟨Z1039,(R u106 Z1721 106),(R Z2751 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,(R u70 Z1089 70),Z1824,Z2783⟩,⟨⟨(R u65 Z411 65),Z3977,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,Z2363,Z3335⟩,⟨Z882,(R u91 Z1572 91),(R u115 Z2630 115),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R Z1875 u5 5),Z2820⟩,⟨⟨(R (R Z498 u27 27) u43 43),Z3999,(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,(R u91 Z1365 91),Z2060,Z3211⟩,⟨⟨(R u71 Z721 71),Z4097,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2398,Z3417⟩,⟨(R u115 (R u91 Z939 91) 115),Z1620,Z2664,Z3737⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3936,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,(R u6 Z1918 6),Z2847⟩,⟨⟨(R Z575 u108 108),Z4018,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1395,Z2240,Z3292⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,Z1517,Z2435,Z3510⟩,⟨Z1000,(R u65 Z1673 65),Z2703,Z3783⟩⟩,⟨⟨⟨Z315,Z3955,Z315,Z315⟩,Z1212,Z1958,Z2893⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1417,(R (R Z2325 u105 105) u125 125),Z3308⟩,⟨⟨(R u65 Z832 65),Z4159,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,(R u121 (R u115 Z2525 115) 121),Z3591⟩,⟨Z1048,Z1746,Z2755,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3886,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),Z1832,Z2794⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,Z1312,Z2022,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),(R u106 Z2368 106),Z3372⟩,⟨(R Z897 u114 114),(R u91 Z1578 91),(R (R u115 Z2641 115) u123 123),Z3652⟩⟩,⟨⟨⟨Z189,Z3922,Z189,Z189⟩,(R u71 Z1144 71),Z1886,Z2834⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4005,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R (R u91 Z1373 91) u123 123),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3231⟩,⟨⟨(R u71 Z729 71),Z4101,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R u107 Z2414 107),Z3436⟩,⟨Z963,Z1629,(R u115 Z2678 115),Z3756⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3941,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,(R u6 Z1925 6),Z2859⟩,⟨⟨(R Z579 u108 108),Z4024,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u91 Z1405 91),Z2276,Z3296⟩,⟨⟨Z784,(R Z4140 u114 114),Z784,Z784⟩,Z1522,(R Z2459 u64 64),Z3517⟩,⟨Z1013,(R u65 Z1685 65),(R (R Z2722 u49 49) u61 61),Z3806⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3963,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u7 Z1974 7),Z2907⟩,⟨⟨(R Z630 u69 69),Z4045,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1427,Z2331,Z3313⟩,⟨⟨Z840,Z4163,Z840,Z840⟩,(R Z1555 u27 27),(R u121 Z2532 121),Z3602⟩,⟨(R Z1056 u69 69),(R u107 Z1777 107),Z2760,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1069 6),(R u115 (R u107 Z1789 107) 115),Z2767⟩,⟨⟨Z368,Z3970,Z368,Z368⟩,(R u121 Z1260 121),(R u71 Z1991 71),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z648 6),Z4051,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1451 u25 25) u61 61),Z2343,Z3318⟩,⟨Z856,Z1564,(R (R Z2565 u49 49) u58 58),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R Z1850 u108 108),(R Z2805 u114 114)⟩,⟨⟨(R u106 Z454 106),Z3988,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1321 u122 122),Z2034,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4087,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,Z2379,Z3380⟩,⟨(R u91 Z926 91),(R Z1609 u64 64),Z2647,Z3660⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3929,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R Z1901 u69 69),(R u115 Z2839 115)⟩,⟨⟨Z550,Z4010,Z550,Z550⟩,Z1388,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3257⟩,⟨⟨Z745,Z4109,Z745,Z745⟩,Z1508,(R u107 Z2420 107),Z3469⟩,⟨Z976,Z1638,(R u115 Z2683 115),Z3763⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3946,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1194,(R u70 Z1944 70),(R Z2881 u64 64)⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,(R u91 Z1410 91),(R (R Z2299 u41 41) u61 61),Z3301⟩,⟨⟨Z792,Z4146,Z792,Z792⟩,Z1529,Z2469,Z3550⟩,⟨Z1032,Z1705,(R Z2747 u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),Z1816,Z2776⟩,⟨⟨(R u65 Z399 65),Z3974,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2000 71),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R u106 Z2360 106),Z3328⟩,⟨Z868,Z1569,(R u115 Z2624 115),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),Z1866,Z2810⟩,⟨⟨(R u106 Z466 106),Z3992,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u91 Z1356 91),Z2051,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4093,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2390,Z3388⟩,⟨(R u115 (R u91 Z933 91) 115),(R Z1613 u64 64),Z2661,Z3696⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3933,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u6 Z1909 6),(R u115 Z2844 115)⟩,⟨⟨Z556,Z4014,Z556,Z556⟩,Z1392,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R Z3262 u123 123)⟩,⟨⟨Z752,Z4132,Z752,Z752⟩,Z1513,(R u107 Z2425 107),Z3501⟩,⟨Z995,(R u1 Z1647 1),Z2693,Z3778⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3952,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R u70 Z1950 70),(R Z2885 u64 64)⟩,⟨⟨Z612,Z4035,Z612,Z612⟩,Z1414,Z2306,Z3305⟩,⟨⟨(R u65 Z824 65),(R Z4151 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,(R Z2484 u108 108),Z3568⟩,⟨Z1041,(R u106 Z1724 106),(R Z2752 u125 125),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3882,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),Z1825,Z2787⟩,⟨⟨(R Z417 u105 105),Z3978,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1295 u58 58),Z2011,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4062,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2365,Z3337⟩,⟨(R Z894 u114 114),(R u91 Z1573 91),(R u115 Z2632 115),Z3641⟩⟩,⟨⟨⟨Z161,Z3914,Z161,Z161⟩,(R u7 Z1130 7),Z1881,Z2821⟩,⟨⟨(R u91 Z503 91),Z4000,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 Z1370 91) u123 123),Z2061,(R u59 Z3228 59)⟩,⟨⟨(R u71 Z723 71),Z4098,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R u107 Z2409 107),Z3427⟩,⟨(R u115 (R u91 Z942 91) 115),Z1623,Z2665,Z3739⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3937,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1174,(R u6 Z1920 6),(R u115 Z2849 115)⟩,⟨⟨(R Z576 u108 108),Z4019,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u91 Z1402 91),Z2241,Z3293⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,Z1518,Z2436,Z3512⟩,⟨Z1001,(R u65 Z1676 65),Z2704,Z3801⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3956,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1213,(R u7 Z1962 7),Z2896⟩,⟨⟨Z625,(R Z4041 u114 114),Z625,Z625⟩,Z1419,(R (R Z2327 u105 105) u125 125),Z3309⟩,⟨⟨(R u65 Z834 65),Z4160,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1543,(R u121 (R u115 Z2528 115) 121),Z3593⟩,⟨(R Z1051 u69 69),Z1747,Z2757,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3896,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),Z1837,(R Z2800 u114 114)⟩,⟨⟨(R Z443 u42 42),Z3982,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1317 u122 122),Z2023,Z3158⟩,⟨⟨(R u70 Z677 70),Z4082,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),Z2369,Z3373⟩,⟨Z898,(R u91 Z1579 91),(R (R u115 Z2642 115) u123 123),Z3653⟩⟩,⟨⟨⟨Z190,Z3923,Z190,Z190⟩,(R u71 Z1146 71),Z1890,Z2835⟩,⟨⟨(R u107 Z513 107),Z4006,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u91 Z1374 91) u123 123),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4104,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R u107 Z2415 107),Z3437⟩,⟨Z972,Z1634,(R u115 Z2679 115),Z3759⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3942,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1184,(R u70 Z1935 70),Z2863⟩,⟨⟨Z580,(R Z4025 u114 114),Z580,Z580⟩,(R u91 Z1406 91),Z2278,Z3297⟩,⟨⟨Z786,Z4142,Z786,Z786⟩,Z1523,(R Z2460 u64 64),Z3519⟩,⟨Z1019,(R Z1687 u105 105),(R (R Z2725 u49 49) u61 61),Z3817⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3964,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u7 Z1976 7),Z2908⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1428,Z2332,Z3314⟩,⟨⟨Z845,Z4164,Z845,Z845⟩,(R Z1560 u27 27),Z2557,Z3606⟩,⟨Z1057,(R u115 Z1778 115),Z2762,Z3864⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
