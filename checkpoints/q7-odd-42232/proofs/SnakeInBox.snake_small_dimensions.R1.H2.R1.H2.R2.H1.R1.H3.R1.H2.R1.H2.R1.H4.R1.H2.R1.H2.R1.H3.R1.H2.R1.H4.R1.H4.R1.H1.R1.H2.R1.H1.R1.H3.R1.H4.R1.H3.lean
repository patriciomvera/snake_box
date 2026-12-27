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
private def s2475463 : Store4 := (node (node (node (node (node (lf 286739) (lf 12550840499) (lf 68725987057693) (lf 3490125)) (node (lf 1204243) (lf 11584834534455803985946) (lf 16108036264) (lf 12483338298)) (node (lf 10805829783) (lf 140200551833775) (lf 17114718383) (lf 139649252048936)) (node (lf 58827831877675) (lf 6241787981) (lf 3482023) (lf 58827831877675))) (node (node (lf 565253) (lf 103916265447573) (lf 14967070879) (lf 3391845)) (node (lf 12147925139) (lf 68723839311931) (lf 1062978719843958954) (lf 11275395112)) (node (lf 88521290514576) (lf 9445602264933595480224) (lf 9445818463007429755056) (lf 12483231802)) (node (lf 1417261) (lf 6376005711) (lf 3227925) (lf 1417261))) (node (node (lf 630813) (lf 828762948696850582) (lf 57731139018789) (lf 3252619)) (node (lf 50031738724379) (lf 139100906021045) (lf 132507057873101) (lf 17046683655)) (node (lf 55528894341157) (lf 13758931139) (lf 140754468831420) (lf 138554169589866)) (node (lf 4228259887) (lf 53331750412361) (lf 3522857) (lf 4228259887))) (node (node (lf 1302663) (lf 66524279119897) (lf 130857454813350) (lf 3359103)) (node (lf 4093878293) (lf 69823350956063) (lf 13503584176538449985582) (lf 1187960)) (node (lf 11745419427) (lf 58829979623499) (lf 141304359002305) (lf 11745419427)) (node (lf 35737416605737) (lf 52233044189211) (lf 3408193) (lf 35737416605737)))) (node (node (node (lf 1597573) (lf 12282388643) (lf 14832853149) (lf 3490139)) (node (lf 10134659219) (lf 105016045559963) (lf 59930564976683) (lf 1089632)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 13577312605488510992464) (lf 139650057355316)) (node (lf 10994736874783114616866) (lf 7315628109) (lf 3227913) (lf 10994736874783114616866))) (node (node (lf 1613957) (lf 846777897163571348) (lf 17114587295) (lf 3539301)) (node (lf 30238247673875) (lf 68723570860061) (lf 68727060930667) (lf 12483354682)) (node (lf 15235063971) (lf 4765294659) (lf 991287) (lf 983112)) (node (lf 4094009381) (lf 7449862223) (lf 3227927) (lf 4094009381))) (node (node (lf 1679505) (lf 35737953558581) (lf 1603338648727093284) (lf 3473785)) (node (lf 102815008792731) (lf 139101174472877) (lf 139104396091597) (lf 12080783412)) (node (lf 774711505958748292) (lf 1468216364241534982) (lf 8523735103) (lf 139654083887216)) (node (lf 4228243495) (lf 62128917192777) (lf 3211569) (lf 4228243495))) (node (node (lf 1695903) (lf 66524279021593) (lf 1908841) (lf 3506559)) (node (lf 10537361557) (lf 106115691405471) (lf 132507192090799) (lf 11274616856)) (node (lf 1384489) (lf 129206509478091) (lf 141304291885248) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 12765570287955624935450) (lf 3522881) (lf 91882494582086001678942224)))) (node (node (node (lf 1335443) (lf 6863008549520194945170) (lf 1826911) (lf 3342687)) (node (lf 12013756563) (lf 855787295844221082) (lf 1630362445917274154) (lf 983045)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 141303419363561) (lf 119858981978166)) (node (lf 129205167038635) (lf 14832738507) (lf 3260685) (lf 129205167038635))) (node (node (lf 581639) (lf 105015777091751) (lf 12986944728738600452128) (lf 3211631)) (node (lf 12282224791) (lf 68723570810925) (lf 59930565189709) (lf 14630838362)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 68726792364093) (lf 17046683744)) (node (lf 15906218155) (lf 16040730831) (lf 3244315) (lf 15906218155))) (node (node (lf 1417373) (lf 35737953558553) (lf 15638225095) (lf 3219847)) (node (lf 120407194820755) (lf 7084401006900703232156) (lf 1080994218401956012) (lf 12886089792)) (node (lf 88858040197222780681601030) (lf 57729796874311) (lf 141304358887615) (lf 88858040197222780681601030)) (node (lf 12819226795) (lf 14765555860) (lf 3473717) (lf 12819226795))) (node (node (lf 139273) (lf 106115288703145) (lf 66527500738633) (lf 1187845)) (node (lf 14832607389) (lf 140200686117047) (lf 140203907735759) (lf 983064)) (node (lf 89464347826477860678565896) (lf 120410416439491) (lf 3187075) (lf 89464347826477860678565896)) (node (lf 132504104607919) (lf 122060556427418) (lf 3227973) (lf 132504104607919)))) (node (node (node (lf 1089541) (lf 1387139475112755220) (lf 69825498701903) (lf 3490145)) (node (lf 29139004465171) (lf 1548349) (lf 129207851638955) (lf 17046741118)) (node (lf 35736342732825) (lf 141300197744825) (lf 9445818464107210014896) (lf 131953610063926)) (node (lf 837765199746654370) (lf 15906480325) (lf 3244303) (lf 837765199746654370))) (node (node (lf 1630343) (lf 100617327796375) (lf 1859779) (lf 3441009)) (node (lf 10330428900450345598984) (lf 106115557187741) (lf 62129722662957) (lf 16107233392)) (node (lf 55528894275619) (lf 55530236715075) (lf 141304224653533) (lf 16912449636)) (node (lf 15906349229) (lf 14966972615) (lf 3309863) (lf 15906349229))) (node (node (lf 9961593105864873607174) (lf 35737953542169) (lf 15637995687) (lf 3441021)) (node (lf 981871590655615122) (lf 35738356244527) (lf 62129856929871) (lf 1187940)) (node (lf 11342766243) (lf 12101532526851584983048) (lf 140754603065534) (lf 11342766243)) (node (lf 8781505959783715651750) (lf 14966907031) (lf 3506491) (lf 8781505959783715651750))) (node (node (lf 1187977) (lf 1531963) (lf 66528037642281) (lf 11275378728)) (node (lf 4228112407) (lf 105015911309471) (lf 16040943791) (lf 105564391079976)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 3252619) (lf 8560118005452542083208)) (node (lf 7084346957107568115856) (lf 53332555817037) (lf 3457353) (lf 7084346957107568115856))))) (node (node (node (node (lf 9518817198302440767492) (lf 12148170915) (lf 12839492372788972978204) (lf 3359067)) (node (lf 1543675923) (lf 1414163272302936090) (lf 1925227) (lf 12885991488)) (node (lf 12819112095) (lf 140200551833759) (lf 9372026984762365821102) (lf 100067638165556)) (node (lf 58827831894059) (lf 7315529805) (lf 3514795) (lf 58827831894059))) (node (node (lf 1122437) (lf 101716973625493) (lf 140202699612367) (lf 3424613)) (node (lf 12147990677) (lf 33539064504349) (lf 1071985919098699946) (lf 12080701492)) (node (lf 1335331) (lf 9445602264933327044768) (lf 1859763) (lf 139650460008506)) (node (lf 7315234859) (lf 7449731147) (lf 3277077) (lf 7315234859))) (node (node (lf 9887797121271134814212) (lf 855785096552431766) (lf 59930162274341) (lf 3408249)) (node (lf 50031738740763) (lf 139100906021037) (lf 132507057873069) (lf 17046757502)) (node (lf 99517145063587) (lf 112163408068740) (lf 140754468700348) (lf 139653681234026)) (node (lf 7449485359) (lf 62128917192783) (lf 3195179) (lf 7449485359))) (node (node (lf 1433735) (lf 35737953443865) (lf 127558517047462) (lf 3383707)) (node (lf 6241361941) (lf 96114251522628260181950494) (lf 16175194347) (lf 16912621692)) (node (lf 12282290339) (lf 58829979639883) (lf 141304358904001) (lf 12282290339)) (node (lf 62126769446957) (lf 51133398212635) (lf 3440961) (lf 62126769446957)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 16980353229) (lf 3539291)) (node (lf 10403094675) (lf 103916399648939) (lf 61030076604459) (lf 1089636)) (node (lf 14966579355) (lf 1581121) (lf 13577312605488510992432) (lf 102266795671606)) (node (lf 102816082665643) (lf 100344827939109294114947140) (lf 3178765) (lf 102816082665643))) (node (node (lf 73735) (lf 828761849185206420) (lf 1144036915530023070) (lf 3359083)) (node (lf 10256632915856606773254) (lf 35738221977645) (lf 62129722712141) (lf 12886007872)) (node (lf 11476983971) (lf 1450199766641705027) (lf 1040439) (lf 17046683720)) (node (lf 11879686315) (lf 14027448523) (lf 3408153) (lf 11879686315))) (node (node (lf 1286277) (lf 31339772813337) (lf 1603340847750348836) (lf 3506553)) (node (lf 102814874558611) (lf 139101174472861) (lf 139104396091565) (lf 12214255633)) (node (lf 810740302977712260) (lf 13893165251) (lf 8523604031) (lf 16912449656)) (node (lf 11879702699) (lf 114912791199888) (lf 3309873) (lf 11879702699))) (node (node (lf 1695919) (lf 106115288719541) (lf 66528037642341) (lf 3539327)) (node (lf 12684861595) (lf 140200686117051) (lf 17114734831) (lf 12080021528)) (node (lf 26940786647049) (lf 120410282221763) (lf 141304291786944) (lf 26940786647049)) (node (lf 91882494649641645491191824) (lf 1558296054712582170) (lf 3547567) (lf 91882494649641645491191824)))) (node (node (node (lf 1597587) (lf 1482805) (lf 53332690034767) (lf 3408225)) (node (lf 801725406134829203) (lf 855787295844155546) (lf 1630363545428901930) (lf 1089656)) (node (lf 8191210140627843104918) (lf 11806208974138999439392) (lf 132507192074417) (lf 12214599734)) (node (lf 129204361715875) (lf 15906480331) (lf 3293453) (lf 129204361715875))) (node (node (lf 1122439) (lf 105015777091735) (lf 1585320401457250336) (lf 3285391)) (node (lf 819742003734659206) (lf 68723570810909) (lf 59930565189677) (lf 1106016)) (node (lf 1351717) (lf 13624729795) (lf 208915598770268) (lf 15704342628)) (node (lf 12685025453) (lf 13893198023) (lf 3162407) (lf 12685025453))) (node (node (lf 1679517) (lf 66524816023607) (lf 15638225063) (lf 3375485)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 1135037413930401964) (lf 1187912)) (node (lf 10846928735012546469894) (lf 44535120437257) (lf 141304358756543) (lf 10846928735012546469894)) (node (lf 12819226791) (lf 1827015) (lf 3359035) (lf 12819226791))) (node (node (lf 270353) (lf 105565532897460) (lf 66527500738601) (lf 1089553)) (node (lf 1302559) (lf 140200686117039) (lf 140203907735727) (lf 17046683672)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 3195139) (lf 6789194545579406164104)) (node (lf 106114751766697) (lf 120960977551514) (lf 3211591) (lf 106114751766697)))) (node (node (node (lf 73733) (lf 1387141674136010772) (lf 12913288357382577569822) (lf 3514795)) (node (lf 29139004497941) (lf 35738222026805) (lf 1071986469458690250) (lf 1187847)) (node (lf 53328528777241) (lf 141300197744817) (lf 8892402629997261095088) (lf 12214796342)) (node (lf 1053937981860438178) (lf 15906611405) (lf 3293455) (lf 1053937981860438178))) (node (node (lf 40134926082057) (lf 105015642742935) (lf 1859747) (lf 3457393)) (node (lf 10330428900450345582600) (lf 139101174472891) (lf 68726792429645) (lf 983047)) (node (lf 29140078370853) (lf 55530505150531) (lf 141304224522429) (lf 17046683748)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 3408169) (lf 8707709976289488486564))) (node (node (lf 1302673) (lf 66524816023605) (lf 15235342503) (lf 3473789)) (node (lf 981886983952629915) (lf 69823350956091) (lf 62129856929839) (lf 15704662122)) (node (lf 100617059377319) (lf 12101532530700077023240) (lf 140754602934462) (lf 100617059377319)) (node (lf 1450033) (lf 14899789974) (lf 3522875) (lf 1450033))) (node (node (lf 1319057) (lf 33539064422427) (lf 62129453998121) (lf 12080685108)) (node (lf 6375596055) (lf 140200551866551) (lf 140203773485263) (lf 11275108392)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 3350935) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 68725987057755) (lf 3162443) (lf 8855234388183685070992))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 14832853197) (lf 3391835)) (node (lf 1812111379) (lf 1414164371814563866) (lf 61030211084363) (lf 1089608)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 1974385) (lf 105565196386356)) (node (lf 58827831861283) (lf 6241755205) (lf 3547567) (lf 58827831861283))) (node (node (lf 1220741) (lf 103915996881045) (lf 140202699612319) (lf 3457381)) (node (lf 810733704834072708) (lf 68723570860085) (lf 1941613) (lf 12214255623)) (node (lf 2617548835) (lf 9445602263833815416992) (lf 1851570) (lf 12885884992)) (node (lf 3288703013) (lf 6375989319) (lf 3162391) (lf 3288703013))) (node (node (lf 1286289) (lf 855784546461073558) (lf 1603340847951945796) (lf 3424633)) (node (lf 50031738707987) (lf 139100906021021) (lf 139104127639757) (lf 1187864)) (node (lf 99517413499043) (lf 1630279) (lf 139104060407996) (lf 16107110512)) (node (lf 4228243499) (lf 62127843418185) (lf 3309867) (lf 4228243499))) (node (node (lf 1695879) (lf 66524816023593) (lf 130857454583974) (lf 3408255)) (node (lf 6241624093) (lf 106115691405495) (lf 140203907735787) (lf 17046683665)) (node (lf 12282355879) (lf 58829979607107) (lf 141304224686273) (lf 12282355879)) (node (lf 62126769446953) (lf 1558297154291458122) (lf 3473729) (lf 62126769446953)))) (node (node (node (lf 1335431) (lf 12550824099) (lf 16980353181) (lf 3277149)) (node (lf 10403111059) (lf 103916399648923) (lf 1630363545496281162) (lf 15704563818)) (node (lf 12819095703) (lf 11806208975238779568176) (lf 13577312605488242360368) (lf 105565330604086)) (node (lf 129204361732267) (lf 14027432139) (lf 3195149) (lf 129204361732267))) (node (node (lf 188423) (lf 846776247694688404) (lf 1585320401457348688) (lf 3391851)) (node (lf 10671546515) (lf 35738221977629) (lf 62129722712109) (lf 589831)) (node (lf 12013854883) (lf 13356277955) (lf 206716307046456) (lf 14630715482)) (node (lf 11611234469) (lf 14027448519) (lf 3424537) (lf 11611234469))) (node (node (lf 1417349) (lf 66524279136309) (lf 13134568226422339960868) (lf 3539321)) (node (lf 120409073885339) (lf 139100905971885) (lf 1135039063399416012) (lf 12215001142)) (node (lf 810742502000967812) (lf 1630403) (lf 1720444884026638398) (lf 17046683768)) (node (lf 12819243183) (lf 1810581) (lf 3391797) (lf 12819243183))) (node (node (lf 927837191354318982) (lf 101717107974313) (lf 62129454227529) (lf 1089543)) (node (lf 14832345243) (lf 106115691372719) (lf 16175194319) (lf 12214255640)) (node (lf 89464347826477860678582308) (lf 129206375243971) (lf 141304157569216) (lf 89464347826477860678582308)) (node (lf 106114751783081) (lf 1558297154224209946) (lf 3424579) (lf 106114751783081)))) (node (node (node (lf 1597603) (lf 1387141674337476644) (lf 69825498701915) (lf 3440993)) (node (lf 1220629) (lf 846779546229620890) (lf 131407546245323) (lf 16912523388)) (node (lf 53328528793625) (lf 141300197744829) (lf 141303419347177) (lf 12214632502)) (node (lf 129205167055019) (lf 15906513101) (lf 3162383) (lf 129205167055019))) (node (node (lf 1237127) (lf 105015642841255) (lf 1585320401323032608) (lf 3342703)) (node (lf 10330428900450345598996) (lf 106115557187765) (lf 68727060930661) (lf 1106020)) (node (lf 29139809902627) (lf 1017924579749298371) (lf 208915598770236) (lf 16107044964)) (node (lf 12684992677) (lf 14966972619) (lf 3211559) (lf 12684992677))) (node (node (lf 1679533) (lf 66524279136281) (lf 16040927431) (lf 3391869)) (node (lf 120409073868947) (lf 1564735) (lf 1957999) (lf 14630920282)) (node (lf 10846928735012479320070) (lf 57729796874249) (lf 140203773386943) (lf 10846928735012479320070)) (node (lf 16040452263) (lf 1826967) (lf 3391803) (lf 16040452263))) (node (node (lf 401425) (lf 105565532897448) (lf 57731139051561) (lf 1187973)) (node (lf 2080595991) (lf 140200686117023) (lf 17114718443) (lf 98967321215016)) (node (lf 8560118009301034123428) (lf 129207314800843) (lf 3219847) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 122060489179290) (lf 3227975) (lf 132503030833321)))) (node (node (node (lf 172037) (lf 11363464596172608667668) (lf 14967070927) (lf 3539297)) (node (lf 10182728842672787832836) (lf 35738222026797) (lf 1071986469458690218) (lf 1187975)) (node (lf 53330676293661) (lf 141300197728441) (lf 9445818464107209818288) (lf 138550679928886)) (node (lf 1053944579064430763) (lf 1695823) (lf 3326223) (lf 1053944579064430763))) (node (node (lf 79790579942186610048679940) (lf 855785096552530086) (lf 15772442819) (lf 3482023)) (node (lf 1269787) (lf 103916399665325) (lf 68726792429613) (lf 1106040)) (node (lf 55528357437477) (lf 55530505183301) (lf 139104127525053) (lf 131957099724906)) (node (lf 1433647) (lf 16040845519) (lf 3457321) (lf 1433647))) (node (node (lf 1433745) (lf 31339638497305) (lf 16040648871) (lf 3506557)) (node (lf 1946378261) (lf 69823350956087) (lf 69826438324303) (lf 16107315312)) (node (lf 11745435815) (lf 12101532530700077006856) (lf 140203706269886) (lf 11745435815)) (node (lf 35737416622121) (lf 1794139) (lf 3244351) (lf 35737416622121))) (node (node (lf 1450129) (lf 1414164371881812010) (lf 66527500509225) (lf 12214255621)) (node (lf 6375858207) (lf 140200551866543) (lf 140203773485231) (lf 131952670539816)) (node (lf 8560118009301034107016) (lf 1679437) (lf 3416479) (lf 8560118009301034107016)) (node (lf 8855301943827497320592) (lf 53332555816989) (lf 3391821) (lf 8855301943827497320592))))) (node (node (node (node (lf 1335429) (lf 12550856883) (lf 16980353243) (lf 3440987)) (node (lf 1812127763) (lf 105016045559979) (lf 61030211084331) (lf 14630821978)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 62129722499121) (lf 12080578612)) (node (lf 10994520702001000833058) (lf 7315497029) (lf 3383707) (lf 10994520702001000833058))) (node (node (lf 1351813) (lf 846777897163571364) (lf 17114587343) (lf 3506533)) (node (lf 1237015) (lf 68723570860077) (lf 62129722712165) (lf 12214919222)) (node (lf 11476967587) (lf 1597507) (lf 1040505) (lf 139650862661696)) (node (lf 4094042157) (lf 7449731143) (lf 3211543) (lf 4094042157))) (node (node (lf 1417361) (lf 1515577) (lf 1603340847951945764) (lf 3449251)) (node (lf 10404224882845128286226) (lf 139101174472885) (lf 139104127639725) (lf 11275477032)) (node (lf 99517413531813) (lf 43435608825923) (lf 2089087) (lf 138554572243056)) (node (lf 7449468971) (lf 62128917192781) (lf 3178801) (lf 7449468971))) (node (node (lf 1433759) (lf 66524816023577) (lf 130857051930790) (lf 3441023)) (node (lf 10805813403) (lf 106115691405487) (lf 132507192090831) (lf 17046839422)) (node (lf 6715398561535624495238) (lf 12175328513094859710530) (lf 141304291885296) (lf 6715398561535624495238)) (node (lf 91880723694654925561987088) (lf 1558297154291458074) (lf 3506497) (lf 91880723694654925561987088)))) (node (node (node (lf 1597575) (lf 12550824083) (lf 1135028616763637916) (lf 3318163)) (node (lf 12013723795) (lf 855787295844221098) (lf 1630363545496281130) (lf 16107217008)) (node (lf 14966579351) (lf 11806208975238779568160) (lf 13577312604388730732592) (lf 12214403126)) (node (lf 129204227498147) (lf 13758980293) (lf 3244301) (lf 129204227498147))) (node (node (lf 319495) (lf 1499191) (lf 1585320401457348640) (lf 3457387)) (node (lf 12282159251) (lf 68723839311925) (lf 68726792478821) (lf 1105992)) (node (lf 12013887651) (lf 13624713411) (lf 2072701) (lf 983136)) (node (lf 12684992683) (lf 14966989007) (lf 3490073) (lf 12684992683))) (node (node (lf 1679493) (lf 35737953558569) (lf 16040927459) (lf 3187075)) (node (lf 102815008776339) (lf 139100905971869) (lf 1135039063399415980) (lf 12483436602)) (node (lf 1368103) (lf 1695943) (lf 141304358887647) (lf 139654889193596)) (node (lf 11745452199) (lf 1613973) (lf 3424565) (lf 11745452199))) (node (node (lf 1187857) (lf 106115288719529) (lf 62129454227497) (lf 1106053)) (node (lf 12684861589) (lf 106115691372703) (lf 16175194287) (lf 12885426200)) (node (lf 89464347826474012186542088) (lf 129207314784459) (lf 3162371) (lf 89464347826474012186542088)) (node (lf 132503030849705) (lf 122060556427466) (lf 3490115) (lf 132503030849705)))) (node (node (node (lf 873787397950718084) (lf 1387141674337476628) (lf 53332690034719) (lf 3473761)) (node (lf 29138736029715) (lf 855786745484361882) (lf 130307900334251) (lf 17046683653)) (node (lf 53330676293663) (lf 106115691389105) (lf 9445818464107210014928) (lf 128655075131446)) (node (lf 129205167022243) (lf 14832738501) (lf 3211535) (lf 129205167022243))) (node (node (lf 1368199) (lf 105015642841239) (lf 1925347) (lf 3408241)) (node (lf 10330428896601853558792) (lf 106115557187757) (lf 62129722662989) (lf 15704580202)) (node (lf 55528088969251) (lf 1613893) (lf 208915598639164) (lf 983140)) (node (lf 15906218149) (lf 16040714443) (lf 3227943) (lf 15906218149))) (node (node (lf 918828892453732484) (lf 35737953542185) (lf 16040927399) (lf 3416479)) (node (lf 837756402579759250) (lf 35738356244535) (lf 69826572574827) (lf 1187936)) (node (lf 100616656707747) (lf 12101532530700077023300) (lf 140754603065566) (lf 100616656707747)) (node (lf 16040583343) (lf 1630359) (lf 3440955) (lf 16040583343))) (node (node (lf 663569) (lf 105565532881064) (lf 66528037642313) (lf 1089560)) (node (lf 6375596059) (lf 105015911309487) (lf 16040943823) (lf 100066832859176)) (node (lf 8560081976655523119240) (lf 129207314768067) (lf 3227907) (lf 8560081976655523119240)) (node (lf 132504104607913) (lf 1810525) (lf 3424585) (lf 132504104607913)))) (node (node (node (lf 303109) (lf 103915996995733) (lf 17114587355) (lf 3375461)) (node (lf 10182836931262867980292) (lf 35738222026781) (lf 1071986469458493610) (lf 1105944)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 9445818464106941382832) (lf 139650191573046)) (node (lf 1053944579064422562) (lf 5436465227) (lf 3178773) (lf 1053944579064422562))) (node (node (lf 79174032212100) (lf 855785096552530070) (lf 15772442787) (lf 3506545)) (node (lf 50029859676187) (lf 103916399665309) (lf 139104396091627) (lf 16912539772)) (node (lf 55528894308389) (lf 11953940561512599404548) (lf 140754468831452) (lf 15704457322)) (node (lf 3288719399) (lf 1712209) (lf 3506473) (lf 3288719399))) (node (node (lf 1695889) (lf 66524279119913) (lf 130857454813382) (lf 3539325)) (node (lf 4093878299) (lf 69823350956079) (lf 69826438324271) (lf 983057)) (node (lf 12282306727) (lf 1663051) (lf 141304359002353) (lf 12282306727)) (node (lf 62126769446959) (lf 52233044189259) (lf 3375425) (lf 62126769446959))) (node (node (lf 1712273) (lf 1414164371881811994) (lf 16175145129) (lf 12214902838)) (node (lf 10805829787) (lf 140200551866527) (lf 17114718415) (lf 11275272232)) (node (lf 1400875) (lf 5436448837) (lf 3449251) (lf 1400875)) (node (lf 12282405043) (lf 68725987057741) (lf 3457357) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4612682530e09 0x118a3a9c25b0e19 0x15fc32c475582be 0x1623acc5330eaf) (w 0x19442cb475b8b2e 0x1d7600180590ae6 0x14d23afc3710669 0x1d8e25a8761855e)) (q (w 0xfba3aac5230ea9 0x1d9e1ba87658846 0x131e26384c500ad 0x10c2b7864f0b15) (w 0x15bc00147698006 0x15d62ba858c8ed7 0x165e2cb858d8086 0x15a3b6c1330261))) (q (q (w 0x127425181b90726 0x1dc616284c68edf 0x18923b9c4370a49 0x3541f847758b02) (w 0xbfc214855c8eef 0x1dee32b86428ef3 0x1df6278855f0aad 0x14fa146c28d07e1)) (q (w 0x75c036477f8726 0x18ae331862a8f03 0x128a3c1c4af0919 0x129c247478589c6) (w 0xeee1dd87808f0f 0x8523bfc3910efd 0xb1c1924781854a 0x1dee3bd85cc864b)))) (q (q (q (w 0x17d23c4c4eb0a3d 0x14b22fac5990c82 0x161c2e9478b8c92 0x16de32085b68b0f) (w 0x174e1058209002d 0xf6a3c6c3fb0a6d 0x198c330478f883e 0x1e463ba85d08cc3)) (q (w 0x1e4e0ff826d0481 0xf6a3cac2c900ad 0xbc412147978842 0x9ac11f479984de) (w 0x195c32a479b83fe 0x14fa3cfc6430f3b 0x13ac2ac47a18816 0x1e9613782428f47))) (q (q (w 0x14da2dec5810b79 0x13fc2ab47a78542 0x1eae16082908f53 0x178a3d6c2010521) (w 0x19123d7c6450c8e 0x186c2d747b18afe 0x15a3dac64b0f67 0x195c31047b78996)) (q (w 0x173632b85cc8f73 0x15fc30a47bb8bc2 0x1efe0e9806c8f7b 0x1ea23e0c15f0f25) (w 0xbec14847c3884e 0x57c23047c5840e 0x1f263ab85ce8f8f 0x1eda3e5c2f10f35))))) (q (q (q (q (w 0x1f2429b47b78992 0x17062c285c08f9b 0x1dca3e7c64d02de 0x15ec2ce47d183fe) (w 0x7dc18f457b80b2 0x13ac2ab427184e2 0x1f4e0af82408b3b 0x117a3eac43708bd)) (q (w 0x18f42fc47d789da 0x1f6616382288bf3 0x1f5a3edc2f10ab5 0x1dfc1bc47d7869e) (w 0x1f7e137823c8fbb 0x1f86277816108c1 0x5ea165c2cb0f29 0x1f8e137879582be))) (q (q (w 0x1eda047c08f0165 0x1f962a18541081a 0x1f9416584c90f41 0x193c2fd47a18aca) (w 0x1f9e16d854c8bf7 0x1da23c8c791088d 0x304062836506c2 0x6040c283e707ca)) (q (w 0x11143ac86228fd3 0x1fae15785368eb3 0x1b343f6c2f10645 0x1fc625785328fdf) (w 0xa3a3b5c5710ed5 0x149c37347f385aa 0x1fde0af87de8feb 0x1fe60bd815f0d99)))) (q (q (q (w 0xbc43fdc5290d99 0x10a3ffc5590ffb 0x157c3c448018b16 0x8523c4c07f00fa) (w 0x85a401c25b0536 0x1fbc36848058136 0x1f403d825b049a 0x6a40d283128fdf)) (q (w 0x1e24269851a900f 0x1f4024804709d6 0x57c3fd44d380fe 0x1e423f880982ee) (w 0x162405c13300fa 0x203608e85978b2e 0x16d42b9c6510ae5 0x3ec3ae480f8006))) (q (q (w 0x25405280b50102 0x77c26c83f707a2 0x143c28484350866 0x19d436b83c9023e) (w 0x1a6c338806f008a 0x26c05a48118d8a 0x16bc40841198232 0x15fc2c186150c72)) (q (w 0xce4322864b0272 0x1b4c29686d10d92 0x5cc123826f04da 0x1b7429486cd02be) (w 0xcdc22084431016 0x4cc36d807d00f2 0x111425386dc8887 0x1112405c46908fe)))))) (q (q (q (q (q (w 0x2022408c4a708d6 0x1f403c84431016 0x1b8431081330db6 0x202620085328887) (w 0x1b8c405c4af0a69 0x134e26986dc9027 0x16bc189816b0175 0x192c2bf85830bc6)) (q (w 0x9a408f852d0c8a 0x5ae14c82c70da2 0x205611381ff0ff5 0x15fc16b85e3061d) (w 0x14b40ff86450d9a 0x1b3c04a811f0456 0xb1c160816b0da2 0x9a436b88150532))) (q (q (w 0x11cc09f86c90266 0x1b1422186c70dc2 0x1b34054800282d7 0x2540ff856f016e) (w 0xf4411385710b5e 0xfdc14c858b0b06 0x14cc29a80430c96 0xcf419c88090a5a)) (q (w 0x9a436986d70076 0x12bc22283370d8a 0x19c4037816b0dc6 0x188409986db0d36) (w 0x1b2409b813d0caa 0x1b1c3708473027e 0x91c29640a98886 0x38c1e08434826f)))) (q (q (q (w 0x167c2cc809f00b2 0x16942d485710af2 0xc4c07c81dd0156 0x20c1168299061e) (w 0x47c05d80b9012a 0x8bc13581ff0da2 0x1b2434d867100de 0xf4207cc03b048e)) (q (w 0x11140b5c3f7066e 0x16bc07c87fa8adf 0x15fc2c185e30c2a 0x1b5c09b86450c96) (w 0x1b1c37084730da6 0x1b1c09f81330d8a 0x1b6a054c0a90886 0xcf422240f99026))) (q (q (w 0x57c1378172826f 0x1f403c85290d9a 0x1b14134852c8887 0x4cc22186c708e6) (w 0x1e40af81728887 0x91c13286c700fa 0x134a2b8c5290d9a 0x14b4269c46908d6)) (q (w 0x15c629386e70ae2 0x190c22186d10266 0x1b84054c0a90afa 0x15e61e4850e8887) (w 0x188a2c5c3c90a11 0x16142f445998eae 0x167e335830f0b0b 0x11a4239817d0d8d))))) (q (q (q (q (w 0x1b422d2c07d00f2 0x196407c82c70ae2 0x188c2be857f0c86 0x8842d284470c42) (w 0x1b4a07cc299044a 0x1894223822188e2 0x98410e85d10b02 0x25422180f90d92)) (q (w 0x14fa07cc6e10532 0x1b9c1e685718abe 0x129c37186dd0a4e 0x1b8407c84a5095e) (w 0x157c2a040f98db6 0x16061bd83f4879b 0x1b9c2d2c5270dc1 0x1b8c36e83cd0b53))) (q (q (w 0x1b6c25284af094e 0x58c23145af81f2 0x18960b184668bd3 0x1b3436882f1063d) (w 0x14b4294824704ce 0x111c310857d0c86 0xc7e269807d00f6 0x1e412382550ff1)) (q (w 0xc7c3fa44d380fa 0x110c07c85af0dc2 0x16be14c854481f3 0x142a07cc0f90d89) (w 0x12fc28e462183ca 0x1d5e03f807d09ca 0x8723fcc11f085d 0x1ef4322421d827e)))) (q (q (q (w 0x15e42c1863e8f7b 0x94c19286d08b07 0xc9603e807b048e 0x162404c4370935) (w 0x4fc22345f58bea 0x1f4275851c9027 0x1b1240ac55f00fe 0x1b643708443063e)) (q (w 0x157c3ab84a50a7a 0x114024841f081e 0x12420f840f102a 0x99c362431f808a) (w 0x2056050822c8eaf 0xa3a2c1c5830c31 0xf242164817840e 0x1ec2b087ec9033))) (q (q (w 0x14a437047ed80fa 0x99c3f686d09037 0x15fc322852d048e 0x1b4c23b88190c2a) (w 0x1b7436b84110dc2 0xc7c362881b0d9a 0x124022841f081e 0x1e74309431f87ee)) (q (w 0xc7e18f85a88aff 0x14722d4c2550d89 0x1954299481d894a 0x12bc36c457d8afa) (w 0xa9429b481f8a66 0x8b409984469043 0x209625384469047 0x1602413c5cf042d))))))) (q (q (q (q (q (q (w 0x1b6a2c0c01301aa 0x12a4299481f903e 0x186630d86189053 0x1b72415c5610fb5) (w 0x1e2623484770f12 0x134e13484d30d8d 0x1d5c366882b0da1 0x1ef429645a98b52)) (q (w 0x1fea416c11f085e 0x14b2417c6d11056 0x16a636987890b52 0xc7c2cec55f0b39) (w 0x20ba3c4c5270dce 0x1b4c1e48435023e 0x16a432286470c2a 0xc7c1fb87890dba))) (q (q (w 0x149c37386c50dae 0x114024840f0dc2 0x1fbc19286c8881f 0x2a42234325848e) (w 0x2a636c86db094e 0x1b6c221846d1049 0x16a627584f50dba 0x18ea322c6430a59)) (q (w 0x1e7c29647898c7a 0x1fbe0ac84608f3f 0x1792417c7b10a59 0x13d42ab45e58f12) (w 0xd3405983da9063 0x1a742e948338026 0x24406b45d38cea 0x15743fe856c8123)))) (q (q (q (w 0x141418f84f51062 0x20c63fa840f080e 0x196432386230151 0x11dc41886db1052) (w 0xfdc20386e30da6 0x1d5c29640a9881e 0x13ac2ae82f10da2 0x1b62207c5290d9a)) (q (w 0xbec3fd42218442 0x158c36887a70d9e 0x19541fb855d0aae 0x88420786430cae) (w 0xc7c05486dd0dc6 0x1d5c272881e8eaf 0x103c32186570caa 0x1b7418f83f70442))) (q (q (w 0xc7c2ce86e30152 0x2a63fa80a90dba 0x1492110c6470bed 0x191c413431f83fe) (w 0x191c2d6440f8cb2 0x2a605486e08b5b 0x111a2fbc6470c45 0x188e23685330b32)) (q (w 0x18da32ac2070a49 0x143a2bec5090afa 0xbec122475783ca 0xc943f686cc8feb) (w 0x15b2192c561048e 0x1fb62ae855705d6 0x207e012802907a1 0x209e01280ef0f6d))))) (q (q (q (q (w 0x1652418c32f06f5 0x4341ed45958c9e 0x20de35e806c906b 0x148407881b305a1) (w 0xbf42ac48398a7e 0xdc3df483b89e6 0xe561ca83ca8f7f 0x20f6029805505a1)) (q (w 0x20fe206840b00ad 0x17a2420c2f90775 0x14426845e98876 0x58c122405180a6) (w 0x188623786209087 0x133a422c15f0479 0x1dba266c4cd00aa 0x133e14b828f01d6))) (q (q (w 0x1dbe29a879d0c6d 0x482423c2071089 0x1572073c0ff01ce 0x13542ae40ff883e) (w 0x21261fd85328243 0x17222f8c6410be1 0x15d60f380430aea 0xa425c3fb1051)) (q (w 0x1dbc28445738ae6 0x18ec31e86168edf 0x183c2c9463b8866 0x38c10b45938086) (w 0xd74194833e909b 0x6c40cd433f86b6 0x16562ca8058909f 0x214626084c300ad)))) (q (q (q (w 0x18b2429c10b0521 0x191c2e7462d8cae 0x18be31e862e8b9f 0x148242ac43708cd) (w 0x119a1d8c5190762 0x9641874521869e 0xe3c4184857823e 0x1ee03d80e69063)) (q (w 0x522073c0270295 0x9c0a64149804e 0x53601483428297 0x59a0fec07d03f9) (w 0xd40594167806e 0xd0e01c83ba8167 0x7e2019c033007d 0x1f40fd403f80fa))) (q (q (w 0x29601280a483f3 0x23a0fdc07f0795 0x1fc1ca408f806a 0xf600d803c872b) (w 0x5521a4c0310691 0xbc0a94155805e 0xbe017815082a7 0x79a016c02d0155)) (q (w 0x7404f40ab80ea 0x27600e809c813f 0x1e120a8c07503d1 0x1d40f541e7886e) (w 0x7ae21d87e083d3 0x210a1ddc2010f55 0xe442043cb8412 0x46612c81188f0b)))))) (q (q (q (q (q (w 0x188a3d5c00f1065 0x15dc0014623896a 0x15de2c880428007 0x162021c58f0085) (w 0x17bc19540598b36 0xcae2f6832a8b1f 0xe2a2c8c6010715 0x17fc1c5459b8bfa)) (q (w 0x186c304438b8c7a 0x163e30d858e8bdb 0x176a2c8c61b0b21 0x198c30145db8bd6) (w 0x175632b85d48bd7 0x166a2f7c6570c09 0x191c195459b8cae 0x16ce32785b28657))) (q (q (w 0x16222e1c6510b85 0x19042d045898c82 0xe32080028b43 0x1622bbc6330aed) (w 0xd400b40598c1e 0x1960328016806b 0x5a01bc037002d 0x18400b40398072)) (q (w 0x18e031801680c3 0x5a2fec69d002d 0x1aa400b45ff8d62 0x180e35080168c03) (w 0x5a302c6b5002d 0x1a8c00b46098d3e 0x186e35780168c1f 0x5a319c6b7002d)))) (q (q (q (w 0x1af400b463d8d86 0x191e35980168c83 0x5a327c6bf002d 0x1aac00b46518d4e) (w 0x5e35c80168caf 0x1b2005c00b00d9 0x3c036400d801a 0x1b6337806c801f)) (q (w 0xf6038802b0079 0x17f2019c0230065 0x19d403640718cea 0x17f634385fe80db) (w 0x180a2ffc6810c01 0x1a2c30246018cf2 0x181633b86088c07 0x186a304c67b0c1d))) (q (q (w 0x1a34319460f8d0a 0x18ce34c863c8c37 0x191a31ec6930c81 0x1a5432746418d12) (w 0x193e33f86508c8f 0x5a328c6830cad 0x6c425140178d1e 0x4fc10a46578936)) (q (w 0x6d40a4466384ae 0x284337c22b0452 0x1a1e09f87808ceb 0x1a5601c803708cd) (w 0x84401a80370485 0x1a7e3e485348d3b 0x1a8615284b50d0e 0x19d600882050ce9))))) (q (q (q (q (w 0x1a8e2fe83fb0c81 0x1492353c0af047d 0x1c10846a9840a 0x12d439946ab800a) (w 0x93c37644a98952 0x944374424f84c6 0x89a127c24f0dee 0x4a610185250252)) (q (w 0x1abe23784790e6d 0x1492358c43908bd 0x80c29246b3887a 0x8aa35bc43f0d6b) (w 0x1cd235cc027004a 0x12a6254873d095e 0xee61dc83b50669 0x127235ec8510935))) (q (q (w 0x119a35fc19710a2 0x11cc38046c382c2 0xec0b846e98e76 0x12bc38a473384d2) (w 0xf0c2cb473d8e2e 0x65c26747e1878e 0x109c214800e899f 0x1cbc1fd872c9067)) (q (w 0x210e14d86629083 0x1be637c825f0e09 0x1be4132825b0de9 0x2c00685fc84cb) (w 0xd6a36ac6d5001e 0x168402146f58792 0x1be606287688b43 0x9f21d6c3ad03f5)))) (q (q (q (w 0x175e2eb86070fd2 0x85a382c1e50619 0x117a3f4c0950536 0xed4418485989c6) (w 0x2176263854090b7 0x142242fc13f0e6d 0xd72430c4b7078e 0x2c01b48638076)) (q (w 0x63c24e4865801e 0xd3c432418f887e 0x82c319486782c6 0x4fc39d48698412) (w 0x21b6421873a90d7 0xb2437c12b0331 0xf04219402d810e 0x197430c842e810f))) (q (q (w 0x16862d0809c90e3 0x1802439c00d0c79 0x3c0058875801a 0x3c006860890ef) (w 0xc3a43cc6c90016 0x21f6150887b823e 0x21f243fc38d03f5 0x68c13e488185b6)) (q (w 0x20120d1c2a70a6a 0xa8c42642a78546 0xac37a86ac8547 0x17542f040318062) (w 0x3a404580a48d5b 0x20161af849a8deb 0x10ba426c16508cd 0x1bea441c4330702)))))))) (q (q (q (q (q (q (q (w 0x3041f346fb88d6 0x221e21f8524910b 0x12ae1e284ab0a11 0xb6c444c29b10ad) (w 0x22161fe88849117 0x20823f0c0770fc1 0x17c419f48218f92 0x38c217488d8086)) (q (w 0xe1c284488f823a 0xb642cb4891878e 0xb661e183c7022e 0x10a1e3c5850c39) (w 0xb6c43d45898b12 0x224e37a83d090f7 0xcbe197838f0299 0x2256131811f0621))) (q (q (w 0x1c1244bc3f70b5d 0x95c39247058536 0x6fc0f4489984be 0x111a0f4c17102de) (w 0x1e24284489b8bee 0x11bc09f8824913b 0x176e2ed865e88df 0x209632985eb07c9)) (q (w 0x118244fc4b50a11 0x3c01a48a189c6 0x25c10b48a3801a 0x229e08380b2914b) (w 0x109c454c4ff0ab9 0xac425e85349157 0x216621b88588563 0x1b5c006800b0c81)))) (q (q (q (w 0x22be3dc8636915b 0x213a458c13f1135 0x1eb63d6829503a2 0x213e14881af052d) (w 0x22ce16682cf00ad 0xc3a45ac141088d 0xed41f943c7878e 0x5c25a868a916f)) (q (w 0x8d611a84669173 0x22ee32781ff0cf5 0x85a45ec6590a69 0x14a433f469f8d3e) (w 0x1431e81ff117f 0x1aaa460c009000e 0x1aaa461c2ff0606 0x2316036883b0602))) (q (q (w 0x22fe2ff8207117d 0xbae17582f10d55 0x1aae27884270aad 0x23043d188c3118a) (w 0x231629386989187 0x1c002863d1186 0x46c21a48c38012 0xf6c1a7806c918f)) (q (w 0x154c1808303046e 0x14a432785270d32 0x1400480070c7a 0x1964234882e846f) (w 0x1a8c0b287eb08c2 0x22ac214841f00da 0x182412d82370aba 0x7fc27586470d06))))) (q (q (q (q (w 0x1a64327855f0ac6 0x18f429185270a52 0x230c0048007000a 0x230e1fb881e846f) (w 0x1b2464c1950939 0x94c45d48cb86ea 0x1c002863d04b6 0x8dc45c48bb8012)) (q (w 0x22e60048007000a 0x1c00285290c79 0x11ac34548cd8012 0x1411b80170c7a) (w 0x19da467c009000e 0x7fc304863d04c2 0x234600380050012 0x109c2ac850100d9))) (q (q (w 0x158441582eb0852 0x1431e85270d32 0xbae0ff8009000e 0x1446688d10c9d) (w 0x19ea415c0070012 0x22e429a82a51182 0x18f4467882b0f3e 0x22fc0048007000a)) (q (w 0x1c002863d0c8e 0x15842a0479f8012 0xa2e14581989057 0xfdc21a811f0ced) (w 0x22e6014802507a2 0x193c46788d10a59 0x1c002863d119a 0x10442ae48bf8012)))) (q (q (q (w 0x181442b882d05aa 0xbac34c86830536 0x1e7c467863d0a4e 0x81c34081ff0c12) (w 0x2400388cd0c9e 0x22fc3268585000a 0x135440f83f70d12 0x1c466864f11a2)) (q (w 0x1e7a460c0050012 0x14466864f05d6 0xb62175c009000e 0xc4c286830d023a) (w 0x5c339866d0032 0x19243c488cf046e 0x1a2445f864d0b0a 0x1a0c14d88bb1182))) (q (q (w 0x1824103868105d6 0x24466864f03fe 0x22e200cc007000a 0x5c32586190a0e) (w 0x200c0a08019046e 0x81c34082eb0d06 0x1a2445f86430b9a 0x193c0ff86090c7a)) (q (w 0x1c0028009119a 0x14241e4860e8033 0x233c11b80170032 0x22fc46086490f12) (w 0x2400380050d12 0xfbc35140198d16 0x24003800507ee 0xb6621283ee846f)))))) (q (q (q (q (q (w 0xa4012840707a1 0xcf41c083568053 0x31e04280c685d7 0x119a1c0c4dd0b29) (w 0x5e433c450782ce 0x19ce466867e8cdb 0x19fe0ca82fd052d 0xf22d3c58d0b4d)) (q (w 0x11fc230403d8b12 0x1e7e0d2830c8b13 0x8b2155c2ab042a 0x9401388b98582) (w 0x6fc18648bb8032 0x4960928214917f 0x1a2245fc1c9117d 0xb5418788c1823e))) (q (q (w 0x1782466c2990d06 0x8ec1ed48cf8f3a 0x234e17888c491a3 0xbc442248d58ce6) (w 0x19cc00c85270d32 0x19da46cc67911af 0x211430088db84d2 0x640048007000a)) (q (w 0x7f246ec673048e 0x5e40e6847f11ae 0x236c33c815f02e6 0x134011802711ba) (w 0x1ae20bcc2470ce6 0x5e434941fd8032 0xfdc20f83f082f3 0xb6c3d380d70d32)))) (q (q (q (w 0x1ae6025800504f2 0xdd420e82370fd5 0x17fc147819500da 0x202c42b861b0d72) (w 0x190c326879d0b0a 0x640048007000a 0x8de15786890d16 0x14b423988450cf1)) (q (w 0x5e434586730032 0x8dc35187ea8d73 0x134025852f05a6 0x1400486090d06) (w 0x8de321879d000e 0x1a64347855f0ab5 0x10bc21a84150792 0x17f41ea83f70d0a))) (q (q (w 0x8dc3238029103e 0x47c35c864b0c32 0x1a2405886050d06 0x14004800703fa) (w 0xbec2ff42378ce6 0x10542c286991112 0x11c4296882d0c9a 0x207c2fe83f70d0a)) (q (w 0x2400380050052 0xb540bc868b0ce6 0x11a4239866c85a7 0x215c2f187b10a5a) (w 0x8ec1698647055e 0x8c013823705aa 0x1a0c0bc868b0ce6 0x1c30281fd0c12))))) (q (q (q (q (w 0x8de3448009000a 0x14b4239815f0cf1 0xabc42b85e30f62 0x90416a82d30c8e) (w 0x1a2c3398019047e 0x240fe860902f2 0x1a2411b8007000a 0x1c31e86050d06)) (q (w 0x182211bc009000a 0x190c3dc81fd1026 0x1a2c23881790a5a 0xb4e0048007000a) (w 0x150429385610d31 0x191c30482150532 0x19b600280070012 0x19b233cc3390891))) (q (q (w 0x4fc16984a5096a 0x1400b81fd0c12 0x173411b8009000e 0x1a2c238852d0c86) (w 0xec33b42d382f2 0x10dc230814f02de 0x1a14238868509c6 0x404036466d8d16)) (q (w 0x5b40ed83b10646 0x8fc11e814f02ca 0x12bc323856511aa 0x14252866d0d1a) (w 0x19cc00c8009000e 0x1a2c09f868508e2 0x1ee411b813f088e 0x14b432485bd0c86)))) (q (q (q (w 0xb4c0bc868b08e2 0x7f433d406d8d0a 0x1a4c11b88d900da 0x8f422b855c80db) (w 0xf5446286730032 0x18f43398019047e 0x234c0048005000e 0x1431e82370ce6)) (q (w 0x1b60368009000e 0x8b20fec0b10489 0x9401382378532 0xb4e14d867b0032) (w 0x4f60f0813d02d9 0xfac2fe80d31195 0x2f40ca849b06be 0xa4414784e3086e))) (q (q (w 0x12d4257868f0c36 0xa6400c84a50a62 0x1c34586870bfe 0xb9422380050012) (w 0x1ee409f86870bfe 0x14b432185ef0b9a 0x1a2c137860108e6 0x1403686730c7a)) (q (w 0x5b60bc8009000e 0x20aa191c8130d15 0x191c19188c5094a 0x14b432187b902da) (w 0x1a2c137860108e6 0x1b433986510c7a 0x5e40048007000a 0x190c2e682150532))))))) (q (q (q (q (q (q (w 0x1804239813f0a5a 0x5e4328826f0c7a 0x1c345867300da 0x1f1a0b6c0050012) (w 0x138c21b827708fe 0x12d4257868f0c36 0x19cc0048007000a 0x11ac29643238d16)) (q (w 0x14b4238860e8763 0x1422bc7b10c7a 0x1a2c0bc8009000e 0x14c432c87608a63) (w 0xc2c109806d0646 0x76c46083128647 0x9dc0af847f02ee 0x1b40bc8023004e))) (q (q (w 0x178c18582130ce6 0x230c21a453182da 0x29c05c868506a6 0x47c42b82d5048a) (w 0x18542f181790032 0x2044344867302be 0x190c32587b90f66 0x5c31e82770762)) (q (w 0x84c03681790a62 0x24003816d0616 0x14c6345868d000a 0x7bc188819b0fe5) (w 0x9c23f817703b6 0x640268023000e 0x8e339815f02f2 0x1f14122810701b1)))) (q (q (q (w 0x13442a0856b05f6 0x57c344811f0046 0x134025804f04ee 0x84c339806d0032) (w 0x191c2f180290616 0x1400380090646 0x14c414c829b0bfe 0x14004800702da)) (q (w 0xa600c87728047 0x1a2c0bc84570046 0x8e0028009000e 0x1e7440580290c35) (w 0x1804239852d0c86 0x5e431e868b04da 0x1b433980230cf6 0x2400380050c8e))) (q (q (w 0x640128027046e 0x1562014c0230cf6 0x13ac466804b8abe 0x14b4326858504d6) (w 0x1a2c136860108e6 0x1403686730c7a 0x8b40bc8009000e 0x19ec00c8025004e)) (q (w 0x1a6434780290046 0xc3c18982db03ca 0x11cc296864d0b0a 0x18f4345826d0c02) (w 0x5e40048007000a 0xa445d868105a6 0x8c33d826b0d06 0x1562002c06d0ce6))))) (q (q (q (q (w 0x2304002400789ea 0x8c33d826b0d06 0x2322002c67300da 0x19da004c43709f2) (w 0x20843c04005800a 0x9bc17288468033 0x9613681488047 0x9e31e85270c65)) (q (w 0xa621b84f508cd 0x119c026c55507b5 0x149c32786330486 0xdc01a80390a52) (w 0x14b412380050a46 0x1b626a8466809f 0x20e20b6c3cd004d 0x7ec12d882d08d2))) (q (q (w 0xf6c31e84110c0a 0x1e8432880350072 0x182429d83f70c82 0x1c441f88b30586) (w 0x5b400280650816 0xa3407580d682db 0x15c4013417987e2 0xaec34e402782da)) (q (w 0x141638315063a 0x15ac2a7869482db 0x14fc0b680270a46 0x14030854502f2) (w 0x3bc10f80a482db 0xe4234846282f3 0x87e0028523006e 0xde211bc1af0515)))) (q (q (q (w 0x2044301428b871e 0x1ee414584a10c36 0xcdc10f804f0c86 0x19431e817907a2) (w 0x5b401380170a46 0x140318545046e 0x104440c860e82db 0x13c325861907b6)) (q (w 0xfdc320863d043e 0xe4013801702da 0x13a013c005006a 0x104431e88190f7a) (w 0x1401a803907b6 0x1b6036850882db 0x19041fb846d02d9 0x14e429e87e5002e))) (q (q (w 0x1401380710c06 0xe41ed416d8c1e 0x1b20bcc005006a 0x1e24320860f0792) (w 0x145402780170c92 0x129429180370072 0x1431e8469004e 0x135444e864880db)) (q (w 0x5c1e48467009e 0x11a429180370072 0x13e002860f0c7a 0x1324413814d07a1) (w 0xa361cc814c8517 0x1c4145804f0c81 0x1b42a18027094a 0xe4291846302da)))))) (q (q (q (q (q (w 0x1dc2013c005006e 0x14263404f800a 0x15e002805680db 0x1e82038c0050595) (w 0x143db416d800a 0xaee00287e48517 0x20fa165c00510a1 0x1434a42d3800a)) (q (w 0xe60028038863b 0x19201bc005006d 0x1401a4065800a 0x1860028060806b) (w 0x18a191c0050d79 0x142674063800a 0x128600286be88af 0x219a263c00510c9))) (q (q (w 0x1442e44cf800a 0x14f600288a28a63 0x165a002c0051165 0x16bc187456583c6) (w 0xec432685850b5f 0x183e0548267023e 0x34007800b0c09 0x22dc1f8463d8d8a)) (q (w 0x8400f844c8c83 0x2c007864e889b 0x1562336c6cd001a 0x1584280867385e6) (w 0x10a417a855a8cef 0x15843e186770cda 0x1a0625d81368cf7 0x1a0e03682cf0a85)))) (q (q (q (w 0x150c29f82c50515 0xe6c07880568d0b 0x108406883f08d13 0x834107864e81a3) (w 0x18d62bd86348d17 0xafe15e82bf00ad 0x1232346c201044e 0x1e44421468f894e)) (q (w 0x1da2349c475027e 0xcc414646958272 0xcc6198814c8d33 0x1d6234ec0a107a1) (w 0x12ec29946a3896a 0x1af625784468d73 0x3e235fc0d50529 0x2a41e886d9086e))) (q (q (w 0xfba07cc0490662 0xea4284433186ee 0xa8429a47598742 0x15960ef85648ed3) (w 0x89a3b8c4bf0a7d 0x202c22382990266 0x3e432a4791895e 0x1ede072858c8f43)) (q (w 0x2112043c419010d 0x1b4436482f103fe 0x9a413382610d8e 0xa641144419848e) (w 0x161405a830f012a 0x47c325864d0f66 0xbc436e86d10762 0x5ec11e847f05aa))))) (q (q (q (q (w 0x1e43c9826d014e 0x106436b814f00fa 0x1b3a0bdc5a50dce 0x1b5c16a82fb1112) (w 0x1e863d086ce8f7b 0x11223e2c6d71112 0x220c1a980430282 0x1b5c03786710866)) (q (w 0x22442c647e588e2 0xc4c403835702a2 0x200c1d483a50742 0x3f417180590536) (w 0x16dc2e385dd0fca 0x54c2da85b90b66 0x2e408c87c50392 0x16143de8245014e))) (q (q (w 0x1e242fc87b30c32 0x192c32687b90b9a 0x47c29686430c92 0x53c34d806f0ce2) (w 0x1b4c238822f0dae 0x21e42d286e70832 0x17402d86c702f6 0xbc43ef40fd80be)) (q (w 0x169437380fd0da2 0xba07ec6c7029e 0x229409288bf101e 0x190c32685cd0b0a) (w 0x1b4436e829b0762 0x5cc0bb826f08fe 0x21e419386cf0296 0x7fc2e982070412)))) (q (q (q (w 0x19c402f86c701fa 0x1e402e805b008e 0x8bc0a7869b00fa 0xbe2d286e70832) (w 0x81c43c88430d9d 0x17402d805f03fe 0x1b742af854281fb 0xa6415081e50dc6)) (q (w 0xbec18783110d9e 0x29c07e824505aa 0x17343d985850172 0x14b4321864b0c9a) (w 0x1b5c0a780a9023e 0x1694373841908e2 0x3f6369802f0076 0x1b8c14c85610a85))) (q (q (w 0x16943738687042a 0x17343d08119827e 0x9ac43c84190152 0x169437382f1047a) (w 0x16c07e86d1029e 0x1914017805f00ba 0x1b9c369841908e2 0xcb423341258b4a)) (q (w 0x17441e887750b52 0x21e436780a50232 0x7fc2e982070416 0xbc07e86d1024a) (w 0x16c022805f0832 0x169437380f900ba 0x1b84369814f0152 0x1163fe8006805f))))))))) (q (q (q (q (q (q (q (q (w 0xb5431887b7061d 0x10443ac855d09c2 0x47c0f18433086a 0x120c36b806f0ce2) (w 0x138202dc50f0dce 0x206c366405d8c6a 0x11c4370402f805e 0x2963b9844280bf)) (q (w 0x29207ec7750f15 0x111c09f86c903fe 0x1b1c28e84a500be 0x1b9c275851f08fe) (w 0x1fec03e807f0b4a 0x11fc363826901fa 0x17c03f807d0a3e 0x169437386e109d6))) (q (q (w 0x15dc2d1809e80ff 0x19c41ff8401013f 0x1dca037c6d700de 0x1fc436786db0402) (w 0x4fc364806f0f4e 0x2e405d816f0106 0x1b8c017803b027a 0x1e7436b811f0abe)) (q (w 0x1ecc32485bd0c86 0x1b44133852d0c96 0x169437386e10ac6 0x1fea017c05f00fe) (w 0x1b1c23f806f8f8e 0x3e427586e1005e 0x1b1a017c5a50dce 0xd141ad803b00de)))) (q (q (q (w 0x17e428484d508be 0x134c29686490f12 0x1b5c1e4805f01f2 0xbc36e86e3096a) (w 0x7fc104814a80df 0xbc413787f702e6 0x11c29486cd02be 0x1694373807d00f2)) (q (w 0x1be017806f0902 0x10cc26a84110aad 0x192c3c486190a12 0x47c133852d0c92) (w 0x12d403786d10ada 0x17c2d286e70dc6 0x1b5c01786dd0792 0xbac02d84d080df))) (q (q (w 0x57c23383450c1e 0x17e407c80470092 0x1b1c21a864d0b0a 0xb5428781df0eae) (w 0x1e2428484d50aba 0x1694373806f0c92 0x192c30c84330822 0x47c02f82670a5a)) (q (w 0x1b5c01786dd0792 0xb542d740478ff6 0x129c36d84f50aba 0x10cc2088047094a) (w 0x192c32686190b0a 0x2a408f82670a5a 0xbc36e83c900be 0x1694373806f0dae))))) (q (q (q (q (w 0x129c02286da808f 0x1162d286e70ac2 0x11428484d50ffd 0x158429686490f12) (w 0x1bc02386d1064a 0xf2402f85a50dce 0x1b8436b802f0dba 0x7040a8402f8da6)) (q (w 0x8f2022c30f0626 0x22c445e404782ae 0x65c24e4049855e 0x17e160854480b7) (w 0x1b12037c1270291 0xa9429a402f805e 0x1f6152869e80f3 0x1b6203fc1171019))) (q (q (w 0x34263402f805e 0x2a601787be814b 0xc7207cc15f0dfd 0xbc005800f001a) (w 0x2c007865081fb 0x229a08cc02f001a 0x4bc11b4125811a 0x4f60e7886e825f)) (q (w 0x1b0a016c0f50059 0x11f439941498876 0x546133882c8297 0x22d20bbc20b0d4d) (w 0xd4122417b8966 0x34005866d006e 0xde01784291066 0x754052c02f0149)))) (q (q (q (w 0x72608683428383 0x34007800b0c8d 0x2c29e4237805e 0x23406b42e3805e) (w 0xfbc07680d685d7 0x434182431387ea 0xe861c8837a864b 0x21fa01fc1ab007d)) (q (w 0x13c42ab43a58756 0xf9407b80c68753 0xc0443c40c787d6 0x95438140f78606) (w 0xbae08382ea87d7 0x91220cc5010ab9 0xdcc0cd4443815e 0xccc1bc4373802a))) (q (q (w 0x1a0c29f43798766 0x7440cc44c7805e 0x66624d849f087e 0x34005800f0bfd) (w 0x7540b344d1805e 0x134e088885283ab 0xbaa270c0890165 0xfd43c783ef01da)) (q (w 0x118c0e484608b4b 0x21d20e4c02f0482 0x12722d4c02f001e 0x21da2d7c02f00da) (w 0x155c3e181110602 0x1da22dac02f0ab2 0xafa2dbc881119e 0xe6c1e842bf805e)))))) (q (q (q (q (q (w 0x70412243998732 0x109441b439b8ab2 0x21ca2e8c02f0846 0x5ca2e9c02f001e) (w 0xcd22eec02f0066 0x183e0448035079e 0x15a0aac52902a9 0x18c60178409080a)) (q (w 0x119231ac4bf093d 0x2c007800d0072 0x10a338c02f014a 0x86422480e1070e) (w 0xbc0274387842a 0x1b6017806c809f 0xd0a02bc02f00ad 0xbc0194343805e))) (q (q (w 0x1c601780708067 0xa2a0b6c02f02d9 0xbc15d428b805e 0x1a0e01788268577) (w 0x1e12165c02f0595 0xbc1694687805e 0x1a6e017883285a7 0x2a007c02f001d)) (q (w 0xbc006400b805e 0xc8e0178322801b 0x128222bc02f08ad 0xbc26744a1805e) (w 0x14c60178530899f 0x1229ec02f0a79 0xbc3424005805e 0x1a36017868c8d0b)))) (q (q (q (w 0x1e7a017c02f0d11 0x157c34241a98352 0x1a2616182d28d0b 0x1a9e2af86850576) (w 0x15a361c3610b2d 0x15a162c2c50586 0x1215bc2b9056e 0x50c11342b98992)) (q (w 0x1b1e0f288948d8b 0x1062364c79d0f19 0x102c00246cd8602 0xae4205c5410a7e) (w 0x95438642b98576 0x94c376425584ce 0x15a129c2550dde 0xfc41f780cd06de))) (q (q (w 0x1b3e17a855884ab 0x15721c0c4df0701 0x1ebc29646d185f6 0x1b5e34d83da8da7) (w 0x140417146d98696 0x1b3417146db89fe 0xec3e7852c8d9b 0x1ed405b46dd84d2)) (q (w 0x2de134803b0a5a 0x8ec0b288ab0a79 0x10e401a46e1815e 0xf6436646e38876) (w 0x1b843718467069e 0x1782366c0af0db6 0x1b26150887d0d92 0x1b8623c86d30d8d))))) (q (q (q (q (w 0x1b9e0b284cf07b5 0x9140b288a90149 0x542377c1ff0d9a 0x109c052473387f6) (w 0x91437781650eaf 0x2a2377c1ff0d9a 0xae432347858f86 0x1b5437086c9002e)) (q (w 0x134408c800d0c7a 0x1a6c2da88ad0016 0xb542aa8427083e 0x1e4c3e5830105f6) (w 0x1bbc3c28241048e 0x5a323c6cd03fe 0x16a4006863d0dc2 0x1b5c456800b0232))) (q (q (w 0x155c1a184ff09d6 0x9043c982470c8e 0xc0416a81ff0f0a 0x191e36687cb0dde) (w 0x19c407e845107b5 0x1b541a783da8dab 0x1b3432385510aa6 0x1482323c6ef0602)) (q (w 0x58c21d800d09fe 0xd3c00580388d9b 0x1bbe1ed86e1869a 0x1e160ff826d1089) (w 0x10a4058845d07b5 0x914214855d0f17 0x7fc32383030162 0x13b427782e28c8f)))) (q (q (q (w 0x1e4e253873a8f1b 0x1e7e27c84f705c5 0x14923d0c3c90e61 0x7fc3dac0af0dc6) (w 0x116c35486328f6f 0xd343db82450796 0x1ed41ed47b783fe 0x149c32381ff0f6e)) (q (w 0x1ede37184668f6b 0x1ef6057823b0f1a 0x3437047bf87b6 0xbb417182408f8b) (w 0xbbc05481ff04d6 0x60c15485748f97 0x68c29a84ab0a16 0x161c32d86370f0e))) (q (q (w 0x187c3ba87b90c56 0xcdc3ec88110e9e 0x1a5c00a83350c1e 0x129c395830b0dca) (w 0x6720d1c5270e76 0x50c2ee813103e6 0xedc3a181a300ca 0x119c23484d50f3e)) (q (w 0x1f0405786e30392 0xbb416a870102be 0x1d2417287230f96 0x1ed413582ef0f7e) (w 0x68e323852703fe 0x1e1c223817f0ed9 0x13543cf8743094e 0x58c21d824108ce))))))) (q (q (q (q (q (q (w 0xf6a154c62d0f72 0x5a42404587815e 0x1ed417787bf0346 0x10e446881c88347) (w 0x68c2c385e900ca 0x1ed40ff826b0f96 0x1cec15486448347 0x8cc3de87490553)) (q (w 0x99c3da81ff021a 0x11a437981a30e4e 0xf6c29386470bd2 0x1ee419b88108467) (w 0x183e1db8643066a 0xb8c3a1852d0e76 0x1d240eb879f08d2 0x8ec3de846708c6))) (q (q (w 0x18cc21c83db021a 0x68c39382670466 0x149c32386f30b0e 0x3842cb41a38f6a) (w 0xc3c0f081dd01f6 0xfdc05c80bb085e 0xf4408f88950782 0x1b9434b80a10e62)) (q (w 0xcdc1bf803b0d82 0x18642c2835906b6 0x192c32685f90f66 0x11f401d852d0c92) (w 0x18cc05787c10e02 0x1cac1a6834505aa 0xd3c3e5872704ce 0x191c37987b50346)))) (q (q (q (w 0x7840b840e18a4e 0x47c39841a98352 0x192c3d9803b0172 0x8ce13381e18a5a) (w 0x43417181cd0bb9 0x58c13687c10286 0x147416985688bbb 0x120422384a507a2)) (q (w 0x4cc0a282230e76 0x11840e681d10262 0x10ec1a78343001a 0x1cc20a2c3370a4e) (w 0x5542dc80590782 0x4cc36e8171037e 0x48c29386c10dca 0x14b432485bd0076))) (q (q (w 0xb406f85a680b3 0x4c40bf828504fa 0x3cc17c872300b2 0xdfc1df8241028a) (w 0xd641ad81a9014e 0x16f42fc85850466 0x192432687b90baa 0x7fc294852d0c86)) (q (w 0xd1416a86e50d2e 0x58c3e5872704ce 0x1774380803b0876 0x1bcc3da834f01c2) (w 0x191c29381a30e56 0x3842ee870108fa 0x1ed40d1834f0e56 0x32016c5270c8e))))) (q (q (q (q (w 0x1661de811103ae 0xf2c087878d0901 0x58c2f4846700b2 0x37e01683d30876) (w 0x1e141ec805908cd 0x58c21d80df0f82 0x3c31940df805a 0xef40eb80e18016)) (q (w 0x38c04f410f8222 0x47c0a880bb1106 0x1ecc37286970e62 0x1bcc296864b0c32) (w 0x16f42c281a9013f 0x14b401d86490c9a 0x91c13587270e56 0x2bc3e082410e02))) (q (q (w 0x10e423486330102 0x7fc109846708ca 0x43c16a84110de6 0x149c323802d01be) (w 0x18cc1e783b8828b 0x149c22986750cde 0x1ac433a863282ab 0x37c08781ff02aa)) (q (w 0x514054815f0462 0x149c323802d0222 0x201c041809e828b 0x1ecc2c280bb0172) (w 0x14b436e864b0c9a 0x9a4395847d0076 0x1c9c3798731023e 0xc7a041c79b029e)))) (q (q (q (w 0x20c221409f8872 0x1c0404f8633015e 0x7fc10981450f0a 0x191c06f802d0822) (w 0xb601683d30a4e 0x1b8a041c1cd0a39 0xd3c171409f815e 0x8f405882ed0f7a)) (q (w 0xb9414840df8482 0x55613787d2828b 0x82c0b282ed0885 0x68e1a6846682e3) (w 0xbbc176834301f9 0x6a41eb82448353 0xd3431981630876 0xaa20d4c527069e))) (q (q (w 0x17a4234848104de 0x1c2437982610e92 0x149c05881a9005a 0x14f4307852c8447) (w 0x11a43fb82ed0e76 0x119c3cf874308c6 0x118c24080b10dc6 0xd6a118c6e30e92)) (q (w 0x20042f983c50692 0x4ec3b585730bf2 0x26c04b8649026a 0x2dc296803b0dba) (w 0x1c041ce84790e56 0x53c0b2815f014a 0x88c31983270462 0x1b9434b80a70162)))))) (q (q (q (q (q (w 0x1bcc13087490d82 0x6a401685270e12 0x4ec09f888c826b 0x10e408784668277) (w 0x48c3b542238c66 0x25c12288010446 0x8640a5814f034e 0xe1409d86dd042a)) (q (w 0x10cc21683290236 0x17e430c886306b6 0x192c1e485cd0b7a 0xec39886430c92) (w 0x104438084770a5a 0x4d41ed81550e56 0x1b0437286970352 0x1c2437982610e92))) (q (q (w 0x120209ac02d0a4e 0x8241ed810f0f4a 0xd34291846708c6 0x52e293813510d2) (w 0x17c40a9803b067d 0x6fc40080430b66 0xa9c25584ad094e 0x1e242fc85090a1a)) (q (w 0x190c32483c90b9a 0x1d0c395852d0e62 0x13540a580b10f3e 0x53c231846708d2) (w 0x1d2437286970a52 0xb438486f304c2 0xd3410387230a46 0x10e293813510d2)))) (q (q (q (w 0xf243c487930a11 0x1cac29687310c92 0x11a426a879f0e86 0x2c411c846308ce) (w 0x1c2437982610e92 0x21a41a68523005a 0xe1409d41538a4e 0x18641ae82a7085a)) (q (w 0xec36e85cd0bf2 0x190c324864b0792 0x11dc29687310e02 0x52c395841102be) (w 0xd34021815307b6 0x4d410388690e46 0x1c2434b86f304c2 0x149c3a486e5005a))) (q (q (w 0x86404a83d08087 0x46c1fb83850276 0xd74219842d066e 0xf242e685f90c32) (w 0x1cc432186490c96 0x1044379852d0076 0x11dc37286970b0e 0x1c0412f87490e56)) (q (w 0x46e01685270e12 0x53c09ac86b0db9 0x1b8417786f3048a 0x1cac38084770236) (w 0x2bc105817102aa 0x1c243a480430022 0x1bca021c02d0a4e 0xb4384814f026a))))) (q (q (q (q (w 0x46e293872b08fa 0xd3c17782ed0f89 0x111c0018386826b 0x1d0c09f867902f6) (w 0x1cec04b87b90b9a 0x76405b86430326 0x1e340f881230a5a 0x2c429e86330de6)) (q (w 0x46c1228443014e 0x1fdc380825f08fa 0xd34434872b026a 0xb43848697069e) (w 0x2de29386c10dca 0x46e05882ef0489 0x119c27684ef0019 0x207422341238876))) (q (q (w 0x1ee418b8319075e 0x190c09f84430b0e 0x10e4296873b00ca 0x13b4232846708d2) (w 0x1c04123802d0e12 0x46c09180df04de 0x91206fc527016e 0xbb427781710f6e)) (q (w 0x46c09180df01c2 0x1d3a06fc0b70a4e 0x5b414c879d1016 0x41429683210c86) (w 0x97c05882ef07b6 0x1c0439d80e10e86 0x13b427784e30a22 0x119c234847f0a26)))) (q (q (q (w 0x37c291820908c6 0x2dc01685270e12 0x1b7437940438086 0xb42938709027e) (w 0x1cec374872b016f 0x53c0af85270e02 0x9dc12040438086 0x2dc391814f040e)) (q (w 0x190c2e681691086 0x1c9c12d84710a5a 0xb429387090086 0x1d540878244816f) (w 0x37e0af85e908ca 0x215a02cc059021d 0x1cc4400815101ca 0xcf404081390ed6))) (q (q (w 0x204411184470672 0x119c3a1843b094e 0x1bcc155805910aa 0x1b9434b824505aa) (w 0x17343dc84110d82 0x14b432685850c86 0x10c393825b08e2 0x1d240af802d0e12)) (q (w 0x1c041ed80df08fe 0x166293873b016e 0x1dac40088610e61 0x504379809b012e) (w 0xa6c40182170272 0x119c391832709aa 0x164291820710d2 0x57c06f847f0e92)))))))) (q (q (q (q (q (q (q (w 0x17343c480b70e02 0x11c429686430c92 0x96c36086e50d2e 0xb438480430e4e) (w 0x166293873b07b6 0x1caa05bc77b0a59 0x78202cc52700b2 0x96c293872b08fa)) (q (w 0x1e243d0850881bf 0x1d243a18649094e 0x11fc26a879f0a5a 0x119c395873b08d2) (w 0x37c380815f08c6 0x2c405786f30dc6 0x1c9c12d8059014e 0xb429387090086))) (q (q (w 0xbdc17c86d480b3 0x1cea06fc34f0d0e 0x178c3d8852d08e2 0x1cc2070c25b0a4e) (w 0x37c39180e11112 0x57c12282d50de6 0xb438480430e4e 0xd3443483d307ae)) (q (w 0x38629380590e56 0x91406f886d0e45 0xd3443483d307ae 0x11f429686430b9a) (w 0x1c9c12d872b0e02 0x1fa404940e58e12 0x21a406f81090e46 0x9dc11f4105869a)))) (q (q (q (w 0x58c2678633020a 0x190c2e680e502ca 0x384380847d0a5a 0xf5c1e988690e56) (w 0x1c9c12d8059069a 0xb429387090086 0x16618181fc8087 0x1b6c37181a30069)) (q (w 0x38602c82450886 0x119c2c384390bfd 0xbec26884ff084e 0x16407083010dc2) (w 0x161c213800a81cb 0x43e05886da820b 0x106208dc34d0071 0x13ac2c4412387b2))) (q (q (w 0x136087804c826b 0x41209dc6d9001d 0xc0437085870852 0x10ec21c80e10c12) (w 0x10c0af852500b2 0x43c36b414b805a 0x18241a684670a02 0x52c291820b0412)) (q (w 0x52e0af8043005a 0x9c4568733046d 0x17f403084110c7a 0x1e3c36b83db0ca2) (w 0x13fc08784690f32 0x148c0af84670eaa 0x119c28082090416 0x148c10582090236))))) (q (q (q (q (w 0x1b84026415382be 0x1ebc42b404d8602 0xa6c45686050a5a 0x11a4032865104b6) (w 0x13423384650872 0xc0417886e1020a 0x16407080e505aa 0x119a026c15f02a6)) (q (w 0xc0428083cb0246 0x164026843b0d9a 0x1492026c15f02a6 0x1340a540e58876) (w 0xc0c007404d8086 0x229434a41058602 0x1a0415882a70f02 0x190c3dc879d0b9a))) (q (q (w 0xa9423882610a5a 0x12e279804a8247 0xa9403c85db04fd 0x1c1423c86d28297) (w 0x2c08c8601002e 0xc0c07b84d10d9a 0x99416a82fb0602 0x1f0c3ed855b020a)) (q (w 0x55629e86d482a7 0x10e409d823b08cd 0x1b34370815500ca 0x55618083030aa2) (w 0x43c1e5811b07b5 0x110a0aac1550aba 0x161c105855d08ba 0xc0418186e082c7)))) (q (q (q (w 0x58e008858702c6 0x5542ab84eb02a5 0x11bc301415382c6 0x97c29686430f72) (w 0x16a400b821f0c36 0x1a6c01b86cd10f2 0x140427584f50aaa 0x5e0a984270852)) (q (w 0x11a430180b71085 0x134436686710232 0xbc407b810504be 0x15642da82fb0602) (w 0x54c2138429002e 0x2c180839a802f 0x10a400b80af0416 0x110a00bc153084e))) (q (q (w 0x2de105800b02ca 0x91407083d90291 0x46c23340e182ca 0x59407085230412) (w 0x2de2148427016e 0x2dc01b852301f9 0x109c00b85530a9e 0xb429481530852)) (q (w 0x66a00bc04d0086 0x81c14b84d3035e 0x824013402d8216 0x5c12940378416) (w 0x15bc3f840438616 0x2843b987170e7a 0x81400b85290e2a 0x14b432187b90f3a)))))) (q (q (q (q (q (w 0x149c38f859d0e3a 0x14a438a84710086 0x1c3c1e9804d802e 0x1bb2070c0170a52) (w 0x3de00b852902a2 0x1c74082c55f0571 0x1c4c38880f707f6 0x1c3c0268411083e)) (q (w 0x13ac070846508d2 0x14a400b85270e3e 0x46621d86b4809b 0x10e432741498236) (w 0x52423341518876 0x13ac00b852902a2 0x13429385290e3e 0x1a2c292404d802e))) (q (q (w 0x190c2e688430e16 0x1bdc234834d0a5a 0x13ac09a846108ce 0x10c38a85270e3e) (w 0x14a400b804d0e06 0x1c3c238852c8293 0x1cf43b086590f62 0x13438180430e2a)) (q (w 0x5c0a484370a52 0x22241fc85a082a7 0x175c0bd82170546 0x1ec43dc85cd0b0a) (w 0x1b2c33e86430c9a 0xa6c29480170d4a 0x10c38a852d02ab 0x104404084370e2e)))) (q (q (q (w 0xb5420f87110e26 0x10a400582fd0e16 0x15640a8859d084e 0x13ac0a9871d0abe) (w 0x1c0c293871f0292 0x1362948017009a 0x1340a4c4710e1d 0x13600b85290e2a)) (q (w 0x1c520a9c4290ead 0x52600b85290292 0x4cc14c822d0e05 0x1e7435e85350ec2) (w 0x22429686430f72 0x54438b873d07b6 0x1b843eb88590a46 0x5240218715014a))) (q (q (w 0x149c38f859d0e3a 0x5640ae847f0a52 0x117a0b1c04d002e 0x163a0b8c1510236) (w 0xce4252873d100a 0x1bb43ce81230a6a 0x1c0c29686430c96 0xd1422d80e10e1e)) (q (w 0xa840b880ad07b6 0x5640b187790e16 0x1a94365867d08fe 0x134021871509d6) (w 0x1c7c2ce871d0292 0x10e29480170a4e 0x134056c12d0a49 0x59c0e9855c81c3))))) (q (q (q (q (w 0x13427580e10247 0x14a400b85270e3e 0x74c0b340e18086 0x38421d8122825b) (w 0x5c38f84eb0086 0x10e02685270a52 0x12c38e83fb01ed 0x54c38980a90e22)) (q (w 0x10442148427083e 0x1c7c02681490086 0x10e2938529002e 0x156436782f30cd9) (w 0x10c38685630f86 0x14a400b871f09d6 0xfdc34e40438a4e 0x1c0c40880f7066e))) (q (q (w 0xec432181550f72 0x10c38c846b0102 0x1c441298529002e 0x1c54208841f0e26) (w 0x10dc0a885570e2e 0xbcc38682d50a02 0x149c38f82fd0e16 0x155a025c529002e)) (q (w 0x5c293871f07a6 0x140402584670a52 0x5c293871f03a6 0x30437c404b8a52) (w 0x10c297856c809b 0x3de08f86ec81c3 0x14b43268585061e 0x1c64235870d04a6)))) (q (q (q (w 0x48e29480170086 0x129438b84370939 0x1c6423584451022 0x52629480170086) (w 0x1dd432482530a59 0x10c38c846b0292 0x16520a4c529002e 0x10cc20184170826)) (q (w 0x1834376811f086a 0x192c40085770c32 0x48c296829f053a 0xf240a4833d04a6) (w 0x6f435286cb0cfa 0x1c64235870d03a2 0x1c5407087130086 0xb5417982fd0e16))) (q (q (w 0x149c38f85010096 0x5c38780170a52 0x15fc40c404b8a52 0x1c4c1fd884901c3) (w 0x3fc388855d0822 0x1c7425a870f0096 0x1c7c28087150cf6 0x5c02187190a4e)) (q (w 0x3dc21941238a52 0x94c296864b0c32 0x1c4c1e4855d0822 0x11ac38781230e1a) (w 0x1c7c280804b0e2a 0x5c02187190a4e 0x47c01e404b8a52 0x225c21a403d823a))))))) (q (q (w 0x5a416a803d061e 0x117c0a984810aba 0x1c7421b84f50052 0x12dc25c8717068a) (w 0xd5c1ae84a5096a 0x149c38f84451022 0xf2402586cb0cfa 0x19242fc86430f72)) (w 0x19342c2864b0c32 0x1c6423b870d0a5a 0xf629480170086 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,139101912670389),(3,140754603040958),(4,129758144192687),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1499257),(12,4612100382032457539620),(17,106115422937257),(18,6826119565521689288866),(19,1139517370366443666),(20,140203504746662),(22,579423343010606505986220114079),(23,130306960498860),(24,1477242807164608519),(25,137),(26,106663500767378),(27,139101241532595),(28,109414427410578),(30,58032903908484931675258936),(31,864788446912536744),(33,1974393),(34,6491123774564741343056225133461536),(35,7010591510958326489251),(36,37782916828106973918961705),(37,1433721),(38,15121510078609214046209153087049875460),(39,1139541013624758459),(40,131957302050973),(43,13691617436),(44,1148518522240155807),(45,8781713157805590405283),(46,311994441502471184922318077958),(47,1139540462862295221),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,139104127639708),(55,94569476980901),(56,139101912703165),(60,1711436585125765173),(61,1319067),(62,4612172439626495467540),(63,16118471665027722502496899308154044420),(65,77380144857966262831538351),(67,12987079838375816536096),(71,100067571908759),(72,837767947586076827),(78,1243008891927830546),(79,15235211415),(82,113261375971486),(84,113262516822174),(85,11215908654132681343016),(86,15167971491),(89,100066162565266),(91,9408911456911484182703),(99,856739739850376759401481732117),(104,120960977199251),(111,8191250690068798955670),(112,14056927944257194131529),(114,1458339),(115,98967322140834),(123,819708462857895969),(124,100616522104872),(126,1071980969953968286),(127,140203706245310),(130,140204713058485),(135,140203773059223),(140,1482915),(141,13355991186),(144,140202632265839),(146,12215083159),(148,103366442524835),(150,860287595661549730),(151,103915862737067),(154,1148550411298611366),(155,13134568226422340034633),(157,1148525119041421462),(158,102266125508775),(162,7121289991998452154522),(165,4612172441275964235802),(166,13691822274),(179,819750800968704162),(181,9932873797),(182,16980517057),(187,104465954168979),(188,122058811130002),(189,13134563722822712467501),(199,1071986469458256035),(204,71939794188730202729169068),(209,130857051906214),(224,131405465313438),(228,70126036326258505030189222),(234,1076460377775333538),(243,132506923385002),(244,50516667710399487297460785818942865416),(245,132506721837219),(252,1080961229026328744),(253,14027440332),(270,93091014622876103306715156),(272,3449161),(282,8781668101466002743475),(295,100066832949305),(297,105565331071033),(298,8670969634721742938284),(306,864790095776915513),(312,72844901930781155104465056),(325,139104396091548),(326,15906414786),(339,11363460092572981239833),(344,1711436584655953965),(347,112163139592379),(348,140754468872373),(349,140754468872380),(351,112162871140533),(354,139101912670395),(357,132507057873052),(361,16980353196),(364,1148538865957027999),(369,113261375897751),(373,102265051635863),(393,8191340768108593004690),(398,1071980969148563602),(399,15168102581),(401,8892402629447102578844),(402,7084410014100092207255),(405,1896056129751384131),(407,1663173),(408,1058467972988494019),(420,179225630400578),(441,7637866384454172639403),(444,119860459299015),(448,117572721930475793989894150),(453,128452353245149422426865732),(458,15906513102),(460,15906480276),(464,1053963822665654466),(466,1712331),(468,1153061708514443471),(470,14027423943),(477,1139515171880214682),(483,13023694084103609974816),(486,1148557009375559868),(501,6715425557287482589209),(517,140754468831413),(519,1715904447135522836),(524,140202632265903),(550,1603340847951945733),(555,71939757254703061325463715),(567,13134590746069744132137),(592,72846562340430663319314588),(596,131957099831405),(611,1153060608600146101),(614,138554573168874),(617,1004406083547447455),(624,100066162565269),(643,71939425087204546068152482),(656,130857052004518),(664,1153060608599883932),(690,18776927656597554358921924727409786884),(696,1148557009375559900),(697,14499438098204019703812),(698,1541621601013594069809542570573828),(699,14794631044877875544068),(700,111225344855152483302449200),(701,15089787958356128956422),(702,37783101322573159686963280),(704,70730351788226115544768659),(705,106691873031597623897301040),(706,3547457),(707,122059079737491),(709,111225344864161882050404425),(710,14499483139698522718212),(711,1932084926770348099),(712,129661279064764051601571908),(713,14942204997467551956996),(714,14351918195407746891782),(715,1582216129875072045039775274549252),(716,3121509),(717,126034501605920164077453380),(718,140204713058526),(719,14130498728526183071776),(722,9408839397119228428474),(726,3449113),(727,9335124487216131555484),(731,314474552895283151809292992537),(736,3547433),(737,3219755),(742,3416373),(743,3449141),(744,1148540515224240248),(745,927837191354335352),(746,3416379),(754,3023169),(757,3383643),(758,3514715),(759,3416411),(762,12064521930267762491398),(763,3449189),(765,3187019),(780,3514721),(784,111225344864161881848815657),(785,4612194980716792586276),(786,1071980969417171107),(790,3416427),(791,3481963),(792,14832853164),(794,9335137999664885350570),(797,1661881595122548768),(800,120960977592474),(810,15168135351),(811,1071985919098699949),(816,3383679),(817,11363649248705603084329),(822,927841590474686518),(823,6789217068525479542932),(824,1071984268488851614),(825,1153061708312879279),(826,101167217836179),(827,140204712665263),(829,1148557006153891894),(831,9408897926320587399322),(832,13134644787616005333065),(833,1139543212782231701),(834,1148557009375428795),(836,139103053521083),(837,873801144262352950),(838,918837140670292132),(839,13355951676603929239626),(841,32644723700696387932299305),(844,15906660549),(846,120959433875603),(847,4612172440176251281428),(848,37783101282013821784203305),(849,4612194982366664163396),(851,140204713058491),(852,15168086163),(853,140754603090127),(854,2629947),(855,7584161833),(856,130857454584003),(857,15772180658),(859,15772065955),(860,1711436584656273485),(862,13134644789265474297892),(863,8080520683831013228691),(865,145655974592827369775372087065332959723524),(866,6936804533563976655011),(867,96718234970215894479085593),(868,309514329630070912962005499929),(872,1148548761762881719),(874,8781650091464398717078),(875,1148526769718280342),(880,109413085233310),(883,999899733798666390),(887,999894785660797078),(890,12080865429),(893,756671265435885608),(936,864790092622274615),(937,7084369445960928378933),(940,13577312604388730855503),(941,14462598659850004201478),(942,1582191371073917402547305542893572),(943,8338914723447854104771),(944,1711436585125814325),(945,14020088508101866037301),(946,1148538865957069002),(947,1148547112361484495),(948,1711436585125814331),(949,14351864145614343290884),(951,37783101322573159686864956),(952,1153060609002922204),(953,1925298),(954,3481957),(955,999920078253678739),(956,140203705983135),(958,1148557009375445199),(959,140754468577483),(961,13356005719799457685578),(962,104465887043753),(964,3481969),(965,1148549308901286047),(968,7708197118312872177192768889487461),(970,8560118013149794607240),(971,120409812099222),(974,3416445),(975,131407411396759),(977,140754603090110),(978,7121298996997744017558),(979,1711436584052072507),(980,140754602934479),(981,122058878402718),(982,586854307718535750471763902618),(985,3514649),(988,3416421),(989,2629941),(992,100617462030486),(993,17181958351),(995,1071984269831102633),(996,3121461),(998,169882935853116),(1000,15772082357),(1001,828762948696875158),(1002,130857656189126),(1003,132506722255055),(1004,9334921797192333541524),(1006,9445872496305608679618),(1008,2292152470062705267505270049783812),(1009,8560158545546440941704),(1011,14093884489946221781051),(1013,1711436584052072501),(1014,9408974516655337750715),(1015,1071984269830987939),(1016,1711436585059000412),(1018,9408681751339450286230),(1019,869299193969524905),(1020,12986944728738600329241),(1024,14315015698961427202052),(1028,130857723322570),(1029,1711436585059000380),(1033,13134568226422339837993),(1034,846776247694688403),(1035,855787295844262058),(1036,12987016787982040137801),(1041,881470134163235720087026335845),(1042,1715923141249425482),(1044,1711436585461702748),(1047,231455318671416),(1048,128656686538949),(1050,122059079803039),(1053,1153061708514156719),(1054,923343489412317364),(1056,119855157018717),(1057,11363649248705535975465),(1058,855785096552530089),(1060,1711436585126076507),(1061,14020088508102268952667),(1062,1071980969417171119),(1063,855786745484386458),(1067,96717644530288698296016921),(1068,132506923630790),(1069,128657827389637),(1071,65974254772261),(1073,99135754491495030840434713),(1080,1715924790651093024),(1085,792320012116377257676477235225),(1088,792320013149539043741067051033),(1089,1585320401457225760),(1090,12765583799854018551837),(1091,15772041379),(1093,96718751479049958145302553),(1095,12986944728736788094997),(1097,120959433867419),(1098,96717644530288697490612249),(1099,139104059367485),(1100,105556941905961),(1101,1896074823731028004),(1103,111225787599531549473415248),(1104,1085496718383661222),(1106,11363464596172608577555),(1109,17114456254),(1111,3023205),(1116,9334894773945100435604),(1118,230905831325756),(1123,12986944727638283100185),(1128,999907981746692263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12742a2812f0ee5 0x1c7438b843709ea 0x48e25284b5094e 0x200430883fd0835) (w 0x3ec3ac85950af6 0x1bb408f80b50866 0x1b2c33e83d1012a 0x78c0ef83f70d4a)) (q (w 0x1c7c1fb81230af2 0x3dc21a40fb8792 0xf419b833d01f6 0x192c3c487b30c32) (w 0x12c293852d0c92 0x1c641e484770e1a 0x94c29480170086 0x14a400b8715002e))) (q (q (w 0xf629480170e1e 0x3de00b85290e25 0x1c7c33d803d0e25 0x10a433640fb8a4e) (w 0x8ac3814123884e 0x111c12382610266 0x1c3c23b85f7105e 0x12d4270808f0dda)) (q (w 0x19ec38e83db0e2a 0x19b41a780f7007a 0x149c38f804b0246 0x1c42097c0430e32) (w 0x1fc442483f70c82 0x1dcc38b812f0cb2 0x1c5425a808f024a 0xf433d871d07b6)))) (q (q (q (w 0x48c336834f01ee 0x1c64293871f0096 0x48428440f78086 0x11dc01e83c905ea) (w 0x196c3c487130243 0x149c38f81230e1e 0x3dc02187190096 0xb641af868e825f)) (q (w 0xfdc388862d0e2e 0x212431b84d509ea 0x4bc090855d0a66 0x48c38780430e32) (w 0x1c7c01e82f50096 0x12d438980f70a4e 0x10c38c80fb0e3a 0x10e27a855c807b))) (q (q (w 0x5c294803d0e29 0x190441883f2802f 0x12e10088b8807b 0x3de16684cb0a81) (w 0x3ee09f825702dd 0x1d2a090c0170e0d 0xa242a24123802e 0x5261628544825f)) (q (w 0x89a0a8c0170e99 0x2b4233415384d6 0x3a607480d6815b 0x5560eb81d10939) (w 0x58e3a084a70e8d 0x5c617e82ff0019 0x5c0c9c52b0e35 0x1ce20d4c151034f))))) (q (q (q (q (w 0x3a20b1c4a902c6 0x7fc3ec408b8116 0x6f63a8875281d3 0x6f438d82490e49) (w 0x2c00b85d2837b 0x39e07381ba837f 0x5c390814b0e0d 0x1c1a0a5c1230952)) (q (w 0x8aa03ec72100fa 0x1ab443d41d383fe 0x1c9439786f104fe 0xc120ecc0170e42) (w 0x9fc39041e180d6 0x7c6102881483c7 0x8b20fec32f07dd 0x42406b421f857e))) (q (q (w 0x20a06bc3f501da 0x93c392408383ae 0x82c049422384ca 0x8c6086810900c2) (w 0x5ca119c26d03a5 0xddc06b4237839a 0x43417140d78026 0x87e100821e847f)) (q (w 0xcbc0a6839707dd 0x1c1c2578692829b 0x1ca437f874b0e4a 0x92639087370e7e) (w 0x119a127c10b0115 0x1bb212bc50102ba 0xd2126c24d04c2 0x7140c440898112)))) (q (q (q (w 0x5ca0c4c28304fe 0x89a12dc03304e6 0xf6a130c1ff04da 0x23401a4265820e) (w 0xde01b8524806b 0xa5a00cc13f0031 0x474022408d81a6 0xebc1de851c84cf)) (q (w 0x1c6c16e87248507 0xa8615b82928513 0x1c1a115c1470455 0xfd2151c725055e) (w 0x3a154c00f01a6 0xdc403242ab86e2 0xdd4273849a858b 0xb76103868a85b3))) (q (q (w 0x1afa005c00b0ba5 0x108c1d442f1841e 0xb161628764860b 0x1d3218bc63107e1) (w 0x81c0a242898512 0x97c13486ea828b 0xc5c318889284bf 0x3b607683f484d3)) (q (w 0xc9e3dc879d0f21 0x1512037c1ad00dd 0x1d4188433f800a 0x18c412a407580e6) (w 0xbe417b800a84ab 0x10fc10684568687 0x34c4278316868b 0xd66032837a86af)))))) (q (q (q (q (q (w 0xaf40a38201044d 0xdc61ff86b886bb 0xdfe0bd85990561 0x10d2023c209008d) (w 0xf42039c07700e6 0xa2c34180eb007a 0x101c15d87710a7e 0x1de0c5828e807b)) (q (w 0x9520c5c1cb0a39 0x35403242558cae 0xe1e20f8556870b 0xd1617e834500c5) (w 0x155a16cc2cb05b1 0x9521cbc55f09ca 0x3b43b3425586ea 0xf42076c37505b2))) (q (q (w 0x22a16cc3f10116 0x22e1f883d10212 0xb621cdc39107e9 0xdd432b41fd83fa) (w 0x9860a382608753 0x782075c0eb00ad 0x101c16c41e180d2 0xec61db837a875f)) (q (w 0x2e17982f50015 0x18c21dcc0130165 0x1a7410280a10456 0xefe45784468457) (w 0x6221e0c1e10ab9 0x6e40174085810a 0x6260358372805f 0x6f2074c26b01d1)))) (q (q (q (w 0x10fc25041bd8426 0xdce21d86248427 0xd1206bc0d70661 0x107c2d2433189fa) (w 0x3b621180ec868b 0xb21e2c2010f59 0xb8c36a402d80ce 0x2b621d80ac8797)) (q (w 0xde205bc501016d 0x74425181550726 0x10a4054846701fa 0x10dc00387c30aae) (w 0xb2003c4f5070e 0xc0405b402d8222 0x7462798558816f 0xe5628f83950a31))) (q (q (w 0x158c2ad83050015 0x174400581d087af 0x2e2b183d7060a 0xcc421e83770945) (w 0xaa20e8c4fd032a 0x35433f42a986ee 0x142a0e8c1d1041e 0x213c0cd41df83be)) (q (w 0x19b416e87f4860b 0x296052800f05c6 0x188216ec40f0a6d 0xe841f842e3894e) (w 0x834443433187ea 0xf5e29182448743 0x117a178c1b105e1 0x117a1ecc3b70766))))) (q (q (q (q (w 0x19c20e0c4630382 0x11840b0812b011a 0x10e421d8178811b 0xffe100852482c3) (w 0xe2207c34b0ebd 0xfc406981c10666 0x75c28141c187de 0xe6e1cd85808837)) (q (w 0xede1db83b306e5 0xe6e06a839b0eed 0x15f2182c305052d 0x7ac00644438792) (w 0x184107830483d7 0xd2c22f445780ce 0xbf420c434b89fe 0x5c4280808c88b7))) (q (q (w 0x23621d820d001a 0x14220b8c4f90945 0x11761e4846f115e 0x4c00a82110d65) (w 0xfd421e83848423 0x108c27d837504aa 0x108c212800e84ab 0xaac1db8358870b)) (q (w 0x67c07343b78626 0x39610480e481cf 0x1ac21e0c4ff0781 0x42419883f50666) (w 0x6b414a44238aba 0xaf6100821f057a 0xaa2212c11d061d 0x83c12a831d070a)))) (q (q (q (w 0x13d421b83a103a2 0x4fc38341d18ee6 0x9562fb8447002e 0x1d12154c0170e6d) (w 0x12bc3a5431d802e 0x110a1c2c73f0e6e 0x1d1439b874b08da 0xe860b187290e5e)) (q (w 0xb161ec843b0589 0x81c27f83570149 0x116c11786d105f6 0x8be21c834a814b) (w 0x7d428d81b905e1 0xeac1d9846502ce 0x7d603280d507ea 0x1fc423a82550cb1))) (q (q (w 0x1cdc3a586ff070a 0xb1212ac7290e7e 0x9a162c3ef0eee 0xe4c0974027841a) (w 0x10ec22783590aba 0x3a013c0270a4a 0x952007c439081e 0x157c01e412f802e)) (q (w 0x5c0058248807b 0x926152876e8017 0x15b212ac08b0ab9 0x140420c855705e6) (w 0xbce00b83a085e3 0xccc28342fb89aa 0xcc41fa80150872 0xd2e03481090606))))))) (q (q (q (q (q (q (w 0x1ac033883105b1 0x110c3a5435787de 0x5c394872f0e8a 0x1d14236873686b3) (w 0x52a1d0c0170e52 0xfd418980bd0456 0x1cdc311874a8297 0x4cc00b87290e8a)) (q (w 0x10ec0cfc19f0376 0x52e266814b07b2 0x39e008867501cd 0xc4c032843b07b1) (w 0x3c338814b01ce 0xbd418a83190636 0x155c26682f10ada 0x108a007c55d05aa))) (q (q (w 0xbd407e40e780d2 0x101c1d482f10ada 0x155c02184370c62 0x3f6021808b09ea) (w 0x9c00684ff0fd9 0x1ddc06982ab02f2 0x107c1f883ef08b6 0x9e20f8254801b)) (q (w 0x9c22a826503f9 0xfbc1f8832f001a 0xbec3f6400d883e 0x34203841f07ee) (w 0xd3c056819e804f 0xbd418a831b0796 0xfdc07f83870ada 0x107c17884cd0c62)))) (q (q (q (w 0x13541ac40ad880e 0x101c0b18027015a 0x36234800d07ee 0x1fb433884070589) (w 0x9e20f845b0ef2 0xfc40e080d30119 0xfdc20382f2811b 0x13fc1cd8161011a)) (q (w 0x3420f802709aa 0xbc42038356804f 0x23620f80e70796 0xebc1fb800f0c61) (w 0x234117814d0116 0x3420f80ff01ce 0x80c134400d804e 0xe41d880550a4a))) (q (q (w 0x41c0b08797069a 0xfc419782d901a2 0x34013841f07de 0x341fb82fa801f) (w 0x4ba006c00f080e 0x10140fa82bd08fe 0xfc418b801107ee 0x1eac09284e10166)) (q (w 0x1de41e5834f07b6 0xf420f845b014a 0x22a007c00d09d6 0x3fc20f83ef065e) (w 0x46006800f09d6 0xd3419880910a49 0x2a4204841f08ce 0xdec1a2402781fe))))) (q (q (q (q (w 0x1014013843908a2 0xf042c383b68073 0x23620f806b069e 0x6e40f8825b0015) (w 0x7340b0851b036e 0x7ec01380390602 0xf404683cb0152 0x101431883870ac6)) (q (w 0x3427580ff0022 0xd2a005c41f001e 0x2c03380e708fe 0x107c00684eb01fe) (w 0x35c0a680fc8017 0x2c20f804303a2 0x3e0458042801b 0x1bfc39080190e0d))) (q (q (w 0x88c00b87370e96 0x146c354830308fe 0x5540d581790796 0xb2c0fd849d031e) (w 0xfdc2048631080a 0x35c27a814d001e 0x107c1cb804303a2 0x342b1843701da)) (q (w 0x1da005c00b000e 0xfac375400d85fa 0x11cc37e400f849a 0x662b185568023) (w 0x1632013c8af0af1 0xa741864039853a 0xf603a85650b1a 0x1d635786fb0dfd)))) (q (q (q (w 0x1d43a280110e69 0x1d60d6819a8023 0x6203bc43b0cdd 0x4ac0b3401989d6) (w 0x2360ac81348117 0x1bc2048c78b00b1 0x6dc02b40a584a2 0x804114868d0146)) (q (w 0xbe017840a8153 0xe2056c3cf0461 0x226c45e4039853e 0x3460ea84628167) (w 0x10d2036c06d0a89 0x12d442440d7823e 0x3b618181be81cf 0x3f61e483fb0af9))) (q (q (w 0x3fe2148427037d 0x17a083c13d0945 0x496136835d05a6 0xc8a097c1ab03f1) (w 0x11fc0b3414b886e 0x55621b88a0829b 0x56627784ed037d 0x5860af847f02a9)) (q (w 0x130428d838d0295 0x117a0a5c4e300a6 0x18c0df4163892a 0x5d2030c06100ca) (w 0x1d12031c47f03ee 0x44441a406589ae 0x5e617481be82eb 0x63e27b84f9037d)))))) (q (q (q (q (q (w 0x58a0cfc2e9051d 0x58e21b839306f2 0x10dc27a81070051 0xfec4128848820f) (w 0x6b61e480d68357 0xa5414781090611 0x1a403583068213 0x6de27b852080d7)) (q (w 0x16320e0c2010529 0x9120e8c5730676 0x6fa080c1030202 0x722081c4e709d2) (w 0x11fc42287d3013e 0x83c030409f82be 0x7561e381ac8393 0x6b408f83df0865))) (q (q (w 0x80c102806083e3 0x47c12881d483eb 0x7e62c181ac83ab 0x6fa068c0d108bd) (w 0x1820fec55b05ea 0x1eec44540938126 0xd8c361420f9086 0x81408d80d08447)) (q (w 0x13f40df40d183fe 0x9c237411b89f6 0x9e23d81e5094e 0xb42102c2ff037d) (w 0x89607781b5044a 0xcfa115c34d0d61 0x342028c05300a2 0x1192029c5230406)))) (q (q (q (w 0x1f2433140d182b2 0x80e1fd82af0fd6 0x14c2117c7cd0429 0x14fa118c543081a) (w 0x8c4161804f05a6 0x10dc32b8106809f 0x72610681c8820f 0x5de0bb804700c1)) (q (w 0x83635486b300c1 0x362126c2d70d91 0x20403040138026 0x36610580608103) (w 0x18206ac0d500c1 0x33c03040af815e 0x32e0658060819f 0x362030c0a100c1))) (q (q (w 0x13d440440a18412 0x826067845681b3 0x222083c4f5020d 0x742044c4390876) (w 0x82e22384450272 0x131a12ac0950125 0x1492017c231005e 0x1adc030423183ea)) (q (w 0x149421c806084b7 0x1fa072c1ff01ca 0x1fe216842f0706 0x6fa132c0170709) (w 0x282134c2ed05de 0x14bc132429d869a 0x5941eb884c84cb 0x8d629182348557))))) (q (q (q (q (w 0xabe23f815f08c9 0x2bc11d843908cd 0x13ac3bc42c386e6 0x816102855a858b) (w 0x1da216cc4370ca9 0x75c11f42e9896a 0x2740008084847f 0x6940e185748003)) (q (w 0x10c2042c5090a1e 0x105c2fa409d882e 0x206403983290692 0x18641ad88630062) (w 0x20a432c865d0442 0xc601d83c907f6 0xfec299841501c1 0x1de030807680e7))) (q (q (w 0x38621c843b00c1 0x148c21d843900ed 0x5ae04a816a80ef 0xa3c17c82f7037d) (w 0xbb60ff81528443 0xbbe1e184130859 0x2102178c0170dbd 0x1e741528537002e)) (q (w 0x5c39642f38016 0x1aec348875c85eb 0xaa625a82a885f7 0xc74181c79d00f2) (w 0x168c2e280008613 0x1bfc2bb859304ba 0x6a439b81610562 0xbcc17885d5002e)))) (q (q (q (w 0xe24184801d042a 0xa9410d853701c6 0x1e413284830b9a 0xd41ed40018f3a) (w 0x9bc0af8062803b 0x5841c240358352 0x14bc0d4885f0dfe 0x1e7417980790002)) (q (w 0x600b83030e8a 0xd9c05f841707d1 0x2ac2e385fb0b2a 0x54a031c1a5010a) (w 0x15a03cc1ff058e 0xac2cb40858196 0x42200dc2f10036 0xae03380690442))) (q (q (w 0x33c064836d00ad 0x10a05fc1970322 0x1aea064c2ff09a6 0x72c0974109802e) (w 0x54e1328532825f 0x16320cbc2f11001 0xbc42c941cb85e2 0x88617885768437)) (q (w 0xac617881090b29 0xbce08482f10eb5 0xa181c1090ed5 0x4243f040038212) (w 0x42417883808613 0x424178804c861b 0x4241788564809b 0xc5617885748627)))))))) (q (q (q (q (q (q (q (w 0x17201ec1090079 0x74202ec2f10212 0xe20e8c2f10212 0x424105403985e2) (w 0x424111420b85e2 0xbc403f422385e2 0xbc417d407f8212 0x424178806285f7)) (q (w 0x426158819680c7 0x1092178c303032d 0x202c39b4317855a 0x19439f43198e96) (w 0x6fc17c830480cb 0x45c1894305840e 0x3b618080ec8637 0x6ee2a281bb05a5))) (q (q (w 0x7c2119c1430465 0x129c22e41f18792 0x1034145430188f6 0xca62e182f28647) (w 0x182045c1cf0115 0x33c14843318232 0xd840c082f0819f 0xee409d433b86ca)) (q (w 0xd3c16183da8277 0xf6a19fc0ed0587 0x6fc3c58059053a 0x16627f8501021e) (w 0x16602c833f0ab9 0x81205bc0b701fd 0x43e41d86ab01fe 0x8161cf83a30af9)))) (q (q (q (w 0xfe24e803f0a39 0xed424f82870a81 0x6fc27884bf0efa 0x1a12143c2ff05fa) (w 0x7ec041429d8d12 0x6fc088859c8107 0x20e19181e10106 0x3b40f0c2830ef9)) (q (w 0xae414e883d0106 0x1e8c16981b30646 0x7ee00b871a8107 0x832141c3090865) (w 0x138c28d420d83ea 0xae600582f4853b 0x72a141c88f0505 0xb9c0bc42fd8976))) (q (q (w 0xda40c4808482f3 0x6540c880bf037e 0x4441de81be810b 0xd3c06840bf83ae) (w 0x3fc279867281a3 0x70200cc5630032 0x12641da83b3003a 0x68a00ec43f087a)) (q (w 0x1e9405080b10f3e 0x57c0db82690fee 0x1ea40fe4189886e 0x3fa0e0c5610cee) (w 0xa1c2ac41d78cee 0x2320fec4e50abe 0x1b9c122408d8876 0x10ec21c8209015e))))) (q (q (q (q (w 0x9a610386550ee6 0x85a02dc43f00b5 0x10bc0cb80e3055a 0x136c0ef40e39106) (w 0xd941b082f083bf 0x45c170830e850f 0x125c065829485cf 0xafc05440cb887a)) (q (w 0x32e29180ca8153 0x4b6045812d0525 0x654004816302e1 0xca40c34171886e) (w 0x1d60938074830f 0xc6a093c0e10a49 0x2dc02c4293823a 0x7060eb81c080b3))) (q (q (w 0x85a0ebc3bf0b15 0x7642e780bd04aa 0x1c84445829b0bc6 0x19405782af01be) (w 0x153421b843b0872 0x1cbc20a87250a46 0x314060828681bf 0x95634887210e7e)) (q (w 0x21624e80850935 0x1c92067c1c9019d 0x296129871b014a 0x662129c03b03d1) (w 0x140ccc5590722 0x139407b8541098e 0x3de25f855f03fa 0x16bc21e87dd0c69)))) (q (q (q (w 0xb440d981af03c2 0x7f4272800b01e2 0x157c3b880f7097e 0xb240cc807081e3) (w 0x12fc3b883cd01e2 0x3c627281fd0abe 0x3de00b80190e49 0x10dc3eb81710ce1)) (q (w 0x2c3bc810f0a2a 0x1f5c0df410f89ca 0x1bc20b8c43702e2 0x1cbc3a587210d92) (w 0x6be14683d08333 0x58c0aa813d03cd 0x130c08780070a2a 0x8c4383410f8016))) (q (q (w 0x1e9c32c85cf1086 0x1cdc39088410dfe 0x4d419980170e96 0x3c407b800b0052) (w 0x3c608780d9086e 0x59c07f88d10ab9 0x1541bc885908fe 0x3c409e81cf0256)) (q (w 0x139421b849d0016 0xa206cc10f01b2 0x1b840b886d1029a 0x16c004877901fe) (w 0x43c272800b01b2 0xa605181ae8017 0x59421c80af0489 0x27a06cc5230876)))))) (q (q (q (q (q (w 0x27e23f87c70a46 0xf6a078c3f505e9 0x2841a681a3017e 0x57c3e982430a46) (w 0x3de00b86fe817f 0x6da087c0170d21 0x10e40d1412b886e 0x15602a82bc826b)) (q (w 0xaa010c02103a1 0x944126402b833e 0x536226820a827b 0x18a018c47b0061) (w 0xdbc17a401f803e 0x58e1bb82f480c7 0xbd20b3c41d05e9 0x108417a417186ea))) (q (q (w 0x68e1b582f4833f 0xbd20d9c40705e9 0x33417a40d381a6 0x6de20482f4819b) (w 0xbd20e7c40505e9 0xfc417a40d581aa 0x7861f782f483a3 0x36a0fec3f305e9)) (q (w 0xf7400940db87ba 0x82e1ee842a8027 0x143a042c05b0109 0x57c068401f803e) (w 0xff418940d188fe 0x2440df423187f2 0x2dc455855d0832 0x1d1425387368123)))) (q (q (q (w 0x2dc16142438e7e 0x15c205bc0ed09fe 0x157c0b682bb0106 0x20e1218385094a) (w 0xcaa076c88b0de1 0x1341798339068e 0x12240c181850186 0x12cc0e5827d04fe)) (q (w 0x17bc442404d8962 0x93606182f2830b 0x2214128c3ed0396 0x42214ac5d90bda) (w 0x12141f480c30182 0x1bc215dc4dd09be 0x153433486190ff2 0x1d3420a872505b6))) (q (q (w 0xff412842bd8e5e 0x137426f84850576 0x1ca2128c5ef082a 0xff41f6827b009a) (w 0x17bc2ea849307ca 0x9442a686670c5a 0x1a4439f84b10966 0x1c9416d872f082a)) (q (w 0xa02026c0830e9a 0xfdc1f185450532 0x9440268489057a 0x12c434884a50baa) (w 0x1cbc1c2873f0966 0x20c3a6872505b6 0xa1401c824c809b 0x121414a803984fa))))) (q (q (q (q (w 0x153426e84df090e 0x1a4416d804d0cca 0x1c9439f84b30962 0x1cbc041874d082a) (w 0xc5c07a801a809b 0x16ac2f080b50176 0xf9200dc11f04b2 0x17342f78217112e)) (q (w 0x1c1c37882590036 0x2bc049809501c2 0x81c32a84390876 0x1d3420a87250352) (w 0x1bfa00dc0bd0e5e 0x91c0de8899013e 0x129400d409f8e0e 0x161410e80448037))) (q (q (w 0xf94303860b0b9e 0xff408e82ad01ba 0x1c1c04f85c7032e 0xb5417083bb061a) (w 0x129c34880bd0036 0x1c9412184b30962 0x134390872f082a 0x137c26e84d5070a)) (q (w 0x1cfc24280830e9a 0x2d62a4874c8037 0xc3a06ec3fd00fd 0x151402f8299013e) (w 0xbcc08b807f07ee 0x161430980dd0396 0x1a44252860b0bde 0xfb439784150e4a)))) (q (q (q (w 0x137c242801b016a 0x12cc25884d509ba 0x1d3420a873f0486 0x134390872f0106) (w 0x27c2cf401b870a 0xb8408b81590a9a 0x72c14c82f301e6 0xfdc1fe854500be)) (q (w 0x27e20a87250d22 0x1534334861900fd 0x1cbc3a684150d22 0x3640cd40b58e4a) (w 0x195414b884f0876 0x184c2f783e7017a 0xb54144820700fe 0x1a44252809f016a))) (q (q (w 0x1cfc12184b30962 0x20c3a684150e4a 0xe1402687210e5e 0x47408b810880ff) (w 0x1fe00d807e813f 0x10ec06c8209037d 0x6a432a83430872 0x20c03f839d016b)) (q (w 0x225203fc04d0e42 0x34437f86f103ba 0xb7c0d480b500d2 0x153433585850e9a) (w 0x1c8400d807f05be 0x90c3978415009a 0x6e39280830e9a 0x198c03480d10dfd))))))) (q (q (q (q (q (q (w 0x178c2e781a9016a 0x136383872f10ae 0x10e40b380d50609 0x1954134843b01b2) (w 0x1c9402682d50512 0x151414c805f0de2 0x98c37f404d8366 0xf4c37881d9055e)) (q (w 0x2f408581590352 0xf4419781e103fa 0xb6c0d985450532 0x1a63a687250e42) (w 0x1fe0f0824f03f9 0x8d412080e104ed 0xaac0b2884d055e 0x6fc1ea83d3034e))) (q (q (w 0x1d341da819f02b2 0x1bd41a68330817b 0x2f40e882eb07b6 0x151403480ef00fe) (w 0x6c02680698366 0xe140418243094a 0x6c0b683848037 0x974378401b8486)) (q (w 0x4fc01a86fe809b 0x59c0df40358266 0x4d40574083833e 0x1ac058823f03d6) (w 0x1e143e0847f02be 0x19c03a802a817b 0x6e00d87368057 0x242033c1c5030d)))) (q (q (q (w 0xf8413f4075816e 0x640d440918866 0x36612586f0816f 0x37621c834d0669) (w 0xac417d8099032d 0x36438340ef8d22 0x1fba007c1fb001e 0x10f424d40d98876)) (q (w 0x84c06a40f382c6 0x182079c0cd01e6 0x3aa07ac1f50d8a 0x6e40f081d10efe) (w 0x1832075c53f0a86 0x224a084c4030442 0x15ac1638071071e 0x10440f081d101d6))) (q (q (w 0x123a038c1b30a8e 0x6c348848d0676 0x105c17940eb8906 0x2b406d80928217) (w 0x1bfc1198177015e 0xf44378834104c6 0xb0400282cf05a6 0x91c0e98229036a)) (q (w 0x734183409383fe 0x11c1208173021a 0x8dc183404782ae 0x3e411e40ad8476) (w 0x1bfc0ff80b1015a 0x1bfc12382250f82 0x29404986f104c6 0x8fc09a40ad8e4a))))) (q (q (q (q (w 0x1f0407c823d00d6 0x7fc12380ad01ea 0x24c37882630dfe 0x982056c725014a) (w 0xac00940db859a 0x89c03680f5078a 0x2b416081250252 0x98c37f80db05a6)) (q (w 0x24c05186f10066 0x29439281ff048e 0x28c145856a8027 0x91c11485430a8a) (w 0x182015c0a503fe 0x89403f80470346 0x56c041406183fe 0xd0405781e10482))) (q (q (w 0x1841e88233065e 0xcc01582c1000a 0x6cc05281ff048e 0x91c009852500ee) (w 0x1d2009c0a503fe 0x4e052801303fe 0x11a015c1030c69 0x4a023c1ff0286)) (q (w 0x3841cc4013802e 0xa3c29281b100ae 0x1c84160820100be 0x1c6c39282d505ae) (w 0x69c3a6810500a2 0xf2431d858a80a3 0x1cbc3a287290742 0x18640f8868e80c3)))) (q (q (q (w 0x162c31b863f0c5a 0x1a6407083d080ff 0x1b5c192855c8127 0x95c24040ad81fe) (w 0x7d4115834d015a 0x135404985250402 0x151439483a100fe 0xae400d87370e4a)) (q (w 0x1cbc08287450e7e 0x24e0d3874d0de2 0x18641e4809103a9 0x17842f387290baa) (w 0xa64160830f0e42 0x1c6c00980510126 0x1d3408287450572 0x1c94378811f034e))) (q (q (w 0x179428740518e5e 0x3041798313007a 0x49c025403d8186 0x122c1f4404b8402) (w 0x111419e8039007a 0xe2a01cc4d909b6 0x105c1118313067a 0xb5c0ea8039053e)) (q (w 0x1bfc0a3804b0e42 0x7942fb85d50bde 0x184c30b84db09b2 0x6b403f81f90c2a) (w 0x4c39483a10792 0x1cdc38d87250d22 0x1d1439f82b90036 0x1cbc0d3874d020a)))))) (q (q (q (q (q (w 0x14416981a107ee 0x4140d440398de2 0x50c0658524807b 0x2a40518275043e) (w 0x80402f806d098a 0xcb4083404b8582 0x28c1e8828d065e 0x242028c06d0a8a)) (q (w 0x17842f385d50c32 0x14414c830f03aa 0x47c3a287290792 0x1c6c16b872f0de2) (w 0x4c02582b90e42 0xe4017856b0e4a 0x7424f404b807a 0x6441ff811b037e))) (q (q (w 0x3610080c9001a 0x76359825b0459 0x10c3d5834d02e9 0x63407f801d03ea) (w 0x1bfc0ed81470376 0x18742c286c70622 0xb5c08f8729035a 0x1bc43a2800d0e42)) (q (w 0xb4c29d85390e36 0x1c94009804b07ee 0xe4017856b0e5e 0x54012400d807a) (w 0x28c014822d0452 0x7fc2a284cb0516 0x6040cb4015801a 0x137c13e80c30562)))) (q (q (q (w 0x10540c2854d03b2 0x198430c808700d2 0x17842ef85e70baa 0xdf426482db10f6) (w 0xa6416080050e42 0x1a440098729002a 0x1cbc39286f1023e 0x1639f81050e9a)) (q (w 0x1d4002856b0a85 0x1c200ac00d03fe 0x177c33087e7082a 0x1c8414c806510f6) (w 0x7403a874c803b 0x1c9400980150582 0x1bc4397800d03fe 0x2544114005800a))) (q (q (w 0x18542fb85ad0176 0x1ca401d8475085e 0x1d3420a86f10e5e 0x1c94378811f020a) (w 0x1cdc13086ff0e5e 0xfdc0d982d3059a 0x340ff801b000a 0x7e439440138026)) (q (w 0x98400886ff03ca 0xb3437880130e8a 0x1cbc1fb800d05a6 0x1f44392801b000a) (w 0x742002c017001a 0x361e881fd10b6 0x4e1e8832f03f9 0x5607980d30205))))) (q (q (q (q (w 0xf4200ec06303fa 0x7440f086f5065e 0x10bc4418108804b 0x12fc03181488053) (w 0x13c0ca856b0056 0xd4c222402b8366 0x5c05a402f86aa 0x67c041802b02ce)) (q (w 0xae00281b3004a 0xbdc17c80af0ddd 0xe632a82690872 0x53c31485c101f5) (w 0x90423a803b1026 0x1c1c39282770dfe 0x194030403d8de2 0x34401e40438036))) (q (q (w 0xe4057802d0416 0x81c00d84390876 0x47c02181a90caa 0x1439487250de2) (w 0x5c39784150e6e 0xb640d4402b8056 0xda015c1510056 0xa2016c437026a)) (q (w 0x186415382150282 0x222c2f185e70b9e 0x1cbc12c811f0536 0x1c9438387370e42) (w 0x104400b86f10d22 0x1429781b3004a 0x57c01640258056 0x18640bd80e28053)))) (q (q (q (w 0x179c18685f70b9e 0x47c44580c30bc6 0x1a4439f86f103b2 0x1c9439082db0536) (w 0x1bc2016c72f082a 0x1c8401486ff041e 0x37c088820a8053 0x2bc1a786f1048a)) (q (w 0x1f1c06c84650142 0x3e423486ff026a 0xa400d802d0d26 0xb6c383854d09aa) (w 0x1c8439781a9082a 0x3b2014c0050e4a 0x1c94014866b0b0a 0x1439787210e0e))) (q (q (w 0x96437840298e52 0x1c1c39b8029005b 0x1401280170e4a 0x4da012c1510056) (w 0x81c03a4029896e 0xe61fe88c68057 0x10cc01ec1cb0215 0x23c29240438072)) (q (w 0x116422980ff07b6 0x76c0b9817d02ba 0x10c30b87890af2 0xa4223817b0266) (w 0x136426d811f0792 0x8c2021c2b900fe 0x6b42198579082e 0x189c3dc86190c6e))))))))) (q (q (q (q (q (q (q (w 0x135426c87790086 0x1bc4139811f00fe 0xf2434882b90066 0x1c9439480270dfe) (w 0x6c1d0802b0242 0x1d1439b80050e7e 0x5c39780250d4e 0x12040ae813a804f)) (q (w 0x7243bc822b026a 0x1a9c015877309ea 0x10cc1fe803c8057 0x9a01ec09f086a) (w 0x166a013c0250056 0xbcc01081cb07f2 0x60c075830909b2 0x1a4400d873f04aa))) (q (q (w 0x30406280c30c5a 0x14e40d740218e42 0x13d421b8211093a 0x1cbc39b8021000e) (w 0xb5c13e817f03c6 0x1c8414d82b90e36 0x48400b8725004e 0x862ea8005004a)) (q (w 0x3fc015c1ef0729 0x1674275847f0f86 0x843a240438abe 0x25442186ff0086) (w 0x85409c8141042e 0x1c84392829b0b9a 0x48400b8737004e 0x9402c8005004a)))) (q (q (q (w 0xb5c42b86f08043 0x842f0829b0e36 0x48439280270e42 0x16400b872f000a) (w 0x1640074021804a 0x140128021004f 0x8600b873e800b 0xfa012c06b0835)) (q (w 0x70c02e404388fe 0x13e0d283148097 0x14600281890351 0x112410c816b0859) (w 0x16fc3dc85cd0c32 0x118c0a7816f0b76 0x1ca424083c90076 0x4fc008872f0e8a))) (q (q (w 0x1bfc378825d0e6e 0x104411c83da8023 0xd34240801108c6 0x1c1c21b8773006e) (w 0x460d48051002e 0x28405780890261 0xcdc1af80dd07a2 0x111424682d3033a)) (q (w 0x17dc31681f303da 0x4cc31c863702e6 0xe8401981d70b16 0x9bc01180bf0e52) (w 0x1d1400281a701f2 0x1cfc032801b0e5e 0x1cdc00881690e9a 0xcc3ca4037802e))))) (q (q (q (q (w 0x704002405184de 0xe840eb872880bb 0x62403281330036 0xdc0d4874d00f2) (w 0x143a2872f00ba 0x14201bc0170e6e 0x140fb80b708fe 0x17240f44037806e)) (q (w 0x17e23a872880a3 0x1ca2030c16d0009 0x44032873f0602 0x1d3403087450e5e) (w 0x1cdc01b86ff00ba 0x3a2008c0170e0e 0x1402e81a901ca 0x11fc3f140058022))) (q (q (w 0xb2c00a401183ee 0xcc0084015819a 0x52c1d687d48023 0x1294132829d09c6) (w 0x137409c8066806f 0x1763c1844b0922 0x126c1d2818b007d 0x99421b84e3093a)) (q (w 0x404089403f894a 0x34c058819f05f2 0xac0df4061840e 0x57c030815901a2) (w 0xe9424d402b88fe 0xec02840618a2e 0x1460b880f08077 0x760e784c10039)))) (q (q (q (w 0x15c0b181b703f9 0xa8414881910392 0x7600e8015056e 0xa94200809b05b9) (w 0x19e25e82fc80c7 0x25c0a085f70299 0x14d403e80b30cb2 0xa94348806300ce)) (q (w 0x143a587070e42 0x5e40b3805080c7 0x15b200ac01d002a 0x143a5401d800a) (w 0x19e002856880a3 0x48a034c0050acd 0x1418c406b800a 0x16002819880db))) (q (q (w 0xde0fb847f006d 0x4fc37880630075 0x1cbc25e80370dfe 0x1ca439b85050616) (w 0x1c1c39080010b76 0x2ca01dc01700a2 0x1c84152803b006a 0x5c39b870700a2)) (q (w 0x1b840bc80ce8077 0x4b4233812b026a 0x8ba031c437028a 0x1bfc09f80630532) (w 0xdc02d8009010a 0x138c21b8737094a 0xde397805107f6 0x19642fb8035088d)))))) (q (q (q (q (q (w 0xec00a80371092 0x1cdc397870700a2 0x94c3784015802e 0xc2c00b80110dfe) (w 0x86c2e587290a0a 0xacc2e0865b06e2 0x1af405986290eea 0x1cfc1bf81a9006a)) (q (w 0x14434880150036 0x5c39787070e6e 0xd600881a8802b 0x5401a805f0dfd) (w 0x1ca200ac0170e6e 0x6a40c480650b16 0x435086370dfe 0x1443a284b50e9a))) (q (q (w 0x1c8401181a8806f 0xee39b872f006e 0xa3c03d812f0641 0x64c1728207028a) (w 0x1bfc09f80b30532 0x1c1c01b87210076 0x12d4034874d0e5e 0x14439b80150e8a)) (q (w 0x5600a83a1002e 0x126c03083a50085 0x2627184370012 0x12437f81610325) (w 0x1c940288009094a 0x403687210e7e 0x639b80510f3a 0x14437f803f0091)))) (q (q (q (w 0x172201bc7250e6e 0x26c02285f7029a 0xdfc08f80970cb2 0x1cfc37887610d3e) (w 0xdc0b481610036 0x1cdc00085e10352 0x1c943a6872f0e0e 0x19c00b80510546)) (q (w 0x6a000c505002a 0x64a004c4a50012 0x11a40aa805f01f2 0x174143802a806f) (w 0x215c452809b0e42 0x50409c86f11102 0x85417386ff0882 0x173c31785850cc6))) (q (q (w 0x196432d865f0bee 0x6c39f87610d3e 0x1a4400081a9006e 0x1d3439787070e6e) (w 0x5c02882a30e4a 0xa0a000c01500ce 0x47c42b854b05be 0x1a7c10a81410de2)) (q (w 0x173c30c858505ce 0x1d8c32c865d0cbe 0xa8c0008745096a 0x1a443a680150e4a) (w 0x1cbc383873700a2 0xce400f4001802e 0x6aa00ac3c90052 0x7e1fd8759040a))))) (q (q (q (q (w 0x162c2bc81c30029 0x196c3c483fb0d46 0x17dc22386530bd6 0x1ca425a80e70cb2) (w 0x17dc3c48813003e 0x12d407386590cb6 0x1c1c241800b0e8a 0x5618580510572)) (q (w 0x171c34f80990605 0x136c18a80ab0566 0x162c2bc80290672 0x1a4400c87450e52) (w 0x14439f837f0616 0x111c09c8813088a 0x1e2438380150036 0x54c32c865b0bee))) (q (q (w 0xae41fd8737002a 0x5c39780510002 0x2c00e8006802b 0x171c1338196800f) (w 0x11fc11580810606 0x7628284eb011a 0x15e4149809d01dd 0x1d1400f81df0792)) (q (w 0x1ca43408339003a 0x80c37f82dd0d22 0x1e2411781390282 0x161432e86190cb6) (w 0x6c222873f0cbe 0xfec3f586590bee 0x1c028872f0572 0x1cdc00a87250546)))) (q (q (q (w 0x5c02880010e0e 0x5600583a0800f 0x1200fc0190741 0xf2002c72105ae) (w 0x12341d383510b22 0xa630c83650b1e 0x1041b085b1018d 0xe15c801d0006)) (q (w 0xa424681c70921 0x1413c800306ca 0x8ac04080590e36 0x1ca41d084eb011a) (w 0x1bfc0a081390882 0xa8c101822f05ba 0x17ac2c2801f0e4a 0x194c32e865f0c5e))) (q (q (w 0x6c39f81530cb6 0x1a440038469002a 0xae41fd87070e6e 0x5c39780510002) (w 0xe17288168003 0x160db81cf00ad 0x3dc003c04d0e0d 0x5c000800f0022)) (q (w 0x1c9401687068023 0x460008011002e 0x922003c25f000d 0x8c0c4872100ca) (w 0xe841e480070dfe 0x400787070e52 0x1d1439b84b50e5e 0x5c3a680510022))))))) (q (q (q (q (q (w 0x1c0138000800f 0x1c940168000800f 0x600380170e0e 0x22c0f340078fa2) (w 0x4d4115816308fe 0x10dc00386b7041a 0x2007c00109c6 0x11c0574011863e)) (q (w 0x57c3e081350066 0x200ac00104da 0xad4000401d817a 0x8e1008000803f) (w 0x2013c1ff0001 0x9c4000402984d6 0xb63c280008057 0x2019c7c10001))) (q (q (w 0x1540004037864e 0xf602980008077 0x2020c0770001 0x464000404385da) (w 0x11e0708000808b 0x1492000c1270001 0x1400940498046 0x1ec01540058076)) (q (w 0xc03780428027 0x3540024003803e 0x12400080450872 0x35400640018046) (w 0x4402280470872 0x5140098002800b 0x6a001c01f05ca 0x29409e85b7001e)))) (q (q (q (w 0xd4392801d0e36 0x1cbc390874d0de2 0x42006c06b002e 0x6a400680290082) (w 0x98c01f85b6801f 0x1bfc007872500ce 0x1d34378872f001a 0x3600b806b0e42)) (q (w 0x21241fd841510e1 0x19c3a680090002 0x340018725023e 0x5c035872f0de2) (w 0x35401d80568003 0x11c21c81cf036e 0x1c0248045000a 0x600081a88007))) (q (q (w 0x64000400580b2 0x116c05386ee800f 0x10bc01784110172 0x1864162872901ae) (w 0x196432e85f70b5a 0x4f408f88490e42 0x1bc439b872f07f6 0x4005801b0572)) (q (w 0x1c05287250e36 0x1140358017000a 0x1aa002c31d0003 0xb2003c0050552) (w 0x52004c0170686 0xb4086818f0312 0x22005c1a90066 0x2c0d4815f0256))))) (q (q (q (q (w 0xbbc08a804a8013 0x1e2430c84350af2 0xfec32d865d0de2 0x1cbc07383c901fa) (w 0xae42a380070906 0x241d087290e6e 0x400b806b000a 0x2401e87728013)) (q (w 0x2600080090902 0xdc31b400b8042 0x1ca41d083c9113e 0x9c3a680650e5e) (w 0x2c03580290e6e 0x2400b8001000a 0xb40128014801b 0x196c3c482e30dfe))) (q (q (w 0x194006872505d2 0x2439b87210e9a 0x2c00280170002 0xe8407e400980d6) (w 0x22006c72f0e52 0x1cc39440038006 0x1ac00380170e5e 0x5c001874d000a)) (q (w 0x1cba001c2b90352 0x1ac001873701ce 0x13a004c017000a 0xf2401885790072) (w 0x1bc439486810e5e 0x4600083a0801f 0x1864008800f0d79 0x196c32e85f70f12)))) (q (q (w 0x1cdc18580090cb2 0xc08784db09b2 0x2c0358005000e 0x6b43784009802e) (w 0x212c1fd865d0c32 0xc0358005002e 0x5c394872f0016 0x3400b80090e4a)) (q (w 0x1400b80030002 0x700d6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  intro h58 h59 h64 h106 h107 h108 h114 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2251 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2252 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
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
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1249 121),Z2345,Z3677⟩,⟨Z368,(R Z1452 u61 61),(R (R (R Z2699 u100 100) u114 114) u124 124),Z3912⟩,⟨(R u71 Z717 71),Z1578,(R u115 Z2850 115),Z4047⟩,⟨Z1013,(R u6 Z1920 6),Z3335,Z1013⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1307,(R u107 Z2421 107),Z3776⟩,⟨(R u106 Z457 106),Z1485,(R Z2751 u125 125),Z3946⟩,⟨(R (R Z787 u76 76) u112 112),Z1637,Z2911,(R Z4087 u124 124)⟩,⟨Z1057,(R u7 Z1967 7),Z3415,Z1057⟩⟩,⟨⟨(R u6 Z262 6),(R Z1372 u123 123),Z2557,Z3854⟩,⟨Z590,Z1514,Z2782,Z3977⟩,⟨Z863,(R u106 Z1724 106),(R (R Z3206 u122 122) u125 125),Z4160⟩,⟨(R u7 Z1118 7),Z2016,Z3515,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z308 71),Z1391,(R (R u115 Z2642 115) u123 123),Z3880⟩,⟨(R u6 Z650 6),Z1544,(R Z2832 u51 51),(R Z4010 u124 124)⟩,⟨(R u115 Z937 115),Z1860,Z3294,(R u115 Z937 115)⟩,⟨Z1174,Z2280,Z3615,Z1174⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1257 121),(R u106 Z2362 106),Z3739⟩,⟨(R u65 Z396 65),Z1457,Z2710,(R Z3924 u112 112)⟩,⟨(R u71 Z726 71),Z1585,(R Z2880 u64 64),Z4062⟩,⟨(R Z1027 u5 5),(R u6 Z1925 6),Z3353,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1318 u122 122),(R u107 Z2427 107),Z3783⟩,⟨Z477,Z1491,Z2755,Z3952⟩,⟨(R u65 Z828 65),(R u1 Z1644 1),(R u59 (R u57 Z3003 57) 59),(R (R Z4110 u100 100) u124 124)⟩,⟨(R u6 Z1074 6),(R u7 Z1978 7),Z3425,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z273 70),Z1376,(R (R Z2565 u49 49) u58 58),Z3862⟩,⟨Z609,Z1522,Z2793,Z3984⟩,⟨(R Z894 u114 114),(R (R Z1772 u43 43) u51 51),(R u59 Z3229 59),Z4164⟩,⟨(R u7 Z1127 7),Z2028,Z3546,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z312 71),Z1395,Z2647,Z3885⟩,⟨(R u70 Z664 70),Z1563,Z2836,(R Z4015 u76 76)⟩,⟨Z951,Z1881,(R (R Z3313 u112 112) u124 124),Z951⟩,⟨Z1186,(R Z2300 u61 61),Z3619,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1263,Z2382,Z3757⟩,⟨(R u65 Z411 65),(R Z1477 u125 125),(R (R Z2725 u49 49) u61 61),(R Z3933 u124 124)⟩,⟨(R u71 Z732 71),(R Z1612 u64 64),Z2890,Z4068⟩,⟨Z1039,(R u70 Z1940 70),Z3376,Z1039⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1353,(R Z2459 u64 64),Z3820⟩,⟨(R u107 Z519 107),Z1499,Z2759,Z3962⟩,⟨Z840,(R u65 Z1676 65),Z3178,(R Z4146 u112 112)⟩,⟨(R u70 Z1093 70),(R u71 Z1994 71),Z3445,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z277 70),Z1381,(R u115 Z2623 115),Z3868⟩,⟨Z619,Z1528,(R Z2802 u114 114),Z3990⟩,⟨Z919,Z1805,Z3246,Z919⟩,⟨(R u71 Z1150 71),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3568,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1412,Z2661,Z3900⟩,⟨(R u70 Z679 70),Z1567,Z2840,(R (R Z4029 u76 76) u124 124)⟩,⟨Z977,Z1889,Z3318,Z977⟩,⟨Z1198,(R (R Z2325 u105 105) u125 125),Z3635,Z1198⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1293 u25 25) u58 58),Z2390,Z3762⟩,⟨Z427,Z1481,Z2745,Z3938⟩,⟨Z751,Z1620,Z2907,Z4073⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),Z3385,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1362,(R u121 (R u115 Z2528 115) 121),Z3828⟩,⟨(R Z552 u44 44),Z1510,Z2766,Z3972⟩,⟨Z854,Z1696,Z3198,(R Z4151 u114 114)⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),Z3505,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1387,(R u115 Z2630 115),Z3876⟩,⟨(R Z628 u69 69),Z1536,Z2809,(R Z4002 u114 114)⟩,⟨(R u115 Z928 115),(R Z1823 u44 44),(R (R Z3259 u123 123) u125 125),(R u115 Z928 115)⟩,⟨Z1158,(R u107 Z2214 107),Z3595,Z1158⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1428,Z2665,Z3906⟩,⟨(R u7 Z703 7),Z1572,(R u115 Z2845 115),Z4035⟩,⟨Z1001,(R Z1900 u69 69),Z3322,Z1001⟩,⟨Z1210,Z2331,Z3656,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1251 121),(R Z2354 u42 42),Z3733⟩,⟨(R u1 Z370 1),(R (R Z1453 u25 25) u61 61),Z2700,Z3914⟩,⟨(R u71 Z720 71),Z1579,Z2856,Z4048⟩,⟨Z1019,(R u6 Z1921 6),Z3337,Z1019⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1309,Z2422,Z3778⟩,⟨(R u106 Z466 106),Z1487,(R Z2752 u125 125),Z3948⟩,⟨Z792,Z1638,(R u121 Z2943 121),Z4089⟩,⟨(R u6 Z1067 6),(R u7 Z1974 7),Z3417,(R u6 Z1067 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1373 u123 123),Z2560,Z3859⟩,⟨Z596,Z1516,Z2783,Z3978⟩,⟨Z873,(R (R Z1742 u100 100) u114 114),(R (R Z3207 u122 122) u125 125),Z4161⟩,⟨(R u7 Z1120 7),Z2019,Z3519,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z309 71),Z1392,(R (R u115 Z2644 115) u123 123),Z3881⟩,⟨(R u6 Z651 6),Z1560,(R u115 Z2833 115),Z4012⟩,⟨(R u115 Z939 115),Z1866,Z3299,(R u115 Z939 115)⟩,⟨Z1178,Z2285,Z3616,Z1178⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1258 121),(R u106 Z2372 106),Z3741⟩,⟨(R u65 Z399 65),Z1459,Z2716,(R Z3926 u114 114)⟩,⟨(R u71 Z727 71),Z1587,(R Z2881 u64 64),Z4063⟩,⟨Z1032,Z1926,Z3372,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1319 u122 122),(R Z2432 u112 112),Z3801⟩,⟨(R Z500 u43 43),Z1492,Z2756,Z3954⟩,⟨(R u65 Z830 65),(R (R Z1661 u41 41) u49 49),(R u59 (R u57 Z3012 57) 59),(R Z4112 u100 100)⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),Z3433,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z274 70),Z1378,(R (R Z2566 u49 49) u58 58),Z3863⟩,⟨Z612,Z1523,Z2794,Z3985⟩,⟨(R Z895 u114 114),(R u115 Z1784 115),(R u59 Z3230 59),(R Z4165 u124 124)⟩,⟨(R u71 Z1139 71),(R (R Z2059 u100 100) u112 112),Z3550,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1402,Z2658,Z3886⟩,⟨(R u70 Z667 70),Z1564,(R u115 Z2837 115),(R Z4016 u76 76)⟩,⟨Z963,Z1883,(R (R Z3315 u112 112) u124 124),Z963⟩,⟨Z1187,(R (R Z2301 u41 41) u61 61),Z3620,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1269,Z2384,Z3759⟩,⟨(R Z417 u105 105),(R Z1478 u125 125),(R (R Z2726 u49 49) u61 61),(R Z3934 u124 124)⟩,⟨Z735,(R Z1613 u64 64),Z2892,(R Z4069 u112 112)⟩,⟨Z1043,(R u70 Z1941 70),Z3378,Z1043⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1354,(R (R Z2460 u44 44) u64 64),Z3823⟩,⟨(R Z521 u76 76),Z1500,Z2760,(R Z3964 u112 112)⟩,⟨Z845,(R u65 Z1679 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4148 u114 114)⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),Z3498,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1382,(R u115 Z2624 115),Z3873⟩,⟨Z622,Z1533,(R Z2804 u114 114),(R Z3992 u100 100)⟩,⟨(R Z923 u51 51),Z1812,Z3247,(R Z923 u51 51)⟩,⟨(R u71 Z1153 71),(R u108 (R u107 Z2201 107) 108),Z3589,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1424 u76 76) u124 124),Z2662,Z3901⟩,⟨Z686,Z1569,Z2841,(R Z4031 u76 76)⟩,⟨Z998,Z1890,Z3319,Z998⟩,⟨Z1200,(R (R Z2327 u105 105) u125 125),Z3644,Z1200⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1294 u25 25) u58 58),(R Z2408 u43 43),Z3763⟩,⟨Z433,Z1482,(R Z2747 u125 125),Z3940⟩,⟨Z752,Z1622,Z2908,(R Z4074 u124 124)⟩,⟨(R Z1053 u69 69),(R u70 Z1951 70),Z3388,(R Z1053 u69 69)⟩⟩,⟨⟨Z161,Z1365,(R u121 (R u115 Z2529 115) 121),Z3829⟩,⟨(R Z553 u44 44),Z1511,Z2770,(R Z3973 u124 124)⟩,⟨Z856,Z1699,Z3200,(R Z4152 u114 114)⟩,⟨Z1105,(R u71 Z2003 71),Z3509,Z1105⟩⟩,⟨⟨(R u71 Z301 71),Z1388,(R u115 Z2636 115),Z3877⟩,⟨(R Z630 u69 69),Z1538,Z2810,Z4006⟩,⟨Z929,(R Z1824 u44 44),(R (R Z3260 u123 123) u125 125),Z929⟩,⟨Z1163,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3596,Z1163⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1436,Z2666,Z3908⟩,⟨(R u7 Z704 7),Z1573,Z2846,(R Z4041 u114 114)⟩,⟨Z1002,(R Z1901 u69 69),Z3328,Z1002⟩,⟨Z1212,Z2332,Z3661,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1252 121),(R u106 Z2360 106),Z3735⟩,⟨(R u1 Z373 1),(R (R Z1454 u25 25) u61 61),Z2703,(R Z3916 u100 100)⟩,⟨(R u71 Z721 71),Z1581,Z2859,Z4050⟩,⟨Z1022,(R u6 Z1923 6),Z3339,Z1022⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1312,Z2424,Z3780⟩,⟨(R Z468 u76 76),Z1488,Z2753,Z3949⟩,⟨(R u1 Z795 1),Z1639,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4099 u124 124)⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),Z3422,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1374 u123 123),(R (R Z2562 u49 49) u58 58),Z3860⟩,⟨Z599,Z1517,Z2787,(R Z3980 u76 76)⟩,⟨Z876,Z1746,(R (R Z3209 u122 122) u125 125),(R Z4162 u124 124)⟩,⟨(R u7 Z1124 7),Z2023,Z3524,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z310 71),Z1393,(R (R u115 Z2645 115) u123 123),Z3882⟩,⟨(R u6 Z653 6),Z1561,Z2834,Z4013⟩,⟨(R u115 Z942 115),Z1869,Z3305,(R u115 Z942 115)⟩,⟨Z1181,(R (R Z2297 u41 41) u61 61),Z3617,Z1181⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1260 121),(R u106 Z2374 106),Z3746⟩,⟨(R u65 Z405 65),Z1460,(R (R Z2721 u49 49) u61 61),Z3930⟩,⟨(R u71 Z729 71),(R Z1609 u64 64),(R Z2884 u64 64),Z4064⟩,⟨Z1034,(R u70 Z1935 70),Z3373,Z1034⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1320 u122 122),(R (R Z2456 u44 44) u64 64),Z3803⟩,⟨(R u107 Z513 107),Z1493,Z2757,(R Z3955 u100 100)⟩,⟨(R u65 Z832 65),(R u65 Z1670 65),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z4137 u124 124)⟩,⟨(R u70 Z1089 70),(R u71 Z1991 71),Z3434,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z275 70),Z1379,(R Z2567 u58 58),Z3864⟩,⟨Z616,Z1525,(R Z2800 u114 114),Z3986⟩,⟨(R Z896 u114 114),(R u115 (R u107 Z1786 107) 115),(R (R Z3235 u61 61) u64 64),(R Z4166 u124 124)⟩,⟨(R u71 Z1144 71),(R u108 (R u106 Z2156 106) 108),Z3564,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1403,Z2659,Z3897⟩,⟨(R u70 Z668 70),Z1565,(R u115 Z2838 115),(R Z4017 u76 76)⟩,⟨Z973,Z1884,(R (R Z3316 u112 112) u124 124),Z973⟩,⟨Z1194,(R (R Z2302 u41 41) u61 61),Z3625,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1291 u25 25) u58 58),Z2385,Z3760⟩,⟨Z421,(R Z1479 u125 125),Z2729,Z3936⟩,⟨Z746,Z1617,Z2896,(R Z4070 u114 114)⟩,⟨Z1045,(R u70 Z1947 70),Z3382,Z1045⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1359,(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨(R Z550 u44 44),Z1508,Z2764,(R Z3966 u114 114)⟩,⟨Z847,(R Z1687 u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4149 u114 114)⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),Z3500,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1385,(R u115 Z2626 115),Z3874⟩,⟨Z625,Z1534,Z2806,Z3998⟩,⟨(R Z924 u51 51),Z1818,Z3257,(R Z924 u51 51)⟩,⟨(R u71 Z1155 71),(R u108 (R u107 Z2203 107) 108),Z3591,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1426 u76 76) u124 124),Z2663,Z3902⟩,⟨(R u7 Z697 7),Z1570,(R u115 Z2843 115),Z4032⟩,⟨Z999,Z1892,Z3320,Z999⟩,⟨Z1202,(R (R Z2328 u105 105) u125 125),Z3645,Z1202⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1295 u58 58),(R u107 Z2419 107),Z3764⟩,⟨(R Z443 u42 42),Z1483,(R Z2748 u125 125),Z3942⟩,⟨Z755,Z1626,Z2909,Z4075⟩,⟨(R Z1054 u69 69),Z1958,Z3390,(R Z1054 u69 69)⟩⟩,⟨⟨Z162,(R Z1370 u123 123),(R u121 Z2531 121),Z3830⟩,⟨Z580,Z1512,Z2771,(R Z3974 u124 124)⟩,⟨Z858,Z1705,Z3204,Z4158⟩,⟨Z1110,(R u71 Z2004 71),Z3512,Z1110⟩⟩,⟨⟨(R u71 Z302 71),Z1389,(R u115 Z2639 115),Z3878⟩,⟨(R u6 Z638 6),Z1541,Z2820,Z4008⟩,⟨(R u115 Z931 115),(R Z1825 u44 44),(R (R Z3263 u123 123) u125 125),(R u115 Z931 115)⟩,⟨Z1168,Z2276,Z3609,Z1168⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1450 u25 25) u61 61),Z2667,Z3909⟩,⟨(R u7 Z706 7),Z1575,Z2847,Z4044⟩,⟨Z1003,Z1905,Z3331,Z1003⟩,⟨Z1213,Z2333,Z3672,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1255 121),(R u106 Z2361 106),Z3737⟩,⟨(R u1 Z379 1),Z1456,Z2704,Z3922⟩,⟨(R u71 Z723 71),Z1584,Z2875,(R Z4060 u124 124)⟩,⟨(R Z1025 u5 5),(R u6 Z1924 6),Z3341,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1317 u122 122),(R u107 Z2425 107),Z3782⟩,⟨Z474,Z1490,Z2754,Z3950⟩,⟨(R u65 Z824 65),Z1640,(R u59 (R u57 Z3000 57) 59),Z4101⟩,⟨(R u6 Z1071 6),(R u7 Z1977 7),Z3424,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 Z272 70),Z1375,(R (R Z2563 u49 49) u58 58),Z3861⟩,⟨(R Z601 u5 5),Z1520,Z2788,Z3982⟩,⟨Z882,Z1747,Z3211,Z4163⟩,⟨(R u7 Z1126 7),Z2025,Z3545,(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z311 71),Z1394,(R (R u115 Z2646 115) u123 123),Z3883⟩,⟨(R u70 Z661 70),Z1562,Z2835,Z4014⟩,⟨Z945,(R Z1875 u5 5),(R (R Z3311 u112 112) u124 124),Z945⟩,⟨Z1184,(R (R Z2299 u41 41) u61 61),Z3618,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1261 121),(R Z2379 u112 112),Z3756⟩,⟨(R u65 Z408 65),(R Z1476 u125 125),(R (R Z2722 u49 49) u61 61),Z3932⟩,⟨(R u71 Z730 71),(R Z1610 u64 64),(R Z2885 u64 64),(R Z4065 u100 100)⟩,⟨Z1037,(R u70 Z1938 70),Z3375,Z1037⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1322,(R (R Z2458 u44 44) u64 64),Z3806⟩,⟨(R u107 Z516 107),Z1494,Z2758,(R Z3956 u100 100)⟩,⟨(R u65 Z835 65),(R u65 Z1673 65),Z3158,(R (R Z4144 u112 112) u124 124)⟩,⟨(R u70 Z1091 70),(R u71 Z1993 71),Z3437,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z276 70),Z1380,(R u115 Z2621 115),Z3866⟩,⟨Z618,Z1526,(R Z2801 u114 114),Z3988⟩,⟨Z898,(R u115 (R u107 Z1789 107) 115),Z3245,Z4167⟩,⟨(R u71 Z1148 71),(R u108 (R u106 Z2158 106) 108),Z3566,(R u71 Z1148 71)⟩⟩,⟨⟨Z315,Z1406,Z2660,Z3898⟩,⟨(R u70 Z676 70),Z1566,(R u115 Z2839 115),(R Z4019 u76 76)⟩,⟨Z975,Z1886,Z3317,Z975⟩,⟨Z1196,(R (R Z2323 u105 105) u125 125),Z3629,Z1196⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1292 u25 25) u58 58),Z2386,Z3761⟩,⟨Z424,(R Z1480 u125 125),Z2733,Z3937⟩,⟨Z749,Z1618,Z2906,Z4072⟩,⟨Z1048,(R u70 Z1949 70),Z3384,Z1048⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1360,(R u121 (R u115 Z2525 115) 121),Z3827⟩,⟨(R Z551 u44 44),Z1509,Z2765,Z3970⟩,⟨Z849,Z1693,(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z4150 u114 114) u124 124)⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),Z3501,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1386,(R u115 Z2627 115),Z3875⟩,⟨(R Z627 u69 69),Z1535,Z2808,(R Z4000 u112 112)⟩,⟨Z926,(R Z1820 u44 44),(R (R Z3258 u123 123) u125 125),Z926⟩,⟨(R u71 Z1156 71),(R u108 (R u107 Z2205 107) 108),Z3593,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1427 u76 76) u124 124),Z2664,(R Z3904 u76 76)⟩,⟨(R u7 Z701 7),Z1571,(R u115 Z2844 115),Z4033⟩,⟨Z1000,Z1895,Z3321,Z1000⟩,⟨Z1207,Z2329,Z3654,Z1207⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1301,(R u107 Z2420 107),Z3775⟩,⟨(R Z446 u42 42),Z1484,(R Z2750 u125 125),(R Z3944 u76 76)⟩,⟨Z758,Z1634,Z2910,Z4076⟩,⟨(R Z1056 u69 69),(R u7 Z1962 7),Z3412,(R Z1056 u69 69)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1371 u123 123),(R u121 Z2532 121),Z3831⟩,⟨Z584,Z1513,Z2781,Z3976⟩,⟨Z860,(R Z1718 u42 42),(R (R Z3205 u122 122) u125 125),(R Z4159 u124 124)⟩,⟨(R u7 Z1116 7),Z2011,Z3514,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z303 71),Z1390,(R (R u115 Z2641 115) u123 123),Z3879⟩,⟨(R u6 Z641 6),Z1543,Z2821,(R Z4009 u124 124)⟩,⟨(R u115 Z933 115),Z1852,Z3292,(R u115 Z933 115)⟩,⟨Z1172,Z2278,Z3614,Z1172⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1451 u25 25) u61 61),(R u115 Z2680 115),Z3910⟩,⟨(R u71 Z714 71),Z1576,(R u115 Z2849 115),(R Z4045 u124 124)⟩,⟨Z1004,(R u6 Z1918 6),Z3333,Z1004⟩,⟨(R u121 Z1246 121),Z2343,Z3675,(R u121 Z1246 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
