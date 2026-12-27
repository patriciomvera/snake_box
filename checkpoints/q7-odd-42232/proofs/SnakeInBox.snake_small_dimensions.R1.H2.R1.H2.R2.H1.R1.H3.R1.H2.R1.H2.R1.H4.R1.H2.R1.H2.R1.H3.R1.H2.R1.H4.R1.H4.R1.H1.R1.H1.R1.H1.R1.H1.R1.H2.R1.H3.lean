import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (lf 62126769446953) (lf 8560262142083443769540) (lf 13429734148749316948012)) (node (node (lf 88520954929301) (lf 3375473) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 12396644407632502292552) (lf 132507192107217)) (node (node (lf 35736342732825) (lf 102266661453876) (lf 35736342732825) (lf 35736342732825)) (lf 95507501207548606221221916) (lf 6510321693) (lf 140754468831420)) (node (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 13208364209916567371814) (lf 3227913))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (lf 3959873587) (lf 1679437) (lf 69826572574827)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 186923151458324) (lf 8892402629997261095088)) (node (node (lf 1008894837821505688) (lf 126456051843126) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100905971885) (lf 123160135041180) (lf 141304358756543)) (node (lf 129205167055019) (lf 106115288670369) (lf 62129454243881) (lf 3227925))) (node (node (node (lf 10109040946669330530323) (lf 3473749) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103366241058964) (lf 14832738501) (lf 132507192090855)) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 6510288969) (lf 141303956185273)) (node (node (lf 56628003282983) (lf 123158187999296) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956063) (lf 17114587343) (lf 141304358772929)) (node (lf 11879686309) (lf 5167947843) (lf 132506789159081) (lf 3211553))) (node (node (node (lf 30238650343447) (lf 3539297) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 6375858207) (lf 138548666662936) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 16711884953) (lf 1007723)) (node (node (lf 1035927981531660455) (lf 1835104) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117023) (lf 123709890961617) (lf 3162371)) (node (lf 11879702695) (lf 1646665) (lf 109412288176133265261412394) (lf 3309867)))) (node (node (node (node (lf 145138219417609) (lf 3277119) (lf 145138219417609) (lf 145138219417609)) (lf 132503030849705) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 123709085573321) (lf 132507192074417)) (node (node (lf 10625612834976808796184) (lf 1474612) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187741) (lf 8389369933) (lf 2089087)) (node (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 131407277777095) (lf 3260685))) (node (node (node (lf 647199) (lf 3424585) (lf 647199) (lf 647199)) (lf 33538661834789) (lf 6241787981) (lf 62129856897103)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 136902151184565) (lf 1827033) (lf 1007715)) (node (node (lf 1400997) (lf 138550679928886) (lf 1400997) (lf 1400997)) (lf 9298023808194401697948) (lf 6510338127) (lf 140754602934462)) (node (lf 3020251173) (lf 9445602264933595545760) (lf 66528037642313) (lf 3227927))) (node (node (node (lf 3556941843) (lf 3359067) (lf 3556941843) (lf 3556941843)) (lf 30239992635415) (lf 1695823) (lf 140203907735783)) (node (node (lf 12684861589) (lf 92369177608216) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 5973286937) (lf 140754200363192)) (node (node (lf 1324114368627277863) (lf 131954281152576) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 69823216672815) (lf 53332690051161) (lf 141304224686305)) (node (lf 15906218149) (lf 1671365) (lf 1117020816129196200) (lf 3162407))) (node (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 16040714443) (lf 9372026984762097385646)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 136903761928345) (lf 68726792364093)) (node (node (lf 89464347826477860678582308) (lf 136354475212896) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 9445746397716005126304) (lf 3227907)) (node (lf 12819226795) (lf 57729796874309) (lf 130857723322538) (lf 3391797)))) (node (node (node (node (lf 11275534473) (lf 3408193) (lf 11275534473) (lf 11275534473)) (lf 132504104607917) (lf 7181279307) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 3424627) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 132505178579145) (lf 132507057856689)) (node (node (lf 106113677910169) (lf 136351522422836) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 6510321693) (lf 1720444884832075870)) (node (node (lf 1342130966160048171) (lf 139654083887216) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 141300197744829) (lf 130857454854342) (lf 3211535))) (node (node (node (lf 1695903) (lf 3260747) (lf 1695903) (lf 1695903)) (lf 11363464596172608782356) (lf 7315628109) (lf 69826438324327)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 14967054487) (lf 2039929)) (node (node (lf 29140078370853) (lf 1523770) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 69825498701855) (lf 141304359002353)) (node (lf 7315267629) (lf 4765294659) (lf 136905372803303) (lf 3424537))) (node (node (node (lf 3557007381) (lf 3539291) (lf 3557007381) (lf 3557007381)) (lf 11437260579666835849238) (lf 5302214727) (lf 140203907735727)) (node (node (lf 2214846487) (lf 105563317338136) (lf 2214846487) (lf 2214846487)) (lf 94905178115550791936065562) (lf 66526963769369) (lf 1153058409375531192)) (node (node (lf 15503532199) (lf 123158724870216) (lf 15503532199) (lf 15503532199)) (lf 106115691405495) (lf 53332689952801) (lf 141303956250817)) (node (lf 4228259887) (lf 56630151028807) (lf 61030211084331) (lf 3375401))) (node (node (node (lf 100066162573463) (lf 3391851) (lf 100066162573463) (lf 100066162573463)) (lf 35737953558569) (lf 8781650092566125297862) (lf 62129856716849)) (node (node (lf 12819095703) (lf 1376296) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 1558312547588472858) (lf 14020088513050138345532)) (node (node (lf 89464347826477860678565896) (lf 1917034) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 6913024067) (lf 3416479)) (node (lf 16040583343) (lf 99135754527523827993837576) (lf 1941613) (lf 3359031)))) (node (node (node (node (lf 630813) (lf 3178821) (lf 630813) (lf 630813)) (lf 1080969475564880044) (lf 129206509478091) (lf 1135037413930401964)) (node (node (lf 3959660571) (lf 3252619) (lf 3959660571) (lf 3959660571)) (lf 106115288719529) (lf 1080978823360118984) (lf 141303419314385)) (node (node (lf 123705863938201) (lf 105565330604086) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 8389369885) (lf 1720444884026638398)) (node (lf 15772000427) (lf 106115557171377) (lf 130857387475110) (lf 3326223))) (node (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 15906480331) (lf 69826438291535)) (node (node (lf 6241361941) (lf 3539325) (lf 6241361941) (lf 6241361941)) (lf 7084382990303170461848) (lf 1630359) (lf 206716306915384)) (node (node (lf 12148121765) (lf 136351925076026) (lf 12148121765) (lf 12148121765)) (lf 35738356211759) (lf 17114603743) (lf 141304358969569)) (node (lf 90673421238059478307651620) (lf 6644359235) (lf 136904835915945) (lf 3195163))) (node (node (node (lf 12080873621) (lf 3440993) (lf 12080873621) (lf 12080873621)) (lf 101717107859607) (lf 7449731143) (lf 140203773485263)) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 16711950553) (lf 8389615675)) (node (node (lf 12282355879) (lf 131954818023496) (lf 12282355879) (lf 12282355879)) (lf 106115691372719) (lf 12986944728738332016672) (lf 9482770506747171700928)) (node (lf 4228243495) (lf 127007486189767) (lf 61030076801067) (lf 3522857))) (node (node (node (lf 84628054252200188107210772) (lf 3342701) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136297) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 1810525) (lf 141304224653501)) (node (node (lf 128105521160357) (lf 2080894) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 61029942616103) (lf 3547567)) (node (lf 35737416622121) (lf 128107132035271) (lf 68726792478797) (lf 3522871))))) (node (node (node (node (node (lf 17314627602) (lf 3195197) (lf 17314627602) (lf 17314627602)) (lf 11216124826914795126824) (lf 7969930299079227113608) (lf 13429788191944845393964)) (node (node (lf 84122774184073) (lf 3408241) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 12396716465226540220488) (lf 132507192107185)) (node (node (lf 53328528777241) (lf 105565196386356) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899919622172) (lf 761933) (lf 140754468700348)) (node (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738222010401) (lf 13208337187768711561254) (lf 3178765))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (lf 3691405331) (lf 5167996997) (lf 62129856929871)) (node (node (lf 10604478619) (lf 3473785) (lf 10604478619) (lf 10604478619)) (lf 136901614297241) (lf 186922882859028) (lf 9445818464107209818288)) (node (node (lf 1008911880453079196) (lf 128655075131446) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100905971869) (lf 138553499295900) (lf 140203773386943)) (node (lf 15772115115) (lf 141300197630113) (lf 66527500755017) (lf 3277077))) (node (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 15906480325) (lf 140203907735787)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 8120967257) (lf 141303956054201)) (node (node (lf 56628540153895) (lf 1572928) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 17114587295) (lf 141304224751857)) (node (lf 12685025453) (lf 5167980613) (lf 136904835670185) (lf 3277089))) (node (node (node (lf 30238650327059) (lf 3195235) (lf 30238650327059) (lf 30238650327059)) (lf 855785096552431766) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 136904298930377) (lf 8255266875)) (node (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 9445746397716005191888) (lf 3187075)) (node (lf 12819243183) (lf 44535120453701) (lf 109412288167125515646877738) (lf 3522861)))) (node (node (node (node (lf 145140366901257) (lf 3309887) (lf 145140366901257) (lf 145140366901257)) (lf 132504104607919) (lf 8560262142083443753096) (lf 139104127639757)) (node (node (lf 88520954912905) (lf 3539313) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023593) (lf 132505178595529) (lf 141303419363505)) (node (node (lf 10625756950164884652056) (lf 126455917625396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139101174472891) (lf 8389369885) (lf 69827243663423)) (node (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 131407277777063) (lf 3293453))) (node (node (node (lf 647215) (lf 3457353) (lf 647215) (lf 647215)) (lf 33538661834773) (lf 7315529805) (lf 62129856897071)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 1777863) (lf 1007667)) (node (node (lf 1400999) (lf 139650191573046) (lf 1400999) (lf 1400999)) (lf 9298023808194401632412) (lf 8523620447) (lf 1153061708313116862)) (node (lf 4094009387) (lf 9445602264933595480224) (lf 66528037642281) (lf 3277079))) (node (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947558) (lf 5436465227) (lf 132507192058063)) (node (node (lf 14832345237) (lf 98966247473176) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 8120901657) (lf 140754200232120)) (node (node (lf 1324114369164197927) (lf 136352327729216) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 69823216672799) (lf 53332690051105) (lf 141304224686273)) (node (lf 15906349229) (lf 13691846853) (lf 1117024664621220008) (lf 3211559))) (node (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (lf 31339772813353) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 105564391079976) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 6376103963) (lf 1711436586065690716)) (node (node (lf 89464347790445215167578120) (lf 138553498501216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866527) (lf 9445746397715736690848) (lf 3293443)) (node (lf 16040452267) (lf 57729259970569) (lf 1071986469458493610) (lf 3424565)))) (node (node (node (node (lf 13423018121) (lf 3440961) (lf 13423018121) (lf 13423018121)) (lf 132504104607913) (lf 7181295691) (lf 1135039063399416012)) (node (node (lf 7969822190145161576584) (lf 3473779) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 132506252353741) (lf 141303419347153)) (node (node (lf 123705863954585) (lf 138550545711156) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 68725987057741) (lf 1720444884832075838)) (node (node (lf 11745468587) (lf 138555109113976) (lf 11745468587) (lf 11745468587)) (lf 106115691389105) (lf 130857454854310) (lf 3244303))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 11363446580124630417428) (lf 14027432139) (lf 61030076833839)) (node (node (lf 4093911069) (lf 3441021) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 14564253847) (lf 66527500640313)) (node (node (lf 160531650773029) (lf 126456320278586) (lf 160531650773029) (lf 160531650773029)) (lf 35738356244527) (lf 8523604047) (lf 141304359002337)) (node (lf 4094009381) (lf 5033730115) (lf 132506789404873) (lf 3490073))) (node (node (node (lf 10182836931263069331474) (lf 3318163) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11437260579116744491030) (lf 6375989323) (lf 140203773485287)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 94905178124557991190806554) (lf 66526426767385) (lf 8523849851)) (node (node (lf 100617059377319) (lf 1638472) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 12986944728738600517712) (lf 141303956119745)) (node (lf 7449485359) (lf 1468216364308684866) (lf 59930565173323) (lf 3408169))) (node (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 1712209) (lf 62129722695761)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 12765696389844770045978) (lf 14020088513050138345532)) (node (node (lf 97318121824393) (lf 1966192) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 7181459523) (lf 3449251)) (node (lf 8781505959783715651750) (lf 99135754527527676485877768) (lf 68727060930667) (lf 3408183)))) (node (node (node (node (lf 630829) (lf 3195205) (lf 630829) (lf 630829)) (lf 3691421747) (lf 13826097355) (lf 1135039063399170220)) (node (node (lf 3959676955) (lf 3375481) (lf 3959676955) (lf 3959676955)) (lf 106115288719513) (lf 1080987069898670284) (lf 132506789224625)) (node (node (lf 123708011454621) (lf 109963377180726) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472885) (lf 139103322218701) (lf 14093884496544365527102)) (node (lf 129205167038635) (lf 106115557171361) (lf 1908841) (lf 3490067))) (node (node (node (lf 3422724115) (lf 3375445) (lf 3422724115) (lf 3422724115)) (lf 103366442524836) (lf 14027432133) (lf 69826438291503)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433594024) (lf 14966907031) (lf 1693419987324829752)) (node (node (lf 98967590600869) (lf 138550948364346) (lf 98967590600869) (lf 98967590600869)) (lf 35738356211743) (lf 15101321375) (lf 141304358969537)) (node (lf 11879686315) (lf 6644392003) (lf 128108608430249) (lf 3244315))) (node (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 7449862223) (lf 140203773485231)) (node (node (lf 6375596059) (lf 128653061865496) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 15101272217) (lf 8523833451)) (node (node (lf 15503581351) (lf 136352864600136) (lf 15503581351) (lf 15503581351)) (lf 106115691372703) (lf 12986944727638820388896) (lf 9482770506746634698944)) (node (lf 7449468967) (lf 15503794375) (lf 109412288176133265261609034) (lf 3162411))) (node (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136281) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 35736342749209) (lf 138549740404776) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 794717) (lf 141304224522429)) (node (node (lf 101716705222793) (lf 128658296356966) (lf 101716705222793) (lf 101716705222793)) (lf 35738356260921) (lf 61029808365607) (lf 3383707)) (node (lf 62126769446959) (lf 128107668906183) (lf 68726792478765) (lf 3359035))))) (node (node (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (lf 132503030849709) (lf 8560226109437932765320) (lf 139104396091627)) (node (node (lf 101715094462613) (lf 3441009) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 53330676293661) (lf 109963242962996) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 1024093) (lf 1153060608667254972)) (node (node (lf 8560118009301034123400) (lf 131957099724906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96716463925156082222497824) (lf 13208364209916567142438) (lf 3195149))) (node (node (node (lf 13691617436) (lf 3342663) (lf 13691617436) (lf 13691617436)) (lf 3959840787) (lf 7315497035) (lf 62129856929839)) (node (node (lf 12483526811) (lf 3506553) (lf 12483526811) (lf 12483526811)) (lf 106115288703145) (lf 186923151294484) (lf 9445818464106941382832)) (node (node (lf 1008911880453062808) (lf 131953610063926) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7084401006900703232156) (lf 138553297830044) (lf 140754603065566)) (node (lf 1053944579064430763) (lf 7121298999747529801888) (lf 66527500754985) (lf 3162391))) (node (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 15906611405) (lf 132507192090831)) (node (node (lf 12684894365) (lf 3506559) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 6510288921) (lf 136904835801273)) (node (node (lf 56628540203047) (lf 126456722931776) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 1144037465621381278) (lf 141304224751841)) (node (lf 15906250925) (lf 1459208065542299714) (lf 1117024664621465768) (lf 3178789))) (node (node (node (lf 1252017190694215698) (lf 3309923) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 104465886920854) (lf 13893198023) (lf 8855513644349823500462)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 123709622395033) (lf 1007675)) (node (node (lf 26940786663461) (lf 128657893703776) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 8302034753247350751392) (lf 3195139)) (node (lf 16040468655) (lf 40136939708425) (lf 109412288176132714901618730) (lf 3211569)))) (node (node (node (node (lf 145140367032329) (lf 3350935) (lf 145140367032329) (lf 145140367032329)) (lf 106114751766697) (lf 1663051) (lf 139104127639725)) (node (node (lf 7969714099905612644488) (lf 3359091) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 132506252353743) (lf 141303419347177)) (node (node (lf 10625756967207516225564) (lf 128654940913716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399665325) (lf 6510321741) (lf 69827243532351)) (node (node (lf 58827831894059) (lf 136355548954736) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 128108608413863) (lf 3326221))) (node (node (node (lf 148439304618014) (lf 3162443) (lf 148439304618014) (lf 148439304618014)) (lf 33538661720085) (lf 6241755205) (lf 69826572574799)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 1777815) (lf 811059)) (node (node (lf 11409866916) (lf 105565599039546) (lf 11409866916) (lf 11409866916)) (lf 9298023808193998979228) (lf 6510338079) (lf 140203706269886)) (node (lf 3288703013) (lf 9445602264933327044768) (lf 62129453998121) (lf 3375385))) (node (node (node (lf 1946361877) (lf 3440987) (lf 1946361877) (lf 1946361877)) (lf 11437260579666835947542) (lf 6376005711) (lf 132507192058031)) (node (node (lf 14832607389) (lf 100065759117336) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665770) (lf 66526963769417) (lf 136904768684216)) (node (node (lf 11745435815) (lf 138551351017536) (lf 11745435815) (lf 11745435815)) (lf 96111964126363120197550110) (lf 53332690018385) (lf 141304224555201)) (node (lf 1433647) (lf 1630279) (lf 1925227) (lf 3227943))) (node (node (node (lf 12282175639) (lf 3457383) (lf 12282175639) (lf 12282175639)) (lf 31339772813337) (lf 16040714439) (lf 1974385)) (node (node (lf 12819095707) (lf 109962437656616) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 1558312547588472906) (lf 1711436586065690684)) (node (node (lf 89464347826474012186542088) (lf 139653010145376) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 9445746396616225063072) (lf 3326211)) (node (lf 12819226791) (lf 48933703852041) (lf 129758144315562) (lf 3506485)))) (node (node (node (node (lf 13423149193) (lf 3522881) (lf 13423149193) (lf 13423149193)) (lf 864788446912544936) (lf 7181262915) (lf 1135039063399415980)) (node (node (lf 7969822190145161560200) (lf 3506547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 132506252353737) (lf 141303419347121)) (node (node (lf 123708011454623) (lf 139650057355316) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021021) (lf 68725987057693) (lf 1720444884831944766)) (node (node (lf 129204361732267) (lf 139654620758136) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 127558852591782) (lf 3260687))) (node (node (node (lf 13825851550) (lf 3178833) (lf 13825851550) (lf 13825851550)) (lf 11363464594523139899412) (lf 13758980293) (lf 69826438324303)) (node (node (lf 6241394717) (lf 3473789) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 1827015) (lf 206716307046488)) (node (node (lf 11611218085) (lf 128655343566906) (lf 11611218085) (lf 11611218085)) (lf 35738356244511) (lf 8523603999) (lf 141304359002305)) (node (lf 7315234853) (lf 6644342851) (lf 132506789404841) (lf 3522841))) (node (node (node (lf 99516339658901) (lf 3375457) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 7449731147) (lf 131407411994831)) (node (node (lf 6375612447) (lf 123155503644696) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 12691900407449987383320) (lf 8389615723)) (node (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 12986944728738600517664) (lf 141303419248833)) (node (lf 3154468903) (lf 1468229558850871362) (lf 59930564976683) (lf 3424553))) (node (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023607) (lf 53331750412361) (lf 13577312605488510992464)) (node (node (lf 14966841503) (lf 128654135607336) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 1558312547454107674) (lf 1711436585126035516)) (node (node (lf 128104447402121) (lf 2031736) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588483047582) (lf 1594332549051342914) (lf 3482023)) (node (lf 1450033) (lf 99135754527527676485861384) (lf 62129722712141) (lf 3424567)))) (node (node (node (node (lf 147339658756124) (lf 3227973) (lf 147339658756124) (lf 147339658756124)) (lf 3959857203) (lf 15705145547) (lf 1957999)) (node (node (lf 3959644179) (lf 3408249) (lf 3959644179) (lf 3959644179)) (lf 136902151184567) (lf 1080987069898670280) (lf 9445818464107210014928)) (node (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 139103322218653) (lf 141304358887647)) (node (lf 12550791339) (lf 141300197728441) (lf 66528037642343) (lf 3178773))) (node (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433495704) (lf 122060287819926) (lf 1693419987324829752)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 140202833862863) (lf 141304358904033)) (node (lf 12684992683) (lf 1613893) (lf 136905372803273) (lf 3277083))) (node (node (node (lf 17044108140563) (lf 3490145) (lf 17044108140563) (lf 17044108140563)) (lf 104465954168998) (lf 14027448523) (lf 140203773452495)) (node (node (lf 4228112407) (lf 131951596797976) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 16711885001) (lf 1040507)) (node (node (lf 15503646887) (lf 138551887888456) (lf 15503646887) (lf 15503646887)) (lf 140200686117047) (lf 123710025113761) (lf 9482770504547611443392)) (node (lf 7449600047) (lf 15503843527) (lf 109412288176133265261609002) (lf 3195179))) (node (node (node (lf 84628054252200188107210760) (lf 3309935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542185) (lf 62128917192781) (lf 132507192107241)) (node (node (lf 53328528793625) (lf 139649252048936) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 6510321741) (lf 139104127525053)) (node (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260897) (lf 61029808136231) (lf 3178761)) (node (lf 62125695672361) (lf 128106595147913) (lf 68727060930637) (lf 3391803))))) (node (node (node (node (node (lf 40134926082057) (lf 3162431) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 8560262138234951729288) (lf 132507057873101)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 132505178595533) (lf 132507192074449)) (node (node (lf 53330676293657) (lf 123157382692916) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 761885) (lf 139104060407996)) (node (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 13208364209366475784230) (lf 3244301))) (node (node (node (lf 385055) (lf 3408201) (lf 385055) (lf 385055)) (lf 1482805) (lf 5436448837) (lf 69826572574823)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 1531274456746983444) (lf 9445818463007429755056)) (node (node (lf 1368229) (lf 136351656640566) (lf 1368229) (lf 1368229)) (lf 9298023808194401697964) (lf 1826911) (lf 140754603065534)) (node (lf 1417261) (lf 9445602264933595545776) (lf 57731273269289) (lf 3211543))) (node (node (node (lf 1677893651) (lf 3178841) (lf 1677893651) (lf 1677893651)) (lf 34638307680295) (lf 8707854109071898132676) (lf 132507192090799)) (node (node (lf 14832378013) (lf 3539327) (lf 14832378013) (lf 14832378013)) (lf 33539064422427) (lf 8120901705) (lf 140754200363224)) (node (node (lf 1324087980348211239) (lf 128655746220096) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 69823216705567) (lf 1843297) (lf 141304224751809)) (node (lf 12684992677) (lf 1638597) (lf 1080992019110232232) (lf 3227941))) (node (node (node (lf 1252030385236402194) (lf 3359079) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1515577) (lf 14966972619) (lf 9372026984762365821102)) (node (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 136904298930329) (lf 2072701)) (node (node (lf 57727649128485) (lf 131956428636256) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866551) (lf 9445746397716005191840) (lf 3219847)) (node (lf 11745452199) (lf 48933703852103) (lf 130857723322570) (lf 3375413)))) (node (node (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 5167996995) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 3391859) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 123709085556937) (lf 132507057856721)) (node (node (lf 123705863954589) (lf 131953475846196) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 8389402717) (lf 69826438225983)) (node (node (lf 1342104577880981547) (lf 138554572243056) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 106115691421873) (lf 131407143297191) (lf 3162383))) (node (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 11363464596172608782372) (lf 7315497029) (lf 69826572574767)) (node (node (lf 6241361947) (lf 3391869) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 14967054535) (lf 203417839222834)) (node (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 69825498701903) (lf 141304359002361)) (node (lf 4094042157) (lf 9445602263833815416992) (lf 66527500509225) (lf 3408153))) (node (node (node (lf 3556974613) (lf 3490139) (lf 3556974613) (lf 3556974613)) (lf 11437233557518980268054) (lf 7449747535) (lf 140203907735759)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 53332287234073) (lf 1153058409375531192)) (node (node (lf 12282306727) (lf 139650862661696) (lf 12282306727) (lf 12282306727)) (lf 96114251522628260181950494) (lf 53332690018337) (lf 141303956250849)) (node (lf 3288719399) (lf 56629748359235) (lf 61030211084363) (lf 3309863))) (node (node (node (lf 12282224791) (lf 3359083) (lf 12282224791) (lf 12282224791)) (lf 66524279136309) (lf 16040845519) (lf 62129856946257)) (node (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 1558297154291318810) (lf 1711436586065559612)) (node (node (lf 89464347826477860678582280) (lf 1884262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 7181492323) (lf 3350935)) (node (lf 16040452263) (lf 99135754527527676485877828) (lf 130857655943338) (lf 3522869)))) (node (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (lf 1080961229026328744) (lf 12175328513094859710530) (lf 1080994218401956012)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 1008921229322191048) (lf 132507057660081)) (node (node (lf 106113677893785) (lf 102266795671606) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 8389369933) (lf 14093884496544365527102)) (node (node (lf 12550774955) (lf 139654889193596) (lf 12550774955) (lf 12550774955)) (lf 141300197744801) (lf 1071984270166769830) (lf 3293455))) (node (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 14832738507) (lf 69826438324271)) (node (node (lf 4093878293) (lf 3506557) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 1826967) (lf 206716307046456)) (node (node (lf 12148088997) (lf 131953878499386) (lf 12148088997) (lf 12148088997)) (lf 69823350956091) (lf 15101321423) (lf 141304358969585)) (node (lf 7315365933) (lf 5033746499) (lf 136904835915977) (lf 3162395))) (node (node (node (lf 10470228117) (lf 3408225) (lf 10470228117) (lf 10470228117)) (lf 105015777091735) (lf 6375989319) (lf 131407411994799)) (node (node (lf 2080595991) (lf 1245208) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 15101272265) (lf 1024123)) (node (node (lf 127005875314855) (lf 128656283091016) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117051) (lf 12986944728738600452128) (lf 9482770506747171700960)) (node (lf 7449468971) (lf 13893181639) (lf 61030076801099) (lf 3457321))) (node (node (node (lf 31338296188949) (lf 3309933) (lf 31338296188949) (lf 31338296188949)) (lf 31339772715033) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 1558312547588325402) (lf 141304224653533)) (node (node (lf 101716168319113) (lf 2064508) (lf 101716168319113) (lf 101716168319113)) (lf 9371806279240076607646) (lf 1892455) (lf 3514795)) (node (lf 62125695688749) (lf 128106595147973) (lf 62129722712109) (lf 3473719)))) (node (node (node (node (lf 1417373) (lf 3342661) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 15705161931) (lf 62129856929895)) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 186923151458372) (lf 9445818464107210014896)) (node (node (lf 864779649745649816) (lf 1490998) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472861) (lf 138553499295948) (lf 141304358887615)) (node (lf 15772016811) (lf 141300197728417) (lf 62129454243913) (lf 3195157))) (node (node (node (lf 3422773267) (lf 3424597) (lf 3422773267) (lf 3422773267)) (lf 101167217803412) (lf 15906513101) (lf 110621361574202983892762670)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 9150449853405299277976) (lf 1777753) (lf 141303956185305)) (node (node (lf 30239724216359) (lf 109964048269376) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956079) (lf 140202833862815) (lf 141304358904001)) (node (lf 15906218155) (lf 4899512387) (lf 136905372803241) (lf 3178785))) (node (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 14027448519) (lf 140203773452463)) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 14564270233) (lf 8523833403)) (node (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 141302345490593) (lf 9482761497348356702400)) (node (lf 11879702699) (lf 126457663258823) (lf 109411845445267746617638954) (lf 3244331))) (node (node (node (lf 84628054252200188107194376) (lf 3342703) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542169) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 53330676293663) (lf 100067638165556) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 8389402717) (lf 140754468831452)) (node (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356228129) (lf 13208364209916567371846) (lf 3211529)) (node (lf 62126769446957) (lf 128107132035269) (lf 68727060930605) (lf 3440955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ca4ccc0bd0049 0x266e4ba896f0b3a 0x267613782751205 0x267448c828111fd) (w 0x239a4cec2670476 0x268648c899f8516 0x8fa4d1c59d0d69 0x167435b49a5826e)) (q (w 0x26a60a88594934f 0x26ae44688bd1135 0x1bac4d6c7731165 0x26c63c8802c935f) (w 0xb43b288ab0f21 0x26d60a289b38006 0x1c4a4dbc2f70dd9 0xc1416c49b98686))) (q (q (w 0x183430580249377 0x26f645488348c17 0x26f43c749bf905a 0x270645e87f0937b) (w 0x271612589c39136 0x1e0a4e3c8a90ec1 0xc00e87611152 0xa4e5c0511393)) (q (w 0x187c2c049cd8ec2 0x743b38784939f 0xd23c2c7910ecf 0x923c8c65b0cb2) (w 0x17a42f781cb0872 0xc54189802493a3 0x275618a860a93a7 0x12824ebc77b1075)))) (q (q (q (w 0x92a4ecc771107a 0x150c39649db8286 0x10c25049dd86d6 0x2786444886c93bf) (w 0x92c2c089e38fee 0x279e458889c93cb 0x27a632787310e49 0x27ae1b583690069)) (q (w 0x1f424f6c4390dfd 0x1cdc39249ef917a 0x27ce0f8803493e3 0x22b4437c8bd10dd) (w 0x27de325803493eb 0x27e60a885b90b29 0xd24fdc1a30bdd 0x27ca4fec65f08da))) (q (q (w 0x22a440c49ff88da 0x1d41264a01905a 0x203c3fa82310712 0x23043bd87730fce) (w 0x27b2501c21b1176 0x1b8435749ed886e 0x281e18b8024940b 0x282639c84e70d95)) (q (w 0x8ba505c8bd10cd 0x1c02506c21d05da 0xa5c1304a0f8636 0x279e4f387e89423) (w 0x1d0426b85390ad5 0x208e44c88229427 0xf6c2ca4a158f26 0x286629d856a942f))))) (q (q (q (q (w 0x286e15487510d91 0x1b2a50ec8a11181 0x1dec3fd4a1f853a 0x1fee14e86c88ef7) (w 0x15fa3e6c8990f99 0x13fc3774a2187a2 0x227c45088849447 0x289e505889a944b)) (q (w 0x22f445d4a298afe 0x1c4c516c89b1457 0x28c615686cc945f 0x1fb2519c8b11079) (w 0x8cc51ac84310be 0x28e63a386ca946f 0x1ae23bbc7771085 0xc740124a3b945a))) (q (q (w 0x150c3288034947b 0x290644e86b8947f 0x291641e8a438ee2 0x1fa23f7c7790fdd) (w 0x291e1178a439486 0x15aa524c213075d 0x97a525c4d7092a 0x14ac38a4a4d8522)) (q (w 0x29463b88868949f 0x1b1a529c3571375 0xfe41ef4a5589ba 0x15ac25e845f0d8e) (w 0xfe626c87390a72 0x1b1a4f7c9ef1175 0x1bba52bc4d90ea6 0x22ba3b8c771115e)))) (q (q (q (w 0x296e44e8a599162 0x19243934a5d8dde 0x298615986c894bf 0x22f44464a638b72) (w 0x299e3578a658fce 0x1bba3bac7750fad 0xa5c12f47d785ce 0x29ae4f0858094d3)) (q (w 0xc4416c4a6d9146 0x29c610983ac94df 0x1ee2539c30b05b1 0x116c38947b99156) (w 0x170c5184a758e2a 0x227c450881294ef 0x1ede45487b694f3 0x203a53dc773113d))) (q (q (w 0x161a53ec7f1117a 0x16f43634a7f8c62 0x287650e87129503 0x28be4d38627145d) (w 0x22943d9c85f0f65 0x2a1630880249507 0x1b2a543c8b10fd1 0x113c3884a898552)) (q (w 0x2a2e2978559089f 0x1b2a546ca871021 0x18d438d4a8f852e 0x16c43634a918a66) (w 0x275e4eb88ba9527 0xd23b9c77310b1 0x28fc3944a9583da 0x28ac42a4a3f8e4e)))))) (q (q (q (q (q (w 0x164254cc711152f 0x19743924a9b87b6 0xb6254fc541153b 0x55c2c94aa186ce) (w 0x2a961a8825e9547 0x1faa553c9ad107d 0xd7452649ad935a 0x2aae3078a849553)) (q (w 0x1bba556c60f0d4d 0x7b41b94aaf935a 0x22843ea4ab181ea 0x2ace31c87108fab) (w 0x1c0a3ecc7790fb1 0xa5c3664ab58636 0x20f44588856956f 0x1f463e8816c907b))) (q (q (w 0x1e6255cc47f0ab1 0xe923b7c02d0ede 0x8ea3ccc2a50426 0x183c0124abb860a) (w 0x2afe1528a48957b 0x113a560c2a514e1 0xc8455e444f889a 0x22ac4014abd8646)) (q (w 0x1e5443d88089007 0x2b0e016834d1013 0x1c52562c20102e1 0x22c43e94ac7867a) (w 0x2b2e32189f09593 0x1bac566ca2b1159 0x2b4609e8260959f 0x1b2a569c2af0d91)))) (q (q (q (w 0x4f42c94ad5855e 0x2b66519889c95af 0x166256dc15d04c1 0x192c2c84add827a) (w 0x2b861eb84bc95bf 0x22244154ae38a6e 0x230453d86b49057 0x2b9e0a7826095cb)) (q (w 0x4dc574c14d0305 0x2bb613a86b895d7 0x2bbe35381e50d39 0xe9a578c6dd158d) (w 0x11145424af38426 0x16cc2c94a85818e 0x27de32689f695eb 0x1fa257bc5370ac5))) (q (q (w 0xf642c847e99592 0x2be618d823c9593 0x24a57dc4e50ad5 0x1ca257ec2b1023a) (w 0x3c41d54aff86ba 0x1c03f4b0181ca 0x23c2582c2831607 0x2c1e4b989530b5a)) (q (w 0x2582584c4410791 0x1bc01a4b0b89b2 0x9428e8618961b 0xf7456f4619888a) (w 0x46c28e8566961f 0x2c4e14c825c9623 0x2c56326815b0b25 0x61251ec31f1479))))) (q (q (q (q (w 0x7c1934b1782ae 0x10d41e443278652 0x20b6454882c8653 0x272258cc3370e2d) (w 0x27458dc4150822 0x13c42768b1d8132 0x214c43e4b1f8316 0x21f6016863d0f2e)) (q (w 0x874590c04f0461 0x2c9617b86ee9647 0x22dc593c7770941 0x2c9e59388a49653) (w 0xb5a3b1c7631399 0x13c25049cd865e 0x26be4d7889e9657 0x72596c2870d71))) (q (q (w 0x55c13247838f06 0x874170822e965f 0x4f42c04b318502 0x2cd617083889667) (w 0x93259bc04b0461 0x6b41c64b398436 0x1e140164b3b8366 0x1d9645587648f0b)) (q (w 0x1fd259ec0030f96 0xcf450ec24b143a 0x2d0616f823a967f 0x1eb63f888bd0f59) (w 0x2d0e2d887430d91 0x16025a2c3310499 0x11fc33d4b478c62 0x2d2e23f86749693)))) (q (q (q (w 0x9325a6c2970475 0x18c42bf4b4f8442 0x1de63bc881496a3 0x1bfa40aca43046d) (w 0x1cc43804b538e62 0x2d5e0ae859496ab 0x1aea5acc15d0b31 0x1b224d5c6af1356)) (q (w 0xb7c3834b5b855a 0x2d7e150826096bb 0x1c525b0c61d0e49 0x18843884b63865e) (w 0x2d9e100867696cb 0x15525b4c5af0d75 0x8040b74b6b820e 0x2dbe16f86ee96db))) (q (q (w 0x15543b9c773113d 0x227e14681070d72 0x92c44788b10fe5 0x132c14686b896e3) (w 0x2dd6036809296e7 0x132c0278b270d75 0x1b414d809296ef 0x291652284a096f3)) (q (w 0x1ddc24f4b7b809e 0x22844354b7d918a 0x1fd25c0c8c116ff 0x2e0e46087f59142) (w 0x1abc2c08a51111d 0x11fc2a94a518286 0x50c2c04b858982 0x2e260278232970f))))))) (q (q (q (q (q (q (w 0x1b325c5c4c516d5 0x1dcc35a4b8d89ba 0x285650a802c971f 0x1ad25b2c6db16c9) (w 0x138456a4b918986 0x227e268889e9727 0xcbc5cac61d0e4d 0x1fc4433824b0b02)) (q (w 0x2e5e04b84f08fe3 0x154a5ccc21b045d 0x16a45c7847f099a 0x15bc2bf4b8f899a) (w 0xa8c0494b9b8c3e 0x1b3414e875a973b 0x2e8652c8856973f 0x1ada5d1c5550dde))) (q (q (w 0x2b3438849af935e 0x2b343774ba58dd6 0x2ea645e8880974f 0x189c38848bb9176) (w 0xc4e387be9757 0x1f5e36c87d6938f 0x2eb636c82ed0ddd 0x1baa37aca5b0de9)) (q (w 0x21725d7c6d50be6 0x1cd457f485d90be 0x15543b986bc9763 0x2a5c2aa4773820e) (w 0x2ed630e86a29767 0x1ad25dbca5b0d69 0x1e4c0164a299452 0x2ee619b87128f27)))) (q (q (q (w 0x127a5ddc7490ad5 0x221a5dec6b515b2 0x28b435b4bbf9112 0x2f0e26986bc9783) (w 0x1c425e2c1510b25 0x2f0438a4bc79702 0x2f2651687109783 0x1c925e5c6dd0d6a)) (q (w 0x1c4a5e6c7310c92 0xe2a5e7c24d0d56 0x1b6c38946718ce2 0x2f4e4f0857e97a3) (w 0x20a23fcc8170ff1 0x1d4454448299142 0x2f5e39d86ca97ab 0x1ec25e9cbd31185))) (q (q (w 0x228441f47b19142 0x1bac553849e907f 0x2f6e36986ea97b3 0x92a5eec72f0e49) (w 0x8741174bdf93c6 0x2f8e55e890897c3 0x1ca23c7c8a90f1d 0xd41b78be58a86)) (q (w 0x2f925f4c91717cf 0x2fa45f2c03513d6 0x2fae21e86a297d3 0x1bfa5f6c35f0069) (w 0x1a3c5f7c497087a 0x28141348b7097e3 0x250c47881430ade 0x2dc64b78971123e))))) (q (q (q (q (w 0x2fce10e821b122d 0x1a8c3028b7196e2 0x2fd6197837103c6 0x2fd45fbc36d0069) (w 0x16c42de85bf17e2 0x15042a18bed0a72 0x2fd639b87270e4a 0x2fe61138bf70571)) (q (w 0x1a7c352860f092d 0xa841b881e317f7 0x1b1c27084dd17f2 0x150c5f68bf50d92) (w 0x1c9439385390a82 0x1a045f74bf58e6e 0x2814532823097df 0x235c4b8804f0ade))) (q (q (w 0x190c32482df12de 0x87410d8be894cb 0x99c2708a6497d3 0x2d4c33e86c90d8e) (w 0x2fd4327865117d2 0xd8401a4a658e6e 0x193c328872916a7 0x150c01a4be98e6e)) (q (w 0x89c1928be917f3 0x3345fa86510c9e 0xfe42904be994ca 0x150c39480e701e2) (w 0x19245f48023006a 0x1cdc5fa864f0ca2 0x2a02532ca65019a 0xdb45b84a8189ba)))) (q (q (q (w 0x150c01a832f06be 0x19f439287270a82 0x181454986c70b7e 0x19f639b8a6516aa) (w 0x2dc610486510d49 0x1c9a5f4c54113d1 0x22525fec65106d2 0x210e4218a0510be)) (q (w 0x190c39389eb17e9 0x165a502cbe90e6e 0x2ffe2578bf5952a 0x2a4c2d887270a86) (w 0x2fa439b8649179a 0x13c42184a09803 0x24c446b856f043a 0x1c0c27c896f12e2))) (q (q (w 0x19f453284bf09c2 0x28145f4873713d6 0x2fa439b8a3f1802 0x1a9c19082148cfb) (w 0xab4484484396aa 0x1f42502c5bf0d92 0x4b43f8812f117a 0x50c003856f0b4e)) (q (w 0x235c47881a50442 0x25bc4a989711262 0xae44218611123e 0x2b2c54086c904ce) (w 0x5845f480350a86 0x300439b867d140a 0x1fc62b789e48fa3 0x23c414482210286)))))) (q (q (q (q (q (w 0x25bc4b8893111ae 0x1f442cd8943123e 0xf7c25e84e1140a 0x2b2c1fc861d17de) (w 0xdbc07380f10e4a 0x2a0401a854306c2 0xcbc33e8c010e6e 0x1e121fccbe913d6)) (q (w 0xb3422a841105c6 0x2c7c27685810136 0x1ff4425886d09e2 0x15bc27c88b11112) (w 0x25c438187f30fee 0x18145f180a70496 0x88413881430dca 0x24c447886a31556))) (q (q (w 0x2fc44a1891f12de 0x223c35747d18b36 0x30043e848439162 0x7344f5832f0cfa) (w 0x2fec293836d06be 0x1c9429c8be91502 0xfe40f186510e6e 0x1c9429c8bfb0b7e)) (q (w 0x2a041fc865103c6 0x1cdc51f8be90e6e 0x16fc5ad43f997d2 0x884198824a8cfb) (w 0x125a436c2710fa3 0xb9c4a3488f887e 0x1a412f49e5926a 0x32402b4a0586b6)))) (q (q (q (w 0x19d251fc23f0476 0x11fc30f859f0be6 0x2f8e39b86c694cb 0x97c13087211561) (w 0x39c12f4be9897a 0x1b2a5f7c0c30246 0x2fbc04983fd17d2 0xc925f4c2a300da)) (q (w 0x102a5f7c0210046 0x920bbc17902ee 0x8ba5f8c51b0a3a 0x1aac5234bfb93ce) (w 0x1ab45e98712948f 0x2cc2aa4bd38d56 0x22cc42c85150dde 0x8400f86169803))) (q (q (w 0x30160ae82649807 0x1c4c603c3371231 0xd0c1674c099372 0x21ac2c04c0b8442) (w 0x55c12e486b9142 0x184c0118614981b 0x18562f885e88c27 0xb7416b80bf13a1)) (q (w 0x304652c8882981f 0x1a92609c6770dda 0x48260ac755092a 0xeb41d38c17818a) (w 0x219e5d488669833 0x2ea607180bb0241 0x2f2a60dc1a305ad 0x26f40164bcb8a56))))) (q (q (q (q (w 0x18c438849bd8906 0x170c26e86ce983b 0x22c445786ec983f 0x308627f86ea915f) (w 0x22ec33b4c238dae 0x309e09582d6984b 0x1b462e184e90da1 0x206a614c30b0e01)) (q (w 0xb5a40dc8371156 0x73c1254c2b8342 0x226440e4c2d83a2 0x1d963b28002903b) (w 0x1bb2404c8090059 0x31c0124c2f8da6 0xea40e284451863 0x222442d4c33874e))) (q (q (w 0x214c3c54887910e 0x2e4118478b803a 0x30de2988714986b 0x76c1254c398696) (w 0xbfc3774c3b83ba 0x14e43944c3d8a2a 0x1e3e3c7802c987f 0xb5a620c3dd08e1)) (q (w 0x18240124c438336 0x2a143814c458c0e 0x191401a4a858e02 0x124c2b44c478c8e) (w 0x22be457889c9893 0x21c2625c0bb0751 0x45401a48719162 0x1fae45087ea989b)))) (q (q (q (w 0x252626cc4d0751 0x29ec35c4c4f801e 0x22bc35c4c519166 0xf6c26b8400915f) (w 0x21ce444887298a7 0x1a9a444c00f0811 0x1a9262ac69f08c6 0xeba62bc46f08c2)) (q (w 0x18143804c59822e 0x31761ee859898b7 0x24a62fca85075d 0x8c1964c61801e) (w 0x41c13f838898c7 0x319e0dd821898cb 0x4cc3b088a90f89 0x2aea3b0c5710006))) (q (q (w 0x1d1c6144c698552 0x31ae36987129853 0x26e2636c6d3136d 0x1d3458849b98dbe) (w 0x281614d8a049623 0x29fa368c2b70da1 0x1b7c58c4a7f8ade 0x2dde1438b769633)) (q (w 0x2c7a501c26d1405 0x1da40014b1f8dc6 0x1dae3b580028ed3 0x72001c76d0005) (w 0x1e1c00e476d8f12 0x763c6801c8f0f 0xb23c4c7950059 0x1e6c020402d8f2e)))))))) (q (q (q (q (q (q (q (w 0x6e63f181b88083 0x15d23c6c8650ae9 0x224c357457590c6 0x1e5e44686ae8f2b) (w 0x1aba3cdc8910d5d 0x225c35747e3912a 0x213e42f884e8d5f 0x1ed2020c85f0081)) (q (w 0x205c40047b5902e 0x6e640b81b89003 0x1e5a40bc8bd1091 0x22c43fe4797917a) (w 0x2126458884a8ffb 0x1e923cdc8a10f35 0x22a43e447a59152 0x1f6e45487da8f93))) (q (q (w 0x1e7a403c8a9100d 0x22ac3ee479f9156 0x20be455882e8fbb 0x15d2425c8ab10e9) (w 0x22643c045759156 0x1e8644c87a08f03 0x1f1a3d4c8990f51 0x22643b447c79132)) (q (w 0x20c643d88308ed3 0x1e223b6c87b0ed9 0x214c3b5478990f6 0xb6429802c8ed7) (w 0x72001c80d0005 0x77c633401d901a 0x214e1a88a72901b 0x50c1258a7d070d)))) (q (q (q (w 0x217e110833104e2 0x218e08382890719 0x21961988271070d 0x235a43ac5b70d99) (w 0x1ada43dc91f0546 0x6ec2f4488d8b56 0x224e27f89609123 0x22564b084d111ad)) (q (w 0x233244bc5f312e1 0x232244cc28904e2 0x226644c88e704e6 0x24f2450c5ab12e9) (w 0x1c52454c6d90da6 0x225c4b948ab8686 0x24b45638916912f 0x22f630f85da9163))) (q (q (w 0x29ce38a88ab180d 0x29f619b83431231 0x2d1a458ca731161 0x29944694a738ade) (w 0x24d25a3c8dd11b2 0x1662603c6d90daa 0x7bc0964c6782b6 0x1c0b84c6f83d6)) (q (w 0x3bc0514171851e 0x9ec13c88c898e3 0x239c14788cc98e7 0x11dc3c24c7398e6) (w 0x31de07e8c7588fa 0xe1a63cc1a3181d 0x102263dc33105ce 0x2fe263ec46108d6))))) (q (q (q (q (w 0x6542f54c7f8a82 0x3206110824a832b 0x250a641c6dd1161 0xa144814c85866e) (w 0xa044724c8791d6 0x1e12643cc870516 0x2a2e2aa8a8b0a1a 0x26c4644c82f082d)) (q (w 0x32363dc89b09917 0x13c4250883f1099 0x1f0c08480a90162 0x154c2aa844f0f12) (w 0x1efc08440a989f6 0x29ae0a18a6a991f 0x3246084876d0f85 0x22ac649c843117d))) (q (q (w 0x325e3d48792992b 0x32661e287631031 0x1bfc381831f0c15 0x327615186c89937) (w 0x210a646cc8d013d 0x109c64c4c9f843a 0x128424f804907c6 0x80442f43b98772)) (q (w 0x328e224878e9943 0x2722652c5b70d8d 0xa8c3654ca7813a 0x32ae2d886c89953) (w 0x32b61a383450f09 0x1e0a657c87b0d95 0xd0c1264cb18262 0x80413e83869967)))) (q (q (q (w 0x32de1a189da996b 0x9ac0a18b831901 0x231a65cc8ab0686 0x3342904cbb8ef2) (w 0x189c54c8b84997b 0x213458f82cc997f 0x21742a94cc18ffe 0x255a662c8a51987)) (q (w 0x29ca663c98508fe 0x8044314cc98286 0x33360a5816e9997 0xba4667c131045d) (w 0x334e036825e99a3 0x8041c34cd58536 0x23e465a898c99af 0x336e14286b899b3))) (q (q (w 0x59e5988167070d 0x13f423cc4790aa5 0x337e5e486b699bb 0x210a670c1411365) (w 0x16bc4a94ce38ae6 0x11fc310867499cb 0x33a600e887899cf 0x2f0619b828b1781)) (q (w 0x154a595c4c51655 0x2c7a675c47f099e 0xcdc17082cd09f6 0x22fc42487fd043a) (w 0x250c15a88d6963f 0x1b2c27d8b2b19db 0x26c4e3810899df 0x2cac2aa8099013a)))))) (q (q (q (q (q (w 0x217442484fb09e2 0x22fc10e8ce3118a 0x230441f8cef097e 0x33be5c288dc938f) (w 0x1da24e3cb1f138d 0x13f4276879b0776 0x6443f087df0f16 0x26404e813103f2)) (q (w 0xb3c5f082cd070e 0x87419b82e104fa 0x21243fe88c10fd6 0x13f64638779117e) (w 0x235a58fcced0d95 0x2c7e58f8be189c2 0x271c27e84fb1656 0x25d429588c1107e))) (q (q (w 0x13c51b8b2a89fb 0x13c41618230938f 0x20ec42288170fde 0x874141804f1656) (w 0xcdc58f82c389f6 0x28de4ba86e50e2a 0x28da58fc6271371 0x13f637284fd0a56)) (q (w 0xd141a382c30151 0x28ac42e8715066e 0x130c35c889b114a 0x334251bc8f1050a) (w 0x33b61428cd1843a 0x33c6288850d0ecd 0x23c427e852b146d 0x7d433c44fd8dca)))) (q (q (q (w 0x13f627e8978946f 0x33ce4b1862712cd 0x26e267ac4e10d95 0x13f44b04cf78c42) (w 0x33e6320859089fb 0x1c0227ec4fd1211 0x1e843c94cfb8c16 0x33fe142897499fb)) (q (w 0xfd2680c1090aad 0x1c0b74d03800e 0x341e07483aa9a0b 0x8c2684c7c70265) (w 0x8741758d0b80a2 0x319454682309a1b 0x2efc4204a8d809e 0x34462748ca49a1f))) (q (q (w 0x235c67ac2b519e9 0x25cc31089709a27 0x345e31389449a2b 0x254a68cc4dd1949) (w 0x1ae268dc67508fe 0x113c2a94d1d8986 0x1f043c78cf11a3f 0x325c0324d218f7e)) (q (w 0x127a691c24d1876 0x1245224d258782 0x33c469287691a4f 0x1e3c3c989b10f06) (w 0x34a61da88429a4b 0x1ae444e8a331a49 0x4245454d258986 0xd2545c4c31a42))))) (q (q (q (q (w 0x13846544d2187ba 0x253c198892a9a57 0x2a361708a8c9a5b 0x2592697c3590069) (w 0x2592698c9670c42 0x16cc54d4d338c62 0x34de08388ca9a6b 0x242a69cc04d00fd)) (q (w 0x347a69dc90f0c4e 0x6441684d1f8a5e 0x34fe02484a09a7b 0x33b26a0c5d90321) (w 0x113c4de4a439486 0x1e2c43b8600937b 0x351610886a69a87 0x155223cc51308f1))) (q (q (w 0x1e1a6a3c8b710ba 0x34c03e4d099a12 0x1e3c3df40dd81ba 0x1c52084c1091a93) (w 0x13fc2958bad159a 0x1e3c0588c8e9a97 0x353668f8555191f 0xe22207c40f09d9)) (q (w 0x125a6a7c2e7020e 0x271435b4d518866 0xbbc2158784938b 0x1bbc37585531a3e) (w 0x354e38a8345068e 0x32ca6aac4d10d71 0x11641f94cb38442 0xd144d84459889e)))) (q (q (q (w 0xa145214d57868e 0x1ae44f38d0c9487 0x21745454d59850a 0x290c6ac8cdb114a) (w 0x1c5419b8345068e 0x42ba4a438dbe 0x2a3610e8a8c9517 0x2cde10e82eb166d)) (q (w 0x6426acc19105a5 0x10c43b34d5b8fba 0x1c3c6ab86751abb 0xbae1758c349abf) (w 0x290a6b0cc750ab5 0x108c20b4a438986 0x212424f84ed076a 0x216442b883f0f36))) (q (q (w 0x33544a540a98152 0x22ac521892711be 0x1b7c38a8337065e 0x1b7c16187149487) (w 0xa1c5bd42c39486 0x18b46ab882f0152 0x130c3a588f716ca 0x23ec47c88eb09f6)) (q (w 0xd1c1a283370586 0x13f429587150e22 0x1d9a054c6df043a 0xb0e6ab8d5f0852) (w 0xbaa054c0a912c1 0x182c38342eb843a 0x1adc4e18c808853 0x2042521c5a50286))))))) (q (q (q (q (q (q (w 0x16444b74b7b8ffa 0x358e0ac825c9abf 0x11626b2c05b00f5 0x42222cc5af000e) (w 0x3402084c5551a3e 0x16b46814d0198ea 0x35a604c84f09acf 0x35ae32a86570069)) (q (w 0x2c1403e804500cd 0x17d433a4d6d800e 0xb840b34d6f88f6 0x35c61708c6482cf) (w 0x359a6b4c5011ad1 0x130c66d4d6788fe 0x336e4608a7b11e2 0x34826b9c47d0aa5))) (q (q (w 0x336c4ba4d7586b2 0x2eb2054c9610152 0x336e2878d1d14b6 0xa1447840a98152) (w 0x25d44b080a91aef 0x35e619b87148153 0x32d619b82e11969 0xa0c59b8cd10ecd)) (q (w 0x35f640b88549af7 0x1e2467887c31a01 0x320448c4d019362 0x1b42708b9c9aff) (w 0x21d62748874973b 0xe1c4078a2b149d 0xcdc170827d0402 0x1d1c3a189731286)))) (q (q (q (w 0x16dc54d4d818dbe 0x13f46c089769b07 0x48a6c0c8f10152 0x361604880930186) (w 0x25ba546c27f1519 0x36264b98d878c4e 0x2eb26c5c78b0fc1 0x17fc33b4d8d89fe)) (q (w 0x1fac5904d8f83fa 0x8741418d8d1166 0x18b44b94d9185da 0x364c68089729b27) (w 0x6c6448d569a03 0x34046c983bb0bae 0xd1c6b4879b09da 0x217440b8337068a))) (q (q (w 0x1c4410e88b3116e 0x13fc36f88ad1456 0x8c200dcd911b1a 0x14ac00d4c89935a) (w 0xa0c590401b8ea2 0x24fc2de86cc9a03 0x363615184bf0982 0x3634250852b1a99)) (q (w 0x28ac42e8d0111a2 0x22b445b883f0fd6 0x29f42878bad1166 0xd1419b801b0eb6) (w 0x1b9c36f821d068e 0x26b45d6401b85da 0x13f400d8d4a935b 0x23c46c080a90dbe))))) (q (q (q (q (w 0x26c43108d5a8037 0x1c4c06d81d70153 0x6c4b044fd94ea 0x35363f582308037) (w 0x5ba6a4cd490215 0xdc0324d5b83a2 0x6e00d89789b03 0x363623e842f0ce9)) (q (w 0x1e1a6c8c77910c1 0x21742ab4d938f02 0x24226cbc0f91b2b 0xd6c697401b8036) (w 0xa24083838a9a5f 0x2d7627c8b5c9b33 0xbbc6cdc5ff0dd9 0x145417886ee9b3b))) (q (q (w 0x144c2fe86ea9b3f 0x144e6ce8d9f0f06 0x25da6d0c5b10d99 0xcdc4a18da38e9a) (w 0x263c142888c9b4b 0x59c4a44da79326 0xb8466c4167931a 0x16ac0b34cd99296)) (q (w 0x336414286b7050a 0x29ec3bc8da70e9a 0x1c5446088c70fd6 0x59a6d2c6df1b4a) (w 0xb8466b41678ef2 0x1de46d5c9431b53 0xb326d6c283114e 0x28ac66882cf09fa)))) (q (q (q (w 0x204440787eb0ffa 0x336417084fd9026 0x36b435b894b1b5f 0x8741418c851142) (w 0x25126d6c9730dbe 0xf341ed8db18b0a 0x1b413284bd027a 0x1adc27288a313c2)) (q (w 0x252c46882850b56 0xcbc19b870f14fa 0x22344ba4db38a4e 0x1de44468cd89b6b) (w 0x1c4c46088c714f6 0x4f40368d7e9b6f 0x13941ed8599097a 0x1de46d488d1128a))) (q (q (w 0x36d444d88a71382 0x1b7c6db861d0c4e 0x25cc6d68db30a4e 0xa1413e894a9aff) (w 0x36946d18d7f1b5b 0x4346b64da38036 0x2a1c14284d3166e 0xa6c26d8b749adb)) (q (w 0x35b44708b75823a 0x18b43c487ab0f86 0x1c441a383451252 0x1b7c2a387151156) (w 0x263c4c98379002a 0x226c515889d12ba 0x36966d388a50f66 0x11ec33a842f1a05)))))) (q (q (q (q (q (w 0xfca6d9c70f195a 0x4326dbc44f08ae 0x2c1406a87890f86 0x1c4c3178db9809e) (w 0x134c59b8db71b66 0x16ac36f8547000e 0x35626ddc28519a2 0xb469187e1007a)) (q (w 0x29d406f81db0c42 0xd0c1268c811372 0x47426d8b791252 0x33446d28dbb11c2) (w 0x20ac4e08a2b0f66 0x229454387fd177e 0xa1444e88a31136 0x264c4c78da712ba))) (q (q (w 0x1b7c10e83790e9a 0x16bc5e04b79802a 0x1b7c4c6894912b2 0x1eac3e18d6c9ab3) (w 0xd1c1a2862d0f12 0x1ecc38a88ab0e22 0x226c452893f1456 0x16ac4468bc1113a)) (q (w 0x32ec38a4d6d8dbe 0x369636f83371b52 0x25146d3c06d1809 0x1c44458832f0c4e) (w 0x226c4688a2b0e2a 0x36944a5888d1ada 0x1b7c2a382c11ab2 0x338c0c84d599b5a)))) (q (q (q (w 0xb44d887650fc2 0x1c4c06d803903ae 0x8c416782cd14ea 0x2a1c3fe8a2b19a2) (w 0x16bc35b889d1136 0x25244ac833705c2 0x36b436f821d131a 0x134c6db8db29adb)) (q (w 0x1b7c19b893f000e 0x134c6dc4db38b56 0x1c4c6d4862f127e 0x334459b8db314ea) (w 0x20ac51587b30ef2 0x22944538a87177e 0x223444e88a31136 0x2a26d9c6df0a8e))) (q (q (w 0x1c4c0ed80a981b6 0x334416782cd14ea 0x1fac3fe8a2b02de 0x204c408880f0faa) (w 0x8042d6800719b2 0x252c4ad833705c2 0x36b436f821d1b66 0x5746d84cd99ada)) (q (w 0x12f41e68265027a 0x29f446884db00da 0x149c19783370e1e 0xf0c281849e9b63) (w 0x36aa6d9c9b10ece 0x229c4f087791b62 0x36ae2d5888d1146 0x36ac4a583371b5d))))) (q (q (q (q (w 0x33666ac8d6d19b2 0x6c6d18b791b5a 0x210a5bcc6df043a 0x43403c80671516) (w 0x13c26587a90f7e 0x18b46ab87930f1e 0x2d941a383450c4e 0x2cdc38a88ab0e22)) (q (w 0x22945438a2b0f66 0x151c446889d1136 0xa0c1bc86df043a 0x247a3d4c01b12ea) (w 0xcbc3dfc8d719aa 0x226c51587151156 0x2a2e36f8285111a 0x7f40c585f70371))) (q (q (w 0x20e20dcc2e90262 0x33562408839803a 0x25cc3d48a8b12e9 0x2a2e2b788428f53) (w 0x874024809d0081 0x355e18e8bf08083 0x1efa6accc9b19f6 0x26e419782c316ee)) (q (w 0x35644b886210e26 0x1b7c26b8b110a66 0x228c5df85ab0a4e 0x3434676889b1456) (w 0xa14446889d150e 0x25cc4ba89770036 0x59a161cb790f52 0x1c5446088c70fd6)))) (q (q (q (w 0x1b7c4a483371782 0x36944a141679b5a 0x252a0b3cdad02ce 0x36b40b3898d1b4a) (w 0x6c1618dad1afe 0x11ec1e183ee82cf 0x357c2638cad079a 0xa142d58d0d12a6)) (q (w 0x189c31685cb19da 0x28ac38a87110c3a 0x228c44d8a871056 0x1b7c142888d113a) (w 0x18bc38942c392ea 0x1efe36f83450f53 0x14d42638d0d1b65 0x1efc6768a3308b6))) (q (q (w 0x2274543889b1456 0x247a588c285111a 0x36dc00388d716ea 0x1b7c2638d0d1b66) (w 0x26e41a38ced050a 0x1b7c4a98b110e26 0x20ac44e8a871466 0x228c44d8a2b0f7e)) (q (w 0x5414285ab111a 0x36cc6878d6e9623 0x16b46688d0d1af6 0x25d25bcc4c91362) (w 0x25cc00d82c31622 0x13f46d442c382ce 0x1b7c10e8cd889fb 0x6c0b382c31b5a))))))))) (q (q (q (q (q (q (q (q (w 0x14ec29b803482cf 0x326c28e8d588587 0x120641a84809623 0x247a0b3c16711e1) (w 0x287c36f896f1972 0x20d63a984e3194a 0x25c25e0c7531621 0x338c3b14cb996ca)) (q (w 0xd0c126878300be 0x247c6b78283166e 0x18840dc89531a26 0x1b7c10e8a1f12e2) (w 0x13645e088350ea6 0x231c3f587f5177e 0x32e446088bf1186 0x25dc41a8b071782))) (q (q (w 0x6e60b3801b12e6 0x250c41ac27d1b49 0x25c20dcc1b912e6 0x26e43108b379622) (w 0x32e62b989b29783 0x247a59bc753166d 0x2f063a98a1f1782 0x32944a9853316f1)) (q (w 0x18843a9896f1a26 0x37c09f8143166e 0x1fac3fa824d1902 0x247c1a18bc11182) (w 0x9ac10e8753143e 0x2c2c3a98a1f123e 0x2cde4bb854712e6 0x247a5bcc1cb0649)))) (q (q (q (w 0x28ac69587131a46 0x203c02488d70fea 0x36a41188d011026 0x14d44a1833705c2) (w 0x1d1436f821d0a66 0x336613386ca9783 0x20444a183371b51 0x1d1466c8bc1150e)) (q (w 0x13f25e0c4d912e6 0x253419b82e104fa 0x6e459b8bc1131e 0x59c36f821d0036) (w 0x6e613f8b2082cf 0x1f8a27ec1fb070d 0x59c4784b218eee 0x1fbc4538db482cf))) (q (q (w 0x2f0640088b8966f 0x3436456881709d9 0x343e284850b1959 0x1bb417585fd1959) (w 0x223444e8a59175a 0x18b466882ed0dbe 0x29ec67f8db49ab3 0x1c426b6c7151182)) (q (w 0x223444d8a2b1ab2 0x33fc59b89750dbe 0x59c36f89731ada 0xb342e88712966f) (w 0x1f6c2758d3c8ba3 0x87417686df0f06 0x1efc2fe85f305d6 0x28ac5d686ed1b3a))))) (q (q (q (q (w 0x226c52c8a870ffa 0x1b7c142888d113a 0xbae4b9897505da 0x20044d888c70f7d) (w 0x142428582cf0ece 0x8745d68d9d09d6 0x14d429982ed0dbe 0x59c1758b369003)) (q (w 0x7840e1821685d7 0x1d4c50f4b378752 0x2eb62828bac99ff 0x1d9c3b28509081d) (w 0x64416880ab0072 0x2d9431689b10fba 0x28ac1188cd10e22 0x22b43f5877b102e))) (q (q (w 0x1b7c10e8bad1166 0xb461a2834705da 0x20d466c87531285 0x2eb2168c97305a2) (w 0x1c5445f840f94b2 0xb4626c86df05a2 0x1b7c3ff88c10ba1 0x20d63a98cf48ba3)) (q (w 0x32143a98a1f123d 0x1c4a66cc4d90686 0xb3416787bf0152 0x1fac3bd8a2b19a2) (w 0x14cc5d688b3115a 0x2a617686df043a 0x16b40b583ed0cf5 0x17fc0fe849f09aa)))) (q (q (q (w 0x6440a583b50262 0x211c3e6879b0aea 0x1e3c3c984eb0fba 0x36c31086271362) (w 0xb3c3df871314ea 0x2efc3bd8a2b059a 0x22d4456883f0faa 0x8742a388011166)) (q (w 0x9ac35882ed0dbe 0x25cc66c80a90506 0x59c00d82eb05a2 0x52e0d481908153) (w 0x13c59689e70461 0x52c16641678996 0x5ae05488f08297 0x15b20d4c11d0751))) (q (q (w 0x14cc38842d18926 0xfb62468af685d7 0x164a26ac5af0d6d 0x14cc55945758c82) (w 0x20062b789ce8f9b 0x93e12681d9049d 0x115c423c0e11361 0x279e0758070939f)) (q (w 0x33d257bc741187d 0x19743964bad8e76 0xa9c55d4cd18a82 0x8c451a84a099b3) (w 0x34f61768505146b 0x273a6acc8670ced 0xa5c12e4d6d8ece 0x368e1b382d69aff)))))) (q (q (q (q (q (w 0x8ba074c0e9023d 0x16ac33c4da58d5a 0x7540c74da98402 0x19d451286b6831f) (w 0x71c05f832c83ab 0x2caa6d5c2dd05ae 0x1fe43574dad89f6 0xc8419180249b5f)) (q (w 0x36ce2de840a9b63 0x22b26dacd910711 0x170c3664db78f2e 0x36ee41e85549b73) (w 0x304a6dec20110c9 0x1b2a6dfc6d30c4e 0x370e2708dc1856e 0x13646e2c7531511))) (q (q (w 0x372629e89e89b8f 0x34d26e5c6d31649 0x1b7c5dc4dcd8c82 0x373e19e824a9773) (w 0x374635c8a5b1649 0x1c4a6e9c1a10bd1 0x1c0a6eac3491876 0x14bc3884dd78e9a)) (q (w 0xe042ad4dd98c5a 0x21744518bbf0cf2 0x1ccc3924ddb914a 0xe2c05983869bbb) (w 0x30b661686789bbf 0x30da0b3c28702cd 0x85a6f0c6df068e 0x15bc5284de383ca)))) (q (q (q (w 0xc1416b4de58c3e 0x37a618582d69bcf 0x50c13c8a6d1119 0x29b63cb889a911b) (w 0x144a6f5c04f1a79 0x14fc39445138db2 0x36006807a9bdb 0xc063b688050601)) (q (w 0x1baa402ca5b1a39 0x1d2c5794def8a2e 0xcbc04b82d895e7 0x14ac36e871509e2) (w 0xd2c030824c9be3 0x366e17e8d9a80c3 0x1c526f9c039013d 0x37d61a5824d01be))) (q (q (w 0x1b3a6fbc6350f1d 0xae26fcc7510b7a 0x131451a4dfb8b7e 0x37f617b804f0a1e) (w 0x37fe370856f0fc5 0x2f42700c5b90d99 0xcc459a4e038c42 0x29e41c44b3584d2)) (q (w 0x342a703c6b91c0b 0x4c44e44d0b85ea 0x382e17b83869c13 0x8bc125816582ca) (w 0x231c3f587f50ef2 0xcf410d82691182 0x7c41ba4e0d85ee 0x384626386b89c1f))))) (q (q (q (q (w 0x384e4088a591649 0x15fa70ac7670f4d 0x364c0044e1788ae 0x38660d082dc9b27) (w 0xe1a70dc6430ebd 0xbcc1178e1d835a 0x2cf659e81489c3f 0x19e2667c2f3199d)) (q (w 0x388e1008e2188fe 0x1282712c74f1525 0x1d0c5494e278a0a 0x38ae36b86ee9c53) (w 0x1b545454e2d8a0a 0x38c618882409c5f 0x2722719c3bf1391 0x88c4214e35806e))) (q (q (w 0x7640e783869c6f 0x38e652c8810839f 0x38ee10082f71825 0x38f614d806d1549) (w 0x1a1639686850e51 0x38fe06980d50e29 0x1e12720c7310e51 0xf3c1f84e438682)) (q (w 0x3916083807887e3 0x2b42723c48d0d39 0x18c45e84ad180b6 0x392e03782649c93) (w 0xbec726c50b0ddd 0xfc600383f09c9f 0x2a8a1a7c809069d 0x1a042b448098b6a)))) (q (q (q (w 0x394e07580a29ca3 0x1c9a72ac7310e4d 0x195c6e94e578ca6 0x26b64d68a0c9ba7) (w 0x1b3a72cc35d15ed 0x1bc12f4e5b8b7e 0x397e2718df89cbb 0x329256ccad90945)) (q (w 0x138c3634e6189c6 0xa641a88c0c9cc7 0x2c463a68b109ccb 0x211a733c7330dfd) (w 0x2fec35b4847889a 0x28a5fdc26f0436 0x31c0904e698182 0x39b60e182189cd7))) (q (q (w 0x1ad221ac4350835 0x7fc3c24e6f94da 0x41428885549ce3 0x86c134824a9ce7) (w 0x105c41887bc9ceb 0x92c30e8adc9063 0x350a56ec3431372 0x38dc3b44e77885e)) (q (w 0x12543aa856c9c6f 0x38fc0e989b09cf3 0xe2273dc71314ea 0x29ec3bc86b90a9e) (w 0x381a73ec8b31172 0x39f4377854b0a92 0x152e10986a68a93 0x1cec5314e078e96))))))) (q (q (q (q (q (q (w 0x39fe1af87269cfb 0x3a0e39a8e818cbe 0x150c742c3610e51 0x2a7c7418e87806a) (w 0x2cc3c24e898e6a 0x11e42a9855508ea 0xd34403878288f3 0x164a403c2ed05fa)) (q (w 0x3a362da8e8b82aa 0x3a3e30583230e05 0x2aaa748c4c71355 0x3a4e38186ff062a) (w 0x13b406c80af1919 0xc4c38040af89ee 0x3a4c28e8bf11556 0x12545848c52991b))) (q (q (w 0x7843504e958b66 0x3a663268e978b2e 0x3a6e325853708e1 0x14ec2b280e50979) (w 0x110c74c8e9b006a 0x314c74a83c90652 0x12542d983db09ae 0x3a6605d80a29d2b)) (q (w 0x3a7622280cd0049 0x1bbc2fe82f10f05 0x16e45184e9f8dd6 0x7460e887a89d43) (w 0x92751c76f10fd 0xc3c0124ea58396 0x324752430d861a 0x17b2752c23f0476)))) (q (q (q (w 0x2dec1664ea78346 0x2196198822110ca 0x24d25bdc779070d 0x3aa648b893d1992) (w 0x1b22755c31105ad 0x1a7a756c5bf0542 0x309c12e4eaf8426 0x51a758c3510522)) (q (w 0x2eba759c02d0f9e 0x2994287888314b2 0x3ad60838bb294cb 0x120a5ecc5f317b1) (w 0x20e42414eb7906e 0x3ae60d883869073 0x155275dc74b1569 0x28b45e84ebd81fa))) (q (q (w 0x3afe2d486b4945b 0x1136226845b0ce9 0x1bb2760c0570481 0x5b2761c6d905ce) (w 0xa245624ec5825e 0x18ec6354ac5800e 0x3b2614c8c0c9d8f 0x3b2e317834918d5)) (q (w 0x3b3620685f10bcd 0x19da767c4ed0dd6 0x39c2768c5ff03fe 0x9d41284e7183f6) (w 0x145c1e1849e9da7 0x142c28487669dab 0x3b6605a83889daf 0x4b276dc6050dfd))))) (q (q (q (q (w 0x14ac5784b339666 0x61c093818495e3 0x2bc45668bda9dbb 0x50c4354edf89fe) (w 0x10c4215855a90d7 0x6c40db838c9dc3 0x3b96361825e9dc7 0x1c4a773c50f17b5)) (q (w 0x33d40384ee9974e 0x192457a4eeb943e 0x18fe751863e95eb 0x2ad2751c127147d) (w 0xb9c42f4eed8e6a 0x3bbe1ab872690bf 0x9725a7c331169d 0x68c2f44ef1829e))) (q (q (w 0x3bd618887069de7 0x3bde0d981af02d1 0x36f277cc52f1565 0x9b41184efb85ce) (w 0x16b46734efd809e 0x143c4028bda99cf 0x1b414a82609dff 0x3c0e1b3825c9e03)) (q (w 0x1af2782c4ab0d8d 0x13fc2a94a25944a 0x50c73a4f078a56 0x9a45cc4f09867a) (w 0x1f4568816c9733 0x8f2568c7b10faa 0x3202785c2df0086 0xcbc3894f0d8686)))) (q (q (q (w 0x3c4618587029e1f 0xf7a564cac90069 0x194c2cc4f1388ca 0x302e36f8c0a9e2b) (w 0x1f32455c6df1155 0x193474647cd8dba 0x2d462b78b509d1b 0x338a0b8c5af02e1)) (q (w 0x130466e4ce38dc2 0x35a63728d689e2f 0x367a6cec6d91b39 0x9f46674d9f8db2) (w 0x37f613f8dfc999f 0x1dca6bcc6df1af1 0x1b7c6044773851a 0x37ae10e8dea9813))) (q (q (w 0x5aa6a5c6d91a95 0x87469e416b844e 0x22362d2888c9a7b 0x2a25ecc6d517b1) (w 0xbfc40340a98e12 0x147c0108522900f 0x198401986628a3f 0x198626887728a47)) (q (w 0x2a20b5c70902d5 0x16846f240a982c6 0x1dce17b88068cc7 0xd2403c22115b9) (w 0x3c0c24add83de 0x3c6600781869bcb 0x27fa78dc36f17ed 0x179c44b4f1d81e2)))))) (q (q (q (q (q (w 0x10ec1e44f1f8be2 0x1992790c4070812 0x196c3934f2383e2 0x3c9e32c87249e4b) (w 0xdb47924f298a82 0x3cb609582dc9e57 0x3916027827f1c89 0x2caa797c15304b9)) (q (w 0x36ee26281071b76 0x3cc622e84330935 0x353a799c04f119d 0x232c48082730662) (w 0xdc279ac90311fe 0x9f44734f3781e2 0x36dc3754f3984d2 0x2d161348b449e77))) (q (q (w 0x3cf6480822111fd 0x13b40ee845510f9 0x28ac40b87150e22 0x3d065668d789e7f) (w 0x1c6a7a1c46b1529 0x2ee27a2c843117e 0x5440c14f479456 0x3d2e0a98b129e93)) (q (w 0x2e927a6c01b1201 0x12642b14ba58da6 0xd0c11082529e9f 0x3d4622e8d5084a7) (w 0xd27a9c17b0021 0x8441d74f5582b6 0x3d661b08bec9eaf 0x1c927adc5c10d4d)))) (q (q (q (w 0x3d7e29e8f5d8c9e 0x13d427680db1be5 0x3d8608e856a9be7 0x3d8e17c81ff070d) (w 0x3d9611086e51085 0x37927b3c7551d5d 0x18c44864de58b82 0x3dae07a80349ed3)) (q (w 0x14145ed4f6d83e2 0xf742468e9a9edf 0x3dc632f872c9d37 0x164a50bc5bb142d) (w 0x119420d4f738b72 0xacc3a88e5a9eeb 0x50c2d385829cb7 0x3a3e74786fe9eef))) (q (q (w 0x1b9438083111261 0x3dee37289309ef3 0x3dec7bec1a305b5 0x3de437e860b0182) (w 0x1b4c4c84f799d1e 0x1b5c4cb4f7f931e 0xcf438c4f818dba 0xf4423a83f29f07)) (q (w 0xb5c0f5872c9f0b 0x304433a4f8786d2 0x3e2e4cd86b49f13 0x9842ca8f1d0b25) (w 0x19fe33f8e509e3b 0x2fda728c60b0bd1 0x1c9c3928a9f01ea 0x154153823c9f1b))))) (q (q (q (q (w 0x3e4671c8ec29f1f 0x12f27c9c74f1501 0xdac4ff8f9580e2 0x3e5e29c8c3f0e4a) (w 0x159c2b5843d0931 0x24740a189629f33 0x264419e89489f37 0x3e7e2638ebe9f3b)) (q (w 0x9027d0c5270e51 0x36c43808fa38392 0x3e9e39e8c3e9f4b 0x28a7d4c29f19a5) (w 0x29b44d34fab817e 0x3ebe10e82811f5b 0x165a7d8c281134d 0x16cc32583d987b2))) (q (q (w 0xb5c0768e689f67 0x6dc1804e6985b6 0x23c42d2896e9f6b 0x288e36b8a229f6f) (w 0x3ae270ec1b31c39 0x29d443e4eb9836e 0xd4412e4fb98e26 0x1cb423585989f77)) (q (w 0x1d246464fbd8cba 0xc241838024991b 0xb6c07680a29f7f 0x1a6634c85669f83) (w 0x3eb27e1c65f0e4d 0x14f45f64fad8ade 0x2fb6392872701ea 0x37b20cfc19f0069)))) (q (q (q (w 0x1944327803506c2 0xd26f6c73f17da 0x3b5c74f4fc58c9e 0x29d429a878f1362) (w 0x29646ce86e50e2a 0x226c51587bf113a 0x343c3c78e9e9daf 0x343e1a38d9d0dca)) (q (w 0x3b5c687862d05d5 0x226c52c8a2b0f7e 0x1bfa3dfc6e5113a 0x8ea55ec703157a) (w 0x3a7e16f8d0f826e 0x288a76bc2011b31 0x2f1c5394fc794b2 0x10c471a4bc78c62))) (q (q (w 0x26dc70f82310172 0x29643bc824d164a 0x22fc46387eb0fea 0x9a410d87131182) (w 0x3a42b14e3585ee 0x9ec48c40e98ada 0x9d44664fc9851a 0x30fa7e4cfc911a2)) (q (w 0xc4c6214fcb8e66 0x3f363a88a809887 0x2b4c56a84e90b8d 0x3f4609585ee9f9f) (w 0xc4c38081bf1cd1 0x39ec05a8d5c9fa7 0xe246368b250362 0x204c45988c11c16)))))))) (q (q (q (q (q (q (q (w 0x38d26aec2f70da6 0x1b4c19e857b0ae2 0x50c780891e9c6b 0xc645034e7b827a) (w 0x3f5628284f4940f 0x334c5028ae31529 0x28162728f0100da 0x8f27ebc15704c1)) (q (w 0x3f143934fd980aa 0x16d47034fc597fa 0x37de31b8df69c0f 0xe9c1d4820d1861) (w 0x30416c4c318566 0x11140e280251fb7 0x3f7e0df82d69fbb 0x3f741d580c7004a))) (q (q (w 0x155a7eec4450e8e 0xd9c39645579532 0x3f8653c86bc9533 0xd27f1c75f0e49) (w 0x9727f2c65d0cbe 0x70410b4fe786da 0x164c0af8ac89fd3 0x1af4541807a9593)) (q (w 0x308a541c28f000e 0x12642b24feb94b2 0x3cba24cc0c5019a 0x19643964fed8526) (w 0x60c0e082189fdf 0x4420441c1830a 0x3fce06580569fe3 0xb9c6a78fc71021)))) (q (q (q (w 0x16ac7f08ed69a9f 0xb9463a4fc789a2 0x19e01b80669fc3 0x47a7fac2931fad) (w 0x197462e4ff7818a 0x304a7fcc15d006a 0xa4c6064ffb8402 0x2dee5bd88b89ffb)) (q (w 0x3ffe324873f0e55 0x3db2800c1011a71 0x78c3514f6d88de 0x401678e8ec8a007) (w 0x401e0ab82990b6a 0x3f5a804c35105b1 0xd6c6ba500b8532 0x1bc1ad82649aeb))) (q (q (w 0x403e4fb8598a01b 0x40461b183650069 0xbdc1c4501387ba 0x392e1b78e4aa02b) (w 0x405e26584c711a5 0x253280cc06f1fc9 0x34f6027892d1a7a 0x36ea1ecc65d07b1)) (q (w 0x81c0be501b89f6 0x407e29e8ddca03b 0x98a1ecc5bb07b1 0xdbc01a415382a6) (w 0x408e3288e54a043 0x4096036829b04c5 0x30fc392836f13fd 0x409e03684db097a))))) (q (q (q (q (w 0x3fe25e0cbc1059d 0x30127fcc36d06de 0x40a67fc872d2032 0x40a42a0865f17f1) (w 0x12ec6334f8d9f1a 0x1c745fc815f04ca 0x3e362a08f8d0e42 0x1414592502ba052)) (q (w 0x23bc2d58966a05b 0x339667288f08b57 0x1012817c5391799 0xa2c66b44058652) (w 0x329e04c8ca6a063 0x28962668a251691 0x364e08281071b25 0x1e5a819c6530e59))) (q (q (w 0x125457d5035844a 0x111421b8ea695f7 0x40de0608525014a 0x3f627a4c1371e91) (w 0x1c0281cc025140e 0x61281dc3210c22 0xeb281ec2130b6a 0xb4281fc20706b2)) (q (w 0x18cc2c042d18eaa 0x37c03e50418282 0x1aea821c0fd0aaa 0x3d82822c2870b46) (w 0x14144c050478eaa 0x3c407582dca093 0x41362158fb4a097 0x15a827c9b50495)))) (q (q (q (w 0x414611d82410556 0x262a572cae50e29 0x25ba829c6d30daa 0x343a82ac9710ade) (w 0x414c3895057855a 0x25c4318896ea0b3 0x262282cd05920b7 0x8ea82ec6d30db6)) (q (w 0xd747f1505f8522 0x3e6e7cd88ee9fc7 0x187c830c56f1119 0x23ec494898120c7) (w 0x41964c9898f1312 0x243c4b38a8d11b9 0x1602833c9371292 0x30c02c50698ade))) (q (q (w 0x1ad2835c0910126 0x2f1c4c04ad995b2 0x925e3c9971312 0x6c498506d8272) (w 0x41c638a8978a0df 0x265a839c7550d45 0x7a42f45075a0ba 0x414c83a507783e2)) (q (w 0x1d663ac8562a0eb 0x247c7248b811991 0x41e6478896f12e2 0x4b283dc36b0069) (w 0x225c4bb507d833a 0x420656888c0a0ff 0x250a841c21d1211 0xbdc48450858402)))))) (q (q (q (q (q (w 0xfdc1e350879286 0x84011832a87ef 0xffc21d83caa113 0x28ac82d87128797) (w 0x130c4b043ff9136 0x423644b86eca117 0x423e49e86e31315 0x423c36f86db1269)) (q (w 0x42463a586a2a11f 0x8f2849c1431001 0x1d4450f50958556 0x2424137891ea12f) (w 0x3da67b4890aa133 0x243284dc03306e1 0x242c482890714ca 0xb84167509d921e))) (q (q (w 0x2a4489509f843a 0x2a649d899711f6 0x42864998627126d 0x23a2851c3970ac5) (w 0x3922754c9331d52 0x9ec46b4b819702 0x29e481850a5923e 0x40c613a86b694f3)) (q (w 0x429e52c86eb12ed 0x33d2848c2112121 0x1d1c50f50a98e8e 0x42b64578976a157) (w 0x4152853d07f214d 0x3bec47850af8b32 0x42ce0198376a163 0x400a85ac2910479)))) (q (q (q (w 0x1f5c4a1500383e2 0x290c47d50b79262 0x24ec49489811326 0xbb417389029487) (w 0x3d863a08f60a173 0x1c927e3c28d1f8d 0xa4c11f50bb83e2 0x42ce01890b2a17b)) (q (w 0x42fe06580cd0481 0x238a860ca971709 0x25b448a894f1b76 0x17cc30f8e3aa187) (w 0x17cc49250c58daa 0x3c401a50c79246 0x432e26188eea193 0x24fa866c2a90479))) (q (q (w 0x18c44c250cf970a 0x18844bd50d192fa 0x241a868d0d10c4e 0xcc44a14f359e6a) (w 0x290a869c931123e 0x24a44a682790662 0x290e49d899311f6 0x24c286ac20b0d45)) (q (w 0xd0c4984c85990a 0x237a86cc91f21af 0x436e44a8969098a 0x4376326820b20e5) (w 0x437e12e81590069 0x24c279ecbf31e79 0x6642f650e18db2 0x43960cf85e8a1c7))))) (q (q (q (q (w 0x439e496833d122d 0x1bba874d0b91261 0xbc33450e1a1c2 0x43b609a812ca1d7) (w 0x43be49988ab1241 0x189c49288ab126d 0x26e448f50efa1de 0x43ce4bc90f19262)) (q (w 0x17b287ac89b1456 0x43c287bc5e703d6 0x88448f50f19456 0x43ee6338034a1f3) (w 0x23c287ec6e312e1 0x43fe33b9085a10a 0x2e656c80b91779 0x2ea2880c7f50ffd))) (q (q (w 0x440e1d383ab0562 0x312a882c15904c9 0x6c433a4c4b817e 0x441401a41b18cf2) (w 0x4426149823aa20f 0x1c4268bcd171291 0xcf449650efa1de 0x24cc19b8944a217)) (q (w 0x34b6696893ca21b 0x443e49a816b1219 0x240a888c5f30ced 0x345c38851139772) (w 0x252288ac6df1af2 0x27942f989370fae 0x24b24f2c6ef0dd6 0x1bbc85c8901164a)))) (q (q (q (w 0x21b60a1886ca22f 0x24f44808dcb1259 0x446645486ef2172 0x12f288dc6271771) (w 0x2b345dc511d87be 0x22a4377511f8fae 0x3d067a087d6a243 0x90411d82af00ad)) (q (w 0x25141988920a247 0x23945c388fea24b 0x247c1a19078a24f 0x57c12e51299262) (w 0x24c40b58908a257 0x43dc334512d92f2 0x41f401a50f78bce 0x41f40a68034a0fb))) (q (q (w 0xd40ac907ca25f 0x44ce19e8942a263 0x247a89ac61d19bd 0xcf483c5133a266) (w 0xb7283cc91f1286 0xcf449051378346 0x3e744925139928a 0x44ee10d891e9f3b)) (q (w 0x4b289ec21b0cc5 0x3d5483e513f832e 0x11ac2378598a283 0x2d943108c24a287) (w 0x451636d8cde984b 0x4356328873f21a9 0x1ada8a3d0d10e21 0x8543515149990e))))))) (q (q (q (q (q (q (w 0x2f1e83a8bc6a297 0x23c28a6c73717f9 0x248a8a7c91f170e 0x1a8a8a8c947158e) (w 0x1bba8a9c46108de 0x131c4a951559126 0x9d413c88eaa2af 0x131c4a849a19342)) (q (w 0x456e35a8b9122b3 0x45764a18ac7123d 0x458644d915f9456 0x458e493833d1295) (w 0x251c4b28e4511b5 0x7ac2cc5165921a 0x1a642b2516783ce 0x84c14c83a48d33))) (q (q (w 0x1c443189150a2d3 0x254c26488d6a2a3 0x45b610583aaa2d7 0x45be16b81df074d) (w 0x199a8b8c62112e5 0x65c16e517388de 0x45de52e86b4a2eb 0x22fc8bcca59216d)) (q (w 0x29f653e8d2ca2f7 0x45f601880e51f31 0xcb28bfcdcb1211 0x130c8ac5181838e) (w 0x45b61a9916ca2b3 0x30aa8c1c4db208d 0xa9c81c5185a0ee 0x158c1cf8564a073)))) (q (q (q (w 0x2b3e5678712873f 0x373a8c3cdf51a45 0x50c664821b13c6 0x121e24386a2a313) (w 0x25428c5c64f0d45 0x26528c6c95d0a1e 0xc1c7ef4995a2c6 0x3f7e8688712860f)) (q (w 0x1c447ce86272271 0x189c7c14f9d8e2a 0x1b4c4c08929129a 0x1f27bfcf9d1efe) (w 0x5046ad40d581aa 0xa1414788ca9ab7 0xbb410e82cc9f07 0x35606f80d49f3b))) (q (q (w 0x115c4428b7f16a1 0xb9c7fd444d889a 0x21ce43988c29ff7 0x24d2889d1131201) (w 0x23228b1c9330c62 0x97a8c7c28b051a 0x1b415f51919a5e 0x17960c785e4a327)) (q (w 0x465624a84d70ac5 0x2ee07180bb023d 0x2bea8cbc30b0e09 0x46663aa8afb823a) (w 0x3932721ce4f1c85 0x3b643774e4d85fe 0x1de444e8a5905f6 0x34bc86f4ed9914e))))) (q (q (q (q (w 0x467614883d72337 0xd28cfcdb10e0d 0x390a8d0c35306aa 0x4741d74e43867e) (w 0x241fa51a38562 0x46963aa8abe87eb 0xe9a8d3c4c7127d 0x84c1528755140e)) (q (w 0x24bc10e8906a353 0xb841408386a357 0x307636d8c1ca35b 0x46be7df83530755) (w 0x65662286470329 0x1e5a323c7f30495 0x7a416c51b1843a 0x341e07a8d06a367))) (q (q (w 0x238281ad0350ec5 0x46d646788d10fae 0x46de06180c50479 0x263c4a6911b1275) (w 0x46e60d1812ca237 0x235a80ec14d2039 0x46f635a91bb8996 0x46fe4a282811215)) (q (w 0x1c0a64fc6df193d 0x34408551c193aa 0x471644990b6a387 0x15a28bcd1791139) (w 0x21b448f51c78236 0x24c28e4c8f11286 0x1c9a8e5c9431d86 0x43f449851cd86da)))) (q (q (q (w 0x250c5928908a1fb 0x160c1248796a39f 0x1a161b38684a3a3 0x210a7e2c3671f89) (w 0x1b8c8d851d38442 0x3e7636c8f9c8dc7 0x1caa8d8c0e706e1 0xe928eac65106be)) (q (w 0x3b439651d7841a 0x39c0788092a3b3 0x27440de832aa3b7 0x3f8e7f1872ca3bb) (w 0x3a1245ec56f1179 0xbc33251df8e82 0xb8448451e18062 0x24241408942a3c7))) (q (q (w 0x479e1408908a3cb 0x247447f8b2b1199 0x47ae14688caa3d3 0x237284dc0312135) (w 0x259c4a4890f1c8a 0x259408388daa3db 0x24b472288cea3df 0x23228f8c92f1202)) (q (w 0x23bc47288eb1c8a 0x3b0c1988bc0a3e7 0x2f0611086d905ce 0x1da28fac3311519) (w 0x124c50351f78ae2 0x47ee82d8978a3f3 0x24c27b4cf691229 0x327c48451fd8442)))))) (q (q (q (q (q (w 0x321472451ff9262 0x32a62738ca8a403 0x8fa901c4e715a9 0x2bfa902c12f0086) (w 0x138c6e252078e76 0x3e267c486eaa413 0x2f5a905c4e3151d 0x189c4bc520d8552)) (q (w 0x4846222861aa41f 0x25ca875c03121d5 0x189c4cb520fa41e 0xa0c4665213931e) (w 0x1d14905521584d6 0x485e0e4823aa417 0x25e290ccb21093d 0xcdc546521b82d6))) (q (q (w 0x24244bc896111ae 0x280a90ec9431262 0x7243804a0385c2 0x48862d388f0a43f) (w 0x488e222843d0d4d 0x8f2912c4e12439 0xadc36649df93be 0x15a914c4e1244f)) (q (w 0x35346ae522b817a 0x35726a6c27f009e 0x13a4366522d8f36 0x420e8418930a45f) (w 0x2342918c59f12a5 0x3532919c26904da 0x1b226a6c2e7043a 0x1f644455235852e)))) (q (q (q (w 0x48cc13988ca8fb3 0x353619b8d4c9117 0x1e5a91bc2b70d9d 0x1cec36452398ade) (w 0x25642d088eca477 0x169c2cf88f6a47b 0x315424b523da47a 0x1384366523f8d4e)) (q (w 0x490e26e8a30a483 0x4902922c4c511ad 0x3c6c7205247855e 0x514834524993d2) (w 0x18ec38c46338c66 0x18a44d85069867e 0x18ac0e78580a497 0x493607f8554839f))) (q (q (w 0x3bc40a7836d0381 0x2cec2a8867aa49f 0x3c620d6c1ad036a 0x72c74e4f198562) (w 0x3a660718e989d3b 0x4752928c29115f1 0xde444551d58e7e 0x29f61608a7c9117)) (q (w 0x409a690c15f1a41 0xa6481f50278a72 0x494e3a08beca07f 0x477a848c6112121) (w 0x7c0ca51df8a7e 0x2d1610d8b44832b 0x3f52722c4c51c89 0xa545024fd58dae))))) (q (q (q (q (w 0x293e36e8a4e940b 0x4102822c4d32089 0x169c1f850418ade 0x169e0118fa487e3) (w 0x289237ec6fd1fb9 0x16bc5414a258b52 0x3e961a9916e9507 0x466a7eec27d2311)) (q (w 0x301c4f2516f8522 0x301e36c8ffa93cb 0x11625f4c4e917d1 0x1b84660445989a6) (w 0x390e3698e429983 0x3dd279fc6dd1e7d 0x7a42f790770872 0x3fee54a8599006a))) (q (q (w 0x1c9429e872701ea 0x2af28c4c6530e72 0x40ee3a4903b17e2 0x2a7c39285431ff5) (w 0x3ac272bc6531cae 0x1684849430f861e 0x3e3e18c8f8e9d63 0x2a0a37ec6fd1851)) (q (w 0x1c248374a8389a6 0x424e02884a09ff7 0x466e02885110941 0x4ca248c4911559) (w 0x124118823504fa 0x1e0c3c387630f8e 0x139424a8888846b 0x139408985668f8f)))) (q (q (q (w 0x2ab623187249113 0x23c292ac27f1199 0x1c9a92bc2e11942 0x19443934bf797ee) (w 0xd7c92dc73724b3 0xad42748df8a4bb 0x3c961af8f249bf3 0x1a7a92fcaa70dd5)) (q (w 0x235a447c6a5111e 0x2bba930c9430372 0x2bbe3a785bd092a 0x373a91bc5bf246d) (w 0x170c3674e359c6a 0x10c411a52638566 0x31b47278b251b36 0xa7c0a9423585ee))) (q (q (w 0x31b61b6925a82a7 0x277a6a3c1071a8d 0x277e5198a5916de 0x32525b7c2ad183d) (w 0x265a60fc6df0442 0xea264ac6d90dbe 0x1ca2932c3af03c6 0x86c79d507ba0f6)) (q (w 0x48be2de922ea4cf 0x86c19e82692459 0x187463c522d8da6 0x1c543889269865e) (w 0x3cb67968264a4d7 0x13a4913c5c3244d 0x49be0fd8676a4db 0xe0638c83810cf1)))))))))) (q (q (q (q (q (q (q (w 0x1562938c0ff0ab1 0x230444288590702 0x144408185548703 0x49ce10d879a8207) (w 0x48b293ac36b0e51 0x38d610d82691c6a 0x49de23f8e710cf1 0x49e619c81fb0715)) (q (w 0x1bba93dc2f518e9 0xbdc2878dfd0d56 0x388293ec99711c6 0x219c5b34e218b3e) (w 0x5a2433c5a11d62 0x187c43347d98fb2 0x1b5430f8c1290cf 0x25dc4b885a10402))) (q (q (w 0x49fe4b7894311e2 0x2982940c7370cf9 0x2caa530c7510b7e 0x32243774b219642) (w 0x2b9e0368ae69913 0x3dfa941c1e50309 0x4a1637386d3174e 0x4a1e26e85c30d8d)) (q (w 0x30720e3c1c70275 0x2ce2944c559152e 0x9c44724b3984d2 0x2e045a8528b84d2) (w 0x3cbe1b18f2e9703 0x4a3649f8a65128d 0x25f447985ad12a9 0xa846dc523da47a)))) (q (q (q (w 0xa5c2e386cca51f 0x33a66748602a523 0x6e2949c7c50265 0x250446a890705c2) (w 0x32cc88541b9925e 0x49b490e510b849a 0x4a5e8e48930a52b 0x1024203843b0935)) (q (w 0x10ee10d8dfc880f 0x126e26084c511a5 0x4a6600e881f0789 0x44e68a891390e29) (w 0x24228a8c7431d59 0x250c48f88d70876 0x45fe8bf89428877 0x22b489cca2b2271))) (q (q (w 0x1a740f28214a537 0xb7c3b8529d8d4e 0x23ec78489288ee3 0x3c264c08913129a) (w 0x45fa8d9d1b305b5 0x16fc914517f8a1e 0x247443688eea53f 0x42da950c92f1282)) (q (w 0x1bf478852a38a1e 0x13746dc46fd8e8e 0x4a961368b889b73 0x4a9e010801f0c35) (w 0x306610583591831 0x25ca954c3570e51 0x322293fd07f24fe 0x2422955c21b04d2))))) (q (q (q (q (w 0x4ab6460879b0436 0x3bf2957ce3f0711 0x1b4c5674efd8436 0x1dce6ad8772959f) (w 0x37046adc5c70d8d 0x30c1d752b189ce 0x4ace10d8a1c8187 0x30ba774c6d31dd1)) (q (w 0x30be3698715159a 0x48864a9922112dd 0x324a956d2ad1fbd 0x1aa450e4c938436) (w 0x16840a189e10b02 0x484c945821b0fee 0x24a44898f0911f6 0x26044cb898f129a))) (q (q (w 0x4ad63a289769e13 0x177295bc5a116cd 0x77c16b52b98ade 0x4af677e88d6a577) (w 0x2822797c2a11e5d 0x222c92a52bf855e 0x4b0602788d6a4ab 0xbdc93f52c38942)) (q (w 0x164c2368594a58b 0x165456e8590a58f 0x25c48b88978a593 0x34c6698896ca2e3) (w 0x16542c881ef0ccd 0x44ee89d8908a597 0x298a966c7471e21 0x21cc5e84a638e8e)))) (q (q (q (w 0x199a439c6db0bb6 0x27fc2c952cf83e2 0xb6a968d2c9152a 0x11945ac52d3832e) (w 0xad443a52d588d2 0x318e0108c62a5af 0x4b660cd86090bd1 0x164a96dd13b24c1)) (q (w 0x164a0f3c1e703d6 0x16420f2c1e503c2 0xb6a96ec46b08de 0x2e9c38852df8252) (w 0x2c5401a4ba78da6 0x4b863fa8b38962b 0x27aa971c7510ff5 0x46dc09152e5953a))) (q (q (w 0x4ba61b48fc2a5cf 0x242243ac2af10e9 0x1d1436352dba5b6 0xa8478e8c0ca5d7) (w 0x195c7454c0d82ae 0x4bb617b822e9d17 0x4bbe15c85c70d91 0x1fac3bc92ed1e69)) (q (w 0x3cd679e88b31172 0x4a0e01a8add2505 0x4aaa976d08724fd 0x166c92052f185ee) (w 0x4bd613e88c8a5e7 0x235a97bc64913e1 0x4be64b0895319d6 0x235a97dc7371955)))))) (q (q (q (q (q (w 0x4141c452fd820e 0x165e0aa8596a5ff 0x23c4980c279123d 0x4c162d48952a607) (w 0x244a2efc6a90bbd 0x25ac49d894d1ae2 0x25cc40089709ae3 0x4c1e45189e112de)) (q (w 0x300c5bc53098d6a 0x4c2e07f8e7096f3 0x254a986c61f12dd 0x29ec7c5530f8b46) (w 0x3e2e83f86eb1166 0x25628ecd1e123b1 0x97a2d1c59d0b46 0x38e47b15311852a))) (q (q (w 0x196c3954d9d9b3a 0xbb4498531386be 0x10b42138552a62b 0x177e2ef85e0885b) (w 0x1b542ed89f52119 0x27d61588c608bc3 0x250a630ce9d1f45 0x235c478908510c6)) (q (w 0x4412431c97312c2 0x2e8485b4fa386da 0x4c5e59688d6a20b 0x1ada98cc73f0e49) (w 0x3c4396531b9f6e 0x25542d4897ca63b 0x2de437f45a38b46 0x16ec2cb4b798e06)))) (q (q (q (w 0x4c7e371889a8b2f 0x25ba990ca5b2389 0xa046e85323a61e 0x4c961718c749ba3) (w 0x1d9a745c5b91d15 0x3cc4202532785c6 0x4ca66b79276880b 0x259a4cfc275133d)) (q (w 0x250a995c9630b3a 0x4cbe48f932d84ea 0x130c49753318d72 0x4c169828974a667) (w 0x2284478533592e6 0x234a99bc9731143 0x7f433b5339820e 0x55c1ec41fd8bee))) (q (q (w 0x4cee312878487b3 0x5a2034c0692621 0x17dc33b5311825e 0xa2c478533d83fe) (w 0x192498c533f9286 0x4d0689d8842a633 0x1ca278cc1271e31 0x258a70dc72d1c36)) (q (w 0x42fc89152a1a542 0x4d162dc8b5aa687 0x40c29a3c6512399 0x2402513c57f144e) (w 0x42ec61f50b9a172 0x2b5e56b824aa177 0x23426f7c5fd1bdd 0x3c6a9a4c8eb051e))))) (q (q (q (q (w 0x1ca21eccffd07b2 0x17ec3c3534b86ce 0x477c01a534d8bf2 0x191e7178646a69f) (w 0x182630488910d3d 0x3472448c27311bd 0x4d46460827514f6 0x34606980d10499)) (q (w 0x28b619e8a2d2061 0x4d4e32c865307bd 0x4d5638e871f01ed 0x1de411781651b9d) (w 0x357445c87eb0fea 0x59617b833d1b96 0xbdc1008e13070d 0x49e459d8d609c27))) (q (q (w 0x1de442b89911a16 0x28cc3a1852d0fde 0x265c86189c7108a 0x37f427d8dad098a) (w 0x253c4718547020e 0x1b1c59dc9150436 0x4d5e28292aa9ac3 0x4bac4cb8f8105ee)) (q (w 0x253c1338d6112da 0xadc471804f0566 0xab448a82a11256 0x4d6628d8db09ac3) (w 0x4d6e3a287010dfe 0x8540ef81e305ad 0xec05b89c8a6bb 0x118c237856aa6bf)))) (q (q (q (w 0x1bfc21f856ca6c3 0x7e41998d98a6c7 0x4d9e2828976a6cb 0x60e09b814f0305) (w 0x4382575caeb0069 0x475c01250e18a0a 0x3c7a451d7940e 0x3c829b4c5bb0562)) (q (w 0x4dc574803507ae 0x137c158800f15d3 0xc6c828536b80d6 0x2c242b2536d826e) (w 0x4dc6247840326df 0x4dc287cd0f91e75 0x130c56c53738a6e 0x25d49b9937592c2))) (q (q (w 0x475c09b901d006a 0x3c627804300aa 0x1ac2cd84df0562 0x4dac1fb83bd0b86) (w 0xd409b901ca3af 0x475c04089a4a6e7 0x281c11d51d78562 0xd41eb8403090a)) (q (w 0x25da9bbc137203a 0x261a870ca5921c2 0x4de64c6897f1002 0xac400791d726ed) (w 0x313a8ebc06b09be 0x313e1588055022e 0x2e4444e9367214d 0x148c238853712c2))))))) (q (q (q (q (q (w 0x25ba853c9751f02 0xb7c87088691666 0x69423890510c3a 0xd485383570a82) (w 0xca41e4901d0046 0x4ddc09b83cb07ee 0x166c158800f20aa 0x170c9b4806b0b82)) (q (w 0x475c26f8c4f26d6 0x3ca41c88d0e834b 0xdda1e5c35f006a 0xac409b901d19b2) (w 0x3c1e5806b00da 0x475c0d2806b0562 0xf2e2228520834b 0x137c627936d0349))) (q (q (w 0x3c1589372834b 0xfde0d289f50222 0x100c1de937512e9 0x11ac230859b0b86) (w 0x10c57e83f718fa 0x69400782b10122 0xfdc0d28ae087ef 0x3c4fa811126e6)) (q (w 0x6120d2c1a50562 0x616158800f1e32 0x43ca0d2c4df0349 0x16e460643f7a2e2) (w 0x27d62dc86c888d7 0x2fc2570c5730c01 0xc4e38086ff0626 0xff400a4afd8e8a)))) (q (q (q (w 0x242480d89609667 0x254426488d4989f 0x13ec4b04cd98936 0x406e1d883d29e33) (w 0x40761e783d11365 0x41aa828c157142d 0x18345f850a780da 0xcf448f50e18e06)) (q (w 0x30248738712a1e7 0xcf497088c09813 0x2b47da51d7958e 0x2f6c377842525c3) (w 0x18a42c253698da6 0x1c42314c14307a2 0x484e7c089972426 0x28c29b5c5390ac5))) (q (q (w 0x1364363536d8b7e 0xb9c37853738e9e 0x4dd653e8c808de3 0x1c129bbc5051299) (w 0x25da9bdc0570196 0x29f4873537d9c4e 0xcbc16b8d2d9a5a 0xb5c0768e0ea1cf)) (q (w 0x16c49b9537f85b6 0x4b7a9c1c9612703 0x1c0455590bf0182 0x2bc29c2ce930622) (w 0x13149c3c52b1766 0x235c9b3891f020e 0x286c4a185b1248e 0x4e269c189790b62))))) (q (q (q (w 0x14ac2aa915f10a9 0x235c08389790dba 0x4e0450d894312c2 0x38a425f85b1248e) (w 0x4e0478c4e29a712 0x2a5e54b8af0a2bf 0x1ec4568920500fd 0x2b46003855510b2)) (q (w 0x250c46b8d47216d 0x215c3b8823c9a8f 0x41c71385550086 0x12fc923894311ae) (w 0x36845a189770da6 0x1dc62d88a1b22be 0x33e28f7d1ef128d 0x1c5a67cc5b10956))) (q (q (w 0x104c2e789431c86 0x491c67c91ef09da 0x6dc41d88171456 0x1b4c41f88b30dde) (w 0x457c6d08b4312ee 0x10ac2d88a1b2702 0x22cc2aa855317b6 0x1dc4519883f10ae)) (q (w 0x36845a18977097e 0x4e0c97d897922be 0x1dc629589788e2f 0x4e0a5a1c52b132d) (w 0x1c5e38b92fb0ee2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27448066066),(6,5679728347962235014382404159848468),(13,1144037462735388731),(14,224855228514332),(22,222656339492894),(32,1932076679291912211),(48,93696436745360302324047897),(51,1252030385236402197),(52,855784546662342809),(84,76776087785508279439130748),(87,7018015808645698385793119561302034),(92,544992735422611485),(93,105563922063512),(97,77378373745326615895974037),(104,11437233557518980227103),(106,84628312650745602659000328),(110,84628054283738580041015304),(116,633893310309008307953239031960),(129,12986944728738331598873),(132,34897276695313963652184837164111775802593210761240),(165,52178243294709244616779851701978251301),(169,7010587002960048496790),(178,2576175532481275669007898214023209),(179,544968543817842713),(181,1080956278068961333),(184,89464975092337560468619289),(187,65289669010055928265121957),(193,8560118013150130151560),(194,8560194579841018044569),(199,1342104577746755623),(202,1085496716369977517),(207,129206442090654),(210,905329640121639065),(212,77379554359468630784540825),(214,61150978456985183217012938381191389221),(216,13577312605488242360365),(220,762638771130080161373050634290),(224,594281343638898662748470952072),(227,103915929796773),(231,59489443462254038597257619239506214959),(232,14093884496544566485039),(234,36574175502958530512158776),(242,127558852419759),(243,127558852403371),(254,111225344864161332294164521),(282,63144577096415982089285455134069268530),(295,11437233557518980341782),(297,11437553315291882373142),(353,15101321390),(360,72846082657525256110481568),(373,1720444884832075855),(384,22971952030670855738851356),(387,1067459227311104173),(390,112162871140533),(391,869297544702107805),(393,1153060608667295931),(403,1135012671898730676),(404,1663173),(423,38084041293694983679098910),(448,69787045924535445265488724573532323905),(463,68010268698602297355673789),(476,102762347536949624007352373),(485,130307162087580),(492,9408879919618994905257),(502,9445818456959310561487),(504,812119798858020294168645279769),(506,6653284013773808877105283510632472),(507,14094456518576549871798),(508,140204713124081),(511,13909899000342167633982),(514,72544109475045882166034568),(515,594281344819634416248291901576),(519,229256563482677),(532,1139539913106489500),(534,12986944728738331992133),(538,13826089157),(541,7084369478402897322081),(550,314470926117869365361472430159),(551,1720444884831838287),(556,63477289743553377359652686672972554265),(565,136904701305001),(572,479138343779741987957084058753565821599774),(576,14315105791298295660616),(579,77380144857966262764544176),(584,77380587593332631518388400),(588,4868335444997432232776493484712093),(589,109961364119641),(618,1693419985244192809),(638,96718234826099057001693231),(649,14316384837784073674811),(655,16913268957),(657,1144046262788374758),(676,2535603294399629575351016874278968),(677,77380144848956864553558185),(683,314473646274705433077383561248),(698,1085496718383702182),(715,8781690621113876734121),(721,1080990367828877417),(723,1153060604975882388),(725,8855446054064213532768),(744,1039908020416364322709259640882),(751,13355938164705535279146),(752,4868357698597777092816961115078716),(754,60153611269419950440400420359408812071),(772,9445818464107142906029),(773,139104127639708),(777,138554573168874),(778,130857655681133),(780,1067481769648562348),(788,886399224120123071630772985897),(793,13208350699117684908079),(799,38085258972482823352860702),(803,309517352387328293206286024742),(816,36573843403010711197589529),(817,36876406944348636856074281),(824,792315781392589500881251532832),(830,1153058409979224233),(831,72846599242925462586622112),(834,9408924973210071949495),(844,72846377827951733141864608),(855,237502699683890),(872,1153058407294771353),(881,1860045476553252917),(888,114852565098906733326639163),(890,1697925786243924028),(894,1139547607875961019),(907,1121528813870055605),(940,42208100647482002522402956219023753408),(944,3800475159739217780754),(945,26105888786),(946,26374324242),(947,216059135492124),(948,26642759698),(949,27179630610),(950,220457182003228),(951,224855362748446),(953,27039174228771192141889775740932687411244020514824),(954,3481897),(955,3514709),(956,3547457),(957,3383611),(960,3252489),(961,213310356422684),(962,2878034374362090684444),(963,217708402933788),(964,220457316237342),(965,222656205258780),(966,1819512530419867714),(967,213860246470686),(968,140203773485214),(969,217708537167902),(970,233104653172786),(971,227057339220018),(972,72844901930781155104465056),(973,231455385731122),(975,3219733),(976,3252501),(978,3186967),(980,14093884496544566591535),(982,2547993),(984,3449113),(985,3514649),(986,3547417),(987,3186971),(988,3219739),(991,1697926886896574523),(995,72846340934452039373889689),(996,3186983),(998,210015244574799),(1000,11437274092115052650534),(1002,3449129),(1003,1711436584052072507),(1004,111527244034444843116970020),(1005,3186987),(1006,3219755),(1009,235303676428338),(1012,2531625),(1013,3449141),(1015,3547445),(1016,2231330007005962436526535677984806),(1018,3449143),(1020,3547447),(1021,1153058409375342775),(1022,3416379),(1024,13208377722364784074790),(1025,3219773),(1026,209465086058552),(1027,945879890288338208386951086135),(1028,1085498367583641769),(1030,131954281685163),(1034,36573252940546272940818452),(1035,3383643),(1037,2761029),(1038,3252549),(1041,3252551),(1044,3449161),(1045,3481929),(1046,3187019),(1047,3219787),(1048,10441334570166161858626),(1050,136904298733721),(1052,33852911673072115048087580),(1054,2892117),(1055,3449173),(1057,229256362475570),(1059,1765463286167887918),(1060,3416411),(1061,3219821),(1063,3514715),(1065,1139516821147672730),(1070,3514721),(1071,37782732185002760940683305),(1073,96722921015237595484061756),(1074,302077016844076556262427672617),(1075,34156139382774984788598825),(1077,127243501266566929411661865),(1078,11437445232199628939305),(1079,3383659),(1080,3416427),(1081,38387453542908282603651134),(1082,1121523314298626201),(1085,136901613240344),(1086,33854018603831621241389086),(1091,3023201),(1092,77379554490089513524912281),(1093,810731500172943415),(1094,36574175502955781330231337),(1095,633898146676441619514552549552),(1096,9150269673678358126647),(1097,15033409629),(1098,123155503849561),(1099,131957099831405),(1100,819747501359243321),(1103,4464548966684787482649),(1104,136350717059177),(1108,139650460000379),(1109,1720444882952609847),(1111,37783433413506081285963832),(1112,115459500160690985425125470),(1117,3137905),(1118,109412288189644064143761482),(1226,9372062987717371166783),(1228,112161730027669),(1229,136355549855849),(1230,7084396501100978446393),(1231,819747499278868537),(1232,864791195288543289),(1233,1693419987928932440),(1234,101167217844372),(1235,1693419987928932408),(1236,127558852591785),(1237,36876702078740270762360882),(1238,4612100382032457539620),(1239,37783433413506082359967800),(1240,215509513912350),(1241,351317057905868818),(1242,31132717844420014532444178),(1243,14020088513050138124341),(1244,1720444884026351671),(1245,869299194237984922),(1246,7748194942241286522289731227992094),(1247,2761035),(1248,3383607),(1249,3088695),(1250,36573843245363831035543590),(1251,29319845578795039590744089),(1252,342309858516893714),(1253,2804202365919269396498),(1254,103366643761215),(1255,1765463285496799278),(1256,1071985916615409820),(1257,139101912670395),(1258,1139541013624758459),(1259,3137877),(1260,229254349127700),(1261,93695551328666912121307177),(1262,140203705983135),(1263,126037305911864476796944472),(1264,3481959),(1265,2941239),(1266,114856808354493030586097756),(1267,100065961246871),(1268,1148557009375445199),(1269,140201558532283),(1270,140754468577483),(1271,3137833),(1272,1148554810352320734),(1273,131405465510046),(1274,1153058409308160169),(1275,132507192058014),(1276,136904701427881),(1277,130857655943355),(1278,1148549312122773662),(1279,131404995747998),(1280,2711877),(1281,115757045584085941901238297),(1282,8301940162809554182297),(1283,112163139592373),(1284,1148554809278136473),(1285,3383655),(1286,11363757331797856657444),(1287,1153060608667033781),(1288,1121496924677259414),(1289,9408852901870729437344),(1290,179775386009630),(1291,127007083274406),(1292,9445746394416664543391),(1293,1121528813937238197),(1294,314473646274547786197221392422),(1295,1153058408301600951),(1296,108202919607636519910236233),(1297,208915598680124),(1298,36574175493945281862893616),(1299,299614738804488120801866293303),(1300,36574064795469741308969030),(1301,3383679),(1302,38387859380285103871107127),(1303,38387896323316145659035704),(1304,1121523865061073065),(1305,3416405),(1306,27808540748340211424313364),(1307,13577600837514064363600),(1308,1139547609419489464),(1309,210564597612600),(1310,139101912703165),(1311,101167217803416),(1312,228706539470904),(1313,623996741687014832859635843196),(1314,544986138352746516),(1315,37178933461565441149673508),(1316,77380144655277889710006432),(1317,9445818456959444656288),(1318,869299193969549462),(1319,210015244525630),(1320,302090618883058881350657785897),(1321,1148524020402397338),(1322,140754200363209),(1323,136904768757953),(1324,3416445),(1325,3121529),(1326,1697925787183448124),(1327,1153061708514517182),(1328,136905372475561),(1329,1139547610426122409),(1330,4612194984016065863753),(1331,169882734575666),(1332,1121500773102297238),(1333,128452427086181558586368041),(1334,207266129920050),(1335,1139515171880214682),(1336,77380144655278989221634208),(1337,13208440772759567261734),(1338,1720444884831821886),(1339,1121515067961417897),(1340,113945723119687133609558057),(1341,3449209),(1342,1144019870682701883),(1343,13208440772759499882534),(1344,140754200436937),(1345,4464440851152175808532),(1346,1153060609002537121),(1347,3416373),(1348,1153058408301600949),(1349,1878068122004283442),(1350,3578961118364252413977),(1351,1153058408301519029),(1352,14093884496544164077630),(1353,1153058409979633880),(1354,113262516822174),(1355,1589840493960241207),(1356,1148548761762881719),(1357,130857454854345),(1358,1153061707843354831),(1359,140754603008207),(1360,1148521271623344282),(1361,1071984270166646953),(1362,869297544769233046),(1363,3121493),(1364,1148524020133961878),(1365,139104396091548),(1366,1153061707239268559),(1367,1391681012522254396),(1368,9371950397727291424935),(1369,14093884496543895765071),(1370,1153060607593291957),(1371,1121523865061089461),(1372,106389641527148872540430368),(1373,869297544769216676),(1374,1153060609002799285),(1375,77380144655277889508679840),(1376,77380144655278989020307616),(1377,23576414949485369715179550),(1378,732894659248600801855731433497),(1379,14093884496543291547703),(1380,8781695141206379913374),(1381,1148554810352296158),(1382,3137917),(1383,4686036005156035461182),(1384,16809309593872764693690969638428656825075035799577),(1385,1153058409375244441),(1386,1153058408301502617),(1387,767594764003532456677125578802),(1388,544992735422611476),(1389,127005942538390),(1390,131405465313438),(1391,1085495069048955078),(1392,110016382146550556147605548),(1393,1013428677307342998),(1394,38387896323311197252943934),(1395,101167352062105),(1396,574469467639095517008448700552),(1397,70125298424968709049401480),(1398,1693419986250899511),(1399,9187564045975026213039),(1400,1720444883153985591),(1401,76473450290568017609162921),(1402,1148550411634417830),(1403,140202833617086),(1404,1139516820946329748),(1405,77380144799411770624581785),(1406,1139547610761928891),(1407,1153061707239137463),(1408,9445602263833278406807),(1409,693273021061321334668216442900),(1410,693273021061307823869334331412),(1411,131954818482281),(1412,1810629),(1413,16711884896),(1414,113261980008599),(1415,132506722296015),(1416,139103993340097),(1417,869299193969451174),(1418,1085495069048946846),(1419,70126220762173494508462216),(1420,14093884489946221781051),(1421,481926394767704082),(1422,481926395774468123),(1423,14093884491596093153335),(1424,36875853496984381847650329),(1425,11363464597822077575193),(1426,14020088513049064382517),(1427,207264116572180),(1428,209463139827732),(1429,1531277205794365465),(1430,1693419986250801177),(1431,1040435979809530006),(1432,11363739320698083385380),(1433,128106460676233),(1434,11806208973589176557600),(1435,5192891128091365998975964708921504),(1436,11437274093764252966934),(1437,42706601713181924586295846468023943223),(1438,3763433053903607095314),(1439,314473646274561296996103503910),(1440,101167217803325),(1441,1144052852139499615),(1442,11437274092114985525270),(1443,7464521014883285708631071437627416),(1444,111225344855152483302449200),(1445,111225344864161882050404425),(1446,1121499673590669476),(1447,11437274092115052650518),(1448,13208440772759567261766),(1449,1148531167630713006),(1450,1148557009375559868),(1451,127558852591799),(1452,130857387475127),(1453,1153058409375244457),(1454,139104059367485),(1455,1121496923871953046),(1456,140754602934383),(1457,1720480069539807326),(1458,1720444884228071518),(1459,111225344864161882050142249),(1460,13872496527367905673257),(1461,106389051217826615440973849),(1462,732894659248564768110910160904),(1463,1153058407294869673),(1464,77380661380308926557708457),(1465,206716306726937),(1466,1013416031312617608),(1467,544992735690924057),(1468,633901773527696444696206721204),(1469,14056711752231344865328),(1470,210562651455556),(1471,3449191),(1472,4685954937063872184382),(1473,3137847),(1474,12987016787982040137801),(1475,108202919607636519910039593),(1476,11363446580124630417433),(1477,12986944728738600329241),(1478,136904768561336),(1479,4464621025928227291209),(1480,206716307046497),(1481,140754199945369),(1482,140754602672239),(1483,1558330691409395804),(1484,11363487116369903132708),(1485,13208377722364784074822),(1486,1121496923267866760),(1487,5213208217849950467395906650702007),(1488,3121505),(1489,309521885637935054162676383776),(1490,4686036005156035477596),(1491,4686036005155095937084),(1492,123156108107928),(1493,14093884496544566927454),(1494,140204444229785),(1495,1711436585461702748),(1496,1148557008100139191),(1497,14130642861308592717856),(1498,9445818463005818880111),(1499,209465086115928),(1500,1720444884026400827),(1501,76473450434700799750308000),(1502,544992735691210820),(1503,3481969),(1504,4612172442925231693850),(1505,13872496536163998695449),(1506,130857454854313),(1507,628949710917721023873827979302),(1508,1697926886695223390),(1509,4686017990757257584728),(1510,1148557009375518942),(1511,945879886451019088553826508822),(1512,1720444884026744894),(1513,38387453524891683191767091),(1514,1121528812863496373),(1515,1148554808674230456),(1516,4612194984015327592516),(1517,1711437685778645084),(1518,1148557009912447198),(1519,13245041498890372005926),(1520,16711884824),(1521,1148554810352271576),(1522,1153061706165346478),(1523,1153061706165313710),(1524,5050896939074835277101228904095893),(1525,77380144857966263704068272),(1526,1153061708313141441),(1527,923343489412317364),(1528,139103322218668),(1529,102266795630643),(1530,71939646596765414036332702),(1531,9445881514499979534494),(1532,140202699505838),(1533,4464580473187998277668),(1534,1153061708514156719),(1535,589329584920778843425670160542),(1536,126941823295046977894154269),(1537,131957302050973),(1538,127006345191574),(1539,309519166034519324153791078441),(1540,115459500160690985425125486),(1541,11585127268431583174682),(1542,1121523866067722409),(1543,1071985916682657962),(1544,3121521),(1545,309521886228302930912586727472),(1546,72846562326919315621159088),(1547,1008910231185637528),(1548,5192893613340730352217631873024152),(1549,129205368488123),(1550,1720444883825385566),(1551,572011035054530615),(1552,1711436586065690721),(1553,208915598770273),(1554,38387564223372725263777840),(1555,104466222637223),(1556,1139547610761666747),(1557,1058450378654703791),(1558,61150775632890960347224978942094360623),(1559,4686036004055584063548),(1560,633900563900765432433706762409),(1561,77379997207428838781845688),(1562,93090719474970923953963037),(1563,14093884496543492849695),(1564,14093884496543492792351),(1565,11437481256048577101871),(1566,14020088513049399828509),(1567,140754602959038),(1568,8781690632659420176586),(1569,1139539911093215405),(1570,132507057873052),(1571,132507192090782),(1572,77380144799411771899748512),(1573,9445602264933326889115),(1574,633893309792395881202069209262),(1575,1008905278886256665),(1576,209465085984824),(1577,8560329705424172949700),(1578,9445818463007429746864),(1579,9445818460807802511536),(1580,77378373745326615895974041),(1581,1153060609002922172),(1582,130857387548838),(1583,77380587593311189900656816),(1584,1067474619869798548),(1585,1135019818925662388),(1586,96717644530288698296016921),(1587,130857387475119),(1588,1121502422638174372),(1589,1720444885033402430),(1590,1148554810351870127),(1591,16040452260),(1592,14966554779),(1593,819747501359702073),(1594,34155733437280435375947804),(1595,279803768318201326599965736985),(1596,130857655845051),(1597,96718677547955176495046704),(1598,8560293671679284551816),(1599,17114587310),(1600,11437260581316170539046),(1601,14094177265709348806750),(1602,105565599555647),(1603,864790095776915513),(1604,309521885453314471244692078612),(1605,32039412254177979615526942),(1606,139104395993275),(1607,23576414872910430543740949),(1608,22971951954095916701679640),(1609,1724945734069313589),(1610,139654889168955),(1611,153387106943006),(1612,342313158729809938),(1613,1153060608600146113),(1614,1153058409375260825),(1615,1878070870179012661),(1616,34155954726159423440871465),(1617,213868903514142),(1618,1153058409308422345),(1619,342309859523657755),(1620,1153058408905498777),(1621,1153058409979633848),(1622,38386272807148185243189276),(1623,1153058408300462104),(1624,14315015703910102114332),(1625,11437553315291949621270),(1626,96718751551107552183230505),(1627,767561211552003557265953407017),(1628,3948049131020994461714),(1629,3137857),(1630,123160135041213),(1631,314473646385412920766806851657),(1632,1039901975233796373357689004082),(1633,15827743316089871466576),(1634,13909281932424078098512),(1635,8855491107651666583633),(1636,108203546810446375008264233),(1637,96718234970215894344867865),(1638,49187399129987718734583328971937882120),(1639,11363487112521276825641),(1640,140203236384958),(1641,104465954168985),(1642,29017208394613598349262876),(1643,96718234826099057001693225),(1644,123158725328985),(1645,4612231007312573562933),(1646,12986944728738331992137),(1647,38387896323314496458965048),(1648,31132717844412317951049746),(1649,229255355588658),(1650,109962438058089),(1651,911162256478263255050549272617),(1652,4575283480918569091100),(1653,106389641527148872808865817),(1654,11363739317399145783337),(1655,871582328814331690534245572632),(1656,216060545179692),(1657,8855473106448706035808),(1658,140754200043673),(1659,14093884491596361588791),(1661,1153060608599883932),(1662,152287595315230),(1663,1121520016770474167),(1664,11363464594523139940377),(1665,812120101089506725772176728089),(1666,732891938021731965830582026265),(1667,9445737374571684036767),(1668,342297763620626460),(1669,11363487114170745634845),(1670,1715938534546440266),(1671,103366442524841),(1672,1153058409308299417),(1673,140754200043544),(1674,131957099847791),(1675,8855473088856519991360),(1676,140754200355017),(1677,111228554611142606174617697),(1678,206716306989112),(1679,945892580172179104599559045199),(1680,1040440927611838622),(1681,51509836377268881955445993092006739986),(1682,2454411745985593241608544183369756),(1683,4464526445385699729427),(1684,1878068119453851698),(1685,140754199961753),(1686,1144019870952112191),(1687,113262651236535),(1688,9372026982012914884704),(1689,8634085102639039438944),(1690,132507124949193),(1691,6641512467009475346465),(1692,84628054252200188375670792),(1693,8855473082259450224692),(1694,623979815101758308124836929561),(1695,1531274456746860563),(1696,10994759421918443831339),(1697,4132561623149539852316),(1698,77380144848956864553558189),(1699,475425195744571307511635476568),(1700,29017097570010325697396760),(1701,4686035998006122602549),(1702,4686035980413735182361),(1703,37782510824075525962006553),(1704,1008921229322182856),(1705,4259959620605676836575634327325539451248533532),(1706,1693419986854805529),(1707,1139534415615500477),(1708,13245271212161739063344),(1709,77380440014875343441166504),(1710,126941897095516477280682037),(1711,130857454583910),(1712,76775977069031533172826238),(1713,104465954169007),(1714,84630378686081857726087176),(1715,812122821504678280811610710041),(1716,1558298803692855325),(1717,131407411994782),(1718,28714792440736857998065692),(1719,111225344864161332294426697),(1720,6490995062655264653233702880919577),(1721,106389641527148872808988749),(1722,1040440928283123895),(1723,92367097372725),(1724,1720444882952659003),(1725,118788325313792732328960025),(1726,2892123),(1727,1121500773102297254),(1728,1252017190694215701),(1729,136905171460297),(1730,554662426678488026637833257096),(1731,126452360945775),(1732,131956831412335),(1733,164382088986652),(1734,111225344864159682557222981),(1735,111225787599531549472956457),(1736,2892097),(1737,29319255323512129057988617),(1738,15827743316089871400992),(1739,15828031548115424870480),(1740,96717644530288697490612249),(1741,14020088513050473570349),(1742,37783101119885884667658285),(1743,1711436584387567645),(1744,1121528813870317752),(1745,1148521271623344298),(1746,11363640238757300838436),(1747,127006345191577),(1748,111225640025578958186094633),(1749,76169411041232688092889253),(1750,186923486715929),(1751,170982246203442),(1752,139101912670389),(1753,75264524574546076341141640),(1754,13023694084103609974816),(1755,209465153175602),(1756,136902688047273),(1757,3579091739246523228185),(1758,96718234826097957422948393),(1759,314474553079800153585719148592),(1760,1153058408301404313),(1761,140754199847065),(1762,1121520016770474165),(1763,136904298733749),(1764,1148557009375469775),(1765,14020097521897586565173),(1766,132506923622601),(1767,93696436785893249061896230),(1768,37783433413497285192982581),(1769,1062978720179380399),(1770,945879886451073128450752921647),(1771,1139534415548391612),(1772,14093884496544566878287),(1773,62642161486027617442526184440708210751),(1774,1148557009174143198),(1775,11806208975238511067165),(1776,1720444883153936415),(1777,1080995314088116392),(1778,72845197051658138817970329),(1779,869299194237984938),(1780,1139516821349032106),(1781,4612082367633948057625),(1782,140203907621057),(1783,1711436586065731661),(1784,115465181766875636000628828),(1785,856739740957185907423682199573),(1786,945879886451073128450752921631),(1787,1751970081485447198),(1788,1121528811856863385),(1789,616566985941798689501686956184),(1790,4612122903328927924249),(1791,235302669836338),(1792,1121523315305283753),(1793,1720444884228071486),(1794,13909137799641668452384),(1795,76473450484245342916714665),(1796,22972025781609006702493714),(1797,96718677547956825762471984),(1798,115759333264081156944863273),(1799,9372022455321329320094),(1800,206716306792504),(1801,2535603291981593333571382938083369),(1802,153386972708892),(1803,108202919607636519910367311),(1804,1058450378587496602),(1805,631425591512823191469131563198),(1806,11806208975238511042597),(1807,792374714829109685930913316909),(1808,111225344864159132801376304),(1809,911158025127196119508502192169),(1810,1121528813870391512),(1811,186925366050836),(1812,76775977109572175955140700),(1813,208915598639164),(1814,25502392380),(1815,1878069771271725106),(1816,1139513522209980564),(1817,2804233899912754069522),(1818,93696437056135065898508341),(1819,15386372553602618638391),(1820,3121473),(1821,2535603291982257610035910807035945),(1822,106115422937241),(1823,1720444884831445023),(1824,1148557009375445182),(1825,940872817863699114383758581804),(1826,10330613566178888720406),(1827,77380144857966264442429647),(1828,1720444883825385534),(1829,140200014823583),(1830,1711436586065240093),(1831,1711436586065338397),(1832,1139541563380416668),(1833,10470252695),(1834,1148557009375576254),(1835,140754603040999),(1836,140202833617079),(1837,1121528812863496361),(1838,104465954168991),(1839,9187564039926101582008),(1840,1153058409308496073),(1841,1153058409375604937),(1842,1040437629345521833),(1843,1148557009039925468),(1844,121508652867754),(1845,1008927823371681944),(1846,1080969476370210990),(1847,4501550546721224458290),(1848,34155032438498081972142108),(1849,12986944728738331893789),(1850,11437274093764252966950),(1851,4132561623149070090268),(1852,72846082657525255842046112),(1853,815235652106133543),(1854,1148554809680863401),(1855,1153061708312879279),(1856,1153061707843117231),(1857,1148557008704118959),(1858,1153061707239137439),(1859,1153061706165395630),(1860,140204712976577),(1861,1121525515335098537),(1862,132506654728361),(1863,1153060608600146101),(1864,36876702078740269755727922),(1865,1153060609002799291),(1866,132506655137993),(1867,596759038729728527849284485295),(1868,1319067),(1869,1085494518890488010),(1870,15906611389),(1871,101167217844285),(1872,1121523315305259177),(1873,101167217827992),(1874,1067465274222354596),(1875,129758144315579),(1876,7261731582377901772452075353735226),(1877,1139515171880214698),(1878,1153058409979240617),(1879,77380144857966264442167465),(1880,13208377722364716572713),(1881,2877935295170020171806),(1882,115758226319839991544946713),(1883,14462751801482010001480),(1884,11806407135271785529389),(1885,1139543211641413813),(1886,106389051217826615440695321),(1887,1693419987928809545),(1888,846776246755098776),(1889,1711436585125814331),(1890,89466598545432033404174344),(1891,14093884498193162944559),(1892,1040437629546848425),(1893,14093884498193833975855),(1894,130857655181387),(1895,940939010721994268072789917788),(1896,111225787599531549473120301),(1897,93696215424967663082061846),(1898,1531292598688915529),(1899,96718234970215894479085593),(1900,113945870734172119932272669),(1901,1153060609002922204),(1902,1044936280432255112),(1903,4686036004055785414711),(1904,12986998773583127879712),(1905,11806407135271382786080),(1906,9482747969503688581270),(1907,1711437685778645089),(1908,4686036005154961473596),(1909,9445854480806714785943),(1910,1148557007965921461),(1911,1153061708312879291),(1912,104465954169001),(1913,130857723322555),(1914,1139540462862295221),(1915,89464347849000257130405926),(1916,14093884496543895789647),(1917,96718677764131257345040425),(1918,1387141674270367769),(1919,4686036011203349454904),(1920,100617462005913),(1921,1148520721666203814),(1922,140754200363207),(1923,12987079853770187407440),(1924,42208100627671938361622560404321304638),(1925,101167216959509),(1926,11437553315291949621286),(1927,1720480069539807342),(1928,1153060607593291963),(1929,126457461932231),(1930,1148547113099509926),(1931,1585320401457225801),(1932,1835101),(1933,140201558532279),(1934,8560329686730864517286),(1935,1080994766009639021),(1936,1044953874296258696),(1937,8855513644349823500479),(1938,1153061708111552687),(1939,1153061708111790287),(1940,140754603040975),(1941,1153061708111470767),(1942,855786745819775126),(1943,1121499123834806441),(1944,131956429430987),(1945,837753097467371541),(1946,518627549466075408571125396131867412332580),(1947,7084410014100092207255),(1948,819747495520706613),(1949,4612235516962132426802),(1950,102266796671027),(1951,1022576859977044981695816368158),(1952,4686035996358868475963),(1953,1004412131129745566),(1954,38387896273768302816772146),(1955,1860056472474886203),(1956,8560329682882372378760),(1957,869299193969500329),(1958,9371954898027645567028),(1959,5192891137763953309664745130393800),(1960,123159329726664),(1961,101716705083529),(1962,127007418802334),(1963,77380144655277889710039200),(1964,140201558548671),(1965,77380144848943669944123561),(1966,1153061708514443471),(1967,1153061708514468047),(1968,77077323035183657678020761),(1969,96718677764131257546375213),(1970,229254751543351),(1971,72846562344937564031951017),(1972,9371999958213174616116),(1973,122609372487854),(1974,16040845503),(1975,208915733127276),(1976,1148544913472209071),(1977,1121527164602491046),(1978,13691871431),(1979,108202661326181395658629161),(1980,1153060608599826555),(1981,1523835),(1982,129205234262170),(1983,7748509418306077183937996963962974),(1984,17047715963),(1985,810731503931039785),(1986,812120101642985617424204242952),(1987,1148539963388158127),(1988,309521886228302930912586989648),(1989,41875712499088505114230340013595000920),(1990,140203236516023),(1991,106115020071065),(1992,1445724207110955067),(1993,136905372737737),(1994,8191327255110419202200),(1995,77380661308242535017529496),(1996,633897843965326329546490314912),(1997,8486511180289757937703),(1998,11585118262331840045098),(1999,206716307120201),(2000,140754602672223),(2001,140200014897302),(2002,9445602263834016809135),(2003,140203907621054),(2004,104465886945433),(2005,12684869787),(2006,36876702119277616217653298),(2007,302093943761104214908331319349),(2008,13872496541113814360117),(2009,1085494517682479270),(2010,32946032777861764011687964),(2011,126455112474729),(2012,7748194942241286634894014892326942),(2013,869297544769233062),(2014,1148544912465576102),(2015,112163139592379),(2016,860290895471526044),(2017,1153061707843092655),(2018,9445881516147971907742),(2019,36574175444388093037453337),(2020,864791194214801465),(2021,140204712927422),(2022,136905372541121),(2023,77380440014875341092094105),(2024,130857655943335),(2025,1153060607660351661),(2026,190223900819482),(2027,1040432681274646678),(2028,846777897163399321),(2029,995399983871516829),(2030,314469112581547954985826164777),(2031,115461271264321231934931006),(2032,2292152470063406320357208804917278),(2033,631425591512845717163984273591),(2034,140203773452446),(2035,1148519072331587750),(2036,1080961229026295973),(2037,229256563884129),(2038,855784546662473897),(2039,1148547112495603902),(2040,70125667467947571359842456),(2041,14832304277),(2042,1040432131384615062),(2043,864795043109781656),(2044,140203236253879),(2045,1008908583193346175),(2046,1040435979809628329),(2047,9408924972110560370878),(2048,84628054292745779161538568),(2049,9445818463005819003055),(2050,70126220802706441380372646),(2051,1085494516742807721),(2052,869298094726373530),(2053,1040437629076971670),(2054,106115154362527),(2055,1085494517078212766),(2056,113262516986039),(2057,1040440928148873399),(2058,96718677547956825762471968),(2059,109961364316249),(2060,1148549312122642583),(2061,1468216364308684869),(2062,3800358080992715718674),(2063,1148557009174143183),(2064,1148531167496429742),(2065,1148557009375183023),(2066,869299193969426585),(2067,1153061707440382105),(2068,140203236507831),(2069,17114652855),(2070,1711436586065338421),(2071,1148557009375518945),(2072,1693419987324641335),(2073,1148547113099706558),(2074,15238762572215923261499),(2075,138554237493403),(2076,918840439003775129),(2077,139104395993269),(2078,72846303896839356083912840),(2079,9445602261084432310432),(2080,13208350699117684842537),(2081,7140101456227233525095251621126152),(2082,13872496535614242856985),(2083,72846082666532455566549145),(2084,138553900974173),(2085,102815747006615),(2086,32946217245302501107204124),(2087,51509674117993261889267651377434443794),(2088,127007083389097),(2089,139653681225851),(2090,15705358435),(2091,136901815607465),(2092,115461787773155295802400830),(2093,128658296529007),(2094,138554169614459),(2095,869298094457921700),(2096,36574175502957980689031209),(2097,4464621031426389106729),(2098,623996742056138889707432247420),(2099,594278925787268443986769870910),(2100,14093884486097931083823),(2101,7969822201140277854344),(2102,112162334089372),(2103,1144037463138140328),(2104,1720514703820308542),(2105,72846562344933714600403120),(2106,139654890078331),(2107,129758144225455),(2108,70730646814520908402647144),(2109,9445881505703886545070),(2110,927844338716934302),(2111,138554573144173),(2112,521343162078719254685827984352856743550984),(2113,12483723315),(2114,105564391481393),(2115,105565196886077),(2116,1135019818925662394),(2117,15033376857),(2118,14020606488581078204476),(2119,139653681725563),(2120,9335137999663073337517),(2121,1531274456746860573),(2122,846776247090618516),(2123,1121528812863496375),(2124,100067638714425),(2125,932350688801276086),(2126,594281949503941177944468070452),(2127,94905178138070439944429594),(2128,8855473085557985108026),(2129,557140121178950019937679696033),(2130,100065759666233),(2131,7969822202791357259912),(2132,139104932602009),(2133,1139547609419489463),(2134,76166828186270557582884920),(2135,1071985367463542883),(2136,96720264238191180576677943),(2137,1144028117624897718),(2138,869298094457921684),(2139,1711473424000327772),(2140,7084387492799594340404),(2141,1153061707440701615),(2142,824258248953856148),(2143,121508182917277),(2144,14130714920552032337993),(2145,628941246887232054691273359452),(2146,309519165923820844763268423721),(2147,8855491097757337100342),(2148,113262516879511),(2149,1008898683628625960),(2150,1121502422705283220),(2151,871570241031947129382702383168),(2152,1080992568865448047),(2153,105565600006207),(2154,9408924974858399916207),(2155,102263104725047),(2156,102266796236863),(2157,136354475475033),(2158,72846488535439421625344175),(2159,927845989192491166),(2160,9445872506752915480764),(2161,129758144315565),(2162,1071986469458526366),(2163,9371810783939215573055),(2164,864793395117137981),(2165,1144046262788341919),(2166,95119165694118),(2167,945858734049547451274579886174),(2168,1860088912900251758),(2169,100064081485887),(2170,1697996709979144302),(2171,76775645045663053291045066),(2172,55010737027982589581557819),(2173,1071983718733234334),(2174,15704998011),(2175,111228259710937055728861288),(2176,2580791),(2177,633893007081312119729128022171),(2178,1589876234061324380),(2179,927845989125177494),(2180,846777347407683748),(2181,767580859659038056000489144342),(2182,8486367067297953923135),(2183,72544183090872744565268586),(2184,111225787599531549674766384),(2185,115459500160689885913399348),(2186,115461271246285942704291899),(2187,114855037250882571191926876),(2188,114857324674172611166445660),(2189,945862361195968200433082531943),(2190,8486502191784751857814),(2191,4686036005154961498171),(2192,14020669512587582079036),(2193,1121499673456312476),(2194,8486367065097252626491),(2195,7261553302689458374313399041146932),(2196,70730646787499310638424168),(2197,1040435979876753583),(2198,1144046259231162536),(2199,927844338918260894),(2200,927844339857784990),(2201,105565331120191),(2202,72238003744474497387577400),(2203,129205368479898),(2204,1022609203096538627972327751774),(2205,12215287859),(2206,36876406944348636856098857),(2207,102815948390564),(2208,1040444776170946718),(2209,127008559980710),(2210,38387859380285103871344696),(2211,115461271264321231934931038),(2212,13872816333525359730792),(2213,5192893617573557248950511798157480),(2214,1148554810351902895),(2215,108205576227017358930927714),(2216,1139547611097129129),(2217,9445818463006825767088),(2218,1711491012092706876),(2219,13422764121),(2220,123158725075033),(2221,1693476618616381544),(2222,14094177263506634522718),(2223,136905372786781),(2224,13909709822769539006558),(2225,8634112156673470488634),(2226,5679654112667783535548924326248470),(2227,127006881996971),(2228,72844901930781155238682784),(2229,13423018073),(2230,77380144655277889911382176),(2231,927847638392807582),(2232,139654084771951),(2233,9372026984762365960366),(2234,104466155413658),(2235,37783433413503882531373116),(2236,1697962625118216284),(2237,1724984222882439260),(2238,633897843965326329546087325847),(2239,14020390286112284713057),(2240,9298023808193998921884),(2241,8892344075503913148569),(2242,1062978717293699247),(2243,4259864304158300145631466823214114342386728978),(2244,1148554809949610209),(2245,77380661380311125581226160),(2246,1135030264822210632),(2247,756688308402659385),(2248,927847638459932822),(2249,74960485199097861758058647),(2250,9445818456959444811977),(2251,9445872506202152771771),(2252,8892344075503443386521),(2253,1531277205525930013),(2254,7416487440072240963742),(2255,1139540462862434485),(2256,113262651236539),(2257,77379554359467530467483801),(2258,72846082535912671397879968),(2259,900825486711267392),(2260,72846082585455016682102953),(2261,1008908583192756275),(2262,96718529974004236287385648),(2263,77378779596215884910551200),(2264,7084410014100092207265),(2265,103366643802266),(2266,114857250887196314448920600),(2267,101167217778845),(2268,129205166981284),(2269,10201538649),(2270,206718387560552),(2271,8486367063999016386617),(2272,9445872506752915439803),(2273,10625756950164750401559),(2274,1711491016589525117),(2275,77379554490089513994952861),(2276,11437846116895210397755),(2277,1711473424000327788),(2278,1153061708312797359),(2279,14020390286112150470748),(2280,8377521568252343102305206356336663),(2281,1878068121399943223),(2282,1148550411030372527),(2283,38387896201692564219666454),(2284,77077876491556762013655195),(2285,7969853728537095381128),(2286,76171108344352201986490524),(2287,140202833617055),(2288,1080995317913796767),(2289,98960409075771),(2290,105565196853305),(2291,98964167204921),(2292,102766959628342600158380086),(2293,6641512480203614920756),(2294,5679668967948254960112223518392342),(2295,8634085138375918829601),(2296,5679629344195369910097507223289878),(2297,5679629344195148495125427180077078),(2298,3578961116714716536857),(2299,218259971137554),(2300,8892344068356080902325),(2301,139653682085999),(2302,12482699315),(2303,1878103311275516002),(2304,14094177265705657655399),(2305,1153058408905482393),(2307,1148554809076883639),(2308,1121520015763841205),(2309,9335174021312796876981),(2310,1148554808674230453),(2311,139654083764327),(2312,1135039063399309484),(2313,115461787854225586451701854),(2314,819738698890780713),(2315,1067456478129332397),(2316,4501446957332053917746),(2317,1144046258022211637),(2318,9371954901326583201944),(2319,1153060605445644453),(2320,126457260343401),(2321,9445818460807668277424),(2322,76775977033003286379577524),(2323,1121515067961319577),(2324,136904768299161),(2325,10403119253),(2326,4686035998556079710261),(2327,1121528811856789657),(2328,109958746939495),(2329,864774695164502069),(2330,1153058409375260853),(2331,9445854494552153727129),(2332,1860053723494801458),(2333,1148554809747972280),(2334,1080990367829262441),(2335,633898146602654643219580125360),(2336,136904768422041),(2337,1121523864054440105),(2338,10201342041),(2339,136904768397465),(2340,1148557009375445175),(2341,14462756321575989264414),(2342,106389051217826615440973855),(2343,631421964144874860446074871944),(2344,1139516820879220884),(2345,140203706294465),(2346,6715425574330449731637),(2347,50779053851881583403262005),(2348,1153061708514181295),(2349,1148554810351927471),(2350,1148554810351952047),(2351,1535796200598241372),(2352,11364059124100449607730),(2353,9445854480807251943593),(2354,9445602263833815408800),(2355,37783433354953788840402997),(2356,129205166530623),(2357,14094370921039390523486),(2358,136902687924377),(2359,111225344864161882050142255),(2360,106389051217824415880847391),(2361,1896082519909392437),(2362,1153061707239088287),(2363,500914421684384457403976454189630320001052),(2364,96718234826095758131191840),(2365,2292152470063406320353910270033950),(2366,940911205944278167444645224501),(2367,76171182126845788119433276),(2368,1148554810351853737),(2369,72241877939066984071413896),(2370,42207857213986408591400918866931187772),(2371,140754200109225),(2372,314469112544627461185776255008),(2373,810740296265965623),(2374,579416391760651436498734555200),(2375,1121515067961434281),(2376,616566683599771416039597187240),(2377,213308208906277),(2378,628948803854290864427461148841),(2379,11437846119095173709927),(2380,2804229396314603225116),(2381,943381040582274290378783801438),(2382,633898146602654634422681567400),(2383,136905372278937),(2384,767592345856569750032133455968),(2385,1711473424000327777),(2386,11363442076525003046937),(2387,138554573168797),(2388,1153061707239137467),(2389,309521885453336991441986428948),(2390,4868357730334662487447935545491511),(2391,7748672788607976816410311524810783),(2392,77380440014875344045146265),(2393,314473646274547786197221416998),(2394,141303956119676),(2395,111225344864161881983033385),(2396,109412288176133265261649962),(2397,855787295844212911),(2398,1387192252140806197),(2399,1148554809278111897),(2400,10200981525),(2401,1531307442364416053),(2402,5111761502069724743879867838767157),(2403,127558852665510),(2404,1044962120969011358),(2405,76775645036654204835971270),(2406,1139547609687924923),(2407,9372026984762365821119),(2408,1044962120968954014),(2409,103366643785882),(2410,127007486206135),(2411,1121523314298724505),(2412,1085498367852109997),(2413,11364059140601177899068),(2414,127558852796623),(2415,103366643720346),(2416,32946032777861764011687963),(2417,1121528813937238199),(2418,9445881510652762644667),(2419,8265006137317552038046),(2420,1153061707843068079),(2421,1139547610493493464),(2422,623994323983120696275203588221),(2423,42540346779389356670030182603581358232),(2424,37783433282878050377572372),(2425,136901546942569),(2426,6198790591647723200536),(2427,1148554810352263390),(2428,106393737168235885195149404),(2429,1148554810352263352),(2430,83569393803297),(2431,96717644530288698296041501),(2432,100063678767145),(2433,100066833408057),(2434,136352864542825),(2435,13909926024145867178022),(2436,72544183288998688281264166),(2437,279803768207655981692475416604),(2438,126451421405291),(2439,109959283810407),(2440,89466598545432033873960998),(2441,9445881512851785916591),(2442,102262970490933),(2443,1693437030895910965),(2444,1148550411634589889),(2445,1693479915003781176),(2446,1148548761762652311),(2447,1697915889967915061),(2448,1697980217707413629),(2449,126457259958377),(2450,2292152470063406320357208804802588),(2451,14499483151245609754652),(2452,500914421684391887160533336078880988184604),(2453,8855473106448303333472),(2454,105561236906039),(2455,105565331071033),(2456,1693459025222377560),(2457,1008908579233275962),(2458,136355549610089),(2459,136355549347945),(2460,7379382229958327279649),(2461,279808000517944802415974006812),(2462,111225344864161332294328365),(2463,105564391546937),(2464,1878101112252219490),(2465,1121517815868072100),(2466,1153058409308135593),(2467,1153061708514123951),(2468,7084306412612870471737),(2469,1153061707239088311),(2470,1783494179231195164),(2471,1148541613863608494),(2472,1724945184246472759),(2473,1148549312391217351),(2474,77682892826165798889537686),(2475,37783433161278111659499540),(2476,1139534415615467701),(2477,1139547610761928885),(2478,7084396503850630348968),(2479,2804202370317785858069),(2480,9445809449759787311264),(2481,77380587521268441148924064),(2482,96717644530287048156061721),(2483,2064477),(2484,7707630123939939649361664450920475),(2485,9445881507354093748432),(2486,1121528812863398057),(2487,8302034751047790534816),(2488,557140121031326523904146800776),(2489,136905372795105),(2490,767599598230850711266051678246),(2491,138551350763584),(2492,886440030384639507981885308966),(2493,9445872506200004952213),(2494,186933888876564),(2495,76775607953990680858509482),(2496,136905372786913),(2498,1153060609002528949),(2499,38386973855494324542169120),(2500,76776087826070916077895861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e1a3b8c2e5264d 0x254c48f8107099e 0x4e2267cc94311ae 0x1b9c38b82970e12) (w 0x4c9e15788d6a40b 0x41c4a153838e2e 0x12fc45b885d0aaa 0x6ec9ae538797c6)) (q (w 0x13c404b90b705b6 0x212436b86ef05be 0x1a74239855310ae 0xab461185f10d3e) (w 0x2f8c25f86490e6e 0x457c38b9383270e 0x48144bc85b11436 0x4bdc9028978a707))) (q (q (w 0x4e044b093830a4e 0xfcc2be8e20a40b 0x1f544148bbf16da 0x41c2ad885910b6) (w 0x8042cf847f000e 0x330e66188c496db 0x388608280ad0719 0x13c49c1c453082d)) (q (w 0x1b5c00080391faa 0x28cc69f8762a70f 0x210c2e98fd4a713 0x4e24029803b0072) (w 0x1b5c42483bf0c02 0x174e519849f085e 0x210a9c5c0010789 0x14c115938915c2)))) (q (q (q (w 0x207c43c85d32716 0x1e0c3b6801d0f46 0x127c0db80b7085e 0x28cc36b8e2d0dd6) (w 0x297435b45d394b2 0x1d4c271926290f3 0x1bd637a8b9094bb 0x47a570c46d0811)) (q (w 0x158c2b59389818e 0x189c5e489a2a717 0x3e467c88c7a9793 0x2e7466980e725cd) (w 0x3fa41d24b9d855e 0x457c14b8e28a5cf 0x14ac5c24e298e2e 0x4e3616f8e2ca2bf))) (q (q (w 0x12829c7c15d1afd 0x17dc3b39391809a 0x2084417841719ce 0xf0c1df845107aa) (w 0x2efc68183f309da 0x216c41f88291092 0x1c675885910ae 0x23c423f86dd0a56)) (q (w 0x15dc4a9897911ae 0x126c9a2866d160e 0x339e27d8b931a32 0x36ea9a2cc030795) (w 0x24fc46984fb0a56 0x2c929c9c95f120a 0x46346d686d7154e 0x234c9c9872f12ba))))) (q (q (q (q (w 0x463649f89050a8e 0x2ba29cac2751a39 0x137c00782ab00d6 0x4e5e1ed8f2095d3) (w 0x2036094880d02f9 0x12f29ccc0cd0a49 0x4e7626b939b87b6 0x4e7e36685bf0eb5)) (q (w 0x149c51383cd0979 0x1c4c38c805b0d52 0x1b2a5e7c33d179e 0x1d2c62d539fa73e) (w 0x7c0cd8e5098b7 0x4e8624a84028337 0x4e8e14e835d04c5 0x287446086ad10d5))) (q (q (w 0x4382435c1430e26 0x170460a50e193aa 0x17042044c158426 0x141443c53a5892a) (w 0x4ea607e8478a74f 0x6024e3c4fb138d 0xa046ae53ab8376 0x438687083129abb)) (q (w 0x2a2a9d6c1c50431 0x4d643804a8b8dc2 0x1602733c7331cce 0x1da467087930c76) (w 0x3c329d7c6ad043e 0x127a9d8c2790286 0xc8438053b3885a 0x42ee29c90baa76b)))) (q (q (q (w 0x12f29dbc52b1af1 0x3c0403681751666 0x5d692384e1173a 0x4ee608384cf0ab5) (w 0x4eee7928f291d0d 0x4a411d53bd8e76 0x28ac40b8df0a77f 0x4f0e63e8406a783)) (q (w 0x334a7e0cfc11d55 0x1cbc4bc53c5865e 0x3f061888fc0a78f 0x8f411d80550252) (w 0x4d0a9e4c311055e 0x1c0c734ce690252 0xc4473453438622 0x17bc019841a9cd3))) (q (q (w 0x3b40108c0306ea 0x3aac16d937f1f82 0x300a7e0c3110252 0x448c9e5d22b1efa) (w 0xc4414b8fc10482 0x1d0c39787472792 0x3f069a18e691dea 0x3f0411e93cb00ad)) (q (w 0x4f241888e691dea 0x8f2734d3430e86 0x1b7438a4fc1852e 0x4d0e0198374a247) (w 0x1ca29e4c2a91471 0x4f2e84d872708de 0x498294bc7f5252d 0x147467d53cd85c2)))))) (q (q (q (q (q (w 0x136497553cf8e06 0x4f4e39c86c6a7a3 0x1bf28d8d1b11f31 0x14f479353d586ae) (w 0x13fc7c44f27806a 0xac453853d788fe 0x1c440ee871494e3 0x4f6640b88ac83bb)) (q (w 0x4ec666489e32761 0x4e929c4d3890ac5 0x2ba9d2c4e5001e 0x2be1118769082a) (w 0x4f6e39e85390e55 0x11e29eec6491a69 0x14ac61c93df83ba 0x165409e8a1ca7c3))) (q (q (w 0xa5466953e38c3a 0x4f9e51d88aaa7cb 0xd29f4c1bb042d 0x15042a183db0b2e) (w 0x4fae3a08e808b2f 0x2a8e5518a9b160d 0x4fb63a68a3d0751 0x1b3a273c4e71c49)) (q (w 0x15d29f7c2b509c2 0xeaa9f8c1570b6a 0xb327dfcfbf06aa 0x84c0bf5101a202) (w 0x429435c417f8b6a 0x4fd636e8710a7e7 0x343e18d82a51a1d 0x29ec44ac89527e5)))) (q (q (q (w 0x442609b9108a7ef 0x9ec49553f98636 0x28ac1fb53fb91c6 0x4ffe99a86b4a7fb) (w 0x2582a00c35505ad 0x50164bc94038a56 0x25464a8852b12bd 0x256a30dc1c90c35)) (q (w 0x256e80b88df0992 0x3f4478a540787b6 0x4b7496454098ca6 0x238c36e8cdea5bb) (w 0x31845f8540b8996 0x1d3455a87011fe6 0x10fc30b4ab58636 0x2fc42b18e8f0dfe))) (q (q (w 0x1c1c0728ff698c3 0xf24584844326e2 0x16540a880109fe7 0x4c740384ff79e42) (w 0x237298ec15d0b16 0x100c23984cb03aa 0x4dc47e583c920fe 0x406407280f118e6)) (q (w 0x3c542cc861d1fca 0x25d429c939d263a 0x442d9859b21b6 0x12fca038ff70b76) (w 0x43d435b531d92b6 0x3ac3338c73226e 0xc4017806f01e2 0x421433c50f58c3a))))) (q (q (q (q (w 0x1adc4518bbf281b 0x2c247f98758a81f 0x132c46e47598806 0x4b3c133912a9fe7) (w 0x11cc231940f006a 0x35ac30e80110eb2 0x2c2485193708eb3 0x122412e84030792)) (q (w 0x1c43ac916f0522 0x442cd859921ea 0x16cc7f9931d0b76 0x256c86d89751fee) (w 0x1d6625b84bf280e 0x132c471862111b5 0x17bc239907f03aa 0x2ad41e4841b0806))) (q (q (w 0xc407282bd26e2 0x162c0388c73147e 0x1d640ae812b024e 0x16ec008859b096e) (w 0x3fdc2d98ff3263a 0x501c4ad90db12ea 0x31cca054759897e 0x2b740f8861d04ca)) (q (w 0x149c29d803521f6 0x4c743ac84bd15c6 0x25d47fb859b0b76 0x12fca03895b21b6) (w 0x56c63785928eb3 0x4d49d590ec92b7 0x7040179282826b 0x2ad639e8f5e8383)))) (q (q (q (w 0x471a7afc5711085 0x343461150a38eaa 0xd1438950ed89fe 0x11c71943458c76) (w 0x389c24f8ed5009a 0x46dc0904e338992 0x45be5538e26a1eb 0x21b449e51b79ede)) (q (w 0x260c4a7892b11fa 0x26028e3cc8310db 0x41d48a35213a426 0x318c72982d8a0eb) (w 0x86c952531d8042 0xc1c0608024a54b 0x14ac5d2430785b2 0x235c854851ea6e3))) (q (q (w 0x20fc6d68908a757 0x23048918978a80f 0x30c41978357280e 0x1d1c61484450616) (w 0x50149d5851f1cd2 0x11141858c3106ae 0x258428f87471852 0x12fc6e08cd89863)) (q (w 0x11fc9dc5123a50e 0x2a2c4419328a757 0x236446d852d0b3e 0x466c46888d311ba) (w 0x501e4b0821b1656 0x400402683e5094d 0x2dfc5df8b9b2652 0x4ee442c885b0f62))))))) (q (q (q (q (q (q (w 0x167c23f852d1116 0x241c4818905121a 0x501c485890f1196 0x4eac48243e5a3d2) (w 0x243c46589071206 0x37fe10d8dfea80f 0x502e492897d130a 0x15bc10d86e11641)) (q (w 0x503e4a28919128e 0x156c93c81af24f5 0x37c48d838b18ca 0x495472281072756) (w 0x37fc46d41afa81e 0x2582632c8cd11b2 0x501ca058c65035e 0x1ddc3da877910ae))) (q (q (w 0x370c1f288451466 0x27a432c92872246 0xdac01a84490cba 0x1ca430e81f1065e) (w 0x13e4a0287252696 0x149c618851f1cd2 0xf964438552835f 0x2fe2443c65b18fd)) (q (w 0x27ac5fcc7291f86 0x2a7c5fc4dff953e 0x3916601870097f3 0x28cc42b8dbb219d) (w 0x313c4a150cf9656 0x30c47348c4f91ae 0x6be28f8dc3035e 0x448e47f8dbb1199)))) (q (q (q (w 0x34fc70f8e1500c9 0x3fc465821b1672 0x39cc78b8555020e 0x1fac3fa885d0ef2) (w 0x230446288c7107e 0x4e4c861833d15e2 0x45444b089432246 0x99c1fc8dc3250e)) (q (w 0x16fc36384bf0d92 0x20c622588309c2b 0xb6c16b80ed06e9 0x3c5e5c2895286eb) (w 0x25cc46290c390ba 0x448c9359146a247 0x3804a0289790dba 0x13e415b926d09c2))) (q (q (w 0x147c0d7872f0e86 0x4eac6dc918ca2a3 0x28cc49588570542 0x238c13f8dad1676) (w 0x313a59dc94f1322 0x45443978b3b0a56 0x39a461881af0e86 0x2cee4b084f90a3e)) (q (w 0x24149368b8b1195 0x28ac6f85151970a 0x454442b88551092 0x241c48189150a56) (w 0x1cbc37d8b3b121e 0x39a461881af0e86 0x13c20d7c4f90a3e 0x3b545ed8e2d25c2))))) (q (q (q (q (w 0x20fc52c884912ee 0x130436e885910ae 0x4df47858e2c8df7 0x216442b883f14b2) (w 0x30c690b93b49677 0x37c67479359279d 0x3c2e4b98cbf12a5 0xdca6b0c6c31ac1)) (q (w 0x28e28a8c0310066 0xd8c70c5255856a 0x49ee5408cd89c33 0x1c943938bfd1ed5) (w 0x324e6498ac69ed7 0x8f4970d22b05b5 0xc1415493598252 0x11942f74c6998d2))) (q (q (w 0x196479486c3097a 0x3b44f380350a82 0x3b616b82db06ea 0x31a663482970346) (w 0x8ea970c12925c1 0x106a634cc6926b2 0x4d662f485ef0872 0xcc0d082d703e2)) (q (w 0x195462e4c6998d2 0x17a423485ec98bb 0x8846d78c80a727 0x4d0e01893429b5f) (w 0x992a05c5051dd1 0x32a2a08c0e701ca 0x2ac40ba4ca98e8a 0x5d61518cd31e02)))) (q (q (q (w 0x1b3436585bd0eb5 0x14fe29f80349563 0x48a26dacdb52755 0x32c86654138b72) (w 0xebc0f18216a82b 0xabc7ec54178752 0x50662fe8ca69fb3 0x12f2944c52b2511)) (q (w 0x377412b89ff93fe 0x136429c836f0d96 0x388a6eec739187e 0x37748d84e238b5a) (w 0x14e485d8dff153e 0x37767308fcb09b2 0x8f229fc53d0a7d 0x1af28d8c055052a))) (q (q (w 0x8543504a7994f2 0x1bfc65e8700a837 0x1a44061823c997b 0x35e2061c31b1556) (w 0x2b1275ac9491d6a 0x4ce449f49ef93de 0x4dee11c937aa673 0x101c25e803100e1)) (q (w 0x13649e94407a786 0x3ca47958be6a787 0x330e6618d78a83b 0x3a3c9e78e9d26b5) (w 0x14f629e8034a83f 0xc6c64d941519f5 0xc8c7224c9b8e8e 0x1c0c1e5870099f7)))))) (q (q (q (q (q (w 0x5056039810a9c8b 0x154aa10c74d0e09 0x36d263bc55518ee 0x36626dac10704e6) (w 0x32ee19b93b71976 0xccc19a82e31fc1 0x474272856c866b 0x2bfc8ef853c9b33)) (q (w 0x2fc418e8f568a7b 0x2bfe95d8216863b 0xe9457f81bb05ad 0x111474e830695ff) (w 0x82c1af83ac860f 0x3f869a3853c9eaf 0xeba60cc02f1831 0x2fe295dc11d0eaa))) (q (q (w 0x3a0454f8b5396a6 0x840638f4ea847 0x29647b74f4f9f32 0x45c48888883284b) (w 0x25cc100907f12e2 0x44464bc86e71286 0x321485b82e716f5 0x38b2a13c9431262)) (q (w 0x242463482df16f6 0x235c14482011c26 0x247a5bdc5050dae 0x2dec197833d180a) (w 0x25e48888505284e 0x250c14489730402 0x162425e4b7b91ae 0x444639c85390e4a)))) (q (q (q (w 0x504415c85a718c1 0x3e647a7811f00ae 0x1b2c2c683dd096a 0x44445bd89770e8a) (w 0x16362e58b070b8e 0x99409789ef22b9 0x56c87d81f118de 0x149c29b853b006a)) (q (w 0x25e436e858d097a 0x25cc46b89531286 0x171c2e59111160e 0x169e39d8eee8b1b) (w 0x40647f2806b0571 0x1d6c38e86cd097a 0x137468c85b707b6 0x241c5b5890293df))) (q (q (w 0x6bc33e832496d7 0x146c21e8399253a 0x1b2406680232446 0x137491f43998e86) (w 0x940e186a70ac2 0x1c0406686c70732 0x25ba1ccc7430dfe 0xab411e4561a52e)) (q (w 0x40661e4840096f7 0x1abc46087f9238d 0x14ac82a908f0f36 0x1abc3fc896110da) (w 0x25823fcd055211e 0x884495486d99f2 0x13743fc886d127a 0x2b4c1fc84f91c52))))) (q (q (q (q (w 0x286c14b8e690cfa 0xe6430886050c32 0x1fe63a186c70d92 0x223a436c4e10d8d) (w 0x275c5954cf9961e 0x2424a028d130e36 0xd5487e8b0b12f2 0xfe467c861d13ee)) (q (w 0xae41d5832f09ba 0x186474e84f910da 0x2aac06386110c0a 0x1d0c36486c70732) (w 0x27dc2c9486d8ff2 0x95616c836504aa 0x181430c83f92439 0x32743fd87f90c22))) (q (q (w 0x1d0c364886d04aa 0xe6474e8aab0182 0x47eca02871a84ab 0x1b7482a8843117e) (w 0x5014627486d92f2 0x18643fd8c9d13af 0x18143fc87430c22 0x44ec43647fb8732)) (q (w 0x1b2415c83ab065e 0x186474e87fb09c2 0x1b1c3088aab018e 0x181412a87f90e86) (w 0xd841d542558732 0x9561fc825490db 0x313e39380f50e49 0xfe464ed4051c29)))) (q (q (q (w 0x1d0c3fc825514c2 0x1844302861909f2 0x1fec15c42558732 0x1b1c27087f90d92) (w 0x186427c8c9d0e86 0x1fe41cc86110c0a 0x12cc2c847fb8e86 0x1074620803501ee)) (q (w 0x415459088d69883 0x43f479e8b0b1212 0x310425785909643 0x82c1c986fd1642) (w 0x1fe427087fb053a 0x183c3a186c90d8e 0x31c060860509f2 0x95434b86831556))) (q (q (w 0x390212ac3f90732 0x48921c9d0230a7e 0x2af4749870909b2 0x2aac12a8703063e) (w 0x9563a186c70732 0x40821ccc3f912f1 0xe4e6e48393268e 0x274212ac2550731)) (q (w 0x258430e8bf1037a 0x1c04578871b019a 0x1fd476d86051182 0x1b7419e8e7512e2) (w 0x25bc4bc81431fba 0x2424478891f1286 0x16fc2cd874307f2 0x29ca34bc2550b62)))))))) (q (q (q (q (q (q (q (w 0x25c41a18c8113c6 0x1fe66468b111262 0x1fcc5198dad1a25 0x9ac3fc89610e86) (w 0x25bc2df88f10286 0x1fe612a859b0b62 0xcbc1a186fd1261 0x9ac0a187f90496)) (q (w 0x16c44b785bf11e2 0x44ec48f839904aa 0x210a1ccc6971212 0x28fa3fcd05521fa) (w 0x1fee92880c326f6 0x2af69db81072101 0x1a1c62381131775 0xb3428e81891ca2))) (q (q (w 0x1ffc17082b91db6 0x158449886cb12e2 0x136436e833d1fba 0x247ca028979191a) (w 0x1d0c484913b11e2 0x16fc2d886970a4e 0x25bc4a182550b36 0x4f322b0c2550b62)) (q (w 0x13e476d4697843a 0x1e5c3bb90550942 0x87434b87e70fda 0x1b74646804f1262) (w 0x250c4eb916b11ae 0x158469589791212 0x9542de85b10e86 0x2c2c0978abc8ac3)))) (q (q (q (w 0xa2414b8a8f147e 0x25824ebc8f111ae 0x1fd44608af12076 0x24c44a1891f2392) (w 0x1c4eb4abd92de 0x16f42cd916b11ae 0x24c412a85bf11e2 0x2af469587431cd2)) (q (w 0x16fc3a1894312f2 0x158473482550b62 0x158612a85bd12a6 0x32f24ebc3311b5d) (w 0x158255ec70117de 0xe3c5f5456187f2 0x1d0c38086ff197a 0x28f462f4b218ac2))) (q (q (w 0x22fa5ddc60f0d22 0x501436e871b23fe 0x2c8430e8c4720aa 0x2eec614832f06b6) (w 0xa742d887fb12f2 0x1d0c69583f90ac2 0x1a241d647fb84aa 0x12cc01a8e6b08e2)) (q (w 0x1fec12f84b100de 0x306465e89ed087a 0x2eec37f8a1f1a56 0x1d0c12a8561053a) (w 0x2eec38086ff1aae 0x158414e82550e86 0xc6c06187008967 0x9542b087430552))))) (q (q (q (q (w 0xfe4a0283988187 0x453a1ccc0c30966 0x1fe4434896f23f6 0x32345888f3d20aa) (w 0xfe425980c30732 0x16c42df859b0ac2 0x31fc8b940c384aa 0x233c6d6890084ab)) (q (w 0xfe63978dfe8733 0x242a259c151142d 0x158646c89631b5a 0x1a2646d8dad1219) (w 0x156c3979287198d 0x28cc29588571316 0x131427d8dad1b76 0x47bc4b288db121a))) (q (q (w 0x4a1a3a1c0c3128e 0x48cc48147fba78e 0x2efc3ca488b9116 0x13ec41e93aa8f2b) (w 0x25f44b189550ac2 0xe1a41ec94511b2 0x1e6c3bc8ac50452 0x1c4c46088c70faa)) (q (w 0x481a114c20104fe 0x27b639d8a1f0952 0x14e49298eeb13fd 0x1cec8ef8af709b2) (w 0x449c6d688c893ff 0x1e5c434883b170e 0x36b446b4b219086 0x1e5c41d89091777)))) (q (q (q (w 0x258487e8f3d20aa 0xd479492a913fe 0x27b4394836106be 0xb7479e4beb8e76) (w 0x31942788b89012e 0x21143bb88170fde 0x86c5904b899076 0x2e242b091e90ade)) (q (w 0x244a590c6e109f6 0x198c5328f3d27aa 0x243c472890511fe 0x2c863708b211216) (w 0x2434491821b138d 0x31bc0978b2111b6 0x4974393861d03d6 0x99c1598f2506be))) (q (q (w 0x1b1c5eb80350b36 0x149c25485430a82 0x27b439d896117d6 0x27b639d942313fe) (w 0x27fe2dc8f0513f1 0x2c864bb907f27ad 0x2e265bc93451579 0x151c4b989531642)) (q (w 0xae4364859b21fa 0x4bdc30e8b0b13fe 0x1b2c72b8dff0e4a 0x12a44f689ff0572) (w 0x3c6c4ff82b90d96 0x16424ffc9ed153e 0x235a590c6bf0956 0x222c24d83991bd6)))))) (q (q (q (q (q (w 0x21748f48961280e 0x445c45988b7107e 0xf747ca43998dae 0xe644f5836b17d7) (w 0x1c8439b89ed12ee 0x2c8439c872f26ce 0x2d62590c9ff0e3e 0x2c845f7cf1b07ba)) (q (w 0x27924ffc9ff0e3e 0x27964a189771e6a 0x944f280a105b9 0x604223812f0252) (w 0x99c10c841f0c26 0x38047b8903313fa 0xf1c25584b51ee6 0x27e40a88c0d026a))) (q (q (w 0x12744f680130b72 0x147c9b3873719a2 0x27fc5fc87390e5e 0x2efc5b38972878f) (w 0x41fc3758943116a 0x1cb4819861d11e2 0x25dc36b8b0726ce 0x150c38e90fa883f)) (q (w 0x27b420f4447896a 0x111c1e387370e5e 0xf1e4ff8bf919a2 0x2b740378ee50979) (w 0x96425e441f87be 0x43148f942598d86 0x22cc3d8916523da 0x4a344a0449d964a)))) (q (q (q (w 0x1b5c66c849d1292 0x127691e883d213a 0x2574262827f16d9 0x2384489896b11f6) (w 0x16c24e898f129a 0x1964236825904be 0x4d9c396814f083e 0xf1c39c883d0e5e)) (q (w 0x966394873713da 0xa844bb87910939 0x99412e8e4b00b6 0x1cdc39c936704b2) (w 0x27b4394872d0e5e 0x12dc8834259878e 0x96612c85430a82 0x236a20fc19f26b1))) (q (q (w 0x503a24ec8dd14ca 0x147e8c6849d1b76 0x23bc4b2913d12cd 0x433c4b549e5923a) (w 0x27f64c788e11226 0x247417b804f2555 0x1b5c28f894111aa 0x4d9c20f89fd213a)) (q (w 0x150c293872f0e3a 0x14e44f683c7107a 0x31bc0bc82b88a3f 0x147c39386c70d96) (w 0x12a42a1803524b6 0x503a28fc25913da 0x27948c6849d258a 0x20f49b3909d0dae))))) (q (q (q (q (w 0xbc32d928312ee 0x1ce439787370026 0x47a224ec6bf0d86 0x22cc41f87eb1732) (w 0x24124f2c2f7164a 0x2394465890716da 0x1b5c4f249fd921e 0x4b40d1839893cb)) (q (w 0x25dc4fe89e5025e 0x250c41e93671132 0x8c20d439982c2 0x61c9d682190bda) (w 0xe640e081270256 0x1b0c35f849d0cca 0x1cdc3978013097e 0x34f448141878e72))) (q (q (w 0x1b5c9eb41c191a2 0x25ac8fa893a8733 0x253447089291226 0x47c45a281c0893b) (w 0x126c0dc49e59116 0x21748f4940713ca 0x20fc3d887eb0fea 0x1b5c88b88b3116e)) (q (w 0x478489b8f3d093a 0x12f402d807113ce 0x1cdc39c9367030e 0x147c394872d0e5e) (w 0x9641e389ed07be 0x6e491c8688830f 0x22cc456883f0fd6 0x3cf487e849d222e)))) (q (q (q (w 0x1a244b2449da6ce 0x427436b92728a3f 0x20fc28f856f12ee 0x4eac4ae4689907a) (w 0x263c4a688e112d6 0x2504a0788d093cb 0x501c4f286d7164a 0x27f69b388591166)) (q (w 0x27f441f868923d1 0x1cbc39b873926ce 0x61c2a087291fde 0x61e1e389ed04b2) (w 0x9664a08b2b11a1 0x1a264708b2b12d5 0x22e43b087791c39 0x1b5c59280370f36))) (q (q (w 0x1a2417b8b990462 0x96410d8b3913b6 0x1fd43f5883f26ce 0x36d417c8e3293ff) (w 0x232c48389051226 0x222c4ff8903121e 0x27fe41f936723d2 0x244c85c8ba11c59)) (q (w 0x4b0a590d367280e 0x27fc1b38b2119b2 0x1cbc9b3832f107e 0x2e6639c8737107a) (w 0x1baa5d0c6d7222d 0x17a42f88bf98dae 0x2e8454c89fd0346 0x2e6442c88b313ca))))))) (q (q (q (q (q (q (w 0x1ce438f872126ce 0x2e825ccc72f0e6e 0x22cc79489e513d6 0xcbc4ff89fd10b2) (w 0x279241ec83d26ce 0x279642c88b31742 0x2efc4988a8d168d 0x1a2459288b512c2)) (q (w 0x279441f82590a3e 0xd9ca0e8b2121fa 0x61c5cc832f107a 0x147e9b389ed078e) (w 0x1b2a344c5411eb9 0x25ba41ec6c71bf6 0x20f42548acb093a 0x147c3448f1b13d6))) (q (q (w 0x27b41e381871732 0x25841708db4893b 0x3c6448f88d712a6 0x419c49889091286) (w 0x12740618187065e 0x2eec4b044a993da 0x242410d87971076 0x2e64977451f923e)) (q (w 0x30c4f683c7030e 0x1b843a149e5893a 0x12a44f58f2913ca 0x12744f681871732) (w 0x415428f4743878e 0x27ac79487430a3f 0xf1c0c38b990952 0x4d145bc44a993da)))) (q (q (q (w 0x12f412b86ca8e87 0xd9ca0e8b8893cb 0x2e6424e80c30952 0x12764f683c7030e) (w 0x3e5c79b909b2239 0x11b44f244a98a72 0x42ec39284a91e36 0x2e6424e84d90a72)) (q (w 0x61e4f683c7030e 0xf7c22f80312715 0x24fc26481c0878f 0x12342e341c191a2) (w 0x31c254c56b093b 0x27b408f84a893db 0x158a254c4d90d8e 0x136436384a9093a))) (q (q (w 0x3e647a7811e893b 0x15ac24985248953 0x447a4f6c11f0d32 0x24c44bb850523f6) (w 0x31bc898841f0382 0x99c4f6801f0276 0x12742548979006a 0x1b1c1e384bd00de)) (q (w 0x61c26c86cb0542 0x1bc24e84a90186 0x1b2c15083c7097a 0x1a5c498449d89b2) (w 0x446445987eb1212 0x2a605481c10a0a 0x2a4898819d1b55 0x95e01a826704ae))))) (q (q (q (q (w 0x1a5e481828911c9 0x1a5c141827f11d5 0x234497a88ca8d2f 0x2a605486978d2e) (w 0x27b62ff82f91b7d 0x1f343898def1c85 0x20ec41f8a2b1166 0x141410089ed1c66)) (q (w 0x241448a88e51a76 0x48f44858903121e 0x1284264895293fb 0x13c59288b3107e) (w 0x7c498e84bc93ff 0x4e4c789841b0cd2 0x2a360d18ea70bd2 0x3e044fe850513fd))) (q (q (w 0x38b406e877293ff 0x1ed445987131bde 0x211441f8a2b0eea 0x1c250883b1082) (w 0x23ac68b84c926ee 0x252449f8945129e 0x27f491e804f13fe 0x95c86f47739f02)) (q (w 0x61c1ef84bd00de 0x141c4ec87ae84af 0x11ec65849d9a002 0x2b1429a833f0f1e) (w 0x484c38987cd0cf2 0x21045158bbf0eea 0x265c3138f811076 0x11ee4c782011302)))) (q (q (q (w 0xcfc1a08ca304ad 0x61c4cb894d065e 0x180c5df92b684af 0x8a4389856f1186) (w 0x1e0c3c5887704ae 0x265c4c786271f02 0x11ec25085031302 0x253447d800713b2)) (q (w 0x1324489804f247a 0x91434b877312ba 0x1fa411b4229830e 0x8a41798131158a) (w 0x244c4ae88fb009e 0x9143b9898f129a 0x8a60c38697247a 0x17c42f98a8d11b5))) (q (q (w 0xbdc31382011826 0x236447188e11192 0x8a446888dd1196 0x61c7c0923d0152) (w 0x1fb43bb8e268453 0x421c13f84c9046e 0x235c027894312a6 0x4b409789771212)) (q (w 0x8a4150814f101a 0x4c24e874f0e8a 0xbdca05422989b2 0x25e412bc909046f) (w 0x1a5c19781c112ee 0x12e430e8c052026 0x61c9e88b570b26 0x11ee114846b02ba)))))) (q (q (q (q (q (w 0x12a424ec0e71f31 0x1bc4f98b588c07 0x180c36082610972 0x16c40ae84d922a2) (w 0x4d8423193888ee7 0x1bc3608b590952 0x1364602825d0972 0x25ca254c5b102ba)) (q (w 0x25dc2cd89431c76 0x3e0483f88f11212 0x279430e87450fd3 0x40441ee8c5d16b2) (w 0x11ec2d884a90ee6 0x61c114815d08d6 0xc45f5422989b2 0x70412b897688f7))) (q (q (w 0x187433391371a5a 0x34543f442578d2e 0x95c2cc812b26b2 0x1c44f3802f01e2) (w 0x25e42d8847b097a 0x23c212bc5b9030e 0x12e4254c4d90b1a 0xae4365874504ae)) (q (w 0x136411485b10b72 0x446487888ac84af 0x12648c0458d8a0a 0x280c4dc449998c6) (w 0x2384489893b1252 0x163687381c10b1a 0x604094849901da 0x4dcc23d8e8b0432)))) (q (q (q (w 0x4c09a826727a2 0x187436381871ac2 0x1b3415c81511ee6 0x3b611484d904ae) (w 0x256c24c82d70b19 0x3b4967866703ce 0x5447b98d610c3a 0x1b1c36682670572)) (q (w 0x11ec12b937327a2 0x3b611484d9030e 0x13c460883f26f9 0x260209ac9530992) (w 0x421c9ab4219a236 0x3e040e081350432 0x235c484804f123e 0x4d649a18c0e8433))) (q (q (w 0x3f7c38981a30c3a 0x8644a1833d026a 0x242446b891f026b 0x3e0413382b91ac2) (w 0x4dcc9e886c70d9a 0x61c11480ed09b2 0x24247c081348433 0x25e448f888b11ae)) (q (w 0x45f40384135830e 0x4d43a283c7097a 0x3b411484d90b7e 0x1d3c2e342578432) (w 0x86412b82b90d96 0x3b626c822901da 0x86615c9011220d 0x8a607684b70951))))) (q (q (q (q (w 0x25dc49885051e81 0x20f488390110382 0x8a4061874f12f2 0x149c26c81870d2e) (w 0x3b429b853b096e 0x64c5f88b788453 0x5e4096912f033e 0x2d7c09a87450d96)) (q (w 0x8a42dc85bf029a 0x14ec01a84b709b2 0x4d20a6c0ed0a6e 0x86405441358542) (w 0x4f4496e86cd026a 0x14ec29b814d26e6 0x61c07684b5096e 0x3eac16b40a989b2))) (q (q (w 0x6741a980ed85ba 0x45429d8f98826b 0x4ff4456414d8062 0x41fc4bb89791ede) (w 0xd420f813502f3 0x1c425e847b0b12 0x4d432b8178833f 0x12d429b803521f6)) (q (w 0x33fc0c385c7033e 0x53436582b314ae 0x5e626c80a90ea6 0x67e09d81c7243d) (w 0x2fc47cc839b1bad 0x4b48b38193096a 0x5360a6803502b6 0x67c0a6853708f5)))) (q (q (q (w 0x33fc52b81790b8e 0x13643a986cb0566 0x1114351414d8152 0x11b41d0811b0a4a) (w 0x1c425e856b0ac6 0x56e0188537091a 0x124c34d93991601 0x3bac07286990ad6)) (q (w 0x1d4c52b84d9097a 0x6247ce41798186 0x1c6c09e8f69025a 0x1ffc48f83431b5e) (w 0x21a445f879b1d52 0x31bc20f87f920aa 0x23920c9cf3d006a 0x283448f890b196e))) (q (q (w 0x1fcc43487ef1d52 0x65482a87f90d5e 0x4bc09d80230836 0xd409a8f3d0326) (w 0xf7c0bc85270a76 0x3e044bc897702b6 0xacc0a680c30b62 0x33fc2cd86cb04ce)) (q (w 0x13640548a570ea6 0x3ccc64440a9830e 0x4c5479e8f4d0036 0x47ec388413592ee) (w 0x235a0a6c97924d6 0x230441f815b9656 0x536295814d0327 0x25e4484813512c2))))))))) (q (q (q (q (q (q (q (q (w 0x287c3658a9304ce 0x30c9b381871f02 0x65653087510152 0x25842bb814d12f1) (w 0x30c9b381871f02 0x4f64278414d8152 0x25c4b0852b22aa 0x4ac61382dd05be)) (q (w 0x2c3c964859506aa 0x3e040a6896f0b62 0x25e40ca84ab26ce 0x2a40618977030e) (w 0x67e1a18d4a829b 0x485447488e711de 0x4d9c7c0814d026a 0x30c4bb818712f2))) (q (q (w 0x4d64848a610152 0x4d414e8aa520dd 0x12b453080a9030e 0xbe43774135832a) (w 0x215c41f8a591c66 0x13142958b6b10b2 0x241c48289151226 0x4d9c7c089031196)) (q (w 0x20fc459917e829b 0x30c0a6936702b6 0x49f45538b2a832b 0x36ea0e3c8e3129e) (w 0x6544a688e11686 0x30c0a69367038e 0x13c66c916e832b 0x250446a896b164a)))) (q (q (q (w 0x4d9c09a814d032a 0x2a40c380c31f02 0x14148b78b24826b 0x27e42558e00829b) (w 0x71e785896e832b 0x28cc42b92f912e5 0x2a427d852b02b6 0x61c4bc81351212)) (q (w 0x2582054c0a912c2 0x2a40c3ccf50ea6 0x59613e81648433 0x21c7cc42298436) (w 0x1ce45049111153e 0x139c27093d30a72 0x138415190a684af 0x141411489908737))) (q (q (w 0x25f44c7892504ae 0x14e439243a19292 0x11ee273896e878f 0x14e439c832f0e51) (w 0x41244c186d71c26 0x25e224cc9451302 0x1266135849904ae 0x37d4254c0491a45)) (q (w 0x204c3f587f50462 0x38347058a750e26 0x804135821b05ee 0x2a40398977067a) (w 0xe8424c89430dba 0x2a400a839b08f6 0x2a400a839b123e 0x28ac31691868743))))) (q (q (q (q (w 0x22b40248ee90fea 0x38b4644833d1166 0xbdc36b88f711fa 0x3ce428284e704ae) (w 0x23ac47988fb0436 0xe6c03983a111ce 0x352212bc0a9002a 0xe2c6ef85350c5e)) (q (w 0x1de45638a750e26 0xcf445688b91456 0x86412b89088743 0x380c4b8425792c2) (w 0x24c440790e11456 0x24c223dc201070e 0xb7c3818bf11fa6 0x25e419e816b08f6))) (q (q (w 0x1b2c13387450186 0x242405484e10e8a 0x30c6ee85c688f7 0x250a24cc74527a2) (w 0x247c478849908f6 0x25cc05480150736 0x8644b082570186 0x864a09896e8433)) (q (w 0x8d44bb42198152 0x1fac3cd8a590ae2 0xcf438988c1117e 0x25e410d89430c4e) (w 0x370439c8f811212 0xcf411b8f08846b 0x250c11bc2450aee 0x8d433689790c4e)))) (q (q (q (w 0x95e39c80a909c2 0x4a2c23dc33d10d5 0x240c47289151a76 0x15dc39c8f8104ae) (w 0x138411a866d2462 0x34ec23d42578152 0x15dc48188e5122a 0x40dc638856688f7)) (q (w 0x44dc60d8e99017e 0x198c50e8947065e 0x8dc475892d0286 0x86c4bc862702d6) (w 0x19b49188f8108f6 0x11ee04384bc846f 0x14e479493531f32 0x4d84236847a8933))) (q (q (w 0x1ca439284991e46 0x1b2c13382370a72 0x2a4270823504ae 0x8644b0866d0aee) (w 0x8de3138b3e846b 0x258412bc7452561 0x19b410c85770152 0x2b9c48f4235846a)) (q (w 0x149c546447b856e 0x36fc94285f1218e 0x48c42bb892b1a5a 0x246447f82f70cda) (w 0x30fa273c9290a0a 0xcbc273858d8e72 0x24a436b85051c26 0x23fc13e80a909c2)))))) (q (q (q (q (q (w 0x239c12b89190402 0x11ec00a839b123a 0x15dc054866d046a 0x2b9c00a42358432) (w 0x95e05482a30736 0x249448e874f195d 0x95c05484e100e6 0x1ac25e439b846a)) (q (w 0x14e485d83df006a 0x8a44bb447b956a 0x21c34c84f912f2 0x8c222914a810f) (w 0x15ac2b181190a4a 0xf7c22f803308da 0x15dc23d8087097a 0x1fcc6e78978810f))) (q (q (w 0x50c2bb90551086 0x21e29b808689cf 0x107c035853b0979 0x86c273808707be) (w 0x99c2bb847b1f02 0x1a1c0898a18810f 0x86c2738087188e 0x15dc23d8f8104ce)) (q (w 0x1b2c47889431212 0x2a427093730e9e 0x12643238984810f 0x282461f8725065e) (w 0x50c4c885390e72 0x86c13485050452 0x243c4a4898f11ee 0x2a42708961010e)))) (q (q (q (w 0x21e10c839b046a 0x30c4b387451ab5 0x15dc05484e1010e 0x25ca043c2350432) (w 0x2a411a8087253e 0x2bc2043c0a9030e 0x151c4a994052182 0x151c78c8973123e)) (q (w 0x5820c3c94312f2 0x1cbc0c3416183da 0x42a4336808704ae 0x198c48641878152) (w 0x1b844c5421991ca 0xc5405142298dba 0x19940f58da305ba 0x4d2c393846f23c2))) (q (q (w 0x49b4958423586ce 0xe6e3708970862b 0x11ee36b86e11311 0x27d224cd2e50e51) (w 0x1de443142b7856e 0x199e15689a489cf 0xc8436286bf1861 0x23fc13f89188643)) (q (w 0x25b234cc88b119a 0x2d5a357c9631a66 0x1b456d46c587b6 0x4f8c54d46cd8546) (w 0x27ba38dc5b707b6 0x346454d93d30e5e 0x2abc11747738b6e 0x13a42db86ce8fd3))))) (q (q (q (q (w 0x21ae1ab83a8901b 0x324a43bc3230479 0x2b8c558488b8dba 0x1b49f283672022) (w 0x2722489c2a309d2 0x13c427680ab0766 0x24b615a8bd6922b 0x257630e84f91dd1)) (q (w 0x41aa4c1c4ff26e1 0x1b41518015173a 0x262e0f18fe89313 0x2b8a4cbc4c30941) (w 0x13942b249a589ae 0x43a445749e5823a 0x22a449d49e7990e 0x262c1d448a9992a))) (q (q (w 0x14ac46a498b875e 0x258c1008cba93df 0x24cc47988d9128a 0x196c29f49f592fa) (w 0x27e639c87290e4e 0x27e41b583691e4d 0x9dc48c49fd8e72 0x226644c88d111d6)) (q (w 0x3c9a48cc3311a9d 0x25024ffcf2b06de 0x24fa501c8ef1c76 0x287a504cb4b16ce) (w 0x41c4704a0d8e76 0x2d224b5c96b129a 0x3e41c64a199822 0x23544f78cee951b)))) (q (q (q (w 0x445485049ef91a6 0x27bc4714aaf8e22 0x1d04795853c958b 0x140c1e18bbc8a7b) (w 0x2c8627d924c9603 0x2cfe24483d70801 0x12f42a18541083d 0xdcc0f8841e9687)) (q (w 0x137c25e4b47a2a2 0xa245b64b5f87ae 0x2ae62668ab896d7 0x4ec2378c6d90de1) (w 0x1b7c1a24b6d8b4a 0x2c062638b00868b 0x47620dcd1ab0371 0x9149ba4b9981de))) (q (q (w 0x1bd628786f497af 0x4ffa5f5c27d1c25 0x1b9c9764c0d8d62 0x30660618ddc981f) (w 0x4552618c70920e9 0xde49e64c41a0ba 0x276602689d898bf 0x49fa2f0c5cd0bc1)) (q (w 0x1b4c6a94c638dce 0x2be35580ae98cb 0xefc11f8ce11d89 0x127c8218043008e) (w 0x1ec43ea885d1c4e 0x133c45988b7107e 0x1cbc3934c71800e 0xf8c1f3849e990f))))))) (q (q (q (q (q (q (w 0x18943118cb887cf 0x1ca264ac5df0bc6 0x27fc7958c9d8a7e 0x8ca657c7331947) (w 0x17a2658c21f0092 0x174c7134cb78256 0x14c475e45d39466 0x14c471f85549973)) (q (w 0x32f619f87129977 0x18ec65e4cc78c5e 0x33460268a44997b 0x1ac9ce4ce18a32) (w 0x27cc1d54cef8a76 0x428c08d846f1a0e 0x18143088aab0c32 0x12542e08c150d4e))) (q (q (w 0xa641d346118426 0xa420b49f386ba 0x13c42769387013e 0x206c2414cf98dae) (w 0x16dc9cb481b878a 0x341e26e8a770022 0x2f3a68bc6df1261 0x2a749a74bcf8c4e)) (q (w 0x3d847ca4a9d8a7e 0x47414d83ac9a67 0x1fdc3548a6a9a77 0xcf40a189db143a) (w 0x4952354c27d0436 0xa849cf4a6b89d2 0x352e39b8eac9a7b 0x1aa631385a10d51)))) (q (q (q (w 0x26224ffc9ff13f1 0x1ab45c3498989c2 0x356e2d08d5393b6 0xe2a6b0c53124e1) (w 0x373a6d5c33b01f6 0xacc7004dbf827a 0xf6c3a984070022 0x32926e4c4dd1a32)) (q (w 0x5325cfc5b7173e 0x1d147304ca5809e 0x1d049f58a9c9bbb 0x37ee17b8e2c953b) (w 0x380608e875514e1 0x382e29a83410e29 0x3d426aec33d1ab9 0x84c75786a10eaa))) (q (q (w 0x30d443c4e0d8b6a 0x30d610d826f05fe 0x37d2510c6391441 0x3932709c26f0436) (w 0x43270ac6b514b6 0x3c7412e4e1d9c7e 0x2acc31c8e169c77 0x83e1078f5a8c73)) (q (w 0x411c559d0d50a7d 0x21b608a886c9c2f 0x3bba720c52b27cd 0x4c62721c73f0c92) (w 0x1cfc324869d08c2 0x1cae29f872a9cd7 0xe9c08d82110049 0x39d63aa8a070752))))) (q (q (q (q (w 0x3a2e478827711ad 0x28fc09384ad1421 0x247c1338909212e 0x25d483f82831d16) (w 0x250c47888d7051e 0x284647888d70512 0x3a2e83f874f1739 0x242491780151726)) (q (w 0x9c413e8975123e 0x41fc47889430516 0x4f92749ca1104ce 0x1d4467a4e999a5e) (w 0x2424142897519eb 0x2844749907f11e2 0x284467a907e850b 0x139473c4cf59d26))) (q (q (w 0x454c5af85c89d5b 0xe3c11d4ebd98aa 0x49c74c806d1d7a 0x8ea75ecf0127ca) (w 0x3c040938ebd0722 0x99c83f85f127ca 0x9e448f8e931422 0xa144788cf512ea)) (q (w 0x3a4e0ae8f008723 0x25d413c891f0722 0x284414288f119ea 0x281c1c78486850b) (w 0xe462fd8784871f 0x18d44b8448792e2 0x33d60368fd69423 0x225c33685d3117d)))) (q (q (q (w 0x18742c84ebd9126 0x1b5475e87111d8b 0x3af6384940512e2 0x1d5495d91f90d4d) (w 0x42644a182131d7a 0x225c2f882750d66 0x235c133891f0b36 0x1cfc3248eae8d67)) (q (w 0x9d4359894312f2 0x225c2f8819512ea 0x1ace133891f0b36 0x227224bc43d092d) (w 0x174c5204ebd8ba6 0x254c2638a418a0a 0x3b9633689a907b6 0x235c772922912e9))) (q (q (w 0x33d614f8cf49dcb 0x250c775c13702fd 0x25d413a909902a2 0x247c772922904ce) (w 0x38ca67ac8d719ea 0x25c42fd8ee58a0a 0x1bc58a4eef9466 0x82c34f4f0587ba)) (q (w 0x1352784c9f7006a 0x26a477788f1113a 0x235c13d84b91e17 0x9ec7854f13923e) (w 0x14dc29d8f089e17 0x3fdc4a94f1d8eaa 0x25d4256806b1e26 0x2d5c2f88f1d02f2)))))) (q (q (q (q (q (w 0x2c5644b8b0f162a 0x254c26d8f0b11ad 0x247c58a939d097a 0x3c740bc897516ae) (w 0x174a0bcc5f1112e 0xcbc63588bf1dde 0x3043c180f71bee 0x124c27c8525014e)) (q (w 0x159c4bc8975098e 0x12e46f68a570ad6 0x17ec33686e70956 0x225c3aa89710bf2) (w 0x3ffa255c115019e 0x12ac4a94a5786c2 0x5e41ee83db1e12 0x225c3aa85f11e3a))) (q (q (w 0x27dc7238f0882f3 0x4bcc83c44ab8eaa 0x2e4c9a04b1592ea 0x37e49108b8710d2) (w 0x225c82d8b150ea2 0x415447889710daa 0x2c564b7891f12ea 0x21a41978b95229d)) (q (w 0x44ec2cd8e2f0c8e 0x1cdc2708ad50d9e 0x247c0a18b1512f2 0x23c41428971112e) (w 0x1b9c4ba896f20aa 0x225c39b86ca962b 0x14142e94b5789c2 0x1e5c456902c972b)))) (q (q (q (w 0xabc4a189092276 0x25c436a8b15056a 0x3ba258ac97520aa 0x37b64bc91fb278a) (w 0x1b2a5abc2a316ad 0xa8c27088970ea2 0x48bc00a8e8a9bef 0x37b4843936d151e)) (q (w 0xa8c2828b571bee 0x2d5e27088970dce 0x25e491692471211 0x16fc91b89430e6e) (w 0x2d5c48f8b151cb6 0x1ac444b905509c2 0x13846d08896962b 0x2f844ba4b57962a))) (q (q (w 0x1b549788dd1009e 0x2c525f0c4bf12e2 0x38ca6d0c897240a 0x1ef46f94ded907e) (w 0x166c2a58fb69bef 0x2a943da8d648a97 0x1c2508931108a 0xa14478804f1bd6)) (q (w 0x2c2c6e38e5b1212 0xa7472f895322d6 0x2c5446b8547112e 0x36ca3dac6e70a0a) (w 0xef472d84950022 0x389c25284bf22d6 0x1ed489d87971076 0x14146e38909009e))))) (q (q (q (q (w 0x225c82a8b1511ae 0x5e23dac9710daa 0x1ed644b87b50b62 0x359644b87511a31) (w 0x24c472193e112f1 0x1fbc42b823105da 0x20ec4228a331456 0x1b54027826d1656)) (q (w 0x224c48489710bf6 0x225c2d88a1b2276 0x247c6b289530982 0x2d5a6b2c7b512c2) (w 0x4b8c6b288d7056a 0x1c5a6b2c8970b62 0x1ddc0ad4717852e 0x235c2878d010fda))) (q (q (w 0x1fb64b08a9309c2 0xbb43f687370035 0x25dc4788909043a 0x21e23f6c8970186) (w 0x340637382851f6e 0x37e446b84c51bd5 0x489c46b4db3912e 0x43f426e8c89009e)) (q (w 0x13fc176821d0582 0x38ce94f88969c5f 0x235c723c4cf1bd5 0x38be71789531c66) (w 0x38cc717827f11ad 0x38bc53089429c5f 0x2c5462f4e2f912e 0x89c3f64c5f843a)))) (q (q (q (w 0x288c45987eb18be 0x1fb62a38e2f05da 0x317e44b875127dd 0x235c6d98e4712a5) (w 0x1b9c717828518be 0x235a3f6c7ed1286 0xa142608deb162a 0x16f44a986e71c5e)) (q (w 0x1fb644b87ed0b62 0x317e34f8c550cd5 0x2f2a6d9c73f2315 0x3bbc46b4e2f899a) (w 0x2f2c4b08e3389b6 0x250a723c6b5113a 0x235c009828d207a 0x1b9c1428267112e))) (q (q (w 0x3a2e2d986c49cbf 0x27dc5fa4eef912e 0x3bbe777895297eb 0xf8436687170269) (w 0x374238bc8971dde 0x225c324905309fe 0x3bbc38b8975099a 0x23c42d78bca9e17)) (q (w 0x25e430e900b1e27 0x225c4fb806f0c92 0x3bbc38b8975099a 0x24247fa8f129e3b) (w 0x133478e89431e16 0x27dc037861d1dde 0x19244bc871712ea 0x33d44784f0b912e)))))))) (q (q (q (q (q (q (w 0x1ae467ac4d509a6 0xcbc63588c114f6 0x163c130826504ce 0x1bc30e8eef0b12) (w 0x25e438b897513ee 0x45e2789c8970c92 0x397c708850506ca 0x12f426d8c0502ba)) (q (w 0x25d40378eef07c2 0x3c2c4b0853b0e2e 0x301238bc89713ee 0x1bc78987171a5e) (w 0x1c5e44b864b13ee 0x121a72fc1dd090d 0x11ec8384f0b9422 0x149c37380350a82))) (q (q (w 0x3c7638b8b589e27 0x1ba421892af090d 0x28ac3bc90b714ea 0x226c4538ed914b2) (w 0x250c77784d5113a 0x10c6373828511e2 0x16d421885b112e9 0x414c2c98431912e)) (q (w 0x57c1b6836312f2 0x35d41978717039a 0x1c5c2c9415f9e3a 0x1ba41c34f2582ba) (w 0x229c52c8779216e 0x10c426a81f9113a 0x16d44ba88f1050a 0x25e48298f250b62)))) (q (q (q (w 0x57c01a836f06ca 0x1b9c1978d751286 0x3c741ee8eef112e 0x10c60378c0482bf) (w 0x2c42434f2582be 0x1f421580d51e4f 0x1ecc1f98a750e2a 0x226c452882b1456)) (q (w 0x1c26a8a831146 0x235c4ba88f109a6 0x99c2cd85b10b6a 0x73402d8f0500da) (w 0x348401a826504ba 0xf3477788971e4a 0x1b4c0af8f1d07ba 0x10ac2278f2681ab))) (q (q (w 0x1ecc1f9807d01ba 0x226c452882b1456 0x1c26a8a831146 0x235c4ba88f109a6) (w 0x99c2cd85b10b6a 0x73402d8f0500da 0x348401a826504ba 0xf741e68eef112e)) (q (w 0x354369815f1e3a 0x1cb206ac15f0862 0x57c06a89791f1a 0x17e44b840d58e2e) (w 0x21e405a8b0481bb 0x12e2d782ff0096 0x235c49a811d235d 0x22ac66f84590c6a))))) (q (q (q (q (w 0x228c41586d30416 0x1d5435b889b1456 0x35448f8533112e 0x166c2d9895311e2) (w 0x124c37385b5050a 0x57e44b85f121ba 0x235c26980071a71 0x39d41d582a701f2)) (q (w 0x30d40128909062e 0x124c0af8487014e 0x3742f8875521ba 0x254c47880d5123e) (w 0x1b4c10581cd0b66 0x22943d9889d150e 0x16d4142859b0d6e 0x337a0afc6e7112e))) (q (q (w 0xc5e369852f1422 0xc5c243852b1801 0x3740af8961099a 0x1b4c0e685b312a6) (w 0xa142cd86b714f6 0x57e37388970b6a 0x57c1a585350e29 0x1b4c35b889b1456)) (q (w 0xa142cd80d5123e 0x57e44b86e70b6a 0x133427f8cc50d6d 0x149c23993db12c2) (w 0x166c2f88fff21aa 0x254c37385b5050a 0xc5e44b864d0b66 0x57e18b815f12f1)))) (q (q (q (w 0xc5e2438d9f1261 0x121c17885d11f71 0x29d449882211bea 0x226c53d8a2b1382) (w 0xd7c87e89790d6e 0x7340af832f06a6 0x247c2bb80dd0cda 0x16d4142859b01aa)) (q (w 0xe420afc6e7112e 0x174453a8dd505e2 0x29ec0678a2b1382 0x1c2435b83771136) (w 0xb3a218c221065e 0x4fc1c88ca705e2 0x1ff467189c11902 0x17ec110889d1136))) (q (q (w 0x1ba42ea84f28723 0x93416782d301be 0x1ff442489c10136 0x1adc44e889b0722) (w 0x25e41b080350892 0x43f419780dd0862 0x25c448f89310442 0x1b9c142815f01aa)) (q (w 0x166c44b85b511e2 0xe5421b856881bf 0x123474d86a3083a 0x1c5429394050eaa) (w 0x25e482989f7006a 0xcbc06f8e4306aa 0x1adc44d8a2b0be2 0x16d4373828502be)))))) (q (q (q (q (w 0x158a06fc59b112e 0x3a6c20e84371c66 0xe4644b848d0a4e 0x2b4279840d1d35) (w 0xd2c243850b10f2 0x25e41c881dd0e2a 0x247c06e87550e56 0x28ac44e884901aa)) (q (w 0x254c0af86b71136 0x166c2da82850b66 0x1124373847b01be 0x397a1c8c8970c96) (w 0x3ffa1cac0dd1872 0x30041ca89790a82 0x28ac53d80d5123e 0x112423d80df1136))) (q (q (w 0x16cc4a986b7099a 0x166c44b85b5050a 0x10c61c889610dce 0x149c2958fff12f1) (w 0x225c1c889610862 0x18dc4b8439181be 0x11661a48c6b0863 0x15ac46b84bf1605)) (q (w 0xeac1d4869b054e 0x21e416f80b3016e 0x121c61a850b1212 0x25843aa811508b2) (w 0x3ffc4bc852b0a66 0x35448f80dd0a4e 0x226c515889d150e 0x254c35b88a50f66)))) (q (q (w 0x16d447882850b66 0x11ec06f859b112e 0xe4401a80cf0dce 0x2b4278445982be) (w 0x3c2c2e8c50b10f2 0x212406e81dd19be 0x1adc44d8a2b113a 0x166c44b85b5050a)) (w 0xd406786e708f6 0x116622c815f0722 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,27448066066),(6,5679728347962235014382404159848468),(13,1144037462735388731),(14,224855228514332),(22,222656339492894),(32,1932076679291912211),(37,381137022613638798123566044444309902827545),(48,93696436745360302324047897),(51,1252030385236402197),(52,855784546662342809),(67,136902620905568),(84,136902620905624),(87,65969957269496894712626267894118244398),(92,544992735422611485),(93,105563922063512),(97,16980582641),(104,11437233557518980227103),(106,1053969318679650413),(110,128651249950797),(111,579426366837815582595862175853),(116,633893310309008307953239031960),(118,104466155389086),(129,12986944728738331598873),(132,34897276695313963652184837164111775802593210761240),(154,1121528811789648024),(165,52178243294709244616779851701978251301),(166,4612235505964801237012),(169,7010587002960048496790),(173,1531307442699993141),(175,579426366837815573799769153645),(176,1035932929870856359),(178,314474552304843220764550643753),(179,544968543817842713),(181,1080956278068961333),(184,89464975092337560468619289),(186,628948803854250328732078612633),(187,65289669010055928265121957),(188,70730720777161229886005357),(191,72846303896839356083912868),(193,8560118013150130151560),(194,8560194579841018044569),(195,9482766001495055171697),(199,1342104577746755623),(201,1724962226676924469),(202,136904701313193),(205,1139541563380555949),(207,4686035998005921243189),(210,905329640121639065),(212,77379554359468630784540825),(214,61150978456985183217012938381191389221),(215,1121519467350155433),(216,13577312605488242360365),(220,93095553116464863448858720),(224,623982233175199882809300222008),(227,594280739470880026842341556316),(231,59489443462254038597257619239506214959),(232,14093884496544566485039),(234,36574175502958530512158776),(238,1720444884831944751),(242,127558852419759),(243,127558852403371),(254,111225344864161332294164521),(263,77380144848943669944098985),(268,4746529556448019554434417387012146),(276,17047568507),(282,633902378470248627224138178743),(283,2576168111189302502785600448774182),(295,11437233557518980341782),(297,11437553315291882373142),(298,1080995317913739438),(299,136902620930228),(300,102766959673363199242534965),(322,1135035760232996921),(347,1153058409308037273),(353,15101321390),(360,72846082657525256110481568),(373,1720444884832075855),(384,22971952030670855738851356),(387,1067474620675244219),(390,112162871140533),(391,869297544702107805),(393,1153060608667295931),(394,77380440014875344044892313),(395,63143076344182236021661558562892398622),(398,633901773564549400996802396320),(400,9335174025711917113517),(403,1135012671898730676),(404,1663173),(410,34155733437290882011734075),(418,1720444883556589615),(423,38084041293694983679098910),(442,76773873942032803559751850),(448,69787045924535445265488724573532323905),(455,5192893617573557244447463067590837),(456,579426366837878634090156990573),(457,9445881522748665897143),(458,519990339150246222511161650777385368739868),(460,37783101322573159687004233),(461,1917051),(463,68010268698602297355673789),(464,63307059467367807491292179814366445592),(476,102762347536949624007352373),(483,140754603065569),(485,130307162087580),(492,9408879919618994905257),(498,13614134027244725272656),(499,1531274456277262407),(502,9445818456959310561487),(504,812119798858020294168645279769),(506,6653284013773808877105283510632472),(507,14094456518576549871798),(508,1148557009912389819),(511,13909899000342167633982),(514,72544109475045882166034568),(515,4868352776762445115386358779805832),(519,229256563482677),(527,130857655976094),(532,1139539913106489500),(534,12986944728738331992133),(536,128651384184879),(538,13826089157),(541,7084369478402897322081),(547,1157565307470733518),(550,314470926117869365361472430159),(551,1720444884831838287),(556,579426366837815547411490087021),(565,136904701305001),(572,479138343779741987957084058753565821599774),(573,16913350779),(576,14315105791298295660616),(579,579393721339162456438645964828),(584,77380587593332631518388400),(587,1008927826593300680),(588,1153061707843354811),(589,109961364119641),(590,5192891137763953291644848660013215),(596,421968579602586680979013588931513615056917),(597,72846488539946320928448670),(601,15503794345),(618,1693419985244192809),(627,130875075419350869669511228),(638,96718234826099057001693231),(649,14316384837784073674811),(655,70730646958636097284014202),(657,1144046262788374758),(670,1148547112696815799),(671,140202833862830),(676,2535603294399629575351016874278968),(677,633898146602645627223493517417),(683,314473646274705433077383561248),(688,12544821921194173464678),(698,1085496718383702182),(710,140204444491966),(715,9408911461311745433769),(721,1080990367828877417),(723,1148554810150625467),(725,8855446054064213532768),(744,856692290618896654112859291677),(745,15385147569006013251608),(751,13355938164705535279146),(752,594249001847615632919595925564),(754,60153611269419950440400420359408812071),(769,42540164200562305365154600222895628440),(772,9445818464107142906029),(773,139104127639708),(776,633901773564549390001686151337),(777,138554573168874),(778,130857655681133),(780,1067481769648562348),(781,1135039063399170213),(788,886399224120123071630772985897),(793,13208350699117684908079),(796,945894393560908530392350081103),(799,38085258972482823352860702),(803,309517352387328293206286024742),(816,36573843403010711197589529),(817,36876406944348636856074281),(819,136901345747092),(824,792315781392589500881251532832),(830,1153058409979224233),(831,72846599242925462586622112),(834,9408924973210071949495),(836,140754603090127),(843,864790095777169465),(844,864791196094103609),(852,38387564200831634094071849),(855,9371999958216127406176),(857,38884604603606500735669849613429841944),(866,127558852616375),(870,136904701304985),(872,1153058407294771353),(881,1860045476553252917),(888,14020088505352482988091),(890,4612231013362907750460),(893,58657296795695623010841822983642103860),(894,1139547607875961019),(909,5050891980360624239352950378913842),(929,5192923328739000018483755089346740),(940,1117019713328840793),(944,3800475159739217780754),(945,26105888786),(946,26374324242),(947,216059135492124),(948,26642759698),(949,27179630610),(950,220457182003228),(951,224855362748446),(952,1769956439361036347),(953,5172631015614812623011286454010024),(954,3481897),(955,3514709),(956,3547457),(957,3383611),(960,3252489),(961,213310356422684),(962,2878034374362090684444),(963,217708402933788),(964,220457316237342),(965,222656205258780),(966,1819512530419867714),(967,213860246470686),(968,140203773485214),(969,217708537167902),(970,202868083408946),(971,227057339220018),(972,72844901930781155104465056),(973,231455385731122),(975,3219733),(976,3252501),(978,3186967),(980,14093884496544566591535),(982,2547993),(984,3449113),(985,3514649),(986,9187532514728172560493),(987,3186971),(988,3219739),(991,1697926886896574523),(995,72846340934452039373889689),(996,3186983),(998,210015244574799),(1000,11437274092115052650534),(1002,3449129),(1003,1711436584052072507),(1004,111527244034444843116970020),(1005,3186987),(1006,3219755),(1009,235303676428338),(1012,309521885453314471244692078628),(1013,3449141),(1014,75264265910247045510684725),(1015,3547445),(1016,2231330007005962436526535677984806),(1018,3449143),(1020,1878129702910509106),(1021,1139547608412659838),(1022,3416379),(1024,13208377722364784074790),(1025,3219773),(1026,209465086058552),(1027,945879890288338208386951086135),(1028,1085498367583641769),(1030,9445854489053589078169),(1034,36573252940546272940818452),(1035,3383643),(1037,33852911673072115048292418),(1038,3252549),(1041,3252551),(1044,3449161),(1045,3481929),(1046,3187019),(1047,3219787),(1048,10441334571815429300290),(1050,136904298733721),(1052,33852911673072115048087580),(1054,633900564638689238027324522648),(1055,3449173),(1057,229256362475570),(1059,1765463286167887918),(1060,3416411),(1061,3219821),(1063,3514715),(1065,1139516821147672730),(1070,3514721),(1071,37782732185002760940683305),(1073,96722921015237595484061756),(1074,302077016844076556262427672617),(1075,34156139382774984788598825),(1077,77380661164111953778901152),(1078,77380661308229890700869791),(1079,3383659),(1080,3416427),(1081,38387453542908282603651134),(1082,1121523314298626201),(1083,1139511872942481556),(1084,37783433413503882531143736),(1085,136901613240344),(1086,33854018603831621241389086),(1091,140203773485279),(1092,77379554490089513524912281),(1093,4685914399167117451317),(1094,36574175502955781330231337),(1095,633898146676441619514552549552),(1096,9150269673678358126647),(1097,15033409629),(1098,1693476617408675961),(1099,131957099831405),(1100,864791195288797241),(1103,4464548966684787482649),(1104,136350717059177),(1108,139654889685115),(1109,1720444882952609847),(1111,37783433413506081285963832),(1112,115459500160690985425125470),(1117,3137905),(1118,109412288189644064143761482),(1161,623997042848558580791598555289),(1162,7018015808646214903637680278642706),(1164,37782510824073876493230105),(1174,1148554808674230425),(1192,1144037464076968008),(1197,127558852403364),(1198,8818539032578192031804),(1205,9298167925029462835233),(1217,572025879535648865),(1220,75263897313181178877247641),(1221,633897842784581568847011946656),(1226,9372062987717371166783),(1227,1531290400269762580),(1228,112161730027669),(1229,136355549855849),(1230,7084396501100978446393),(1231,819747499278868537),(1232,864791195288543289),(1233,1693419987928932440),(1234,123708951306390),(1235,1693419987928932408),(1236,127558852591785),(1237,36876702078740270762360882),(1238,4612100382032457539620),(1239,37783433413506082359967800),(1240,215509513912350),(1241,351317057905868818),(1242,31132717844420014532444178),(1243,14020088513050138124341),(1244,1720444884026351671),(1245,869299194237984922),(1246,7748194942241286522289731227992094),(1247,2761035),(1248,3383607),(1249,3088695),(1250,36573843245363831035543590),(1251,3578920581019199635481),(1252,342309858516893714),(1253,2804202365919269396498),(1254,103366643761215),(1255,1765463285496799278),(1256,1071985916615409820),(1257,139101912670395),(1258,1139541013624758459),(1259,36875853352851052031303718),(1260,3246919721736932106248),(1261,93695551328666912121307177),(1262,140203705983135),(1263,126037305911864476796944472),(1264,3481959),(1265,2941239),(1266,68010268698597898839400601),(1267,3894683212003595434544245743911000),(1268,1148557009375445199),(1269,140201558532283),(1270,314474553079782138634903617581),(1271,871582331471126739798226337816),(1272,1148554810352320734),(1273,77380661164111953510400169),(1274,4868347825001402462579232026386534),(1275,132507192058014),(1276,1148554809949561022),(1277,130857655943355),(1278,1148554809949561019),(1279,9445881520549239988407),(1280,2711877),(1281,304924905640814036543842273782361848807477),(1282,8301940162809554182297),(1283,112163139592373),(1284,7464421968192137669240746486276137),(1285,3383655),(1286,1148554808674230455),(1287,1153060608667033781),(1289,9408852901870729437344),(1290,179775386009630),(1291,127007083274406),(1292,115154353768900028120244272),(1293,1121528813937238197),(1294,314473646274547786197221392422),(1295,1153058408301600951),(1296,108203546796935026034991177),(1297,208915598680124),(1298,36574175493945281862893616),(1299,299614738804488120801866293303),(1300,36574064795469741308969030),(1301,3383679),(1302,38387859380285103871107127),(1303,38387896323316145659035704),(1304,1121523865061073065),(1305,3416405),(1306,27808540748340211424313364),(1307,13577600837514064363600),(1308,1139547609419489464),(1309,210564597612600),(1310,139101912703165),(1311,101167217803416),(1312,4612231015560856928280),(1313,623996741687014832859635843196),(1314,544986138352746516),(1315,37178933461565441149673508),(1316,77380144655277889710006432),(1317,9445818456959444656288),(1318,869299193969549462),(1319,210015244525630),(1320,302090618883058881350657785897),(1321,1148524020402397338),(1322,140754200363209),(1323,9408924972110560370847),(1324,3416445),(1325,3121529),(1326,1121520015763841193),(1327,1153061708514517182),(1328,136905372475561),(1329,1139547610426122409),(1330,4612194984016065863753),(1331,169882734575666),(1332,1121500773102297238),(1333,1139547608412856473),(1334,207266129920050),(1335,1139515171880214682),(1336,77380144655278988214927513),(1337,13208440772759567261734),(1338,1720444884831821886),(1339,1121515067961417897),(1340,2454451367926048846945140697661481),(1341,3449209),(1342,1144019870682701883),(1343,13208440772759499882534),(1344,140754200436937),(1346,1153060609002537121),(1347,3416373),(1348,1153058408301600949),(1349,229255355883570),(1350,11806641322452274577456),(1351,1153058408301519029),(1352,14093884496544164077630),(1353,1153058409979633880),(1354,113262516822174),(1355,1589840493960241207),(1356,1148548761762881719),(1357,130857454854345),(1358,140203236532417),(1359,140754603008207),(1360,1148521271623344282),(1361,8855509139650751422569),(1362,869297544769233046),(1363,3121493),(1364,1148524020133961878),(1365,139104396091548),(1366,1153061707239268559),(1367,945858734049574475071367364702),(1368,628949711471096375071395545272),(1369,77077913394049359975940289),(1370,140203907621071),(1371,1121523865061089461),(1372,106389936747113295601279008),(1373,869297544769216676),(1374,77380587570810234462486708),(1375,77380144655277889508679840),(1376,77380144655278989020307616),(1377,23576414949485369715179550),(1378,871586563301899314140057141272),(1379,14093884496543291547703),(1380,8781695141206379913374),(1381,1148554810352296158),(1382,3137917),(1383,4686036005156035461182),(1384,16809309593872764693690969638428656825075035799577),(1385,1153058409375244441),(1386,1153058408301502617),(1387,767594764003532456677125578802),(1388,544992735422611476),(1389,127005942538390),(1390,131405465313438),(1391,1085495069048955078),(1392,72241877984116177035141256),(1393,1013428677307342998),(1394,38387896323311197252943934),(1395,101167352062105),(1396,8560194573243478384791),(1397,70125298424968709049401480),(1398,1693419986250899511),(1399,9187564045975026213039),(1400,1720444883153985591),(1401,76473450290568017609162921),(1402,1148550411634417830),(1403,140202833617086),(1404,1139516820946329748),(1405,77380144799411770624581785),(1406,1139547610761928891),(1407,594269556538388465365521072288),(1408,66527433433161),(1410,693273021061307823869334331412),(1411,131954818482281),(1412,1810629),(1413,16711884896),(1414,113261980008599),(1415,132506722296015),(1416,139103993340097),(1417,869299193969451174),(1418,9187532517474267275373),(1419,70126220762173494508462216),(1420,14093884489946221781051),(1421,481926394767704082),(1422,481926395774468123),(1423,14093884491596093153335),(1424,12986944728738331893791),(1425,11363464597822077575193),(1426,14020088513049064382517),(1427,207264116572180),(1428,209463139827732),(1429,1531277205794365465),(1430,1693419986250801177),(1431,1040435979809530006),(1432,11363739320698083385380),(1433,128106460676233),(1434,11806208973589176557600),(1435,5192891128091365998975964708921504),(1436,11437274093764252966934),(1437,13024536324312258289752),(1438,3763433053903607095314),(1439,8560302678878539292868),(1440,101167217803325),(1441,9408911463510298902678),(1442,11437274092114985525270),(1443,9372004440922819870878),(1444,111225344855152483302449200),(1445,111225344864161882050404425),(1446,1121499673590669476),(1447,11437274092115052650518),(1448,13208440772759567261766),(1449,9445881510651688919214),(1450,1148557009375559868),(1451,9187532492185499836525),(1452,130857387475127),(1453,1153058409375244457),(1454,139104059367485),(1455,999912930219860118),(1456,140754602934383),(1457,1720480069539807326),(1458,1720444884228071518),(1459,111225344864161882050142249),(1460,13872496527367905673257),(1461,2292167330180577269163892404461593),(1462,38387859366772102945759273),(1463,1153058407294869673),(1464,77380661380308926557708457),(1465,206716306726937),(1466,1013416031312617608),(1467,544992735690924057),(1468,633901773527696444696206721204),(1469,1121499673456353428),(1470,210562651455556),(1471,3449191),(1472,4685954937063872184382),(1473,3137847),(1474,12987016787982040137801),(1475,108202919607636519910039593),(1476,633901773527696446895229976756),(1477,12986944728738600329241),(1478,136904768561336),(1479,4464621025928227291209),(1480,206716307046497),(1481,140754199945369),(1482,1878069771607146520),(1483,1558330691409395804),(1484,9408920470160737034395),(1485,13208377722364784074822),(1486,75263897277147433921618056),(1487,5152356036371811867961871417548983),(1488,14020390289414376366172),(1489,309521885637935054162676383776),(1490,4686036005156035477596),(1491,4686036005155095937084),(1492,123156108107928),(1493,14093884496544566927454),(1494,140204444229785),(1495,1711436585461702748),(1496,1148557008100139191),(1497,14130642861308592717856),(1498,9445818463005818880111),(1499,209465086115928),(1500,1720444884026400827),(1501,186927178063925),(1502,544992735691210820),(1503,3481969),(1504,4612172442925231693850),(1505,13872496536163998695449),(1506,130857454854313),(1507,628949710917721023873827979302),(1508,38387896323316145659297880),(1509,4686017990757257584728),(1510,1148557009375518942),(1511,520002968621345585395026196775939697213495),(1512,1720444884026744894),(1513,38387453524891683191767091),(1514,1121528812863496373),(1515,93701122830846773298651174),(1516,4612194984015327592516),(1517,1711437685778645084),(1518,1148557009912447198),(1519,13245041498890372005926),(1520,70730166897384331984429109),(1521,1148554810352271576),(1522,1153061706165346478),(1523,1153061706165313710),(1524,5050896939074835277101228904095893),(1525,309521886228221842476975431721),(1526,1153061708313141441),(1527,1148548762366894263),(1528,139103322218668),(1529,102266795630643),(1530,72846340961476385917362334),(1531,9445881514499979534494),(1532,208915598770268),(1533,4464580473187998277668),(1534,1153061708514156719),(1535,589329584920778843425670160542),(1536,126941823295046977894154269),(1537,131957302050973),(1538,127006345191574),(1539,309519166034519324153791078441),(1540,115459500160690985425125486),(1541,11585127268431583174682),(1542,1693485414709403736),(1543,72544183289037726044979325),(1544,3121521),(1545,309521886228302930912586727472),(1546,8892402623947866644649),(1547,1008910231185637528),(1548,77380661434361469478904000),(1549,129205368488123),(1550,1720444883825385566),(1551,572011035054530615),(1552,1711436586065690721),(1553,208915598770273),(1554,38387564223372725263777840),(1555,104466222637223),(1556,1139547610761666747),(1557,1058450378654703791),(1558,61150775632890960347224978942094360623),(1559,4686036004055584063548),(1560,115461714013202804663902302),(1561,77379997207428838781845688),(1563,14093884496543492849695),(1564,14093884496543492792351),(1565,11437481256048577101871),(1566,14020088513049399828509),(1567,140754602959038),(1568,114857251076368387841957948),(1569,1139539911093215405),(1570,132507057873052),(1571,132507192090782),(1572,77380144799411771899748512),(1573,9445602264933326889115),(1574,633893309792395881202069209262),(1575,140754603065503),(1576,209465085984824),(1577,8560329705424172949700),(1578,9445818463007429746864),(1579,9445818460807802511536),(1580,77378373745326615895974041),(1581,1139543212648046780),(1582,129208120107174),(1583,5192925804921273150664215358734510),(1584,633901773527655913400682586284),(1585,72544183289037725239320636),(1586,520014602124716410713876761506771750051868),(1587,130857387475119),(1588,9187536997986432622744),(1589,1720444885033402430),(1590,1148554810351870127),(1591,16040452260),(1592,34804059653885595504873496970847101133102774558745),(1593,819747501359702073),(1594,34155733437280435375947804),(1595,58488323967010291819247385429252735001),(1596,130857655845051),(1597,96718677547955176495046704),(1598,8560293671679284551816),(1599,17114587310),(1600,11437260581316170539046),(1601,14094177265709348806750),(1602,105565599555647),(1603,1148557009912447166),(1604,309521885453314471244692078612),(1605,32039412254177979615526942),(1606,139104395993275),(1607,23576414872910430543740949),(1608,22971951954095916701679640),(1609,38387896219722906318856245),(1610,7342534368047629709015020678135826),(1611,153387106943006),(1612,342313158729809938),(1613,1139547610694557877),(1614,1153061707440439470),(1615,1878070870179012661),(1616,34155954726159423440871465),(1617,1153061708111814839),(1618,4612235505964801237017),(1619,342309859523657755),(1620,1139547610023387289),(1621,1153058409979633848),(1622,38386272807148185243189276),(1623,1148557008972816567),(1624,1387139475112755219),(1625,11437553315291949621270),(1626,96718751551107552183230505),(1627,130857723322535),(1628,106390158035981836895903769),(1629,945892580172179104599559045151),(1630,14093884496543895527471),(1631,314473646385412920766806851657),(1632,1039901975233796373357689004082),(1633,314466089898014509988858830907),(1634,13909281932424078098512),(1635,14093884496544566616111),(1636,108203546810446375008264233),(1637,96718234970215894344867865),(1638,49187399129987718734583328971937882120),(1639,11363487112521276825641),(1640,4464526445385699532825),(1641,104465954168985),(1642,29017208394613598349262876),(1643,96718234826099057001693225),(1644,123158725328985),(1645,4612231007312573562933),(1646,12986944728738331992137),(1647,38387896323314496458965048),(1648,4612231002364569690137),(1649,229255355588658),(1650,109962438058089),(1651,77380624522849024589308001),(1652,4575283480918569091100),(1653,106389641527148872808865817),(1654,11363739317399145783337),(1655,1040455222470893721),(1656,216060545179692),(1657,8855473106448706035808),(1658,7626782768198184129123693655302200),(1659,14093884491596361588791),(1660,3858478138927955857347893374116950242100477973),(1661,9445872508402115453085),(1662,152287595315230),(1663,1121520016770474167),(1664,4746653350452058813468645431935036),(1665,812120101089506725772176728089),(1666,732891938021731965830582026265),(1667,1121523314298626200),(1668,342297763620626460),(1669,11363487114170745634845),(1670,1715938534546440266),(1671,139101174407337),(1672,1153058409308299417),(1673,140754200043544),(1674,131957099847791),(1675,12483289211),(1676,140754200355017),(1677,111228554611142606174617697),(1678,206716306989112),(1679,945892580172179104599559045199),(1681,51509836377268881955445993092006739986),(1682,2454411745985593241608544183369756),(1683,4464526445385699729427),(1684,1878068119453851698),(1685,140754199961753),(1686,1144019870952112191),(1687,113262651236535),(1688,9372026982012914884704),(1689,5172571589052207298139602504040606),(1690,132507124949193),(1691,6641512467009475346465),(1693,77379554359468630448930969),(1694,628949711471096375070791491753),(1695,1531274456746860563),(1696,10994759421918443831339),(1697,4132561623149539852316),(1698,77380144848956864553558189),(1699,475425195744571307511635476568),(1700,29017097570010325697396760),(1701,1148554810351870121),(1702,4686035980413735182361),(1703,37782510824075525962006553),(1704,1008921229322182856),(1705,7261870194180952373618037546737705),(1706,1693419986854805529),(1707,1139534415615500477),(1708,13245271212161739063344),(1709,7261870195087868099257893942386729),(1710,126941897095547263807578165),(1711,130857454583910),(1712,106390158035979637336055839),(1713,104465954169007),(1714,9187532518026707443821),(1715,812122821504678280811610710041),(1716,1558298803692855325),(1717,131407411994782),(1718,28714792440736857998065692),(1719,111225344864161332294426697),(1720,6490995062655264653233702880919577),(1721,106389641527148872808988749),(1722,1040440928283123895),(1723,92367097372725),(1724,1720444882952659003),(1725,118788325313792732328960025),(1726,2892123),(1727,1121500773102297254),(1728,1252017190694215701),(1729,136905171460297),(1730,554662426678488026637833257096),(1731,126452360945775),(1732,131956831412335),(1733,164382088986652),(1734,111225344864159682557222981),(1735,111225787599531549472956457),(1736,2892097),(1737,29319255323512129057988617),(1738,15827743316089871400992),(1739,15828031548115424870480),(1740,77379554481075717200683161),(1741,14020088513050473570349),(1742,37783101119885884667658285),(1743,1711436584387567645),(1744,9187532490536232394861),(1745,1148521271623344298),(1746,11363640238757300838436),(1747,127006345191577),(1748,111225640025578958186094633),(1749,96716463898131735142195225),(1750,186923486715929),(1751,36875853339340253149192230),(1752,139101912670389),(1753,77077913394040013053239472),(1754,2292152473388247490218667104722969),(1755,209465153175602),(1756,136902688047273),(1757,3579091739246523228185),(1758,96718234826097957422948393),(1759,93697912804647270592471090),(1760,1153058408301404313),(1761,140754199847065),(1762,1121520016770474165),(1763,136904298733749),(1764,616566683673625946879272861848),(1765,14020097521897586565173),(1766,132506923622601),(1767,93696436785893249061896230),(1768,37783433413497285192982581),(1769,1062978720179380399),(1770,945879886451073128450752921647),(1771,1139534415548391612),(1772,14093884496544566878287),(1773,62642161486027617442526184440708210751),(1774,1139547610426384585),(1775,11806208975238511067165),(1776,1720444883153936415),(1777,1080995314088116392),(1778,72845197051658138817970329),(1779,869299194237984938),(1780,1139516821349032106),(1781,4612082367633948057625),(1782,15532721510599297957913),(1783,1711436586065731661),(1784,1153060608600187061),(1785,856739740957185907423682199573),(1786,945879886451073128450752921631),(1787,990456608013120811179582914581),(1788,1121528811856863385),(1789,208915598417973),(1790,4612122903328927924249),(1791,140754603008187),(1792,8892344059559786389657),(1793,1720444884228071486),(1794,13909137799641668452384),(1795,76473450484245342916714665),(1796,22972025781609006702493714),(1797,1720444884831707167),(1798,596759038729724008855957414057),(1799,9372022455321329320094),(1800,206716306792504),(1801,945879886451073164184880848927),(1802,37783433413503882262650909),(1803,631422266524052353074612150425),(1804,1058448729051619482),(1805,631425591512823191469131563198),(1806,945873237359065269981128433692),(1807,792374714829109685930913316909),(1808,96717644530285398955630619),(1809,111225344864155832655814697),(1810,1121528813870391512),(1811,186925366050836),(1812,1144051210724892853),(1813,208915598639164),(1814,25502392380),(1815,4686017990757257584713),(1816,1139513522209980564),(1818,93696437056135065898508341),(1819,15386372553602618638391),(1820,3121473),(1821,1044962119492493478),(1822,106115422937241),(1823,1720444884831445023),(1824,38387859321727860334854199),(1825,1148550411634352315),(1826,1153060607861686428),(1827,38884320474067335069875421779902267465),(1828,1720444883825385534),(1829,140200014823583),(1830,1711436586065240093),(1831,1711436586065338397),(1832,1139541563380416668),(1833,10470252695),(1834,1148557009375576254),(1835,140754603040999),(1836,140202833617079),(1837,1121528812863496361),(1838,104465954168991),(1840,1153058409308496073),(1841,1153058409375604937),(1842,1040437629345521833),(1843,1148557009039925429),(1844,139104932552885),(1845,77077913394053208803500225),(1846,1080969476370210990),(1847,4501550546721224458290),(1848,34155032438498081972142108),(1849,12986944728738331893789),(1850,72846082585455016682127541),(1851,4132561623149070090268),(1852,72846082657525255842046112),(1853,815235652106133543),(1854,1148554809680863401),(1855,1153061708312879279),(1856,1153061707843117231),(1857,1148557008704118959),(1858,1153061707239137439),(1859,1153061706165395630),(1860,140204712976577),(1861,132506654941367),(1862,132506654728361),(1863,1153060608600146101),(1864,36876702078740269755727922),(1865,127005875413145),(1866,132506655137993),(1867,596759038729728527849284485295),(1868,927847638392807577),(1870,15906611389),(1871,101167217844285),(1872,1121523315305259177),(1873,101167217827992),(1874,1067465274222354596),(1875,129758144315579),(1876,7261731582377901772452075353735226),(1877,1139515171880214698),(1878,72846082657517008967696537),(1879,77380144857966264442167465),(1880,13208377722364716572713),(1881,2877935295170020171806),(1882,39880734410662000788363148369993359385),(1883,14462751801482010001480),(1884,11806407135271785529389),(1885,1139543211641413813),(1886,13909408043109249122328),(1887,1693419987928809545),(1888,846776246755098776),(1889,1711436585125814331),(1890,127558852591727),(1891,14093884498193162944559),(1892,1040437629546848425),(1893,14093884498193833975855),(1894,130857655181387),(1895,940939010721994268072789917788),(1896,111225787599531549473120301),(1897,93696215424967663082061846),(1898,1531292598688915529),(1899,96718234970215894479085593),(1900,113945870734172119932272669),(1901,1153060609002922204),(1902,1044936280432255112),(1903,4686036004055785414711),(1904,12986998773583127879712),(1905,11806407135271382786080),(1906,1531292597682012185),(1907,1711437685778645089),(1908,4686036005154961473596),(1909,72846303896839356889243814),(1910,1148557007965921461),(1912,104465954169001),(1913,130857723322555),(1914,1139540462862295221),(1915,89464347849000257130405926),(1916,14093884496543895789647),(1917,96718677764131257345040425),(1918,1387141674270367769),(1919,4686036011203349454904),(1920,100617462005913),(1921,1148520721666203814),(1923,12987079853770187407440),(1924,633898146602654647068004982942),(1926,11437553315291949621286),(1927,1720480069539807342),(1928,1153060607593291963),(1929,115461049853821967274057790),(1930,1148547113099509926),(1931,12987408609945915736156),(1932,1835101),(1933,140201558532279),(1935,1080994766009639021),(1936,1044953874296258696),(1937,8855513644349823500479),(1940,140754603040975),(1942,855786745819775126),(1943,1121499123834806441),(1944,131956429430987),(1947,7084410014100092207255),(1949,4612235516962132426802),(1950,102266796671027),(1951,1022576859977044981695816368158),(1952,4686035996358868475963),(1953,1004412131129745566),(1954,38387896273768302816772146),(1955,1860056472474886203),(1956,8560329682882372378760),(1957,869299193969500329),(1960,123159329726664),(1961,101716705083529),(1962,127007418802334),(1963,77380661380287484470354080),(1964,140201558548671),(1965,77380144848943669944123561),(1967,1878068121735553074),(1968,77077323035183657678020761),(1969,96718677764131257546375213),(1970,229254751543351),(1971,72846562344937564031951017),(1973,9445881516151394648251),(1974,16040845503),(1975,208915733127276),(1978,13691871431),(1979,108202661326181395658629161),(1980,1153060608599826555),(1981,1523835),(1982,129205234262170),(1983,7748509418306077183937996963962974),(1984,17047715963),(1985,810731503931039785),(1986,812120101642985617424204242952),(1987,1148539963388158127),(1988,309521886228302930912586989648),(1989,41875712499088505114230340013595000920),(1990,140203236516023),(1991,106115020071065),(1992,37782916652443498103365680),(1993,136905372737737),(1995,77380661308242535017529496),(1996,633897843965326329546490314912),(1997,8486511180289757937703),(1998,11585118262331840045098),(1999,206716307120201),(2000,140754602672223),(2001,140200014897302),(2002,9445602263834016809135),(2003,140203907621054),(2004,104465886945433),(2006,36876702119277616217653298),(2007,302093943761104214908331319349),(2008,13872496541113814360117),(2009,1085494517682479270),(2010,32946032777861764011687964),(2011,126455112474729),(2012,7748194942241286634894014892326942),(2013,869297544769233062),(2014,1148544912465576102),(2015,77378779596215884910428319),(2016,1121499673590669460),(2017,1153061707843092655),(2018,9445881516147971907742),(2019,36574175444388093037453337),(2020,864791194214801465),(2021,140204712927422),(2022,136905372541121),(2023,77380440014875341092094105),(2024,130857655943335),(2026,190223900819482),(2028,1121499673456255129),(2029,995399983871516829),(2032,9445881516150522126519),(2033,631425591512845717163984273591),(2034,140203773452446),(2035,1148519072331587750),(2036,1080961229026295973),(2037,229256563884129),(2038,855784546662473897),(2040,70125667467947571359842456),(2041,1080947481573720153),(2044,140203236253879),(2045,1008908583193346175),(2046,1040435979809628329),(2047,9408924972110560370878),(2049,9445818463005819003055),(2050,70126220802706441380372646),(2051,1085494516742807721),(2052,869298094726373530),(2054,106115154362527),(2055,1085494517078212766),(2056,113262516986039),(2057,1040440928148873399),(2058,96718677547956825762471968),(2059,109961364316249),(2060,8560262142083645120710),(2061,1468216364308684869),(2062,3800358080992715718674),(2063,1148557009174143183),(2066,869299193969426585),(2067,1153061707440382105),(2068,140203236507831),(2069,17114652855),(2071,1148557009375518945),(2072,1693419987324641335),(2073,1148547113099706558),(2074,15238762572215923261499),(2076,918840439003775129),(2077,139104395993269),(2079,9445602261084432310432),(2080,13208350699117684842537),(2081,7140101456227233525095251621126152),(2082,13872496535614242856985),(2083,72846082666532455566549145),(2085,102815747006615),(2086,32946217245302501107204124),(2087,51509674117993261889267651377434443794),(2088,127007083389097),(2089,139653681225851),(2090,15705358435),(2091,136901815607465),(2092,115461787773155295802400830),(2093,128658296529007),(2095,869298094457921700),(2096,36574175502957980689031209),(2097,4464621031426389106729),(2098,623996742056138889707432247420),(2100,14093884486097931083823),(2102,112162334089372),(2103,1144037463138140328),(2105,72846562344933714600403120),(2107,129758144225455),(2108,70730646814520908402647144),(2109,9445881505703886545070),(2110,927844338716934302),(2111,138554573144173),(2113,12483723315),(2114,105564391481393),(2115,105565196886077),(2116,1135019818925662394),(2117,15033376857),(2118,14020606488581078204476),(2120,9335137999663073337517),(2121,1531274456746860573),(2122,846776247090618516),(2123,1121528812863496375),(2124,100067638714425),(2125,932350688801276086),(2126,594281949503941177944468070452),(2127,94905178138070439944429594),(2130,100065759666233),(2133,1139547609419489463),(2134,76166828186270557582884920),(2135,1071985367463542883),(2136,96720264238191180576677943),(2137,1144028117624897718),(2138,869298094457921684),(2139,1711473424000327772),(2141,140754602959023),(2142,824258248953856148),(2143,121508182917277),(2145,15828207197297186685020),(2148,113262516879511),(2149,1008898683628625960),(2150,1121502422705283220),(2152,1080992568865448047),(2153,105565600006207),(2154,9408924974858399916207),(2155,102263104725047),(2156,102266796236863),(2157,136354475475033),(2160,1153060608600187067),(2161,129758144315565),(2162,1071986469458526366),(2164,864793395117137981),(2165,1144046262788341919),(2166,4612235516962065334346),(2167,945858734049547451274579886174),(2169,100064081485887),(2170,8264970106869923430552),(2171,76775645045663053291045066),(2172,55010737027982589581557819),(2174,15704998011),(2175,111228259710937055728861288),(2176,93998483759847569669636138),(2177,633893007081312119729128022171),(2178,1589876234061324380),(2180,103366375415977),(2181,767580859659038056000489144342),(2182,8486367067297953923135),(2183,72544183090872744565268586),(2185,115459500160689885913399348),(2190,8486502191784751857814),(2191,4686036005154961498171),(2192,14020669512587582079036),(2193,14131286934329758564444),(2194,8486367065097252626491),(2196,70730646787499310638424168),(2197,1040435979876753583),(2198,1144046259231162536),(2201,105565331120191),(2202,72238003744474497387577400),(2203,129205368479898),(2204,1022609203096538627972327751774),(2205,12215287859),(2207,102815948390564),(2208,1040444776170946718),(2209,127008559980710),(2210,38387859380285103871344696),(2211,115461271264321231934931038),(2212,13872816333525359730792),(2214,1148554810351902895),(2215,108205576227017358930927714),(2216,1144028117692047546),(2219,13422764121),(2220,123158725075033),(2221,1693476618616381544),(2222,14094177263506634522718),(2223,12987079847173117673545),(2224,13909709822769539006558),(2225,8634112156673470488634),(2228,72844901930781155238682784),(2229,13423018073),(2230,77380144655277889911382176),(2232,139654084771951),(2234,104466155413658),(2235,37783433413503882531373116),(2237,1724984222882439260),(2241,8892344075503913148569),(2242,1062978717293699247),(2244,1148554809949610209),(2247,756688308402659385),(2248,927847638459932822),(2249,74960485199097861758058647),(2250,9445818456959444811977),(2251,9445872506202152771771),(2252,8892344075503443386521),(2253,1531277205525930013),(2254,7416487440072240963742),(2255,1139540462862434485),(2256,113262651236539),(2257,77379554359467530467483801),(2258,72846082535912671397879968),(2259,900825486711267392),(2260,72846082585455016682102953),(2262,96718529974004236287385648),(2264,846777347407585433),(2265,103366643802266),(2266,114857250887196314448920600),(2267,572025879401267220),(2268,129205166981284),(2269,10201538649),(2270,206718387560552),(2271,8486367063999016386617),(2272,9445872506752915439803),(2273,10625756950164750401559),(2274,1711491016589525117),(2276,11437846116895210397755),(2277,1711473424000327788),(2278,1153061708312797359),(2279,14020390286112150470748),(2280,8377521568252343102305206356336663),(2281,1878068121399943223),(2282,1148550411030372527),(2283,38387896201692564219666454),(2285,7969853728537095381128),(2286,76171108344352201986490524),(2288,1080995317913796767),(2289,98960409075771),(2290,105565196853305),(2291,98964167204921),(2293,6641512480203614920756),(2299,218259971137554),(2301,139653682085999),(2302,12482699315),(2304,14094177265705657655399),(2305,1153058408905482393),(2306,1121528813870030973),(2308,1121520015763841205),(2309,9335174021312796876981),(2310,1148554808674230453),(2311,139654083764327),(2312,1135039063399309484),(2314,819738698890780713),(2315,1067456478129332397),(2316,4501446957332053917746),(2317,1144046258022211637),(2318,9371954901326583201944),(2320,126457260343401),(2323,1121515067961319577),(2324,136904768299161),(2325,10403119253),(2326,4686035998556079710261),(2327,1121528811856789657),(2330,1153058409375260853),(2333,1148554809747972280),(2334,1080990367829262441),(2336,136904768422041),(2337,1121523864054440105),(2338,10201342041),(2339,136904768397465),(2340,1148557009375445175),(2341,14462756321575989264414),(2343,631421964144874860446074871944),(2344,1139516820879220884),(2347,50779053851881583403262005),(2348,1153061708514181295),(2349,1148554810351927471),(2350,1148554810351952047),(2351,1535796200598241372),(2352,11364059124100449607730),(2353,9445854480807251943593),(2354,9445602263833815408800),(2355,37783433354953788840402997),(2356,129205166530623),(2357,14094370921039390523486),(2358,136902687924377),(2359,111225344864161882050142255),(2362,1153061707239088287),(2363,500914421684384457403976454189630320001052),(2364,96718234826095758131191840),(2365,9445854494552690458713),(2367,76171182126845788119433276),(2368,1148554810351853737),(2372,38387342839920343980310560),(2375,1121515067961434281),(2376,616566683599771416039597187240),(2377,213308208906277),(2378,628948803854290864427461148841),(2379,15533023303458694168679),(2380,2804229396314603225116),(2381,943381040582274290378783801438),(2384,767592345856569750032133455968),(2385,1711473424000327777),(2386,1387138925356941337),(2387,138554573168797),(2388,1153061707239137467),(2390,4868357730334662487447935545491511),(2393,314473646274547786197221416998),(2394,141303956119676),(2395,111225344864161881983033385),(2396,109412288176133265261649962),(2397,72846082535912671599263897),(2398,1387192252140806197),(2399,1148554809278111897),(2400,10200981525),(2403,127558852665510),(2404,1044962120969011358),(2405,76775645036654204835971270),(2406,1139547609687924923),(2407,9372026984762365821119),(2408,1044962120968954014),(2409,103366643785882),(2410,127007486206135),(2411,1121523314298724505),(2412,1085498367852109997),(2413,11364059140601177899068),(2414,1044962122109862046),(2415,103366643720346),(2416,846779545357058197),(2419,4868256207162478294758052183974048),(2420,1153061707843068079),(2421,1139547610493493464),(2424,37783433282878050377572372),(2429,1148554810352263352),(2430,83569393803297),(2431,96717644530288698296041501),(2432,100063678767145),(2433,100066833408057),(2434,136352864542825),(2435,13909926024145867178022),(2436,72544183288998688281264166),(2437,279803768207655981692475416604),(2438,126451421405291),(2439,109959283810407),(2440,89466598545432033873960998),(2441,9445881512851785916591),(2443,1693437030895910965),(2445,1693479915003781176),(2447,1697915889967915061),(2448,1697980217707413629),(2449,126457259958377),(2450,2292152470063406320357208804802588),(2451,136901614280728),(2452,500914421684391887160533336078880988184604),(2453,8855473106448303333472),(2454,105561236906039),(2455,105565331071033),(2456,1693459025222377560),(2457,1008908579233275962),(2458,136355549610089),(2459,136355549347945),(2460,7379562404181669642273),(2461,279808000517944802415974006812),(2462,111225344864161332294328365),(2463,105564391546937),(2464,1878101112252219490),(2465,1144028117692047542),(2467,1153061708514123951),(2468,7084306412612870471737),(2469,1153061707239088311),(2470,1783494179231195164),(2471,1148541613863608494),(2472,1724945184246472759),(2474,77682892826165798889537686),(2476,130857655976106),(2477,1139547610761928885),(2478,7084396503850630348968),(2479,2804202370317785858069),(2480,9445809449759787311264),(2481,77380587521268441148924064),(2482,96717644530287048156061721),(2483,2064477),(2484,7707630123939939649361664450920475),(2485,9445881507354093748432),(2486,1121528812863398057),(2487,8302034751047790534816),(2489,136905372795105),(2492,886440030384639507981885308966),(2494,186933888876564),(2495,76775607953990680858509482),(2496,136905372786913),(2497,12175328522440708546626),(2498,1153060609002528949),(2499,856754248177764807707631722515),(2501,633893310382795284248077254808),(2502,25502916733),(2503,1121523313560445109),(2504,1531274456746663961),(2505,129758144356522),(2506,1693419986854879287),(2509,1040453574210429078),(2510,1040455223880523926),(2512,72846082639502610794053768),(2513,9408960980014240940182),(2514,8892344063958369771673),(2515,4612235524109360398392),(2516,3925101312243646365344432609309211210545373209),(2517,106389641527147772022104089),(2518,1080994215583162542),(2519,59485528934917309963792723343302795294),(2521,106398016348958336945422413),(2522,1153060608666935469),(2523,1720444883153985595),(2524,106389051208812818109833241),(2525,140754603040961),(2526,140204444573889),(2527,103366442524843),(2528,15237857384426896105564),(2529,140204444549345),(2530,101167351930943),(2532,1139547609419489461),(2533,9445881497456609804470),(2534,93094372344633632368271410),(2535,1153060608600187068),(2537,1148554809748234456),(2542,140203907670217),(2543,34897276695314462619750924843702179471712300924958),(2544,4259921471596003737762563994029739764552753196),(2546,104465887043737),(2548,1080961229026320552),(2550,76472860044298904206246048),(2552,1085496718316200105),(2553,1693453525650972760),(2554,210015244632158),(2555,1896138600640348281),(2556,1139516820879220905),(2557,9371765728147974070329),(2560,869298094726267039),(2561,15033426015),(2562,17047486559),(2564,1148547113099542726),(2565,572025879535271996),(2566,111228259710937055728828496),(2569,136904701190297),(2570,10626013689978462388252),(2571,633897842784581568847280406688),(2572,37783101318046467295117339),(2573,4888650045273935996549749370355880),(2574,140754603040951),(2575,9445872513349985247413),(2576,9335115474518916210876),(2578,229256698241132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11644bc85431ffd 0x225c0af8391006a 0x456478340df81be 0x235c35081a508e6) (w 0x1b9c142827b0426 0x2b5c4b088970be2 0x230446287f510ba 0xd0c0cf88ab1212)) (q (w 0x12ac4b089f70a56 0x8842f8889701be 0x3c220afc0d5123e 0x254a0cfc73f1cd6) (w 0x55446b8de50df6 0x99c142827b04de 0x3c1c42c8a7b0d72 0x247c10586a108e6))) (q (q (w 0x14ac27f837901aa 0x1b9c0cf897902be 0x37c25589610986 0x55644b89f70be2) (w 0xd444b80df161d 0x347c1ca415582aa 0x29ec515885d1802 0x13fc369889b114a)) (q (w 0x174c42b415f8a56 0x84c35084731e0e 0x57c35c828504f6 0x225c33685f109fe) (w 0x37c37380d5123e 0x331435c419f8986 0x149c27f828508e6 0x1cfc52b8eaf0d3a)))) (q (q (q (w 0x1b9c261819f12f2 0x55406f88970be2 0x5540bc896082ab 0x37c0bc415581be) (w 0x1acc2c78eea81bf 0x4264133828504f6 0x35448f86b90d6a 0x57c373889702aa)) (q (w 0x19244bc80d5123e 0x37c4b0889702aa 0x37e06f89610986 0x25e20aac64913b9) (w 0x225c0aa815f82be 0x37c261894315da 0x4a8a0aac0d5123e 0x130c576889d14b2))) (q (q (w 0x35448f80df1286 0x25c22584f282f3 0x3740e691b3090e 0x11c420684ec833f) (w 0x67c01a8f1307ba 0x155423980ff06fa 0x226c51588490aa6 0x5544fb88a510ba)) (q (w 0x1bbc17d82df112e 0x247c576889d14b2 0x250c26184ff01aa 0x5e4373847b01be) (w 0x225c33685d2833f 0x130c576889d09fe 0x37c4a180d5123e 0x1a842da88f08723))))) (q (q (q (q (w 0x156c0fa81f908e6 0xcbc1c881070716 0x14a4296872d090e 0x3742f8819f0a4e) (w 0x1de4452885d04ea 0x225c0aa89f7114e 0x13fc37782fb02f2 0x130c576889d14b2)) (q (w 0x1b9c23d80d5123e 0x2bb40af80df1286 0x250c06a891f0986 0x14d4243415581be) (w 0x2b1c8998a7501ba 0x247c06f89430da6 0x44cc635843101aa 0xe2a0afc0df01aa))) (q (q (w 0x134c26a810b0406 0x27dc072936e82f3 0x67e24a8d35273a 0x14ec4fb8e970069) (w 0x12541ed8c53033e 0x11240bc8953033f 0x225c33685f1090e 0x2bb425f815512c2)) (q (w 0x230453d90310b36 0x3ae43b387e50f82 0x57c463877901ba 0x354899891f04ea) (w 0x4d720bcc0df1286 0x3ecc0b18035040a 0xb7c769813d0292 0x31ec1c391c31262)))) (q (q (q (w 0x1a840fa8dab0716 0x25842bb85f1092a 0x40c42cd87f502aa 0x1e0c3e488c114f6) (w 0x37475c87670f82 0x9d40af88c70ef2 0x250c06a9133123e 0x5e406789f701be)) (q (w 0x33d444b4149912e 0x40c42cd8aed04ea 0x37c4a180d5123e 0x1f1c2c78de482f3) (w 0x242435088f10556 0xe2c80a81f503f2 0x1f042f888d70216 0x9d406e8eb90ece))) (q (q (w 0x37c4a180d5123e 0x5544b08897092a 0x254c0a48b73004e 0x1de4818859b02f2) (w 0x57c46088c714f6 0x3548998943123e 0xf6c56f402781be 0x12fc2cd8953033e)) (q (w 0x3b64576903102f2 0x17c43699133004e 0x35448f8275112e 0x5544b080df1286) (w 0x31ec7b58930804f 0x1a7c34e81f5091a 0x52644b873d0be2 0x1cf45fe853f0e49)))))) (q (q (q (q (q (w 0x5e628290b682bf 0x67e35b889d14b2 0x57c13a81490b36 0x52644b894312c2) (w 0x29ec818859b15ad 0x9d40a488130fea 0x24c406a891f0442 0x9c4bc864902be)) (q (w 0x250c44b815512c2 0x57c498833101be 0x258401389790c92 0x225c06f894302aa) (w 0x4f0a013c0d5123e 0x225c01389750b62 0x286c48c894281bf 0x35448f87ed1212))) (q (q (w 0x225c01389750b62 0x11847b5414984ce 0x235a0aac7370932 0x242497d8ad30292) (w 0x25840aa89310fda 0x17c439b869d01be 0x225c01389750b62 0x526902890881bf)) (q (w 0x9c4ba9381112d 0x216441f8dac82ab 0x25844a984cf1e0e 0x9c68c89748407) (w 0x25d40a488d70406 0x80e4bc8897004e 0x2a4c15a8be11285 0x242406a891f1956)))) (q (q (q (w 0x9c4ba85b115a6 0x5541019367112e 0x16c42f8869d08e6 0x37c44b802712ea) (w 0x2c940a441558dce 0x13fc57888bf14b2 0x1d443a7894312c2 0x225c06f897902aa)) (q (w 0x25d41cd80d5123e 0x48144ba40df804e 0x24220a4c897004e 0x22fc52c81491bf6) (w 0x18741cd833d0e26 0x225c06f864912f2 0x25d206ac0d5123e 0x3544a180271aca))) (q (q (w 0x86c5338efc804f 0x49743448e8681ab 0x5262468db281bf 0x14c4b887a12699) (w 0x39bc05b803b0456 0x415423d8e2d1c4e 0x1ad444e8a591466 0x131c37380272646)) (q (w 0x1d5457d815592a6 0x1742101c073112e 0x115460a8487050a 0x13c4276861d01b2) (w 0x205c388871503ba 0x37444b86e71456 0x292414242058a0a 0x38b435b82df04ce))))) (q (q (q (q (w 0x25e410288ad1136 0x55424a84e51c2e 0x1d542f886e708f6 0x149c08e8073112e) (w 0x1c8c33543918406 0x29c4757846303e2 0xe442cd8fb70a96 0x1d5401385f10406)) (q (w 0x15a2101c11d112e 0x34bc246838f12ba 0xebc48f890905be 0x17c4133827b050e) (w 0x80c46b88970eaa 0x9c1ff438f865e 0xe46197905312f2 0x152c269849512a5))) (q (q (w 0xe3c1c886b70d72 0x235c3aa80270be2 0x225c10989790406 0xb7c10d8166871f) (w 0x242448f820311ae 0xeb456081678532 0x84c3aa838f0756 0xbfc243438f912e)) (q (w 0xa9448f89090692 0x1bbc16f83a70532 0x1c4c723856309f2 0x28ac299853509a6) (w 0x226c66f895314b2 0x1adc30e85c1113a 0x17c42a590730d4e 0x235c3aa802701ba)))) (q (q (q (w 0x84c82989790406 0x9c4b74391912e 0x2d447268d6c872b 0x28ac4b88c1d1c92) (w 0x228c44d8a5913c2 0x4c8c5e181cd113a 0x254c01a81a71212 0x125424680252352)) (q (w 0x9c06e83910926 0x25e410188d7072a 0x46c08a889720a6 0xd1c24341a7871e) (w 0x28841a287130a16 0x29644f08a2b0dde 0x1ad444e88a31136 0x18742e0895309a6))) (q (q (w 0x24c42a590730d4e 0xb7c50383050926 0x99c14383a71212 0x415406e85f1034e) (w 0x235c3aa8395004e 0x84c82989790406 0xffc35a41a7912e 0x80c46b802709a6)) (q (w 0xe3e197905312f2 0xe3a1c8c4951eb5 0x69c1c88953261e 0x1d541ca85f10426) (w 0xa4473a41a7912e 0x247c243804b1212 0x337c3898b8701c2 0x124c30e81cd03e2))))))) (q (q (q (q (q (q (w 0x17c4353869f18be 0x1ecc44b875501ba 0x226c5158639114a 0x9c82a8979072a) (w 0x1adc45189e120a6 0x12e10188d709a6 0xd405380cf0f09 0x6d4249848d004a)) (q (w 0x2b0c1128842871f 0x1c4c2bf80e1203a 0xe3c34e861d19be 0x5c40b781430282) (w 0x12c0fa82110416 0x17c41f080070b92 0x1d54358837901ba 0x23c410188d7112e))) (q (q (w 0x28ac31c8775113a 0x41544bc83951136 0x1adc45189e120a6 0x9c7db86e7050a) (w 0x5c60268e268097 0x374243904112e1 0x14d41024211872a 0x235c26581710422)) (q (w 0x227451988f10406 0xe5444d8a2b0c72 0x2784829905512f2 0x1b9c14286b71146) (w 0x12c4a980271f6e 0x84c1c841a7834e 0x8847da42118eaa 0x2ddc4218fe1123e)))) (q (q (q (w 0x132c716850502e2 0x1adc44e8a3314b2 0x12542a58211050a 0x9c82a80dd0be2) (w 0x235c44b875506f2 0x1b9c0d3847b0406 0x50c7f0891e82e3 0x23c4142800702de)) (q (w 0x69c3aa81f50426 0x1ad44518775112e 0x80c46b895309a6 0xe540b8930f0dce) (w 0xd49c6886c871f 0x227452c838f0292 0x254c98784d30d6a 0x17c40d391d502e2))) (q (q (w 0x235c44b8755072a 0x59c1d641498406 0x124c2ae91a90756 0x225c3aa85f120e6) (w 0xcbc388861d0096 0x414c51589790e2a 0x4c3c35a889b0a72 0x80c46b84d3072a)) (q (w 0x84c0a4852712a6 0x225c4a985390096 0x414c102404b8292 0x226c0a4852712f2) (w 0x1b9c10882850d6e 0x1d5402584950a96 0x2acc2f88897004e 0x17c40a4804b092a))))) (q (q (q (q (w 0x435463f404b912e 0xeaa0a4c8970be2 0x1adc16f88a51b2e 0x166c2e082851a02) (w 0x31fc10586510d3e 0x52423984611eb2 0x1cfc01385f10a4e 0x1b9c27f847b112e)) (q (w 0x1ca20a4c04b12c2 0x1a2444b873f1eb2 0x52644b873f0292 0x367c56182471085) (w 0x2d4429881d91ada 0x17ec60e8a731c92 0x27845158ef912e2 0x2274451889b14b2))) (q (q (w 0xe54013905501ba 0x25e4025896106f2 0x25845c8814920a6 0x12c84541678096) (w 0x69e14c8ae682e3 0x29c3b38eb72511 0x3ed2101c0f90242 0x28ac102cc41068a)) (q (w 0x215c42a878f14b2 0xde42ab855b0a62 0x414c373897912c2 0x224c0a4802723f6) (w 0x20dc24187830096 0xe544b885fb0ece 0xf8406e88970cda 0xe3e41f8996848f)))) (q (q (q (w 0xe3c45988c10409 0x91c03b80fd0f1e 0x25841bc80dd0f06 0x17ec0a486e712f2) (w 0x12c1ca889312e2 0xb7c197879880ef 0x22cc4608c411c92 0x3f61ca88970dce)) (q (w 0x13407e883f1c4d 0xc4224820300ee 0x12c4b080dd0cda 0x3edc0a4897907c2) (w 0x25c42fd8897004e 0x242446b839502ce 0x46447f68b0c80ef 0x4c5c48480771a5e))) (q (q (w 0xa640b886b9034e 0x1de01381671f6e 0x12c03b81851129 0x225c7db82130b36) (w 0x307203bc02702ce 0x1dc44d8a2b0a56 0xe540a4897912e2 0x38ba03bc04b12c2)) (q (w 0xc5a07ec02720b6 0x2964293852d2552 0x1ad444b873f113a 0x3f44bc80dd099a) (w 0x1dc4a98395261e 0x15520a4c04b12c2 0x229442e81492752 0x296427f86ef0bf6)))))) (q (q (q (q (q (w 0x254c26686b5113a 0x1dc987804b12c2 0x5264b886d5072a 0x23c448f821313e5) (w 0x228c4f090410c66 0x1bbc16f88970e7e 0x296407e897909fe 0x254c26686b5113a)) (q (w 0x1dc987804b12c2 0x3f64b886d5072a 0x524014852908f1 0x17ec27f86ef01fa) (w 0x227452c89710daa 0x133435a88a510ba 0x4c3c025896112a6 0x552014c39500ee))) (q (q (w 0x2c52014c02900ee 0x1d4406f404b804e 0x225c014897500ef 0x3f63da896081bf) (w 0x52601487b512e9 0x37c4bc852b01f9 0x307206fc02912ea 0x25844b88b150326)) (q (w 0x141406f83950292 0x24240148975004e 0x25e403b889681fb 0x1de014897501fa) (w 0xa44ba8fcd112d 0x14141cd89de81fb 0x5244b084c10552 0x25d403b80fd12a6)))) (q (q (q (w 0x4bc51f41678052 0x40c243814102da 0x209c42b90431f0a 0x1c0b387af0fa6) (w 0x19f42cd88f1050a 0x13046d088d71436 0x5244b080fd12a6 0x37428280770552)) (q (w 0xa44ba8751072a 0xa606f88970dce 0x235c08384cf15a1 0x25845ce852b09fe) (w 0xa1400a922112f2 0x4db439b874f11e2 0x9c44b8297151e 0x1b9c1f080291286))) (q (q (w 0x471203bc3e104ae 0xa14910868518e2 0x1cdc940923511e2 0x149c295852912f2) (w 0x242414b8b3b0aaa 0x25842828107194a 0x12fc27084d911ae 0x250c1ca8027112e)) (q (w 0x1b9c1cd83e10052 0x124c22080e881bf 0x37c03b40e98042 0x1d8c41583f080ef) (w 0x486424f82231082 0x36c27a40df8992 0xf442e7848709da 0x48847bb8b872082))))) (q (q (q (q (w 0x17ec6f6884d07c2 0x2764013905512e2 0xa44a182730992 0x235c06e88f1000e) (w 0x1dc48f839b0096 0x21a206dc505072a 0x37c1df80db1c6e 0x25c42fd934d0f06)) (q (w 0x37428284c913b2 0xe541cd802720aa 0x247c014894304e6 0x235c478800700ee) (w 0x1a245f240db8096 0x36a06fc737229a 0x2bc207ec89726da 0x4a044ef8979117e))) (q (q (w 0x36c4b08505055a 0x225c07e84bf09b2 0x247c1cd80291286 0x225c025813500ee) (w 0x76c2bf407787c2 0x14b424383e70b06 0x3749dc866108ea 0x28cc27f839520aa)) (q (w 0x217445189e1113a 0x4c8c26686b5114a 0x1dc4ba83e1004e 0xbec2e980291286) (w 0x1ad444e8a590dde 0x225c33684cd09fe 0x25d499180291286 0x11ec1f0802700ee)))) (q (q (q (w 0x8843fc40db8dce 0x1dc0aa897481fb 0x51448f410387c2 0x33c1b783d1090e) (w 0xd476c857f0b02 0x42ec344832f0c3a 0x228c4f08fa70e4a 0x14e4081828d1786)) (q (w 0x250c1ca905501ba 0x1dc4ba93230052 0x1b9c23d83e1004e 0x225c06d89610e7a) (w 0x374727848681b7 0x2784510889d14b2 0x9c99190551146 0x226c5158cbd07c2))) (q (q (w 0x25d406d905312f2 0xe54014894300ee 0x40c1a090588207 0x250c35a889b1456) (w 0x1dc4ba93230052 0x36c4bc83e1004e 0x1de03b8975098e 0x247c00781831211)) (q (w 0x3edc13380db8502 0x1ad435c8aed0b36 0x235c03b8953004e 0x40e014894316e6) (w 0x250c133827501b5 0x36e03b89530052 0x2ba4049811315d5 0x4d61eb800f097e)))))))) (q (q (q (q (q (q (q (w 0x4d425c80590121 0x102c3e383c90042 0x250c5b988d7001e 0x258424a84bf0052) (w 0x254c44b81030986 0x48b4484405980ee 0x16414f82ab123e 0x2dcc46b802720aa)) (q (w 0x4c6a02cc0291286 0x170402c4103850a 0x9c44b86e70206 0x393a02cc07712a6) (w 0x1b4c02c889d14b2 0x29fa0a0c0291286 0x35b43ed84530bca 0xd040a08783090e))) (q (q (w 0x17ec7248c1d1772 0x415406e897120b6 0x278444e8871004e 0x226c5158cbd1146) (w 0xa44a186d300b2 0xd0461b4059872a 0xa3406d88d68283 0x22cc53d81030b82)) (q (w 0x11ec17d850b0dde 0x1b9c01380291286 0x36e44b807712a6 0x29ec06d8d1d12c1) (w 0xbec28586ef1166 0xa44a186e708f6 0x7d4546856a8293 0x1cf45b883910a7e)))) (q (q (q (w 0x1ae425f8149092a 0x1de408185c101b6 0x1bbc45988b914f6 0x225c2f882fb0a16) (w 0x250c03b8953004e 0x1644bc847b0052 0x44c46b40db8dce 0x125425f84cb0ad6)) (q (w 0x225c39e807712a6 0x247a0a4c05912f2 0x1f413185870492 0xf3442189e10f66) (w 0x2294002817302f6 0x102c200889d1146 0x235c074828d16e6 0x44c07380e5004a))) (q (q (w 0x41542b580f9021e 0xa44a18395004e 0x52430e839108f6 0x1a743278035041e) (w 0x12545b8853f0be2 0x1dc4a985c10e7a 0x1b9c02c8979112e 0x296493a90b6800b)) (q (w 0x139446b8b73113a 0x193c01a8505000a 0x1cf45b8869d0a7e 0xa44a185f1092a) (w 0x254c2e0805912f2 0x20e2002c89700ee 0x21743bc855b1dc6 0x1ae429488a5114e))))) (q (q (q (q (w 0x19b41468107113e 0x250c03b80dd112e 0x3a627f80db0052 0xaac00785c10305) (w 0x247c75e8aec821f 0x242407488d7021e 0x254c44b866d1ba2 0x11ec014894300ee)) (q (w 0x1b9c002896109fe 0x1600289610986 0xd2074c1f50d45 0x14e485d86890292) (w 0x225c26189610e7a 0x19b45ca805912f2 0x1b9c081889d112e 0xf1202cc027000a))) (q (q (w 0x207c6f981498766 0x6dc3c1801d0f6e 0x38b43eb8bbd148a 0x212402c85050996) (w 0x3edc081889d14b2 0x11ec06d8005050a 0x250c01380dd0dce 0x254a002c0770052)) (q (w 0x225c39b80771502 0x215202cc00512ea 0x24242aa8ab72272 0x2584652852b020e) (w 0x141444b85bd0736 0x250c02c8979004e 0x144ba84dd0052 0x19aa014c07712a6)))) (q (q (q (w 0x1a9c34e8f5315c2 0x1d3c24a8aef0d9e 0x17c402c84dd0052 0x144ba85bd004e) (w 0x1cc03b8953112e 0x13147c989608053 0x25d403b8953112e 0x235a014c029000a)) (q (w 0x144ba80290096 0x12e26c8cfe8053 0x16627185c327a5 0x1ce424c92e90a7d) (w 0x36e7e18c9c80ef 0x37639c914d1939 0x36a081c14313ad 0xa0c6f541558e72))) (q (q (w 0x59e46d890d11ea 0x5b64828deb11a5 0x5c64728deb1191 0x4854465827711fd) (w 0x2a5432f859882e7 0x19920bdd09b06e2 0x180c6308ddd0c1a 0x30c95f853f0e4a)) (q (w 0x371454793cb26b6 0x42ec734873909b2 0x35620c1cfcb0e72 0x41544b9914f210a) (w 0x55492d861d12de 0x4f4c2cd8dc50e4e 0x27e401486cb055a 0x2a3c29f818312ee)))))) (q (q (q (q (q (w 0x1ce4394873909b2 0x884323897082ab 0x37c29c89311596 0x247c712896f0286) (w 0xab44788267151e 0x25dc39c84d90d96 0x64e0aa832f0306 0x3984101c5390c05)) (q (w 0x426c1738ca112de 0x2a3c48f92bf1262 0x1ce436582ad11e2 0x250c0c9897302aa) (w 0x60c4bb84d91b8a 0x25c4014886682ab 0x55403b89fd12de 0x60c4bb819312e6))) (q (q (w 0x250c48f82ad11e2 0x1ce46e28a8f0d96 0x36dc846415589b2 0x44ec03b89fd20aa) (w 0x2f020c1c1550dae 0x415430f85e1163a 0x25cc6ce89710052 0x362a0c9c96f04d2)) (q (w 0x8c405881910bfa 0x1f9c59a82cd136e 0x51440887ff1166 0x36bc421879b0f2e) (w 0x26da058c2691b3a 0x1ffc459909f2832 0xdc3b042058dae 0x1fd4118822f168a)))) (q (q (q (w 0x2c42b882050fd6 0x25bc65081930b9a 0x9a46ce86d72276 0x24c40aa8909123e) (w 0x4f0a058c9730306 0x9c7c890850b72 0x24c486980b12312 0x247c13490870306)) (q (w 0x25cc0aa89091286 0x60e0aa92da8163 0x37048e48c1912dd 0x1ce449882e10306) (w 0x554484894309b2 0x1fd43f580b112ee 0x27f482a879a8327 0x55489d819300ee))) (q (q (w 0x1b944fe89308327 0xc540c142058736 0x1e5c08187e711e2 0x9a489d82050e72) (w 0x250c0aa890905c2 0x80a081c91f12de 0x4f2c26c831500b2 0x1668c489f90e72)) (q (w 0x421415c94150709 0x15c43b287c100b2 0x151c8c4896f0206 0x1b2c4b9891f04d2) (w 0xb84409873909b2 0x427c04e809b0132 0x1ffc0aa890921a6 0x24c44a182050326))))) (q (q (q (q (w 0xdc46ee849c80b3 0x1ca439281f11e46 0x2de427c8cc10a4e 0x4f2c170805912e2) (w 0x136439c893121a6 0x55489d89431212 0x8140c980b112ee 0x23c418a8f9680b3)) (q (w 0x27f44b789710cc6 0x136439c805900ee 0x55448f913b040a 0x7e41c2405992e6) (w 0x1f7c2fc810b0322 0x1d943b486f30f82 0x26404d809d0a12 0x333c7ce909f194e))) (q (q (w 0x2a1c3fe8f5f1026 0x47243f987f514b2 0x16fc039896f11e2 0x151c9e9883d1c4a) (w 0x44ec10284d90e72 0x24244a1891f04d2 0x1640618977210e 0x1de869893102aa)) (q (w 0x3740af864f13d5 0x30fa02cc05900ee 0x3cea03bc73906ce 0x47c654897720fe) (w 0x41542b184f9018e 0x193c9b0865d08c6 0x1ce44ff820509b2 0x242403b8931043a)))) (q (q (q (w 0xdbc01a853f02aa 0x1c9402c858d06da 0x1642c6836d0a7e 0x1ce439240598e72) (w 0x1de02c835f0a7e 0x1dc23684631a65 0xd741b0853f006a 0x163402c84d906be)) (q (w 0x407c6278bf680b3 0x1c941b4853e80ef 0x7c486440b18e4e 0x376018849c818f) (w 0x394a081c62b2495 0x151c043410b817a 0x12f42c4841e823f 0x3174049855f0226))) (q (q (w 0x373c659813d00b6 0x204c5ab87f50442 0x25dc48f8c7b1f22 0x1d144b984d9210a) (w 0x44e36685b91262 0x55648f827111e1 0x1b342dc80150226 0x2b5415788351286)) (q (w 0x25e408f924709b2 0x361ca05411380b2 0x250c95a833705ce 0x47c56a883512e6) (w 0x25e4498811309b2 0xb7c82b411380b2 0x4ad44b7920f2816 0x247c4bc8943067a))))))) (q (q (q (q (q (q (w 0x20d402c85c715ce 0x491c26c8ad5055e 0x4a41ba4183823e 0x2d5c16f8dd30476) (w 0xe843758e2d0be2 0x23c448f82710a0a 0x1642a38943210a 0x20d44b982af00e6)) (q (w 0x1d1402c81131f02 0x491c2dc84d915aa 0x25e40c186cd023e 0x2b543a2805912ee) (w 0x31a2089c11f09b2 0x278c4ed411f861a 0x64629f907a8307 0x1c94393836918fd))) (q (q (w 0x18b42998cde8327 0x131c60641f18dba 0x378c8e641f987c2 0x34ec1d481c3042e) (w 0x70e1ae829b023a 0x224a101c2df1f81 0x280420b420589b2 0x10b41d9844b078a)) (q (w 0x14ac2768f0719d6 0x32e429593de841f 0x23f46b38990848f 0x1bbc37581b7048e) (w 0x20ac42b88b3158a 0x2104519883f1456 0x1b9c7c0849f1076 0x105c000809e848f)))) (q (q (q (w 0x1c643db882d195a 0x112c33781b70f06 0x32e437786eb1bde 0x300427884ed0aa6) (w 0x28ac40b88571166 0x127c41d8a33107e 0x25644a8895f11a6 0x9263738f81048e)) (q (w 0x21344598baf041d 0x205c5b2820e84c7 0xb7c71688ad1456 0x389c48280431f82) (w 0x83e131883f1b5a 0x9264ac8bd90491 0x1bbc48280430405 0x20fc52c8dad1c4e))) (q (q (w 0x924107885910ae 0x25644a8895f11a6 0x105a101c6e71f02 0x16b441983f308a2) (w 0x3f04472801d000e 0x11fc6d68e270086 0x13c427680ad0766 0x2ebc0db85fd05be)) (q (w 0x296442486ef0dd6 0x216442b883f1052 0x25e423f852b1e0e 0x80c12386e71f02) (w 0x138426c82051616 0x235c4b984bf09ba 0x1d14870420389c2 0x3db423385ee840b))))) (q (q (q (q (w 0x334c0d1901116be 0x26e4498420f80da 0x91e44d8a2b12f2 0x25cc4b885b72619) (w 0x25bc30f89708493 0x133c5b5426392e6 0x2efc5a4895284ef 0xa0e1008c21116a)) (q (w 0x250a186c52d1429 0x41fc1cd89770506 0x28645d7428391e2 0x250c100897712a6) (w 0xc5427f8976862b 0x166c4b9896111e2 0x98c83f85b90492 0x1648b8431592e2))) (q (q (w 0xf5218ac315062f 0x340c67583b1061a 0x22dc414885d07e6 0x11fc27f8baf1166) (w 0x166c186c961000e 0x25821c2c0590aee 0x18941c28059099e 0x323a1c2c9730c46)) (q (w 0x154c2ad937d0a5a 0x22dc260883f10ba 0x11fc27f8c211166 0x188c312896106f2) (w 0x41fc1cd838512e6 0xc548b8805904c6 0x16e4478824912a6 0x9264b8897704c6)))) (q (q (q (w 0x2f7418ad1cd18fd 0x18748b882490e5e 0x313c25a817a870b 0x3a0c3978193070a) (w 0x45c46438bdd18fe 0x5ee13182490c3a 0x48ea124ca591c59 0x15bc79d43858552)) (q (w 0x164c1ee8f54871f 0x38e437843958b22 0x1cbc36343a19df6 0x313c54f8bfe8793) (w 0xf243978bdd190e 0x5ec30e917107ab 0x2c1c14143e784c6 0x164c6c1815112c2))) (q (q (w 0x18741f3917100b2 0xa0e131897302f6 0xa0c68a923b12f1 0xc3446b43e782f6) (w 0x5b40b386250c46 0x169c4bb893102e2 0x187466c897907aa 0x99c2bb89731a2a)) (q (w 0x37241598b070552 0xf9c15a817b053a 0x59e18b82630506 0xb5a0bdd21b1261) (w 0x31bc3344283a022 0xc5e8f18942861b 0x231c472877919ad 0xc5c19b8bb902d6)))))) (q (q (q (q (q (w 0x99c4b789430c4e 0x398c2db893112e6 0x11a420d43179f26 0x3efa1eac5e90bda) (w 0xa2403e43e7822a 0x105c7ea407d820e 0x2b347b743f1905a 0x10b63a98e6087ff)) (q (w 0x2e32218c71112f1 0x33ec72244538552 0xc6c3a38c9b08b3 0x4da41d98ca688d3) (w 0x13c42768d8f094a 0x21245df80431bde 0x230c866883f14b2 0x1c4416f88c1117e))) (q (q (w 0x25bc4788627174e 0x25dc4b98379044e 0x11a47c09367280a 0x25e4229859b0b6e) (w 0x2d1c6bf4453a412 0x31a483f44759d46 0xcbca058acf05be 0xa5c4898ea31afe)) (q (w 0x11e64a1911f1262 0x23043568b7f229d 0x9c40a18713046e 0x168423c891f067a) (w 0x3e0431388f10a0a 0x25bc4bc84531286 0x341a11bc97312ee 0x37ca11bc23710ea)))) (q (q (q (w 0x1e1c3de87690766 0x470437f44538eda 0x121e2968b2088f3 0x154a24cca332335) (w 0x265a24ec4770a52 0x9e447e422b8456 0xb9c43c44ab9256 0x10bc6f984a48973)) (q (w 0x1dfc3db8767084a 0x7c29244cf8efa 0x3a74801401f8046 0x1d5408e92bb075a) (w 0x16d475744d38416 0x239c13688c889ab 0x250a0b9c22702e6 0x1cf41e3426da77a))) (q (q (w 0x1d04794934e89e7 0x1d043298bec8a97 0x1d04989854a8aaf 0x3a7433f454b8a72) (w 0x123462a86a518ae 0x922aec11d2576 0x130c4b6455f841a 0x16260378d6a8b0f)) (q (w 0x316a2c6c1bd17e1 0x10cc10a858f947a 0x1a7c34e860903be 0x190430285e90bce) (w 0x16b66258e528b4f 0x132602784c91609 0x417a2d2c5a50d6d 0x11146d945bf8636))))) (q (q (q (q (w 0xd8429f80350ad2 0x173e24987551eae 0x13e42228bb51dd1 0x175609b8a3e8ba3) (w 0x37920d4c2b10351 0x183c51e45e18562 0x17822f2c2110c22 0x193c0c845e18426)) (q (w 0x57e39e815f17fa 0x4544368e9d0ad1 0x844109864f006a 0x12545b8853f182a) (w 0x16c9ce41918b82 0x16e43298bc48bf3 0x180e06189748bf7 0xbc018828306e9))) (q (q (w 0x18261b58c1a86eb 0x21ca308ce2d1275 0x187e3188b81076e 0x188e1af873f24b1) (w 0x242a319c4db1ec1 0x477210cc90f0432 0x222231bc9d10346 0xa7c57346478a76)) (q (w 0x4aa47d28c7e8c9b 0x4d1c63f4661860a 0x2e4c14b8a3e8cd7 0x1c9483b8c7e8cff) (w 0x2e7c6e446858e4e 0x203234dc5b725ae 0x3f840e1469f856a 0xf6c4d441c38e82)))) (q (q (q (w 0x1ace4fb8ac88d4f 0x1b3e1ed84d70811 0xd2002c0051845 0x69447846d5a3aa) (w 0x1bc608e8eac8dd3 0x125482384d30585 0xd450392648df7 0x191c6cc8537091e)) (q (w 0x191e08e82a70ace 0x505a38bc01f282d 0x1c040e2c3af038a 0x1ba698086e88e47) (w 0x2912391d03b0e45 0x1c8a395c4fb0986 0xc6c0d282a7023a 0x1c3c51b83a48e47))) (q (q (w 0x1d34391470f865e 0x296489089768e47 0x30040844739917e 0x3e3c722410983ba) (w 0x3e3c214477d8e96 0xc14435477f8636 0x77e0ef93e88f5f 0x312c3dac1110145)) (q (w 0xa9c52983570f5e 0x45c0e247af8e7e 0x1cd43be8e450e02 0x4ed23dbc31b054e) (w 0x71618d9417038a 0x1f1e23785990b89 0x1004201808316be 0x100e26f83d7024e))))))))) (q (q (q (q (q (q (q (q (w 0x378c3e4d2cf0749 0x4a42cc85ed0fa7 0x69415383db024e 0x14ac8a347db8636) (w 0x8a444d8a2b12f2 0x1ac44cd90f70d6e 0x34c483047df8dd2 0x23bc4b1896712ca)) (q (w 0x100c3ed90f70fbe 0x8c21e8441086e 0x2be411d80550a42 0x247c15386b10e0e) (w 0x1f6e0d287b70636 0x28ac4bc9405228d 0x8a47db86b71136 0xf6c3e985988453))) (q (q (w 0x110c21f84030452 0x8ec0e49039024e 0xc6c37486b115f2 0x71437b877f0f6e) (w 0x4b9a114c1a5054e 0x1f6a201c0332166 0x187412342298452 0x3edc75581f30d6e)) (q (w 0xe5c1d181270252 0xd425e8e4507b6 0x137c48f86e90a8a 0x44408b81a50f6e) (w 0x2be4040831b0476 0x31f208bc229054e 0xf5c5af81270f8e 0x8ec0458081022e)))) (q (q (q (w 0x69415386b115f2 0x1df4114831b09be 0x20411e41178636 0x3502040c4df097a) (w 0x210c60582d30356 0x348c016803d0fc2 0x32cc6ea8df508b6 0x8844dc88ab0686)) (q (w 0x25e449881f38ffa 0x227444d8a2b1382 0x8a64548fb70d6e 0x227475481f312f1) (w 0x270451588a313c2 0x22a47db86b71136 0xe5e6f1872c848f 0xa9c11d81392071))) (q (q (w 0x450c2f782468747 0x110e2a2846708de 0xd7c2e284471f85 0x110c2a08c7f0c46) (w 0x22c0518f2105b6 0x137c03986b10222 0x41fc4d7408b896a 0x3edc23d845ba0ca)) (q (w 0x262c38e8447083e 0x150463f85430c46 0x110a223d3670d62 0x91a221c0a305b6) (w 0x1a543458d350bd2 0x50041d483a50eae 0x22c223844301ea 0x49c09480730d62))))) (q (q (q (q (w 0x12f41ed82288117 0x137c039806b2802 0x110e0398228848f 0xf6c80787571315) (w 0x91c05182db0886 0x49c09480210d62 0xf6c7f28598848f 0x1cfc34486d4888f)) (q (w 0x2d7c0418f208c47 0xe92041c4df07ae 0x17140418f59072e 0x20e35884470c46) (w 0x1aca0080a501ed 0x84123808306c2 0x20e09381290046 0x24c432d80fd1139))) (q (q (w 0x3edc1af872d0d6e 0xf5c16d80350452 0x44404080a307b6 0x8f4094808b0106) (w 0x69415380730476 0x8408b891f0dd2 0x38ac4bb40818746 0x3edc35b889d14b2)) (q (w 0x149c2184083a6ce 0x18744fb806b097a 0x11ec9ee8d350e72 0x137c04183db1b9a) (w 0x21e44bb4083a6ce 0x3de16f808ba6ce 0x16ac4bb88051445 0x184437280f681fb)))) (q (q (q (w 0x3f435b889d14b2 0x20418282df0106 0x20637481a5022e 0x123c50981a50885) (w 0x247c0408723023a 0x1c5c32340838dd2 0x47426f81a5054e 0x1d0411440f78e46)) (q (w 0x1cc0418a0701ee 0x1c8c48f86e9034a 0x1bec73c40838102 0x273207ec11d09be) (w 0x30c438a80350342 0x446293853b0a6e 0x25ca08bd26b1861 0x25ba114cfb70e1e))) (q (q (w 0x45c1148973145e 0x28ac08889e508e6 0x1adc451889b177e 0x1ba40d28fb712f2) (w 0x3dc3a08f81023a 0xa9c07e8083060a 0x116a088c0810e46 0x179a08bcfb70d62)) (q (w 0xd430e8b3f0652 0xe9419783550e26 0x28ac08b9185042e 0x25e490886b71136) (w 0x13e400f8fb70b8a 0x3dc3a08f810222 0x6943588083060a 0x1c8c08e84df0dd2)))))) (q (q (q (q (q (w 0x7e153808101fa 0x100c6f18d6b0f91 0x4a409382db0b32 0x8ec7c781390146) (w 0xa9c07e811d034a 0x44d2041c3db19de 0x149c96e8c670b36 0x3de29b803512f2)) (q (w 0x20e0408083003d 0x3de7c083db01ed 0x226c49d89c11965 0x25e42cd86b710f2) (w 0x16c27c84410802 0x123c07b939d073e 0x20c16f8a07060a 0x1c8c48f86e91f02))) (q (q (w 0x137c00f83db19de 0x3f9439240838102 0x33bc04185390e82 0x22ca00fc081003e) (w 0x1cd422c4081a7ee 0x119c9ac40f78636 0x13742e341118bde 0xf5208bc6c90d96)) (q (w 0x12e210bcea7086e 0x455c35c4229933e 0x9c37588b314f6 0x23c40b28976804f) (w 0x242448f913b1286 0x2422123c50502cb 0x25bc4a188f10d52 0xd7e1388d528653)))) (q (q (q (w 0xd864b980c312ed 0xe5e50589c11aa5 0x4221cfc6e706c1 0x4efc2f4410990b2) (w 0x1006315926e8747 0x26ba201c0290dd5 0x3edc35a44319f6e 0x28ac0e886768883)) (q (w 0x189c451889b177e 0x15fc22888bc8887 0x230445f8b7f10e2 0x1b6c313844d0e22) (w 0x38145e144478ade 0x29e2226c107051a 0x116635888f11142 0x1af45b485a911ed))) (q (q (w 0x1e3c240445ba31e 0x15be1978a4e88f7 0x16ae5788b831b9d 0x2d2a308c31b1bad) (w 0x8fa1f2c47f07ca 0x4dc85e462b824e 0xcc327941a8c8f 0x16ae0a185aa8d17)) (q (w 0x1aa608280ff2651 0x45d20c1c1831d61 0xcb4051913f04b6 0x3160728327018a) (w 0x3d0a193c2e710c9 0x19c03f46b181ea 0x19e083828900fa 0x21da03eca3d2841))))) (q (q (q (q (w 0x7bc9d1407f8196 0x287c6438c7f0962 0x3cb2065c35d1762 0xd9c7e280f301de) (w 0x16841cb880e81e7 0x1ea2258c2731dae 0x18b44d846c98692 0x1ba636e89788dab)) (q (w 0x2a941a885ad2011 0xf9c01a45ad853a 0xf9e839848d0926 0x198237bc0bf1c31) (w 0x3912330c2a90e76 0x36a237dc7011806 0x3ac049470f8206 0x55c80240e381c6))) (q (q (w 0x11b42f347178532 0x24f2391cf7507be 0x258239cc6e50dba 0x2d2c476477d9796) (w 0x325c033477f9412 0x3cea033c00726ca 0x1244e547a9a0aa 0x2a840858a688f6f)) (q (w 0xb9c7e0893106ce 0x2fc729410b85be 0x15462a8838c817f 0x103c441877f1405) (w 0x239460389028f8f 0x1cdc52f47c78f8e 0x150c2578bf48f93 0x2a4c3e489f10d12)))) (q (q (q (w 0x150e39b85b10c92 0x19640de841b0bd9 0x42248ee832b1d4a 0xcae5a6823f0192) (w 0x17bc2f484390c35 0x4a40938d7f0e3e 0x29a472991368c37 0x8fc19580c906ce)) (q (w 0x4b2195c61b169a 0x58420c92a720da 0x31e44fd93590bd2 0x4d0c9ac412d8346) (w 0x186e0a791b882c3 0x1f4e70581dd1361 0x1a6e34d875b1a31 0xae4734941f2251))) (q (q (w 0x4bac2e1859b12f2 0x37743a284e30d96 0x60c48f47db80b2 0x99c9e4896f2276) (w 0x377427187450d96 0x4bac2e187db11e2 0x50c959418389c6 0x60c47a8923121a)) (q (w 0x2c444b7816712f2 0x1b2c13387db2792 0x1ba497585c30e8a 0x30c6ee84e300b2) (w 0x50c10d8bde8307 0x23dc492890f1992 0x166c4bc8183130a 0x1f6c9e48b1112de))))))) (q (q (q (q (q (q (w 0x170c3a286cb04ce 0x3774271805925d6 0x1bf486c41838186 0x25e43ed8183065e) (w 0x1e545b3418380b2 0x166c3748afd0be2 0x37742e690550c42 0x1644bc84e325d6)) (q (w 0x1e560b589308dfb 0x170c06189430dfa 0x25e427190ab25d6 0xedc2ed46fd80b2) (w 0x2dfc43893af0afe 0x309444288830a6a 0x42144b78677088e 0x8744988afd0be2))) (q (q (w 0x188482a89090dfa 0x377437489790b9a 0x4bac2e1859b00b2 0x1ba627190ab2416) (w 0x1644bc8205062d 0x4bac2e187450d96 0x138c0c190ab2416 0x60c3748970840b)) (q (w 0x25dc0618973040a 0x138c97585c311e2 0xca443d420592ee 0x1cc90182b512e6) (w 0x4bac36585c3040a 0x1d140618ddd09c6 0x81602c897912ee 0x272215ac0c30225)))) (q (q (q (w 0x177420a84110316 0x1ea18bc86f0bb6 0x2a203dc24d0f5a 0x81415a89431b8e) (w 0xad4054432992ee 0xc2c2d646e99cd2 0xa8458586ca8dfb 0x25dc10286e88f5b)) (q (w 0x28d4275915c8dd3 0x427c65a88f10f5a 0x2a1c515877b1022 0x498413f804f0fce) (w 0x1d142a388d722d6 0xcdc36f8379056a 0x25e449882e1043a 0x25dc102836100b2))) (q (q (w 0x2722275c3290dd2 0x35bc1bc90851bbe 0x17c4b88ce3267a 0x1de45a78b0711ae) (w 0x230c46387f5177e 0x8844dc88c1117e 0x25e44988337056a 0x1d14a0f80c302ce)) (q (w 0x247c156826700b2 0xad426c86ca856b 0x136454742b58e8a 0x254c48482b50e8a) (w 0xca437484eb06c2 0x28d2102c977040a 0x3cf466c804f1e32 0x235c17086990582))))) (q (q (q (q (w 0x10bc22942b59212 0x1b5c61187d71dc6 0x11c27d810704e6 0x364476b4329809a) (w 0xf0c02389c889d7 0x20fc24f84a1077e 0x36d442c82e305ca 0x1a6619884fb2756)) (q (w 0xd82374ccd912a6 0x1ba413983311a9e 0x14ac5d988aa84e7 0x1d1626e869a8dd3) (w 0x490a3bdc1dd18ed 0x2a5c5c547ad8b86 0x14ac46588ff1206 0x25844bc850f0f5a))) (q (q (w 0xacc5c647dba4da 0x1f6e2e187db0fbf 0x14ac26e8e5b22b9 0x1f8637389791f02) (w 0x1b9c3f087df1efd 0x25844bc852b0b86 0x49b446b47df8966 0x1f7c460883f1b5a)) (q (w 0x100a3edc9610fb6 0x38a40b247dfa536 0x1f864bc86e70a1e 0x143c3f0823702c9) (w 0x1f6c4b089790dce 0x13747e6869a8fc3 0x25ca34dc6e70fc2 0xbfc51588570ef6)))) (q (q (q (w 0x322441d8a33036a 0x13c59589c7236e 0x143c46b8173098a 0x5ce48f821b0a56) (w 0xd2c6488c751b29 0x17f417f88c50692 0x2e9c3888a1d0bfe 0x189c0a185ab174a)) (q (w 0x25cc478826b12de 0x242410d817300e6 0x3e042878237123e 0x5ce4bc852b0dce) (w 0x1b9c6fc9247048d 0x16ae0b985bd12f2 0xa452c938d18d1 0x351c5788edf117e))) (q (q (w 0x14ac2878bd51286 0x91a3bdc8d7098a 0x16ac48f877b1f9a 0x1a6c0b989790dce) (w 0x5ce26e89610fb6 0x91e2aa81071729 0x16ae4a98b851a85 0x13b42788425015a)) (q (w 0x231442e88490a56 0x17343778bdb036e 0x25e445f8a590806 0x1a6e3738f810a1e) (w 0x1b9c7c0852b22b9 0x5cc4b0869b12f2 0x217478b89728d37 0x1f6e28791228ef7)))))) (q (q (q (q (q (w 0x247c2608b3b27c1 0x1bbc5ed81b712a6 0x25e428786e71f02 0x246c4dd90d68fc3) (w 0x21742788b85012e 0x1f8445688b7102e 0x1f6c38a832f12e6 0x3e0428782a91c52)) (q (w 0xaa64bc852b0dce 0x14ac287877b116d 0x30f43c2477b92f2 0x37bc48f89091872) (w 0x1bbc5ed81b70c5a 0x7743bd89730a1e 0x1b9c7c087db0e22 0x1dee15489790a56))) (q (q (w 0x1a747a8812b0bd5 0x100c2f886410aea 0x1f863a885b117b6 0x298432089fb20dd) (w 0x1e4c057879a8fcb 0x77479f84550bae 0x30e445589830e2a 0x10343f28029123e)) (q (w 0x22b4515881709da 0x1dec33687e11166 0x3e0428785770552 0x14ac34d81730dce) (w 0x1bba057c96112f2 0x213c30088b7036e 0x212c20b84ed21da 0x127c4d883bf105e)))) (q (q (q (w 0x25bc2608ed51df2 0x30e40ee866d12a6 0x3e04388905b0b9a 0x143c4bc852b0dce) (w 0x3e043888d8912c2 0x25e44b0852b0dce 0x2f6c76684028553 0x20fc40b88b309da)) (q (w 0x1c4430e82a91076 0x14ac3738f810a1e 0x16aa154c96112f2 0x10942e680ad036e) (w 0x100c37784ed09e2 0x2964424885d17b6 0x143c15488bf118a 0x25e429586e71f02))) (q (q (w 0x5cc057891f12c2 0xe4055809e815b 0x36b45c289048157 0x2be4b98ac50a56) (w 0x95a0b9ccbf12dd 0xaa605682a11b72 0x20ec8048817172d 0x3fec5928dad1286)) (q (w 0x2b4295890911ae 0x1b9c7c086ef05be 0x10964b089790a1e 0x34ac3ad8e3d20dd) (w 0x2b437384250b57 0x1b9c2d544258552 0x16ac5d585608b57 0x1b9c7c089730a56))))) (q (q (q (q (w 0xaa4056896112f2 0x22b451588b3107e 0x2bc4bc42a9884a 0x217415486cd0e8a) (w 0x109445988b7107e 0x2b44b0850f0dce 0x1f6c5b1938e815f 0x1b9c7c08745280a)) (q (w 0x2b4057896112f2 0x8dc10192908553 0x36e40e342038dce 0xa5c154852b0406) (w 0x1b9c7c0850f015e 0x2be056896112f2 0x13c406c84551585 0x1c5406cc1dd09da))) (q (q (w 0x2e9c4568a2b102e 0x1d442d682df1c5a 0x71e498824506f2 0x13041d984230789) (w 0x1ee4055814d094a 0x11543c789b11032 0x77470584ed09e2 0x2e9c41f8a2b102e)) (q (w 0x372c17b88b3115a 0x1c42101c52b0a1e 0x28ac40b871501b2 0x22fc71f8c9081b3) (w 0x130476a85d30aaa 0x30f4151922f127e 0x19b40568dad04b2 0x215441d852b015e)))) (q (q (q (w 0x1b9c7c086ef036e 0x143c4bc88ad17b6 0x2ac449f425992c2 0x10c25084bf0982) (w 0x240c154c297047a 0x22b437782df04b2 0x3e0428780d91076 0x14ac05682450dce)) (q (w 0xaa206cc96112f2 0x22b43778ba105be 0x1b9c7c0850f1076 0x1d9212cc0ad12c2) (w 0xb244d887970776 0x13b42788455013a 0x1c5438881dd1bc2 0xb0412c8a2b102e))) (q (q (w 0x3e04287852b01b2 0x3664b089790dce 0x1b9c7c082031211 0x25e406c852b1e82) (w 0x14a101c9610a1e 0x13c45c58e730072 0x20fc40b885d0942 0x96645988ad116e)) (q (w 0x22fc462885d048d 0x143c4ef42478a1e 0x38b43d082588553 0x155468f837d0f26) (w 0x77470582a910ae 0x14ac28782470e2a 0x26244694247844e 0x13042628d3d1562)))))))) (q (q (q (w 0x80c14b8247097e 0x3e044bc896101b2 0x2bc33680ad0dce 0x2b43a8867e81b3) (w 0x277c45f4203815e 0x49c6bf832f0e2a 0x1b9c7c0850f0406 0x14ac84b84bf053a)) (q (w 0x25e405780ad01b2 0x6c0e3420392c2 0x364530852b0406 0x25e43738f810a1e) (w 0x2b605780ad12c2 0x4c476a8915093d 0x234c024883f102e 0x22cc45687e91192))) (q (q (w 0x37ec17b8dbb029a 0x4d2a057c6d70a1e 0x2ba06cc73701e6 0x34dc5d140af843a) (w 0x2be36b850f015e 0x26b469f919b1c11 0x14a41df80671196 0x2bc24f8ed5090e)) (q (w 0x20fc3d8885d0ef2 0x2e8445988b71172 0x1b9c0e090e90a1e 0x43fa057c17102da) (w 0x100c01488b5177e 0x1b5c4b0850f02ce 0x3ce05687370b36 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,27448066066),(2,1711496509650837601),(6,5679728347962235014382404159848468),(13,1144037462735388731),(14,224855228514332),(15,7416460412427028340857),(19,579425761230901360003201597496),(20,15704498285),(22,222656339492894),(32,1932076679291912211),(37,136904298733751),(44,17114800353),(48,93696436745360302324047897),(51,3568500364134525647802731632209790901890039833),(52,855784546662342809),(59,9445881522748464570551),(61,1785005566613209226108088841568264),(62,9335115474518916300993),(63,1139532214109118621),(64,1715994615545528441),(65,76774206005941379622183033),(67,136902620905568),(69,9297708518831586508856),(84,136902620905624),(85,1270046982769172501),(86,139654688669821),(87,2230335887619059746615260037809212653792854070),(88,1153061708313141435),(92,544992735422611485),(93,105563922063512),(95,12684845207),(97,16980582641),(98,623979815212866678310617489559),(99,131405465510039),(101,9445881522749202505911),(104,11437233557518980227103),(106,4501446939737653157913),(108,1148554810351902903),(109,1153061707843379390),(110,633897843965326329546087587999),(111,140204444623035),(113,7969822189595540005000),(116,9445818464107209818161),(118,104466155389086),(121,5213195833008801057437379638304881),(123,77078356133926475383972021),(126,8892344063958034350233),(129,1765473183786131486),(132,4683676464252116090067358319967949385237774360),(133,77078208303239563244478525),(135,8892235967670567379097),(136,130857656115370),(137,1121528263711719577),(139,9445854494003337560232),(143,9187537006782525644952),(150,5111761503278835202082469135687848),(154,4706076161820731028017767915921497),(160,14093884496543492874271),(164,1459208065743650885),(165,52178243294709244616779851701978251301),(169,7010587002960048496790),(170,100066832949305),(173,1531307442699993141),(175,140203907621051),(176,76775571254159516708028586),(178,76169411005200041977569372),(179,136905305702511),(181,1080956278068961333),(185,569490805967562205005540458569),(186,628948803854250328732078612633),(187,65289669010055928265121957),(188,208920095703165),(189,1144046259231064117),(191,72846303896839356083912868),(193,9335174021312796868760),(194,8560194579841018044569),(195,9482766001495055171697),(199,1342104577746755623),(200,77380661380305077797396649),(201,140754603065531),(202,136904701313193),(205,1139541563380555949),(207,7084387462562756493368),(210,905329640121639065),(211,106115154387097),(212,77379554359468630784417945),(214,61150978456985183217012938381191389221),(215,1121519467350155433),(216,13577312605488242360365),(220,93095553116464863448858720),(225,9408852893623184064665),(226,633901773527511777319536885920),(231,59489443462254038597257619239506214959),(232,14093884496544566485039),(234,36574175502958530512158776),(238,1720444884831944751),(239,131953275003048),(242,127558852419759),(243,127558852403371),(248,4686017992406524878904),(249,8458710684609197639916103873781784),(252,206724293140553),(254,111225344864161332294164521),(258,16711950460),(263,8670875040985277456537),(264,8892393616748611903657),(267,1062978719508291754),(268,4868357730334662672095517381918770),(276,3691814533501237318434648370978875),(277,102763159216209063045406771),(282,633902378470248627224138178743),(283,76776087826070364308807848),(292,27985420348),(295,11437233557518980341782),(297,11437553315291882373142),(298,1080995317913739438),(299,136902620930228),(305,131957100691567),(310,140204444573760),(313,5050874648898765013740788759584793),(315,279805582297433740430358683673),(321,927844889882189994),(322,1135035760232996921),(346,554657590975200573016439791675),(347,1153058409308037273),(353,15101321390),(360,72846082657525256110481568),(373,1720444884832075855),(384,22971952030670855738851356),(387,1067474620675244219),(390,9372026984762097385636),(391,869297544702107805),(393,1153060608667295931),(394,1153061708313125047),(395,8376937256927170535938553893060626),(398,633901773564549400996802396320),(400,9335174025711917113517),(403,309521884457185787114657497129),(404,63145348305825775094382988621171073045),(405,42706622003036397880591184434350710965),(410,34155733437290882011734075),(418,1720444883556589615),(423,38084041293694983679098910),(431,7261870194180952373619687216832553),(432,16711123056),(442,9371810783939551117471),(448,69787045924535445265488724573532323905),(450,1148554809747972277),(455,37783433354958737381228594),(456,77380144848953015792959657),(457,9445881522748665897143),(458,130857454854302),(459,1022571721747150181550805934121),(460,37783101322573159687004233),(461,1917051),(463,16980582512),(464,309519165960660268824035516457),(465,8781713157803040243893),(476,102762347536949624007352373),(483,140754603065569),(484,1148557009912398040),(485,130307162087580),(490,129758144331946),(492,9408879919618994905257),(498,2292184664666116030829683582632009),(499,5192893617573557325512256091717806),(502,9445818456959310561487),(504,963221927259585962169074204698),(506,6653284013773808877105283510632472),(507,14094456518576549871798),(508,1148557009912389819),(511,210565000568940),(512,111225344855152483705036847),(513,1711496509650845788),(514,72544109475045882166034568),(515,4868352776762445115386358779805832),(519,229256563482677),(527,130857655976094),(532,1139539913106489500),(534,1121523315909402817),(536,569503197567934264988563898424),(538,13826089157),(541,7084369478402897322081),(544,1693479915003781208),(545,933445177517464011873868111919),(547,38387564223372725263851599),(550,299612925157369155694870626329),(551,1720444884831838287),(553,57491585499473196371875940598980714514),(556,415984427375291628062497013816),(557,931003451290573466910753103937),(564,9335174029560677671093),(565,136904701305001),(570,42208039768052241997119226801296752792),(572,1153060608600146107),(573,29017208394613598349279262),(576,14315105791298295660616),(579,1585320401054474271),(584,77380587593332631518388400),(587,1008927826593300680),(588,1878054376833458205),(589,109961364119641),(590,12987016787981905887311),(596,421968579602586680979013588931513615056917),(597,9371765736944067092537),(600,2292184663154700357761582435213337),(601,15503794345),(604,309521886523423805695465054264),(612,10330505473189956812825),(615,7018555602186029071238789115248668),(617,596755109167304350809791520921),(618,77380144857966264375058601),(627,130875075419350869669511228),(629,106691872982036585170411545),(633,140203907727585),(638,96718234826099057001693231),(649,14316384837784073674811),(655,70730646958636097284014202),(657,1144046262788374758),(670,1148547112696815799),(671,140202833862830),(673,140204444623079),(676,2535603294399629575351016874278968),(677,140203504967873),(680,792310945099015232005712838704),(683,1148547113099731137),(686,5192893615759762686655897225527449),(687,918840438735315100),(695,210019539738721),(698,1085496718383702182),(707,1144037459111125081),(708,1076489519061459095),(710,1139534415615467691),(711,1139543212648136897),(715,9408911461311745433769),(721,1080990367828877417),(722,1693419987257458729),(723,77380587593334282598015144),(735,1139516820879220900),(743,5172611204039752899091906241626272),(744,42540184473064157056209813021739434044),(746,101167217844376),(751,13355938164705535279146),(752,8892235973167320187033),(754,77380587593328782959190185),(764,1040455223880523799),(765,1148554809949610153),(769,16980516984),(772,1148547110213738655),(773,139104127639708),(776,1139534415548391605),(777,138554573168874),(778,130857655681133),(780,1067481769648562348),(781,1058448729051570340),(783,314469414923687847578611245118),(785,1148550411030372510),(788,886399224120123071630772985897),(789,101167217827988),(793,9408852909567780593817),(795,9298230999066430906524),(796,945894393560908530392350081103),(799,38085258972482823352860702),(803,100617462030484),(806,12282306713),(816,1148554807130677429),(817,36876406944348636856074281),(819,136901345747092),(821,1153061708514451639),(824,792315781392589500881251532832),(830,1153058409979224233),(834,1153061708313231595),(836,140754603090127),(837,5172611207365295094774907828273320),(843,864790095777169465),(844,279803768576577352368455606297),(847,9445854489053589151897),(851,127558852616361),(852,61146779990770494038151042001816526881),(855,9371999958216127406176),(856,122608902725799),(857,8892375605648637223070),(866,127558852616375),(868,14093884496544566534191),(870,136904701304985),(871,8560329705424172949640),(872,1153058407294771353),(874,14462819373070820950046),(881,1860045476553252917),(884,38386973855494324139515936),(888,8892344074403931758745),(890,4612231013362907750460),(891,8670820997789681836189),(893,9445872508402115805372),(894,9445872513347166363831),(903,7951615725074544317487585599758366),(907,1044962120096473257),(909,5050891980360624239352950378913842),(913,8707921675160869470407),(917,66526963499028),(924,17047175291),(929,5192923328739000018483755089346740),(940,1117019713328840793),(944,3800475159739217780754),(945,26105888786),(946,26374324242),(947,216059135492124),(948,26642759698),(949,27179630610),(950,220457182003228),(951,224855362748446),(952,1769956439361036347),(953,5172631015614812623011286454010024),(954,3481897),(955,3514709),(956,3547457),(958,8264713368702391484504),(959,7464421968194166824600753199186017),(960,3252489),(961,213310356422684),(962,2878034374362090684444),(963,217708402933788),(964,220457316237342),(965,222656205258780),(966,1819512530419867714),(967,213860246470686),(968,140203773485214),(969,217708537167902),(970,1080966176425631797),(971,227057339220018),(972,72844901930781155104465056),(973,231455385731122),(975,3219733),(976,3252501),(978,3186967),(980,70730646512746743993172018),(982,136902688022697),(983,9408924951217490534553),(985,3514649),(986,869283249238794393),(987,342309859121004565),(988,3219739),(991,1697926886896574523),(995,2497955720034089691175046029855492606425628731),(996,1148554810352263358),(998,210015244574799),(1000,11437274092115052650534),(1001,118488824206730202412859457),(1002,3449129),(1003,1711436584052072507),(1004,111527244034444843116970020),(1006,3219755),(1007,4746653357707716682501021401595996),(1009,235303676428338),(1013,3449141),(1015,3547445),(1016,2231330007005962436526535677984806),(1018,3449143),(1021,1139547608412659838),(1022,3416379),(1024,13208377722364784074790),(1025,3219773),(1027,945879890288338208386951086135),(1028,1085498367583641769),(1034,36573252940546272940818452),(1035,3383643),(1037,33852911673072115048292418),(1038,3252549),(1041,3252551),(1045,3481929),(1046,3187019),(1048,10441334571815429300290),(1055,3449173),(1057,229256362475570),(1059,1765463286167887918),(1060,3416411),(1065,1139516821147672730),(1070,3514721),(1071,37782732185002760940683305),(1073,96722921015237595484061756),(1080,3416427),(1081,38387453542908282603651134),(1082,1121523314298626201),(1083,1139511872942481556),(1084,37783433413503882531143736),(1086,33854018603831621241389086),(1091,140203773485279),(1093,4685914399167117451317),(1094,36574175502955781330231337),(1095,633898146676441619514552549552),(1096,9150269673678358126647),(1097,15033409629),(1098,1693476617408675961),(1100,864791195288797241),(1109,1720444882952609847),(1111,37783433413506081285963832),(1112,115459500160690985425125470),(1117,3137905),(1164,37782510824073876493230105),(1174,1148554808674230425),(1197,127558852403364),(1205,9298167925029462835233),(1220,75263897313181178877247641),(1226,9372062987717371166783),(1227,1531290400269762580),(1228,112161730027669),(1229,136355549855849),(1230,7084396501100978446393),(1232,864791195288543289),(1233,1693419987928932440),(1234,123708951306390),(1235,1693419987928932408),(1236,127558852591785),(1237,36876702078740270762360882),(1239,37783433413506082359967800),(1240,215509513912350),(1241,351317057905868818),(1242,31132717844420014532444178),(1244,1720444884026351671),(1246,7748194942241286522289731227992094),(1247,2761035),(1248,3383607),(1249,3088695),(1250,36573843245363831035543590),(1252,342309858516893714),(1255,1765463285496799278),(1257,139101912670395),(1258,1139541013624758459),(1261,93695551328666912121307177),(1262,140203705983135),(1264,3481959),(1267,3894683212003595434544245743911000),(1268,1148557009375445199),(1269,140201558532283),(1270,314474553079782138634903617581),(1271,871582331471126739798226337816),(1273,77380661164111953510400169),(1274,4868347825001402462579232026386534),(1275,132507192058014),(1277,130857655943355),(1282,8301940162809554182297),(1283,112163139592373),(1285,3383655),(1286,1148554808674230455),(1287,1153060608667033781),(1291,127007083274406),(1294,314473646274547786197221392422),(1297,208915598680124),(1298,36574175493945281862893616),(1299,299614738804488120801866293303),(1300,36574064795469741308969030),(1301,3383679),(1302,38387859380285103871107127),(1303,38387896323316145659035704),(1304,1121523865061073065),(1305,3416405),(1307,13577600837514064363600),(1308,1139547609419489464),(1309,210564597612600),(1310,139101912703165),(1311,101167217803416),(1312,4612231015560856928280),(1313,623996741687014832859635843196),(1314,544986138352746516),(1315,37178933461565441149673508),(1317,9445818456959444656288),(1318,869299193969549462),(1319,210015244525630),(1320,302090618883058881350657785897),(1321,1148524020402397338),(1322,140754200363209),(1324,3416445),(1325,3121529),(1326,1121520015763841193),(1329,1139547610426122409),(1330,4612194984016065863753),(1333,1139547608412856473),(1334,207266129920050),(1335,1139515171880214682),(1338,1720444884831821886),(1339,1121515067961417897),(1341,3449209),(1342,1144019870682701883),(1346,1153060609002537121),(1347,3416373),(1348,1153058408301600949),(1349,229255355883570),(1351,1153058408301519029),(1352,14093884496544164077630),(1354,113262516822174),(1356,1148548761762881719),(1357,130857454854345),(1358,140203236532417),(1359,140754603008207),(1360,1148521271623344282),(1361,8855509139650751422569),(1363,3121493),(1364,1148524020133961878),(1365,139104396091548),(1366,1153061707239268559),(1367,945858734049574475071367364702),(1370,140203907621071),(1371,1121523865061089461),(1372,106389936747113295601279008),(1373,869297544769216676),(1374,77380587570810234462486708),(1375,77380144655277889508679840),(1377,23576414949485369715179550),(1379,14093884496543291547703),(1381,1148554810352296158),(1383,4686036005156035461182),(1387,767594764003532456677125578802),(1388,544992735422611476),(1389,127005942538390),(1390,131405465313438),(1393,1013428677307342998),(1394,38387896323311197252943934),(1398,1693419986250899511),(1400,1720444883153985591),(1401,76473450290568017609162921),(1402,1148550411634417830),(1403,140202833617086),(1404,1139516820946329748),(1407,594269556538388465365521072288),(1408,66527433433161),(1411,131954818482281),(1412,1810629),(1414,113261980008599),(1415,132506722296015),(1416,139103993340097),(1417,869299193969451174),(1419,70126220762173494508462216),(1420,14093884489946221781051),(1421,481926394767704082),(1423,14093884491596093153335),(1425,11363464597822077575193),(1426,14020088513049064382517),(1427,207264116572180),(1428,209463139827732),(1430,1693419986250801177),(1431,1040435979809530006),(1432,11363739320698083385380),(1433,128106460676233),(1435,5192891128091365998975964708921504),(1436,11437274093764252966934),(1437,13024536324312258289752),(1438,3763433053903607095314),(1440,101167217803325),(1441,9408911463510298902678),(1442,11437274092114985525270),(1447,11437274092115052650518),(1448,13208440772759567261766),(1449,9445881510651688919214),(1450,1148557009375559868),(1452,130857387475127),(1453,1153058409375244457),(1454,139104059367485),(1455,999912930219860118),(1456,140754602934383),(1458,1720444884228071518),(1462,38387859366772102945759273),(1463,1153058407294869673),(1464,77380661380308926557708457),(1465,206716306726937),(1466,1013416031312617608),(1467,544992735690924057),(1469,1121499673456353428),(1470,210562651455556),(1471,3449191),(1472,4685954937063872184382),(1474,12987016787982040137801),(1475,108202919607636519910039593),(1476,633901773527696446895229976756),(1477,12986944728738600329241),(1478,136904768561336),(1479,4464621025928227291209),(1480,206716307046497),(1481,140754199945369),(1482,1878069771607146520),(1484,9408920470160737034395),(1485,13208377722364784074822),(1488,14020390289414376366172),(1489,309521885637935054162676383776),(1492,123156108107928),(1494,140204444229785),(1496,1148557008100139191),(1497,14130642861308592717856),(1499,209465086115928),(1500,1720444884026400827),(1501,186927178063925),(1502,544992735691210820),(1503,3481969),(1506,130857454854313),(1507,628949710917721023873827979302),(1508,38387896323316145659297880),(1509,4686017990757257584728),(1510,1148557009375518942),(1511,520002968621345585395026196775939697213495),(1512,1720444884026744894),(1513,38387453524891683191767091),(1515,93701122830846773298651174),(1521,1148554810352271576),(1522,1153061706165346478),(1523,1153061706165313710),(1524,5050896939074835277101228904095893),(1525,309521886228221842476975431721),(1527,1148548762366894263),(1528,139103322218668),(1529,102266795630643),(1532,208915598770268),(1533,4464580473187998277668),(1534,1153061708514156719),(1536,126941823295046977894154269),(1537,131957302050973),(1538,127006345191574),(1540,115459500160690985425125486),(1542,1693485414709403736),(1543,72544183289037726044979325),(1544,3121521),(1545,309521886228302930912586727472),(1546,8892402623947866644649),(1547,1008910231185637528),(1549,129205368488123),(1551,572011035054530615),(1552,1711436586065690721),(1553,208915598770273),(1555,104466222637223),(1556,1139547610761666747),(1557,1058450378654703791),(1558,61150775632890960347224978942094360623),(1559,4686036004055584063548),(1561,77379997207428838781845688),(1564,14093884496543492792351),(1565,11437481256048577101871),(1569,1139539911093215405),(1570,132507057873052),(1571,132507192090782),(1572,77380144799411771899748512),(1574,633893309792395881202069209262),(1575,140754603065503),(1576,209465085984824),(1580,77378373745326615895974041),(1582,129208120107174),(1584,633901773527655913400682586284),(1585,72544183289037725239320636),(1586,520014602124716410713876761506771750051868),(1588,9187536997986432622744),(1589,1720444885033402430),(1590,1148554810351870127),(1593,819747501359702073),(1594,34155733437280435375947804),(1596,130857655845051),(1599,17114587310),(1600,11437260581316170539046),(1601,14094177265709348806750),(1602,105565599555647),(1604,309521885453314471244692078612),(1605,32039412254177979615526942),(1606,139104395993275),(1608,22971951954095916701679640),(1609,38387896219722906318856245),(1610,7342534368047629709015020678135826),(1612,342313158729809938),(1614,1153061707440439470),(1615,1878070870179012661),(1616,34155954726159423440871465),(1617,1153061708111814839),(1623,1148557008972816567),(1624,1387139475112755219),(1625,11437553315291949621270),(1627,130857723322535),(1629,945892580172179104599559045151),(1630,14093884496543895527471),(1633,314466089898014509988858830907),(1635,14093884496544566616111),(1637,96718234970215894344867865),(1638,49187399129987718734583328971937882120),(1639,11363487112521276825641),(1640,4464526445385699532825),(1641,104465954168985),(1642,29017208394613598349262876),(1644,123158725328985),(1645,4612231007312573562933),(1646,12986944728738331992137),(1647,38387896323314496458965048),(1648,4612231002364569690137),(1649,229255355588658),(1650,109962438058089),(1651,77380624522849024589308001),(1652,4575283480918569091100),(1654,11363739317399145783337),(1655,1040455222470893721),(1656,216060545179692),(1657,8855473106448706035808),(1659,14093884491596361588791),(1660,3858478138927955857347893374116950242100477973),(1661,9445872508402115453085),(1662,152287595315230),(1663,1121520016770474167),(1666,732891938021731965830582026265),(1667,1121523314298626200),(1668,342297763620626460),(1669,11363487114170745634845),(1670,1715938534546440266),(1671,139101174407337),(1672,1153058409308299417),(1673,140754200043544),(1675,12483289211),(1676,140754200355017),(1677,111228554611142606174617697),(1678,206716306989112),(1679,945892580172179104599559045199),(1682,2454411745985593241608544183369756),(1683,4464526445385699729427),(1684,1878068119453851698),(1685,140754199961753),(1686,1144019870952112191),(1687,113262651236535),(1690,132507124949193),(1693,77379554359468630448930969),(1695,1531274456746860563),(1697,4132561623149539852316),(1698,77380144848956864553558189),(1700,29017097570010325697396760),(1701,1148554810351870121),(1702,4686035980413735182361),(1703,37782510824075525962006553),(1704,1008921229322182856),(1706,1693419986854805529),(1707,1139534415615500477),(1709,7261870195087868099257893942386729),(1710,126941897095547263807578165),(1711,130857454583910),(1712,106390158035979637336055839),(1713,104465954169007),(1716,1558298803692855325),(1717,131407411994782),(1720,6490995062655264653233702880919577),(1721,106389641527148872808988749),(1722,1040440928283123895),(1723,92367097372725),(1724,1720444882952659003),(1725,118788325313792732328960025),(1726,2892123),(1727,1121500773102297254),(1728,1252017190694215701),(1729,136905171460297),(1730,554662426678488026637833257096),(1732,131956831412335),(1734,111225344864159682557222981),(1737,29319255323512129057988617),(1740,77379554481075717200683161),(1741,14020088513050473570349),(1743,1711436584387567645),(1745,1148521271623344298),(1746,11363640238757300838436),(1747,127006345191577),(1748,111225640025578958186094633),(1750,186923486715929),(1752,139101912670389),(1756,136902688047273),(1758,96718234826097957422948393),(1759,93697912804647270592471090),(1761,140754199847065),(1763,136904298733749),(1765,14020097521897586565173),(1766,132506923622601),(1767,93696436785893249061896230),(1768,37783433413497285192982581),(1769,1062978720179380399),(1770,945879886451073128450752921647),(1772,14093884496544566878287),(1773,62642161486027617442526184440708210751),(1775,11806208975238511067165),(1776,1720444883153936415),(1779,869299194237984938),(1780,1139516821349032106),(1783,1711436586065731661),(1784,1153060608600187061),(1785,856739740957185907423682199573),(1786,945879886451073128450752921631),(1787,990456608013120811179582914581),(1789,208915598417973),(1790,4612122903328927924249),(1791,140754603008187),(1792,8892344059559786389657),(1793,1720444884228071486),(1795,76473450484245342916714665),(1796,22972025781609006702493714),(1797,1720444884831707167),(1798,596759038729724008855957414057),(1799,9372022455321329320094),(1800,206716306792504),(1801,945879886451073164184880848927),(1802,37783433413503882262650909),(1804,1058448729051619482),(1805,631425591512823191469131563198),(1806,945873237359065269981128433692),(1807,792374714829109685930913316909),(1808,96717644530285398955630619),(1809,111225344864155832655814697),(1811,186925366050836),(1813,208915598639164),(1814,25502392380),(1816,1139513522209980564),(1818,93696437056135065898508341),(1821,1044962119492493478),(1822,106115422937241),(1824,38387859321727860334854199),(1825,1148550411634352315),(1828,1720444883825385534),(1829,140200014823583),(1830,1711436586065240093),(1832,1139541563380416668),(1833,10470252695),(1834,1148557009375576254),(1835,140754603040999),(1836,140202833617079),(1838,104465954168991),(1842,1040437629345521833),(1843,1148557009039925429),(1844,139104932552885),(1846,1080969476370210990),(1847,4501550546721224458290),(1848,34155032438498081972142108),(1849,12986944728738331893789),(1850,72846082585455016682127541),(1851,4132561623149070090268),(1852,72846082657525255842046112),(1853,815235652106133543),(1854,1148554809680863401),(1855,1153061708312879279),(1856,1153061707843117231),(1858,1153061707239137439),(1860,140204712976577),(1861,132506654941367),(1862,132506654728361),(1863,1153060608600146101),(1864,36876702078740269755727922),(1865,127005875413145),(1866,132506655137993),(1868,927847638392807577),(1870,15906611389),(1871,101167217844285),(1872,1121523315305259177),(1873,101167217827992),(1875,129758144315579),(1877,1139515171880214698),(1881,2877935295170020171806),(1882,39880734410662000788363148369993359385),(1884,11806407135271785529389),(1885,1139543211641413813),(1887,1693419987928809545),(1888,846776246755098776),(1889,1711436585125814331),(1890,127558852591727),(1891,14093884498193162944559),(1892,1040437629546848425),(1893,14093884498193833975855),(1895,940939010721994268072789917788),(1896,111225787599531549473120301),(1897,93696215424967663082061846),(1898,1531292598688915529),(1900,113945870734172119932272669),(1901,1153060609002922204),(1902,1044936280432255112),(1904,12986998773583127879712),(1906,1531292597682012185),(1907,1711437685778645089),(1909,72846303896839356889243814),(1910,1148557007965921461),(1912,104465954169001),(1913,130857723322555),(1914,1139540462862295221),(1915,89464347849000257130405926),(1916,14093884496543895789647),(1918,1387141674270367769),(1919,4686036011203349454904),(1920,100617462005913),(1921,1148520721666203814),(1923,12987079853770187407440),(1926,11437553315291949621286),(1927,1720480069539807342),(1928,1153060607593291963),(1930,1148547113099509926),(1931,12987408609945915736156),(1932,1835101),(1933,140201558532279),(1935,1080994766009639021),(1936,1044953874296258696),(1937,8855513644349823500479),(1940,140754603040975),(1943,1121499123834806441),(1944,131956429430987),(1947,7084410014100092207255),(1949,4612235516962132426802),(1950,102266796671027),(1951,1022576859977044981695816368158),(1954,38387896273768302816772146),(1955,1860056472474886203),(1956,8560329682882372378760),(1957,869299193969500329),(1967,1878068121735553074),(1969,96718677764131257546375213),(1970,229254751543351),(1971,72846562344937564031951017),(1974,16040845503),(1975,208915733127276),(1978,13691871431),(1980,1153060608599826555),(1981,1523835),(1982,129205234262170),(1984,17047715963),(1985,810731503931039785),(1987,1148539963388158127),(1988,309521886228302930912586989648),(1989,41875712499088505114230340013595000920),(1990,140203236516023),(1993,136905372737737),(1995,77380661308242535017529496),(1996,633897843965326329546490314912),(1997,8486511180289757937703),(1999,206716307120201),(2000,140754602672223),(2001,140200014897302),(2004,104465886945433),(2006,36876702119277616217653298),(2007,302093943761104214908331319349),(2008,13872496541113814360117),(2010,32946032777861764011687964),(2011,126455112474729),(2012,7748194942241286634894014892326942),(2013,869297544769233062),(2014,1148544912465576102),(2019,36574175444388093037453337),(2020,864791194214801465),(2021,140204712927422),(2023,77380440014875341092094105),(2024,130857655943335),(2026,190223900819482),(2028,1121499673456255129),(2029,995399983871516829),(2033,631425591512845717163984273591),(2035,1148519072331587750),(2036,1080961229026295973),(2037,229256563884129),(2038,855784546662473897),(2040,70125667467947571359842456),(2041,1080947481573720153),(2044,140203236253879),(2046,1040435979809628329),(2051,1085494516742807721),(2052,869298094726373530),(2054,106115154362527),(2056,113262516986039),(2057,1040440928148873399),(2058,96718677547956825762471968),(2059,109961364316249),(2060,8560262142083645120710),(2061,1468216364308684869),(2062,3800358080992715718674),(2066,869299193969426585),(2067,1153061707440382105),(2068,140203236507831),(2069,17114652855),(2071,1148557009375518945),(2072,1693419987324641335),(2073,1148547113099706558),(2074,15238762572215923261499),(2076,918840439003775129),(2077,139104395993269),(2079,9445602261084432310432),(2081,7140101456227233525095251621126152),(2082,13872496535614242856985),(2085,102815747006615),(2086,32946217245302501107204124),(2087,51509674117993261889267651377434443794),(2088,127007083389097),(2090,15705358435),(2091,136901815607465),(2093,128658296529007),(2097,4464621031426389106729),(2100,14093884486097931083823),(2103,1144037463138140328),(2107,129758144225455),(2108,70730646814520908402647144),(2110,927844338716934302),(2111,138554573144173),(2113,12483723315),(2114,105564391481393),(2115,105565196886077),(2116,1135019818925662394),(2117,15033376857),(2120,9335137999663073337517),(2121,1531274456746860573),(2122,846776247090618516),(2124,100067638714425),(2125,932350688801276086),(2126,594281949503941177944468070452),(2127,94905178138070439944429594),(2130,100065759666233),(2133,1139547609419489463),(2134,76166828186270557582884920),(2135,1071985367463542883),(2136,96720264238191180576677943),(2138,869298094457921684),(2139,1711473424000327772),(2141,140754602959023),(2143,121508182917277),(2145,15828207197297186685020),(2149,1008898683628625960),(2152,1080992568865448047),(2153,105565600006207),(2157,136354475475033),(2160,1153060608600187067),(2161,129758144315565),(2162,1071986469458526366),(2164,864793395117137981),(2165,1144046262788341919),(2166,4612235516962065334346),(2167,945858734049547451274579886174),(2169,100064081485887),(2170,8264970106869923430552),(2172,55010737027982589581557819),(2174,15704998011),(2175,111228259710937055728861288),(2176,93998483759847569669636138),(2177,633893007081312119729128022171),(2178,1589876234061324380),(2180,103366375415977),(2181,767580859659038056000489144342),(2182,8486367067297953923135),(2183,72544183090872744565268586),(2185,115459500160689885913399348),(2190,8486502191784751857814),(2194,8486367065097252626491),(2197,1040435979876753583),(2198,1144046259231162536),(2203,129205368479898),(2205,12215287859),(2208,1040444776170946718),(2210,38387859380285103871344696),(2212,13872816333525359730792),(2216,1144028117692047546),(2219,13422764121),(2220,123158725075033),(2221,1693476618616381544),(2222,14094177263506634522718),(2223,12987079847173117673545),(2224,13909709822769539006558),(2225,8634112156673470488634),(2228,72844901930781155238682784),(2229,13423018073),(2230,77380144655277889911382176),(2232,139654084771951),(2235,37783433413503882531373116),(2237,1724984222882439260),(2241,8892344075503913148569),(2247,756688308402659385),(2248,927847638459932822),(2249,74960485199097861758058647),(2250,9445818456959444811977),(2251,9445872506202152771771),(2252,8892344075503443386521),(2253,1531277205525930013),(2254,7416487440072240963742),(2255,1139540462862434485),(2256,113262651236539),(2257,77379554359467530467483801),(2258,72846082535912671397879968),(2259,900825486711267392),(2262,96718529974004236287385648),(2264,846777347407585433),(2266,114857250887196314448920600),(2267,572025879401267220),(2268,129205166981284),(2269,10201538649),(2270,206718387560552),(2271,8486367063999016386617),(2274,1711491016589525117),(2276,11437846116895210397755),(2277,1711473424000327788),(2279,14020390286112150470748),(2280,8377521568252343102305206356336663),(2281,1878068121399943223),(2283,38387896201692564219666454),(2285,7969853728537095381128),(2288,1080995317913796767),(2290,105565196853305),(2291,98964167204921),(2293,6641512480203614920756),(2299,218259971137554),(2302,12482699315),(2304,14094177265705657655399),(2305,1153058408905482393),(2310,1148554808674230453),(2311,139654083764327),(2315,1067456478129332397),(2318,9371954901326583201944),(2320,126457260343401),(2323,1121515067961319577),(2324,136904768299161),(2325,10403119253),(2330,1153058409375260853),(2334,1080990367829262441),(2336,136904768422041),(2338,10201342041),(2339,136904768397465),(2340,1148557009375445175),(2343,631421964144874860446074871944),(2344,1139516820879220884),(2347,50779053851881583403262005),(2351,1535796200598241372),(2353,9445854480807251943593),(2355,37783433354953788840402997),(2356,129205166530623),(2357,14094370921039390523486),(2358,136902687924377),(2359,111225344864161882050142255),(2363,500914421684384457403976454189630320001052),(2364,96718234826095758131191840),(2365,9445854494552690458713),(2367,76171182126845788119433276),(2368,1148554810351853737),(2375,1121515067961434281),(2377,213308208906277),(2378,628948803854290864427461148841),(2379,15533023303458694168679),(2380,2804229396314603225116),(2384,767592345856569750032133455968),(2386,1387138925356941337),(2387,138554573168797),(2390,4868357730334662487447935545491511),(2395,111225344864161881983033385),(2396,109412288176133265261649962),(2397,72846082535912671599263897),(2398,1387192252140806197),(2400,10200981525),(2403,127558852665510),(2404,1044962120969011358),(2405,76775645036654204835971270),(2406,1139547609687924923),(2408,1044962120968954014),(2409,103366643785882),(2410,127007486206135),(2412,1085498367852109997),(2415,103366643720346),(2416,846779545357058197),(2424,37783433282878050377572372),(2430,83569393803297),(2431,96717644530288698296041501),(2433,100066833408057),(2434,136352864542825),(2435,13909926024145867178022),(2436,72544183288998688281264166),(2437,279803768207655981692475416604),(2439,109959283810407),(2440,89466598545432033873960998),(2443,1693437030895910965),(2445,1693479915003781176),(2447,1697915889967915061),(2448,1697980217707413629),(2449,126457259958377),(2450,2292152470063406320357208804802588),(2451,136901614280728),(2453,8855473106448303333472),(2454,105561236906039),(2455,105565331071033),(2456,1693459025222377560),(2457,1008908579233275962),(2458,136355549610089),(2459,136355549347945),(2460,7379562404181669642273),(2461,279808000517944802415974006812),(2462,111225344864161332294328365),(2463,105564391546937),(2464,1878101112252219490),(2465,1144028117692047542),(2467,1153061708514123951),(2468,7084306412612870471737),(2469,1153061707239088311),(2472,1724945184246472759),(2474,77682892826165798889537686),(2476,130857655976106),(2479,2804202370317785858069),(2480,9445809449759787311264),(2481,77380587521268441148924064),(2483,2064477),(2485,9445881507354093748432),(2489,136905372795105),(2492,886440030384639507981885308966),(2494,186933888876564),(2495,76775607953990680858509482),(2496,136905372786913),(2497,12175328522440708546626),(2498,1153060609002528949),(2499,856754248177764807707631722515),(2501,633893310382795284248077254808),(2503,1121523313560445109),(2504,1531274456746663961),(2505,129758144356522),(2506,1693419986854879287),(2509,1040453574210429078),(2510,1040455223880523926),(2512,72846082639502610794053768),(2514,8892344063958369771673),(2515,4612235524109360398392),(2517,106389641527147772022104089),(2518,1080994215583162542),(2521,106398016348958336945422413),(2523,1720444883153985595),(2525,140754603040961),(2526,140204444573889),(2528,15237857384426896105564),(2530,101167351930943),(2532,1139547609419489461),(2533,9445881497456609804470),(2534,93094372344633632368271410),(2535,1153060608600187068),(2542,140203907670217),(2546,104465887043737),(2550,76472860044298904206246048),(2552,1085496718316200105),(2553,1693453525650972760),(2554,210015244632158),(2556,1139516820879220905),(2557,9371765728147974070329),(2560,869298094726267039),(2561,15033426015),(2564,1148547113099542726),(2566,111228259710937055728828496),(2569,136904701190297),(2573,4888650045273935996549749370355880),(2574,140754603040951),(2578,229256698241132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ccc5a1871d0979 0x3cc1078be90122 0x1384496806d24da 0x1cdc4b982a32482) (w 0x2622079c0ad1a56 0x138449680f30c9a 0x22cc61040f3815a 0x2584287815b107e)) (q (w 0x166c68d41318dae 0x427445a9235177e 0x59c09889730806 0x3cc36b89610a1e) (w 0x2b4a0e802909ba 0x31b43448be68263 0x2ba098c0ad0262 0xe644a940af8d2e))) (q (q (w 0x4c35f924e829b 0x1cdc39d80f309ba 0x5b605681310d86 0x21143bc908710c5) (w 0x24244b0850f02b6 0x42c1958c6282e3 0x5b40b881c19286 0x4c439b873b0d86)) (q (w 0x4c607980ad0dce 0x3cc2e38ab702e1 0x5b60568131141a 0x20fc25080430c8d) (w 0x143c0858e2d1166 0x37ea085c0ad12c2 0x42c484815b154e 0x143c24d894302da)))) (q (q (q (w 0x4c450680f312c2 0x1b5c8e7410b815a 0xa5c0e08a8e82db 0x1b9c085928f02e2) (w 0x2b40988a0d01e6 0x2a3c05789308217 0x2f8c06c85bd24f6 0x28340858d4b0e6e)) (q (w 0x2b44b080f30262 0x2fbc81940af848a 0x3fe49c740d98ca6 0x2b481480ae81e7) (w 0x2be05780ad1f1a 0x1f1a085c0290efd 0x2e4c0148167160e 0x25cc36b89311cae))) (q (q (w 0xadc68880ad1bfe 0x2f8a098c0ad175a 0x2b409885b109c2 0x30442cd810a8263) (w 0x42e2dc81670806 0x5c64a98e2311e1 0x5b416f85f10745 0x1b5c2878e2d0dd6)) (q (w 0x394c31b8f7c8383 0x3bcc95381230126 0x48c85889308247 0x70445c8779123e) (w 0x250c00a91db0216 0x1b9c2dc86c10d7e 0x2bc36b89610a1e 0x1cdc4b9871f0e76))))) (q (q (q (q (w 0x4d62091c0ad0262 0x71e2c9812b07ba 0xa40a642038b22 0x30440b8414d960e) (w 0x80c0b389430806 0x1cec36b89610a1e 0x4c439b89730e3e 0x48c9148123015a)) (q (w 0x2b4098871f1b06 0x59c0a689608247 0x4420a6d2290cda 0x194c8198c7f03ce) (w 0x5360568123029a 0x70429390c3116d 0x1b0408586532066 0x143c098873b029a))) (q (q (w 0x19b409180ad0dae 0x1f244b9410b92c2 0x42e09180ad0216 0x1dca091c73b0d3d) (w 0x13a45f181230966 0x2b408588750b6e 0xf6c39b84068217 0x48e2db8d1909ba)) (q (w 0x22d44b98bbf0efd 0x143c0148b070806 0x395c098c1670dae 0x44091854312c2) (w 0x53605680af0216 0x79e05686530405 0x121c31f92fd24f1 0x21743bc8171093a)))) (q (q (q (w 0x22d445b88b9177e 0x143c4a1891f0382 0x25cc2e688990936 0x258432981e70d82) (w 0x48c2a185770e12 0x2b4057810b0022 0x25842a18131029a 0x2bc08580110246)) (q (w 0x1cec3924123815a 0x4c47408c7e8263 0x197c5a941318e76 0x48c39d81310cba) (w 0x16e43534123815a 0x10ec1568f488263 0x16e409880131cfa 0x2bc05689610246))) (q (q (w 0xecc94c410b8216 0xa2091cdef09da 0x24c417686f304da 0x1e6c4598b2501be) (w 0x2b436b89610a1e 0x1bcc2068d0c8263 0x7a487485f10bde 0x31fc0c986850e4e)) (q (w 0x4ef456586430a4e 0x53639b86d720aa 0x53409880df17e5 0x2bc05689610a1e) (w 0x25ba098c9090216 0x196c5f2414d8216 0x250c65089310326 0x25c49de8f29210e)))))) (q (q (q (q (q (w 0x44ec47889730cc6 0x2bc05686d7123e 0x10ea0b8c14d0262 0x258426e92630da2) (w 0x10ea0e0c171015e 0x29944b893bd1b86 0x5c40e0895312e6 0x2bc0568961029a)) (q (w 0x19412741318262 0x1e9c294852d1362 0x1945a280aa829b 0x34419d901482e3) (w 0x1eec0a684f102e2 0x15c43b287690f4e 0x1fd43cd88170ef2 0x22cc45688b90092))) (q (q (w 0x5b413492f11bfa 0x25bc48f913b1286 0x4c439d86d70a1e 0x2b4057810b1212) (w 0xa487c413192c2 0x1b5c4b0850f20aa 0x37c498810b015e 0x353c4a1414d815a)) (q (w 0x2264393832f11ae 0x24c40a693bd0c86 0x2bc4b080df1726 0x2b409892810e6e) (w 0x53697e894281bf 0x2740b6c3b31931 0x205c24f84ed09e2 0x471445988ad107e)))) (q (q (q (w 0x44145c2855308fa 0x24c44b086d70a1e 0x8842f9838e82e3 0x70648d895512ae) (w 0x13740e0802907c9 0xe1490681670b36 0x1b5c2878171277a 0x4c408580af015a)) (q (w 0x5c6498896101be 0x25bc48f885f11e1 0x25520e0d2271286 0xbbc60981c10206) (w 0x1e7c3c7876d03ee 0x1294029879d0f46 0x42c057850f02da 0x22cc41f920d044e))) (q (q (w 0x2b436b89611842 0x70609892470b36 0x79e22584551f11 0x19ec02981d319f9) (w 0x108c23e84a51f12 0x79c0e0850f03ce 0x4c411392470b36 0x5c426284c1097e)) (q (w 0x2efc459883f21da 0x26c04e8d69116a 0x3084456881709e2 0x24c436b89610a1e) (w 0x29dc1d088c88383 0x70424d88cd11a2 0x131449880af0a1e 0x5c425f920d12c2))))) (q (q (q (q (w 0x12920e0c131015a 0x1e8c40e80530292 0x35a404e876d0f0e 0x20fc40b84ed09e2) (w 0x17f485b88b3115a 0x131490681c10bfe 0x24c40b884bf0982 0x89c05686d70a1e)) (q (w 0x250a0a4c9610262 0x4c40a480ad0cc2 0x2c71084ce82e3 0x5bc27886771da2) (w 0x2efc40b87790c3a 0x22e4096883f0faa 0x49fc45988b5115a 0x1b5c28786e70dde))) (q (q (w 0x50c13890850582 0x2e48f896f11e2 0x1c844f58e5316bd 0x8ec09482d705b6) (w 0x489c00582df1fb2 0x42c057896112a6 0x524056866101be 0x166c1578b9309c2)) (q (w 0x2e0b88131248e 0x1b9c2608b3b1709 0x4b40b3416f8a1e 0x5bc005412d8c3a) (w 0x235c0988961055e 0x239c13b891a8017 0x10c1948b7b1242 0x1de416f84a1093e)))) (q (q (q (w 0x2e8c41f8a591092 0x41c42c885710c2 0x2bc36b850f1716 0x2c26281310216) (w 0x2b4330894312c2 0x127a0a4c1310292 0x212417d82f90246 0x215c5d1883f14b2)) (q (w 0x5c45c5810710b2 0x2c262814907c2 0x2e4b086d70a1e 0x1b5c2878def08a5) (w 0x1db40b68df68247 0x22dc42e855b08fa 0x48e36b850f0246 0x156c63a9279123d))) (q (q (w 0x21240a4c77910ae 0x127c023812310a2 0x2c296850f0942 0xbe417d82e707c2) (w 0x1cc44c8961020e 0x29dc056920d015e 0x522091c4dd0262 0x226409188451466)) (q (w 0x2bc2878073020e 0x2c53b89610a5a 0x4c405684dd241a 0xd7a091c2f905f6) (w 0x25bc48f88f10672 0x5262ad86730cde 0x247c0968d5b11e1 0x5241be838312de))))))) (q (q (q (q (q (q (w 0x1bac6f787830f1e 0x282c4e088571166 0x1b9c41d8a33107e 0x42c05786d70a1e) (w 0x2c296852901be 0x4c426e8a7712c2 0xb9c49882f905f6 0x10c993823c8293)) (q (w 0x143c09181490942 0x48e09882df12c2 0x8ec33c812f0fb1 0x153446b812d055e) (w 0x16849069085098a 0x25bc53b88f10286 0x9c409184dd123e 0x2584373891f11e2))) (q (q (w 0x24c426e82df14ee 0x4c406f800b05ce 0x48e05680af0216 0x421447882710719) (w 0x22e43bc854f123e 0x4b628786d70dde 0x9c40a19311047d 0x421447882af0b42)) (q (w 0x10c431896f123e 0x42c057812d0942 0x48340058a7701be 0x1de43ea813109ba) (w 0x1bbc459883f1172 0x143c05686d70246 0x1374906894312c2 0x254a005c131015a)))) (q (q (q (w 0x25bc4b0800b14ca 0x22e2091c9710216 0x31a416f86ef09ce 0x235c48f89191262) (w 0x250c2e392471132 0x42c05786d70a1e 0x2c4b080df0262 0x2b60568123277a)) (q (w 0xb7c0218b290ddd 0x1b5c28790570cce 0x13044b08131015a 0x2e005895312c2) (w 0x2e00580df12e5 0x16453b8f93046d 0xb7c60d40ad89c6 0xcbc689804f1912))) (q (q (w 0x50c0b28a1d0ea6 0x2b42828f810c4e 0x1644bc821b0dce 0x23c44b7826b0016) (w 0x2b4484891f12e6 0x1202057c6e70016 0x1f343c786790bfa 0xd0419f85a1256e)) (q (w 0x8045f5896f241e 0x28ac45a8bbf11e2 0x250c4b98dcb115a 0x151c48480af0096) (w 0xf8402c8f8112f2 0x1b9c00580ad0a0a 0x19546778adc8097 0x2e3454d85950572))))) (q (q (q (q (w 0x16dc1ed842d0d8a 0x1b9c00580ad0096 0x3c840448ae28097 0x1b145c692cb0572) (w 0x1642db83db085a 0x499c48f408989c6 0x242482a8c0f19fe 0x3e0402580290112)) (q (w 0x2b428284e300b2 0x247a025c6e70016 0x1fac947926d257a 0x250c6e582f71166) (w 0x25e40258a5d1212 0x2b428284e300b2 0x2c7c986e70016 0x22653b82368097))) (q (q (w 0x2240258a5d2259 0x1b9c005805909c6 0x25e46a68942815b 0x489c46b800b00b2) (w 0x12c056893102f6 0x2424005805909c6 0x2c02c84e30112 0x12e0058f930dce)) (q (w 0x2260058547010e 0xd424685372305 0x107c29387de815b 0xcc03883df097a) (w 0x25e426c8a8f005e 0x12c37380591f02 0x4e04282874f2406 0x2c6e380890016)))) (q (q (q (w 0x1a1c9c540af8112 0x149c26c93731b8e 0x100c4568a2b0e22 0xbc057861d188e) (w 0x1b9c02c8f8112f2 0x2c3a785052406 0x14dc9c540af8112 0x39488e40df806a)) (q (w 0x37c018853b0ad6 0x4e043a792030096 0xc605780890016 0x100c16f8c69216d) (w 0x3e0445980e59c5a 0x14143a792030dce 0x42e044800b00b2 0x1dbc43f92970c79))) (q (q (w 0x2243a7867d0cda 0xa42e6810b0016 0x251419389208247 0x18ec0e981d711e6) (w 0x1647c089790246 0x1d3c33e93810dce 0x302449880890016 0x1b9c7c0897914ea)) (q (w 0x45ec00580591a5a 0x1d3c9018029023e 0x48e044800b0a0a 0x93402d87230979) (w 0x247c11087a90442 0x1b9c7c089311a5a 0x1b2c13385050096 0x48c3fa853b0d1e)))))) (q (q (q (q (q (w 0xd406786c70216 0xc424980af091a 0x2249c0874f151e 0x41e2057c00b00b2) (w 0xc424980af023e 0x480c02c8979151e 0x1d3c33e93812442 0x136402580890016)) (q (w 0x2240058dc70016 0xde01b824c8063 0x1b9c02c8f8101c9 0x12c018800b0226) (w 0x3332057c5050112 0x3d8c3e5862f067a 0x3b943b289ed1da2 0x23c48428289000e))) (q (q (w 0x25cc4a18953160e 0x331c7688784819f 0x166c90787cd1c16 0x33c7508a3112de) (w 0x3b541df8047009a 0x45ac46b849f26fa 0x1de44a9894312e6 0x20fc3ea8bbf1456)) (q (w 0x22cc45a88ad1172 0x3e044bc8505015e 0x44c26c86e700b2 0x22402580310016) (w 0x2e00580891b8e 0xc670587cd0f1d 0x12e1d286950751 0x125473c909117e1)))) (q (q (q (w 0x12346978e748113 0x32ea057c2910926 0x229442e889b1456 0x3961588c58819f) (w 0x42e208850309d9 0x2bfa089c21b049d 0xc141a883a90eaa 0x341208fc11d052a)) (q (w 0x34c1c64123851e 0x51c2c040d3870e 0x16745fd8da5039e 0x228c4f0889d150e) (w 0x4b64d388a70ef2 0x4c60a283390495 0x4a620a3c1b71ced 0x463c9a440018002))) (q (q (w 0x1a245fe8be48293 0x5b63dc80aa82cb 0x119c2f582d50e01 0xd4327860513d2) (w 0x41320b7c36b06d2 0x154c37586ef18ca 0x216445988c11802 0x13fc5c741718da6)) (q (w 0x210c112831682f7 0x33c08441c18dc2 0x10ac3b3410994f6 0x6d633c8677036a) (w 0x8d4394865f0a7d 0x75e3998caf0162 0x386416b80bf04c9 0xc020f3c1eb03de))))) (q (q (q (q (w 0x281400f41e9816e 0x80e2ce8bce83ef 0x4aea11bc33b1361 0x2ea48b442478426) (w 0x93e5db8e2a849b 0x281a12cc01516e9 0x72430c426b8b9e 0x1d345888a0f0c22)) (q (w 0x84c15283a684db 0xe9c08d855e84e3 0x9de3a68a3d27da 0x32cc030805f1369) (w 0x1d54624807c80c3 0xeac7b68568853b 0x2aac51e851d0236 0x1a0434187550c1e))) (q (q (w 0x2fe05f82dc8547 0x48ac71842a98506 0x2ce215bc29514de 0x2f471842d58bf2) (w 0x68c62e8282817b 0x40742bf42ed82ba 0x1aac356821f198e 0x80409942f78c4e)) (q (w 0x2d43b1838d0f8a 0x87c56c8a45077e 0xbd46858051102a 0x1de444e8a87002e) (w 0x131c14086b7114e 0x2d619a8cca802f 0x4ce23790eb0a89 0x368c54c81a118fd)))) (q (q (q (w 0xc9e0d19392862f 0x43d2194c29104b9 0x4f9452683a500de 0x3a14311432b8522) (w 0x194473f43358e7e 0xcd639f833518fe 0x1bd219dc3491d8d 0xf4a1afc2fd0bfe)) (q (w 0xda62c085850ae2 0x164409e859b1389 0xe0e32a83dd18ba 0x55c62e8d2f1d91) (w 0xe3e1ab9032870b 0x1c9a10fc21f0ed1 0x5be321873102de 0x46c45508e5304bd))) (q (q (w 0x2d7a1ccc29506ce 0x4f9478d806d0a82 0x36040ed82508743 0xda0edc7a50f1e) (w 0x2dc97f40378076 0x76c3ce803700a6 0x30148098b5883b7 0x3a8c130425180da)) (q (w 0x41463a870e8747 0x16740e7838d01a6 0xbd411840d38402 0xbd6312926e8403) (w 0xe3493c82f30f09 0x8d21c6ce7104d2 0x1bf211ac0c30e5e 0x16dc36243e58e8e)))))))) (q (q (q (q (q (q (q (w 0x254c1508db8880f 0x231442e8973170a 0x59c36e84fb0e22 0x25844bc852b0186) (w 0x25da211c6e7040a 0x1f343e944258016 0x1cbc23c8234885b 0x120673482568877)) (q (w 0x3b72252c425251e 0x4eb476e44c59cda 0x48a400984c50e0e 0x11e425286bf1b72) (w 0x6bc235843b0846 0x1b9c06183e5040a 0xa861508f2f084a 0xf5c25e81330221))) (q (q (w 0x306c8088da304b6 0x275409d81a32372 0x10ec33441118c1a 0x3bcc808821703ce) (w 0x44406183270346 0x81473480c30542 0x120426e84070dce 0x7f47108b1a8223)) (q (w 0x23c4842827d0b42 0xfc484894312e2 0x1de44b984f109da 0x231c3cd8849177e) (w 0x1c4446088bf1186 0x258429584fb12de 0x59c82a823512f2 0x120420381110736)))) (q (q (q (w 0xf9473480c30542 0xfe21286e7040a 0xd844b785a111e1 0x4ac05f8c268223) (w 0x4ce066832c817f 0x383a0f3c5dd12e1 0x10dc2f542358f22 0x118c2b2425b888a)) (q (w 0xf6c0c3427d88de 0x4e6a0c3c4e1097a 0x19a40c380a909ba 0x44dc83b8f6d018e) (w 0x21244b984f7012e 0x39a4061926b117e 0x3a9c20693931de6 0x1bfc39789790dba))) (q (q (w 0x36e2054c1a3042e 0x28741868f9b02ee 0xcf413484dd0e36 0x241c4a080870436) (w 0x25e436e80a90a56 0x10d4219861d0e5e 0x3bcc9c986ff1852 0x247c1ea82171d4e)) (q (w 0x68c73480c3007e 0x1cbc11a8160810f 0x3040508479259a 0x27543058c1b1efa) (w 0x21e01f81a3010e 0x1eec0558201013d 0xf406b83bb0ed2 0x1fac42484f109da))))) (q (q (q (q (w 0x475c44588c1117e 0x1b7410d8269158e 0x28627d8940813f 0x22fa043c0870849) (w 0x2c10240a99fd6 0x2582043c08702c3 0x24220bbc00b040a 0x5dc27d852b013e)) (q (w 0x247c4bc8e690582 0x250c0058977007e 0x1d1c18586fa813f 0x30c1028087013e) (w 0x25dc1fc800b12ee 0x11fc99c409f8016 0x4ab20c3c5530aaa 0x25e482a8943067a))) (q (q (w 0x30c734809f0736 0x8140d792cd010e 0xfc48f800b12ee 0x35606a88d68403) (w 0x370c38182df1212 0xfc48f82010e5e 0x27c04390550736 0x25dc10281af1cd2)) (q (w 0x294447841af8016 0x247c4b789090436 0x1b9c088816720aa 0x27c043839b1cd2) (w 0xfe21281af007e 0xfc043c0c30849 0x27e1598a38807f 0x45a0d7c1590585)))) (q (q (q (w 0x2af2100c2970e5e 0x352210bc161007e 0x377c1c58a751c16 0x41ba134c8131182) (w 0x11fca0642a1807e 0x339a159cb0712a6 0x652186c1771cae 0x22ec1594195855a)) (q (w 0x25e419b852b0e32 0xfc498872f1286 0x339a159c0c302ee 0x235a196c1770e12) (w 0x254c01f89310d32 0x25e4079891f1286 0x126c0ca82b3065a 0x3ce21281771a0e))) (q (q (w 0x21744a984fb22bd 0x25e44dc8195918a 0x21d4366872f123e 0xfc49880f31726) (w 0x1092079c42502ee 0x3cc4b942b3873e 0x3ad2079c4250186 0x217427d89ef030e)) (q (w 0xfc49893f5118a 0x5dc295849b02c2 0x59c0e38ec4865b 0x17ba0e3c61d0186) (w 0x10c206823f0252 0x20fc42484a109da 0x13ec0c3885910ae 0x24c44bc86df0a56)))))) (q (q (q (q (q (w 0x1b040bb849b007e 0x59c6c182b3061a 0x3cc0e3861d0186 0xacc186872f084a) (w 0x109407980c302ce 0x4a45a082cc838f 0x247c110823f8312 0x21da159c03f1262)) (q (w 0xacc728830d80aa 0x14ac64188bf0ffa 0x1cbc69689790e72 0x71c1578b930d9a) (w 0x30c079861d02ce 0x3ce0bb803f084a 0x13b4206823f0bd9 0x2124186860b09f6))) (q (q (w 0x14ac45888bf0ffa 0x1d6c48f8d2d0442 0x5dc5c98175010e 0x25e436f8161055e) (w 0x3c5a0e3c03f1262 0x414985423f89f6 0xace3978b92855f 0x1e420e3c1c7084a)) (q (w 0x61c4b9430da6aa 0x1bc23a418790ba 0xfc6dc82010746 0x3cc14b84250186) (w 0x61c46243bb838e 0xfc49886e5155e 0x5dc4bc852b0936 0x10920c3c17709f6)))) (q (q (q (w 0x61ca0e83d58e5e 0x21c1dd80f3038e 0xf963fa91c88777 0x24c40bb816104e5) (w 0xeec46b891f007e 0x2262139c943038e 0x71c1dd82671b72 0x26d446c43f984e6)) (q (w 0x127401b8075076a 0x127c5eb8cb301a2 0x20fc3fa885d0942 0x1c541cf88c1118a) (w 0x34b42958c1f0dd2 0x884372872f12f2 0x13ec01f8931123e 0xf94460407582ee))) (q (q (w 0x34b4295871513ea 0x1b940bb816112f2 0x1552068c03f1262 0x24c41f28859029a) (w 0xf960bb84fb007e 0x236489284eb1715 0xf944a288f312fa 0x5dc27d803f1262)) (q (w 0xe7c25888f087cb 0xcbc4b7894311ae 0xf942938fa116c2 0x30c48f817701a2) (w 0x1d45b7842500ea 0x9cc0e383bb084a 0x5dc92280f307f2 0x4445c34075838e))))) (q (q (q (q (w 0x415437380c302ce 0x276c3fb89e1084a 0x247c110807501e6 0x434c44c803f1262) (w 0x3463d688f1007e 0x26ca0e3c2971b71 0x13b404d83b708a2 0x8945e9884909e2)) (q (w 0x14ac5578f45117e 0x8041b98979039a 0x3a8c6bf832f01e2 0xa5c0e383a30222) (w 0x25dc061816701a2 0xfc498800b09f6 0x1d482a839b02ee 0x346079896f01e6))) (q (q (w 0x3cc100832d12f1 0x1d4061816701a2 0x23b434c88f68223 0x30c01f89311192) (w 0x388c4c241c78936 0xe5c3f8888112ae 0x59c19881c70286 0xfc49882210186)) (q (w 0x23ac3318948838f 0x8844b781c7128e 0x48f4088891f1132 0x5dc01f89310186) (w 0x34403a839b01e6 0x104c7384111884a 0x35a433c89710136 0x21245df84f109da)))) (q (q (q (w 0x11fc5c2885710b6 0xfc498895312e6 0xc8401284210736 0x2d6c2cd86cb19f6) (w 0xab40c384250e5e 0x21c0b3811101e6 0x13ec0bb807501a2 0x13493b41c782ee)) (q (w 0x216c41f8bbf0942 0x254c46b93ab10b2 0x942cd842112e6 0x33ec5ad86cb0642) (w 0x59c00589770e5e 0x14b429482ad030e 0x34424d8943038e 0x44403a808701e6))) (q (q (w 0x3460b08f1902ee 0x65458c41118566 0x250c08889790a56 0x10940b3803f1262) (w 0x4464b9817700ea 0x14ac60f8175123d 0x2c4bb872f12f2 0x5dc0b0803f1262)) (q (w 0x49b47e7807520aa 0x21c06880f30222 0x24c40b0801b00eb 0x50743a140d1807e) (w 0xc5439240f3842e 0x3ce39780f28223 0x3ca0b3c07504ad 0x21c03a8161007e))))))) (q (q (q (q (q (q (w 0x4a3c00d800b12ee 0xfc498816709ba 0x6a079c07502c2 0x58403a8931252a) (w 0x1fec2124167807e 0x24220bac1670e12 0x21c4b9896f24ae 0x3cc48f803f1262)) (q (w 0x25dc3978d1900ea 0x250c0ba81670016 0xfc3978b8882cf 0x1094043807502c2) (w 0x48720c3c5fb02eb 0xfc0b081872826 0xf5472b418780ea 0x25bc0c380d102ea))) (q (q (w 0x231442e823e81a3 0x25e429589731162 0x3cc0b3808702ee 0x5d601f89310dca) (w 0xad20bbc72f1b85 0xfc079893102ce 0x5dc4a1816100ea 0xf220bbc42502ea)) (q (w 0x45c2e382b909c2 0x5d4212872f02ee 0x59c079808700ea 0x3dea03ac0d10aee) (w 0x42ac2124087807e 0x6a068c4dd00ea 0x29ac04f93c90306 0x137401f8931084a)))) (q (q (q (w 0x295204fc07501a2 0x862068c0750e76 0x109437d82df01aa 0x24c41108059010e) (w 0x137454485c3007e 0x4ef42db90550e76 0x27c06885bd00ea 0x164535842480b3)) (q (w 0x1374506405980ea 0x27c02c891f00ea 0x5cc1b0405992a6 0x14ac0058059010e) (w 0x4b0204fc4fb12f2 0x1ddc2508909175a 0x32c82a8f3d0fc6 0x25dc3a38087007e))) (q (q (w 0x130427d80750016 0x1d49de809f00b2 0x2c1028961013e 0xfc7448074807f) (w 0x298c1504059884a 0x1d4212803f00b2 0x20fc0ad8908807f 0x14ac27d8b8510b2)) (q (w 0xfe0b0803e80b3 0x2c4bb80c308d1 0x2e0b08075007e 0x1de45d08d712369) (w 0xfe44e88a714b2 0x24444c9827f1a9d 0x2c4b4894b11be 0xa0459688d080eb))))) (q (q (q (q (w 0x21c8f58902810f 0x24c401f80750d72 0x1d636b8976807f 0x3b2043c04f0e55) (w 0x2c4ba409fa096 0x32e1b38c048187 0x16044c0800512c5 0x22744518a5913c2)) (q (w 0x25d482a931b1f6e 0x3bc0af8a990c3a 0x4ac07682dd1732 0x99c132813d0196) (w 0x16005836704be 0x12065cc7f1531 0x161b38265029e 0x12b4327827d0ebd))) (q (q (w 0x2ec06080d1a0fa 0x2c4c04f812901d6 0x12dc9a58a99017e 0x2c1b38ef1053e) (w 0x34600580d08177 0x34206ac0752159 0x65c062813300de 0x2fc589809f0252)) (q (w 0x12dc9a58a990526 0x394a062c3671de2 0x2ee0628aa10176 0x4c6c44e887103cd) (w 0x193c83f80c320aa 0x3ef406580750c3a 0x62409480eb20fa 0x3c0c133809f0176)))) (q (q (q (w 0x27e1b38005017e 0xb641ce80bb2325 0x1405f8f03013e 0x405a062c00b06ce) (w 0x171425680d50812 0x193c236846320fe 0x2c3400580111f7a 0x31414a84b71532)) (q (w 0xb6416f82670176 0x1405f8f03013e 0x16005897506ce 0x160028c7f2695) (w 0xcc1b3819d0551 0x160028fa3000a 0x252a04fd0db007d 0x2c7e489271122))) (q (q (w 0x2fe25c89768177 0x250a062c64309e5 0x10dc2f340cb866a 0x1c047478db101a3) (w 0x35630287310c86 0x33419281bd1ca1 0x3b6c06a816f0c86 0x34451e40d58e62)) (q (w 0x181476d8b5501aa 0x31fa068c6430e62 0x35654c83170dee 0x3ae63f87211855) (w 0x29ec076caed123d 0x3444bb40ef9166 0x296444986ea81e7 0x45e03a80ed113a)))))) (q (q (q (q (q (w 0x4ce32189dd083d 0x12fc8ac83d72031 0x3cc08b813302b7 0x59406a868d0d26) (w 0x34406286430186 0x181c62285f10196 0x3b0c611892e81ab 0x24e46a788de81e7)) (q (w 0x45e00589691326 0x235c099c28d1aa9 0x3cc4598a7b12ea 0x32c2f880d512c2) (w 0x3444bb800b018a 0x1543158f0082c3 0x279c4bb4167852a 0xde40b380750c9a))) (q (q (w 0x25dc07780f282cf 0x5844ba908b02ce 0x17c406880c50196 0x35600580d5188a) (w 0x29641bc9367216d 0x25d44bb915b113a 0x32c57a85750b36 0x4ac00580d1018a)) (q (w 0x3bcc06a86430bd2 0xfa077c0d50c86 0x4d9c01090891d82 0x2d0c20d84bf09be) (w 0x1cb41978f372136 0x25ac1c440f398fe 0x9043bc82df22ee 0x291435a8043114e)))) (q (q (q (w 0x12fc01f8267022e 0x1d45a18b5f04c2 0x4d9c2cd832f06f2 0x45a01fc72d1e36) (w 0x2c47c88df0512 0x45c8c780be822f 0x4d9c01f806d1262 0x179c094812b01e6)) (q (w 0x166c2e48ef30bd2 0x314065837900ea 0xcbc07780d501a2 0x2c3218c7f0e5a) (w 0x66422e868a807f 0xde432193930bce 0x1cb478d80d50196 0x354435040bf8c86))) (q (q (w 0x6642f3821501e6 0x2fc84d93590252 0x32c1bc80d1018a 0x190c63f872d01aa) (w 0x190c06a8ef3007e 0x1a840dd868a807f 0x119422f85c90bd6 0x32c1bc864307ae)) (q (w 0x2fe00580ef01aa 0x3ce32180d50bcd 0x3dd401184332835 0x354065837901e6) (w 0x27a011c643007e 0x2c9b382bd147e 0x8a49998a44813f 0x23413380430186))))) (q (q (q (q (w 0x4d9c094809f0126 0x17241fd83fd26b2 0x39c52180230b36 0x27ac01a8f1b01e2) (w 0x1cb4197803f017e 0xde403a864318fe 0x3bc06880c50196 0x3edc8a440238016)) (q (w 0xcc017841e807f 0x235a011c6430046 0x27e099808d8c9a 0x2fe005864d21b5) (w 0x42dc4598a7b013d 0xde49b3897712c2 0x29ec84580ec813f 0x24c444987d71166))) (q (q (w 0x8c061809f12ee 0x8e06280d10196 0x27e4b0814d0ab5 0x3543218ef30045) (w 0xbec0828ba28047 0x3468f386b8818b 0x3560a081dd0f1d 0x4a076c06f15b5)) (q (w 0x266a077c1810562 0x2c2e440f38016 0x4ce00585c4822f 0x25fa0a6c00b0b95) (w 0x2c3af41618016 0x5be005899282cf 0x26320b9c00b0ead 0x2c15d41758016)))) (q (q (q (w 0x606005898682ef 0x252a0c1c00b0eb9 0x2c4b441878016 0x65600582be8313) (w 0x3f8a0cec00b1329 0x2c7c541bb8016 0x71e0058e1a837b 0x4de20e6c00b2609)) (q (w 0x2c86d41e78016 0x81600587588403 0x4cda10ac00b2669 0x4564606400b8016) (w 0x5bc5e48980842f 0x54a0b7c075131e 0x1b7c38a415380da 0x8a62ce85808433))) (q (q (w 0x202211fc65d1e35 0x3de403a425793ee 0x9fe84c80c284e7 0x622140d1bf02c1) (w 0x8c4bc4189a656 0x5d67f981748513 0x1da14bc7310725 0x1d342f240778e66)) (q (w 0x9560f78254853f 0x4642150ce9d1865 0x1cfc0c842a98522 0xab62dd87168323) (w 0x3d2a0ebc15f03ad 0x168431442b386b2 0xae63a6831c856b 0x37215dc6dd1c15))))))))) (q (q (q (q (q (q (q (q (w 0x50041ba40dd81ea 0x3667c680d8857b 0x206a091c5af0245 0x1b6425c42bf884e) (w 0xb760e5921685b3 0x3f6a18ac51b26c5 0x132c67040cd819a 0xc763aa855c862f)) (q (w 0x10b2018c6dd0061 0x14149c343218dba 0xcb636e87d2864b 0x47420dec6e70379) (w 0xaac09a43599416 0xd8621e85d0826b 0x3ca1bac50519f1 0xd9c0eb43938cda))) (q (q (w 0x42e370810a83af 0x31200bc5a9002d 0x40ec63040c58a2a 0xbde2cf82f6872f) (w 0x7b678081ed27c9 0xe7633b842b0cf1 0x16cc1cfc15d1c75 0xebc064808e8747)) (q (w 0x3374157408f8562 0x156a064c47f0ab2 0x14043c243b7855e 0x2ae42ad852d0a52) (w 0xfcc1f78d8d1b26 0x7ec0d88da9099a 0x39c21ddc47f0cf2 0xf262ad8ee10a02)))) (q (q (q (w 0xabc0838d8d07e9 0x14b43c987810792 0x7ec1dd83d10192 0x13346d486750cf2) (w 0x212476740c988fe 0x226a157c50514b2 0x306a0e0c89d0382 0x49221ddc32713d6)) (q (w 0x20821e4c7310cd6 0x13d21e8c3d30eca 0x1ab435585e30596 0x2892165c8711092) (w 0xede266847f076e 0x17d4082933b0d51 0x149c15743d58bee 0xfbe14693a687cb))) (q (q (w 0x39521fac02912ed 0x1ccc06d43f98c92 0x8c1e483f481b7 0x9485f919e87eb) (w 0x179c09481990832 0x31fc3968f1b2726 0x494052830c804b 0x4ac2f6841b0042)) (q (w 0x1bc12f8127056e 0x1e4438f8e4b00d2 0x31fc5d880250cb2 0x410a012ccaf283a) (w 0x1c033844d16ba 0x24dc47b88dd12ce 0x229442e87b3231e 0x1e22d88a70ef2))))) (q (q (q (q (w 0x98c4b780c912c1 0x2efc415885d000e 0x17c422d88a3114a 0x1e4a98cd901e6) (w 0x12148cf84f9013d 0x2294238885d08e6 0xf5c10086b5080a 0x9140998011000e)) (q (w 0x30c4a180f30be2 0x2a645d88077065e 0x1e3968f1b0892 0x442419180570c8d) (w 0x31fc2f88025000e 0x4f49838216800f 0x1c0368f0116be 0x3cc39680771e36))) (q (q (w 0x17c401280c318fe 0x4f425f9308800f 0x3cc0368f01097a 0x2722033c46d0186) (w 0x2ef4026803b0762 0x2e6c54584fb132e 0x258446b85f70bea 0x28cc4b9897112de)) (q (w 0x1ad444e88a313c2 0x399c07980c30402 0x94003866500ce 0x1e42003cc7f0be2) (w 0x59c0dd8aa900de 0x4e9c061403ba83a 0x106c0108ec105be 0x99c093812b0bda)))) (q (q (q (w 0x1c7c725806f04be 0x3cc2f886590f22 0x1c83f941d00ea 0x235c17383ee8043) (w 0x2a6449880c31286 0x14f403a80f30042 0x1c83f8c7f0076 0x3c0438f8cb68043)) (q (w 0x25dca0e802127ca 0x17c4484800720fe 0x4392003c3f52056 0x17c483f80218cb6) (w 0x8201dc02f0066 0x992010c02f0066 0xdb43968159096e 0x1de405a8da8805f))) (q (q (w 0x3f1c45188a7177e 0x235c49888f10d7a 0x25844a180c30402 0x3f9c755826712e6) (w 0x18740f781eb0652 0x3fb401d8e67005e 0x2424003836d03da 0x40ac1fa80f30be2)) (q (w 0x1dc404d89b0800f 0x4e42017c2cd05a6 0x1d2c507403b8a22 0x19e3a584d4809b) (w 0x381c382864b092d 0x19e3a5830b00ce 0x902052c74b232d 0x3aac537922b0252)))))) (q (q (q (q (q (w 0x4a415e40b58622 0xd446138fba8193 0x5662958170824b 0x5c62fb85f50f05) (w 0x3be10980ef02fd 0x5fe2768d7d0aa9 0xd7408882552049 0x460a088c7351762)) (q (w 0x27da0ccca070926 0x3c6c64e41bb822a 0x7ae39e8ab5268e 0x97a0f7cf1b1f95) (w 0x6bc25e4241961a 0x44ac12041af84ca 0x95627c84a08483 0x97e3a68bf10ad9))) (q (q (w 0x6162e082130309 0x159c0478a3d0a49 0x84c8c184db0926 0x14ac27f8108811f) (w 0x392084c89b1456 0x72c8d140e5863e 0x13ec59342b7841a 0x97a169cb910986)) (q (w 0x1d3415b8617087e 0x39212fc11d0c26 0x3961098aab0e96 0x468c382820d17e1) (w 0x1b54388420d8e9a 0x1b5215bc6c91872 0xf3c2bf430d8c5e 0x1e1c08187690ae2)))) (q (q (q (w 0x26c04c809d0ece 0x51480e40998b3e 0x47dc04dc5810afe 0x36642478a3c828b) (w 0xc7e3a6820d1aae 0x27dc063853b011d 0x1d547008f67063a 0x16d4109811d048e)) (q (w 0xc7670685e6811f 0x4df2191c5051e75 0x10721b6c50524be 0xb2427843cf886e) (w 0x8de19c82368593 0x337a19cc52d1361 0x39c21f7c6dd0a56 0xe2421081018202))) (q (q (w 0xfd616f89d3070e 0x5560aa89a1030d 0x5f407881e306e5 0x3c60a78ef104c2) (w 0x53e4a1828d11ad 0x5f63818aab0305 0x92078c13701e1 0xcf470140218042)) (q (w 0x1abc516891c804b 0x78e4b2896d1282 0x28a0bec17d1de9 0x65e0cb92d3057a) (w 0x23c413192b712dd 0x66a131c94312e6 0x4020cdc6090f22 0x3ee1c3838901f6))))) (q (q (q (q (w 0x40600583d901e5 0x1ae215ed1e50d6d 0x45721b9c6dd22c2 0x1dac3c643d98dba) (w 0x1d8c069929287f7 0x82444740d38eca 0x16d454f8c7f0b2e 0x8263988bcd0c92)) (q (w 0x1e2199c33309f9 0x245a022c04500be 0x24cc49a88e920c6 0x27ac32e80b080f3) (w 0x25cc012891e8163 0x964a1897112f2 0x331c00b933d0f09 0x2d9470180e10c42))) (q (q (w 0x10169f280b487fb 0x28ac7018025065e 0x25cc4a98f9f1136 0x14cc1fe402592f2) (w 0x28ac484894316ca 0x2c04451889b177e 0x254c36d82151f3e 0x964bc802512e6)) (q (w 0xf601e80d71929 0x1c1c5f8851d032d 0x30c012897081af 0xff66428e02804b) (w 0x101e4bc889b1456 0xa2c48d864d11d9 0x18840fc893f145a 0x30348b582150d6e)))) (q (q (q (w 0x10240fc895e8813 0x944b980c3080e 0x101e2838cd0804b 0x25c2204c77101f5) (w 0x55c0a64025804a 0x10764b78d5f0b32 0x31e49a181a326b1 0x7cc58084088843)) (q (w 0x247c21089311a2e 0x28ac44e862d0c3a 0x229c3bc889b1382 0xa0a204c30d1f3e) (w 0x94446b83f50346 0x116407d808c84a3 0x9444988b010ee2 0x854204841d07ba))) (q (q (w 0x189c4b7862d0c3a 0x3e7c4538779098e 0x25cc186802512a6 0x235c326891e81f7) (w 0xa2c146827511e2 0x94415d80fa84a3 0x254c7cf889b1456 0x335433c40fb92e6)) (q (w 0xfd636e87128507 0x254c7cf889b1456 0x10a207dc97301f6 0x102618880b52362) (w 0x24c4012926901f5 0x2cba20ec0fb066e 0xd46d3819500de 0x1be32b86550482))))))) (q (q (q (q (q (q (w 0x26c417981b5045d 0x7c401887831ce2 0x242400b82f71602 0x31e4037896f04a2) (w 0x2efc44e8a87042a 0x226c51588a313c2 0x310c5f88409181a 0xd0419f90f312a6)) (q (w 0x10744989157065e 0x3ec19b8973004a 0xc4417640179286 0xc613a87d0804b) (w 0x4dfa00bc01712f1 0xc4401284210346 0x5e00b80c2804b 0x3ee188819717e1))) (q (q (w 0x11c20cbc31101ad 0xd420683cd0912 0xd944398b810586 0x68e202832f06c6) (w 0xc4496f80c90145 0x4502064c1971806 0x15c0428cef134a 0x300c0648e310476)) (q (w 0x247a042c311032e 0x250c4b78a2d0346 0x672064d05512e2 0x63a0cbc32f080a) (w 0x79c2ee933d0fba 0x2dfc4388bbf1042 0x230445f88c307a6 0x65c7018b810c3e)))) (q (q (q (w 0x6040b086db088e 0xb041f080c9030e 0x148c079905512e6 0x21600b808521a2) (w 0xc4404285f101ad 0x25c431090fe810b 0x30c8a488a3177e 0x11ea064c00b12e6)) (q (w 0x42141a08679089e 0x18842fa8e03198e 0x25cc4b880d78db6 0x228c44d8bbf1456) (w 0x32406189432292 0xf842a384b30016 0x4cf40c7858082c3 0x2efc4f087dd0bba))) (q (q (w 0x228c221884710e2 0x7548a28a2f113a 0x25bc48491e51f62 0x3cc82a86db1286) (w 0x25cc061897121a2 0x5c04281610582 0x160431c8eb28303 0x331c4b7834102c6)) (q (w 0x1b6c5168bd101ae 0x28ac45189e1177e 0x25cc4b886b71136 0x604061894323ca) (w 0x58482a80f321a2 0x5c1f08547010a 0x18747a3408592f2 0xff44b840d79136))))) (q (q (q (q (w 0xa2c32688f082c3 0x60651686b7123e 0x166c07986a70015 0x2dcc46b8181030f) (w 0x24c45dc88c114f6 0x25e44a1897122e2 0x21600b80850186 0x38ea0c0c39d0505)) (q (w 0x63e2dd815782ae 0x65e2cd8a9b01e5 0x247c293833d05a9 0x2704515915d1212) (w 0x5c0c386b71136 0x67604280250dba 0x1ba0d1c3db16b1 0x6740d1861d1e1e))) (q (q (w 0x1adc44d8a2b004a 0x21436e8017030e 0x247c101896e80df 0x1adc44d89c11456) (w 0x13c0b1800c810b 0x1b446b81950996 0x974132890900b6 0xda4197813d080a)) (q (w 0x2144b7920f145e 0x1e4c3c0882300de 0x1b740f882bb198e 0x27844b984d707c2) (w 0x1ecc44d8a2b1146 0x5c0c386b7114a 0x17e45a7400d92f2 0x149c498891f12de)))) (q (q (q (w 0x28ac69688b1145e 0x61c35b889b1382 0x16249ce406f9a2e 0x68c4b740858346) (w 0x32143898a2f0c3a 0x28ac4b98d1700de 0x5c0c386b71136 0xf6c2cc400d801a)) (q (w 0x21432b82c2802f 0x344bc406f8346 0x30c4a182511286 0x21604e8760801b) (w 0x320cad03b0019 0x140c3db419d991a 0x43f48fe884283ab 0x254c580802e83cf))) (q (q (w 0x166c7dc85d91262 0x79c3568ad71baa 0x302453a82bb0c3a 0x226c3fe8a2b1382) (w 0x9d42bb90fd113a 0x302430e8d351286 0x43f4336889b1456 0xf6c67792c8805f)) (q (w 0x2dcc587895311ae 0x250c35b859b1c22 0x40ec48f827f005e 0x674696800d12f2) (w 0x30248e99162805f 0x43f444e889b1456 0x8c42548c0883cf 0x22fc3f385330a6a)))))) (q (q (q (q (q (w 0x1e5c64982e10fe6 0x2dcc48489311086 0x415487e8d2d03ce 0x6544a18f3d04fe) (w 0x25e448f802f033a 0xaec6ea8fb8805f 0x4f3a0f3ca2b1382 0x17a43a48edb0b1a)) (q (w 0xbc101c6050c82 0x15e41ac422f801a 0x442c125857d0af6 0x28ac4e081e71812) (w 0x4c3c4aa41e78dba 0x24c48d681f50722 0x4c6c35b8e111212 0x7d613f880f1136))) (q (q (w 0x3cf40fa81e7123d 0x1d243368c8d1a5a 0x40ec13f86050b9a 0x250c006822f005e) (w 0x2c8a017c0c312f2 0x24c448488d705c2 0x45ac35c889d150e 0xb320fac64d23ca)) (q (w 0xb8410e8c9f0bb2 0x24c44848c851772 0x226c3fe8a2b12e2 0x7d46729149113a) (w 0x6544a18e8b21fa 0x7d6017800d191a 0x4802117c5072125 0x90635a889b1456)))) (q (q (q (w 0x904486821d1269 0x1b7482a8e6f12de 0x24cc98f86b68483 0x92e4bd890b0502) (w 0xcbc467806d035d 0x2d443898bb9079a 0x228c44d89e11456 0x327c49a41af8c62)) (q (w 0xaf444e81af121a 0x90425f84cb0496 0x24c20d7c6dd20aa 0x4154068889d193e) (w 0x904265808c8483 0x6540d78fb71212 0x250c0ce81f5005e 0x6be14585a4832b))) (q (q (w 0x1e0a0cac19512f1 0x7d61e183bf206a 0x80e00682030329 0x3ee438981d32359) (w 0x74e88689331216 0x874170814b1661 0x24c419b89090297 0x32f43e689b10fba)) (q (w 0x28ac3bc82bb03a6 0x226c4538a870ffa 0x173433680d1113a 0x80c6468d172076) (w 0x3464a1800d032a 0x4fc42d385b312a5 0x340ca802f0e92 0x187407482688407))))) (q (q (q (q (w 0x444c19b91e5092a 0x345c2a38901120a 0x24c419b814a81d3 0x1f344d887dd01d2) (w 0x1de415d81d3197a 0x29ec54387fd1456 0x19b444e889b114e 0x40ec30285cd0e92)) (q (w 0x80c0ce8d170996 0x340ca80d1098e 0x3a4046803e81d3 0x131c10184cb2076) (w 0x250c006802f01a2 0x5f2006c0c312f2 0x1c02017c00d0622 0x14ac5b2403f8622))) (q (q (w 0x3a64b9897101a3 0x1ae444d8a2b12c2 0x45620a5d1e512f2 0x25e4064814b0966) (w 0x3241e5802e8193 0xbe00685f11806 0x347444d8a2b01d1 0xbc01f91e512c2)) (q (w 0xbe006818312f2 0xbc4b9816112f1 0xfe259800a805f 0x230453d86b5181a) (w 0xbe006908b005e 0x25bc5cd901b1779 0x33c44128ddb08fe 0x331c6ec89b10ede)))) (q (q (q (w 0x1b6c5e8933d0282 0x28ac45189e1177e 0x25844b884c31136 0xbc86880f312e6) (w 0x3264a1800d12f2 0x78c074c0bf11dd 0x1adc35a828b1722 0x130c4a0414b81e6)) (q (w 0x32435a814b02c3 0xbe017800d01e6 0x268c0d780e91239 0x259c4b181892062) (w 0xbc06140c99282 0x1e0c2868d72805f 0x344b040e99ce6 0x5f62cd8aa28297))) (q (q (w 0x247a031c0630f1d 0x2bc448f4189a72a 0xcb20cac9790296 0xb4c0b6c4f102da) (w 0x13e40a093b70a56 0x22744248e8f04e6 0x19c46b041419722 0x3543c7870b01fe)) (q (w 0x31e206ac62f0c5a 0x7fc1798387065e 0x35e449880d501d2 0x5048f289090a56) (w 0x2294453885d0ef2 0x18b40ca817d1722 0x340c189790c3a 0x52c2618973005e)))))))) (q (q (q (q (q (w 0x3a62618bca81ab 0x285c48f913b1b7d 0x3a40e6800b20a2 0x479468e889b1382) (w 0x3545dc8931004a 0x25cc0a5802f12f2 0x2c133818e804b 0x85c5c88d1d0312)) (q (w 0x3401288c114f6 0x2472012c9430296 0x24bc197833d080a 0x226c5158bb90e26) (w 0x944bc8cf30192 0x340c1802f04e6 0x217468f81408193 0x2e4444d88a51456))) (q (q (w 0x3a3c27c82730986 0x340c189790192 0x32601280f3005e 0x3564bc80251b11) (w 0x39c40d882f30aa1 0x11f46ed40e98f0a 0x32f407480ff8a1a 0x28ac4518bbf0e26)) (q (w 0x466c45387791136 0x14bc44e8a330986 0x363424f41418a62 0x3a64d880e919e2) (w 0x7ec200839d19d1 0x1aac3868e1f01d2 0x2efc29785310282 0x466c45387791146)))) (q (q (q (w 0x22745198a870986 0xbcc09640e98d6e 0x333c73881b50f9e 0x11dc4d8802d18ea) (w 0x41a4355834101fe 0x3a466f87190702 0x130c4b789092336 0x28ac4b080d512e6)) (q (w 0x29ec5198a87177e 0x1adc44e88a31136 0x25e437380c923ca 0x3cc01785cd001a) (w 0x960618943004a 0x247a016c00d2805 0x1282017d15d26a2 0x13ec261863502da))) (q (q (w 0xaec6bc896112e2 0x1c4444e88491466 0x34016889b1456 0x33c4de40c98dba) (w 0x3244a140d58aa6 0x128405584f08193 0x215c41f80e99092 0xcb42aa87b910b2)) (q (w 0xaec6bc863506fe 0x13ec36e87110e2a 0x104c1f482be81ff 0x127c27685530766) (w 0x231441f884910ba 0x2e4407f88c1117e 0x25c427d84c31a3a 0x94336800d12c2))))) (q (q (q (q (w 0x250c06486dd005a 0x2592064c0c312f2 0x13ec5be40ff8986 0x28cc074412d949e) (w 0x15541bf86b881d3 0x1ee40748857113a 0x1b7452783210576 0x1eea0a0c4fb0a56)) (q (w 0x13b40748415043e 0x4eca0b6c8490dc2 0xb941c4417d8a1a 0x130c48e4105820a) (w 0xb601689788307 0x28ea0c7d39512c1 0xb400683d92116 0x55409b899c805b))) (q (q (w 0x1482016c311005a 0xb6c9bf80c104b6 0x29140218e310252 0x253c495858704ea) (w 0xc4477a84f9005a 0x940648605001a 0x63a016c0c31262 0x58456388c114f6)) (q (w 0x1b74a0183730306 0x306061897904fe 0x226a0aad40306e5 0x584110818f03ce) (w 0x173433681550306 0x29f44bc932f0582 0x34060802d0186 0x3cfa016c0250192)))) (q (q (w 0x4edc0a040c18282 0x55629584fb1e7e 0x52a032c7ab00c9 0x226c51582bb02aa) (w 0x3242e6866d0d72 0x35c9ac4155804a 0x4544498812b2636 0x4f947808e8b041e)) (q (w 0x8048ac80bf052a 0x324012800d02aa 0x28ac06040d7805a 0x14ac36e889b019e) (w 0x11540bf40c189f6 0x1c440a0837f10fa 0x1b7415d8a4f03ba 0xa0c4fb0a56)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2804229396313126699027),(1,27448066066),(2,1148556459149582519),(3,140200014356532),(5,16107503721),(6,139654957113536),(11,130857387499686),(13,1144037462735388731),(14,224855228514332),(15,7416460412427028340857),(16,9408979018055740219573),(17,17114734827),(18,139654957236416),(19,579425761230901360003201597496),(20,15704498285),(22,139654956843190),(23,475423985896400991592441954369),(24,11437526296992921608230),(27,11437260579666835709971),(29,1531277205525733401),(30,7342534368047629709015020678111255),(31,131956899127401),(32,1932076679291912211),(34,693273020434127539159534084115),(37,72846525257771540408631456),(38,1139543212715155637),(44,6641512483505371357257),(48,421971238565678108005770425815823846531097),(49,14351918200356623015955),(50,1801456345233416210),(51,5132046388157954932492611721060521),(52,855784546662342809),(55,1058472921126215863),(58,2064507),(59,1148557009174143159),(60,579425458483194352749568204858),(61,1785005566613209226108088841568264),(62,9335115474518916300993),(63,1139532214109118621),(64,1715994615545528441),(65,76774206005941379622183033),(66,31133492576139865695232027),(67,544988884984307737),(68,626470506440697808269384097952),(69,9297708518831586508856),(70,12282306584),(71,596758434082319733707878244505),(76,886399224083107982993940381723),(77,7261375016351812576086035825672210),(79,106393737132207086766850128),(80,123158187974720),(82,9335137998564367016123),(84,210564866211937),(85,1270046982769172501),(86,8892344059558712557721),(87,8892344068356080853173),(88,9445881510652963971259),(90,1139515171880214680),(92,544992735422611485),(93,105565331324985),(94,9334894773944160854171),(95,123157584617561),(96,7646782893920796827867874308137018),(97,120),(98,37783433305411993647718429),(99,131405465510039),(100,139654957187264),(101,17114734656),(102,121508787085469),(103,113945944521166008970051615),(104,1720444884228071521),(105,2256101352790086700212096999980349999848705473607364812818),(106,34897555760883906788420896494132691334747132592174),(107,628950011599428750608186220600),(108,140203505017015),(109,1148557008704381118),(110,77380107905920324603469983),(111,633893310161398317769242689688),(113,7969822189595540005000),(114,9335137999112310694041),(116,1032527226535718923556230742046),(117,9482775000999272087739),(118,127005942538399),(119,596757225156387529087012618404),(120,628931575259332240217992405128),(121,16108011625),(123,77078356133926475383972021),(125,76776124611461674371031196),(126,8892344063958034350233),(127,1053965466228047961),(128,9408920452015641239657),(129,1765473183786131486),(130,96717644530288698228932637),(132,933445177628185002664383741976),(133,190222693023821),(135,8892235967670567379097),(136,77078356133926473303515289),(137,11437233557519181668374),(139,128108541313192),(143,68009198638809090744451225),(145,89464975092337560468635673),(146,869298094726381751),(150,572010484896137278),(152,93695551342177711003418671),(153,131957033582760),(154,574472187722257203918502305881),(160,63473212964364740034458505744933666873),(162,8053003010967138916664417909456914),(163,4132561623149070229532),(164,864783497633407033),(165,139654956843104),(166,131957033337000),(167,105563317805113),(169,855784546259771545),(171,1044962119492493481),(172,1039908021006615113566245093428),(173,70125962615856049649819737),(175,140203907621051),(176,1008911877768159296),(178,140754603090107),(179,1157563658807279808),(181,1080956278068961333),(182,8458029752304304996366836964941854),(183,76171182108774760197111896),(184,1747458785142464540),(185,1157564759124345056),(186,131951596798041),(187,864792845495992488),(188,208920095703165),(189,4612231016111217033289),(190,12988039105097453207629),(192,61146779990769587048552854157449855004),(193,1008906380210020406),(194,1085478024068276377),(195,16107774057),(196,1693453523570401345),(199,1693476613314322487),(200,9408924968810616201385),(201,140754603065531),(203,131957368889449),(204,72846082666519809907663001),(205,9408979017502830321837),(207,7084387462562756493368),(209,130857387499703),(210,905329640121639065),(211,106115154387097),(212,77379554359468630784417945),(214,61150978456985183217012938381191389221),(218,973132096223173055749980200988),(220,93095553116464863448858720),(221,8892407130847639511201),(222,594281949503495278696445214808),(224,113945317268822606022664220),(225,9408852893623184064665),(226,633901773527511777319536885920),(227,77078319217914832135651518),(230,13422698601),(231,59489443462254038597257619239506214959),(232,14093884496544566485039),(234,418871052786302997),(235,1148557008301416631),(237,29233489513225319995195104603709084842662048235541),(238,1720444884831944751),(239,131953275003048),(242,127558852419759),(244,22971952030670855738851349),(245,140203907621047),(246,100617462079641),(247,1148557008301572279),(248,4686017992406524878904),(249,8458710684609197639916103873781784),(250,1022575348303112992413486252060),(251,8301940162809419735161),(252,206724293140553),(254,111225344864161332294164521),(256,15033630809),(258,127005740957785),(260,9408979020804251189417),(262,76473265967244117856821401),(263,8670875040985277456537),(264,8892393616748611903657),(266,16107765865),(267,1693485416320663673),(268,1720444882952634427),(276,108203325476542386793103398),(277,102763159216209063045406771),(279,186922882736157),(282,8818602118711533289630),(283,1765453939245310007),(287,1148549312122708151),(291,72846082535912671599206553),(292,27985420348),(294,4888615369955333828465656279031960),(295,4612231011163079114812),(297,11437553315291882373142),(298,186931808501780),(299,1085494516071604382),(300,8301935659209926705305),(303,594282856345884353902618681497),(305,111230030895670034185912428),(309,42374030983490028898106068550121029792),(310,1139534413736353957),(312,77380144655278989490167977),(315,76472860044298904206246057),(318,8818557098110100299936),(319,12215287865),(322,1135035760232996921),(324,16175161470),(331,1148557009375469751),(334,626470506366910835274355843232),(335,9335137992515777994921),(336,9445800440359965671608),(337,9335138000214775570625),(340,927847638392807574),(342,1040442027794686121),(343,15385656543386086096990),(345,106115154436265),(346,108203030283584166722723881),(347,970660447901533828612780441655),(348,76473450434700248450793632),(349,210015244263455),(353,15101321390),(356,104576584825608355478724659),(357,126034501673480755356327987),(360,72846082657525256110481568),(361,66527433596948),(364,37783396443447942565027896),(366,130304477405357),(373,1720444884832075855),(378,111225344855154133039587375),(384,22971952030670855738851356),(387,1067474620675244219),(390,1765480880501809182),(391,869297544702107805),(393,1153060608667295931),(394,9445872500154570481824),(395,563016477633126425),(398,596759038729742038647629684905),(399,76473265967248516238876825),(401,563017030879166514),(402,104584258810762304554180627),(403,129758144356539),(404,869299193969549478),(405,67706967197418981246279856),(409,96718234826097957422956591),(410,17114734785),(412,1765464386619162670),(413,14093884498193162887215),(418,1720444883556589615),(423,38084041293694983679098910),(431,37783396483986938428563501),(432,5192893612434478673304842320461884),(438,9297722030180493099028),(442,471005632193353986492662693332043394416661),(449,581901641567708490196712874034),(450,1058472918978584745),(454,53171411936823465672326645990144851996),(455,9408897950512796147899),(457,15435964521),(458,130857454854302),(459,77380587521269540660355244),(460,9408686257138436579481),(461,1917051),(463,127558852477111),(464,1148528418180472985),(465,1085494517279686839),(475,479137679490297312989979195278011308449848),(476,102762347536949624007352373),(477,1148547663123677371),(483,140754603065569),(484,140204713058487),(485,130307162087580),(487,15705284811),(488,351320358118768658),(490,500914421664109477556881665654933736923166),(498,15385656543392662790266),(499,5192893617573557325512256091717806),(502,9445818456959310561487),(503,4686017990757257584696),(504,963221927259585962169074204698),(506,210015244632126),(507,14094456518576549871798),(508,1148557009375518910),(509,477437642238607378),(511,210565000568940),(512,111225344855152483705036847),(513,1711496509650845788),(515,544983937181786137),(519,229256563482677),(527,130857655976094),(532,1139539913106489500),(536,569503197567934264988563898424),(544,1693479915003781208),(553,57491585499473196371875940598980714514),(556,415984427375291628062497013816),(579,1585320401054474271),(584,77380587593332631518388400),(588,1878054376833458205),(590,12987016787981905887311),(597,9371765736944067092537),(601,15503794345),(612,10330505473189956812825),(617,596755109167304350809791520921),(618,77380144857966264375058601),(649,14316384837784073674811),(655,70730646958636097284014202),(657,1144046262788374758),(671,140202833862830),(676,2535603294399629575351016874278968),(677,140203504967873),(683,1148547113099731137),(695,210019539738721),(707,1144037459111125081),(711,1139543212648136897),(721,1080990367828877417),(735,1139516820879220900),(746,101167217844376),(751,13355938164705535279146),(752,8892235973167320187033),(769,16980516984),(772,1148547110213738655),(773,139104127639708),(776,1139534415548391605),(778,130857655681133),(781,1058448729051570340),(793,9408852909567780593817),(799,38085258972482823352860702),(806,12282306713),(836,140754603090127),(856,122608902725799),(857,8892375605648637223070),(866,127558852616375),(871,8560329705424172949640),(881,1860045476553252917),(888,8892344074403931758745),(917,66526963499028),(945,26105888786),(946,26374324242),(947,216059135492124),(948,26642759698),(950,220457182003228),(954,3481897),(956,3547457),(958,8264713368702391484504),(960,3252489),(961,213310356422684),(962,2878034374362090684444),(963,217708402933788),(964,220457316237342),(965,222656205258780),(968,140203773485214),(969,217708537167902),(970,1080966176425631797),(972,72844901930781155104465056),(976,3252501),(983,9408924951217490534553),(985,3514649),(986,869283249238794393),(988,3219739),(991,1697926886896574523),(998,210015244574799),(1015,3547445),(1018,3449143),(1022,3416379),(1024,13208377722364784074790),(1025,3219773),(1027,945879890288338208386951086135),(1035,3383643),(1045,3481929),(1046,3187019),(1048,10441334571815429300290),(1055,3449173),(1057,229256362475570),(1059,1765463286167887918),(1060,3416411),(1065,1139516821147672730),(1070,3514721),(1073,96722921015237595484061756),(1080,3416427),(1084,37783433413503882531143736),(1091,140203773485279),(1094,36574175502955781330231337),(1095,633898146676441619514552549552),(1097,15033409629),(1098,1693476617408675961),(1109,1720444882952609847),(1111,37783433413506081285963832),(1197,127558852403364),(1228,112161730027669),(1232,864791195288543289),(1234,123708951306390),(1236,127558852591785),(1237,36876702078740270762360882),(1239,37783433413506082359967800),(1240,215509513912350),(1241,351317057905868818),(1242,31132717844420014532444178),(1244,1720444884026351671),(1247,2761035),(1248,3383607),(1249,3088695),(1255,1765463285496799278),(1261,93695551328666912121307177),(1262,140203705983135),(1264,3481959),(1269,140201558532283),(1273,77380661164111953510400169),(1275,132507192058014),(1277,130857655943355),(1282,8301940162809554182297),(1283,112163139592373),(1287,1153060608667033781),(1297,208915598680124),(1299,299614738804488120801866293303),(1300,36574064795469741308969030),(1301,3383679),(1303,38387896323316145659035704),(1305,3416405),(1307,13577600837514064363600),(1310,139101912703165),(1312,4612231015560856928280),(1314,544986138352746516),(1315,37178933461565441149673508),(1317,9445818456959444656288),(1319,210015244525630),(1321,1148524020402397338),(1324,3416445),(1325,3121529),(1334,207266129920050),(1341,3449209),(1346,1153060609002537121),(1347,3416373),(1349,229255355883570),(1352,14093884496544164077630),(1354,113262516822174),(1357,130857454854345),(1358,140203236532417),(1364,1148524020133961878),(1366,1153061707239268559),(1373,869297544769216676),(1375,77380144655277889508679840),(1377,23576414949485369715179550),(1383,4686036005156035461182),(1394,38387896323311197252943934),(1401,76473450290568017609162921),(1402,1148550411634417830),(1403,140202833617086),(1404,1139516820946329748),(1408,66527433433161),(1412,1810629),(1414,113261980008599),(1415,132506722296015),(1416,139103993340097),(1419,70126220762173494508462216),(1421,481926394767704082),(1423,14093884491596093153335),(1432,11363739320698083385380),(1435,5192891128091365998975964708921504),(1438,3763433053903607095314),(1447,11437274092115052650518),(1452,130857387475127),(1455,999912930219860118),(1458,1720444884228071518),(1462,38387859366772102945759273),(1464,77380661380308926557708457),(1465,206716306726937),(1466,1013416031312617608),(1467,544992735690924057),(1474,12987016787982040137801),(1475,108202919607636519910039593),(1480,206716307046497),(1482,1878069771607146520),(1485,13208377722364784074822),(1492,123156108107928),(1496,1148557008100139191),(1497,14130642861308592717856),(1501,186927178063925),(1502,544992735691210820),(1503,3481969),(1506,130857454854313),(1507,628949710917721023873827979302),(1508,38387896323316145659297880),(1510,1148557009375518942),(1512,1720444884026744894),(1528,139103322218668),(1532,208915598770268),(1542,1693485414709403736),(1546,8892402623947866644649),(1547,1008910231185637528),(1553,208915598770273),(1555,104466222637223),(1558,61150775632890960347224978942094360623),(1559,4686036004055584063548),(1564,14093884496543492792351),(1565,11437481256048577101871),(1570,132507057873052),(1571,132507192090782),(1574,633893309792395881202069209262),(1575,140754603065503),(1576,209465085984824),(1582,129208120107174),(1589,1720444885033402430),(1593,819747501359702073),(1600,11437260581316170539046),(1602,105565599555647),(1604,309521885453314471244692078612),(1605,32039412254177979615526942),(1606,139104395993275),(1608,22971951954095916701679640),(1612,342313158729809938),(1617,1153061708111814839),(1623,1148557008972816567),(1624,1387139475112755219),(1625,11437553315291949621270),(1633,314466089898014509988858830907),(1639,11363487112521276825641),(1641,104465954168985),(1644,123158725328985),(1645,4612231007312573562933),(1649,229255355588658),(1650,109962438058089),(1654,11363739317399145783337),(1655,1040455222470893721),(1659,14093884491596361588791),(1661,9445872508402115453085),(1668,342297763620626460),(1671,139101174407337),(1675,12483289211),(1678,206716306989112),(1682,2454411745985593241608544183369756),(1683,4464526445385699729427),(1684,1878068119453851698),(1686,1144019870952112191),(1687,113262651236535),(1693,77379554359468630448930969),(1695,1531274456746860563),(1697,4132561623149539852316),(1698,77380144848956864553558189),(1707,1139534415615500477),(1710,126941897095547263807578165),(1713,104465954169007),(1717,131407411994782),(1722,1040440928283123895),(1723,92367097372725),(1725,118788325313792732328960025),(1728,1252017190694215701),(1730,554662426678488026637833257096),(1734,111225344864159682557222981),(1741,14020088513050473570349),(1743,1711436584387567645),(1750,186923486715929),(1758,96718234826097957422948393),(1766,132506923622601),(1767,93696436785893249061896230),(1768,37783433413497285192982581),(1769,1062978720179380399),(1770,945879886451073128450752921647),(1772,14093884496544566878287),(1776,1720444883153936415),(1779,869299194237984938),(1780,1139516821349032106),(1783,1711436586065731661),(1784,1153060608600187061),(1785,856739740957185907423682199573),(1786,945879886451073128450752921631),(1789,208915598417973),(1792,8892344059559786389657),(1793,1720444884228071486),(1796,22972025781609006702493714),(1801,945879886451073164184880848927),(1802,37783433413503882262650909),(1806,945873237359065269981128433692),(1807,792374714829109685930913316909),(1811,186925366050836),(1813,208915598639164),(1814,25502392380),(1816,1139513522209980564),(1818,93696437056135065898508341),(1822,106115422937241),(1824,38387859321727860334854199),(1825,1148550411634352315),(1828,1720444883825385534),(1830,1711436586065240093),(1835,140754603040999),(1836,140202833617079),(1838,104465954168991),(1842,1040437629345521833),(1843,1148557009039925429),(1848,34155032438498081972142108),(1853,815235652106133543),(1860,140204712976577),(1861,132506654941367),(1862,132506654728361),(1864,36876702078740269755727922),(1865,127005875413145),(1866,132506655137993),(1868,927847638392807577),(1870,15906611389),(1871,101167217844285),(1873,101167217827992),(1877,1139515171880214698),(1884,11806407135271785529389),(1885,1139543211641413813),(1887,1693419987928809545),(1888,846776246755098776),(1889,1711436585125814331),(1892,1040437629546848425),(1893,14093884498193833975855),(1897,93696215424967663082061846),(1898,1531292598688915529),(1900,113945870734172119932272669),(1907,1711437685778645089),(1909,72846303896839356889243814),(1910,1148557007965921461),(1912,104465954169001),(1913,130857723322555),(1915,89464347849000257130405926),(1916,14093884496543895789647),(1918,1387141674270367769),(1919,4686036011203349454904),(1920,100617462005913),(1923,12987079853770187407440),(1926,11437553315291949621286),(1928,1153060607593291963),(1930,1148547113099509926),(1935,1080994766009639021),(1937,8855513644349823500479),(1940,140754603040975),(1944,131956429430987),(1947,7084410014100092207255),(1950,102266796671027),(1951,1022576859977044981695816368158),(1967,1878068121735553074),(1970,229254751543351),(1975,208915733127276),(1981,1523835),(1982,129205234262170),(1985,810731503931039785),(1987,1148539963388158127),(1995,77380661308242535017529496),(1996,633897843965326329546490314912),(2004,104465886945433),(2006,36876702119277616217653298),(2007,302093943761104214908331319349),(2010,32946032777861764011687964),(2011,126455112474729),(2012,7748194942241286634894014892326942),(2021,140204712927422),(2024,130857655943335),(2026,190223900819482),(2036,1080961229026295973),(2040,70125667467947571359842456),(2046,1040435979809628329),(2051,1085494516742807721),(2052,869298094726373530),(2054,106115154362527),(2059,109961364316249),(2066,869299193969426585),(2067,1153061707440382105),(2069,17114652855),(2071,1148557009375518945),(2072,1693419987324641335),(2073,1148547113099706558),(2076,918840439003775129),(2077,139104395993269),(2079,9445602261084432310432),(2082,13872496535614242856985),(2087,51509674117993261889267651377434443794),(2088,127007083389097),(2090,15705358435),(2093,128658296529007),(2103,1144037463138140328),(2110,927844338716934302),(2111,138554573144173),(2113,12483723315),(2114,105564391481393),(2115,105565196886077),(2117,15033376857),(2122,846776247090618516),(2125,932350688801276086),(2127,94905178138070439944429594),(2130,100065759666233),(2135,1071985367463542883),(2138,869298094457921684),(2139,1711473424000327772),(2141,140754602959023),(2149,1008898683628625960),(2152,1080992568865448047),(2153,105565600006207),(2160,1153060608600187067),(2161,129758144315565),(2162,1071986469458526366),(2167,945858734049547451274579886174),(2174,15704998011),(2176,93998483759847569669636138),(2177,633893007081312119729128022171),(2183,72544183090872744565268586),(2203,129205368479898),(2205,12215287859),(2210,38387859380285103871344696),(2219,13422764121),(2220,123158725075033),(2221,1693476618616381544),(2229,13423018073),(2230,77380144655277889911382176),(2232,139654084771951),(2247,756688308402659385),(2250,9445818456959444811977),(2252,8892344075503443386521),(2254,7416487440072240963742),(2256,113262651236539),(2258,72846082535912671397879968),(2259,900825486711267392),(2264,846777347407585433),(2267,572025879401267220),(2268,129205166981284),(2269,10201538649),(2270,206718387560552),(2274,1711491016589525117),(2277,1711473424000327788),(2288,1080995317913796767),(2290,105565196853305),(2311,139654083764327),(2325,10403119253),(2340,1148557009375445175),(2344,1139516820879220884),(2357,14094370921039390523486),(2363,500914421684384457403976454189630320001052),(2384,767592345856569750032133455968),(2386,1387138925356941337),(2396,109412288176133265261649962),(2403,127558852665510),(2408,1044962120968954014),(2409,103366643785882),(2410,127007486206135),(2412,1085498367852109997),(2415,103366643720346),(2416,846779545357058197),(2433,100066833408057),(2443,1693437030895910965),(2445,1693479915003781176),(2448,1697980217707413629),(2449,126457259958377),(2450,2292152470063406320357208804802588),(2454,105561236906039),(2455,105565331071033),(2456,1693459025222377560),(2463,105564391546937),(2464,1878101112252219490),(2479,2804202370317785858069),(2480,9445809449759787311264),(2485,9445881507354093748432),(2494,186933888876564),(2497,12175328522440708546626),(2498,1153060609002528949),(2506,1693419986854879287),(2510,1040455223880523926),(2512,72846082639502610794053768),(2514,8892344063958369771673),(2515,4612235524109360398392),(2517,106389641527147772022104089),(2523,1720444883153985595),(2525,140754603040961),(2528,15237857384426896105564),(2530,101167351930943),(2533,9445881497456609804470),(2534,93094372344633632368271410),(2535,1153060608600187068),(2542,140203907670217),(2546,104465887043737),(2552,1085496718316200105),(2553,1693453525650972760),(2554,210015244632158),(2556,1139516820879220905),(2557,9371765728147974070329),(2561,15033426015),(2564,1148547113099542726),(2574,140754603040951),(2578,229256698241132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c1d988310155 0x127c27684f1090e 0x212442e817d0942 0x230445f88c5107e) (w 0x13ec29586dd0282 0x105c4df84828283 0x212427683b30896 0x4b445f842707d2)) (q (w 0xcdc9db8cc315ca 0x1b7429584fb0282 0x1734012866d0296 0x432a096c0d70192) (w 0x35c145812d017e 0x322a016c02d001a 0x13b40ee87cd0766 0x3cfc42e817d093e))) (q (q (w 0x33c51988491456 0x1b7444e889b114a 0xb44a140d78a56 0x302016c0c312f2) (w 0x28ac2e6866d276e 0x35a060c6b91136 0x19b44b080c10142 0x2868f286b90b9a)) (q (w 0x322060c4fb01ad 0xb400680250142 0x30c006908b12f2 0xb6c1b580a2801b) (w 0x1c0c5f881bf1d56 0x9673387330622 0x36f4167809d1679 0xf2016c2210666)))) (q (q (q (w 0xdc58d84f5058e 0xb8c38184f904aa 0x2d3c01682df05ca 0x338c4e087790062) (w 0x28cc3fe884910e2 0x3eb444e889b114e 0x434c13a82210d72 0x250c4b98971123e)) (q (w 0x24c487e8e670be2 0x40ec3998cfb004a 0x40435a403d801a 0x8fc06d409d981a) (w 0xf8c64c40a180ee 0x6405c8225082a 0x210c2ed86751736 0x4154079896f0382))) (q (q (w 0x21c45df89e10142 0x25c404e889d1146 0xf403b861d12e6 0x33ec01290fd1262) (w 0x399c2f8903b0e66 0x343998df1001a 0xbd424387928033 0xedc1ea855a807b)) (q (w 0xdc64c85a908fe 0x10540948eab065e 0x4b7c04b84f50822 0x25c437083111c62) (w 0x121c13a8a450086 0x177a03bc4fb093a 0x5c458d8625031a 0x1d943b182e31362))))) (q (q (q (q (w 0x8845458ce3005a 0x24c40828c81006e 0x121c24e807721a6 0x270442e8779093e) (w 0x1ff44248871177e 0x22944538a451466 0x9d444e88a31136 0x247c0c484fb0dc2)) (q (w 0x250c4b0897312e2 0x12d4857402d8032 0xc43248bcd027a 0x226c42189c120aa) (w 0x247c1109395113a 0x43f4498894312c2 0x340168731270a 0xe6405a402d8032))) (q (q (w 0x1de006831106ce 0x32643b485a90079 0x8941658411082a 0x415201ec4fb093a) (w 0x127c01e88432056 0x22945198bbf10ba 0x13ec04e889d1146 0x25844b989711262)) (q (w 0x43f411380071286 0x3401680770792 0x2f47be402d8032 0xf61888c5d024e) (w 0xd401e860b0775 0x1e440c980eb1f0e 0xe2a01ec3110c12 0x41c01d83c11ce2)))) (q (q (q (w 0x289c2c181db136a 0x413a01dc275006e 0x26a04bc6ad076a 0xec41e893ab03b6) (w 0xcbc01b80970076 0xf439680f312de 0x121c24e819301d6 0x270442e8779093e)) (q (w 0x229c3958a3313c2 0x2274451889b114a 0x247c27d818904ea 0x1e444a1896112e6) (w 0x8c11383110c12 0xee00c800d005a 0x127404b8d2907f5 0x217401b849f090e))) (q (q (w 0x1cac4218a331382 0x88444e889b114a 0x62427d82750dca 0x25cc48f90d31262) (w 0x173401d894312c2 0x64006802d0046 0x27c9928862806f 0x8f405391b10526)) (q (w 0x25bc20086f90c16 0x364003802101e6 0x12842438043283a 0x28cc5df885d0ef2) (w 0x227445188a5114e 0x25cc498809d09f6 0xdc03b894312c2 0x3400c802d0046)))))) (q (q (q (q (q (w 0x33bc06e4019844e 0x4f2c1b88ec11e46 0xe5c01281cb0392 0x3f2c1e390bb19f6) (w 0x1ccc81d8e670a72 0x6425f908b001a 0x963998df08043 0x4f481889c30061)) (q (w 0xf400b81971262 0x60c0b091590ca6 0x8401180250032 0x4cc0ad402d801a) (w 0x66c4cc8f31212a 0xd47be89fb0832 0x1e440c980eb1f0e 0x80401183110c12))) (q (q (w 0x3400c8021004a 0x3a7c1c44031805a 0xaac007809301f2 0xdc26192a0806f) (w 0x24c41988b4f00b6 0x229c4e087790062 0xb407990311136 0x8c8ac8201097e)) (q (w 0x940b0818304ea 0x8600c800d0042 0xdbc8b5848901bd 0x3f2c81381ef2176) (w 0x9625f800d0e66 0x9410083a122b1 0x30c00680190042 0x8629483388033)))) (q (q (q (w 0x2772016d09b0835 0x1cc40b24031a3c2 0x1ccc05880da806f 0x2a1c9e689428077) (w 0x37435d84db113a 0x31c1b8939d042a 0x14e41e390bb205e 0x426c48491e50e66)) (q (w 0x24c400c8f3d01b6 0x37201ec00d0076 0x40bc0638371273a 0x12fc29c83c72176) (w 0x36c01d909b007a 0x210a01dc00d0e66 0x227401ed13b0736 0x479401b80f30d76))) (q (q (w 0x3401d90550032 0x1aec525932280ef 0x3c8c0738843113a 0x3cf487e93cb06e2) (w 0x3f2c1e390bb00ee 0x479439990550a72 0x1de01d8019001a 0x427a04bc73321c1)) (q (w 0x276c70f8b31010a 0x250c48f896f1262 0x3dec7e5832f1086 0x27043bc80971e7a) (w 0x226c4538a870ffa 0x8c07986bb113a 0x3448491e500ee 0x4b4a03bc03b0032))))) (q (q (q (q (w 0x4645f88e9d0146 0x118c9b0831326d6 0xf1c0188f9713d6 0x34399815f1f96) (w 0x12541ef4031897e 0x3cdc07384bd0ad6 0x42ec9e58f2306e2 0xc429c8fcb078e)) (q (w 0x12fc01d800d0e66 0x3a74871403180ee 0x4f3c2b3841b17e2 0x3ca411a80e7062a) (w 0xc429c8fcb078e 0x343998077097e 0x415487e8a6c8063 0x75c498821d0142))) (q (q (w 0x644848031195e 0x9435d403b801a 0xa5c05080f30076 0x3400c91e50062) (w 0x360408940258186 0x1da43b287930f4e 0x121c671849d1a4e 0x25cc27d872b1b5a)) (q (w 0x28cc4b08971123e 0x217444d89c1113a 0x44ec4a186b9114a 0x2eec0dc4031a3ca) (w 0x42bc25784bb1b0a 0x22745198a871086 0x2bd467280150d76 0x313c79e8177152a)))) (q (q (q (w 0x2f3401b82090d12 0xc439883f90c92 0x6401291e51212 0x94845839b001a) (w 0xc401b8f3c8077 0x1ae444e90551086 0x2424012803b23ca 0xc61cd800d0032)) (q (w 0x4154421889d031d 0x3fc37081610076 0x9401881830436 0x107a018c0191212) (w 0xde32989dd0706 0x326201dcc3b0c7d 0xed45df8d8d24ee 0x2160cb81cc80ef))) (q (q (w 0x127c24e803b00ee 0x13ec24388431a4e 0x258489d891f12e6 0x226c4e088a30b9a) (w 0x28cc11788a510ba 0x15dc4a186b9113a 0x6d45234077a3ca 0x39c41c6823706fa)) (q (w 0x228c5df8d8d006e 0x1aac01d88a70ef2 0x1ae444d89c10aee 0x127404287090b9a) (w 0x121c48f89731262 0x194c452885d0046 0x127c3728909045e 0x2274519896109f6))))))) (q (q (q (q (q (q (w 0x1c2403b89430d72 0x194c8f280231212 0xee7af8768806f 0x6b43b283b309dd) (w 0x2ac69282f3148e 0x26c43de803b0dca 0x349c24f87930f12 0x1cac243849d0262)) (q (w 0x247c4b9896f09f6 0x8bc4a189612276 0x21743bc803701e6 0x28cc4248bbf1382) (w 0x228c44d88a5114e 0x479448486b9113a 0x34018908b0046 0x32018c019004a))) (q (q (w 0x116201bc0312056 0x73c1b3834f1f52 0x210c7d7822b1262 0x235c27d82450e12) (w 0xf1203bca331b5a 0x40c40f8d8d24ee 0xe2b887650006 0x229c3bc89e100ed)) (q (w 0x25cc079849d0006 0x121c27d8d27093e 0x25844b788a510ba 0x2efc44e8a33045e) (w 0x8b406940779146 0x333c2c181690762 0x9944789085027a 0x24c41b3806d1f52)))) (q (q (q (w 0xc03b86ab0dca 0x2a1c4b980f3093a 0x228c4f08775177e 0x25bc11788a70ef2) (w 0x229442e84870e56 0x235c27d849f1a4e 0x227451989611b5a 0x5b454540038d72)) (q (w 0x25c482a85270dc6 0x121c00180232492 0x24244b0896f09f6 0x229442e889b0062) (w 0x479401b86b9113a 0x250c00680250032 0xe06180252116 0x147407d400d8c22))) (q (q (w 0x9613685be8033 0x3c42018cb110005 0x66001874d0032 0x29ec60681f727e5) (w 0xc00c83f71182 0x8c40d98302806f 0xde437380491962 0x338c3b240498006)) (q (w 0x8bc4d888030092 0x2d941a4834b0a66 0x45c44b889b917a2 0x28ac48f89092276) (w 0x227444d8a33150e 0x25cc01b827f0d72 0x94001403792f2 0x48c0c04025806e))))) (q (q (q (q (w 0x235c0e881d903fa 0x399471e8ac311e2 0x1b6c12283790582 0x1265b28e0301c2) (w 0x8bc0248ec90f29 0x380c5b2832f0a66 0x28cc5df87751456 0x1ad444e88a31136)) (q (w 0x45c401b80030a8e 0x94484897312e2 0x2c82882148093 0x2b0a024c0370092) (w 0x380c0ec80e10dc6 0x115c4f08a2b1002 0x28a45e488a31136 0x3cc82a896f0d6a))) (q (q (w 0x1b6c01289090092 0xde44b9917112e2 0x25e401b82450006 0xde0c38214804b) (w 0x24da012c0310049 0x2db447b404980f2 0x1de492898512fa 0x1e6001825f0419)) (q (w 0xc18584cb11ae 0x12cc4a94085897e 0x26e01284c7012f 0x27e153811d0389) (w 0x286001874d040a 0x15ac1d58473146d 0x2d947018527065e 0x4744b880a78c42)))) (q (q (q (w 0x1d3418584cb11ae 0x228c5df84bf0006 0x9fc35b889b1456 0x5ac67b88fe8157) (w 0x28ac0558931221e 0x9fc4b986b71136 0x26c00580250142 0x233204dc0031622)) (q (w 0x28ac46788db19ee 0x28635b889b0996 0x345f882dd141d 0x36001874d054a) (w 0x131c12f831f12b1 0x2ae25f800302ea 0x9405580850141 0x3413f809b01e6))) (q (q (w 0x345c79e8842810b 0x227404280790616 0xc006827f0d6e 0x41540798025097e) (w 0x31cc050400d8136 0x640248077013e 0x3cc01280030e9a 0x233200cc00d0136)) (q (w 0x132c46c88c9111a 0x2e1c4bd4049a0aa 0x159a03bc92311ea 0x451405385271aae) (w 0x28ac024811d00ee 0x228c44d8bbf13c2 0x6413f89730d6e 0x1d3482a90d1001a)))))) (q (q (q (q (q (w 0x3cc01284bf0006 0x360018b110136 0x23c200ccd2f04ed 0x123c00c40499f06) (w 0x6600182990912 0x1de00182b30585 0x34bc1eb83cf08e1 0x642b1851b04ee)) (q (w 0xa643a690510a46 0x45aa00cc0770006 0x9425f80190c9a 0x132c0b588ca8033) (w 0x1e678880779262 0xa440e2811b00ad 0x1e4001874d24a2 0x3400c80030e9a))) (q (q (w 0x15c9284079804a 0xc1c38040578006 0x147402b807706a2 0xc3a680791aae) (w 0x96012800d0032 0x34bc69d8b372049 0x2dd40368015134a 0x64012811d0536)) (q (w 0x2c4400680030e9a 0x131c4ac400d8006 0x3600689788033 0x2412012cdad12c1) (w 0x15e483890f00b2 0x237446a805911a5 0x22745198057004a 0x343c0068201181a)))) (q (q (q (w 0x4b8457c40258006 0x15e001831b1576 0xc3202cc5bb1535 0x35c07487110f72) (w 0x258427d852b019e 0x226c515889d0dba 0x1de100827f0d72 0x1e62e6800d0582)) (q (w 0x1c4402cc61d00b1 0x25842958085a1de 0x1ae444d8a2b0dba 0x21204dc20104fe) (w 0x226c51580251a2e 0x1e404d8024810b 0x42c06a4079801a 0x14ac27d8b6503ba))) (q (q (w 0x212436e807712c2 0x217444d8a2b113a 0x80413f86b9114a 0x34160802507c2) (w 0x226c515807907ee 0x34100827f0d72 0x1dc152805680ef 0x2149f940578006)) (q (w 0x1de02b800d0402 0x2c7c4dc805912c5 0x28ac295891d125e 0x1dc10093f31136) (w 0x25cc006802500ae 0x28ac36e926a804b 0x3410086b51136 0x500a02bc0250016))))) (q (q (q (q (w 0x4f0202bc057001a 0x28ac068405989f6 0x258410086bd1136 0x31cc005800d12e2) (w 0x15e4b98057004a 0x30e415b87b901d1 0x293a03bc6dd09f6 0x1af41a1889b1456)) (q (w 0x258448f82011262 0x94639800b001a 0x14ac03b402580ae 0x15e44d8a2b113a) (w 0x130c35c80778986 0x1e600689610582 0x20c8ac80571819 0x258416080250006))) (q (q (w 0x1e202bc00d123e 0x15e48f805704fe 0x25ca03cc5a9012d 0x22ac03b405780ae) (w 0x303444d8a2b0a56 0x25bc259915900ef 0x258413f801b145e 0x24c41a186df001a)) (q (w 0x1da02bc91f00ae 0x15c0418953099a 0x344b080250006 0x1caa012c973123e) (w 0x235c484804f050e 0xa02bc00d12c2 0x1de02b80251c7a 0x1dc498864d0035)))) (q (q (q (w 0x6e0128057001a 0x15e00183511bd1 0xca203bc0ed1ad5 0x226c5158ea30ade) (w 0xc14882010d6a 0xc9fc8024810b 0x27e0938f008137 0x4e42f684372071)) (q (w 0x46c430584290252 0x9400185bf0636 0x26e04d801a8143 0x258404d800b0109) (w 0x9400d800d0142 0x9740f08fe8810b 0x28ac701832f0656 0x23c414786bd1136))) (q (q (w 0x2c10088d712e2 0x16fc18d800d0136 0x94001801b0522 0x854169409b810a) (w 0xc9288043034a 0x28ac9e28e028143 0x2840058b911136 0x21404d896112e2)) (q (w 0x34001801b0522 0x364bc8973004a 0x3400dce890005 0xc39a93ba804b) (w 0x21482a803c810b 0x9fc07986b7113a 0x5072012c025001a 0x216001803d8e6a)))))))) (q (q (q (q (q (q (q (w 0x81c81f8c1713e5 0x2148f0866502a6 0xd74393846f0036 0x39640018bb10e6a) (w 0x6e001800d004a 0x258446b84fb16ed 0x3401e8024810b 0x2c042403d8006)) (q (w 0x9400d89090222 0x396401e8003001a 0x6e0068003004a 0x3439a93bb01ed) (w 0x3b02012c01b0006 0xf1c79184630c66 0x37c454e8af70a72 0x3bb4136851d0e6a))) (q (q (w 0x9400d831b001a 0x1dc0d1400d8006 0xf600680c2804b 0x1d2c320860509a9) (w 0x4bc07740778006 0x19340098b168137 0x6cc68440a18532 0x140c54392a51dfa)) (q (w 0x1aec5bb889d0a0e 0x4a9409e809a814f 0x21144e087ef1e1a 0x440204dc5b51076) (w 0x1e0c78682e90316 0x17c2c98763027a 0xfac14e807b0546 0x128c11782550786)))) (q (q (q (w 0xa7c2da83430136 0x17e02786dd0006 0x23a03dd1a10755 0x23e00180e50562) (w 0x29c01a811500bd 0x16d40b18e8d161e 0x26c02784a3077e 0x17e001803d053e)) (q (w 0xf402f8e8d0585 0x24244a98c8d1262 0x247c4b888d72276 0x9fc03b8e8912f2) (w 0x30c10985b50142 0xc14f808f22d6 0x21c484405f807a 0x28413f896111ae))) (q (q (w 0x1de00182130b6a 0x258448f8e411261 0x394033808792f2 0x28413f8e8900ee) (w 0xc01e82130b6a 0x12cc02f80c322b2 0x4541ad83ac80bf 0x1aec9a0889c80cf)) (q (w 0x41548b5827f0dba 0xa7c01880c32646 0x1de02f803d0006 0x235c484904512a5) (w 0x4154421889d12de 0xc2c092408f8dba 0xc14c90830006 0xc061829f011e))))) (q (q (q (q (w 0x1dc02f803d0062 0x1de19a80028063 0xf403b803112f1 0xae4168807c8063) (w 0x47407282b109b6 0xc601e80310006 0xc499180851211 0x1f602f803d0c06)) (q (w 0x17043a584910b1d 0x147a042c0030426 0x2ecc527408f8dba 0xcbc4b0852b09f6) (w 0xa641d78af301f2 0xc109874b011e 0x80402f8031007a 0x1d2c2488a3d0062))) (q (q (w 0x21400182130b82 0x1dc4bc803d00fa 0x30435a407d807a 0x19b4991915912c2) (w 0xc404286030b9a 0x1dc4bc803d00be 0x4c8c3be4085807a 0x17c042915920b6)) (q (w 0xf403e81850186 0x1dc4bc80310006 0x2a1455f4031807a 0xc4001874b0636) (w 0xf248378031807a 0x1644bc405f807a 0x3edc35d889b12c2 0x3340528691161e)))) (q (q (q (w 0x309c806907d0146 0x4a410080490756 0x214c02b8e3d1752 0xf2402f830b06a2) (w 0xf43a580310186 0x1fc1e540578006 0xa440018ebb009a 0x13601e800300ae)) (q (w 0x33c01c84151365 0x13ec39584f109da 0x18d40ee889d1092 0x1ae444d8a2b0e22) (w 0x30413f852b0dba 0x9fc35c801b0cda 0x1dc4bc8961009a 0x6e4b084c30036))) (q (q (w 0xe67db90551355 0x128c24f8ced03a9 0x15e5198a8719c6 0x4e1200dc01b0185) (w 0x456202fc0030e96 0x21a03ec2010106 0xc4478891f04f2 0x6c03e800d00be)) (q (w 0x3403b8003009a 0x434264401b8186 0x1f04020800100ba 0x33b41198d7b1c12) (w 0x2a1c67187b30946 0x140c44e88a51466 0x132c5bb86bb0a0e 0x3392000c21d009e)))))) (q (q (q (q (q (w 0x87401c80011d2a 0xde448489310996 0x12436e85470006 0x235c00d8c8d0062) (w 0xe601888f112e2 0x962020c29b01f9 0x247c14d82b90de2 0xc01c811d0062)) (q (w 0xa8c6a240398036 0x12542d9808917e2 0xc08e874d0de2 0x339424a86ce809b) (w 0x4446b80010b36 0x6c2a3803106f2 0x139402640018006 0x4fc0318768809b))) (q (q (w 0x3c3465987870f06 0x8bc67683c31522 0x2a1c02b8a2b1382 0x1aec44e889b1466) (w 0x1b7474885730686 0x1346728953098e 0xc45b6896f0002 0x468462640018036)) (q (w 0x46468930809b 0x6c48489712276 0x23c401c824504fe 0x1dc4bc40018062) (w 0x6c58880c30002 0x32000c03d0006 0x30c00d80012076 0x25da001c0750003)))) (q (q (q (w 0x19c12b400d8002 0x6e3aa82130532 0xdb2018c30900f5 0x25dc46b8029009e) (w 0x46e201cc0030002 0x4fc496c813b02ba 0x103c4bb403d8c82 0x227401e80011262)) (q (w 0x4fc40248ce50d76 0x45ac4848e8b0072 0x13c8db40399d16 0x25e446b80290996) (w 0xf6000890912ee 0x12644e8a331c4d 0x25dc46b804f0d72 0x9fc01e8dcd22d6))) (q (q (w 0x30c00089090072 0x1cf432483c68073 0x27dc1ca40398072 0x35da01eccef0b66) (w 0x6e8f2827f0036 0x3202bcb951139 0xe4039866d1482 0x254a00dc9090036)) (q (w 0xe400d84c7007a 0x19042da8bc48037 0x6e00d80c28073 0x380202bc0570d69) (w 0x46649d285e10d62 0x389a02ed1e51aee 0x227451988d7009e 0x17e00089770d6a))))) (q (q (q (q (w 0x17c031c07300ad 0x17e00089770cda 0x25dc0208dfb1285 0xb7c8b640418002) (w 0x466408e82c31c5a 0x247c6ae89430eaa 0x296420789310082 0x17435b889d14f6)) (q (w 0x25dc02f84cb11ae 0x13c02440418002 0x44bb88d7262e 0x1cc02e8a408093) (w 0x24244bb866d0092 0x29646fd40498002 0x176000894312ee 0x1fcc3268e35123d))) (q (q (w 0x2c24378894300ba 0x132c46b800f0816 0x166c7db84d70092 0x25bc48484950082) (w 0x44bb89790036 0x28cc027937c8083 0x254c26386b5113a 0x131c02b80012646)) (q (w 0x25dc020932312a6 0x400d866d1212 0x87400289308083 0x12600089092276) (w 0x41544bb80290646 0xc00d80410046 0x144644401b8002 0x10600182ff0a32)))) (q (q (q (w 0x13e5ba864d0029 0x25e200dc01b0185 0x32c6a1842b1e0e 0x100c37582fd0b9a) (w 0x296424c885d0dde 0x130c44e88a51ba2 0x25dc44989611a3a 0xc00d866d1212)) (q (w 0x69c100401b8002 0xa1c0d388d680a3 0x9fc8f289091aee 0x1c9200dc01b00bb) (w 0x84c44786a508c2 0x17e2da86490e7e 0x30a03ac24d2011 0xab46bb401b8036))) (q (q (w 0x41fc7b7407784fe 0x1ae444e8a5900de 0x98203dc00112ee 0x1b414d81a30b16) (w 0x1ec26588d70d8a 0x1e1418682ea80f7 0x37bc7658e130ece 0x296451589c11b36)) (q (w 0xc4bb889d1136 0x25c005407f8002 0x44ec020807f0d6e 0x25cc4bc807b123e) (w 0x6c1f0807712ee 0x3872020c0011212 0x132446b40778006 0x1ee7328e3d11e2))))))) (q (q (q (q (q (q (w 0x3b2c70981f10f09 0x1ecc4e0807b123e 0x1dc2078931114a 0x366c6f787670f82) (w 0x226c515889d14b2 0x131c70a89731d7e 0x10410a890912a6 0xde400d897912ee)) (q (w 0x1ee00080030a8e 0x1ec13f8e651aed 0x3afc44e840f1262 0x25dc4a98973098e) (w 0x4484801b0082 0x35dc143808c8083 0x7440c0407b84fe 0x1e12015c0030056))) (q (q (w 0x1c44070802b0f9a 0x366c6f7920f145e 0x29645df8a2b1c9a 0x25dc4b9897912de) (w 0x1adc44e88a31136 0x24242a383e100ba 0xc00d804101e6 0x14141dc402b8002)) (q (w 0x76433c82290b0a 0xc63584c703a2 0x24137804480bb 0x1e140a283f3056a) (w 0x1741a689cf108e 0x1e0440587c300ee 0x1e2c3b6876701c2 0x366c6f78c6b0f0e)))) (q (q (q (w 0x20ac4f08a2b0f66 0x28cc52c840f177e 0x2274451889b114a 0x3afc9078bc91c2a) (w 0x25cc4bc896f098e 0x3cc015897712a6 0x151c00d89090082 0x26000800306f2)) (q (w 0x14144d7854b0051 0xae000800312ee 0x12482a907f0645 0x3cc015827f1946) (w 0x243a08977153a 0x2600080030036 0xae00080030115 0x25cc01580790015))) (q (q (w 0xac07993a68057 0x244bb908723ca 0x2600080030036 0x33c3c2852b03b9) (w 0xc44d8a2b1bb2 0xe3c32983e48057 0x37bc201802b12f2 0x24c452c84991b36)) (q (w 0x25cc68e8cdb113a 0x25842618dd11286 0x400189771126 0x6c004890900f6) (w 0xee001803a8057 0x1bbc6f7822b0f0e 0x22745198a591a7e 0x130c5c8835f1c2a))))) (q (q (q (q (w 0x2584484897312de 0x3cc00489771126 0xc000801b0056 0x2cc7da40098186) (w 0x123408d80308037 0x17f428489ae8057 0x447d40318006 0x11600186ec8083)) (q (w 0x59a024c00111c1 0x44a6405d8002 0x1e6000892880ef 0x22ba03dc00102e5) (w 0xc6fa407f8006 0x21e0018548810b 0x3ee2044c0031be5 0x483f408b8006))) (q (q (w 0x23e0018ed8811b 0x2f1a04bc0032571 0xc0de409b8002 0x28e00081c68143) (w 0x21e2052c0031bdd 0xc7af40a78006 0x2c60018ef88157 0x3752059c0010509)) (q (w 0xc01340b58006 0x2e60018a2e804f 0x26ba05ec00308a5 0xc20140c18006) (w 0x3260018430818f 0x7ca065c003019d 0x400240cd8006 0x31600180c4800b)))) (q (q (q (w 0x5ba067c00315c9 0xc15740d18002 0x356001810881a7 0x6000800306d9) (w 0xb2206bc0030645 0xc0fa40d98006 0xe001802e81b7 0x64c4f588870145)) (q (w 0x14d410c402f9e52 0x1a940158c448147 0x1d5410985b509aa 0xd4416b402b8c82) (w 0xcc32283e681bb 0xd4471e80748067 0x3ae47248d4280eb 0x296451587791d86))) (q (q (w 0x14ec26b856a81bf 0x38608a8755092a 0x38aa072c3ff27e9 0x12cc7f840e798a2) (w 0x3a624a84d707b6 0x13a075c3651cb9 0xc43c240ef81fa 0x14145fc403183e2)) (q (w 0x3ee61d8c2c81ef 0x28a07ed38306e9 0x89c00440a3868e 0x40e27f81588203) (w 0x4044bc89610402 0x3340558060820b 0x1f3448f82211e1a 0x129c02190b480c3)))))) (q (q (q (q (q (w 0xb7c1778767085e 0x378405880a71362 0xd1477f84c31b3e 0x28cc4b789611126) (w 0x227444d8a2b14b2 0x25e400489310d6e 0x2c653d81048157 0x4c8c02881a50d72)) (q (w 0x2ae00483790156 0x2ac05f93210d71 0x224c26181588157 0x29ec1bc897912c2) (w 0x471408080ab2636 0x2ac98d889d14b2 0x311c35140ab801a 0x19c05fc5f10052))) (q (q (w 0x2405787550522 0x3edc07785d480cf 0x336004829101e6 0x1e12083c7bf12e5) (w 0xbc4177849f085e 0x38b43e680a30a0a 0x235c2658f6f12de 0x2964519829101de)) (q (w 0x226c5158345113a 0x41c004896f0d6e 0x3344bc89310d6e 0x141407340a38156) (w 0x145c06f40ab8996 0x227444d88a7011e 0x23e05c86b705b2 0x3edc32680ab11ad)))) (q (q (q (w 0x24c464282e7011e 0x28c4b789791286 0x7a471340a3801a 0x235a055c1011c5a) (w 0x1adc26593230106 0x18206fc0090d72 0x227444d8a2b1382 0x25bc4bc893101be)) (q (w 0x4d49d240618146 0x250c043800281bf 0x2dcc06f88d6810f 0x227206fc0090d72) (w 0x21c4b080df0492 0x25cc2cd8fb72646 0x24c405c82e7011e 0x34b44b789791286))) (q (q (w 0x186051800d00c2 0x21e28c82f11c55 0x13a047c1010205 0x2492027c009140a) (w 0x23c48e40a38f7e 0xa9c26d80928173 0x2a5206fc009023a 0x296407b40e7934a)) (q (w 0x9ac12340ef913a 0x84c152811d1c02 0x3d9448f41038012 0xcd403041079262) (w 0xb9c261807e8213 0xa449889611286 0x43601491ca8217 0x42444e8a590046))))) (q (q (q (q (w 0x434a088c6b700c2 0x15ac07c838903d6 0x22e403f8779097e 0x24c44a18ec305ce) (w 0x125439e80230052 0x4c8c24a8b710a7e 0x1cf4088859b1f6e 0x18401181090216)) (q (w 0xe84004407f801a 0x694079819e8213 0x3bc2085c00900fe 0x24155811186ba) (w 0x1ab407d80208227 0x2e1423f8767123e 0x15c76a8bbd01b6 0x13fc5118d9f05de))) (q (q (w 0x228c5df8a591466 0x229442e889b1382 0x864b086b7113a 0x44c498915912a6) (w 0x42c2d1807300c2 0x227452c91c500fe 0x1fc08585a30d6e 0x24084801e81b7)) (q (w 0x3dc00380208217 0x4714085895322b2 0x4c6c44e8a591262 0x36c03980611f6e) (w 0x14b464840078202 0x1c00640218ab6 0xb141d98fd4800f 0x20b4192803b26be)))) (q (q (q (w 0x2ef421787830f0e 0x367c51181b71c4e 0xa42e6896109fe 0x28cc100896f01ee) (w 0x296449880f31092 0x1fc07986b7113a 0x31a003c00d000e 0x29642a5803b8a0a)) (q (w 0x18407986b7113a 0x3cc0cf807f000e 0x2ab47cc400780fe 0x1d0429c84db0c66) (w 0x6402b4061823a 0x1e003800c8033 0x16cc03fc291073d 0x296401d40db8012))) (q (q (w 0x3734085c6b9113a 0x2400380db00fa 0x24c49db896081b7 0x28ac35c858702c2) (w 0x471445988ad14f6 0x3bc35c40db81b6 0x456102810a8227 0x36e00393dd01b5)) (q (w 0x3a208cce8b000d 0x6ec8d240e98b66 0x3a2091c009182a 0x1c06d8119003e) (w 0xa4c1d140e98012 0x373400341198012 0x1c01e80da824b 0x43652c810c81b7))))))))) (q (q (q (q (q (q (q (q (w 0x81435c889d024a 0x24074800701b6 0x3a63df897881b7 0x302012c025000d) (w 0x49e01481258a0a 0xa9c0d280250016 0x9600480db0106 0x1bc4bc808f12c1)) (q (w 0x81435c8a7b000e 0x24003802506f2 0x24bc3df8966825b 0x4be53d8979011e) (w 0x1c49888070145 0x25e444d89c11456 0x36c00383db0147 0x1c09682050d72))) (q (q (w 0x302096c009004a 0x4b408a41318016 0x960048007004a 0x185208ac00b0249) (w 0x3c54089812d8256 0x8141ed810b0ca6 0x948158009003e 0x1bc8e24025800e)) (q (w 0x2c35b889d14b2 0x36c012800720a2 0xa4828811480df 0x1be06d800700de) (w 0x1adc2cd89a90015 0x1bc06d83db0146 0x10e4016406f800e 0x4ac29c85e92066)))) (q (q (q (w 0x395c00b940900ba 0x1c32983db2056 0x49c037802501b6 0x9606d8007007e) (w 0xd0c05a80850115 0xfe48f802d8442 0x2492037c6410639 0x4b54872402d805a)) (q (w 0x190414885e701da 0xfa042c009000e 0x2704515866d0aee 0x24c44bc86b71136) (w 0x1bc67280850b9a 0xfe0038335004a 0x17c401c8ce50249 0xfe0038025007e))) (q (q (w 0x25e449887bf0059 0x28ac2e680070aee 0x85435b889b1382 0xb449b4085804a) (w 0x3a400385771322 0x226c4e08a2b0b9a 0xb601282150d6e 0x14b423f80fb0f09)) (q (w 0x2c040db8973093a 0x2584110808701a6 0x141407b891f014e 0x194c2ab895322b2) (w 0x29641c28931005a 0x27044518bbf113a 0x1adc452885d1136 0x1c012803f042a))))) (q (q (q (q (w 0x21403f8008805b 0xfc012802d029a 0x4b407b407f800e 0x53403f86530b26) (w 0x1adc44e8a59005a 0x9401f8215000e 0xfe01c8006805b 0x9401f8ce5033d)) (q (w 0xb40bc403f805a 0x85435b889d14b2 0x44a016c03f004a 0x1414013403fa2b2) (w 0x1e0168025000e 0x45aa012ca9d00bd 0x1c006402780c2 0x193400980f0800f))) (q (q (w 0x30ba009c0090526 0x149c7e882df0166 0xcbc233846f0476 0x3a6404f8b5f0b0e) (w 0x99c78093e500da 0xb60049159000e 0x22028c0510402 0x12a028c05100fa)) (q (w 0x14ac197855501f2 0x22dc42e8979149e 0x17c46228c230632 0x1914350404b8012) (w 0x2c34154405f8916 0x2a402540618012 0x35a025c05f0be2 0x25e4527852b01b2)))) (q (q (q (w 0x31c4568a2b102e 0x258402590550052 0x84c13385c10a0a 0x412025c2b300c2) (w 0x4c8c35a8a7b0c9a 0x24c41bc80070096 0x2c435a404b80a2 0x1cc5ca405f9f6e)) (q (w 0x3edc35a889d00be 0x1441bc866d0096 0x17e13d891e8097 0x1fe48e827b11a9) (w 0x1cc041932300ad 0x1443368007214a 0x2472025c0090096 0x23c2028c8ef04f2))) (q (q (w 0x23a042c8d7051e 0x509444e408b94f6 0x99c2ea8008813f 0x12c051c04f000e) (w 0x240cc82468153 0x124c26982d0816b 0x2d407a8377140e 0x136c08e8e01048e)) (q (w 0xa848ca40b58012 0x3945678527065e 0x38410880bf0c3a 0x84c3aa8495182a) (w 0x17c02b40bf8a0a 0x4fec05f90172646 0x1c13380a9016a 0x238a02fc04b0cda)))))) (q (q (q (q (q (w 0x358a054c8fd051e 0x46541f682c31a5e 0x4e8458484d70eaa 0x4426b80e1233a) (w 0x182008c009009e 0x19c34e820b0c8a 0x110404f85f10166 0x2a4008811722d6)) (q (w 0x1c13380af009e 0x2402f804b0eaa 0xcbc1b082d08023 0xebc1d682df140e) (w 0x24c03580ad0416 0x136c08e801500c3 0x4463984ab0106 0x1d54003826700be))) (q (q (w 0x4600680090096 0x44003864d029d 0x1dc14580408097 0x19e99f800680bf) (w 0x1de479828b1289 0x12e008804b00cd 0x4d2033d32f000d 0x24e00493a50b82)) (q (w 0x46008804b00cd 0x214025ce930011 0x19e0038011200e 0x522009c1190025) (w 0x4400380131d26 0x3baa009c00900ce 0x1c133800902a2 0x9ec02440118022)))) (q (q (q (w 0x94c48f404980f2 0x19e06388b30fea 0x106020827900f1 0x339403e808b0d69) (w 0x31cc04184ab06f2 0x4c00880510082 0x18203cc009000e 0x1e43aa811d09b6)) (q (w 0x12ac04180150082 0x1c133801118e6 0x4c99780090026 0x18745e24011800e) (w 0x25bc90783f48027 0x1ad444d8a2b00c3 0x254c48f84cd0686 0x168c4bc893112c2))) (q (q (w 0x243268011034a 0x14ac04780d080f3 0x134407986b514f6 0x25e44b0807911ae) (w 0x2d6203cc01106f2 0x28ac1fa861d1aea 0x193466c86b51136 0x3ff41979051042a)) (q (w 0x2403c801112f2 0x1f409793f280f3 0xde400380830092 0x12600480790022) (w 0x1e403e8379025d 0x240088049042e 0x9ec05c4049801a 0x12203cca7b01aa))))) (q (q (q (q (w 0x296c02240498146 0x483c4dc408b8d6a 0x25e40fc889b1456 0x455a047c95312de) (w 0x18c04fc009034a 0x240d28011042a 0x27c35a89310f7e 0x2400881a5042a)) (q (w 0x124852800d12f2 0xb404d4049800e 0x11bc0678fd10346 0x4f45af852708ce) (w 0x3c040368e99065e 0x1c133808319a6 0x444bc80490016 0xcbc030402d8012))) (q (q (w 0x25e4003826719a6 0x35d42c840618022 0xcbc1fa861d00c2 0x25e4003826719a6) (w 0x226c5158049029a 0x186008802d042e 0x184020807900a1 0x1c0169159042e)) (q (w 0x444bc804906f2 0xb60248007010a 0x13c0fb808f123d 0x2401680111262) (w 0x13e027802c80a3 0x35ac13e84f900cd 0xf749638591027a 0x8e41d24061829a)))) (q (q (q (w 0xd496881e512b6 0x16c03580610012 0x47426d80df012a 0x24c41338051005a) (w 0x5400380410956 0x1240278083029a 0x1c04280090022 0x193499740118092)) (q (w 0x53c0038011005b 0x4499f80070022 0x1b45544011800e 0x282020c0110012) (w 0x99c08840498a0a 0x1ad2027c011000e 0x4c8c014805181de 0x94081800d22b2))) (q (q (w 0x240d280110046 0x15c424e83f0804b 0x278442e80990a26 0x254c52c8849020e) (w 0x17f42ff896112de 0x227445188a50b9a 0x141410b804900a2 0x8544b9893122b2)) (q (w 0x14142a580a08093 0x13c0088049004e 0x9e00481a5004a 0x11fc0bd80870041) (w 0x25844a98a5910ba 0x227445285fd0bfe 0x141410b801900a2 0x8610a91591262))))))) (q (q (q (q (q (q (w 0xde40088027153a 0x240d2802500e6 0x1c02790a5001a 0x45643368056804b) (w 0x7c0108ce5004f 0x1cc01283790082 0x70c981401f8012 0x940088007003e)) (q (w 0x1c0128085001a 0x86003802d003f 0x2682012c1f91235 0x7c01080110212) (w 0x33948ad402d800e 0x17c086889d005a 0x8c003801f0042 0x1cf4813402d8022))) (q (q (w 0x844d08011005a 0x23b2016c007003e 0x7e408491a70516 0x42dc4598a7b013a) (w 0x268402f802d0a0a 0x7c00880070042 0x1c00f814f0012 0xd5c39f9102800f)) (q (w 0x24109830514a6 0xea41aa80ac8023 0x7e08e875522da 0x4f042f888ad1edd) (w 0x1c182828900de 0x4f0445640218012 0x4c8c01080c712f2 0x1cc013889312c2)))) (q (q (q (w 0xa9c1238011034a 0x340048007060a 0x1ebc71e8082805b 0x9a020c009000e) (w 0x1cc0208ce5003e 0x1c01682a7060a 0x3dba00fc00d0012 0x28cc52c80ab0bfe)) (q (w 0x22744bc89530786 0x1c1608c0d177a 0x648ab8505042a 0x8541bc8073004f) (w 0xb6004801f034a 0x1065198a590155 0x6444e85fd0bfe 0xb048ac821700a2))) (q (q (w 0x6a2024c215000e 0xb41ab80490e82 0x7c182837900e6 0x340048007034a) (w 0xe9c0ef80dc805b 0x24153830506a2 0x29400d855a8093 0x25cc773847f049e)) (q (w 0x1c16089611126 0x296442e89530202 0x1f410b889d114a 0x25e403d80490106) (w 0xb4005800706f2 0x9a00dc009003e 0x1cc00d811f0106 0xb4005800706f2))))) (q (q (q (q (w 0x1ed200dc009003e 0x77c12183a500aa 0x294c1ab8de70252 0x9e00482a7060a) (w 0xb4013801b0019 0x4cc200dc007003e 0x224c06388b314f6 0x2409b861a803f)) (q (w 0x166c0ab9322804f 0x31a016c0090556 0xa024c6b914b6 0x6c4a189610a56) (w 0x1563268979009f 0x4cc202dd15900ad 0x141424f8a33113a 0xef4087801b0126))) (q (q (w 0x1254272800f0816 0x15602a80090b82 0x17e336915700c5 0xa419e8013159d) (w 0x290426380391236 0x4c8c016932f0a0a 0x1cc02f859b1286 0x1544bc866d0036)) (q (w 0xd940344013801a 0x18c403b402d8d66 0xa407f8acf0192 0x1c669820f065e) (w 0x15c00482950036 0xe628280731f6e 0x1c01c85b30059 0x4c02780090cda)))) (q (q (q (w 0x339402d402d92f2 0x4c3368073005a 0x1b407580e6805b 0x2414a8f0119a6) (w 0x13e01680070073 0x3b4c3c4822300c9 0xcec3e6833d1b9e 0x25bc48f8e7b0576)) (q (w 0x28ac4e0894311e2 0x2684039931b1136 0xf402ac0090036 0xb4009804f12f2) (w 0xb4672805e805b 0x60a009c00d0026 0x29ec00f8161031e 0x1401480f71166))) (q (q (w 0x8c00d8007003f 0x4cbc01f402d8026 0x57c016800c807b 0x322009c013000e) (w 0xfe014802d8a0a 0x22027c2ab0011 0xa94004405b852a 0x186182800880bf)) (q (w 0x22029c10100a5 0xa4400440638486 0x19e55f800880cb 0x22034c7990011) (w 0x3c04004406b861e 0x1de080830080df 0x2203cc2050011 0x9c4004407b9bce)))))) (q (q (q (q (q (w 0x260f6800880fb 0xcfc1bd85ff0061 0x15c12780cb00a2 0x130c35a80cf018a) (w 0x25e44b089430a56 0x4c079801b00e6 0xbc00f40318a0a 0x4c02e80070062)) (q (w 0xc94029401f8036 0x743c388330f42 0xc60398a45016e 0x4c2025c04b003d) (w 0x14600d80131342 0xc06a40538966 0x4c0399159042e 0xe295804b0036))) (q (q (w 0x18742f4812b002d 0x12cc4d0800b07de 0x258401789790006 0x17400385f1011a) (w 0x12c00f801b0026 0xc029803c8007 0x1414025801f0036 0x5e99680c08007)) (q (w 0x254c78f84c70001 0x10c25e846d08ca 0x5454a80910586 0x334c036800901d6) (w 0x16c326803900de 0xc26d8013000e 0xfd430e8ef28003 0xcf4818889b1456)))) (q (q (q (w 0x17c4079801b1286 0x448f8007011a 0x44da004c9790026 0x19643c889eb01c6) (w 0x3e027800f1de6 0x93c44e88490061 0x247c8ab903104ea 0x642fe85ff1286)) (q (w 0x2342e6801b00e6 0x2200ac0130a0a 0xc26d8007001e 0x3cc00a808d0be2) (w 0x25e2004c0010026 0x29c16f80550776 0x23428280091342 0x400d80070be2))) (q (q (w 0x5a004c01301e6 0x3cc00d891f0a0a 0x2600080090026 0xd2007c50500a1) (w 0x374c00a8cef064e 0x1c2f8808d006e 0x2400080030026 0x469c13a80248007)) (q (w 0x3044598a7b0d6a 0x12cc10a850517f2 0x24000801b0026 0x4001800f0006) (w 0x10bc0204001801a 0x93c5de889d036e 0x141400382c10d6a 0xde400091bb0007))))) (q (q (q (q (w 0xd4c0d0807a8013 0x141485280c0801f 0x1c01380010012 0x46c62280328013) (w 0x4e0338213009a 0x25e44b8905b012d 0x5603b81ab12de 0x2fe44598a7b2379)) (q (w 0x2401480010a0a 0x14140018bf88013 0xe35a889d14b2 0x2f200bc0012375) (w 0xc5c02382f9085e 0xc7168bf9093e 0x296442485051c4e 0x1adc265889d1466))) (q (q (w 0x1c16088d7029e 0x3f2004c0090002 0x20cc3de80890766 0x2fe4217801d0eda) (w 0x28cc52c88491c4e 0x2ef444e82fb05f2 0xb0435a8003049e 0x173400b8505000e)) (q (w 0x142428580148007 0x227452c8871018e 0x1c16086b50116 0x5600b80030052) (w 0x400a918f0059 0x5600180290012 0x25bc48f81431ded 0x1424160807711e2)))) (q (q (q (w 0x228c3ba80c90a16 0x4c6c44e8a59008a 0x1c00a800518e6 0x6601480090002) (w 0x8c0028c73007d 0x540048001000e 0xc1bc80188037 0x4c6c4518bbf04c6)) (q (w 0xc014800518e6 0x2400080070036 0x4a40314009802a 0x402406e80652456) (w 0xea00ac001000e 0x1ad444e8a590006 0x34004800100f2 0x18402f80128007))) (q (q (w 0x101a004c755001e 0x40a7400f8996 0x1d405888948027 0x3cc004806106f2) (w 0x3400380031f6e 0x48403440098002 0x1ac1a880eb019a 0x1c03080f30002)) (q (w 0x660018fb700be 0x44498081018d 0x1c44d2401b801a 0x1d54070807d2342) (w 0x3cc00080190036 0x3edc00380612646 0x42004c0090006 0x3cc00380090322)))))))) (q (q (q (q (w 0x2600193231f6e 0x38b47b7800f028d 0x17342828b95093e 0x1ae444e8a591466) (w 0x3c0148f6e801f 0x25e435c889d14b2 0x4c001800d0726 0x42a008c0170012)) (q (w 0x4c00b80110046 0xc079800d0012 0x4600088d68013 0x1fa009cdcd0011) (w 0x12445693fb00b2 0x48c2828013018e 0x3994030800100f2 0x258200bc0070012))) (q (q (w 0x24003802b0042 0x485240198a0a 0x5c28280190092 0x2403c80071cca) (w 0x2ec00740178002 0x1e4336828927e2 0x3e00b80010012 0x44282828d0091)) (q (w 0x1e400b800f1286 0x44a007c0090002 0x2ec004800100f2 0x390c0118029000a) (w 0x240008007001e 0x1401b8002800b 0x3394009800a800b 0x52001c0050006)))) (q (w 0x42a003c00700c2 0x1e4001800718e6 0x1e00280010012 0x1e400381490215) (w 0x1400480010006 0xc3001a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h105 h107 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u45 := (R (R (R Z4133 u50 50) u109 109) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1181,Z1846,(R Z2776 u50 50)⟩,⟨⟨Z554,Z3826,Z554,Z554⟩,Z1388,(R Z2033 u8 8),Z2888⟩,⟨⟨Z751,Z4049,Z751,Z751⟩,Z1502,(R u45 Z2333 45),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z1000,Z4156,Z1000,Z1000⟩,Z1595,(R Z2616 u59 59),Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1229 57),Z1905,Z2808⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,Z1410,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z2908⟩,⟨⟨(R Z787 u72 72),Z4071,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1525,(R (R Z2377 u106 106) u109 109),Z3247⟩,⟨Z1045,Z1630,Z2654,Z3415⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3712,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1949 70),Z2833⟩,⟨⟨(R u70 Z668 70),Z3883,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R u42 Z2234 42),Z3096⟩,⟨⟨Z905,Z4094,Z905,Z905⟩,Z1544,(R u107 Z2425 107),Z3300⟩,⟨(R u70 Z1095 70),(R u42 Z1698 42),Z2692,Z3470⟩⟩,⟨⟨⟨Z480,Z3764,Z480,Z480⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1993 71),Z2853⟩,⟨⟨(R u7 Z706 7),Z4030,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,(R u107 Z2259 107),(R u57 (R u45 Z3122 45) 57)⟩,⟨⟨(R Z949 u67 67),(R (R Z4140 u50 50) u114 114),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1570,Z2472,Z3317⟩,⟨(R u71 Z1142 71),Z1799,Z2724,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3610,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1196,Z1850,Z2783⟩,⟨⟨Z561,Z3830,Z561,Z561⟩,Z1392,Z2042,Z2892⟩,⟨⟨(R Z760 u8 8),(R (R Z4056 u50 50) u114 114),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1510,(R u45 Z2337 45),Z3211⟩,⟨⟨Z1004,Z4160,Z1004,Z1004⟩,(R Z1610 u64 64),Z2626,Z3376⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3654,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1274,(R u6 Z1920 6),Z2812⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1414,(R u107 (R u105 Z2197 105) 107),(R u57 Z2923 57)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4075,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1530,(R u45 Z2384 45),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z1063 6),Z1636,Z2664,Z3425⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3733,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1336,Z1958,Z2837⟩,⟨⟨(R u70 Z676 70),Z4015,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R u42 Z2238 42),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z921 u3 3) u17 17),Z4098,(R (R Z921 u3 3) u17 17),(R (R Z921 u3 3) u17 17)⟩,Z1552,Z2436,Z3304⟩,⟨(R u70 Z1102 70),(R (R (R (R Z1744 u66 66) u97 97) u106 106) u114 114),(R Z2697 u114 114),Z3498⟩⟩,⟨⟨⟨Z506,Z3786,Z506,Z506⟩,Z1376,(R u71 Z2000 71),Z2857⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2269,Z3178⟩,⟨⟨Z973,Z4144,Z973,Z973⟩,Z1575,Z2485,Z3321⟩,⟨(R u71 Z1150 71),Z1811,(R (R Z2748 u113 113) u125 125),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3615,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1204,(R u45 Z1860 45),Z2794⟩,⟨⟨Z577,Z3837,Z577,Z577⟩,Z1402,Z2049,Z2898⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,Z1514,(R u42 Z2342 42),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4164,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1617,(R (R Z2641 u113 113) u123 123),Z3384⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3666,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1292 u58 58),(R u6 Z1925 6),Z2817⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R u107 Z2203 107),Z3052⟩,⟨⟨Z856,(R (R Z4083 u50 50) u114 114),Z856,Z856⟩,Z1535,Z2392,Z3292⟩,⟨(R u6 Z1073 6),(R u1 Z1644 1),Z2678,Z3434⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3741,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1347 u59 59),(R u7 Z1971 7),Z2841⟩,⟨⟨(R u7 Z691 7),Z4019,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1453,Z2242,(R Z3104 u122 122)⟩,⟨⟨(R u81 Z928 81),Z4105,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1561,Z2444,Z3308⟩,⟨(R u7 Z1118 7),Z1752,Z2704,Z3508⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u73 73),Z3803,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1380,Z2005,Z2869⟩,⟨⟨(R u71 Z729 71),(R (R Z4041 u50 50) u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R u45 (R Z2299 u41 41) 45),(R Z3182 u64 64)⟩,⟨⟨Z977,(R (R Z4148 u50 50) u114 114),Z977,Z977⟩,Z1581,(R u57 Z2502 57),Z3331⟩,⟨(R u71 Z1156 71),Z1823,Z2753,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3632,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u72 72),Z1881,(R Z2804 u114 114)⟩,⟨⟨(R u45 Z590 45),Z3854,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1406,(R Z2060 u72 72),Z2902⟩,⟨⟨Z778,Z4064,Z778,Z778⟩,Z1519,(R u42 Z2348 42),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u81 Z1037 81),Z1624,(R (R Z2646 u113 113) u123 123),Z3390⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3696,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1312,(R u70 Z1941 70),Z2823⟩,⟨⟨(R u6 Z651 6),Z3879,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1422,(R u107 (R u105 Z2211 105) 107),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u81 Z876 81),Z4087,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1539,(R u107 Z2414 107),Z3296⟩,⟨Z1079,(R u1 Z1656 1),Z2682,Z3443⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),Z3760,(R (R (R Z472 u66 66) u73 73) u106 106),(R (R (R Z472 u66 66) u73 73) u106 106)⟩,Z1356,(R u7 Z1977 7),Z2846⟩,⟨⟨(R u7 Z700 7),Z4026,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2255 107),(R u57 Z3112 57)⟩,⟨⟨(R u81 Z935 81),Z4109,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1565,(R Z2460 u64 64),Z3312⟩,⟨(R u7 Z1127 7),Z1778,Z2713,Z3515⟩⟩,⟨⟨⟨Z550,Z3817,Z550,Z550⟩,Z1384,Z2022,(R Z2884 u64 64)⟩,⟨⟨Z739,Z4045,Z739,Z739⟩,Z1496,Z2329,Z3199⟩,⟨⟨Z992,(R (R Z4152 u50 50) u114 114),Z992,Z992⟩,Z1587,Z2601,Z3339⟩,⟨Z1168,Z1831,Z2761,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z3599,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R Z1186 u8 8),Z1847,(R Z2778 u50 50)⟩,⟨⟨Z555,Z3827,Z555,Z555⟩,Z1389,(R Z2034 u8 8),Z2889⟩,⟨⟨Z752,Z4050,Z752,Z752⟩,Z1505,(R u45 (R u42 Z2334 42) 45),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1001,Z4157,Z1001,Z1001⟩,Z1599,(R Z2618 u59 59),Z3372⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1232 57),(R u6 Z1912 6),Z2809⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3862,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1411,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z2909⟩,⟨⟨(R Z789 u72 72),Z4072,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1526,(R (R Z2378 u106 106) u109 109),Z3257⟩,⟨(R u81 Z1048 81),Z1633,Z2655,Z3417⟩⟩,⟨⟨⟨Z421,Z3713,Z421,Z421⟩,(R Z1321 u122 122),(R u70 Z1950 70),Z2834⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R u42 Z2235 42),Z3097⟩,⟨⟨Z907,(R (R Z4095 u50 50) u114 114),Z907,Z907⟩,Z1547,(R u107 Z2427 107),Z3301⟩,⟨(R u70 Z1097 70),(R u42 Z1704 42),Z2693,Z3472⟩⟩,⟨⟨⟨Z486,Z3767,Z486,Z486⟩,(R Z1373 u123 123),(R u71 Z1994 71),Z2854⟩,⟨⟨(R u71 Z714 71),Z4031,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,Z2266,(R u57 Z3123 57)⟩,⟨⟨Z951,Z4141,Z951,Z951⟩,Z1571,Z2482,Z3318⟩,⟨(R u71 Z1144 71),Z1800,Z2725,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3611,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1198,Z1851,Z2787⟩,⟨⟨Z564,Z3832,Z564,Z564⟩,Z1393,Z2043,Z2894⟩,⟨⟨(R Z761 u8 8),Z4057,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1511,(R u45 Z2339 45),Z3226⟩,⟨⟨Z1013,Z4161,Z1013,Z1013⟩,(R Z1612 u64 64),Z2627,Z3378⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3656,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1275,(R u6 Z1921 6),Z2813⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R u107 (R u105 Z2198 105) 107),(R u57 Z2925 57)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4076,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1531,(R u45 Z2385 45),(R Z3261 u125 125)⟩,⟨(R u6 Z1065 6),Z1637,Z2665,Z3427⟩⟩,⟨⟨⟨Z433,Z3735,Z433,Z433⟩,(R Z1344 u59 59),(R u7 Z1962 7),Z2838⟩,⟨⟨(R u70 Z677 70),Z4016,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,(R u42 Z2239 42),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z924 u3 3) u17 17),Z4099,(R (R Z924 u3 3) u17 17),(R (R Z924 u3 3) u17 17)⟩,Z1553,Z2439,Z3305⟩,⟨(R u70 Z1103 70),(R (R (R Z1745 u66 66) u106 106) u114 114),(R Z2699 u114 114),Z3500⟩⟩,⟨⟨⟨(R u107 Z507 107),Z3787,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1377,(R u71 Z2002 71),Z2858⟩,⟨⟨(R u71 Z723 71),Z4035,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,(R u45 Z2280 45),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z974,Z4145,Z974,Z974⟩,Z1576,Z2486,Z3325⟩,⟨(R u71 Z1152 71),Z1815,(R Z2750 u125 125),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3616,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1207,(R u45 Z1866 45),(R Z2800 u114 114)⟩,⟨⟨Z578,Z3839,Z578,Z578⟩,Z1403,Z2051,Z2899⟩,⟨⟨Z772,Z4061,Z772,Z772⟩,Z1516,Z2343,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u81 Z1031 81),Z4165,(R u81 Z1031 81),(R u81 Z1031 81)⟩,Z1618,(R (R Z2642 u113 113) u123 123),Z3385⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1293 u58 58),(R u70 Z1935 70),Z2819⟩,⟨⟨(R u6 Z647 6),Z3876,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,(R u107 Z2205 107),Z3072⟩,⟨⟨(R (R (R Z868 u2 2) u17 17) u50 50),Z4084,(R (R (R Z868 u2 2) u17 17) u50 50),(R (R (R Z868 u2 2) u17 17) u50 50)⟩,Z1536,(R u45 Z2396 45),Z3293⟩,⟨(R u6 Z1074 6),(R u1 Z1647 1),Z2679,Z3437⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3756,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1348 u59 59),(R u7 Z1973 7),Z2843⟩,⟨⟨(R u7 Z694 7),Z4020,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1454,Z2243,(R u57 Z3106 57)⟩,⟨⟨Z929,(R (R Z4106 u50 50) u114 114),Z929,Z929⟩,Z1562,(R Z2456 u64 64),Z3309⟩,⟨(R u7 Z1120 7),(R (R Z1768 u3 3) u43 43),Z2706,Z3509⟩⟩,⟨⟨⟨Z527,Z3806,Z527,Z527⟩,Z1381,Z2011,Z2871⟩,⟨⟨(R u71 Z730 71),Z4042,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R u45 Z2300 45),(R Z3183 u58 58)⟩,⟨⟨Z983,(R (R Z4149 u50 50) u114 114),Z983,Z983⟩,Z1584,(R u57 Z2505 57),Z3333⟩,⟨Z1158,Z1824,Z2755,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3633,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1220 57),(R (R (R Z1900 u69 69) u97 97) u109 109),(R Z2805 u114 114)⟩,⟨⟨(R u45 Z596 45),Z3858,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1407,(R Z2061 u72 72),Z2904⟩,⟨⟨Z781,Z4065,Z781,Z781⟩,Z1520,Z2369,(R Z3237 u59 59)⟩,⟨Z1039,Z1625,Z2647,Z3408⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3707,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1944 70),Z2824⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1423,(R u107 Z2214 107),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4088,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1540,(R u107 Z2415 107),Z3297⟩,⟨(R u70 Z1086 70),(R u1 Z1659 1),Z2683,Z3445⟩⟩,⟨⟨⟨Z474,Z3761,Z474,Z474⟩,Z1365,(R u7 Z1978 7),Z2847⟩,⟨⟨(R u7 Z701 7),Z4027,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2256 107),(R u57 Z3116 57)⟩,⟨⟨(R u81 Z937 81),Z4110,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1566,(R Z2461 u64 64),Z3314⟩,⟨(R u7 Z1129 7),(R u107 Z1780 107),Z2721,Z3517⟩⟩,⟨⟨⟨Z551,Z3823,Z551,Z551⟩,Z1385,Z2023,(R Z2885 u64 64)⟩,⟨⟨Z745,Z4046,Z745,Z745⟩,Z1497,(R u45 (R u42 Z2330 42) 45),Z3200⟩,⟨⟨Z994,Z4153,Z994,Z994⟩,Z1588,Z2607,Z3341⟩,⟨Z1172,Z1833,Z2762,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3602,Z141,Z141⟩,Z1193,Z1848,Z2781⟩,⟨⟨Z556,Z3828,Z556,Z556⟩,Z1390,Z2038,Z2890⟩,⟨⟨Z755,Z4051,Z755,Z755⟩,Z1508,(R u45 (R u42 Z2335 42) 45),(R Z3208 u125 125)⟩,⟨⟨Z1002,Z4158,Z1002,Z1002⟩,Z1608,(R Z2619 u59 59),Z3373⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3651,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1235 57),(R u6 Z1915 6),Z2810⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3863,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1412,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2910⟩,⟨⟨(R Z791 u72 72),Z4073,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1528,(R (R Z2380 u106 106) u109 109),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z1054 u69 69),Z1634,Z2656,Z3422⟩⟩,⟨⟨⟨Z424,Z3715,Z424,Z424⟩,Z1322,(R u70 Z1951 70),Z2835⟩,⟨⟨(R u70 Z673 70),Z3885,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,(R u42 Z2236 42),Z3098⟩,⟨⟨Z916,Z4096,Z916,Z916⟩,Z1549,(R Z2432 u109 109),Z3302⟩,⟨(R u70 Z1099 70),(R (R Z1716 u2 2) u50 50),(R Z2695 u114 114),Z3488⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3773,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1997 71),Z2855⟩,⟨⟨(R u71 Z717 71),Z4032,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,Z2267,(R u57 (R u45 Z3124 45) 57)⟩,⟨⟨Z952,Z4142,Z952,Z952⟩,Z1572,Z2483,Z3319⟩,⟨(R u71 Z1146 71),Z1803,Z2726,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3613,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1200,Z1852,Z2788⟩,⟨⟨Z575,Z3833,Z575,Z575⟩,Z1394,Z2045,Z2896⟩,⟨⟨(R Z763 u8 8),Z4058,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1512,(R u42 Z2340 42),Z3227⟩,⟨⟨Z1019,Z4162,Z1019,Z1019⟩,(R Z1613 u64 64),Z2630,Z3380⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3661,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1286,(R u6 Z1923 6),Z2814⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R u107 (R u105 Z2200 105) 107),(R u57 Z2927 57)⟩,⟨⟨(R (R (R u81 Z840 81) u89 89) u113 113),Z4077,(R (R (R u81 Z840 81) u89 89) u113 113),(R (R (R u81 Z840 81) u89 89) u113 113)⟩,Z1533,(R u45 Z2386 45),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z1069 6),Z1638,Z2666,Z3432⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3737,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2839⟩,⟨⟨(R u70 Z679 70),Z4017,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1450,Z2240,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u81 Z925 81),Z4100,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1555,Z2440,Z3306⟩,⟨Z1110,Z1746,Z2700,Z3501⟩⟩,⟨⟨⟨(R u107 Z510 107),Z3789,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1378,(R u71 Z2003 71),Z2859⟩,⟨⟨(R u71 Z726 71),Z4036,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R u45 (R Z2297 u41 41) 45),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z975,Z4146,Z975,Z975⟩,Z1578,Z2487,Z3327⟩,⟨(R u71 Z1153 71),Z1817,(R (R Z2751 u113 113) u125 125),Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3619,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),(R u45 Z1869 45),(R Z2801 u114 114)⟩,⟨⟨Z579,Z3840,Z579,Z579⟩,Z1404,Z2054,Z2900⟩,⟨⟨Z775,Z4062,Z775,Z775⟩,Z1517,Z2345,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z1034,Z4166,Z1034,Z1034⟩,Z1621,(R (R Z2644 u113 113) u123 123),Z3386⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3689,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1294 u58 58),(R u70 Z1938 70),Z2820⟩,⟨⟨(R u6 Z648 6),Z3877,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,(R u107 (R u105 Z2207 105) 107),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u81 Z872 81),Z4085,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1537,(R u45 Z2398 45),Z3294⟩,⟨(R u6 Z1076 6),(R u1 Z1650 1),Z2680,Z3439⟩⟩,⟨⟨⟨Z459,Z3758,Z459,Z459⟩,Z1353,(R u7 Z1974 7),Z2844⟩,⟨⟨(R u7 Z695 7),Z4024,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R Z2248 u43 43),(R u57 Z3110 57)⟩,⟨⟨Z931,Z4107,Z931,Z931⟩,Z1563,(R Z2458 u64 64),Z3310⟩,⟨(R u7 Z1122 7),(R (R Z1772 u3 3) u43 43),Z2710,Z3510⟩⟩,⟨⟨⟨Z528,Z3811,Z528,Z528⟩,Z1382,Z2016,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z732 71),Z4043,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R u45 (R Z2301 u41 41) 45),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z987,(R (R Z4150 u50 50) u114 114),Z987,Z987⟩,Z1585,(R (R Z2511 u17 17) u50 50),Z3335⟩,⟨Z1163,Z1825,Z2756,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3635,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1223 57),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2806⟩,⟨⟨(R u45 Z599 45),Z3859,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1408,(R Z2062 u72 72),Z2906⟩,⟨⟨Z784,Z4069,Z784,Z784⟩,Z1522,Z2371,Z3245⟩,⟨(R u81 Z1041 81),Z1626,Z2652,Z3412⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3708,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1946 70),Z2829⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1426,(R (R u107 Z2221 107) u123 123),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,Z1541,Z2416,Z3298⟩,⟨(R u70 Z1091 70),Z1693,Z2690,Z3446⟩⟩,⟨⟨⟨Z475,Z3762,Z475,Z475⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1988 71),Z2849⟩,⟨⟨(R u7 Z703 7),Z4028,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2257 107),(R u57 (R u45 Z3117 45) 57)⟩,⟨⟨(R u81 Z939 81),Z4111,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1567,Z2470,Z3315⟩,⟨(R u7 Z1130 7),(R u107 Z1789 107),Z2722,Z3519⟩⟩,⟨⟨⟨Z552,Z3824,Z552,Z552⟩,Z1386,Z2025,Z2886⟩,⟨⟨Z746,Z4047,Z746,Z746⟩,Z1499,(R u45 Z2331 45),Z3204⟩,⟨⟨Z998,Z4154,Z998,Z998⟩,Z1590,Z2613,Z3351⟩,⟨Z1176,Z1835,Z2767,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3606,Z161,Z161⟩,Z1194,Z1849,Z2782⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,Z1391,Z2040,Z2891⟩,⟨⟨Z758,Z4055,Z758,Z758⟩,Z1509,(R u45 (R u42 Z2336 42) 45),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1003,Z4159,Z1003,Z1003⟩,(R Z1609 u64 64),(R Z2620 u59 59),Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3653,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,(R u6 Z1918 6),Z2811⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,Z1413,(R (R u42 Z2143 42) u58 58),Z2911⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4074,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1529,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1057,Z1635,Z2657,Z3424⟩⟩,⟨⟨⟨(R u42 Z425 42),Z3725,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1333,Z1952,Z2836⟩,⟨⟨(R u70 Z674 70),Z3886,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1436,(R u42 Z2237 42),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z919 u3 3) u17 17),Z4097,(R (R Z919 u3 3) u17 17),(R (R Z919 u3 3) u17 17)⟩,Z1550,Z2435,Z3303⟩,⟨(R u70 Z1100 70),(R (R (R (R Z1743 u66 66) u97 97) u106 106) u114 114),(R Z2696 u114 114),Z3491⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u43 43),Z3784,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1375,(R u71 Z1999 71),Z2856⟩,⟨⟨(R u71 Z720 71),Z4033,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,Z2268,Z3158⟩,⟨⟨Z964,Z4143,Z964,Z964⟩,Z1573,Z2484,Z3320⟩,⟨(R u71 Z1148 71),Z1804,(R (R Z2747 u113 113) u125 125),Z3563⟩⟩⟩,⟨⟨⟨⟨Z187,Z3614,Z187,Z187⟩,Z1202,(R u45 Z1857 45),Z2793⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,Z1395,Z2048,Z2897⟩,⟨⟨Z769,Z4059,Z769,Z769⟩,Z1513,(R u42 Z2341 42),Z3231⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4163,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1615,Z2639,Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1291 u58 58),(R u6 Z1924 6),Z2815⟩,⟨⟨(R u6 Z642 6),Z3874,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R u107 Z2201 107),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z845,Z4082,Z845,Z845⟩,Z1534,Z2390,Z3291⟩,⟨(R u6 Z1071 6),Z1639,Z2667,Z3433⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3739,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2840⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,Z1451,Z2241,(R Z3103 u123 123)⟩,⟨⟨(R u81 Z926 81),Z4101,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1560,Z2442,Z3307⟩,⟨(R u7 Z1116 7),Z1749,Z2703,Z3505⟩⟩,⟨⟨⟨(R u107 Z519 107),Z3801,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1379,(R u71 Z2004 71),Z2862⟩,⟨⟨(R u71 Z727 71),Z4040,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R u45 (R Z2298 u41 41) 45),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z976,(R (R Z4147 u50 50) u114 114),Z976,Z976⟩,Z1579,(R u57 Z2499 57),Z3328⟩,⟨(R u71 Z1155 71),Z1820,(R (R Z2752 u113 113) u125 125),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3620,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1212 u72 72),(R Z1875 u5 5),(R Z2802 u114 114)⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,Z1405,(R Z2059 u72 72),Z2901⟩,⟨⟨Z777,Z4063,Z777,Z777⟩,Z1518,(R u42 Z2346 42),(R Z3235 u64 64)⟩,⟨⟨(R u81 Z1035 81),Z4167,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1623,(R Z2645 u123 123),Z3388⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3690,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1295 u58 58),(R u70 Z1940 70),Z2821⟩,⟨⟨(R u6 Z650 6),Z3878,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R u107 (R u105 Z2209 105) 107),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u81 Z873 81),Z4086,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1538,(R u107 Z2413 107),Z3295⟩,⟨(R u6 Z1077 6),(R u1 Z1653 1),Z2681,Z3441⟩⟩,⟨⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),Z3759,(R (R (R Z469 u66 66) u73 73) u106 106),(R (R (R Z469 u66 66) u73 73) u106 106)⟩,Z1354,(R u7 Z1976 7),Z2845⟩,⟨⟨(R u7 Z697 7),(R (R Z4025 u50 50) u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2254 107),(R u57 (R u45 Z3111 45) 57)⟩,⟨⟨Z933,Z4108,Z933,Z933⟩,Z1564,(R Z2459 u64 64),Z3311⟩,⟨(R u7 Z1126 7),(R u107 Z1777 107),Z2712,Z3512⟩⟩,⟨⟨⟨Z539,Z3816,Z539,Z539⟩,Z1383,Z2019,(R Z2881 u64 64)⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,Z1494,(R u45 (R Z2302 u41 41) 45),Z3198⟩,⟨⟨Z991,(R (R Z4151 u50 50) u114 114),Z991,Z991⟩,Z1586,Z2594,Z3337⟩,⟨Z1167,Z1828,Z2757,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3641,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),(R (R (R Z1904 u69 69) u97 97) u109 109),Z2807⟩,⟨⟨(R Z601 u5 5),Z3860,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z2907⟩,⟨⟨(R Z786 u72 72),(R (R Z4070 u50 50) u114 114),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1523,(R (R Z2376 u106 106) u109 109),Z3246⟩,⟨(R u81 Z1043 81),Z1629,Z2653,Z3413⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3710,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1947 70),Z2832⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1427,Z2223,Z3095⟩,⟨⟨Z903,Z4090,Z903,Z903⟩,Z1543,Z2418,Z3299⟩,⟨(R u70 Z1093 70),(R u42 Z1695 42),Z2691,Z3469⟩⟩,⟨⟨⟨Z477,Z3763,Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1991 71),Z2850⟩,⟨⟨(R u7 Z704 7),Z4029,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R u107 Z2258 107),(R u57 Z3118 57)⟩,⟨⟨Z942,Z4112,Z942,Z942⟩,Z1569,Z2471,Z3316⟩,⟨(R u71 Z1139 71),(R (R Z1795 u67 67) u97 97),Z2723,Z3521⟩⟩,⟨⟨⟨Z553,Z3825,Z553,Z553⟩,Z1387,Z2028,Z2887⟩,⟨⟨Z749,Z4048,Z749,Z749⟩,Z1500,(R u45 Z2332 45),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z999,Z4155,Z999,Z999⟩,Z1593,(R Z2615 u59 59),Z3352⟩,⟨Z1178,Z1837,Z2768,Z3593⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
