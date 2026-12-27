import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 128657088397396) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3522875) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 7969930299079227113608) (lf 66528037642281)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 117659824472116) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 136903762026697) (lf 8121024568))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 126458467762266) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 1585320401457250336)) (node (node (lf 18143619768341) (lf 3424585) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 129207314784459) (lf 1117020816129196200)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 132506252353737) (lf 9372026984762366017742)) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 12765570287955625000986) (lf 1711436585126035516))) (node (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 2031736) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 119309428007061) (lf 3424599) (lf 119309428007061) (lf 119309428007061)) (lf 11437260579116744491030) (lf 7315628109) (lf 130857723322570)) (node (node (lf 14966841503) (lf 105563317338136) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 1531274456545771588) (lf 141303419363537)) (node (node (lf 26940786663461) (lf 131953878499386) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 68725987057749) (lf 1153061708313116862))) (node (node (node (lf 46732801187861) (lf 3309867) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (lf 12101424440460528091144) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 6375989319) (lf 139104127639757)) (node (node (lf 1008894837821505688) (lf 109962437656616) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187765) (lf 12617996332616565440534) (lf 203416228479026)) (node (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 69825498701855) (lf 141303956250817)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 139652204838996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 6241361941) (lf 3359091) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 99517145063587) (lf 126455917625396) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 123709622395033) (lf 17249018041))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 116561924366530) (lf 123710025179297)) (node (node (lf 10330428900450345598996) (lf 3342667) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366442524820) (lf 129207314768067) (lf 61030211084363)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 1080987069898670280) (lf 9372022478413690945710)) (node (node (lf 96218610196643) (lf 131953610063926) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 14899962058) (lf 16980476092))) (node (node (node (lf 82814444134824463330082835) (lf 3277089) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3359067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 14027432133) (lf 130857655943338)) (node (node (lf 53330676293661) (lf 119856968712216) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 119311307415701) (lf 141303419314385)) (node (node (lf 57728185999397) (lf 109964048269376) (lf 57728185999397) (lf 57728185999397)) (lf 35738356228129) (lf 68725718556749) (lf 141304358969585))) (node (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 119311039013063) (lf 16040911015)) (node (node (lf 102815008776339) (lf 3408231) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 14027448523) (lf 1135039063399416012)) (node (node (lf 2885984291) (lf 123156577386536) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 123709622509781) (lf 2039991)) (node (node (lf 1400875) (lf 1638472) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 69825364451407) (lf 9482770506747171700928)))) (node (node (node (node (lf 145138219417609) (lf 3195149) (lf 145138219417609) (lf 145138219417609)) (node (lf 7315234859) (lf 126458199326806) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 9371954918370892693662)) (node (node (lf 100615582834835) (lf 3178821) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 50033081278531) (lf 128108608430249)) (node (node (lf 12684861595) (lf 3506547) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 94569275629730) (lf 138550545711156) (lf 94569275629730) (lf 94569275629730)) (lf 69823350956091) (lf 8265118743802991411352) (lf 141303956185305))) (node (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 141302345441441)) (node (node (lf 88520954929301) (lf 3211601) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 5704933395) (lf 62129722695761)) (node (node (lf 127005338443943) (lf 105565599039546) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 122060489179290) (lf 210015244632126))) (node (node (node (lf 84672462880915) (lf 3309861) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 1035945575865450695) (lf 57731273482311)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 1695823) (lf 68726792478797)) (node (node (lf 106113677910169) (lf 131951596797976) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568160) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 119311039013061) (lf 1908841)) (node (node (lf 837756402579759250) (lf 3539303) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 13893198023) (lf 1135039063399170220)) (node (node (lf 6644097059) (lf 136350717116456) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 123709622509769) (lf 1892567)) (node (node (lf 10994520702001000833058) (lf 136352864600136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 123710025195735) (lf 3187075)))) (node (node (node (node (lf 13423149193) (lf 3326221) (lf 13423149193) (lf 13423149193)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (lf 1459208065542299714) (lf 53332690051105)) (node (node (lf 963870386017198226) (lf 3162439) (lf 963870386017198226) (lf 963870386017198226)) (lf 33538930286629) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 846764701413228692) (lf 3187075) (lf 846764701413228692) (lf 846764701413228692)) (lf 7084382990303170461848) (lf 132506252353743) (lf 140203907735759)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 1794139) (lf 68726792364093))) (node (node (node (lf 1543675923) (lf 3490073) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 139653010145376) (lf 7449468971) (lf 7449468971)) (lf 12027664488512367419458) (lf 1153045214564909216)) (node (node (lf 119307817394327) (lf 3424597) (lf 119307817394327) (lf 119307817394327)) (lf 11437260579666835947558) (lf 6241787981) (lf 131407546245323)) (node (node (lf 12819095707) (lf 92369177608216) (lf 12819095707) (lf 12819095707)) (lf 104466222637226) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 1035927981128999074) (lf 123157785346106) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 7084410014100092207262) (lf 68725718605909) (lf 1720444884026638398))) (node (node (node (lf 46732801122323) (lf 3162411) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 10404224882845128286226) (lf 3375457) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023607) (lf 7449747535) (lf 13429734148749316948012)) (node (node (lf 123705863938201) (lf 98967321215016) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 1540282755446358086) (lf 9445818463007429755056)) (node (node (lf 101716705222793) (lf 131954281152576) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389105) (lf 53332690001999) (lf 141304224686305))) (node (node (node (lf 810733705035423890) (lf 3522871) (lf 810733705035423890) (lf 810733705035423890)) (lf 1080961229026328744) (lf 128106595131529) (lf 66527500755017)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 16040714439) (lf 69826572574823)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 136903762043033) (lf 2039929)) (node (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 123710025162959) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3277117) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 4093911069) (lf 3441009) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 62128917192783) (lf 69826438324271)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 119311307448473) (lf 8121024568))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 1585320401323032608)) (node (node (lf 13745439023113) (lf 3162443) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447573) (lf 120410416439491) (lf 1117024664621220008)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 34638710399027) (lf 1008921229322191048) (lf 9372026984762366017710)) (node (node (lf 56628540203047) (lf 1490998) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 12765561280206010400794) (lf 17181941996))) (node (node (node (lf 3422740499) (lf 3277083) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 2064508) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 101715631349897) (lf 3473751) (lf 101715631349897) (lf 101715631349897)) (lf 105015642742935) (lf 14027432139) (lf 130857723322538)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 1531274456545771540) (lf 132507191877809)) (node (node (lf 31338833174565) (lf 136351925076026) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 53332555767837) (lf 141304359002361))) (node (node (node (lf 10182836931263069331474) (lf 3375413) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 97318524526761) (lf 139654889193596) (lf 97318524526761) (lf 97318524526761)) (lf 12101532530700077023240) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3162467) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 7449731143) (lf 139104127639725)) (node (node (lf 1008911880453079196) (lf 116559507521576) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187757) (lf 14564384919) (lf 2089209)) (node (node (lf 8560118005452542083208) (lf 117661166649416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 52232909938767) (lf 141303956119745)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 119861129461846) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 9371954918371161194702)) (node (node (lf 10256632915856673923090) (lf 3440961) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405331) (lf 1663051) (lf 132506789404841)) (node (node (lf 6241624093) (lf 3391859) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 136904298930329) (lf 16712016089))) (node (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 139652607492186) (lf 15906218149) (lf 15906218149)) (lf 116561924391109) (lf 123710025113761)) (node (node (lf 10330428896601853558792) (lf 3457359) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101167217803412) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 5839167571) (lf 1974385)) (node (node (lf 100616656707747) (lf 136351656640566) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 14899962010) (lf 2089087))) (node (node (node (lf 10134659219) (lf 3506467) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 13060772241828601151522)) (node (node (lf 7969822186296669536392) (lf 3391835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 15906513101) (lf 1941613)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 14497259716) (lf 132506789224625)) (node (node (lf 89464347826477860678582308) (lf 116561118134336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356162593) (lf 68725718556701) (lf 141304358969569))) (node (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 14027448519) (lf 1135039063399415980)) (node (node (lf 6644080675) (lf 1376296) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 119311441764553) (lf 2089191)) (node (node (lf 32438613270563) (lf 126457259802696) (lf 32438613270563) (lf 32438613270563)) (lf 141300197630113) (lf 69825364451359) (lf 9482770506747171569856)))) (node (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 128657222615126) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 9371950412022486253726)) (node (node (lf 100615985504407) (lf 3195205) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286643) (lf 58829979639883) (lf 136905372803273)) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 132505178595533) (lf 140203907735783)) (node (node (lf 98967322140834) (lf 139650057355316) (lf 98967322140834) (lf 98967322140834)) (lf 69823350956087) (lf 9150593986187843240088) (lf 136904835801273))) (node (node (node (lf 1695903) (lf 3293463) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 131956428636256) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 141302345375905)) (node (node (lf 84122774184073) (lf 3342673) (lf 84122774184073) (lf 84122774184073)) (lf 31339772796951) (lf 6241755211) (lf 13355938164705535475786)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 6107619411) (lf 62129722499121)) (node (node (lf 127005875314855) (lf 109963645616186) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 53332555817045) (lf 210015244501054))) (node (node (node (lf 1220629) (lf 3227943) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575865442498) (lf 61029942616135)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 5436465227) (lf 68726792478765)) (node (node (lf 123705863954585) (lf 136349643374616) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 14295793812) (lf 8892402629997261095088)) (node (node (lf 92919941079177) (lf 1572928) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238511067168) (lf 53332690034775) (lf 141304224751857))) (node (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 128107132035269) (lf 66528037642343)) (node (node (lf 981871590655615122) (lf 3391851) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 14966972619) (lf 1957999)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 136904298930391) (lf 1892535)) (node (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 123710025195727) (lf 3195139)))) (node (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 139652339056726) (lf 11879686315) (lf 11879686315)) (lf 1459212463857246274) (lf 1585320401457348688)) (node (node (lf 963870386419859607) (lf 3227975) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363464596172608782372) (lf 129206509478091) (lf 1117024664621465800)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 52233044189211) (lf 208915598770268))) (node (node (node (lf 1812111379) (lf 3522841) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1884262) (lf 7449468967) (lf 7449468967)) (lf 12027736546106405347394) (lf 1153045214564843680)) (node (node (lf 101715631349909) (lf 3490133) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835947542) (lf 7315529805) (lf 131407546245291)) (node (node (lf 14966579355) (lf 98966247473176) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 6107586579) (lf 13577312605488242360368)) (node (node (lf 1035927981531660455) (lf 1523770) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9371810785588751548590) (lf 68725718605901) (lf 17249067231))) (node (node (node (lf 29139004497941) (lf 3195179) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 57729796874311) (lf 13208364209916567371846)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 5302214727) (lf 139104396091627)) (node (node (lf 123708011454621) (lf 100066832859176) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 1540282755446358038) (lf 811091)) (node (node (lf 128104984289417) (lf 136352327729216) (lf 128104984289417) (lf 128104984289417)) (lf 106115691323553) (lf 69825498701911) (lf 141304224686273))) (node (node (node (lf 954848893111279762) (lf 3359035) (lf 954848893111279762) (lf 954848893111279762)) (lf 1080969475564880044) (lf 128107668971721) (lf 66527500754985)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 16040845519) (lf 69826572574799)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 123709622493385) (lf 991336)) (node (node (lf 129204227498147) (lf 123159530176596) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 123710025162911) (lf 3293443))))) (node (node (node (node (node (lf 141841429446674) (lf 3482023) (lf 141841429446674) (lf 141841429446674)) (node (lf 129205167022243) (lf 136353669906516) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 8560262138234951729288) (lf 66527500509225)) (node (node (lf 6241394717) (lf 3457393) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 53331750395977) (lf 69826438291535)) (node (node (lf 1315075283132653602) (lf 123157382692916) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 9298023808194401697948) (lf 136903762026649) (lf 17249018089))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 131956025983066) (lf 12685025453) (lf 12685025453)) (lf 112163609419970) (lf 123710025179345)) (node (node (lf 31337759301653) (lf 3260747) (lf 31337759301653) (lf 31337759301653)) (lf 103915996881045) (lf 129206509461699) (lf 1925227)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 1080978823360118984) (lf 8855513644349823500462)) (node (node (lf 10847144912193109426215) (lf 126456051843126) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 106115691405471) (lf 12765570287405265141786) (lf 140754468831420))) (node (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 2080894) (lf 16040468655) (lf 16040468655)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3490135) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819292327) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 1531270608053633044) (lf 132507057856721)) (node (node (lf 31339370061861) (lf 138550948364346) (lf 31339370061861) (lf 31339370061861)) (lf 1581121) (lf 68725987057741) (lf 141304359002353))) (node (node (node (lf 10182981046451145187346) (lf 3391797) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 106114751783085) (lf 128106595147973) (lf 15638257863)) (node (node (lf 120407060603027) (lf 3195235) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 7449862223) (lf 139104396091597)) (node (node (lf 1008911880453079192) (lf 117659019165736) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557187741) (lf 14430036119) (lf 2040039)) (node (node (lf 8560118009301034123400) (lf 119860189937736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 69825364451415) (lf 141303419248833)))) (node (node (node (node (lf 13020446866) (lf 3227913) (lf 13020446866) (lf 13020446866)) (node (lf 1053944579064422562) (lf 123159664394326) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 10256777031044749778962) (lf 3522881) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840803) (lf 50032947060803) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 12396644407632502292552) (lf 140203907735787)) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 136903761928345) (lf 16712016057))) (node (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 1835104) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 141302345490593)) (node (node (lf 10330428900450345598984) (lf 3490127) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366241058964) (lf 1053955576194228418) (lf 59930565173323)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 6107603027) (lf 62129856946281)) (node (node (lf 127004935774371) (lf 138550679928886) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 122060489179290) (lf 69826438225983))) (node (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 963883583378350274) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3440987) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 15906480325) (lf 68727060930667)) (node (node (lf 10625612834976808796184) (lf 1245208) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860077) (lf 118761551593620) (lf 141303419117745)) (node (node (lf 89464347826477860678582280) (lf 117660629778496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738222010401) (lf 105180088500219139439820828) (lf 141304358904033))) (node (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 128107668906183) (lf 15503777959)) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 14966989007) (lf 1080994218401956012)) (node (node (lf 2886000675) (lf 126455112319016) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 136903762043093) (lf 2089175)) (node (node (lf 58827026554915) (lf 128656283091016) (lf 58827026554915) (lf 58827026554915)) (lf 7121298999747529801888) (lf 69825364418639) (lf 9482770506746634698944)))) (node (node (node (node (lf 11275534473) (lf 3260685) (lf 11275534473) (lf 11275534473)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 46734412128323) (lf 1843297)) (node (node (lf 118208171548823) (lf 3227973) (lf 118208171548823) (lf 118208171548823)) (lf 31339638579221) (lf 12175256455500821782594) (lf 136905372803241)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 98967590576290) (lf 102266795671606) (lf 98967590576290) (lf 98967590576290)) (lf 69823350956063) (lf 9150562459341049888920) (lf 1153058409375531192))) (node (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 1153045214564909264)) (node (node (lf 101715094462613) (lf 3375445) (lf 101715094462613) (lf 101715094462613)) (lf 31339772698647) (lf 7315497035) (lf 13355938164705535475754)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 5839151171) (lf 13577312605488510992464)) (node (node (lf 100617059360931) (lf 116560715481146) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 53332555817037) (lf 1720444884026638398))) (node (node (node (lf 29138736029715) (lf 3424553) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 61029808365639)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 5436465223) (lf 68727060930637)) (node (node (lf 123708011454623) (lf 138548666662936) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 128104447402149) (lf 126456722931776) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 69825498701915) (lf 141304224751841))) (node (node (node (lf 117110136316053) (lf 3473719) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 114912455598217) (lf 62129454243913)) (node (node (lf 981886983952629915) (lf 3457387) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 16040714443) (lf 62129856929895)) (node (node (lf 87650737709102135901454371) (lf 139649252048936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 123709622509721) (lf 1761463)) (node (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 140202833862875) (lf 3219847)))) (node (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 1585320401457348640)) (node (node (lf 963870386419851410) (lf 3342663) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608782356) (lf 120410282221763) (lf 1117024664621465768)) (node (node (lf 2214846491) (lf 3375485) (lf 2214846491) (lf 2214846491)) (lf 9150418326558640242840) (lf 132505178579145) (lf 131407411994799)) (node (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 51133398278171) (lf 208915598770236))) (node (node (node (lf 3422724115) (lf 3162395) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 1917034) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 9445746397715736690848)) (node (node (lf 119307817394325) (lf 3359063) (lf 119307817394325) (lf 119307817394325)) (lf 11437233557518980268054) (lf 6241755205) (lf 130307900137643)) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 1744981) (lf 132507192107241)) (node (node (lf 1035927981531652258) (lf 126456320278586) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9371810785588751548574) (lf 68725718605853) (lf 141304358756543))) (node (node (node (lf 46731190542357) (lf 3244331) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 57729796874309) (lf 13208364209916567371814)) (node (node (lf 10404369013426501156891) (lf 3440993) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136297) (lf 6375989323) (lf 132507057873101)) (node (node (lf 123708011454617) (lf 102265856147496) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 1540278906820018198) (lf 811059)) (node (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 53332690001951) (lf 141304224555201))) (node (node (node (lf 954862087519248530) (lf 3391803) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080969475564880040) (lf 128107132035209) (lf 57731273269289)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 136902151184567) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 93469629776035) (lf 109963242962996) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 136904298930389) (lf 8121024568)) (node (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 140202833862863) (lf 3326211))))) (node (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 138552693194836) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 47832446984211) (lf 3375425) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 62127843418185) (lf 69826438291503)) (node (node (lf 95119098552483) (lf 1474612) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 136904298930377) (lf 17249018073))) (node (node (node (lf 13691617436) (lf 3522835) (lf 13691617436) (lf 13691617436)) (node (lf 15906250925) (lf 136354072559706) (lf 15906250925) (lf 15906250925)) (lf 116561655931074) (lf 141302345490649)) (node (node (lf 31338296188951) (lf 3293515) (lf 31338296188951) (lf 31338296188951)) (lf 103366442524836) (lf 129207314800843) (lf 61030211084387)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 1080987069898670284) (lf 9372026984762097385646)) (node (node (lf 10847144912193109418018) (lf 128655075131446) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 140200686117051) (lf 122610245001371) (lf 17181941948))) (node (node (node (lf 5570256915) (lf 3211553) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 127008023060679) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3539287) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282290327) (lf 15906480331) (lf 129758144315562)) (node (node (lf 53330676293663) (lf 117657945423896) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504365) (lf 12544200348022960848916) (lf 141303419347153)) (node (node (lf 31338833158153) (lf 139650460008506) (lf 31338833158153) (lf 31338833158153)) (lf 35738356260921) (lf 68725987057693) (lf 141304359002305))) (node (node (node (lf 99516071190675) (lf 3424565) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 110514274869385) (lf 16040911047)) (node (node (lf 120409073885339) (lf 3359079) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 100949364644900102929465414) (lf 139104396091565)) (node (node (lf 2617548835) (lf 119858042454056) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 999917878962077846) (lf 2040023)) (node (node (lf 8560118009301034107016) (lf 123158724870216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 52232909938719) (lf 9482770506747171700960)))) (node (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 1753174) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 9371954918371161194654)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 58829040083011) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 12396716465226540220488) (lf 132507192090831)) (node (node (lf 810742502202319010) (lf 136351522422836) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244535) (lf 9150593986187843240136) (lf 16711884985))) (node (node (node (lf 148439304618014) (lf 3211543) (lf 148439304618014) (lf 148439304618014)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 123709622460577)) (node (node (lf 10330428900450345582600) (lf 3178833) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163456660) (lf 1679437) (lf 59930565173291)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 5704933443) (lf 62129856946225)) (node (node (lf 100617059377319) (lf 139650191573046) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 14698496154) (lf 210015244632158))) (node (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 1035945575462789314) (lf 61029942616163)) (node (node (lf 7969822190145161560200) (lf 3490139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 1062963875027697860) (lf 62129722712141)) (node (node (lf 123705863954589) (lf 126454038577176) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 14497259668) (lf 9445818464107210014928)) (node (node (lf 97318121824421) (lf 119859653066816) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568176) (lf 105181121531399715726917660) (lf 141304358904001))) (node (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 3506535) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 16040730831) (lf 1135037413930401964)) (node (node (lf 3422871587) (lf 131952670539816) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 119311441764505) (lf 2089143)) (node (node (lf 58827831861283) (lf 131954818023496) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 69825364418591) (lf 3162371)))) (node (node (node (node (lf 13423018121) (lf 3293453) (lf 13423018121) (lf 13423018121)) (node (lf 7315234853) (lf 136353804124246) (lf 7315234853) (lf 7315234853)) (lf 46734412161093) (lf 53332690051153)) (node (node (lf 963857191877664914) (lf 3342661) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538661834773) (lf 12175328513094859710530) (lf 132506789159081)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 98967590600869) (lf 105565330604086) (lf 98967590600869) (lf 98967590600869)) (lf 69823216705591) (lf 9150593986187843141784) (lf 2072701))) (node (node (node (lf 13825851550) (lf 3424537) (lf 13825851550) (lf 13825851550)) (node (lf 4228243499) (lf 138553498501216) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 1013431976446263456)) (node (node (lf 119307280507029) (lf 3391829) (lf 119307280507029) (lf 119307280507029)) (lf 30239992635415) (lf 5436448837) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 5839151123) (lf 13577312605488510992432)) (node (node (lf 819750800968704162) (lf 117660227125306) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200551866527) (lf 68725987057755) (lf 1720444884026638398))) (node (node (node (lf 46730922074131) (lf 3457321) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 139653681234026) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558553) (lf 6376005711) (lf 68727060930605)) (node (node (lf 106113677893785) (lf 139648178307096) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 47834326425623) (lf 9445818464106941382832)) (node (node (lf 128104984289447) (lf 128655746220096) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 53332690034719) (lf 141304224751809))) (node (node (node (lf 117110136348821) (lf 3506487) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912544936) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 14966972615) (lf 69826572574827)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 119311441666201) (lf 1144050660230742198)) (node (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 123710025195679) (lf 3227907)))) (node (node (node (node (lf 147339658756124) (lf 3244303) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992683) (lf 1785946) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 129206375243971) (lf 1080992019110232232)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 132506252353741) (lf 140203773485231)) (node (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 12765570287955625001034) (lf 208915598639164))) (node (node (node (lf 5570207763) (lf 3195163) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 1966192) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 1153045214162190496)) (node (node (lf 101715094446217) (lf 3408215) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835849238) (lf 7315497029) (lf 131407411765419)) (node (node (lf 14966579351) (lf 102264782405656) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 51132995624981) (lf 132507192074449)) (node (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 53332555767885) (lf 17114587327))) (node (node (node (lf 46732801155093) (lf 3260715) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 12101532530700077023300) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 7449731147) (lf 132507057873069)) (node (node (lf 864779649745649816) (lf 105564391079976) (lf 864779649745649816) (lf 864779649745649816)) (lf 95507501207548606221221916) (lf 1540282755446259734) (lf 679987)) (node (node (lf 8560118009301034123428) (lf 139650862661696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 69825498701903) (lf 141303956250849))) (node (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (lf 1080969475564863656) (lf 8560262142083443769540) (lf 66528037642313)) (node (node (lf 6241361947) (lf 3375473) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 1712209) (lf 69826438324327)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 123709622493337) (lf 991288)) (node (node (lf 102816082649251) (lf 126458065109076) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 140202833862815) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28fa532c10f004d 0x299e5208a3b0ce6 0x29a616982d912f5 0x29a44cb82e512ed) (w 0x27fc3398a0294d7 0x29be176895a94db 0x1dea538c2e5132d 0x1d42a84a738ce6)) (q (w 0x29de17f80cc94eb 0x1dfc33982d913b1 0x102c3604a798ef6 0x200e401892294f7) (w 0x207253ec81d005d 0x1401787f31236 0x2a060d081a314ff 0x1e72541c4a3081d))) (q (q (w 0xe5c3d84a8586aa 0x2a261b0833a950f 0x129c545c6070b51 0x1b8c3708026951b) (w 0x228c48c88ae951f 0x1fbc48c880e915f 0x1b1a548c005003e 0x1fbc0024a938952)) (q (w 0x2a5e37a865c952b 0x1fd600f87f51021 0x12840134a99903a 0x2a76126817c9537) (w 0x1b2411684c7004d 0xdbc0134a9f8d86 0xdc45474aa186e2 0x2a9640588b49547)))) (q (q (q (w 0x2a9e40088650539 0x2aa63048607006d 0x22f2555c43313cd 0x67c15c4aad954a) (w 0x2ac604282ba955f 0x16aa559c0ef0b55 0x2ade19d8ab58282 0x23b255cc0530a85)) (q (w 0x21d643a88ed920e 0x2a0604480871501 0xede1db83b5006d 0x1e8a55dc0ed006d) (w 0x131c2d74abd898e 0x131c1108026957f 0x2b0e38a80369583 0x2242562c2050d91))) (q (q (w 0x125420c88a31232 0x9a563c3fd0962 0xd2c14d4ac986e6 0x23ec42f4acb8506) (w 0x178c21b855890bf 0x245444d45e38a66 0x2b3648b89309137 0x2b463dc8acf9182)) (q (w 0xcac43dc80b10f5 0x214e48a885295a7 0x24aa56ac5b70f3d 0x248445b4ad7925a) (w 0x21aa44fc89f15b3 0x2b7645d8adb91c2 0x9a56fc8071175 0x1c6c01b437986f2))))) (q (q (q (q (w 0xc4c13a81e495c3 0x21b6404886c95c7 0x1eca572c27507ed 0x20044744ae78baa) (w 0x2bae1d38a8895d3 0x1e7a576cad710c5 0x247a400c801123e 0x246c417491f9242)) (q (w 0x10842a54aef907e 0x218c496890895e3 0x201442b4af38ec2 0x215e1a2879e900b) (w 0xfd257ac52b0a89 0x138c3d74af784ea 0x246c41f4af98ab2 0xbc06d881d107f))) (q (q (w 0x1ecc27287b095f7 0x20f648c883c95fb 0x2bfe437892d110d 0x198a580c4230a95) (w 0x2b343d84b038dfe 0x20e64708838959b 0x2192582c6e7004d 0x13643d748659242)) (q (w 0x2c264328888960f 0x249a552caa51255 0x201e45d879f100e 0x2362585c24d006d) (w 0x2c3e3d78b0d95ae 0x22e2588c5db0f65 0x200c4334b139006 0x2c163728b049007)))) (q (q (q (w 0x1eba42ac91710a9 0xddc3d347058e0a 0x2c5e077833e962b 0x22de45b892111b5) (w 0x209258cc34b0659 0xfb23ffc02f0ffe 0xa9a412c30504ea 0x1b940134b1b86c2)) (q (w 0x2b961828ae4963b 0x2c1a58fc30515ed 0x10cc32d44d789ae 0xdfc1be8b1c960f) (w 0x2c8649688bc963b 0x2302591caad0ab1 0x2b3c2ac4b25922e 0x10cc2ed8b11164f))) (q (q (w 0x2cae1c987b29653 0x2b5c48e4b2d8bb6 0x1ec2598c79b165f 0xe5c5884b338726) (w 0x2cde0d481e2966b 0x1d3a59cc2d90efd 0x79259dc759048a 0x9d41f74b3d849e)) (q (w 0x1c5e38b8ac2967f 0xaa2561c5f90c69 0x162431e4b4186ee 0xc440ae80cc9687) (w 0x1c6428b8756968b 0xb9c00780ae968f 0x2d261bd87a6815f 0x1e8c37386e5004e)))))) (q (q (q (q (q (w 0x27a4341896a9697 0x15cc5074b4d947e 0xdec1bc4b4f945a 0x2d460d981e486f3) (w 0x2474405892b150d 0x1f6c5a54b538f3e 0xe1401083829697 0x102c26284288707)) (q (w 0x228e48c88a2870b 0x23f23dac3910f69 0xbc384882311ae 0x23f602f829c8e13) (w 0x150a5aac3550f3d 0x15625abc92715be 0x1fc454a4b598866 0x2a5602f85428fe3))) (q (q (w 0xbac3bf4b5b8a56 0x203e407801e96bb 0x2bd25afc34307a1 0x16c14e4af580be) (w 0x1ad425a849496c3 0xa0415d4b638d6e 0x2d9e042855c96cb 0x1fca54cca99005d)) (q (w 0x116405547f39236 0x2b3443944598aba 0x2dae1c98b698572 0x20d6437892d1069) (w 0x21be042838f0575 0xfda5b6c5350fe1 0x1bfc32e4b6f85e6 0x2dce285873496e3)))) (q (q (q (w 0x17042a18b130f41 0x176c3d747a18a56 0x2dde37f865a96eb 0x1e8a404c8091119) (w 0x1bcc3d7488d8f8a 0x2dee295854296f3 0x218a5bec6f70f5d 0x14ac2a04b7f9642)) (q (w 0x2e0e13087369703 0x156a5bfcb7f0539 0x22d4042880b117a 0x2e1e042855a970b) (w 0x18725c4c6850f01 0x156c45e880b11b2 0x2dea405c0850296 0xd043cf48bd9646))) (q (q (w 0x2e2e177877e9647 0x2e3645f89211215 0x2e3e46288e110ed 0x2e4649a8adf0a81) (w 0x24c45c9c91711d5 0x21ce48b8872972b 0x2e6615c8b979262 0x242a5cdc3931656)) (q (w 0x67c3b0865d15d2 0x2e76285861a95d3 0xab25cfc19f0cb9 0xa0414d4ba180de) (w 0x1bd4320865a9747 0x2e9e48f88da974b 0x1e6c5d4cb2f0f5d 0x2eb6597879e9757))))) (q (q (q (q (w 0x23fa5d7c7270d81 0x1cd449588ff925a 0x2ec637c87ae9257 0x1e7a5d9cb2111b1) (w 0x1b343cd4bb58696 0x237e47088de976f 0x186a5dccb0d0c39 0x207c0174bbb88b6)) (q (w 0xaec54082b8903f 0x2ef65c782ba9503 0x21416b8b870726 0x2f0659387ae977f) (w 0x1ec25e1c6f90866 0x2b6c14e4bc58722 0x241c48248bb9176 0x2b6e499873b120b))) (q (q (w 0x230a5e3cb950f5d 0x156432d8bc991da 0xfb25e6c4331797 0x23b432d4bcf8622) (w 0x21e6447887897a3 0x2f4e49188730575 0x24ca450c9171141 0x245c41b4bd197a2)) (q (w 0x238449a87ae906f 0x245c45c4bd5918a 0x1e6c58985409173 0x33c025809c97af) (w 0x2f242ac4bd9819a 0x2f76141829a97b7 0x22c41088fb1061 0x2e342ac4bdf805e)))) (q (q (q (w 0x45c5824b8d8ec2 0x2f8e20584ac97c3 0x16ba40dc9191035 0xeb401b4be58222) (w 0x2fa62b6854e97cf 0x2fae14182811329 0x2fb6135871b0ead 0xae2485c90b0ec1)) (q (w 0x2fbe16a8287071e 0x1cd25f8c4cb0a45 0x142c37a86750d9a 0x8c012838097e7) (w 0x188426a855897eb 0x2b344754bf78bb2 0x1ec25fcc661159b 0x1eca5e8c75d17a2))) (q (q (w 0x18725fdc39f0bde 0x23742e3879f0206 0x19e43bd4bfd9246 0xef401883ba97ff) (w 0xef65de8b668777 0x8b40888abd004d 0x1e9c600c5ab0b52 0x8c01086ec9807)) (q (w 0x301e1c88996980b 0xcb2604ca870f62 0x1972605c287072e 0x2262475c91711d6) (w 0x9437548999232 0x44454f46e98dd2 0x2402375c33f0672 0x303639b879d123e))))))) (q (q (q (q (q (q (w 0x1f94607c5210ead 0x304e29989f89823 0x1cd4473c8ff11cd 0x554076814291ff) (w 0x4bc0868160982b 0x30661b083f0982f 0xfba60dc1770329 0x81419c4c1d8682)) (q (w 0x308637f87ae983f 0x308e0d086450cb9 0x2e1a612c13502c1 0x2144a24c27959e) (w 0x30ae2db879a9853 0x30b6009858d0199 0x312617c17b0671 0x5e40ca4c318026))) (q (q (w 0x134087807c9867 0x245c460855a986b 0x30de2c687949183 0x246c4494c398d32) (w 0x2e1a61dc8b11127 0xd0419c4c3d8ebe 0x31061018338987f 0x1244ac9151129)) (q (w 0x6b40ca47f38fe6 0x31165978bb69887 0x22fa1b3c3670f4d 0x2e3c2af4c47923e) (w 0xa0404282d1057a 0x312e09a83f49893 0x24ae285892b16e9 0x31363a884cb0ead)))) (q (q (q (w 0x27e2627c62f0eb1 0x1b343ce4c518b6e 0x3a6074800c98a7 0x31562f285330ab1) (w 0x205e00f88d7102d 0xa7262bc0e90675 0xd7414e4c598212 0x17843d9405b80b6)) (q (w 0x171400f4c5b873e 0x1e743cd835d06b6 0x171c1ae879e98bb 0x3186110820898bf) (w 0xce240dc81b005d 0x1b7c0134c6383fa 0x1c3c01b4c658dba 0x27da634c71118cf))) (q (q (w 0x4ec19d4c6b8a66 0x1b4c368801e98db 0x207448d881118ba 0x204662f8701005e) (w 0x23ca40ec10d07e1 0x55401b48f39242 0x219e48b886698bb 0x33a637c6bd0b5d)) (q (w 0x241c47a4c718026 0x31ce1688ab091eb 0x1d6263ac013090d 0x1d5a277c75109de) (w 0x306a63bc4fb09da 0x306e0f381e50456 0x165263cc18d004d 0x31ee31d863502ba))))) (q (q (q (q (w 0x79c63ec1770379 0x320600b81e518ff 0xe2a641c0130199 0xb8c1e84c85804a) (w 0x24644264c878296 0x191400281850fde 0x63410447ef8c86 0x13145f1484d8312)) (q (w 0x32261848b1a97c7 0x30b2619c21d1865 0xc5c61c4c2d862e 0x2c0e3208b029873) (w 0x12645c77f1469 0x1fe400247f78fee 0x1fee3fd80048ff3 0x7a002c7fd0009))) (q (q (w 0x204c00f47fd902a 0x7e40c801e9027 0xba40ac821005d 0x209c024402f9046) (w 0x5d642581748093 0x139a40cc8ad09cd 0x238c32544e79156 0x192e472864a9043)) (q (w 0x1d82411c90f0ec1 0x24343b048279212 0x22ae48887609097 0x139a3b0c9130ec1) (w 0x238446244e7920e 0x231647088ce915b 0x20ea40cc8e11031 0x223c440483b911e)))) (q (q (q (w 0x12644780489103 0x209a447c92d1191 0x248443e4827925a 0x232649088ca90fb) (w 0x212a465c9211215 0x246442c484b922e 0x208648c882090b3 0x234242dc91b10b5)) (q (w 0x246c32548cf9236 0x203648a880c8c97 0x213a415c9151055 0x24543fb484f922a) (w 0x229647d88a48fef 0x1ff23fcc8fb0ff1 0x23ec40a47fd91f6 0x20ce46b8832902b))) (q (q (w 0x1fea453c8d7114d 0x235c01747fb91ae 0x164428004805f 0xf3a00fc885003d) (w 0xb540cf82b915fe 0x63a442c287071e 0x884364418f843a 0x12a420748d18d82)) (q (w 0xe3c16a83ce91af 0x1284212854a91c3 0x8a40c848e38952 0x1bc472c2ab0552) (w 0x268c181894c91f7 0x241e340877c8607 0x1bc20c7c179031d 0x3c2484c6c111a2)))))) (q (q (q (q (q (w 0x2ed44c3490b8046 0x23ee00388fa921b 0x243e20584211211 0x287a488c21b0d85) (w 0x244e4868a2d0b6e 0x290248ac6cd1479 0x4fc04e46818d02 0x183c019860a922f)) (q (w 0x183e01886108c17 0x1eca48cc4fb0e4e 0x245451f491b872e 0x26c45958994922b) (w 0x24b609d80f09243 0x301a646c6f50d65 0x265a603c7b31236 0x2482647c391072e))) (q (q (w 0x19045b84921980e 0x32460a5861e96e3 0x24f2649c4ed0a51 0x26a64ac93f1236) (w 0x13cc2074c97827e 0x23441034c9989ee 0x326e01a84f30d92 0x1b0a64ecc650d81)) (q (w 0x5f264fc20518ca 0x16ba650c24b049e 0xb7449c4ca38816 0xbc449e4ca585be) (w 0x157a652cca512b6 0xdd41544ca7810a 0x11dc3a94ca980ee 0x140c54c4cab88e2)))) (q (q (q (w 0x8143754cad8a12 0xe3c1a283ce995f 0x13b427b84869963 0x28d42db8a269967) (w 0x7de0fb86c4996b 0x28aa65bc2870571 0x32e651c8a1b0ba6 0x32ee2ea85db1415)) (q (w 0x32ec50e85e51419 0xb4c4ad4cb99972 0xba44bb4cbb92b2 0x274a65dccbb05ba) (w 0x32fe3d98cbd8722 0x33064af82e912f5 0x330417682e512b1 0x330e41f8a7c9983))) (q (q (w 0x283a662c8450299 0x331e50f8a2d0ba6 0x33264b582e90efd 0x534665c7fd1091) (w 0x103c26687a2999b 0x232c4974ccf957a 0x268a669c91b19a3 0x335e48d8cd58ed2)) (q (w 0x22643f886450875 0x2a3a66cc4191122 0x336e3d187a706f6 0x232a66ec7f71081) (w 0x12dc66c4cdf8506 0x150c2a0805908ae 0x28ea66cc40509aa 0x1444b4ce18ed6))))) (q (q (q (q (w 0x9844424ce38832 0x156466c861a99cb 0x35c5484ce791be 0x33ae1438cd099d3) (w 0x33b61cd83991531 0x1904677c7651475 0x3352678ccdb147a 0x2f741e781c10572)) (q (w 0x274c1c882e10686 0x21cc425880919e2 0x335c498893710ce 0xa0c2998cc91482) (w 0x261c5228a0f143e 0x33ce65c8a4312d6 0x1eba67acb871351 0x1bfc4658cf7925e))) (q (q (w 0xe5c15d4cf98c82 0x194415884099f7 0xec08e8cfd81b6 0xcb464383d101f2) (w 0xc543ca40f9853a 0x98417083ce99ff 0x340e3b4899c9a03 0xb3c0cf8b97196d)) (q (w 0x2f0a682c91b072e 0x237c30d4d078a56 0x2c94673884a9a13 0x14ac49889351172) (w 0x125c451880e99cf 0x14e406a8a7e9147 0x67c5b840d58a76 0x224644c88909a17)))) (q (q (q (w 0x22661a381830535 0x186a686c261079d 0xd0c14e45058a0a 0x34460a686229a1f) (w 0x27a2689c5391195 0xba43be4d158d0a 0x19ec3b88a3a9a2f 0x175450f4d179a2e)) (q (w 0x345c3b38a409a33 0x1fda679c96b19e6 0x33cc4c34d178a76 0x14bc29887f099e7) (w 0x34761ff84189a37 0x1fd244cc2831131 0x28ca68fc5c30b7e 0x24da690ca2f0df2))) (q (q (w 0x1bdc5434d239102 0x9c2058be49a4b 0x154c2c084cd084a 0x24b25f2c22d0a9e) (w 0x2af42d78d27809a 0x300c5f28117004e 0x2f963d387a3045a 0x2f8a601cd230659)) (q (w 0xc845f24d2389e6 0x34ae54787a49a53 0x1e8a67ec03b19f9 0x2bea600c7a71802) (w 0x34a44fe4afb8472 0xe441a180f89a53 0x21f449888670506 0x3e649b8809125e)))))))) (q (q (q (q (q (q (q (w 0x34a66798d291485 0x13342d78d270aa5 0x33041bd8379157a 0xc844b88c010efe) (w 0x2902693c7a70f46 0xba45204d2d8efe 0x349c698cd2d1a5f 0x34ce0a6861e9a4f)) (q (w 0x36a693cd2713f9 0x216c0f9832f0076 0x12d435b4d35907e 0x3ec19646b78d6a) (w 0x349c5214d37853a 0x612693ccf31a52 0x18414e4d29909e 0xf4269cc2830692))) (q (q (w 0x156a69dc343028e 0x7ec3614d3d8a56 0x321c584829c83f7 0x191c4254d3f80be) (w 0x7cc3fb8d418a5e 0x36c420884310be 0x95c12e818100b2 0x2f7414e832d0656)) (q (w 0xa0c1c88343079e 0x32b212ec8671a72 0x28fc39b873504b2 0x30da6a1c6cb160a) (w 0x2c145a6894d062a 0x1d9c4e64c378ce2 0xa0c3fe85bf19ce 0x350e6a187a29a8b)))) (q (q (q (w 0x24146a18c370f45 0x24c44338d391266 0x36c4218d4506f6 0xa74196805900be) (w 0x34e414187a70682 0x24dc404825d10ce 0x1ebc498892f10fa 0x274a61bc59912d6)) (q (w 0x21f449b880904ba 0x335212ec931125e 0x30de61b8d43872e 0x24dc4048d3b13a5) (w 0x49415d8cd49a77 0x21cc3d38341065a 0x24c4141892f10fa 0x283a6a2c39b0f5e))) (q (q (w 0x351461b4d478ece 0x1ebc49888671132 0x176c6a34c3792d6 0x97261bcc371a8b) (w 0x1bdc51e425d8b32 0x2d245a58a8f147e 0xe6c69d4b498f46 0x275212ecb4904ba)) (q (w 0x351465f4d3b8df2 0x30dc4b58b4904ba 0x25ac1678cd484bb 0x135c30d425d84ba) (w 0x30de12e8d2c9693 0x105629784150a81 0x3265fc0d10b55 0x1dd44d14d49887e))))) (q (q (q (q (w 0x35362ed8d4b941e 0x34ba6a7c601006d 0x9764b58c3704ba 0x26ba61bc8bb16f5) (w 0x286a6a8c9df071e 0xd0c69f4d538a56 0x33cc12e8a449a7f 0xea401b425d9a4e)) (q (w 0x5ee0bd820699e7 0x349e29785310fe5 0x28c212ec25d1485 0x9745164d558dfe) (w 0x355e2ed8d3c84bb 0x105640784150fe5 0x35664c686f91311 0x29f212ec25d130d))) (q (q (w 0x2d2220ac81b082a 0x16420a8b498bbe 0x34e444c829d0302 0xe6c141834b17ba) (w 0x248c43388b90732 0x249c46f891d15ae 0x285a20ac5c1176a 0x5326adc5db0eea)) (q (w 0x894422838901ee 0x13641f883f51036 0x18743d7861b028a 0x276c4d58d5b01ef) (w 0x105416582e905ce 0x24744938ad711be 0x1e5c19085c1176a 0xe641cb839b071a)))) (q (q (q (w 0xba464544158722 0x259220ac415146a 0x3dc26cc5db0eea 0x237c3bf8b5d0596) (w 0x2ed448e892715ae 0x25c44ad895f0b82 0x1e5c190841512d2 0xe641cb839b071a)) (q (w 0x1d9c4ce44158722 0x33644134c8b8ed2 0x176c295861b0ab2 0x22e41cb82831916) (w 0x249c46f8923164a 0x33662e08bb5123a 0x2c9e2f68b270e09 0x2be26aec4e30ab1))) (q (q (w 0x23b44114af98bda 0x105466c8a2c9047 0x1642a1441584ba 0x6046934cd98a62) (w 0x1846afc2a10a86 0x29f441f8cd901b6 0x219c45c82830696 0x35862e08bb51246)) (q (w 0x34e414e805901b5 0x16646b04d638506 0x35960b481849ac3 0x177c2f08d6112d5) (w 0x359e03082a09ac3 0x35826b4c2cf1915 0xcac3d887b30472 0x247443d8ad7065a)))))) (q (q (q (q (q (w 0xa0c1a585c1176a 0x21ec6b1832c9ac3 0xa0c491891d10ce 0x84456988629ad7) (w 0x172c4078ad39132 0x35ac5da879d0b92 0xd2c40a881b1086 0x20f44074d6b8506)) (q (w 0x2ed419685c91ac6 0x247c43e8d391132 0x2bf4498892f10ce 0x34e6141834b1ad6) (w 0x60c06d80590541 0x5cc35881f30036 0x212c43d832d0656 0xa0c491891d10ce))) (q (q (w 0x10546b08a2c9ac7 0x36a20aca4504ba 0xa743fe803b1086 0x156a6b0c2831132) (w 0x2a426b6c5370082 0x2f7444c8d6f8302 0x212c358832e9ae3 0x34d4032803f0076)) (q (w 0x1ac640a8a7d105a 0x266a6b9c775141d 0x23dc36c4d758ed2 0x1d944d24d77902e) (w 0x1abc0f94d798ed2 0x171466686209af7 0x33362ef8b4909ae 0x35f62b68585128d)))) (q (q (q (w 0x340e4fe8be91a05 0x123c36886470d65 0x29f43fb87f51a6a 0xd2c2ef87ad103e) (w 0x123e1cc839b0506 0x1882696cd431a59 0x60c1504d7f8a02 0x34be6978d2c9b03)) (q (w 0x1ac4416800100c9 0x22c2af46b1902a 0x18845fb84d50a6e 0x1fd46668a7c97ef) (w 0x1a4c2508424999b 0x269c4d486c114f6 0x204637988110df2 0x1fd4330843714f9))) (q (q (w 0x2e4c15081830386 0x20443d7893110ce 0x1b2c2a5854f00a6 0x2ed462f879d0b8a) (w 0xe641cd82830696 0xe5c173893d0b0a 0xa82408c6710bb6 0x1fd42a7818300a6)) (q (w 0x3dc53e85c50b8e 0x219c56b88df0e0a 0x2044491891d124e 0x1e543b285db134a) (w 0x323c49e85851916 0xd2c3cb83210ed2 0xe641cd838d0506 0xe5c1c882e70596))))) (q (q (q (q (w 0x9746968d2f13fa 0x1140454183882a 0x2fda022c55f0ab2 0x20bc4238a7d029a) (w 0x14162e285049023 0x2b4a0c1c18312d5 0x1bf436c482f8506 0x358419648478e06)) (q (w 0x24c4497886710fa 0x29f447b88470f62 0x171441787f5102e 0xa0c1a58bb50f3a) (w 0x2bea423c5df0bc2 0xcb419587b100aa 0x219c43d8ad7053a 0xd2c4238923123a))) (q (q (w 0x2b4e2ef85e10506 0x2bee62f880300b5 0x2fde2ed876713ed 0xcb409285c51ac1) (w 0x247c43e82bb176a 0x24c4497886710e6 0xa0c1a58bf70f66 0x21ec69b4bf78b32)) (q (w 0x317c491891d10ce 0x156c20187f69a5b 0xa8409281810abe 0x100e6b6806501b6) (w 0x1884056800f0a1d 0x47403281f30d9a 0x20b4014802b024a 0xec6b088b110b2)))) (q (q (q (w 0x1fd440787fd0302 0x2f7414e832d0656 0x20dc433887d11be 0x1ecc498892f126a) (w 0x1e742e2882f108e 0x476141834b176a 0x21044158ad300c9 0x1ecc01d85e101b6)) (q (w 0x21ec56b829d065a 0x2106491891d10ce 0x34b6141834b1a59 0x34b408e4847908e) (w 0xd2c6968841023b 0x26aa420c5990506 0x34be2ed8c8b1ab6 0x1ff441588430805))) (q (q (w 0x6ea201cd7d1026 0x5fc308817d0062 0x16bc150800d09e6 0x34de02980690b56) (w 0x1d943b38ca3127a 0x100c3b4854f0a96 0x1e742e282111482 0xa0c1a58bb518be)) (q (w 0x247c0f480d10b32 0x2c9443e832d0656 0x1ecc498892f10ce 0xb3c17482e71a5e) (w 0xa0c1a589fd1082 0x356e3b389709083 0x360e2ed89650efe 0x17146c2cd291025))))))) (q (q (q (q (q (q (w 0x2ed4195820f02d2 0x219c48f887d17ba 0x360c3d98931125e 0x360e141834b1a5a) (w 0x25946ad84d91975 0x61415044d98bb6 0xa8265dc0010076 0x84465d80651aca)) (q (w 0x328c69b4cbb85d6 0x152c3b287690ece 0x256a651c5850a9e 0x328c49c82d10ed2) (w 0x20ac4278cbb12e2 0x3440f482111026 0x1e74196832b0b8a 0x247c43e8bb518be))) (q (q (w 0x1ecc498892f10ce 0x21044b18d8309b2 0xa0c12e834b0306 0x1ff44694183882a) (w 0x219c43f44158b9a 0x3fc084832d053a 0x1e74260882f082a 0x1366141834b176a)) (q (w 0x35ea0c1c1831459 0xfc19788cb046e 0x49c6b0482f8076 0x60e0c18a449083) (w 0x106092804101b5 0x49626f840714fd 0x21160a6881b1089 0x17545da8b2f0f65)))) (q (q (q (w 0x1dcc51d4ca38b6e 0x19ec69bc9a31977 0x356e1cb8a410efa 0x187440d81011989) (w 0x350c6ad4cc59692 0x356c6518a1e9ab7 0x20ba6adc18304ba 0x356c516482f90fa)) (q (w 0x167c0b581249ab7 0x49629680591096 0x1dfc6b2c76912e1 0x259c651839712b6) (w 0x60c12e8d5b12d2 0x31462e08c509ab7 0x249c56b88df01ed 0x32d44ed8bb5123a))) (q (q (w 0xe6c1c683210f2e 0x9740c18d2f0732 0xb8416782e905ce 0xb3c66a8d5b0596) (w 0x289a65aca2d1ab6 0x34be651899f0ed2 0x34bc4d087691469 0x97416782e9196a)) (q (w 0x3da65acd5b0306 0x259c2ea82cb05d6 0x237c6b2895f12d2 0x2474493895b15ae) (w 0xe6c1cb83990722 0x16dc6518bb5071a 0x356c65a896912ce 0x60c190825d0f2e))))) (q (q (q (q (w 0x60e246859e81ef 0x53207bc0f71489 0xf4212ec849023e 0x130c291448d8296) (w 0xd3425d8a98996b 0x1e7c3cd861b1692 0x34be3d983990736 0x4626adc0eb0019)) (q (w 0x3dc4c3406d80da 0x33ee1438cfa81ef 0x118e26b84e308c5 0x135e1cd839914f9) (w 0xd343ce82110655 0x34466568d1089c7 0x27fa6b2c1e90d85 0x360e50186f90ee6))) (q (q (w 0x2d8269fc2831a7d 0x7ca5b0c2830692 0x362653e8d8790b6 0x31626c5c4c10fe9) (w 0x1dd44e643498692 0xa0c1a44c59932e 0x363654787a88693 0x1e26c7c87d1111)) (q (w 0x21126c8c10f009a 0x34ca5a4c61d1692 0x4ec2d74cad995a 0x364e24b85a49a67) (w 0x16926cac41f0019 0x1cd26cbc5a10966 0x2ac2283c5070d9e 0xb8407c46cf872e)))) (q (q (q (w 0x1cd61a18c8681f3 0x47c0a685091995 0x2902665c61d0c36 0x112c0064cc99992) (w 0x3666174896a8897 0x12b2699cd330b51 0x1f5c4e94d9b89e2 0xa0c1a38d809b3b)) (q (w 0x3e607c89d2868f 0x34026c0c3910f65 0x367e1c88d018686 0xb9c5b088990fe9) (w 0x236644788d89b43 0x205468f88491959 0x34d453e4cad94fa 0x175437e8d1f8dee))) (q (q (w 0x2bf407d81810252 0x226419687b30f62 0x21f456b829d17ba 0x222c444888710ce) (w 0xd0c1708261079e 0x1f4c51f89d30722 0x15626d1c2830fae 0x368c5214da58a56)) (q (w 0x368e4b58cc901ee 0x26a269fc2e31a7d 0x335c6644da78ed2 0x285429a8d7099af) (w 0x35ec0f988cb0d9a 0x3584407832f10b2 0x17141cd839917d2 0x1e740c0805300aa)))))) (q (q (q (q (q (w 0xa7444c8bb5023a 0x219c48f887d1596 0x2bec66b8931125e 0x368c1a5828305ce) (w 0x332407b87e10a7a 0x6040f94cd78b32 0x1be46bc4da9865e 0x1ebc3f08a3f1b57)) (q (w 0x1fd44084dad9236 0x352c1cc83970736 0x2ed42e28c5f072e 0x20461a5879d0dae) (w 0x226c3fb8d6d0871 0x190c281850b1026 0x1be4330865d0e76 0x70c0e281811a6e))) (q (q (w 0x153c02982a10392 0x47419682cf0806 0x166429e82831022 0x1b5c5da85c518be) (w 0x237c51f834b0f3a 0x2e4c48f887d120a 0x24cc49a8867164a 0x335c6d68931125e)) (q (w 0x3dc3f083c51b46 0x247c48941c39992 0x16dc5da4403925e 0x2ed45d3861a8873) (w 0x33243f08a3e9023 0x1b5c676489b81ee 0x1be46778cc89227 0x70c201889b0f5e)))) (q (q (q (w 0x1d9c50a41c39b46 0x60424744038bb6 0x241439c489b80aa 0x368412f86d710d2) (w 0x185c39cc4d719da 0xb9c57d85df0b8a 0x123a66bc7ad0506 0x226402a81810baa)) (q (w 0x23d443d829d1596 0x248c492891d10ce 0x2bec1a58cd7176a 0x7ca247c2e70506) (w 0x2b5c3d886fd0dee 0x60406d884310be 0x2264196832b00aa 0x219c43d829d1596))) (q (q (w 0x123c4238923123a 0xa0c1738afb0806 0x17842ea87e10696 0x123e33b8d7880ab) (w 0x97e12f86d70e6d 0x1fd242fc3971a99 0xd1c6664cd78dae 0x249c4338ad711be)) (q (w 0x335c3ce8923123a 0x33361a586fd14fa 0xa7415081c50e75 0x24c44998867120a) (w 0x153c0298ccd0f62 0xa0c2e285c70c2e 0x123c2ef85e10696 0x7ca666c5db1afa))))) (q (q (q (q (w 0x335e000803b068e 0x3ec0f981810541 0x210c66b80db0036 0x1bdc017881510c2) (w 0xcb419587b10dfa 0x2474433887b15ae 0xa0c6668bb51246 0x17842ea83c50696)) (q (w 0x2bbc020401b8bbe 0xaec196803b011a 0x219c439887b053a 0x211c6968923123a) (w 0x217c201801b059e 0x1f841a5828300aa 0x70c2ed85e10baa 0x6e6648da301ee))) (q (q (w 0x1eca02ac5350ab1 0x14f465e8ca301f2 0x2bec2ea8ad281f3 0x31620e1c28305ce) (w 0xcb2201c2e1059e 0x219c43d829d19fa 0x34b408e8923123a 0x176c65e81c30806)) (q (w 0x6c07c85d50bc2 0x368c1a582830a7a 0x2b2c4208da88037 0x24bc433887d01f3) (w 0x1bec43087af1262 0x1b3436b8ced102e 0x17142e085b71406 0xe641a58bb50f3a)))) (q (q (q (w 0x47614182e715f6 0x219c14e805f13f9 0xa0c173811d1246 0x17044fe411d8696) (w 0x1bec50141c3976a 0x100e2e285c119da 0x1ac650186fb0d61 0x1ac2420c06113f9)) (q (w 0x28fa358c3990736 0x35043f948478df6 0x16442384d71a6a 0xd2c1cc839b0d62) (w 0xa7442087af0506 0x1ac61a5828310ce 0x1ac42db812513f9 0x2b2c14e88990302))) (q (q (w 0x223c43d83990736 0xa0c1a5892310ce 0x70c48e8ad70f5e 0x100e2e38402824b) (w 0x1ac64238cad147d 0x1ac2420c8450c39 0x1ebc1c883990736 0x150c69384d68d63)) (q (w 0x34742a3446388c6 0x22e44498d271096 0x211442384d6908b 0x7240e3818108c6) (w 0x1ac400e80610542 0x228445c840313fa 0xa0c1a5892310ce 0x237c48e8ad70f5e))))))))) (q (q (q (q (q (q (q (q (w 0x266a00ec1c3124e 0x33141cb85c11b06 0xe641cd801d068e 0x1ebc49188670722) (w 0x249c46f891d15ae 0x7608e81250386 0x170430b87391405 0x2bec3d685df0b8a)) (q (w 0x226a08ec28305ce 0x21ec565829d1132 0x249448e886711ea 0xd2c08e8bb51246) (w 0xa0c1738afb0baa 0x496401829c823b 0x34420e3c5c11ae9 0x212449388df0722))) (q (q (w 0x1842ef8399102a 0x15021a3cbb50736 0x1fdc425840387fe 0xcbc1a381eb1a4e) (w 0x357c02c806101b6 0xe6c26b881f107e 0x21ec45c85df0732 0x2ed44918867123a)) (q (w 0x17546d382830696 0x4740e38d75072e 0x761cb87e1003a 0x323a08ec2e711f9) (w 0x70a00ec01d0ed2 0x70e3d9892f123e 0x35d41678d2d17ed 0x359a0e3cca313f2)))) (q (q (q (w 0x14c469380db0302 0x29f443088431ac6 0x248c433802f102a 0x21ec1958239065a) (w 0x1ec4017c283123a 0x17045da891d15ae 0x70c2f085df038e 0x6c00e8ca30696)) (q (w 0x25ac6d18cc901ee 0x29f437b8d868037 0x6040948239003b 0x28b207bcafd0f62) (w 0x172c489401b8036 0x2ed43ce86fb0b92 0x21b456b89290f5e 0x3e20e1c34b10c6))) (q (q (w 0x205c430834b0506 0x71e433829c81f3 0x29120f5c1731af5 0x10bc02a42398036) (w 0x10be1c8848c868f 0x261a231cd910aa5 0x131421242398472 0x19722f0c40b091b)) (q (w 0x33ca0cec645033a 0x22c2ad46178756 0x1ac656d87b08117 0x1e7239ccba70f35) (w 0x200e1a687ad8dae 0x106e20d88951025 0x20562e3834f0f3d 0x203c2e286d50f35))))) (q (q (q (q (w 0x1ac22e2c803102a 0x1562358c6fd04b2 0x196e219865b0eb6 0x3432422c2e9120d) (w 0x3dc19548478686 0x2b5c44c8bdd065a 0x2224443886710fa 0x4a400e40f79116)) (q (w 0x217e66d8a3c803b 0x211651f88451481 0x224e1cc86fd0f61 0x151207bc0f7108d) (w 0x21144b5489580a6 0x2df437c8a469137 0x34144d149078f5e 0x226c3b287691476))) (q (q (w 0x2b4e592865a9227 0x105c1ff80811add 0x2ac14f8b611132 0x20dc433884b0a8a) (w 0x17c17382831172 0xde2040c00f0a56 0x1e8c3d386350996 0x141a41bc7e30ba2)) (q (w 0x29f46d080811206 0x224c4a689fd13d2 0x2044f449038dee 0x240c498894d13fa) (w 0x2bc08285ce8103 0x17c5ad8507119e 0x25344fe89e914fa 0x2b5c56f88391126)))) (q (q (q (w 0x21a4431886b120a 0x185442f86f70102 0x1f8c2f785ed0bca 0x20dc2c3857d0b16) (w 0x20dc2c38b4d169e 0x1ac2040c615147e 0x290a057ca7d09ae 0x8b41c040818102)) (q (w 0x1e8c3d381150a0f 0x3ec68f46b18c72 0xcb444987b10302 0x2b5c5ee829d1132) (w 0x2224443886710fa 0xd0c17088471116 0x17b42f289cf0722 0x211a41bc2830bde))) (q (q (w 0xc8435848478722 0x1492358c7d50ba2 0x16b431d885f89d2 0x8b41c08111022a) (w 0x233e3d187a717ea 0xb844238b090239 0x27344fb89470686 0x15cc2c388cf106e)) (q (w 0x28fc358858b0afa 0x174414183210faa 0xd0c17080f68ae7 0x15cc52d89dd0722) (w 0xa0c11c89130102 0xb8c47e40819136 0x15ce0ae863881ef 0x24a2040c08112d5)))))) (q (q (q (q (q (w 0x16f467646b19102 0x172467648378b76 0x1042b048478b96 0x7cc39d832f09aa) (w 0xa0c0e48181038a 0x14ac02c808a9137 0x226e44d82a08117 0x224c57e81291ad5)) (q (w 0xa0c43d8ad7065a 0x300c44948cf8696 0xd2c1418d391ac2 0x29f449b889291fb) (w 0x16f419687f51102 0x2ed4401859b0b76 0x17ac2f4834b0506 0x6040b681ca9207))) (q (q (w 0x1bec397872d1b12 0x21ec56b832f0f5e 0x3fc4348863100a 0xe641cd82830692) (w 0x28c2ae8d0282db 0x69c3988733039a 0x212c202864309ce 0x1fdc03285390922)) (q (w 0x604029882f0b72 0x21f4565829d01f2 0x24cc42a8867164a 0x21843d78931125e) (w 0x205c37d882d10a6 0x5b467687fd1026 0x200c1cb83990506 0x1e7436686d5176a)))) (q (q (q (w 0x3540c140a38696 0x1fd469a87f30b76 0x7cc19780fb0076 0x60437d8a7d10b6) (w 0xa7444c87af16fa 0x21ec4478ad71596 0x28c491891d10ce 0xe641cd834b0506)) (q (w 0x20cc0228d688147 0x1cec0f984d510c2 0x2c9443e8905065e 0x1ebc498892f1266) (w 0x72417382830df6 0xcbc6c481c50302 0x2e4c43e82a1033a 0x1ebc498892f10ce))) (q (q (w 0x3fc2478d790df2 0xa0c30a84150212 0x14ac045889a808b 0x2c9443e89051916) (w 0x1ebc498892f1266 0x1bec421883110c2 0x211c0e187fd102e 0xe6c14180450b96)) (q (w 0x2ed405182e70732 0x1e7436686d51006 0x212a022c3970696 0x35c2ce87f10c86) (w 0x6740f9832f0117 0x24c44978b9310fa 0x21843d7848f1af2 0x20dc40b880f0df6))))) (q (q (q (q (w 0x1b5436680450b7a 0xa0c5da879d1006 0x1161cc83970696 0x1ebc37c83971af1) (w 0x28fc022891d15ae 0x212c3218d78808b 0x35846b88cb70b3a 0x21840f98029046a)) (q (w 0x60407f8873102e 0xd2c14e803b1596 0x22a051c8670506 0x105433b86f9033a) (w 0x2e4c14186151af2 0x22e16780ff101e 0xac0168cd701b5 0xa8429f884a81ab))) (q (q (w 0x3e6433818102e6 0x2bc28684570a89 0x16441086770cc2 0x8d442580db0006) (w 0x7cc68d80290dfa 0x22c2dc80d501f2 0x28c42188611162 0x1ff440b87f5101e)) (q (w 0xcb436a86cd01fe 0x2ed43ce88030656 0x219c5c9891f10fa 0x1ecc498892f1172) (w 0xa0c30a8a3f008a 0x20ec46340458696 0x2bf459784d88117 0x240c26c40a38bd2)))) (q (q (q (w 0x1ec40c0801c815f 0x2264195832d1126 0x219c43d8ad71596 0x2bc00ec923123a) (w 0xd2c14186150146 0xb42f48d388147 0xaec645402d8056 0x4b4196887f10e6)) (q (w 0xa0c47e81290bde 0x172c2e4834b0b72 0x233a057c0a3176a 0x2ba06acbb50b72) (w 0x7405180d510c6 0x28c1a58283005a 0xb607f8414803b 0x200c481832d0daa))) (q (q (w 0x247c43e8bb50f3a 0x1ec2051c34b0506 0x1854051892f1b56 0x1984219850c8147) (w 0xc41086770e76 0xcb407c823501b6 0x212c43e89050656 0x24c449789331726)) (q (w 0x29f437e82591126 0x322c2f785ed0a56 0x1fd440788431166 0x172c36687fd003e) (w 0x1e7440189030b92 0xd2c1418615176a 0x2be00e82cf0146 0x212c0b984030c95))))))) (q (q (q (q (q (q (w 0xbc53e859b0a5a 0x2bf409486f70df2 0xcac19688930f62 0x247445c887b15ae) (w 0xd2c14180af1246 0x350c00e82cf0146 0x8e44228045147e 0x5ac0c2401d8102)) (q (w 0x1bec2188bc0805f 0x5a410781f2808b 0x28e00e896a8103 0x1d52057c7d90f4d) (w 0x14b42d040d584e6 0x4a613983f281f3 0x283a096c51f0c7d 0x1464561416b8bca))) (q (q (w 0x5ce029854e82db 0x1df45204181853a 0x69e2f487048307 0x2a5a0e1c15d019d) (w 0xc040f141c58c82 0xc1c58d41c98366 0xa7456e85428397 0x57a107c34b0b72)) (q (w 0x238c2d74235826a 0xa6a12cc54f1b22 0x2f4c54244038eba 0x3182202c3930502) (w 0x10c619d833d0492 0xcfa22bc34519c9 0xe2a247c33b043e 0x124619d833f043e)))) (q (q (q (w 0x1d4226acaa710e1 0x148431f44d98de6 0x1436204845289cf 0x15122ddc521090d) (w 0x17a6295805f1176 0x9a325c0e70b5d 0x1e8c1b78371099a 0x1cb65f286fb8f4e)) (q (w 0x9a397c8790ec1 0x29fa1bec37d06fe 0x1222398c435086e 0xf2c15f47338d26) (w 0x20ec43c81cd015a 0x2d9c46188c7100a 0x214219867d001e 0x2f2432f40ad833e))) (q (q (w 0x8437741cd8aba 0x1d415443cb8046 0xaf404387f68e77 0x58a402c19f0c86) (w 0x20be0628821826a 0x2f2a419c4f30b5d 0x51430e48378c82 0x2e1c5568a949077)) (q (w 0x209c48e48458a56 0x215645b861c908f 0x14ac5ac8bb31739 0x32c098816290b7) (w 0x2dfc5c34869819e 0x2e92449c52b00be 0x22b45b348998866 0x22ce13088e09137))))) (q (q (q (q (w 0x22de31d87910c6d 0x79a045c08b0155 0xe4c15c40ab84ea 0x233e10186c29177) (w 0x23860d783a90591 0x2e72471c7dd0f4d 0x162442f48fd8ba6 0x217e0ae86390c76)) (q (w 0x240e0d8826904a5 0x2dea022c5ed0089 0x2dea489c10b020e 0x244c1e881050202) (w 0x12dc25c8b808203 0xf4c08183ce8973 0x1bd43208ae894ff 0x2a9e1b08338952f))) (q (q (w 0xd7a107c05f041d 0x83a1afc7fd1106 0x226c43b420f8a5a 0x2ab643c82bc9107) (w 0x1e6a0e1c58b0385 0x1f6c59f4ac38b92 0xe34068833a9597 0x2b6e2ea87b30b42)) (q (w 0x206a3d6c35b0f59 0x4943ce481b8e02 0x1f843498794824b 0x1e7c1a08ada95bb) (w 0x2d6c2f28b8495d3 0x20e422c4aef8a5a 0xa74431886b1642 0x1166295805f0bd2)))) (q (q (q (w 0x2d7a098c1310139 0xf3a2f4c2cd071e 0x7060e0883986aa 0x21ae10183b5067d) (w 0x2ed257dc2510781 0x1640244b098b82 0xa6c10983ce8093 0x16e42a1421386a2)) (q (w 0x16e43cf4b3f8a5a 0x2d862098a9096bf 0x232a5bfc0391521 0xa6a5c2c28b0a62) (w 0x22220b3c16f02ce 0xd546064b9d923e 0x48c3d94ba784c2 0x13ec36041238242))) (q (q (w 0x1fda5e0c5a91767 0x7225e9c6430c8a 0x17045c041c98d1e 0x14cc2e9855a97ef) (w 0x31662f287b29807 0x1d3a645c6f30d85 0x17942ad4cad8a32 0x332637f87b0998b)) (q (w 0x1c12662c5331989 0x174c2ac45ed8bda 0x333621987058a66 0x233a66bc137012d) (w 0x1a543ca471d8e3a 0x33ce2c38adc919f 0xb22054c0850151 0x1f7466d4cfd85f2)))))) (q (q (q (q (q (w 0x1574270855a9a07 0x34162ed861a89c3 0xfca5dfc52b177d 0x8741034d0d8226) (w 0x344608880f0840f 0x31a68ec4c50955 0x160c03c4d1f8b06 0x34b62f287ae9a4f)) (q (w 0x15269ac4cd0849 0x45c03c405587f6 0x5242e1861c87f7 0x14242df8d048b87) (w 0xa0416682b89a6f 0x125c45288429a73 0x20ce41985aa914b 0x352e037807701e5))) (q (q (w 0x35365c282890fed 0x18fa6afc4410019 0x29f26b0c5210fca 0x1ec457e81230466) (w 0x8ce13a87588247 0x187428081031531 0x18d2280c5050c36 0x1e9a57ec5210af6)) (q (w 0x2c121bfca8f06fe 0x358e3d387a306e2 0x345a6b3c10d01e5 0x5424145398a72) (w 0xc3c00a4d178b22 0xd3c4074d69861a 0x35ae3cd879f0daa 0x35b619e85a70d8d)))) (q (q (q (w 0x1ae41158a9d0dd5 0x35be1168026953b 0xdae1b4836b004d 0x45c6b74d71854e) (w 0x1b1a6b7c2ab054e 0x342c4df4d75840a 0x12326bdc995138e 0xdb419c448d94f6)) (q (w 0x35f613a875094f7 0x12226c1c2f30551 0x153a6c3c4870a1a 0x30bc0db4d8980ea) (w 0x14cc6688c58836f 0x368e45f8b869b43 0x1704480891f176d 0x3bc2d74bf397e6))) (q (q (w 0x36a62e08bb69b4f 0x36ae476893316e9 0xcf25ebc6cd17ad 0x2b5c5bc4dad81de) (w 0x12a42d44b798eae 0x36c61c98ab09b5f 0x1e726d9c07b0559 0x2b5c57c4db5868a)) (q (w 0x13946ae4af99642 0x20c2f7855a89cb 0x122c36586c08107 0x172420b85409abb) (w 0x36de2e5879e882f 0x4ae3d9812b0ab5 0x36e629985e516b1 0x176c5588b8f194d))))) (q (q (q (q (w 0x2c944988b2c9b77 0x36fe36d87a29b7b 0x23aa6e0c5d51655 0x2c9469e48eb833e) (w 0x177c6bf4dc39262 0x35fe20484288bbf 0x1ec26e2c5c10f35 0x2403c4dc7975a)) (q (w 0xa046394dc9884a 0x372e14082bc98e7 0xc2c2c1807518e1 0x373e10286c29b9b) (w 0x1ea26e8c5830a9d 0x5e40c84dd386da 0x375e3f08cfe9bab 0x34e2478caad11e1))) (q (q (w 0xd2c3ce4dd98726 0x1d418582aa9bb7 0x22ce1a288b29bbb 0x377e02f82d10539) (w 0x2dd26f0c34b0249 0x2407846558caa 0x157c5678b109bc7 0x379e2ed8b7c9bcb)) (q (w 0x37a62ea85b70c35 0x28625d1c2cd1745 0x37ae5038a631aae 0x122266bc04f19ad) (w 0x81a6f6c48509d6 0x91c0bd420782f2 0x7ae10881ea82f7 0x23826f7c7631489)))) (q (q (q (w 0x19d444c48e185f2 0x2dde3208b769133 0x224a64dc4fb1935 0xb34202489385a2) (w 0x83e141820e880b 0x28a00dc7ab0035 0xb5405640a38522 0x763d5801c815b)) (q (w 0x1c8a6a6c75d1a99 0x224a390c721006a 0xb5c6d847238502 0x6e148801a9127) (w 0x72051c7ab0145 0x19dc54b401d837e 0x36c61278036952f 0x79a6f8c01303c9))) (q (q (w 0x34fc4aa4df38026 0x121c26484289beb 0x37e62298df7890a 0x2a0226ac4d51561) (w 0x1d8421b843510f2 0xe2a6fdc52b171a 0x80c3754dfd822e 0x52c42a8a949bff)) (q (w 0x2e964118ba49c03 0x149a701c3850b51 0xce2702c4e90986 0x11ac2674e0783fe) (w 0x16e450e446788ce 0x3c2235cc5113f6 0x211c3cd4c51809e 0x25e414389769c13)))))))) (q (q (q (q (q (q (q (w 0x14842c386349c17 0x383e5978d809c1b 0x17cc01b4e119b6a 0x9c54e800c9c27) (w 0x12a425080e701de 0x385e11483389c2b 0x1ee270cc4f71615 0x78a70dc8cb125e)) (q (w 0x2cbc6da4e1d835a 0x31943aa4e1f978a 0x2caa710c62b02b6 0x32711c79b165e) (w 0xa1c1604e25811e 0xa1c5de4e27872e 0x13a465a4bbd872e 0x38a618b8c70996b))) (q (q (w 0x186a715c1d90029 0x1d4427f86cb0e72 0x50431d47398eae 0x2f9e1d78be69c5b) (w 0x164a717c6970eb1 0x57431e4e318026 0x38d63f28d7c9c67 0xda71bc6971be1)) (q (w 0xcf271cc2510282 0x4e42d54e3b81ce 0x38fe2dc879a9c7b 0x57a71ec1411c79) (w 0x4dc6284e418226 0x9c07085aa98a3 0x822722c4a11c87 0x157a723c00b094a)))) (q (q (q (w 0x2f2621988991792 0x233e18987e1119d 0x39260cf867d0cbd 0x23b449986f916e9) (w 0x12e410c87f49c97 0x2ff43cf879b14fa 0x316c2f687070c36 0x23742ed8b750b82)) (q (w 0x1f5c66d4e4d9262 0xdfe1bf87a29c9f 0x1092728c3930f6d 0x394e2a785530af6) (w 0x1c21480250329 0x5046364e558012 0x395e533877a98db 0x3966013849d0b51))) (q (q (w 0x1df25cecb9d1b69 0xe4c4ec4e5b85b2 0x8a40ca4e5d94ba 0x398608a873a9cbf) (w 0x19ba731c56f0aa1 0x39963448715088a 0x7f4733c0e7004d 0xd7a734c3390676)) (q (w 0x16cc5134e6b8432 0x19ec51d4e6d946a 0x1a46e84e6f92d6 0x1b1c1258c669ce3) (w 0x7e419c4c678d82 0xa240cd88ba9ce7 0x17944f2419b85aa 0x1f646b14e758866))))) (q (q (q (q (w 0xd941b180269cef 0x39e62db8ada86cb 0x39ee19e813901e5 0xda3a4c7490c71) (w 0x542404e7d8402 0x1e9c58e87a29cff 0x3a0e0c482a69d03 0x2f1e37f8bc716e1)) (q (w 0x59c08484c116fd 0x2d545428213053a 0x247c40482b90576 0x24bc49b886710e6) (w 0xb3414087b11262 0x8d431a416786aa 0xb7c4cb42358c7e 0xb6449e4b7f85de))) (q (q (w 0x318a5bfcb7f1282 0x190c5404c6386de 0x18e2742c8731096 0xd5444583d1028a) (w 0x48c0828d8a9d0f 0xf445428b55042a 0x222c49189311072 0x190c0b3410586aa)) (q (w 0x2a6a091c3930cae 0x59e2d585a901ce 0x168a10ac3751591 0xf2430e45a38b72) (w 0x2b5c46f877f1622 0x17042ed891d124e 0xf345dc8b109073 0x1e7c3bf85db078e)))) (q (q (q (w 0xaa241cc5c11072 0x1c0c40d4a9b80e2 0x206e11083388e07 0x291429686f9106d) (w 0x287c4fe8a3b141e 0x2e3241bca3d147e 0x2c3c30f4ac98a56 0x2c3e2fb8e448c3f)) (q (w 0x153a5dcc4430acd 0x13ac2264d8b8afe 0x13ae1118278889b 0x9ea722c91f1855) (w 0x9ee0f281e30446 0x57a65fccbf0659 0x9846064e89822a 0x1c4c3e787c0981b))) (q (q (w 0x3a3642788129d17 0x9da747c4ff0ead 0x3a463ab874f044e 0x2ba71cc4fb1c71) (w 0x1d5258ec7a3163a 0x149431f4e938486 0x3a5e1d0833a9d2b 0x1b0274cc35507a1)) (q (w 0x9a40ee4e9b8952 0x203c41e80d89d3b 0x1ac6358832c9d3f 0x2e9a68acd1512d5) (w 0x1f147404ba78d9a 0x3a8e1c284829d43 0x398a069c0d319d1 0x6341574ce980ea)))))) (q (q (q (q (q (w 0x15be2b78d889cc7 0x38725a1c5211685 0x130c2074e1d8312 0x1232752c41d0906) (w 0x16ba753cc9d18ca 0x792754c83317c6 0x2e92755c2750d16 0x1f940964ba58c82)) (q (w 0x38ce3f28e32825b 0x3ab601180250711 0x3abe52685b91441 0x13e09b804f0139) (w 0x38ea758c24d0781 0x1b746328e3b86d6 0x128464e4eb38d86 0x181401b4eb5804e))) (q (q (w 0x12ee25d8e6a8c0b 0x3ade07381170679 0x61c11781d702f9 0x108c19a80e7004e) (w 0x1a7434d8e031066 0x20ca0ebc6070ed6 0x2f5a0ebc1d70662 0x1704516469d8b82)) (q (w 0x75e3b181d697af 0x291275cc52b141d 0x3aee45a8ad70f66 0xa9c156830b00f5) (w 0x3afe2ed8a2c9d7b 0x1dec5204ec1948a 0x283a762c6711d87 0x3afc5074ec19d82)))) (q (q (q (w 0x35d439084fc9d8f 0x281434e8a349d93 0x2fdc504469d94a6 0x1a7452c4ecb9472) (w 0x3b2e7658a1a8d3b 0xb160be82c50375 0x28ec4b58d0b1345 0x1ecc4988b93147a)) (q (w 0xd41624ecb9d96 0x290c75d8eca858b 0xb140cb8dd30ed2 0x35d41c685af066a) (w 0xb162f986010ba2 0x3aee51e86411475 0x1a3434c82c51d91 0x109c01284c908ca))) (q (q (w 0x10443388429070a 0xb1676281d70016 0x27ba764c1bb02f9 0x2262765ca490866) (w 0x295451b8a4d1c96 0x1e2766ca631432 0xf6c1d08c8917b2 0xcc117827d07b2)) (q (w 0x176c519427d806a 0x28421ecca5d142a 0x28da767ca2f0bb6 0x3b465318a190bb6) (w 0x23cc51e86f70d65 0x24545228907125e 0x217c7608a3f1d76 0x1da43c283c11486))))) (q (q (q (q (w 0x153c13e818b00f2 0x1d9c23b84790d32 0x12642538425004e 0x2c00385a90916) (w 0xcd40eb80350066 0x20cc19887a901ce 0x1e676282c50eca 0x27a213ec30d054d)) (q (w 0xb165078a3b1132 0x241c4988b93147a 0x296a42fca3f148a 0x3a0a483c9f31d9a) (w 0x67c5e34ec1861a 0x28f451d896b1346 0x217c34c8769148a 0x174430084f31aea))) (q (q (w 0x1d940eb867100f2 0x33043c140799d8a 0x28f437f8a3a83af 0x3b36183873a978f) (w 0x28ec4f4843316ed 0x2e4c769ca3d141e 0x1ecc76bc9311dab 0x3b6e3388ed9948a)) (q (w 0x35d43438693071a 0x2a2c2d486010ba2 0x3b143498425098a 0x16ba03cc0790016) (w 0x3c42d74edd870a 0x2c21480231dbf 0x1e40198385000e 0x2f5e5eb89fc9dc3)))) (q (q (q (w 0x14ac4da4ee38f36 0x14ac50a4ee5936e 0x22644be4ee79406 0x262e4c489811316) (w 0x153a774c2831631 0x3c44194eeb88ee 0x2c00384250046 0x3c2776c03300f2)) (q (w 0x8e44dd4eef821e 0x20cc777854e9de3 0x3bb423b8033000e 0x3b7a03cc0791dc2) (w 0x4e42d64edf800e 0x3b7e76f8ee18282 0x3b7a776c7e50ea9 0x2c21483850046))) (q (q (w 0x94412486c29dbf 0xf6437c8ece9de7 0x342a77ac7b30f62 0x28f44d18cc9172a) (w 0x291477bc96b1476 0x3b0a77dc6991df3 0x1df277ec6710d1a 0x3bec7624eff96fe)) (q (w 0xed41d88efb9dfa 0x35d42d48141006e 0xe343388385084e 0x3b7e76f80790016) (w 0x93477ec1ff02f9 0x3c0e77584249e03 0x3aa40788eef0046 0xc476f800b000e))))))) (q (q (q (q (q (q (w 0x24545214f059de6 0x2f260428bc89e0f 0x1e471e8f05006d 0x1d477f8a409e0b) (w 0x13242124eff8a9e 0x8ba784c6930eaa 0x1a7c21180270316 0x2c3c28f091d82)) (q (w 0xd544c34f0b8eca 0x1e74787c9d31e1b 0x3c4e497891f1e23 0x24545228f158f66) (w 0x3be434a8a431e2f 0x1d947858f198ce2 0x924128838d1d8a 0x39c1d883a30486))) (q (q (w 0x1ea45f185a90ba2 0xdc1da8ea90662 0x3c1403c8edf1c7a 0x1e471e80371de6) (w 0x1194204842680f3 0x8c012838688cb 0x11cc264842a9dbf 0x10ac004890a9e0b)) (q (w 0x24543ce490b884e 0x290c48a8ee29e17 0x29143d9892f123e 0x242c3498ec49e37) (w 0x14ac34e4f1d8062 0x1a765028a5f142e 0x13406582f51e2d 0x4340af80f118a2)))) (q (q (q (w 0x290c3ba86110c7e 0x1744782838d0fd2 0x242c23c84770b52 0x11e61dd83850b5e) (w 0xd423c87690775 0xe142d487bf0062 0x1fa60268eee88f3 0x1efc23c83a91df5)) (q (w 0x16a41c686711e3a 0xc41c285af1216 0x1ef63de87a288f3 0xeec628c7691d89) (w 0xe142d484790f7a 0xf5e1eb87a88777 0x1e8a3dec3d50c7d 0xeee23c83bb07ae))) (q (q (w 0xda1ebc4331591 0x2a2e1c284799516 0xbf434c88e51de1 0xdc2d485f31d86) (w 0xefc76e890b0fd2 0x3b843388a8b0786 0x3b8423c4a8b870a 0xeec5454edd870a)) (q (w 0x1e1476143bb80f2 0x3c6a545c6710eaa 0x3b6a777c5d10be2 0x2a2c7778ec30eca) (w 0x19c477d85d10ce2 0x29a45384a8b9e0a 0x26ac16689da94d3 0x1ea45454a6994d2))))) (q (q (q (q (w 0xec42d785a90662 0xe3412883b50486 0x712538c3bb070a 0x174476c41c5833e) (w 0x1a1c01b85a90c02 0x3b841c686710d26 0x29c47628edd070a 0x3b6e077800c9517)) (q (w 0x17cc78d4eef8b5e 0x2a2c70185d1006e 0xe14770838d1dba 0xcc42d74a7194e2) (w 0xe141dd8a710f52 0x13142058f028777 0x3aa409c87e90b52 0x13242914a718776))) (q (q (w 0xc2c1544a8b88e6 0x283c5e4894c8617 0x27a44d18a3d1476 0x1efc5384bc9947e) (w 0xd45f185a894e3 0x189431387549c07 0x3aa43f4854e8c4f 0x3bee037800c9dbb)) (q (w 0x17842d44f038a9e 0x261c16989a29e2f 0x12e025800c9e3b 0x21ee141887b1631) (w 0x2c664d782d31325 0x3b1278fc7691d85 0xd43088f218ece 0x3c8e71e8c510786)))) (q (q (q (w 0x3c8c762857d1db9 0x29c462883c31c06 0x32538c3bb1c7a 0xed423c4e038816) (w 0x1fac3aa869a88f3 0x17c43b88a8b0ece 0x1a2c77f81928d37 0x60a3f5c6710c4e)) (q (w 0x1a8c0c6898714d2 0x17443388ed90fd6 0x19c434a8ef88d47 0x1a7c0c68f188fd7) (w 0x184435187650fd6 0x1084013822f0d36 0xd4121800d083e 0x3c7c23c83c115f6))) (q (q (w 0xcd471e838d0ce2 0x174419887a901ce 0x3aa40778e030b52 0xcd61dd8a7100f2) (w 0x1d943c280d510bd 0x13b420f8421004e 0x1744308800d09f6 0xe9c6a78ec31c26)) (q (w 0x380c2d483350746 0x29c475480ef01ce 0x1e433883bb1c7a 0x275444c89d8866b) (w 0x29721ddc9cd1392 0x2f2a23cca570d9a 0x10cc29586410dea 0x27d452e8a1b149e)))))) (q (q (q (q (q (w 0xa0c196469b94ae 0xab2351c9c3131e 0x35ec4ae47eb842a 0x342c4b94a71937a) (w 0x2a2e52a89ad149a 0x2f2e01b84f31b4d 0x342e5598e030b51 0x1b026a7cb951991)) (q (w 0x326c2d44d7b84a2 0xe147708d7b006e 0x268c16f894c9af7 0x1ef63f187bc9c07) (w 0x3baa76ccef30669 0x16a42d585e10fd2 0x3bac24686c09dbb 0xdc41984fb0fd2))) (q (q (w 0xcd46bd8e3d1dba 0x1b02246ced900f2 0xe142d488339c72 0x2acc0064d7b866a) (w 0xcd403c8daf1c73 0x17844194ee1891a 0x2f2c19a80791b2a 0x38f42468ee11db2)) (q (w 0x1e6c52140799af6 0x25aa19acf07123e 0x268c4e98a3f1166 0x123619a88891376) (w 0x283a419c0350785 0x1f8406a48898bb6 0x22ce028800c81ab 0xaa26bdc2511d25)))) (q (q (q (w 0x215c4e94d95842a 0xd144bd4e939376 0x4e44594ed98696 0xbd41554ee1827a) (w 0x3be60be800c9dd7 0x20ca4c5c98b1319 0x4744ab48338066 0x26da77fc9751326)) (q (w 0x129c3934f1996ea 0x3bcc0fe86c30d8e 0x3c8e76d833c9e3f 0x26444d68c7312a9) (w 0x2d544c34f259432 0x3ca634984249e4f 0xaa2795c5f309f9 0x1bfc5284f2d8612))) (q (q (w 0x1bdc5234f2f9492 0x274a797cf2f0df2 0xcc5f14f31871e 0x1d52799c5a91dba) (w 0xe444eb4f3584da 0xe444ee4f37937e 0x32f44dd4f39938a 0x26b437f8a86997b)) (q (w 0x3cee4e28a4d14aa 0x3cf623b84730c69 0x33c47d81310195 0x23ee1cb89ba8263) (w 0x3cfe4e283971359 0x1df27a0cbc70f5d 0x9b401b4f43994a 0x3d1e09d87e89e8b))))) (q (q (q (q (w 0x266a7a4cea90a9e 0x2fac7054f4b872e 0x3d363f482ac9c17 0x1347a7c1fb0019) (w 0x16ba7a8c5ab14ca 0x9a7a9c5a91e8e 0x2dd44e84f4f9e9e 0x3d3a7aac9df139a)) (q (w 0x1b0a075c0e101d6 0xd2c1974f4f9cfa 0x3d660aa8d609eaf 0x3d6e4d883931329) (w 0x384a7aec0851359 0x13d45f14e138bee 0x3cce7a48f329ebf 0x26ea7a4cbd71485))) (q (q (w 0x6341534f619db2 0x18dc09780f09ec7 0x396c4e940f18b5a 0x3d4401887269ecb) (w 0x16a4253854f1dba 0x32c18881629ea3 0x2bd44aa4d1f9a3e 0x3d9e50c8a071322)) (q (w 0x3da64de891b1349 0x1be44d4891b1381 0x2a1c4d14f6b9ed2 0xbac49e4f6d9376) (w 0x92c3634f6f85a6 0x17dc0784f718d82 0x3dd614389a29ee7 0x1cc27bbc52b170d)))) (q (q (q (w 0xe3c4d44f79810e 0xc4460b4f7b93b2 0x27da7bec3ef07e6 0x34327bfca0d0b82) (w 0xa1c5c64d0d822e 0x26645ac89a49f03 0x3e0e2198e489333 0x1f0240ec1111039)) (q (w 0xd544d84f858e1a 0x26dc7bf8bb49f0f 0x2fdc44f845e9f13 0x7ca22fc50b0866) (w 0x227e197832d046e 0x3e2e5088b87129d 0x3e36195812701b5 0x3be63618db11df1))) (q (q (w 0x3e3e25385f30b51 0x27627c8c9190b51 0x129c5d94d3b9a76 0x3be673e8ef89767) (w 0x2f027c9c265045d 0x1cc2a74bc1894e 0x2f1478c89b89f2b 0x18ac1f94f199eaa)) (q (w 0x3e5e7b587ae9eab 0x16b26a9cd531411 0x27527ccc13f026e 0x26d27cdc9bd0722) (w 0x3e764e289b90b82 0x26326a8cd51138d 0x3e6a7cfc9c10146 0x3cde3d98f370dfe)))))))))) (q (q (q (q (w 0xfd27d0c57f1b11 0x2e5479d474b8e96 0x34ec3d74b959516 0x67c5f74f3b9b02) (w 0x3e8e37c8bc497df 0x2f1642b8b2f1789 0x1ea707ce0f10ad 0x3e9615682a7061e)) (q (w 0x26da7d3cf7f1431 0x26f44da89c108be 0x117e4d989c51372 0x290a39bc9010e6d) (w 0x115c4d149018b82 0x3b127d4c96b13a6 0x3d4c1564fab8ec6 0x277c22b89ae9f5b))) (q (q (w 0x271c5278a5d12ea 0x3dc45e08bae88af 0x36ee16d8dba975f 0x25644bd8bef12ed) (w 0x2e9a7d7c0a31312 0x25e44d889bf0df2 0x25744de89c71382 0x3ec601987e8974f)) (q (w 0x3ece7a98ea917c6 0x25644bd8ce512ed 0x28c76c898d1312 0x2a1a5d3c457174e) (w 0x1be416d83971732 0x256449d8977033e 0x2e66051898d1312 0xda34dc69b1411)))) (q (q (q (w 0x3c439085f304a6 0x5dc00386c71ee6 0x9fc7d6819102f2 0x10a401280231dbe) (w 0x1c49640f1870a 0x3cf47a985af11ca 0x3c434c83090fc6 0xe147828fab00f2)) (q (w 0x1a4c23b84290046 0x3b14213868d0d32 0x12346478f9c81e3 0x1b1c5228b951dee) (w 0x1da47d6819102f2 0x29c2246c0251dbe 0x2e4c56b89a3150e 0x3cbc3ce8923123a))) (q (q (w 0xd045d78f07172a 0x268c1cb8ef694e3 0x5e436389bb1dbf 0x291453882a70322) (w 0xe1424687690612 0x3eac33880f1004a 0x1a3434c86930852 0x2e52078cec5084e)) (w 0x19c43b48a45174e 0x1a4c1c28fab175e 0x3b14213868d0d32 0x48d81e2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(13,1008898684031033397),(14,8855247873136459685929),(15,224855228514332),(22,29017651170518961221894171),(23,1315105519970877477),(32,1270064574820999191),(34,4685981949314378358857),(36,1072081766720310875290756890643),(37,106663500767381),(39,117659959255191),(42,1540282755446251587),(45,93091900048575593386844185),(54,7859159740101682217107),(60,1062977619862528191),(64,1342130966160039973),(65,12618144951404268347417),(69,12654718649889257062408),(81,1080956278068961333),(84,84628017358724685541613588),(85,72846340790327503502999688),(86,255041945254959781412753186841),(87,139104395993276),(105,27505866598602031528951835),(106,75264524673640661775818925),(116,873801142920011931),(117,589330793994154389098380648603),(120,5111751598246773267652329839476917),(123,93090424349585941761245209),(124,12765570287955625025562),(128,841895943989744067797458550813),(130,126941897095516477280682037),(142,93090424327064095132295193),(145,314474552710824718271183757351),(146,37782916629923850497703956),(148,77380144655278989490102432),(149,115465033918152339079446559),(150,8892344072205176938656),(152,35893496849265984064577872120484364424),(179,1058467972921122988),(181,117656267776091),(182,9445818456959042117839),(185,14497259541),(186,129358678485806842428817443),(189,102266125508775),(192,93095258063065998715953202),(193,16643850296),(199,98967523492005),(205,11437553318590417281059),(206,13208364209916566904867),(211,1720444883556851791),(219,57430913249739798144680103),(224,6490680577825688097965428208623653),(225,75263934175139728844816520),(226,108203030301612311140818985),(227,15532428756830967447572),(228,9187518980837935972488),(229,869297544567750809),(230,257522661627167870579594543126),(235,864790095776915560),(245,1342132618984276011),(251,8781713157803979694253),(253,1071986469458256035),(259,102266259726501),(263,37782289553216984526004249),(265,792374714829109685930913316909),(266,112163139592373),(281,77380144848956864553558185),(282,77379554463061318086918296),(284,1144037462735388731),(300,71032472549158379721228440),(302,14757683507487614107671),(303,111225787599531549472956457),(317,594281343638898662748470952072),(318,1121499673456353444),(354,13208904702351501041771),(385,136901613240344),(389,846776247090618516),(410,1878139599186640988),(419,1540282755446284355),(420,11363613216609780801565),(431,22971952030670855738851356),(434,112163139592379),(435,140754468479163),(437,112162871140533),(444,139101912703165),(446,139101912670389),(447,140754468823221),(449,1135012671898730676),(450,14228742341),(475,140201558532283),(477,886437612163975308768954900544),(478,1764772678842627621001463918174230),(485,138554371817629),(491,31133455840301347754287154),(492,9372026976514685665375),(509,851279295821291666),(513,11363640238757300838436),(514,38388006945207401260163094),(522,29017651170518961221894172),(523,12544348966810664149065),(525,3099395315892465532956),(535,792320012116377257676477235225),(536,8744810636617775857818),(540,14020088499305101877301),(549,1040449724778561682),(550,963885232645791938),(555,5152326320066700285549632944062589),(556,1764780107389483911016690844114966),(559,343044507361688389310106436066154102947898),(561,959374484850303128),(562,128107333345477),(563,8707786551778684231817),(565,1008926177526521949),(572,9372026982006338330733),(582,5111751598246773267652329839526074),(583,104466155413658),(584,76169411041232688092774554),(604,1531271707766693965),(605,32946217245302501107204124),(618,1764723158218520291320311362822164),(619,1765480878152605755),(620,9445818463007429492847),(624,1540278906820091926),(625,114859537981652103437107245),(626,1540292101295194191),(627,9445818456959042003104),(629,1080961229026295973),(631,9445818463007429746864),(640,58488567355925535639224927048329166878),(642,12987070831177568460873),(643,8744621485983115149468),(646,1035945575865442501),(668,218259165700130),(695,118211795656857),(697,9445746397715736567961),(721,104576695492558151838416922),(733,72846340934460285912662152),(737,12986944728738130567197),(738,14316384837784073674811),(751,12987079838375816536096),(752,13624737989),(753,1540287703517159503),(756,11806208973589176557600),(758,1720444883556819023),(770,1004423127856955566),(773,1144037465621479638),(775,9371954918370892693679),(779,113262651236535),(783,38387453493361539474391072),(787,72846562344933715607232688),(805,120410080764061),(810,115457101710117002365558855),(813,886468435344661454830715985993),(832,136347026006057),(845,42207857223901414881944767962855309406),(846,5111781310923889757479282345443396),(849,777501304935034428973220593690),(856,14056698240332883968026),(859,13355938164155175510058),(871,767561210961707746907247755289),(884,138554573168874),(885,1071985916682657962),(893,140754468511931),(897,1751970081485447198),(898,1540284404982276166),(900,33854018603831621241389086),(907,132507192058014),(910,1062978720179380399),(912,1144046262788374758),(913,28412966877251568434323481),(918,9445872513348911407301),(919,170980635459634),(920,31133049908326391303356434),(921,75264524574546076341141640),(922,96717644530288698228908057),(923,15348200036564627947568),(924,5192893617573409530845895238336604),(925,959370087072440473),(932,72846377827951732873371808),(933,633898146491870578942523408544),(944,237501088940082),(976,37782916796574081288208404),(982,1711436585461260333),(986,14093884489946221781051),(990,75263934278735717098578109),(1012,102265185853589),(1013,918840439003709588),(1015,3800475159739217780754),(1016,213859441066002),(1017,216058464321554),(1018,216059135492124),(1019,218257487577106),(1020,220456510832658),(1021,222655534088210),(1022,220457182003228),(1023,224855362748446),(1024,229256563753020),(1025,1711436585461309485),(1026,65969227092849154427492348360124604450),(1027,187475121897532),(1028,3547457),(1029,240188780772717484930513690649),(1030,3252489),(1031,213310356422684),(1032,37782510954696409239478325),(1033,217708402933788),(1034,1711436584387567645),(1035,222656205258780),(1036,129661352860747545828737094),(1037,1067457577909444781),(1038,9445602264933326889115),(1039,217708537167902),(1040,1008928924963709084),(1041,197368914526258),(1042,72844901930781155104465056),(1043,227055728476210),(1045,3252501),(1047,4543811930510723900533779375227016),(1049,1144028117624897718),(1050,2547993),(1051,42207857223901415029527734347379753030),(1052,38388007003771790749769793),(1053,1585355586030780508),(1054,3186971),(1055,3219739),(1056,58487999441028388177281592853386199064),(1058,28413151353713248679927833),(1059,209463542431794),(1061,231453774987314),(1062,8633891473697612832933),(1063,3252517),(1065,3252519),(1066,1535780805556273184),(1067,1711436584052072507),(1068,3186987),(1069,279805582297442758076450644041),(1071,76775645036653104183443550),(1074,3416373),(1075,3449141),(1076,554662426678488025538321612936),(1077,1148547110146531482),(1078,3547445),(1079,767549120891854861372280422425),(1081,3449143),(1082,2941239),(1084,3547447),(1085,15237573588926331265050),(1086,3416379),(1088,3547451),(1089,11474266672099597148185),(1090,31132238202054700417024041),(1092,117656267792479),(1094,140204713058540),(1095,3383643),(1096,2679109),(1097,93696436884977388666372121),(1098,1531305792627163204),(1100,13208377722364716834889),(1101,15827698273495051329561),(1103,6369414459848786694579663816376346),(1104,3449161),(1105,32039412254177979615510556),(1106,10441334570166161858626),(1107,3318091),(1109,235302065684530),(1110,3514711),(1111,2761035),(1113,873787398487720084),(1115,9187528011130492027040),(1116,3449173),(1117,93696436785893249061896230),(1118,28413151353713250492006420),(1120,1896067126008627222),(1122,3514715),(1124,3416411),(1125,229254751731762),(1127,1121528812863496361),(1128,130857655943341),(1131,1058466322244468931),(1132,2892123),(1135,3514721),(1136,869295345141883030),(1137,139103321989308),(1138,828761848514101396),(1139,3023207),(1141,127243501266566929411661865),(1142,3481959),(1144,13245014476742516326422),(1145,3416427),(1146,3481963),(1149,102263104725047),(1150,106389641527147773230243913),(1151,13245271212161739063376),(1152,138544975421525),(1153,71939609532131683140452521),(1154,3481969),(1155,5152356033651507408396471498244220),(1156,9298240007917838893258),(1157,7822320315492702863515),(1158,1711466822836650043),(1159,76171182144862936817508547),(1160,1071986469458288813),(1161,1531271707766530077),(1162,131957099831405),(1163,1004420376862843026),(1164,76775645059171102991573206),(1165,1720444882952609847),(1167,3416445),(1168,14094177265709348806750),(1173,314470926191660845255535288393),(1174,1004404981955256466),(1221,886437612311621326649788104756),(1228,846820507485345285507434299446),(1330,112161730027669),(1331,136355549855849),(1332,9150449851756030926901),(1333,864791196093849657),(1334,8855473099851233566804),(1335,6715371514092491055158),(1337,8121098343),(1338,972894630655205529),(1339,65288746528717261354745992),(1340,1080969471806201911),(1341,1139515171880214698),(1342,215509513912350),(1343,11806208975238511067165),(1344,6287802019077125185725624383627314),(1345,986402131136774339),(1346,1711436585125814325),(1347,1720444884026351671),(1348,869299194237984922),(1349,7261726630617744612908877915062376),(1350,140203504918735),(1351,139104127639708),(1352,2804202360970796040210),(1353,1062978719374139562),(1354,12544200348022960726041),(1355,34156102471260893316792361),(1356,2878034374362090684444),(1357,846777897163399321),(1358,586854610503392973041473765539),(1359,1071985916615409820),(1360,139101912670395),(1361,1139541013624758459),(1362,3137877),(1363,869299194237984938),(1364,140202699612334),(1365,8265042121578645217351),(1366,15975132599651529965590),(1367,93695551328666912121307177),(1368,93694961032856553415655449),(1369,122060489056403),(1370,120409342337178),(1371,986391685037809818),(1372,1531305793096949842),(1373,986401580642582683),(1374,140754468577483),(1375,130306826412186),(1376,130305752391836),(1377,1711436585125978189),(1378,1071985917487964323),(1379,405366852450582597),(1380,3615985224646505578546),(1381,76473450290568017609162921),(1382,197370860912702),(1383,3137879),(1384,1544804498559189054),(1385,1042453715997897827984704462921),(1386,1711436584387829820),(1387,3383679),(1388,3416405),(1389,7748737179928536761279703933476946),(1390,9187564034978299257016),(1391,3514709),(1392,1148550412171329694),(1393,75264524646595421894131848),(1394,77380144655277889508679840),(1395,1720444883154198590),(1396,63478344971090149719504019236122746962),(1397,1148524020402397338),(1398,3137845),(1399,314464578630037007611051024409),(1400,118761551667395),(1401,169881123831858),(1402,12544177830023884349465),(1403,77380144655278989221634208),(1404,1860056470931521615),(1405,9372022455321329320094),(1406,9445818456959444754633),(1407,2629943),(1408,118761551667401),(1409,13208440772759499882534),(1410,139104396091548),(1411,108202919607636519910301769),(1412,14020088499304699224117),(1413,113262516822174),(1414,3137889),(1415,8670983144969795371167),(1416,1720444883154165822),(1417,3121493),(1418,140754468479157),(1419,986392784549527699),(1420,9371765743541136859193),(1421,869297544769216676),(1422,1153060609002840245),(1423,77380144655278989020307616),(1424,3383639),(1425,208919893876828),(1426,3449175),(1427,4685936913318104653894),(1428,38387195238940658578825278),(1429,1720444882952658999),(1430,14093884482798926438455),(1431,3137917),(1432,210564866211932),(1433,1720444884026400823),(1434,14093884482798926389303),(1435,70124486727690471777525896),(1436,8120705079),(1437,9445818463007429755055),(1438,72241877839983394625495176),(1439,1531292598890307604),(1440,1139516820946329748),(1441,77380144799411770624311449),(1442,68010047216050380687458440),(1443,77380661380308926490812592),(1444,520009945263114716914978925390040601427992),(1445,16980517057),(1446,131954818482281),(1447,136903761068118),(1448,70126220762173494508462216),(1449,38388006954229444257472567),(1450,1711436584052072501),(1451,1715922041267961876),(1452,12618036868861838114889),(1453,12544200349122673680409),(1454,8120606745),(1455,1711436583985127484),(1456,210472778962622732014591377426),(1457,7343049350197241128486661276581930),(1458,11437260579666835972118),(1459,12617964804669589348377),(1460,38387453335714659312222246),(1461,38387453349225458194333734),(1462,1751948089373245458),(1463,77378373745326066475860128),(1464,13208440772759567261734),(1465,111225344864161882050404425),(1466,1720444884026662999),(1467,13208440772759567261766),(1468,1022615852594555036336433127518),(1469,1531274456680013844),(1470,1720444884228071518),(1471,864791194214801465),(1472,1531274456680013892),(1473,111225344864161882050142249),(1474,1878054926387961875),(1475,12617996332616565317657),(1476,66525352886313),(1477,8120705049),(1478,3615985224646304251954),(1479,2810167),(1480,1724929240522702916),(1481,3449191),(1483,3137847),(1484,4868347812307238553694265598763058),(1485,38386863053415099488682022),(1486,1445724207110955067),(1487,108202919607636519910039593),(1488,959370086870974611),(1489,11363487116369903132708),(1490,34156102475776039628357682),(1492,209465488818270),(1493,4686036005156035477596),(1494,210564866080828),(1495,76775645045663053291151562),(1496,1720444884228038750),(1497,1062978719642771663),(1498,1711436584052023349),(1499,1711436585461702748),(1500,8191327264457946112150),(1501,106389346379243693456040007),(1502,12655038424156780027926),(1503,314465182945363844141590921241),(1504,129758144454863),(1505,38387564200847579160395849),(1506,4686036005154961498171),(1507,128658296529007),(1508,594281949503896141948328804446),(1509,8228234248008869593235),(1510,272378244514564324466885279817),(1511,58337681405927365620793497),(1512,38387453524891683191767091),(1513,218259971137554),(1514,188574767890526),(1515,123159530414173),(1516,534854781291855223646099546248),(1517,1616843949111656518),(1518,11363464597822077575204),(1519,23576045938027306682605586),(1520,1139543212782231701),(1521,128656686538949),(1522,9445872513348911407290),(1523,140201558548671),(1524,136903627808916),(1525,102266795630643),(1526,77380661380308926557708457),(1527,11437445232199628939305),(1528,1067476271016558792),(1529,37783101309059611555962953),(1530,923343489412317364),(1531,12544348973408069525572),(1532,38387453524891683191767078),(1533,1720444882482815007),(1534,1891580569482674205),(1535,8121016393),(1536,140754468716763),(1537,1540284404982276118),(1538,131957302050973),(1539,14094177263506634293307),(1540,14094177263506634424379),(1541,11585127268431583174682),(1542,309519166034519324153791086633),(1543,77380144857964064949215408),(1544,72846562326919315621159088),(1545,981901272838471763),(1546,557140121141952939102823506070),(1547,123156108107928),(1548,77378373754335464955224224),(1549,71637414930178279128506504),(1550,9445602264933327044669),(1551,1058450378654703779),(1552,1720444883825385566),(1553,13208364209916567019555),(1554,1008928922883293336),(1555,14130629346660748550169),(1556,7822104082230603603991),(1557,1711436585126076507),(1558,9187383865151929393302),(1559,855787295844130979),(1560,60755311598650549368701076),(1561,12080996517),(1562,116560313409685),(1563,227807264501303328064137478164),(1564,1153058407294771353),(1565,2761029),(1566,12617996332614753345561),(1567,104466155388989),(1568,1058450378654703791),(1569,8523206504556082290853),(1570,1724947384343814236),(1571,3121495),(1572,28412966809694825110355993),(1573,77379480572492335677833375),(1574,9445818464106941358256),(1575,633898146602654643770208157857),(1576,1908919),(1577,1711436585461702716),(1578,1540300897656692806),(1579,7158192487895150117023),(1580,1720444882751512638),(1581,1720444883153903647),(1582,1013423178809458849),(1583,1711436584387518493),(1584,1067481766225600674),(1585,1139539911093215405),(1586,132507057873052),(1587,1085497268340605086),(1588,132507192090782),(1589,963886874597425235),(1590,122608164495519),(1591,1067482319001313434),(1592,65289410679062857581273236),(1593,11437373172956055117849),(1594,70125667467947571359850649),(1595,9445818460807802511536),(1596,918833841128644764),(1597,5192910944804581848725346863087809),(1598,1035927981531652261),(1599,4706088536082561923127191480361096),(1600,4706088540918339015584700628803736),(1601,65289410679062857581273238),(1602,9298082356639026282652),(1603,96717644530288698296016921),(1604,1121502422638174372),(1605,129758144053359),(1606,109411956125732189210689610),(1607,864791192536604731),(1608,106389051217826614904102937),(1609,1080987070838218952),(1610,115459278781731209726378008),(1611,1004420376862851223),(1612,122609439637699),(1613,1058468521871622306),(1614,1085498367852232860),(1615,8892402629444485013660),(1616,131403384914083),(1617,38388006895682099480059957),(1618,819747501359702073),(1619,12617996332615760011289),(1620,959372835851509917),(1621,72846562344929316084162736),(1622,77380144857966264442429647),(1623,1071985916682657955),(1624,96718677547955176495046704),(1625,8560293671679284551816),(1626,123159329726664),(1627,11437260581316170539046),(1628,1144037465285902431),(1629,1499238),(1630,105565599555647),(1631,94908868180439524536967218),(1632,864790095776915513),(1633,155586130198558),(1634,1540300897656692758),(1635,123159933796447),(1636,1720444883825385534),(1637,58488323967010291819139297937610440727),(1638,12618036870511374032969),(1639,1153060606586699971),(1640,210563054059570),(1641,38387010757986372278476850),(1642,2039862),(1643,117658147291287),(1644,1531274456545533971),(1645,140754468823233),(1646,155585324793874),(1647,1878054926186668085),(1648,2089062),(1649,2804229396314603143186),(1650,34155954726159423440871465),(1651,948291390012129210187790065714),(1652,968391031027835033),(1653,1724932538856071223),(1654,38386272807148185243189276),(1655,2039910),(1656,1153060609539448931),(1657,9187564039926101582008),(1658,846823529135496283452911271961),(1659,228706942304350),(1660,4685954936513512489010),(1661,11437553315291949621270),(1662,7121298996997744017558),(1663,9445854489604351598745),(1664,96718234826099056934559785),(1665,139103993340097),(1666,12987079838376689066064),(1667,38387564200847579160420425),(1668,1932097572764876880),(1669,999919527021469858),(1670,9445602264932790018197),(1671,93089686452799196591702036),(1672,851282594758877330),(1673,1878054926790713394),(1674,109962438058089),(1675,38552155674844440691946135739633565848),(1676,119855291048031),(1677,213860716535842),(1678,981897982089142466),(1679,304928894237698004548296326711805285138568),(1680,8855473106448706035808),(1681,128657827389637),(1682,14093884491596361588791),(1683,65592084932391524614971538),(1684,1787953244006555682),(1685,1153060608599883932),(1686,1720444884026613847),(1687,63478344985927296229721284363619360796),(1688,16643432489),(1689,14698496159),(1690,130305551278274),(1691,106390158108042179646234701),(1692,11437274093764252966950),(1693,8855473088856519991360),(1694,1540282755446382614),(1695,29319587364915352709799961),(1696,1896074272699867186),(1697,136897720999995),(1698,136897721278559),(1699,2039894),(1700,968384434159239314),(1701,8043739782374401204373),(1702,15386372533259505950771),(1703,1616862092395864126),(1704,9371810782839703584831),(1705,1144031967324389459),(1706,8634085102639039438944),(1707,12618144956902162472982),(1708,8855473082259450224692),(1709,986394981894971547),(1710,130857655181387),(1711,1040442028197167250),(1712,8892344072204908503200),(1713,140754468872379),(1714,130857723322411),(1715,981873240057274514),(1716,136901614280841),(1717,117279824591127131208507436),(1718,71335294331400890841784490),(1719,1067465274222354596),(1720,918837140670292132),(1721,1499222),(1722,1062978718233223331),(1723,4132561623149539852316),(1724,16710942774),(1725,9445818463005819003055),(1726,77380144857966264442167465),(1727,116561924382917),(1728,1720444882952659003),(1729,869298094457921684),(1730,2804103279580172009500),(1731,574473699433001613256558190728),(1732,118761551470745),(1733,123709353566356),(1734,139103993036956),(1735,2629947),(1736,98966449619093),(1737,57495804275338517997267879484906291226),(1738,918840439205175444),(1739,12765570287405265166362),(1740,92367097372725),(1741,1053954476615459010),(1742,141304224751680),(1743,96718751551107552183230505),(1744,4685914397519326462002),(1745,15348114455525578956825),(1746,1540282755446382662),(1747,120410080764051),(1748,14020088508102268952661),(1749,1616862092597141591),(1750,986391685037899923),(1751,129207516225731),(1752,131405465313438),(1753,64080005230588764028600466),(1754,1711436585125814331),(1755,1711436583582269469),(1756,12618144960200965808201),(1757,2576106206328102907656552053022745),(1758,12655038445049581412407),(1759,140754468872427),(1760,14093884482799194873911),(1761,1724930340168572950),(1762,1711436585126076501),(1763,4686036005154961473596),(1764,61662596385283664839377045),(1765,11437233557519181594646),(1766,7859218298442515480729),(1767,1071986469458370723),(1768,117111478493332),(1769,139104060137653),(1770,94569476980901),(1771,9187564043775398912153),(1772,11437553318590417379366),(1773,1711436585125765173),(1774,959366237774971033),(1775,93090424327065194845323289),(1776,37782916625420250870333460),(1777,878304192523108507),(1778,38386973864500974376697878),(1779,14093884491596361900119),(1780,12987079853770187432016),(1781,846827762958868537010020950038),(1782,8560262141533687939208),(1783,2039934),(1784,70125113957525223174881433),(1785,70125113957525223174865049),(1786,5111543591372443161683787342372917),(1787,70125667485961969869537416),(1788,4706088545755149233812123208401032),(1789,2089330853836788865453115123884082),(1790,9298023808193998979221),(1791,1071985916682657967),(1792,240188780772708477731258933273),(1793,100065759666233),(1794,131956429430987),(1795,855787295844196515),(1796,4612172461069388365874),(1797,102266796671027),(1798,9445854494552758141129),(1799,4686035996358868475963),(1800,4686036004055584088123),(1801,123710025195694),(1802,586854611093760847591421329563),(1803,855786745148817573),(1804,1004412131129745566),(1805,38387453497865138430525490),(1806,70126220762172394527023240),(1807,4686036005156035239995),(1808,5192893617573520432040601749684385),(1809,38388006945223346661892151),(1810,873787398823288983),(1811,11437553315291882373142),(1812,75263602169766953224446100),(1813,101716705083529),(1814,9445746390017477181599),(1815,77380144848943669944123561),(1816,614085967338297850455674658953),(1817,72846082666532455566549145),(1818,72846562344937564031951017),(1819,72845197051658138817970329),(1820,999919526820143266),(1821,8080592741425252483229),(1822,14698406047),(1823,1711436585126027349),(1824,864779649745617045),(1825,999919527491109023),(1826,1878069771338784859),(1827,7637866384454172639403),(1828,108202661326181395658629161),(1829,13245334264205454090327),(1830,69792177936195085683192264549068349495),(1831,139104932946113),(1832,14093884489946221781047),(1833,1013427027838517396),(1834,954871434978828435),(1835,136355549855865),(1836,999919526887129244),(1837,66527433334839),(1838,9372026958915654115383),(1839,103915929772194),(1840,7859141737248313286809),(1841,6936804533563641110676),(1842,1085494517682479270),(1843,986400481130938523),(1844,8670956115124821655739),(1845,32946032777861764011687964),(1846,9150593986731289845845),(1847,126455112474729),(1848,117111478493331),(1849,855787295844180131),(1850,65893836438640557743071303),(1851,139104395993275),(1852,7748737179928536761295097431810130),(1853,65893504672012992762839186),(1854,1058459173606678686),(1855,65289669010057028514939032),(1856,140754468872373),(1857,846777897163497635),(1858,8539149485082608230779554481233970),(1859,69789662632706739186044562319086125109),(1860,864795043109781656),(1861,9408924972110560370878),(1862,161083554103324),(1863,9445818464106941120593),(1864,633898146676441610717519790248),(1865,1711473424000327772),(1866,633897843965299302451033735328),(1867,869298094726373530),(1868,96718677547956825762471968),(1869,1071986469458632899),(1870,58337459986447837458366600),(1871,22971730593165382785392658),(1872,140204713058485),(1873,70125519893996081396629640),(1874,8560212598639050645640),(1875,8892402629445357707420),(1876,128657558904986),(1877,72846303896839356083912840),(1878,1135019818724311220),(1879,9298194960917522522197),(1880,9371810785588482990238),(1881,72846562340426815028764842),(1882,8892402629446632571036),(1883,986391134141128853),(1884,14361993299),(1885,15705358435),(1886,64080005230591513344573586),(1887,123153825914967),(1888,1121499673456353443),(1889,2031720),(1890,2031849),(1891,123159664648287),(1892,69519950026403812748853411),(1893,8855473093253559672903),(1894,959372836119945369),(1895,8486511197879192567903),(1896,9372081019710214209631),(1897,108207494967681382668558440),(1898,127248076626611792170180712),(1899,115763281340272815010472040),(1900,864790092890742843),(1901,986394983572717723),(1902,70428120333326306072019102),(1903,70730646769477212795895867),(1904,873803341943267476),(1905,1711491017931202668),(1906,963886880972759098),(1907,1080981572541087827),(1908,11585118262331840045082),(1909,824258248618221716),(1910,72846562344933714600403120),(1911,986399382089195682),(1912,1144037463138140328),(1913,129758144225455),(1914,945862965659049165430069387326),(1915,70730646769477212795895870),(1916,584378730535534196083339280530),(1917,959373385405841557),(1918,842269348727128227),(1919,6247611085872532137038899719929906),(1920,860290344910356643),(1921,972894630520987810),(1922,128107333427397),(1923,138554573144173),(1924,5192913425520954092845508001808560),(1925,1711499815500619836),(1926,98964435640381),(1927,105565196886077),(1928,1711473423597674604),(1929,1724984222479786092),(1930,58035080741394615225794622),(1931,122060489162949),(1932,945862965068681279883260715118),(1933,628949711139100022139681226814),(1934,100067638714425),(1935,5152326321881675633140641840980141),(1936,1908951),(1937,8080547705979137245346),(1938,767598994579597709721581092926),(1939,1711466822836650049),(1940,9187564044324349452482),(1941,71939388288306286689861830),(1942,1121502422705283220),(1943,1080992568865448047),(1944,105557344608311),(1945,70730757616601235317104826),(1946,77380144857966262831554735),(1947,945856920660845053127605215326),(1948,9298023806541174374463),(1949,115461271246285942704291899),(1951,9297996782744386895935),(1952,1720503715952058462),(1953,819747501359702120),(1954,1085480772847411358),(1955,122608030015637),(1956,138553499222109),(1957,7822239212209657339963),(1958,6936813540762291781787),(1959,8781713157804248031390),(1960,190087290087977063820275954410537030495452301712965818),(1961,120410080755861),(1962,633893310419657238951633584304),(1963,94905288791508336031121434),(1964,8892344072204908503199),(1965,7084387493899240202298),(1966,9297978736457355042839),(1967,131407344656581),(1968,864793395117137981),(1969,846777897163530409),(1970,105561237291063),(1971,841875396936855634204349661252),(1972,115460902113240587350884446),(1973,945858734049547451274579796062),(1974,1720477324451766382),(1975,819738703185780789),(1976,129758144315567),(1978,12214296627),(1979,12617996332616766644249),(1980,255041944849050336551080542231),(1981,8855301946572114747451),(1982,633893007081312119729128022171),(1983,8265105231898758324310),(1984,29622150960302524432080951),(1985,108202661326189092441350185),(1986,9445881516151193452734),(1987,7084387462558729584693),(1988,940902137598948757088779288629),(1989,846820508001719015980996902967),(1990,52177918696913520918137652931048202258),(1991,129207717552335),(1992,628946084324729675706699268298),(1993,71333744647248522018898084),(1994,118761551274137),(1995,115461271246282647860666462),(1996,120410080534679),(1997,8486367067297953923135),(1998,9298167936026860560442),(1999,8855274923878597517424),(2000,123709353795737),(2001,14093884491596093202491),(2002,75263454537274165730443410),(2003,9298167937128117018710),(2004,58035154713018495121809467),(2005,2089193),(2007,6288141257871193811275180994977851),(2008,113811936993429),(2009,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29147058b991375 0x1f8c31f815d0ed2 0x3c147d5848d14e3 0x1a3434c869308ee) (w 0x3bc40788ec5084e 0x3b14213869901e2 0x1e1411a40f19f56 0x1dc6c48473091b)) (q (w 0x3b14078857d0a9e 0xfbc11182a6972b 0x2e5418482150fc6 0x153c03c8077004e) (w 0x3c42118ec50afa 0x21cc7d789ba972b 0x17443b489211262 0x3c4211857d1ea2))) (q (q (w 0x3b1434c8b95148a 0x15f42a78fb31f56 0x2e545388ec501e2 0x15f47d584730d32) (w 0x3d4a538cec501e2 0x153c5388b958bc2 0x29c676280f10afa 0x153c53886931729)) (q (w 0x29c676280f10afa 0x26ec5ccc0a3130d 0x1a345ca4ba7948a 0x3c42be854f14e2) (w 0x115c5314a719d8a 0x3448c81fa88af 0x29c47d58f510ece 0x153c03b802700de)))) (q (q (q (w 0x3c42118ec508ee 0x11dc078854f1f66 0x1a647d58a711de2 0x3d4c2a74a719d8a) (w 0x217a79ec78b172b 0x3cf242fca451d8e 0x3c45388f3d8bc2 0xa1c6dd4a719d8a)) (q (w 0x183e01a860e9b77 0x3c453886931e79 0x3c676287651d8a 0x1e8a538cd571421) (w 0x3c47628f3d8f0a 0x1b047b8872681e3 0xd840e58db29ea3 0x36ce77e80368397))) (q (q (w 0x295c23c86f51819 0x293c52e897513be 0x3dc401b4c0d94c6 0x3b42fb85ac9dfb) (w 0x328412087549ee7 0x1dfa6d9c0371b66 0x3eb64b589d305da 0x290c474891f1e15)) (q (w 0x28ec12981990cba 0xd84606827f1e5e 0xdc0ff83390682 0x35d475d87211e56) (w 0x374c3b18f73001a 0xcd439b427f9b4e 0x28f45eb86f504c2 0x290c51f896b13a6))))) (q (q (q (q (w 0x280219acf071476 0x5e47d247378b82 0xd8419a4c0d8672 0x9fc0068d75181a) (w 0x3b1434986990d1a 0x3c142328023004a 0x374c3388429084e 0x3c403c83851b4e)) (q (w 0xab406082a684ff 0xce40fc800c8183 0xcd6211836b004e 0x274a213c06f00ee) (w 0x11964d184298726 0x1232606c3611d99 0xdc0ff833906c2 0x34cc26485f3001a))) (q (q (w 0xcd42f084251e2e 0x1dc03c8fa101e2 0x3b142be854f00de 0x1d9c5e4433584fe) (w 0x306413b448d8ed2 0x1a543c2878d1e12 0x274c1c98ef69833 0x13ec60c4ef79346)) (q (w 0x946998611006a 0x123403b8c25084a 0x17442f087631aea 0x1e42a784271e2e) (w 0x3c413f83351b12 0x3b143b3800d1d8a 0x1d9413f854f00de 0x9fe762878b1d8a)))) (q (q (q (w 0x314a19ac205067d 0x2754524842586aa 0x27541c989a4884f 0x30663f28c7a891b) (w 0x268a612ce5d1351 0x7541294c7b8502 0x277c056895683ab 0x25d44fa8a1b135e)) (q (w 0x3bdc5224e5d949e 0x3ebe0fc817c9e13 0x3ed64d3839313ad 0x16a42d584c51ccd) (w 0x3ee66918eee9f6f 0x3cd638d87cf1e69 0x29147ddcf2f0f5d 0x94a7dec91d15ae))) (q (q (w 0x21ac5e54fbf8352 0x1b1a7e0c60901de 0xcea7e1c5af0666 0x13147774fc58b4e) (w 0x35d42d383349f8f 0x307c7e28eee9f93 0x307c71c807901e2 0x12427e2c0f100f2)) (q (w 0xd9423b854f022e 0x13142d383850bc2 0x3bbc03c80f104fe 0x3f1403c80f11f92) (w 0xdbc7e380269f97 0x1e47e48fcb06e2 0x327e3cfc501e2 0x3b411484a71df2)))))) (q (q (q (q (q (w 0x2acc2d485ab02ce 0x3be60788fc51f8e 0x3d0676a89311e81 0x7fc01b8601148a) (w 0x1a4c3438eef0672 0x348c69985d10ce2 0x290c7de8ee29ddf 0x1d94783885f0846)) (q (w 0x9c01b86010be6 0x3ee419c81f903fe 0x39c69985d11dde 0xda777cd230b5e) (w 0x3bbc303800d1c0e 0x381e6918da71a66 0x381c6858e731f6d 0x3b1407880790f52))) (q (q (w 0x1f846d94e079df2 0x39ce3b48ec89b67 0x65c6d986011e81 0x291401284c90716) (w 0x1a4c34a86871e52 0x39c69985d10ce2 0x381c7dc8d230b5e 0x3be4078827f1d8a)) (q (w 0x247c7858a42832f 0x291479787af125e 0x1d942e8819704ff 0x3b147038ef90682) (w 0x268c5cf896a832f 0x3b143b181969b67 0x3cbc76b87ae832f 0x3b4c7258a2c9d93)))) (q (q (q (w 0x3bbe5078a3f148a 0x65e7628f3d032d 0xd478b86991ce5 0x2f8c19987650452) (w 0x16a42d58d0b1f6e 0x3c477c8e07032e 0x2f0477e40f19d8a 0x2cac4d341979a66)) (q (w 0x13ec3aa4bc193ae 0x7d419c4e0789da 0x3be65eb879e9ce7 0xce277ec21b0671) (w 0x7541174f29847e 0x14ac5ac41d583ea 0x3e4e0fa8f929f73 0xdbc3d44fbd86c6))) (q (q (w 0x3cde79b87ae86df 0x2d62798cf311375 0x27d450d8a4f1aa6 0x3f1656b8b211e6e) (w 0x3d323a4c7490c6d 0xbe41f64f4d9a22 0x1bfc5e04fc784ea 0xd9419c4bc18f5e)) (q (w 0x3f2e3b48f089f93 0x27f450783d71475 0x242c2d74fcd93d2 0x3f3e3388ef69217) (w 0x1d9c52285d11e81 0x102c0cb87630ce2 0x3b14343869301e2 0x3f4640e892c9e83))))) (q (q (q (q (w 0x10847e481f5004d 0xd047c980269fa7 0x1d9434f827f083a 0x64e2e8800b0326) (w 0x72c19c821d0321 0x2c004819306c2 0xce411f83ee8327 0x64e7e981929f27)) (q (w 0xc4c1348c1d04fd 0x17443f181930d1e 0x30763b2869e8327 0x1c840ea834104fd) (w 0x9c60e868f04c6 0x3c220eac41f0842 0x1d8c33887690eca 0x1a3c764869a84c7))) (q (q (w 0x64c0ea82630d32 0x39c7a085d10ce2 0x3b143b185f10b5e 0x17cc01b819700f2) (w 0x64e078840b1a66 0x98e1b083091f25 0x28544d4872312a1 0x1d9442f4c1d9406)) (q (w 0x107c0ea80370c02 0x17440cb8ec500f2 0x16bc0738d331e82 0x7560c980f10816) (w 0x247c5458f071dc5 0x3eec498892f1726 0x2a2e3b28a450ce2 0x217a764c6f7147d)))) (q (q (q (w 0x1bdc5d54ee38d1e 0x28c237bca3d17ae 0x17044cd47378e6e 0x1bdc5214fd39342) (w 0x7547838a45147e 0x102c7a085d1032e 0x3b143b1819301e2 0x7561dd89d68327)) (q (w 0x1e4c77182a91de1 0x3d4c7998d1117d2 0x107c1ddc5af1a66 0x1bde709840b0012) (w 0x2a2a302c6010c09 0xc8c7e64a8b8ed2 0x3aec13f845f1e36 0x181454586990d1e))) (q (q (w 0x10443388e130dee 0x15f4799427f8ba2 0x102c004841f0776 0x4343c9863e8647) (w 0xeee3f1892d1fa2 0x3f2a22fc0311215 0x1a3433885af0776 0x24782845f0d32)) (q (w 0xc8e191827f0816 0xc419187670c21 0x3b1403c827f006a 0x3d04078840b032e) (w 0x1e676287630326 0x36220c9c57d0e91 0xa1c564427f8b0a 0x26b450384330bb6))))))) (q (q (q (q (q (q (w 0x27cc5268a19146e 0x1e42d44323938a 0x3c42058ec51e7a 0x24bc48f8e9280f3) (w 0xeee28c8f2a81e3 0x397222fc36b1f49 0x4a401346059aa6 0x1bde6478d508253)) (q (w 0x1d264ed8355131d 0x1e4e01b80ed0b61 0xe2a472c30911c9 0x924104490b8452) (w 0xda545c33b067a 0x1d42cb44a38946 0x1b025f4c54b0aa6 0x38ca647c4a70e1e))) (q (q (w 0x3bcc6204e338aea 0x18ec23d86389883 0xd8c6178fae88f7 0x154c693854a9dc7) (w 0x3c6e24585a89a4f 0x16a4073849d004d 0x2cc43d84f338b56 0x1b0c12787269663)) (q (w 0x35d4102817d094e 0xcfc1298aba9e7b 0x3d0638c87549577 0x3f5638d826d04a5) (w 0x279a5e5cbcb1565 0xe2a7ebc9e10b82 0x12b46d34fd981ce 0x3f5e7eb89f29fb7)))) (q (q (q (w 0x1ec240dc3631035 0x1be42464fdd9e5e 0x30963d987af184a 0xd3c19286b719d9) (w 0xa0c1954325869a 0x7a4645434d8696 0x21fc498832b0f62 0x322e03b85528d6f)) (q (w 0x3f7e4bf82d31335 0x32231c4630b55 0x160c53a4fe18122 0x23cc1928c529fc7) (w 0x17244074325923e 0x17dc2d54fe58b96 0x270454389a89fcf 0x3fae03785529fd3))) (q (q (w 0x3fb64de86ff137d 0x3fbe17682ef1271 0x3fc629085710c69 0x3fce097810d02bd) (w 0x2d0e3f2815d1685 0x2c727fac6710ef5 0x8746ea47d98fb2 0x37562bd854a963b)) (q (w 0x1226dbc35d1b6d 0x12641e87f101ba 0x37636e84a1099d 0x11ea549ca930019) (w 0x3727fbc02702b6 0x1ea206ec6dd00f2 0x1a40064ff986fa 0x147421184ce9ff7))))) (q (q (q (q (w 0x39a27fec6dd0942 0xd947344fff86d6 0xe8c1d28036a003 0x32bc74d800ca007) (w 0x401607685aa9d37 0x7f4803c18d045d 0x9a804c36904e2 0x39c2d84e3b9c76)) (q (w 0x38ec25086c6a017 0x35d62508d74a01b 0x59a807c1150c75 0x215c4e450118dbe) (w 0x55457249b39366 0x2ed44c250138fca 0x1f9457250159372 0xdc3888f4ea02f))) (q (q (w 0x63475e4f4f991e 0x406e1b48f62a033 0x372804c6df2011 0x8541f740dd8a3e) (w 0x407613a83050fca 0x25e64bc8d8112f5 0x2ffe4f48bff1475 0x3463284a90c95)) (q (w 0x772325ccaf1d36 0xfca74dc305031a 0x7da80fc3650746 0x39fa0fbcc650e22) (w 0x154a73fc62902ba 0x2c145f081111d52 0x40863d38dbf0f46 0x2dea811c879057d)))) (q (q (q (w 0x1cf427e502580a6 0x9b43888e208e7b 0x126439e84ce9c43 0x409e14188268e7b) (w 0xcea814c2490675 0x403c582502ba006 0x80c6d6500f8e8a 0x40b67a78037001a)) (q (w 0x40327a7cc651e9d 0x35d2817c19102f2 0x160c6c450318dba 0x40d628d8634a067) (w 0xaa281bcf331c71 0x271281cc113022a 0x3e8e52d89dd1f46 0x173e00f88d50b9d))) (q (q (w 0x3bea46ac1a91d39 0x12742294e9d883e 0x31bc71d503b8932 0xa0c35b4c6f81ce) (w 0x152a35bc3910686 0x337c67b503d8b06 0x40fe0fe8dac99ef 0x33da820cd911d51)) (q (w 0x2a8c3d350438a56 0x41167a985529547 0xdb41be84cd098e 0x2a4a823c7a70f46) (w 0x34f2549c1fd207e 0x1cc6e84ccb9996 0x412e033800ca093 0x41364e888571371)))))) (q (q (q (q (q (w 0x1f02749cbd71d25 0xc2a827c3af0c12 0x3f5c4d9505180e2 0xeb47ea49b393e6) (w 0x3f5e30d90149fab 0x340cbc4a9032d 0x16ac3f48552a02b 0x1e7276ecedd20a7)) (q (w 0x32bc00650559db2 0xc441fa5057876a 0x416e0ad863aa0b3 0x25ac4e98bef1345) (w 0x1f0282fca3b20bb 0xcc01a87190772 0x27f47dc8a0ea0c3 0x17d460050639476))) (q (q (w 0x1cde39b8a54a0cb 0x232a833d06313d1 0x1b2c6b25069850e 0x247c43e8db50656) (w 0x31946474d65868a 0x223636d888c991f 0x1c6c1da8fc10c95 0x4e43f4464b9552)) (q (w 0x9a7e0c5ab0aa6 0x4bc3f4506b8932 0x18ec0978036a0db 0x21d4724506f8b56) (w 0xeb43e0507197de 0x2d6c4c850738e36 0x16a283aca071432 0x9bc1f65077894e)))) (q (q (q (w 0x3b9c83489a8a0f3 0x36561828d94a0d3 0x41ee099813d0199 0x87e54f821f070d) (w 0x16a21c3c4a71211 0x1904646507d89ea 0x2c3e58785a8991b 0x1c9601980310e49)) (q (w 0x217243dc87b1239 0xb944e9485d9a52 0x261a83fc9871a53 0x1f1c66d508185ca) (w 0x421675c89fca107 0x27644d48bef12dd 0x1ac2844ca49210f 0xa1c1a28db5071e))) (q (q (w 0x1c96392904ea117 0x16a2846c51f0429 0x1bfc504508f8932 0x2f1c52250919402) (w 0x27b437f89f4a127 0x26d67a589b4a12b 0x15f40c9906d0a9d 0x1da476f41938b56)) (q (w 0x19c452289bb1dbf 0x3d2e7d58ec50d2a 0x23744988bfd1a5d 0x418c45f8b25123e) (w 0x28b45eb8f211d8e 0x3b1434989e91376 0x274c7638e0ea0db 0x3284ccbd7212f))))) (q (q (q (q (w 0x4f41f8509b82ee 0x5742c580cd17b2 0x2f6409e874aa13b 0x5742c580cd0c7a) (w 0x1a4c34a8019062a 0x22b4455474b8fbe 0xb6c81188c6a13f 0x3592811cb67010a)) (q (w 0x2fbc5fc88710de6 0x408c4a6874b13a6 0x268c1cb8287033e 0x1a544b586710ed2) (w 0x14ac34989e90866 0x1d9c4dd89fd141e 0x35967628f4b20da 0x268c4a683971b75))) (q (q (w 0x10cc11c876904fe 0x26ec4b58a2d141e 0x64c3b1869513d2 0x3b143498d650ece) (w 0xc3c2c281308327 0x64c521413180ea 0x28ec7628763148a 0x237c5c38cca8327)) (q (w 0x24d436b834f164a 0x246c5d58b531262 0x283c4d186f90a56 0x27f45168bd71d8e) (w 0x42641e28769147e 0x283c6228de6869f 0x28fc51e8a2d17ae 0x3b141a789ba96a7)))) (q (q (q (w 0x37bc7624c458326 0x3172622ca43188a 0xfbc1fb8251094e 0x8ac11186c30d8e) (w 0x3fdc10a82a7043a 0x161c3f18309206a 0xd146728cd49997 0x1a7c4b58ccb13a6)) (q (w 0x64c51f89bb1d8a 0x157415a86609997 0x33965928b931d0a 0x3db41cb82871262) (w 0x10cc02287691346 0x1be4665869913d2 0x28fc7628671148a 0x283c29589bb0326))) (q (q (w 0x311476289fd0ec6 0x332e3388ede988b 0x1145d2832517a1 0x27a4769843311d2) (w 0x424c2958ccb0d32 0x27f451e8a0f148a 0x3aec7d589bb147e 0x64c7628671188a)) (q (w 0xfc2192cf211486 0x67c8114ba5a072 0x31162be854a97a3 0x3b1434f85810a95) (w 0x1e346b74ccb8326 0x1e421186f10456 0x64c34f8ec51996 0x3cbc37a8a569997)))))))) (q (q (q (q (q (q (q (w 0x332e66583249acb 0x152a6ddcfa91375 0x1a6478b8ec50f16 0xc9666583251d8a) (w 0x2552665c6f91489 0x332c51f4e85a0ea 0x296c37c8a629997 0x64c1928ba69da7)) (q (w 0x24c40228ce49dbf 0xe5c21989a31eda 0x29145078ccb0a56 0x26ec4fe89e91346) (w 0x382c3388a3f19cb 0xc940c98ec50ece 0x31447628edf0d32 0x34ca76fcec50ec6))) (q (q (w 0x3d2e6228edd0bc2 0x2dd47258ad31261 0x283c7638ccb145a 0x3d2c51f89e9148a) (w 0x3b7c0c98ec50ce2 0x3b720c9cec50ec6 0x11cc45b85ab025e 0x1d8c77848b79baa)) (q (w 0x64c34c8edf116e 0x3b143b383251d8a 0xc964118b068327 0xb9e16782e71279) (w 0x3a020c9c1931475 0xb545cd48238fa6 0x3b1c4d18287033e 0x22de4e9896b148a)))) (q (q (q (w 0x1f5c58a4ad39376 0x1e9c81a837c9737 0x2b4a6eac7d50b0e 0x31445cd8dd50ece) (w 0x3b140c988230d3e 0x31464118a3e95a7 0x283a6eac7d51801 0x291476389fd1a0e)) (q (w 0x31441bf87d513d2 0xdf426385a898a3 0x392e3ea87a70f46 0x3bba569cad31475) (w 0x28ec628c82318a2 0x392c56986991e42 0x2b4e0c98ec50ce2 0x403c3d14e4b9de2))) (q (q (w 0x1a7c3e98e4b015e 0x28fa057c1931d8a 0x2be76280af0d26 0x3b140578695147d) (w 0x392e0518a44815f 0x2bc569872b174d 0x14ac65e8b289dbb 0x3bbc5168a0f1c9e)) (q (w 0x28ec4f48a4513fa 0x2bc39581930ce2 0x2be7628edd0d32 0x28b44a683911a7d) (w 0x26ec4c38a4513fa 0x1d9c0574d3f93a6 0x2af42d440af9d8a 0x149276ec7a706f2))))) (q (q (q (q (w 0x16b431d84a708f6 0xe043768111022a 0x403c1168edd17ea 0x2bc3ea87a70f46) (w 0x1d8c762819315a6 0x2a3c7d940af9d8a 0x16ac2a5810f00f2 0x2bc5f287910a9e)) (q (w 0x2912057cec50326 0x11ee56b819396ea 0x120a3c8c67d12d5 0x425c5224ad388a6) (w 0x383a76ec9bb1486 0xa1c5df4edf8bb6 0x277479c8df49ddf 0x2ae41544df594c6))) (q (q (w 0x4e41f84ab98ebe 0x3c8615480bd0fd2 0x3c841a086b10f3d 0xc244d18287072e) (w 0x1ea358c0d10ed2 0x1ca203dc04d021e 0x12643a78759048a 0x1284263851d1e73)) (q (w 0x164403d82a9042a 0x131c2618f388b23 0x164479082150942 0x1d9c3ca85ab0b52) (w 0x16463f080af0612 0x26ec1cb887b1769 0x290c4d18a45130e 0x1da42d58f4901a2)))) (q (q (q (w 0x1bcc5ba45918b22 0x27f42e08edc90f7 0x337c49745918b22 0x3b762958d8119bf) (w 0x28b43b385911485 0x3c860e381048b23 0x41279cc2e300be 0xd3c5224f4b9096)) (q (w 0x290c2c889bb1f53 0x3b4482145918ece 0x28ea7d5ca631432 0x421442545918b22) (w 0x16463b185909fef 0xcb2807c67513d1 0x2502016c4e3005a 0xef2811c2cd05a2))) (q (q (w 0x14ac04282870866 0x25344f4838f05ae 0x28ec4e98b4f1346 0x162c2c3861513fa) (w 0x164405787df0f2a 0x18bc1fa43bd8ed2 0x6f4127824d0eae 0x9d40f281e702ee)) (q (w 0xe5c2198bd08c5f 0x27a4522896b0a56 0x27f45a789a3129a 0x5c31787630c2a) (w 0x1f7c3ca858b0b0e 0x2d3e51d80af0b22 0x6541fb822b189d 0x7940f381771cbe)))))) (q (q (q (q (q (w 0x1da45a74bd184ea 0x18d21dec9bb077a 0x2ac25a7c7df0a42 0x27a44a684331106) (w 0x27a2441c5870b16 0x22b42ae8433169e 0x25340428ab110ee 0xb2c507852b1106)) (q (w 0x21cc0828dee989f 0xc5c4c3896b17de 0xe3c1438c4f061e 0x27f416589d31346) (w 0x26ec51d8591077a 0x291465e8f38989f 0xc0c4c382830ec6 0x3b6415889fd13a6))) (q (q (w 0x26ec1de8c4f05ee 0xd2c22c4c4f8ece 0x261c4a689e9010a 0x382c4dd89a3141e) (w 0x383418483150ece 0xb2c4fe8c4f05fa 0xbf62c887df077a 0xef621684ff08fd)) (q (w 0x11fc20684f108a5 0xbdc5d34c4f870a 0xb5c4374ba78602 0xa0c79c486f850e) (w 0x18cc2445043868a 0x13c2c38013185a 0x41b62d485ab070a 0x261c55888731d0d)))) (q (q (q (w 0x3cc418b830d129a 0x26ec4d18dbb050e 0x2e9a6ddc2cb13a6 0x2bc3ca8dbb0ec6) (w 0xbf451f8a3b0b22 0x7ac0d18e26974f 0x302c425832b0082 0x33546ddc873050e)) (q (w 0x1ff440b884310c2 0x1b5436b85cb10fa 0x387c5e28931125e 0x29146658cbd0f62) (w 0x16442cc8ba70f96 0x274c1a282fd147e 0x1f2e2958a3b1376 0xa1c79882d71105))) (q (q (w 0x162c4a689d31376 0x283c29587cb19aa 0x1f2e2c889fd1476 0x220e3f1858b19fd) (w 0x291418483131731 0x1f8c2c387630f2a 0xa1c3b18ce4974f 0x28fc33a89bb1346)) (q (w 0x26ec5d3876913d2 0x164405787cb1476 0x2d3a17ec76705fa 0xbf452145918b0e) (w 0x255c2e08ede85fb 0x1f2e4a58941128e 0x2e9e7b882070d8d 0x16406d825b1985))))) (q (q (q (q (w 0x24ea12dcc37079e 0x410a5e2d02305ae 0xc5c3ca4c378722 0x212c0918d389987) (w 0x24f4166810510e6 0x162c187879499cb 0x95436584d899ff 0x24c41e78db50f62)) (q (w 0xe441a2888b1246 0x222e2c58cc289b3 0x31ca70fc5db19f1 0x26d44a28b35172e) (w 0x28244fd897f1336 0x387e70f89be936b 0x1352714c58d1c51 0x203a26ac05f05a2))) (q (q (w 0x231c0248ad9082e 0xd743218645117e 0xc942f78b6706b6 0x19d45e1843308b2) (w 0x21416886f90a56 0x116625e85ce8093 0x173e5da8b1316b5 0x2db25adc6590581)) (q (w 0x19dc4b04b6d8a6e 0x19d44b749ef93de 0x27da4b7c9ef0cfa 0x2bfc63949ef9852) (w 0x1f4c60047358e6a 0x1f4c6df4c2985fa 0x300660082fc9d0f 0x382c6048ff71261)))) (q (q (q (w 0x121a76fcf2f1d76 0x403c6284f3189e2 0x1bb626386ec98a3 0x26e44db8ee51c3d) (w 0x1cbc4374e1f937a 0x277c6a989af050e 0x1cbe50d89c712ae 0x272c4a2886f1335)) (q (w 0xb5c2174ff793ee 0x2734506899d128e 0x410e7c589a4a01f 0x26fc2ed8c271bcd) (w 0x3b944e0893f132a 0x283a6f3c9b9136e 0x274c4d1894d10de 0x379c604893110e6))) (q (q (w 0x1f5c614872f1e5e 0x30043ea87631d76 0x379e3b3876905fa 0x28544a883d919e9) (w 0x355c4e843d99dce 0x96a67ac86f010a 0x4042f4832d0c32 0x177445a88871102)) (q (w 0x37ec81387610bb2 0x264c32082cd0686 0x354c52e8d51135e 0x271c52b89df1472) (w 0x382c50d8a09149e 0x1f5c3ea8edf0203 0x16643b18c0105fa 0x382c0808e1f1852))))))) (q (q (q (q (q (q (w 0x1f5c61487630b32 0x40617e8c010faa 0x190412dd069125d 0x17664e08a511fd2) (w 0x16342d48e05189d 0x3cbc2ec8c510bd3 0x1f546f38101148a 0xbf461487631802)) (q (w 0x3aec4654101815e 0x30242958287125e 0x26f44ff8a11134a 0x30a45228f2f0202) (w 0x1d8c17e8c010fae 0x268a080c7670ed2 0x1766439894d10de 0x17644a08cf5132d))) (q (q (w 0x30244988b2510e6 0x21cc7fb8a0f0df2 0x176637c8c091262 0x24c42958b251f15) (w 0x27fc5088ecf134a 0x186637b85d91dea 0x1be42ed8c271ca1 0x3b944d8893f132a)) (q (w 0x18644de89b9136e 0x393c6148a3f0ed2 0xbf40808def0ec6 0x40661480af0bd2) (w 0x27f47638d0713d1 0x28fc51d85e9941e 0x1d9c6148def0202 0x227a080c2fd1baa)))) (q (q (q (w 0x176c61042fd8076 0x22060a3861c8c33 0xc446f945dd8bba 0x17044238bb4913f) (w 0x102c68e48478506 0x26c60978d668817 0x29a2528c0351c8d 0x1f3c8394a698522)) (q (w 0x2f161e28bc4976b 0x3d5a37bc3210ded 0x19346b24c018506 0x30a61378e9a9813) (w 0x7da627c71f20ad 0xa0c6f041f78042 0x98e1d1826299eb 0x72316c62d1c41))) (q (q (w 0x81454e401d8522 0x341e3f08e0c953b 0x3e4a68ec6bd1c29 0x1d2c4414d658746) (w 0x359e3158e7e8e97 0x3c62593c437164d 0x160c68f4dd58f56 0x31be63780269a3f)) (q (w 0x30225e8c7e517a1 0x14b42d14c098e56 0x71633b81c48b47 0x3bd226ac28109a9) (w 0x4c68f4de18f56 0x35ae4018d6a9a3f 0x3ce2402c6451009 0xe5c6dd4de786aa))))) (q (q (q (q (w 0x37ce37c8cf69b77 0x612706c15107e9 0x16414e82a105c2 0x203c40987f1109e) (w 0x16242908c74909f 0x38560808a4098eb 0x387e29a84351719 0x28b2710c6950ea1)) (q (w 0x391e4fe8eb9108e 0x14ac4238aab1719 0x383c4e64aab8506 0x39fe3cb8fa71436) (w 0x26ea74dc4cb0a4d 0x37d451b4e479c8e 0x2024295900e9beb 0xd0449889371096))) (q (q (w 0x1da439787a71242 0x1cbe1418df50fa6 0x277450c8edd14c5 0xf3c16689a29beb) (w 0x1ca45f8875704aa 0x2c1408885af09e6 0x221c3d187a70686 0x1bdc7438fc513a6)) (q (w 0x37d43e987691872 0x183c11c86950e5e 0x391c2e882910ec6 0x1cbe4dd8e1513fa) (w 0x30b266fccdf1e75 0x32cc308813f026a 0x391e2c680130d32 0x14ac66fccdf1489)))) (q (q (q (w 0x27f42e88763141e 0x1cbe4dd8e150e5e 0x26d64fb87691369 0x3ae64ab8b87135d) (w 0x246a423c52b108d 0x211c5214ecf965e 0x1a545bc4edd945a 0x8e448e84ff04ea)) (q (w 0x28647d38f891022 0x26d476e8a1b141a 0x2d2c3f085d10ec6 0x50470648118522) (w 0x9d434a8c770c22 0xc543f087630472 0xc542c68adc936b 0x2aac1eb89f296f3))) (q (q (w 0x26d440843d78506 0x3eaa408c9bb0522 0x37cc51c49b59da6 0x14ac4da88471466) (w 0x302467b8eb8908f 0x232c45f876907b2 0xa0c29588471c9e 0x8e472383d687b3)) (q (w 0x27d21ebc5d10522 0x174411c8fbb1c8e 0x232c49888bf1f72 0xf641eb8e4f1096) (w 0x20442e882910506 0x26ec4fe852b0ec6 0x28ec70a872f141e 0x1d5c5f8875087af)))))) (q (q (q (q (q (w 0x1cbe7278eba87b3 0x2912408c2911a7d 0x3aea423ca432132 0x26d63b188471d0e) (w 0x391c52285e9147d 0xa444da82391022 0x25322f4c9bb0ec6 0x173e5218bd70b9e)) (q (w 0x31dc30881411895 0x20463f0831304ea 0x419c1a58c470f3d 0x17444daca4317ae) (w 0x204411c4aab9696 0x2aae1488aab0d26 0x17442e78e471369 0x1d8c148823913fa))) (q (q (w 0x1be45d48f888b9f 0x173c50d8a151432 0x1d8c2f48aab0ba2 0x28ec2f4872f1376) (w 0xb21ebce1507ae 0x1304497891f10fa 0x383c1c88e111b02 0x272c5048a070686)) (q (w 0x9ac710402d8506 0x274c07b894c8b9f 0x27246c089f48bd3 0x1a4c2908b3a936b) (w 0x1b2c4da8cdf0fbe 0x24bc7dc9055006e 0x209c46588ad123a 0xa0c1488df51156)))) (q (q (q (w 0x3dc4ab4aab8a56 0x5a43fb4b3b93be 0x138c19582a11026 0x21f4298852f0a7e) (w 0x24bc433884b123e 0x17242e58d811262 0x286470783910686 0xb45558a1b139a)) (q (w 0x14be14186150b32 0x14c61898bd1119d 0xea46864aab8d2a 0x24401b807d04da) (w 0x645ec80cf019a 0xc542c58b790d2a 0x2463f1888302ba 0x233c067c0151b0d))) (q (q (w 0x419a1d4c5870a42 0xea429588ab115a 0x2ea434989e89753 0x14ac45588ad1f72) (w 0x27f41418091141e 0x3bfa5d4c2910a5e 0xa440518d5315e6 0x27d2579c34b0506)) (q (w 0x2e342198ecb1be6 0x7925e8c2830a56 0xdc13483f51616 0x1e543148587002e) (w 0x1f8c4418af30626 0x2fc65e88a0e8c53 0x392a579caf30d32 0x18a45798bf11872))))) (q (q (q (q (w 0x14bc4fe87e31752 0x17dc2f985f50ba2 0x24434983a88c53 0x1ee43b48f3e95e7) (w 0x3ee44f98af31da6 0x22ac46588ad125e 0x18a450c8a630a56 0x1744148852f13fa)) (q (w 0xf5c2fa85f30bee 0x139a297c2831c2a 0x3ee44da44e78b0e 0x22ac46588ad125e) (w 0x42543da46298a56 0x24bc7dc89c913ea 0x14ac45588cb115a 0x1b6c4fe84e7141e))) (q (q (w 0x8b41c081150506 0x1f543d382910f46 0x38a43b48ff6936b 0x278433a8b069753) (w 0x20246cf89631752 0x24c449b88731726 0x280c1c886f90f72 0x2ea64e589f71412)) (q (w 0x30745f8c6f90f71 0x38a43b48b3b0dee 0x2fbc4d74b3b8506 0x30764ef89750ed2) (w 0xc663ca87690631 0x1da437b8bf1210d 0x21e44978b3b183a 0x209c3b088cb10c6)))) (q (q (q (w 0x251a431cba90506 0x24c4714886701ee 0x273437c87b50146 0x218c6a9852b1dce) (w 0x1ed2431cba90506 0x251c37c80f715da 0xa0c50d89cd142a 0x18fc2c58bd115db)) (q (w 0x26d45d488630a4a 0x2fd41c08115022e 0x1e9c11683410522 0x3f42431c7d50f46) (w 0x359c2d784530012 0x1ef41f087950d32 0xf862f985870c7e 0x22ac4568fb913d1))) (q (q (w 0x27f41f08a0f0a56 0xde437684cd0996 0x8b44318e4f1696 0x14bc3ea87a30f4e) (w 0x17d42f985d10506 0xf864dd8e1507ae 0x28ea297c6951985 0x48c45d43e187c2)) (q (w 0x136418188730247 0x1d7452189d3186e 0x1a4c3ca8a450596 0x213a181c5870fbe) (w 0xd2c6db84e30b92 0x290c65e89d3121a 0x1914321875d0522 0x24bc433891f10fa))))))))) (q (q (q (q (q (q (q (q (w 0xc0c5228f3b1262 0x174430a85f5005a 0x2b3c7dc43038b32 0x283c4f487b309b3) (w 0x27ca376ca45197a 0xc0c37647bd9f72 0x174430a85f5005a 0x21840f543038b32)) (q (w 0x21f4271834d102e 0x17242e5892f123e 0x3e6c7078e110f66 0x293c4ea8a4d0462) (w 0x16640168303006e 0x17cc2fb86150ba2 0x17a2016c75d0bea 0x24c405188671872))) (q (q (w 0x139c66589d30f6a 0x3aea181ca450faa 0x2f0c4f446ed9b7e 0x2bb43ad884f947e) (w 0xc0c292863f0b16 0x1f543ae8a4513fa 0x162c61c8e948607 0x24c443380f7129e)) (q (w 0x293c4ea8f3b0146 0x454376830313fe 0xd041168bf50702 0xb43ea87a70f46) (w 0x17d42f985d10522 0x1a643ca402d8eba 0x2bcc05180f78626 0xc0e3f182910b0e)))) (q (q (q (w 0x219408e8aab12d5 0x25341a58fb9117e 0xa445218a0f13d2 0x2461488091002e) (w 0x14963ad884f141d 0x27f452283030122 0xb451d872f0eba 0x17d42f985f70ba2)) (q (w 0x38541eb83e11376 0x2e1a048ca41005b 0x383a181c287213e 0xf5e4cb89af1fa6) (w 0x1f2c73f852b0606 0x26b4777895487c3 0xf8450c8a6313ba 0x18a414383d687c3))) (q (q (w 0x14ac59443d79cfe 0x286451b8a6313e6 0x212a1ebc6f707ae 0x14ac49887691c16) (w 0x208c4c9898112f2 0x4042e88763108e 0x1f2e41480628c53 0x170c30e87f10296)) (q (w 0x2dec02a828f051a 0x2c9442588df17ee 0x215c49189271172 0x2ae202ac5c10a56) (w 0x2b6448f88cb1646 0x290a423c8bf051f 0xf5c7238457069e 0x1d8c08085d107c2))))) (q (q (q (q (w 0x33444bc434f8c52 0x14ac2e889931c16 0x297412d8c2487af 0x391c2ec8a4484b7) (w 0x174412d8c5107c3 0x18a43b183d7069e 0x96e048810113fa 0x283c12d8763116d)) (q (w 0x96e51d89bb0ed2 0x274c51685c11c1d 0x208c4fe8a43148a 0x4042e88763130e) (w 0x177401c8730869f 0x237c5bd8d3d0ab2 0x248c49388b9164a 0x1d6c1a285c10f3e))) (q (q (w 0x8c401b43d78c8a 0x290c4e98a2d07ae 0x12e467143d793fa 0x3ee469e861b0072) (w 0x2c9446f8bf716f6 0x1e7c49189271172 0x191432183450b82 0x17441eb8a0e8073)) (q (w 0xf5e08086090c0e 0xf5c3e1837f1d75 0xf8445b43d7930e 0x28b459489e90ed2) (w 0x283c51f8a45197a 0x404048834f07ae 0x28ec4dd825b0eb6 0x18740508c9484b7)))) (q (q (q (w 0x237c5bd8d3d1d72 0x249c45c8b2515ae 0x17043cf8923123a 0xc0c4a540a18a56) (w 0x28629580a11342 0x3143cf805316ad 0x2de451680190b82 0x4042e8852b0142)) (q (w 0x2de44aa434f84ea 0x298c4d683230606 0x1744295834f0647 0x3b3c3cf434f8202) (w 0x286c50c8fa7133a 0xfc41fa8341069e 0x50409f81350ed2 0x2e6c18481010ba2))) (q (q (w 0x4d64fe87e10ec6 0x13341a08ba5004d 0x2912050cd170142 0x28b42e085af0d62) (w 0x31dc3a782730142 0xc242e888110f2a 0x13ec27684f70fc2 0x183c1e1861109e6)) (q (w 0x27f409a81010ec6 0x10cc72689f48143 0x2e344258adf123a 0x268c14388ab104e) (w 0x17440508693145a 0x27f429587630202 0x27f42e8852b0646 0x283c5cd81010ec6)))))) (q (q (q (q (q (w 0x290a050c9bb0ed2 0x2e6c3b180a11f52 0x3da2050c9871376 0x4d64de89a519d6) (w 0x2532050c0a11475 0x2c945bc8323970e 0x2c44594893113d2 0x268c5228a2d072e)) (q (w 0x1d6c08085d1141e 0x24412d80a10ec6 0x3ea21a7c9bb0ed2 0x290c1a789bb0ec6) (w 0x96c04880a10e5e 0x24bc3b48f688143 0x29040508a3a84b7 0x21bc41a80a88143))) (q (q (w 0x6f2054c14b05ae 0x9060f381e30482 0x268c1a7c28719a5 0x17d42e88769148a) (w 0xf5e4fe852b0202 0x20f442c8dbb19a9 0x247c43e84e3101e 0x17242e58931125e)) (q (w 0x383c70883911b02 0x274c5218a45068a 0x166429583d70eba 0x4042fa89fd0ba2) (w 0x3dd442543d7941e 0x14ac37b87b91262 0x29147978769141e 0x208c3ea837f1d76)))) (q (q (q (w 0x17d42e889fd07ae 0xf5e51d89870202 0x14843ca8d691b0d 0x389a1f0c7df0b0e) (w 0x12e63ad85610cb2 0x26ea276c69307c1 0x162c5ec43d787ae 0x3ee4567891a8b97)) (q (w 0x174452289e91346 0x4042f984ed0bea 0x85406e8c4c89db 0x9b4388862d07ee) (w 0x27f42768a0e8bb3 0x3aec09a44ed8ed2 0xdc527852b0bb2 0x174427689ff1422))) (q (q (w 0x1da42fa83090fc6 0x4d608085f70be6 0x12e433080891ef1 0x21cc5928b93033e) (w 0x1914498896b1996 0x1e54338834f1236 0x14ac3f1858701ee 0x12e4292834e8973)) (q (w 0x283c4d189fd0a56 0x28ec1188309148a 0x17d42e88135006e 0x4042fb85f30ed2) (w 0x129c8058c8e8203 0xe4c1668f4a826b 0x1bcc657434f8502 0x1ecc3d7838d0973))))) (q (q (q (q (w 0x1a4c2c683bc89db 0x419c2ac861b0822 0x22e459288df17ee 0x2d544a68923124e) (w 0x28b47638bd71c02 0x1d8c522852b13a6 0x261c5218a0f13fa 0x183e3e98d628bb3)) (q (w 0x17663bc80a10bb2 0x80c62784a90d91 0x12a43c946298e3e 0xc43048e390d63) (w 0x21aa397c0ed066a 0xdc314c62901de 0x23fa397c3b70e5e 0x1bd428588990cea))) (q (q (w 0xe4c1668a808a17 0x10d466a86f58502 0x21cc5928559086e 0x20d6507852b1476) (w 0x20d44988e5119a9 0x28ec4e98ec71996 0x17643b189fd148a 0x48c1a745d9930e)) (q (w 0xcfa091c281059a 0x1da47ae483581ce 0x2e0a427c9551bd6 0x302433b81c511ce) (w 0x295c4d7897508f2 0x11e64ef8a6314ba 0x2a2a431c28f125d 0x21ae1b5802701ce)))) (q (q (q (w 0x22de29585c11015 0x6346e986e118dd 0x8ac78f8c628dc3 0xa9a370c6e10322) (w 0xdfc37088e78f12 0x12a45d746e186da 0x243664c861091ff 0x1bc42668daf1a66)) (q (w 0x1bc247fc4a911fe 0x12841b54979957e 0x2ecc3088f5118da 0x34077897902ce) (w 0x1de4050818d11fe 0x8a478f8338936b 0x26d40c88b1d0456 0x3d424dac7790142))) (q (q (w 0x3bc4bc85b11766 0xda425088ff001a 0x38f41e048ff86d6 0x1ec19e833b0406) (w 0x23fc15382ad061e 0x17643b486e1136a 0x40ba370c7790142 0x39c5478fa51e3e)) (q (w 0xdb453d8ec1067a 0x247247fc205000e 0xd04521879d08f6 0x16b40768afb183e) (w 0x131c56286f31232 0x1da48178e3b0d96 0x28b410281890316 0x2842ec86e111fe))))))) (q (q (q (q (q (q (w 0x1e84521447b8ef2 0xd041558053145a 0x27f4365827d061a 0x93412786ea8f43) (w 0x5f43d087690376 0x81447f847b1e7a 0x1de405085d90dc2 0x6441148dac88f7)) (q (w 0x325c2d846e1963a 0xdac15184a100a2 0x1a6413d47a181de 0x1d8c23d427b861a) (w 0x323c0118ffe88f7 0x28469980370782 0x12a42ec847b0ef2 0x1c441018eb291ff))) (q (q (w 0x1da447f800c936b 0x2842ec847b136a 0x23c02848ff8ef2 0x325c5594a8180ce) (w 0x59a028c0ef00a2 0x2a0402882a518da 0x12847e1405181de 0x14413e8d710dba)) (q (w 0xc3480488ff1796 0x176423d89b50ed2 0x22f2028c7790142 0x12846d348bd8a56) (w 0x1e8455b4aab9ae2 0x2f2c3708a811556 0x26d402888ff01de 0x11ec3bc80a10ed2)))) (q (q (q (w 0x40c41b540518bb2 0x1c3c01b80ed067a 0x1b8610289b51d66 0x11ec370876300a1) (w 0x1463bc80a10bb2 0x3b42d4890d0019 0x2a2c6e984cd098e 0xdb413e818d10d6)) (q (w 0x117a23dc7790142 0xcf40128021163a 0x3cbc3db47a19516 0x25ac33b8ef691ff) (w 0x243651d8a3f148a 0x3e940c8822b1ba5 0x14423d87a101ce 0x1de405085d906da))) (q (q (w 0x87447387a488f7 0x3bc6d68a8b0862 0x17641b6805108f6 0x241a218c7790142) (w 0x2c94147884f1872 0x14ac3f68931125e 0x176c612447b861a 0x3d2423d8a450f43)) (q (w 0x27f45168ebb0ed2 0x1e8423c8a4e88f7 0x17043cd891d15ae 0x27f423d87691486) (w 0x17642188f07145a 0x1da4486443180a2 0x2842ec836d1d82 0x10c621880510ef2))))) (q (q (q (q (w 0x24bc48f8dc51485 0x3c1c79785db0f5e 0x11e651689fd148a 0x32218c0510862) (w 0x1d8c218447b9e66 0x17044318b748863 0x28b45228a432126 0xbdc3d0c52b1d76)) (q (w 0x1764218882300a2 0x3b1c45b894c85ef 0x274c52289a31486 0xbdc51687a1061e) (w 0x1764218882300a2 0x14650789fd0ec6 0x2dea17bcdc31841 0xa046734431954a))) (q (q (w 0x170437c8b75130e 0x28ec4d18a3f0bb6 0x27f45218769148a 0x1d8c0288e4f145a) (w 0x1e863eb83668bb3 0x11e402887790142 0x290a23cc7630bb2 0x176602884791736)) (q (w 0x2b5c5228ccb16e9 0x17642e08b7b116a 0x2841b082a900a6 0x27f451683090ef2) (w 0x1d8c51d805108f2 0xd8c076902c88f3 0x4d40b385ab0dbe 0x4d634a88111b5e)))) (q (q (q (w 0x3f3446388791009 0x1c1c40f8b7920ce 0x21145ba8bfb129a 0x176c1678b2719ce) (w 0x268c522896b0502 0xd8e2e0852b130e 0x1a54673887b0e71 0xd8c14085db04ea)) (q (w 0x17043f089a3148a 0x27f45168a43130e 0x14423c8b4b0ed2 0x2a4a1b1c7631476) (w 0x1b8409a81910dbe 0x2c7209ac3611912 0x424c0c945d9909a 0x17045bd88b515ae))) (q (q (w 0x11e45a581351486 0x2841b082a900a6 0xd8c02883090ef2 0x4d65bc89e680a3) (w 0x1d8c4fe80511459 0x2a8c3d14051941e 0xd8e266842a8327 0x3092215c22d0715)) (q (w 0x1d9c0284479975a 0x23fc6108fb480a3 0x3082370c8ff091a 0x2d92383c621161a) (w 0xb544ac4739859a 0x2b345bb4805859a 0x2dda408ca3b147a 0x19d440848459a9e)))))) (q (q (q (q (q (w 0x28fc4d189e90726 0x20467978a3b13a6 0x27aa422c3931089 0x25bc524896d0d06) (w 0x301c7ad87b68d07 0x41744dd47b79ed6 0x213e84489c0909b 0x121c24284c90a4d)) (q (w 0x218e1408de68a4f 0x21ee5e0848d0f65 0x9da45bc1950481 0x9163ac874f048a) (w 0xcf2400c3411001 0x23fe07388e7a052 0x27744b98bef1359 0x6bc0f24907938a))) (q (q (w 0x7924b7c26b12b3 0x42444ff4a81837a 0x2a4e12786c89517 0x57a551c05f0541) (w 0x18ec31a8f730b16 0xdc455084cb157a 0x1f543d387a306ce 0xc401986b09557)) (q (w 0x2acc19a800c8d63 0x3f9a19ac6b101da 0x3cbc59946b181da 0x2b7e1408986959b) (w 0x2112576c9311096 0x262a422c4330cea 0x3c4c3d84af3950a 0x2c8e6d7800c961b)))) (q (q (q (w 0x277452a88451359 0x29345318a5b13e6 0x2bcc0ea48459432 0x31041148f3c94ab) (w 0x59c5918037153a 0x2a7655985a91f1e 0x16a424586b31479 0x10a47ee892f11e6)) (q (w 0x3c1c75d8a451e5e 0x40143b489a3153a 0x377a579c0511556 0x3b454e4b338502) (w 0x226a54ec0510b56 0x24ec4c088ef0866 0x32244dc98b12fa 0x23be18a815d0b16))) (q (q (w 0x1224c5ccd70b55 0x226c4f48a3f0502 0x28ec507894d0a56 0x5742c586388093) (w 0xd84796489b8fc6 0x226c03d80491677 0xc843b485ab1346 0x290c54e8a4515e6)) (q (w 0x16640288aab13fa 0x2e4c48f8a548093 0x29567dd8931125e 0x286450387bd1499) (w 0x24bc592891f0f3a 0x1a6a3decc251262 0x293c4fa8a5d0cea 0x291c7dc89ec8d37))))) (q (q (q (q (w 0x1f540c949ed9402 0x212c2928a3a9403 0x24c429589870502 0x268c4fe8c25141e) (w 0x2bec61f87bc8a4b 0x128480686c90d96 0x8ac6b64a9d804a 0x2a741b58e3b1ae2)) (q (w 0x2c945c3894d061e 0x283c29289310a56 0x268c1018a45184a 0x1744500803713fa) (w 0x14402485f70be6 0x76c06545258ed2 0x243418b8fbf0f2a 0xccc390800d006e))) (q (q (w 0x162c66785af0662 0x369c48b807d1792 0xdc41b68aa1098e 0x17dc3ea87a70f46) (w 0x1da402885f308a2 0xcce02485d10a4a 0xfe424a84db1021 0x340c4890c892b)) (q (w 0x7c443088a7092a 0x1acc35a83571f4a 0x27b40ea80e701de 0x2e4c47988e70512) (w 0xd042e488cb164a 0x2eac2958931125e 0x8c43708a550f7a 0x3c1c4d18845141e)))) (q (q (q (w 0x3cbc199803713fa 0x1da4292869b1d76 0x17dc2e883210b32 0x7c602880490be6) (w 0xcce3f183152139 0x125618a815d0b95 0x2f6434f81db07e9 0x220c18a815d0b16)) (q (w 0x307c79145258fc6 0xd045e4820311ae 0x261c57a87230822 0x25345c388bf15b2) (w 0x98c507852b0a4a 0xdc4fe89a30746 0x1da43f184510ba2 0x1242f985f703e2))) (q (q (w 0x99480f404980a2 0x261c08089ba83e3 0x124016c02d07ae 0x11ea024c0510ef2) (w 0x40655981ff03ea 0x7d631d8ff30b55 0x26bc4c9872312ad 0x1d5a132ca091436)) (q (w 0x53c24843d78486 0x50e55980990286 0x281c4c884d512a9 0x218c4a3414f9432) (w 0x14223dc9cd1302 0x10ac19c45258d62 0xdc28c81f48b93 0x1f7c34a888b0a4a)))))))) (q (q (q (q (q (q (w 0x242a292c0510092 0xcfc19c81e101ce 0xc401a824b1b62 0x9c2158e728b97) (w 0x31342d5869b81ce 0x9ac34a85cb0b9e 0x1a5444580171cee 0x12429280510fbe)) (q (w 0x8ac0b386ee8d67 0x3ac42e78c4d03c2 0x1da473b86b315f6 0x1f7c34a888b002e) (w 0x1494135803100a2 0x63481b46b38092 0xc340f281e70352 0x5c292826b0d66))) (q (q (w 0x1243ef86951116 0x80c1e5452580a2 0x313434d8491067e 0x9ac34a85cb0b9e) (w 0x24ea248ce770fbe 0x14ac5df894f19ca 0x53c23d8adf13a6 0x27bc202447b9346)) (q (w 0x272c4cd8a0712fe 0xcf41a0826508f6 0x1b2c115802701ce 0x9242e78c4d03c2) (w 0x12441c68afb1d62 0x17dc01b826b002e 0x222c29285d10be6 0x39dc3ef87690d2a)))) (q (q (q (w 0x1d5a132c04900a2 0x1e540f28625049e 0xdc1358265061a 0x5c29285f30bee) (w 0x1443ef86951116 0xcd439442658092 0x89419c447b8066 0xf0213bc2770436)) (q (w 0x113c1dd4491a00a 0x2b0400580370777 0x162c31a452598c2 0x404477b41f583ea) (w 0x261c295834e8b97 0xf021a7ca0f13a6 0x8ac22f45cf8d62 0x7d63ef81f488bf))) (q (q (w 0x7d428c86b1006d 0x1a6e02880491c26 0x1ace65788d70019 0x94c2158c2f0371) (w 0x39c01382670ea2 0x39dc3ef81010b56 0x1440fa851f0ed2 0x27f475d834e84a7)) (q (w 0x90c3a889a32022 0x1da45218a4504a6 0x1240288e770fbe 0x3f2a129c69b04ca) (w 0x2acc0fa8f050d66 0x1144132804900a2 0x94c338869b006a 0x29142e58d7a83eb))))) (q (q (q (q (w 0x1b0c77b45cb8762 0x92452285cb0e8a 0x94c33881f50762 0x99402480510fbe) (w 0x20d463241f58d36 0x17261e585c884a7 0x1d5c3a7823f04a6 0x80c12986c28b97)) (q (w 0x1ad676b887a8d67 0x19c43598769148a 0x39dc3ef85cb0dc3 0x174434d804900a2) (w 0x45c47345cb83ea 0x245c0638c3500fa 0x1d140048fda8e8b 0xd418c87691bfe))) (q (q (w 0x18ac28f86250dc2 0x12402887df0b96 0x174434d82650032 0x2cbc3ce45cb83ea) (w 0x36b41a086e18f66 0x189436583190e8a 0x1f7c3ab87510c56 0x39dc52185d10032)) (q (w 0x1b2c788462580a2 0x1d143618ed48e8b 0x1ecc498892f123e 0x290c52286250ce2) (w 0xe341d882430492 0x39dc0fa85d10b96 0x1a6c132804900a2 0x27f41a789a283eb)))) (q (q (q (w 0x3aec3b48a43148a 0x14473b81f50e22 0x28ea0fac69b0092 0x27a477b834f8f22) (w 0x1d3c11f82530763 0x181402887df0eae 0x3bc58e8fa484a7 0x172e19d833901ce)) (q (w 0x147c3ef8cff04a5 0x94e02885cb06d6 0x94c33886b31e11 0x36b4010845e84a7) (w 0x31343a8836b1c76 0x1d163388f088c4b 0x9241218625136a 0x9943ef876904a6))) (q (q (w 0x124028869b03ea 0x33fc1d8860484a7 0x94c38887450fbe 0x99434d81f50ed2) (w 0x233a0fac04900a2 0x94e3ef83130c5e 0x1a54298888b002d 0x40443a742658fbe)) (q (w 0x384c19a80370a32 0x3ccc24c83ba8763 0x1d3c13986ef0777 0x305401b85190eae) (w 0x384c55983b10132 0x39dc3ef88830ed2 0x37480043b180a2 0x1d2c2fb849481bb)))))) (q (q (q (q (q (w 0x56c39e80268a63 0x1e4799863b089e 0x35628c87df01aa 0x14947e480250775) (w 0x305401b80d50796 0x14c47098ab30132 0x641d8876901ba 0x14473b81f504ca)) (q (w 0x3e0c4b540998092 0x283c4f48a3b1346 0x11ec83e803681bb 0x26602880991c26) (w 0x261c29582810649 0x3aec4d18a0f1476 0x40419c432593d2 0x1d5c1b2901f0c56))) (q (q (w 0xec613687df189a 0xeee5228bc70649 0x27f41d886710d66 0x7d404c80510ed2) (w 0xd3c4f443b18092 0x1bcc3888325069f 0x9943b489fd0762 0x12402881f50132)) (q (w 0x1d5c1ed863a8133 0xeea192c5190be6 0x35419243b1869e 0x27f41d8870f2022) (w 0xe8c13280371c26 0x1f7c04c83a50742 0x2660fa804900a2 0x2a241f8815d00f5)))) (q (q (q (w 0x1a5400c40d586c2 0x94a132c8830666 0x1ec19e8b1d0d2a 0x3541d08265002e) (w 0x32241b083090552 0x1243ef81f50132 0x1443bc802d00a2 0x63c41a890a8093)) (q (w 0x3562fb83348133 0x63e4c48427148d 0x8d20face131555 0x1e9c1b88aa10a36) (w 0x41b2129c5870faa 0x14434c888b1c26 0xcce2f98b2284cb 0x307c102809902f9))) (q (q (w 0xdc2f98ab30666 0x2bb47ee433381aa 0x14ac19983359d76 0x6ec5228429141e) (w 0x7d44fe89a304ca 0x7d63b4804900a2 0x94c2fb80ed0285 0x10f42518f2a8287)) (q (w 0xe4c0a742658a2a 0x3a2431b414f93ba 0xcec7f986368667 0xdc2f985150666) (w 0x7d43b485870286 0x24320a1c0510092 0x1243ea81931872 0x2f620fac76900a2))))) (q (q (q (q (w 0x222c18b8d870c66 0xcce2c386990026 0x3404c8ca1195d 0x80c19c8ab31b5e) (w 0x28ec09189868133 0x24c41d8c87313a6 0xeee4d18a43184a 0xeec2e880990669)) (q (w 0x29142148a0f0a56 0x7d44fe89a30666 0xd43b4804900a2 0x261a04cc1430062) (w 0x27f44a6842909aa 0x30fc0faca0f1346 0x2640a182030ed2 0xa046684335948a))) (q (q (w 0xf6e4ee8991159a 0x63c53e84350fe5 0x20c270855d0512 0x2c94425891f170a) (w 0x2147ee8931125e 0x3aec1ed894d0852 0x2914507852b066a 0x268c4fe81430462)) (q (w 0x144024809904a6 0x2c3452140838ed2 0x2665228f071e5e 0x41ec1e080350665) (w 0x50e2c38013062e 0x2b6474284591ecd 0x31cc1a9835110e2 0x26b44c88955029e)))) (w 0x53e50c8a6313ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(13,1008898684031033397),(14,1080933733517140009),(15,224855228514332),(22,616563661100768457226974609528),(23,1315105519970877477),(28,2535556246029044718528606790754363),(32,1270064574820999191),(34,4685981949314378358857),(36,76775977060025985132036296),(37,106663500767381),(39,117659959255191),(40,1121522766086627540),(42,2535543866024078242927802709401652),(45,93091900048575593386844185),(54,7859159740101682217107),(60,129758010237125),(61,116558635663509),(64,1342130966160039973),(65,345768261881390107876389694052403508633780),(69,12654718649889257062408),(72,69521315265632343302275125),(76,628949711139100025436874637374),(80,69521499755592179791642744),(81,1080956278068961333),(84,29319661151889998011899924),(85,72846340790327503502999688),(86,255041945254959781412753186841),(87,1049465171914481850),(96,977384485380456601),(103,4706088545755149215797724698706072),(105,27505866598602031528951835),(106,8670983144968923078815),(110,108207347321663501165199458),(116,873801142920011931),(117,589330793994154389098380648603),(120,1724984222882439260),(123,9445854480807251943593),(124,12765570287955625025562),(128,999919526350282923),(130,126941897095516477280682037),(142,93090424327064095132295193),(145,767561212363858469187100270645),(146,37782916629923850497703956),(148,633898145421887363423929630876),(149,115465033918152339079446559),(150,8892344072205176938656),(152,616558824954601489610138919048),(154,75264524610566623800852552),(161,345768261678553630927843156073436247564441),(167,2832537680400394678452668908428321857064353854),(179,1058467972921122988),(181,117656267776091),(182,9445818456959042117839),(185,14497259541),(186,129358678485806842428817443),(189,102266125508775),(192,93095258063065998715953202),(193,16643850296),(201,140754468823227),(203,129758144454851),(205,11437553318590417281059),(206,13208364209916566904867),(211,1720444883556851791),(219,57430913249739798144680103),(224,6490680577825688097965428208623653),(225,75263934175139728844816520),(226,13208377722364716572713),(227,15532428756830967447572),(228,9187518980837935972488),(229,64080189725060445274079378),(230,257522661627167870579594543126),(234,886437612311621326649788203072),(235,864790095776915560),(245,1342132618984276011),(248,77378779596215884843425952),(250,529902416966951811405981933628),(251,1085496716369977517),(253,1071986469458256035),(259,102266259726501),(263,37782289553216984526004249),(265,792374714829109685930913316909),(266,112163139592373),(271,76171108344352201986490524),(281,77380144848956864553558185),(282,77379554463061318086918296),(284,1144037462735388731),(288,574473698252265855907775398024),(290,633898146602654634422681567400),(297,76473745582594432620257432),(300,71032472549158379721228440),(301,125737472754400318926405726),(302,14757683507487614107671),(303,111225787599531549472956457),(305,9445854468161928601775),(306,589327468857800593664715899038),(315,7084405511049885106344),(317,5050914263283729718701439055085704),(318,1121499673456353444),(319,136903493329049),(327,1032497610029993780726429556818),(354,13208904702351501041771),(371,819738698890780713),(379,38387342839918694645800982),(382,52178243255081260601996605983754985491),(385,29622150960302523693850649),(389,846776247090618516),(396,633900564306647844700418277528),(401,12618257545243579269175),(402,5192893617573409751573961408782527),(409,41376886880152049239062890944811745433),(419,1540282755446284355),(420,11363613216609780801565),(422,11585118262331840045098),(423,126457260343401),(431,22971952030670855738851356),(433,130306356609221),(434,112163139592379),(435,140754468479163),(437,112162871140533),(439,139104060137645),(444,139101912703165),(446,139101912670389),(447,140754468823221),(449,1135012671898730676),(450,14228742341),(451,76171182144862937220243660),(468,41377110003993686361746171522268536984),(472,1042415033397278474707380355127),(475,140201558532283),(477,42208100627671938361622560401569595474),(478,8560262138234816569415),(485,138554371817629),(491,77380144857964063808282799),(492,633898146676441619514552549552),(496,5050916748534385542205343203401909),(509,851279295821291666),(513,11363640238757300838436),(514,38388006945207401260163094),(517,119860593516741),(522,29017651170518961221894172),(523,12544348966810664149065),(525,3099395315892465532956),(530,14020088508102268690485),(532,105561639608375),(533,9298226471827102138524),(535,792320012116377257676477235225),(536,1724929240656945172),(540,14020088499305101877301),(549,1040449724778561682),(550,963885232645791938),(555,5152356033651359663286203113078910),(559,5050906838968482759243235243294866),(561,8191340774156578226328),(562,105565331120191),(563,8707786551778684231817),(565,1008926177526521949),(572,42207857213986408591400918866931187772),(582,8486367065098930667583),(583,104466155413658),(584,628940643420500491997101342894),(586,616562149537548458132774264968),(593,986399931912011934),(604,1058450378587398255),(605,32946217245302501107204124),(618,26297272802366881110859801),(619,1765480878152605755),(620,14130669882906021371977),(625,114859537981652103437107245),(626,1540292101295194191),(627,9445854494552757969056),(629,1080961229026295973),(630,14094370921041806483550),(631,9445818463007429746864),(640,58488567355925535639224927048329166878),(642,12987070831177568460873),(643,8744621485983115149468),(645,34156139382774986936344649),(646,1035945575865442501),(659,594281344819634416248291901576),(663,9445854494552153727129),(668,218259165700130),(695,118211795656857),(697,9445746397715736567961),(712,1121528813467713737),(721,12765709898993914953754),(733,72846340934460285912662152),(737,12986944728738130567197),(738,14316384837784073674811),(740,623993417288584847418440712362),(741,616560336075018552395773157544),(743,628941550114865202968982372526),(748,1053941830285353125),(750,12986944727638753157151),(751,12987079838375816536096),(752,13624737989),(753,1540287703517159503),(756,93094372344644627551658034),(758,1720444883556819023),(773,1144037465621479638),(775,139104932995259),(779,113262651236535),(780,14093884488297558581335),(783,38387453493361539474391072),(787,72846562344933715607232688),(788,1148547112294113455),(790,72846451614928575923609761),(805,9408924974309650948283),(810,115457101710117002365558855),(813,886468435344661454830715985993),(832,136347026006057),(833,1080990367829262441),(846,5111781310923889757479282345443396),(849,777501304935034428973220593690),(856,123709756498079),(858,4746653364357473065933447602438238),(859,126945918981154590035501109),(871,767561210961707746907247755289),(880,4686036004055584063548),(884,138554573168874),(885,1071985916682657962),(886,1153060609002881123),(890,6287861445035046257876058168025141),(891,1144019870682701883),(893,140754468511931),(897,1751970081485447198),(898,1540284404982276166),(899,38387342839920344382963744),(900,33854018603831621241389086),(907,132507192058014),(910,1062978720179380399),(912,1144046262788374758),(913,28412966877251568434323481),(914,633902377990606257510164209823),(918,9445872513348911407301),(919,1148547112294269115),(920,31133049908326391303356434),(921,75264524574546076341141640),(922,240186664156296376713403080729),(923,9298212978621948969053),(924,11437274093764252966934),(925,959370087072440473),(932,9150449850652828827709),(944,237501088940082),(969,8191340770308690239662),(976,139104932602043),(982,1711436585461260333),(986,14093884489946221781051),(987,945858734049574475075058393182),(997,14314907603774008893458),(1004,139104395993269),(1012,102265185853589),(1013,918840439003709588),(1015,3800475159739217780754),(1016,213859441066002),(1017,216058464321554),(1018,216059135492124),(1019,218257487577106),(1020,220456510832658),(1021,222655534088210),(1022,220457182003228),(1023,224855362748446),(1024,229260858990684),(1025,1711436585461309485),(1026,810740296265965623),(1027,187475121897532),(1028,3547457),(1029,240188780772717484930513690649),(1030,3252489),(1031,213310356422684),(1033,217708402933788),(1034,1711436584387567645),(1035,222656205258780),(1036,129661352860747545828737094),(1037,1067459227311104173),(1038,9445602264933326889115),(1039,217708537167902),(1040,1008928924963709084),(1041,139104932995253),(1042,72844901930781155104465056),(1043,227055728476210),(1045,3252501),(1047,4543811930510723900533779375227016),(1049,1144028117624897718),(1051,42207857223901415029527734347379753030),(1052,38388007003771790749769793),(1053,1585355586030780508),(1054,3186971),(1055,3219739),(1056,58487999441028388177281592853386199064),(1059,849282484215757500041359171666),(1061,231453774987314),(1062,11437846119095173709927),(1063,767595368392479715489584840816),(1065,3252519),(1066,1535780805556273184),(1067,1711436584052072507),(1068,3186987),(1069,279805582297442758076450644041),(1070,1346600480524247074),(1071,76775645036653104854646984),(1074,3416373),(1075,3449141),(1076,554662426678488025538321612936),(1077,70730241040197231972810914),(1078,3547445),(1079,11437373174605591011353),(1081,3449143),(1082,2941239),(1084,3547447),(1085,115461049885357061880930398),(1086,3416379),(1088,12986944728738600329247),(1089,1121523865665151129),(1090,31132238202054700417024041),(1092,117656267792479),(1093,9445854489604955381913),(1094,140204713058539),(1095,3383643),(1096,2679109),(1097,93696436884977388666372121),(1098,1531305792627163204),(1100,13208377722364716834889),(1101,1121520017173127321),(1103,70125113998057619821199513),(1104,3449161),(1105,32039412254177979615510556),(1106,10441334570166161858626),(1109,235302065684530),(1110,3514711),(1111,2761035),(1113,873787398487720084),(1115,4706088536082561941140490478174344),(1116,3449173),(1117,93696436785893249061896230),(1118,3468402264857574424596),(1120,1896067126008627222),(1122,3514715),(1124,3416411),(1125,229254751731762),(1127,1121528812863496361),(1128,130857655943341),(1130,58337459986447837324140680),(1132,2892123),(1135,3514721),(1136,869295345141883030),(1137,139103321989308),(1138,9187347842952517140628),(1139,103366643802266),(1141,127243501266566929411661865),(1142,3481959),(1143,9187491964736656031892),(1144,13245014476742516326422),(1145,3416427),(1146,3481963),(1149,102263104725047),(1150,106389641527147773230243913),(1151,986391685037940893),(1152,138544975421525),(1153,71939609532131683140452521),(1154,3481969),(1155,767598993767958985977455673447),(1156,9298240007917838893258),(1157,9298023808193998921884),(1158,76775645036653102706901160),(1159,76171182144862936817508547),(1160,1071986469458288813),(1161,1531271707766530077),(1162,131957099831405),(1164,76775645059171102991573206),(1165,1720444882952609847),(1167,3416445),(1168,14094177265709348806750),(1173,314470926191660845255535288393),(1174,1004404981955256466),(1196,70124486763723117825433736),(1207,72846340749794557503545480),(1212,9298240007367009075354),(1221,999919528162033815),(1228,846820507485345285507434299446),(1240,119857573224594),(1241,940910600448620948668271771720),(1271,7896161310237211942935),(1280,1139547610694820027),(1320,932356736383549611),(1330,112161730027669),(1331,136355549855849),(1332,1116998272918429749),(1333,864791196093849657),(1334,8855473099851233566804),(1335,6715371514092491055158),(1336,846820508001606425990513991702),(1337,8121098343),(1338,972894630655205529),(1339,65288746528717261354745992),(1340,1080969471806201911),(1341,1139515171880214698),(1342,215509513912350),(1343,11806208975238511067165),(1344,4706088536082561923127191480320136),(1345,986402131136774339),(1346,1711436585125814325),(1347,1720444884026351671),(1348,869299194237984922),(1349,9371999958215322099796),(1350,140203504918735),(1351,139104127639708),(1352,2804202360970796040210),(1353,1058456974851915943),(1354,12544200348022960726041),(1355,34156102471260893316792361),(1356,2878034374362090684444),(1357,846777897163399321),(1359,1071985916615409820),(1360,139101912670395),(1361,93090424327064095132254233),(1362,3137877),(1363,869299194237984938),(1364,140202699612334),(1366,15975132599651529965590),(1367,93695551328666912121307177),(1368,93694961032856553415655449),(1369,122060489056403),(1370,120409342337178),(1371,986391685037809818),(1372,102765631471777038054629427),(1373,589325654989379256912983703718),(1374,140754468577483),(1375,130306826412186),(1377,1711436585125978189),(1378,1071985917487964323),(1379,405366852450582597),(1380,3615985224646505578546),(1381,76473450290568017609162921),(1383,3137879),(1384,1544804498559189054),(1385,4706088545150464936051577227591816),(1386,1711436584387829820),(1387,3383679),(1388,3416405),(1389,7748737179928536761279703933476946),(1390,9187564034978299257016),(1391,12080046131),(1392,1148550412171329694),(1393,75264524646595421894131848),(1394,77380144655277889508679840),(1395,1720444883154198590),(1396,63478344971090149719504019236122746962),(1397,1148524020402397338),(1399,314464578630037007611051024409),(1400,118761551667395),(1403,77380144655278989221634208),(1404,1860056470931521615),(1405,9372022455321329320094),(1406,9445818456959444754633),(1407,2629943),(1408,118761551667401),(1409,13208440772759499882534),(1410,139104396091548),(1411,108202919607636519910301769),(1412,14020088499304699224117),(1413,113262516822174),(1414,58035080741394615360127038),(1415,8670983146620136554655),(1416,1720444883154165822),(1417,3121493),(1418,140754468479157),(1419,986392784549527699),(1420,9371765743541136859193),(1421,869297544769216676),(1422,11476992165),(1423,77380144655278989020307616),(1424,3383639),(1426,3449175),(1427,572013783364026447),(1428,38387195238940658578825278),(1429,1720444882952658999),(1430,14093884482798926438455),(1431,3137917),(1432,4686036005156035461182),(1433,11363577188362450542617),(1434,14093884482798926389303),(1435,70124486727690471777525896),(1436,8120705079),(1437,1121502422638174356),(1438,72241877839983394625495176),(1439,1531292598890307604),(1440,1139516820946329748),(1441,8892344075503443386521),(1442,68010047216050380687458440),(1443,77380661380308926490812592),(1444,520009945263114716914978925390040601427992),(1445,16980517057),(1446,131954818482281),(1447,9187564039927511056585),(1448,70126220762173494508462216),(1449,72544183262028225055809661),(1450,1711436584052072501),(1452,12618036868861838114889),(1453,767553957849565963395292086294),(1454,8120606745),(1455,1711436583985127484),(1456,210472778962622732014591377426),(1457,7343049350197241128486661276581930),(1459,12617964804669589348377),(1460,38387453335714659312222246),(1461,38387453349225458194333734),(1462,213860850753570),(1463,77378373745326066475860128),(1464,13208440772759567261734),(1465,111225344864161882050404425),(1466,1720444884026662999),(1468,1121528811856863385),(1470,1720444884228071518),(1471,864791194214801465),(1472,1531274456680013892),(1475,12617996332616565317657),(1476,66525352886313),(1477,8120705049),(1478,3615985224646304251954),(1479,2810167),(1480,1724929240522702916),(1481,3449191),(1482,986407079945781434),(1483,3137847),(1484,1080962877890748475),(1485,139104932602037),(1486,1445724207110955067),(1487,108202919607636519910039593),(1488,959370086870974611),(1489,11363487116369903132708),(1491,1062978718233215141),(1493,4686036005156035477596),(1494,210564866080828),(1495,76775645045663053291151562),(1496,1720444884228038750),(1498,1148550411030372527),(1499,1711436585461702748),(1500,8191327264457946112150),(1501,106389346379243693456040007),(1502,12655038424156780027926),(1506,810731500172943415),(1507,128658296529007),(1510,272378244514564324466885279817),(1511,58337681405927365620793497),(1513,218259971137554),(1514,188574767890526),(1515,123159530414173),(1516,534854781291855223646099546248),(1517,1616843949111656518),(1518,11363464597822077575204),(1519,23576045938027306682605586),(1520,1139543212782231701),(1521,128656686538949),(1522,9445872513348911407290),(1523,140201558548671),(1524,74961665921339462379929781),(1525,102266795630643),(1526,77380661380308926557708457),(1527,11437445232199628939305),(1529,37783101309059611555962953),(1531,12544348973408069525572),(1532,38387453524891683191767078),(1533,1720444882482815007),(1534,1891580569482674205),(1535,15436677241),(1536,11585118260682169860122),(1537,1540284404982276118),(1538,131957302050973),(1541,11585127268431583174682),(1542,959372836052836505),(1543,77380144857964064949215408),(1544,72846562326919315621159088),(1545,981901272838471763),(1547,123156108107928),(1548,5030634336814818490009920265060545),(1549,71637414930178279128506504),(1552,1720444883825385566),(1553,13208364209916567019555),(1554,945862965659049147835735859294),(1555,14130629346660748550169),(1556,7121258459103539544200),(1557,1711436585126076507),(1558,9187383865151929393302),(1560,60755311598650549368701076),(1561,12080996517),(1562,116560313409685),(1564,1153058407294771353),(1565,2761029),(1566,12617996332614753345561),(1568,1062978717293699247),(1569,8523206504556082290853),(1570,136904298897604),(1572,28412966809694825110355993),(1574,9445818464106941358256),(1577,1711436585461702716),(1578,1540300897656692806),(1579,7158192487895150117023),(1580,1720444882751512638),(1581,1720444883153903647),(1582,1013423178809458849),(1583,1711436584387518493),(1586,132507057873052),(1587,1085497268340605086),(1588,132507192090782),(1589,963886874597425235),(1592,65289410679062857581273236),(1593,11437373172956055117849),(1594,72846340934452039373889689),(1596,918833841128644764),(1597,12214247475),(1598,1035927981531652261),(1599,4706088536082561923127191480361096),(1600,4706088540918339015584700628803736),(1601,65289410679062857581273238),(1602,9298082356639026282652),(1603,96717644530288698296016921),(1604,1121502422638174372),(1605,117111143178397),(1606,13355951675504417628234),(1608,106389051217826614904102937),(1609,1080987070838218952),(1613,1058468521871622306),(1614,1085498367852232860),(1615,8892402629444485013660),(1616,131403384914083),(1617,38388006895682099480059957),(1618,819747501359702073),(1619,12617996332615760011289),(1620,959372835851509917),(1621,72846562344929316084162736),(1622,77380144857966264442429647),(1623,1071985916682657955),(1624,96718677547955176495046704),(1625,8560293671679284551816),(1626,123159329726664),(1627,11437260581316170539046),(1628,1144037465285902431),(1629,1499238),(1630,105565599555647),(1631,94908868180439524536967218),(1632,864790095776915513),(1634,1540300897656692758),(1635,123159933796447),(1636,1720444883825385534),(1637,139654083764327),(1638,12618036870511374032969),(1642,2039862),(1643,117658147291287),(1644,1531274456545533971),(1645,140754468823233),(1646,155585324793874),(1648,2089062),(1649,2804229396314603143186),(1651,948291390012129210187790065714),(1652,968391031027835033),(1654,38386272807148185243189276),(1655,2039910),(1656,1153060609539448931),(1657,9187564039926101582008),(1658,4612172439626495467540),(1660,4685954936513512489010),(1661,11437553315291949621270),(1662,7121298996997744017558),(1663,9445854489604955480217),(1664,96718234826099056934559785),(1665,139103993340097),(1666,12987079838376689066064),(1667,9187564039927510933697),(1668,1932097572764876880),(1669,999919527021469858),(1670,9445602264932790018197),(1671,93089686452799196591702036),(1672,851282594758877330),(1673,1878054926790713394),(1674,109962438058089),(1676,119855291048031),(1677,213860716535842),(1678,71637525768281353465749659),(1679,4543787174429467893747834472808596),(1680,8855473106448706035808),(1681,128657827389637),(1682,14093884491596361588791),(1683,7859218306689590853778),(1684,105561236906037),(1685,1153060608599883932),(1686,1720444884026613847),(1687,63478344985927296229721284363619360796),(1688,16643432489),(1689,14698496159),(1690,130305551278274),(1691,106390158108042179646234701),(1692,11437274093764252966950),(1693,8855473088856519991360),(1694,1540282755446382614),(1696,1896074272699867186),(1697,136897720999995),(1698,136897721278559),(1699,2039894),(1700,968384434159239314),(1701,8043739782374401204373),(1702,15386372533259505950771),(1704,9371810782839703584831),(1706,8634085102639039438944),(1707,12618144956902162472982),(1708,8855473082259450224692),(1709,986394981894971547),(1710,130857655181387),(1711,1040442028197167250),(1712,8892344072204908503200),(1713,140754468872379),(1714,9445602263834016809135),(1715,557140422709347577403647787169),(1717,14316384837784073633851),(1719,1067465274222354596),(1720,918837140670292132),(1721,1499222),(1722,8707921669113622519971),(1723,4132561623149539852316),(1724,16710942774),(1726,77380144857966264442167465),(1727,116561924382917),(1728,1720444882952659003),(1729,869298094457921684),(1730,2804103279580172009500),(1731,574473699433001613256558190728),(1732,118761551470745),(1733,123709353566356),(1734,139103993036956),(1735,2629947),(1736,98966449619093),(1737,57495804275338517997267879484906291226),(1738,918840439003750548),(1739,12765570287405265166362),(1740,92367097372725),(1741,1053954476615459010),(1742,141304224751680),(1744,4685914397519326462002),(1745,15348114455525578956825),(1746,1540282755446382662),(1747,120410080764051),(1748,14020088508102268952661),(1749,1616862092597141591),(1751,129207516225731),(1752,131405465313438),(1753,108205576227017358930927714),(1754,1711436585125814331),(1755,1711436583582212125),(1756,12618144960200965808201),(1758,12655038445049581412407),(1759,140754468872427),(1760,14093884482799194873911),(1763,4686036005154961473596),(1764,61662596385283664839377045),(1765,11437233557519181594646),(1766,7859218298442515480729),(1767,1071986469458370723),(1768,117111478493332),(1769,139104060137653),(1770,115460680878417993920405614),(1771,9187564043775398912153),(1772,11437553318590417379366),(1773,1711436585125765173),(1774,959366237774971033),(1776,115461271246303540729077822),(1777,878304192523108507),(1778,38386973864500974376697878),(1780,12987079853770187432016),(1782,8560262141533687939208),(1783,2039934),(1784,70125113957525223174881433),(1787,70125667485961969869537416),(1788,4706088545755149233812123208401032),(1789,2089330853836788865453115123884082),(1790,9298023808193998979221),(1791,1071985916682657967),(1793,100065759666233),(1794,131956429430987),(1795,9445818463006825767088),(1796,4612172461069388365874),(1797,102266796671027),(1798,77378373754333815150731417),(1799,4686035996358868475963),(1801,123710025195694),(1803,855786745148817573),(1804,1004412131129745566),(1805,38387453497865138430525490),(1806,70126220762172394527023240),(1807,3800470683630535467058),(1809,38388006945223346661892151),(1810,873787398823288983),(1811,11437553315291882373142),(1812,9187383865151929393300),(1813,101716705083529),(1814,9445746390017477181599),(1815,77380144848943669944123561),(1816,614085967338297850455674658953),(1817,72846082666531905810735257),(1818,72846562344937564031951017),(1819,72845197051658138817970329),(1822,14698406047),(1823,1711436585126027349),(1824,864779649745617045),(1825,999919527491109023),(1826,1878069771338784859),(1828,108202661326181395658629161),(1831,139104932946113),(1832,14093884489946221781047),(1833,1013427027838517396),(1834,954871434978828435),(1835,136355549855865),(1836,999919526887129244),(1837,66527433334839),(1838,42207654350278709038386342953084764242),(1839,103915929772194),(1840,7859141737248313286809),(1841,6936804533563641110676),(1842,1085494517682479270),(1843,986400481130938523),(1844,8670956115124821655739),(1845,32946032777861764011687964),(1846,9150593986731289845845),(1847,126455112474729),(1848,117111478493331),(1850,65893836438640557743071303),(1851,139104395993275),(1852,7748737179928536761295097431810130),(1853,65893504672012992762839186),(1854,1058459173606678686),(1856,140754468872373),(1857,846777897163497635),(1861,9408924972110560370878),(1862,161083554103324),(1863,9445818464106941120593),(1864,633898146676441610717519790248),(1865,14020534418896909189245),(1867,869298094726373530),(1868,96718677547956825762471968),(1869,1080994217730908366),(1870,7859218307239413825685),(1871,22971730593165382785392658),(1872,140204713058485),(1873,70125519893996081396629640),(1874,8560212598639050645640),(1875,8892402629445357707420),(1876,128657558904986),(1877,72846303896839356083912840),(1878,1135019818724311220),(1879,9298194960917522522197),(1882,8892402629446632571036),(1883,986391134141128853),(1885,15705358435),(1886,64080005230591513344573586),(1887,123153825914967),(1888,1121499673456353443),(1889,2031720),(1890,2031849),(1891,123159664648287),(1892,131949919068267),(1894,959372836119945369),(1895,1715941283325239351),(1896,9372081019710214209631),(1897,9372081028500267327591),(1899,115763281340272815010472040),(1900,864790092890742843),(1901,986394983572717723),(1904,873803341943267476),(1905,7121298999197035692195),(1908,11585118262331840045082),(1909,824258248618221716),(1910,72846562344933714600403120),(1912,1144037463138140328),(1913,129758144225455),(1916,1711491017931202620),(1917,959373385405841557),(1918,855787295844212909),(1920,860290344910356643),(1921,972894630520987810),(1923,138554573144173),(1925,1711499815500619836),(1926,98964435640381),(1927,105565196886077),(1928,1711473423597674604),(1930,58035080741394615225794622),(1931,122060489162949),(1933,14899961931),(1934,100067638714425),(1935,5152326321881675633140641840980141),(1936,2576175524320915724159657292742676),(1938,767598994579597709721581092926),(1939,1711466822836650049),(1940,855787295844212911),(1942,1121502422705283220),(1943,1080992568865448047),(1944,70125667467950870230540424),(1945,999919526887252140),(1946,9408924974858399916207),(1947,115461049885357062149365854),(1951,9297996782744386895935),(1952,77380661380311125581226160),(1953,819747501359702120),(1954,1085480772847411358),(1955,122608030015637),(1958,6863004037123065208978),(1959,8892389109847899226268),(1960,76775645045663053291045066),(1961,120410080755861),(1962,633893310419657238951633584304),(1964,8892344072204908503199),(1965,7084387493899240202298),(1967,131407344656581),(1968,864793395117137981),(1969,846777897163530409),(1970,105561237291063),(1974,1720477324451766382),(1975,819738703185780789),(1976,129758144315567),(1977,1013430326239125663),(1979,12617996332616766644249),(1981,8855301946572114747451),(1982,633893007081312119729128022171),(1983,8265105231898758324310),(1984,29622150960302524432080951),(1986,9445881516151193452734),(1987,7084387462558729584693),(1990,52177918696913520918137652931048202258),(1991,129207717552335),(1992,628946084324729675706699268298),(1994,118761551274137),(1995,115461271246282647860666462),(1996,120410080534679),(1997,8486367067297953923135),(1998,9298167936026860560442),(1999,8855274923878597517424),(2000,123709353795737),(2001,945862361195968200433082531943),(2006,12886278265),(2007,842268249215500451),(2008,113811936993429),(2009,1053962722549907605),(2011,999919527021469868),(2012,12618036868861838139465),(2013,14094393464882962882654),(2014,8707732500335073534116),(2016,8191340774156578316474),(2019,72844901930781155238682784),(2023,70730757666127634998034559),(2025,8265096208206829166646),(2026,9408924951216685138086),(2027,7708187226882000566744796921299024),(2028,623987975572856566946932818075),(2030,14094393464882962882622),(2031,7822239241349198676025),(2032,873798943896707223),(2033,959377234703327385),(2034,1747465381138309164),(2037,117111143178387),(2038,8634112156673470488634),(2039,756688308402659385),(2040,9445818456959444771017),(2041,105563922063512),(2042,1908857),(2044,139104060276917),(2045,959373384130699413),(2046,8892389109851255054537),(2047,8670956115124821647541),(2048,8670956115125022998715),(2049,113262651236539),(2050,122060489056415),(2051,71333560148283137287602345),(2057,72846082535912671397879967),(2058,1062978719373869202),(2059,72846082535912671397879968),(2060,64080005230593712703373458),(2061,842274297536159913),(2062,72846082585455016682102953),(2064,1153060609002791125),(2065,864774695164502069),(2066,1531305793096966229),(2069,927847638728401050),(2073,117111478722713),(2074,9445746397715736666313),(2076,101167217778845),(2077,8486488679886291034311),(2078,117111478845593),(2079,8670956106328527184019),(2080,8634062623128440471701),(2081,846820508001854151458145681490),(2082,986405429940093114),(2083,1153060607526346933),(2084,117111478526105),(2085,873797844385079445),(2086,114856217869528184902123612),(2087,9445881514500852031647),(2088,846776247090651289),(2089,8191340774156578275486),(2092,77378373754329416634466457),(2093,9445746397715199697053),(2095,11438017259179548672059),(2096,633902378027445689815859151030),(2097,12618608891993600540745),(2098,1153061709319774427),(2099,12618608891993601409118),(2101,986402131472122012),(2103,77379554490088964239245486),(2104,255045269468908817517598138409),(2107,129207516225743),(2108,58337681405931763935813792),(2109,7969853728537095381128),(2110,131406539481295),(2111,105565196853305),(2112,98964167204921),(2113,140204713009345),(2117,4612172442925231693850),(2118,8892344068356080902325),(2119,122060489220301),(2121,139653682085999),(2122,9371999941715869622344),(2125,106663836426386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c4ab835509a9 0x282450d89df135e 0xcd60cf8b68831f 0x25cc76988050502) (w 0x298c4ee89ad1322 0x3c3c0fa4351949a 0x1664129814f031e 0xe3402480510c2a)) (q (w 0x248a0a7c7690106 0x1744248418f8762 0x94e3658ef283eb 0x356469d818f1509) (w 0xeec0fa8253161a 0xd445228a0f0a56 0xe3450089a313fa 0x20c3b4814f0286))) (q (q (w 0x2afa0a7c0510092 0x1e9c3d18aa10662 0xe340a780990faa 0x290a041c0510106) (w 0x1a6418687950faa 0x10a437040998b0e 0xaa41a08a45029f 0x174419986cb00f6)) (q (w 0x59c7c78f510b5e 0x3ffc06a80250942 0x14418680991346 0x7d624e84ce831f) (w 0x34435841d0a36 0xcec760818d01de 0x247c785834104fa 0x268c2148fdd125e)))) (q (q (q (w 0xc343ca87d50dd2 0x63c52286990b0e 0x14402487690132 0x17dc0b340998106) (w 0x63e7798f1f0782 0x1b240c684a10de1 0x90c126824903be 0x94e0c785cf04a2)) (q (w 0xd042d5807b0551 0x247c5c38f0b0ba2 0x14ac498892f164a 0x2914507894d1fba) (w 0xe340a182531486 0x1f544d189fd0132 0x1a643b4830d0f2a 0x20c02880490b0e))) (q (q (w 0x369c6ba90148133 0x12e43d841438942 0x24747998ad7001a 0x10a40a7879d0ba2) (w 0x50c3658a451346 0x243452184a11b4e 0xd041b6836b06d2 0x1da404c80830b96)) (q (w 0xf0412486c88287 0x53e2508f7315f6 0x1bc4010903f08bd 0x28040c7814f06d6) (w 0x1da40a1890d00a2 0x1d5a041c0830132 0x1a4c0ec80370e22 0xc6406184e68133))))) (q (q (q (q (w 0x17cc6c380990287 0x1e5429080d50b22 0x161c04186930fbe 0xf0204cc0510092) (w 0x17dc0a7cafb07ae 0x1da429080990b22 0x12404186930fbe 0x92c2e4409980a2)) (q (w 0x76401b87570eb2 0x17dc6c381430d26 0x39dc29085910be6 0x20c34987df0f2a) (w 0x26402880490b0e 0x17dc099863c8133 0x17cc5a74143829e 0x1da40a1809907c2))) (q (q (w 0x20c3ef86930a42 0x20e02880490b0e 0x161c3f190352001 0x26602880490106) (w 0x23bc50787231299 0xce419f8341186a 0xdc1018b17013a 0x35404c85d10be6)) (q (w 0x261c4fe87691346 0xda04cc08300a2 0x3b8c7de800d04ca 0x3b40738c33004e) (w 0x40d41b285ab0672 0x26437487211566 0x1f8c02485870f42 0x9a06ac08300a2)))) (q (q (q (w 0x18ac1b281f111fe 0x220c06741438a36 0x33e3f1858701ee 0x133c31f903b1acd) (w 0x1e43c68d6506ca 0x17dc01b8143019e 0x26437480d50be6 0x1242c380f70f42)) (q (w 0x26602880830fc6 0x3562f985150c69 0xe941d18143806e 0x1f8c02485870132) (w 0xcf204cc0510106 0xaa458e815d00f6 0xc2413184eb07ee 0x3dc04c8c8906c2))) (q (q (w 0x20c3f180490b0e 0x17cc683409980a2 0x2645bc86930752 0xb402880490106) (w 0x3f62016c0510ef2 0x2aec19c833f044a 0x20e3b3802c8093 0x2663ef86951115)) (q (w 0x37c20a7d09513d5 0x25320c7c699062e 0x1d8c04141d980be 0x29147638da48107) (w 0x2912124c9fd141e 0x290a129ca3d1d92 0x261a132ca4516a6 0x1d94041427d98f6)))))) (q (q (q (q (q (w 0xcc60118c848633 0xcce0fe86df0d85 0xd464fe827d0bd1 0x283c4d18c731299) (w 0xe4c4d64369930e 0x2eb43d743a993ba 0xeee55e8da68763 0xf5e50987371179)) (q (w 0x39221a8c351130d 0x67c16d808511e2 0x1d6c5b343db8866 0x154a1f0c3db0866) (w 0x411c3d3872d07f6 0x113e396854a884f 0x268c4dd80a9141d 0x2b2054ca2d129a))) (q (q (w 0x3a6222cc3db0ebe 0x286222fc2bb15fe 0x26b44aa89910e6a 0x11ee4e289dd146e) (w 0x153a22fc08508bd 0x732248c1630226 0x143429344b98e62 0x12462488bd8899f)) (q (w 0x14c054c0a913a5 0x268c84589ba89ab 0x5260a483d089c3 0x40821e8c151179d) (w 0xb744d145158f8a 0x8ba298c96b0a4b 0x74613783ed03a2 0x27a22c8cf1d0efd)))) (q (q (q (w 0x2dfc3bf45c98cfe 0x173e5338ec28b97 0x141a2f4c7630ed6 0x29ac3bf4507980a) (w 0x1896169877e8c0b 0xce2315cb3913a9 0x18be01b81ff076e 0x9c40f3822b0ea5)) (q (w 0x18de1a7877a8c67 0x27a234dc76b1cad 0x1dbc30246b38cf2 0x9c40c681e68c0b) (w 0x1c8e3b18a408e43 0x263c3518d8f190d 0x15ce2bf85728d47 0x1cb6315876f1349))) (q (q (w 0x1d5a270c4e113a5 0x1acc3bd47318f76 0x290439bcce10e6b 0x190c70f473d8ec6) (w 0xdbe371836e8e8b 0x3aa3a5c62b1349 0x16ac25080e118ca 0x1f02070cdaf0b52)) (q (w 0x2f62075c3ad0e3e 0x15321f1c3e307d2 0x1a6034854d8b06 0x186a3c6c441081d) (w 0x1dfa25ec4bd096e 0x32943bf47918596 0x1f161b5862e8f7b 0x320a402d03d08c5))))) (q (q (q (q (w 0x201439e48118622 0x8b41158ba0900b 0xaa40c4831e906b 0x1dbc0544845855a) (w 0x9b41d68d0c8153 0x43c47380a90f9e 0x154c2c1805307f6 0x180c39e854b1a4e)) (q (w 0x39bc0eb43fb8bd2 0xbfc009896e83af 0xfee1fd8aa890c7 0x1d4c18d847517b1) (w 0x1e413381b50352 0x10ac1c588210092 0xed431780e703fe 0x181c30185150ec6))) (q (q (w 0x160c2f4871b0c12 0x348c2c18b950e7a 0x3aa439e841f001a 0x172c520404987f6) (w 0x1240ffc76f036b 0x206c5ca40498ec6 0x1d5c3a884710dde 0x1f3c13683ad1d8a)) (q (w 0x108c28a87630092 0x1c6c1fd8d230e7a 0x7fa024caa90bd2 0x1cf47f181ff8ec6) (w 0xa8c1f9431b8092 0x1f3c13683ad07ea 0x5842f485530636 0x322c304873d1fc6)))) (q (q (q (w 0x182430380370092 0x62479a831e8547 0x3d341e582a908e2 0x1dbc4968d11172a) (w 0x14543b18ea92066 0x1f147d98d230bd2 0x1cf4211841f001a 0xa8c02486070c12)) (q (w 0x3cd419840499552 0xcec256851d098e 0x1cf40778da7076a 0xa8e00485e90a2a) (w 0x2a62a980530151 0x180c39e804900d2 0x12430480370546 0x12b482240698c0e))) (q (q (w 0x1f3c1368ec5189a 0x243b182a300d2 0x182402480370e36 0x1247f585e90c0e) (w 0x11c423b873080d3 0xa8c691871b172a 0x3aa4072802704ce 0xdc39e80690846)) (q (w 0x17a430386090092 0x99c41a8caa8547 0x369c5ca80e5004e 0x348c15184231d52) (w 0x12401b871b00d2 0x1cf42f486070c12 0x117a034c8050093 0x254c4d5814b0502))))))) (q (q (q (q (q (q (w 0x28d452f8a1713b6 0xe344c38a690b96 0xa8e5ae894c8297 0x276c3a486a312a5) (w 0x1f3c82790528637 0x75c52043318bd2 0x75e2c184870026 0x8b41128cab0a9d)) (q (w 0x7e42f4873d0672 0x36440a58fb71a16 0x1dac28b876d03ae 0x16a42d58be309e2) (w 0x1d8c2f485151d8a 0x1243b7873d00d2 0x1c6c38c87928297 0x1242f4814b1ebe))) (q (q (w 0x3ecc6e8414b80d2 0x52e39e80690296 0x28d20dac7630369 0x52c0ff41d78636) (w 0x1d3c13986ee8297 0x3d7c5f18517168e 0x52c0ffc5a90f9e 0x3b1428a80690846)) (q (w 0x1243b1873d0bd2 0x1cf481981b480d3 0x1df20a5c76f00d2 0x1d0c56941b59cde) (w 0xfcc25180150e32 0x3b44128e8b0f82 0x1f3c5da83a706c2 0xc6e39e8fe30bd2)))) (q (q (q (w 0x1d6424182750029 0xf2e28e84c72076 0x1c4c1e582150251 0x305c18d83311f82) (w 0x1d8c76285a90b56 0x1a47f1876d1916 0x17a40a587cf0e7a 0x108c0ff40698092)) (q (w 0x3b14024814b00d2 0x17a428a873d0ec6 0xfcc05d83ee8093 0x17a4325804880d3) (w 0x4a681e873c8177 0x2a2036c0e500d9 0x2a605d86030252 0x39c48248f4f0019))) (q (q (w 0x9c13387508253 0x135408c414b98ca 0x3473e86c90b4e 0x181c301816500da) (w 0xe0c054841f0c12 0x52c3b785150176 0x3ff43b18ec50f76 0x17a4024870d0e7a)) (q (w 0x1c343dd814b2092 0x1d8c76280491ffa 0x1b655485e90e7a 0x319401382671955) (w 0x26ac44289708153 0x1ef44e189db1496 0xc7c3b582a90682 0x11c43ab8bed04aa))))) (q (q (q (q (w 0x52c03b8c8b0a9e 0x1c3481987bb0ede 0x1cf42f48ec51ffa 0x124314806d0ec6) (w 0x11c42a7406d9552 0x52c3ab8d0d0aa6 0x3ff4386826d075a 0x2aa42f487cf0e7a)) (q (w 0x1d8c762804900da 0xc409485ca80db 0x1246d7876f176a 0x2ee39e85e900da) (w 0x26ac1c7812903ad 0x1d8c4e18a5f13b6 0x18a4018873d0a2a 0x36bc2f4876f176a))) (q (q (w 0x1b42d580d10092 0x211400640bb8176 0x153c05480e50222 0x1fa405d903320a6) (w 0x3ff43b18daf0b56 0x2ed431480310e7a 0x17a4024870d0ede 0x38401b40a980da)) (q (w 0x2a403685e90e1a 0x2bf2024c049151a 0x17a402485f50f9a 0x3ee450640498e7a) (w 0x1b651789fb13ce 0x2a63d385070f45 0x369a05dc04913f9 0xdac28e8753098e)))) (q (q (q (w 0x3bc58b833b047e 0x2902070c71b076a 0x1acc51d40e58c0a 0x17741ab850081df) (w 0x2c9448f88dd0f3e 0x297c2e08fb9117e 0x285c4ed8a4b13e2 0x174405d8737146a)) (q (w 0x3a843b586030462 0x20ba05dc5e901ca 0x21ac19c8023054a 0x1c840f382470352) (w 0x172c04e80131c6e 0xb2c737826b0ede 0x1814070877f0ef6 0x180c3b58ec50c12))) (q (q (w 0x29042f483b50176 0x17a4750860481c3 0x180c02480e10142 0x181405040e58ed6) (w 0x1243b5860301c2 0x258c43189448253 0x2ce417682ef1336 0x25b20a5c9cb0efe)) (q (w 0xbb44a789a510c6 0x5964ea8b8b05b2 0x25a44a588631341 0x255443189ac8353) (w 0x218c4ca41d792e6 0x75c02a895d127e 0x1dfc5c582d90352 0x190401c89be80ab)))))) (q (q (q (q (q (w 0xb6402a81a903ae 0x59433d89d31716 0xa440a5877f0ef6 0x3b142e880e50252) (w 0x38405080bb0bd2 0x3963b586030092 0xbb44ce886312c9 0x2e2c4a3877f1672)) (q (w 0x38405080e5139a 0x1243b58ec50176 0x2ee3b185e90c06 0xe22070c7c706cd) (w 0xd9410a822d022a 0x1d443c883ef07ea 0x1f3c1368ec5189a 0x1a6c5a5871b01cb))) (q (q (w 0x2b1a094c0bb075a 0x23d46d28c8d086e 0x2fcc4918925164a 0x296434e86cd1b52) (w 0x297c5028a17146a 0x399c815414b94a6 0x31343a883651036 0x1c6c3e7826d1d8a)) (q (w 0x292c05080e10296 0x1242cc876b0252 0xeb430386030ba2 0x1dac04140bb8176) (w 0x266a05dc0490176 0x282070c9cb1cb6 0x180c05d86290ef6 0x1dac533876b0092)))) (q (q (q (w 0x382094c0bb111a 0x3f4c42b40e194da 0xb641438dfa8297 0x26a47bd8a5b0072) (w 0x28cc50a89d91382 0x1cb4070877b0ce6 0x2ce44cd40398ede 0x2ce44ca40e19396)) (q (w 0x6a659c89a482cb 0x247c4d9814b03ad 0x22fc33c867b05b2 0x36943bd877f1716) (w 0xb9402a86b28297 0x1dec3bf867b0ca2 0x274c0b281a90296 0x273459c899c80ab))) (q (q (w 0x3b143b780e100aa 0x2ec31480a10072 0x180c3b581290ba2 0x39472b40398092) (w 0xe484183ad0e3e 0x180c024876b0142 0x2aa43b180bb0c52 0x1567028ea28073)) (q (w 0x268a050c2d914dd 0x3864e980bb9672 0x1a6c01c876f176a 0x4a63f485aa81cb) (w 0x268c0a5c2d913a5 0x6a63b780e082cb 0x11fa072c0e51481 0xe1470280551c62))))) (q (q (q (q (w 0x7fe1a28cbe83af 0x2902072c76301c9 0x99e51f82318b92 0x1d2a18dc68112d5) (w 0xc7e3b5877b0ce6 0x198c15c84351a99 0x26a453c8a488663 0xe260d48a408707)) (q (w 0x72a1c7c0db065d 0x2a2419c80e70bb2 0xe9c024859106c2 0xe41c48ab301ca) (w 0x25341d78e0c8397 0x268c5a382df006e 0xb2c73782750d66 0x28ec3e7877f0ef6))) (q (q (w 0xfee63e889e8797 0xe2407283cb1cad 0x1dac01c81cb015e 0x3e12072ca410ede) (w 0x38472b81cb8f9e 0x2f9c3b5803901ca 0x35aa1c4c76f01c2 0xe221e5c8031fca)) (q (w 0x2904072803920ee 0x396456855c8073 0xcaa01cc7630071 0x54482c41ef83de) (w 0xe43e6869a8713 0x117e53989a88857 0x2902238c74b14f2 0x419401c442b8856)))) (q (q (q (w 0x11de21584759486 0x1c6c51f876f063d 0xe42fa83b50f82 0xd842c8431f8856) (w 0x92c19c876f063e 0xe42fa83b50f82 0x3c6c646431f8856 0x1b34629892511ea)) (q (w 0xc7c5298a591496 0x1c6c12583390682 0x10ac3b583b50f82 0x92e23b80390bea) (w 0xc7e3b58a731475 0x29244d28bb50c55 0x1d5c2908734876b 0x11c438d87c10486))) (q (q (w 0x90c5da8a3e8487 0x1dac057831f076a 0xe42fa842b0496 0xc141d683ee8487) (w 0x25c41a089db04d2 0x1b3454b8c531b6a 0xe340ff43b5850e 0x1c6c5da87c113b6)) (q (w 0x247443f83b514b2 0x263c14388271096 0x26ac4e1852b0c82 0x294c50b8a4b0122) (w 0x11dc1258243140a 0x1dbc3b5876d0092 0x12601c85f50856 0x24601c85f52009)))))))) (q (q (q (q (q (q (q (w 0x2ec01c87d113a5 0x29cc4d241ff8ede 0x92e53989d48487 0x25021dac6d51585) (w 0x90a215c95f05e2 0x1dac3b7877f05b2 0xe9c83e87c08487 0x24401b82430496)) (q (w 0x90e3b580390bea 0x92e36886d31025 0x16a42d5810d20d5 0x1d3c3ab82270c76) (w 0x17d476285190e32 0x24401b44778072 0x11dc51f40918092 0x1240ff82430122))) (q (q (w 0x90e3b780ba8123 0xb2c1fa874320dd 0x1c940aa904f0efe 0x17d401b89d3075e) (w 0x1240ff82430072 0x418423840498ed6 0x7fc024876b0ede 0x11c604880390bea)) (q (w 0xaa223bca731319 0xcc01c85f50252 0xb2c1698477042a 0xe42fa908f0efe) (w 0x124238876b1476 0x1dac51d845f0122 0xc943e041298ede 0x2bc23881290e32)))) (q (q (q (w 0x17d40ff80490ed6 0x12652080910072 0x11d2048d04f006d 0x24443a8412983fe) (w 0x1b2c27043258dbe 0xee42d58ef301a2 0x1c343e08325161e 0x1dac39780af0706)) (q (w 0x1dbc09480390bea 0x2be02481ff063e 0x3ac51f870d0121 0xc7c01c85f5015e) (w 0x17d483b804903fe 0xe652080490072 0xe2024c2d712a5 0x38452040398ec6))) (q (q (w 0x2be01c8a448123 0xb7c78e90331299 0x1dec118877f1346 0x225415440eb947e) (w 0x212c6a0864919c6 0x14ac69b80870566 0x28f42e88a0f1a7a 0x22e44fe8a2d148a)) (q (w 0x149a094c2cb164a 0x4a430084470aee 0xb7c1bb894d0026 0x24d446f877f1e3a) (w 0x28f44d18b7d1262 0x8c418d867f148a 0x174401c877b0ce2 0x3ae04880eb147e))))) (q (q (q (q (w 0x2443ee8b150b21 0x2440758e568123 0x106a048ca411486 0x21cc08240eb897a) (w 0xa6c0e088ba8253 0x24a443388731012 0xd541c98b55020a 0x1dc11580268383)) (q (w 0x1e8a0ffc2a91ae2 0x1d6c22c42318faa 0x1d9c5278e5d1436 0x255c4d789750eca) (w 0x3a9214dc9f513be 0x54461842b38882 0x11ac521431b811e 0x18345da85ce863f))) (q (q (w 0x1ddc0de8039006a 0x31c42b182c70b12 0xc440098e29018a 0x114c004809c864b) (w 0x93c62685270aca 0xe0e16381bd006a 0x19b401b8511090d 0x4c05c83830362)) (q (w 0x268c47d86e08707 0x13f42e8860b0122 0x31340eb85111e0e 0x19b45228037153e) (w 0x1dac3b981b10cd2 0xdcc1b0817b0682 0xdd468f8b411872 0xfa41c180cb0aee)))) (q (q (q (w 0x73c0ae81510552 0xc446ca82ab0312 0x1d642e740918026 0x31342e741d7899a) (w 0x14440eb848309f2 0x18343e041d7806e 0x6bc12787770072 0x15dc04881d7006a)) (q (w 0xfa461c83830196 0x4c0ae815107aa 0x73c0c482a91b2a 0x6f2048c3110556) (w 0xaac0c483250062 0x4c18880c5058e 0x120c2668caa83af 0xdc1fa85110fce))) (q (q (w 0x3a94006831b0786 0x1dac0d886690cda 0x31c4163858903ae 0x73c0488e29018a) (w 0xd846ca8b410026 0xc4415581890552 0x290c23583b08123 0x1bcc27d85a91972)) (q (w 0x75e22280550cde 0xdc04782b30019 0x2d043b58a4503ae 0xaac0c483411b2a) (w 0x3146e6826904ea 0xf9463885770b12 0xaa4009809103ca 0xf9c61c85cf0622)))))) (q (q (q (q (q (w 0xaa404881e504ea 0x78a048c0130622 0x2740ebc1890356 0x398c013424f801a) (w 0x55c26482b3842a 0x4c6388487090a 0x2c2c1f642c78622 0xd4018826903ca)) (q (w 0xfb416181bc8637 0x28a2161c31b03ca 0x242192c46b0b66 0x2dc2c685cf0d2e) (w 0x1a4405b80908707 0x144424140b78706 0x7921dcc4450707 0x9a1e1c1b104d2))) (q (q (w 0x1214264821520f2 0x31c42208071090e 0x23c09e8151001a 0xc440098e1d016e) (w 0x1dc404e408f8d22 0x111416380670ee6 0x1a441e1808f006e 0x23e05b83110026)) (q (w 0x854013826f0585 0x37da161c04b083a 0x2cdc01b824f0886 0x2562127c00b0312) (w 0x10fc01b809d04d2 0x12c1618485087a 0x19c03880b1049e 0x2dc188801300ea)))) (q (q (q (w 0x3e7204ec091011e 0x283c29588bd1f02 0x1d8c65c89a313fa 0x2e9c3d48ebb0b9e) (w 0x146c2658f990676 0x10b42068027104a 0x904242818d054a 0x4dc09e804b0586)) (q (w 0x24c00980331b0e 0x14c6e68095011e 0x2740a88c7100e2 0x37e2025c0b70622) (w 0x5446e6804b0016 0x4c04e8033012a 0x3af2025c08f016e 0x282a047c18906ee))) (q (q (w 0x150a04ec52d0a56 0x3b12058c09d064a 0x12e02580b78d32 0x31c209bcc29004d) (w 0xc44038824f82ae 0x144474d87a88587 0x107424284810d2e 0x9bc05b889e858f)) (q (w 0xb1c0138325831a 0x23c0068377168a 0x32c03380750586 0xf9e00983110096) (w 0x1a43e387d70eed 0x9a421f844106ee 0x54421e803711c2 0x1d4161808f001a))))) (q (q (q (q (w 0x4c18880cb00ce 0x20da034c04b1022 0x32e40c78d2b14ce 0x1a41d68b0b07be) (w 0x11042168377168a 0x10f401b8269087e 0x23c006881102a2 0x32c03380750586)) (q (w 0x1a602580130622 0x3964762818d0481 0x934565418f80a2 0x23840c780691c6e) (w 0x110421e803704d2 0x20440a88b4507ce 0xb0c047800d06ee 0x12c065806700ea))) (q (q (w 0x1842034c0130622 0x10f40c7c60d0072 0x406401343df887e 0x3403483df058e) (w 0xb0c5a28377011e 0xc44065806700ea 0x12c40881510026 0x9047528c7880d3)) (q (w 0x23843b887671d8a 0xb1e0c7800b006e 0xc44025904b0195 0x235401b43df8026) (w 0xb1c1ef43e78312 0x5441f38b450586 0x4c188804b1022 0x2d140c783e71a92)))) (q (q (q (w 0x4c18880cb00ce 0xb1e025881102a2 0x4c16380b71965 0x2c42e98854816f) (w 0x28145138a171cda 0x19c451682c78ef6 0x28b453382c687bf 0x5dc21e800c858f)) (q (w 0x145c0f2889f090e 0xb1c188801304ea 0x1d40298b4507be 0x4c18880cb00ce) (w 0x1a40258811028a 0xfac7608a808837 0x1a643b48c3907c6 0x54418880130836))) (q (q (w 0xf8e01a804b1022 0x9c0c6826f113d 0x1a4422284870a22 0x9a1f5c2c30026) (w 0x340c6843d1d4a 0xb0c0f2889f02ee 0x1d40288ec500ce 0x4c5a283110196)) (q (w 0x9a20dc3eb0096 0xf8c20d826f211e 0x2ee41f580b70586 0x159a1f1c0b70096) (w 0x3e044e343eb9a92 0x14ac51d83d70e0e 0x283c51689a313fa 0xb1c75d87631972))))))) (q (q (q (q (q (q (w 0xcdc265851d0d8a 0x2c2c6d88247004e 0x79427f818d054a 0x5140298d870482) (w 0xdc4708269085a 0x110420685a91362 0x5441f383eb001a 0x1d403480b707c6)) (q (w 0x32c0338b450586 0x12c40880130622 0x91c34c83de848f 0x2d14006840d0b52) (w 0x1a40a2807500a6 0x5441f183e707d6 0x32c03380b71022 0x91e02580130622))) (q (q (w 0xcde34b8699058d 0x149c2648721004d 0xcdc1ebcd87090a 0x1a441e18036866f) (w 0x20440a880130622 0xf5a1efc3e30096 0xf7c19b80511d8a 0xf8c1f383eb048e)) (q (w 0x5140a88069016e 0x2044029807500ce 0x4c0658b450586 0x32028c04b0622) (w 0x14742418069883a 0x1542d440b78026 0x4c76280b7048f 0x15dc0c785830b1a)))) (q (q (q (w 0x1a5c05b42c38b12 0x2f415982c3058e 0x15dc2c185890b1a 0x4c18883e700a2) (w 0x1c8405b80268587 0x227a05bc3110026 0x314134831b054a 0xcde02580130622)) (q (w 0x16341618ec5006e 0x91c16342c380a2 0x1d4c2668482848f 0x7946d882470a3a) (w 0xacc1348ec5031e 0x4c1618067006e 0x160c2c4858d0622 0x792123c0510aee))) (q (q (w 0xb0e188801307f6 0xf42163c2750b9d 0xb0c15283d78756 0x163476282c7113e) (w 0x544062803100a2 0xf7e02580130622 0xc4403881571861 0x3b1404843e38096)) (q (w 0x2dba1f3c0510b1a 0x1dbc15280b70fce 0x794161889f02ee 0xc440098ec5058e) (w 0x91c01a85890b1a 0x2f403383e307be 0x6f20bbc05107ce 0x150a123c1cf07ae))))) (q (q (q (q (w 0x92445f8ad91202 0x283c4fe8a2d0a56 0x1f3c5f682c2858f 0x173c13a82c70ede) (w 0x5dc216846d08d2 0x15dc2c185890b1a 0x1624163417780a2 0xb0a163c5770b06)) (q (w 0x174c45e42c3866e 0x28145138a171cda 0x19c419bca2d0ef6 0x9d4533833687af) (w 0xe43b783d70586 0x16342bb8589058e 0x5dc0a280510b06 0x227c005909a8587))) (q (q (w 0x9d434b8e37016e 0x10b42e783e30622 0x19c028858d0586 0xc440bb8145018a) (w 0x2420bbc04b0026 0xe0a0bbc17700a6 0xb0e20e8037087a 0x1442c68ec502ed)) (q (w 0xc6c12382c282ef 0x14403380bd2136 0x4c0f2817706ee 0x63401381890622) (w 0xc445a083e3113e 0xc445a0424782ee 0x1f1c1d783f0858f 0x1ddc1d582c88637)))) (q (q (q (w 0xb0c06081cf0636 0x19c05e808f001a 0x9bc1348027058e 0x12c1888013048e) (w 0x1442bb85830b1a 0x3b140bb837707c6 0x1e32047c0510b1a 0x1a442c1858900aa)) (q (w 0x340288013011e 0xc4400986911c3a 0x38740348d5f011e 0x23c18880130d22) (w 0x1461f18325004e 0x1a4402880670121 0x13343a94051811e 0x15628e83b90e2a))) (q (q (w 0x19c05b84412135 0x15401b8151018a 0x14413a8eab113e 0xf0c70e8325004e) (w 0x12c1f1808f0d22 0x227a025c3110026 0x9d41888eab1886 0x3f5a028c0130096)) (q (w 0x2c451b405588d6 0x247c46f8055140e 0x24c449789351172 0x38f45228cb90f66) (w 0x15624184ff071a 0x15433584690c65 0x314029807d1caa 0x1f6c3f285830aee)))))) (q (q (q (q (q (w 0x41ec09e83a5075e 0x87411481d107ee 0x54402880210456 0x9d4755889f006e) (w 0x4c18883c30096 0x2f7c001843a80a3 0x22742958d3d0ab2 0x5ec54940558ffe)) (q (w 0x1f61aa8f2080d3 0xa1436c86491195 0x24632386d8811f 0x27f450f85b31459) (w 0x3060428c02816f 0x9a09ec2e31a1d 0xe4c39c41d19ec6 0x91e4c289d11342))) (q (q (w 0x219c705813d13a5 0x261c4a687b71262 0x3f4735413d9376 0x1e6c3cf84b5050b) (w 0x45409781628587 0x123c6fe833a825f 0x33d47c38124858f 0xc9604e8c128637)) (q (w 0xcde4cf8393139d 0xd566a886f71eb5 0x276192809d13ed 0xc961c6833906a9) (w 0xcf419c813915f5 0xee62f28da48707 0x176c5888acf1b49 0xf7e2d9880a87af)))) (q (q (q (w 0x2c941f1cc3d1125 0x2cac1f3c93110e6 0x2cb21f5ca631da2 0xfac4d643e787ce) (w 0x21bc4dc43eb93ba 0xfee4e889a11296 0x24821f5c3eb12a9 0xe450f40f181e2)) (q (w 0x153a220ca450837 0x36ac58344438afa 0x117e09f80cc888f 0x24d21bcc4cd06f1) (w 0xe44cf44699a12 0x11ae2ed85d3135e 0x168c07c84dd092d 0x1fc2236c0030076))) (q (q (w 0x150425f8cd9011e 0x1ab42d1408f95b2 0x18c01e803b1196 0x232420986d9011e) (w 0x2b642968541097e 0xe00184188827 0xa5c04780911195 0x23e4209800300c6)) (q (w 0x1ff400f882d112e 0x86408384bf101e 0x14b45af879b0a82 0x406a001c91f15b2) (w 0x161c07b4063860a 0x13e4243408f8fc6 0x361c65986348123 0xa5e49887b8820f))))) (q (q (q (q (w 0x2862209cb9d1961 0x31fc71b43eb87d6 0xcc0188d870e9a 0x4c61c83170922) (w 0x35742cf44718b0a 0x1e5223bcc2b08eb 0x220c3f18d910612 0x121634985ba8903)) (q (w 0xe4c166828100f9 0x12162c384848923 0xf84251cb8f1b95 0x67c1678281010a) (w 0x12b634a8ae287c3 0x12fe2968b911b81 0x2b21f3c5db07cd 0x11c2056c4590eb6))) (q (q (w 0x355a22cc6930eca 0x2f5226ac0851b7a 0x198226eccc50bca 0x1d7447544e197b6) (w 0x1a5c60844f19262 0x1a5c243450784ea 0x12f42a045158a42 0x146e2ea8d80897b)) (q (w 0x149e56b888f15b5 0x158e1b68e7b14f5 0x3cc47383c10675 0x8245478dd28acb) (w 0x1f0c3b485650062 0xa9c0bc821d0fae 0x1cec18c80670ac6 0xdb418782a900e2)))) (q (q (q (w 0x1e9a033c36d0f4e 0x1334532456386da 0x152a2b2c54b0a9e 0x1e240ff84cd0f0e) (w 0x7fe2b18dd306da 0x152a2b3c0770a9d 0x13545174577899a 0x168e50889ff134a)) (q (w 0x293a2d3c7890ac5 0x25322d1c94f0b46 0x10c462c44d589aa 0x10c626a899f0b66) (w 0x266c4f786f909b9 0x10c621889f91406 0x282451583df12ad 0x2745168431135e))) (q (q (w 0x1d9c50785a31972 0x1da41c683190eca 0xaa4029807b0676 0xdb40ff8d9d0b4e) (w 0x1f4c3e187d500ce 0xd41e040678ac6 0xf7e20f854a83ff 0x10c601385770f51)) (q (w 0x135632686e31219 0xc2426a87890f49 0x34760818b054e 0x1dc218806f07be) (w 0x21321efc7630a9e 0x1f8c3ca443190e6 0x34b44ce44d58612 0x17945e64563935e))))))))) (q (q (q (q (q (q (q (q (w 0xc4457b45a38a5a 0x1ebc11e87b28b4f 0x31645678cc48b77 0x162400985148b93) (w 0x172e10d82788a2b 0x27544d2886f129d 0x14842ca45cf937a 0x289a2ecc63b0c72)) (q (w 0x32022eeca050b72 0x17a634a85850ed2 0x1b743a984c30d81 0x13342a944c38e16) (w 0x309c48d45f59b2a 0x270c50b85e50a66 0x29844a98a271356 0x32a410a81d08c03))) (q (q (w 0x404c2cb4603860a 0x99c3bd46058eca 0x23244548d9284cf 0x11445f86fd0ffe) (w 0x17942998cc509ba 0x289c4d58a17010a 0x99c52c89f112a6 0x26bc16f877e808b)) (q (w 0x3440228a6112ae 0x1b2410383a50676 0x12bc3b986671a66 0x1dac352811b07f2) (w 0x112401b86050dd2 0x103c22580170786 0xaa403782a70312 0x1cec263878d0a96)))) (q (q (q (w 0x1d9430184cd060a 0x624006840f0cca 0xc1415482a700de 0x11630184cd098e) (w 0x3d4c103c2670c01 0x1a2c05543f98ed6 0x5c3b9876507f2 0x17d42258075054a)) (q (w 0xc14006878d081e 0xd8430184cd098e 0x9d40ef40ab808a 0x11bc33743f98d16) (w 0x1dc4103869103c6 0x152c3b58f530ee6 0xfe437486bb0eca 0x6241558ddd02fa))) (q (q (w 0x1141b080ab035a 0x13347f584c7060a 0x238c2cb40458c06 0xc141bb873b0d1e) (w 0x55471683f08157 0x1d945f4417d8fba 0x2ac1e1803702fa 0x152c00b84490896)) (q (w 0x624006878d081e 0x1141bb82a70e76 0x133426384cb1fd6 0x1dfa022c3050c06) (w 0xb7c4d740ab9c06 0xe9419c417d92ae 0xaae2dc8a1e840f 0x28b21bbcb3f143d))))) (q (q (q (q (w 0x11fa1e1ca451a32 0x190c6894449883e 0x11be3f2905a8897 0x132e4d0891b1371) (w 0x2d822fac2050679 0x150420b805d00ae 0x2cfa02bc52d167e 0x271a02ece3f1626)) (q (w 0x277c4d7897517de 0x17545d54601949e 0x181e66587b88c0b 0x167c06c840719b9) (w 0x182626988a4880f 0xf02305c6f91a59 0x183619e83390272 0x1e6c5af82850b41))) (q (q (w 0x247c4648a43082e 0x14b446e88db1172 0xcc01a83be850b 0x7fe01981fe877f) (w 0x22aa308ce5f07a1 0x17fc01b40e581ca 0x18ae1878a9a8c53 0x18a227dc4fb031d)) (q (w 0x1ac00646298bfa 0x1c417a82a880d7 0x18ce2e9885a8c5f 0x2e1a323c7d51115) (w 0x192604282db177a 0x102a234c4691b01 0x162431f44f589ea 0x3ca413c464b82ba)))) (q (q (q (w 0xfd213cc3ed1dfa 0xfda328c26d075a 0x28ea332c15d0fca 0x5ac50f44318862) (w 0x28442f28a2082d7 0x19a63e987a28ccf 0x288a335c30d0551 0x269c4eb8a311b82)) (q (w 0x28bc6e08a208cdb 0x19b437f89d51af2 0x32e43b487650f72 0x212a336c7630ece) (w 0x19b4522467384fa 0x34d400588b68cf3 0x154c3c78585002e 0x19ee3b2854f0b02))) (q (q (w 0x2c141bd834106a1 0xb404e876110da 0x19ec3b28ebb0ece 0x382c37387a717c2) (w 0x358c3b18e810ed2 0x19fe33486db0fa6 0xd5433f86470cf1 0x212c4988b0506f6)) (q (w 0x3aec3b3802d013a 0x1e9c5f0867b0eca 0x3a043b48e0b0dce 0x1b6c3e98d630ec6) (w 0x139c06e46478cd2 0x21e447486010cda 0x212c3b088cb1262 0xd543b3802d013a)))))) (q (q (q (q (q (w 0x382c3b28ebb0ec6 0x3b5c33646018ed2 0x15f42c2834f0536 0x1804810854f0b02) (w 0x1d943b4876706aa 0x3a046b186db0ec6 0x1e9c08a8be106f6 0x191c3348b050fa6)) (q (w 0xcc01887288537 0x287c29689fc86f7 0x12fe2d984be8c03 0x20a323c8bf0181) (w 0xa6c34387d32042 0x10cc37690708cd3 0x283c4d189d31476 0x1a543e9896b1376))) (q (q (w 0x27a4307829b0d0e 0x183e3b3829b0d26 0xe5c65b887516e1 0x39dc68189bb147a) (w 0x22b46668d468cdb 0x287c34989e910ee 0xb3c3368a2d0cd2 0x28ec34a896b033e)) (q (w 0x19a614d86710d0e 0xae41cb87a11375 0x25ac167819f0cd2 0xa6c3438a3b0d2a) (w 0x261c13e89a31bde 0xf6c510429b8c1e 0x27944b38949133e 0x183e3af875b0a66)))) (q (q (q (w 0xa6e41187690535 0x19a64b385e512e9 0x19b65e2902312f5 0x1eba33ccfa31499) (w 0x2a544a6467ba126 0x1a061cb8ca28cff 0x2daa0e0c2e10381 0x9340dd46918df2)) (q (w 0x2a841dd8426849b 0xc6422787a70b0a 0x109e3b38bd88777 0x109a34dc69912d5) (w 0x1e8407381630ed2 0x2d41dd87d501da 0x152c7548d910166 0xb12059c54f00ce))) (q (q (w 0x17447dd89311726 0x1d9c61685e10b52 0x1d940598769121a 0x39c0768d9102c6) (w 0xe42a5854f1d52 0x1f543d080670536 0xeec3c380af0776 0x2ce51e829b147e)) (q (w 0x2f947d987870a9d 0xa941c040b58166 0x2f920b1c1170452 0x2d42a580b30f0e) (w 0x27d42858a4e8167 0x2ce0598318816b 0xb1622190411889 0xeee4d0846b1339))))) (q (q (q (q (w 0x24f44bb82e3132d 0x1c5c33744278cda 0x142e0598a4288d7 0x283c52285db1f75) (w 0x1e7448e8ad70ece 0x2cc7838a2d0a16 0x19b61a080390eca 0x2e4c166801303a9)) (q (w 0x894491812503ce 0xe2c3ce8281062e 0x45c4c38d911216 0x12043b489a30ece) (w 0x3c1c1a080531d52 0x311403c84430eca 0x19b42be80b30dd2 0x2cdc01b41258632))) (q (q (w 0x10842f98017001a 0x406c1b58fb70846 0x4947d0830d054a 0x3ecc75480ed009a) (w 0x19b462280790886 0x290c05986e90632 0x4c79841258166 0x7562f08be309d2)) (q (w 0x29141c5c4291e29 0x290c0ea85a90ba2 0x110c2be8f071b22 0x2cc01c89a30fc6) (w 0x75618c8c451d52 0x3b0443584210019 0x3aa402681d51ec6 0x31143ca87691f66)))) (q (q (q (w 0x49418c857d0886 0x1bc578800c83ab 0x3b043c382a90c06 0x13a62a482a880df) (w 0x14a47998fb10b59 0x9c24e81f51926 0x3fac2a98c8b001a 0x1ba4120818d09d2)) (q (w 0x1bc3f641f5802e 0xe4059831903aa 0x16040fa406f824a 0x1bc3ca87690b0a) (w 0xc640ea81251d82 0x2ba037c0b30eca 0x2d452e4125880a 0xe442f40b594ae))) (q (q (w 0x61e0c381e683eb 0x3644006826f0026 0x3aa420f8a65009a 0x1fb42a5854f0846) (w 0x1d9c0fa85810f2a 0x754059806f0072 0x274a037c3190eca 0xfac5078085024a)) (q (w 0x25341898f070ece 0x268c1868987062e 0x2cc01c806f0602 0x1bc18b830d058a) (w 0x24ac524406f8632 0x2d479789e9088e 0x351c05acf071d76 0xe40598c45145a))))))) (q (q (q (q (q (q (w 0x1bc338869900f2 0x1d9418c80b30dd2 0x17a401a83d880df 0x233c3f082750b02) (w 0x28e2092c6950626 0xc3416241d59aaa 0x1f7c3ca8319062e 0x1bc34a83190afa)) (q (w 0x7560ea8a2e83eb 0x153c754842314c9 0xdd41f642418a96 0x2fec2dd884084df) (w 0x2b5c57c88db17fa 0x176c45a8ad91172 0x153c0398d8c858b 0x2a42180c5850166))) (q (q (w 0x16842cf80fb07fa 0x4a60948d3887b3 0xfda0dec1bd04f5 0xd8458d826309d6) (w 0x243c69a86c084f7 0x13a62db8604880b 0x3baa202c5e10809 0x1d9c09844eb80ea)) (q (w 0x117c44d41318032 0x1d9c18a815d092a 0x179426c8c5888bf 0xadc11d8bde89b3) (w 0x2c1c32f85e70086 0x23a47dc85e30aba 0x1d74219852d117e 0x40c085861c8477)))) (q (q (q (w 0x42e1828f628207 0x3c9215bc75f0a85 0x109c498831b10e6 0xc6e7cb8beb06aa) (w 0x19e2213cf3f1e49 0x14a65268907172e 0x250a2a4ceaf13fd 0x26642ad8b59010a)) (q (w 0xea4531455da086 0x178e2dc8aee8753 0x43608a810d0be9 0x9ba08ac01314ed) (w 0x16cc440426f860a 0x25e00380968bcf 0x3ca003c00701e5 0x13400640098012))) (q (q (w 0x36071800c809b 0xb2071ce4f0165 0xa1c367402d8072 0x99e3bc826681e7) (w 0x11622fac039175d 0x176c6f244598132 0x15762aa855c8c0b 0x2c2336c7ab1849)) (q (w 0x1eac23c40b18a7a 0x11c65bc847088f3 0x96a094c2cd0251 0x55431d425b8bb6) (w 0x2b640018b3e8cf3 0x36401584968007 0x14b42d0859f08da 0x106461d850e8057))))) (q (q (q (q (w 0x1a7608b8a8e88db 0xbee0ae82fb07e9 0xb8414083930669 0x1d7432c82bc866b) (w 0x1a8e13f80828cb3 0x8940f380130bc1 0x2a3c0b1838100f2 0xc042a5854f172a)) (q (w 0x16147ca83170166 0x1e9c1bc87a282c7 0x79e3ea857d0a96 0x233c5bc801908bd) (w 0x16146eb43018afa 0xcd637c833486f3 0x2e7a1c0c5b30c65 0x18ce33b8aaf0eba))) (q (q (w 0x1ab60ae87e50b4d 0xe562f583950f65 0x35f43a987e51969 0x1d3a2f5c68b04ea) (w 0x1f0235dc6890a2e 0x9cc01346c58c52 0x8541f883ef02b6 0xb6c4a646cd8fca)) (q (w 0xbc45208cd512d6 0x283a367c96b129a 0x33545204447888e 0x274c17682d50dcf) (w 0x331c83346ed92d6 0x1bfe3b48a408def 0x261c16782e90dcd 0x22b437b46e792d6)))) (q (q (q (w 0x8ea383c09d1156 0x2ae45078a3b15b2 0x1c1c14389bb06c2 0x117a11dc7650106) (w 0x16e411d871b8b16 0x4c44fe8083143e 0x3aec1a787691346 0x1d943b3801913d2)) (q (w 0x27c1658f0716f2 0x1b9c52186ed0d9e 0x4ae2f7812a8477 0x1dea2f7c5891ac1) (w 0x8ec52086cf9cde 0x290416e89a30ee6 0x28b211dc96b0476 0x1b4c54c42dd8b6e))) (q (q (w 0x1c0451e46e7947a 0xa4c0d281748ddb 0x4ac4298b6d0532 0x203c676835f073e) (w 0x8ec0df86e70496 0x1b441e382190f2e 0x1dcc60680aa82eb 0x244c4dd898713fa)) (q (w 0x274c0ba881518be 0x28ec1e386ab0d4e 0x1dec3cf86b3147a 0x237c45c8b25123e) (w 0x1dfc22a88dd11b6 0x1ebc37687b30b76 0x1d4a0baca2d1d7e 0x19c44e981a584ea)))))) (q (q (q (q (q (w 0x187427f83c90ef6 0x1ebc37981750c36 0x28b448a86cb0f66 0x1e5c3bf823b1d7e) (w 0x1ff4053825c82eb 0x8641e681030abe 0x141430d861d08b6 0x247c46f877b0f3e)) (q (w 0x24c44978935164a 0x1dfc75f8a2d02ea 0x5c5a880aa814f 0x2db40f68b6282eb) (w 0x116c37385590eb6 0x1c0c0a686210bbe 0x7c454880f068e 0x7e36987fd1092))) (q (q (w 0x6640d982c11345 0x10b42ad866f0ebe 0x18842308121023e 0x46c38b875309fe) (w 0x5d404f8011003e 0x245436589d304ea 0x1dfc11d81bf0596 0x228443985b70982)) (q (w 0x28ec338892f11e6 0x11543cb877b0d66 0x2c941a385c101d6 0x28f4125880d0da6) (w 0x171c75f893511be 0x465168931014e 0xb6400fc7731345 0x1dec3598a3b0022)))) (q (q (q (w 0x7a008c77f08aa 0x1ebc407870317f6 0x3afc05380110b8e 0x28f436886d3145a) (w 0x7e22a86b31476 0x274a075d08d0eb1 0x6241fc411f859a 0xdc13687508243)) (q (w 0x1f9438b8cad0e2e 0x8ec5c4896a829b 0x14844f487e51afa 0x1b2c48a87651482) (w 0x2bc66341758f2e 0x124466a40af8bb6 0x14c4c3837913a6 0x152c2a78d8900f2))) (q (q (w 0x24543658bd70b0a 0x6ce01c8a45129a 0x29f4125825714fd 0xa2c3f980890fee) (w 0x10d445d819b057e 0x2c0c4e98465086e 0x25ac06e819f15ba 0x3aec51e89150476)) (q (w 0x283c3cb89a31476 0x6cc28083b08337 0x2c0c50f80890346 0x27a42198db90c0a) (w 0x66c467845908ca 0x2c945c988df1012 0x24c449a893710e6 0x1b4c5168ec716ea))))) (q (q (q (q (w 0x28ec2c2809f147a 0x424c52287691346 0x283c48a87650ec6 0x3f3c3ca419b8ece) (w 0x66c3ef80990602 0x1d943b48763148a 0x283a0cdc9150b0a 0x21cc5c9824b0662)) (q (w 0x24c449783590ece 0x274c2328cc91b8e 0x16e475d823b147a 0x66c4fe8083143e) (w 0x1e5c4d1819f1482 0x6ce5e38a3b12d6 0x27a41a785a31a8d 0x24545e381b316f2))) (q (q (w 0x20c50f8ebb13fa 0x37bc51d8a410336 0x5bc33141b39482 0x2fdc2cf83d90d52) (w 0xf456c88c911da 0x1c1c45e88bf1186 0x14ac2198a1f0dee 0x27f404189e9015e)) (q (w 0x16345168bd7141e 0x1b4c2c585790b0a 0x28ec75d8a3d0da2 0x2be2dc8002807b) (w 0x274c4d184650251 0xc5418789871bde 0x28ec4d181b3033e 0x24ba094c96b1482)))) (q (q (q (w 0x291450f8dc10006 0x1f244fe808317ae 0x14bc4e98a2d0336 0x4a44678099062e) (w 0x1cac01e87691346 0xf63bc809f122a 0x8cc73741298eca 0x13e43a7416f8ce2)) (q (w 0x1a4c2908485019e 0x1d9c50783e113d2 0x28ec3f086cb130e 0x25ac3b489a3129a) (w 0x24542be88cf002a 0x1d7c0e6419b807a 0x2144f483db0866 0x13545078cf30ce2))) (q (q (w 0x67c0cd87670612 0x15f44d188cf12d6 0x28ec75d89150ed2 0x15a0cdc03d129a) (w 0x39445f828915b2 0x33542dc808516ce 0x283c67989e90866 0x28f436987670612)) (q (w 0x253451d8ebb122a 0x180450f89fd007a 0x2cfa02bc19b0106 0x1da413e8827116a) (w 0x180402b898700be 0x66c4fe8083143e 0x1d9475d803d129a 0x17e094894c80af)))))))) (q (q (q (q (q (q (w 0x1ca2072c03d1299 0x492094c75109de 0x2dd20cdc31903ea 0x28b45228011178e) (w 0x12c30841b3941e 0x145c0d58617006e 0x6cc4f4889f1c6e 0x1d4c52082f90eea)) (q (w 0x66c76281290fca 0x1b2c13a803911c2 0x40e401341ed922a 0x261c10a88250216) (w 0x147428b861716ba 0xbe448a81b313d2 0x1f940f68775129a 0x290476281290ea6))) (q (q (w 0x9d401c86cb0336 0x3d02085c8e1122a 0x3fd43a941b38f9e 0x7b648a82750d96) (w 0x9d480987e501d5 0x2ce478e89d3003e 0x268c48a86cb0efe 0x1d4a00fc68512d6)) (q (w 0x16ec37340eb87ba 0x92e3688a3c8467 0x1a2c11d86710ef9 0x283a12bc797122a) (w 0x316c119425d8ee2 0x3b454442338496 0xdc0c781008533 0x442e382328203)))) (q (q (q (w 0x291475f8a2d014e 0x145c0d281b68467 0x134411989e91cca 0x1dc45078101006a) (w 0x1dcc4d183610672 0x245412b814d0e2e 0x268a080c0390d96 0x4042c841a58c4a)) (q (w 0x3ac35d41018ee6 0x283c11989e90a2e 0xe8c01b84d10ee2 0x1c5c3b989a30202) (w 0x1b2c48a8257029a 0x12c4a640eb8072 0x261c4f4823b05be 0x2cd40d280110efe))) (q (q (w 0x1e5c5228a2d1346 0x4064dd801184ba 0x5343b9803901d6 0x3ae365891504ae) (w 0x95c0a687ab0021 0x463b986cb122a 0x30344f4828513f9 0x6c44a689871c6e)) (q (w 0xb2c11d82df05a6 0x1d4c27f8de90efe 0xf143b989a304da 0x3ac50f85d50b6e) (w 0x1dac52280111376 0x95c0a68a2d0f2e 0x8ce48a87170d96 0x1d4c0f683dd036d))))) (q (q (q (q (w 0xd8428b86bb1cca 0x694053898713d2 0x8cc01b8771141e 0x1dac52280111376) (w 0x28b40758a1f0b6e 0x24543658717029a 0x27f2008c2570ee6 0x236c5078ce90006)) (q (w 0x27a46f484c9014e 0x1d4c02884ff0a46 0xb4c13a894d130e 0x16dc3bf823b05be) (w 0x268c48a872b0d96 0xcc12b87970ee6 0xcea001c6150022 0x1642053c3a501da))) (q (q (w 0x287c08083a50532 0x443b987ab0006 0x8ec3bf40038c2a 0xc52287cf1afa) (w 0x95c48a86cb0f2e 0x1f940ba874e8007 0x24543658003145a 0x7c12e400384ae)) (q (w 0x4412b87730ef6 0x24540018713148a 0x27a4028894c8007 0x1dfc001823b05be) (w 0xcc12b87731346 0xe3cb89150022 0x464e987730175 0x1d9452040038006)))) (q (q (q (w 0x14640d940038006 0x1460018bfe803f 0x38ba075c0031475 0x9d439a81018a42) (w 0x24543f280eb0d96 0x53411d81b4829b 0x4020a6c0030f2e 0xda080c7e504ea)) (q (w 0x20041f741758cf2 0x145c30d8be711b6 0x5bc165827509fe 0x174c3bd877f1cde) (w 0x287c2db876d141e 0x245436580390f9e 0x5be0a68a2d0006 0x35f4094825107e9))) (q (q (w 0x5dc78e412984ea 0x135c0f741b38156 0x26ec3af8b6d086e 0x1fc1b2855b0abe) (w 0x1d0408586171f8e 0x147431081450252 0x245436584ff0a2e 0x21f459282cb0ce2)) (q (w 0x24c40d9893511be 0x287c0018e6f0efe 0x171c3fa880f0b6e 0x3084497891f0f3e) (w 0x5bc3cb8a451d7e 0x1b4c125814d145a 0x2382085c0eb147a 0x1ca2094c8631316)))))) (q (q (q (w 0xdec27d812920fa 0x16dc50f810b0ea6 0x19c42aa86cb0f3e 0x24bc48f891504ea) (w 0x3afc51e8c210366 0x5bc5228a2d0efe 0xc0a68e6f01d6 0x134430b410b8f2e)) (q (w 0x51445883ed0a1e 0x40c682861d0fea 0x6cc08583410f32 0x1dfc49a82cb11be) (w 0x9d451e86d31842 0x92c48a872b1cde 0x28b422a80eb0006 0x1e5c0b78a451d7e))) (w 0x40e6b9877b029a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,128658363621485),(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(8,15503720569),(13,1008898684031033397),(14,1080933733517140009),(15,77077913394049358902075568),(21,258938084672289295428763177134649706772803397490016277),(22,1121522765751042260),(23,1315105519970877477),(28,2089179),(30,9187532517474267275373),(32,1270064574820999191),(34,8744797139563191902377),(36,9150269673678358126647),(37,905329640121639065),(38,106663500800149),(39,117659959255191),(40,1053952272357073005),(42,465523227511552005697920345700783280603160),(43,9187532514728172560493),(45,93091900048575593386844185),(46,563009333156814868),(47,1121524958465204248),(49,869297544567824553),(51,139104932552885),(52,8670879544034544943271),(53,873797844385112213),(54,846820508370933181112338088030),(55,1121528264315855017),(60,129758010237125),(61,116558635663509),(62,314474551308705530535108558868),(64,1342130966160039973),(65,136904634491092),(69,12654718649889257062408),(71,1121520015763841193),(72,72241877984116177035141256),(75,963859941059395735),(76,1121528813467279513),(78,119861130461267),(80,819747499278868537),(81,1080956278068961333),(83,986394433884217503),(84,77380587588830130530107572),(85,12215058553),(86,31133049917344037327937561),(87,15385147569005946118168),(88,841875397305817555964311281684),(89,139104932937947),(90,5152356033651507408383269975892055),(91,123159933780061),(93,12214804545),(96,12618009845614806229017),(103,5050894465009030978569448900337857),(105,27505866598602031528951835),(106,9445746396066469241033),(110,108207347321663501165199458),(112,12886392953),(113,139104932815041),(114,9187532517472388096024),(116,873801142920011931),(117,128651249950822),(119,126457259958377),(120,58035302350022579898269788),(121,93696436884974090198638617),(123,9445854480807251943593),(124,12765570287955625025562),(128,8892393616748611903657),(129,70729576907868779746107501),(130,126941897095516477280682037),(131,5192871332234592680547577583181960),(134,1058448727709327517),(138,65289410674559257953902742),(142,93090424327064095132295193),(143,105556941922357),(144,596756921522908011636685324451),(145,767561212363858469187100270645),(146,616566986126437288467179774121),(149,14094852773211485650975),(150,8892344072205176938656),(151,1008911882332151963),(152,75263491484806059574755481),(154,75264524610566623800852552),(155,61662338058802992224895112),(158,39881505303181512922935399828704444436),(161,77379554476576515619668126),(164,96717644530288698296041501),(165,105561236906039),(167,9371999958214516793416),(177,5132066190059984538305297040875673),(178,105565331071033),(179,1058467972921122988),(181,119861129764959),(182,9445818456959042117839),(185,14497259541),(186,77379554490082916790968494),(187,76170813043325184521871513),(189,102266125508775),(190,9371765728147974070329),(192,93095258063065998715953202),(193,16643850296),(195,70124486732196270763696264),(199,1008928926440472734),(201,140754468823227),(203,129758144454851),(205,616566986126455306164626792617),(206,13208364209916566904867),(210,12214804533),(211,1720444883556851791),(212,17114333305),(217,623991300450919912152926986297),(218,126455112474680),(222,338961118958580175856539915184458863755400),(224,314474552304843220764550643753),(225,75263934175139728844816520),(226,13208377722364716572713),(227,15532428756830967447572),(228,9187518980837935972488),(229,9408924974309583626430),(230,257522661627167870579594543126),(232,7527118359970660556956),(234,9371999958216127406176),(235,70124486763725866201800840),(236,83568588398613),(243,1139547610023633089),(245,1342132618984276011),(248,77378779596215884843425952),(250,1121524965176991913),(251,1085496716369977517),(253,1071986469458256035),(255,1144028117692047542),(259,869298094726267039),(263,37782289553216984526004249),(265,792374714829109685930913316909),(266,112163139592373),(271,76171108344352201986490524),(280,139104932954337),(282,77379554463061318086918296),(284,1144037462735388731),(285,1135035760232996921),(288,8634062633576015929516),(289,17113751617),(290,633898146602654634422681567400),(291,767590531287203668072459927574),(292,12618716983882350755910),(293,128651249950797),(294,1035932929870856359),(295,534850852614991881575043637396),(297,139654084771951),(300,71032472549158379721228440),(301,1030041376804047412645115732055),(303,111225787599531549472956457),(305,9445854468161928601775),(306,76776087785534670671364308),(307,16107765881),(311,58337681374402168229200029),(315,7084405511049885106344),(316,594269556538388465365521072288),(317,5192913425217062210271895998496928),(318,12215287859),(319,136903493329049),(327,1032497610029993780726429556818),(331,1891581669866717246),(333,16980582641),(337,10201538613),(341,119855156797525),(345,61662338072320388378099860),(347,1531274456545517588),(353,940872212183290680807919091739),(354,56660919495866032511732108542041579544),(355,76169411041232688092758165),(366,123153691680859),(371,819738698890780713),(379,38387342839918694645800982),(381,77379554359468630448930969),(382,52178243255081260601996605983754985491),(384,75264524615081221229559961),(385,29622150960302523693850649),(389,846776247090618516),(397,1557204060232087499485185015734133180981764370136656420884),(399,1135030266031145053),(401,12618257545243579269175),(402,9371810783939215573055),(409,1085498367852109997),(410,38387564200831634094071849),(411,8043645207329901330495),(420,11363613216609780801565),(422,11585118262331840045098),(423,126457260343401),(424,93095110394604895396364348),(426,1144019870952112191),(433,130306356609221),(434,112163139592379),(435,140754468479163),(436,11437945196087818256446),(437,112162871140533),(439,139103993028781),(443,1531343728462700564),(444,9187564043775197585561),(446,139101912670389),(447,140754468823221),(448,34155954870291655826251849),(449,76775607953990680858509482),(450,14228742341),(451,76171182144862937220243660),(452,77378373754329416634458265),(453,58035080741394615225794615),(455,52177918696913520918137652931182428178),(458,1720444882751332383),(468,9372081002115880681535),(472,4686036005155095937084),(474,1711436585461522509),(475,140201558532283),(476,12618144953603627589702),(477,1008923976489754678),(478,8560262138234816569415),(479,1144028117692047546),(481,139653010899039),(485,14316384837784073576507),(488,58337681405927365620785305),(491,4685909891720541683774),(495,42041886280965782456978485365628641383),(496,31133049917338539635580953),(497,846844683308116622712357969945),(499,4685909891719199383577),(501,628949710548714122194229330044),(509,767590531287221683572158758999),(513,11363640238757300838436),(514,76171182144862936817533125),(515,3858163686783393652603380487028206988073066514),(517,119860593516741),(521,37782916652443498103365680),(522,29017651170518961221894172),(523,12544348966810664149065),(525,2089050),(530,14020088508102268690485),(531,6288170963596212021014376286773372),(532,105561639608375),(533,7084306412612870471737),(535,792320012116377257676477235225),(536,15533194443543337681064),(540,14020088499305101877301),(544,1032282),(545,136904298897556),(547,529876724267667649341896269897),(548,70125667490469417988964547),(549,1878057675569782834),(550,963885232645791938),(551,9445872513348911431893),(555,5152356033651359663286203113078910),(559,75263934278727470022860936),(561,8191340774156578226328),(562,105565331120191),(563,8707786551778684231817),(564,38386973864503723826880571),(565,8892375605648435757214),(566,33852911673072115048292418),(567,8892344075503913148573),(568,338961285152716278373193213731963214831769),(570,856726446942210879352182890578),(571,63145348102836855144763810702722555986),(572,4868347815329626705044703030247484),(573,41875225656872440087137695958712680510),(576,75264192573689543724851349),(578,9187564039926101622920),(582,8486367065098930667583),(583,104466155413658),(584,4686035980413466746900),(586,616562149537548458132774264968),(593,12654718666384012001302),(598,9187564022331767832712),(604,141574580437447699102003404632338670469138),(605,32946217245302501107204124),(606,871612549930666696256699121741),(607,38386973850989075848765495),(609,8892389116999288594608),(613,115460680752311702836215902),(615,39881545962095649261783236684061122696),(618,9187523507530461880501),(620,38387195211919061015928894),(622,572017631923200022),(624,272378244514546306219749457958),(625,114859537981652103437107245),(626,1540292101295194191),(627,9445854494552757969056),(628,4686036005156035502171),(629,959367338091905177),(630,14094370921041806483550),(631,9445818463007429746864),(632,115758705980227949366239273),(634,131406270914757),(643,8892402623947866644649),(645,136904902926460),(646,1035945575865442501),(650,8892344063958369771673),(653,14093884482799194873915),(658,100063678767145),(659,1022595298862900288690424864850),(660,5111761500859396944701738441498748),(664,100066833408057),(668,218259165700130),(676,9298194960924904570973),(678,959377234703098004),(686,846820507485345317393741307986),(689,115461787683056913834795062),(690,1067471873238204571),(691,118761551470749),(695,118211795656857),(697,9445746397715535241369),(699,130306625151181),(712,12215287929),(723,77380144655278988214927513),(733,210015244501039),(737,12986944728738130567197),(738,14316384837784073674811),(740,572007186294095894),(741,1080961229026320552),(743,767592344675951105515920867415),(748,5192910949640395843678202617921688),(750,9150566961835326505053),(752,13624737989),(753,314474552268048828301742350361),(755,106389051217826065483833375),(756,41377109999037996752905982617736036521),(757,596759038729724008855957414057),(758,1720444883556819023),(759,8892344063958034153625),(762,8855500134100697309386),(768,14631469139),(769,959378883769442473),(770,4685909891719534985238),(771,115461787800120267106926654),(772,10441334571815429300290),(773,14093884491596093415511),(774,76773873942032803559751850),(775,569518311907961300728798699603),(779,113262651236535),(780,14093884488297558581335),(783,38387453493361539474391072),(787,72846562344933715607232688),(788,140202833862830),(789,1121499673456255129),(790,72846451614928575923609761),(791,846777347407585433),(793,7261870195087868099257893942386729),(795,126457260343417),(803,15348127968523819868185),(804,314465182945350330044173852697),(805,9445746390018148540569),(808,77380661380287484470354080),(810,115457101710117002365558855),(812,93695551495308344738373654),(813,886468435344661454830715985993),(818,72846082535912671599263897),(819,8486484176281428344927),(820,9371927866528571777064),(821,1121499673456353428),(822,115461271246285946395549790),(825,1896115510761504850),(829,14094456515277746069598),(831,12544470567849095217205),(832,38388006895682099278700597),(833,1080990367829262441),(840,314470925933212747048526692390),(845,136904835670056),(846,1139541013624758421),(849,1121522765750771865),(854,8892344059559786389657),(856,123709756498079),(857,109959283810407),(858,4746653364357473065933447602438238),(859,126945918981154590035501109),(866,9445881514501254660270),(870,72846082585455016682127541),(871,15436415097),(880,4686036004055584063548),(883,579393721339162456438645964828),(884,138554573168874),(885,1071985916682657962),(890,6287861445035046257876058168025141),(893,140754468511931),(895,1499256),(898,1540284404982276166),(900,33854018603831621241389086),(907,132507192058014),(909,9187491964738602213512),(910,1062978720179380399),(913,2089080),(921,75264524574546076341141640),(923,17114398841),(924,11437274093764252966934),(925,959370087072440473),(930,463922444504686642),(933,1035933479626285158),(976,139104932602043),(982,1711436585461260333),(986,14093884489946221781051),(997,14314907603774008893458),(1004,139104395993269),(1013,918840439003709588),(1015,3800475159739217780754),(1016,213859441066002),(1019,218257487577106),(1020,220456510832658),(1021,222655534088210),(1022,220457182003228),(1027,187475121897532),(1028,3547457),(1031,213310356422684),(1033,217708402933788),(1035,222656205258780),(1036,129661352860747545828737094),(1038,9445602264933326889115),(1039,217708537167902),(1042,72844901930781155104465056),(1045,3252501),(1049,1144028117624897718),(1052,38388007003771790749769793),(1053,1585355586030780508),(1054,3186971),(1055,3219739),(1059,849282484215757500041359171666),(1061,231453774987314),(1063,767595368392479715489584840816),(1067,1711436584052072507),(1068,3186987),(1070,1346600480524247074),(1073,72846340826355751168843929),(1074,3416373),(1075,3449141),(1076,554662426678488025538321612936),(1078,3547445),(1079,11437373174605591011353),(1081,3449143),(1084,3547447),(1085,115461049885357061880930398),(1086,3416379),(1089,1121523865665151129),(1092,117656267792479),(1094,140204713058539),(1095,3383643),(1096,2679109),(1100,13208377722364716834889),(1105,32039412254177979615510556),(1109,235302065684530),(1111,2761035),(1113,873787398487720084),(1116,3449173),(1120,1896067126008627222),(1122,3514715),(1124,3416411),(1125,229254751731762),(1127,1121528812863496361),(1128,130857655943341),(1132,2892123),(1135,3514721),(1138,9187347842952517140628),(1139,103366643802266),(1142,3481959),(1150,106389641527147773230243913),(1153,71939609532131683140452521),(1154,3481969),(1156,9298240007917838893258),(1158,76775645036653102706901160),(1159,76171182144862936817508547),(1162,131957099831405),(1164,76775645059171102991573206),(1165,1720444882952609847),(1167,3416445),(1212,9298240007367009075354),(1271,7896161310237211942935),(1320,932356736383549611),(1330,112161730027669),(1331,136355549855849),(1336,846820508001606425990513991702),(1337,8121098343),(1338,972894630655205529),(1342,215509513912350),(1345,986402131136774339),(1346,1711436585125814325),(1347,1720444884026351671),(1348,869299194237984922),(1349,9371999958215322099796),(1361,93090424327064095132254233),(1362,3137877),(1363,869299194237984938),(1366,15975132599651529965590),(1367,93695551328666912121307177),(1368,93694961032856553415655449),(1370,120409342337178),(1371,986391685037809818),(1378,1071985917487964323),(1380,3615985224646505578546),(1384,1544804498559189054),(1386,1711436584387829820),(1387,3383679),(1388,3416405),(1389,7748737179928536761279703933476946),(1390,9187564034978299257016),(1391,12080046131),(1392,1148550412171329694),(1394,77380144655277889508679840),(1395,1720444883154198590),(1396,63478344971090149719504019236122746962),(1397,1148524020402397338),(1399,314464578630037007611051024409),(1400,118761551667395),(1406,9445818456959444754633),(1408,118761551667401),(1411,108202919607636519910301769),(1412,14020088499304699224117),(1413,113262516822174),(1416,1720444883154165822),(1418,140754468479157),(1420,9371765743541136859193),(1421,869297544769216676),(1422,11476992165),(1423,77380144655278989020307616),(1424,3383639),(1426,3449175),(1427,572013783364026447),(1428,38387195238940658578825278),(1429,1720444882952658999),(1430,14093884482798926438455),(1431,3137917),(1432,4686036005156035461182),(1433,11363577188362450542617),(1434,14093884482798926389303),(1436,8120705079),(1437,1121502422638174356),(1438,72241877839983394625495176),(1439,1531292598890307604),(1441,8892344075503443386521),(1444,520009945263114716914978925390040601427992),(1445,16980517057),(1446,131954818482281),(1450,1711436584052072501),(1452,12618036868861838114889),(1453,767553957849565963395292086294),(1455,1711436583985127484),(1459,12617964804669589348377),(1465,111225344864161882050404425),(1466,1720444884026662999),(1468,1121528811856863385),(1471,864791194214801465),(1472,1531274456680013892),(1475,12617996332616565317657),(1477,8120705049),(1478,3615985224646304251954),(1480,1724929240522702916),(1481,3449191),(1482,986407079945781434),(1484,1080962877890748475),(1485,139104932602037),(1489,11363487116369903132708),(1491,1062978718233215141),(1496,1720444884228038750),(1498,1148550411030372527),(1499,1711436585461702748),(1501,106389346379243693456040007),(1513,218259971137554),(1515,123159530414173),(1518,11363464597822077575204),(1521,128656686538949),(1522,9445872513348911407290),(1523,140201558548671),(1524,74961665921339462379929781),(1526,77380661380308926557708457),(1532,38387453524891683191767078),(1533,1720444882482815007),(1534,1891580569482674205),(1535,15436677241),(1536,11585118260682169860122),(1537,1540284404982276118),(1541,11585127268431583174682),(1542,959372836052836505),(1543,77380144857964064949215408),(1544,72846562326919315621159088),(1547,123156108107928),(1548,5030634336814818490009920265060545),(1549,71637414930178279128506504),(1552,1720444883825385566),(1553,13208364209916567019555),(1554,945862965659049147835735859294),(1557,1711436585126076507),(1560,60755311598650549368701076),(1562,116560313409685),(1564,1153058407294771353),(1568,1062978717293699247),(1570,136904298897604),(1572,28412966809694825110355993),(1574,9445818464106941358256),(1577,1711436585461702716),(1578,1540300897656692806),(1579,7158192487895150117023),(1580,1720444882751512638),(1582,1013423178809458849),(1583,1711436584387518493),(1586,132507057873052),(1587,1085497268340605086),(1588,132507192090782),(1589,963886874597425235),(1593,11437373172956055117849),(1594,72846340934452039373889689),(1596,918833841128644764),(1604,1121502422638174372),(1605,117111143178397),(1608,106389051217826614904102937),(1613,1058468521871622306),(1614,1085498367852232860),(1615,8892402629444485013660),(1616,131403384914083),(1618,819747501359702073),(1619,12617996332615760011289),(1620,959372835851509917),(1623,1071985916682657955),(1626,123159329726664),(1628,1144037465285902431),(1629,1499238),(1630,105565599555647),(1632,864790095776915513),(1634,1540300897656692758),(1635,123159933796447),(1637,139654083764327),(1638,12618036870511374032969),(1642,2039862),(1643,117658147291287),(1644,1531274456545533971),(1645,140754468823233),(1648,2089062),(1649,2804229396314603143186),(1651,948291390012129210187790065714),(1655,2039910),(1656,1153060609539448931),(1657,9187564039926101582008),(1660,4685954936513512489010),(1661,11437553315291949621270),(1662,7121298996997744017558),(1663,9445854489604955480217),(1664,96718234826099056934559785),(1665,139103993340097),(1666,12987079838376689066064),(1669,999919527021469858),(1670,9445602264932790018197),(1674,109962438058089),(1677,213860716535842),(1678,71637525768281353465749659),(1680,8855473106448706035808),(1681,128657827389637),(1682,14093884491596361588791),(1684,105561236906037),(1686,1720444884026613847),(1687,63478344985927296229721284363619360796),(1688,16643432489),(1689,14698496159),(1690,130305551278274),(1691,106390158108042179646234701),(1697,136897720999995),(1698,136897721278559),(1699,2039894),(1701,8043739782374401204373),(1707,12618144956902162472982),(1709,986394981894971547),(1714,9445602263834016809135),(1719,1067465274222354596),(1720,918837140670292132),(1721,1499222),(1723,4132561623149539852316),(1726,77380144857966264442167465),(1727,116561924382917),(1728,1720444882952659003),(1729,869298094457921684),(1730,2804103279580172009500),(1731,574473699433001613256558190728),(1732,118761551470745),(1733,123709353566356),(1736,98966449619093),(1738,918840439003750548),(1739,12765570287405265166362),(1740,92367097372725),(1741,1053954476615459010),(1744,4685914397519326462002),(1745,15348114455525578956825),(1746,1540282755446382662),(1752,131405465313438),(1753,108205576227017358930927714),(1754,1711436585125814331),(1755,1711436583582212125),(1759,140754468872427),(1763,4686036005154961473596),(1764,61662596385283664839377045),(1765,11437233557519181594646),(1766,7859218298442515480729),(1767,1071986469458370723),(1769,139104060137653),(1770,115460680878417993920405614),(1772,11437553318590417379366),(1773,1711436585125765173),(1776,115461271246303540729077822),(1777,878304192523108507),(1782,8560262141533687939208),(1783,2039934),(1791,1071985916682657967),(1793,100065759666233),(1795,9445818463006825767088),(1796,4612172461069388365874),(1797,102266796671027),(1799,4686035996358868475963),(1801,123710025195694),(1803,855786745148817573),(1804,1004412131129745566),(1805,38387453497865138430525490),(1809,38388006945223346661892151),(1810,873787398823288983),(1811,11437553315291882373142),(1813,101716705083529),(1817,72846082666531905810735257),(1818,72846562344937564031951017),(1819,72845197051658138817970329),(1822,14698406047),(1823,1711436585126027349),(1824,864779649745617045),(1825,999919527491109023),(1826,1878069771338784859),(1828,108202661326181395658629161),(1831,139104932946113),(1832,14093884489946221781047),(1833,1013427027838517396),(1837,66527433334839),(1840,7859141737248313286809),(1844,8670956115124821655739),(1847,126455112474729),(1850,65893836438640557743071303),(1852,7748737179928536761295097431810130),(1857,846777897163497635),(1862,161083554103324),(1863,9445818464106941120593),(1864,633898146676441610717519790248),(1865,14020534418896909189245),(1867,869298094726373530),(1870,7859218307239413825685),(1871,22971730593165382785392658),(1875,8892402629445357707420),(1876,128657558904986),(1878,1135019818724311220),(1882,8892402629446632571036),(1883,986391134141128853),(1885,15705358435),(1888,1121499673456353443),(1889,2031720),(1891,123159664648287),(1894,959372836119945369),(1895,1715941283325239351),(1897,9372081028500267327591),(1900,864790092890742843),(1901,986394983572717723),(1904,873803341943267476),(1908,11585118262331840045082),(1910,72846562344933714600403120),(1912,1144037463138140328),(1913,129758144225455),(1916,1711491017931202620),(1917,959373385405841557),(1920,860290344910356643),(1921,972894630520987810),(1923,138554573144173),(1925,1711499815500619836),(1926,98964435640381),(1928,1711473423597674604),(1931,122060489162949),(1934,100067638714425),(1938,767598994579597709721581092926),(1939,1711466822836650049),(1942,1121502422705283220),(1946,9408924974858399916207),(1947,115461049885357062149365854),(1951,9297996782744386895935),(1953,819747501359702120),(1954,1085480772847411358),(1955,122608030015637),(1961,120410080755861),(1962,633893310419657238951633584304),(1964,8892344072204908503199),(1968,864793395117137981),(1969,846777897163530409),(1970,105561237291063),(1974,1720477324451766382),(1975,819738703185780789),(1976,129758144315567),(1979,12617996332616766644249),(1982,633893007081312119729128022171),(1983,8265105231898758324310),(1990,52177918696913520918137652931048202258),(1991,129207717552335),(1992,628946084324729675706699268298),(1994,118761551274137),(1995,115461271246282647860666462),(1997,8486367067297953923135),(1999,8855274923878597517424),(2000,123709353795737),(2006,12886278265),(2007,842268249215500451),(2009,1053962722549907605),(2012,12618036868861838139465),(2013,14094393464882962882654),(2026,9408924951216685138086),(2031,7822239241349198676025),(2032,873798943896707223),(2038,8634112156673470488634),(2039,756688308402659385),(2040,9445818456959444771017),(2041,105563922063512),(2044,139104060276917),(2045,959373384130699413),(2048,8670956115125022998715),(2049,113262651236539),(2051,71333560148283137287602345),(2059,72846082535912671397879968),(2062,72846082585455016682102953),(2066,1531305793096966229),(2073,117111478722713),(2082,986405429940093114),(2085,873797844385079445),(2086,114856217869528184902123612),(2088,846776247090651289),(2095,11438017259179548672059),(2096,633902378027445689815859151030),(2097,12618608891993600540745),(2109,7969853728537095381128),(2111,105565196853305),(2112,98964167204921),(2121,139653682085999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa085cffb0195 0x39bc3cb81030366 0x14602880030ef6 0x15c51641038e46) (w 0x40c6a28a4480af 0x290402b80511482 0x2a9433f405780a2 0x3ac51e803d1842)) (q (w 0x287c29685b900ae 0x14452080030106 0x29046f7898713fa 0xa3c6d1403d80a2) (w 0x1da44a68a0f1346 0x245475d8b790ece 0x287c29685b900ae 0xc244fe80030106))) (q (q (w 0x40e0288a41007a 0x15c75d884720c5 0x20c50f852d0b72 0x290401e83090006) (w 0x40c4f489fd00a2 0xf60288a410ece 0x268a081c0510dfd 0x10cc02b8103194e)) (q (w 0x1445208767141e 0x1e453a410381d6 0x253450f83790b0a 0x1b2c5ac81030a66) (w 0x1d9c507805701d6 0x24540288a41007a 0xde434a81308207 0x67c66a41298ed2)))) (q (q (q (w 0x19c434a865f12d6 0x283c21980031d76 0x14452080eb0ece 0x2ff4373414d922a) (w 0x2fec2f685bb145a 0x1e544d18a450afa 0x24c40a687690ec6 0x40c4618b2511da)) (q (w 0xc2402b87e10496 0x290401e8767141e 0x40e075891500a2 0x40c4f4858115b9) (w 0x14452089150612 0x24c433d4103807a 0x2140cf8dcb10e6 0x283c4d1896b0476))) (q (q (w 0x1da44a68a45119e 0x2de43b185810ece 0x15c48a80eb0006 0x1e5c0288a41007a) (w 0x3920a6c103130e 0x261c075800307c2 0x25ac0a689e90206 0x24543b489a3119e)) (q (w 0x29046a380511482 0x664256416f80a2 0x24541f08c4912d6 0x2534081898700ae) (w 0x283c2198585002e 0x290401e816f0ada 0x3ac0a689e900a2 0xf60288a4119aa))))) (q (q (q (q (w 0x1462ed85d30881 0x2c944988b2b1bdd 0xf44e980510e0a 0x1da44d180eb0866) (w 0xf42328c5880a3 0x2c9449880579bde 0x245404c894d16ce 0x1da44d180eb0866)) (q (w 0x1460288a2d0a66 0x3924476893300ad 0xc75d805112d6 0x1da44d180eb0866) (w 0x174478b8c4480a3 0x20c59687b3145a 0x274c01c8a450006 0xf9c0724057807a))) (q (q (w 0x39244b581f5145a 0x119402b89311726 0x14450f8039148a 0x3aec21987691346) (w 0xf44e980eb0006 0x1e4622405188aa 0x1460288d4680af 0x2902072c2f50e75)) (q (w 0x1154001805117fe 0x39847d0886880a3 0x3ae6e6801300ea 0x3aa081c43f0891) (w 0xb944a689870b06 0x39bc3bf82cb05de 0x1444f480030ef6 0x32a075c03d13a6)))) (q (q (q (w 0x1224204904b1fc2 0x75c290858918ea 0x20e46b940cb8026 0x268c4c380cb145a) (w 0x19c473782cb05ca 0x24543bd877f1672 0x253402889e90006 0x274c07589fd1716)) (q (w 0x90c52240eb807a 0x3ae01e89d301d6 0x1e540a6ce2b020d 0x1a4c29085870eb2) (w 0x1da41f389a282df 0x5bc5078a2d0333 0x274c00186cb0ece 0x1d8c522809f007a))) (q (q (w 0x290448a805113d2 0x664507400381d6 0x28b401e89d3148a 0x24543b180030fbe) (w 0x29043b380eb1482 0x3ac520805f01d6 0x1f7c2be87948007 0x29142238a2c80a3)) (q (w 0x3aec51d909313d2 0x24ec16d897680bf 0x16e442b40eb85ce 0x28f444c8a3e82df) (w 0x24e41438ab08333 0x213c1e7826112b6 0x248c49488731012 0xce44dd41b3868a)))))) (q (q (q (q (q (w 0x152a0dbc3410696 0x75e01386350992 0x27220f6c5bd1025 0x10cc65341ef8866) (w 0x19400082fc8467 0x2d65a680b48477 0xda125c0ed156d 0x239c2d585af09e6)) (q (w 0xd2c599424b8496 0x9767698a4c84af 0x1722129c76304a5 0x14c4724285810a) (w 0x22d45908cc4851f 0x8c4266837c8533 0x8c63ea8c450f4e 0x79c62286fb0151))) (q (q (w 0x1d9c08340a98faa 0x1a4c2c380150eca 0x3a42083c5210fbe 0xb06286803509f2) (w 0xb0424280bf1b15 0x41c2c387950a42 0x1f7c34987670eca 0x154405f87328583)) (q (w 0x1f7c3ca85210582 0x2fe08385870d26 0xa5e1aa8431052d 0x41c39980c30c7d) (w 0x14842c386930f2a 0x35fc24242c18fbe 0x1f7c3ca84e70186 0x2fc08385870d26)))) (q (q (q (w 0x133412240bf8582 0x148416080bf004a 0x36d205fc6930fbe 0x115c29489d30366) (w 0x347400440c39376 0x3c044688031009a 0xce41c1860d067a 0x8b415683250186)) (q (w 0x283c010822b0442 0xc636586e90de2 0x1c9a061c44f0105 0x11f400c41079942) (w 0x9c08b863f0386 0xfd41f88ead044a 0x6ce441831502ba 0x57403d81431a95))) (q (q (w 0x2c74796833d040e 0x3224131836104f6 0x20a0a1c5870612 0xef46d24207a066) (w 0x9165c084110c36 0x27644d4886f1429 0x2cbc71f426392a2 0xb062c384d484f7)) (q (w 0x27f2132cb9b04c9 0x27449888b90a86 0x13b414742e7863e 0x2b6449880b11f2e) (w 0x268c5c388bf164a 0x32e45078a2d148a 0x28ec1738bb08163 0x1fc460428f9972))))) (q (q (q (q (w 0xfa47cb80c91262 0xa3c0298f2d06c2 0x253451f858d0f2a 0x283c04e8cb90162) (w 0x1d943b4808313fa 0x29145cd876704ca 0xff406940b18612 0x167c12f85470586)) (q (w 0x14c0ce83b50b42 0x2e4c48f88c9120a 0x24bc4998f2d1172 0xec43d783411262) (w 0x28ec4b586010df2 0x20c1e28291143e 0xc7c1e18a43147e 0x1a340418b9b13fa))) (q (q (w 0x2c652280b10ce2 0x308c22580d70fe1 0xf2c2dc85a10df2 0x247c4648a1f1476) (w 0x246c498892f1726 0x28fc52182870ce2 0x26ec0b589a3148a 0x2c5404e814313fa)) (q (w 0x1d9416087690106 0x291405887670fc6 0x1d745c98db28163 0x67c3d886911262) (w 0x1da44d1839305aa 0x274c37c896b0cee 0x28fc51d8a450162 0x268c7bb8a0e8163)))) (q (q (q (w 0x2c2069c16b129a 0x45c01340b18eca 0x175c2f340d78452 0x34cc0c785a88287) (w 0x3dc42509000833b 0x103c45942298746 0x1064448843a84bf 0x167c6d284b109b6)) (q (w 0x5a46c2426587fe 0xa3e14e82a105c2 0x2b5c06d859b0f69 0x20444380290dfa) (w 0x6fc7cf84251a02 0x3fc1c882910642 0xb060b4818516aa 0x36c01481eb1195))) (q (q (w 0xb8c032816f0a7e 0x20ac41e82c117ba 0x204c407885110c2 0xd2c147803b102e) (w 0xd3414184e310ca 0x3ba407f8a850982 0x247c5aa887d0722 0x18542ce85cc82df)) (q (w 0x1304141801b1196 0xe4477480ff150a 0xa3e48f8b5510fa 0x23dc36c86a50005) (w 0x130414184e3102e 0xe4477480ff150a 0x1cac48f8b5510fa 0xd2c5af416f82de))))))) (q (q (q (q (q (q (w 0xb0650f89fd123e 0xa72170c16f13a5 0xa0c165831503b2 0x7244b541d98696) (w 0x47400b89a302fe 0x25342c382571546 0xd2c14188830f2a 0x1a3c5cc411d8fc6)) (q (w 0x764148811d0d0e 0xb84160808310ca 0x2c24516411d93fa 0x47648f811d13fa) (w 0x389c0d081a303e5 0x24c4020834d10e6 0x268c7b68c0b072e 0x21643b4834b0642))) (q (q (w 0x314c3d685c5107a 0x21f451d8a3f1996 0x1eac3cf85c715aa 0x28b43b2891f0696) (w 0xa601480da8083 0x1a946bb8d4309c5 0x1cac43e82830006 0x376c2608c5f0082)) (q (w 0x28b448f834b0f3e 0x256c16889388083 0x110a0d1c29101d6 0xc040d1829d00a6) (w 0x21943b4857d119e 0x10408e834b0506 0x13d20b7c16f13a6 0x1b1c3618c4500ae)))) (q (q (q (w 0x7a46ed8f0b0d96 0x1e544d18397069a 0x21f448f834b0596 0x4743b4816f0afa) (w 0x60402082e10fc6 0x15f4432834b0506 0x1065228041023a 0x47610b8e8d005d)) (q (w 0x5be5168439143d 0x3002020c7630081 0x6062ce853902d2 0x5be01c891f02dd) (w 0x27f20e4c40909f9 0x2d7c7ef41d98556 0x1dbc7b7899f0ae6 0xb4c3e880390522))) (q (q (w 0x5743b78f6e83d3 0x18a41d6826907ea 0xb2c174896b03d2 0x247c1a5877f0fa2) (w 0x104520416f82de 0x232a0b7c16f03d3 0x34a43bf41f3823a 0x2020b7c16f03d2)) (q (w 0xa0c1968c01046e 0x6040f940818696 0x376c260887d0506 0x247c1a5879f0b7a) (w 0xa84175823a8303 0x218400e818117ba 0x1ff440b8813105a 0x2d7c2de85dd1412))))) (q (q (q (q (w 0x21f443282830b32 0x376c26087ad18a6 0x1040b7872b0f3e 0x7aa0f9c91f0696) (w 0xa61a68ee90052 0xe641cd81eb071d 0x1dcc5e98a4e83d7 0x232c01481eb1632)) (q (w 0x218411d853f00b2 0x205c4098843105a 0xa8417581090ffa 0x2194141829117ba) (w 0x13043d68c5310fa 0xd2c0b7879f1bb6 0x49c0144237923e 0x14fc02c88cb01b6))) (q (q (w 0x1e7c6ed887d0506 0xa648f8db70696 0x4093c1691f19 0xa414e82e9030a) (w 0x20f442c88510102 0xa0c6db83cb102e 0x1eb4629887d10ca 0x376c1a5879f0982)) (q (w 0x49a12bc237123e 0x232c0c28081008e 0x474421885110c2 0x21f414187fd102e) (w 0x1e7c26087ad18a6 0x11e48f8ddb0696 0x3004040816910b9 0x74093c04701fe)))) (q (q (q (w 0x21f411b82571412 0x1eb41a58c530f3e 0x7cc48f816f0e56 0x232c0f5832c830b) (w 0xa8429f80590052 0x2194141801d008e 0xd2c3cf8ddb10fa 0x20f46db8a6103e6)) (q (w 0x1cac50283cb10b2 0x247c020818502de 0x314c43e81268053 0x247c1a5879f0f5a) (w 0x1052023c1e9046e 0xba411c83490c2a 0xa440f48047037e 0x376c26087ad10ca))) (q (q (w 0x247c1a5816f0f3e 0x2912023c0290a7a 0xa0c465802f003a 0x2184040859d10a2) (w 0x376c26085bd102e 0x1cac62987ad0f3e 0x21f448f834b02de 0xbac520401d808e)) (q (w 0x20b4430823b005f 0x2f7415087fd102e 0x14f402385bd003a 0x314c3d684c10052) (w 0xd2c1418ddb0f3e 0x10443e8865123e 0x192014ca3f003b 0x20b443081eb16be)))))) (q (q (q (q (q (w 0x190c3fc87fb1086 0xcbc51d803b0c8a 0x3c7410884e30ee6 0xa445208a451aee) (w 0x740b7804110fa 0x1e7c08484c117ba 0x1a94432834b0542 0x232c48f8ddb0006)) (q (w 0x2f74020802f0506 0x36a023c8650696 0x2914197839b0b3a 0x20f43fe821109c6) (w 0x21f41418829105a 0x1e7c6ed84c102de 0x19202cc91f0696 0x14fc01f8059005e))) (q (q (w 0x4245ee8041008e 0xd2c150891f0f3e 0xbea017c8650506 0x1ab47b7403f8fca) (w 0x25ac16989a1132e 0x104698404785d2 0x13040c081ec80b3 0x376c10b834b0f3e)) (q (w 0x1054040c02f123e 0x1854432829d0a7e 0x130408e88cb042e 0x247c1a5879f1bb6) (w 0x4261a48283005e 0xa0c175805b1aed 0xbc10b801d10ca 0x376c1a5879f0982)))) (q (q (q (w 0x1a940f4894d123e 0x16e48f8ddb0006 0x5a42ce8d1b0829 0x169c1c6834d1dd2) (w 0x16408e88cb12d6 0xa0c30a87e502ba 0x203c014805b10fa 0xd2c3cf84c1042e)) (q (w 0x476017891f1bb6 0xd2c3cf84c11b09 0xbc48f8ddb042e 0xcbc1cd80da824f) (w 0x49c00081690656 0x6c0df80018102 0xa0c3fe8843023a 0x1304017821710fa))) (q (q (w 0x247c6ed834b0f3e 0x11c01f8a2c8103 0xcb44b5838d04ea 0x171c07f834900b2) (w 0xa0c3cf80290102 0x21f4432891f0696 0xa60f4805b078a 0xfe10b86af0db1)) (q (w 0x346c09381bf051d 0x23dc469803f1196 0x3fc40b87fd101e 0xe441a68ee902d2) (w 0x7443e828313b6 0x1e7c260802f042e 0x1040148ddb0696 0x210c000401d923e))))) (q (q (q (q (w 0x85c43e82830ffa 0xd2c3cf84c1005e 0xcb2000c91f1bb6 0x6fc00080ff197a) (w 0x1e7c43e82830642 0x648f834b0052 0x330400d80590211 0xa43cf88650522)) (q (w 0x400e891f0696 0x2f92000c16f148a 0x61c013401b8326 0xc5c7ca80131ff6) (w 0x39c125401d8d32 0xbe58080268053 0xcf201fc3051635 0x1e9a023c97903fa))) (q (q (w 0x3401340598faa 0x9d41888e36801b 0x141c38c817480b7 0x1a5c2908bed0c52) (w 0x2a1c1dd87ae8103 0x21cc020842681b7 0x26ec06d8931125e 0x3364043829881ff)) (q (w 0x47634b8d7c8213 0x3a406f849f004d 0x8d206fc20503fa 0x139c06a8113019e) (w 0x20c221857d0a42 0x1f5406140cf8fbe 0x35da041c0830afa 0x168410c84b501fa)))) (q (q (q (w 0x16dc615879f0b3e 0x1e540a687568187 0x3a6025896a81ab 0x3a2093c15d0bdd) (w 0x2bc49740e98a4a 0x3a6074877e829b 0x5a62dd8bfd1691 0x35920b7c23f0b95)) (q (w 0x1f3c328417586c2 0x61634b847e8303 0x18f2050c0a10f05 0x33fc066873f027e) (w 0x54c3ef858b061e 0x24c4439905e830f 0x31c163829683d3 0x17440a0813f0276))) (q (q (w 0x6422f8153148a 0x290a063c7770b16 0x9f44e9896b0382 0x18e209fc9871346) (w 0x54c0c380c70fbe 0x1d9c14d87630de6 0x2fa063c58b0032 0xce20a9c09916f2)) (q (w 0x1d8c3b4860d1e02 0x1d940638c68830f 0x2c69a40c78ed2 0x153c2c085e08383) (w 0x16042f441eb8aa6 0x233c18982750e22 0xdbc0134125824a 0xa61b8802883db)))))))) (q (q (q (q (q (q (q (w 0xdf20f9c58107bd 0x7ce0f985811602 0x17d42d786e30ac9 0x6c3c3854b0bc2) (w 0x1d94016829b0166 0x17847c8401b8ece 0xb43b1854b080a 0x81600d87670eca)) (q (w 0xdc1c384a71f21 0x1d9480083a3074a 0x132108c7630ece 0x133456285531506) (w 0x17d40ce891909ee 0x9425085af02ce 0x1d9401687630422 0x10cc51d41678ece))) (q (q (w 0x59c4dd83970c0a 0x25341f3808513a6 0xb466a82050b0a 0x1d9c5078a4513d2) (w 0x6c3b28763145a 0x81403780b4840b 0x1d9c3b28a0f145a 0x92a05ac01b0ec6)) (q (w 0x5c59e42059b22 0xc4c13a83790bd2 0x66e34a88cf0336 0x1d8c3b2876700bd) (w 0x329c0f789d480bf 0x7be4a685db07ce 0x84659282331299 0x85e4e483e71285)))) (q (q (q (w 0x247c0f786a31e21 0x21ec498892f164a 0xc02f834f0336 0x1d9c0168cd50ed2) (w 0x29142ed8765016a 0x28b400d8a430ec6 0x45c0f5405f9a8e 0x3ad407385af0496)) (q (w 0x1d9c3b2802d0666 0x1d543c28752822f 0x23443618cb50436 0x3b64370419b8dbe) (w 0x4942e886cb08f6 0x1e2c11c84630e9e 0x152c64580730f0e 0x1da465a85e103d6))) (q (q (w 0x45c4dd83970036 0xb466a8763148a 0x66c75a87670eca 0x326a0cdc05f016a) (w 0x16a436090450382 0xb408b819b033a 0x17c05a87670eca 0x262410889308337)) (q (w 0x3fc48d898112fa 0x1cc75b85d11376 0x7ac0138e431916 0x34cc25085e10d7e) (w 0x33543b18a450ed2 0x6c3b38765005a 0x17c0cd8c690de6 0xa9c11c401b816a))))) (q (q (q (q (w 0x1d641388223044a 0x1d8c3c3878b0f1e 0x1d9401689bb0a96 0x9429186df0ece) (w 0x178405a870f0036 0xcfa00dc05f0336 0x1afc00d80ed156a 0x2d402f819b18d2)) (q (w 0x17c0cd870f033a 0x67200dc767016a 0x3a742a5405f97c6 0x85415482a70316) (w 0x25341f389d30612 0x9040128cd5040e 0x1d9c0168a0f0b02 0x2d63b18a450eca))) (q (q (w 0x5fc14f82cf12d5 0x1e540db83dd045e 0x3644026831503f2 0x92c03c841f00a6) (w 0xa041b2854b0a9e 0x261c778838b0f3a 0x9040128cd5016a 0x1ba4783806f0b02)) (q (w 0x24bc48f893110ce 0x28b450785db1f76 0x1d9c059802d0036 0x142c3b18a450eca) (w 0x1e61848adc80df 0xd047b082050a9d 0x3b1c43d40b38f3a 0x1da4059891d15ae)))) (q (q (q (w 0xc2c08763148a 0x1d94016801b0a16 0x2443ab40b38ece 0x5840f880370a2e) (w 0x8e44dd8365014e 0x9cc3f088cf002a 0x8401287630166 0x1d9401685810482)) (q (w 0x6c03786930ece 0x1d4c1158fae8043 0x145c21e84f91db6 0x7e470b8fae8123) (w 0x24423f841f1db6 0x7fc0dd8277091e 0x1d8c3b480350a2e 0x1d9c3b2802d0b02))) (q (q (w 0x17c2a540918d26 0x2de411c89bb0122 0x1d8c3b4802108e2 0x1bc34985810482) (w 0x1d9c3b2802d0036 0x7e40c581868043 0x107c7d9804d06d6 0x942a5854f1d52)) (q (w 0x1d9401685810482 0x1e400d80210ece 0x6c2c0806f0042 0x863b38765005a) (w 0x32243798b1d0dd5 0x37847cb8b75071a 0x176c3b387690eca 0x59a02fc763148a)))))) (q (q (q (q (q (w 0x16041848add01c6 0x1be3b38765005a 0x21cc07982db12d5 0x1d8c522805f1262) (w 0x8403789bb19aa 0x283c5168207129a 0x6c2c0830915ba 0x180c3b28767005a)) (q (w 0xb400d85811602 0x3c9202fc7670eca 0x133c43980410026 0x129c1cb8931125e) (w 0x59c7a989bb1f2e 0x33543b4854b0a9e 0x160402f89870d32 0x4945078a2d0bb6))) (q (q (w 0x1d9c016801b0042 0x1d8c52280e30eca 0x364434983788083 0xd942a781670496) (w 0x17c02082391376 0x2c04010876301c6 0x1d94016801b0b02 0x38f416340418ece)) (q (w 0x26ec08b8c6901da 0x843b1829b0472 0x6c2c0854f0082 0x17e3b38765005a) (w 0x261c521849113a5 0xa601481ec80df 0x26ec3b4876503d1 0x1bc01483551bc2)))) (q (q (q (w 0x1da42a7805300be 0x8466a8763148a 0xb400d85811602 0x17e02087670eca) (w 0x1242037c3e71299 0x29142c0807982e6 0xfac4e98cd50ec6 0x17c4c3869908e2)) (q (w 0x1d8c016801b0082 0x2463b287690ece 0x274c5078c3900dd 0x29140488a2d0fda) (w 0x1d9c00d8cd50ec6 0x4f2048c05f0082 0x58c6c885ab0ba2 0xa6c2a7802900a6))) (q (q (w 0x29143b4805f0122 0x160458080210ec6 0x1d9c3b2802d0036 0x1bc50740218082) (w 0x28b2014ca2d13a6 0x81c014405f87ce 0x291400d80410042 0x33543b287670ec6)) (q (w 0x34cc6348c9c8037 0x121412c85e10ace 0x3e3c286857d002a 0x1d9c3b2802d188a) (w 0x54c0638ea68043 0x15f462280211f2a 0x863b38765005a 0x144067830d04b1))))) (q (q (q (q (w 0x15f401080990d2a 0x863b38765005a 0xb1c06b81070099 0x310411486c30942) (w 0x1d8c0cb85f51de6 0x80c01084430106 0x3e3c01686b1006e 0x2422014c7650ece)) (q (w 0x11c7348d1d04a2 0xa42668027045a 0x1ac401b82031d6e 0x29144c380a31376) (w 0x311422180830ec6 0x1d943b38f8f005a 0xc2020c01b0042 0x8ac15382cb0612))) (q (q (w 0x1d942668027045a 0xc63b187670ed2 0x9c0c5810703f5 0x65c2fa8efb0942) (w 0x1042b38fa10062 0x311422180830ec6 0x1d9c7c7802d0afa 0xc600d80210eca)) (q (w 0x3b046b88107043d 0x135477d84a10312 0x1d8c02b81970bea 0x847c784430106) (w 0x1d94016857d0ace 0x35ba020c30d0ece 0xc3402084cd18f2 0xb42be8c450ace)))) (q (q (q (w 0xc6a020c7670eca 0x36442d5824b0ba2 0x1014487808f003a 0x14c2be8a450ed2) (w 0xc402089870886 0x89c11686cb0ec6 0xb462284cd0de2 0x843b280830ece)) (q (w 0x39a45ca401d8036 0x7439386b904a2 0x1d8c26686f1045a 0xb42be8c450106) (w 0x843b287671f1e 0xd0c0e3401d8036 0x23c4e982cd0d6e 0x17d401485e11376))) (q (q (w 0x1044c38281003a 0x1d8c52280210062 0x110c0298c4519aa 0x1d9c3b2802d0036) (w 0x1da40fa890c803b 0x743b2801b0ec6 0x16a42e886b48043 0x8405f85e1069e)) (q (w 0x1da402b848103ea 0x15f42218763148a 0x6c622801d1d52 0x863b38765005a) (w 0x17441a783a30d69 0x3b6c685841f1c26 0x29140fa824d1f5e 0x8ac1108339188a))))))) (q (q (q (q (q (q (w 0x3ecc0108565045a 0x31142be801d1d52 0x1d8c3b4801b0886 0x6e3b38765005a) (w 0x7604282db057d 0xad41a087ef0805 0x15843d683f7010e 0x117c3ad898703b6)) (q (w 0x19847d08a3f02ba 0x2e4c108891f160e 0x24c44978867164a 0x290c66a87690f5e) (w 0x1d9c50784330ce2 0x3dc0f3879513d2 0x1d8c522857d0fc6 0x5ac51d87631996))) (q (q (w 0x6c52287670eca 0x1962010c96b0ec6 0x192a014c08505b6 0xa44a6854b08e6) (w 0x21cc5c9865d0cc2 0x1f8c2be87af1262 0x5ac0df869f0ce2 0x33540cf8a450036)) (q (w 0x1d943b38763141e 0x1e5467787631996 0x86010857d0fc6 0x24c450f860b147d) (w 0x29140cf82bd10e6 0x3354140801b0ec6 0xc544a680851476 0xb2c66a8767141e)))) (q (q (q (w 0x841848765130e 0x86010831312d6 0x27cc4aa83e11321 0x1a7405440299432) (w 0x1f5411887a30f4e 0x9a016c57d0a9e 0xf8c4a640318aee 0x33544e98a0f04fe)) (q (w 0x30944988b2510e6 0x1da43b3801b02d6 0x843b18765148a 0x14c03e8a428083) (w 0x261c14082cd0a9e 0xb44e983930082 0x33543b18a450042 0x12444c340218afa))) (q (q (w 0x3722016c29b1486 0x273c0ae815b0a3e 0x179457e86390c6a 0x6c50f40418ba2) (w 0xe3419d89ba808f 0xa7415d8cfb0682 0x1d8c522886d10f2 0x27a202bccd50502)) (q (w 0x15842168433090a 0x2532037c057118e 0x335400a806f010a 0x3312037c7690346) (w 0x253c0428057118e 0x1da43b281a300de 0x14cc66a8763148a 0x1f7c02088cf130e))))) (q (q (q (q (w 0x152c029802d008e 0x291466a801b0042 0x15f42a78d910ec6 0x153c029802d13a6) (w 0x291466a80210afa 0xc044e940418ec6 0x153c029802d0082 0x291466a80210afa)) (q (w 0x1d9c50787690ec6 0x25ac1f089e8805b 0x2b44f44041929a 0x1d9c50789d3129a) (w 0x2fc0168fa119aa 0xe4c14240578042 0x25944b3893900df 0x29143b3805712be))) (q (q (w 0x3e8400d8cd50ec6 0xc340284057805a 0xb44b580518d2a 0x1d74556407d8042) (w 0xb6c5b381cd118e 0x20e219819f010a 0x1da43b2860f129a 0x184a048ccd50036)) (q (w 0xc40aa83e51c0e 0x8541b9812d03ae 0x1f7c00d87630ece 0xc62be85670042) (w 0x3e843b38091141d 0x15f426a86930ce2 0xb4028805700fa 0x135434989e90042)))) (q (q (q (w 0xb4028857d00ae 0x22c66240578042 0x3cb44f58053001e 0x291426a80310d26) (w 0x6c510857d0ec6 0xb6c3b38a11010a 0x25b466a8fa1129e 0x84016805100ae)) (q (w 0x12342e4400f8eca 0x28844a78085001e 0xb47d080571422 0x29143b387690eca) (w 0x3e00d8cd50ec6 0x281a010c02912e5 0xea451489f309b2 0x27f2014ca4d1432))) (q (q (w 0x76409f402d89b2 0x1da43b2829b0052 0x6c0078763148a 0xcd44c340318ece) (w 0x14651d89d312d6 0x259c4b084d912c5 0x28fa03ec96500af 0x29143b2803100a2)) (q (w 0xf4a018ccd50ec6 0x24dc0668809028a 0x9842e4866d00fe 0x2754246896d05aa) (w 0x645088a210cce 0x21cc5c9863280a3 0x2fe473a8e511262 0x15c37c819f05aa)))))) (q (q (q (q (q (w 0x1a4427887b080af 0x15c4b2819f05aa 0x10cc27040578df2 0x257c4e485e5033e) (w 0x22e04e89cd139e 0x1be4045839300ad 0x14651f868300a2 0x2e4c557875d01b9)) (q (w 0x287c62c893110e6 0x1f416a87690eca 0x1d9c3b18a450036 0x15e3b38a0f19aa) (w 0x273c4e484d91395 0x291400d8057139a 0x291421487670ec6 0x316202bccd50ec6))) (q (q (w 0x28844ff848d029a 0xa6c01480571422 0xc418780510e56 0x29143b387690eca) (w 0x3c00d8cd50ec6 0xee2014c58b013e 0x6c50f85e515a2 0x28fc3b18a450df2)) (q (w 0x335421484330132 0xa43b18a4519de 0xe4c016402993d2 0xa44e589f913c2) (w 0x33bc00d800f19aa 0x1d9c5078763148a 0x252426c89428053 0x29140378a1e805b)))) (q (q (q (w 0xb466a801b0ec6 0x1d8c52283930036 0x27bc2e4402d99aa 0x274c1c9802d13f2) (w 0x33543b18a451a8e 0xa43b3801b001e 0xc633e8082805b 0x28842468285129d)) (q (w 0x1d94014802d1422 0x33543b18a450ed2 0x284a014c7670036 0x17944988a151a4a) (w 0x3aec1438e1b1096 0x19c1bf89bb04a6 0x3c04e8cd50eca 0x1d8c52287670036))) (q (q (w 0x19ca016c7d50536 0x1ec4498809d1d76 0x30e41a840518df2 0x64c02c84310682) (w 0x1ec4498886700a2 0x3c3b487650df2 0x33bc01487670036 0xb43ea8763148a)) (q (w 0x371a016c29b147e 0x352028ca451e1a 0x1f7c349852102a6 0x14437986f9147e) (w 0x29143b387650b72 0x33bc01485870ec6 0x1e52028c02d1486 0x1f7c34980bf061a))))) (q (q (q (q (w 0x4c0de40578b0e 0xd040698ec11882 0x11e459286cb1e0e 0x16e449880f11c46) (w 0x283c0b58a3f0c16 0x14402b80b11486 0x1d9c3b48765005a 0xa4007801b19aa)) (q (w 0x274c3b18a4519de 0x33543b18a450852 0x41443981228053 0xa4023402d859a) (w 0x2c2014c00f13fa 0x146184808f19e6 0xdda02bc00f13f9 0x16600d866b00a6))) (q (q (w 0xc0c71386570f71 0x1641b089bb072e 0x2b6443c89311486 0x21445f88c7164a) (w 0x283c0b5894d0aba 0x29143b487650b16 0x6c3b3809d19aa 0x1d8c007802900a2)) (q (w 0xe5c303406f80ae 0xd8402c8a4280fb 0x2b64498807d1376 0x5ac7dc88bf164a) (w 0x1bc4678a0f13d2 0x6c3b38cd5148a 0x1d8c007802900a2 0x1663b28a3b00ae)))) (q (q (q (w 0x16842cf891b0585 0x1be46689231262 0x1f601487690e35 0x2884526854900dd) (w 0x22e01889488107 0x351c2f2866913ca 0x335452287650cce 0x1f400d8767013a)) (q (w 0xa402880590032 0x12e204cc763001e 0xe743ae82890516 0xb6c00e82bd073e) (w 0x250a00ec19f010a 0x3354522801d0122 0x1da42ae88c710f2 0x6c04e80990eca))) (q (q (w 0x6403e8d470ece 0x3c014805100b2 0x7602c896b0ec6 0x1443b28059069d) (w 0x743b1800f0052 0x14c59d89ba803b 0x25b44a78b3f0c92 0x2b6400e8a21149a)) (q (w 0x2646a3855d117e 0x15c02c801900fa 0x29143b4876500a2 0x3c04e8cd50ec6) (w 0x7601487670036 0x1fe445488430055 0x105c0848061000a 0x17942dc8001167e))))))))) (q (q (q (q (q (q (q (q (w 0x19145218ad91192 0x2b243a288bf0c82 0x3c04e84331f72 0xa04677801b0ece) (w 0x1d8c52285e519aa 0x261c3b38a0f13d2 0x23c4b54001803a 0x6c50f80290002)) (q (w 0x3dda000c00f13fa 0x283c4a680850946 0x1da4075816b130e 0x6c3b18a450ece) (w 0x3354000819f003a 0xcfa002c05719de 0x30d40d983f502de 0x1da424a81c320f6))) (q (q (w 0x743f1800f0ece 0xc542c38001037e 0xa40028b7902ba 0xac23e864a8057) (w 0xa43f180051106 0x2bbc01889e4800b 0x2743b18a45141e 0xae66a87670036)) (q (w 0x15c0158041128d 0x6fc00c807d001e 0x33546778001000a 0xc449d402b8ece) (w 0x250a018c98112fa 0x1064f189e50bc6 0xac2dc808b1415 0x1f401080310082)))) (q (q (q (w 0x6fc02b80050032 0x291400e8cef0002 0x3c04e8cd50ec6 0x386a000c7670036) (w 0x26ec705839702d6 0x29143b487a1162a 0x3c04e8cd50ec6 0x94c3f187670036)) (q (w 0x46818ebb0536 0x33c2000c7650052 0x32e45228e1b0fae 0x1d8c3b3801b0002) (w 0xe5c1b389ba800b 0x1f5c66a8763148a 0x1466d8252801f 0x1600787d70536))) (q (q (w 0x7144f4869b0f29 0x28f40cc8585062a 0x260a00eca3b06d2 0x272010c9810a66) (w 0x2e4c5078a3f003a 0x94c3dc893110e6 0x3c0028e4f1736 0x29143b487650fae)) (q (w 0x6c0008cb919aa 0x1614d87630ece 0x232007c3530291 0x16d430f8c91028e) (w 0x20c4007880f0a12 0x68410987f10ff2 0x376439c82cd0df2 0x2854225853b0726))))) (q (q (q (q (w 0x28345058a11139a 0x34142598818803b 0x3c28187f1101e 0x1be40d085570426) (w 0x376439c82cd0dea 0x28844e78337144a 0x14cc29b8535143a 0x219c4978021003a)) (q (w 0x24d446f893110e6 0x7633689371012 0x365a010caaf0fdd 0x8451085b5080e) (w 0x19414e829f0686 0x20a4109800f101e 0x5c4044808713a6 0x14f446482b90576))) (q (q (w 0x1582007c11f18e6 0x1fc4043802196b6 0x2c9443986450c86 0x1d940078a3b0053) (w 0x1d9c00d8cb919aa 0x21cc43387630002 0x192007c9871096 0x1fbc5d1829f06a6)) (q (w 0xcd404388290426 0x91c0148c73059a 0x3c517898513a2 0x21cc433892f147e) (w 0x212c29e89371012 0x19b44988cd5003a 0x465c8a450eca 0x1da43b187670036)))) (q (q (q (w 0x1d8c5228cd50852 0xa6c0028767141e 0x25042c08d88801f 0x275466680c11392) (w 0x1d9c3b289cd139e 0x7ca00ec01b19aa 0x278a014c29b0ed2 0xd04217402b842e)) (q (w 0x1b2c4a387a905ae 0xac33a8b730cb6 0x335452280290df2 0x1d8c000801b1972) (w 0x202449989051726 0x1d9c13f8263126e 0x21cc03389bb0ed2 0x24c4592801d0536))) (q (q (w 0xa62e78a10803b 0xa400e83fb1419 0x21cc007806704fe 0x29143b2866d1262) (w 0x1d9c00d80011972 0x1da414d80050ec6 0x2e040438ce2801f 0x287c1c08d571a6e)) (q (w 0x190c51680b713fa 0x2c9445c8cd50c8a 0x19b449a88df1262 0x28fc3b38cb90eca) (w 0x2914000801b0ed2 0x99200ec29b0ec6 0x27542d984bf11fa 0x745178a2113fe)))))) (q (q (q (q (q (w 0x23244988b2519aa 0x19b449a88df125e 0x1d9c04e8cb90eca 0x400d8769147e) (w 0x283c14d8763148a 0x3c04e884b0ece 0x1d94002866d1262 0x465c8a450ed2)) (q (w 0xa6c3b187670036 0x26ec0338ade800b 0x1666a8005050e 0x874104848b1939) (w 0x207419c85a502f2 0x5d458d836101a2 0xe5c46489bb1512 0x2d6459488bf071a))) (q (q (w 0x465c8cd5148a 0x14cc3b1801b0ece 0x11da007c7e10612 0x465c891f1192) (w 0x16dc3b1801b0ece 0xd8441d83f0803b 0x2cd458889bb071a 0x16dc00e88db125e)) (q (w 0x1bcc00789f3029e 0x32e466a8a450eca 0x6c00287670002 0x1f8418485330ec6) (w 0x4a405789e0801f 0x2d6406089f31286 0x1ebc498892f164a 0x32e466a8a45001e)))) (q (q (q (w 0x6c00287670002 0x33bc39585330ec6 0x252c0928130801f 0x279c517823300da) (w 0x13424f8c9c8053 0xcec1f8811314ca 0xccc276838d1e5a 0x24c426587b306c2)) (q (w 0x1bcc0ea8029164a 0x335452287690eca 0x6c3b380011972 0xa63f083090ec6) (w 0x8cc03681291295 0xa43d78931164a 0x1d940078a2f13ce 0x465c8cd5148a))) (q (q (w 0x3e3b1801b0ece 0xa601e805d1515 0x27ec4a2801d0c8d 0x2de4299800119aa) (w 0x3c1848add0b02 0x47458e86c2803b 0xa400e805d0d96 0x1d9479682a700a6)) (q (w 0x2b742c087e10ec6 0x76379800f0612 0xd843cf8ecf1375 0x3354522801d0682) (w 0xc7c3b187671972 0x3c1848add0b02 0x76000801b000a 0x2324498836115b5))))) (q (q (q (q (w 0x172445f8b251e7e 0x28dc4aa80850182 0x33543b18a450ed2 0x160418f8b790a66) (w 0x14007830915ba 0x27ba014c0010036 0x13744978085015e 0x1604014801d0f5e)) (q (w 0x1cac0078b7915ba 0x465c8cd5148a 0xc243b1801b0ece 0x465c8322801f) (w 0x33543b187670036 0x100426d88a2803b 0x167c36b86d501fa 0x2edc3cd879f0b42))) (q (q (w 0xa6464891f063e 0x315451f801d04fe 0x24c4592892f0a66 0x3c3b38cb90f5e) (w 0x6c0028a450002 0x36244a6401d8ec6 0x16346c480b08057 0x3044f9895502ee)) (q (w 0x745268a3716b2 0x1d943d78931164a 0x1d9c65c8cd5148a 0x1d8c00785330036) (w 0x96a00ec001000a 0x14c0148f2d06c2 0xb1459285430772 0x1be4517808313fe)))) (q (q (q (w 0x32e466a8a45147e 0x7412e8533078a 0x261c007801b063e 0x1d9c3b18001000a) (w 0x2c9403740298eca 0x291418f8029170e 0x6c3b38cb919aa 0x9740008533078a)) (q (w 0x143b18765003a 0x39e2014c987001e 0x24c47cb8a2d06c2 0x1d9445f8b251192) (w 0x1d9c65c8a450ed2 0xc600087630036 0xac37c8585129d 0xc469080c1147e))) (q (q (w 0x3c00e825d0052 0x29143b28533130e 0x140008cd50ec6 0x3040b4400f808e) (w 0xe7c45f88db125e 0x14cc6d088cb1096 0x247c46480c2803b 0x30426e88bf0df2)) (q (w 0xa042998cf9010a 0x465c8a45145a 0x11c3b1801b0ece 0xa60078cd519de) (w 0xae023800105b9 0xe344398b250041 0x34456d833b1262 0x23243cf85a10682))))))) (q (q (q (q (q (q (w 0x32e466a8a45123e 0x1d8c00d87670002 0x19542b040218a66 0x291401088bf125e) (w 0x1d9c00d80011972 0x2ba2010c5330ec6 0x212c49788c51246 0x26ec01088cb1156)) (q (w 0xa043b18a450d02 0xac516853319aa 0x3c0008cef008e 0xd6c25a88128063) (w 0x1e7c2cf87f706ba 0x232422586450f36 0x24c4497884b123e 0x10cc09a894a807b))) (q (q (w 0x1fdc3228b8d003a 0x16ec305881f147e 0xc40448087007a 0x1d1401483c50056) (w 0xa043b380011972 0x29145938cd5001e 0x6c67780470a66 0x283c0028a430ec6)) (q (w 0x17c4e9400f8ece 0x3354000800f148a 0x764a68d470ec6 0x232c6ab802113fd) (w 0x29143b2828b010e 0x24bc6a3876319aa 0x1d9c04e8931164a 0x400d8005063e)))) (q (q (q (w 0x239c1e0811b1d3e 0x167c06884b50676 0x232465c87690b42 0xd044dd8767013a) (w 0x24bc48f831f0f3e 0x1d8c002800f0036 0x409415440218002 0x844c189f9061e)) (q (w 0x2d541a0835706b2 0xc7c7078e230f3e 0x1400d87671972 0x24c445c801d0002) (w 0x351c596892f123e 0x8666a8763148a 0x260a014c27f0039 0x6c66a8a4500f2))) (q (q (w 0xa400e85850ec6 0xac2db8f268057 0x24bc48f80210052 0x1d8c66a8a45165a) (w 0x8600789d31a8e 0x9c20e8467081d 0x8740bc904b20f6 0xcf415482a70782)) (q (w 0xc3c315833b11ce 0x26141a080d10916 0x16842cf858d0d96 0x388c091904d0f3e) (w 0x743b4831f00da 0x28742998765145e 0x24c459288731a8e 0x2cac49788c9123e))))) (q (q (q (q (w 0x291466a802113a2 0x465c8005001e 0x763b187670036 0x74014802d1309) (w 0x28bc4e885330726 0x29143b28021143a 0x400d8cd50ec6 0x145218d47001e)) (q (w 0x16001879a8003 0x3862007c189007d 0x16b465c401b8282 0x37fc362401d8ba2) (w 0xa634b80ca8043 0xae21185110911 0xb60f1822303c9 0xb40d58fe10215))) (q (q (w 0xac0138ded083e 0x452015c01305fe 0xb401740318126 0xbfc0158037035e) (w 0x145c243402b8026 0xc44127402d888a 0xebc1c4402f80e6 0xe542dd8a7c807b)) (q (w 0x11e2998a0e8083 0xee01d80fb01b1 0xdc28c85f91c65 0x146430b86cc809b) (w 0x83a028c2f30a3e 0x2814513898f05a2 0x14e4d589531386 0xe841f887e504f1)))) (q (q (q (w 0x15e0ae82f506c2 0x4cc0ad8b0b026d 0x1f9480e821515ca 0x10aa02cc5190a3e) (w 0x11d43cd405d9fde 0x17e3ad891f1192 0x1e6c3cf8d2f0975 0x248c4988bfd0c36)) (q (w 0x9d4332406191ba 0xac0a8803080cb 0x3b32015c583005e 0x5742bf812d042a) (w 0x185c2bb8e06805f 0xc6301827507de 0x3c0a033c2a50a9d 0x25c164406d95e2))) (q (q (w 0xf5403681ab0eea 0x4b431a81550062 0x180c028802f0fca 0x1be03d8e968063) (w 0x1ce13a830507dd 0x2ed41d6826d1ea9 0x146428f8037042a 0x294400640798fca)) (q (w 0x7f406f80370936 0xc140c8400d8406 0x1f61b082ad0552 0x20e1be862f03a1) (w 0x27fa042c1a70081 0x82043ca2f14e2 0x3436040218f9a 0x4520400d8d86)))))) (q (q (q (q (q (w 0x40298a5e8113 0x152c188878100a7 0x148403c86710d42 0xe479a87510c4e) (w 0xb2c13685ff0f9a 0x1acc3c040798002 0x6e4188808100a6 0x12ac7ea85530016)) (q (w 0x1af451d83751a1a 0x102c03c8c650dba 0x340c3b5876f0072 0x9b41f985fd0042) (w 0x72c31681810596 0x2e3e6870d0d8a 0x20404d845104bd 0x60a029c7cd0622))) (q (q (w 0x14c18e8127069e 0xd8a029c0010596 0x22203cc1271b16 0x784338808b8f02) (w 0x1e418e8081002e 0x3434088819500a6 0x3274034820106ea 0x2c0fb86c90d82)) (q (w 0x9b40c083f30596 0x1b1431685fd0bfe 0x1db43b781cb0042 0x43e6870d0ed6) (w 0x862378c648017 0x14643df8275003e 0x1d3a00fc00b17ce 0x1f343df86a10042)))) (q (q (q (w 0x1dac5f385190e1a 0x86000801f0016 0x1dbc0448e6f1e85 0x1dac0108b43003e) (w 0x13f2005c00b0f7e 0x43445984a5087a 0x26c0af8ff31c82 0x22ca00fc0330b12)) (q (w 0x319464e800d094a 0x56405c80bd193e 0x17f4005876f20c2 0x722010c70d0f9a) (w 0x8c2a98e530bc2 0x840af85951c82 0x418431a863b003e 0x1dbc01985fd0a32))) (q (q (w 0x2c38687cd0eda 0x1acc520401f8002 0x1244ed40218116 0xce0008b7f1356) (w 0x1264d1814b0111 0x361a010c0010042 0xcc34b80130b12 0x14844cb87830142)) (q (w 0x843b6864d1eca 0xce3b7800b003e 0x1b2c12a82d90825 0x290c4dd89a313a6) (w 0xcc338874f0eae 0xedc6df80210a42 0x1dbc3e6800b003e 0x33840008a410e1a))))) (q (q (q (q (w 0x43a58a4a803f 0x19c460786b28043 0xb640da8e5b04d6 0x844d187cd0d8a) (w 0x1dbc005801f0ed6 0x2c4e980890e1a 0x2b5419388ca8017 0x23242d0891f00be)) (q (w 0x186c13a8e8e803f 0x1dec46d86711cde 0xe450f85b7003e 0x331c3b5870d0f9e) (w 0x2c3b680391486 0x1db401c8a1f008e 0x2c51689d31376 0x340878c648017))) (q (q (w 0xe9c6578aeb00fa 0x1dbc2c8870d0666 0x223452089d30016 0x2e04482430002) (w 0x299a006d0810efd 0x42ca401f8002 0xce00085968043 0x164a01cc0010fcd)) (q (w 0x42c740478002 0x17e0008c1880a7 0x3b0a034c00117d1 0x42ec40798002) (w 0x1fac6ca81908003 0x287a035c02700d6 0x3c7404440818b62 0x2e0058a448117)))) (q (q (q (w 0x218a046c45501dd 0xc14159408f8d2e 0x24e2b581028123 0x20a016c6890059) (w 0xbd4014408385ea 0x25e25b846c8053 0xc204cc0ab0111 0x7c03c4031860a)) (q (w 0x26e2508a1e80f3 0x287a04ec4a9143d 0x129c50f40a18932 0x29e2f88a1e8147) (w 0x287a054c5f3143d 0x127450f40ad8bee 0x2ce0768a1e8163 0x287a05ac0e7143d))) (q (q (w 0x356c50f40b79db6 0x2f62d58a1e8173 0x287a05fc5a9143d 0x166407a40c18b5e) (w 0x262cc80088187 0x392003c599000d 0x3d1c06040c786da 0x1c82540cb817e)) (q (w 0x236430e40078012 0x10346cd40098b3e 0x1464054863a819f 0x34e0aa871681a3) (w 0x2b8206ac09b017d 0x1f3c13a8d7d09de 0x4c34b8c1a81af 0x3762e880be81b3)))))))) (q (q (w 0x400c01b836518ad 0x1b04051809d0136 0x1b0206fc71d1b9e 0x17ac36040e3813a) (w 0x38c64f80b681cf 0x26c36340b7816a 0x2e9c06582ae81c7 0x3b67418efa81d7)) (q (w 0x7740ef8697002d 0x1d7c19485a081e3 0x9c0c6805c81e7 0x39415482a700ee) (w 0x22402482cb06fa 0xbb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,633898146196781232104674689176),(1,15704498285),(2,208922913775708),(3,54709723211336026663592027),(4,29319919527921813883011104),(5,16175161470),(6,12080586817),(7,869297544567791779),(8,15503720569),(13,122608902725799),(14,9371954913422284636255),(15,16108011625),(16,977398781112287384),(20,72846082571938719637774489),(21,70125556755953532657803417),(22,8892371093803075444872),(23,8892344070555104092313),(24,596755108982859428070765797545),(25,1008925627905540248),(28,1157564759124345056),(29,1270046982769172501),(30,77380661164105355500970137),(31,869297544567791780),(32,118488824206714809048744001),(34,8744797139563191902377),(35,1008925627905638552),(36,12886392889),(37,905329640121639065),(38,72846082634994611509248153),(39,117659959255191),(40,8892344068356080853173),(41,1008925627905638600),(42,465523227511552005697920345700783280603160),(43,68009198638809090744451225),(44,72846082607973014214877320),(45,8892235973167320187033),(46,9335011880180735451193),(47,596755109204224871001946128577),(48,1039908021006615114666025156660),(49,869297544567824553),(50,72846082535912671599206553),(51,972894630185443493),(52,8265105232453548146869),(53,7527145386516227129506),(54,972894631259185314),(55,64080189729567344711368853),(57,77380144655278989490167977),(60,1966310),(61,116558635663509),(62,7121285485099551572116),(64,122059347935322),(65,9334971336238478729369),(66,118488824206719757052502081),(67,846820508370933181107439190038),(68,120),(69,12215287865),(70,126451958227017),(71,8892235967670164725913),(72,7527140876318724554900),(73,8560257641233065255107),(75,4132435506966542458946),(76,1491096),(77,129206375243866),(78,129206240960602),(80,113813212455002),(81,129206509461594),(83,123710025162842),(84,123710025097306),(85,12215058553),(86,123710024704090),(87,15385147569005946118168),(88,112713566543962),(89,102815008776282),(90,102814874558554),(91,72846562344939210748944474),(92,873787398823305306),(93,12214804545),(94,14899429466),(95,14899822682),(96,13557252186),(97,837756402579759195),(99,9335011870834282635417),(101,111063157874778),(103,128656552321223),(104,9445818456958437687386),(105,8892407130847639511201),(106,129207516110938),(107,77077913394053206253052062),(108,596758735206785338210514182297),(109,115460680878412492402704443),(110,13556768858),(111,71939794188746145781997658),(112,12886392953),(113,1062978718434410586),(114,959370087005331609),(115,596759038729742038647629684905),(116,7416460412427028340857),(117,584378730387933233991936024666),(118,64382458077957500022628501),(119,126457259958377),(120,72844569826326987182211224),(121,104575551798932478733279283),(124,12765570287955625025562),(128,8892393616748611903657),(144,596756921522908011636685324451),(147,1085491218744877209),(149,14094852773211485650975),(150,8892344072205176938656),(151,1008911882332151963),(161,12986944727088863125535),(178,105565331071033),(182,9445818456959042117839),(183,131953275003048),(189,102266125508775),(190,9371765728147974070329),(194,72845750562080487003160745),(199,1008928926440472734),(210,12214804533),(212,17114333305),(266,112163139592373),(290,479174404018094896419204732813829007401045),(292,12618716983882350755910),(307,16107765881),(311,58337681374402168229200029),(317,1724947384008138837),(337,10201538613),(347,1531274456545517588),(379,38387342839918694645800982),(389,846776247090618516),(433,130306356609221),(437,112162871140533),(450,14228742341),(458,1720444882751332383),(472,4686036005155095937084),(479,1144028117692047546),(488,58337681405927365620785305),(491,4685909891720541683774),(525,2089050),(550,963885232645791938),(564,38386973864503723826880571),(565,8892375605648435757214),(606,871612549930666696256699121741),(609,8892389116999288594608),(626,1540292101295194191),(628,4686036005156035502171),(629,959367338091905177),(643,8892402623947866644649),(650,8892344063958369771673),(653,14093884482799194873915),(659,1022595298862900288690424864850),(664,100066833408057),(678,959377234703098004),(689,115461787683056913834795062),(691,118761551470749),(695,118211795656857),(699,130306625151181),(712,12215287929),(733,210015244501039),(737,12986944728738130567197),(752,13624737989),(757,596759038729724008855957414057),(769,959378883769442473),(772,10441334571815429300290),(779,113262651236535),(780,14093884488297558581335),(795,126457260343417),(854,8892344059559786389657),(870,72846082585455016682127541),(871,15436415097),(900,33854018603831621241389086),(907,132507192058014),(923,17114398841),(997,14314907603774008893458),(1004,139104395993269),(1016,213859441066002),(1027,187475121897532),(1042,72844901930781155104465056),(1049,1144028117624897718),(1052,38388007003771790749769793),(1053,1585355586030780508),(1055,3219739),(1061,231453774987314),(1092,117656267792479),(1095,3383643),(1111,2761035),(1113,873787398487720084),(1116,3449173),(1124,3416411),(1135,3514721),(1153,71939609532131683140452521),(1165,1720444882952609847),(1337,8121098343),(1347,1720444884026351671),(1349,9371999958215322099796),(1363,869299194237984938),(1380,3615985224646505578546),(1387,3383679),(1388,3416405),(1395,1720444883154198590),(1397,1148524020402397338),(1413,113262516822174),(1422,11476992165),(1423,77380144655278989020307616),(1426,3449175),(1431,3137917),(1432,4686036005156035461182),(1439,1531292598890307604),(1441,8892344075503443386521),(1445,16980517057),(1466,1720444884026662999),(1477,8120705049),(1480,1724929240522702916),(1491,1062978718233215141),(1501,106389346379243693456040007),(1515,123159530414173),(1535,15436677241),(1537,1540284404982276118),(1542,959372836052836505),(1544,72846562326919315621159088),(1547,123156108107928),(1552,1720444883825385566),(1557,1711436585126076507),(1560,60755311598650549368701076),(1574,9445818464106941358256),(1580,1720444882751512638),(1582,1013423178809458849),(1586,132507057873052),(1587,1085497268340605086),(1588,132507192090782),(1589,963886874597425235),(1618,819747501359702073),(1620,959372835851509917),(1629,1499238),(1634,1540300897656692758),(1643,117658147291287),(1649,2804229396314603143186),(1651,948291390012129210187790065714),(1662,7121298996997744017558),(1674,109962438058089),(1681,128657827389637),(1686,1720444884026613847),(1728,1720444882952659003),(1729,869298094457921684),(1740,92367097372725),(1746,1540282755446382662),(1752,131405465313438),(1769,139104060137653),(1770,115460680878417993920405614),(1777,878304192523108507),(1793,100065759666233),(1796,4612172461069388365874),(1810,873787398823288983),(1818,72846562344937564031951017),(1823,1711436585126027349),(1826,1878069771338784859),(1847,126455112474729),(1865,14020534418896909189245),(1867,869298094726373530),(1885,15705358435),(1891,123159664648287),(1894,959372836119945369),(1904,873803341943267476),(1910,72846562344933714600403120),(1916,1711491017931202620),(1917,959373385405841557),(1947,115461049885357062149365854),(1954,1085480772847411358),(1964,8892344072204908503199),(1969,846777897163530409),(1982,633893007081312119729128022171),(1983,8265105231898758324310),(1997,8486367067297953923135),(2000,123709353795737),(2006,12886278265),(2032,873798943896707223),(2038,8634112156673470488634),(2040,9445818456959444771017),(2044,139104060276917),(2051,71333560148283137287602345),(2059,72846082535912671397879968),(2062,72846082585455016682102953),(2073,117111478722713),(2085,873797844385079445),(2088,846776247090651289),(2111,105565196853305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1de4e982ef1299 0x153207acfa10112 0x34543bd40f78846 0x1d407b808901f7) (w 0x63c05f40f780ba 0x1dbc77083bf0186 0x4bc06281d30592 0x13142108fe11166)) (q (w 0x15bc07b81890aa6 0x13ac03a80c701ca 0x3d401180490596 0x126044807700ba) (w 0x1dfa02ec06d004d 0x2832024c0890092 0x286a036cae718b2 0x2f2061c5d30baa))) (q (q (w 0x2832062c0c11a46 0x31e69687af0baa 0x396060813b18cd 0x224024907f0efd) (w 0x2dc0598c688093 0x2de04d80c10167 0x1dea07ac5e10195 0x1dfc04440f7803e)) (q (w 0x1e4008808881fb 0x3fc3ec800c81ff 0x28b4081c08913a6 0x2ea083c889020b) (w 0x41e4e981070eea 0x1fc065812f1861 0x120c0438385018a 0xf5c498842d164a)))) (q (q (q (w 0x374c3d48f9b1e6e 0x4c50886e50a3a 0x1244a787750106 0x1512009c0ff0206) (w 0xa3467187f10f96 0x10c2e189bb086a 0x212c46f8dd31b4a 0x12bc37288b9164a)) (q (w 0x24c449a852b05ee 0x25346108a0f0106 0x3bc0098a3d0eea 0xb943388e6f011a) (w 0x1dfc3bd800d0596 0x27f405d8b8b145a 0x41c07f81030092 0x464e980111d76))) (q (q (w 0x23242a1803b01f1 0x237446d88b90027 0xf24020861d107e 0x1ecc1ca8d810e02) (w 0x1062d9852d0f5e 0xff4249845d012d 0x237c2a0859f0c36 0x24bc49a88b91192)) (q (w 0x1dec29680411262 0x27f451e85b30efe 0x1cac0818049145a 0x274c008810701fe) (w 0x2752008c089148a 0x1064e889cd0c32 0x14b457385b31721 0x14b456c80128087))))) (q (q (q (q (w 0x18741e4877e8027 0xe5441f801311b6 0x16cc2ea8ae7010a 0x2162df84bc8027) (w 0x39436d80d51ff1 0x25ac4a680830136 0x1b6c3bf82ed05de 0x3407f801101c2)) (q (w 0x22006c08913a6 0x4c1e4870909be 0xe5457385bb0f5e 0x262d985d50a5a) (w 0x186c1fe86090075 0x15042cf80f90286 0x232446f80850a86 0x24c449789351172))) (q (q (w 0x16cc2ea852d0012 0x125c457850e8013 0x23242cf83fd09a6 0x10c49784b708ba) (w 0xe4428d84690ef6 0x14b42ea85b30012 0x1cac02489fd020a 0x3400886a501fe)) (q (w 0x22452289d30efe 0x31aa004c0890352 0x3d42a7400d8a5a 0x4e07482668023) (w 0xee2c880ab0012 0x28fc01d8a731975 0xeac1fa403b8112 0x2d2c01d404382aa)))) (q (q (q (w 0xee52180098012 0x692024c7730115 0x224041c9870ee6 0x16c00d86ac810b) (w 0x41fc6cc8b430a2a 0x6e4c382a30efe 0x16e05a8c650165 0x6e042801b17fd)) (q (w 0x21613a831101b1 0x37a00dc01b0111 0x201c15b40878e16 0x2362e082950526) (w 0x1ebc329864f1591 0x28b4763877b19ce 0xf406b4097941e 0x21404b8a450f9e))) (q (q (w 0x1dcc4a68a3b0eea 0x3664175869704ea 0x2f5c5168987011a 0x22c00d907f1486) (w 0x6e4fe80090efe 0x22c01ec77317fd 0x6e044801b0efe 0x22400d808300f1)) (q (w 0xb47a28c108037 0x49c7ac80150e2e 0x38d200ac6890af6 0x1a2c36580030e16) (w 0x1b2c0438002805b 0x21636e80b680f3 0x2552043c0090ddd 0x244d6408d8012)))))) (q (q (q (q (q (w 0x260048038812f 0x275a01cc3a10671 0x185c1fa40418082 0x18f2059c7e501a2) (w 0x1f9429085fb0ae2 0x9ec3d740b582aa 0x34b454389b6816f 0x1a5c01540bb8ac6)) (q (w 0x22c00d8bff129a 0x3f46cc82eb20fe 0x3f40248089130e 0x27ea00dc08301ee) (w 0xae615879b0b72 0xa4400dc01b0111 0x3bb46d880f08093 0x15dc033815502da))) (q (q (w 0x40740398b1f0a3e 0x9d401783050ad2 0x62402e40678036 0x1d5202ec01b031a) (w 0x20e365800318d2 0x1443f282f30086 0x29c7f840438036 0x1ee03d80bc80a3)) (q (w 0x56c36680d10c2d 0x6c3f282f30046 0x6c04e80ea8117 0x2f60748098814f) (w 0x6c00a80450201 0x141c0699016802b 0x2b400040c58036 0x1aa000c7e502aa)))) (q (q (q (w 0xa9c0538189031a 0x1ae00d8305042a 0x39a053cbd70009 0x2b600d870b008a) (w 0x6a068c70b01cd 0x1c3c3a940d38c06 0x3a45ff40d58a2e 0x380c00d877501af)) (q (w 0x2ffa06cc7750efe 0x32a06fc01b0096 0x154c07680b18162 0x39600d86030846) (w 0x3c40d580b11df5 0x108c2a980e5054a 0x2c600d860304ea 0x2c4019801100d1))) (q (q (w 0x32c15440118036 0x3dfa019c01b042a 0x51431086230bb6 0x1cc3a3806a8197) (w 0xe142298617030a 0x11c019809d0146 0x1ae00d82150022 0x145c30b80cb07d9)) (q (w 0x33c1c2818509fe 0x29c49388df0066 0x11c13a821500d6 0x37c3bf82cb0022) (w 0x3c2019c01b01b2 0x1b740718ba702f6 0x912035c02504ea 0x237c5ba8a8b0b82))))) (q (q (q (q (w 0x249c45c8b2515ae 0x176c0538923123a 0x27404d806a813b 0x11c34b8033141e) (w 0x37c3bf82cb0022 0x28b45228bff01b2 0xbc44b540118d9e 0x20ec4124033929a)) (q (w 0xec449a834111be 0x185c3a986f3018e 0x16dc13a8c6501aa 0x3cc03640478036) (w 0x24747f6892f111e 0x1470484e91c8a 0x14740238ebb0006 0x283c33880ef0a66))) (q (q (w 0x4406185b70ef6 0x1dfc1658ca901b2 0x27f2023c01b0c06 0x2c9466280a5167e) (w 0x184507894d1172 0x28b406185b7008e 0x4406f83c50efe 0x1b3c522804901b2)) (q (w 0x2ac06b801a8023 0x1ec04840118022 0x28405f40478036 0x142024c08b008e) (w 0x1460088bff0fca 0x194030c12d0429 0x1ae00d857502ba 0x2c2c0aa812d0c05)))) (q (q (q (w 0x17403380f11066 0x9d43f285690ace 0x2512033c01b00d6 0x3fc203dc99b05be) (w 0x20c37980b70ba2 0x1f942908507016a 0x19c03d8bff04ea 0x1dd4028806b02fa)) (q (w 0x146008877f0596 0x134136806107ed 0x57400c80cd012a 0x1dd465280e90aea) (w 0x1f943bf82cb00a2 0x2ca00cc01b0022 0x2ffa026c27502ba 0x1dfc165804d0162))) (q (q (w 0x11c054861680a3 0x11e00d808b203a 0x247456b80dd0f5d 0x122030c3410f3a) (w 0x18403986170152 0x1343f28047098e 0x6c28386f30202 0x9d4021805117fe)) (q (w 0x44522877f0596 0xc42bd8bfe808f 0x179405b40318036 0x304437989fd141e) (w 0xc43bd867101de 0x11c52282750086 0x317200cc0190022 0x407480b883304a2))))))) (q (q (q (q (q (q (w 0x35a018c01b042a 0x64701801b0032 0x49c00840198efe 0x1dfa008c0190c6e) (w 0xec00880190066 0x6603b877e8023 0x2752019c6530491 0x28bc4ff8a111072)) (q (w 0x2b5c5228dd50066 0x3a4c491891d164a 0x40cc03b40438ef6 0x443bf877b01de) (w 0x443ba80430036 0xa45ff40438076 0x4400c801b0086 0x4407080111f5a))) (q (q (w 0x48200cc7730023 0x42021c01b035a 0xb7c04640478ee2 0x144c3a94049812e) (w 0x64701404d8e2a 0x6c00c80e90efe 0x6c264806880a3 0x55c419826e80c3)) (q (w 0x1d403080910a46 0x4e408c40618036 0x1d410a809107a2 0x2ea033c01b02a2) (w 0x2e43ce806b965e 0x389476688b30682 0x1a2039c01b00ea 0x6c00180730842)))) (q (q (q (w 0x1bcc38b8067148a 0x11405680610ea6 0xb2c02182750d16 0x44028803b0efe) (w 0x18600d8019008e 0x130c632821520a1 0x6c13a868b01a2 0x55c803802680cf)) (q (w 0xd4419820d104a 0x85413a87530a46 0x3d8c04340278036 0x10c3458215004e) (w 0x1443bf82cb00ce 0x9e00d80110032 0x2043d98b2f0055 0xe342268de3003a))) (q (q (w 0x63c0d8890308d6 0x32201ac68b006e 0x1a600d904b1c4a 0x29c4918b250491) (w 0x1ce01d840f085a 0xc01a815100d2 0x9410580230076 0x11c030805300ce)) (q (w 0x17ac3bf82cb0086 0x1d4c264804d00a2 0x9c13a80110d16 0x3241f4830a8047) (w 0x246c4ce40258036 0x26ec5928ad71806 0xac491891d145a 0x1fc027801d0182))))) (q (q (q (q (w 0x3134021904b004a 0x8c26382750d16 0x19c01d8003148a 0xb2c00c804700a6) (w 0x4402880610efe 0xd8c039801b004e 0x19c5228023098e 0x440288061008e)) (q (w 0x2f5c598401d804e 0x2b5c06d89ba8047 0xf441a08ef9123a 0x1bcc38b8023071a) (w 0x19c0018a45003a 0x14401d827500c2 0x380c00c80470022 0x17a001c77f0032))) (q (q (w 0x147c62687170282 0xbc3568065042a 0x1f9413a868b0096 0x1ac000401d8036) (w 0xd0437987170f3a 0xb40628507002a 0x554010812c8003 0x1d6438b8031008a)) (q (w 0x400b80590eae 0x1f9400e817d0092 0xb2c34582750006 0x11c00c80110efe) (w 0x3a407d40018036 0x400c877f194a 0x1dfc00c81650036 0xe3b980f70003)))) (q (q (q (w 0x99a008c01b017a 0x99a000c0110002 0xc0b240118096 0x1dbc000c77f0002) (w 0x12c39b80008007 0x1dfc0018e030036 0x1dfc3b78530802b 0x592000c0150002)) (q (w 0x63bf80010006 0x2bac1d387cf1ef9 0xe00d827506c2 0x3b1c4f48bbb0491) (w 0x2c9446f8a450ee2 0x1e43cd8923124e 0x1dec0778a2d17ae 0x303418380650006))) (q (q (w 0x6c00083610096 0x1b2c48e8e3e802b 0xd8400580d10a4e 0x2e00d852d0002) (w 0x1452285271239 0x3bc00a852d0016 0x27f43bd8bd7145a 0x1940018c0d0096)) (q (w 0x6c0008361060e 0x1dcc36740038076 0x3ec00d800301d2 0x6c00880038006) (w 0xfbc0b780388017 0x6c18383610742 0x2c00080090026 0x99a004c01b0006)))))) (q (q (q (q (w 0x2402b80e90006 0x2600d800b0002 0xfb40388151000d 0x2a9c58e816f055e) (w 0xd8420d8aeb074e 0x2c004801b060e 0x2001c0010006 0x6c000836b010a)) (q (w 0xdc05180c0800f 0x16c003833b0766 0x20e402040078002 0x1448e8ad7145a) (w 0x283c5eb8a45000e 0x1dd43b9808f13fa 0x1600d80032066 0x14003c00301c1))) (q (q (w 0x263b980ee800b 0xc07080050079 0x14014803c800b 0x1601d80070036) (w 0x139411e803300a9 0x1b406385e50256 0x22fc4978a45001a 0x27f43bd80af141e)) (q (w 0x1cac04f82b10eea 0x6c002903308aa 0x16003803d000e 0x1400d8029000d) (w 0x1dec00480e0800b 0x3eb401d80050006 0xc0d440058006 0xc1400d4003800a)))) (q (q (q (w 0x261b0801a800b 0x6a005cca90035 0x3bec00d400d80c6 0x4e01f801a8023) (w 0x6a00acd830035 0x1f400d400f801e 0x1dcc00180f6802f 0x18c402e4003800e)) (q (w 0x73c1f783ed182e 0xe8474b8cd719fa 0x2c00980090006 0x52002c001000a) (w 0x4004800300de 0x24c00280aa800f 0x147433880170022 0x34007800301a6))) (q (q (w 0x7c737800101de 0xc04c40018ef6 0x1dfc0018076800b 0x2aa000c0010013) (w 0x240008003000e 0x43b980048003 0x112 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h110 h114 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1043,Z4118,Z1043,Z1043⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z478,Z3596,Z478,Z478⟩,(R u57 Z1220 57),Z1847,Z2665⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,Z2016,Z2820⟩,⟨⟨Z847,Z4053,Z847,Z847⟩,Z1528,Z2263,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4134,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z528,Z3654,Z528,Z528⟩,(R Z1294 u58 58),Z1886,(R Z2697 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2054,Z2853⟩,⟨⟨Z913,Z4069,Z913,Z913⟩,Z1561,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),(R (R Z4150 u50 50) u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨Z569,Z3719,Z569,Z569⟩,(R Z1348 u59 59),(R u6 Z1925 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4019,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R (R Z2138 u44 44) u58 58),Z2893⟩,⟨⟨Z952,Z4086,Z952,Z952⟩,Z1585,Z2341,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z440,Z3524,Z440,Z440⟩,⟨Z1181,Z4166,Z1181,Z1181⟩,(R Z1821 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,Z1386,(R u7 Z1976 7),Z2787⟩,⟨⟨(R Z787 u72 72),Z4036,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1508,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z1000,Z4102,Z1000,Z1000⟩,Z1625,Z2392,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4122,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z493,Z3615,Z493,Z493⟩,(R u57 Z1231 57),Z1851,Z2679⟩,⟨⟨(R u6 Z651 6),Z3833,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,Z2025,Z2829⟩,⟨⟨Z873,Z4057,Z873,Z873⟩,Z1532,Z2267,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1744 u66 66) u114 114),Z2468⟩,⟨⟨(R Z550 u44 44),Z3670,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1318 u89 89) u122 122),Z1895,Z2703⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,(R Z2062 u72 72),Z2858⟩,⟨⟨Z925,Z4073,Z925,Z925⟩,Z1565,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z391,Z3472,Z391,Z391⟩,⟨(R u71 Z1150 71),Z4154,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3733,Z576,Z576⟩,(R Z1369 u89 89),(R u70 Z1944 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z755,Z4023,Z755,Z755⟩,Z1487,Z2158,Z2902⟩,⟨⟨Z966,Z4090,Z966,Z966⟩,Z1593,Z2346,Z3295⟩⟩,⟨⟨⟨Z451,Z3568,Z451,Z451⟩,Z1194,Z1830,(R u123 Z2638 123)⟩,⟨⟨Z618,Z3786,Z618,Z618⟩,Z1390,(R u71 Z1988 71),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z798 1),Z4040,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2250,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z1004,(R (R Z4106 u50 50) u114 114),Z1004,Z1004⟩,Z1629,Z2396,Z3312⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3373,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1067 6),Z4126,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2433⟩,⟨⟨Z503,Z3632,Z503,Z503⟩,Z1269,Z1863,Z2683⟩,⟨⟨(R u70 Z667 70),Z3840,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,Z2038,Z2836⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4061,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1538,Z2271,Z3095⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,Z1751,Z2480⟩,⟨⟨Z554,Z3690,Z554,Z554⟩,Z1322,(R u6 Z1912 6),Z2713⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R u57 Z2074 57),Z2871⟩,⟨⟨Z931,Z4077,Z931,Z931⟩,Z1571,(R (R Z2328 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3495,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1797 u67 67),Z2597⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1378,Z1958,Z2761⟩,⟨⟨Z771,Z4028,Z771,Z771⟩,Z1492,(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z979,Z4094,Z979,Z979⟩,(R Z1610 u64 64),Z2382,Z3300⟩⟩,⟨⟨⟨Z459,Z3574,Z459,Z459⟩,Z1202,Z1836,Z2647⟩,⟨⟨(R Z627 u69 69),Z3792,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u71 Z1997 71),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z808 1),Z4045,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2254,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z1025 u5 5),Z4110,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2409,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3380,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1077 6),Z4130,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1716 u2 2) u50 50),Z2439⟩,⟨⟨(R Z524 u67 67),Z3642,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1280,Z1880,Z2693⟩,⟨⟨(R Z682 u110 110),Z3866,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1422,Z2045,Z2840⟩,⟨⟨Z898,Z4065,Z898,Z898⟩,Z1549,Z2276,Z3178⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3437,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4146,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u3 3),(R Z2484 u110 110)⟩,⟨⟨Z560,Z3710,Z560,Z560⟩,(R Z1344 u59 59),(R u6 Z1920 6),Z2729⟩,⟨⟨(R u71 Z726 71),Z4015,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57),(R Z2883 u64 64)⟩,⟨⟨(R Z948 u67 67),Z4082,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1581,Z2335,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z431,Z3517,Z431,Z431⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,Z1803,Z2610⟩,⟨⟨(R Z601 u5 5),Z3758,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1382,(R u7 Z1968 7),(R Z2776 u50 50)⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,Z1497,(R (R Z2191 u44 44) u59 59),Z2911⟩,⟨⟨Z994,Z4098,Z994,Z994⟩,Z1618,Z2387,Z3304⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3579,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1212 u72 72),Z1841,Z2655⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,(R u71 Z2003 71),Z2811⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2259,Z3052⟩,⟨⟨Z1035,Z4114,Z1035,Z1035⟩,Z1640,Z2413,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1045,Z4119,Z1045,Z1045⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨Z481,Z3602,Z481,Z481⟩,(R u57 Z1223 57),Z1848,Z2666⟩,⟨⟨(R u6 Z647 6),Z3828,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,Z2019,Z2821⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,Z1529,Z2264,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z529,Z3661,Z529,Z529⟩,Z1307,Z1889,(R Z2699 u114 114)⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1429,(R Z2059 u72 72),Z2854⟩,⟨⟨Z916,(R (R Z4070 u50 50) u114 114),Z916,Z916⟩,Z1562,(R Z2301 u61 61),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3446,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1144 71),(R (R Z4151 u50 50) u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨Z570,Z3721,Z570,Z570⟩,Z1365,(R u70 Z1935 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z735,Z4020,Z735,Z735⟩,Z1482,(R (R Z2140 u44 44) u58 58),Z2895⟩,⟨⟨Z953,Z4087,Z953,Z953⟩,Z1586,Z2342,Z3291⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3563,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1190,Z4167,Z1190,Z1190⟩,(R Z1824 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z612,Z3765,Z612,Z612⟩,Z1387,(R u7 Z1977 7),Z2788⟩,⟨⟨(R Z789 u72 72),Z4037,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1509,(R u123 Z2206 123),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z1001,Z4103,Z1001,Z1001⟩,Z1626,Z2393,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1055 u69 69),Z4123,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2429⟩,⟨⟨(R Z495 u3 3),Z3616,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1232 57),Z1852,Z2680⟩,⟨⟨(R u6 Z653 6),Z3835,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,Z2028,Z2833⟩,⟨⟨Z876,Z4058,Z876,Z876⟩,Z1533,Z2268,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4139,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1745 u66 66) u114 114),Z2470⟩,⟨⟨(R Z551 u44 44),Z3684,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1319 u89 89) u122 122),(R Z1900 u69 69),Z2704⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R u57 Z2067 57),Z2859⟩,⟨⟨Z926,Z4074,Z926,Z926⟩,Z1566,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3211⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3485,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,(R Z2511 u50 50)⟩,⟨⟨Z577,Z3735,Z577,Z577⟩,Z1375,(R u70 Z1947 70),Z2753⟩,⟨⟨Z758,Z4024,Z758,Z758⟩,Z1488,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2904⟩,⟨⟨Z973,Z4091,Z973,Z973⟩,Z1595,Z2348,Z3296⟩⟩,⟨⟨⟨Z453,Z3569,Z453,Z453⟩,Z1196,Z1832,Z2639⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,Z1391,(R u71 Z1991 71),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z802 1),(R (R Z4041 u50 50) u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2251,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z1009,Z4107,Z1009,Z1009⟩,Z1633,Z2398,Z3313⟩⟩⟩,⟨⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨(R u6 Z1069 6),Z4127,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2434⟩,⟨⟨Z506,Z3633,Z506,Z506⟩,Z1270,Z1866,Z2690⟩,⟨⟨(R u70 Z670 70),Z3841,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,Z2040,Z2837⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4062,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1541,Z2272,Z3098⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3428,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4143,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2481⟩,⟨⟨Z555,Z3696,Z555,Z555⟩,Z1325,(R u6 Z1914 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R u57 Z2076 57),Z2875⟩,⟨⟨Z933,Z4078,Z933,Z933⟩,Z1572,Z2330,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3501,Z421,Z421⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R Z1798 u67 67),Z2600⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,Z1379,(R u7 Z1962 7),Z2762⟩,⟨⟨Z772,Z4029,Z772,Z772⟩,Z1493,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2908⟩,⟨⟨Z980,(R (R Z4095 u50 50) u114 114),Z980,Z980⟩,(R Z1612 u64 64),Z2383,Z3301⟩⟩,⟨⟨⟨Z460,Z3575,Z460,Z460⟩,Z1204,Z1837,Z2652⟩,⟨⟨(R Z628 u69 69),Z3803,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,Z2255,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R Z1027 u5 5),Z4111,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2410,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z4131,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1718 u2 2) u50 50),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z525 u67 67),Z3645,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1291 u58 58),Z1881,(R Z2694 u114 114)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1423,Z2048,Z2841⟩,⟨⟨Z900,Z4066,Z900,Z900⟩,Z1550,Z2280,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3439,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),(R (R Z4147 u50 50) u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1769 u3 3),(R Z2485 u110 110)⟩,⟨⟨Z565,Z3713,Z565,Z565⟩,(R Z1345 u59 59),(R u6 Z1921 6),Z2730⟩,⟨⟨(R u71 Z727 71),Z4016,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57),(R Z2884 u64 64)⟩,⟨⟨(R Z949 u67 67),(R (R Z4083 u50 50) u114 114),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1582,Z2337,(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z433,Z3519,Z433,Z433⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,Z1805,(R Z2615 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,(R u7 Z1971 7),Z2781⟩,⟨⟨Z781,Z4033,Z781,Z781⟩,Z1499,(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z996,Z4099,Z996,Z996⟩,Z1621,Z2388,Z3305⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3589,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1213 u72 72),Z1842,Z2656⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,(R u71 Z2004 71),Z2814⟩,⟨⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2260,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1037,Z4115,Z1037,Z1037⟩,(R u1 Z1644 1),Z2415,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3335,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1048,Z4120,Z1048,Z1048⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨Z484,Z3613,Z484,Z484⟩,(R u57 Z1225 57),Z1849,Z2667⟩,⟨⟨(R u6 Z648 6),Z3829,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,Z2022,Z2823⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4055,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1530,Z2265,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4136,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1742 u66 66) u114 114),Z2466⟩,⟨⟨Z530,Z3666,Z530,Z530⟩,Z1312,Z1890,Z2700⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,(R Z2060 u72 72),Z2855⟩,⟨⟨(R Z923 u3 3),Z4071,(R Z923 u3 3),(R Z923 u3 3)⟩,Z1563,(R Z2302 u61 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1146 71),(R (R Z4152 u50 50) u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3722,Z574,Z574⟩,(R u123 Z1366 123),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1485,(R (R Z2141 u44 44) u58 58),Z2897⟩,⟨⟨Z962,Z4088,Z962,Z962⟩,Z1587,Z2343,Z3292⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3564,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1191,Z1828,(R u123 Z2628 123)⟩,⟨⟨Z613,Z3767,Z613,Z613⟩,Z1388,(R u7 Z1978 7),Z2793⟩,⟨⟨(R Z790 u72 72),Z4038,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1510,(R u123 Z2216 123),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z1002,Z4104,Z1002,Z1002⟩,Z1627,Z2394,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3353,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1056 u69 69),Z4124,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨(R Z496 u3 3),Z3619,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1234 57),Z1857,Z2681⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R Z2033 u8 8),Z2834⟩,⟨⟨Z882,Z4059,Z882,Z882⟩,Z1534,Z2269,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),(R (R Z4140 u50 50) u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2471⟩,⟨⟨(R Z552 u44 44),Z3686,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R Z1901 u69 69),Z2706⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R u57 Z2070 57),Z2860⟩,⟨⟨Z928,Z4075,Z928,Z928⟩,Z1569,(R (R Z2326 u110 110) u125 125),Z3231⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1794 u67 67),Z2594⟩,⟨⟨Z578,Z3737,Z578,Z578⟩,Z1376,(R u70 Z1950 70),Z2755⟩,⟨⟨(R Z760 u8 8),(R (R Z4025 u50 50) u114 114),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1490,(R (R Z2165 u105 105) u110 110),Z2905⟩,⟨⟨Z976,Z4092,Z976,Z976⟩,Z1599,Z2351,Z3298⟩⟩,⟨⟨⟨Z454,Z3570,Z454,Z454⟩,Z1198,Z1833,(R u123 Z2640 123)⟩,⟨⟨Z622,Z3789,Z622,Z622⟩,Z1393,(R u71 Z1993 71),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z804 1),Z4042,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2252,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z1017,Z4108,Z1017,Z1017⟩,Z1634,Z2399,Z3314⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3376,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1073 6),Z4128,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1698,Z2435⟩,⟨⟨Z507,Z3635,Z507,Z507⟩,Z1272,(R Z1874 u5 5),Z2691⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,Z2042,Z2838⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4063,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1544,Z2273,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4144,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R Z2482 u110 110)⟩,⟨⟨Z556,Z3707,Z556,Z556⟩,Z1330,(R u6 Z1915 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R u57 Z2078 57),(R Z2880 u64 64)⟩,⟨⟨Z935,Z4079,Z935,Z935⟩,Z1575,Z2331,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3510,Z424,Z424⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,Z1799,Z2606⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,Z1380,(R u7 Z1965 7),Z2767⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1494,Z2170,Z2909⟩,⟨⟨Z981,Z4096,Z981,Z981⟩,Z1616,Z2385,Z3302⟩⟩,⟨⟨⟨Z463,Z3577,Z463,Z463⟩,Z1207,Z1838,Z2653⟩,⟨⟨(R Z630 u69 69),Z3806,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1404,(R u71 Z2000 71),Z2807⟩,⟨⟨Z814,Z4047,Z814,Z814⟩,Z1519,Z2256,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z1032,Z4112,Z1032,Z1032⟩,Z1638,Z2411,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z526 u67 67),Z3651,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1292 u58 58),Z1883,(R Z2695 u114 114)⟩,⟨⟨(R u7 Z688 7),Z3873,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1425,Z2049,Z2845⟩,⟨⟨Z902,Z4067,Z902,Z902⟩,Z1552,Z2283,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3441,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),(R (R Z4148 u50 50) u114 114),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2486⟩,⟨⟨Z566,Z3716,Z566,Z566⟩,(R Z1346 u59 59),(R u6 Z1923 6),Z2736⟩,⟨⟨(R u71 Z729 71),Z4017,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2117,Z2886⟩,⟨⟨(R Z950 u67 67),Z4084,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1583,Z2339,Z3247⟩⟩,⟨⟨⟨Z434,Z3521,Z434,Z434⟩,⟨Z1174,Z4164,Z1174,Z1174⟩,Z1811,(R Z2616 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3760,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1384,(R u7 Z1973 7),Z2782⟩,⟨⟨Z784,Z4034,Z784,Z784⟩,Z1500,(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z998,Z4100,Z998,Z998⟩,Z1622,Z2389,Z3306⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3591,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1214 u72 72),Z1844,Z2657⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1408,Z2005,Z2815⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4051,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,Z2261,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1039,(R (R Z4116 u50 50) u114 114),Z1039,Z1039⟩,(R u1 Z1647 1),Z2416,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4121,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨Z490,Z3614,Z490,Z490⟩,(R u57 Z1229 57),Z1850,Z2678⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2023,Z2824⟩,⟨⟨Z872,(R (R Z4056 u50 50) u114 114),Z872,Z872⟩,Z1531,Z2266,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3410,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1099 70),Z4137,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1743 u66 66) u114 114),Z2467⟩,⟨⟨Z533,Z3668,Z533,Z533⟩,(R (R Z1317 u89 89) u122 122),Z1892,Z2701⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,(R Z2061 u72 72),Z2857⟩,⟨⟨(R Z924 u3 3),Z4072,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1564,Z2317,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3470,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1780,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3724,Z575,Z575⟩,(R u123 Z1368 123),(R u70 Z1941 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z749,Z4022,Z749,Z749⟩,Z1486,(R Z2142 u58 58),Z2899⟩,⟨⟨Z965,Z4089,Z965,Z965⟩,Z1588,Z2345,Z3294⟩⟩,⟨⟨⟨Z450,Z3566,Z450,Z450⟩,Z1193,Z1829,(R u123 Z2637 123)⟩,⟨⟨Z616,Z3784,Z616,Z616⟩,Z1389,Z1979,Z2794⟩,⟨⟨(R u1 Z795 1),Z4039,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R Z2218 u105 105),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z1003,Z4105,Z1003,Z1003⟩,Z1628,Z2395,Z3311⟩⟩⟩,⟨⟨⟨⟨Z161,Z3372,Z161,Z161⟩,⟨(R u6 Z1063 6),(R (R Z4125 u50 50) u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2431⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,(R u57 Z1235 57),Z1858,Z2682⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R Z2034 u8 8),Z2835⟩,⟨⟨(R Z892 u66 66),Z4060,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1535,Z2270,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3424,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1105,Z4141,Z1105,Z1105⟩,Z1748,Z2479⟩,⟨⟨(R Z553 u44 44),Z3689,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1321 u122 122),Z1905,Z2707⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R u57 Z2072 57),Z2863⟩,⟨⟨Z929,Z4076,Z929,Z929⟩,Z1570,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1796 u67 67),Z2595⟩,⟨⟨Z579,Z3739,Z579,Z579⟩,Z1377,(R Z1952 u110 110),Z2756⟩,⟨⟨Z769,Z4026,Z769,Z769⟩,Z1491,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2906⟩,⟨⟨Z978,Z4093,Z978,Z978⟩,(R Z1609 u64 64),Z2353,Z3299⟩⟩,⟨⟨⟨Z457,Z3572,Z457,Z457⟩,Z1200,Z1834,(R Z2643 u113 113)⟩,⟨⟨Z625,Z3791,Z625,Z625⟩,Z1394,(R u71 Z1994 71),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z806 1),Z4044,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2253,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z1022,Z4109,Z1022,Z1022⟩,Z1635,Z2401,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3378,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1076 6),Z4129,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1704,Z2437⟩,⟨⟨(R Z522 u67 67),Z3641,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1275,(R Z1875 u5 5),Z2692⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2043,Z2839⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4064,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1547,Z2274,Z3158⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3434,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1124 7),Z4145,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,(R Z2483 u110 110)⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,Z1336,(R u6 Z1918 6),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1475 u89 89),(R u57 Z2080 57),(R Z2881 u64 64)⟩,⟨⟨(R Z945 u67 67),Z4080,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1576,Z2332,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z425,Z3512,Z425,Z425⟩,⟨Z1168,Z4161,Z1168,Z1168⟩,Z1800,Z2607⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,Z1381,(R u7 Z1967 7),Z2768⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1496,Z2185,Z2910⟩,⟨⟨Z984,Z4097,Z984,Z984⟩,Z1617,Z2386,Z3303⟩⟩,⟨⟨⟨Z466,Z3578,Z466,Z466⟩,(R Z1210 u72 72),Z1839,Z2654⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,Z1405,(R u71 Z2002 71),Z2808⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2258,(R u123 Z3050 123)⟩,⟨⟨Z1034,Z4113,Z1034,Z1034⟩,Z1639,Z2412,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3385,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1091 70),(R (R Z4133 u50 50) u114 114),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R Z2459 u64 64)⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,(R Z1293 u58 58),Z1884,(R Z2696 u114 114)⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,Z2051,Z2847⟩,⟨⟨Z907,Z4068,Z907,Z907⟩,Z1553,(R Z2297 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3443,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),(R (R Z4149 u50 50) u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,(R Z2487 u110 110)⟩,⟨⟨Z567,Z3718,Z567,Z567⟩,(R Z1347 u59 59),(R u6 Z1924 6),Z2742⟩,⟨⟨(R u71 Z730 71),Z4018,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),Z2124,Z2891⟩,⟨⟨Z951,Z4085,Z951,Z951⟩,Z1584,Z2340,(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z437,Z3522,Z437,Z437⟩,⟨Z1176,Z4165,Z1176,Z1176⟩,(R Z1820 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z609,Z3762,Z609,Z609⟩,Z1385,(R u7 Z1974 7),Z2783⟩,⟨⟨(R Z786 u72 72),Z4035,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1502,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z999,Z4101,Z999,Z999⟩,Z1623,Z2390,Z3307⟩⟩,⟨⟨⟨Z474,Z3593,Z474,Z474⟩,(R Z1215 u72 72),Z1846,Z2664⟩,⟨⟨(R u6 Z642 6),Z3826,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,Z2011,Z2817⟩,⟨⟨Z845,Z4052,Z845,Z845⟩,Z1526,Z2262,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1041,Z4117,Z1041,Z1041⟩,(R u1 Z1650 1),Z2418,Z3328⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
