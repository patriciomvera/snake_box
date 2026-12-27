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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (lf 12819243183) (lf 118211393151171) (lf 136905372803241)) (node (node (lf 87421443301523) (lf 136349643374616) (lf 87421443301523) (lf 87421443301523)) (lf 12819292327) (lf 5302214727) (lf 140203773485231)) (node (node (lf 12684861589) (lf 1572928) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 136903762043033) (lf 17249050861)) (node (node (lf 56628540203047) (lf 136355146301546) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 140202699612375) (lf 3227925))) (node (node (node (lf 1679517) (lf 3441003) (lf 1679517) (lf 1679517)) (lf 132503030849709) (lf 114912455598217) (lf 130307900137643)) (node (node (lf 88520954929301) (lf 138549740404776) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 53331750412361) (lf 132507057856721)) (node (node (lf 12819095703) (lf 138551887888456) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 12765570287405265141786) (lf 141304359002361)) (node (lf 97318121824421) (lf 106115691389105) (lf 123710025179297) (lf 3260715))) (node (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 12175328513094859710530) (lf 132507057873069)) (node (node (lf 7969822190145161560200) (lf 139650057355316) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 1080987069898670284) (lf 2089209)) (node (node (lf 123708011454617) (lf 128657222615126) (lf 123708011454617) (lf 123708011454617)) (lf 7084401006900703232156) (lf 15101239453) (lf 141303956119745)) (node (lf 96218878664867) (lf 5033746499) (lf 61029942616163) (lf 3277117))) (node (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524820) (lf 7315497029) (lf 69826438324327)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 14295802005) (lf 8121024568)) (node (node (lf 29140078370853) (lf 131956428636256) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 53332690001951) (lf 3514795)) (node (lf 11611234469) (lf 954875284611965122) (lf 66528037642343) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 1646665) (lf 1117020816129196200)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558581) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 2214846491) (lf 136352327729216) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 136903762026649) (lf 2089087)) (node (node (lf 127004935774371) (lf 138554572243056) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 8265145767599913156766) (lf 3522841))) (node (node (node (lf 148439304618014) (lf 3285391) (lf 148439304618014) (lf 148439304618014)) (lf 106114751766697) (lf 128107132035209) (lf 1071986469458493610)) (node (node (lf 101715094462601) (lf 105565196386356) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 62128917192777) (lf 132506789224625)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 122060489179290) (lf 141304358969569)) (node (lf 128104984289445) (lf 141300197728433) (lf 17248821465) (lf 3424565))) (node (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 120410416439491) (lf 139104396091565)) (node (node (lf 50031738707987) (lf 116560447045686) (lf 50031738707987) (lf 50031738707987)) (lf 101716973658265) (lf 5704933395) (lf 2089191)) (node (node (lf 1008911880453079192) (lf 139652339056726) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9298010295745849426076) (lf 16980287645) (lf 9482770506746634698944)) (node (lf 129204227498147) (lf 13624713411) (lf 61029808365607) (lf 3440961))) (node (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 1946378261) (lf 1523770) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 1540282755446358086) (lf 16712016089)) (node (node (lf 99517413499043) (lf 1884262) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 69825364451415) (lf 3195149)) (node (lf 12685025453) (lf 1630279) (lf 66527500754985) (lf 3211601)))) (node (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 57729796874309) (lf 61030211084331)) (node (node (lf 963870386419859607) (lf 116559507521576) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737953558569) (lf 16040730831) (lf 13577312605488510992432)) (node (node (lf 4228112407) (lf 117661166649416) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 136903761928345) (lf 210015244501054)) (node (lf 1035923583082487970) (lf 35738356228129) (lf 1843297) (lf 3277083))) (node (node (node (lf 13825851550) (lf 3457393) (lf 13825851550) (lf 13825851550)) (lf 864788446912544936) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 119309428007061) (lf 119858847760436) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 10625612834976808796184) (lf 131955623329876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139100906021021) (lf 15101288605) (lf 141304224751857)) (node (lf 8560118009301034123428) (lf 9445602264933595545776) (lf 141302345375905) (lf 3408183))) (node (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286629) (lf 981897982156300482) (lf 1135037413930401964)) (node (node (lf 120407194837147) (lf 1490998) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 6107586627) (lf 1892535)) (node (node (lf 6644097059) (lf 128657491050586) (lf 6644097059) (lf 6644097059)) (lf 69823350956091) (lf 1135030266031079580) (lf 3219847)) (node (lf 129205167022243) (lf 46734143692867) (lf 13208337187768711561254) (lf 3195205))) (node (node (node (lf 954862087519273109) (lf 116558433779736) (lf 954862087519273109) (lf 954862087519273109)) (lf 11437260579666835947558) (lf 1679557) (lf 132507192090799)) (node (node (lf 4093878293) (lf 136351925076026) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 12617996332616565440534) (lf 141303956054201)) (node (node (lf 98967322140834) (lf 2064508) (lf 98967322140834) (lf 98967322140834)) (lf 140200686117023) (lf 69825364418639) (lf 3326221)) (node (lf 15906349229) (lf 56630687948871) (lf 62129453998121) (lf 3490133)))) (node (node (node (node (lf 368669) (lf 3424615) (lf 368669) (lf 368669)) (lf 62125695672361) (lf 119311039013063) (lf 13355938164705535475786)) (node (node (lf 31337759301653) (lf 1376296) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 16040714439) (lf 141303419363561)) (node (node (lf 14966595743) (lf 126457259802696) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 1794139) (lf 17114718431)) (node (lf 26940786663461) (lf 11806208975238779568160) (lf 1585320401457250336) (lf 3178789))) (node (node (node (lf 3422724115) (lf 3424627) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 58829040083011) (lf 68727060930605)) (node (node (lf 7969714099905612644488) (lf 128654940913716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 132506252353741) (lf 811091)) (node (node (lf 123708011454623) (lf 119861129461846) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 16980336845) (lf 141304224686273)) (node (lf 8560118009301034107016) (lf 9445602263833815416992) (lf 6913024035) (lf 3522871))) (node (node (node (lf 10182836931263069331474) (lf 3383707) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11363464594523139899412) (lf 5167996997) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 136351656640566) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594024) (lf 186922681647124) (lf 991336)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 53332690034775) (lf 3350935)) (node (lf 1053944579064422562) (lf 112713432342723) (lf 16040911015) (lf 3227975))) (node (node (node (lf 47832446984211) (lf 1245208) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579116744491030) (lf 5436465227) (lf 140203907735759)) (node (node (lf 1286299) (lf 116561118134336) (lf 1286299) (lf 1286299)) (lf 104466222637210) (lf 136903762043093) (lf 25502392428)) (node (node (lf 56627600613411) (lf 136354877866086) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 123710025195679) (lf 3260687)) (node (lf 7449468967) (lf 127007083520195) (lf 132506789404841) (lf 3424599))))) (node (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (lf 16040468655) (lf 1035945575462789314) (lf 132506789159081)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 12282290327) (lf 6375989323) (lf 9372026984762366017742)) (node (node (lf 1286293) (lf 126456722931776) (lf 1286293) (lf 1286293)) (lf 35738222026805) (lf 136904298930389) (lf 17249050813)) (node (node (lf 10847144912193109426215) (lf 138554169589866) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 9371810785588751548590) (lf 140202699612367) (lf 3277077))) (node (node (node (lf 1679533) (lf 3457387) (lf 1679533) (lf 1679533)) (lf 106114751783081) (lf 128107668906181) (lf 131407411765419)) (node (node (lf 119307280507029) (lf 139649252048936) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 62128917192783) (lf 132507057856689)) (node (node (lf 14966579351) (lf 139651399532616) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 14967070923) (lf 141304359002353)) (node (lf 101716168335525) (lf 141300197744801) (lf 123710025113761) (lf 3309867))) (node (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 5839167571) (lf 2040039)) (node (node (lf 864779649745649816) (lf 131955757547606) (lf 864779649745649816) (lf 864779649745649816)) (lf 9298023808194401697964) (lf 16980385997) (lf 141303419248833)) (node (lf 102816082665643) (lf 6644359235) (lf 57731273482311) (lf 3350935))) (node (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 101167217803412) (lf 14027432139) (lf 69826438324303)) (node (node (lf 981886983952629915) (lf 116560715481146) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576115739) (lf 118761551593620) (lf 17249018089)) (node (node (lf 1315075283132653602) (lf 136354475212896) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 106115691405495) (lf 69825498701903) (lf 3547567)) (node (lf 12684992683) (lf 112163609419970) (lf 62129454243913) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 44535120453701) (lf 1925227)) (node (node (lf 118208171532435) (lf 102265856147496) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813353) (lf 14027448523) (lf 9372022478413690945710)) (node (node (lf 2214846487) (lf 138551351017536) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 136904298930377) (lf 69826438225983)) (node (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 9371954918371161194654) (lf 3162395))) (node (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 8560262142083443769540) (lf 129758144315562)) (node (node (lf 101715631349909) (lf 109963242962996) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023593) (lf 12396716465226540220488) (lf 141303419117745)) (node (node (lf 53330676293663) (lf 1736788) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 15101288661) (lf 141304358904033)) (node (lf 101716705222793) (lf 141300197728417) (lf 17248821457) (lf 3506485))) (node (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286643) (lf 129206509461699) (lf 1135039063399416012)) (node (node (lf 10404224882845128286226) (lf 117659958689846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 6107619411) (lf 2089175)) (node (node (lf 1008911880453062808) (lf 123159932829786) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9298023808193998979228) (lf 1135030266031145164) (lf 3162371)) (node (lf 129205167038635) (lf 13624729795) (lf 56631493189671) (lf 3522881))) (node (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 31339772796951) (lf 14027432133) (lf 132507192090855)) (node (node (lf 4093878299) (lf 126456320278586) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 16712016057)) (node (node (lf 99517413531813) (lf 1917034) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 52232909938719) (lf 3244301)) (node (lf 15906250925) (lf 47834058006599) (lf 57731273269289) (lf 3375445)))) (node (node (node (node (lf 11275534473) (lf 3514795) (lf 11275534473) (lf 11275534473)) (lf 1450033) (lf 12101532530700077023300) (lf 59930565173323)) (node (node (lf 963870386419851410) (lf 117659019165736) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737953558553) (lf 14966972619) (lf 13577312605488242360368)) (node (node (lf 10805829787) (lf 119860189937736) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 8265118743802991411352) (lf 1720444884026638398)) (node (lf 1035927981531660455) (lf 35738356162593) (lf 193520556818512) (lf 3178785))) (node (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 8560262142083443769480) (lf 68726792478797)) (node (node (lf 101715631349897) (lf 123157382692916) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974297) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 14698586317) (lf 141304224751841)) (node (lf 8560081976655523119240) (lf 9445602264933595545760) (lf 9445746397715736690848) (lf 3424567))) (node (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 1053955576194228418) (lf 1135039063399170220)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 6107586579) (lf 1761463)) (node (node (lf 6644129827) (lf 131956025983066) (lf 6644129827) (lf 6644129827)) (lf 35738356211743) (lf 1135026967093543068) (lf 3227907)) (node (lf 837765199746654370) (lf 46734412128323) (lf 13208364209916567142438) (lf 3227973))) (node (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 15906480325) (lf 140203907735783)) (node (node (lf 10805813403) (lf 138550948364346) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 14564384919) (lf 136904835801273)) (node (node (lf 98967590576290) (lf 2080894) (lf 98967590576290) (lf 98967590576290)) (lf 105015911309487) (lf 69825364418591) (lf 3162383)) (node (lf 8707709976289488486564) (lf 12027736546106405347394) (lf 66527500509225) (lf 3539285)))) (node (node (node (node (lf 630813) (lf 3457383) (lf 630813) (lf 630813)) (lf 62126769446953) (lf 128107668906183) (lf 13355938164705535475754)) (node (node (lf 31338296188951) (lf 126455112319016) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136281) (lf 16040845519) (lf 132507192074449)) (node (node (lf 10671579287) (lf 128656283091016) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 1558297154224275530) (lf 17114718399)) (node (lf 31338833158153) (lf 11806208975238511067168) (lf 193520556703776) (lf 3227943))) (node (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 58829979623499) (lf 13429734148749316948012)) (node (node (lf 7969822190145161576596) (lf 131953475846196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184567) (lf 132506252353737) (lf 811059)) (node (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 16980336797) (lf 141304224555201)) (node (lf 1400875) (lf 4765294659) (lf 7181459523) (lf 3359035))) (node (node (node (lf 10182981046451145187346) (lf 3408255) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 103916265447573) (lf 7315497035) (lf 69826572574823)) (node (node (lf 120409073901723) (lf 138550679928886) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433495704) (lf 1531270608053633044) (lf 8121024568)) (node (node (lf 11476983971) (lf 1835104) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 69825498701915) (lf 3416479)) (node (lf 3288703013) (lf 117111478853827) (lf 15503777959) (lf 3342663))) (node (node (node (lf 47832447049751) (lf 126454038577176) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 5436465223) (lf 140203907735727)) (node (node (lf 10805813397) (lf 117660629778496) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 123709622509769) (lf 208915598770236)) (node (node (lf 30239724216359) (lf 138553901154406) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 140202833862863) (lf 3293455)) (node (lf 7449600047) (lf 118211393167559) (lf 136904835915977) (lf 3473751))))) (node (node (node (node (node (lf 141841429446674) (lf 3440987) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 1035945575865450695) (lf 136904835670185)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 7449731147) (lf 9372026984762366017710)) (node (node (lf 1548445) (lf 128655746220096) (lf 1548445) (lf 1548445)) (lf 68723839311931) (lf 136903762026697) (lf 16980484285)) (node (node (lf 96218610196643) (lf 139653681234026) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548574) (lf 140202699612319) (lf 3277079))) (node (node (node (lf 13691617436) (lf 3309933) (lf 13691617436) (lf 13691617436)) (lf 132503030849705) (lf 128106595131529) (lf 130857723322570)) (node (node (lf 101715631349911) (lf 100067638165556) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119913) (lf 53331750395977) (lf 132507057660081)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 14967070875) (lf 141304359002305)) (node (lf 101716168335497) (lf 141300197728441) (lf 141302345490593) (lf 3375413))) (node (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 6107603027) (lf 2040023)) (node (node (lf 1008894837821505688) (lf 136353804124246) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298023808194401697948) (lf 16980385949) (lf 9482770506747171700960)) (node (lf 129204361732267) (lf 6644392003) (lf 61029942616135) (lf 3375425))) (node (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 13758980293) (lf 69826438291535)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 1761367) (lf 17249018073)) (node (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 69825498701855) (lf 3383707)) (node (lf 15906218155) (lf 116561924366530) (lf 62129454243881) (lf 3342667)))) (node (node (node (node (lf 13020446866) (lf 3408225) (lf 13020446866) (lf 13020446866)) (lf 16040452263) (lf 40136939708425) (lf 61030211084387)) (node (node (lf 963857191877664914) (lf 105564391079976) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772813337) (lf 14027448519) (lf 1974385)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 123709622395033) (lf 210015244632158)) (node (node (lf 127005338443943) (lf 138555109113976) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 9371954918370892693662) (lf 3195163))) (node (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 7969930299079227113608) (lf 130857655943338)) (node (node (lf 119307817394325) (lf 116560312827956) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023577) (lf 114912858317001) (lf 9445818464107210014928)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 15101288653) (lf 141304358904001)) (node (lf 128104984289417) (lf 141300197630113) (lf 15101206689) (lf 3522869))) (node (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 31339638579221) (lf 129207314800843) (lf 1135039063399415980)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 5839151171) (lf 2089143)) (node (node (lf 6644080675) (lf 1785946) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 1008926177527169180) (lf 3187075)) (node (lf 102816082649251) (lf 111063963566275) (lf 13208364209916567371846) (lf 3547567))) (node (node (node (lf 954848893111279762) (lf 105563317338136) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772698647) (lf 1712333) (lf 140203907735787)) (node (node (lf 2214830101) (lf 128655343566906) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 16711884985)) (node (node (lf 810742502202319010) (lf 1966192) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691372703) (lf 69825364451407) (lf 3260685)) (node (lf 12684992677) (lf 56630687899719) (lf 66528037642313) (lf 3391829)))) (node (node (node (node (lf 13423018121) (lf 3359079) (lf 13423018121) (lf 13423018121)) (lf 35737416622121) (lf 12101532530700077023240) (lf 61030076801067)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 16040714443) (lf 132507192107241)) (node (node (lf 10805829783) (lf 123158724870216) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 9150593986187843240088) (lf 1720444884026638398)) (node (lf 1035927981531652258) (lf 35738222010401) (lf 193520556818464) (lf 3277089))) (node (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 1080969475564880044) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 119309428072601) (lf 1474612) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297269) (lf 123709085556937) (lf 9445818464106941382832)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 16980336853) (lf 141304224751809)) (node (lf 8560118005452542083208) (lf 9445602264933595480224) (lf 7181492323) (lf 3473719))) (node (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 1053962173263995074) (lf 1957999)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 1744981) (lf 1144050660230742198)) (node (node (lf 87650737709102135901454371) (lf 136354072559706) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 1135030265628426396) (lf 3260675)) (node (lf 1053937981860438178) (lf 46734412161093) (lf 13208364209366475784230) (lf 3342661))) (node (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 11437233557518980268054) (lf 1941709) (lf 132507192058063)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 14430036119) (lf 1153058409375531192)) (node (node (lf 1368103) (lf 128658296356966) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 123710025195727) (lf 3211535)) (node (lf 1433647) (lf 113812943986883) (lf 136905372803303) (lf 3359063)))) (node (node (node (node (lf 147339658756124) (lf 3539303) (lf 147339658756124) (lf 147339658756124)) (lf 97318524526761) (lf 119311039013061) (lf 13355938164155175485482)) (node (node (lf 10330428896601853558792) (lf 131952670539816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953542185) (lf 8781650092566125297862) (lf 132507192074417)) (node (node (lf 12819095707) (lf 131954818023496) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 1558297154224275482) (lf 17114587327)) (node (lf 57728185999397) (lf 106115691421873) (lf 15101321425) (lf 3457321))) (node (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 58829979639883) (lf 139104396091627)) (node (node (lf 7969822186296669536392) (lf 136351522422836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 1008921229322191048) (lf 679987)) (node (node (lf 123705863938201) (lf 1753174) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 15101239501) (lf 141303956250849)) (node (lf 32438613270563) (lf 5033730115) (lf 7181459491) (lf 3391803))) (node (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 5436448837) (lf 69826572574799)) (node (node (lf 120409073868947) (lf 139650191573046) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 1531270608053633044) (lf 991288)) (node (node (lf 93469629776035) (lf 126458870415456) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 53332690034719) (lf 3449251)) (node (lf 7315365933) (lf 117111747289283) (lf 1071984270166769830) (lf 3424585))) (node (node (node (lf 10256632915856673923090) (lf 128653061865496) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12416639143) (lf 6376005711) (lf 131407411994799)) (node (node (lf 12684894365) (lf 119859653066816) (lf 12684894365) (lf 12684894365)) (lf 103366643761306) (lf 136904298930391) (lf 25502392380)) (node (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 140202833862815) (lf 3326223)) (node (lf 11879702699) (lf 127007486189767) (lf 128108608430249) (lf 3490135))))) (node (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 1035945575865442498) (lf 1080992019110232232)) (node (node (lf 118208171548823) (lf 98967321215016) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 119311307448473) (lf 140754468831420)) (node (node (lf 100616656707747) (lf 136355548954736) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 9371954918371161194702) (lf 3490073))) (node (node (node (lf 647199) (lf 3342701) (lf 647199) (lf 647199)) (lf 132504104607919) (lf 119311039013001) (lf 130857723322538)) (node (node (lf 119307817394327) (lf 102266661453876) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119897) (lf 62128917192781) (lf 141303419314353)) (node (node (lf 8191210140627843104918) (lf 119860995244116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 14698504347) (lf 141304358969585)) (node (lf 97318121808009) (lf 106115557105825) (lf 15101272273) (lf 3391797))) (node (node (node (lf 84672462880915) (lf 3219847) (lf 84672462880915) (lf 84672462880915)) (lf 3959840787) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 5704933443) (lf 2039991)) (node (node (lf 1008911880453079196) (lf 138552827412566) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9298023808194401632412) (lf 16980287693) (lf 9482770506747171569856)) (node (lf 102815948431523) (lf 13356277955) (lf 61029808365639) (lf 3408193))) (node (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 1679563) (lf 69826438291503)) (node (node (lf 2214830107) (lf 123157785346106) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 52232641470487) (lf 17249018041)) (node (node (lf 99517145063587) (lf 139653010145376) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 52232909938767) (lf 3178765)) (node (lf 11879686309) (lf 116561924391109) (lf 66527500755017) (lf 3178833)))) (node (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 57729796874311) (lf 61030211084363)) (node (node (lf 963870386017198226) (lf 109962437656616) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524279136309) (lf 14966989007) (lf 13577312605488510992464)) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 136904298930329) (lf 210015244632126)) (node (node (lf 100617059360931) (lf 139654889193596) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260921) (lf 9371950412022486253726) (lf 3244315))) (node (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 101715094446217) (lf 117659824472116) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 53330676293657) (lf 128657088397396) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021037) (lf 16980386011) (lf 141304358772929)) (node (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 123709622460577) (lf 3359031))) (node (node (node (lf 46732801122323) (lf 3441021) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 129207314768067) (lf 1080994218401956012)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 5839151123) (lf 1892567)) (node (node (lf 3422871587) (lf 126458467762266) (lf 3422871587) (lf 3422871587)) (lf 35738356244535) (lf 1135030266031145116) (lf 3195139)) (node (lf 129205167055019) (lf 1613893) (lf 13208364209916567371814) (lf 3178821))) (node (node (node (lf 954862087519248530) (lf 109961363914776) (lf 954862087519248530) (lf 954862087519248530)) (lf 30239992635415) (lf 15906513101) (lf 132507192090831)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 1540282755446259734) (lf 141303956185273)) (node (node (lf 94569275629730) (lf 2031736) (lf 94569275629730) (lf 94569275629730)) (lf 140200686117039) (lf 69825364451359) (lf 3293453)) (node (lf 15906218149) (lf 56630687883331) (lf 66528037642281) (lf 3424597)))) (node (node (node (node (lf 13423149193) (lf 3408231) (lf 13423149193) (lf 13423149193)) (lf 35737416605737) (lf 128106595147973) (lf 58830516477995)) (node (node (lf 18143619768341) (lf 123156577386536) (lf 18143619768341) (lf 18143619768341)) (lf 31339772715033) (lf 14966972615) (lf 132507192107185)) (node (node (lf 12819112095) (lf 1638472) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 9150562459341049888920) (lf 17249067231)) (node (lf 1384489) (lf 11806208975238779568176) (lf 1585320401457250336) (lf 3506467))) (node (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 1080969475564880040) (lf 1663051) (lf 68727060930637)) (node (node (lf 6789122479188201341064) (lf 126455917625396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472885) (lf 14698586269) (lf 141304224686305)) (node (lf 8560118009301034123400) (lf 9445602264933327044768) (lf 6913024067) (lf 3506487))) (node (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 5436448843) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 131953610063926) (lf 102815008776339) (lf 102815008776339)) (lf 7084382990303170461848) (lf 186922681647172) (lf 2039929)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 1826911) (lf 3326211)) (node (lf 1053944579064430763) (lf 1459208065542299714) (lf 16040927463) (lf 3162439))) (node (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835849238) (lf 1695823) (lf 132507192058031)) (node (node (lf 12684861595) (lf 109964048269376) (lf 12684861595) (lf 12684861595)) (lf 104466222637226) (lf 999917878962077846) (lf 2072701)) (node (node (lf 30239321546787) (lf 131956831289446) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 140202833862875) (lf 3244303)) (node (lf 7449468971) (lf 118210990497987) (lf 132506789404873) (lf 3408215)))) (node (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 106114751783085) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 10330428900450345598984) (lf 136350717116456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953542169) (lf 1712209) (lf 141303419347177)) (node (node (lf 14966579355) (lf 136352864600136) (lf 14966579355) (lf 14966579355)) (lf 95507501207548606221221916) (lf 1558295504352788506) (lf 1153061708313116862)) (node (lf 89464347826477860678582280) (lf 106115691421857) (lf 123710025179345) (lf 3195179))) (node (node (node (lf 3422740499) (lf 3539315) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 12175256455500821782594) (lf 132507057873101)) (node (node (lf 7969822190145161576584) (lf 138550545711156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 1080978823360118984) (lf 203416228479026)) (node (node (lf 123708011454621) (lf 126458199326806) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971869) (lf 16980386005) (lf 141303956250817)) (node (lf 10994736874783114616866) (lf 6644342851) (lf 1892455) (lf 3440955))) (node (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 103366442524836) (lf 7315529805) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 105565599039546) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399019) (lf 14564368581) (lf 8121024568)) (node (node (lf 29139809902627) (lf 128657893703776) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672815) (lf 69825498701911) (lf 3482023)) (node (lf 11879686315) (lf 117111747322053) (lf 1908841) (lf 3457353))) (node (node (node (lf 10256777031044749778962) (lf 131951596797976) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 105015642742935) (lf 7449747535) (lf 140203773485263)) (node (node (lf 1319069) (lf 123158187999296) (lf 1319069) (lf 1319069)) (lf 104466155389082) (lf 119311441666201) (lf 208915598770236)) (node (node (lf 56628540137507) (lf 131957099724906) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 122610245099727) (lf 3178773)) (node (lf 11879702695) (lf 127008023060679) (lf 136905372803273) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25b24c8c0f50049 0x264e4b789690bc2 0x265614782951151 0x265446282a11149) (w 0x24b42f08930932f 0x266e15588889333 0x1b624cec2a11189 0x1a4271499f8bc2)) (q (w 0x268e15e80be9343 0x1b742f08295120d 0xf2431249a58db2 0x1d763ae884e934f) (w 0x1dd24d4c7750051 0x14014874f108e 0x26b60bf81811357 0x1c3a4d7c3150df5))) (q (q (w 0xc8417c49b186b2 0x191432180249367 0x1f8442287e68c87 0x1d2c42287668fcf) (w 0x18aa4dac005003a 0x1d2c00249b7889e 0x26ee32b85ce9373 0x1d4600e87510ed1)) (q (w 0x19fc01847698eea 0x26fe105815c937b 0x18b40f884690049 0xcbc01249c18c4e) (w 0x14e401249c38662 0x271e3b287ea938b 0x27263ad87a704a9 0x16144e5c5830061)))) (q (q (q (w 0x273e4e387f4939b 0x9ca4e8c17d04e1 0x12426c49d380ee 0x206e419881a93ab) (w 0x1e44d647b58f6a 0xde401849ad80f6 0x70c17d49d786f6 0x276606d803085f7)) (q (w 0x11a623481e50049 0x18b24edc6750061 0x21143e749dd83a2 0x116421f83d70fc2) (w 0xccc012443f877a 0x2786238802493bf 0x94a4f1c8591029 0x1e824f2c23b0616))) (q (q (w 0xcdc38347a19052 0x159c1f884e893cf 0x21043ec45678996 0x27a6421885c8fb3) (w 0x27b638a89eb8ff2 0x1e6a3ddc7650f75 0x216442b479b9082 0x27c642687ec93df)) (q (w 0x1fc24f9c8130f55 0xce401249f58ec2 0x27e633d803093ef 0x27ee168822f036d) (w 0xee23d6c7630f59 0x156c38849fd845e 0x28063ad881693ff 0x1bf2501c3691365))))) (q (q (q (q (w 0x212a502c75b1096 0x216441a4a07909a 0x1e72504c6bf0f4a 0xc1437e475f8ebe) (w 0x282e19682f88f3b 0x28363b288570e21 0x283e27484870e19 0x1dd43c6c8470f19)) (q (w 0x1c3a3bac029019a 0x1e2a508c7110912 0x21643e2478b908a 0x17523d7c7af1427) (w 0x27a43874a158cc2 0x1e1e409878693d3 0x1e9a50bc6490049 0x11fc38647a7909a))) (q (q (w 0x286e3d387c69433 0x214a4e3c9c710ad 0x1d863f886fd0ec2 0x202a50ec20b0061) (w 0x28863868a1f93de 0x1fba511c55f0e21 0x1d743d44a258eba 0x285e3238a168ebb)) (q (w 0x1c32513c6470d6d 0x37417f46658cca 0x1fb4426880c9453 0xa43ac877c8fdb) (w 0xb0c11783ae8eb3 0x28ae190825e8efb 0x28624fec2c313f9 0xfb42e6447d88fa)))) (q (q (q (w 0x28b60f682629433 0x13a2517c8590fe9 0x210c3fc4a31939e 0x28d64f584e89467) (w 0x28de1f6855f1446 0x157c51cc3550e21 0x28f64f788489477 0xd543874a3f8df2)) (q (w 0x290e1ac8a229483 0x6d23efc8330fbd 0xa5436e4a45830a 0x1adc10186ac948f) (w 0x292e10681b69493 0x285a526c22f0761 0x19dc4ed4a4f81fe 0x276e19b82608cef))) (q (q (w 0x2fa528c50d0b65 0x1ad2529c2cf0282 0x271252ac6790962 0x1c1c19c89c58a76) (w 0x295c32489c494af 0x296e23883e494b3 0x13f64ad84fd1279 0x19421f0c47107c1)) (q (w 0x297623a80250a8a 0x26c24fbc33b13ed 0x1bf4424876510ae 0x1c1c2a48a1694bf) (w 0x29842a389f694c3 0x7c1a14a638e72 0x11941f24343868a 0x21143f043458792)))))) (q (q (q (q (q (w 0x1dec404882a8fc3 0x952334c0290cd2 0xc5437e482b80aa 0x214c4fa84d894cb) (w 0x29a61f684e894cf 0x13623a6c74d1371 0x29ae26189b980aa 0x72536c2a70db9)) (q (w 0x8e413947678ece 0x29c603b84ec94df 0x1d3a3b4c7690051 0x103404e474f908e) (w 0x27a43d9440d89da 0x29d61aa8a7384e2 0x29de03b834f04e5 0xee253cc4cd0e99))) (q (q (w 0x19842e74a7b8562 0x29fe1f685d094fb 0x130c26c8a250dfd 0x2a062af870c8dff) (w 0x1f2a541c6610b99 0x1c8c38347638ec6 0x2a1622985288f97 0x1362543c6550e19)) (q (w 0x19643864a898986 0x2a3651787a49517 0x135a547c5590b25 0x86c3484a918986) (w 0x2a3654682549527 0x1dc3b287f509d5 0x1dc2754a958fd6 0x2a660978594952f)))) (q (q (q (w 0x1fd43b2880b0b29 0x1d9603b812f09d6 0x1bf2518ca311511 0xab436e4a9b8602) (w 0x1fdc4268836953b 0x1ff440987b6953f 0x21844fa84d69543 0x2a9642188189547)) (q (w 0x210c3d94aa790ba 0x9c4554c85d0f67 0x20da555c3551472 0x5f435f85cf1402) (w 0x2ab625485929403 0xb6a557c17d0b9d 0x99216dc2d900d2 0x8e41294ab180c6))) (q (q (w 0x195c2da85cc9567 0x2ade503880c956b 0x1be455cca3d0e19 0x2af651e86fc9577) (w 0x215c416c8591059 0x196c38648578d1e 0x1d6c42586f8957f 0x212e517880a8eb7)) (q (w 0x2a12560c30b0df9 0x1be2542c00901ba 0x204c4084ac38c62 0x2b1650f85949023) (w 0xa2563c40f0b25 0x26b413847778eee 0x2a8413949ad84e6 0xa4c54b83551593))))) (q (q (q (q (w 0x28d43864acb80ee 0x2b3e32d83ed159b 0x952568c3510e1d 0x18aa3f8c7f113e6) (w 0x20cc41849f388a2 0x2b4e40d87fa9063 0xfb456ac4e90b9a 0x2b6616783ae95af)) (q (w 0x1ee256dc81b0b99 0x1ecc13947b98f9a 0x210c3ee4add909e 0x29941448adc8fbb) (w 0x2b6c42f4adf8472 0x204c430870c95b7 0x210c3f74ae18ffa 0x1be451284d68fdf))) (q (q (w 0x304020809295c7 0x2b4c2744ae5817e 0x2ba611d825295cf 0x1f43bc88290f09) (w 0x2a7c274407d8052 0xf242294a9f8d7e 0x1dce422877295d7 0x230a576c36f0061)) (q (w 0x1ad2577c23b0472 0x164a578c2250cf6 0x20dc35f4af38816 0x8fc1a78270906f) (w 0x11bc25e4af58522 0x23b4182890495ef 0x97c080806c95f3 0x18c43474afb84c6)))) (q (q (q (w 0x2bf625486570bc6 0x2bfe2a185450049 0x2c062a485470049 0x27a62e989e91031) (w 0x2b6e35d8adb0e1d 0x2c0e1b085730e21 0x1bf4582c0ef0b29 0x1b62583c84f101e)) (q (w 0x284c3fa4b098bce 0xa4c0978a970732 0xe1401583828feb 0xe165648a708707) (w 0x284e010801f0c9d 0x1c3c585c3511189 0x20642e74b0d9362 0x21143eb48199086))) (q (q (w 0x192c011864c8faf 0x193631786268c97 0xbfc17b80f71381 0x2c4625d86b4961f) (w 0x132c4934b138e86 0x2c5e22583cc962b 0x1a3c40ac82d1029 0x4e406d81268d1f)) (q (w 0x44c0798144905b 0x2c6e0ab81729633 0xbda58ec49b0061 0x19843864b1f83a2) (w 0x5fc2dc85ce9643 0x2c9608c81449647 0x2a5a593c1e105ed 0x1dc4384b2993d6))))))) (q (q (q (q (q (q (w 0x4428880be9657 0x2cbe0ad82f6965b 0x5ca598c011016d 0x3d40374b3382b2) (w 0x1fe42754b358086 0x144437a47f99086 0xc9c3834b378c0a 0x1f4642387d09673)) (q (w 0x1af454b4b3b8fd2 0x2cfe0e782f6967b 0x123e9c8410fa5 0x6240b9474f8e9e) (w 0x2d0e51e8ac29683 0x11d45a2c0ff0049 0x2d1e1d883b303d6 0x13ba5a4ca070fed))) (q (q (w 0x1dc14682751542 0x4641db4b4b8472 0x1abc23786b4969b 0x2d462d786b6969f) (w 0x325a9c6310df5 0x132c2744b5581ae 0x20243b74b578ad2 0x2d5417c476f803a)) (q (w 0x14418e825496b3 0xd842b2871080a3 0x2d7618e86fc96b7 0xa25afc1e503a9) (w 0x72c17b47738ee6 0x18fc320802496c3 0x293e527870696c7 0x2d96338866f0061)))) (q (q (q (w 0xbe25b3c4cb1249 0x3cc1d94b69823e 0x207e426881e96d7 0x1ea25b6c1390061) (w 0x4406047a99086 0x208e419882296df 0x1272419c28d13a5 0x442194b71889a)) (q (w 0x1abc24886b696e7 0x126c24786b496eb 0x2de609d83b896ef 0x1c1a5bdc44d0c49) (w 0x7bc58d4b7d8c7a 0x9258dc1b9036e 0x293c1dc4b7f82d6 0x6525c1c3271703))) (q (q (w 0x2e1e0dc8b8582ae 0x18aa5c4c015036e 0x4405f4b8b889a 0x4bc14f8398971b) (w 0x2e460ef8234971f 0x58c3a588450f31 0x58e2db85b9000a 0x1d2e0b3816b03a9)) (q (w 0x28aa3ccc46515d5 0x1cd459c4845858e 0x2cce0f08b3295d7 0x2cda596c2d51659) (w 0x16d450a4b3785aa 0x296639c8a58942b 0x258a59cc2a70dbd 0x1d4c0024b938dba))))) (q (q (q (q (w 0x1d563aa80048ea7 0x72002c7570009 0x1dac00e47578eda 0x763b8801c8ed7) (w 0xa23b6c7790051 0x1e5c0aa40298ef6 0x1dc641d86be82ab 0x1afa3bcc8350d7d)) (q (w 0x20f435f477b9072 0x1afe41f86be8f2f 0x201a3fec8130ff9 0x1f343c448079026) (w 0x1f3642c88008f13 0x1ef23bcc8590ef1 0x213440147bd909a 0x200e42688369003))) (q (q (w 0x1e7a3bdc8430ef5 0x21043c0479f908e 0x1d4e42087528f03 0x1d523f1c8290fc5) (w 0x20a43ab47559052 0x1db6414876c8eaf 0x12014c8090051 0x1f0c00e40058f86)) (q (w 0x1f0e0fe8b90803b 0xe5a404c7391705 0xa440be82710f5e 0x5b2409c23f069e) (w 0x794316416d83c2 0x113c1e648298c4a 0x9840f6816e906b 0x20e6031883784c6)))) (q (q (q (w 0x20ee46882c110f1 0x5b241ec5ef0db5 0x20a4329416d82b2 0x2b0445a483f8c4a) (w 0x20e600388389083 0x189a421c0690175 0x18c44b5484783be 0x17be2f7896e909b)) (q (w 0x10b242cc1230125 0x1a7c3124b8387b6 0xb42c346998d32 0xac2c645878b16) (w 0x2e4624d86890b17 0x25b25cac3590e21 0x28e4461484d909a 0x195c30c4b9791be))) (q (q (w 0x1c445ca8b0a9733 0xd441ac88c49617 0x2c2e5858b969737 0x101a53ec5b514f9) (w 0x4bc2cb4b97892e 0x21ac5ca8868973b 0x2e860918090973f 0x21fc43d8afd10dd)) (q (w 0x18b441481d29747 0x1892249c02f0926 0x2d8c3134ba596c6 0xa644324ba783a2) (w 0xabc4344ba98536 0x13ba5d4cba91112 0xcd41304bab80ee 0x108c3584bad80d6)))))) (q (q (q (q (q (w 0x128c3b44baf883a 0x7445874bb1894e 0xd3c18283969767 0x123c24b8432976b) (w 0x2ee611f8270976f 0x259c4a4855912b1 0x156c2af89389777 0x252c2b4893a977b)) (q (w 0x22225ddcbbb177a 0x22925dec887051e 0x2ef65de8299054a 0x1c445dfc3511201) (w 0x2f0e26584ea9783 0x1b7444c82a51169 0x13643f78804978b 0x4c407380ed0a3a))) (q (q (w 0x165423e876d0f2a 0x4c25e3c4c50b26 0x2f144b74bc98f26 0x256c2ac893c978b) (w 0xa9436e4bcb929a 0x1d5c3ca4bcd9132 0x119c23883cc979f 0x2f4e401885a97a3)) (q (w 0x1b1c4684bd5972a 0x216c5eccb9517af 0x2e541ad807c97b7 0x164c40589ef0e22) (w 0x13a427584810816 0xd6c1a88bc697bb 0x28bc430880b0e22 0x16e41f94bc78ffa)))) (q (q (q (w 0xf5c3e787d70e9a 0x13a45ee848117bf 0x13c0638459178e 0x147428d83bf00aa) (w 0x200440184d71512 0x25342658bdb13e2 0x2eec4ad8973127a 0x31e45a892b0476)) (q (w 0x42c01e80e70195 0x2f6e3a9878e978f 0x2f1436080c711d1 0x2f1611d8802818f) (w 0x13c205845d17bd 0xf0c23d84d909ae 0x102e36489688787 0x2f761eb80050fa9))) (q (q (w 0x164a409c21b1025 0x2f7e40884e90786 0x151c32189f70e0d 0x3244da4be18a92) (w 0x2f9611f8bd297c7 0x2f9e1ae835b0ed1 0x16d45f4c6c312d1 0x2f5a5f5cbe112d6)) (q (w 0x2ba41cb819904e2 0x24041a8829d0606 0x1ecc3bd876317d6 0x2f6442e88630f52) (w 0x8ec2658bcd12de 0x22d44b9893d129a 0xb7406389711132 0x2a5c46b40c79776))))) (q (q (q (q (w 0x2fae42d870c97b3 0x2fb62da86611006 0x1e3a5f7c35904e5 0x2fc6066805b0f02) (w 0xe6407380370212 0x39e12a82e7171e 0x2ee2084c2d30de9 0xd64145817d1552)) (q (w 0x1d8c4314bf3972a 0x2fde2618ace97eb 0x164a5fcc7550f09 0x2f7c3bd4bfb9022) (w 0x217443087ef1466 0x1f843b34bdf8986 0x12a448d47e18882 0x5f453e4bfd92fe))) (q (q (w 0x1f3e3eb87ce97ff 0xc1c3ebc16104a5 0x300e10d83969803 0x166a252c4a50b25) (w 0x13444014c058262 0x301e2f9891689a3 0x25a2604c2a50db5 0x302660485e90d9e)) (q (w 0x25ba605c55b1299 0x22640638c090d8a 0xefc1eb40c7916a 0x300611d8c009813) (w 0x196c4b04c0d854a 0x19644d84c0f92ba 0x304e32187069823 0x1dd25f8c03717e1)))) (q (q (q (w 0x14d4495477583ee 0xd4418180e6982b 0x1ef442e87a90476 0x39e431876310b6) (w 0x30560638c1512e1 0x25ba60bc6dd12dd 0x4c42cb4c19854a 0xbac01b80cc9837)) (q (w 0x30763c6879f037e 0x187630d845b0c39 0x307e12a80e905cd 0x8ec184805704a9) (w 0xc0c09583988613 0x308e26184ea9843 0x952612c1c90c4d 0x286e02a8b8f1436))) (q (q (w 0x309e26385bb0ef5 0x1e443d081bf0ea6 0x57c02780cd0f1e 0xb9c1728215042e) (w 0xc0c1cb8ae904aa 0x1ea4184823b06a2 0x1ef443187631202 0x2f5a10bc85d10b6)) (q (w 0x308448047a186b2 0x24f2610c8630ec6 0x1c345ef8c298d8a 0x157c6144c2b8476) (w 0x85a615cc2b185b 0x19644b542178a32 0x14ec52c864312da 0xd746104c2f94ae)))))))) (q (q (q (q (q (q (q (w 0x240a10bcc2f042e 0x30b45e04c218cb6 0x30ac44c8c2f042e 0x22641458bd6842f) (w 0x11f42c94217842e 0x30ae3c987731783 0x135a617c217182d 0x321e9c4c707a6)) (q (w 0x4c42ca4c3187ee 0x1b4c4684c2b9856 0x3062619c55f127a 0x85e44c8c2f042e) (w 0x30be486834f11b9 0x286a61ac4c31291 0x85c4b94a1b8606 0x14ec3218a56842f))) (q (q (w 0x305410b80c6986f 0x85e1b58030818f 0x1d9a60ac15b03a5 0x1dcc3bb875307a6) (w 0x131c264874e87a7 0x31e0638970898f 0x256a61cc66112bd 0x157c61140c7818e)) (q (w 0x22ec32d88b69877 0x31e06388b4987b 0xf4c5e0c5631781 0x300412a815f009e) (w 0x8ec1858ae90612 0x1ea43f7835b06ba 0x204442489ef109e 0x2512184cac110a6)))) (q (q (q (w 0x4c21e9c55f0da6 0x7a43c9834901ca 0x11fc1d983b70ee6 0x165438685930252) (w 0x242446c83d301cb 0xc2414382a50546 0x212442989ef1022 0xd3437b82dd1582)) (q (w 0xd441ad835906ba 0x11fe5038ac08613 0xc244b182a51725 0x157c36988928613) (w 0x29b414380e51727 0x214c4f788110dba 0x22244468ac11092 0xb741848897113e))) (q (q (w 0xd641ae834d0dee 0x232a184c35106b6 0x1de261fc6c70d8a 0x130c2c984e90786) (w 0xd6411d8c3f0abe 0x20444278a330fde 0xf0e560884910a6 0x28d62b88a350cc9)) (q (w 0x283a620c48709d1 0x206c3b84a0f8ae2 0xc241e1895a9887 0x13c26c4309818e) (w 0x57c26343c38992 0x15c622c25909b2 0x26a43c683c3019a 0x1ea43f7823b0616))))) (q (q (q (q (w 0x226428c8ac1109e 0x962623c5630aca 0x7dc6234c4980ae 0xb9c172870f0e22) (w 0x2b0442487bb13de 0x1d9a623c23b0616 0x11fc42d4c4b8f16 0x962627ca11189b)) (q (w 0x640b080cd009e 0xb940a98615037e 0x1ea43bd87bb05ce 0x54e11d884f1092) (w 0x31c1848c4712b5 0x57c4da430992e6 0x1dec30a82ea988f 0x307402d803b006e))) (q (q (w 0xee3b689a90f06 0x232230ac6d31279 0x209431d4c518d8e 0x1b0c469476f8ede) (w 0x16ec30c48258d8e 0x1d4460e84390c66 0x1c2c3bb89a90ea6 0xd7411d830b0ac6)) (q (w 0x1e8460b443986b6 0x1c2e0b082588c33 0x1ada60ccc190c31 0x402d4c53845a) (w 0xee3b6803b0f06 0x214c4f7881101c9 0x30fc2af8ac11092 0x1bdc16e86c71736)))) (q (q (q (w 0xa1c1ad835d069a 0x30641ac83510546 0x226430cc0c70c32 0x1c3c02587749833) (w 0x27bc12a82e705ca 0x213c42487a90f76 0x159411d830b1582 0x1d740284c558ac6)) (q (w 0x1b14492405196ba 0x31343884c578abe 0x307a62bcc5718b3 0x213c42487a90f76) (w 0x315402d4c1f96ba 0x1594066878f0f02 0x9541738711006e 0x21243d487bb13de))) (q (q (w 0x307a3c0cac1109e 0x1e0460fc23b0616 0x1e0628c823b0616 0x157c61f83d311b1) (w 0x1e0414582a518b2 0x1e06362889e87a7 0xb9438780370ee9 0x1eec4f7825505ce)) (q (w 0x2b0442788490f52 0x8ec18585650ac6 0x2ef23bacc59183e 0x157c44987811726) (w 0x30641e9877518b2 0x256c1848519018e 0xf144d5430992e6 0x1dcc3c943d3890a)))))) (q (q (q (q (q (w 0x156c62c47758262 0x1e4e36889688f03 0x2e4e36d85e911a2 0x25ba60cc0ff0181) (w 0x2f225c9c3591726 0x2f042ca877301da 0x1dce3d08b9281db 0x31c3b987811299)) (q (w 0xf4a3b9c95b0612 0x13c3bd851b029a 0x1b1c44f414d898a 0xd6444486dd07a7) (w 0x1dcc44b88950f02 0x256a3b9c309018e 0x1b1c4aa46198c32 0x258a5c9c781119a))) (q (q (w 0x18645c988cf0d8e 0xc24063828b054a 0xa9c07246198ee6 0x225c44a855b050e) (w 0x27bc40883d3111a 0xd4442488531112 0xd341ae835906b6 0x225c44a87811582)) (q (w 0x31c37b87730c32 0x31e4b9830905ba 0x3963ca810b0261 0x1b6a184c4630979) (w 0x117c3b443d38bd2 0x1be42c98bc1061a 0x1c441ad835d0dfa 0x31e06388b48c33)))) (q (q (q (w 0x10523b9c23f17dd 0x26a220ac47d090e 0x301223ec35d06b6 0x6ec31344879762) (w 0x286e11d8a1a9113 0x23ea3cfc79f037d 0x306a5c9c8c50da6 0xd644e94bb19762)) (q (w 0x39e14e80e69783 0xd445c7c303171d 0x4c42538bce9793 0x42e2ca85930216) (w 0x2262098cbcd12dd 0x105c1f14bcd854a 0x1cd44804417878e 0x8ec183870a979f))) (q (q (w 0x39e0738900860f 0x202a385c3510e21 0x1c043124bef8f9a 0x1db43ca8bb0980b) (w 0x196460e89a89763 0x43c2ad865f1837 0x1c3c50880e902be 0x2ba460082e70e22)) (q (w 0x1ea43de89ef04aa 0xe5c3e487c70f8a 0xd44181829d0436 0x1cd4398896d1202) (w 0x130c2744c3f8476 0x31c61f897098b7 0x286a61fc8990262 0x1b1c46b4a1b853e))))) (q (q (q (q (w 0x317e32d882498bb 0x2e54386873f12da 0x4c40638c3f189a 0x2b0455b8592989b) (w 0x157c362894298c3 0x57c2ad843898c7 0x9544f28c010096 0x21243d488230f76)) (q (w 0xc2c560884f10a2 0x12e151823b00a2 0x86610c86390d21 0x6fa21cc3591865) (w 0x60008037060e 0x3a40df815f04b1 0x1e4400080cd0032 0x1964014876d0f46))) (q (q (w 0xb9c172870f0cbe 0x21243d487bb13de 0xc2c11d8ac1109e 0x318c2b185650ab6) (w 0x31c626873f0872 0x13a2000c131187e 0x39c3884019899a 0x39e26a8bbf0f02)) (q (w 0xa8c028855b18a9 0xa2c5c940518476 0x2fc417341bf853a 0x21243d487bb04aa) (w 0x6fc60f8ac1109e 0x15942af8bbf00a2 0x135400080e70ab6 0x661f830b0476)))) (q (q (q (w 0x1ea412a80551255 0x8ec1518ac1109e 0x197401d40518616 0x15c495403b9262) (w 0xd6c1ae803a81cf 0x6fe32e896c8077 0x11f460e8c270e9d 0xd7401d804f037e)) (q (w 0x1c3411d830b06b6 0x8ec3d4825501ce 0x534495403b8616 0x954600815f0076) (w 0x1eec1ad835d13ca 0xc2c42787a90f9a 0x21244f7870d0476 0x2ec44b6403b9582))) (q (q (w 0x1dd42ca40e7837e 0xd6c1ae80e6829b 0x11f2073c70d06a2 0x105620a84d9098e) (w 0x131c3bd8c0909b9 0x11f221cc7ef0fa2 0x57c20a8439037e 0x15c12c819d0336)) (q (w 0x1fbc49580e70036 0xc2c42787a90fba 0x21244f7870d0476 0x6e56088531022) (w 0xd7400d80ed060d 0x213c3d4835106b6 0x214c408884913de 0x6e028803b1582))))))) (q (q (q (q (q (q (w 0x121a01dc75d04a9 0x1e54429881106a2 0x15c2b1835b0eda 0x135a028cac106ba) (w 0x131c3a9877b077e 0x3341758051037a 0x1e34622804f00ae 0xd6c1ae847d0eee)) (q (w 0x21243dd87ef0ac6 0xc2c560884f0f52 0xd642ad8c5d0476 0x1cfc00d804b18a2) (w 0xa8c415401b86b2 0x6c3638b9a8097 0x3340af8c488037 0x1e440a984c9098e))) (q (q (w 0xa43b689a90f46 0x7dc173884f0f52 0x8ec42487bb05ca 0x2b0442489ef0e1e) (w 0x31642b2856318ae 0x400d87810616 0x226461f8131018e 0x26a432c879e8003)) (q (w 0x57c08781f70037 0x256a014ca110e1e 0x1ea412a40018002 0x22d40008972809f) (w 0xf2423283e28003 0x16e40bc85ce80a3 0x3360be8bb8818f 0xe6a073c36d042d)))) (q (q (q (w 0x1be2076c2a9025e 0x18e437d4131956e 0x1bf20bcc30d02a7 0x18dc37c419b861e) (w 0x5e40cd8767033b 0x173435c84e882f3 0xa9441e41bd87da 0x7de1818c02837f)) (q (w 0x2ba4173802905c9 0x1ea43de89ef1802 0xa63e487c70f8a 0x6a12cc5f30db5) (w 0xf5426b401b821e 0x25b40df896e821f 0xaa619c8afe837f 0xf5420942eb9826))) (q (q (w 0xd6c32f870e860f 0xa601481f686b7 0xbaa1aec04909b5 0x6fc44c42eb8a8a) (w 0x2a2c32d897487ab 0x2fcc46844138e1a 0xf5436186c712d2 0x6f651981bc882b)) (q (w 0x25aa21cc52f1199 0x26c432c848785d6 0x121c2dd89aa898f 0x1e40bd81770ef6) (w 0x1ecc1398bb909ce 0x10e41ac84c710ba 0x8ec2b985710ad2 0xa2c3a086c71852))))) (q (q (q (q (w 0x25c44b686c711a2 0x57c0748c1a82f7 0x3004173835b0e1e 0x1ef44f78ae904aa) (w 0x1f243e387c50f52 0xd44181829d03ee 0x15cc2b8856911fa 0x25b42978c290476)) (q (w 0xc0c14e802883ef 0x7dc4c4890b06a2 0x8ec000841502f6 0xa7c415402987aa) (w 0x7de4fa879682f7 0x2092014c0291131 0x27bc386865b06b2 0x31644b68ac11092))) (q (q (w 0x10563c487fe87ab 0xd6c387815f0035 0x279460082e505ce 0x21243d487bb13de) (w 0x8ec6278ac1109e 0x317c387401b8616 0x6c145847f10b6 0x6fc1ea896d0f42)) (q (w 0xfac566401b8052 0x6c44c40298cba 0x57e11686b28037 0x1c1a0dfc4c50a39) (w 0x4141a442e7942e 0x15a449e435b83d2 0x10e62b6866487ab 0x26ea243c1410181)))) (q (q (q (w 0x2eb44ef44c78b6a 0x158e1628a2a89cf 0x26ba2b2c6bb04a5 0x15b61aa823915ba) (w 0xbe417e820716bd 0x197618288128b9b 0x197e17c81e305fd 0xbe417f81e30695)) (q (w 0x1db64e487b08ebb 0x101a3bac6550d5d 0x12ec2194795878e 0x1543f884da8f3f) (w 0x13144dc47a18986 0xcf419f89e08f47 0xcfc01247c58e0e 0xfc44d547d1867a))) (q (q (w 0x17fc21a47dd87de 0x27c1c982769057 0x1d7c3c487b9033e 0x3c53887fb0ffe) (w 0x5f403b83ed0bd6 0x13b456985d0813f 0x8400f8650833f 0x1d7e03482608727)) (q (w 0x1e43a94789859a 0x20f60be85b704ea 0x2dc4d5c119028d 0x27262da8ad49377) (w 0x26e24f0c1290b29 0x27962618a97139e 0x2ab2508c7791091 0x1fb42ca4acd8262)))))) (q (q (q (q (q (w 0x29a44258aac95a7 0x4540a34ad58986 0x2a5a56ec0c1017a 0x2a362618055151a) (w 0x29c2574c3ed1569 0x105404e4b938ffa 0x10561aa8270813b 0xa125d8c1cf0c4d)) (q (w 0x2ab25f8c18b06d6 0x15c40144bf38ab2 0x300632a87128053 0x2a42601c0f11511) (w 0x3bc1cb4c0988ba 0x131426c4c1b8736 0x195c2da8a00983b 0x307e19082f69403))) (q (q (w 0xc7e3ab87c1063d 0x2a5a3e0cb930f6d 0x9d25c9c0771592 0x143c2434c338f72) (w 0x293639c8a4c890f 0x14741a680c305f1 0x54a61fc55b0e22 0x17fc37a41538636)) (q (w 0xc0461f4c458e7e 0x15a454a4c498dfa 0x29aa54ac4c514d6 0x10323f8c0550fe2) (w 0x1e943d58a2f0f0e 0x130c02a87a104aa 0x45608a8092881b 0x9ca0b0c161188d)))) (q (q (q (w 0x8e4144835300f6 0x1e1e0ea82fc86a7 0x2aaa3d0c315072d 0x6643d047a58ad2) (w 0x73c1bc82fe8333 0x1eae10783888f43 0xc4412981db072d 0xc4618887d683b7)) (q (w 0x26d2349c4a90d25 0x132440147d787a2 0x281c3e344c98486 0x311e24d86248f8f) (w 0x13aa626c4990e3d 0x1c42627c4cb0ab2 0x19543134c518ad2 0x315e25986ac98ab))) (q (q (w 0x1c3a62cc56909d5 0x132c62c4c5d8cc2 0x15c62b8866498b3 0x1996265855909d1) (w 0x46c0464c5f87da 0x19f633e8bb0811b 0x3112631c6010de9 0xadc1424c658a16)) (q (w 0xbae39d82ea98cf 0x31a625d85f7085d 0x2b2a635c55f0b25 0xb2c0b74c6d8986) (w 0x382637c26104ca 0x3fc0a24c7181f2 0x31d607d83b498e7 0x74a327c4750c9d))))) (q (q (q (q (w 0x11942284c7783c2 0x31e628380b888cb 0x6263dc5690e19 0x33447240198776) (w 0x4b42ca40cd927e 0x31f62538c6a8777 0x31fe11c828904e1 0x1f8e22087e30f21)) (q (w 0x15c1dd87ed1511 0x18c03580e08fdb 0x320e5038a649903 0x132626482410ea5) (w 0x1ada642c3f90019 0x3bc3b44c87845e 0x12942c985950942 0x285c197870681df))) (q (q (w 0x382250c54515fe 0x4140124c8981e6 0x4c2174c8b88ea 0xb340094c8d8a26) (w 0x78c0124c8f8596 0x324617c82ff020a 0x187c0f789bf161d 0x26fe0f880248c3f)) (q (w 0xcae194832b0049 0x4044df4c9384be 0x18aa4dfc26304be 0x240364c9583a2) (w 0x23b21f0c10307c2 0x325e46188f517fe 0x1aba64cc32d05ed 0xac41304c9b845e)))) (q (q (q (w 0x10cc3ca8434993b 0x132c5e98c50993f 0x328e3fb8a969943 0x2bf44178a071585) (w 0x32960ca81b295fb 0xe62653c12f1589 0x217c5404ca98f8e 0x18c45714cab9036)) (q (w 0x32b606e82fc95c7 0x2a1e35a89ef150d 0x992657c35513a5 0xc1437d4cb180da) (w 0x28bc4f78a0e9967 0x12262448c40941f 0x310621b862f0c49 0x446388811109d5))) (q (q (w 0x157c4e98aa11755 0x32de0ca81ae996b 0x32e6519885d1475 0x206265dc55b1471) (w 0x1e54219481982fa 0x2af43874cbd9056 0x20ce11c8832997f 0x10d2660c23904e9)) (q (w 0x1a45b74cc38c0a 0x189a662c2c90a0e 0x5640b74cc783a2 0x332e39f81089993) (w 0x31fa40ecc331039 0xb241314ccd86aa 0x2a02668c069199f 0x27ac51145c78b8e))))))))) (q (q (q (q (q (q (q (q (w 0x157c5454cd389de 0x2ace1448ab299ab 0x251a66bc3591771 0x336649a898f1876) (w 0x23266dc05f008d 0x123421a408d808a 0x56463b448d8862 0x30561028c1498ef)) (q (w 0x2fc266ec6c112e5 0x178c5744bf1856e 0x2a0e2da8a8299bf 0xc42249c49b0925) (w 0xa345464311853a 0x15b6144856c951b 0x27a00dc2490035 0x1aec264409f8522))) (q (q (w 0x3386262851a8993 0x152e2a580210a9d 0x153e341802f0d09 0x32ba341c2391519) (w 0x1c2400d46858526 0x28062f28a008037 0x6da546c20d0061 0x440dc4caf8022)) (q (w 0x339650d888299c7 0x10c4219846b07c9 0x274a674c40719cf 0x27c426c476d8eda) (w 0xfbc3dc89ac99d7 0x130c54f86bf07e2 0x3ec00880bc99db 0x26e20a4c1470292)))) (q (q (q (w 0x2ad2677c12f15a6 0x4a45964ab59886 0x3e4238855499e3 0x1302679c3450a52) (w 0x155267ac48b08c6 0x11406f4cf788da 0x33e600f8554808b 0x33ee29480f901bd)) (q (w 0x1be267ec1210701 0x119c2294cff9422 0x229c11f88a49a03 0x17fc285842a9a07) (w 0x10cc1e38a5a9a0b 0xb4c16880131056 0x17fc25d850b188a 0x342651e870a9a0f))) (q (q (w 0x32685c5750061 0x35406e80250c3e 0x1c5230fc44f088e 0x6d2686c80310b6) (w 0x2d8c3594d0f8312 0x8c2688c5a3027e 0x34563578d1383be 0x345e37c8a3d1471)) (q (w 0x34661ac823f04f1 0x2b261ac823f1591 0x2dba184c48b0611 0x6ac0094d1b85aa) (w 0x164a65eccbd0357 0x1abc24f862f0262 0x48402341318d6a 0x347e11683b89a3b))))) (q (q (q (q (w 0x1ada576c37115d9 0x4428a4d218c06 0x34963018cae9a47 0x112693c0d505f9) (w 0x27ac4d840458236 0x22445788a51876 0x752044c0730116 0x318a045c00b0896)) (q (w 0x174208dc2d10e7e 0x2a02631c17d0bd6 0x34a640d885f0cb6 0x26a460481dd0ea1) (w 0x164c58386fd0df2 0x2a045ad85710cce 0x2d6e42e880f0abe 0x304a695c735186d))) (q (q (w 0x34b629c853b0fa2 0x1892697c20703a5 0x8240e94d318e36 0x1c4a699c62b0c4a) (w 0x15040124d3586aa 0x8c0b945418a7a 0x2da60928b689a6f 0x1b6269cc0f90089)) (q (w 0x190c3134d3b9326 0x34fe3e38cb29a7b 0x35060f881ef04cd 0x350e0f68105068d) (w 0x139e3af826309ce 0x12fe2d9846d097d 0x241a6a2c2950db5 0x9926a3c98b06aa)))) (q (q (q (w 0x1f443838d4983de 0x35360f681729a97 0xacc273c06909cd 0x14dc29980249a9f) (w 0x354e06a80249aa3 0x355617b82f90396 0xbf417b811d18e1 0x355e0ee831e98e3)) (q (w 0x356644c85e912d1 0xa4412081770829 0xfb42b4891282ef 0x128639b84a09ab7) (w 0xb6e12f82db04c9 0x926aec32f1601 0x382192c3250646 0x97a6afc2fd023a))) (q (q (w 0x86c0764d6182ce 0x2f8639a8be081db 0x97c38381ef0c9d 0x78c0eb464f866e) (w 0x1c3c641885a9ac7 0x35962a387d09907 0xa6c4624d678e0e 0xa544344d69855a)) (q (w 0x2d826b4cd6910da 0x16dc4d64b61865e 0x29926b5c7b30ef6 0x17246414d6d909e) (w 0xcd44ef4c8386aa 0x1a9c34f81f293bf 0x288c1c885948d3f 0x214c4f788110dba)))))) (q (q (q (q (q (w 0x288a353c55f1092 0x157c1c78395158a 0x1a9e35386fd0dba 0xc1a6b7c06504c1) (w 0x8a45a243079812 0x2d1616883b10766 0x7ac01280f905f1 0x79417b4d7188ea)) (q (w 0xed407f80251ae7 0x35c623a87351ae2 0x25cc262865b1391 0x25344958969127a) (w 0x2a7a4e4c96b12da 0x28842cb4d758986 0x28861fd84f68b2f 0x8d26bbc1e70465))) (q (q (w 0x8d60db81b503ce 0x1ad26bcc44f1a65 0x7ac1184d7b893e 0x1aca6bec6b50d5a) (w 0xd8c17c4d7f8402 0xdcc1ba80309b03 0x361611181ae9b07 0x1e2e3b3878b0195)) (q (w 0x10ba603cc071131 0x3145f14d87868a 0x36260b5826697c7 0x343a528c4bb14a1) (w 0x277c6b74d0f82ce 0x118c1e64d8b804a 0x1c1a6c6c3d9085e 0x6da19ec33d0c92)))) (q (q (q (w 0x2ad26c7c22f0bf2 0x8c1a44ab58b6a 0x82c1c44d918042 0x349e1958d269b27) (w 0x3656313863f16c6 0x365e01284471749 0x355a6ccc4750c49 0xcc4012445f88be)) (q (w 0x3676261893c9b37 0x1b26cfc71112e5 0x368612f82650592 0x25cc6d1c55f12b5) (w 0x369e36c896e9b4b 0x369449e4da98bbe 0x36ae6d1893c9b4b 0x261c4c08ae31265))) (q (q (w 0x25ac2da896895c7 0x25dc1f6891c9b5b 0x25ec6948cde9b5f 0x263c4a3898312ca) (w 0x33545fa80ec9b63 0x24fc44d897510f6 0x36ce4be890312ba 0x262c4a1855f12c1)) (q (w 0x25742af893e9b6b 0x251c2af89649b6f 0xb2c12f4db9931e 0x25a466f89169b77) (w 0x2174552896b127a 0x104e4b689730826 0x36c64908db11311 0x1b526dec2cb1ac1))))) (q (q (q (q (w 0x25a2140c15d0502 0x37064b58dbf8cc2 0xb143af4dc38e1e 0x371e5de86da9b8b) (w 0x25a448b83ed1505 0x2a94541c96b127a 0x238a6e5c85d1b93 0x24b26e6c8e50986)) (q (w 0x250a6e7c92f0b6a 0x173a6e8c9310986 0x29fc4914dd38b6a 0x23ca53fc94912fa) (w 0x3d406f4dd58002 0x376600088e89baf 0x376e10782070c4d 0x1c3c6da865b1b6d))) (q (q (w 0x2a9c5ff4ddd8e22 0x25ac4688c5d1bbf 0x25cc6f0c89912d2 0x379642689709bc7) (w 0x379e4908b0912f5 0x24046f4c3151169 0x281c6f6c6fb1bd7 0x11ac1f34def90b6)) (q (w 0x130c5714df1883e 0x2b8e499898d128a 0x8fc6f9c4c31401 0xe0e36383829beb) (w 0x35d26ebc0431bad 0x26544ce4df787da 0x23641448908933b 0x5f4263499d933a)))) (q (q (q (w 0x37e606e800c898f 0x37ee20f846b0979 0x326fec2c904c1 0xa3c4684dff80c6) (w 0x1040064e01916a 0x380e25980308083 0x1c52702caa90e29 0x57c2094e078cc2)) (q (w 0xf7401286c30dc6 0x3424d848f07b6 0x241a209c5570b1a 0x23ec47b890319be) (w 0x2614318898a9c13 0x38364ef82649c17 0x33646580cd1125 0x325e4758c971115))) (q (q (w 0x22b44438df5116d 0x22ec45388a51172 0x222c50088ee9173 0x23b46e688c311d6) (w 0x22ba6facaef0036 0x37ca45ccdf51172 0x25f44a488dd0476 0x24dc4c588a31182)) (q (w 0x22826f9c8f5130a 0x260c46d897b17fe 0x383e4ef8ab09beb 0x21e2708c20f0c49) (w 0x367a709c8d10536 0x124c0184d9f90ba 0x385e19582649c2b 0x37a2ebc5d70d11))))))) (q (q (q (q (q (q (w 0x25c270cc0f9023a 0x14a270dca070df2 0x38760048e190e3a 0x21244f78dc312e5) (w 0x387e6f28dc38df2 0x14a2710c34d1b85 0xd14711c0091c32 0x37947104e2594b6)) (q (w 0x387c4b84e2192e2 0x38746d385ff0bf6 0x296c1a2834d0bbe 0xe2a70ec47107ce) (w 0x1b142c6802f0d8e 0x49438e8e1f9b52 0x386470e852f0a52 0x38661a28a5b0012))) (q (q (w 0x14a260bc287182d 0x3876016811d0f32 0x36a2713cde51c35 0x1142944e298d82) (w 0xbc1c54e2b89ee 0x38be2af893c9c5b 0x320afc73f02bd 0x5a40064e31808e)) (q (w 0x14471183e29c67 0x38cc1334e2388e2 0xe0c16389df1072 0x388c1ed86051bb2) (w 0x138429584711b52 0xe0e7148e191aa2 0x1d1c6bfc20f1afd 0x277c1304e33870e)))) (q (q (q (w 0x38de3628da89c6b 0x38a41c181251c3d 0x38aa1c1ce190a56 0xf9c028853709be) (w 0x376c1c54e1988e2 0x1b4c27b81211c3f 0x11c420b8e190846 0x38440184e198706)) (q (w 0x386409285230afe 0x240270cc6cb0706 0x2282715c8e90f3a 0x38e64bd898d07a6) (w 0x26f64de8b710061 0x38c21bfc37f06fa 0x34c46ed852719fa 0xc144544cfd984a))) (q (q (w 0x1c6c67e4d318616 0x26f21bfc37f1aa2 0x105c1bf837106de 0xf6c270841f08e2) (w 0xdfe1c18e231c4a 0x26f6090811d1c61 0x30944de82171c65 0x5a46ec421796e2)) (q (w 0x38cc4de81c90502 0xa041b680308503 0x1b5410b86710cde 0x14ac2ff85f70c06) (w 0xc210bcd510a6a 0x3092140c1c91716 0xb401589bd0bae 0x26f63638da88baf))))) (q (q (q (q (w 0x26f46a885d71c3d 0x13841ed837f042e 0x105c711841f1c4a 0x85e70c838308e2) (w 0xdfe52d800b1c29 0x37622ebc1251395 0x9ec13f8e0f035e 0x18a40238c7703be)) (q (w 0xe2c1c3800d0936 0xf8c21285d70b1a 0x14ac2928e1908e2 0xdfc6a8828109c2) (w 0x85c2918e11024a 0x2c744d3427b8706 0x4942918e1104f6 0x98a10bc383042e))) (q (q (w 0xb4716427b8566 0x40c08282648503 0xe0e298802486ff 0x23044868cef1109) (w 0x23d21c3c967126e 0x12c44244258002 0x22f22ebc8a31182 0x23924e5c8f11582)) (q (w 0x126c3444b8b9502 0x14a267ec5230c4a 0x11343444e1185e6 0x72c313862b1c2b) (w 0xf4c44c4e199bb6 0x37e417e43d392d2 0x160c33f8b709c3f 0x5a470f4e238062)))) (q (q (q (w 0x387e1958e1703c2 0x38960178dfb1afd 0xc270ec1251c39 0x7cc6bf869d093a) (w 0x72c315469f8d3e 0x38ce53288b49c5b 0xbcc29481251639 0xf243158ddb134e)) (q (w 0x1e1e1b98786963b 0xbc40f986a90d3d 0xf8a178c52905e6 0x1b0471042f38bfe) (w 0xf941f185350bf6 0x1a7e2388da905e6 0x38641bc837b1c45 0xf8c6a8841f0bf6))) (q (q (w 0xbcc10b841707ca 0x107e34f84711b52 0x35408287871bc5 0x1c1a34fc34d004a) (w 0x37d23c3c32f0dc6 0x37946e18e27102e 0x15d424e4e2192e6 0x1b1c3c38e209c47)) (q (w 0x2c360869f069a 0x17fc30285fb0bbe 0x2c746d4847107ce 0x389234fc217083e) (w 0x104c17847878dc6 0x1b1429b800b0012 0x1b0429587870712 0x2c7470e83c9078e)))))) (q (q (q (q (q (w 0x85c6d4841f0d8e 0x982178c69f1aa2 0xbc40b88413858e 0x1b043c383890646) (w 0x2c7470e800b0c02 0x1b1c6a884e10a56 0x85c6d4841f0d3e 0x370c3628db085e3)) (q (w 0xbc46f286c10d86 0x1a7c295853507b6 0x107c58e8da9069a 0x2ab447b4217842e) (w 0x25dc330897e85e3 0x196c32c8974883f 0xd3c480441f883e 0x1e1e23883e28d3f))) (q (q (w 0x228446d82991c71 0x14ac52d4975931a 0x370e11386b2963b 0x241270ec53514b5) (w 0x242a710c8ed06a2 0x23a2712c8f306a2 0x19844d84bbf977e 0x23cc4bd898311b6)) (q (w 0x20e408a80bc9307 0xd6447441158182 0x23cc1ac88da9073 0x26544ce88a49c73) (w 0x26765d486da932b 0x288a71dc3591191 0x38864a0895f1c42 0x378e4b98bbf1bc5)))) (q (q (q (w 0x32577caef1a05 0x23fa681c025184a 0x38f648688fb1502 0x34606880d91a05) (w 0x64a681c1c90c55 0x5a40ae826304fa 0x38fe0488e3084fb 0x390646f83551185)) (q (w 0x390e1a081e31a79 0x342a722c07711b5 0x12543cc4d0b8af2 0x391e0b5825e8f33) (w 0x189a724cd451201 0x1a22725c681038a 0xb3c0a34e4d8056 0x572727cc79017a))) (q (q (w 0x39460e2800d030a 0x394e4758b9511a5 0x196c46b8b9511dd 0x26c44684e559ca6) (w 0x8243154e5791d2 0x130c54b4e598c4a 0x397603c87dc9cb7 0x397e483834f11ad)) (q (w 0xec41da82cf1631 0x31d60808c749cc3 0x24b44928a69121d 0x399611f8a9e9cc7) (w 0x399e4638a6911a5 0x232c47d834f0199 0xfb463140cd91ca 0x3de07b8b6a9cd3))))) (q (q (q (q (w 0x234a5b5c66d0e3d 0x92584c8c71612 0x2b044724e6b9c96 0x39be50088649cdb) (w 0x39c64a08a9710f9 0x39ce49f8a9710f5 0x311a610cc21120d 0x87c0f94c47889a)) (q (w 0x2b445c588e69ceb 0x39543864b8b9c7a 0x30d661a89369c7b 0x29fa72ac35511bd) (w 0x30bc47a4a7f9036 0x1aa635483b6985f 0x5f42da8a7f0ee1 0x228c46e8c35047e))) (q (q (w 0x29fe47a898512fa 0x260e6fa8aa71305 0x2a9e3858c210e19 0x18c4477879d120d) (w 0x2be637e86f915f2 0x34c44538a6511bd 0x5f457a4e778dfa 0x1e7451e8ad095eb)) (q (w 0x3426684879c9cf3 0x99412f82cd00d9 0x240432e88d09cf7 0x197446e4e7d9132) (w 0x25f44c588a3121a 0xa5c65a465d91ea 0x39fe3758262996b 0x27bc46889b1192d)))) (q (q (q (w 0x3a064278849154a 0x3a0e46883591bc1 0x325e42e8aa5192e 0x23a4742c01b1169) (w 0x19744c74e8792e6 0x39fc0f682608cbb 0x3a266a88e7f8dd6 0x37646d48a5b09c2)) (q (w 0x36a43028e29163a 0x19846db4e8b8f0e 0x325c5c58e211616 0x32d611f8cb4992f) (w 0x23622c5c02f0b15 0x39643444b099612 0x158c6584e218c4a 0x2c412f45638642))) (q (q (w 0xd5448040b184ca 0x3712746c8d11963 0xd546f04e8f8642 0x385a6f0c8d11202) (w 0xbfa593c32b164e 0x399c4654e9183a2 0x240c1aa88d29d27 0x351e6a388d69d2b)) (q (w 0x221274bc23911a1 0x252446e890d013e 0x3a664be88a31246 0x25f44bb8e951b65) (w 0x3a6e6f089729b67 0x370a74ec1c702b9 0x1c326e1c67b0e5a 0x6141084e9f883e)))))))) (q (q (q (q (q (q (q (w 0x234455788989d43 0x107c6e5870c9d47 0x2a0c694895a9d4b 0x3a9e49e896d12e6) (w 0x2352750c2231d41 0xbda754c9051472 0x77c17b4eab8386 0x3abe0fe82f69d5b)) (q (w 0x39d2758c4c314d1 0x23a273ac3230386 0x1984754469f8d3e 0xc9417b4ea98e1a) (w 0x3ad63638e9a9d67 0x24ac49e8df712d1 0x177c6f04eb7922e 0xbdc0fe83b09d73))) (q (q (w 0x3af619082c71d77 0x281c6fa8de50df1 0x3a7c42e885b154a 0x37d636189730bbe) (w 0x241232cc65912d9 0x1b1c6fa4e099c12 0x3afe163825e9beb 0x35d2760c06d106d)) (q (w 0x24d41f6855f047e 0x25ec4a3896511b6 0xbfa761c8f31242 0x197c6a84ec5838e) (w 0x1b645714ec78a4a 0xbee19782fa9d93 0x85c6488e7f1bb1 0x354427086010a4a)))) (q (q (q (w 0x11c42ff83e70a56 0x3b2e6d486c11b52 0x216a766c65f1d15 0x17ec4b98e9f1c4e) (w 0x14ac68583e71cb2 0x36a4291855708e2 0x72c7454ecf9d96 0x148e29189a70c52)) (q (w 0x3b3629282171d99 0x148c768cea712d1 0xf6c76585df1722 0x148e7678d511d9a) (w 0x2e461da86ef075d 0x148e6d486c30a45 0x18142fd8cfd1be9 0x3b3c2c5852307ce))) (q (q (w 0x3b2c6d4855708e2 0x295e39a8a568a47 0x197c6ec86e30f89 0x14bc29a83e70c0a) (w 0x11c410b8523138a 0x25b2291cda90a4a 0x1b042914df5955a 0x11c41f345239b52)) (q (w 0x36a436285229d97 0x3b362ff83e68a47 0x354431585270cbd 0x2e2a767cd510396) (w 0x37542128e77147a 0x37565038e2a884b 0x9942124ed390b6 0x78401881131722))))) (q (q (q (q (w 0x1954337869d03c6 0x269c4db8e591c5a 0x14d46a884e1042e 0x1b1430082f30a56) (w 0x144291852908e2 0x2c62212cda90bfe 0xc941da83b105a6 0x1b1c74d873f045a)) (q (w 0x25cc3638c968d3b 0xac6fd868b02be 0x109434e80df005a 0x14dc10b85df0a52) (w 0x1804028852b1aa2 0x1b1417980090bfe 0xbce6d4852308e2 0x389c42d8da51d3d))) (q (q (w 0x14d410b8ecf12e6 0x36a4362852b05e6 0xb47108ed0884b 0xf241ed852901be) (w 0x177c2128e8b0012 0x1b1429582f30a6e 0x98a179cda90a46 0x1b04179442582d6)) (q (w 0x12cc71142f39b52 0x269e1958e7a8d3b 0x243a5c8cc351d31 0x374a64bc9290952) (w 0x24fc4a088cb02fa 0x1f440584da59126 0x2e6e5cd8c2e9ba7 0x12fe37486e3097d)))) (q (q (q (w 0x844109869112d9 0x205c41785cf02ea 0x25cc713841f12d2 0x70c2a78de51b5a) (w 0x38b42a7849d0062 0x14a429880db004a 0x148c10b85df19e6 0x3b346f88345082e)) (q (w 0x105e17984711b52 0x260c20f8e811c55 0x1bbc3a08973050a 0x44c71081910b66) (w 0x11406f802d0056 0x177c67985290a62 0x37c41a28523042e 0xf9400580090846))) (q (q (w 0xf9c6d486051d9a 0x1b0420b82f308e2 0x38b475a41919b52 0x18141a289c50bbe) (w 0xf9c6d4819114ae 0x378a10bc2f308e2 0x37c0168e210d8e 0x14ec00485df042e)) (q (w 0x181476683450a52 0xbcc23883e707ca 0x6446d48a570a46 0x14a20c8cda90d82) (w 0x36a210bc03101b6 0x20da0c8c1910d86 0x7b41a542f3858e 0xbf410381d4882f)))))) (q (q (q (q (q (w 0x8c67c442385f2 0x1a4622480308a47 0x1892417c1ed1aa1 0xe0a4c1c44d0cde) (w 0x376c59f43838a5a 0x2ec63388bb0967f 0x3a7267cc2c51b15 0x1552597c323165e)) (q (w 0x35441c1810508ce 0x37432f82f90a52 0x389e51f870e9bf7 0x1134313820d0d11) (w 0x3a0664a81d102ba 0xf3431284991c41 0x19e43594e8b889e 0x3a761e6800c9d33))) (q (q (w 0x1c3a766c3231ae5 0x196c74a4ecf883e 0x351e388870d1a8e 0xc3c16f861d17cd) (w 0xabc43342df861a 0x6ec62a430d854a 0x1efc42e82e50e1e 0x1efe07c85288c3b)) (q (w 0x268262ac0830019 0xb7c5a94ed18a0e 0x217a16fca07103e 0x26c446b481f9046) (w 0x19844764ed591de 0xab44324ed791d6 0x177c36c4ed98556 0x1d0c0a08a509db7)))) (q (q (q (w 0x3b7e0f08cc89dbb 0x32770c6410705 0x2d846cd4ee3936e 0x17c0064d9b9aaa) (w 0x3b9e0e586269dcb 0x3552774c32b1aa9 0xd9c0184eeb864a 0x7ca777c3651ddb)) (q (w 0x8ac0e58ef182d6 0x349c0124ef38652 0x260c5d882169a4f 0x111c3154ef5889e) (w 0x34740184ef79a4e 0x40c0124d1d9bf6 0x3bee2238c949df3 0x3bf6470879d11ed))) (q (q (w 0x3bfe3a1813913f9 0xee2780c44f1051 0x7ca781c2cf0282 0x27f20b2c1650392) (w 0x2c6bc41c98e86 0x3c161948e469af3 0xec2779c6411de5 0x8bc161874313be)) (q (w 0x3c2616488809e0f 0x229e453870b1151 0x3c2e161816b035d 0x3c3619283650769) (w 0x2a22787c7b904ed 0x19c46884f118092 0x78c4e04d11844e 0xc8e19183829e27))))) (q (q (q (q (w 0xbe278ac23b0ef1 0x3bbc17c4f17840e 0x5bc0ac8ef69e33 0x3bee31f8efa9e37) (w 0x98278ec16b0705 0x361278fc0fb01fa 0x380436d4d85830a 0x3c8e4148d509e43)) (q (w 0x34f431584950d11 0x87632287c3043a 0x6525f5cbc517d5 0xec20adc20502b6) (w 0x3c964e287010452 0x3c9e29c89c30e0d 0x34794c1cb1959 0x130424886249e57))) (q (q (w 0x130c5f54f2d99ea 0x3c9c29d86429e5f 0x72c7948ee29e4f 0x42e0858c229e63) (w 0x3cce4648d4511f1 0xdfa79ac05d0019 0x161438f4f3782de 0x1946fe4f3986e2)) (q (w 0x3bf677e89209e77 0x1f2a79ec01f1aa1 0x7c3368d3d03c6 0x3d066fd800c9e7f) (w 0x25c279fcf3f1389 0x265436d4dd59baa 0x3d0e1128030932b 0x327a2cd310df5)))) (q (q (q (w 0xeda7a3c3791766 0x2bd44684f49859e 0x1c7a7a5c8991202 0xb401786790702) (w 0x23846e68a688703 0x24f2470c8eb11ca 0x3d364b4892b1d62 0xcf44e24f4f922e)) (q (w 0x3d4e11f88029ea3 0x32cc172862f1111 0xb961828a070f7a 0x260a444caf511b1) (w 0x18f479f4f5596c6 0x3c8e2268f229e7f 0x1efe22687bf1ea9 0x3d027abc1130061))) (q (q (w 0xdbc38f4f4186f6 0x22244bc4f598cf6 0x251c53588be9113 0x8a41d74f5b926a) (w 0x36662238d989ebb 0x3d4e6e88f5311ad 0x2fa71ac2c31c69 0xd1a7afc1170242)) (q (w 0x20fa1a3c9c103c6 0x11344144f61889a 0x2e662da8b989ec7 0x1a1a5bdc67f16f5) (w 0x3a72343c02d0056 0x240224ac499092a 0x22d274ec8b50542 0x1c9461b4f658542))))))) (q (q (q (q (q (q (w 0x22944dc8868986f 0x37c2944f679192 0x112601680090892 0x21f2079c0f3028d) (w 0x14a27b4c95f025e 0xa2c45e4d399a72 0x1a1e3438f389ed7 0x24da7b6c4b913bd)) (q (w 0x25ca7b7c92f0cc2 0x19844914f719b82 0x38ec471491b9236 0x3a0e3638e829c77) (w 0x18042ef897311d2 0x18627b9ce291b52 0x281c407885d160e 0x36ac7a687f71466))) (q (q (w 0x245c474895b1c6e 0x34227bacda90bfe 0x327bbc9011b56 0x4841d94f7982ae) (w 0x50428780bf15ca 0x2b9409086a89ef7 0x50428780bf0b66 0x17fc300801705a6)) (q (w 0x1ff43cb46a98e7a 0xa5c78787fe9efb 0xb92787ca7100ee 0x2bd44f487b10caa) (w 0x3c3c43c86a91202 0x23441ac823f02fa 0x180444c85df0d8e 0x130c2ff891707da)))) (q (q (q (w 0x1b14474892b127a 0xb966d48f731eea 0x32d2744c0691d11 0x3a24468887906b2) (w 0x24f41f680010d8e 0x245c474889912b6 0x1b1429586c10c02 0xb966d485ff05ca)) (q (w 0x1a416685090229 0x25cc1728970822b 0xb964b48da90d82 0x28cc4088a970215) (w 0x21744308639061e 0x130c5ca8abb14be 0x36ac49e88d10cb6 0x1b1c4b6892b12b6))) (q (q (w 0x3352085cf77071a 0x25ac4ad893d1686 0x42c474430f92da 0x36a25a1c2e51b52) (w 0x2d0e4b88b4319ba 0xee4107844d16d9 0x79c313862b0762 0x277c12f81e103de)) (q (w 0x1d04163852d0706 0xc144098bd6996b 0x36a444c8cb51202 0x204e172896d11d2) (w 0x35ac276826d0ba5 0x217465aca33154a 0x234472b8359047e 0x245c1f680290d8e))))) (q (q (q (q (w 0x25cc32d88130c0a 0xb944b68da90bbe 0x1b0449e84c311d2 0x204e5a18da91256) (w 0x2b6a5a1c5df1d05 0x205c0148ab505be 0x181448b8a8307da 0x25cc7b884c31686)) (q (w 0x25b4495896b127a 0x204c6d68e2911d2 0x25c41728da90bbe 0x79c0f4826485bf) (w 0xb7e71b82de9027 0xeca55ac091008d 0x377c76a4adb9e3e 0x25fe4bf889d11ae))) (q (q (w 0x325a1c17d1e1d 0x35ae0f781691d16 0x18ac216844d080d 0x26fc0f18f2d1d16) (w 0x18c3758d6b04be 0x138c00985331aa2 0x181c282852b1da2 0x35ae1728e371b52)) (q (w 0x194c0f786eb137d 0x36a46b5819107be 0x26126b5c2e50c0e 0x5126efc41f0cae) (w 0x79c1d883b9022e 0xb1c4ef86e304be 0x3b442998d511bc6 0x192c0c88f3d0a56)))) (q (q (q (w 0x181c4de85df1ad6 0x35ae16f8da905ca 0x35aa6f1ce7d11d1 0x10126b5cda90d82) (w 0x3542224c8350892 0xd1a212c063084a 0x26fc7288d031c2a 0x36f42998d5113be)) (q (w 0x1124212800d02ce 0x1b1416582e51e7a 0x3502212cda90c0a 0x6441ee865309c2) (w 0x181417284250f0e 0x3a9a212cda90596 0x177c212852b0d8a 0x35ac30282df05ca))) (q (q (w 0xb7e6d486c11b52 0x2212212c65b12e5 0x112649b89490fe2 0x220a3c3c4750ca5) (w 0xb472647f19eb6 0x7143e18cb6937f 0x10944b641c59666 0x262432d898e884b)) (q (w 0x22e645c8df28f87 0x32de17282df1d0d 0x395c42e80291969 0x130c1ac83ed11a2) (w 0x23444b9893d084a 0xa6474892b122e 0x1b1457785df12da 0x181416f82e51b52)))))) (q (q (q (q (q (w 0x1b044de8da9196e 0x6f442e4cb59b52 0x10944ad8a811a52 0x245c4b9893d1b56) (w 0xb942ef852b12da 0x6f66d486c1196a 0x32d429586c11bb1 0xb7c6d481bd0c0a)) (q (w 0x28620decda90d8a 0xa8c43442df9886 0x6f44b442a38516 0xb963988f50837b) (w 0x8fc0be82911555 0x22644b98dab11a2 0x32d64748c439202 0x34b469587330d8e))) (q (q (w 0x32de6d481bd1c6e 0x24bc4a08c3b12bd 0x25fe20f897e9a53 0x1cd46a0c2c70c9d) (w 0x1b1465a4d6b85ca 0x32dc4de8d6b0a5e 0x25b24decda9037a 0x2fdc49e4cb785ca)) (q (w 0x245c4b98dab1256 0x32de65b8d2d0e66 0x3a9a4dec9bd12d1 0x25a465bc2e5196e) (w 0x14bc4de86051c6e 0x37640de8da90bbe 0x135a4dec1bd0a5e 0x18044b64df383ee)))) (q (q (q (w 0x25ca70acda9137a 0x2efc51b4e298036 0x256c49e8d2b0986 0x245c4b9892b1d4e) (w 0x1a340de85df12d2 0x36a44de86051c2a 0x21e41a88a1a937b 0x22d44b9892b12b6)) (q (w 0x287250dc90111d2 0x38561dc8281022e 0x14bc6d486c51379 0x7bc38349bd837a) (w 0x38de29c89c50fa2 0x14d46d486c11379 0x297c46441bd837a 0x26f649a88e3126e))) (q (q (w 0x1eec54082e911e9 0x24f454487eb13de 0x1eee540897285d3 0x297e54487eb13de) (w 0x23944a483591195 0x2262174c2e914be 0xba44ad4a5f8bd6 0x2dc1808049137a)) (q (w 0x6ec66480c31cf6 0x34e432a80071eae 0x34cc72c862b0a52 0x18fc2338d991eaa) (w 0x5c2898d8b0042 0xba636282c70a46 0x144e19a810304c1 0x35e425b8407085d))))) (q (q (q (q (w 0x144c5b185551eaa 0x33cc17485110026 0x148c16386c50dea 0xba66ec81bd0d8e) (w 0x15544dec46d0d6d 0x3fc1dc4cc996c6 0xb446648d79820a 0xba60de82e9045e)) (q (w 0x375c06f800705e5 0x1adc101868b005a 0x119c23685290d5a 0xba4289855508ea) (w 0x26f206fcdd9037a 0x35e42aa42e988ea 0x37c11789bd85d2 0xb446ec40df837a))) (q (q (w 0x25ca06fc0df058e 0x23a46bcc9711eee 0x375e2af8d089b17 0x362a726c23f18d9) (w 0x339206fc0df0d8a 0x33964c7890b1c4a 0x23a406f873f1af1 0x27564ea826081bf)) (q (w 0x1b1406f4d8b8d7a 0x10c07a806c81bf 0x394632a8a809c4b 0x1c2c72bcbc510b5) (w 0x13c6b64e7d8986 0x35b2027c29f00aa 0x42c4b94e838ef6 0x25c406f88e91d13)))) (q (q (q (w 0x36e479740df8d8a 0x25a2753c98f128e 0x1dea06fc6c101be 0x178c48b4ed59b3a) (w 0xa24146886c9e1f 0x8fc1f683849e5f 0xd3c14984c300ee 0x13f44688879122e)) (q (w 0x164449589691202 0x1cf437a850f0a16 0xe1636380df037a 0x82c35a85af076d) (w 0x6e40ab8195041a 0x2d0a2d7c22f036e 0x2264261835907da 0x234443c891712e6))) (q (q (w 0x1b042c8892b09fa 0x143c28580150b5e 0x6f406f873d0dea 0x7bc5a844fd92d2) (w 0x55c6a681730772 0x2d0e11781b70372 0x23a41c286c709f9 0x1ad4320868a870b)) (q (w 0xac65e84fd8d6e 0x3fc1c18143005a 0x2d4639e84bb0b66 0x2c7621983c71639) (w 0x12ec52880b31056 0x1f044e94cbd8e7a 0x143c48b887907da 0x2d4448b47c18a16)))))))))) (q (q (q (q (q (w 0x1ff427686c107da 0x21e403b89d30f6e 0xa1c49e84c30f82 0x3d6e3d98d6c9a9b) (w 0xb5445a889915ea 0xd3c11f8d4d059a 0x24ac0de890111a2 0x23a44b480df070a)) (q (w 0x3dce11d804e9a9b 0x24ac480883b116a 0x353415a8d3104d2 0x34c636288e9070a) (w 0x245c03b830b0819 0x234449e88b510f2 0xb4c3628aef11d2 0x34c415d8d07058e))) (q (q (w 0x37c1c282871256 0xfa424f842a8577 0xafc15a8e86870b 0x8fc1498a76857f) (w 0x29de1828f72881b 0x16ae2d58b1d0869 0x21e445a8f5b13a5 0x8fc34f82d50596)) (q (w 0x240447488d11bc6 0x1b0415f49d3850e 0x25a40de86f513a6 0x39e215fc2bb12da) (w 0xafc3948973084a 0x23a448082bb01be 0xa4c3e042bf92d2 0x2404474823f0d3e)))) (q (q (q (w 0xafc5eb850f10f2 0x24ac4b4893d0986 0x143c08442bf81be 0xb4474241098e82) (w 0x1b0437a8973058e 0xa234fc7410a16 0x23a4468823f0d82 0x1b1c48b896d0bc6)) (q (w 0xafc4b488e90d3e 0x1b1415d80df037a 0x1bd465e8b508053 0x25c206fc73d0a16) (w 0x103443b40298052 0x2f245fa8a228577 0x24dc456887106a2 0xafe494892511f2))) (q (q (w 0x21b44398dd71109 0x31dc315469f90ee 0xa4c43347299cb2 0xb5437a47c19e5e) (w 0x1dec6418c7e93a7 0x2c764348d6d0f66 0x2d4628782cd0de9 0x1c3c109862f0ee9)) (q (w 0x213c42e83971966 0xe5e1a883050f92 0x20ca3bac50f13a5 0x38ec4388a431552) (w 0x24dc49488ad1192 0x2aa62888d1a8f93 0x1db602a828d0ed9 0x2b045faca2514d5))))) (q (q (q (q (w 0x9e62e58278997b 0x223a267c4cf14f1 0x227248ec91d0bca 0x227648e85eb0bc6) (w 0x20ca48ecb2b1249 0x21c43d7cb8f0f5e 0x24a449288f9115a 0x157c5654a799192)) (q (w 0x237c47a886b1186 0x2cae47388e51b9a 0x954261805510e5 0x1c3c42e87a90ef6) (w 0x157c3fa4d1b8892 0x22a445288c10986 0x346c45788b310ce 0x1a2c10681b1050e))) (q (q (w 0x2dd418081ed0caa 0x285c11587070d5e 0x36b452c853b138a 0x415fca59057e) (w 0x2cac5cd82e50e62 0x2bbc3608a59037a 0x12f23fac02905ca 0x1fd2698c6b716ea)) (q (w 0x2cdc00047f58d8a 0x1c1c0f48d309a9b 0x14e429d89c5142e 0x157c1aa8cec9baf) (w 0x239446f88f51186 0x2bbc6a688eb11c6 0x36b428886f5050e 0x1fd46eb86c512b6)))) (q (q (q (w 0xb9439886c1037a 0x14bc363802914b2 0x109c0dc47f58052 0x9cc7b344278dea) (w 0x346c3f787b30d72 0x2302224c4490c3a 0x29e422488b30112 0x345b2804700e6)) (q (w 0x1bb421881a502ba 0x1adc4db8427050e 0x149c00086af0caa 0x1c45958b9b0c56) (w 0x7b4180853b14b2 0x1b140f48b75080e 0xb94577852f1bae 0x27140f189b71c3a))) (q (q (w 0x1c6398863d0e0e 0x18ac0ae85271c61 0x1bd421880a9015e 0x1c459b85110326) (w 0x1abc33881ed1c3a 0x1b140f48b75080e 0x78c4db852f1bae 0x18f43988707138a)) (w 0x6f43fa86c700e3 0x44c6c10052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037462735388731),(2,224854557343762),(12,1540282755446251587),(13,1080956278068961333),(14,224855228514332),(20,76171514150220320147669178),(29,14056689230934203318292),(32,106663500767381),(34,102265051635863),(37,93090424327064095132295193),(39,37782068102216657018437657),(40,13624737989),(56,345768926677956926284422900462315109826742),(62,23576045938027306682605586),(68,75264524637604168913813690),(69,7637866384454172639403),(70,117658147291287),(78,12654718649889257062408),(79,255041945254959781412753186841),(88,977384485380456601),(99,13208364209916566904867),(102,6288116494234704843226664334442552),(104,589330793994154389098380648603),(111,345768261901677472565150383358143488401600),(114,14757683507487614107671),(115,113262651236535),(118,96718234970215894479085593),(119,871539107576350050454855843870),(121,1008911880453079195),(123,9445602264933326889115),(132,1121523865665151129),(133,5050914270235864977810547001843771),(135,1531270608053706825),(136,115465033918152339079446559),(138,616558824954601489610138919048),(141,1121528812863496361),(152,633898146676441593120836821086),(164,4543794602070552273357612181078166),(166,7139648369265644094277714111070232),(169,1711436585461260333),(170,129358678485806842428817443),(173,126456052408487),(175,75264524673640661775818925),(176,22972025781609006702493714),(177,3800475159739217780754),(178,71335294173751263377039523),(182,98967523492005),(187,11437553318590417281059),(188,1747605571018563643),(189,93090424349585941761245209),(200,129758010237125),(204,6490680577825688097965428208623653),(205,208915598368797),(206,208915598811213),(207,257522661627167870579594543126),(213,101716705083529),(222,1049465171914481850),(223,1558297154224300058),(226,2676409327467780016217121454974130179030663304),(228,72846082535912671397879968),(237,792374714829109685930913316909),(251,187473309876274),(267,8191340770308690239662),(268,111225787599531549472956457),(270,42208120910083054572565086587309072540),(282,594281343638898662748470952072),(300,66525352886313),(316,767553957849565963395292086294),(317,824258248618221716),(318,569507128384858642279975641236),(320,1144028117624897718),(337,819738698890780713),(340,139103321989309),(349,767590529811076781476290191415),(351,862822795594541783257840410163557952621137966353450656572654783782962),(365,614082641869839596455638401188),(367,272378244514564320618258964530),(370,1139547611097424053),(371,1153060609002537116),(372,1153054011328929968),(373,139103993340097),(376,106392851688470108567224384),(377,9187347842952517140628),(381,9334908288042316177562),(387,841898362468581613757310509126),(388,123159329726664),(390,810731503931039785),(391,8855491120853054120061),(392,11363487112521276825641),(399,22971952030670855738851356),(401,1013430325635162299),(402,112163139592379),(405,112162871140533),(414,1153060609002479789),(417,1135012671898730676),(418,14228742341),(419,76171108344352201986490524),(425,11437373174605322559519),(429,1135011022429913265),(430,1531305792627163204),(447,12148048029),(448,633902378027445689815859151030),(449,15101288620),(450,8560262138234816569415),(451,5152286700545276938076911628435538),(457,138554371817629),(459,8519245931680156185816079415074872),(477,1585320401457127453),(481,186922681409555),(489,126455112474680),(490,117656267776091),(496,954873085387014293),(517,2089062),(518,11437373174605591011353),(521,1121502422705283220),(522,93696436785893249061896230),(523,9298023808193998921884),(527,1080992568865448047),(529,8633923006041897058458),(530,139654083764327),(540,1720444883556851791),(543,405366852450582597),(559,32946217245302501107204124),(562,981897982089142466),(564,130305752391836),(574,1765480878152605755),(575,229256563482677),(579,75263934175139728844816520),(580,1540292101295194191),(582,8560262141533687939208),(585,1058468521871622306),(586,1076474123549687954),(592,139104395993275),(594,1585320401457225801),(607,616566683710492424974672396448),(611,108203030301612311140818985),(612,15386372533259505950771),(615,213860850753570),(616,1878054926790713394),(627,76170185867533629189955737),(638,42540448193913860576739585414705561773),(649,106115221594269),(657,138553499222189),(672,15101239468),(677,138553499271380),(679,1144046262788374758),(689,64080189725060445274079378),(690,11363640238757300838436),(691,1540287703517159503),(694,38388006945207401260163094),(696,1720444883556819023),(707,1144037465621479638),(709,1144037465621446831),(715,4685968444013859700768),(725,77682044212920452885586056),(727,348489191426502555652509748026813879492744),(739,115457101710117002365558855),(742,8744810636617775857818),(747,6247611085872532137038899719929906),(759,136347026006057),(778,1499222),(780,7748821409414953153042148969898012),(783,586854611093760847591421329563),(801,139104127639708),(805,138554573168874),(806,130857655681133),(807,77380587588830130597200053),(812,131949919068267),(814,5152356033651359663286203113078910),(815,104466155413658),(818,1540284404982276166),(820,33854018603831621241389086),(827,132507192058014),(830,1062978720179380399),(833,28412966877251568434323481),(834,93696436884977388666372121),(835,633902377990606257510164209823),(839,13245271212161739063376),(840,986399931912011934),(841,111225344864159682557190192),(844,1157557611157856458),(846,72846562295390820097409222),(847,628941247698942837129954680856),(851,4686036011202611175489),(852,5050916748836432516157463646879897),(863,237501088940082),(895,4612172455021604470804),(901,1720444882952659003),(916,1062978718233215141),(933,8633891473697612832933),(934,213859441066002),(935,216058464321554),(936,216059135492124),(937,218257487577106),(938,220456510832658),(939,220457182003228),(940,224855362748446),(941,27985420396),(942,76169411041232688092774554),(943,959370087072440473),(944,22885146684),(945,3547457),(946,29319919505398866802827289),(947,213310356422684),(948,2878034374362090684444),(949,217708402933788),(950,215427258796989490060163694617),(951,4132561623149539852316),(952,233103042428978),(953,11437553315291949621270),(954,9445854489604955381913),(955,217708537167902),(956,227055728476210),(957,231453774987314),(958,72844901930781155104465056),(960,38388006895682099480059957),(963,138554573168812),(964,1121513417821560985),(965,22971730593165382785392658),(966,3219739),(969,1499238),(970,1035945575865442501),(971,235302065684530),(972,131407344656581),(973,3252519),(974,208915598417979),(975,72846340934460285912662152),(976,1148547110146531482),(977,1531273906789720089),(978,314464276250909056229360156710),(979,3416373),(980,3449141),(981,9372022455321329320094),(982,3547445),(983,240186664156296376713403080729),(985,3449143),(986,2941239),(988,3547447),(989,1720514703015026775),(990,3416379),(991,1085496717712515279),(992,7084360455804640763959),(993,9372081028500267327591),(994,1153060608667066549),(995,3121473),(996,42207532650865095361909729493967863867),(997,1148557009375559868),(998,3383643),(999,2679109),(1000,139101912670389),(1001,3252549),(1003,210472778962622732014591377426),(1004,3252551),(1006,31133049908326391303356434),(1007,3481929),(1008,32039412254177979615510556),(1009,10441334570166161858626),(1011,2761035),(1014,29319919505400516070252573),(1015,3449173),(1016,102767992790143510034710652),(1020,1896067126008627222),(1022,3514711),(1024,3416411),(1025,229254751731762),(1027,3514715),(1028,9335137974922652352688),(1032,3514721),(1033,99517682000020),(1034,3023207),(1036,127243501266566929411661865),(1037,3481959),(1038,13245014476742516326422),(1039,3137899),(1041,3481963),(1042,16710942774),(1044,130857655943341),(1045,75264524574546076341141640),(1046,557140121141952939102823506070),(1047,120410818977957),(1048,3481969),(1049,11437373172956055117849),(1050,1058466322244468931),(1051,828761848514101396),(1052,102263104725047),(1053,136901613240344),(1054,65969227092849154427492348360124604450),(1055,9298240007917838893258),(1056,208919289897019),(1057,65289853400927223680278678),(1058,1121502422638174372),(1059,1071986469458288813),(1061,2892119),(1062,131957099831405),(1067,14130714927699797540944),(1068,1004420376862843026),(1092,767597786244073872459924201513),(1102,1080973873006846055),(1107,115459500160689885913268276),(1116,42207857223901414881944760270032634024),(1136,846820508001989285840883007546),(1165,9371999941715869622344),(1166,7896161310237211942935),(1210,9298276032313254281340),(1215,39881586526903370515251939569612685415),(1217,1085497268340744399),(1224,112161730027669),(1225,136355549855849),(1226,9150449851756031451240),(1227,864791196093849657),(1228,8855473099851233566804),(1229,6715371514092491055158),(1230,819747501359702120),(1231,8121098343),(1232,972894630655205529),(1233,65288746528717261354745992),(1234,1080969471806201911),(1235,616558220159672806966648078482),(1236,215509513912350),(1237,1008928924963709084),(1238,6287802019077125185725624383627314),(1239,1711436585125814325),(1240,1720444884026351671),(1241,869299194237984922),(1242,2804202360970796040210),(1244,1531270608053510169),(1245,4543811930510723900533779375227016),(1246,5192920853160968390143532212879536),(1247,1144046262788341919),(1248,1071985916615409820),(1249,139101912670395),(1250,16980336812),(1251,3137877),(1252,42207857223901415029527734347379753030),(1253,14020642490993509113976),(1254,140202699612334),(1255,2810197),(1256,93695551328666912121307177),(1257,9445854489604351402137),(1258,12544632748019657908306),(1259,140201558532283),(1260,986401580642582683),(1261,1139516820946329748),(1262,1071985917487964323),(1263,112163139592373),(1264,193524851810398),(1265,3383655),(1266,3468379745757912539161),(1267,1153060608667033781),(1268,38387453524891683191767078),(1269,3137879),(1270,1544804498559189054),(1271,3383679),(1272,3416405),(1273,71335294308875746953150634),(1274,3514709),(1275,139101912703165),(1276,1148550412171329694),(1277,75264524646595421894131848),(1278,77380144655277889508679840),(1279,1720444883154198590),(1280,34156102471260893316792361),(1281,1148524020402397338),(1282,27985420348),(1283,3416445),(1284,169881123831858),(1285,1139515171880214682),(1286,227057674731582),(1287,1860056470931521615),(1288,209463542431794),(1289,131957302050973),(1290,13208440772759499882534),(1291,139104396091548),(1292,108202919607636519910301769),(1293,76775054641742661075501208),(1294,113262516822174),(1295,3137889),(1296,8191327264457946112150),(1297,1720444883154165822),(1298,3121493),(1299,77380587593332631719747760),(1300,986392784549527699),(1301,869297544769216676),(1302,851281496790900884),(1303,3383639),(1304,3468379745759724617748),(1305,3449175),(1306,4685936913318104653894),(1307,38387195238940658578825278),(1308,1720444882952658999),(1309,14093884482798926438455),(1310,3137917),(1311,25703719020),(1312,1720444884026400823),(1313,14093884482798926389303),(1314,70124486727690471777525896),(1315,8120705079),(1316,9445818463007429755055),(1317,72241877839983394625495176),(1318,76473450290568017609162921),(1319,1153060609002537121),(1320,77380144799411770624311449),(1321,68010047216050380687458440),(1322,77380661380308926490812592),(1323,1139547610761879745),(1324,139104395944129),(1325,14228693186),(1326,130307833209004),(1327,92366024007753),(1328,1153060609002741948),(1329,139104395894977),(1330,208915598417973),(1331,209462670016532),(1332,12618036868861838114889),(1333,1531271707766464537),(1334,8120606745),(1335,11437260579666835972118),(1336,12617964804669589348377),(1337,38387453335714659312222246),(1338,38387453349225458194333734),(1339,4612068860133802156057),(1341,77378373745326066475860128),(1342,13208440772759567261734),(1343,345765769376034298925217352747141928304744),(1344,1720444884026662999),(1345,108207494967681382668558440),(1346,70730351788226115544768659),(1347,1022615852594555036336433127518),(1348,186922815889428),(1349,1720444884228071518),(1350,131405465313438),(1351,1585320401255981136),(1352,186922815889476),(1353,111225344864161882050142249),(1354,38386752472045791952150553),(1355,12617996332616565317657),(1356,1585320401457127449),(1357,25502916733),(1358,8120705049),(1359,3615985224646304251954),(1360,2810167),(1361,210562181644356),(1362,3449191),(1363,115461271246285942704291899),(1364,9187383865151929393300),(1365,38386863053415099488682022),(1366,1585329197751713865),(1367,108202919607636519910039593),(1368,959370086870974611),(1369,11363487116369903132708),(1370,64684246675878904845205651),(1371,3121505),(1372,209465488818270),(1373,572025879535648862),(1374,25703718972),(1375,1720444884228038750),(1376,208915598368821),(1377,208915598811243),(1378,210562987048992),(1379,12986980759185021018183),(1380,12655038424156780027926),(1381,314465182945350333342708809753),(1382,4612194984565418999881),(1383,38387564200847579160395849),(1384,1720444884026400827),(1385,187473242865696),(1386,34155954870293305093693513),(1387,272378244514564324466885279817),(1388,58337681405927365620793497),(1389,77378373754336014711038109),(1390,554662426678488025538321612936),(1391,4611978786491718869014),(1392,188574767890526),(1393,623996742056138880913352097860),(1394,534854781291855223646099546248),(1395,1616843949111656518),(1396,108203030301612311141081161),(1397,1139547610761666747),(1398,140201558548671),(1399,102266796671027),(1400,77380661380308926557708457),(1401,12986944728737325310021),(1402,11437445232199628939305),(1403,1067476271016558792),(1404,14020606488585575022717),(1405,7822248249101095469202),(1406,4612194984016065863753),(1407,16980385964),(1408,16980287660),(1409,1720444882482815007),(1410,1585320401457094685),(1411,1891580569482674205),(1412,1117019164848341046),(1413,14094177265709348806750),(1414,14094177263506634424379),(1415,1071985916682657962),(1416,77380144857964064949215408),(1417,72846562326919315621159088),(1418,981901272838471763),(1419,1058459725174702275),(1420,123156108107928),(1421,71637414930178279128506504),(1422,247750821026538650609370789327352090738712),(1423,1058450378654703779),(1424,1720444883825385566),(1425,13208364209916567019555),(1426,1008928922883293336),(1427,7527127368819182772372),(1428,14130629346660748550169),(1430,9187383865151929393302),(1431,7121298999197035692195),(1432,60755311598650549368701076),(1433,12080996517),(1434,116560313409685),(1435,1153058407294771353),(1436,66527433236505),(1437,2761029),(1438,12617996332614753345561),(1439,1062978717293699247),(1440,8523206504556082290853),(1441,42540184500303976298019991545980461192),(1442,77380439852725414145786025),(1443,9445800424966601539768),(1444,3121495),(1445,28412966809694825110355993),(1446,77379480572492335677833375),(1447,9445818464106941358256),(1448,9445854489604955480217),(1449,1711436585461702716),(1450,873801142920011931),(1451,1540300897656692806),(1452,7158192487895150117023),(1453,69792177936195085683192264549068349495),(1454,208915598319645),(1455,1067481766225600674),(1456,1139539911093215405),(1457,132507057873052),(1458,132507192090782),(1459,963886874597425235),(1460,122608164495519),(1461,9445881516151193452734),(1462,1013423178809458849),(1463,65289410679062857581273236),(1464,71939757236704607144108230),(1465,70125667467947571359850649),(1466,9445818463007429746864),(1467,9445818460807802511536),(1468,77378373745326615895974041),(1469,1148547663123931343),(1470,1153060609002922172),(1471,918833841128644764),(1472,77380587593311189900656816),(1473,65289853509024612403929224),(1474,1035927981531652261),(1475,4706088536082561923127191480361096),(1476,4706088540918339015584700628803736),(1477,945862965068681279883260715118),(1478,65289410679062857581273238),(1479,96717644530288698228908057),(1480,42207654350282336111038135713890762878),(1481,232759024547773391920865624089),(1482,1720444882952609847),(1483,1035950524204638402),(1484,13355951675504417628234),(1485,9371810782839703068731),(1486,12986944728737795022873),(1487,115459278781731209726378008),(1488,1004420376862851223),(1489,7464521014883285708631071437627416),(1490,1085498367852232860),(1491,8892402629444485013660),(1492,819747501359702073),(1493,12617996332615760011289),(1494,959372835851509917),(1495,72846562344929316084162736),(1496,1085497268340482223),(1497,1071985916682657955),(1498,96718677547955176495046704),(1499,8560293671679284551816),(1500,11437260581316170539046),(1501,1144037465285902431),(1502,819754099503210553),(1503,105565599555647),(1504,767561210961707746907247755289),(1505,1540282755714834454),(1506,1878054926186668085),(1507,1270046982970499095),(1508,96718751479049958145302553),(1509,123159933796447),(1510,92367097372725),(1511,141304224751680),(1512,13758939331),(1513,210563054059570),(1514,38387010757986372278476850),(1515,2039862),(1516,846823529135496283452911271961),(1517,155585324793874),(1518,2804229396314603143186),(1519,115758226319837242564452402),(1520,1139547610694721729),(1521,27505866598602031528951835),(1522,1724932538856071223),(1523,38386272807148185243189276),(1524,2039910),(1525,38387453497865138430500917),(1526,4685954936513512489010),(1527,2892123),(1528,869295345141883030),(1529,12987016787981838770249),(1530,1715919292488654873),(1531,38387564200847579160420425),(1532,153386301538322),(1533,235851754487888),(1534,8855491107651666583633),(1535,108203546810446375008264233),(1536,1720506457818644542),(1537,1531271707766530077),(1538,1157564208428966090),(1539,109962438058089),(1540,1531271707766693965),(1541,119855291048031),(1542,11363739317399145783337),(1543,8855473106448706035808),(1544,14093884491596361588791),(1545,1153060608599883932),(1546,102266125508775),(1547,2031801),(1548,7969822188495894118536),(1549,11806208975238511067165),(1550,186923084324884),(1551,869299194237984938),(1552,8855473088856519991360),(1553,1540282755446382614),(1554,1071986469458256035),(1555,1896074272699867186),(1556,2039894),(1557,63477776521376308217034402667031658520),(1558,136897721278559),(1559,9371810782839703584831),(1560,968384434159239314),(1561,15975132599651529965590),(1562,1144031967324389459),(1563,1148557008972767425),(1564,8634085102639039438944),(1565,12618144956902162472982),(1566,8855473082259450224692),(1567,945890769034245210117151350866),(1568,130857655181387),(1569,628941247698942853625515139131),(1570,9187564034978299257016),(1571,1062978719642771663),(1572,7748821407603778041931642973151314),(1573,155585995964444),(1574,9445881505703953752254),(1575,1540284404982276118),(1576,1720444882751512638),(1577,77380144848956864553558189),(1578,873798943896707223),(1579,77380144857966264442429647),(1580,1540300897656692758),(1581,1540282755446382662),(1582,1720444883825385534),(1583,12618036870511374032969),(1584,4612122919273658540085),(1585,108202661326181395658629161),(1586,9187564039926101582008),(1587,7121298996997744017558),(1588,72846304040963891955007624),(1589,1585336894333050960),(1590,314465182945363844141590921241),(1591,9187325324954648723604),(1592,981888085410529426),(1593,123156108132504),(1594,9445602264932790018197),(1595,102266259726501),(1596,64382716206256697879199880),(1597,1720444884026613847),(1598,12987079847173117632589),(1599,11437274093764252966950),(1600,8043739782374401204373),(1601,314474552710824718271183757351),(1602,1040442028197167250),(1603,77380144848956864553558185),(1604,981873240057274514),(1605,15906349228),(1606,38552155674844440691946135739633565848),(1607,136901614280841),(1608,112162938249370),(1609,918837140670292132),(1610,1062978718233223331),(1611,8265096218101628436561),(1612,1139515171880214698),(1613,77380144857966264442167465),(1614,869298094457921684),(1615,574473699433001613256558190728),(1616,4685914397519326462002),(1617,15348114455525578956825),(1618,4706088535477877643381044008992904),(1619,1724931989905612825),(1620,14056711752231344865312),(1621,1616862092597141591),(1622,986391685037899923),(1623,70125113957525223174881433),(1624,105561639608375),(1625,1711436585125814331),(1626,628941247698942855825478451303),(1627,2832539047345600006377741768693166213834801255),(1628,12655038445049581412407),(1629,14093884482799194873911),(1630,4612077878328173174809),(1631,572025879535271996),(1632,11437233557519181594646),(1633,75263602201309745218134152),(1634,7859218298442515480729),(1635,1071986469458370723),(1636,5192920853161079106643369833922716),(1637,9187564043775398912153),(1638,11437553318590417379366),(1639,815244452293714068),(1640,959366237774971033),(1641,38386973864500974376697878),(1642,14093884491596361900119),(1643,11437553315291949621286),(1644,846827762958868537010020950038),(1645,959351393294139539),(1646,2039934),(1647,13208377722364716834889),(1648,1558297154224300106),(1649,70125113957525223174865049),(1650,42208100508816394930209512782628872245),(1651,70125667485961969869537416),(1652,4706088545755149233812123208401032),(1653,229253879316500),(1654,2089330853836788865453115123884082),(1655,29319919496391667548069913),(1656,9187383865151459606561),(1657,9298167941526634266821),(1658,131956429430987),(1659,1135030265628467356),(1660,918840439003775129),(1661,8191340768108593004690),(1662,628946084214071732561382170798),(1663,563009333626552370),(1664,128656686538946),(1665,1062978718233108643),(1666,75264524615078472987492548),(1667,9187564039926839845057),(1668,572025878461554747),(1669,123710025195694),(1670,38387453497865138430525490),(1671,70126220762172394527023240),(1672,633898146565729629324275212449),(1673,864788446912536744),(1674,5192893617573557357036902855041192),(1675,4686036004055584088119),(1676,11437553315291882373142),(1678,5111716931693953180404876351537299),(1679,77380144655277889710039200),(1680,77380144848943669944123561),(1681,614085967338297850455674658953),(1682,72845197051658138817970329),(1683,8080592741425252499626),(1684,846821717296752795736613928982),(1685,1139547610694770881),(1686,1153060608600137909),(1687,860289794953273506),(1688,633898146602654643219580125360),(1689,8707921659766498492578),(1690,14093884489946221781047),(1691,112712022794402),(1692,999919527357005975),(1693,136355549855865),(1694,1139541563380416668),(1695,1445724207110955067),(1696,77380587629365828529954997),(1697,1135012671898730661),(1698,66527433334839),(1699,945862965659049147835735859294),(1700,1067456477927940244),(1701,9445872488607349317780),(1703,76170185867533629122846873),(1704,14698586284),(1705,986400481130938523),(1706,8670956115124821655739),(1707,32946032777861764011687964),(1708,126455112474729),(1709,65893836438640557743071303),(1710,139102516650171),(1711,65893504672012992762839186),(1712,846777897163497635),(1713,1053946229137195179),(1714,139102516650165),(1715,1153060608667197621),(1716,864791194214801465),(1717,9335174026261807243445),(1718,230905830973493),(1719,846777897163399321),(1720,76473745636633229967982779),(1721,1067457577909444781),(1722,3615985224646505578546),(1723,1080961229026295973),(1724,9372081019710214766651),(1725,9445818464106941120593),(1726,633898146676441610717519790248),(1727,9445818463005819003055),(1728,869298094726373530),(1729,113262516986039),(1730,58337459986447837324140680),(1731,70125519893996081396629640),(1732,6936804533563641110676),(1733,12544632748019657908275),(1734,8560212598639050645640),(1735,72846303896839356083912840),(1736,1135019818724311220),(1737,9371810785588482990238),(1738,72846562340426815028764842),(1739,8892402629446632571036),(1740,130857656082637),(1741,9335110967619680190651),(1742,14361993299),(1743,230914488254526),(1744,64080005230591513344573586),(1745,123153825914967),(1746,7261682063566814223793992525217878),(1747,2031720),(1748,2031849),(1749,123159664648287),(1750,15705358435),(1751,8855473093253559672903),(1752,5152356033651507408396471498244220),(1753,345766766378200393735279839166572071682150),(1754,9372026976514685665375),(1755,8486511197879192567903),(1756,9372081019710214209631),(1757,1121499673456353444),(1758,1121499673456353443),(1759,126452360929387),(1760,128658296529007),(1761,9408924974858399916207),(1762,959372836119945369),(1763,819754099503210600),(1764,127248076626611792170180712),(1765,115763281340272815010472040),(1766,963886880972759098),(1767,1053968770869780564),(1768,1080981572541087827),(1769,9335029894578506596505),(1770,229265087398074),(1771,77380587593332632793604296),(1772,1144037463138140328),(1773,129758144225455),(1774,945862965659049165430069387326),(1775,76775645036653097404719207),(1776,70730646814520908402647144),(1778,138554573144173),(1779,1135033563357347961),(1780,98964435640381),(1781,105565196886077),(1782,1711473423597674604),(1783,1724984222479786092),(1784,128107333427397),(1785,441399498229973042),(1786,1585399016740077641),(1787,31133455840301347754287154),(1788,986394983572717723),(1789,9298158932676165722259),(1790,846776247090618516),(1791,959373385405841557),(1792,100067638714425),(1793,1085491219281592478),(1794,1400689310483333182),(1795,14093884488297558556734),(1796,886437612311621326649788203072),(1797,9372026982006338330733),(1798,918840439003709588),(1799,7859231815839272698003),(1800,8191340768108928786603),(1801,100065759666233),(1802,42540448075059223766066435597719175335),(1803,918837140468826260),(1804,5152326321881675633140641840980141),(1805,27986460780),(1807,66196215769284165007417492),(1808,76775645045663053291045066),(1809,71939388288306286689861830),(1810,116558635663509),(1811,572025879535648830),(1812,1144046258022211637),(1813,208920095703165),(1814,1062978718233223341),(1815,117656267792479),(1816,873787398487720084),(1817,208919289897025),(1818,918840439003750548),(1819,1153060607526084773),(1820,9297996782744386895935),(1822,115461271246282647860666462),(1823,529896976431738580013463830676),(1824,7084387493899240202298),(1825,626469599635503999223128817820),(1826,9297978736457355042839),(1827,846777897163530409),(1828,105561237291063),(1829,1148547663123570861),(1830,314465182945363844141859397657),(1831,304928894237698004548296326711805285138568),(1832,1720506457818669143),(1833,115460902113240587350884446),(1834,7084387463658375430199),(1835,1724932538856071221),(1836,129758144315567),(1837,12617996332616766644249),(1838,255041944849050336551080542231),(1839,8855301946572114747451),(1840,633893007081312119729128022171),(1841,846820508001989285834708910162),(1842,29622150960302524432080951),(1843,846820507485345285507434299446),(1844,108202661326189092441350185),(1845,9408902456310238666908),(1846,14020489368602487210037),(1847,3407821181341525858087600866607128),(1848,846821716927538632809194864695),(1849,846820508001719015980996902967),(1850,8707732500335073534116),(1851,1711473424000778365),(1853,75263454537274165730443410),(1854,314466392129446893997741531189),(1855,1121524412468011156),(1856,5152326321881675633140641572356259),(1857,4612127416275209461810),(1859,1144046259231162536),(1860,5152348606010902689169150831288379),(1861,628946084214071732561113546947),(1862,105565331120191),(1863,959372836052836505),(1864,1058450378587398298),(1865,846820508001935232743575797814),(1866,8486367065098930667583),(1867,12214247475),(1868,77380661380311125581226160),(1869,76775423657688928290668648),(1870,105565196853305),(1871,14094393464882962882654),(1872,71938207566063035659657379),(1873,108205576227017358930927714),(1874,594281949503896141944637423710),(1875,42208100588053018892130434807633502261),(1876,115461049714214774791528542),(1877,855787295844196525),(1878,855787295844212909),(1879,855787295844212911),(1880,12618036868861838139465),(1881,918840439607877802),(1882,76775977078046429478715496),(1883,69521130789177803976458290),(1884,70730757666127634998034559),(1885,77378373754336014912389295),(1886,77380439803184168775884975),(1887,1121502422705283236),(1888,524942193923181557990433161362),(1889,343042845704974441137663881440471383244898),(1890,855786745148760218),(1891,1004423127722606779),(1892,623996742056138880913351966788),(1893,14228717765),(1894,1067459227311104173),(1895,14094393464882962882622),(1896,959377234703327385),(1897,210569363144829),(1898,1896133097444515890),(1899,8634112156673470488634),(1900,756688308402659385),(1901,1908857),(1902,8892344075503443386521),(1903,11476992165),(1904,1085497818096607451),(1905,8707921669111273504914),(1906,959373384130699413),(1907,1071986469458370733),(1908,8670956115124821647541),(1909,8670956115125022998715),(1910,927847638929727662),(1911,113262651236539),(1912,71333560148283137287602345),(1913,8892389092256921264297),(1914,72846488553452171605598395),(1915,71335294313368899676373162),(1916,13691617429),(1917,8892389109850718036131),(1918,14020660513089405796424),(1919,72846082535912671397879967),(1920,1071985918628880557),(1921,77379554359467530467483801),(1922,842274297536159913),(1923,72846082585455016682102953),(1924,9150418326008145838104),(1925,58337349310489194053025928),(1926,77378779596215884910551200),(1927,109958746939495),(1928,186926976655445),(1929,1071985916615434396),(1930,1860040527677186101),(1931,846779546028302490),(1932,927847638728401050),(1933,584378731015118026148848926885),(1934,1013430324829692069),(1935,101167217778845),(1936,100067638714472),(1937,1071985918629028047),(1938,626469296813757789356646924457),(1939,1153060608600137915),(1940,8670956106328527184019),(1941,71032472450065443151257762),(1942,8855500134100294574284),(1943,864774695164502069),(1944,71335294313369449834848418),(1945,7822284278444984172628),(1946,873797844385079445),(1947,815246101829664925),(1948,9445881514500852031647),(1949,846776247090651289),(1950,14698586269),(1951,1148557009375551707),(1952,631425590553520425547173478559),(1953,1085480771773603998),(1954,14020390286112150356027),(1955,77077802709064273244840082),(1956,77378373754329416634466457),(1957,11437846116895210397755),(1958,12618608891993600540745),(1959,12618608891993601409118),(1960,1153060609002791093),(1961,1032514536209345353748117733435),(1962,1085496717511090332),(1963,113261375922331),(1964,9445881516150320799919),(1965,170982447259701),(1966,58337681405931763935813792),(1967,7969853728537095381128),(1968,76171182144862937220243660),(1969,1071985918628978861),(1970,98964167204921),(1971,102766516906484831129059382),(1972,8634085116382598930465),(1973,9150395774467387613225),(1974,8892344068356080902325),(1975,9371999948312939389012),(1976,139653682085999),(1980,106663836426386),(1981,42540346742246319529917885509111324808),(1982,188572821504050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c2054c6c11435 0x27dc1688f251c2a 0x295c0f581ef0a72 0x2a474381a5938a) (w 0x1b040448029037a 0x109e65a8db28153 0x11264c5897f12ed 0x36ec6b586c5084d)) (q (w 0x1b040548e370fa2 0x2a601485390112 0x23a45868ed510b9 0x1b144958973083e) (w 0x22e2213caef1b5a 0x69621386c5034a 0xb3471b8dd30de9 0x1b040de80a9034a))) (q (q (w 0x1b1c01485390112 0x109a054c0290a5e 0x2a439a80890d82 0x2b420d2c6c70052) (w 0x241c43f8db5194e 0x329c66a442792c2 0x23e4438892f0abe 0x231230ec929124a)) (q (w 0x165443c812f152e 0x233a3fac4c30abe 0x1ecc3fa88ff0576 0x2184408885d1466) (w 0x187449e82bb961a 0x1b1c474841f084e 0x1b14399873512e6 0x2a401480890d82)))) (q (q (q (w 0x18767878cb6884f 0xb3412f816b1885 0x130c11f877a8feb 0x24ac3fa893f11a6) (w 0x107c6d68b0d10ba 0x1b1c36288e912e6 0x271438181a5084e 0x1ccc39a80890d82)) (q (w 0x2322054c0290152 0x249447c8871081a 0x109e73988d2834b 0x250c43f8db517b1) (w 0x3d4c42d47f59ba2 0x25fe6d688029173 0x71421a83450c55 0x1c0410e81651e5a))) (q (q (w 0x14e429d89c50e06 0x1b1c0088b371a56 0x286a0e2c2d50a22 0x1b0401480a91a56) (w 0x8740e28dd8843b 0xa40548089037a 0x196c15d41c58d82 0x21743d981a5127a)) (q (w 0x39ca0d2c65b161a 0x234c42e84c31466 0x3774496893f1b6e 0x34d210ecb9b034a) (w 0x230c32d855f1652 0x23946e688df10d6 0x1b1c10e88eb11ce 0x1b04695808912da))))) (q (q (q (q (w 0x87601480a919ba 0x1740f081691dc5 0x1c0c380826104be 0x34b410e82cd138a) (w 0x2a60548029038a 0x24ac6d58bf7122d 0x25b44b481c5927a 0x1b140448cdd0152)) (q (w 0x2c82014c0290a5e 0x4ac2ca40898abe 0x338a10ec5610153 0x284456042bb859e) (w 0x7c464545618476 0xf261e4846491bf 0xf82232c1131911 0xbc04543e189c2))) (q (q (w 0x26de3968f588117 0x2e6a3e0c38d0f81 0x12ec6824a1185ba 0x29e62df8dde94af) (w 0x3d1a560c2291e15 0x8c5934ad18d02 0x2ca61b28ebc964f 0x34423dfc5830f7d)) (q (w 0x8c6a545a58b4a 0x187e310861e9657 0x3aea382c7051ae1 0x1aa40844b9b86ca) (w 0x16a62d485aa8d53 0x28d22d5c52f1bad 0x1c245c54a3587e2 0x2f662838e4e9717)))) (q (q (q (w 0x2d0a5fbc0dd1a39 0xcf457f4b438e86 0x1a3453c47378e6e 0x147e262851e94f3) (w 0x38b2263c5e5098d 0x1c145754c898c8a 0x1db611c876c8e0b 0x2f62645c7091bb9)) (q (w 0x16e441e4bd98022 0x13e18a804e907b 0x2faa653c05709b1 0x4d41db4cb58cb6) (w 0x289e25b8a26996f 0x2dce28684bb16e5 0x2a7a671c02912dd 0x1aba682c4cd07de))) (q (q (w 0x36742b04d118c02 0x130c2b04d1b9256 0x252468488fa8ac3 0x346e68d88e89a3b) (w 0xafa672cce512c9 0x1b1c508860100e2 0x92467280010e62 0x39f44c742bf8476)) (q (w 0x16aa672c90b128e 0xafc6728731166e 0x92436080010c02 0x338c4958d1b0aae) (w 0x395c55342bf91d2 0x48c08c8b2c8b57 0x443028bb70b1a 0x16ac4b94d1b8a22)))))) (q (q (q (q (q (w 0x1b0449e84c30b57 0x338c15f892b0aae 0x1b1c3e442bf91d2 0x2a5c46e47c9924a) (w 0x28f45ca4d4b910a 0x35c653588849a9b 0x2a1a6cec56112e1 0x212424f822f0c02)) (q (w 0x251c7368c610002 0x1f246ce89491276 0x296439f85570d82 0x49465b47c98492) (w 0x8bc3008b770b1a 0xb4c39f86c10002 0xb4c2888c44950f 0x15846fb892098c3))) (q (q (w 0x2a1c3e44d9d8476 0x3a9a3e4c8e90492 0x352a2b0c5610f86 0x1b1c3fa8a7917d6) (w 0x158469588030fee 0x36722b0c23b0986 0x155c12480011a36 0x3a7c68d89228feb)) (q (w 0x1fdc75885570002 0x34ac3bd880310ba 0x92411d85610fea 0x130c36087c90aae) (w 0xafc49e88e91256 0x2cdc48c42bf99c6 0xafe15f89688ac3 0x1f2635a8af70d5d)))) (q (q (q (w 0x286a3facd2b1b59 0x18040384a1b8492 0x35e46d68dd90d8e 0x25b2038c6c10492) (w 0x286c68d8973038a 0x1b0412480710002 0x32f443c407191d2 0x4945a641c592e2)) (q (w 0xb441178b770b1a 0x2d2437e4a1b8e7e 0x2a1e4b88f4f0616 0x257bca590aae) (w 0x92457b85ff1436 0x71468d8a8695ef 0x924000892b0aae 0x2ae473641c58d82))) (q (q (w 0x25244a189470cb6 0x1c457b8557038a 0x1c43fa88e90d82 0x1c667182bf12d2) (w 0x23e449b8d091269 0xafe1128d10838b 0x5ee480817b10f1 0x2a1e47b870b1245)) (q (w 0x1cf42ff84bb1491 0x18bc54385ab1493 0x216c7588f450062 0x1de440187fd1092) (w 0x8ec1248ce50f2e 0x34244a345ab8986 0x7142d5894911f6 0xb445a1811a8b57))))) (q (q (q (q (w 0x31d257bc6011573 0xc4037822706d6 0x2b9406080bf0106 0x143c6308601002e) (w 0x1d04084814105a6 0xdae0098c9e8183 0x2d0e28584bb0236 0x130c3cb87fd1e9d)) (q (w 0x17fc48b4b499686 0x1e5c3fe8eb11692 0x8ec060893d0986 0x2d2612485ab1256) (w 0x6c61a8a090bad 0x175e185823b0492 0xfb46d78cb51245 0x282611d84c3153e))) (q (q (w 0x88c1db8a1d036d 0x168428580150062 0x4242eb82d10dea 0x282449e45a18e82) (w 0x175e2eb86051413 0x175c5048b371c51 0x24ac3a08b490b42 0x15d42bb85570b56)) (q (w 0x17fc5a145a18af2 0x1b1c71c45d78182 0x24842eb87c30e2a 0x200c3fe885b1d62) (w 0x251c4c784c30f2e 0x9242d5892b0b42 0x15dc2ba85790aae 0x168611d8ce300e2)))) (q (q (q (w 0x1ff442d8eb1150d 0x16ae26187971006 0x282637a86c705ad 0x23a4038852f0b41) (w 0x274e30089d28b43 0x10522d0c5a112d1 0x20ec3d98a879906 0x25c44808a77072e)) (q (w 0x1bd44b982870d76 0xe5e285873d0bfe 0x281c124884112e1 0xe5c4b98aa710b6) (w 0xe5e2ab8577038a 0x1c4441dc9eb1d61 0x25cc5df893d122e 0x155c2bb81c5072e))) (q (q (w 0x240c684897a838b 0x15dc2ab81c512fa 0x25b45678916838b 0x71629781c4872f) (w 0x210616886050de9 0x92428585d70036 0x2bdc44c401b8e82 0x3ac43fb87a70096)) (q (w 0x24f448b88790616 0x30400a824912e2 0xe5c49e404b8492 0x6c02580c18d72) (w 0x1fd435d892b12e6 0x15e42ab81c512d2 0x168447485770aea 0x25bc00dcce300e2))))))) (q (q (q (q (q (q (w 0x8fc7be8a968097 0x231468488dc80e3 0x34742618071038b 0x3934441430b8d3e) (w 0x251c4c7890b11b6 0x8fc0e2430b8616 0x28da0e2cd1d0b56 0x25944c789210986)) (q (w 0x71650881c5128e 0x21743638aef0ef5 0x230445788a70986 0x155c3608d7905ca) (w 0x1dfc02c43978052 0xeec2ca874d025e 0x2a2400c8247048a 0x28cc3bd88111522))) (q (q (w 0x1e7442788530fde 0x2a6c6c542458986 0x91e4f88a071006 0x2a8420645a18fee) (w 0x16ae43c88d1152e 0x346c32e810b12e1 0xa42ab830b038a 0x229a085c3970d82)) (q (w 0x155c4608aef17a6 0x22e46a341c58986 0x6944b9430b9316 0xc2c30e81a59a36) (w 0x1b040e2810b0aae 0x12c014892b072e 0x42c3608c428217 0x25a447486c7127a)))) (q (q (q (w 0x25cc68489008217 0x22d417281c592e2 0xc2e01485570d82 0x13a410e80350fb9) (w 0x28cc4088a891846 0x1bf442788530fde 0xe5e2dc86b9060a 0x256c1cb81f50061)) (q (w 0xe5e49589711202 0x164c01a8c0917b9 0x2a445448eb11846 0x214c3f78a331022) (w 0x16dc18286fd109e 0xe5c49e40358b72 0xa42c285830aae 0x1c846968dac860b))) (q (q (w 0x310a182c8b5060a 0x28dc48b86c7034a 0x25b44b98bbf12b6 0x12c1858305127a) (w 0x23a408586b90052 0x34ac6b5410b92d2 0x165404b8b9e834b 0x20445448c231a96)) (q (w 0x214c3f78a3313de 0x130c37e884f1092 0x233c0388876812f 0x299a04bc4c3012e) (w 0x5c05b86fd0092 0x155c261809718c2 0x220a182c22f0052 0x236c761807118c2))))) (q (q (q (q (w 0x130c182830b931e 0x1bf2182c0290aae 0x25244a388cb1a9a 0xecc1db8301060a) (w 0x49409181190d8e 0x69416380290aae 0x466495873f0d82 0x11cc1808adb0049)) (q (w 0x33e204bcc8d012e 0x1ab4116809708ea 0x155c50d86f516ee 0x123c24b873f058e) (w 0x162c1c5858d0936 0x24ac08c80290d82 0xfb45ad8922812f 0x2a7c3bd89f51092))) (q (q (w 0x234411f87970ef2 0x155c04b85ff12b6 0x24ac26186c10052 0x24ac2ab84c30616) (w 0x24f40d280290d82 0x25c204bc8e90d8e 0x69436080971d12 0x394a04bc8b511d2)) (q (w 0x46647588d317ca 0x21e204bc09712d1 0x245c5198c61152e 0xd645118a3710ba) (w 0x24f4468897312b6 0x1b0435c80290aae 0x1b1c025810b012e 0x1b0474441a591d2)))) (q (q (q (w 0x1fd44b881a511d2 0x25e085804b012e 0x42e42d86c71ca5 0x25e4b7809712d1) (w 0x6520d2c7231ea1 0xc160dc81b503fe 0x712185c23f17a9 0x14bc01485770aae)) (q (w 0x1bd46478c9e838b 0xe5e39e850b0976 0x1ae427885cb1a31 0xe5e2ff8396891f) (w 0x2b920e2c1c511d1 0x27ac5ca458b8a1e 0x25cc48b88d11d62 0x15d41cb85770aae))) (q (q (w 0x14b44ef43978052 0x175e11385a50772 0x1b1c49583971279 0x175c6d68118872f) (w 0x24fc018897d0986 0x1d042ab8397125a 0x15d43638577058e 0x397208cc0290af2)) (q (w 0x5f424785d300f6 0x10943d98a33154a 0x2e542dc885d1132 0x210437a85df0616) (w 0xe5e26187410a16 0x130c1cb80c10615 0x25cc49e88d11256 0xc44b481f5058e)))))) (q (q (q (q (q (w 0x1b1c2bb85570232 0xa601485790aea 0x3a0a060c23919fd 0x19545d941198472) (w 0xe5e388870d069a 0xf3c2ff85110709 0x2a447a784e90b26 0x214c3f78a331022)) (q (w 0x33bc5328879109e 0x130c480895b1b56 0x24f449586c112e6 0xb9a247c8b512e2) (w 0x1cc429c853b1386 0xb9e36b8097091e 0x73c568844f0c59 0x113c10b448f8d02))) (q (q (w 0xac2c28f410baf 0x1e8230ec0db1d22 0xc4247c48f01ba 0x187232ec9d70c3a) (w 0x1a3a30ec03106f6 0x195c2548cdf0bc6 0xd5414489ac8caf 0xfbc5eb868f8472)) (q (w 0x1ecc51984e907e2 0x1a7e49e84c312d2 0x1a7c42e8d3517ad 0x25a44808dab084a) (w 0xb9c360892b12e6 0xac0a442e7916a 0xa2454381188293 0x35417f469f8472)))) (q (q (q (w 0x33643638e448f43 0x36e469a47f59106 0x8f45ee48a7931e 0x1a4e2f186929173) (w 0x179426388151525 0x23744518e0b14f2 0x24344c7898b130a 0x26b6123885a902b)) (q (w 0xcac01280d50845 0x299e26187649437 0x271232bc65711ed 0x38645b04a7782d6) (w 0x2a1e53b816f03de 0x2a1c549c6e704bd 0x33ca543c32d1a5a 0x113c7458e5919fa))) (q (q (w 0x3be41304a9b8f0e 0x37ec29482ef088e 0x111c1954aa781ba 0x311c2c68e2116d2) (w 0x343c38ef7154e 0x25c165816b1536 0x386417b4acf8dae 0x5bc76f81ef03da)) (q (w 0x2b3e36b8097159e 0x1e1c2948c471c41 0x111c54d800d01ba 0x92568c32b0652) (w 0x3434480611b32 0x73c1c48a9b005a 0x389417e82f90396 0x2b4412f8265059a))))) (q (q (q (q (w 0xb9c3638a87159e 0x3c6a543c6d7012e 0x3543218e7b1c32 0xcb464c8dbd05fa) (w 0x3c6a54dc1d1000e 0x2a6c0b381690f0e 0x1b5c04b82e7150e 0x12437f8970959f)) (q (w 0x36ec165830104c6 0x2c3a37fc92b0c5e 0x1b1c0c9820b041a 0x2b3c740815d0dfe) (w 0xb9c54381d11536 0x32b237fc6d7012e 0x2a1e76f816f03da 0x111c0238ba10a51))) (q (q (w 0x96e06e832b04b6 0x2a6e16586050469 0x3ba237fc6c10dfd 0xc41c48f550042) (w 0x242c45388da959f 0x24340978884914f 0x21744ad85951502 0x346c2748a33101e)) (q (w 0x195441a83e9080a 0x2da41958d9908e2 0x2b3c01682170aae 0xb9c37f86d7012e) (w 0x73c6ca4ad1889e 0xc0455e4adb8ce2 0x232449a8b691476 0x30d410b892911f2)))) (q (q (q (w 0x2b3c568802d0986 0x1b1c172800d089e 0x25c17386ff15b6 0x2040234ad18dae) (w 0x2e845fb4af780ba 0x2a9a5a1c0dd008e 0x2d0c12e8cad16d2 0x2a9e06e802d15ee)) (q (w 0xc417c88df1305 0x229a4c1c0dd0712 0x1fbc4f7884f0dfa 0x28ea453ca890fd6) (w 0x24dc4648935157a 0x1954453892911f2 0x404453c3011b2e 0x2a9c5a18dbb0092))) (q (q (w 0x3744c1802d15ee 0xb941658ef315a2 0xb9c37f8adb0d8e 0x28c2553c6d7012e) (w 0x1244958a318986 0x17fc66486e7106e 0x11c441a83e9080a 0x155c5b4837f0656)) (q (w 0x148c10b816f0462 0x342278acf005a 0x1bfc56d86c705ca 0x2a9c36b809705ce) (w 0x97c01188a6842f 0x2d0c03080491926 0x260c01680dd15ee 0x8c4664452395b6)))))))) (q (q (q (q (q (q (q (w 0x1b9c12d86eb1e52 0x2bdc5a180610a46 0x3744c18a87005a 0x1b1c56d8aa7042e) (w 0x1bfc17286d7012e 0x3bec195406185ce 0x19bc01880db05fa 0x85e0e88adb1b2a)) (q (w 0x1bfc10b86c100c1 0x18636b809705ce 0x25c1968a771b75 0x3b7c4d3425b8dae) (w 0x108c17e8023003e 0x25cc20f87128a47 0x1bfe54487eb13de 0x25cc44c85e51bc1))) (q (q (w 0x131a389c96912da 0x261446e88a313c6 0x157c6da87eb12fa 0x20dc02486ff1512) (w 0xd34383895b0dce 0x3b7c0b78c9903de 0x24ac29180d51cf6 0xcb4030825b0d8e)) (q (w 0x96e36b809705ce 0x17340f08a930e0d 0x96c06e8cad0846 0x25c173832d00c2) (w 0x28cc7a7425b8dae 0x1fd459b8db08a47 0x217442d8a33048e 0x1bfe16584c30e92)))) (q (q (q (w 0x25cc3fac55f1a8d 0x256c6d686c70dfe 0x20544be46ff9256 0x1be442489ef0fea) (w 0x256c37f86c712e2 0x184173825b1bca 0x36f4363871284b7 0x1b5c04b82e7065a)) (q (w 0x216a12dc25b00c2 0x107c2af870d1c36 0x96c4ad89731bca 0x2a0212dc6c100c2) (w 0x25cc4b88f71135a 0x1bfe2618dad12b6 0x96c1728061056a 0x299c43c47f585ce))) (q (q (w 0x24044b988d11b56 0x1fd44ad86ff059a 0xb9c12d82e500c2 0x18649e892b0d82) (w 0x2f7a12dc9c71511 0x196c54088b50472 0x25a4468896d0abe 0x256c49586c712e6)) (q (w 0x109454042e58d82 0x2a243f589ef12e6 0x25c19082610092 0x24ac4ad82c70dae) (w 0x1b044b4806105ca 0x180416889bc85cb 0xb9e52c873f045e 0x3adc3ff87b91079))))) (q (q (q (q (w 0x199c3bb8c611e9e 0x27945408b0310f2 0x157c1458a3517be 0x23444b988990472) (w 0x4c2333c4c3116a 0x8bc3008bdf1ca2 0x25cc33382390abe 0x25c445a873f11a2)) (q (w 0x2964363892b12b6 0x1b044b4806105ca 0x5bc3208f308263 0xc84422821705ce) (w 0x199e3a58ede85cf 0x1fac4f78f710f75 0x12417282e71512 0x1b5c04b832104c2))) (q (q (w 0x1860988061058e 0x256a098cc611229 0xbda030c92b00c2 0x1b0403042e59dbe) (w 0xee01d86fc80c3 0xf9a030c0611279 0x7c41a542e788e6 0x1bfe55e8d468697)) (q (w 0x2c82030c6c500c1 0x29ba2ccc599143e 0xa44443474b8512 0x2ff42cd47bb8512) (w 0x14a23fac95f1ed2 0x17c448c48159a02 0x17c644e89771136 0x20de13987731ca9)))) (q (q (q (w 0x130244ecf4b11d1 0x229e219843108d6 0x1c42027c239009d 0xc124c1cea91d2a) (w 0x80c118417382e6 0x28124dec6b70d5a 0x3c5c17e49e38602 0x6da533c0d5140b)) (q (w 0x29de1128a6f8316 0x24b2543c195036d 0xb42eb4aa79ede 0x3a4400645d78056) (w 0x2b3e2eb80db1bf6 0x27bc704841f1481 0x29064278849154a 0x1dec568c2391169))) (q (q (w 0x237c17e4af790ba 0x1be25a1ce190396 0x29066f289731482 0x324446889711686) (w 0x36c363852d0706 0x1c3a5a4c0610a5e 0x17c45414b4d9bde 0x20d424a84049507)) (q (w 0x113c29683e7107e 0x237c71643e7801a 0x18aa24ac44f0706 0x355464888df0a4e) (w 0x2d0c30f883e8a4f 0x149c3d583891c32 0x290429683830396 0x2d2436388d112e2)))))) (q (q (q (q (q (w 0xf9a30fc0610a5e 0xf9e1c18f29163e 0x18bc32a8e2712e5 0xc41a68e191ec2) (w 0xc941f3836706ca 0x14bc4b8852d0706 0x104a1f3c61f00c2 0x2d145414a418642)) (q (w 0x2a944f78ecf069a 0xc9437c884f1092 0x37944b989710a5a 0x14bc30f874107ce) (w 0x1ccc79343e780c2 0x1d041698f7a8c3f 0x2d2607d83b89507 0x162e16981410b15))) (q (q (w 0x23a210fc21f1e19 0x6c0e288b50052 0x18436b83e70037 0x230434188848053) (w 0x71649b894911ba 0x1d721f3c2010d69 0x37ec04781270266 0x1dd436384a1024f)) (q (w 0x4ce06d873d0c02 0x24d445f876d1105 0x13c4394683928e 0x29ca027c8fb115e) (w 0x337446888b50472 0x1bd40d9828702ea 0xbf42d3865503da 0x8ac0e584fd0d5e)))) (q (q (q (w 0x1dd400a86c70706 0x36c016873d0c02 0x1840148133069a 0x4ce03080291dc2) (w 0x1abc0f2834b05f9 0x1cf429883830456 0x1a2c06d86010942 0xa4030802d0266)) (q (w 0x1d761a582f68267 0xe0c1158b7503ca 0x4cc1c480310a62 0x1cf430086c70942) (w 0x13f2099c0610052 0xb41c185a70456 0x37ec78e8afa96b7 0xb2c37a8b5b0712))) (q (q (w 0x1dd436384a10266 0x184014873d0c02 0x6cc06a84168267 0x82454682ff05ee) (w 0x3aaa57dc02b005e 0x324406a80250696 0x180457d82bf169e 0x542508afb844a)) (q (w 0x18439e86010eea 0xe0a5adc0290266 0x364c15f81b303de 0x543638b5b0f56) (w 0x18439e86010eea 0xa409982250056 0xb2c78e81b896b7 0x54099822516b6))))) (q (q (q (q (w 0xa439e86010eea 0x1cf457d413380c2 0x2c744334afb8942 0x24042618c6d10f6) (w 0x2344341804f15a2 0x22b448e856c809f 0x13c47c88c9126a 0x35417e8301038a)) (q (w 0x6cc31781ef004a 0x364c10382bf169e 0x5457d834d0f56 0x15d42bc8031044a) (w 0x18043ba81330aae 0x184250873d0d8e 0x83435a404f8052 0xb2c37a81b70b3e))) (q (q (w 0x15e40188225009e 0x1dd400a81330aea 0xa4030873d0c02 0x12cc4ec8c90809f) (w 0x1a2a099cd7d169e 0x35ca0e2c02d159e 0xc45ba838311be 0xbda099c133038a)) (q (w 0xafe11881df03d2 0x32fc66e41338266 0xc040f486af0caa 0x1bc5428f2916c6) (w 0x2e429685310706 0xe2401681370242 0x1b1c4b88133069a 0x184250873d0a1e)))) (q (q (q (w 0x4de02780170052 0x1a2c31181e905f9 0xe0c2d38d7d09fa 0xe2401680db0a52) (w 0x4dc50486c70266 0xa403084a10e7a 0x7bc73d4133809e 0xcac77486510726)) (q (w 0x2c9a09bcb4f0d5e 0x19bc1c9838300da 0x4dc0e2803116ea 0x13c2508dfb057e) (w 0xa439e813316a2 0x7941c1413780c2 0x12e419582fd1a2a 0xcac794456d9afa))) (q (q (w 0x85c006852d0706 0x36c2b6868b0bae 0x1b1c09b8389005a 0xa4030873d0266) (w 0x197c1c14133809e 0x15b6030813781b6 0x2c01884030d39 0xbdc201cb5f08d2)) (q (w 0x1acc77083930696 0x18470180610e7a 0x1284027856d057e 0x3782234c0610052) (w 0x1b1c4b980310cde 0x4cc2ef8469038a 0xa4250804f1a16 0x3b846f0446980c2))))))) (q (q (q (q (q (q (w 0x18439e86b30adb 0x4622ebc9730bbe 0x24f448088b50986 0xe0c7738de08233) (w 0x1b1c4b985df0d42 0xa40308d0b0266 0x77c17e465f809e 0x197c2eb838303d2)) (q (w 0x4cc363838901b6 0x184014804f1a16 0x1ba42d945d788d2 0x1a6c3638389022e) (w 0x4cc39e84690bae 0x11a603080291a16 0x1acc77a8f2b0461 0x85c2968ee10656))) (q (q (w 0x269c0b48ec08baf 0xe0c28786f3150a 0x45c2d9852d0a62 0x197e39e802d026e) (w 0xe0c34dc1ef134d 0xafc359852d0a62 0x175c32f83891bf6 0x39ea2ebc4a10e7a)) (q (w 0xe0c76f81cb150a 0xcac06d82fd0a62 0x175c25c84b30062 0x11a43638d0b0266) (w 0x175e0308029009e 0xcac0068f290705 0x1a2c10b852d106a 0x1a540c8802d080a)))) (q (q (q (w 0xcac17289a6842f 0xe246fd852d0a62 0x11a436385d7042e 0x1842508d0b0266) (w 0xd2a099c04f0052 0x8841c1421781aa 0x32172c73d0d6a 0x28221a5cbb3106a)) (q (w 0x16b42d3806f0172 0x1cf46fd80930a62 0xb94363802b0942 0x36b408c42e580c2) (w 0x1abc4688ee11256 0x1b1c4b882e50402 0xa403084a10e7a 0xb96099804f002e))) (q (q (w 0x88435988df05ed 0x11a639e83830386 0x11a46f8834b1d69 0xa403084a11bf6) (w 0x4cc0178405009e 0x35fa1a5c2e50bbe 0x11a61b989730ada 0x11a435086271bc1)) (q (w 0xd2c1b9820712e6 0x18439e82e50bbe 0xb96099804f0052 0x1d721a5c7a116c5) (w 0x1ab40fe834b0726 0xd2c31344698d6a 0x372c4c14531839e 0x177c29886c712e6))))) (q (q (q (q (w 0x184250873d08d2 0xb942ab81330052 0x1bc0808a0488d3 0x1be42c80b9166a) (w 0xb94030859d08d1 0x1c4451e86fa8203 0x1bc656830108d3 0x168c2cf862f1412)) (q (w 0x5c39e86b50d5e 0x18425089710aae 0x15b63178dec80df 0x281c2b686271b91) (w 0x177c388885d10b6 0x81c4b8897300de 0x4041a683730402 0x18425082e50aae))) (q (q (w 0x1be099804f0052 0x25c4495811911a1 0x1bc3388dad0d8e 0x4cc01480610942) (w 0x40652f896880df 0xd2c08cc9171bc2 0x1cf435a86ad03fa 0x39ea172cb9100c2)) (q (w 0xbdc06a80dd1dbe 0x2d44172434b85f2 0xd2c19584b90e7a 0x14c474d42e580c2) (w 0x1a6a172c2e50bbe 0xcac6938cad003e 0x3a6a1b9cb4f0d5e 0xdcc56d856d8bbe)))) (q (q (q (w 0x1b1c17282070402 0x4cc037804f0e7a 0x2e42172c02900c2 0x15b439e8b510232) (w 0x1bc36382e50ce2 0xa4030804f0266 0xb442d7811a809f 0x1dd400a406f8e7a)) (q (w 0x46639e86011572 0x1ad4099c22d0705 0x14b477542e58966 0x1aa42bc858a86e7) (w 0x12cc0af83828adb 0x100c2968eb282bf 0x20b4018815f0726 0x15b46858dfb011e))) (q (q (w 0x46400b86c706e6 0xa403084a1009e 0x23447348898811f 0x100e49e891712d2) (w 0xbda2b6cdad154a 0x15b4410861b0376 0x2dd431788df12d6 0x19bc6d686550266)) (q (w 0x1b1c68581c50062 0x23c027873d0232 0x15b601480610942 0x22d4261823905bd) (w 0x36b4468893d12d2 0x177c49582df922e 0x714018866f0ada 0x23c32a86c71a16)))))) (q (q (q (q (q (w 0x23e01480610942 0x2d3c35a85ad1e19 0xb7a0e2c2270e7a 0x14c42b6c9731b82) (w 0x1b1c49581c50bbe 0xa4027808f00c2 0x4060808916838b 0x71432a867105be)) (q (w 0x23c08c86c71256 0x23e0148061009e 0x57a0e2c1010ad9 0x24ac0e2866f1dc2) (w 0xd8c1b281190062 0xa4030808f06ce 0x504712408f809e 0x46619089b30766))) (q (q (w 0x4245418601002d 0x3b7c300806e82bf 0x57c00a8e2505fa 0xb1c130811906c6) (w 0x13c04788450642 0x6c03080290e7a 0x105a014c0610dae 0x2b3a027c16d0f42)) (q (w 0x16a43ba406f8af2 0x23e03086050022 0x7cc387862f147d 0x12541c186550396) (w 0x340b883f516e2 0x57208cc4af0aea 0x46458f81d1009e 0x1bc01885751bf6)))) (q (q (q (w 0x2bdc767404f846e 0x130c02781199b5a 0x25c44b98cb1127a 0x24ac468808f0326) (w 0x1b1c01480610a5e 0x12542968d54809f 0x85c64a408f80c2 0x23c0068b1f1d22)) (q (w 0xc42ba844d1bf6 0x1be030852f00de 0x14bc2bc80db024d 0xfd43488e22811f) (w 0xd543414127895e 0x32c465f415f9216 0x57e468841f02be 0x30d44c780c11181))) (q (q (w 0x36b4468830102be 0x71c1c140c19bca 0x49c00680c105ee 0x23c01885751bf6) (w 0x14bc363806f0a9e 0x13e0308029009e 0xb5464f85b115c9 0x142c30280110eea)) (q (w 0x73c296852680df 0x25a434f88b4811f 0x462060c7b31202 0x32c449e84c3011e) (w 0x18449588d112e6 0x22d2027c04f0d8e 0x24ac43c8cb10eda 0x25c2047c93d11a2))))) (q (q (q (q (w 0x25cc6f2841f169a 0xe24017806e8233 0x142c00882d51ebe 0x1ec44f887f080df) (w 0x236c45f88831066 0xc543b6415f928e 0x243446e88c1110a 0x29ca0b6c9371292)) (q (w 0x1eec11c817182fa 0x236c45f88a10f86 0x7164bd898f1216 0x57c0b68deb011d) (w 0x13c1a680610a5e 0x304427408f8d8e 0x72c32686f90183 0xe2401686890706))) (q (q (w 0x376a0afc4c312e6 0x3044d7416d8c5e 0x5b45a68c3d1842 0x25cc49e84c302be) (w 0x187c468892b038a 0x1b1c047806f069a 0x1be0308029009e 0xd34037852f0231)) (q (w 0x25c2027c061009e 0x181416586f50e66 0x14b4774406f8a16 0x28fc767408f80c2) (w 0x1ccc6f288d11962 0x181428582cb0dea 0x1b1c037808f12e6 0x1be02780610052)))) (q (q (q (w 0xe0a047ce190705 0x3061c480db1686 0x18b40b584470ca5 0x80410582070362) (w 0x30604780c1041e 0x24f476784c31359 0x3044b889731b5a 0x1ccc495806f069a)) (q (w 0x181436382cb0dea 0x13c03080290a16 0x3062da861a80df 0xd2c08cc52d0655) (w 0x57e037804f00c2 0x194c00f8f290d35 0x187c047852d0656 0x1b1c0af871300c2))) (q (q (w 0x3242027c04f00de 0x17fc06f852d0a4a 0x1be0308029009e 0x15e43d583e70711) (w 0x1b1c25d806f01be 0xa402785ff0e7a 0x2fd437c404f80c2 0x24ac4b8893d10f2)) (q (w 0x1841b9804e80df 0x340938030811f 0x2ccc0128b2f1cea 0x324417b80db01aa) (w 0x153c6fd852d064a 0xa4382808f0c96 0x92047c04f00c2 0x168c192821f14ce))))))))) (q (q (q (q (q (q (q (q (w 0x4241b540df896a 0x49e3a0850b1082 0x49c37583231735 0x15d42bc803101be) (w 0x13c3a08029011e 0x1bc45a408f80c2 0x18bc70c8de480df 0x16cc1c1814100de)) (q (w 0xd940188575095e 0xa4285808f06ce 0x18402787410a5e 0x50471282fc80df) (w 0x35dc1dc82611dbe 0x211419082c71652 0xa4285884100de 0x341c030804f0e82))) (q (q (w 0x6c0308029009e 0x1b1400dc0610dae 0x1cf430087748053 0x1be48d8918809f) (w 0x23e30282d5195d 0x316a014c6c10051 0x24ac49e89731b56 0x57e29c8d9a81bf)) (q (w 0x5b64b5865912e5 0x7164b9830f12e1 0xa210bce971169 0x190431342378d86) (w 0x85c0bd42df8396 0x35c44a4417b9256 0x20cc43c430f926e 0xd2e45a893d11a2)))) (q (q (q (w 0xdae485835511b5 0x1d2a1b9cabd0e19 0x11b426043e78f66 0x107e78f8146882f) (w 0x22d224aca311281 0x2a5c435417b82f6 0x12be4728dcd1186 0xa5c03b881d18c5)) (q (w 0x29c225ac3ed02fa 0x149e25a83ed0d72 0x240c47f865711f5 0x153e5d188768a63) (w 0x15b625a86bd013d 0x14c648385311209 0x220c45f87af128d 0x23cc485896511b6))) (q (q (w 0x241431885308aeb 0x17c2714531920e 0x15e607f814680bf 0x67a2cfc67f1e45) (w 0x1e5445345a38fba 0x15e62bc8ae48b4f 0x385c19481e105f9 0x4b609683988b53)) (q (w 0x114c40a80210089 0x4d456c40459a72 0x114e1bc8ec68733 0x26322d6c0630b51) (w 0x247c4b18987159a 0x16be29a8de50db2 0x22642d8c29911a1 0xebc0d181f28baf))))) (q (q (q (q (w 0x380436e41a38452 0x186e2f6891683e7 0x16ba30fcd690db9 0x155c36486c11326) (w 0x291c48145af8aee 0x14c6298890a8c97 0x275c17b464d948e 0x1b620e6c031039a)) (q (w 0x1f242c28f430202 0x1b046d487170e32 0x16bc2c185770d92 0x245a2d7c6c112de) (w 0x1b2469d46538bce 0x1b7232cc6c10caf 0x329416d465f932e 0x7840ef81c7002a))) (q (q (w 0x2c9c17b80690386 0x36a4366865f0656 0x6ca0e1c6c90d82 0xa1c3af41c7802a) (w 0x197c19586dd0c3e 0x14cc6a881c306ee 0x12f476686b68387 0x1cb4116871f0cf2)) (q (w 0x70c69d83691b52 0x1b242d78d510a66 0x1b340f941c38d82 0xab42a787f485b7) (w 0x1b7441888111a9e 0x193442888531612 0xdde2988de715f2 0x240c298ca4711a5)))) (q (q (q (w 0x193636c86530a9f 0x1a0e115816b0371 0x19346a780151ab2 0xddc36c86dd050e) (w 0x1b0429a85331aa2 0x1b242d781c3037a 0x122c67d437785b6 0x1cb435a87c91e72)) (q (w 0x193614386dc8917 0x19e401883710762 0x34c40f78e0f0916 0x34ec4db872d045a) (w 0x16bc0de86c11aa2 0xddc4ef81c30d92 0x70e36582db0a66 0x70c16dc6c112dd))) (q (q (w 0x1034784889e8387 0x70a1bbc8d91112 0x1b3446941c38a56 0x77c358448b8c96) (w 0x250a344c6290b5f 0x16dc6824691955a 0x167c29a861c8d2b 0x70a30ec48f0b3f)) (q (w 0x35445b180311c96 0x1efc32c81c30a6e 0x189a34dc1c30cb2 0x14cc5b184bd0b5e) (w 0x1a6c01685371aa2 0x196433686c11b52 0x70e16d852b0386 0x16be1b786810e3d)))))) (q (q (q (q (q (w 0xe961d283ab15c9 0x164a34dc3f90799 0xcac0e6469d88ba 0x1b0432c896e839b) (w 0x1a861678b8c8cb3 0x1bce016844d19f5 0x17a37dc9931b4d 0x237c6a4405f8a0e)) (q (w 0x1d760088c9e8e33 0x22023b6c08119b5 0xec4b84775881a 0x1244b88deb116a) (w 0x265c577850709c6 0xaf40088a768077 0x1b3401d861e8f43 0x1b0429a845312de))) (q (q (w 0x2ac271403b8386 0xec41da8b25016a 0x1cb41b786af11be 0x35441108da90076) (w 0x196433d86c10a6e 0x4416c403b939a 0x141c42c80bb18f2 0xdf40c78210816b)) (q (w 0x8461bc8ec4831f 0x2514484877511b1 0x37543d8861f11e2 0x2d64d580b506fb) (w 0x3a844b78d591b8d 0x84405a86c906de 0x138411081c1031e 0x3429b8d510a4a)))) (q (q (q (w 0x196429a85810cf6 0x70c01d83db0d82 0x2adc715403b939a 0x1b744b1898d0b26) (w 0x846366837c816b 0x1cb41b783330769 0x354411084530422 0x160436086590a6a)) (q (w 0x16140e18ed1028a 0x160c018803b1e7a 0x31e41be47758b0a 0x1ac44d588590842) (w 0x1c64706818f0322 0x354411081690382 0x340e684e10a6e 0x196429a86c10cf6))) (q (q (w 0xec2c285830b02 0x70c3ba83df07b6 0x17c108403b939a 0x160429a81c30d82) (w 0x161401d803108a6 0x17c592418f8b06 0x36a435788df076a 0x8840c7872d06de)) (q (w 0x70c36085371aa2 0x161401d80310cf6 0x25ba02fc6590b06 0xa1c16c86d107a6) (w 0x2b7a0c7c0bb17b2 0x263448488d9069e 0xa1c36e88bd11e2 0x1c5c35a842115ca))))) (q (q (q (q (w 0x36a4366818f00e6 0x70c33d85810d82 0x88402f84e109be 0x161401884531aa2) (w 0x26ac32c85350b06 0x160429a837d0a6e 0x161401886cd08a6 0x2c920c7c6c10b06)) (q (w 0xed41d88047014a 0x1cb41b786af11be 0x14942708221031e 0x1b046d485371aa2) (w 0x161401d80310cf6 0x11e02f86590b06 0x1ac4143849f0169 0x114c110871909ce))) (q (q (w 0x19ec2ab8da91aa2 0xf7c2c185850062 0x196429a81c300be 0xec02380630d82) (w 0x114c2c0853506fa 0x160c2c280310d9a 0x1cb4357405f8d82 0x354402f82210e32)) (q (w 0xc433d804700c6 0x36a42c185850076 0x25ba01dc6c10cb2 0x187c4b740478cbe) (w 0x11e366804680bf 0x21e2052c6cb06f9 0x1f1c5c740b594da 0x263448488811396)))) (q (q (q (w 0x63e4b188bd11e2 0x1b0436681f312dd 0x1b34360805e8383 0x17e0e181c11da2) (w 0x1c6411084210d61 0x14dc0a3803118f2 0xf6c02284e11aa2 0x9f46b18264808b)) (q (w 0x44c0068cc502d2 0x11401586c901b2 0x1b0432c8da9102a 0x17c1ed84e11c3e) (w 0x7046a885330386 0x204c35840458076 0x36a402284b10e32 0x17c27086c10cb2))) (q (q (w 0x1160e08d510386 0xf4c47883771211 0x38ac42787b3019a 0x331414389750d96) (w 0x14a469c8f571086 0x19cc3cc867b0cf2 0x196429a84df008a 0xf6c2708e1f0d82)) (q (w 0x354429981c300be 0x14d4052803b0382 0xf6c2708e1f0d82 0x354429981c300be) (w 0xed2022c6cd0382 0x305c1d8405f98e6 0xccc52a803106e2 0x70c6d48d51045a))))))) (q (q (q (q (q (q (w 0x1cb44db81c10d82 0xee01d8659008a 0x1161da80ab0761 0x1aba052cb631cd5) (w 0x14dc05240ab845a 0x29632c803b0a66 0xc4258844d0d11 0x19b46a8853716c6)) (q (w 0x70c32c8da9014a 0x197a066c03b0d82 0xd3c0c740d98d9a 0x23c4366876d11b2) (w 0x3406880d91212 0x14cc29a861d019a 0x2d8c6128f010d82 0x196401d866d0a6e))) (q (q (w 0x2942cf40cd9aa2 0x31dc55840d18076 0x34400683470c4e 0x3c040528535019a) (w 0x19b429b8b63184a 0x2966a886590076 0x2d8c052872d0155 0x1b046d485371aa2)) (q (w 0x14ac32c803b0cda 0x2454758893a8077 0x24b2052c95d1252 0x2494498890f15d2) (w 0x271429282fa8157 0x34664b8930819b 0x1ac2089c03b1255 0x7f419584b711be)))) (q (q (q (w 0xde406e8a2905f2 0x194c4b440dd8cf6 0x1b240e0c6d9031f 0x87418b80ee8387) (w 0x28cc503880f0dfa 0x247c4c68eb10fee 0x258c4a2890912f2 0x7d42ab81130386)) (q (w 0x11c0d286c90b02 0x9744dd40478cb2 0x61450d82f70042 0x349434181b9040a) (w 0x1b3430f80930022 0x1b641438d59044a 0x161406c80dd0dba 0x11c2c086c91b52))) (q (q (w 0x864b7865906f2 0x25c32c81a501b1 0x1b242c0803b0042 0x8406c809681bb) (w 0x36601d86c90b02 0x232444887a110e1 0x1b7452382ab055a 0x1e8444d411391f2)) (q (w 0xa54155887b11a6 0x233a0c2c903153a 0x6e644b88770f42 0x228444187a111b5) (w 0x21ac3d088c2839b 0x6e40e682451116 0x7d636e8a9d052a 0x7342da803511d9))))) (q (q (q (q (w 0x2a7414a81f50372 0x1b640c285e91202 0x36412481130dba 0x19646d4855701ba) (w 0xec0108097008e 0x224a06cc6c90b02 0x291c15588cb0f42 0x23ec54e88730dba)) (q (w 0x11c010809701b2 0x160401d86c91b52 0x332010c6c10cb2 0x3f41a4404786de) (w 0xedc19289df03e2 0x2d3c357864d0762 0x33639682271b52 0xdbc32b8a590cf6))) (q (q (w 0xfc421f40d98042 0x28cc4118c5b1732 0x2b0c57e884f10a2 0x258c4c38ae30c62) (w 0x26044c68933128a 0x3b346a98f1881bb 0x36a45a786af064a 0x37433d872d044e)) (q (w 0x3644bc8097008e 0x155c01d85190d92 0x841b785830b02 0x8436480288043) (w 0x1b6404b40218076 0xec2c08021091e 0x3cfc36489930d92 0x266479940478042)))) (q (q (q (w 0xa5411f8cec81b3 0x235c72f8989006a 0x25844a1890711de 0x122c06c86d90bc2) (w 0x291c46440358d9a 0x291c46140d991f2 0x3bf43ce81cc81bb 0x179c2f48295140e)) (q (w 0x1b6436e8a9d0fee 0x7d432940fd98b6 0x1b742f485c30542 0x37429880fd0db2) (w 0x291c46540dd9202 0x1b3406c80dd11f6 0x123c04b80351b52 0x1b2402385570042))) (q (q (w 0x34ea01ac03b0b02 0x30dc1b78681019a 0xec3648097006a 0x1b04010848f0b02) (w 0x33d46c34021939a 0x11e14a899a806b 0x2404066ca4711a1 0x8436689b701b3)) (q (w 0xa5448040dd8cae 0x362089c8d101fb 0x3744b741858d9a 0xd4691842a81bb) (w 0x3720dcc34519ea 0x186c4b740dd8d82 0x22620f8c96d039b 0x14e464841f58bde)))))) (q (q (q (q (q (w 0x153a108c0db06f6 0x88636486d90bc2 0x175413883ef0991 0xa540d28906848b) (w 0x197a13ec6dd132e 0x88413e88d7034a 0x7840ea41a592de 0x69636681a484fb)) (q (w 0xc9c3838ecd1389 0x34ea16cc72506d2 0x69416c809714b2 0x25da04bc03b0d92) (w 0x22620d2c8d7134a 0x25ba16cc9010556 0xa3c36e42fb830a 0x3543338562851f))) (q (q (w 0x7cc19089b305ee 0x37ec06e83690076 0x8404b82fb06d2 0x21e41b88cb6812f) (w 0x234452a829b0062 0xa1c6ac822f0ca6 0x25a439686dd0db2 0xd1e5c282ba868b)) (q (w 0xbec06e83451a75 0x1b240108097037a 0x3c9a04bc96f0d9a 0x844018844d180a) (w 0x275c0af421181ba 0x57e04b82110cfe 0x25c56780dd0061 0x35520afc15f0042)))) (q (q (q (w 0x19fc5bd88df1b32 0x275c0afc09702be 0x1134708862c8423 0x840af871b0422) (w 0x1cb45b5415f812e 0x25c06c8d3b0423 0x36457686c90042 0x1c0e942fb8d9a)) (q (w 0x11347b1862d0de6 0x8417d867f03a7 0x25bc0af809701ba 0x1ff427640218d96) (w 0x3761bf8e7a812f 0x3d22010c6c10041 0x1cac32b415f826a 0x267c46b42fb8042))) (q (q (w 0x25ba1a2c54f134a 0x14bc01042fb85f6 0x8821a7c9710693 0x1c7c33d896d0d9a) (w 0xbec010857706f2 0x1c7c10482f70646 0xbec010857706f2 0x8e408c88bc8443)) (q (w 0x2d4c2da88490ef2 0x261c4bc88d90986 0x8844998981128a 0x19ec10482f70602) (w 0xde438f86cb0d9a 0x842bb82fb0d92 0x25a208cc03b069e 0x192a110c6c9133e))))) (q (q (q (q (w 0xc8e4bb88d3136e 0x12ec1bbc6530db1 0x19ec38f82010d6a 0x26dc4b64379868a) (w 0x6f4110832306f2 0x15dc17d81190d92 0xdbc1d843238042 0xc0448482230586)) (q (w 0x28045a98cb3113e 0x24221bcc23f0c62 0xde44c389b70f3a 0x22f411f87791092) (w 0x236447884c30b6a 0x26044a289790096 0xd3c08c83231266 0x1b3436486cb0076))) (q (q (w 0xee010857705f6 0x12e010837b026d 0xa54366899f11a5 0x25b208cc6c90dba) (w 0x4de08c80210e56 0x241c17dc99f1205 0x84397872b026e 0xabc43641378d92)) (q (w 0x3044b44323911a 0x214417b88230376 0x19542968ac3064a 0x46417d83690e3e) (w 0x1b2401085770c62 0x18cc31a876a8233 0x1ad40f5838285f7 0x36a425986790d5a)))) (q (q (q (w 0x12c01843798042 0xde44b6404b8076 0xd3c09b81190096 0x1b34066404b92d6) (w 0xa1c09983b68233 0xdc434381390dba 0x46401080311202 0xee364803b026e)) (q (w 0x1b2436683810689 0x842bb81370076 0x19e417241338096 0x1b240de81330cae) (w 0x842bb81370076 0x37e201dc96f0096 0x27741c185291e02 0x113433f80210aee))) (q (q (w 0x12e017867f03a6 0xc2099c3490cb9 0x211c35741d39e72 0x69433683830c82) (w 0x15dc3648133037a 0x4dc11086cd0042 0x19b40e941338076 0x15dc09985af12da)) (q (w 0xec09b82210042 0xec01085770096 0xa4c440402192de 0x8636080208077) (w 0x25ca025c0d912dd 0xd7413041338042 0x1dec61385bd17ba 0x130c63e807904d6)))))))) (q (q (q (q (q (q (w 0x25ac2ab893d1846 0x1fbc495895b12e6 0x229a09bc2871466 0x4dc2bf83ff09fe) (w 0xa6c19b88790022 0x218440886dd1c02 0x25ac4688a8b10ba 0x7340fa85ed12e6)) (q (w 0x155c01086d90bbe 0x34ec025853512da 0x12e4b789710a5e 0x105209bcf5b0d09) (w 0x1ecc3b182530332 0x29946b688550f52 0x1f420ccc31506aa 0x69639987070a86))) (q (q (w 0x6f619b87350e0d 0x16444a48bbb15a9 0x7f410082f6839b 0x126c2d941d38462) (w 0xfe46c641f58922 0x20409a8b308443 0x11cc6998ec88463 0x143421781b9079e)) (q (w 0x2dbc256899309e6 0xc459b8cc5016e 0x8bc11183a9074e 0xccc19089db0022) (w 0x94e167823104c2 0xbc2c489b70df5 0x143436a81950042 0x2dc5b784f30506)))) (q (q (q (w 0x9ae16780111552 0x13d420380090125 0xbc1068b4f114e 0x10ca149c283032a) (w 0x6342ed8031095a 0x29e00880a70526 0x12c468883908d1 0x379424e85570b0e)) (q (w 0x27045a781b9095a 0x17642ed89730062 0xc0436486d1031a 0x2cdc1998321182a) (w 0x13fc19a8bd913b6 0x9841d580a7017a 0x59c0d08141026a 0x441678e3504c6))) (q (q (w 0x11cc35b86fa8097 0x12645a786fa8373 0xc425681b9085e 0x842c4871e8373) (w 0xbc0c5820d0daa 0x2f427f804b0372 0xe7c1d58b37014e 0x38d40088141026a)) (q (w 0x98c0d0816704c2 0xac0ca404b859e 0xa0c131816704d6 0x29e00882cf016e) (w 0x1d142178473175d 0xe2c01883b7095a 0x176c6c6800d0462 0x29c364818d0bb2))))) (q (q (q (q (w 0x2dc5b782830a1a 0x440d0804b1552 0x9841908e3513b6 0x12e167826302ce) (w 0x34e45dd837312e1 0xd42ee86550936 0x88400640a787fa 0x25cc05380310102)) (q (w 0xc0471a89db0d92 0x8bc13181670642 0x143405b8cc50446 0x6dc1d38b6f09fe) (w 0xb3c13080110096 0x1b54010854a814f 0x6e628684ff010a 0x241298b971899))) (q (q (w 0xc427f86cd0126 0x33145b780a70372 0x59c1ce83a9166e 0x88c4ed8e3504c6) (w 0x12c0db83a7016e 0x88600882cf04c2 0x20c00683f51b19 0x6e401882210daa)) (q (w 0x2dc5b784ff014e 0xea41d38b37198a 0x59c02581b70446 0x9844ed82631c6a) (w 0x6d2025c2cf0022 0x24c041c167030e 0x362401240a7801a 0x4ec23581b993be)))) (q (q (q (w 0x445b784330862 0x28741d74221859e 0xbc0158223036e 0xebc13f81948463) (w 0x12a129c231036e 0x28c28886fb0c06 0x9fe39689fc84d7 0x9ac2fe80a30095)) (q (w 0x9ae256842e8147 0x88c0db428387fa 0x3d74012418d831a 0x10cc218846b13be) (w 0x345b783f900ca 0x28c0408121026a 0x17f416780111a1e 0x1b4436780928103))) (q (q (w 0xc41fe822100ba 0x442fe818d0102 0x94a040c0a3059e 0xf644ef80250452) (w 0xfec67342218082 0x59c5228031014e 0x88c53740a78016 0xfd41fb80310126)) (q (w 0x29c02082210862 0x1a402e80650142 0x20405182cf0022 0x11b401240418096) (w 0xb464f830502d6 0x21c04080850022 0x10409a8b6f00ca 0x33a2050c0a3059e)))))) (q (q (w 0x4d466280a10016 0x44020802d010e 0x3682020c0810146 0x24e2040c167066e) (w 0x1364043c4c50986 0xf64236842c8143 0x29e3028da88147 0x2b0401240418082)) (w 0x94e09d8b6e8443 0x149c2cf00ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037462735388731),(2,224854557343762),(12,1540282755446251587),(13,9372067512210203263188),(14,224855228514332),(16,2089179),(20,136904634491092),(26,594281344819616400200514977928),(29,9150269673678358126647),(32,7416460411876467220631),(34,77378373754336014173937813),(35,819747499278868537),(37,70125113998060368600178836),(39,1121528813467279513),(40,13624737989),(47,633893007081312119729127932056),(48,1121522766086627540),(55,9371999958214516793416),(56,29622150960302523693850649),(62,23576045938027306682605586),(64,626461740068100451349329838226),(65,70124486763725866201800840),(67,119861129420883),(68,14093884488297558581335),(69,932356736383549611),(70,117658147291287),(71,9187383869000824176793),(75,1932092074401251350),(78,12654718649889257062408),(79,255041945254959781412753186841),(80,1531343734435389460),(81,7969916788280344993928),(82,846820508370933181112338088030),(83,15638012073),(84,1585320401457127455),(85,7261696918847285783482872120541268),(88,977384485380456601),(90,10201538613),(96,13355938164705535516714),(99,13208364209916566904867),(102,12214804545),(104,8855446078258770772049),(108,12886392953),(110,9187433415194600308882),(111,12618716983882350755910),(114,14757683507487614107671),(115,113262651236535),(118,96718234970215894479085593),(119,871539107576350050454855843870),(121,1008911880453079195),(123,9445602264933326889115),(126,105561236906039),(128,126457260343401),(132,1121523865665151129),(133,125737472754400318926405726),(135,1531270608053706825),(136,115465033918152339079446559),(137,105565331071033),(138,616558824954601489610138919048),(140,17113751617),(141,1121528812863496361),(147,5050894465009030978569448900337857),(150,96717644530288698296041501),(152,75264524610566623800852552),(153,1794174),(155,314474552120375780027455127577),(164,4543794602070552273360911252856982),(166,7139648369265644094277714111070232),(169,1711436585461260333),(170,129358678485806842428817443),(173,126456052408487),(175,77378373754329416634458265),(176,22972025781609006702493714),(177,3800475159739217780754),(178,71335294173751263377039523),(182,139654084771951),(184,314470019238834525277763551273),(185,4706088536082561941140490478174344),(187,11437553318590417281059),(188,1747605571018563643),(189,93095110394604895396364348),(194,17114333305),(198,70126220802706440843501704),(199,126457259958377),(200,129758010237125),(204,314474551308678508387588522025),(205,208915598368797),(206,208915598811213),(207,257522661627167870579594543126),(209,4787126568747871563520468321624224),(210,1139547610761928885),(213,101716705083529),(220,61662338072320388378099860),(222,1139547610761666741),(223,1558297154224300058),(224,15436677241),(225,17114398841),(226,9372081028507650228438),(227,70125077028004430244774040),(228,72846082535912671397879968),(230,5152271845866833151335082750550089),(233,7084396503850630348968),(237,792374714829109685930913316909),(248,136355549610089),(249,12215287929),(250,9445809449759787311264),(251,187473309876274),(264,9408924974309583626430),(267,12215287859),(268,111225787599531549472956457),(270,1585320400987365407),(271,77378779596215884843425952),(272,61662338058802992224895112),(280,574462515836017383675710931080),(282,594281343638898662748470952072),(283,16711901396),(290,38094813608194424881317777634041939103543670005798),(291,126037305911864475186274386),(297,534850852614991881575043637396),(300,66525352886313),(301,210562315886612),(309,70125335413043445706031240),(316,767553957849565963395292086294),(317,824258248618221716),(318,1053937981793280162),(319,77077913200374232215003296),(320,1144028117624897718),(321,70126220865768382243831944),(327,8120623157),(329,65289410719601851901386905),(337,819738698890780713),(340,139103321989309),(349,70125113998057619821199513),(351,7084405511049885106344),(364,105564391546937),(365,2089080),(367,1085498367852109997),(371,130306356609221),(372,1153054011328929968),(373,139103993340097),(376,106392851688470108567224384),(377,9187347842952517140628),(381,1783494179231195164),(386,574473698252265855907775398024),(387,841898362468581613757310509126),(388,123159329726664),(389,4685914399168258334775),(390,810731503931039785),(391,102768066577119802993655861),(392,11363487112521276825641),(399,22971952030670855738851356),(401,7084306412612870471737),(402,112163139592379),(405,112162871140533),(414,1153060609002479789),(417,1135012671898730676),(419,38552277329681633377334761016601665689),(421,11437945196087818256446),(425,11437373174605322559519),(429,1135011022429913265),(437,9298023804342151118911),(441,572025879535534140),(443,13422764135),(448,633902378027445689815859151030),(450,8560262138234816569415),(451,5152286700545276938076911628435538),(457,138554371817629),(459,14094370921041806483550),(460,58337681405927365620785305),(466,5213114122920103227108708471480456),(477,1585320401457127453),(481,186922681409555),(484,119860593516741),(489,126455112474680),(490,117656267776091),(496,109964384469141),(499,15532451278127773425686),(513,108207347321663501165199458),(517,2089062),(518,11437373174605591011353),(521,1121502422705283220),(522,93696436785893249061896230),(523,131956429430990),(527,8265006137317552038046),(529,8633923006041897058458),(530,139654083764327),(531,846820508001854151458145681490),(540,1720444883556851791),(548,5152326321277028057713864044576872),(559,32946217245302501107204124),(562,119857573224594),(574,1765480878152605755),(575,229256563482677),(579,75263934175139728844816520),(580,1540292101295194191),(582,8560262141533687939208),(585,1058468521871622306),(586,70730056131352597661007892),(592,139104395993275),(594,1585320401457225801),(599,846815672224806747541147992122),(602,255045269985431156882185461785),(607,616566683710492424974672396448),(611,13208377722364716572713),(615,213860850753570),(616,1878054926790713394),(627,76170185867533629189955737),(638,42540448193913860576739585414705561773),(649,106115221594269),(655,1558295504554115098),(657,15533194455639710564446),(659,846782119921117446570435223577),(672,15101239468),(677,138553499271380),(679,1035933479626285158),(688,77380439969805807834153032),(690,11363640238757300838436),(691,1540287703517159503),(694,255045269985431162380079144985),(696,1720444883556819023),(698,41875225656872440087137695958712680510),(700,4543794605999561187112303623086216),(707,1144037465621479638),(709,616562149537548458132774264968),(715,4685968444013859700768),(716,38387342839920344382963744),(720,103672178248993835454210130),(721,141574580437447699102003404632338670469138),(722,72846451614928575923609761),(723,39881545962095649261783236684061122696),(724,7527113854721228750996),(725,55011733026050234384916539),(726,64382827008333724781854867),(728,100063678767145),(739,115457101710117002365558855),(742,8744810636617775857818),(747,100066833408057),(760,1080990367829262441),(778,1499222),(780,7748821409414953153042148969898012),(801,139104127639708),(807,77380587588830130597200053),(809,109959283810407),(818,1540284404982276166),(820,33854018603831621241389086),(827,132507192058014),(830,1062978720179380399),(833,72846340749793457857699976),(834,93696436884977388666372121),(839,6287861445035046257876058168025141),(840,106394327527066400839090249),(841,111225344864159132801376304),(842,463922444504686642),(844,1157557611157856458),(845,1040442578087477443),(846,1585320401457225797),(847,767561212363858469187100270645),(848,65289410719595254227607702),(851,4686036011202611175489),(852,616566985646785908254812061849),(863,237501088940082),(893,16644964582),(895,5152326320066700267504994978873404),(898,1139547607875961019),(901,1720444882952659003),(905,76775645036653102706901160),(916,1062978718233215141),(923,139104395993269),(933,11437274093764252966934),(934,213859441066002),(935,216058464321554),(936,216059135492124),(937,218257487577106),(938,220456510832658),(939,220457182003228),(940,224855362748446),(941,27985420396),(942,4706088545755149215797724698714265),(943,959370087072440473),(944,22885146684),(945,3547457),(946,29319919505398866802827289),(947,213310356422684),(948,2878034374362090684444),(949,217708402933788),(951,4132561623149539852316),(952,233103042428978),(953,11437553315291949621270),(955,217708537167902),(956,227055728476210),(957,231453774987314),(958,72844901930781155104465056),(960,38388006895682099480059957),(963,138554573168812),(964,1121513417821560985),(965,22971730593165382785392658),(966,3219739),(969,1499238),(970,1035945575865442501),(971,235302065684530),(973,3252519),(975,72846340934460285912662152),(976,72846340826355751168843929),(977,1531273906789720089),(978,314464276250909056229360156710),(979,3416373),(980,3449141),(981,9372022455321329320094),(982,3547445),(985,3449143),(986,2941239),(988,3547447),(990,3416379),(992,810731500172943415),(993,9372081028500267327591),(994,1153060608667066549),(996,633898146676441619514552549552),(997,1148557009375559868),(998,3383643),(999,2679109),(1000,139101912670389),(1001,3252549),(1003,210472778962622732014591377426),(1004,3252551),(1007,3481929),(1008,32039412254177979615510556),(1009,10441334570166161858626),(1011,2761035),(1014,29319919505400516070252573),(1015,3449173),(1020,1896067126008627222),(1022,3514711),(1024,3416411),(1025,229254751731762),(1027,3514715),(1028,9335137974922652352688),(1032,3514721),(1036,127243501266566929411661865),(1037,3481959),(1039,3137899),(1042,16710942774),(1044,130857655943341),(1045,75264524574546076341141640),(1047,120410818977957),(1048,3481969),(1049,11437373172956055117849),(1050,1058466322244468931),(1051,767580859659038056000489144342),(1053,14130669882906021371977),(1054,8052884166607562796324749555679273),(1055,9298240007917838893258),(1056,9445854480807251943593),(1058,1121502422638174372),(1061,2892119),(1062,131957099831405),(1067,14130714927699797540944),(1102,11437846119095173709927),(1107,594281344819634416248291901576),(1116,22972247214609230224318482),(1135,1941693),(1136,846820508001989285840883007546),(1166,7896161310237211942935),(1215,1878129702909657138),(1217,115461049885357061880930398),(1224,112161730027669),(1225,136355549855849),(1226,9150449851756031451240),(1230,819747501359702120),(1231,8121098343),(1232,972894630655205529),(1233,65288746528717261354745992),(1236,215509513912350),(1240,1720444884026351671),(1241,869299194237984922),(1242,2804202360970796040210),(1244,1531270608053510169),(1246,633898146602654634422681567400),(1247,1144046262788341919),(1249,139101912670395),(1250,16980336812),(1251,3137877),(1252,42207857223901415029527734347379753030),(1255,2810197),(1256,93695551328666912121307177),(1257,9445854494552153727129),(1258,12544632748019657908306),(1259,140201558532283),(1261,1139516820946329748),(1263,112163139592373),(1264,193524851810398),(1265,27985944701),(1266,3468379745757912539161),(1267,1153060608667033781),(1268,38387453524891683191767078),(1269,3137879),(1270,1544804498559189054),(1271,3383679),(1272,3416405),(1273,71335294308875746953150634),(1274,3514709),(1275,139101912703165),(1276,1148550412171329694),(1277,75264524646595421894131848),(1278,77380144655277889508679840),(1279,1720444883154198590),(1280,34156102471260893316792361),(1281,1148524020402397338),(1282,103366643802266),(1283,3416445),(1285,1139515171880214682),(1286,227057674731582),(1287,1860056470931521615),(1288,1144019870682701883),(1289,131957302050973),(1290,13208440772759499882534),(1291,139104396091548),(1292,108202919607636519910301769),(1294,113262516822174),(1295,3137889),(1296,8191327264457946112150),(1297,1720444883154165822),(1298,3121493),(1299,77380587593332631518388400),(1301,869297544769216676),(1302,851281496790900884),(1303,3383639),(1304,423386199433461780),(1305,3449175),(1306,572013783364026447),(1307,38387195238940658578825278),(1308,1720444882952658999),(1309,14093884482798926438455),(1311,25703719020),(1312,1121502422638174356),(1313,14093884482798926389303),(1315,8120705079),(1316,9187564045975026213039),(1317,72241877839983394625495176),(1318,76473450290568017609162921),(1319,1153060609002537121),(1320,77380144799411770624311449),(1321,68010047216050380687458440),(1323,9187564039926101622980),(1325,14228693186),(1326,130307833209004),(1328,1153060609002741948),(1329,139104395894977),(1330,208915598417973),(1332,12618036868861838114889),(1333,1531271707766464537),(1336,12617964804669589348377),(1338,38387453349225458194333734),(1340,1144042955796766823),(1341,77378373745326066475860128),(1342,13208440772759567261734),(1343,345765769376034298925217352747141928304744),(1344,1720444884026662999),(1347,4706088536082561923127191480320136),(1348,186922815889428),(1350,131405465313438),(1351,1585320401255981136),(1352,186922815889476),(1353,1157562006049824932),(1354,38386752472045791952150553),(1355,12617996332616565317657),(1356,1585320401457127449),(1357,5050914263283729718701439055085704),(1358,8120705049),(1359,3615985224646304251954),(1360,2810167),(1361,210562181644356),(1362,3449191),(1363,9371999958215322099796),(1365,38386863053415099488682022),(1366,1585329197751713865),(1367,108202919607636519910039593),(1368,959370086870974611),(1369,11363487116369903132708),(1370,64684246675878904845205651),(1373,572025879535648862),(1374,25703718972),(1375,1720444884228038750),(1377,208915598811243),(1378,210562987048992),(1379,12986980759185021018183),(1380,12655038424156780027926),(1381,314465182945350333342708809753),(1384,12080046131),(1385,187473242865696),(1386,34155954870293305093693513),(1387,272378244514564324466885279817),(1390,554662426678488025538321612936),(1392,188574767890526),(1394,534854781291855223646099546248),(1395,1616843949111656518),(1397,1139547610761666747),(1398,140201558548671),(1399,102266796671027),(1400,77380661380308926557708457),(1401,12986944728737325310021),(1402,11437445232199628939305),(1407,16980385964),(1408,16980287660),(1409,1720444882482815007),(1410,1585320401457094685),(1411,1891580569482674205),(1413,14094177265709348806750),(1414,14094177263506634424379),(1415,1071985916682657962),(1416,77380144857964064949215408),(1417,72846562326919315621159088),(1418,981901272838471763),(1419,1058459725174702275),(1420,123156108107928),(1421,71637414930178279128506504),(1424,1720444883825385566),(1425,13208364209916567019555),(1427,855786745685713044),(1428,9445854468161928601775),(1429,1153060604975882388),(1430,9187383865151929393302),(1432,60755311598650549368701076),(1434,116560313409685),(1435,1153058407294771353),(1436,66527433236505),(1437,2761029),(1438,12617996332614753345561),(1439,1062978717293699247),(1440,8523206504556082290853),(1442,77380439852725414145786025),(1443,9445800424966601539768),(1444,77378373745326615895974037),(1445,28412966809694825110355993),(1448,9445854489604955480217),(1450,873801142920011931),(1451,1540300897656692806),(1452,7158192487895150117023),(1454,208915598319645),(1457,132507057873052),(1458,132507192090782),(1459,963886874597425235),(1460,122608164495519),(1462,1013423178809458849),(1465,72846340934452039373889689),(1466,9445818463007429746864),(1467,9445818460807802511536),(1468,77378373745326615895974041),(1470,1153060609002922172),(1471,918833841128644764),(1472,77380587593311189900656816),(1473,65289853509024612403929224),(1475,4706088536082561923127191480361096),(1476,4706088540918339015584700628803736),(1477,115460680878417993920405614),(1481,232759024547773391920865624089),(1482,1720444882952609847),(1485,9445602263834016809135),(1486,12986944728737795022873),(1490,1085498367852232860),(1491,8892402629444485013660),(1492,819747501359702073),(1493,12617996332615760011289),(1494,959372835851509917),(1496,1085497268340482223),(1497,1071985916682657955),(1498,96718677547955176495046704),(1499,8560293671679284551816),(1500,11437260581316170539046),(1501,1144037465285902431),(1502,819754099503210553),(1504,767561210961707746907247755289),(1505,1540282755714834454),(1506,1878054926186668085),(1507,1270046982970499095),(1508,96718751479049958145302553),(1509,123159933796447),(1510,92367097372725),(1511,141304224751680),(1512,13758939331),(1513,210563054059570),(1515,2039862),(1517,155585324793874),(1518,2804229396314603143186),(1519,115758226319837242564452402),(1520,1139547610694721729),(1521,27505866598602031528951835),(1523,38386272807148185243189276),(1524,2039910),(1526,4685954936513512489010),(1527,2892123),(1528,869295345141883030),(1529,12987016787981838770249),(1532,153386301538322),(1533,235851754487888),(1535,108203546810446375008264233),(1536,1720506457818644542),(1537,1531271707766530077),(1539,109962438058089),(1541,119855291048031),(1542,11363739317399145783337),(1543,8855473106448706035808),(1544,14093884491596361588791),(1545,1153060608599883932),(1546,102266125508775),(1548,7969822188495894118536),(1549,11806208975238511067165),(1550,186923084324884),(1551,869299194237984938),(1552,8855473088856519991360),(1553,1540282755446382614),(1556,2039894),(1557,63477776521376308217034402667031658520),(1558,136897721278559),(1559,9371810782839703584831),(1560,968384434159239314),(1561,15975132599651529965590),(1562,1144031967324389459),(1564,8634085102639039438944),(1565,12618144956902162472982),(1566,8855473082259450224692),(1567,945890769034245210117151350866),(1568,130857655181387),(1570,9187564034978299257016),(1572,7748821407603778041931642973151314),(1573,155585995964444),(1575,1540284404982276118),(1576,1720444882751512638),(1577,77380144848956864553558189),(1578,873798943896707223),(1579,77380144857966264442429647),(1580,1540300897656692758),(1581,1540282755446382662),(1582,1720444883825385534),(1583,12618036870511374032969),(1584,1121528811856863385),(1585,108202661326181395658629161),(1586,9187564039926101582008),(1587,7121298996997744017558),(1588,72846304040963891955007624),(1589,1585336894333050960),(1591,9187325324954648723604),(1592,981888085410529426),(1593,123156108132504),(1596,64382716206256697879199880),(1597,1720444884026613847),(1598,12987079847173117632589),(1599,11437274093764252966950),(1600,8043739782374401204373),(1602,1040442028197167250),(1603,77380144848956864553558185),(1604,1139539911898521773),(1605,115461271246303540729077822),(1607,136901614280841),(1608,112162938249370),(1610,1062978718233223331),(1612,1139515171880214698),(1613,77380144857966264442167465),(1614,869298094457921684),(1615,574473699433001613256558190728),(1616,4685914397519326462002),(1617,15348114455525578956825),(1619,1531270608053510173),(1620,14056711752231344865312),(1621,1616862092597141591),(1624,105561639608375),(1628,12655038445049581412407),(1629,14093884482799194873911),(1631,572025879535271996),(1632,11437233557519181594646),(1633,75263602201309745218134152),(1635,1071986469458370723),(1637,9187564043775398912153),(1638,11437553318590417379366),(1639,815244452293714068),(1640,959366237774971033),(1641,38386973864500974376697878),(1642,14093884491596361900119),(1643,11437553315291949621286),(1646,2039934),(1647,13208377722364716834889),(1648,1558297154224300106),(1653,229253879316500),(1655,29319919496391667548069913),(1656,9187383865151459606561),(1659,1135030265628467356),(1663,563009333626552370),(1665,1062978718233108643),(1668,572025878461554747),(1670,38387453497865138430525490),(1671,70126220762172394527023240),(1673,864788446912536744),(1675,4686036004055584088119),(1676,11437553315291882373142),(1679,77380144655277889710039200),(1680,77380144848943669944123561),(1682,72845197051658138817970329),(1684,846821717296752795736613928982),(1687,860289794953273506),(1688,633898146602654643219580125360),(1690,14093884489946221781047),(1691,112712022794402),(1694,1139541563380416668),(1695,1445724207110955067),(1696,77380587629365828529954997),(1697,1135012671898730661),(1698,66527433334839),(1699,945862965659049147835735859294),(1701,846827760376045096232773410898),(1702,1715941283325239351),(1704,14698586284),(1706,8670956115124821655739),(1707,32946032777861764011687964),(1708,126455112474729),(1709,65893836438640557743071303),(1710,139102516650171),(1711,65893504672012992762839186),(1712,846777897163497635),(1714,139102516650165),(1715,1153060608667197621),(1716,864791194214801465),(1718,230905830973493),(1719,846777897163399321),(1722,3615985224646505578546),(1723,1080961229026295973),(1725,9445818464106941120593),(1726,633898146676441610717519790248),(1727,9445818463005819003055),(1728,869298094726373530),(1729,113262516986039),(1730,58337459986447837324140680),(1733,12544632748019657908275),(1734,8560212598639050645640),(1735,72846303896839356083912840),(1736,1135019818724311220),(1743,230914488254526),(1745,123153825914967),(1746,7261682063566814223793992525217878),(1747,2031720),(1748,2031849),(1749,123159664648287),(1750,15705358435),(1756,9372081019710214209631),(1758,1121499673456353443),(1759,126452360929387),(1760,128658296529007),(1761,9408924974858399916207),(1762,959372836119945369),(1767,1053968770869780564),(1772,1144037463138140328),(1778,138554573144173),(1780,98964435640381),(1782,1711473423597674604),(1785,441399498229973042),(1786,1585399016740077641),(1788,986394983572717723),(1790,846776247090618516),(1791,959373385405841557),(1792,100067638714425),(1794,1400689310483333182),(1795,14093884488297558556734),(1801,100065759666233),(1810,116558635663509),(1811,572025879535648830),(1813,208920095703165),(1814,1062978718233223341),(1815,117656267792479),(1816,873787398487720084),(1817,208919289897025),(1818,918840439003750548),(1820,9297996782744386895935),(1822,115461271246282647860666462),(1823,529896976431738580013463830676),(1824,7084387493899240202298),(1825,626469599635503999223128817820),(1827,846777897163530409),(1828,105561237291063),(1833,115460902113240587350884446),(1837,12617996332616766644249),(1840,633893007081312119729128022171),(1841,846820508001989285834708910162),(1842,29622150960302524432080951),(1843,846820507485345285507434299446),(1847,3407821181341525858087600866607128),(1848,846821716927538632809194864695),(1851,1711473424000778365),(1855,1121524412468011156),(1861,628946084214071732561113546947),(1862,105565331120191),(1863,959372836052836505),(1865,846820508001935232743575797814),(1866,8486367065098930667583),(1868,77380661380311125581226160),(1870,105565196853305),(1871,14094393464882962882654),(1873,108205576227017358930927714),(1874,594281949503896141944637423710),(1878,855787295844212909),(1879,855787295844212911),(1880,12618036868861838139465),(1883,69521130789177803976458290),(1884,70730757666127634998034559),(1887,1121502422705283236),(1893,14228717765),(1894,1067459227311104173),(1897,210569363144829),(1899,8634112156673470488634),(1900,756688308402659385),(1901,1908857),(1902,8892344075503443386521),(1903,11476992165),(1906,959373384130699413),(1909,8670956115125022998715),(1910,927847638929727662),(1911,113262651236539),(1912,71333560148283137287602345),(1913,8892389092256921264297),(1919,72846082535912671397879967),(1921,77379554359467530467483801),(1922,842274297536159913),(1923,72846082585455016682102953),(1928,186926976655445),(1929,1071985916615434396),(1930,1860040527677186101),(1936,100067638714472),(1943,864774695164502069),(1946,873797844385079445),(1947,815246101829664925),(1949,846776247090651289),(1957,11437846116895210397755),(1958,12618608891993600540745),(1959,12618608891993601409118),(1965,170982447259701),(1967,7969853728537095381128),(1969,1071985918628978861),(1970,98964167204921),(1971,102766516906484831129059382),(1973,9150395774467387613225),(1974,8892344068356080902325),(1976,139653682085999),(1980,106663836426386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea172c4750a99 0xcce0b58229014e 0x20400680a3004a 0x2f402e80690526) (w 0x28e00882cf0082 0x11439287350da9 0x88c1fb83f9066e 0x4d41fa803117e2)) (q (w 0x1a41498081001a 0x4416780bd00ba 0x2722022c0410d42 0x2eec0478c131326) (w 0x1141b78a1d0746 0xfe41f4833714a6 0xfd4018822307ee 0x20400686a1026a))) (q (q (w 0x2f402e80690526 0x1160208011059e 0x27146d4816b0609 0x82c526408f80c2) (w 0x2fc404780451a4a 0xfe41fa80310446 0x1a8409a8a530146 0xa4c040800d066e)) (q (w 0x10405e805d00d2 0x1632022c011059e 0x2dfa047c5890042 0x1b146d483051b1a) (w 0x2c0188bf10d9e 0x3cd405e40a3811e 0x82e00882cf0082 0xcd60b38d850061)))) (q (q (q (w 0x294c14980a30415 0x1043508135066a 0xcd46188011059e 0x2f402e8a53011e) (w 0x1a8409a8011059e 0x29c5db408f8082 0x2b4a047c011011e 0x25544a280a10ab2)) (q (w 0x256c051c6d91266 0x264c05140a78bbe 0xfd400640a392b6 0x6dc15d843302ae) (w 0xb3c008822f0962 0x12452980a70146 0xb3c05e805d00d2 0x10435081290022))) (q (q (w 0xeb46de8a868417 0x18143638b37074a 0x4d416780110416 0x82e01780410d42) (w 0x940b582290575 0x17f41fe8433095a 0x921a2c2930022 0x340b583f51b1a)) (q (w 0xa4c0db82bb02ae 0x1a40308da900ba 0x4452982cf017a 0x10d21a4c3450082) (w 0x8a401284ad08e2 0x82c0308da90692 0x2f4034829314a6 0xd1400882cf0082))))) (q (q (q (q (w 0x82e04780411442 0x327a1a2cc3109ed 0xd260308da919ee 0x12542cc8e6511e9) (w 0x234449584c312d2 0x1b045dd893d12b6 0x12dc31480a31b5a 0x81401282f508de)) (q (w 0x5ac12e8a1d151a 0x327c18281b7093e 0x88c1f481290092 0xd24232803117e2) (w 0xd1400683f90796 0x23c1058135066a 0x294c1498069008a 0x4416780bd00ba))) (q (q (w 0x29a102c0410d42 0xfe41a482050c0a 0x1241498a53001a 0xd14022812900d2) (w 0x1a8409a820b066a 0xb3c05e805d011e 0x28a022c0410022 0x92051c6030c0a)) (q (w 0x10c4453846b0d06 0x28e05180a7993e 0xb3c2fe818d0061 0x10435081350022) (w 0x36a405342058416 0x11410280a300c2 0x23c1058335068a 0x1a402e8129026a)))) (q (q (q (w 0x294c14986a10092 0x1041678011017a 0x23e1ec800c808b 0x28e00884b7085e) (w 0x446d48d8d0019 0x11405681b90a22 0x29e00882cf066a 0x4434180a30049)) (q (w 0x97415d40a3859e 0xb3c05b82230462 0x36a401880410022 0x29e0228511014e) (w 0x12dc3588473085d 0x36a40db8a8d0df6 0x17401881b90446 0x14441678011014e))) (q (q (w 0xd1c0db40a7808a 0x1bea0dcc2cf0022 0xdb41cc4205845e 0xaec0dc825d0417) (w 0x1142888da9040a 0xb3c09a80b70056 0x2cc2149c0410022 0x10416780650276)) (q (w 0x14446d4804a85eb 0x1d1453d4305808a 0x55c366825d0146 0x8140db81b90576) (w 0x144416780111b52 0xa4c053802f0a1a 0xc14056805d05ea 0x82c0ca40a7808a)))))) (q (q (q (q (q (w 0x33ac3fb41578342 0x24f449584c301be 0x1cb457881b8840b 0x1bec11782050d9a) (w 0x29c1f4841b0832 0x13fc283850d0a22 0x12402540a7808a 0xfd413540a7814e)) (q (w 0x29a102c3d90062 0x29e02285111b52 0x3de411881570409 0xcdc022805d015a) (w 0xb3c00881b7014e 0xaec0b5802502ce 0x29c16789db05ea 0x82e16789da82af))) (q (q (w 0x8c639283710765 0x8c436a836d0509 0x3410280b10342 0x82c02e80ad0102) (w 0x55c1148223004a 0x144402082cf0022 0xbd402284ff0a0e 0x14446d480a7066e)) (q (w 0xd434d4081808a 0x2042fe85070a1a 0x343c00680450022 0x20416780110bfa) (w 0x17f4687808f190a 0x9404082cf0022 0x12a01ac2f50666 0x2042fe803500ba)))) (q (q (q (w 0x19d423986b0806b 0x3de2022c4b70506 0x2dc02e80a307f2 0xaec0228031026a) (w 0x9401a822f1b1e 0x17f40c68d0f0666 0x4402082f50102 0x2d0415d4035859e)) (q (w 0xd411782cf1b1e 0x141c2aa40418022 0xee47af87390e86 0x7bc0f081ed0346) (w 0x4d469b8041003e 0x363c15d81890062 0xb3c0c68035045e 0xc1f940418022))) (q (q (w 0x130c61184e900fa 0x1e22022c7590fb6 0x237c6b3404b8e06 0x16f440140818ebe) (w 0x18ea047c23d0c76 0xcbc57f40a38b76 0x191457f40b18e0e 0x63603b8c4e82af)) (q (w 0x1d2a0d1ce470049 0x22cc47f88cf06aa 0x23145e488c2840b 0x1c3a105c8a510d2) (w 0x233a111cb0d1c82 0xf9c42e420b8416 0x355a118ca3906aa 0x1be437e845b01d6))))) (q (q (q (q (w 0x24ec54c88fa847b 0x21c58a425d90e6 0x30bc5088e4084d7 0x9ac04389248507) (w 0xd3417b8282810f 0xbdc08e87aa84d7 0x84043428585fa 0x15a462d4293986a)) (q (w 0x28cc42e8c508577 0x2cf434242f5952e 0x21743d98772860b 0x1ecc5198304865f) (w 0x36e451c830590ba 0xc1451d4333931e 0x242c19988da860b 0x21dc20688e68667))) (q (q (w 0x220a19ac8ff119e 0x3b4c58543338666 0xd1e010894c868b 0x11c42a8434992e6) (w 0xd766558a18869f 0x1c32091c123017d 0x234c46e865b0ab6 0xdee5fd886086f3)) (q (w 0x156446e80211199 0x120c220437d8abe 0xc01b851f037e 0xf0c047874c86ff) (w 0x23e4f884d708c2 0xdc40186130a3d 0x18ec04780590072 0x135c230880107a2)))) (q (q (q (w 0xf5a1c1c9f1098a 0x28c40140038006 0xc02c824f011e 0x1e0c3ea88270706) (w 0x11843b38757003a 0x1be426b81dd01e2 0x281c4f884c50dfa 0x761618f048007)) (q (w 0x1663a0850b1081 0x50a047c4990865 0xb45db85b301fe 0x217438a40a3993e) (w 0x162c01684be81e3 0x1b1c08481410d52 0x34fc5da41438d8a 0xe0e0828552849f))) (q (q (w 0x3492199c333128d 0xac64f86ab170e 0x2cdc16a8579005a 0x200a1cfc5090022) (w 0x2df21d1c4cd0b76 0x72c69e43a58e72 0x310428d43a7803e 0x17fc3cf43a98df2)) (q (w 0x2a8466043ad8a16 0x8e403b85270797 0x27ea1e8c17d0516 0x15644f243d98c02) (w 0x13145518cba87cf 0xc162af830487f3 0x27a09bc239026d 0xe7a04fc56d0d72))))))) (q (q (q (q (q (q (w 0x30ea1fdc5ff0d86 0x2b821fec0771972 0x174a1ffcc590ad2 0x1aec40c441995ce) (w 0x180c589441b90ba 0x180c219442d845e 0x55c058442f8976 0xa640be8cd682af)) (q (w 0x10fe34e84d68867 0x166a229c55b0e15 0x27bc61f4461825e 0x1196406880b1002) (w 0x11a64f787cd187d 0x330a235cd5f1931 0x1364068446f8022 0x344288846e81a3))) (q (q (w 0x94238846d0b26 0x30c17e8edf03c2 0x97c39887330a3a 0xb3413080650092) (w 0x200442e87ef065a 0x346430881110b6 0x3444938a891271 0x11be390897281a3)) (q (w 0xbe2235c32d08d5 0x120e0708a050712 0x21c5dd804901a1 0x8dc39087330d8a) (w 0xcb416682610ebe 0x1ccc4ad885d0fde 0x111431286550e1a 0x120c01581d50c86)))) (q (q (q (w 0x1b1c23786c51776 0x9439987350e42 0x11ac0ac800d03c2 0x97c3af823700ca) (w 0xcb4166826100ba 0x34423a870681a3 0x17423581e1004a 0x97c130823700ca)) (q (w 0x17619682cd0ebe 0x374081815918dd 0x31c40f28b01004a 0x346196870708ea) (w 0x79600f810318dd 0x942e680431655 0x11d400381e51826 0x8da235c32d0e0e))) (q (q (w 0x11ac068846f8a6a 0x7940368c6e81a3 0x1b606e815903c2 0x1b458081e11525) (w 0x174196846f18e2 0xff44ae406d81a2 0x25f449f892d11a6 0xff443c40dd90f6)) (q (w 0x233412d8c5088d7 0x196c1ff425b88d6 0x249c49888c9123a 0x1d94442425b84b6) (w 0x21c4ad825b11ba 0xfca06ec0dd1776 0x1e3c43f87d917e6 0x11ec06583c1025e))))) (q (q (q (q (w 0x87428e851b0b2a 0x13a412dc3bb151e 0x218451988011022 0x11ae628885d10b6) (w 0x235423dc4cb0ec9 0x21e2241c87d12a2 0x132c28e40ed81da 0x20043b180ed112a)) (q (w 0x3b666a885b10c6 0x254c43f847b11ad 0x18a44ad848301da 0x35c1c4802f08a2) (w 0x7842d482850186 0xb2c15a802303de 0x18c558826118de 0x2332076c009000e))) (q (q (w 0x11ac43a892707fa 0xbd44674285810e 0x21c142894b10ee 0xcc16e80ed0d8e) (w 0x2c9c63740339776 0x1c1968a0b0086 0x1d9446e40ed80da 0xa160318261056a)) (q (w 0x203c15a87ef13a9 0x24dc3b2859511ba 0x2214265812f050a 0xd34019896712b2) (w 0x1741968bcf01da 0x2eec03687310e6a 0x344399872108de 0x974506880a8067)))) (q (q (q (w 0x24f212ec9491776 0x7c2a640338066 0x1ccc1968c6f0046 0x11bc036800701a2) (w 0xce3628032850b 0x1b1c36280dd04b9 0x1ccc02e82850092 0x11bc39887210e6a)) (q (w 0x3445e780330b7e 0xe2202ec0ed069a 0x35c2d380dd805e 0x8c27185ad07c6) (w 0xad464786ef0de2 0x18c362826118de 0xcc2df80ed00ba 0x1cc403680070012))) (q (q (w 0x34439987350e42 0x38c55a4033865a 0x342d3805d805a 0xf6c59581690dde) (w 0x138c6478b010a92 0xcc13082650a6a 0x215c111406d8f12 0x18bc2248a7912e6)) (q (w 0x1bbc24f87071826 0x323c2188b830bbe 0x16fc01982c70596 0x1b8c21840d187b6) (w 0x391c0f780130e0e 0xfd458080d104be 0x1b4035878907b6 0x191438940d18b7e)))))) (q (q (q (q (q (w 0x1b9c38340d78b7e 0x5a412f82c701ae 0x18c068800d1b7a 0x18e2df806d1602) (w 0x130464786eb193d 0x1b62df8b010046 0x4c38386e3193d 0x1b412f8e4703de)) (q (w 0x2c0401187890982 0x18e36080630b7e 0x24f448085ab11d1 0x3463d9889c80db) (w 0x150206bc5451825 0x38e5a880691cfe 0x3b616387410de9 0x88e262856915ad))) (q (q (w 0x97638681fb0e21 0xa165ff87b50865 0xbd662889eb18b1 0xcb62868011085d) (w 0xad615a82c700d9 0x21ea1f1c1df0465 0x23ac48188d3081a 0x1c245dd806c885f)) (q (w 0x273c6a5406d810e 0xa4e1498949061e 0x180428486c71711 0x1ac42318624861f) (w 0x68a219c66b0c7e 0x11261618bad13be 0x118e2fc822f0361 0x1b62235ce130db9)))) (q (q (q (w 0x81c77641f183e2 0xd9c17b42079a5e 0x120e60e894c88f7 0x122e4b98c0b12b5) (w 0x239a247c5b709a1 0xbf2248c8cf172a 0x1343eb449583a2 0x307426b810f00a6)) (q (w 0x289460e404d898a 0x2bd447a40538df2 0x25f448688dd1146 0x24b454a894e897f) (w 0x3e401244c18052 0x2aea264c2f91d9a 0x158443d44d18ab6 0x1fbc40887a3155a))) (q (q (w 0x156c388885d10c2 0x253c45b897d12ee 0x3ac445744f392ba 0x109438a44f59156) (w 0x148c42e897309ef 0x13cc59b86c51776 0x153407f83b9045e 0x2d141a6836905a2)) (q (w 0x1b0c5758475064e 0x8dc2a580330e6a 0x22d227fc8791256 0xda46cf87ef0f46) (w 0x11d41938b45069a 0x152c019873515d6 0x122c49584ff046e 0x11d41938b4506d2))))) (q (q (q (q (w 0x8dc2a5873515d6 0x24e44f2887489ff 0x1a4c48986c5166e 0x196c388885f1062) (w 0x252c466848b12a6 0x13cc27f89591162 0x3fc1dc8213045e 0x15341a6836306d2)) (q (w 0x1cd423a8b450d86 0x24ac168832715d6 0x13ce11b854b0066 0x118227fc2370915) (w 0x1b0427f44618952 0x249404387648953 0x1b1c36288711192 0x29a227fc929166e))) (q (q (w 0x24940438bf31096 0x147e48789271252 0x23f44a58cef10e9 0x1f4c1eb45239162) (w 0x6fc1df80cb0f1e 0x1c1a292c8011006 0x2f7c65d45279426 0x25044c2852d8472)) (q (w 0x7344c54531920a 0x2fb42988950839b 0x33ba0e6c239039a 0x23344528869098a) (w 0x21c45658cdc8a63 0x32ea2a4c9250472 0x398c49b8a3310ba 0x152459b86c30d82)))) (q (q (q (w 0x23e449489271192 0x1b1404386c7115a 0x152c01984f30952 0x312c5e34549846e) (w 0x8e4144823103b6 0x13d445b456186aa 0x164c2ca84570ac2 0x1d8c0df851b0776)) (q (w 0x1ea451988011022 0x217442d886110c6 0x23444b9894d1976 0x2cdc36186c11202) (w 0x1b1404386c705ba 0x152c01984f30952 0x21b21ddc549046e 0x23ec45488c513ca))) (q (q (w 0x13d64f2887888af 0x219c1fe86c11181 0x8dc2a5803309ea 0x13d6677887287fb) (w 0x115c04383fd115e 0x14c411b854b0066 0x1b1436383bb08ae 0x152c01984f30952)) (q (w 0xeee4ad8549046e 0x146c06583c517b5 0x12a623c87e287fb 0x87610e85930196) (w 0x32c29283eb0fc5 0x1ecc519835309d2 0xefc22c821d101e 0x8e440181bf0a36)))))))) (q (q (q (q (q (q (q (w 0x329c1e18a911002 0x21c4ad8bbb13e2 0x8dc1dd854b0e42 0xd4e279890105ba) (w 0x1fc1e2815117f1 0x146c555803d021a 0xa241188803037e 0x20041a988fb1292)) (q (w 0x1c840438bbb09e6 0x8e411b854b0776 0x23ec65d8948807b 0x262c5568922821b) (w 0xbc448343539976 0x1cc0948b2d06a6 0x216c08684eb0b2a 0x2eec01e87f7101a))) (q (q (w 0x1c84043895b012a 0x13cc1dd854b0e62 0xf611b894d046e 0x6fc28d8c7d0439) (w 0x204454883c30032 0x21843f78a331002 0x4363f6885d10b6 0x237408686c306f1)) (q (w 0x235c46288cd1196 0x13cc16e895b007a 0x1c840438bbb0e62 0xf611b854b0776) (w 0x1b0c302801102e5 0x10dc4878c951912 0x2004408851b155a 0x24bc65d885b10c2)))) (q (q (q (w 0x249c49888c9126e 0xcc01e88f91252 0x2eec380873109e6 0x21c2a583bb0e42) (w 0x31ea01ec2d5046e 0x2b5448141738cb6 0x1b1c01e421d91ee 0x23fc10e8906807b)) (q (w 0x287c348421d91f6 0x24ec4a489111d3e 0x8d2178c60b1776 0x5d403980bf0292) (w 0x8c430280110a22 0xa2411c851f0f4a 0x23244928937125a 0x2eec47c89271262))) (q (q (w 0x105c64f414985aa 0x2b9407982f88463 0x8c4016802f0712 0xb5430280110a22) (w 0xbdc08e838881e7 0x14b4491411d85fa 0x25f211ac913118e 0xd4e4a788d30a5a)) (q (w 0xd4c0e68ad511ad 0x2eec10e82f1046a 0x256c079860b010e 0x1c8439884f30292) (w 0x8dc2a583bb0e06 0xf636186c7007a 0x16540398cf11155 0x28cc40884eb155a))))) (q (q (q (q (w 0x30f2079c85d10c2 0x32ec63d88a50da2 0x22a445788c101e6 0xf445d88b31162) (w 0x2eec39884f30066 0x21c2a583bb0e42 0x11942ca403d846e 0x22c445480f3825e)) (q (w 0x52604388671166 0x21fc368865b10f5 0x30820e6ccef0a62 0x7360e688c50da2) (w 0x734134835508ad 0x2fb20e6cc7b18a2 0x96c579810d1172 0x21fc43680190d3a))) (q (q (w 0x29ac1e18a9109d2 0x1fbc51988011022 0x73442e885b10c2 0x13d447d410d85ba) (w 0x2eec291895b021a 0x249c0798870821b 0x52408688f91252 0x2eec043803d070e)) (q (w 0x1c8439884f30066 0x8dc2a583bb0e06 0x11c4271403d8d8a 0x37601680dc81e7) (w 0x1e5a086c2931181 0x15f40184097812e 0x73616385128293 0xecc1dc82010465)))) (q (q (q (w 0x8761668d6e8403 0x9820a4c57b0291 0x98211ac0650566 0xcdc50b86a31692) (w 0xa4e0328c1884b7 0x2a5a16ec55915a9 0xbc603b82971592 0x6921a9c37b0e15)) (q (w 0x304a0d2c0d711be 0x1cd40e6c337039a 0xdee19f852686f3 0x347a172c2e50e0d) (w 0x8ca1c3caff0672 0xeee1d78ead1d5e 0xf1623a88df0991 0xfae0a087430771))) (q (q (w 0x7fe10681ff0d5d 0x21f443d85b51be5 0x373c038441790e2 0x115e47189251192) (w 0x186361853500c1 0x23444e88255110d 0x22ba232caef12d2 0x95443388a90d0a)) (q (w 0x1d8c23283fb0416 0x217443187a90f66 0xa1c66e80490e2a 0x2eec28286f509c6) (w 0x1b0c69880610a9a 0x2bbc36082830d8a 0x1cc435786550d8e 0x1a2c00589f280c3)))))) (q (q (q (q (q (w 0x71a0ffc1ff032a 0x3444b441c7809e 0x82e1ea894c81a3 0x119649f8569129d) (w 0x34442e820b0e29 0x12ec66e81ff038e 0x2dd432a80610a5e 0x7a414186b70d5e)) (q (w 0x27dc4e181e303da 0x41418080250fa2 0x1b0c36087310e0e 0xd02030c6c50d8e) (w 0x71e08289bd007a 0x5f41ac8e051771 0x226447488d10516 0x1b0c4b486c7116a))) (q (q (w 0x71c575822f12e6 0x195436286c11776 0x1720e3c7310d5a 0x69c345800d016e) (w 0x80c131872902ce 0x243c27f88f880bb 0x2f4402e80491512 0x29a4274807307d2)) (q (w 0x119c383810509d6 0x14e404385431776 0xb2c01981bd0a8e 0x217449e8a330fde) (w 0x6f414186550e2a 0x1cc429c85431776 0x1b1436189690066 0x98a02ec6c70d82)))) (q (q (q (w 0xb4056868b0e52 0x25cc02e841f0296 0xcc4de82cb0dea 0x1ab410181c7037a) (w 0x150c29c854708da 0x184011846705d2 0x1b043988707020a 0x12ec2a6405d8d86)) (q (w 0x1862388ecb0036 0x31e44688073106d 0x217416b81470f66 0x1a2c38a81b30056) (w 0x18ac1438cdd0842 0xf240ff86f51a62 0x137c29f84e11776 0x2dd432a80610a6a))) (q (q (w 0x2bbc14186b70d5e 0x270c0f181ed03d2 0x1f14238802513ee 0x1b0c36386c500ba) (w 0x1cc438381050d82 0x1c546df8d2880bb 0x3443cb885d0ffa 0x4846488aef0506)) (q (w 0xb5c05c80730126 0x37cc22b40619b5a 0x81c17e8aef082e 0x1b2049c3b518c2) (w 0x24c030803d13a6 0x2c37a81e519ba 0x107425884210012 0x237c1e782e714b6))))) (q (q (q (q (w 0x1b1c08180ff01f2 0x1b045dd86c31b5a 0x186362808714ba 0x39c2036c2cb04c1) (w 0x12bc21383591c0e 0x21744fa87fd1ece 0x1b4577877b0f2e 0x24e01e8b3712e6)) (q (w 0x39c408683591c0d 0x2b67b384af084e 0x31841418711097d 0x27d43fe87b9015a) (w 0x1dec3cb86bf10ba 0x2542056cdad15de 0x2354482895f1976 0x257465d894e816f))) (q (q (w 0x2dc3308903104a 0x2eec36386c30e2a 0x1dea05bc6c10d8a 0x2dc42e80b9842e) (w 0x25cc3618dad0d8e 0x28141a6803106ce 0x1b1c36180ad05f2 0x1b1404386c11776)) (q (w 0x1bb42038430821b 0x874130800b0026 0x12c4049810d03ca 0x40c07c88df0e62) (w 0x1b0c6d686c7142e 0x18f452e86c11776 0x2c044e286c5010e 0x982090c05d0c92)))) (q (q (q (w 0x51e019821d056a 0x198438a881f0181 0x52e260887a8183 0xbf40dd80c1104a) (w 0x25ac1da834d0502 0x1b1c361893d05ae 0x3063608cdd0d8a 0xa0c0d3cbd3016d)) (q (w 0x3746488aef0367 0x1b1c66e80c105a6 0x21c3608bbb1b5a 0x30636186c5116a) (w 0x324457781b314fd 0x40406083b901ba 0x1b0c6d686c70d82 0x2da060c6c5010e))) (q (q (w 0x1dec1da826b10ba 0x25cc577828103ae 0xbc0a380c1007a 0x1cc40308121097a) (w 0x3e446f86470c5e 0x1b1c50b810301fe 0x1b045dd86c31b5a 0x1b14043863d14ba)) (q (w 0x1743248b01138a 0x3a4c1ac88e080c3 0x25cc42e87fd0e2a 0x24c577877b0f2e) (w 0x2eec6d68731007a 0x69c53f4093810e 0x28141da826b15de 0x304345820f0412))))))) (q (q (q (q (q (q (w 0x36b436386c10202 0x30636280870d86 0x2c37683e50855 0xbf406e81d50772) (w 0x2b4017849905f2 0x18bc04980c1021a 0x3fc07c88df0c8e 0x1b1c3618a170206)) (q (w 0x18f452e86c11776 0x2c044e286c5010e 0x1ad432a805d0c92 0x21c0a3873100c2) (w 0x237c36086c51776 0x2c044e2863d14ba 0x17450b81030c92 0x24e1b883b480c3))) (q (q (w 0x12741f48a9f1279 0x754018800b08aa 0x74c50282fd06ce 0x161c5dd80871922) (w 0x2b475b40c19b5a 0x2eec04382170182 0x1b0c36381471b5a 0x40c07c88df0c8e)) (q (w 0x1843528697142e 0x1b145dd8b01010e 0x18f43248a5d138a 0x2dc4b940ad80ba) (w 0x36b4577877b10ba 0xa0c04386c300da 0x2b411786c7007a 0x18f452e88df0d8a)))) (q (q (q (w 0x40c3248b01138a 0x1b04030805d142e 0xb4015868a80bb 0x2534262892a80c3) (w 0x2de3fb818c815b 0x2982060c4cb1299 0xa2086c7311aba 0x48602e85f50a6a)) (q (w 0xc44201883d0ed5 0x206c3dc8057060e 0x28c44f887a70fbe 0xfb43fb87fb0ffe) (w 0x24044b48f4f0516 0x85c44c893d11a2 0x17d430085df116a 0x17fc48b805d0bfe))) (q (q (w 0x256a0a3c92b00ba 0x1edc3fe8c5f0a7e 0x24f44a689691e96 0x1742fa860111d2) (w 0x245c0a3810d0242 0x436362805d0bfe 0xd645dc87b514f9 0x128417588e912d6)) (q (w 0x1ff462f8c28828f 0x25342ff89170f6e 0xa2c0a3895b0242 0x25a4300889902fa) (w 0x51e02e85df0bea 0xd341ac870511d1 0xa2c0be814704e2 0x17d44b486011132))))) (q (q (q (q (w 0x85c4688cdd00ba 0x253a0a3c10d116a 0x225443a88cd096a 0x1af435c84cb1226) (w 0x1b14060893c834f 0xf544b940c18242 0x484086894d0d8a 0x1cdc4ad410d8d8e)) (q (w 0x3d2c3d9885d1976 0x23a44a6890111a2 0x18044b986c712d2 0xcc090805d0bea) (w 0x1c1a086c6c1021a 0x1cc4163833704b6 0x51a0d9c05d021a 0x1b1c36081210916))) (q (q (w 0x3dc475141218366 0x36b44bf881712d2 0x48425082eb15de 0x43436086c70366) (w 0x1742fa86010bbe 0x15a4451405d8182 0x3cbc45440c1912a 0x13140fb410d8f82)) (q (w 0x280446441218f46 0x24c4448892f125a 0x21f4737887a828f 0x6ee7b8870c8367) (w 0x1e020dec9b910f1 0xa740cc41c786b2 0x29d20e9c2390333 0x181444c41d78cb6)))) (q (q (q (w 0xec408b8c7283cb 0xdf446541ed8772 0xa7c46241f7919e 0x4360868869114a) (w 0x3a7a0ffc46f12e1 0x8da101c9730abe 0x27bc10142078a56 0x256c6f286f91092)) (q (w 0x7fc01086c5127a 0x80e361820708de 0x1a46fe882f04c5 0xbc3e442098596) (w 0x1cfc1178505061e 0x87630082d10236 0x96e4ae8c3912cd 0x532131c06915b9))) (q (q (w 0x20345838b0304ba 0x27c43f789ef141e 0x26d20a6c55f0fd6 0x147428d80e9077a) (w 0xa7e7ad8c7e84d7 0xee215ac1951535 0xc845158b291aee 0xb9e1bc864e85af)) (q (w 0x45213dc06904f5 0x50a183c0170d8a 0xb4c0a0858b0246 0x20ec62841238d8a) (w 0x7e403e41438ad2 0x17442b5803f04de 0x3ac42b384ed1432 0xfb426287f7102e)))))) (q (q (q (q (q (w 0x1af426c403f8d76 0x7e651f871080fb 0x13ac534807710dd 0x224a137c4271cce) (w 0x263a188c93f0bca 0x444d1434186d6 0x1e00380e086d7 0x32004c00901c1)) (q (w 0x34c00640438086 0x6e010801a801b 0x2f02069c5e90509 0x1b5c0f840e1847e) (w 0xa160108e8a83e3 0x334a1bec04f07f5 0x139413743d58abe 0xfee3848d4684df))) (q (q (w 0x1bfa173c05d05cd 0x31841cf44078e12 0x42e2af810a873f 0xe4f880031839) (w 0x105e31e864914b9 0x8bc25d86030d6e 0x32c0138440883b 0x131428e851b06fe)) (q (w 0xf5c59d84aa804f 0x2bfc78980d686ff 0x5c220fc66d0a8a 0x5c614e823906aa) (w 0xa7635d85cb04e9 0x48a210c2090051 0x140c08d8c61002e 0x10ae2848cca884f)))) (q (q (q (w 0x2aba0b8c65b02e1 0x10c62f289d10d76 0xd5e2b783570e21 0x326c35887430611) (w 0x24a22ac5f9045e 0x52438f40938272 0x4fc11680248293 0x1d0c4ef83b30762)) (q (w 0x226414b887888af 0x21e4157896f17ae 0xd7449e42af9132 0x11c65eb896e86bb) (w 0x226448082ab0522 0x12be5e58f4e8557 0x11c225fc6c712dd 0x226445a828b054a))) (q (q (w 0x1e5c3fe84ae8517 0x27c401f42a5810e 0xc846c5893d12d2 0xa4152823f11d2) (w 0x143c091403f8d86 0xa44a6803f08e3 0x1b1c46883071256 0x5c48b8dad0202)) (q (w 0x379463086c30d8a 0xaac1578095050e 0x15cc088403f8516 0xa2e6ac86d88223) (w 0x2344368803f12de 0x226401f896f0532 0x25ac31a8768807f 0xabe331896a8557))))) (q (q (q (q (w 0x944125818302a9 0xd84088879b099e 0xbec3b38be7063e 0x1bdc01f81970556) (w 0x556319838f03ba 0x24ac3688e8f08d5 0x2d7460188e9116a 0x183448081550336)) (q (w 0x25ac4b4838f0c22 0x281c36c86fd0ca6 0x203440887ef1466 0x97436e8409101e) (w 0x368c38682af0e22 0x240411786b082ab 0x127c1c886d90bbe 0x19540aa85930b2a))) (q (q (w 0x213431787110e1a 0x1b7401f8da312b6 0x26c07241558dee 0xe5458284ef0eae) (w 0x164c2ca840f03ba 0x204436c86fd094a 0x216c4308a33140e 0x368c4ad815510ba)) (q (w 0x3db435b409b8dba 0x556144890081cb 0x118a0c1c46d0979 0x89c357419b82ce) (w 0x19dc62b86770062 0x96444c42518e86 0x12ec48b86f7007e 0x25bc3a18c9b109a)))) (q (q (q (w 0x966317884d0d86 0x4ce2af81331795 0x26a417d82151835 0x90c3a7807b0ea6) (w 0xfbc20a817704ee 0x28544808e8d07e2 0x2264201817d188a 0x36b44b5884d007e)) (q (w 0x24f437b88d112d2 0x604077837282ef 0xfb41ea8a1500f6 0x46c1be8e8d122e) (w 0x2a94408876302ee 0x217443088630f66 0x18d44ad8dab1502 0x23444b4850912d6))) (q (q (w 0x1b047b889730d8e 0x1b1449e884d0d86 0x109c75c86f481df 0x25cc077873d009e) (w 0x142436186c70d82 0x91449e40ef909a 0x1b143d98aa505f6 0x32fc42e885b0632)) (q (w 0x25ac4808e8d18ba 0x3bc4958dad007e 0x1bdc468817d12de 0x5de6e089691132) (w 0x245c08082231851 0x21346e0817718c2 0xa44a68dad1256 0x33744b4896f01de))))))))) (q (q (q (q (q (q (q (q (w 0x53c2ea417792de 0x2a4428d826b0c1e 0xe44f888011036 0xa9451887f70ff6) (w 0x130c1f6894d095e 0x24ac01489170266 0x1424288895b127a 0x18cc31a850f0a02)) (q (w 0xe64b48dad12d6 0x24044688e8d053d 0xb4c16688b519ba 0x25a4468817702fa) (w 0x216a099c89912de 0x253465d814f8006 0x1c9c495802912e6 0x274c480895b01de))) (q (q (w 0x4cc08d804f05aa 0x1a3401c86c711a2 0xe636b8095109a 0x321c6ac40ef8d86) (w 0x126435641338bbe 0x17fc25d83ad024e 0x1b1449e83d1122e 0x25a439f862f116a)) (q (w 0x226436388d110f2 0x2134281811b0026 0x1af40cf41278072 0x1dc48b84b507da) (w 0x3b449e8c650bbe 0x5f409386c5058e 0x140c468811b1132 0x25a46d6884d0d8e)))) (q (q (q (w 0x132093c03910f2 0x25c3fb824113e2 0xfb45eb807714e2 0xb1c49e8c65122e) (w 0x21344b586350d8a 0xe443c89691b5a 0xa4056894d1256 0x1fac60e404d824e)) (q (w 0x15436382170ef2 0x2534056804d116a 0x21e4093892b0052 0x1363618dad0072) (w 0x21e204bc0ef10f1 0x2dd434540ef8072 0x81c10e41278d5e 0x40c2aa4177846e))) (q (q (w 0x3a620c0c4491c6a 0x1d0c07242158e5a 0x240404d822f1dfe 0x18bc36e8a471c02) (w 0x17cc44c88d1109a 0x88e319896a81cb 0x17e401f85df0db5 0x24f211bc6f7109a)) (q (w 0xa3c46842458d9e 0xa6c01a887884d7 0x1b7445a8917007e 0x25cc468826b0136) (w 0x94438482450dee 0x1b44317884d046e 0x60a04dc6c912e6 0x8bc43c86b10082))))) (q (q (q (q (w 0x2134317803f0536 0x8dc37b86d111a2 0xbe2128c09b005a 0x1b72147c36701b6) (w 0x1ab2128c59104a2 0x9444ad874304b2 0x94611b884d0c5e 0x1b4436c80e50489)) (q (w 0x19cc4b9809b046e 0x21e2072c84d04a2 0xfc14d89170082 0x1b4446886dd01ca) (w 0x213404d802d046e 0x1b44066409b8dee 0x26e04d80e59202 0x26e04d86c312dd))) (q (q (w 0x70211bc4b30429 0x63c37042458136 0x96604d896884a3 0xddc14dc4bb1a41) (w 0x1d0c12c862f045e 0xfc1e9429f909a 0xa7e04d86f7053e 0xa6e3a1822f0535)) (q (w 0x2bb440689e30761 0x8bc24f84b10b26 0x1b746ac8133050e 0x1b2c49e85590db2) (w 0x18bc010872d129a 0xa7c4ad809b109a 0x11ac0538e008267 0x25ac55e8b20854b)))) (q (q (q (w 0x96409989731b46 0x11dc07342af853e 0x4a43f483af0956 0x2c1463585950ea2) (w 0x204415282af0602 0x2c8436e8861050e 0x3564117896b0c6a 0x26c111884d0d1a)) (q (w 0x368c4ad840904b2 0xa7c37b813312e6 0x2f2099c6150db2 0xa9436e429f9dca) (w 0x1b646ac86f70266 0xb6c099c2450136 0x136026895a848b 0x25bc1228c2d12e5))) (q (q (w 0x4cc4b7804d0266 0x2c844e381bc809b 0x13412c896b0072 0x26c014894d098a) (w 0x22d4495813312de 0xe6099896f19ba 0x24f446882471945 0x318436286c710f2)) (q (w 0x1314026884d1b5a 0x24ac04d8029129a 0x4cc4b78039058e 0x36b42d08f4c837b) (w 0xa44a684c5009a 0x25bc01c82c70136 0x6f448b892b0266 0xe6099896f0d8a)))))) (q (q (q (q (q (w 0x23420dec133097d 0xfb402681bd1756 0x4cc4b786c5127a 0x6444d041bd84b2) (w 0x21e44a6842b0a12 0x18bc53481bd0996 0x1b1449e804d04b2 0x2134099896f0072)) (q (w 0x10ac30083068323 0x5f45eb41bd8d8e 0x177c30085d11132 0x24f41f6809b1b5a) (w 0x4cc4b782590d8a 0x2c1c1554245909a 0x2c0c2b8825d12b6 0x1bd446889730a06))) (q (q (w 0x217412286c70d82 0x6443fd8a331036 0xb1c026873f0446 0x25bc01c86c5127a) (w 0x64612c884d0266 0x64448b85051889 0x4cc4b7884d058e 0x21740dd41918072)) (q (w 0x1dc0be8cc10f66 0x24f44688899007e 0x1b1c43c89730236 0x318436085050d8a) (w 0x13442682590136 0x1bdc099896f0072 0x3ba01fc191116a 0x22d412c809b07a2)))) (q (q (q (w 0x226401f89170322 0x213436388d10236 0x25bc614813312de 0x5d41ec41bb8266) (w 0x21341e88b4b1132 0x21e40c888b5009a 0x24f41f68509002a 0x25bc01c81bb09f2)) (q (w 0x96401f89170266 0xe6099896f17ae 0xfe2af85590691 0x28cc42e8a3919b9) (w 0xe4480803f0cca 0x1b1c468825907da 0xe47468c50807f 0x28cc42e804d99ba))) (q (q (w 0x2134027887914e2 0x1b1c468825907da 0xfe01f895b0996 0x318c40d885f0099) (w 0x26c6d6803f1132 0x1b1c468825907da 0x256c18280ee807f 0x25340108973040e)) (q (w 0x26c36388d1007e 0x1bf201fc0391202 0xfc614404d9952 0x3be159875e807f) (w 0x26c01f81c112dd 0x315405e403f8812 0x2dcc21a83c71e6a 0x4404184bb0a1a))))) (q (q (q (q (w 0x256c35386148107 0xa8446888b50106 0x291c2ef8d59050e 0x26c42686d90dba) (w 0x2a7443c803f122e 0x98a05ec0391202 0x4644b941338592 0x2f601c8901017a)) (q (w 0x1bd40bac1ab0145 0x17fc25d850b0d6e 0x1b1c18288d08323 0x64449e895b0357) (w 0x240404d862f0d8a 0x1b044b980950072 0x25bc426803f122e 0x6ac49e403f817a))) (q (q (w 0x256c01c890112e6 0x2134360803f0e7a 0x25bc36280bd12de 0x2f44b78097017a) (w 0x1cf428186f4807f 0x25cc1ae895a812f 0x36b44b48f71122e 0x219c14b88a48137)) (q (w 0x178c05540bd8546 0x2ae496892f121e 0x6464b58cdf12d9 0x23da0b0c16104ad) (w 0xfb45d541ab87da 0x81e3e1897a8377 0xbd20b6c6c102d9 0x124179422380ee)))) (q (q (q (w 0x1fac5178c58848b 0x9661888da4848f 0x1cf452482bf0d6d 0x1b1405142638976) (w 0x17fc28580130d86 0x35f2051c4bb0e7a 0xa863ca802f0932 0x1a2c34b81df0c55)) (q (w 0x35f40fa845109fa 0xbc015858e83eb 0x15042d981f50547 0xa841d680b30a56) (w 0x12ec36083db07be 0x1b0c051850b0dea 0x7d639e85ff0d8a 0x7d427180af1055))) (q (q (w 0x17fc39e86f50976 0x3c2057c0a30a16 0x3242078c28301a2 0x1a2c07882630c7e) (w 0x49408f8d7d0caa 0xa466e858f0056 0xb0436086c30d8a 0x16cc24b8557015e)) (q (w 0x1bd4051882b0166 0x1cf425d850b0bfe 0x195407840b394ae 0xac5b48d7d12e6) (w 0xafa078c5570b1e 0x124c0178b7701ba 0xf941c980f10016 0x4f42d9801f137a))))))) (q (q (q (q (q (q (w 0x1b1401483830aa6 0x12ec02e86c10d86 0x1cf437a80a30582 0x2cc057850b0bfe) (w 0x8c23989bc8017 0x1cf425d80b30016 0x1b1464f400b8bfe 0xbda051c50b0d86)) (q (w 0xd6c1d940af9b06 0x2ce1698141076e 0x504712852b1901 0x3b7c20982fd08f6) (w 0xb1c422832105ae 0x1a4516875e81e3 0x47e16680291aa2 0x641e188b917bd))) (q (q (w 0x28cc3f78a9118fa 0x66430881110ba 0xf3c2c9838518b5 0x10344a141259522) (w 0x4f643f890711ae 0xb9a0fac50b01d9 0x7160e282c70e6a 0x21743f784d91255)) (q (w 0xe5c1224263810e 0x27c442e80a11c7a 0x234454b87f71466 0x2865dd893d12e6) (w 0x2eec4b48263157d 0x217403987f8848b 0xc841d58e3d0176 0x1bd412280490826)))) (q (q (q (w 0x28443c896d0a22 0x24ac49e80871776 0x71436186c70052 0x28616389730d8a) (w 0x1cd41bc837b05c9 0xef45f140bb866e 0x146c10c84dd047a 0x124063819d0a3a)) (q (w 0x2a9450388011062 0x216c42f84130fde 0xdcc386830110ba 0x25a444c80ad0cb6) (w 0xa41c68249129a 0x24ac245897112da 0x177c2fd80290176 0x1d32050c9730142))) (q (q (w 0x196c591848f0192 0x25344b481790a3a 0x216c5528a071002 0x8fc2ef8b9510ba) (w 0x23444b9896d12e2 0x21c07888e90416 0x7d4363802905ce 0x28436287410d86)) (q (w 0x3a8a014c973058e 0x75c42e86bb154a 0xd54148817d0e1e 0x22642f286c711a2) (w 0x25cc01489010cb6 0x24f2050c96d12d2 0x82c43c88d11cb6 0x28636180a0815b))))) (q (q (q (q (w 0xa12054c55d0151 0x1a0a05dc44f0d36 0x31e3008209002a 0x440dc802f0461) (w 0x1f3c1f940c98c0a 0x316c22c848107ae 0x154a078c3bf0a36 0x2e520bcc023003e)) (q (w 0x370a0cec28d065e 0x8ac0b241c58b3a 0x3b941a18b63004a 0x46c02e82090a6e) (w 0x138c082834e82cb 0xb54034875f0412 0x8261618a2a83eb 0xe9206bc73301ad))) (q (q (w 0xcdc75f421993ee 0x9160b585408463 0x293c13f426399a2 0x2c213fc72d066e) (w 0x92058c73b078a 0xf14383400d801a 0xb3c6924283864e 0x237c0494285845e)) (q (w 0xa6c11786790062 0x180c25d8af1085a 0x26c40fb870c8127 0xf0c03c824683ef) (w 0xa363018c9a848f 0xac01680af0239 0x33c2228024815f 0x33e0e881cb16aa)))) (q (q (q (w 0x77422d80eb0edd 0x1be437e851b0a3a 0x1bd40ba86b483a3 0x77601a889882eb) (w 0xa861dc81eb0401 0x16ca0eec5b103b9 0x77436e42a58852 0x9745838c2a83bb)) (q (w 0x7f60fe83e28557 0x25f2157c3211735 0x11c36d42bf9ca6 0x22640cc8970808f) (w 0x22d446882171202 0x251c0e988ca8333 0x74e457889311f6 0x163a160c52b0035))) (q (q (w 0x318400542d58936 0x141418742d7809e 0x46c168822f0ce2 0x1414031421d843a) (w 0x20446fa40639aca 0xd3438842db90c2 0x290c4748d471dd6 0x2f5c363853305b6)) (q (w 0x157c36286c30036 0x24f448b86c112e6 0x80e101895b0d8a 0x10ac18780151495) (w 0x46c0bb82d1045e 0x1b1404d41778c02 0x240a04dc6c10d86 0x157c1828bab0356)))))) (q (q (q (q (q (w 0x6ec43c41ab90f2 0xc1443742db9466 0x10846f642e791ee 0x216c5198a070356) (w 0x4040bb898310ba 0x2f5c363803f0136 0x1b0c10186c50036 0x25c436089730abe)) (q (w 0x26e614895b08de 0x77c35986e30d61 0x190441486270612 0x1b14361801b1aa2) (w 0x6a0bbc09b0406 0x6ae36286c31aa2 0x79c0f4825f0001 0x1ba437686b70456))) (q (q (w 0x31a0f4c6c10dca 0x5a40ae81930596 0x1b0c00d86c71bfe 0x39dc2ba40c78d8a) (w 0x31c000821d02ca 0x216c50381e909c6 0x1b1c47483591362 0x6c5eb86c112e6)) (q (w 0x195423786c50d86 0x8c25e86410ce2 0x113c101866f0356 0x26c0bb862300a2) (w 0xc0465f897080a3 0x36c17f82fd069a 0x1b044b9862300a2 0x5dc5b2865508de)))) (q (q (q (w 0x6c2028c2030136 0x31e30086b70dce 0x9941f088351bfd 0x31c00b8001022a) (w 0x1ca40ad81e303be 0x38b43158d0311d2 0x8c32084bd00a2 0x5dc33784050356)) (q (w 0x1b0436382030136 0x14636286c30036 0x157c6f2816d1575 0x1b14237895b127a) (w 0x26e0ff86c112e6 0x260a063c2c71889 0x1be442489ef1b56 0xfc36089730d8e))) (q (q (w 0x45636286c303fe 0xc4258808f0d69 0xc941478145043e 0x46c009800111d2) (w 0x1b0408a822d0e7e 0x14146a8801f0046 0x17fc36286c30036 0x260a00fc0510136)) (q (w 0x74c42489ef1b46 0xe7c630803f0df2 0x1b044b986c7003e 0x7fc04d85ff08de) (w 0x1b14361801b00a2 0x7c0638114803f 0x6c02885050136 0x2c3a00fc6c50d86))))) (q (q (q (q (w 0xd3442286551dbe 0x1b0c6458e3d1502 0x25cc2af86c50d8e 0x2ec6fc408f8d82) (w 0x138417e81ef02d2 0x21142098edf1aa2 0x14141638c450642 0x26e36286c30036)) (q (w 0x1ecc07082971131 0x1b044b9808f10ba 0x7c04d88e917ae 0x24f44ad811f10f2) (w 0x14428282c7188a 0x112436186c50036 0x1b14361801b0a66 0x3d8c42e8c00811f))) (q (q (w 0xd9441980310f66 0xc941478d55069a 0x21e403b819d11d2 0x157c6a882290192) (w 0x87445a893d12b6 0x2f5c36089730d8e 0x1442828533003e 0x23c36286c30036)) (q (w 0x18bc71389708137 0x35447b18e2d0caa 0xc4226834d12e6 0xc941478d5506ca) (w 0x1b0404d800111d2 0x6c299808f08de 0x600f86c50d86 0x25cc36385350331)))) (q (q (q (w 0x1b14361801b0d82 0xc1443c401f8002 0x21cc097804c811f 0x25cc1aa86c5011e) (w 0x13618a8bd70d82 0x13449d813710ed 0x2f5c36089730d8a 0xe7c199810d1202)) (q (w 0x400f88b50c0a 0x1b14360801b00a2 0x23a026c6c30d8e 0x1d24480893d166e) (w 0x1b044b9804d12b6 0x4362805117ae 0x1b0c00d8535003e 0x23c49e401b8d8a))) (q (q (w 0x256a00fc95b1202 0x47c00f404d860a 0x1b044b980010036 0xb045eb86c30d8a) (w 0x9da000c6c50d86 0x159200dc077052e 0x1e4136830102c6 0x6b427881530772)) (q (w 0x50409186b9116a 0x28642e9826312da 0x28cc55282db140e 0x1c3442e885b0f52) (w 0x177c4b88bd70d8e 0x245c362893d07da 0x1d04420853f0dea 0x109436089730a06)))))))) (q (q (q (q (q (w 0x1b0c10589690d82 0x1b0400089730d8a 0xa5c14e401f9132 0xa942c5405180ee) (w 0x174c02888790282 0x21743d98aa50b9e 0x19544df870d05aa 0x181c49e85df0e82)) (q (w 0x5f44b9820b032e 0x216c400851a80a3 0x25cc000820b0e1a 0x1b14360893d0996) (w 0x253421b86c1084a 0x14f45f48051107e 0x1b0436286c70d86 0x1bd429f800117ae))) (q (q (w 0x7e00f85030e82 0x1b144b9820b1d49 0x177c36080010d86 0x7c28187410dea) (w 0x2264557896880a3 0x2174552805100b2 0x1bd42ef8bd71d3e 0x36b40b685030e82)) (q (w 0x25cc000820b003e 0x7e36186c50d82 0x21744a6817312d9 0x25cc0be82750f66) (w 0x2f5c11c80010d82 0xb4c43c807712d2 0xa1c5eb86c5127a 0x7c16386c3116a)))) (q (q (q (w 0x7e00f82d11132 0x25cc4808d1712e1 0x41058bd70c5e 0x1b0429f89730d8a) (w 0x29944b84051803e 0x2cfc08e408f916a 0x25c468b803f0396 0x21e420688e90652)) (q (w 0x138c2a0808f00d2 0x240449e850317ae 0x216c503885d0f66 0x1b14000820b1a8e) (w 0x14fc36189730d8e 0x26e028801f0d82 0xfc06e83c91c59 0x1b1c7158d17164e))) (q (q (w 0x45eb86c112e6 0x24042a084e112e2 0x82c6a3885b140e 0x25cc36386c50002) (w 0x7c360853f0d86 0x281c047809b00a2 0x82c4808d4710b6 0x1b1c361801f0a7e)) (q (w 0x436089730d8a 0x146000894c803f 0x25c4480813710f1 0x2f5c3608973116a) (w 0x23e00f8c2900ba 0xeb458984990145 0x245a04dc5ff0976 0x28e43c889907a2))))) (q (q (q (w 0x8b4009809b116a 0x2f5c614808f0236 0x25a42a0801f0a06 0x109c0cc408f8d86) (w 0x25cc363808f009e 0x23e360801f00ba 0x240443c809f122d 0x38c5eb86c5127a)) (q (w 0x7c005873d011e 0x27e1aa82228137 0x2234449889510ca 0x1b044b986c50136) (w 0x23c071800117ae 0x25a04dc01f0e7a 0x226404bc6010596 0x30ca05dc01f011e))) (q (q (w 0x29c40cf87ff0d76 0xfb40be8077052e 0x1b0c0d38879018f 0x3265eb80010d8e) (w 0x24f206ec53d13bd 0x1cf407186c50192 0x140c07685ff0bbe 0x23c04b809b0176)) (w 0x3b42ff8917003e 0x23c04b85030136 0x9b803e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040027),(1,15385147569005946118168),(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(5,9187564039926101573800),(6,7527145383217088184475),(12,7768477349124301754811394892038197),(13,93694961032856002720219161),(14,869297544567824553),(15,136905305628885),(16,2089179),(19,3858478138927570461853956096910640642932310037),(20,628948804444636219330339971240),(25,139104932552885),(26,905329640121639065),(28,128655813484653),(29,9150269673678358126647),(30,1121519466746175657),(31,15704498285),(32,596757225156414555084433989785),(33,106663500800149),(34,465523227511552005697920345700783280603160),(35,819747499279188033),(37,9482766001495927595161),(38,8264713350007673511961),(39,1121528813467279513),(40,2039898),(41,563009333156814868),(44,1121520015763841193),(46,16980582641),(47,633893007081312119729127932056),(48,1144045712696983711),(49,42041886280968200345565253113751183463),(54,1121499673456353428),(55,9371999958214516793416),(56,29622150960302523693850649),(62,186922681393172),(64,9445872493555353034905),(65,4888635186667774761822311968743577),(67,119861130461267),(68,14093884488297558581335),(69,932356736383549611),(70,117658147291287),(71,136904298897588),(73,77380661380305077797396649),(75,9187564039926906790057),(77,136904298897511),(78,12654718649889257062408),(79,4685882870121435160601),(80,76775977105058132242374824),(81,60452489771343999192719413),(82,846820508370933181112338088030),(83,76170813043325184521871513),(84,1585320401255800863),(85,7261696920056801907921662566604884),(86,103371201321337317818884181),(87,9371810783939551117471),(88,1139534413736427707),(89,5192920855578561635332075082383513),(90,10201538613),(91,15348127968523819868185),(92,1896115510761504850),(94,819754098428944425),(96,9371927866528571777064),(99,257522661221316978011038621721),(100,5050815218105472790116650195689513),(102,12214804545),(103,8670884048183659585691),(104,15533194443543337681064),(105,38387859366772102945759273),(107,1139547610694820028),(108,12886392953),(110,1013427027100278965),(111,12618716983882350755910),(113,9445854485755859476633),(114,15503720569),(115,113262651236535),(118,9187523507530461880501),(119,959370087005331609),(120,471007622384449558700240443199546920075333),(121,118761551667348),(123,9445602264933326889115),(126,105561236906039),(128,126457260343401),(132,1121523865665151129),(133,1030041376804047412645115732055),(135,1531270608053706825),(136,14094852773211485650975),(137,105565331071033),(140,17113751617),(141,1121528812863496361),(144,3615971712745964191769),(146,58492969240490099660547452736063070293),(147,5192925804921273150664215358734510),(150,96717644530288698296041501),(152,75264524610566623800852552),(153,4543794605697329718690700487499912),(158,767595367802183902929842208827),(161,38387195211919061015928894),(163,4868357730335843326791920290250802),(164,9445881514501254660270),(165,5050889507806014032276306738470965),(166,6916616149397709024321550282055704),(167,14130768971993696608280),(170,105556941922357),(171,1153060608600187067),(175,77378373754329416634458265),(176,51176819464274150736473667243469864978),(177,3800475159739217780754),(182,136905305702511),(184,38387564200831634094071849),(185,14093884491596093415511),(186,23386802968143414704587907021603606789402767392920),(188,138553096569005),(189,93095110394604895396364348),(192,9298167931629284532393),(193,123159329751240),(194,17114333305),(198,12618009845614806229017),(199,126457259958377),(200,13208949749336381251657),(204,9298023804345708249215),(205,596756921522908011636685324451),(209,7527118359970660556956),(210,9445872513349985247413),(217,4746653350453054897094785000423448),(220,4706088541220902511881684694409369),(221,103366958029716177233043481),(222,75264524561030878875525273),(223,1558297154224300058),(224,15436677241),(225,17114398841),(226,77077913394049359975817391),(227,38388006895682099278700597),(228,72846082535912671397879968),(230,9445872513349984985269),(232,940939006552476154213025144914),(235,314470925933212747048526692390),(237,792374714829109685930913316909),(238,7416460412427028340857),(242,136904835670056),(246,77379517465979383585308824),(248,16107765881),(249,12215287929),(250,623997043697216908866811666585),(251,115460680878412492402704443),(252,572025879401316414),(254,131953275003048),(256,633897842784581568847280406688),(258,767590531287203668072459927574),(259,9372081028507380973679),(260,869297544567791780),(261,119861129764959),(264,9408924974309583626430),(266,77077913394040013053239472),(267,12215287859),(268,1139543212648136897),(270,616566986015756824024922464425),(272,61662338058802992224895112),(273,4685882870121233834009),(280,1139547607875887268),(282,846777347407585433),(283,77077913394049358902075568),(286,114852564887213359302606875),(290,1013427026294808741),(291,38386752472045791952150547),(295,37782916652443498103365680),(296,126457259958328),(297,534850852614991881575043637396),(300,7261682063566814223793992726593622),(301,9371999958216127406176),(302,210015244501039),(309,12214804533),(311,846820507485345317393741307986),(316,767553957849565963395292086294),(317,959367338091905177),(318,1053937981793280162),(319,9408979020801700700329),(320,1144028117624897718),(321,1153060605781328059),(322,8892235973167320187033),(325,15436415097),(326,77380144857966262361792681),(329,7969822201690302128264),(333,8892393616748611903657),(335,534854479429344209761427701896),(336,633897844407917567531686363296),(337,1144036915530088623),(340,139103321989309),(341,69792218530724853929355215792574283800),(343,9445602263284059644079),(346,338961118958580175856539915184458863755400),(349,12618144953603627589702),(351,115461787755116711727906910),(363,1121528813467541657),(364,105564391546937),(365,127245050788560572846252087),(366,34155954870291655826251849),(367,1085498367852109997),(370,77380587516763741741351068),(371,495234049761875821052568338487),(372,1153054011328929968),(373,139103993340097),(376,314465182945350330044173852697),(378,572007186294095894),(387,75263491484806059574755481),(389,4685914399168258334775),(390,810731503931039785),(401,7084306412612870471737),(402,112163139592379),(405,112162871140533),(406,8892344063958369771673),(410,767590531287221683572158758999),(414,1153060609002479789),(416,9372081002115880681535),(418,7084387493899240710238),(419,2089050),(420,1032282),(421,11437945196087818256446),(425,4685909895568496795707),(427,1720444882751332383),(437,65289410674559257953902742),(441,572025879535534140),(443,13422764135),(447,33852911673072115048292418),(448,633902378027445689815859151030),(449,1135026967093543101),(451,77380587593328782422245536),(459,14094370921041806483550),(460,58337681405927365620785305),(465,1878059874324602930),(467,1139541563380555949),(468,940939010721994268070910845010),(477,594269556538388465365521072288),(485,12654718666384012001302),(489,126455112474680),(499,29319808824936073141854233),(501,72846082535912671599263897),(508,38386973850989075848765495),(509,115461271246285946395549790),(510,470967246921798504382763877910341709160466),(511,572017631923200022),(513,108207347321663501165199458),(515,594280739175979822393152225340),(517,2089062),(521,1121502422705283220),(523,139104396091617),(524,272378244514546306219749457958),(525,115758705980227949366239273),(526,77380587593328782959190185),(527,9445881522748665979105),(529,8633923006041897058458),(534,8892402623947866644649),(535,767592344675951105515920867415),(536,7261870195087868099257893942386729),(537,8892389116999288594608),(540,1720444883556851791),(543,106398016348958336475611213),(548,959378883769442473),(553,14093884482799194873915),(554,596759038729724008855957414057),(555,72846082585455016682127541),(559,32946217245302501107204124),(560,12987016787980630630425),(562,8486484176281428344927),(564,124828527693225132896772178),(565,12215058553),(568,75263934206669875984933000),(573,869298094726267039),(574,1765480878152605755),(575,229256563482677),(577,186931607150612),(579,75263934175139728844816520),(580,1540292101295194191),(582,8560262141533687939208),(583,1878057675569782834),(584,115460680752311702836215902),(586,1058449279075770522),(592,139104395993275),(596,10441334571815429300290),(611,13208377722364716572713),(616,4686036005156035502171),(627,76170185867533629189955737),(635,115461787800120267106926654),(649,106115221594269),(672,15101239468),(677,138553499271380),(679,1035933479626285158),(709,616562149537548458132774264968),(715,4685968444013859700768),(721,141574580437447699102003404632338670469138),(722,72846451614928575923609761),(739,115457101710117002365558855),(747,100066833408057),(760,1080990367829262441),(780,7748821409414953153042148969898012),(809,109959283810407),(820,33854018603831621241389086),(827,132507192058014),(830,1062978720179380399),(839,6287861445035046257876058168025141),(842,463922444504686642),(844,1157557611157856458),(847,767561212363858469187100270645),(851,4686036011202611175489),(898,1139547607875961019),(901,1720444882952659003),(916,1062978718233215141),(923,139104395993269),(933,11437274093764252966934),(934,213859441066002),(936,216059135492124),(937,218257487577106),(938,220456510832658),(941,27985420396),(942,4706088545755149215797724698714265),(944,22885146684),(945,3547457),(947,213310356422684),(949,217708402933788),(952,233103042428978),(955,217708537167902),(957,231453774987314),(958,72844901930781155104465056),(963,138554573168812),(964,1121513417821560985),(965,22971730593165382785392658),(966,3219739),(969,1499238),(971,235302065684530),(976,72846340826355751168843929),(979,3416373),(980,3449141),(982,3547445),(985,3449143),(988,3547447),(990,3416379),(997,1148557009375559868),(998,3383643),(1000,139101912670389),(1008,32039412254177979615510556),(1011,2761035),(1015,3449173),(1022,3514711),(1024,3416411),(1025,229254751731762),(1027,3514715),(1028,9335137974922652352688),(1032,3514721),(1037,3481959),(1049,11437373172956055117849),(1135,1941693),(1166,7896161310237211942935),(1224,112161730027669),(1225,136355549855849),(1226,9150449851756031451240),(1230,819747501359702120),(1231,8121098343),(1236,215509513912350),(1241,869299194237984922),(1249,139101912670395),(1256,93695551328666912121307177),(1259,140201558532283),(1263,112163139592373),(1264,193524851810398),(1267,1153060608667033781),(1268,38387453524891683191767078),(1270,1544804498559189054),(1271,3383679),(1272,3416405),(1275,139101912703165),(1276,1148550412171329694),(1278,77380144655277889508679840),(1279,1720444883154198590),(1280,34156102471260893316792361),(1281,1148524020402397338),(1282,103366643802266),(1283,3416445),(1291,139104396091548),(1294,113262516822174),(1297,1720444883154165822),(1299,77380587593332631518388400),(1301,869297544769216676),(1305,3449175),(1306,572013783364026447),(1307,38387195238940658578825278),(1309,14093884482798926438455),(1312,1121502422638174356),(1313,14093884482798926389303),(1318,76473450290568017609162921),(1319,1153060609002537121),(1320,77380144799411770624311449),(1325,14228693186),(1329,139104395894977),(1330,208915598417973),(1332,12618036868861838114889),(1344,1720444884026662999),(1352,186922815889476),(1354,38386752472045791952150553),(1355,12617996332616565317657),(1358,8120705049),(1359,3615985224646304251954),(1361,210562181644356),(1362,3449191),(1363,9371999958215322099796),(1367,108202919607636519910039593),(1369,11363487116369903132708),(1377,208915598811243),(1378,210562987048992),(1379,12986980759185021018183),(1384,12080046131),(1398,140201558548671),(1399,102266796671027),(1407,16980385964),(1408,16980287660),(1411,1891580569482674205),(1416,77380144857964064949215408),(1419,1058459725174702275),(1420,123156108107928),(1421,71637414930178279128506504),(1434,116560313409685),(1435,1153058407294771353),(1436,66527433236505),(1439,1062978717293699247),(1443,9445800424966601539768),(1451,1540300897656692806),(1452,7158192487895150117023),(1457,132507057873052),(1458,132507192090782),(1459,963886874597425235),(1462,1013423178809458849),(1466,9445818463007429746864),(1468,77378373745326615895974041),(1472,77380587593311189900656816),(1477,115460680878417993920405614),(1481,232759024547773391920865624089),(1482,1720444882952609847),(1486,12986944728737795022873),(1490,1085498367852232860),(1491,8892402629444485013660),(1492,819747501359702073),(1494,959372835851509917),(1496,1085497268340482223),(1497,1071985916682657955),(1501,1144037465285902431),(1502,819754099503210553),(1505,1540282755714834454),(1506,1878054926186668085),(1509,123159933796447),(1510,92367097372725),(1515,2039862),(1518,2804229396314603143186),(1519,115758226319837242564452402),(1520,1139547610694721729),(1521,27505866598602031528951835),(1524,2039910),(1526,4685954936513512489010),(1527,2892123),(1529,12987016787981838770249),(1539,109962438058089),(1542,11363739317399145783337),(1543,8855473106448706035808),(1544,14093884491596361588791),(1546,102266125508775),(1550,186923084324884),(1551,869299194237984938),(1556,2039894),(1565,12618144956902162472982),(1566,8855473082259450224692),(1567,945890769034245210117151350866),(1570,9187564034978299257016),(1572,7748821407603778041931642973151314),(1576,1720444882751512638),(1577,77380144848956864553558189),(1578,873798943896707223),(1580,1540300897656692758),(1584,1121528811856863385),(1586,9187564039926101582008),(1587,7121298996997744017558),(1588,72846304040963891955007624),(1589,1585336894333050960),(1597,1720444884026613847),(1598,12987079847173117632589),(1613,77380144857966264442167465),(1614,869298094457921684),(1615,574473699433001613256558190728),(1616,4685914397519326462002),(1619,1531270608053510173),(1624,105561639608375),(1631,572025879535271996),(1635,1071986469458370723),(1638,11437553318590417379366),(1639,815244452293714068),(1648,1558297154224300106),(1663,563009333626552370),(1668,572025878461554747),(1670,38387453497865138430525490),(1673,864788446912536744),(1675,4686036004055584088119),(1676,11437553315291882373142),(1690,14093884489946221781047),(1696,77380587629365828529954997),(1697,1135012671898730661),(1698,66527433334839),(1702,1715941283325239351),(1708,126455112474729),(1709,65893836438640557743071303),(1712,846777897163497635),(1716,864791194214801465),(1718,230905830973493),(1722,3615985224646505578546),(1725,9445818464106941120593),(1727,9445818463005819003055),(1728,869298094726373530),(1736,1135019818724311220),(1747,2031720),(1749,123159664648287),(1750,15705358435),(1758,1121499673456353443),(1762,959372836119945369),(1772,1144037463138140328),(1778,138554573144173),(1780,98964435640381),(1788,986394983572717723),(1790,846776247090618516),(1791,959373385405841557),(1792,100067638714425),(1801,100065759666233),(1810,116558635663509),(1811,572025879535648830),(1813,208920095703165),(1815,117656267792479),(1816,873787398487720084),(1817,208919289897025),(1820,9297996782744386895935),(1822,115461271246282647860666462),(1823,529896976431738580013463830676),(1825,626469599635503999223128817820),(1827,846777897163530409),(1828,105561237291063),(1837,12617996332616766644249),(1840,633893007081312119729128022171),(1863,959372836052836505),(1866,8486367065098930667583),(1870,105565196853305),(1880,12618036868861838139465),(1899,8634112156673470488634),(1900,756688308402659385),(1901,1908857),(1902,8892344075503443386521),(1903,11476992165),(1911,113262651236539),(1912,71333560148283137287602345),(1913,8892389092256921264297),(1921,77379554359467530467483801),(1923,72846082585455016682102953),(1928,186926976655445),(1930,1860040527677186101),(1936,100067638714472),(1946,873797844385079445),(1947,815246101829664925),(1949,846776247090651289),(1967,7969853728537095381128),(1970,98964167204921),(1973,9150395774467387613225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124007809d18b1 0x3742ff84131232 0x140c360897301da 0x24fc03b8001129e) (w 0x38c43d82970d8a 0x26c44d8bd70e7a 0x1b0c00f808f012e 0x3c74a82f4801f)) (q (w 0x24fc4a7887b00ee 0x1b0c04780e30136 0x1b044b986c50d8e 0x7c39e800117ae) (w 0x24840a18934801f 0x25ec4a3834112ae 0x23e0a1892a803f 0x25cc363805d0331))) (q (q (w 0x5c445a40978d82 0x26e4b489011132 0x225444781431121 0x25b205dc893013b) (w 0x25cc36180970136 0xe6a04bcbd70d82 0x218c05f87630252 0x86c17a83fb00e6)) (q (w 0x240c74a889b0522 0x5c49f894f08ca 0x1ecc552843080e7 0x27a46ad8d3510ba) (w 0x27432d817d0522 0x75c20d870e8137 0x26c449817d0522 0xfb420c409b8cb6)))) (q (q (q (w 0x223447b856902fa 0x27604388fb11fa 0x196c04e83550135 0x1ce4b685f100e6) (w 0x2a944e886bb0805 0x2534628885d0f66 0x2ec14886c70d86 0x1b1436089730002)) (q (w 0x26e362893d17ae 0x23f447b814311f1 0x25cc000809b11f6 0x25cc65886c50d82) (w 0x314204dcbd70d82 0x253c4968e95029e 0x17400f809b127e 0x25c16680730d1a))) (q (q (w 0x25cc36286c70d86 0x3c0008bd70d82 0xaea00fc50f012a 0x44a6856913da) (w 0x25b436089730cb6 0x2f5c65883ed009e 0x7c360897317d2 0xd54047401f922e)) (q (w 0x7c47c8927121e 0x2fa4000800f17ae 0x1b1449e86c112e6 0x21d40a1886e803f) (w 0x25b402e8970809f 0x25cc04f894c80e7 0x13c5eb80010d82 0x1b044b983550002))))) (q (q (q (q (w 0x247417a404f97ae 0x24041aa804f124e 0x2f5c36089731852 0x7c3628001001e) (w 0x23e2f580c6809f 0x253c74a822310f5 0x1b0c00f804f127e 0x2f5c36089730d8e)) (q (w 0x250200fc6c50002 0x15a442e89431822 0x36b411f8d0d0ef6 0xcc0d288e902da) (w 0x3c0438bd70d86 0x1b044b986c50002 0x2e2027c73300ba 0x1c3c42e80871b5a))) (q (q (w 0x2cdc0bd40978cb6 0x55c06b80d10602 0x1c3c42e87a9012e 0x3c36386c30cb6) (w 0x2fa400f86c50002 0x13c39986c112e6 0x32fa027c05d12da 0x5d204bc9731bd2)) (q (w 0x1cf42ff84bb05ae 0x25c32a865b12da 0x1b044b986c50d86 0x25c45f4801f0a16) (w 0xb2c37a4097809e 0x142c39e85ff0016 0x2cfc00882b48017 0x379418080ad1b7a)))) (q (q (q (w 0x345c2038a330c5e 0x25b40b9885d068a 0x2844b8893d0416 0x1b0c02780970016) (w 0x45eb86c50d8e 0x25cc5f4801f001e 0x25cc65889010d82 0x1a7a005cbd70d82)) (q (w 0x14200fcd6d0f66 0x2e007892b0016 0xb1c02c8c650141 0x25e007892a809f) (w 0x403680490905 0x34642e4871480db 0xc84474835900e2 0x27c43dc885d00da))) (q (q (w 0x1dc3fb87ff1466 0x24f4105887904de 0x25cc36386c30a1e 0x4362808717ae) (w 0x1b04007800b009e 0xd6427b4071812e 0x23a4190806c8137 0x28cc4f8885d0136)) (q (w 0x245c1058eb10fee 0x25cc038811b127a 0x13c00086c517ae 0x25c360800f0016) (w 0x8f2036c6c312d2 0x217428e851b172a 0x11c2038c805109e 0x25ea04dc00b0d8e)))))) (q (q (q (q (q (w 0x21d204ec94f00e2 0x15a40608913011e 0x25cc36184651852 0x4362808717ae) (w 0x13c03680170136 0x27e360800f0016 0x1aec12082430b45 0x6c13a836106be)) (q (w 0x6e0be8077052e 0x25cc00d80c910dd 0x9bc3ff87b917ae 0x21c04f86c30d8e) (w 0x26c61486c50002 0x2c027806d002e 0x1b444c86c1001e 0x1b0c03681008037))) (q (q (w 0x1b04007800b009e 0x2904474401b8036 0x21ec60e82f10092 0x27c400d894f1136) (w 0x27c614826f0fee 0x25c03680170136 0x25cc36386c3009e 0x3c0438bd70d82)) (q (w 0x6e00586c50002 0x1d543f28791004d 0x43c1238057000a 0x20042b4847f183a) (w 0x16d42dc897113e2 0x3ac46ba86950fee 0x1b14007808707da 0x2f5c11c8be90002)))) (q (q (q (w 0x245c36089730ad2 0x6c45a86c5127a 0x1402c8898800b 0x24ac000894d0016) (w 0xf2c72d4005801e 0x22d449e887900ee 0x1b1436380bd0416 0x6c00086c112e6)) (q (w 0x2fa45eb800502fa 0x7f417f4027812e 0x3d7c59a80b3076e 0x1b14363858b090e) (w 0x65c00d8741001e 0x504169850b000a 0x13e005802718c2 0x119c177862b12d5))) (q (q (w 0x1e1c1c183b71b22 0x5e415182010466 0x280402784290b66 0x31844b688b50472) (w 0x9c16981090282 0x1b1400780870a16 0x1b04000800b0e82 0x2f5c00281970036)) (q (w 0x23c489402797d2 0x1b044b9893d152a 0x2f5c3628001010e 0x13c0518872809f) (w 0x5c04d800f012e 0x2fa40028027032e 0x219a027c6c517ae 0x13c45788ab011e))))) (q (q (q (q (w 0x65c01380170136 0x2f5c00d8be9000a 0x1b14000800f010e 0x50478182a0800b) (w 0x2ac056874105a6 0x1e5c3b887fd1036 0x25b411888b50472 0xce438381ef03d6)) (q (w 0x1b044b986c715fe 0x4007808717ae 0x36b402e87410d8a 0x1b0c005800505d6) (w 0x1e5c3fe80ac802f 0x85a00dc0951b5a 0x16436080290d8e 0x174007800b002e))) (q (q (w 0x2c44744027800a 0x1b044b9834d06b2 0xa6002800b17ae 0x34342328aaf0181) (w 0x96408485df0052 0x6c40d896d0366 0x1640138771028e 0xbac0b68dad002e)) (q (w 0x21c005800500ba 0x1b1436386c3001e 0x45eb86c112e6 0x3ac400c895a800b) (w 0x22d44b4885d1466 0x1b0c6d6893d039a 0x40028bbb12e6 0x25b439a86c10d8a)))) (q (q (q (w 0x2f84495400b80ba 0x1c5400586c31b5a 0x145dd89731a1a 0x3e36086c50002) (w 0xd341ac828311d1 0x1cd45eb86c112e6 0x6637b8072802f 0x196c496800b057d)) (q (w 0x25cc36386c30032 0x2f8436086c51776 0x17400b800f02da 0x23a41858001000a) (w 0x45dd8bd712e6 0x2e00286c10d8a 0x196c169814b127d 0x8cc07f896d0772))) (q (q (w 0xe9c1b282e5187a 0xf419380330e0a 0x19540b68be10016 0x25cc36286c3001e) (w 0x140008bd70d82 0x2e00b873500ba 0x131c48b81e50de9 0x25ac0c8850905a6)) (q (w 0x3502007c9690696 0x6639a8be100ba 0x6e45784cb1161 0x24f44b6800f010d) (w 0x1c5442e87b3154a 0x21c5f0801902da 0x1b0c39a80170016 0x2eec5eb89730d8e))))))) (q (q (q (q (q (q (w 0x1b043628001000a 0xc4c096400b80ba 0x2e74095807e801f 0x3c3b384a70b2e) (w 0x76c3a687550f0a 0x1d2c144865b02fe 0x123c2698355199a 0x24e449f88fb1286)) (q (w 0x128c63540179276 0x253c47e89530d1e 0x5c26584cd1296 0x1ecc3d4885b0036) (w 0x1d8c430881110ba 0x58a00bc3fb10c6 0xff428e401993a2 0x95c1818019129e))) (q (q (w 0x76c007805b04aa 0x1ec03c89010efe 0x2004138827302a2 0x3e0aa883309aa) (w 0x1e400cc27909e1 0x1ecc2dc85b70e9a 0x3c4b4801b9466 0x45dd8bd70d86)) (q (w 0x1ea436080050d8a 0x3e45a877b0f66 0x2acc12b831300b5 0x1e43bf81db02c6) (w 0x6c419828902e2 0x257445988ff040a 0x1ea442d896d001e 0x135443187630f66)))) (q (q (q (w 0x21745eb80170ef6 0x2eec4b986c307f6 0x1b043628001000a 0x25cc5eb8cb10d8e) (w 0x2c362893d0d82 0xb34040400f80ba 0x63443680178096 0x2f5c36288fb11fa)) (q (w 0x1b1c031401b8002 0x9e02e80050d8a 0x21ca014c2e71221 0x204442e82db08c2) (w 0x25cc013802910c2 0x140008bbb17ae 0x1b1400b813d0d82 0x1ecc01988e90d8e))) (q (q (w 0x2174519801b00ba 0x9e217893e8037 0x9c00d83351275 0x1ecc0078033002e) (w 0x25cc36183fb10ba 0x1b1400080051776 0x1b1c02e800b0d82 0x2a4403c8bdc801f)) (q (w 0x253416e8c3b18fa 0x16e42db895b1256 0x217451987ef17ae 0x1b0c1fd88611022) (w 0x1b1c4b686c51776 0x1b044b980050002 0x2fcc078401780ba 0x253c496890307f2))))) (q (q (q (q (w 0x28cc5eb801712ba 0x204442d880110ba 0x2eec36183fb10c2 0x1b1c4b686c5010e) (w 0x1b044b980050002 0x1dec362893d00ba 0xfec42e800f010e 0x25cc36386c30016)) (q (w 0x1b1400080051776 0x2b42005c05d0d82 0x2c11f88e90066 0x10dc5d2400b97ae) (w 0x14840ac81e103aa 0xc8406180f705ee 0x23a44d982af1456 0x1fdc1a683591002))) (q (q (w 0x2f5c4b98a69146e 0x436280051776 0x1cfc16384cb0d82 0x281c40083a8801f) (w 0x1b140028bbb002f 0xeca00dc6c10002 0x23a41a6832113c2 0x203442d8a431446)) (q (w 0x3c490806f0036 0x2f5c4b986c30caa 0x2c36280051776 0xb1c26586c10002) (w 0xc487400f8e7e 0x634490886f037a 0x217442d8a3314d2 0x2f5c4b9800f0e1a)))) (q (q (q (w 0x2c36280051776 0x1a3426586c10002 0x874183400f97d2 0x25740dd80a510ee) (w 0x11145d24027922a 0xecc07d89910086 0xe5c1a6841305f2 0x1244388832105be)) (q (w 0x96c0138a3310ba 0x25cc36386c30caa 0x1b140028bbb17ae 0x1cfc16386c10002) (w 0x2940de8876804f 0x1c3442e8a330376 0x3c4ae8915004e 0x2eec5eb89730d86))) (q (q (w 0x1b0400086c5000a 0xe40298aa6801f 0x21c400d80b6804f 0x132c0028bd71252) (w 0xb1c622850518c2 0x3b7c313401b801e 0x6c029862f051a 0x104c12f8049004e)) (q (w 0x141439f86c10d86 0x195400782c7188a 0x1bf46a688e88037 0x25cc00d83010642) (w 0x1b043628bbb17ae 0x30fa00dc0050002 0x200442e80278642 0xbd43fb8a331c72)))))) (q (q (q (q (q (w 0x25944418077031a 0x2f5c36089730d8e 0x2c0078c610996 0xc48e4029800a) (w 0x1c341ff885b00ee 0x311428280290036 0x25cc346800f18c2 0x1b140028bbb17ae)) (q (w 0x3e16386c10002 0x3ac1e084810fc1 0x147428d86390c6e 0x281c56186f90dfa) (w 0x2d5c4b6801b9002 0x2174519885b0996 0x3c3628bbb0e1a 0x1b040008973000a))) (q (q (w 0x1a407984e68053 0xb1c43c80339d1e 0xcc05040398016 0x248444180a70a22) (w 0x25ec4b28a69031a 0x1c3442e8a330052 0x2eec5eb89730d86 0xb1c26580010d8a)) (q (w 0x1400586c1001e 0x104c190810a8053 0x136415d80490036 0x274496814d1466) (w 0x25cc4b6865b12ba 0x132c1c68bbb17ae 0x3c0008029040e 0x1b04002800b116a)))) (q (q (q (w 0x1c200dc6c30d8a 0x25cc00d8a971466 0x43628bbb17ae 0x81c00284cb071a) (w 0x2c36086c30052 0x256a00dc8b5001e 0x200442e8e3d004e 0x1b1c36187f71466)) (q (w 0x43628bbb12e6 0x21ea013c0050d82 0x25b401c865b0a12 0x6c0138c0f031a) (w 0x132c45a800f0052 0x2f5c36089730d86 0xaaa007c051000a 0x1fdc406885b031a))) (q (q (w 0x3284401877b06c2 0x20040e8401b8996 0xffc3fb865b140e 0x132c5f68077031a) (w 0x2eec4b9895b0472 0x1b0400086c5000a 0x3c5eb8be900a2 0x1ecc5198018804f)) (q (w 0x30fc17c885d069a 0x1bf428e83010186 0x2f5c4b98a071002 0x436280051776) (w 0x13c200cc4cb0d82 0x643fb885b0b8e 0x40028bbb12e6 0x6626586c10d8a))))) (q (q (q (q (w 0x216c403884f1891 0x6440187970ef6 0x1b044b981c711d2 0x256c2658bd70472) (w 0x3c0028be900a2 0xc6c22d876a8053 0x1bf428d8753063a 0x200424785b90df2)) (q (w 0x217442d877b140e 0xfb409888768067 0x1d4c2dc8a9f0036 0x9740b9877712da) (w 0xa403d80790066 0x2eec34a8027071a 0x3c11c86c5000a 0x132c4b98a3517ae))) (q (q (w 0x1b040008be900a2 0x1b1449e800b12e2 0x25cc0268900801f 0x1b045eb8005001e) (w 0x24b200dc8791852 0x1e44018c3b0032 0x2f5c4b986c30486 0x28cc42d8c290d82)) (q (w 0x4362808710ba 0x28141c481070f16 0x146c061845b05f2 0x20045dd86c70a3a) (w 0xc0447486c5010e 0x442d8a070dfa 0x6600286c1001e 0x249c1668f1104c1)))) (q (q (q (w 0xc5c18c80191162 0x345c37e8a650602 0x43628bbb1a12 0x21743f7801b000a) (w 0x30a451d885b140e 0x665eb86c112e6 0x138c18383df0aa1 0x1e2403481f5020a)) (q (w 0x2c00280010d8e 0x38cc00dc01b0a12 0x28ec42d8a070032 0x30a43608bd712e6) (w 0x152a00cc00f1202 0x9e00080050016 0x9c00d801f1165 0x252c4ae88ff0996))) (q (q (w 0x1b044b986c30032 0x3c002800117ae 0x600589711852 0x2ef444f8f6b11b1) (w 0x2e01f86f8800b 0x7b2007c1670411 0x98200ccb01045a 0x20a00dc103067e)) (q (w 0x12b421a401f8c06 0x79c0db402787be 0x315414f4029836a 0x12341ed8029030e) (w 0x4415e8027004a 0xce042836a804f 0x941ef846d0869 0x9c018818b0052)))))))) (q (q (q (q (q (q (q (w 0x4ca013c011057a 0xa600882c90526 0xe603382cf04a5 0x57a01ec401162d) (w 0x9744d4404386e2 0x132c49e404986ae 0xdc07480ca8097 0x1363e681be806f)) (q (w 0x13e3138d130d65 0x115a028c22f1e05 0xac425c84b301ce 0x15e1678b7880a7) (w 0x85202cc43b0a35 0xdc4018839d11be 0x1d0c1dd405b86de 0xacc19083630766))) (q (q (w 0x2874110405d8282 0x277c4fe8117027e 0x12cc25c87431e0e 0x19e76c832280c7) (w 0x117a00bc6b9002d 0x164c37c86fd0c32 0x203c427885d160e 0x1b611783ea80d3)) (q (w 0xe401381350065 0x141c01440278a0e 0xce7128d808053 0xe611782c30761) (w 0xc4221808b0019 0x360e781cb019e 0x99413082c302dd 0x119c5d2406f8642)))) (q (q (q (w 0x1f2c4e1833100e3 0x1892039c66d0c7a 0x8d40d1407788ce 0x10e402440798fa2) (w 0x1fe0ac827c80f7 0x36313800d0c49 0x712040c00112dd 0x169411383b511be)) (q (w 0x1cac33681490422 0x150402885168107 0x190409f85b300b6 0x24c117823716c6) (w 0x12cc395871d0d96 0x16e000808315da 0x144c00286df0101 0x1ab435a8b630742))) (q (q (w 0x1cac36681010c12 0x1b2457684b30cda 0x16000805b0106 0x1b340408d591339) (w 0x1b240028edd00b6 0x154a002c0830e3a 0x16e336802100e2 0x333c4b780011329)) (q (w 0x13c04885df0352 0x188471886b30d5a 0x1b2c017802d0896 0x41417e84950206) (w 0xb7c2a0805b01f2 0x1b341c084a10cda 0x12cc2bd872b000a 0x194c4ca404f8002))))) (q (q (q (q (w 0x3cda038c0010102 0x40c28b80711bfa 0x38fa038c001020a 0x12740388a5107ea) (w 0x4142d98495009e 0x16c08180ff01f2 0x12cc01686cb0a82 0x15ec1c082df0942)) (q (w 0x19b400286cd0e56 0x236401d8908805b 0x20201dc0011ad2 0x202027c8d101fa) (w 0x143464f405b86ee 0x11c01d86030022 0xee25d88c50dc2 0xea023c6030eb9))) (q (q (w 0x16c36585bf1c92 0xee3668005005a 0x18bc1098295049d 0x25c447488d11202) (w 0xec2ef86ad0d6a 0x275c20f805b0976 0x1b343958005005a 0x102c000896f0cda)) (q (w 0x42a78978805b 0x177c58886528077 0xa541e98d45044a 0xec468872b0292) (w 0x1b34002802d0d92 0x1448080810cda 0x1bf41708802800b 0x200428e8a07002e)))) (q (q (q (w 0x164c1178d7a802f 0x1b6440685df1ab2 0x1cb4010894d002e 0x25c45e586c90cda) (w 0x12c00286cb0042 0x23a43658021129a 0x16002895b1202 0x1bc00680f516c5)) (q (w 0xb7c1b48bb31406 0x1436681f30cda 0x1dc3e840059202 0x18f4391866d0e0e) (w 0x19b40828e42801b 0x27da006c00d00e6 0x18f43e5800d00ee 0x144b7400d8cda))) (q (q (w 0x20408c8001001a 0x367b286dc800b 0x1b5200bc0011325 0x43a340218002) (w 0xee0008744805b 0x369a025c0010a29 0x14a44a640018002 0x1c6700808080b7)) (q (w 0x1e82039c00512e5 0x1cec20e40778c06 0x21646f8b468107 0x10203cc2b300f1) (w 0x1cec1c340418bfa 0x7e159801e810f 0x162045c47b015d 0x11741bf4059898a)))))) (q (q (q (q (q (w 0x2462358080811f 0x2532000c0170001 0x113c4a64093888e 0x26e226894c812f) (w 0x253204ec5391299 0x3544a6409f81b6 0x28e29d894c8143 0x2532052c5331299)) (q (w 0x146400440a79bf2 0x1e28c80068013 0x279a055c5190a99 0x2744fb40ad8e72) (w 0x1fc04540af8e0e 0x1c79a402b8056 0x27401240078012 0x13602687ea80ff))) (q (q (w 0x165203fc0a300fd 0x19da045c51b17de 0x13426b40a38272 0x19d4020404d818a) (w 0x180c117820d0372 0x2dd44fc4041850a 0x2c6396822f1936 0x2c6a02bc33b00ad)) (q (w 0x15a059c0110c06 0x15e1178a170e72 0x2d62020c0410519 0x24c7778031064a) (w 0x331c312809b012e 0x60c6bf40b78cfa 0x2e639c82810716 0x189204bc0970c49)))) (q (q (q (w 0x2e9c05340bb88aa 0x18aa04bc0a1012e 0x35846ff40a78126 0x6c43018014817b) (w 0xb8c28e40bf835e 0x5ac03340c18d7a 0x98412f806b004a 0x13c14387d101de)) (q (w 0xab443c404f8102 0x151c02740679202 0x27fc628893a809f 0x15642ad894880d7) (w 0x31636e80808187 0x301c370404f809e 0x1c342ad893a818f 0x27c5b240c998f6))) (q (q (w 0x3a7436e4097812e 0x1b62027c081009e 0x394040409f802e 0x33e39b80cb8002) (w 0x32068c4c5194d 0x33e0408901019e 0xcf403f40d592b6 0x36e71780d481af)) (q (w 0x240406d86d30199 0x21e404e807881b7 0x2a7436c800d1ab2 0x3648080e5019a) (w 0x200426c8037037d 0x203c40687ef00f3 0xe4402485950f1a 0x1c441ab870b0cc6))))) (q (q (q (q (w 0x23a024c4c50e1a 0x164c1de843d0822 0x200440884d70a36 0x217442d88610fde) (w 0x1b7436c84c50092 0x13c4ad892b12d6 0x36c065868d019e 0x2044b98901001a)) (q (w 0x23ec04489028093 0x2a8c4ff408991fe 0x27c403c408f898a 0xe4436e4079898a) (w 0x1e3403c880d0b2a 0x156c4ff807b06ae 0x36006808080f3 0xe4433484850115))) (q (q (w 0x27fc12e870d00f2 0x1e62ad84c506ae 0x164c1de84a9006d 0x135c28d81bf0152) (w 0x2004408843f09b2 0x217442d88610fde 0xde2ad84c500f2 0x11e422087e70955)) (q (w 0x1044400851b077a 0x1b64047885b08ba 0xdc1a8845306a6 0x24ac06a84c50ab6) (w 0x182c065868d009e 0x240436e800d0092 0x2040c2808112e6 0xde0ee846a801b)))) (q (q (q (w 0x2d9a024c1f1001a 0x11f4176404f898a 0x1d445f1843d0c2e 0x303402c85bd19c2) (w 0x20045e283a301a2 0x15a44f887a70f7a 0xc3444c40798476 0x22e0ee81f080f7)) (q (w 0x1e4a024c04903e5 0x1264b68049133e 0x192403f408f8102 0xdb41db409d815e) (w 0x63c79040a98272 0x340418081015f 0x32e36986cf011e 0x20436986cf015d))) (q (q (w 0x1ce45138218815f 0x336006822f0c06 0x22d443c82170241 0x2b144ff40cf9b5a) (w 0x4a41a6895b0ab6 0x33c15b83b9149a 0x23c006822f0e72 0x27dc49586cf0196)) (q (w 0x8bc3018739144e 0x23c05780cd001a 0x184107805e819f 0x289c4fb828d024e) (w 0x3411786030e72 0x1924067807e80bf 0x32c05780cd00be 0x25cc04786cb0d9e))))))) (q (q (q (q (q (q (w 0x1b4c020405f8d96 0x20436781c080c3 0x1ce402f805700c2 0x23c531800d011e) (w 0x293c4fe405f801a 0x17c0068739066e 0xd645c9405f811e 0x146154805080c3)) (q (w 0x1fe00687390139 0x27600687391701 0x1ce404e82e913ed 0x3415b822f001a) (w 0x2760408edb011e 0x289c02089f703d9 0x3411787390c06 0x32e03f808e815f))) (q (q (w 0x45c50b80af0171 0x27f401c80ff1012 0x8bc39c83370586 0x1c406240af801a) (w 0x23c384809d015e 0x3439c80508173 0x2344030887880a3 0x144577807111d2)) (q (w 0x132c04780b9013a 0x17c49e80cb0ad2 0x128404780b90e6e 0xd24028c08f0172) (w 0x2e6028897280c3 0x3439c80570081 0x23441f388788083 0x298c020895b1256)))) (q (q (q (w 0x274030800d116a 0x1b241284041811e 0x1c404080b90082 0x9fc0574041813a) (w 0x10449e4057801a 0x23c02f809d00ae 0x1b2412880808083 0x20c028807112e6)) (q (w 0x274047800d0082 0x10604780410e6e 0xa0a028c6cd1bb2 0x23c39c805106c6) (w 0x371400c4051801a 0x6600683370e72 0x2b400d84750155 0x64006873901ae))) (q (q (w 0x23c00680510562 0x6e36483d28033 0x226446882990db9 0x6604080190082) (w 0x582028ca630091 0x3c543d680590b76 0x1343f587f30f9a 0x1d463483cf09b6)) (q (w 0x1fdc5ab8bc307d2 0x1b3c49e856900f2 0x8ec1e98b39180e 0x24ac47484c500aa) (w 0x10403d8013116a 0x25ac43c80190942 0x21a009c0411132 0x4c0a088d10572))))) (q (q (q (q (w 0x314a009c019001a 0x12ec2fb8aff082e 0x25a4063800d0e76 0x13600c804101a6) (w 0x25ac02684a111d1 0x4c13480710032 0x25ca009c0411132 0x4c45a8bcd0036)) (q (w 0xbac040807f0082 0x144047800d0032 0x122006c081001a 0x20400c800d0e6e) (w 0x1c2009c971001b 0x1b4413540198da2 0x106040801b916a 0x11c21a83f514b5))) (q (q (w 0x2d42868011065a 0x1b646ac85df0976 0x296a023c041116a 0x44196843507ee) (w 0x35642ef84bb016a 0x13ec02088b50db2 0x2d8c04b4011808e 0x440e040478142)) (q (w 0xb3c05940118082 0x440404041845e 0x12633580b68023 0x934125876100f9) (w 0x17142e08d74809b 0x36ac36c8bdf0e1a 0x2c2028c93d12b6 0x1444b9872d0086)))) (q (q (q (w 0x21e44b486d30082 0xa9c301822f0da2 0x25c445a804d179a 0x1b7403880111d3a) (w 0x702008c92b001a 0x1b7403880418da2 0x2008c0810022 0x604080110036)) (q (w 0x463178049007d 0xb2021c00d0ca1 0x3401d402d801a 0x1260068d428077) (w 0xbda006c00d0301 0x224482404d86c6 0x21e4301802680a3 0x3a7403880010382))) (q (q (w 0x22d40628bcd054e 0x27c06280190102 0x924000c0810036 0x405284488033) (w 0x9e12280008037 0x18bc01f8b650d65 0x14c3a182b10152 0x28c0e440538002)) (q (w 0x2ea02ac001085a 0x112400040578cd6 0x12c433786b080b3 0x1860ee81c080bf) (w 0x1b7470980010da6 0xd40e040718da6 0x3400040758002 0x1ca460a80be801b)))))) (q (q (q (q (q (w 0x8c117863f014e 0x2a040928aa68047 0x1fbc51989ef1022 0x2c427884910a6) (w 0x24c01140798abe 0x180c006893d00f2 0x1b74143801b0096 0x25cc0e0807100ea)) (q (w 0x1df2006c28b12b6 0x2184180881113c2 0x1ac432a80c906e6 0x8bc5b1805f01ce) (w 0x304035401b8002 0x212476b885b0f9a 0x2c67f84d10eb6 0x12dc00d8dad007e))) (q (q (w 0x24f42ef818f0996 0x1c400680c30db2 0x112436e8287175a 0x3074495401b8002) (w 0x1fbc5198c590132 0x6c034893d10f2 0xe3436e895b0186 0x64038800d00ea)) (q (w 0x2006c28b12e6 0x36006846b00c2 0x1954713834d0109 0x7043a1842d0536) (w 0x1b74143822f00a6 0x2db2006c00d12e6 0x3c1c0e48281041e 0x18200cc00113be)))) (q (q (q (w 0x347098001001a 0x36009828b0dba 0x4077804904f5 0x6e00686dd00ce) (w 0x37a011c0670db9 0x1a9c48140498b8a 0x2e2c024895d127e 0x212451989ef12e6)) (q (w 0x1b4c36c8e2b109e 0x6e009800d0036 0x400d801f0381 0x1b7200dc00d0046) (w 0x3400d802385b2 0x1b44006c00d01b2 0x40c4819a8037 0x14e367800c8097))) (q (q (w 0x77436e801b1c25 0x3cea02fc0010036 0x15c2198b6313be 0x186000822f0bf2) (w 0x1df409d8ef10049 0x12f4017828103b2 0x44ef822f0d62 0x947238042804b)) (q (w 0x18402585f913be 0x6c02f86dd050e 0x1ac2012c001001a 0x8bc00685f908da) (w 0x960128475004a 0x21244f781f711d1 0xd341cc83010dfa 0x9432a86771c4e))))) (q (q (q (q (w 0x8bc030803f12e6 0x14c006805f0026 0x1b7400d8e130036 0x1b417489de804b) (w 0x43a1822f0bf2 0xa6c23a89de805f 0x6201fc00100aa 0x18c35a86b708ea)) (q (w 0x1d0c017803f002a 0xa1c2fc822f004a 0x400d800d0dba 0x6660386d8801b) (w 0x6c36e8ba903ba 0x6c0898001001a 0x1b4404f800d8dba 0x9600080370037))) (q (q (w 0x36012800d03e1 0x44a012c03503e1 0x3636e800d0036 0x70c006401b8d9a) (w 0x6c7098001006a 0x1b342eb402f8dba 0x36017800d0dba 0x1b74006801b0225)) (q (w 0xda43968e60801b 0x411783211406 0x245c56380de8037 0x20444b986cf1b56) (w 0x1be442788531466 0x1b640c7895b0022 0x3a3c162806d0036 0x40068321006a)))) (q (q (q (w 0x18bc42486f88023 0xc84039805708d2 0xbe00084c5001a 0x2c4b984691091) (w 0x63c00884c5005e 0xd449586d912b6 0xb14036801b1d1e 0x4c000800d0642)) (q (w 0x774368828a8023 0x4400c80010022 0x6600080250023 0xd8c1d881fd0099) (w 0x22c00082c50642 0x4400c800d0076 0x440f840258002 0x34012805d03ba))) (q (q (w 0x1a012c0010032 0x99c1d78065026a 0xda460f8edf03fa 0xb1419083471406) (w 0x4400c80250002 0x155c1b94007801a 0x24c356805b0caa 0x12dc00680470c7e)) (q (w 0x400683010656 0x18bc2ab81f88023 0x12c404d86ad00b6 0xd341ba803116ca) (w 0x34023801105f2 0x256c35380508023 0x44005884913de 0x1dc49e8973005a))))))))) (q (q (q (q (w 0x1c30186d30da2 0x4600380d88017 0x1b440c7400b8016 0x36400580408033) (w 0x7c020400b800e 0x4c00880010016 0x7ec02480448017 0x3242b481110912)) (q (w 0x216c4b9804f00d6 0x1b64001893d0fee 0x25413486d31256 0x1c01484090d1a) (w 0x10400880010016 0x7c00840038022 0x362001c0030002 0xc00386d90032))) (q (q (w 0xe00380230026 0xe00180070309 0x2003c2c30001 0x2eb4000400b8642) (w 0x6677980008027 0x200ec01d0001 0x824000401f9bfe 0x9664e80008047)) (q (w 0x2007c00f0001 0xe4000402980de 0x605e8000805b 0x443688003013d) (w 0xb434c81b68007 0xf41fb8eef002a 0xf7422283cd032a 0xa400086d31762)))) (q (q (q (w 0x1c117800f00b2 0x3400c80030016 0x2c62000c0590c7e 0x319c0d083af004e) (w 0xc1b18d81011a 0x3400380230016 0x600280010042 0x2c00180330049)) (q (w 0x240524005801a 0x8c00584230056 0x6c02c8029003e 0x4c00e800f0a82) (w 0x3564000800d000e 0x242000c6d9002e 0xc03340078006 0x600080098dba))) (q (w 0x4001800508d5 0x1b4400340018012 0x810002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h110 h114 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),Z1783,Z2691⟩,⟨⟨Z501,Z4029,Z501,Z501⟩,(R u123 Z1366 123),(R u7 Z1971 7),Z2847⟩,⟨⟨(R u70 Z676 70),(R (R Z4095 u50 50) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2259,(R u110 Z3198 110)⟩,⟨⟨Z916,Z4159,Z916,Z916⟩,Z1581,Z2420,Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3805,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1193,Z1838,Z2736⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,Z1388,Z2016,Z2897⟩,⟨⟨(R u71 Z729 71),Z4111,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1508,(R Z2302 u61 61),Z3291⟩,⟨Z978,Z1618,Z2468,Z3522⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R Z1875 u5 5),Z2783⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,Z1411,(R Z2061 u72 72),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z784,Z4127,Z784,Z784⟩,Z1528,(R u110 Z2368 110),Z3309⟩,⟨Z1031,(R u1 Z1653 1),Z2595,Z3602⟩⟩,⟨⟨⟨Z453,Z3885,Z453,Z453⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1924 6),Z2817⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,(R u110 Z2161 110),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z856,Z4143,Z856,Z856⟩,Z1553,Z2389,Z3337⟩,⟨(R u70 Z1089 70),(R Z1741 u66 66),Z2652,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),Z1799,(R Z2697 u114 114)⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,Z1376,(R u7 Z1978 7),Z2857⟩,⟨⟨(R u7 Z688 7),Z4099,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2265,Z3211⟩,⟨⟨Z928,Z4163,Z928,Z928⟩,Z1585,Z2430,Z3439⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3823,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1200,Z1844,(R Z2750 u125 125)⟩,⟨⟨Z561,Z4050,Z561,Z561⟩,Z1392,Z2028,Z2904⟩,⟨⟨Z739,Z4115,Z739,Z739⟩,Z1512,(R (R Z2328 u105 105) u125 125),Z3296⟩,⟨Z990,Z1628,(R u110 Z2473 110),Z3566⟩⟩,⟨⟨⟨Z421,Z3873,Z421,Z421⟩,Z1269,Z1889,Z2794⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,Z1415,(R u57 Z2074 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z790 u72 72),Z4131,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1532,(R u110 Z2374 110),Z3314⟩,⟨Z1037,(R u65 Z1673 65),Z2607,Z3616⟩⟩,⟨⟨⟨Z463,Z4017,Z463,Z463⟩,Z1322,(R u70 Z1941 70),Z2829⟩,⟨⟨(R u6 Z638 6),(R (R Z4083 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),(R (R Z2191 u44 44) u59 59),(R u123 Z3086 123)⟩,⟨⟨Z876,(R (R Z4147 u50 50) u114 114),Z876,Z876⟩,Z1564,Z2394,Z3373⟩,⟨(R u70 Z1097 70),Z1746,Z2656,Z3690⟩⟩⟩,⟨⟨⟨⟨Z187,Z3762,Z187,Z187⟩,Z1158,Z1811,Z2704⟩,⟨⟨(R Z525 u67 67),Z4037,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1380,(R u71 Z1994 71),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4103,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,Z2269,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z947 u67 67),Z1593,Z2435,Z3446⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3829,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1210 u72 72),Z1849,Z2755⟩,⟨⟨Z569,Z4054,Z569,Z569⟩,Z1402,Z2043,Z2908⟩,⟨⟨(R Z760 u8 8),Z4119,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1517,(R u110 Z2359 110),Z3301⟩,⟨Z999,Z1635,Z2481,Z3574⟩⟩,⟨⟨⟨Z433,Z3877,Z433,Z433⟩,Z1280,(R Z1900 u69 69),(R Z2804 u114 114)⟩,⟨⟨Z610,(R (R Z4070 u50 50) u114 114),Z610,Z610⟩,Z1419,(R u57 Z2081 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u1 Z808 1),Z4135,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1538,(R u110 Z2379 110),Z3320⟩,⟨Z1048,Z1695,(R Z2618 u59 59),Z3633⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4021,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1344 u59 59),(R u110 (R u70 Z1949 70) 110),Z2836⟩,⟨⟨(R u6 Z650 6),Z4087,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R Z2196 u59 59),Z3097⟩,⟨⟨(R (R Z895 u66 66) u114 114),(R (R Z4151 u50 50) u114 114),(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1570,Z2399,Z3380⟩,⟨(R u70 Z1103 70),Z1763,Z2666,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3787,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1176,Z1830,(R Z2721 u61 61)⟩,⟨⟨Z530,(R (R Z4041 u50 50) u114 114),Z530,Z530⟩,Z1384,(R u71 Z2003 71),Z2890⟩,⟨⟨(R u71 Z721 71),Z4107,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1497,Z2276,(R u123 Z3254 123)⟩,⟨Z952,(R Z1610 u64 64),(R (R Z2460 u44 44) u64 64),Z3488⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3837,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1220 57),Z1858,Z2768⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,Z1407,Z2051,(R u57 Z2926 57)⟩,⟨⟨Z775,Z4123,Z775,Z775⟩,Z1522,(R u110 Z2363 110),Z3305⟩,⟨Z1003,Z1639,(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3881,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1294 u58 58),(R u6 Z1912 6),Z2808⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,Z1423,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u65 Z824 65),Z4139,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,Z2383,Z3328⟩,⟨(R Z1056 u69 69),Z1720,(R u123 Z2638 123),Z3645⟩⟩,⟨⟨⟨Z490,(R (R Z4025 u50 50) u114 114),Z490,Z490⟩,(R Z1348 u59 59),(R u7 Z1962 7),Z2840⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4091,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R Z1477 u89 89) u125 125),Z2252,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4155,Z902,Z902⟩,Z1575,Z2412,Z3386⟩,⟨(R u7 Z1129 7),Z1775,Z2680,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),(R Z1796 u67 67),Z2692⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,(R u123 Z1368 123),(R u7 Z1973 7),Z2853⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4096,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1482,Z2261,(R u110 Z3200 110)⟩,⟨⟨(R Z923 u3 3),Z4160,(R Z923 u3 3),(R Z923 u3 3)⟩,Z1582,Z2422,Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3806,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1194,Z1839,Z2742⟩,⟨⟨Z557,Z4047,Z557,Z557⟩,Z1389,Z2019,Z2898⟩,⟨⟨(R u71 Z730 71),Z4112,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,(R u110 Z2304 110),Z3292⟩,⟨Z979,Z1623,Z2470,Z3524⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3861,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1232 57),Z1881,Z2787⟩,⟨⟨Z580,Z4063,Z580,Z580⟩,Z1412,(R u57 Z2067 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z786 u72 72),Z4128,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1529,(R u110 Z2369 110),Z3310⟩,⟨Z1032,(R u1 Z1656 1),Z2597,Z3613⟩⟩,⟨⟨⟨Z457,Z3886,Z457,Z457⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2820⟩,⟨⟨(R Z630 u69 69),Z4079,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1440,(R (R Z2167 u105 105) u122 122),(R u123 Z3083 123)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4144,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1561,Z2390,Z3339⟩,⟨(R u70 Z1091 70),(R (R Z1742 u66 66) u114 114),Z2653,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1153 71),Z1800,Z2700⟩,⟨⟨Z513,Z4034,Z513,Z513⟩,Z1377,(R u71 Z1988 71),Z2858⟩,⟨⟨(R u7 Z691 7),Z4100,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2266,Z3231⟩,⟨⟨Z929,Z4164,Z929,Z929⟩,Z1586,Z2431,Z3441⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3824,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z1846,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,Z1393,(R Z2034 u8 8),Z2905⟩,⟨⟨Z749,(R (R Z4116 u50 50) u114 114),Z749,Z749⟩,Z1513,(R u110 Z2356 110),Z3298⟩,⟨Z994,Z1629,(R u110 Z2475 110),Z3569⟩⟩,⟨⟨⟨Z424,Z3874,Z424,Z424⟩,Z1270,Z1890,(R Z2800 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4067,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1416,(R u57 Z2076 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z791 u72 72),Z4132,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1533,(R u110 Z2376 110),Z3317⟩,⟨Z1039,(R u65 Z1679 65),Z2610,Z3619⟩⟩,⟨⟨⟨Z466,Z4018,Z466,Z466⟩,Z1325,(R u70 Z1944 70),Z2833⟩,⟨⟨(R u6 Z641 6),Z4084,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),(R u123 Z3087 123)⟩,⟨⟨Z882,(R (R Z4148 u50 50) u114 114),Z882,Z882⟩,Z1565,Z2395,Z3375⟩,⟨(R u70 Z1099 70),Z1751,Z2657,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3763,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1163,(R Z1820 u44 44),Z2706⟩,⟨⟨(R Z526 u67 67),Z4038,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1381,(R u71 Z1999 71),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z714 71),Z4104,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2271,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z949 u67 67),Z1595,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3469⟩⟩,⟨⟨⟨Z368,Z3830,Z368,Z368⟩,(R Z1212 u72 72),Z1850,Z2761⟩,⟨⟨Z570,Z4055,Z570,Z570⟩,Z1404,Z2045,Z2909⟩,⟨⟨Z769,Z4120,Z769,Z769⟩,Z1518,(R u110 Z2360 110),Z3302⟩,⟨Z1000,Z1636,Z2486,Z3575⟩⟩,⟨⟨⟨Z434,Z3878,Z434,Z434⟩,(R Z1291 u58 58),(R Z1901 u69 69),(R Z2805 u114 114)⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,Z1420,(R u57 Z2083 57),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u1 Z811 1),Z4136,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1540,(R u110 Z2380 110),Z3321⟩,⟨(R Z1051 u69 69),Z1698,(R Z2619 u59 59),Z3635⟩⟩,⟨⟨⟨Z474,Z4022,Z474,Z474⟩,(R Z1345 u59 59),(R u70 Z1950 70),Z2837⟩,⟨⟨(R u70 Z661 70),Z4088,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R u123 Z2206 123),Z3098⟩,⟨⟨(R (R Z896 u66 66) u114 114),(R (R Z4152 u50 50) u114 114),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1571,Z2401,Z3382⟩,⟨Z1105,(R Z1769 u3 3),Z2667,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3789,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1181,Z1833,(R Z2722 u61 61)⟩,⟨⟨Z533,Z4042,Z533,Z533⟩,Z1385,(R u71 Z2004 71),Z2891⟩,⟨⟨(R u71 Z723 71),Z4108,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R (R Z2297 u46 46) u61 61),(R u123 Z3255 123)⟩,⟨Z965,(R Z1612 u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3501⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3839,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),Z1860,(R Z2776 u50 50)⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,Z1408,Z2054,(R u57 Z2927 57)⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1523,(R u110 Z2365 110),Z3306⟩,⟨Z1004,(R u1 Z1644 1),(R u57 Z2505 57),Z3589⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3882,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1307,(R u6 Z1915 6),Z2811⟩,⟨⟨Z622,Z4075,Z622,Z622⟩,Z1426,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u65 Z830 65),(R (R Z4140 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2385,Z3331⟩,⟨(R u6 Z1069 6),Z1721,(R u123 Z2640 123),Z3651⟩⟩,⟨⟨⟨Z493,Z4026,Z493,Z493⟩,Z1354,(R u7 Z1965 7),Z2841⟩,⟨⟨(R u70 Z670 70),Z4092,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2254,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z903,Z4156,Z903,Z903⟩,Z1576,Z2416,Z3388⟩,⟨(R u7 Z1130 7),Z1777,Z2681,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3737,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),(R Z1797 u67 67),Z2693⟩,⟨⟨Z506,Z4031,Z506,Z506⟩,(R Z1369 u89 89),(R u7 Z1974 7),Z2854⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4097,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1485,Z2263,(R u110 Z3204 110)⟩,⟨⟨Z925,Z4161,Z925,Z925⟩,Z1583,Z2424,Z3427⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3816,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1196,Z1841,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z559,Z4048,Z559,Z559⟩,Z1390,Z2022,Z2901⟩,⟨⟨(R u71 Z732 71),Z4113,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,(R u110 Z2306 110),Z3294⟩,⟨Z985,Z1626,Z2471,Z3563⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3866,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),Z1884,Z2788⟩,⟨⟨Z590,Z4064,Z590,Z590⟩,Z1413,(R u57 Z2070 57),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z787 u72 72),Z4129,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1530,(R u110 Z2371 110),Z3311⟩,⟨Z1034,(R u1 Z1659 1),Z2600,Z3614⟩⟩,⟨⟨⟨Z459,Z4015,Z459,Z459⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2823⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,(R Z1450 u61 61),Z2170,(R u123 Z3084 123)⟩,⟨⟨Z872,Z4145,Z872,Z872⟩,Z1562,Z2392,Z3341⟩,⟨(R u70 Z1093 70),(R (R Z1744 u66 66) u114 114),Z2654,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3759,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1155 71),Z1803,Z2701⟩,⟨⟨(R Z522 u67 67),Z4035,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1378,(R u71 Z1991 71),Z2859⟩,⟨⟨(R u7 Z697 7),Z4101,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2267,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z931,Z4165,Z931,Z931⟩,Z1587,Z2433,Z3443⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3826,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,Z1847,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z566,Z4052,Z566,Z566⟩,Z1394,Z2038,Z2906⟩,⟨⟨Z755,Z4117,Z755,Z755⟩,Z1514,(R u110 Z2357 110),Z3299⟩,⟨Z996,Z1633,(R u110 Z2476 110),Z3570⟩⟩,⟨⟨⟨Z425,Z3875,Z425,Z425⟩,Z1272,Z1892,(R Z2801 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4068,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,(R u57 Z2078 57),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u1 Z802 1),(R (R Z4133 u50 50) u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R u110 Z2377 110),Z3318⟩,⟨Z1041,(R (R Z1687 u105 105) u113 113),(R Z2615 u59 59),Z3620⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4019,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1330,(R u110 (R u70 Z1946 70) 110),Z2834⟩,⟨⟨(R u6 Z644 6),Z4085,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),(R u123 Z3088 123)⟩,⟨⟨(R Z892 u66 66),(R (R Z4149 u50 50) u114 114),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1566,Z2396,Z3376⟩,⟨(R u70 Z1100 70),Z1754,Z2664,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3784,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1168,(R Z1824 u44 44),Z2713⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,Z1382,(R u71 Z2000 71),Z2886⟩,⟨⟨(R u71 Z717 71),Z4105,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2272,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z950 u67 67),Z1599,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3472⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3833,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1213 u72 72),Z1851,Z2762⟩,⟨⟨Z572,(R (R Z4056 u50 50) u114 114),Z572,Z572⟩,Z1405,Z2048,Z2910⟩,⟨⟨Z771,Z4121,Z771,Z771⟩,Z1519,(R u110 Z2361 110),Z3303⟩,⟨Z1001,Z1637,(R u57 Z2499 57),Z3577⟩⟩,⟨⟨⟨Z437,Z3879,Z437,Z437⟩,(R Z1292 u58 58),(R Z1903 u69 69),Z2806⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,Z1421,Z2117,(R u123 Z3050 123)⟩,⟨⟨Z814,Z4137,Z814,Z814⟩,Z1541,(R u110 Z2381 110),Z3323⟩,⟨(R Z1053 u69 69),Z1704,(R Z2620 u59 59),Z3641⟩⟩,⟨⟨⟨Z478,Z4023,Z478,Z478⟩,(R Z1346 u59 59),(R u110 (R u70 Z1951 70) 110),Z2838⟩,⟨⟨(R u70 Z664 70),Z4089,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1475 u89 89),(R u123 Z2216 123),(R Z3104 u122 122)⟩,⟨⟨Z898,Z4153,Z898,Z898⟩,Z1572,Z2410,Z3384⟩,⟨Z1110,Z1773,Z2678,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3792,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1190,Z1836,(R Z2726 u61 61)⟩,⟨⟨(R Z551 u44 44),Z4044,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1386,Z2005,Z2892⟩,⟨⟨(R u71 Z726 71),Z4109,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R (R Z2299 u46 46) u61 61),(R u123 Z3256 123)⟩,⟨Z966,Z1615,(R u110 Z2463 110),Z3512⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3840,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),Z1866,Z2781⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,Z1409,(R Z2059 u72 72),(R u57 Z2928 57)⟩,⟨⟨Z778,(R (R Z4125 u50 50) u114 114),Z778,Z778⟩,Z1525,(R u110 Z2366 110),Z3307⟩,⟨Z1009,(R u1 Z1647 1),(R u57 Z2506 57),Z3591⟩⟩,⟨⟨⟨Z450,Z3883,Z450,Z450⟩,Z1312,(R u6 Z1918 6),Z2814⟩,⟨⟨Z625,Z4076,Z625,Z625⟩,Z1428,(R (R Z2142 u46 46) u58 58),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4141,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,Z2386,Z3333⟩,⟨(R u6 Z1077 6),Z1724,(R Z2643 u113 113),Z3654⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4027,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u123 Z1357 123),(R u7 Z1967 7),Z2845⟩,⟨⟨(R u70 Z673 70),Z4093,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1479 u89 89) u125 125),Z2255,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z907,Z4157,Z907,Z907⟩,Z1578,Z2418,Z3390⟩,⟨(R u71 Z1139 71),Z1778,Z2683,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1150 71),(R Z1798 u67 67),(R Z2696 u114 114)⟩,⟨⟨Z507,Z4032,Z507,Z507⟩,Z1375,(R u7 Z1977 7),Z2855⟩,⟨⟨Z686,Z4098,Z686,Z686⟩,Z1486,Z2264,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z926,Z4162,Z926,Z926⟩,Z1584,Z2429,Z3437⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3817,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1198,Z1843,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z560,Z4049,Z560,Z560⟩,Z1391,Z2025,Z2903⟩,⟨⟨Z735,Z4114,Z735,Z735⟩,Z1511,(R u110 Z2311 110),Z3295⟩,⟨Z989,Z1627,(R u110 Z2472 110),Z3564⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3868,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1235 57),Z1886,Z2793⟩,⟨⟨Z596,Z4065,Z596,Z596⟩,Z1414,(R u57 Z2072 57),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z789 u72 72),Z4130,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1531,(R u110 Z2372 110),Z3313⟩,⟨Z1035,(R u65 Z1670 65),Z2606,Z3615⟩⟩,⟨⟨⟨Z460,Z4016,Z460,Z460⟩,(R Z1321 u122 122),(R u110 (R u70 Z1940 70) 110),Z2824⟩,⟨⟨(R u6 Z635 6),Z4082,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2183,(R u123 Z3085 123)⟩,⟨⟨Z873,Z4146,Z873,Z873⟩,Z1563,Z2393,Z3372⟩,⟨(R u70 Z1095 70),(R (R Z1745 u66 66) u114 114),Z2655,Z3689⟩⟩⟩,⟨⟨⟨⟨Z161,Z3760,Z161,Z161⟩,(R u71 Z1156 71),Z1805,Z2703⟩,⟨⟨(R Z524 u67 67),Z4036,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1379,(R u71 Z1993 71),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z701 7),Z4102,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2268,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z935,Z4167,Z935,Z935⟩,Z1588,Z2434,Z3445⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3827,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,Z1848,Z2753⟩,⟨⟨Z567,Z4053,Z567,Z567⟩,Z1395,Z2042,Z2907⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1516,(R u110 Z2358 110),Z3300⟩,⟨Z998,Z1634,Z2479,Z3572⟩⟩,⟨⟨⟨Z431,Z3876,Z431,Z431⟩,Z1275,Z1895,(R Z2802 u114 114)⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,Z1418,(R u57 Z2080 57),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u1 Z806 1),Z4134,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1535,(R u110 Z2378 110),Z3319⟩,⟨Z1045,Z1693,(R Z2616 u59 59),Z3632⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4020,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1336,(R u70 Z1947 70),Z2835⟩,⟨⟨(R u6 Z647 6),Z4086,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R (R Z2195 u44 44) u59 59),Z3096⟩,⟨⟨(R (R Z894 u66 66) u114 114),(R (R Z4150 u50 50) u114 114),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1569,Z2398,Z3378⟩,⟨(R u70 Z1102 70),Z1760,Z2665,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3786,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1174,Z1828,Z2719⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,Z1383,(R u71 Z2002 71),Z2889⟩,⟨⟨(R u71 Z720 71),(R (R Z4106 u50 50) u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2273,(R u123 Z3243 123)⟩,⟨Z951,(R Z1609 u64 64),(R (R Z2459 u46 46) u64 64),Z3485⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3835,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1214 u72 72),Z1852,Z2767⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,Z1406,Z2049,Z2911⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,Z1520,(R u110 Z2362 110),Z3304⟩,⟨Z1002,Z1638,(R u57 Z2502 57),Z3578⟩⟩,⟨⟨⟨Z440,Z3880,Z440,Z440⟩,(R Z1293 u58 58),(R u6 Z1909 6),Z2807⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1422,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3052⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2382,Z3327⟩,⟨(R Z1054 u69 69),(R (R Z1716 u2 2) u50 50),(R u123 Z2625 123),Z3642⟩⟩,⟨⟨⟨Z484,Z4024,Z484,Z484⟩,(R Z1347 u59 59),Z1958,Z2839⟩,⟨⟨(R u70 Z667 70),Z4090,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),Z3158⟩,⟨⟨Z900,Z4154,Z900,Z900⟩,Z1573,Z2411,Z3385⟩,⟨(R u7 Z1126 7),Z1774,Z2679,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1191,Z1837,Z2729⟩,⟨⟨(R Z552 u44 44),Z4045,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1387,Z2011,Z2896⟩,⟨⟨(R u71 Z727 71),Z4110,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1502,(R (R Z2301 u46 46) u61 61),(R Z3261 u125 125)⟩,⟨Z976,Z1616,Z2466,Z3519⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3841,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1229 57),(R Z1874 u5 5),Z2782⟩,⟨⟨Z578,Z4061,Z578,Z578⟩,Z1410,(R Z2060 u72 72),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,Z1526,(R u110 Z2367 110),Z3308⟩,⟨(R Z1027 u5 5),(R u1 Z1650 1),Z2594,Z3593⟩⟩,⟨⟨⟨Z451,Z3884,Z451,Z451⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1921 6),Z2815⟩,⟨⟨(R Z627 u69 69),Z4077,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1430,(R u110 Z2154 110),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z847,Z4142,Z847,Z847⟩,Z1552,Z2388,Z3335⟩,⟨(R u70 Z1086 70),Z1730,Z2647,Z3656⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4028,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1365,(R u7 Z1968 7),Z2846⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4094,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R (R Z1480 u89 89) u125 125),Z2258,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z913,Z4158,Z913,Z913⟩,Z1579,Z2419,Z3412⟩,⟨(R u71 Z1142 71),Z1780,Z2690,Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
