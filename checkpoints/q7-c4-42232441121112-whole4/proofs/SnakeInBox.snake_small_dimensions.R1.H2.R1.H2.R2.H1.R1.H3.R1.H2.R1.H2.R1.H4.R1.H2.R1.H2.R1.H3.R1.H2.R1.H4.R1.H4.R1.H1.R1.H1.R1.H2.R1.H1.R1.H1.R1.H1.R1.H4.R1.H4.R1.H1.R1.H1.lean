import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2264265 : Store4 := (node (node (node (node (node (lf 286739) (lf 279256166205636634) (lf 1071986469458493610) (lf 286739)) (node (lf 7969822190145161576584) (lf 1468229558850871362) (lf 679987) (lf 7969822190145161576584)) (node (lf 303139) (lf 14027448519) (lf 3227973) (lf 303139)) (node (lf 15906349229) (lf 14832853149) (lf 15906349229) (lf 15906349229))) (node (node (lf 630829) (lf 69823216705583) (lf 69826572574827) (lf 630829)) (node (lf 837756402579759250) (lf 128106595147973) (lf 141304291786976) (lf 837756402579759250)) (node (lf 10847144907794660253730) (lf 132506252353737) (lf 3342701) (lf 10847144907794660253730)) (node (lf 16040583343) (lf 1153045214430691536) (lf 16040583343) (lf 16040583343))) (node (node (lf 3422773267) (lf 140200551866551) (lf 132507192090831) (lf 3422773267)) (node (lf 14832607389) (lf 129207314784459) (lf 3162383) (lf 14832607389)) (node (lf 252227970163572744) (lf 1843417) (lf 128658296356966) (lf 252227970163572744)) (node (lf 3691405347) (lf 6577225764) (lf 3691405347) (lf 3691405347))) (node (node (lf 10268893331) (lf 5570617411) (lf 62129789829200) (lf 10268893331)) (node (lf 1318945) (lf 15906480331) (lf 3227943) (lf 1318945)) (node (lf 129205167022243) (lf 423388948615282714) (lf 129205167022243) (lf 129205167022243)) (node (lf 855785096552431766) (lf 132506789159081) (lf 855785096552431766) (lf 855785096552431766)))) (node (node (node (lf 1597587) (lf 104466222637210) (lf 7584194667) (lf 1597587)) (node (lf 50031738707987) (lf 127007486189767) (lf 8523726942) (lf 50031738707987)) (node (lf 368677) (lf 1712209) (lf 3342663) (lf 368677)) (node (lf 4228259887) (lf 69825498701915) (lf 4228259887) (lf 4228259887))) (node (node (lf 1679533) (lf 11732412989545260630046) (lf 62129856897071) (lf 1679533)) (node (lf 6241361947) (lf 128107668906121) (lf 3219847) (lf 6241361947)) (node (lf 127004935774371) (lf 6107586579) (lf 3252619) (lf 127004935774371)) (node (lf 1369121227842879528) (lf 9445746396616225063072) (lf 1369121227842879528) (lf 1369121227842879528))) (node (node (lf 10403111059) (lf 140200551833759) (lf 132507192058031) (lf 10403111059)) (node (lf 6375612447) (lf 1053955576194228418) (lf 3293455) (lf 6375612447)) (node (lf 8560118009301034123428) (lf 15101272217) (lf 2080894) (lf 8560118009301034123428)) (node (lf 32989107339284) (lf 60480052543558) (lf 32989107339284) (lf 32989107339284))) (node (node (lf 10671546515) (lf 1613893) (lf 141303419363561) (lf 10671546515)) (node (lf 1297089471455674396) (lf 15906611405) (lf 3244331) (lf 1297089471455674396)) (node (lf 3288703019) (lf 121510733373595) (lf 3288703019) (lf 3288703019)) (node (lf 466985) (lf 131957033337000) (lf 466985) (lf 466985)))) (node (node (node (lf 40134926082057) (lf 4094124077) (lf 7584194605) (lf 40134926082057)) (node (lf 120407194837147) (lf 15503843527) (lf 17181958382) (lf 120407194837147)) (node (lf 30239321546787) (lf 62127843418185) (lf 3293515) (lf 30239321546787)) (node (lf 7449468971) (lf 69825364451407) (lf 7449468971) (lf 7449468971))) (node (node (lf 1695903) (lf 17114325179) (lf 61030076833871) (lf 1695903)) (node (lf 6241361941) (lf 58829979623499) (lf 3350935) (lf 6241361941)) (node (lf 127005338427555) (lf 1777861) (lf 102265856147496) (lf 127005338427555)) (node (lf 11879686313) (lf 811043) (lf 11879686313) (lf 11879686313))) (node (node (lf 1946361877) (lf 855787295642878112) (lf 131407411994831) (lf 1946361877)) (node (lf 4228112407) (lf 6241787981) (lf 3211543) (lf 4228112407)) (node (lf 10994520702001000833058) (lf 14564270233) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 34638307581975) (lf 131407143297191) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 18143619768341) (lf 1459208065542299714) (lf 9445818464107210014928) (lf 18143619768341)) (node (lf 2617548835) (lf 6376005711) (lf 3244337) (lf 2617548835)) (node (lf 4094042157) (lf 14698496154) (lf 4094042157) (lf 4094042157)) (node (lf 12416639129) (lf 495455339820105802) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 13423018121) (lf 12685107357) (lf 130307833036972) (lf 13423018121)) (node (lf 102815008776339) (lf 43985364631620) (lf 17114710206) (lf 102815008776339)) (node (lf 56628003266595) (lf 132505178595529) (lf 3244381) (lf 56628003266595)) (node (lf 12819226795) (lf 53332622934048) (lf 12819226795) (lf 12819226795))) (node (node (lf 1812111379) (lf 17114325167) (lf 69826438291503) (lf 1812111379)) (node (lf 14832345243) (lf 12175328513094859710530) (lf 3244301) (lf 14832345243)) (node (lf 1384489) (lf 1769670) (lf 1523770) (lf 1384489)) (node (lf 483379) (lf 7181459523) (lf 483379) (lf 483379))) (node (node (lf 1237015) (lf 1153025970560958624) (lf 140203773452495) (lf 1237015)) (node (lf 10805829783) (lf 7315628109) (lf 3244315) (lf 10805829783)) (node (lf 129204227498147) (lf 51133398278219) (lf 129204227498147) (lf 129204227498147)) (node (lf 105015642742935) (lf 130857387475110) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 252219172996694024) (lf 1630279) (lf 9445818464106941382832) (lf 252219172996694024)) (node (lf 11476983971) (lf 6375989319) (lf 3277119) (lf 11476983971)) (node (lf 12684992683) (lf 1567303803656044572) (lf 12684992683) (lf 12684992683)) (node (lf 34638710399019) (lf 131407546245323) (lf 34638710399019) (lf 34638710399019))))) (node (node (node (node (lf 548899) (lf 270248416591036442) (lf 129758144315562) (lf 548899)) (node (lf 7969822190145161560200) (lf 13490512067) (lf 6577340466) (lf 7969822190145161560200)) (node (lf 3020234789) (lf 13893198023) (lf 3342661) (lf 3020234789)) (node (lf 8707709976289488486564) (lf 15101305037) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 147339658756124) (lf 69823216705567) (lf 62129856929871) (lf 147339658756124)) (node (lf 981871590655615122) (lf 128107668906183) (lf 3162371) (lf 981871590655615122)) (node (lf 10847144912193109418018) (lf 1080978823360118984) (lf 3285391) (lf 10847144912193109418018)) (node (lf 1450033) (lf 1013430876934635680) (lf 1450033) (lf 1450033))) (node (node (lf 5570256915) (lf 140200551866543) (lf 132507192090799) (lf 5570256915)) (node (lf 1302559) (lf 129206509461699) (lf 3211535) (lf 1302559)) (node (lf 128104447402149) (lf 1777865) (lf 1884262) (lf 128104447402149)) (node (lf 3422855189) (lf 7248314404) (lf 3422855189) (lf 3422855189))) (node (node (lf 10671562903) (lf 13624713411) (lf 62129789829168) (lf 10671562903)) (node (lf 53328528793625) (lf 15906513101) (lf 3309863) (lf 53328528793625)) (node (lf 837765199746654370) (lf 423388948615217178) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 104465886920854) (lf 131957033582792) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 1597603) (lf 103366643761306) (lf 7315742797) (lf 1597603)) (node (lf 10404224882845128286226) (lf 15503794375) (lf 8523726910) (lf 10404224882845128286226)) (node (lf 95119098552483) (lf 53331750412365) (lf 3162443) (lf 95119098552483)) (node (lf 7449485359) (lf 53332690034719) (lf 7449485359) (lf 7449485359))) (node (node (lf 13691617436) (lf 12819325111) (lf 69826572574799) (lf 13691617436)) (node (lf 2214830101) (lf 8560262142083443769540) (lf 3227907) (lf 2214830101)) (node (lf 100617059377319) (lf 1522266157645053970) (lf 3187075) (lf 100617059377319)) (node (lf 1369155862660497452) (lf 843875) (lf 1369155862660497452) (lf 1369155862660497452))) (node (node (lf 84672462880915) (lf 17248542905) (lf 140203907735759) (lf 84672462880915)) (node (lf 2080595991) (lf 5167996997) (lf 3326223) (lf 2080595991)) (node (lf 8560081976655523119240) (lf 14564270233) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 30789681315860) (lf 60480052543526) (lf 30789681315860) (lf 30789681315860))) (node (node (lf 12282159251) (lf 4899512387) (lf 132507192074449) (lf 12282159251)) (node (lf 15100813471) (lf 8707854109071898132676) (lf 3309867) (lf 15100813471)) (node (lf 3020251173) (lf 14765744330) (lf 3020251173) (lf 3020251173)) (node (lf 466969) (lf 1925227) (lf 466969) (lf 466969)))) (node (node (node (lf 145140366901257) (lf 4094124061) (lf 13429734148749316948012) (lf 145140366901257)) (node (lf 102814874558611) (lf 1035941177416278210) (lf 140754603065534) (lf 102814874558611)) (node (lf 56627600613411) (lf 62128917192781) (lf 3342667) (lf 56627600613411)) (node (lf 4228243495) (lf 69825364451359) (lf 4228243495) (lf 4228243495))) (node (node (lf 1695919) (lf 12819292335) (lf 69826438324303) (lf 1695919)) (node (lf 6241624093) (lf 58829979639883) (lf 3227913) (lf 6241624093)) (node (lf 127005875298467) (lf 1810629) (lf 1376296) (lf 127005875298467)) (node (lf 16174686381) (lf 7181492323) (lf 16174686381) (lf 16174686381))) (node (node (lf 1243008891927830546) (lf 1153025970829459632) (lf 131407411994799) (lf 1243008891927830546)) (node (lf 6375596055) (lf 7315529805) (lf 3227927) (lf 6375596055)) (node (lf 10994736874783114616866) (lf 123709622395033) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 279253966913945638) (lf 130857454854342) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 18143619751945) (lf 13758931139) (lf 9445818464107210014896) (lf 18143619751945)) (node (lf 2885984291) (lf 7449747535) (lf 3309873) (lf 2885984291)) (node (lf 7315267629) (lf 1810525) (lf 7315267629) (lf 7315267629)) (node (lf 101717107875993) (lf 495455339820105770) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 13423149193) (lf 103916332482716) (lf 131957301805228) (lf 13423149193)) (node (lf 120407194820755) (lf 360328107062231048) (lf 17249067249) (lf 120407194820755)) (node (lf 56628540137507) (lf 132506252353743) (lf 3277149) (lf 56628540137507)) (node (lf 16040452267) (lf 436900847076114464) (lf 16040452267) (lf 16040452267))) (node (node (lf 5570207763) (lf 17114325151) (lf 110620845065368920025317422) (lf 5570207763)) (node (lf 10805813397) (lf 129206509478091) (lf 3260685) (lf 10805813397)) (node (lf 252227970163589156) (lf 1769622) (lf 1638472) (lf 252227970163589156)) (node (lf 417827) (lf 7315677221) (lf 417827) (lf 417827))) (node (node (lf 30238247673875) (lf 4765294659) (lf 140203773452463) (lf 30238247673875)) (node (lf 10671579287) (lf 14027432139) (lf 3277083) (lf 10671579287)) (node (lf 129205167038635) (lf 51133398278171) (lf 129205167038635) (lf 129205167038635)) (node (lf 104465954168998) (lf 132506789404873) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 252219172996677640) (lf 56629748359235) (lf 9445818463007429755056) (lf 252219172996677640)) (node (lf 93469629776035) (lf 7449731143) (lf 3350935) (lf 93469629776035)) (node (lf 15906218155) (lf 1567305453124812828) (lf 15906218155) (lf 15906218155)) (node (lf 34638710399003) (lf 130307900137643) (lf 34638710399003) (lf 34638710399003))))) (node (node (node (node (lf 141841429446674) (lf 279255615845777434) (lf 130857655943338) (lf 141841429446674)) (node (lf 1269787) (lf 127007083520195) (lf 2089087) (lf 1269787)) (node (lf 3020234789) (lf 16040714443) (lf 3211591) (lf 3020234789)) (node (lf 3288719403) (lf 15101304989) (lf 3288719403) (lf 3288719403))) (node (node (lf 1417373) (lf 69823216672815) (lf 69826572574823) (lf 1417373)) (node (lf 1946378261) (lf 128106595147913) (lf 3187075) (lf 1946378261)) (node (lf 96218610196643) (lf 1080987069898670284) (lf 3309935) (lf 96218610196643)) (node (lf 62125695688745) (lf 1153045214430691488) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 10134659219) (lf 140200551866527) (lf 140203907735783) (lf 10134659219)) (node (lf 2214846487) (lf 129207314800843) (lf 3244303) (lf 2214846487)) (node (lf 128105521160357) (lf 1777817) (lf 1917034) (lf 128105521160357)) (node (lf 4093943829) (lf 1892455) (lf 4093943829) (lf 4093943829))) (node (node (lf 12282175639) (lf 13624729795) (lf 62129789599792) (lf 12282175639)) (node (lf 53328528777241) (lf 14832738501) (lf 3162411) (lf 53328528777241)) (node (lf 1053937981860438178) (lf 414381199000682522) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 466999) (lf 131957033582760) (lf 466999) (lf 466999)))) (node (node (node (lf 13020446866) (lf 104466155389082) (lf 7315742765) (lf 13020446866)) (node (lf 10404368998033204142098) (lf 13893165251) (lf 8523595838) (lf 10404368998033204142098)) (node (lf 11275640994) (lf 62128917192783) (lf 3195211) (lf 11275640994)) (node (lf 3154468903) (lf 69825498701903) (lf 3154468903) (lf 3154468903))) (node (node (lf 148439304618014) (lf 12819325103) (lf 69826572574767) (lf 148439304618014)) (node (lf 4093911069) (lf 8560262142083443769480) (lf 3293443) (lf 4093911069)) (node (lf 127005338443943) (lf 1810649) (lf 3219847) (lf 127005338443943)) (node (lf 1369155862660481064) (lf 876643) (lf 1369155862660481064) (lf 1369155862660481064))) (node (node (lf 1220629) (lf 17248542897) (lf 140203907735727) (lf 1220629)) (node (lf 4228112411) (lf 6241755211) (lf 3227925) (lf 4228112411)) (node (lf 8560118009301034123400) (lf 15101272265) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 32989107224596) (lf 56631426072614) (lf 32989107224596) (lf 32989107224596))) (node (node (lf 12282224791) (lf 5167947843) (lf 132507192074417) (lf 12282224791)) (node (lf 15100813469) (lf 1695823) (lf 3178801) (lf 15100813469)) (node (lf 4094009387) (lf 14765744282) (lf 4094009387) (lf 4094009387)) (node (lf 3825541145) (lf 61030211084363) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 145140367032329) (lf 1423171021246398492) (lf 132507057873101) (lf 145140367032329)) (node (lf 120407060603027) (lf 1646665) (lf 17181958334) (lf 120407060603027)) (node (lf 56628003282983) (lf 62128917192777) (lf 3277139) (lf 56628003282983)) (node (lf 7449468967) (lf 1843297) (lf 7449468967) (lf 7449468967))) (node (node (lf 13825851550) (lf 12819292319) (lf 69826438324271) (lf 13825851550)) (node (lf 10537361557) (lf 58829979607107) (lf 3178765) (lf 10537361557)) (node (lf 127005875364007) (lf 1810581) (lf 1490998) (lf 127005875364007)) (node (lf 16174686377) (lf 6913024067) (lf 16174686377) (lf 16174686377))) (node (node (lf 10537345173) (lf 1153025970829459616) (lf 140203773485263) (lf 10537345173)) (node (lf 6375858207) (lf 6241755205) (lf 3277079) (lf 6375858207)) (node (lf 10994736881380318609451) (lf 1794139) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 279253966913945622) (lf 130857454854310) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 252219172996694036) (lf 13758963909) (lf 8892402629997261095088) (lf 252219172996694036)) (node (lf 2886000675) (lf 6375989323) (lf 3277117) (lf 2886000675)) (node (lf 4094009381) (lf 53332555817037) (lf 4094009381) (lf 4094009381)) (node (lf 12416524441) (lf 486447590205374506) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 368669) (lf 1564735) (lf 1957999) (lf 368669)) (node (lf 120409073901723) (lf 43985364631560) (lf 17249067233) (lf 120409073901723)) (node (lf 56628540203047) (lf 132505178579145) (lf 3342685) (lf 56628540203047)) (node (lf 12819226791) (lf 53332622835744) (lf 12819226791) (lf 12819226791))) (node (node (lf 1812127763) (lf 105015911309487) (lf 132507192090855) (lf 1812127763)) (node (lf 12684894365) (lf 120410282221763) (lf 3293453) (lf 12684894365)) (node (lf 252224121671548936) (lf 14497136790) (lf 1785946) (lf 252224121671548936)) (node (lf 417811) (lf 7248560196) (lf 417811) (lf 417811))) (node (node (lf 1252017190694215698) (lf 5033730115) (lf 8855513644349823500462) (lf 1252017190694215698)) (node (lf 12819095707) (lf 13758980293) (lf 3277089) (lf 12819095707)) (node (lf 129204361715875) (lf 52232909905995) (lf 129204361715875) (lf 129204361715875)) (node (lf 104465954168982) (lf 132506789404841) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 88520954929301) (lf 56630151028807) (lf 811091) (lf 88520954929301)) (node (lf 1351717) (lf 7449862223) (lf 3178821) (lf 1351717)) (node (lf 12685025453) (lf 15101305051) (lf 12685025453) (lf 12685025453)) (node (lf 34638576115755) (lf 130857723322570) (lf 34638576115755) (lf 34638576115755))))) (node (node (node (node (lf 1335443) (lf 104466222637226) (lf 1941613) (lf 1335443)) (node (lf 50031738724379) (lf 13893181639) (lf 69826438225983) (lf 50031738724379)) (node (lf 335909) (lf 16040714439) (lf 3227975) (lf 335909)) (node (lf 3288719399) (lf 53332690034767) (lf 3288719399) (lf 3288719399))) (node (node (lf 1679517) (lf 69823216672799) (lf 62129856897103) (lf 1679517)) (node (lf 4093878299) (lf 128107668906181) (lf 3195139) (lf 4093878299)) (node (lf 100616656707747) (lf 6107586627) (lf 3342703) (lf 100616656707747)) (node (lf 62125695672361) (lf 1153045214430625952) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 10403094675) (lf 140200551833775) (lf 132507192058063) (lf 10403094675)) (node (lf 4228128799) (lf 129207314768067) (lf 3260687) (lf 4228128799)) (node (lf 6789194545579406164104) (lf 15101272265) (lf 1966192) (lf 6789194545579406164104)) (node (lf 32989107339300) (lf 61029808136231) (lf 32989107339300) (lf 32989107339300))) (node (node (lf 100615985488019) (lf 111063963566275) (lf 62129655382064) (lf 100615985488019)) (node (lf 1297054836638056472) (lf 15906480325) (lf 3195179) (lf 1297054836638056472)) (node (lf 1417261) (lf 423388398255423514) (lf 1417261) (lf 1417261)) (node (lf 3825541145) (lf 128108541313192) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 1122313) (lf 1548349) (lf 7584194637) (lf 1122313)) (node (lf 102815008792731) (lf 15503777987) (lf 141304358887615) (lf 102815008792731)) (node (lf 1368103) (lf 53331750395977) (lf 3244363) (lf 1368103)) (node (lf 4228243499) (lf 69825498701855) (lf 4228243499) (lf 4228243499))) (node (node (lf 1433759) (lf 12819325087) (lf 69826438324327) (lf 1433759)) (node (lf 4093878293) (lf 8560262142083443753096) (lf 3326211) (lf 4093878293)) (node (lf 127005875314855) (lf 14832836757) (lf 1245208) (lf 127005875314855)) (node (lf 16174686383) (lf 811075) (lf 16174686383) (lf 16174686383))) (node (node (lf 1677893651) (lf 17248526521) (lf 140203773485287) (lf 1677893651)) (node (lf 6375596059) (lf 7315497035) (lf 3277077) (lf 6375596059)) (node (lf 1400875) (lf 15101272217) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 131407277777095) (lf 1499191) (lf 1499191))) (node (node (lf 819742003801809042) (lf 5167980613) (lf 132507191877809) (lf 819742003801809042)) (node (lf 15100813465) (lf 5436465227) (lf 3211569) (lf 15100813465)) (node (lf 3288703013) (lf 120960977551514) (lf 3288703013) (lf 3288703013)) (node (lf 12416639145) (lf 61030076801067) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 11275534473) (lf 12685107373) (lf 132507057873069) (lf 11275534473)) (node (lf 120409073885339) (lf 44535120453641) (lf 140754603065534) (lf 120409073885339)) (node (lf 56628540153895) (lf 123709085573321) (lf 3342675) (lf 56628540153895)) (node (lf 7449600047) (lf 53332622934096) (lf 7449600047) (lf 7449600047))) (node (node (lf 1204243) (lf 17114325175) (lf 69826438291535) (lf 1204243)) (node (lf 12684861595) (lf 12175256455500821782594) (lf 3195149) (lf 12684861595)) (node (lf 1035927981531652258) (lf 120960776175764) (lf 126456320278586) (lf 1035927981531652258)) (node (lf 450611) (lf 6913024035) (lf 450611) (lf 450611))) (node (node (lf 85772108734610) (lf 1153025970829394080) (lf 140203773485231) (lf 85772108734610)) (node (lf 10805829787) (lf 7315497029) (lf 3195163) (lf 10805829787)) (node (lf 129204361732267) (lf 52233044189267) (lf 129204361732267) (lf 129204361732267)) (node (lf 252231819058266134) (lf 127558852591782) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 252215324504653832) (lf 112163609419970) (lf 9445818464107209818288) (lf 252215324504653832)) (node (lf 3615787041520735256611) (lf 7449731147) (lf 3309885) (lf 3615787041520735256611)) (node (lf 7315365933) (lf 53332555816989) (lf 7315365933) (lf 7315365933)) (node (lf 1531963) (lf 495454789460115498) (lf 1531963) (lf 1531963)))) (node (node (node (lf 630813) (lf 69823216705591) (lf 62129856929895) (lf 630813)) (node (lf 120409073868947) (lf 43985364615176) (lf 17248952545) (lf 120409073868947)) (node (lf 10846928735012546469922) (lf 132506252353741) (lf 3318163) (lf 10846928735012546469922)) (node (lf 16040452263) (lf 53332488618016) (lf 16040452263) (lf 16040452263))) (node (node (lf 5570224147) (lf 105015911309471) (lf 140203907735787) (lf 5570224147)) (node (lf 14832345237) (lf 129206375243971) (lf 3326221) (lf 14832345237)) (node (lf 252227970163589128) (lf 1622166) (lf 1835104) (lf 252227970163589128)) (node (lf 3959873587) (lf 7248560164) (lf 3959873587) (lf 3959873587))) (node (node (lf 1252030385236402194) (lf 5570601027) (lf 1974385) (lf 1252030385236402194)) (node (lf 12819095703) (lf 14832738507) (lf 3211559) (lf 12819095703)) (node (lf 129205167055019) (lf 423388948615282762) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 128108608430249) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7969822190145161576596) (lf 1468216364308684866) (lf 811059) (lf 7969822190145161576596)) (node (lf 2751766563) (lf 14027448523) (lf 3195205) (lf 2751766563)) (node (lf 12684992677) (lf 14832853197) (lf 12684992677) (lf 12684992677)) (node (lf 279256166205636650) (lf 130857723322538) (lf 279256166205636650) (lf 279256166205636650))))))
set_option maxRecDepth 65536 in
private def p2264265 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb22a5c26307f9 0x14b4261454d8986 0x153e002802d094e 0xce22a8c11b023a) (w 0x87c24545538516 0x155e162836a8aab 0x8c251852b0969 0x128c0024559800a)) (q (w 0x12de25484b68947 0x130e261855b8046 0xaa2aec0fd01f5 0xffc202818105c2) (w 0x157e04f836c85c3 0xd22b0c2690781 0x10241f945638342 0xc1c01a4565875a))) (q (q (w 0xc1c2b1456788b6 0x142c29584fc860f 0x6160c281508a17 0x12a425383af0009) (w 0x158e1d583be8953 0x141a2b4c3430679 0x11f41e045078a52 0x15a614585688ad7)) (q (w 0xf02270c52909c1 0x9f41e4456d8756 0x15be13c83d684fb 0xdb22b8c4250915) (w 0xd0419d457386fa 0x15de1c4848c8aeb 0x124a2bcc12f03bd 0xb141b84493888a)))) (q (q (q (w 0x135e29684d68af7 0x15f624682fd0915 0xd2179c2f30911 0xa2c1e9419d833a) (w 0x160611581dc8aff 0xf222c1c3ab0799 0x161e21285858756 0x72a2c4c4370911)) (q (w 0xc541ce458b836e 0xb425884ca8b1b 0xbc617882f28963 0x13e214dc2790535) (w 0xb411484c70a46 0xbce1a2833c8453 0x125219ec28907a5 0x113424b44cb846e))) (q (q (w 0x37c12b44978472 0x4403d40d981b2 0x7bc0ed407b83ce 0x112409883d489f3) (w 0x132428f85248263 0x128a2c7c02d0876 0x12d401144a3894a 0x12d61ef83d2894b)) (q (w 0x7222c8c059067d 0xb3c15b459380a2 0x7521fbc3f707e6 0x130c0164595836e) (w 0x129e29684a68987 0xeb42cbc4090779 0x166e13783bc8b33 0x11822cec42f0795))))) (q (q (q (q (w 0x10bc1e4459f862a 0x168e1d683be8b43 0xf222d2c4210911 0x41c0e545a7883a) (w 0x16ae03280808b53 0x20603281f10101 0xf2a2d6c315072d 0x109424445af822e)) (q (w 0x16ce08385628b63 0x169a179c06505e5 0xecc1e445a784f2 0x1640ea45b5883e) (w 0x16e610f848c8b6f 0x39a2ddc42f0911 0xb4263852309ba 0x1316262802c81cf))) (q (q (w 0x4f22dec4090b45 0x4a41ea45bf8022 0x16de2db833a8b83 0x12422e1c44f0921) (w 0xd0c2a945c58936 0x17260dc81c68b8f 0x1262222c4450b89 0x98c16445cb8462)) (q (w 0x130629584c08b9b 0x15061d583ad0a81 0x8022e7c13303c5 0x13e22e8c1bf043e) (w 0x2dc17045d3825e 0xf2a170c20d040e 0xc8423c45d58756 0xb0c1334479893e)))) (q (q (q (w 0xce413c85868baf 0x176e0b082068bb3 0x16ea2eec3890911 0x16440eb45bb8712) (w 0x177e22784988b23 0x13fa2f0c0f9040d 0x14a428044ff8a5a 0x178e130827e8a03)) (q (w 0x17961d583c90906 0x6a401184b709dd 0x129e2538004896f 0x176225ac28b0969) (w 0x147c25e45e7868e 0xe3c24644bd8046 0x74a2f5c2270bd3 0xb22f6c197032a))) (q (q (w 0x5bc0e344c18982 0x105c015416f82e2 0x43c2b745ef882a 0x17c614883d88adf) (w 0x6122e6c2dd0b99 0x126c24b416982d2 0x125e2558004830b 0x12255c4ad0009)) (q (w 0x12ec0114005895e 0x12be25c8022895b 0xb2011c4bf0045 0x132401644b9898e) (w 0x12ee28b832a805b 0x1392195c5150655 0x14b427344bf8a56 0x1326296850c898f)))))) (q (q (q (q (q (w 0x1332259c5290965 0x14a426944cd8a52 0x125e294849689a7 0x12e2256c5230959) (w 0x147c28844b98a46 0x12ae28f84aa89cb 0x12016c51f0059 0x13ec011400589f6)) (q (w 0xff40bd84048047 0x13ee1fe841b09cf 0x772139c26304e6 0x4414e450d80d6) (w 0xfc228ac3150a23 0xecc2ce4517883e 0x148e2f783fc8a3f 0x14a60b085ef07fd))) (q (q (w 0x14ae0cd819f01f5 0x14b60f680110281 0x74a2cec16105c1 0x135c2a645f3837e) (w 0x134e26984c489af 0x120a26bc4d70115 0x133425745f58372 0x2260448558899b)) (q (w 0x130e11182210985 0x10cc205840d0426 0x11922acc48d0912 0x87c0ea41a5834a) (w 0x4fc07881228bef 0x40c0e3413f8282 0x1940ee41038422 0x17e6070825683bb)))) (q (q (q (w 0x17ee1ba830f072d 0x44e08a81130a9d 0xee42a7c3270905 0x17f6032833a8773) (w 0x15642e445ff868a 0x41c1d681e9077e 0xa0612d82808ab3 0x180620980230a41)) (q (w 0xf042a682d70ab5 0xeac2d985890c07 0xca424b4605820e 0x1fe032807e8c0f) (w 0x1552304c2ef0571 0x6e4081460b884a 0xf4a306c1e90207 0x14741bc460f887a))) (q (q (w 0xe641ce82d10046 0x147608385c886f3 0xeac2d984390c05 0xc4c2304603820e) (w 0x83c28e4611881e 0x1856008829e8c27 0x179430bc5c70a85 0x14bc29685e58a76)) (q (w 0x14242ff86110356 0x1304258855b09da 0x155411085350a9a 0x17e41cd46198916) (w 0xf0c23382d50346 0x149421d840f0626 0x14962a6802d0ab6 0x17fc29d85110a5d))))) (q (q (q (q (w 0x149417882fb0b8e 0x88429a86050a86 0x12242dc821d0446 0x83c2a48559091a) (w 0x41c28e82110426 0xc3c14d451183d2 0x43c2ad83d904de 0x440c5813d0a9a)) (q (w 0x14d214dc41d0a5a 0x14bc2ff83450b6e 0x150c2e3853b0536 0xe3430c84870c06) (w 0x84c1088511071e 0x15240f481070a3a 0xffa288c1b90a66 0xbc41cb452582b2))) (q (q (w 0x17b4269805c8ab3 0x8740ee44d383aa 0x186614880348bf3 0x12a2288c5110a7d) (w 0xa2c1ec44a98762 0x15fe1ed857e8517 0x54a2acc38d0ab1 0x7a428e43ef87de)) (q (w 0x4001832a8c37 0x187e0d9847a8c3b 0x232310c4cd00a5 0x16da046c0cb007a) (w 0x16de0df80cb843e 0xa722fbc1bf0bed 0x153217dc2f105f6 0x692311c2230442)))) (q (q (q (w 0x6e42d441a5885a 0x6e410985928c4b 0x189e0a982048b27 0x17fc1a280cb0a69) (w 0x6e4299852f03d2 0xa74140829e8197 0x5cc0d442818022 0xa7e18a846108ca)) (q (w 0x141c24381b90bc9 0xe3c1c68221098a 0x1794083852c8bcb 0x88401684f30356) (w 0x14cc306838d071e 0xe341c786028bcb 0x41c14d46038a66 0x180c2a185c70a76))) (q (q (w 0x183422f85e50916 0x7ac2c985330942 0xe341c785110196 0x128617d84c28197) (w 0x144605a804700ad 0xb461ce82d10731 0xa6a2f2c6050a85 0x1cc2e3853b05f6)) (q (w 0x41c30281cb0a86 0x12240dc835506f2 0x183424682210446 0x1ce29981e90b26) (w 0x123400885fb0941 0x171c2f2429b8912 0x1cc29e829b0a76 0x884111860d0b26))))))) (q (q (q (q (q (q (w 0x14cc0f480cb091a 0x14d42fc848c80e7 0x14bc0f8852f0b72 0x32c2dc853500e6) (w 0xd84166836680e7 0xa6e04383608197 0x1ec03c804f00bd 0x1cc29f405f8022)) (q (w 0xa6e1bb829a80e7 0x156a15cc30d0571 0x79e0f385930206 0x1532166c30f0531) (w 0x1cc2a442fb83ce 0xc4c16b846080e7 0xde625984ae86c3 0xb7613182dd04ed))) (q (q (w 0x122a0d3c1a708cd 0x13c25444a1885a 0x41c20781cb077e 0x7a40dc81e70bcb) (w 0x68c309825083cf 0x4c07781f1027e 0x12cc27081e70a5e 0x10942158623098a)) (q (w 0xa542a3853503d2 0x88410f8223043a 0x154a009c48d0912 0x1794261413f868e) (w 0xbe42c341a38c46 0x164c09f85430346 0x68e30681e90372 0x68c29783530bf9)))) (q (q (q (w 0x185a0d1c21f0a6a 0x151c0d1848b084a 0x17a009c0730026 0x17e0f4859301d2) (w 0x3bc0f883490b55 0x137402f80e98a5e 0x14d421584b909aa 0x16e424482230442)) (q (w 0x151c00d8395091a 0xb5c30a405f8a76 0x121c261831108c2 0xbc417c829c8347) (w 0xc4406482fa83cf 0x9e402c829d00f2 0x441a083390676 0x79c0d1848b085a))) (q (q (w 0x7a408180110b26 0x13ac01e86268347 0x654210802d09a6 0x1554088857d01a6) (w 0x14d410f81d50be6 0x14bc07783490102 0x7a4081805f0346 0x6c0dc85470a76)) (q (w 0x6aa009c0730026 0x17e0a0813d030e 0x952040c4210915 0x14ca081c0ef03e2) (w 0x41c2de40138026 0x4f607783a48223 0x1fe07781f100fd 0xcda0a0c37d0a79))))) (q (q (q (q (w 0x79e23e81a38ac2 0x13bc09181ab0275 0x120c25483b109be 0x48e22f814103ce) (w 0x48a0d5c1e90c49 0x13402781c50c0a 0x87c11181b90356 0x84410981e90442)) (q (w 0x1340e281a28247 0xd8c23e83730356 0x12240fd82f706ce 0xfd416c83628347) (w 0x3dc089843b0562 0xca419384a701fe 0x12c429380cb08fa 0x48c0d186230986))) (q (q (w 0x884111845f0372 0x7e40fd82110426 0x1fc29740cb8912 0x41c0e5804d0a6a) (w 0x32c0f4821f0372 0x14bc24f810280ff 0x1fc28e40cb8a6a 0x1fe0f4801300e6)) (q (w 0xc8413486150a75 0x3fe1d083370612 0x12a41df82d70781 0x5041c886230986) (w 0x32c24f804f01fe 0x84408381cb009a 0x8740dc820f0426 0x7a428e81e9043e)))) (q (q (q (w 0x1fe009807300fe 0x20a022c04500ad 0x122202bc0ef03e2 0xd0403f40838722) (w 0x6f40e4407f80e6 0x64c0eb404f809e 0x3542a640cb83aa 0x36c03740ff85f2)) (q (w 0x44e24e84948207 0x6a2091c3410671 0xb2c13841a389de 0xefc23f81c68357) (w 0x63407a8150838b 0x8240bc820c831b 0x9c012841882f3 0x7e608485a283cf))) (q (q (w 0x7ee1d783b10945 0x168a110c107077d 0x8dc2494255820e 0xac6072839e853b) (w 0xffa178c43d0afd 0x17b424542fb82be 0x8c40894347844a 0x10ac1c684888723)) (q (w 0x10ee11185e88833 0x120a089c23b0225 0x97415b4493875a 0x85425684f489ab) (w 0x216042820889bb 0x22a26fc343066d 0x34c24644ef8072 0x1302069c22703aa)))))) (q (q (q (q (q (w 0x10842b242278866 0x57c121820c8a3b 0x154e27081208a4f 0xe5a2b0c2f90791) (w 0x3ac1d1457f85b2 0xa7624d829c8b57 0x16022f2c2410931 0x12520f8c1f100ca)) (q (w 0x12322f4c49908d2 0xff2064c0c70192 0xf022fcc2c50882 0x122a301c26b075e) (w 0x140c1384605885e 0x185e03681e28c27 0x78217dc45305f5 0x6ec0e541e183de))) (q (q (w 0x3d409046238202 0x189e22783d88c4b 0x18a60f281b7038d 0xea2173c2e704ed) (w 0xf521d4c321093e 0x18b61ee862b825a 0x18be190834d0741 0xd7c06680a909ad)) (q (w 0xc9c30340a986ce 0xba4060802a819b 0x70c1dd84828183 0x6260c484a08387) (w 0x11ca1ddc40907e1 0x11fc0e544a1836a 0x55407b44d78782 0xef40e183c081ef)))) (q (q (q (w 0x70e04f820a82ab 0x122a303c2c706d5 0xa4a112c42d044a 0x1044252463184ca) (w 0xb64169839e8c67 0x18de1d583bc8c6b 0x10e424581930ba9 0x18ee20484608c73)) (q (w 0x3c61d880f1077d 0x75a31ec2370931 0x49c0ed41d7836e 0x19060b083fe8c7f) (w 0x5c60ba81710275 0xd20bac21f0be5 0x124081433d867a 0x17ce18186308207))) (q (q (w 0x18b20d5c25d0355 0xecc2d0462d8892 0xeee1d683ba8b43 0x1fa009c4850025) (w 0x2d4015407f8272 0x7e620681f88c63 0xcea321c1390025 0x67c01a464580da)) (q (w 0x191e06f8306833f 0xd2324c2870671 0x57c170464b8476 0x193609581da85c3) (w 0xb6e17f82db0649 0xbfe24a86470921 0x282327c0490141 0x19461b8836b0172))))) (q (q (q (q (w 0xb22298c1070a61 0xbdc2c742df85be 0x1234244835f032e 0x1a404d804a8ca7) (w 0x106020808a8cab 0x11ea32bc0690019 0x112c248465987c2 0xd7c06784ee8cb7)) (q (w 0x9bc14c44ef86ca 0x127c25042998622 0x128606d864e8623 0x78a327c45b0931) (w 0xb0c0b2465d80d6 0x66c0b142c38016 0xaa0b1c40307fa 0x12621c1c383070a))) (q (q (w 0x100e12182070336 0xdac32fc0b90941 0xc14330c371067e 0xf5c32383d48cc7) (w 0xd2c03741df83be 0xaa037c339067e 0x71a323c38106fe 0x1996084856302ee)) (q (w 0x8240ad80970055 0x110c01a4667840e 0x15f42c746698882 0x85c015466b8916) (w 0x57401a42198432 0x20e215808282bb 0xaa1c2c3850bdd 0xdb41b580970582)))) (q (q (q (w 0x89e21a82268857 0x10d622c845b0069 0xe8a0f6c1ed0b7d 0x2ee01380bb0646) (w 0x4cc01a84590be1 0x58e16381628267 0x174a22dc06b067d 0x4bc0f783dd03be)) (q (w 0x16fe115820883bf 0x10d230bc2490c2d 0xa3c006443580da 0xd4146833e8cdb) (w 0x19261a186488cdf 0x3433781d907b1 0x92424781330c32 0x19b419f4133848e))) (q (q (w 0x4cc24c84350b9e 0x12641e8865c8267 0x92430c41d988b6 0x76622d81d9048e) (w 0x4ce0ec81330995 0x14bc2a385150a7d 0x222123c53303b3 0x18c01a4087810e)) (q (w 0xce419d82910113 0x37c06d820c8493 0xdf424f862e87a3 0x151c2cc8544886b) (w 0x123e2de854488b7 0xa8615382a10671 0x282153c0730a71 0x127c23b40b5816a)))))))) (q (q (q (q (q (q (q (w 0x6840cc83fe88ef 0x151420485468333 0x90c12280348997 0x15142cb85468a2b) (w 0x11e02380b48b2f 0x150a05ac10d0305 0x32086c545085e 0xce401a806b051a)) (q (w 0x14c2217c3410676 0x91c29d453180e6 0x4e0098538848f 0x2822e7c5570069) (w 0xef232ec0b901ba 0xdaa336c4cb0a82 0xa8416e827705ca 0x14e410f853485cb))) (q (q (w 0xac292800c8cdf 0xffa338c0910136 0x3ac1d4415d82ba 0x19d618285cc8ce7) (w 0x320abc15707fd 0x63c0a9467782ba 0xe9a101c2030402 0x19c406b846908d6)) (q (w 0x36c19f40d786da 0x126024800c874f 0x832235c49d0741 0x10842a4467182c2) (w 0x9542a246798a8e 0x41c29942558a66 0x76c0a280fa8cf7 0x8640c14127824e)))) (q (q (q (w 0x6d40f782508cfb 0x19fe1d6854484a3 0xccc172826306d5 0xb960d9867c84c7) (w 0x19f601a809d06e1 0xcfa340c44305c1 0x66434046838be6 0x157c0bc86468333)) (q (w 0x16d42a34685813e 0xa0c13345b58a8a 0x1a1e323836c8507 0x5ee10b817b040d) (w 0xcea344c2190b7d 0x8a2151c33f0546 0x181417c80d500fe 0x13fe27f82708d17))) (q (q (w 0x45408b868b0b41 0x14cc08684890baa 0x178a08ac5430a8a 0xbd426a411785f2) (w 0x1a2e16c83bc8bc7 0x56c20083690415 0x2d2200c2190c8e 0x10ac0d9815b0a4a)) (q (w 0x199a05ac2190802 0x2d420e848b043a 0x45421a82a70432 0x14c42b141b387ce) (w 0x101c20b86470856 0xf9c08a84350366 0x9d41bf82ea8367 0x9d620a82c1063a))))) (q (q (q (q (w 0x36601a80d90675 0x11a423684410886 0xd0c13a80b50432 0x2d40398536816b) (w 0x45413a81b3086a 0xa8419b40b587ce 0x105c32386870c62 0x45413a8343016a)) (q (w 0xb1c14140b587ce 0x6ce323842a822b 0x19f213ac10b05c9 0x66616385f90332) (w 0x66400682170385 0xa413a81b302b6 0x66605a81b302b6 0x6660cc84170365))) (q (q (w 0x35c33481570b9d 0xa6014837d0c0e 0xb1c13385a70a45 0x874093866e81af) (w 0x564292841d0916 0x55e1b48522824f 0x153413582cd0ab5 0x10e42c983c70aa2)) (q (w 0x15540f281d309a6 0x14e40dc85350cde 0xcbc0ab804a8387 0x17cc149844106d6) (w 0x70c035833b067e 0x35c093800d006e 0x14fc1d5838d071e 0xf8401485430a76)))) (q (q (q (w 0x59c1318199016a 0x110c0ae4029804a 0x1ae00581628097 0x342fc804b0069) (w 0xb040158091012a 0x1ac323868706d6 0x1572014c0290332 0x3401a8563024a)) (q (w 0x25416283fb0a86 0x1a1c1b586070122 0x105c20380b50c8e 0xefa014c0290bde) (w 0x87c0c6840d02d6 0x13841fb80f5023e 0x35426284c70992 0x64c17c80ff04f6))) (q (q (w 0x43428f85a10c0a 0xd542a185450a76 0x150405a83e10272 0xf8429d40298052) (w 0x17cc19c404b816a 0x1ae1be834106d6 0x1aa048c6850019 0xef204ac0b507c2)) (q (w 0x130c137830f0afe 0x14bc0f585930cca 0x19bc0dc81ef03ba 0xeac2c485390a7e) (w 0x2d42a1848d043a 0x2540cc80290096 0x12c08684888097 0xb5c20940298052)))))) (q (q (q (q (q (w 0x1434006404b8782 0xa42a440958c7e 0x14e01d80528053 0xf8a05ac1e50b29) (w 0x35e01485470bce 0x1640e881e10a69 0x150a07fc21d021e 0x16c42a140d781ae)) (q (w 0x161c08b8482824b 0x175408e84c50a0e 0x10941c6838f036e 0x150c29f85350756) (w 0x4941a582950bfa 0xa41f180d70a8e 0x1dc12d8154824f 0x141c00a827f022e))) (q (q (w 0x64c07f84c50966 0x17542c381390916 0x14bc1c6838f03d6 0x150c1d584250a7e) (w 0x49c2a38125052a 0xa406b83e307ca 0x1de27381b28053 0x51a014c0290a91)) (q (w 0x141206bc17f02fa 0x3fe12d827f09fe 0x10a42ea818708c5 0x90c2ce800c824b) (w 0xdc41518682824f 0xd406fc0df01ba 0x196c2f4844d02ab 0x55e014849b0922)))) (q (q (q (w 0x24203bc2c500ed 0x11541fe4091848a 0xdaa0aec2c50052 0xb140ae84fb05d2) (w 0x5760ab802908aa 0x15cc1a68047066d 0x123c2a3416386fa 0x4dc0a3817d81fa)) (q (w 0x8dc125806f000e 0xc141548499049a 0xa414386610672 0xcc01883e307ca) (w 0x552037c15702ba 0x17542a141558472 0x60c12780d7021e 0x56408583f90362))) (q (q (w 0x36c00683710d0e 0x107422b803500d2 0x45415281550932 0xd0c15182a10672) (w 0x45611c864a81af 0xf8c1f280d70051 0x126206bc06f02ae 0x142c26a415581ba)) (q (w 0x118430882ef0356 0xa541aa859707e2 0x14fc2a285470996 0x151c2a18545083e) (w 0x55c06b854107c6 0x37422e849882b3 0x5642b98163005e 0xf8c01480d704c6))))) (q (q (q (q (w 0xd2037c06f02ae 0x68406f83070cc6 0x1bc0148491092a 0x1be16284e68053) (w 0x117206bc3b30a2d 0x1a2a06fc031005e 0x197c1b8415785aa 0xce42f9815986d6)) (q (w 0x10942a4415d8676 0x107423241638a8e 0x10a408c83ca82ff 0x3060c080c08233) (w 0x178a0c1c0330585 0x4d430c41878596 0x49e22b8126826b 0x2ea08cc3b70231))) (q (q (w 0x121403f40bb817e 0x1044084856280ff 0x49c1638404817f 0x19f2093c45702be) (w 0xbc048818d858e 0x149a048c09d0ce2 0x242093c127013e 0x3941cc4091848a)) (q (w 0x64e0bc816481cb 0x24609380910069 0xdb20ccc23d0c99 0x14ea0d0c37105be) (w 0x8b434041b18b3e 0xbc018818c8367 0x1a14338800c831b 0xfca0c6c18d013a)))) (q (q (q (w 0xc0c15541c38766 0x7461b683710666 0x67e1eb819f07a5 0x67c0ce830707a9) (w 0x64e0c9820c833b 0x64a098c1310069 0x90c327419f805e 0x786229862a83bb)) (q (w 0x18da03bc45500ed 0x9941e94217880e 0x126406e81a106e2 0x68401384a08487) (w 0x193a127c1590592 0x6c429f42758472 0xc412141b18a8e 0x9d406e80348487))) (q (q (w 0x9ee2ef855706da 0x191c03782750c95 0x9ec13fc44f0bbe 0xd422c85ca84f7) (w 0xa0e1b681dd013a 0xa441a28103067d 0x8dc0238035066e 0x3761b6849901ba)) (q (w 0x11641e783a70069 0xb74141827501ba 0x6c206ec36b06da 0xcb419c4103883a) (w 0x126411d80350522 0x374265810304ea 0x93c28a849881bb 0x36c148828f0ace))))))) (q (q (q (q (q (q (w 0x48e2ba85730246 0x5e6122809d02f1 0x6c612182750069 0x3740d8829107a5) (w 0x48c26581030246 0x40e110853281bb 0x37613d844501b9 0x192a091c49b0929)) (q (w 0x61424d84950cb6 0xc5420f84608363 0x14fc29d85450a8e 0x3740d884cb0a86) (w 0x37e06f8154846f 0x48a09ec34f0279 0x8da091c0350476 0x12620aac0dd00d6))) (q (q (w 0x55411bc4570472 0x63403b80348473 0x8e40aa818d8462 0x4dc0a682468463) (w 0x1974330800704f2 0xd42ab857b058a 0x124411d824d0496 0x8e40aa863d0932)) (q (w 0x5741a280190052 0xe9a09bc0dd0462 0xcb4303836d0526 0x57409b8455006a) (w 0x8e40aa80dd0462 0x53611d8498826f 0x55409b843f0b89 0x99a035c0dd00d6)))) (q (q (q (w 0x132c12a40dd850a 0x5560ee8034826f 0xaf4006817d0a55 0x55422e84030432) (w 0x157c04e85cb060a 0x16d20aec36b06da 0x1664186831301fe 0x14fc2a1841f08c2)) (q (w 0x3fe26585450a8e 0x3fa0aac45902a9 0x191c0bc8155052a 0x3fe035815d0b96) (w 0x137a0aac5c700d5 0x3fc0aa80df008e 0xfca06fc06b06da 0x3ec0a785450cfe))) (q (q (w 0x107409b810b0252 0x191c32e800d0932 0xda406e80ff0996 0x4da06ec06b01be) (w 0x116419e80fb87be 0x9d406e809b006a 0x3ec15540dd80d6 0xb6c035800d050a)) (q (w 0x37c19680dd06e2 0xb2407d81d08217 0xdfc085800b01f7 0x3741b882db00d6) (w 0x3ea005c0df065a 0xb6c196800b0012 0xdfc03580dd06e2 0xcb419d400b81be))))) (q (q (q (q (w 0x37606f80ff02b2 0x3ee18182650341 0xda407d83430555 0x2c01480dd05b6) (w 0x2e06f80ff00d6 0xc0c33a826307a5 0x19b41b5800b0b9a 0x2c199800b04d2)) (q (w 0x11a06ec3910017 0xd3419b80dd0226 0x2c1be806b0ae6 0x173418b846a808f) (w 0xdf41a6836b008e 0x19da005c06b0016 0x9427d841b058e 0x128419d4027804e))) (q (q (w 0xd4419b80550122 0x1ac1b6800b0aae 0x11c28884de808f 0x282023c06b06da) (w 0x2a02ac02f024e 0x6340054091846e 0x3762c285428143 0xc601882c50ca1)) (q (w 0xd40a6841d01b9 0xc419282ab04f2 0xdfc03580a10052 0x11c13f832d0122) (w 0x1bc32540298016 0xd2037c00b0932 0xa403784550caa 0x11c3238091066a)))) (q (q (q (w 0x1dc01840298016 0xd406d833a8063 0xccc198823706da 0xa6014800b0062) (w 0x1a4018c2370069 0x1ac32483430676 0x152014c0290016 0x9e0178457004e)) (q (w 0x155c01381130069 0x2c014857306fa 0x9c04d8030804f 0xa41be85730aae) (w 0x9e0c2800b8016 0x48a014c5c50015 0x9c014800b0896 0xcc0ce85de8017))) (q (q (w 0x2f410d4027805e 0x94c12c82190302 0xbe211863a8053 0xc6214811d0ba9) (w 0x752023c2410929 0xeea02ac0c7018a 0x22419d40698842 0x1be1bb80e480d7)) (q (w 0xfc203bc40f0c65 0x32044c2b30862 0x18603180610262 0x11e2031c22b03c5) (w 0x1372048c1b507c2 0x72c0e380af02ee 0x12240cb848c8137 0x71c05786208143)))))) (q (q (q (q (q (w 0x2f608080010c46 0x31622484470069 0x31e10c822f04ad 0x37e1ee81b50291) (w 0xd2072c22f0069 0xce207dc45108a6 0xed42a740ff851e 0x44e0b0820a8217)) (q (w 0x8240bd80b90055 0x47622885f08173 0x48e253826d0ab5 0x2e617480c10171) (w 0x13940168393030d 0x30617a815109d6 0xd2033c0670019 0xf4a093c45508ae))) (q (q (w 0xca414d4131851e 0x128c01181690716 0x13f428184bf0982 0x9cc17383fc8047) (w 0x1640eb414d85ba 0x14cc0f6853a829f 0x1e00380a282ab 0x32004c0090145)) (q (w 0x27c0064037806e 0x26604c800c813f 0x67a006c0930019 0xecc04440938132) (w 0x14fc18a85468113 0x5661a485fc8147 0x57619183010671 0xefc1de81010245)))) (q (q (q (w 0x138c09041238952 0xe3c064839882d3 0x7940db80d282f3 0x162421b856082f7) (w 0xd04148833882fb 0x12406d80088303 0x2406d80068013 0x8cc11a8034800f)) (q (w 0x1261a983a88013 0x182032c0650af1 0x192030c28f0522 0xc7c063406583e6) (w 0x31e075849f08de 0x127c0da83210cb1 0x63617f8338830b 0x6561e681950791))) (q (q (w 0x15120cbc22b03b5 0xe5a0cec5470a3a 0x67e1c383750616 0x15120d0c1630a85) (w 0x7462a18547083e 0x81c11f823d0069 0xbe186802e83ab 0x15d20edc2130405)) (q (w 0x170a0c6c341031a 0x4d41ea41dd893a 0x7b61a683a8826b 0x7ce2a4810d01b9) (w 0xaa0c4c1890351 0xc6c01a400d801a 0x561bc80148407 0x26404782bf0055))))) (q (q (q (q (w 0xcda015c16102b6 0x12203ec3a300fa 0x29c046404981de 0xfba046c1ff040a) (w 0x120c2e8820502da 0xb401f803d09d6 0xd1c06982fd09a6 0x15542dc821f0bee)) (q (w 0xddc257403d837e 0x23e1b38363019a 0x112077c3410a7d 0x153205dc33b0176) (w 0x141c262416d8992 0x138408f41ff8502 0x8c0d5420b898a 0x35c0e1861108c6))) (q (q (w 0xc641564023883e 0x7a42d441ab8512 0xf0400286128387 0x7a623f81bb037a) (w 0x5a210dc28d0bad 0x2dc00341698956 0x8be1c18336816f 0x822113c2270949)) (q (w 0xb427942318132 0xe5c0c5838b0352 0x103c189837508ce 0x62e010819f0c22) (w 0x8a0cfc1b70195 0x8e06b8089056a 0x82a044c26b0779 0x35e1d58583032a)))) (q (q (q (w 0x5e60bc85590451 0x81a023c49b008d 0xd8425b4195816e 0x7040e941a988c6) (w 0x154c26240f181e2 0x39611680e48383 0xd415d81830019 0xff40af815b0056)) (q (w 0xae06a8228801b 0x8320c1c1b7068d 0x7560ea80b7816e 0x174a106c10f0c2d) (w 0x26097811d0012 0x125a08ec6250119 0x1425d422d837a 0x2360a9808c800b))) (q (q (w 0x6fc01e800109a5 0xc1fb40018afa 0x1782001c11f01ea 0xd8a05bc0f9016e) (w 0x14f2047c08f06ea 0x341ff40f58016 0x5940128006801b 0xf2c2a140078326)) (q (w 0x1c0ca40258a82 0x107401240078326 0x9040f1810f0bca 0x78c0978136804b) (w 0x9414e80250482 0x7540cd85e4804b 0x2c01282410066 0x19fc27c81028067))))))))) (q (q (q (q (q (q (q (w 0x132c0198007016e 0x94120800b008e 0xd940678040800f 0x7d400c400b86be) (w 0xdc429e40258296 0x1061b7853c8067 0x6aa023c36b0a79 0x7940c140b787b6)) (q (w 0x3e6160853c819f 0x14f208fc2c70a79 0x27429e412f858a 0x25e04b853c813b) (w 0x14f209bc3810a79 0x27c29e414b86fe 0x5961b6853c813f 0x2a006c6410019))) (q (q (w 0x6ec05e400b8902 0x60e0c481ac817b 0xe7a0c4c1eb0a5d 0x64e18a858d06ae) (w 0x37a0aac1550a5d 0x312012c1b5004a 0x1c29c40df81d6 0x4bc02341958a6a)) (q (w 0x6ae17183228337 0x18619c80610675 0x8c20d6c1e50a69 0x3e407280350432) (w 0x19041fe812f023e 0xd24035412f85f6 0xd2417d806a83ab 0x79608f83fc80d7)))) (q (q (q (w 0x25c0f28529013d 0x5241f08018813f 0x10cc15b4019828e 0x146a0a3c3f507e6) (w 0xe2c2a64149895a 0xeac213827c83cb 0x7d6288833683d7 0x27e04f809d0cd1)) (q (w 0x71a020c0f90082 0x103c2cd4219815e 0x8de1bb82b08467 0x12ba011c1010045) (w 0x33404384e903b6 0x6ec11641db8372 0xefa0e3c1c70377 0x4161d6840d020a))) (q (q (w 0x23a0f2c38703c9 0xd6c1ac8157017a 0x46c07b422d86ae 0x53e087814e81ef) (w 0x13442a6805d033d 0xe2c02a839880bb 0x2ea02ac4a700ba 0x1760c083410b8e)) (q (w 0x63c0b581fd0181 0x16942b2849301e6 0x16f42cc80690102 0x16c01e40bb8842) (w 0xf60ba81690bee 0x16e19c85f3008d 0x66c0b2809d0069 0xce08f8032813b))))) (q (q (q (q (w 0x17dc0df821f0239 0x82a060c60b02ea 0x5bc25b40f38c3a 0x6dc2cf84670bda) (w 0xc54138411d862a 0x128c25784fd046e 0x62c2498329019a 0x8b402a411f8772)) (q (w 0x6dc1dc84930652 0x168c08081f9075a 0xaba017c02f0812 0x8d412c4055869a) (w 0x6a41de40eb81d6 0x12220b5c3ab017e 0x14a0b7c38d0866 0x72c1378213099a))) (q (q (w 0xeb408283c10b92 0x80c23b4105820e 0x3ac00c86690256 0x6624f81b503de) (w 0x25e04b85ef013d 0x11c204fc43d025d 0xd2075c32107b6 0x2dc23c8107835e)) (q (w 0x1243398017018a 0x24200bc3db069a 0xdea024c1ed01be 0x2cc0e640918292) (w 0x5dc0e340b18162 0x180c1bd80910a32 0xdcc1ca80170a76 0x2a2048c0b105b2)))) (q (q (q (w 0x2ce1c4816f07da 0x43c01a806700c5 0x1a2409d82bb057e 0x3417d817307fa) (w 0x2cc2a286010c82 0x12040de80a1083a 0x26c1c485dd0aee 0x244039853f0a72)) (q (w 0x151c20382d90162 0x152006c67b0a66 0x120a02ac3db0642 0x440dd809b020a) (w 0x3c02a853b0c06 0x13cc1e0805f04d2 0x180425e84af075a 0x1854074400f8a8e))) (q (q (w 0x10f4075853b0036 0x102c16b82d30a8a 0x15624f8533080e 0x5c190861f0705) (w 0x15a031c49f07b6 0x134028852f069e 0x2b403d80e880a3 0x3a2028c051039a)) (q (w 0x14400781730a5a 0x154031853b0036 0x6e2998547080e 0xe242bb80a102f1) (w 0x3400d80730a7e 0x1aa006c1cf0cf6 0x1854337852f0302 0xb5c16985450cd6)))))) (q (q (q (q (q (w 0x18c007853b0816 0x14cc2a38407078a 0x2bc0bb817b019e 0x3e29a858b0c52) (w 0xb5c16c856b0ca5 0x14fc04d83890816 0x6dc0bd800f00e6 0x341e2867b0a6a)) (q (w 0x136401c8496801b 0xec41d784ef06ca 0xb3c1e084d708fa 0x3e00f82d705b2) (w 0x814245819102a5 0x128c10a803900fe 0x12f425284eb09ee 0x3bc19b401b815e))) (q (q (w 0x186201cc3950706 0xf640f1868101b6 0xd9a028c43d0b7e 0x5ec2c782f7010a) (w 0x28410e80510a6a 0x14fc1c485dd0aee 0x5c429c810f0072 0x151c1e281670422)) (q (w 0x14ea01cc20f0a66 0x6a028c26f05e2 0x14402685330072 0xebc13481c3038a) (w 0x11fc33f83ad0762 0x19ec08183c308fa 0x152400685470a66 0x31c2aa8538801b)))) (q (q (q (w 0xc4423d841d018a 0x6e0da83dd093e 0xddc08482270c01 0x14ec2fd83970136) (w 0x5ec2dc83090b8e 0xf742ee841d08ea 0x14fc1c481b7036a 0x101c0ef85350036)) (q (w 0x36201cc00d0a8e 0x1340e4862d041e 0x60407f82e7066e 0xe540da804901de) (w 0xfd2026c547093e 0x13a426281510566 0xee408080cd007a 0x19fc2a283bf0906))) (q (q (w 0x1341c18167082e 0x151c09c83c50036 0xf6067817b036e 0x22c1df8101011d) (w 0x153426d81fb05ee 0x13609184ad094a 0x78417682310069 0x7142a2858f041e)) (q (w 0x17041e2810903f2 0x1462a383dd083a 0xe6405680ab0391 0x17ec028804d06ee) (w 0x170401b85c70a76 0x874337841d0262 0xe242bb85dd0b72 0xe41ee803d0a7e))))) (q (q (q (q (w 0x14d4067817b036e 0x362a3800d03be 0x170430c86570675 0x3fc21e860f03c2) (w 0x342a4403987ba 0xf60228336801b 0xa3c18f80ed04ee 0xcec1d0813d074a)) (q (w 0x127c00b83410672 0x5e00681410a8e 0x44296817300bd 0x14d427881f10a5e) (w 0x180c008c1b70376 0x102c04d85c70a76 0x14e4203809f0a8a 0x4dc0d9809c808b))) (q (q (w 0x19fc026c09f0bde 0x19ec29c80450206 0x5c039800d0a66 0xb9c01e40178a8e) (w 0x3fc030833b03ce 0x14d400d83410072 0x151c1ee81df0092 0x164c252401b8282)) (q (w 0x426081f90816 0x155410f857d0cd6 0x24c30c4001819e 0x16410e833f051e) (w 0x4b409481d703a6 0x40427180250242 0x5bc04d802d01fa 0x14e404f85450816)))) (q (q (q (w 0xf7409c83c50002 0x17ac20381b70a8e 0x14d429f85c7019e 0x5c00d854703be) (w 0x3c40e04001801a 0x9610f81750afa 0x131c2648151028d 0x404135826f0a9a)) (q (w 0xefc1de81f902de 0x14e4026867f0a8a 0x33c2f583c5004a 0x14d400085c70a76) (w 0x4e42a3853f03be 0x152400680170036 0x191407d81348003 0x2640af8618801b))) (q (q (w 0x83c10482070bb6 0x39400685350c52 0x3bc0c080ff0672 0x4c0888545072a) (w 0x117c1f485330cf6 0x2ea006c13f0002 0x151403485a506ba 0x195c0b083d0802f)) (q (w 0x3fc0f080350676 0x1740ad822e8037 0x960c0806b07fe 0xb8405c85ab0069) (w 0x53401281ab01ca 0xf3c19c40258302 0x16dc29c801b004a 0x3bc0c080090a6a))))))) (q (q (q (q (q (q (w 0x4fc00b800d072a 0x39a006c00108be 0x16341bb80c903fe 0x171c29d85ad0146) (w 0xe2422f83c50a66 0x47429a40178a7e 0x32426080770012 0x16b42c6837706ea)) (q (w 0x5c09c84b50a76 0x107433c842d0a8a 0x14fc2ee80830712 0x36006800108be) (w 0x5b200bc13f0a75 0x63c17a818701aa 0x67403485a50102 0x6e22f854508b6))) (q (q (w 0xb740fa815d00f9 0xcec023816501f2 0xa540a0839501de 0x3400d845f002e) (w 0x15bc0ec40178002 0x9629d853302aa 0x2bc2ad809b034d 0x34c314858b0a9a)) (q (w 0x6940f88535036e 0xd1419c82790532 0x14ec1f480a3004a 0x14cc33d80130b8e) (w 0x14fc20c845f00e6 0x5fa009c001002e 0x101c208812f0306 0x74010811c8073)))) (q (q (q (w 0x14e401c84670306 0x138c27984db0182 0x894069802d0972 0x10640048535036e) (w 0x171c29d80a30272 0x6c00b853f0026 0x1524006800108be 0x260d885468003)) (q (w 0x2006c2130c35 0x6dc0ca40098012 0x1512009c4830bea 0x5e299811103ba) (w 0x75200dc1dd0995 0x804297821d0c9e 0x3d404382130b26 0x75c0658168803b))) (q (q (w 0x7429c80070a6a 0x16429d8233095e 0x3340c085750b8e 0x4c2408329064e) (w 0x15141df81f90202 0x4e407a83c50cfe 0x400b801b03ba 0xa2a003c00908be)) (q (w 0x92200bc569029e 0xfa40128345004e 0x113c0998535002e 0x14cc33d81110a8a) (w 0x1c004845f0002 0x1940178534802f 0x404240811f0a5e 0x116c1df801303f2))))) (q (q (q (q (w 0x3d4265867f0a8a 0x1642009c13908be 0x177a00dc627021e 0x6dc00d8291022a) (w 0x5c00981330a6a 0x2400080070a7e 0x6dc10c858a8003 0x44007809a800f)) (q (w 0x1fc11440098a72 0x122424585af01aa 0x15240be8639021a 0x1802007c5430756) (w 0x10ba006c00d0c1a 0x191433486410d02 0x6dc29a822b0682 0x3429c84070136))) (q (q (w 0x15b416b83eb08be 0x3629985430cf6 0x15c42d7802b0911 0x342a386430342) (w 0x40c31c817d001e 0x150c1d585490a66 0x440f4400d8002 0x102c2b681f304b6)) (q (w 0x3e2a285430b66 0x41a008c14100b5 0x19a423884730636 0x3bc19c4013893e) (w 0x104a00bc1f304f2 0xe140c2401b8cca 0x6ea00ec49f0c5e 0x33420984830112)))) (q (q (q (w 0xeac25884c50a42 0x8608481010a86 0x6410e84150051 0x14d4246815903de) (w 0x6d424f817b0726 0x2c16783bc8033 0x9bc0ab84830bea 0x8426d80cd003e)) (q (w 0x40400c84b9098a 0xfac2a183ab01fa 0x6ec00d400b88be 0x6e25884c50a42) (w 0x50c11181970a71 0x4c29a848d028a 0x30c0bd83930032 0x180c20382d70036))) (q (q (w 0x18e400585630782 0xfac2a183ab02fa 0x7429d801108be 0x17642a3400b8682) (w 0x152400b83410016 0x400683950a86 0x40402585628017 0x6ec2418665019a)) (q (w 0xeac25884c50a42 0x2c24e818c801b 0x97400481e88017 0x12041c485770152) (w 0x2616b809b037a 0x25c344814b0081 0x6dc29a800f0012 0x15b420382d70136)))))) (q (q (q (q (q (w 0x19ec0818073054e 0x5f429f845f0a66 0x150c00586390756 0x152a004c5490002) (w 0x43410d8269042e 0x1b42ea8035083a 0x6640cb8581021e 0x3e0f7822b012a)) (q (w 0x120c29c81b70a6a 0x462a183ab0bea 0x4342dd80030a3d 0x138425885130a8a) (w 0xe2a1817d098a 0x942006c3270019 0x81410780e1043a 0x10c01f804f00ea))) (q (q (w 0xbcc195852f0076 0x35c0a9827904c2 0xc1f5800d0c3a 0x199409c845f039e) (w 0x13ac25c80110902 0x18e429f843b005a 0xe2a183ab02fa 0x18142bb811b0119)) (q (w 0x14d433781750bee 0xb426d84eb0006 0x14fc29c843b0972 0x199431c83ab02fa) (w 0xe2a180110902 0xe742c182970029 0x43c03c806f05a2 0x7bc0f881970a5e)))) (q (q (q (w 0x3242f580d10a6a 0x16ec1c48577001a 0x18e41d5817d0a7e 0x3624086650272) (w 0xfda007c00f0a85 0x151408681f304c2 0x121c05a40138a92 0x18d41cb858500e2)) (q (w 0xec029800504c2 0x55c16982150392 0x133c3328413003e 0x148425c861d09ea) (w 0x18e424080d30962 0xda002c3ab02fa 0x72410781130066 0x18dc12f832b0076))) (q (q (w 0x4c1f58097000a 0x187428984eb02a2 0x34c25c84b1005a 0x7dc006800f0a6a) (w 0x4424086650006 0xeac0be86390012 0x42a1853f0a92 0x3ca001c45f0016)) (q (w 0x14e409c8011043e 0x17741e5848b054e 0x58c244838f0972 0xeac0be86390a7e) (w 0x2c00080030a92 0x120c14f8116800b 0x7dc11481b70b5e 0x12c42768509000a))))) (q (q (q (q (w 0x122c06e838f0982 0x14fc0b185470912 0x431c83ab02fa 0x150c00580030a92) (w 0x160d880038002 0x1074093820d0ba9 0x40407b40098bca 0x12bc25e80cd09d6)) (q (w 0x119a006c1b70756 0x3e11081230346 0xca40068313081e 0x14d40db80310906) (w 0xeac07a83eb0012 0x5aa006c539017e 0x132c0e881250442 0x1532008c5470756))) (q (q (w 0x9c40f5819301c6 0x40408c80bd0782 0x12bc2ad81db0a02 0x42c1d58483017e) (w 0x49400740138372 0xca40098313081e 0xfac00681b90906 0x2fc1d580f50022)) (q (w 0xae4047400d8a8e 0x7c05580a50736 0x18241cd400f86ee 0x72405380ad011e) (w 0x129c28781e5001e 0x42c0808329019a 0x6dc01880070906 0xeac1f580090a6a)))) (q (q (w 0x3d41bb801f017e 0xefc2cf8022800f 0x74422d8545024a 0x151c05f83ab0996) (w 0x42c05e81da8013 0x14e40dc85930906 0xeac006801f000e 0x241f58547017e)) (w 0x14fc000800301ea 0x42a180050016 0x42ff81ac8003 0xc0c480008007)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2264265 : (runProg 5 (evenMask 217) (s2264265,get4 s2264265 0) p2264265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h44 h50 h52 h58 h59 h61 h62 h64 h96 h107 h111 h114 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u106 := (R (R (R Z4121 u42 42) u62 62) u126 126)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have good : Claims4 f s2264265 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1451 u61 61) u157 157),(R Z2750 u125 125),(R u1 Z15 1)⟩,⟨Z578,(R (R Z1772 u3 3) u43 43),(R u57 Z2928 57),Z578⟩,⟨(R u50 (R u26 Z854 26) 50),(R u71 Z1991 71),Z3635,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u70 Z1103 70),(R u106 Z2362 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z263 6),Z1549,Z2808,(R u6 Z263 6)⟩,⟨(R Z627 u69 69),Z1828,(R (R Z3311 u124 124) u126 126),(R Z627 u69 69)⟩,⟨(R Z921 u3 3),Z2054,Z3817,(R Z921 u3 3)⟩,⟨(R u71 Z1156 71),(R Z2482 u111 111),(R u71 Z1156 71),(R u71 Z1156 71)⟩⟩,⟨⟨(R u1 Z385 1),Z1573,Z2835,(R u1 Z385 1)⟩,⟨(R u70 Z679 70),Z1886,Z3382,(R u70 Z679 70)⟩,⟨(R (R Z977 u52 52) u148 148),(R u107 (R u106 Z2250 106) 107),Z4153,(R (R Z977 u52 52) u148 148)⟩,⟨(R u57 Z1231 57),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u57 Z1231 57),(R u57 Z1231 57)⟩⟩,⟨⟨(R u107 Z504 107),(R u1 Z1655 1),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u107 Z504 107)⟩,⟨Z739,(R u70 Z1941 70),Z3501,Z739⟩,⟨Z1048,(R (R Z2299 u61 61) u173 173),Z1048,Z1048⟩,⟨(R Z1373 u123 123),Z2692,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1477 u89 89) u125 125),(R u50 Z2754 50),(R u65 Z32 65)⟩,⟨Z599,Z1778,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z599⟩,⟨(R u50 (R u26 Z863 26) 50),Z2011,Z3651,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u7 Z1118 7),Z2385,(R u7 Z1118 7),(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1555 u32 32),Z2813,(R u70 Z279 70)⟩,⟨(R u6 Z642 6),Z1845,Z3320,(R u6 Z642 6)⟩,⟨Z928,(R u57 Z2083 57),Z3854,Z928⟩,⟨(R (R Z1184 u8 8) u32 32),Z2487,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R u65 Z405 65),Z1579,Z2839,(R u65 Z405 65)⟩,⟨(R u7 Z695 7),(R Z1901 u69 69),Z3388,(R u7 Z695 7)⟩,⟨Z999,(R u107 Z2256 107),(R (R Z4167 u62 62) u126 126),Z999⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨(R u107 Z513 107),Z1693,Z2890,(R u107 Z513 107)⟩,⟨(R (R Z763 u8 8) u32 32),(R u70 Z1951 70),Z3521,(R (R Z763 u8 8) u32 32)⟩,⟨(R u6 Z1060 6),Z2311,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R u60 (R u26 Z1390 26) 60),(R (R Z2699 u114 114) u124 124),(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩⟩⟩,⟨⟨⟨Z161,(R u26 Z1486 26),(R u50 Z2766 50),Z161⟩,⟨Z610,(R u107 Z1789 107),(R (R (R Z3258 u111 111) u123 123) u125 125),Z610⟩,⟨Z900,Z2023,Z3668,Z900⟩,⟨(R u7 Z1126 7),Z2396,(R u7 Z1126 7),(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1564 96),Z2818,(R u71 Z312 71)⟩,⟨(R u6 Z651 6),Z1860,Z3328,(R u6 Z651 6)⟩,⟨Z937,(R u122 (R u106 Z2157 106) 122),Z4034,Z937⟩,⟨(R u96 Z1200 96),(R u57 (R u50 Z2497 50) 57),(R u96 Z1200 96),(R u96 Z1200 96)⟩⟩,⟨⟨(R u26 Z433 26),(R u96 Z1634 96),Z2844,(R u26 Z433 26)⟩,⟨(R u7 Z703 7),(R u6 Z1920 6),Z3424,(R u7 Z703 7)⟩,⟨(R Z1025 u5 5),(R u106 Z2264 106),(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1339,Z2639,Z1339,Z1339⟩⟩,⟨⟨Z528,(R (R Z1715 u2 2) u42 42),Z2906,Z528⟩,⟨(R u1 Z795 1),(R u7 Z1967 7),Z3547,(R u1 Z795 1)⟩,⟨(R u6 Z1071 6),(R (R (R Z2328 u105 105) u111 111) u125 125),(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u96 Z1407 96),(R (R Z2721 u61 61) u181 181),(R u96 Z1407 96),(R u96 Z1407 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u96 Z1510 96),(R (R Z2804 u114 114) u126 126),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z618,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z3263 u111 111) u123 123) u125 125),Z618⟩,⟨Z911,Z2043,Z3745,Z911⟩,⟨(R u71 Z1150 71),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u71 Z1150 71),(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1569 96),Z2824,(R u1 Z373 1)⟩,⟨(R u70 Z668 70),(R Z1875 u5 5),Z3375,(R u70 Z668 70)⟩,⟨Z951,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),(R (R Z4088 u62 62) u126 126),Z951⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u57 Z2505 57),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨Z474,(R u96 Z1638 96),Z2849,Z474⟩,⟨(R u71 Z717 71),(R u6 Z1925 6),Z3445,(R u71 Z717 71)⟩,⟨Z1037,Z2281,Z1037,Z1037⟩,⟨Z1365,(R (R Z2646 u113 113) u123 123),Z1365,Z1365⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z1746,Z2910,(R (R Z552 u44 44) u140 140)⟩,⟨(R u65 Z830 65),(R u7 Z1976 7),Z3610,(R u65 Z830 65)⟩,⟨(R u70 Z1091 70),(R (R Z2354 u42 42) u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1430,Z2729,Z1430,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1453 u61 61) u157 157),(R (R Z2751 u113 113) u125 125),(R u1 Z17 1)⟩,⟨Z579,(R u107 Z1774 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z579⟩,⟨(R u26 Z856 26),(R u71 Z1997 71),Z3641,(R u26 Z856 26)⟩,⟨Z1105,(R u106 Z2366 106),Z1105,Z1105⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1550,Z2809,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z628 u69 69),Z1833,Z3317,(R Z628 u69 69)⟩,⟨(R Z924 u3 3),(R Z2060 u72 72),Z3823,(R Z924 u3 3)⟩,⟨Z1163,(R Z2483 u111 111),Z1163,Z1163⟩⟩,⟨⟨(R u1 Z386 1),Z1575,Z2836,(R u1 Z386 1)⟩,⟨Z686,Z1890,Z3384,Z686⟩,⟨Z981,(R u107 (R u106 Z2251 106) 107),(R (R Z4156 u62 62) u126 126),Z981⟩,⟨(R u26 Z1277 26),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u26 Z1277 26),(R u26 Z1277 26)⟩⟩,⟨⟨(R u107 Z507 107),(R u65 Z1673 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u107 Z507 107)⟩,⟨Z746,(R u70 Z1947 70),Z3505,Z746⟩,⟨(R Z1051 u69 69),(R (R Z2300 u61 61) u173 173),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z2694 u114 114) u124 124),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1479 u89 89) u125 125),(R u50 Z2759 50),(R u65 Z33 65)⟩,⟨(R Z601 u5 5),(R u107 Z1780 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z601 u5 5)⟩,⟨Z872,Z2013,Z3661,Z872⟩,⟨(R u7 Z1120 7),Z2386,(R u7 Z1120 7),(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1561 96),Z2814,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z644 6),Z1846,Z3321,(R u6 Z644 6)⟩,⟨Z929,(R (R Z2086 u42 42) u43 43),Z3866,Z929⟩,⟨(R (R Z1187 u8 8) u32 32),(R u57 (R u50 Z2490 50) 57),(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u96 Z1620 96),Z2840,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z697 7),(R u6 Z1912 6),Z3390,(R u7 Z697 7)⟩,⟨Z1000,(R u107 Z2258 107),Z1000,Z1000⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩⟩,⟨⟨(R u107 Z516 107),(R u50 Z1696 50),Z2891,(R u107 Z516 107)⟩,⟨(R u96 Z775 96),Z1952,Z3524,(R u96 Z775 96)⟩,⟨(R u6 Z1063 6),(R (R (R Z2323 u105 105) u111 111) u125 125),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u60 (R u26 Z1391 26) 60),Z2700,(R u60 (R u26 Z1391 26) 60),(R u60 (R u26 Z1391 26) 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u26 Z1487 26),(R Z2777 u62 62),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z612,(R Z1795 u67 67),(R (R Z3259 u123 123) u125 125),Z612⟩,⟨Z902,Z2025,Z3670,Z902⟩,⟨(R u7 Z1127 7),Z2398,(R u7 Z1127 7),(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1565 96),Z2820,(R u71 Z313 71)⟩,⟨(R u6 Z653 6),Z1866,Z3353,(R u6 Z653 6)⟩,⟨Z939,(R u122 (R u106 Z2160 106) 122),(R (R Z4046 u62 62) u126 126),Z939⟩,⟨(R u96 Z1204 96),(R u57 Z2499 57),(R u96 Z1204 96),(R u96 Z1204 96)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u96 Z1635 96),Z2845,(R (R Z443 u2 2) u42 42)⟩,⟨(R u7 Z704 7),(R u6 Z1921 6),Z3425,(R u7 Z704 7)⟩,⟨(R Z1027 u5 5),Z2267,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R Z1344 u59 59) u155 155),(R (R Z2641 u113 113) u123 123),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z538,(R u106 Z1724 106),Z2907,Z538⟩,⟨(R u1 Z798 1),(R u7 Z1968 7),Z3550,(R u1 Z798 1)⟩,⟨(R u6 Z1073 6),Z2329,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1409,(R (R Z2722 u61 61) u181 181),Z1409,Z1409⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1532 u90 90) u126 126),(R (R Z2805 u114 114) u126 126),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z619,(R (R Z1821 u44 44) u164 164),(R u96 Z3299 96),Z619⟩,⟨Z913,Z2045,Z3746,Z913⟩,⟨(R u71 Z1152 71),(R (R Z2459 u64 64) u176 176),(R u71 Z1152 71),(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z377 1),(R u96 Z1570 96),Z2829,(R u1 Z377 1)⟩,⟨(R u70 Z670 70),Z1881,Z3376,(R u70 Z670 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),(R (R Z4111 u62 62) u126 126),(R (R Z973 u52 52) u148 148)⟩,⟨(R u57 (R u26 Z1225 26) 57),(R u50 Z2548 50),(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨Z477,(R u1 Z1644 1),Z2850,Z477⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),Z3446,(R u71 Z723 71)⟩,⟨Z1039,Z2283,Z1039,Z1039⟩,⟨(R (R Z1370 u89 89) u123 123),Z2679,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z1749,Z2911,(R (R Z553 u44 44) u140 140)⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1977 7),Z3613,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1093 70),(R (R Z2355 u42 42) u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1431,Z2736,Z1431,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1454 u61 61) u157 157),(R (R Z2752 u113 113) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z580,Z1775,Z3211,Z580⟩,⟨(R u50 Z858 50),(R u71 Z2000 71),Z3644,(R u50 Z858 50)⟩,⟨(R u7 Z1113 7),(R u106 Z2368 106),(R u7 Z1113 7),(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1552,Z2811,(R u70 Z277 70)⟩,⟨(R u6 Z638 6),Z1835,Z3318,(R u6 Z638 6)⟩,⟨Z925,(R Z2061 u72 72),Z3824,Z925⟩,⟨Z1170,(R Z2484 u111 111),Z1170,Z1170⟩⟩,⟨⟨(R u65 Z396 65),Z1576,Z2837,(R u65 Z396 65)⟩,⟨(R u7 Z691 7),Z1892,Z3385,(R u7 Z691 7)⟩,⟨Z992,(R u107 (R u106 Z2253 106) 107),(R (R Z4160 u62 62) u126 126),Z992⟩,⟨(R u26 Z1286 26),Z2594,(R u26 Z1286 26),(R u26 Z1286 26)⟩⟩,⟨⟨(R u107 Z510 107),(R u65 Z1679 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u107 Z510 107)⟩,⟨Z752,(R u70 Z1949 70),Z3517,Z752⟩,⟨(R Z1053 u69 69),(R (R Z2301 u61 61) u173 173),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u60 (R u26 Z1379 26) 60),(R (R Z2695 u114 114) u124 124),(R u60 (R u26 Z1379 26) 60),(R u60 (R u26 Z1379 26) 60)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1480 u89 89) u125 125),(R u50 Z2760 50),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z602 u5 5),(R u107 Z1783 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z602 u5 5)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z2019,Z3663,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u7 Z1122 7),Z2390,(R u7 Z1122 7),(R u7 Z1122 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1562 96),Z2815,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z647 6),Z1850,Z3325,(R u6 Z647 6)⟩,⟨Z931,(R u122 (R u106 Z2155 106) 122),Z3868,Z931⟩,⟨(R (R Z1189 u8 8) u32 32),(R u57 (R u50 Z2493 50) 57),(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩⟩,⟨⟨Z421,(R u96 Z1622 96),Z2841,Z421⟩,⟨(R u7 Z700 7),(R u6 Z1914 6),Z3415,(R u7 Z700 7)⟩,⟨Z1002,(R u106 Z2260 106),Z1002,Z1002⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩,⟨⟨(R u107 Z519 107),(R u50 Z1699 50),Z2892,(R u107 Z519 107)⟩,⟨(R u96 Z781 96),Z1958,Z3545,(R u96 Z781 96)⟩,⟨(R u6 Z1065 6),(R (R (R Z2325 u105 105) u111 111) u125 125),(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨(R u60 Z1395 60),Z2703,(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1505 u32 32) u62 62),Z2782,(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z613,Z1799,(R (R (R Z3260 u111 111) u123 123) u125 125),Z613⟩,⟨Z905,Z2028,Z3703,Z905⟩,⟨(R u7 Z1129 7),Z2435,(R u7 Z1129 7),(R u7 Z1129 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1566 96),Z2821,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z664 70),Z1869,Z3372,(R u70 Z664 70)⟩,⟨Z942,(R u122 (R u106 Z2162 106) 122),(R (R Z4075 u62 62) u126 126),Z942⟩,⟨(R u96 Z1207 96),(R u57 Z2502 57),(R u96 Z1207 96),(R u96 Z1207 96)⟩⟩,⟨⟨(R u106 Z460 106),(R u96 Z1636 96),Z2846,(R u106 Z460 106)⟩,⟨(R u7 Z706 7),(R u6 Z1923 6),Z3427,(R u7 Z706 7)⟩,⟨(R Z1028 u5 5),Z2276,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨(R (R Z1345 u59 59) u155 155),(R (R Z2642 u113 113) u123 123),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u106 Z1730 106),Z2908,(R (R Z550 u44 44) u140 140)⟩,⟨(R u1 Z804 1),(R u7 Z1973 7),Z3602,(R u1 Z804 1)⟩,⟨(R u6 Z1074 6),Z2331,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u96 Z1418 96),(R (R Z2725 u61 61) u181 181),(R u96 Z1418 96),(R u96 Z1418 96)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1534,Z2806,(R u6 Z261 6)⟩,⟨Z622,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u96 Z3300 96),Z622⟩,⟨Z916,Z2049,Z3749,Z916⟩,⟨(R u71 Z1153 71),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u71 Z1153 71),(R u71 Z1153 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1571,Z2833,(R u1 Z379 1)⟩,⟨(R u70 Z673 70),Z1883,Z3378,(R u70 Z673 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z4138 u62 62) u126 126),(R (R Z975 u52 52) u148 148)⟩,⟨(R u57 (R u26 Z1226 26) 57),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u1 Z1647 1),Z2855,(R (R Z496 u3 3) u43 43)⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),Z3472,(R u71 Z726 71)⟩,⟨Z1043,Z2287,Z1043,Z1043⟩,⟨(R (R Z1371 u89 89) u123 123),Z2680,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z554,Z1752,(R u57 Z2926 57),Z554⟩,⟨Z845,(R u7 Z1978 7),Z3632,Z845⟩,⟨(R u70 Z1097 70),(R u106 Z2356 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1439,(R (R Z2747 u113 113) u125 125),Z1439,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1476 u89 89) u125 125),Z2753,(R u65 Z31 65)⟩,⟨Z590,(R u107 Z1777 107),Z3231,Z590⟩,⟨(R u50 (R u26 Z860 26) 50),(R u71 Z2003 71),Z3645,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u7 Z1116 7),Z2384,(R u7 Z1116 7),(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1553,Z2812,(R u70 Z278 70)⟩,⟨(R u6 Z641 6),Z1839,Z3319,(R u6 Z641 6)⟩,⟨Z926,(R u57 Z2081 57),Z3825,Z926⟩,⟨Z1176,(R Z2485 u111 111),Z1176,Z1176⟩⟩,⟨⟨(R u65 Z399 65),Z1578,Z2838,(R u65 Z399 65)⟩,⟨(R u7 Z694 7),Z1895,Z3386,(R u7 Z694 7)⟩,⟨Z998,(R u107 Z2254 107),(R (R Z4163 u62 62) u126 126),Z998⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z2613,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩,⟨⟨Z512,(R (R Z1687 u105 105) u113 113),(R (R (R Z2885 u52 52) u64 64) u184 184),Z512⟩,⟨(R (R Z760 u8 8) u32 32),(R u70 Z1950 70),Z3519,(R (R Z760 u8 8) u32 32)⟩,⟨Z1057,(R (R Z2302 u61 61) u173 173),Z1057,Z1057⟩,⟨(R u26 Z1389 26),(R (R Z2697 u114 114) u124 124),(R u26 Z1389 26),(R u26 Z1389 26)⟩⟩⟩,⟨⟨⟨Z141,Z1481,(R u50 Z2765 50),Z141⟩,⟨Z609,(R u107 Z1786 107),Z3246,Z609⟩,⟨Z898,Z2022,Z3665,Z898⟩,⟨(R u7 Z1124 7),Z2392,(R u7 Z1124 7),(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1563 96),Z2817,(R u71 Z311 71)⟩,⟨(R u6 Z650 6),Z1851,Z3327,(R u6 Z650 6)⟩,⟨Z933,(R u106 Z2156 106),(R (R Z4030 u62 62) u126 126),Z933⟩,⟨(R u96 Z1198 96),(R u57 (R u50 Z2496 50) 57),(R u96 Z1198 96),(R u96 Z1198 96)⟩⟩,⟨⟨(R u26 Z424 26),(R u96 Z1626 96),Z2843,(R u26 Z424 26)⟩,⟨(R u7 Z701 7),(R u6 Z1915 6),Z3417,(R u7 Z701 7)⟩,⟨Z1004,(R u106 Z2262 106),Z1004,Z1004⟩,⟨Z1322,Z2626,Z1322,Z1322⟩⟩,⟨⟨(R Z521 u67 67),(R u50 Z1705 50),Z2895,(R Z521 u67 67)⟩,⟨(R u96 Z784 96),(R u7 Z1962 7),Z3546,(R u96 Z784 96)⟩,⟨(R u6 Z1069 6),(R (R Z2326 u111 111) u125 125),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u96 Z1406 96),Z2713,(R u96 Z1406 96),(R u96 Z1406 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u96 Z1509 96),Z2783,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z616,Z1806,(R (R Z3262 u111 111) u123 123),Z616⟩,⟨Z907,Z2042,Z3706,Z907⟩,⟨(R u7 Z1130 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u7 Z1130 7),(R u7 Z1130 7)⟩⟩,⟨⟨Z368,(R u96 Z1567 96),Z2823,Z368⟩,⟨(R u70 Z667 70),(R Z1874 u5 5),Z3373,(R u70 Z667 70)⟩,⟨(R Z950 u67 67),(R u106 (R Z2165 u105 105) 106),Z4084,(R Z950 u67 67)⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u57 Z2503 57),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u96 Z1637 96),Z2847,(R (R Z468 u66 66) u90 90)⟩,⟨(R u71 Z714 71),(R u6 Z1924 6),Z3443,(R u71 Z714 71)⟩,⟨Z1034,Z2277,Z1034,Z1034⟩,⟨(R (R Z1346 u59 59) u155 155),(R (R Z2644 u113 113) u123 123),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z1742 u66 66) u114 114),Z2909,(R (R Z551 u44 44) u140 140)⟩,⟨(R Z814 u145 145),(R u7 Z1974 7),Z3603,(R Z814 u145 145)⟩,⟨(R u6 Z1077 6),Z2333,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1428,(R (R Z2726 u61 61) u181 181),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1547,Z2807,(R u6 Z262 6)⟩,⟨Z625,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u96 Z3310 96),Z625⟩,⟨(R Z919 u3 3),Z2051,Z3756,(R Z919 u3 3)⟩,⟨(R u71 Z1155 71),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u71 Z1155 71),(R u71 Z1155 71)⟩⟩,⟨⟨(R u1 Z383 1),Z1572,Z2834,(R u1 Z383 1)⟩,⟨(R u70 Z677 70),Z1884,Z3380,(R u70 Z677 70)⟩,⟨(R (R Z976 u52 52) u148 148),(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),(R (R Z4145 u62 62) u126 126),(R (R Z976 u52 52) u148 148)⟩,⟨(R u57 Z1229 57),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u57 Z1229 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u1 Z1649 1),Z2859,(R (R Z500 u3 3) u43 43)⟩,⟨(R u71 Z729 71),(R u70 Z1940 70),Z3500,(R u71 Z729 71)⟩,⟨Z1045,(R (R Z2297 u61 61) u173 173),Z1045,Z1045⟩,⟨(R (R Z1372 u89 89) u123 123),Z2683,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z576,(R (R Z1768 u3 3) u43 43),(R u57 Z2927 57),Z576⟩,⟨(R u26 Z847 26),(R u71 Z1988 71),Z3633,(R u26 Z847 26)⟩,⟨(R u70 Z1100 70),(R u106 Z2360 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R (R Z1450 u61 61) u157 157),(R (R Z2748 u113 113) u125 125),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2264265 ok2264265)
