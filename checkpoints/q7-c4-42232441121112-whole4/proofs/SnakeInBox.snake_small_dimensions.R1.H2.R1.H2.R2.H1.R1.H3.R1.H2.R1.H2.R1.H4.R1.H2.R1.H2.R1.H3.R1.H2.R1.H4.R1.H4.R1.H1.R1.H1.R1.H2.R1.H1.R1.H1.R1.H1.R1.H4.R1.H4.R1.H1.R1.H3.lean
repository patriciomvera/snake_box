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
private def s2173067 : Store4 := (node (node (node (node (node (lf 286739) (lf 9371806279240076607646) (lf 3162371) (lf 286739)) (node (lf 837756402579759250) (lf 14832771277) (lf 128655343566906) (lf 837756402579759250)) (node (lf 101716705222823) (lf 1843297) (lf 101716705222823) (lf 101716705222823)) (node (lf 32989107339284) (lf 69826572574827) (lf 32989107339284) (lf 32989107339284))) (node (node (lf 13691617436) (lf 4765294659) (lf 3260687) (lf 13691617436)) (node (lf 10805829783) (lf 62128917192783) (lf 10805829783) (lf 10805829783)) (node (lf 129204227498147) (lf 843875) (lf 129204227498147) (lf 129204227498147)) (node (lf 466985) (lf 140203907735759) (lf 466985) (lf 466985))) (node (node (lf 10470203538) (lf 15503794375) (lf 3350935) (lf 10470203538)) (node (lf 11208532131) (lf 1622166) (lf 11208532131) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 127558852591782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104466222637210) (lf 9445818464107210014896) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 119307817394327) (lf 120410416455883) (lf 100066832859176) (lf 119307817394327)) (node (lf 56628540137507) (lf 1810525) (lf 56628540137507) (lf 56628540137507)) (node (lf 1369121227842879528) (lf 130857655943338) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 69823216705567) (lf 69826371108926) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 1597603) (lf 17248542881) (lf 3227907) (lf 1597603)) (node (lf 4093878293) (lf 1695823) (lf 1835104) (lf 4093878293)) (node (lf 128105521225897) (lf 436900847076114464) (lf 128105521225897) (lf 128105521225897)) (node (lf 279253966913945638) (lf 69826572574767) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 1695919) (lf 1613893) (lf 3178785) (lf 1695919)) (node (lf 1318945) (lf 132505178595529) (lf 1318945) (lf 1318945)) (node (lf 129205167055019) (lf 7181492323) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416639129) (lf 140203773485263) (lf 12416639129) (lf 12416639129))) (node (node (lf 1252017190694215698) (lf 1035941177416278210) (lf 3162439) (lf 1252017190694215698)) (node (lf 1351717) (lf 123709622395033) (lf 1351717) (lf 1351717)) (node (lf 4228243499) (lf 132506789404841) (lf 4228243499) (lf 4228243499)) (node (lf 4094124077) (lf 811091) (lf 4094124077) (lf 4094124077))) (node (node (lf 7969822190145161576584) (lf 129207314784459) (lf 123156577386536) (lf 7969822190145161576584)) (node (lf 100616656707747) (lf 14832853197) (lf 100616656707747) (lf 100616656707747)) (node (lf 16174686383) (lf 7315742765) (lf 16174686383) (lf 16174686383)) (node (lf 12819325111) (lf 17181958334) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 145140366901257) (lf 17248493745) (lf 3195149) (lf 145140366901257)) (node (lf 12684861595) (lf 7449862223) (lf 2080894) (lf 12684861595)) (node (lf 8560118005452542083208) (lf 141302345474265) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 104465954168982) (lf 69826438324271) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1812127763) (lf 112713432342723) (lf 3195179) (lf 1812127763)) (node (lf 15100813471) (lf 132506252353737) (lf 15100813471) (lf 15100813471)) (node (lf 4094009387) (lf 7248560164) (lf 4094009387) (lf 4094009387)) (node (lf 1531963) (lf 8855513644349823500462) (lf 1531963) (lf 1531963))) (node (node (lf 12282159251) (lf 119311039013063) (lf 3285391) (lf 12282159251)) (node (lf 3020234789) (lf 423388948615282714) (lf 3020234789) (lf 3020234789)) (node (lf 11879702699) (lf 131957033337000) (lf 11879702699) (lf 11879702699)) (node (lf 12685107357) (lf 2105581) (lf 12685107357) (lf 12685107357))) (node (node (lf 102815008792731) (lf 129207314768067) (lf 1490998) (lf 102815008792731)) (node (lf 127005338427555) (lf 1008927827197264028) (lf 127005338427555) (lf 127005338427555)) (node (lf 1080961229026328744) (lf 132507057873101) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12819292335) (lf 2105599) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 13423149193) (lf 1153025970829459616) (lf 3326221) (lf 13423149193)) (node (lf 2080595991) (lf 16040714443) (lf 2080595991) (lf 2080595991)) (node (lf 10994736874783114616866) (lf 1153045214430691488) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 466999) (lf 132507192090831) (lf 466999) (lf 466999))) (node (node (lf 84672462880915) (lf 1468216364308684866) (lf 3309873) (lf 84672462880915)) (node (lf 1008894837821505688) (lf 6107586579) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11879686315) (lf 60480052543558) (lf 11879686315) (lf 11879686315)) (node (lf 279256166205636634) (lf 62129789829168) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 18143619768329) (lf 1663051) (lf 92369177608216) (lf 18143619768329)) (node (lf 11544101029) (lf 14765744330) (lf 11544101029) (lf 11544101029)) (node (lf 12819226795) (lf 130307900137643) (lf 12819226795) (lf 12819226795)) (node (lf 1548445) (lf 69826438225983) (lf 1548445) (lf 1548445))) (node (node (lf 120409073885339) (lf 7315497029) (lf 131953610063926) (lf 120409073885339)) (node (lf 1384489) (lf 69825498701855) (lf 1384489) (lf 1384489)) (node (lf 417811) (lf 16175177933) (lf 417811) (lf 417811)) (node (lf 17114325151) (lf 17248952545) (lf 17114325151) (lf 17114325151))))) (node (node (node (node (lf 141841429446674) (lf 12819341473) (lf 3187075) (lf 141841429446674)) (node (lf 981871590655615122) (lf 14832738501) (lf 131953878499386) (lf 981871590655615122)) (node (lf 128104984289447) (lf 53332690051153) (lf 128104984289447) (lf 128104984289447)) (node (lf 30789681315860) (lf 69826572574823) (lf 30789681315860) (lf 30789681315860))) (node (node (lf 148439304618014) (lf 5033730115) (lf 3293455) (lf 148439304618014)) (node (lf 12819112095) (lf 62128917192781) (lf 12819112095) (lf 12819112095)) (node (lf 129205167038635) (lf 876643) (lf 129205167038635) (lf 129205167038635)) (node (lf 466969) (lf 140203907735727) (lf 466969) (lf 466969))) (node (node (lf 1237015) (lf 13893165251) (lf 3178821) (lf 1237015)) (node (lf 11476967587) (lf 15101272265) (lf 11476967587) (lf 11476967587)) (node (lf 3288719403) (lf 1071984270166769830) (lf 3288719403) (lf 3288719403)) (node (lf 855787295844155546) (lf 9445818464107209818288) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 119309428007063) (lf 129206509478091) (lf 102265856147496) (lf 119309428007063)) (node (lf 56628540203047) (lf 53332555817037) (lf 56628540203047) (lf 56628540203047)) (node (lf 1369155862660497452) (lf 1941613) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 69823216672815) (lf 69826371108926) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 13020446866) (lf 17248526521) (lf 3326211) (lf 13020446866)) (node (lf 6241361941) (lf 6376005711) (lf 1884262) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 53332622835744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 279253966913945622) (lf 69826438324327) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 13825851550) (lf 4899512387) (lf 3277089) (lf 13825851550)) (node (lf 53328528793625) (lf 132506252353743) (lf 53328528793625) (lf 53328528793625)) (node (lf 129205167022243) (lf 7181459523) (lf 129205167022243) (lf 129205167022243)) (node (lf 101717107875993) (lf 140203773485231) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10268893331) (lf 1646665) (lf 3195211) (lf 10268893331)) (node (lf 2751766563) (lf 123159866572952) (lf 2751766563) (lf 2751766563)) (node (lf 4228243495) (lf 128108608430249) (lf 4228243495) (lf 4228243495)) (node (lf 4094124061) (lf 811059) (lf 4094124061) (lf 4094124061))) (node (node (lf 1269787) (lf 120410416439491) (lf 131952670539816) (lf 1269787)) (node (lf 100617059377319) (lf 14832853149) (lf 100617059377319) (lf 100617059377319)) (node (lf 11879686313) (lf 7584194637) (lf 11879686313) (lf 11879686313)) (node (lf 12819325103) (lf 140754603065534) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 110512261243017) (lf 17248428193) (lf 3244301) (lf 110512261243017)) (node (lf 14832345243) (lf 14027448519) (lf 131956428636256) (lf 14832345243)) (node (lf 8560118009301034123400) (lf 123709890961569) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101167352037526) (lf 69826438291535) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5570224147) (lf 13691822274) (lf 3309867) (lf 5570224147)) (node (lf 10805813401) (lf 1008921229322191048) (lf 10805813401) (lf 10805813401)) (node (lf 3288703013) (lf 6577225764) (lf 3288703013) (lf 3288703013)) (node (lf 34638710399019) (lf 9372022478413690945710) (lf 34638710399019) (lf 34638710399019))) (node (node (lf 12282224791) (lf 7969930299079227113608) (lf 3252619) (lf 12282224791)) (node (lf 335909) (lf 423388948615217178) (lf 335909) (lf 335909)) (node (lf 11879702695) (lf 61030076801067) (lf 11879702695) (lf 11879702695)) (node (lf 1548475) (lf 1941725) (lf 1548475) (lf 1548475))) (node (node (lf 120407194837147) (lf 981897982156300482) (lf 123157516910646) (lf 120407194837147)) (node (lf 819750800968704162) (lf 69825498701915) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 450611) (lf 132507057873069) (lf 450611) (lf 450611)) (node (lf 12819292319) (lf 141304358904033) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 630829) (lf 1153025970829394080) (lf 3162383) (lf 630829)) (node (lf 6375596055) (lf 16040714439) (lf 6375596055) (lf 6375596055)) (node (lf 102816082665643) (lf 1153045214430625952) (lf 102816082665643) (lf 102816082665643)) (node (lf 3825655849) (lf 132507192090799) (lf 3825655849) (lf 3825655849))) (node (node (lf 1220629) (lf 13490512067) (lf 3178813) (lf 1220629)) (node (lf 2617548835) (lf 1769670) (lf 2617548835) (lf 2617548835)) (node (lf 11611234469) (lf 60480052543526) (lf 11611234469) (lf 11611234469)) (node (lf 279255615845777434) (lf 62129789599792) (lf 279255615845777434) (lf 279255615845777434))) (node (node (lf 18143619751945) (lf 58829979639883) (lf 100065759117336) (lf 18143619751945)) (node (lf 1368103) (lf 14765744282) (lf 1368103) (lf 1368103)) (node (lf 16040452263) (lf 130857723322570) (lf 16040452263) (lf 16040452263)) (node (lf 1564735) (lf 8523726942) (lf 1564735) (lf 1564735))) (node (node (lf 102815008776339) (lf 7315628109) (lf 1523770) (lf 102815008776339)) (node (lf 252227970163589156) (lf 69825364451407) (lf 252227970163589156) (lf 252227970163589156)) (node (lf 3959873587) (lf 16175177901) (lf 3959873587) (lf 3959873587)) (node (lf 140200551866543) (lf 2105585) (lf 140200551866543) (lf 140200551866543))))) (node (node (node (node (lf 1335443) (lf 17248542905) (lf 3195139) (lf 1335443)) (node (lf 4093878299) (lf 15906480325) (lf 1638472) (lf 4093878299)) (node (lf 128105521160359) (lf 53332622934096) (lf 128105521160359) (lf 128105521160359)) (node (lf 1499191) (lf 62129856897071) (lf 1499191) (lf 1499191))) (node (node (lf 1433759) (lf 5570617411) (lf 3227927) (lf 1433759)) (node (lf 10671579287) (lf 62128917192777) (lf 10671579287) (lf 10671579287)) (node (lf 102816082649251) (lf 811075) (lf 102816082649251) (lf 102816082649251)) (node (lf 3825541145) (lf 131407411994831) (lf 3825541145) (lf 3825541145))) (node (node (lf 30238247673875) (lf 15503777987) (lf 3227973) (lf 30238247673875)) (node (lf 11476983971) (lf 15101272217) (lf 11476983971) (lf 11476983971)) (node (lf 3288719399) (lf 130857387475110) (lf 3288719399) (lf 3288719399)) (node (lf 104466155389082) (lf 9445818464106941382832) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 6789122479188201341064) (lf 120410282221763) (lf 109962437656616) (lf 6789122479188201341064)) (node (lf 10846928735012546469922) (lf 53332555816989) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 11879702701) (lf 7584194667) (lf 11879702701) (lf 11879702701)) (node (lf 69823216672799) (lf 17181958382) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 40134926082057) (lf 17248526513) (lf 3178761) (lf 40134926082057)) (node (lf 10805813403) (lf 7449747535) (lf 1917034) (lf 10805813403)) (node (lf 8560118009301034123428) (lf 53332488618016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 252231819058266134) (lf 61030076833871) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 1204243) (lf 5167980613) (lf 3227943) (lf 1204243)) (node (lf 1297054836638056472) (lf 132505178579145) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1053937981860438178) (lf 7315431461) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416524441) (lf 140203773452495) (lf 12416524441) (lf 12416524441))) (node (node (lf 10671562903) (lf 44535120437257) (lf 3277151) (lf 10671562903)) (node (lf 303139) (lf 1794139) (lf 303139) (lf 303139)) (node (lf 7449468967) (lf 132506789159081) (lf 7449468967) (lf 7449468967)) (node (lf 1423171021246398492) (lf 679987) (lf 1423171021246398492) (lf 1423171021246398492))) (node (node (lf 50031738724379) (lf 129206509461699) (lf 139649252048936) (lf 50031738724379)) (node (lf 127005338443943) (lf 15101305037) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174686381) (lf 7584194605) (lf 16174686381) (lf 16174686381)) (node (lf 12819325087) (lf 17114710206) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 11275534473) (lf 855787295642878112) (lf 3260685) (lf 11275534473)) (node (lf 14832378013) (lf 16040730831) (lf 128658296356966) (lf 14832378013)) (node (lf 8560118009301034107016) (lf 123709890896033) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 104465886920854) (lf 69826438291503) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 10403094675) (lf 1630279) (lf 3178801) (lf 10403094675)) (node (lf 15100813469) (lf 1080978823360118984) (lf 15100813469) (lf 15100813469)) (node (lf 4094042157) (lf 7248314404) (lf 4094042157) (lf 4094042157)) (node (lf 34638710399003) (lf 1974385) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 819742003801809042) (lf 8560262138234951729288) (lf 3187075) (lf 819742003801809042)) (node (lf 368677) (lf 414381199000682522) (lf 368677) (lf 368677)) (node (lf 12819243183) (lf 495455339820105802) (lf 12819243183) (lf 12819243183)) (node (lf 12685107373) (lf 140753327849660) (lf 12685107373) (lf 12685107373))) (node (node (lf 102814874558611) (lf 5167996997) (lf 126456051843126) (lf 102814874558611)) (node (lf 1035923583082487970) (lf 53332690034719) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 483379) (lf 15906726093) (lf 483379) (lf 483379)) (node (lf 17114325175) (lf 17249067249) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 147339658756124) (lf 1153025970560958624) (lf 3211535) (lf 147339658756124)) (node (lf 6375858207) (lf 1712209) (lf 6375858207) (lf 6375858207)) (node (lf 129204361732267) (lf 1153045214162190496) (lf 129204361732267) (lf 129204361732267)) (node (lf 3825655833) (lf 132507192058063) (lf 3825655833) (lf 3825655833))) (node (node (lf 1677893651) (lf 13893181639) (lf 3277117) (lf 1677893651)) (node (lf 2886000675) (lf 1769622) (lf 2886000675) (lf 2886000675)) (node (lf 12685025453) (lf 130857454854342) (lf 12685025453) (lf 12685025453)) (node (lf 105015911211163) (lf 62129655382064) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 252219172996694036) (lf 58829979607107) (lf 102264782405656) (lf 252219172996694036)) (node (lf 30239321546787) (lf 120960977551514) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040583343) (lf 130857723322538) (lf 16040583343) (lf 16040583343)) (node (lf 69823216705591) (lf 8523726910) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 120409073901723) (lf 14832738507) (lf 123157785346106) (lf 120409073901723)) (node (lf 252224121671548936) (lf 69825364451359) (lf 252224121671548936) (lf 252224121671548936)) (node (lf 4093943829) (lf 1957999) (lf 4093943829) (lf 4093943829)) (node (lf 140200551833775) (lf 2105569) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 1597587) (lf 17248542897) (lf 3219847) (lf 1597587)) (node (lf 2214830101) (lf 15906611405) (lf 1785946) (lf 2214830101)) (node (lf 128105521160357) (lf 53332622934048) (lf 128105521160357) (lf 128105521160357)) (node (lf 34638307581975) (lf 69826572574799) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 1695903) (lf 13624729795) (lf 3195163) (lf 1695903)) (node (lf 12819095703) (lf 114912858317001) (lf 12819095703) (lf 12819095703)) (node (lf 129204361715875) (lf 811043) (lf 129204361715875) (lf 129204361715875)) (node (lf 12416639145) (lf 131407411994799) (lf 12416639145) (lf 12416639145))) (node (node (lf 30238650343447) (lf 15503843527) (lf 3342661) (lf 30238650343447)) (node (lf 93469629776035) (lf 14564270233) (lf 93469629776035) (lf 93469629776035)) (node (lf 4228259887) (lf 132506789404873) (lf 4228259887) (lf 4228259887)) (node (lf 1548349) (lf 9445818463007429755056) (lf 1548349) (lf 1548349))) (node (node (lf 7969714099905612644488) (lf 129206375243971) (lf 1376296) (lf 7969714099905612644488)) (node (lf 10847144907794660253730) (lf 15101305051) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 11879702697) (lf 7315742797) (lf 11879702697) (lf 11879702697)) (node (lf 11732412989545260630046) (lf 140754603065534) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 145138219417609) (lf 17248526497) (lf 3178765) (lf 145138219417609)) (node (lf 10537361557) (lf 6375989319) (lf 1966192) (lf 10537361557)) (node (lf 8560081976655523119240) (lf 123709890961617) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 104465954168998) (lf 69826438324303) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1543675923) (lf 1459208065542299714) (lf 3162411) (lf 1543675923)) (node (lf 10805829785) (lf 132506252353741) (lf 10805829785) (lf 10805829785)) (node (lf 3288703019) (lf 7248560196) (lf 3288703019) (lf 3288703019)) (node (lf 101717040758936) (lf 140203773452463) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 12282175639) (lf 43985364631560) (lf 3318163) (lf 12282175639)) (node (lf 3020234789) (lf 52232909905995) (lf 3020234789) (lf 3020234789)) (node (lf 7449600047) (lf 131957033582792) (lf 7449600047) (lf 7449600047)) (node (lf 12685107373) (lf 6577340466) (lf 12685107373) (lf 12685107373))) (node (node (lf 10404368998033204142098) (lf 129207314800843) (lf 102266795671606) (lf 10404368998033204142098)) (node (lf 127005875314855) (lf 15101304989) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174686377) (lf 16175177963) (lf 16174686377) (lf 16174686377)) (node (lf 17114325179) (lf 17249067249) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 13423018121) (lf 1153025970829459632) (lf 3293453) (lf 13423018121)) (node (lf 14832607389) (lf 13893198023) (lf 139653412798566) (lf 14832607389)) (node (lf 10994520702001000833058) (lf 1153045214430691536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1515577) (lf 132507192090855) (lf 1515577) (lf 1515577))) (node (node (lf 10403111059) (lf 56630151028807) (lf 3244337) (lf 10403111059)) (node (lf 15100813465) (lf 6107586627) (lf 15100813465) (lf 15100813465)) (node (lf 7315365933) (lf 1892455) (lf 7315365933) (lf 7315365933)) (node (lf 279256166205636650) (lf 62129789829200) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 1253401) (lf 8560262142083443769480) (lf 3219847) (lf 1253401)) (node (lf 11544076450) (lf 121510733373595) (lf 11544076450) (lf 11544076450)) (node (lf 11745452199) (lf 495455339820105770) (lf 11745452199) (lf 11745452199)) (node (lf 1548461) (lf 2089087) (lf 1548461) (lf 1548461))) (node (node (lf 120407060603027) (lf 6241755205) (lf 128655075131446) (lf 120407060603027)) (node (lf 1035927981531652258) (lf 69825498701903) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 417827) (lf 15906726061) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 17249067233) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 1417373) (lf 1153024871049330848) (lf 3244303) (lf 1417373)) (node (lf 10805829787) (lf 62127843434569) (lf 10805829787) (lf 10805829787)) (node (lf 102815948431523) (lf 9445746396616225063072) (lf 102815948431523) (lf 102815948431523)) (node (lf 3825541145) (lf 132507192058031) (lf 3825541145) (lf 3825541145))) (node (node (lf 1946361877) (lf 127007486189767) (lf 3277119) (lf 1946361877)) (node (lf 6644129827) (lf 14497136790) (lf 6644129827) (lf 6644129827)) (node (lf 15906349229) (lf 130857454854310) (lf 15906349229) (lf 15906349229)) (node (lf 104466222637226) (lf 132507057856689) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 101715631349911) (lf 12175256455500821782594) (lf 1245208) (lf 101715631349911)) (node (lf 56628540153895) (lf 14698496154) (lf 56628540153895) (lf 56628540153895)) (node (lf 1450033) (lf 129758144315562) (lf 1450033) (lf 1450033)) (node (lf 69823216705583) (lf 8523595838) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 120409073868947) (lf 15906480331) (lf 126456320278586) (lf 120409073868947)) (node (lf 252227970163572744) (lf 12913153249393756454942) (lf 252227970163572744) (lf 252227970163572744)) (node (lf 32989107339300) (lf 62129856929895) (lf 32989107339300) (lf 32989107339300)) (node (lf 140200551833759) (lf 17248952545) (lf 140200551833759) (lf 140200551833759))))))
set_option maxRecDepth 65536 in
private def p2173067 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107224cc41d0045 0xc011840508ae 0xaea070c0e101c6 0x7741ee449b8482) (w 0xddc1ba8020893b 0x1006200800286eb 0x104600e84070821 0xea4015441d883a)) (q (w 0x9fc010449f8756 0x4fe1ae8361027e 0xf9213fc2e90041 0xcca250c3a107de) (w 0x46c01544a38452 0x1f4132826b0042 0x984015426580f2 0x2c08f81250042))) (q (q (w 0x1e403f807d04ca 0x9960ae802a84c3 0xd5a135c39d0055 0x992252c32306ca) (w 0x50c08b42658536 0x101419280028287 0xc841984407880e 0x12a619483ce894f)) (q (w 0xce2255c4530859 0xe0c1ee44ad846e 0x12c60eb8020895f 0xf7a259c37d067d) (w 0x3bc0c944b585e6 0x12de13782de8327 0x109a25cc1d30381 0xa441ee442788ae)))) (q (q (q (w 0x90415f44bb87be 0x12fe1bd8020897b 0xf8a146c28d07b5 0xcf21f1c2fb071e) (w 0xeb41f244c18482 0x130e0f48190875b 0x131619083830675 0xe0c263c3210671)) (q (w 0x12fe1bc84be8993 0xf6a1bcc379078d 0x59c10a44cb8726 0xa36145828c899b) (w 0x79c2108451087d 0xe7419e41e78046 0x133e0b78216887f 0xfa2135c39f04d5))) (q (q (w 0xe8c1f5439f83ea 0xbac13f43a383ee 0x284053821a84ff 0xaf412882c0814f) (w 0x8ce141823284a3 0xa1c141c2ef0041 0xfae123843e850f 0xf941f481f904c9)) (q (w 0x2d4177831884cb 0x13460d3818e887f 0x44a258c1d90961 0x100c20044d381de) (w 0x100e207801c8803 0xb02207c34b0679 0xfc0c044d58086 0x135e0b9818a807f))))) (q (q (q (q (w 0x101220ec41d0045 0xd94197440588ae 0xe2c19d44d98646 0x137615283b689b7) (w 0xcc226fc38b0671 0xfec1e144e18646 0x13961c083da89c7 0x60a273c1c702fd)) (q (w 0x13c03444e981a6 0x13b606f833a89d7 0x62a277c0d3094d 0xfc41cf44f18086) (w 0x13ce0ee83de873f 0x138227ac41f0045 0x3407e44f786ca 0x13c627882bc89f3))) (q (q (w 0xf9227dc2350575 0xdc0e044fd87e2 0xf72280c05509ff 0xfc41f4450383b6) (w 0x141e0ba817e8a0b 0x1252284c4550835 0x11ba24ac3210646 0xf9a285c17502e6)) (q (w 0xbb414143e783ee 0x5ec0ee81b88507 0x143e07784d08a1b 0x8e421a84550891) (w 0x6640f484708473 0x8540e8813e8893 0x4fa288c15302ae 0x2460e281bf0122)))) (q (q (q (w 0x87209fc3210675 0xca424641c587f6 0xfb41be849f0676 0x144e1b7835a893f) (w 0xe2c247848d04da 0xac077848b0706 0x14400580eb00a6 0x69c0c780e90986)) (q (w 0x14c24f8491027e 0x36c077848b0986 0x4fa24fc1a7031e 0x122c06d849f06fa) (w 0x127e0d3818f01de 0x23604f808d0171 0x27e15d82350991 0x3240af80db0215))) (q (q (w 0xc8419883b90676 0x1244163809e8a2b 0x128c12a45178a0a 0x324060800b0476) (w 0x5bc1a681150226 0x4c0258517091e 0xaea025c321058e 0x9fc16d423b8586)) (q (w 0x854179816b090e 0x15405280a107b6 0x12240e9849f09fe 0x956248838307fa) (w 0x128e050820f0a01 0x123c251816f0389 0x127c282804b04aa 0x8cc14283d4838b)))))) (q (q (q (q (q (w 0x8f415382530462 0x5ac059802b0042 0x74c10b821902ce 0x152118c013058e) (w 0x74c10c84ff0142 0x127c0e2804b0143 0xeec21b81608097 0x94c222829d08a6)) (q (w 0xccc1148221045e 0x38c11a810b0192 0xdb426284c901b6 0x92c07c851506d6) (w 0xfc424883830642 0x84c24f8471091e 0x716163801300d2 0x30407b8157037d))) (q (q (w 0x7141a68113022a 0x127c19b8213041e 0x8c4163801300d2 0xb1c0098069015e) (w 0x23410a40138096 0x4ac0df40698382 0x44e17983da8183 0x71626482350581)) (q (w 0x1a60e983fd00d1 0x714107c3fb091d 0x12e02583f10922 0xa0c0e2c08d0381) (w 0x5ac1dc836307aa 0x74c10b821902be 0x74c10b42138706 0x8c6247816f0453)))) (q (q (q (w 0x12c1f484910426 0xb1c15d40138026 0x1a4109c2410097 0x702034c0130916) (w 0x8ce27f8055014a 0x122c120849f0096 0xb04034820d0026 0x1a6009848b0482)) (q (w 0x127c120804b0141 0xb0403480130916 0x4e009848b0482 0x6fa025c4d50319) (w 0x30c06b4069818a 0xd404780408143 0x1061b2848c806b 0x23e0e9828307a9))) (q (q (w 0x8840b082a10471 0xcbc1dc83b701aa 0x6fa061c321094e 0x8cc160420d8252) (w 0xfc424884c9046a 0x4c24f820b035a 0xd34247834b0916 0x51c0a281888443)) (q (w 0xe0c260848a828f 0x98416d423386fa 0x6fc091827f05b2 0x44c2438365091a) (w 0x38c06184c88473 0x36c1a040c3898a 0x30c24582410096 0x8cc1fe84890472))))) (q (q (q (q (w 0x92c07c83f10922 0x127c238820b02e6 0x12e1108013032e 0x83a071c4530889) (w 0x71410d404b8096 0x8862028002838b 0x5bc1a6836f0781 0xe2c1c1848d091e)) (q (w 0x904207423386fa 0xdf4119848b047b 0x94e02583e90922 0x124424482390185) (w 0xb0c04f40c387d2 0xfa424881d30186 0x127c238824b0096 0x131a04fc25301f2))) (q (q (w 0x2d410d40c389f6 0x30a12ac1d3097e 0x5bc0e981c50586 0x6b4025809f091e) (w 0xd0204fc2530026 0x8ec0e240c38202 0x122c1a582410186 0x6b402581d3013e)) (q (w 0x1ec00540138026 0x2440e0812b0097 0xd1412382450056 0x105a03dc1670206) (w 0x24204fc01d089e 0x121c16c82db04c2 0xc2c18682f305c2 0x30e02581c08123)))) (q (q (q (w 0x244054807b0429 0xdf40098485054a 0xe0c2458381091a 0x8e41db407b83a6) (w 0x1224152807b0207 0xfc424881d307fa 0xaa03dc013090a 0x2a403485110186)) (q (w 0x24419f8247048a 0xe04245848d067a 0xa94081837d0706 0x12140e983fd0912) (w 0xfc4248807b0026 0x22e045818080f7 0x39a11cc3f10921 0x16c0c68183019a))) (q (q (w 0xd1411a824f00b2 0x5cc0cb80f9020a 0x16412741058916 0xcf406d8235031a) (w 0x114c2168105067e 0x2440558023083e 0xe1c1c0848b091a 0x65c1be83890706)) (q (w 0xa9408182a502e6 0x11c410583fd0912 0x1ec0d6845f093e 0x16611c8013090a) (w 0x79403dc2f907bd 0x53c0a681888157 0x16602c820e8207 0x74c0e2410587d2))))))) (q (q (q (q (q (q (w 0xc0415283bb02be 0x4160828490829b 0x24610e80a90121 0x25413e827f05e1) (w 0xd6c0e983d50432 0x57c0b583bd06c6 0xdf41c0848d0122 0xa94180810500b2)) (q (w 0x8a2048c013090a 0xa9404883bb02be 0x246009848500b2 0x8c20a7c5090045) (w 0x8a2048c0590122 0x2d41ba418d80b2 0xa0c10c83d50417 0x12340c6816b03a6))) (q (q (w 0x122408280590702 0xd8c047420f8122 0x6340af816b0772 0x2442448059041e) (w 0xa0a047c0590462 0xdd41ae83d50246 0x74c10d81c5016a 0x424080833e8123)) (q (w 0xe04245848d0122 0x41402c837d0706 0x6fa048c08f035a 0xf5414181018246) (w 0x4cc0bf410986ea 0x115421a8161026a 0x51c14f80230836 0xd940b983b9076e)))) (q (q (q (w 0x4ce27283dd013a 0xf540af83630771 0x42405a82ef0436 0x5342448133091a) (w 0x16407c809103a6 0x127c2388197020a 0x4c242808f035a 0xdc41b980208123)) (q (w 0xf0c18a83d48213 0x74c10d81c504aa 0x23c0d6805906fa 0x4ce048848f02de) (w 0x84015811b0281 0xf0415782ab020e 0xe6401541078786 0xf402e41478736))) (q (q (w 0x8940c3823701c2 0xca4254833b0672 0x51c246826b0916 0xabc18d405d82e6) (w 0xf740f2805c829b 0x95405a80b1020e 0x74c10d80a9038a 0x244247816f0266)) (q (w 0x23c0cb81ad08be 0x127c2388013090a 0x140a009c10500b2 0x7bc248848f0706) (w 0xd8202cc48b0026 0x121c13784b7037a 0xe2c179848d00bb 0x12241ee83df06fa))))) (q (q (q (q (w 0xac0ed805907fe 0x7bc24881eb03da 0x172047c0130916 0x1760ed83df05e6) (w 0xac1c0848d06fa 0x7bc24881eb03da 0x12440ed83dd0026 0x246247801303de)) (q (w 0x24604883fd0911 0xaa082c0db0311 0xd240f681eb07d6 0x23e0098091011e) (w 0x2461e08295078d 0xdf41c5805d0919 0x12440f581ed0056 0x176245801303de))) (q (q (w 0xf72083c0b3043d 0x7bc24881db00ba 0x2d410f405d8026 0x424246413383a2) (w 0x57e1be838b0786 0xf720b0c4490025 0x12440ed813302be 0xac155816f03de)) (q (w 0x4ce00981eb03da 0x26c070c04501c1 0xf7c0c4818b0456 0x12141b18321065e) (w 0x122c1be82330786 0x117c1ee817302de 0xaac0b08133035a 0xa240ed805d0912)))) (q (q (q (w 0x12440f581ed0056 0x4c0f4847103de 0x16602c848b011e 0x36c02ec2470689) (w 0xf740ed837d0312 0xac0ed81730332 0x7bc24881eb03da 0x16400981e908e2)) (q (w 0x16609781428027 0x10fa047c13b0141 0xfd41d140a187fa 0x4ce2048002825f) (w 0x72001c40b0005 0x104c00e413b882a 0x7620c801c8287 0x8a0afc4210045))) (q (q (w 0x115421740238846 0x61e22b843082c3 0x10920c6c4570895 0x114c09941bd88a6) (w 0x4ee228813a8267 0x8a0afc45102bd 0x11040014023889e 0x76220801c8007)) (q (w 0x6420e2c1e90971 0xdfc1aa405180a2 0x11e42728476841f 0xca426d422589e6) (w 0x8c61a3833c8453 0x3fa084c10906b5 0x1162119c1a5001a 0x116a0cdc19d0336)))))) (q (q (q (q (q (w 0x66e0cd8461034a 0x67615182a10839 0x118211bc17b0311 0x2b211cc1a10332) (w 0xc84245423b8852 0x6f60de84f484a7 0x107212ac175079d 0x72c130c1e103be)) (q (w 0xf6c1c7836706d2 0xd9c208427d87be 0x62a142c3310932 0x37c114428983ba) (w 0x724067817e81bf 0xa7e0278190853b 0xa8619582b7079d 0xb4a153c04f0579))) (q (q (w 0x9f428342d385c2 0x34c19181a10662 0x126413c841084fb 0x96416942798666) (w 0xb4e15c813284b3 0x64602781a90321 0xf52177c3830939 0x104212cc35b04b2)) (q (w 0xb4424c82f185c6 0xcc424783c9070e 0x123412c836306de 0x71c0e581c9036a) (w 0xdf4069850704fa 0xf7c1ed81e103be 0x6d623381a1090e 0x68412cc1750539)))) (q (q (q (w 0xcae1798486853b 0x6d62448491036a 0x141a19bc0d30669 0x29c01c433b81a6) (w 0x474090800b0056 0xb5c13782710272 0xf4c13f835b06ba 0xf405683088073)) (q (w 0x88421482a304ee 0xe1c24c814f0822 0xcc42478325064e 0xf541b1836f066a) (w 0x7840ef837d0072 0x9f41ef83db091a 0xcec0e481cb038e 0x34c0ba81830076))) (q (q (w 0xe4414241218342 0xe5413c42218646 0x9e6069832109de 0x2c06380f10055) (w 0x9bc1ac827101b2 0xddc1ba807300ee 0xe41ea82db05b2 0x88424682790916)) (q (w 0xe623380d306fa 0x1ce191836706ad 0x36c05c80a70329 0x86c10b80fb0352) (w 0x1de1da816d02c6 0x3661b582a3076d 0xf54175807704fd 0x123406c848f06de))))) (q (q (q (q (w 0x53c208843500e6 0x77c0d984710932 0xe41ee849d03b6 0xec09082f905ee) (w 0x71c0e581c90306 0x119c0d080d30676 0xe60da849102ea 0x122039c28d0609)) (q (w 0x1260c58103037a 0x12f203bc1db053d 0xe424440f1858e 0x3ee19384068073) (w 0xc12090c3470981 0xbdc03941b3833a 0x6d61a9811880e7 0x116203bc1a900ed))) (q (q (w 0xc403741bd853e 0xe0c24740998132 0x21c11d41c98916 0x1ce0398307029e) (w 0x1262043c17b0511 0x13a2110c1e103be 0xc3405480650076 0x6a41fd848f054a)) (q (w 0xaf41638019090a 0xe422f81a1009e 0x3c12740a982ea 0xa941c4814f081a) (w 0x3c1fd846a801f 0x8d4232807707ba 0x13c15e82c1058e 0x3e22c82f905ee)))) (q (q (q (w 0x1164007807707bd 0x100a007c0390152 0x72c01f407781b2 0x53c03b403f82ea) (w 0xbdc17c81df07b2 0x46405e80fc80ef 0x1bc0dc81bb02fa 0x67c0ba803d00b6)) (q (w 0x109c0c3830d09d2 0xe041c48499033a 0x123c01f807707ba 0x5d40cf829d07f6) (w 0x119c17b82f9059a 0x123c01f81b280b7 0x7840cf829d07f6 0x16c23383df03be))) (q (q (w 0x13a2007c039001e 0x1274024818b005e 0x5d423881a103ba 0x6ea017c2f705f2) (w 0x61c1c0806f0232 0x37424c848f084e 0x8dc08183fb008a 0x77424e803f0316)) (q (w 0xbc0cf8471053a 0xbdc17c82cd02ea 0x13cc238402f88ce 0x3e01c800f005e) (w 0x6a40328209053d 0xaf41638019009e 0x61c08c402f809e 0x6ec1c080dd0932)))))))) (q (q (q (q (q (q (q (w 0x77424e82370206 0xfec247802f08e2 0xa7416d806b006a 0xb840ba845f0342) (w 0x1042017c2f705f2 0xf6411083b704f6 0x32c05f8332806b 0x61c208811904ee)) (q (w 0x6ec1c083890932 0xfec247803507ba 0xa7416d806b007e 0xb840ba802f033e) (w 0x119c18182f705f2 0x2b40ce830a805f 0xd40e5808a806b 0xe1c0af842b053a))) (q (q (w 0x5d40d083fb091e 0xf7c0ef81e107b6 0x9ec13b833680b7 0xe1c01f84990822) (w 0x67c14e83fb091e 0x77c0f083db00b6 0x3c017846707be 0x72c0c0400f8072)) (q (w 0x10ac0ba803500e6 0x7841ed838702be 0xbc2017c3df03be 0x88414e802f05ca) (w 0x6841fd848f070e 0xbe1ef83db090e 0x10440ce82e30609 0x123c1c3803f0442)))) (q (q (q (w 0x67c24383fb053a 0x77c0f083db005e 0x3c195846707be 0x113417f400f8072) (w 0x3c244402f82be 0xb9403682d0801f 0xe6071822e806b 0xf72007c00f0921)) (q (w 0xf407d405b8712 0x34c1b581830662 0x1b6161849a80cb 0x196110806504c1) (w 0x13aa037c3fd001d 0x1ce05b81a9058a 0xfc0ba825900c9 0xb9c18c4065833e))) (q (q (w 0x3f40a2816280ef 0xe041ee408b81fe 0x2b6264848a8153 0xb0c15d82350482) (w 0x20401b82bc817f 0x2fc00740cb8162 0x1dc06582da817f 0x123a03bc0a105ce)) (q (w 0x1cc22f40a1817e 0x64032c47100ca 0xf7c27983db070e 0xd8c1ea40bf801e) (w 0x16e0ef805a8197 0xb1406d84f908bd 0x121c0698077067e 0x1de0d081b10916))))) (q (q (q (q (w 0x10441b5822d066d 0xa7419d84990396 0xe0c03b82fd0342 0x1de02d837d0522) (w 0xb9c0e380cb076d 0x194243833b051a 0xbec0d0849d07ba 0x1dc1ee849d00ca)) (q (w 0x2fc00c8351090a 0x284037848f001e 0x34c27b406588ce 0x1de157831e80df) (w 0x152050c2fb07b5 0xfdc1f440bf814a 0xc9c0bb83ce8197 0x38e13a822e81bb))) (q (q (w 0xcc207ec0d509c1 0x4a41ae411981a6 0x78c08183dc82bf 0xe1c17b83da8207) (w 0x6061f8826482fb 0x6fa03dc1e100f5 0x71c1ea419d83a6 0x67e198817f06c6)) (q (w 0x97a0d9c1f90195 0xfec26741b98446 0x73409d843c838f 0x794023818a8277) (w 0x62c04d83de808f 0x12ec017409b83ca 0xa3c19c418b87be 0x3b607683428397)))) (q (q (q (w 0x7960d4804f0985 0xf72104c3ef07d1 0x111c11742218716 0x57e1d3815e845f) (w 0x8ee06681770305 0x5fa05ec0bd01cd 0x2e2073c19902e6 0xffc18f4095812a)) (q (w 0x5bc1e3424f8562 0xebc1f3425987f6 0x7e41f4425f87e2 0x9de15b82d284cb) (w 0xf0213cc36506a9 0xe241f0427b82de 0xa441db427d83c6 0x78c1ee427f8516))) (q (q (w 0x10c03341e38712 0x89c124403b8076 0x89e1b6840280cf 0xeda142c321065d) (w 0x2ec198428986ca 0x3a40c740bb864e 0xa3e095835c81d3 0x2fa14ec1dd046d)) (q (w 0xa5c03340bf806e 0x38e11180e280cf 0x9e2111c32909bd 0xda407e42798646) (w 0x1961eb806481fb 0xf9214bc15d0761 0xdc040429f8752 0x2060698462806f)))))) (q (q (q (q (q (w 0x87a075c0eb09a1 0xe841f242a382da 0xde0528036854b 0x296004826d0259) (w 0xda079c15b01e5 0xb7c16082d90126 0xdd41ae415b8532 0x7440e78020858f)) (q (w 0x49e093802a83a3 0x402050c3870141 0xd2412c410183aa 0xb4e0a9817085a3) (w 0xf0a0d2c1a509f1 0x7cc0ca415582aa 0x134015419580a6 0xb960f8821c85c7))) (q (q (w 0x119a03bc3ff00ed 0xffc1e1406f80de 0x5740ac835c85e3 0x49609280c682b3) (w 0x80217bc16d09c5 0x5740aa42fb8052 0xbee01382fa82ab 0xbf623d80650921)) (q (w 0x11c217fc12306bd 0x49c1ae430383ba 0x11fc2798474824f 0x11e42798482860b) (w 0x232182c3050706 0xc1e10b821b035a 0x120a0a0c1650281 0xc141ed416589ca)))) (q (q (q (w 0x8940b28480860b 0x496092802a82cb 0xf52063c11f018d 0x50208fc1d307f6) (w 0x34c233411b8236 0x8960b4821a8283 0x46e0e8811b0041 0xc260df8151042d)) (q (w 0x8920e1c1d10385 0x564106422583d6 0x73c03480c6841b 0x73e0cc8470818f) (w 0xc2e15882c3062d 0x2a15fc30f057d 0x12fa028c0e900a2 0xfec1ea821f0166))) (q (q (w 0x7ac18381c08167 0x66426b430783a6 0xc5e047810a861b 0x3160ab80c501ed) (w 0xee20abc3fd07a9 0xc661c2813f028a 0x85205ac0b50635 0xca4107416b82d6)) (q (w 0xa5c14d815a841f 0x12420adc3e507d2 0x11ea10ac48d0716 0x1c02a42978606) (w 0x15613a81b8800f 0xbda052c0290149 0x7ac18441b986f6 0x59e0b3830684eb))))) (q (q (q (q (w 0xa6e1b680d5094d 0x1232156c2ad06f1 0x54c07b42f786fe 0x3fa07bc1150222) (w 0x10342018011019e 0x119c06f84708023 0x122a067c48b091a 0x7bc1f44111842a)) (q (w 0x54e1948356822b 0x7be24783810919 0xfb210ac1390259 0x86a181c3ab03ee) (w 0xd2c0764307812a 0x7ee0fd850481db 0x97c0adc3f102b5 0x7ee097830303f6))) (q (q (w 0x141208ac3f10229 0xea427e430383f2 0x7ec181802a8613 0x7ec1f883ac83f7) (w 0x128408a815a8607 0x7ec184830303f6 0x56e1c08278822b 0xc720fdc2e30579)) (q (w 0xf40c14279852a 0x89a01ec1a302f2 0xe341aa422786d6 0x134135425b84b6) (w 0xd02026c0f10242 0x48c16340f181e6 0x4dc09d401f803e 0x3ce0c1817f0112)))) (q (q (q (w 0xaa090c2f7091d 0x4e40b8413783fe 0x4ee11f82308273 0x5c61fe84b10431) (w 0x4361a4816f0219 0xb0415e82410595 0x8c60f6802a83ff 0x8fe1d283a70055)) (q (w 0xaa14ac2450575 0x2d20fbc1f903ee 0xe9402e40b587fe 0xd7414c835e80bb) (w 0xe6c1cc82308533 0x3c6078833c85c7 0x5320b4c16905c9 0x2dc0f9817105da))) (q (q (w 0x75e0eb82a282e3 0xac15582c5063d 0x5a605b816902e2 0x5a40b8c1d70505) (w 0x118a0b4c459016e 0x7d40f4846d00ca 0x4f4169818f00cb 0x5a4032821d0432)) (q (w 0x6f209ec459016e 0x68c09e83ff00ca 0x6f2032c1970472 0x8e40f481970346) (w 0x3c0fa8190827b 0x116411c813d08c6 0xaa032c0650346 0x70209ec3e903f2))))))) (q (q (q (q (q (q (w 0x941d941698126 0xa5c2484025804e 0x6f617684b08323 0x2520ebc31302e1) (w 0x25610f82170146 0x16417a82b90069 0x5840a78401003a 0x20a00ec443088e)) (q (w 0xb40054005800a 0xd603f800a805b 0x422005c0750015 0xca412d4059872e) (w 0x1fe16282a680eb 0xdec25f82870169 0x5bc158834d078e 0x28e0fb83e88107))) (q (q (w 0x26a0b0c3930959 0x72a0ccc19902e6 0xaa0e5c4cb0726 0x93a0fac1f103e6) (w 0x13c0c941f78592 0x7e614082b28327 0xeca0c9c1ab0325 0xaa048c3c10122)) (q (w 0x7a40c741ab8552 0x8e61a4827a8433 0xfcc0d9814707c9 0xc540a382f08367) (w 0x2c010424f8162 0x96e1a6827a8017 0x12c03882670041 0x95a025c12b0246)))) (q (q (q (w 0xaa12bc2410586 0x2dc0fb412f825e 0x6ec042809883ef 0x54409c4085836e) (w 0x6ec09881b48133 0xc421983cf0a1a 0xa4402480230066 0x77404381030136)) (q (w 0x8e0bd849d09e6 0xc61fa82a5025d 0x1332019c36701e5 0xa601481a703ea) (w 0x55a081c1fd026d 0x12ac072412f8962 0xe1c24c40e589ea 0x1ce00c80728263))) (q (q (w 0x3641dc801d01c5 0x761bf820f02a6 0x8ba06cc1a109d1 0x5dc0bc83330006) (w 0x61c24c40038796 0x4de0dc828281c7 0x41a09cc3d70221 0x97400e4107835a)) (q (w 0xaa00ec20f00ea 0x128408140758252 0x7ac11841038412 0xf54105831a82a3) (w 0x294005415387fa 0x48c025802b04c6 0x2d425f400b8252 0x12e1ff813707aa))))) (q (q (q (q (w 0x382052c00b06b5 0x4ba05ac087008e 0xc2070c3ff029a 0x79a018c3f504ca) (w 0xa7c05141378296 0x41402e40a387e2 0x143a082c1db02a2 0x176077805d03ea)) (q (w 0xfc412f83ad0279 0x4f626a830c81df 0x4ca042c0bd0109 0x402440bd82f2) (w 0x625d817b0046 0x5fc024c089044d 0x4ce069811901b2 0x121a071c0e3022d))) (q (q (w 0x2541ea4115822a 0x296052835c812b 0x45e08781ad002d 0x52e0c781a7001d) (w 0xb0414982510491 0x55e16f8486829b 0x121a0bcc2dd090d 0x4ac005418785b2)) (q (w 0x4ae1ce813a8017 0x3aa041c3fd0105 0xff40b840eb83e2 0x5c618881d68277) (w 0x3c204bc09702d1 0x121a004c009048a 0x9c424340f184d2 0x63e137848682d3)))) (q (q (q (w 0x121a0dac2e7090d 0x1f424341b785d2 0x1e603c848680fb 0x121a0dcc2d7090d) (w 0xd424341bb85d6 0x75e16d8486806b 0x120f3c2cd04e5 0xa3c0524005859a)) (q (w 0x106020848e814b 0xb020f5c07d0381 0x86c12180b900be 0x5b40158035042e) (w 0x1f4010811b018e 0x7040dd81b7011e 0xfec0e9811f033a 0x31e0db802080bf))) (q (q (w 0x9d410b80690429 0x46e0f481bf0432 0x38a063c1bb018d 0x45c08640e38292) (w 0x684032410d82de 0x45e03c817880cb 0x33406a83190039 0x61a00ec4f7050a)) (q (w 0x63c0c340d581e2 0x5e60c7835a8293 0x12fc1fd81d9020d 0x6d41ea41a182de) (w 0x3c401041d987fa 0xe940bc41f186b6 0x2ac09883da82f3 0x74406140ab83c6)))))) (q (q (q (q (q (w 0x5a407881510056 0x57c147835b031e 0x4c616281fa8187 0xe940a881eb0055) (w 0x30e0e980c302be 0xbfc0a881b90385 0x31418b415f8246 0x70e14c815e8373)) (q (w 0x8041ea81f902a9 0x5561fd820305f6 0x3161a780c5021d 0xb1c136811d0055) (w 0xb52084c1470212 0x38c252410f879a 0x476133835a81c7 0x38a05ec1770179))) (q (q (w 0x2a41c0827f013a 0x6d40c340e389ca 0x7461ba81f082ef 0x75c07880790041) (w 0x49a0f5c28302ee 0xac01a81bf02ba 0x5a40ea812300fa 0x5dc0f581d70292)) (q (w 0x3f40714035836a 0xddc01a40e381ba 0x27409b403583d6 0xd405083dd07b6) (w 0xc8c24640358362 0xb0416280be81fb 0x75c18580670576 0x49e1fc81b502ee)))) (q (q (q (w 0x12fc09bc07903ad 0x9740874169836a 0x136402a815a821f 0x7440dd813680ab) (w 0x72408941bf803e 0x3560db80d483a3 0x4021805703fd 0x34419841d5810e)) (q (w 0x44a068c32306d2 0x11c2088c4890222 0x10400e413d827a 0xdd200ec48f091a) (w 0x7b41ea81c100e2 0x7740c5407183a6 0xf520c5c05b0136 0xd8c19681eb89ce))) (q (q (w 0xc8c12a80e283db 0x522071c48d0082 0x4c03741f1836a 0x77c017406f891a) (w 0x11ec14582cf013a 0xa240ad80a909ca 0x12340f780e300de 0xbe2488301091e)) (q (w 0x1b415a84b102a5 0x6d40bb81f101e2 0xd44004802c813b 0x74c00981050182) (w 0x114011400988e2 0xa540164023810e 0x41400480c10586 0x3ec011847b03a6))))) (q (q (q (q (w 0x12640b980dd079e 0x284238819903c6 0x26247809d039e 0x8ec0bf80490661) (w 0x241e48277019a 0x5cc0cc84f5029e 0x73c050847103c6 0xd2004c48f013a)) (q (w 0x69417e80db0966 0x117c2338141090a 0x17403f8185091e 0x174036835100da) (w 0x11ea004c02f0012 0x13b417784670026 0x94c238848b0392 0x134417e4023891e))) (q (q (w 0x4fc0ed80db006a 0x123c24581c9095e 0xbc0048023030a 0x8e03880748013) (w 0x12ba004c0090921 0xb6247848b0322 0x4040ce82830045 0x11c2011c3fd02a2)) (q (w 0x12d2017c19109e2 0x122400980358322 0x1c411f81be808b 0x57a024c0c307a2) (w 0x6dc1e9802102f2 0x70a024c0490376 0x6dc1ba80210246 0x63c015406d8376)))) (q (q (q (w 0xdd40b38071022e 0x312038c06d07a2 0x67406b80f70422 0xd3c0e980c10202) (w 0x5440dc829880eb 0x30c03a8205040e 0x74c036807107aa 0x12740ee81d480eb)) (q (w 0x73c165802e80ff 0x11400b80750a16 0x2fc0ab402f8012 0x1d615d82bd00ce) (w 0x124c239818b08f9 0xb403f847a813b 0x4c0b282f908e2 0x240178489039e))) (q (q (w 0x75c03e802a805b 0x1b4038820d0292 0xf6c1be823c805f 0x1224179806d860a) (w 0x4c036802c80e3 0xbbc03f848a80db 0xbe4247847108f6 0xb4038809d00da)) (q (w 0x240e780130a16 0x5ec0ee8084805b 0x1b6177829d010e 0x53c038c0fb0265) (w 0xf404d817d0156 0x119c22f814102e6 0xb4244819b04fa 0x21624784710012))))))))) (q (q (q (q (q (q (q (w 0x724245825309d9 0x122417984670092 0x11c40428009005a 0x1262024c48f00de) (w 0x5f40f1814f00e2 0x11740408047007a 0x3c23e846f08c6 0xb4024819b0a16)) (q (w 0x3c241403d8012 0x1240168009007a 0xbe0e9802e805b 0xef419b824d0021) (w 0x4d4113801b01fe 0x39c044843b039a 0x66406980d9029e 0x3ca008c1e302e6))) (q (q (w 0xe1c14683b706d6 0x11a40b980d30022 0x6e0d8805708e6 0x30a008c01108cd) (w 0x5f4008403d86ea 0x4c00d81b100ae 0x73c2388009005a 0x424e4011891e)) (q (w 0x11cc23e809b03ba 0x12ac036847a8003 0x26c24c84f5084e 0xd407c817d03c6) (w 0xb402b850b0002 0xbf40048011039e 0x624784710022 0x784072836b0175)))) (q (q (q (w 0x12bc26281cb04c2 0xfc02d829b0642 0x61423d845f0916 0x4009805d01f2) (w 0x6e0d1845e8023 0xf4405240118022 0xb60e283db06fa 0xb201ac0790079)) (q (w 0x26410d803505e6 0x7a40e2808d033a 0x82016c00903a6 0xb40e8807901aa) (w 0xbf40f481c50202 0x2400080110912 0x7bc08980548023 0x16c24c818d091a))) (q (q (w 0x4b2010c07b02fa 0x674014816b01d2 0x74c0f481c5011a 0x8423d4029834e) (w 0x4400084890052 0x1bc17e40218012 0x11ea008c0110042 0x86000801103ca)) (q (w 0x13c16082350159 0x24010800f0326 0x672000c0110002 0x4247400983d2) (w 0x4607780018922 0x10400e812109b9 0x122405181150916 0x60409e401d8002))))) (q (q (q (q (w 0x400e80cb03b6 0x41cf848f0022 0xe5c1b782388003 0x5c269401187f6) (w 0xaf200ec1a70326 0xd8c0f682d1061e 0x43406483330662 0x21c14e804301b6)) (q (w 0x11c40b9847b0646 0xfec2488013091a 0x740e7801101de 0x40b783490106) (w 0x13cc17c807e8023 0x1244009847108f6 0x5bc00e81cf0912 0x44000834901de))) (q (q (w 0x8605381fe803b 0x9ac1e280ed0355 0x90415684b10042 0x5bc1fd801d0426) (w 0x4600880010692 0x117c11b81610169 0x76c24284710916 0x6f41e7821b056e)) (q (w 0x8c070850b08f6 0xdbc1fd80270162 0x1c15f401d839e 0xaac0f38067025e) (w 0x51c271835b055e 0x1e1b78253003a 0x7605881f30439 0x51c01582ab09c5)))) (q (q (q (w 0xfec0d380eb003a 0x124200ec36f02de 0x6cc00e8127000e 0x4041801102de) (w 0x6241f180b4800f 0x117c23d850b0542 0x12340c884710916 0x49c0e783d70026)) (q (w 0x760088001000e 0x129a010c1d30235 0x5c4064833303da 0x8d406d82bb0216) (w 0x11ec0ba82230452 0x4c246848b0036 0x125400b816f07f6 0x440008083000e))) (q (q (w 0xc4248801d034e 0x1dc09740078002 0x6840d682c50276 0x1e0008007016e) (w 0xdf40ed811d00a1 0x1224179811307be 0x1140d380950962 0x1c018816f07f6)) (q (w 0x144a00bc00106de 0x1d40298067028e 0x400b82bd0576 0x5e00382cb0022) (w 0x400dc0310221 0x7600b80070022 0x61c0ab81bb006d 0xa415e82bb00ce)))))) (q (q (q (q (q (w 0x122c0c88220804f 0x9c0098029891a 0x40188017003a 0x124400382cb0022) (w 0x94200bc0010062 0x96c12c8147014e 0xfec15684b106de 0x6a00ec16f069a)) (q (w 0x5c00e80070022 0x574183401b8002 0x96c04883d5004a 0xd341fd82ad0962) (w 0x2340eb402582de 0x4dc01481a7043e 0xab4258801b018e 0xdec0b7834d07f6))) (q (q (w 0x5c00e8025097e 0x40188011000e 0x5e00080310922 0x51c027814d09c5) (w 0x31c05781550212 0x2cc083821f038e 0xfec01780d50962 0x6b40d0803102de)) (q (w 0x474258401b803a 0x76c0c88051042e 0xbcc08983df06fa 0x5bc1fd84890026) (w 0x6c0d681a10062 0x40088007002e 0x5e00080310922 0x36c0ed814b0321)))) (q (q (q (w 0x122c23d813f0442 0xc409c8013091a 0x400b80070022 0x1e00080310922) (w 0x460e9816903b1 0x47c10d816d018d 0x1f40d484bf0172 0x7a40e2802100f2)) (q (w 0x11ea009c3fb03a6 0x40c0038017801e 0x3d40ca401b8002 0x24c2898059028e) (w 0x47c060800b0252 0x74c0f481c50012 0x4003836f0036 0x3421c808a803b))) (q (q (w 0x13bc24b400d813e 0xefc1f5811108da 0x1404b811f06c6 0x4b40348195024a) (w 0x23c112821b02da 0x240f28013011a 0x6c0e981e9038a 0xfec0038103003a)) (q (w 0xcc08c40058002 0x11c407e81730282 0x12340e7800708ce 0x11ec00584b88013) (w 0x241b7851306ba 0x12d41ed81db06fa 0x1400382f3001e 0x124424480010062))))) (q (q (q (q (w 0x33a004c0010062 0x1e425f400b800e 0x4e0e9805f0382 0x5b41df80c7023d) (w 0xb2c0308063043e 0xfac09582bb0582 0x2c0098151048e 0xfec007847b03a6)) (q (w 0x1400481150002 0x2408a8491000e 0x6fc1718012800b 0x4540038005002e) (w 0x10da002c0010012 0x5140b180f3017a 0x694119822d0456 0x34c19984850662))) (q (q (w 0x194004c0d10646 0xa005c1b1000e 0xf5407982e1021e 0x34c198836306ce) (w 0xff419181d30362 0x2c12581c500d6 0x11c40038065076a 0x32001c48d08be)) (q (w 0xccc242803f045a 0x34419180d30012 0x50a004c00700ca 0x5d401f82a10072) (w 0xccc198847b06ce 0x92c068832301a6 0x1c03283b50012 0x123422f80050006)))) (q (q (q (w 0x1ca001c00708ce 0x6a4005c13b03ee 0x5d409d81ec801b 0xcc4238847b0352) (w 0x2dc1fe80d30666 0x73a007c0050646 0x1c00781970016 0x2e0028003016e)) (q (w 0x1c005800d08ed 0x2e0028003016e 0x74c23881a90235 0x1400183fd0016) (w 0x2c00684608017 0x140038003016e 0xac41a382568007 0x117c06f80090916))) (q (q (w 0x1c00a83b5000a 0x6401d4009891a 0xb140268183010e 0x11ec06f848b01a6) (w 0x2405b81cf000e 0x12340c2850b000a 0x9e4025400b8006 0xff416281310556)) (q (w 0x2c0e98225016e 0x141fe8009016e 0xe00384670006 0xe00180310921) (w 0xc8c0a08175033d 0x11ec0da83fd000e 0x2624680050022 0x24005c00700c9))))))) (q (q (w 0xaac0fa40038006 0x7a004c3fd063a 0x47c01182830732 0xff40f5400d86de) (w 0x11ec0ba80d306de 0x51c025400f801a 0x86c00481f3061e 0x6f41fe836f049e)) (q (w 0x6ba004c28302da 0x56400482fb0262 0x5b4127821f0436 0x1c00781bd0506) (w 0x341b781b307fa 0x119c0058003000a 0x1000e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2173067 : (runProg 5 (evenMask 217) (s2173067,get4 s2173067 0) p2173067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  intro h32 h42 h44 h50 h52 h58 h59 h61 h64 h96 h107 h111 h114 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2173067 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1586,Z3317,(R u1 Z15 1)⟩,⟨(R Z627 u69 69),(R u70 Z1946 70),Z4085,(R Z627 u69 69)⟩,⟨Z982,Z2435,Z982,Z982⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z2808,(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u1 Z1644 1),Z3386,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z717 71),Z2019,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1037,(R u57 (R u50 Z2490 50) 57),Z1037,Z1037⟩,⟨(R u60 (R u26 Z1390 26) 60),Z2840,(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u107 Z1780 107),Z3613,(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨(R u65 Z821 65),(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1105,(R (R Z2644 u113 113) u123 123),Z1105,Z1105⟩,⟨(R (R Z1477 u89 89) u125 125),Z2907,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z560,Z1880,Z4033,Z560⟩,⟨Z913,Z2329,Z913,Z913⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R Z2752 u113 113) u125 125),(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,⟨Z1550,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1550,Z1550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1623 96),Z3321,(R u65 Z33 65)⟩,⟨(R u6 Z650 6),Z1958,(R (R Z4115 u42 42) u106 106),(R u6 Z650 6)⟩,⟨Z995,(R (R Z2459 u64 64) u176 176),Z995,Z995⟩,⟨(R (R Z1344 u59 59) u155 155),Z2815,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z313 71),Z1693,Z3469,(R u71 Z313 71)⟩,⟨Z739,Z2043,Z739,Z739⟩,⟨Z1045,(R u57 Z2499 57),Z1045,Z1045⟩,⟨(R u96 Z1407 96),Z2846,(R u96 Z1407 96),(R u96 Z1407 96)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R Z1795 u67 67),Z3642,(R (R Z496 u3 3) u43 43)⟩,⟨Z845,Z2267,Z845,Z845⟩,⟨(R u7 Z1124 7),Z2680,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R u26 Z1486 26),(R u57 Z2926 57),(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩,⟨⟨Z578,Z1886,Z4040,Z578⟩,⟨Z926,(R u126 Z2363 126),Z926,Z926⟩,⟨(R u96 Z1198 96),(R u50 Z2760 50),(R u96 Z1198 96),(R u96 Z1198 96)⟩,⟨(R u96 Z1561 96),(R (R (R Z3260 u111 111) u123 123) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u96 Z1631 96),Z3373,(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z667 70),(R u7 Z1978 7),(R (R Z4122 u42 42) u106 106),(R u70 Z667 70)⟩,⟨Z1001,Z2473,Z1001,Z1001⟩,⟨(R (R Z1371 u89 89) u123 123),Z2821,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z379 1),Z1720,Z3519,(R u1 Z379 1)⟩,⟨(R u96 Z775 96),Z2054,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u6 Z1065 6),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1428,Z2855,Z1428,Z1428⟩⟩,⟨⟨(R u107 Z516 107),Z1830,Z3823,(R u107 Z516 107)⟩,⟨(R u50 Z858 50),(R (R Z2299 u61 61) u173 173),(R u50 Z858 50),(R u50 Z858 50)⟩,⟨(R u71 Z1139 71),(R (R Z2699 u114 114) u124 124),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u96 Z1510 96),(R u126 (R u122 Z3195 122) 126),(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩,⟨⟨Z609,Z1895,(R (R Z4066 u42 42) u106 106),Z609⟩,⟨Z937,(R Z2377 u106 106),Z937,Z937⟩,⟨(R Z1212 u72 72),Z2782,(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨(R u96 Z1565 96),(R u126 (R u96 Z3294 96) 126),(R u96 Z1565 96),(R u96 Z1565 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z1636 96),Z3380,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z697 7),(R u71 Z2000 71),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1027 u5 5),(R Z2484 u111 111),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u60 (R u26 Z1379 26) 60),Z2835,(R u60 (R u26 Z1379 26) 60),(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1768 u3 3) u43 43),Z3550,(R (R Z417 u89 89) u105 105)⟩,⟨(R Z787 u72 72),(R u57 Z2083 57),(R Z787 u72 72),(R Z787 u72 72)⟩,⟨(R u70 Z1086 70),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R (R Z1451 u61 61) u157 157),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨Z532,Z1852,Z4015,Z532⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z2323 u105 105) u111 111) u125 125),(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1150 71),Z2736,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u126 (R u96 Z1523 96) 126),Z3231,(R u126 (R u96 Z1523 96) 126),(R u126 (R u96 Z1523 96) 126)⟩⟩,⟨⟨Z616,(R u6 Z1924 6),Z4073,Z616⟩,⟨Z951,Z2392,Z951,Z951⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u126 Z2793 126),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,⟨(R u96 Z1570 96),(R u126 Z3304 126),(R u96 Z1570 96),(R u96 Z1570 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u96 Z1616 96),Z3318,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z628 u69 69),(R u70 Z1949 70),Z4086,(R Z628 u69 69)⟩,⟨Z984,Z2437,Z984,Z984⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),Z2811,(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u1 Z1647 1),Z3388,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z720 71),Z2025,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1039,(R u57 (R u50 Z2493 50) 57),Z1039,Z1039⟩,⟨(R u60 (R u26 Z1391 26) 60),Z2841,(R u60 (R u26 Z1391 26) 60),(R u60 (R u26 Z1391 26) 60)⟩⟩,⟨⟨Z474,(R u107 Z1783 107),Z3632,Z474⟩,⟨(R u65 Z824 65),(R u107 Z2254 107),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u7 Z1113 7),(R Z2645 u123 123),(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨(R Z1478 u125 125),Z2909,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z563,Z1881,Z4034,Z563⟩,⟨Z916,Z2331,Z916,Z916⟩,⟨(R (R Z1187 u8 8) u32 32),Z2753,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,⟨Z1552,(R (R (R Z3237 u59 59) u61 61) u191 191),Z1552,Z1552⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u96 Z1626 96),Z3327,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z651 6),(R u7 Z1967 7),(R (R Z4117 u42 42) u106 106),(R u6 Z651 6)⟩,⟨Z998,(R (R (R Z2460 u44 44) u64 64) u176 176),Z998,Z998⟩,⟨(R (R Z1345 u59 59) u155 155),Z2817,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u50 Z1696 50),Z3472,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z746,Z2045,Z746,Z746⟩,⟨Z1048,(R u57 Z2505 57),Z1048,Z1048⟩,⟨Z1409,Z2847,Z1409,Z1409⟩⟩,⟨⟨(R u107 Z504 107),Z1799,Z3663,(R u107 Z504 107)⟩,⟨(R u26 Z847 26),(R (R Z2275 u106 106) u124 124),(R u26 Z847 26),(R u26 Z847 26)⟩,⟨(R u7 Z1127 7),Z2683,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u26 Z1487 26),(R u57 Z2927 57),(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩,⟨⟨Z580,Z1889,Z4044,Z580⟩,⟨Z929,(R u126 Z2365 126),Z929,Z929⟩,⟨(R u96 Z1200 96),(R u50 Z2765 50),(R u96 Z1200 96),(R u96 Z1200 96)⟩,⟨(R u96 Z1562 96),(R (R Z3262 u111 111) u123 123),(R u96 Z1562 96),(R u96 Z1562 96)⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1633 96),Z3375,Z187⟩,⟨(R u70 Z668 70),(R u71 Z1991 71),Z4143,(R u70 Z668 70)⟩,⟨Z1002,Z2474,Z1002,Z1002⟩,⟨(R (R Z1372 u89 89) u123 123),Z2823,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z383 1),(R (R (R Z1744 u66 66) u106 106) u114 114),Z3524,(R u1 Z383 1)⟩,⟨(R u96 Z777 96),(R Z2059 u72 72),(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u6 Z1069 6),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1430,Z2858,Z1430,Z1430⟩⟩,⟨⟨(R u107 Z519 107),Z1847,Z3854,(R u107 Z519 107)⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R Z2300 u61 61) u173 173),(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1142 71),Z2713,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u126 (R u96 Z1511 96) 126),(R u126 (R u122 Z3201 122) 126),(R u126 (R u96 Z1511 96) 126),(R u126 (R u96 Z1511 96) 126)⟩⟩,⟨⟨Z610,(R Z1900 u69 69),Z4069,Z610⟩,⟨(R Z945 u67 67),Z2385,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2783,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,⟨(R u96 Z1566 96),Z3298,(R u96 Z1566 96),(R u96 Z1566 96)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z1637 96),Z3382,(R u6 Z263 6)⟩,⟨(R u7 Z704 7),(R u71 Z2003 71),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1032,(R Z2485 u111 111),Z1032,Z1032⟩,⟨(R u60 Z1384 60),Z2836,(R u60 Z1384 60),(R u60 Z1384 60)⟩⟩,⟨⟨Z421,(R u107 Z1774 107),Z3598,Z421⟩,⟨(R u1 Z795 1),(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u70 Z1089 70),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R (R Z1454 u61 61) u157 157),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩⟩,⟨⟨Z538,Z1866,Z4017,Z538⟩,⟨Z898,(R (R (R Z2325 u105 105) u111 111) u125 125),Z898,Z898⟩,⟨(R u71 Z1155 71),(R (R Z2747 u113 113) u125 125),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1534,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1534,Z1534⟩⟩,⟨⟨Z618,(R u6 Z1925 6),(R (R Z4079 u42 42) u106 106),Z618⟩,⟨(R (R Z973 u52 52) u148 148),Z2396,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,⟨(R u57 Z1229 57),(R u126 Z2794 126),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1575,(R u126 (R u96 Z3305 96) 126),Z1575,Z1575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z1620 96),Z3319,(R u65 Z31 65)⟩,⟨(R u6 Z641 6),(R u70 Z1950 70),(R (R Z4102 u42 42) u106 106),(R u6 Z641 6)⟩,⟨Z986,(R (R (R Z2456 u44 44) u64 64) u176 176),Z986,Z986⟩,⟨Z1322,Z2813,Z1322,Z1322⟩⟩,⟨⟨(R u71 Z311 71),(R u1 Z1655 1),Z3425,(R u71 Z311 71)⟩,⟨(R u71 Z723 71),Z2028,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1041,(R u57 (R u50 Z2496 50) 57),Z1041,Z1041⟩,⟨(R u60 Z1395 60),Z2844,(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩,⟨⟨Z477,(R u107 Z1786 107),Z3635,Z477⟩,⟨(R u65 Z830 65),(R u107 Z2256 107),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u7 Z1116 7),(R (R Z2646 u113 113) u123 123),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2910,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z574,Z1883,Z4036,Z574⟩,⟨(R Z919 u3 3),Z2333,(R Z919 u3 3),(R Z919 u3 3)⟩,⟨(R u96 Z1191 96),(R u50 Z2754 50),(R u96 Z1191 96),(R u96 Z1191 96)⟩,⟨Z1553,(R (R (R Z3258 u111 111) u123 123) u125 125),Z1553,Z1553⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1628 96),Z3351,Z161⟩,⟨(R u70 Z661 70),(R u7 Z1968 7),(R (R Z4118 u42 42) u106 106),(R u70 Z661 70)⟩,⟨Z999,(R (R (R Z2461 u44 44) u64 64) u176 176),Z999,Z999⟩,⟨(R (R Z1346 u59 59) u155 155),Z2818,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨Z368,(R u50 Z1705 50),Z3501,Z368⟩,⟨(R (R Z760 u8 8) u32 32),Z2049,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨(R Z1053 u69 69),(R u50 Z2560 50),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u96 Z1418 96),Z2849,(R u96 Z1418 96),(R u96 Z1418 96)⟩⟩,⟨⟨(R u107 Z507 107),Z1812,Z3754,(R u107 Z507 107)⟩,⟨(R u50 (R u26 Z854 26) 50),Z2276,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,⟨(R u7 Z1129 7),Z2692,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R (R Z1505 u32 32) u62 62),(R u57 Z2928 57),(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩⟩,⟨⟨Z590,Z1890,Z4047,Z590⟩,⟨Z931,(R u126 Z2369 126),Z931,Z931⟩,⟨(R u96 Z1204 96),(R u50 Z2766 50),(R u96 Z1204 96),(R u96 Z1204 96)⟩,⟨(R u96 Z1563 96),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u96 Z1563 96),(R u96 Z1563 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u96 Z1634 96),Z3376,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z674 70),(R u71 Z1994 71),Z4153,(R u70 Z674 70)⟩,⟨Z1003,Z2476,Z1003,Z1003⟩,⟨(R (R Z1374 u89 89) u123 123),Z2824,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1746,Z3545,(R u65 Z399 65)⟩,⟨(R u96 Z781 96),(R Z2060 u72 72),(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u6 Z1071 6),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1431,Z2859,Z1431,Z1431⟩⟩,⟨⟨(R Z521 u67 67),Z1849,Z3866,(R Z521 u67 67)⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R Z2301 u61 61) u173 173),(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1144 71),(R (R Z2721 u61 61) u181 181),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u126 Z1516 126),(R u126 (R Z3208 u125 125) 126),(R u126 Z1516 126),(R u126 Z1516 126)⟩⟩,⟨⟨Z612,(R u6 Z1912 6),Z4071,Z612⟩,⟨(R Z947 u67 67),Z2386,(R Z947 u67 67),(R Z947 u67 67)⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u126 Z2787 126),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,⟨(R u96 Z1567 96),(R u96 Z3299 96),(R u96 Z1567 96),(R u96 Z1567 96)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u96 Z1638 96),Z3384,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z706 7),Z2011,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1034,(R Z2486 u111 111),Z1034,Z1034⟩,⟨(R u60 Z1385 60),Z2838,(R u60 Z1385 60),(R u60 Z1385 60)⟩⟩,⟨⟨(R u26 Z424 26),(R u107 Z1777 107),Z3602,(R u26 Z424 26)⟩,⟨(R u1 Z804 1),(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u70 Z1097 70),(R (R Z2641 u113 113) u123 123),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1468,(R (R (R Z2885 u52 52) u64 64) u184 184),Z1468,Z1468⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z1869,Z4018,(R (R Z550 u44 44) u140 140)⟩,⟨Z900,(R (R Z2326 u111 111) u125 125),Z900,Z900⟩,⟨(R u71 Z1156 71),(R (R Z2748 u113 113) u125 125),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1547,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1547,Z1547⟩⟩,⟨⟨Z622,(R u70 Z1940 70),Z4082,Z622⟩,⟨(R (R Z975 u52 52) u148 148),Z2398,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,⟨(R u26 Z1286 26),Z2806,(R u26 Z1286 26),(R u26 Z1286 26)⟩,⟨Z1578,(R u126 (R u96 Z3306 96) 126),Z1578,Z1578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z1622 96),Z3320,(R u65 Z32 65)⟩,⟨(R u6 Z644 6),(R u70 Z1951 70),(R (R Z4114 u42 42) u106 106),(R u6 Z644 6)⟩,⟨Z992,(R (R (R Z2458 u44 44) u64 64) u176 176),Z992,Z992⟩,⟨Z1339,Z2814,Z1339,Z1339⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1679 65),Z3443,(R u71 Z312 71)⟩,⟨(R u71 Z729 71),Z2038,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1043,(R u57 (R u50 Z2497 50) 57),Z1043,Z1043⟩,⟨(R u96 Z1406 96),Z2845,(R u96 Z1406 96),(R u96 Z1406 96)⟩⟩,⟨⟨Z480,(R u107 Z1789 107),Z3641,Z480⟩,⟨(R (R Z840 u89 89) u113 113),(R u107 Z2258 107),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1118 7),Z2679,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1481,Z2911,Z1481,Z1481⟩⟩,⟨⟨Z575,Z1884,(R (R Z4037 u42 42) u106 106),Z575⟩,⟨(R Z921 u3 3),(R u126 Z2358 126),(R Z921 u3 3),(R Z921 u3 3)⟩,⟨(R u96 Z1194 96),(R u50 Z2759 50),(R u96 Z1194 96),(R u96 Z1194 96)⟩,⟨(R Z1555 u32 32),(R (R Z3259 u123 123) u125 125),(R Z1555 u32 32),(R Z1555 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u96 Z1629 96),Z3372,(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z664 70),(R u7 Z1976 7),(R (R Z4119 u42 42) u106 106),(R u70 Z664 70)⟩,⟨Z1000,Z2472,Z1000,Z1000⟩,⟨(R (R Z1370 u89 89) u123 123),Z2820,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1715 u2 2) u42 42),Z3517,(R u1 Z370 1)⟩,⟨(R u96 Z771 96),Z2051,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u6 Z1060 6),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R (R Z1425 u90 90) u124 124),Z2850,(R (R Z1425 u90 90) u124 124),(R (R Z1425 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z510 107),(R (R (R Z1824 u44 44) u52 52) u164 164),Z3756,(R u107 Z510 107)⟩,⟨(R u26 Z856 26),Z2287,(R u26 Z856 26),(R u26 Z856 26)⟩,⟨(R u7 Z1130 7),(R (R Z2694 u114 114) u124 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u96 Z1509 96),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩,⟨⟨(R Z602 u5 5),Z1892,Z4063,(R Z602 u5 5)⟩,⟨Z933,(R u126 Z2371 126),Z933,Z933⟩,⟨(R u96 Z1207 96),(R u126 Z2781 126),(R u96 Z1207 96),(R u96 Z1207 96)⟩,⟨(R u96 Z1564 96),(R u126 Z3292 126),(R u96 Z1564 96),(R u96 Z1564 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u96 Z1635 96),Z3378,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z679 70),(R u71 Z1997 71),Z4157,(R u70 Z679 70)⟩,⟨(R Z1025 u5 5),(R Z2482 u111 111),(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1375,Z2833,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z405 65),Z1752,Z3547,(R u65 Z405 65)⟩,⟨(R u96 Z784 96),(R u57 Z2081 57),(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u6 Z1077 6),Z2594,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R (R Z1450 u61 61) u157 157),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩,⟨⟨Z527,Z1850,Z3868,Z527⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z2311,(R (R (R Z896 u66 66) u90 90) u114 114),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1148 71),(R (R Z2722 u61 61) u181 181),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u126 (R u96 Z1522 96) 126),Z3211,(R u126 (R u96 Z1522 96) 126),(R u126 (R u96 Z1522 96) 126)⟩⟩,⟨⟨Z613,(R u6 Z1923 6),Z4072,Z613⟩,⟨(R Z950 u67 67),Z2390,(R Z950 u67 67),(R Z950 u67 67)⟩,⟨(R u57 (R u26 Z1225 26) 57),(R u126 Z2788 126),(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,⟨(R u96 Z1569 96),(R u96 Z3300 96),(R u96 Z1569 96),(R u96 Z1569 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1639 96),Z3385,(R u70 Z277 70)⟩,⟨(R u71 Z714 71),Z2017,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1035,Z2487,Z1035,Z1035⟩,⟨(R u26 Z1389 26),Z2839,(R u26 Z1389 26),(R u26 Z1389 26)⟩⟩,⟨⟨(R u26 Z433 26),Z1778,Z3610,(R u26 Z433 26)⟩,⟨(R u1 Z811 1),(R (R (R u107 Z2221 107) u111 111) u123 123),(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u70 Z1103 70),(R (R Z2642 u113 113) u123 123),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2898,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z559,(R Z1874 u5 5),(R (R Z4021 u42 42) u106 106),Z559⟩,⟨Z907,(R (R (R Z2328 u105 105) u111 111) u125 125),Z907,Z907⟩,⟨Z1163,(R (R Z2751 u113 113) u125 125),Z1163,Z1163⟩,⟨Z1549,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1549,Z1549⟩⟩,⟨⟨Z625,(R u70 Z1941 70),Z4084,Z625⟩,⟨(R (R Z977 u52 52) u148 148),(R Z2404 u43 43),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z2807,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩,⟨Z1579,(R u96 Z3310 96),Z1579,Z1579⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2173067 ok2173067)
