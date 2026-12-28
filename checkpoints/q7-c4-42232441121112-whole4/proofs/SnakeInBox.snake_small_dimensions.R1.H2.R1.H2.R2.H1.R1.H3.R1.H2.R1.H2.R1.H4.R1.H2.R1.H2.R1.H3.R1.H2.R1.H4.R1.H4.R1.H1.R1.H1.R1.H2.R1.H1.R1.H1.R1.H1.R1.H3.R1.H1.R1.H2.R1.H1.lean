import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506535) (lf 286739) (lf 286739)) (lf 3288719399) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 6375858207) (lf 138552693194836) (lf 6375858207) (lf 6375858207)) (lf 1532077) (lf 122610245066955) (lf 3326211)) (node (lf 100616656707747) (lf 15235342531) (lf 1144037465621479582) (lf 3359031))) (node (node (node (lf 630829) (lf 3408241) (lf 630829) (lf 630829)) (lf 1450033) (lf 7315497029) (lf 129758144512202)) (node (node (lf 101715094462613) (lf 116560312827956) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 14698569875) (lf 132506722107568)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 68725718605901) (lf 3293453)) (node (lf 10920724719606218145828) (lf 117111747322053) (lf 1013431976714764448) (lf 3490115))) (node (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 6376005711) (lf 7584194605)) (node (node (lf 120407060603027) (lf 128655075131446) (lf 120407060603027) (lf 120407060603027)) (lf 12416639129) (lf 972894631594852500) (lf 136904835801273)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 121510733455517) (lf 3490073)) (node (lf 58827831894059) (lf 126457663258823) (lf 15504007331) (lf 3408207))) (node (node (node (lf 46731190542357) (lf 92369177608216) (lf 46731190542357) (lf 46731190542357)) (lf 12550824099) (lf 53331750412361) (lf 1135037413930401964)) (node (node (lf 1286299) (lf 1638472) (lf 1286299) (lf 1286299)) (lf 34638576115755) (lf 1117015867454455960) (lf 210015244632158)) (node (lf 99517413531813) (lf 104465954111648) (lf 69825498701915) (lf 3457321)) (node (lf 3288703019) (lf 128107668971721) (lf 1612345298024710182) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 129206509461699) (lf 1117024664621465768)) (node (node (lf 100615582834835) (lf 1376296) (lf 100615582834835) (lf 100615582834835)) (lf 11437233557518980268054) (lf 1080978823360118984) (lf 1657386792662171728)) (node (node (lf 14966595743) (lf 1884262) (lf 14966595743) (lf 14966595743)) (lf 12550840477) (lf 999920078253867162) (lf 3482023)) (node (lf 127005875314855) (lf 46734143692867) (lf 53332690051105) (lf 3178809))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 1369155862660481064) (lf 14832738507) (lf 129207784521898)) (node (node (lf 6789122479188201341064) (lf 128654940913716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 46734814781461) (lf 679987)) (node (node (lf 15100813469) (lf 138553498501216) (lf 15100813469) (lf 15100813469)) (lf 69823216705567) (lf 53332555767837) (lf 3244303)) (node (lf 10920724719606218129416) (lf 116561924391109) (lf 1859683) (lf 3342661))) (node (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 6375989319) (lf 8389500973)) (node (node (lf 120409073901723) (lf 139650191573046) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 136904298930389) (lf 136904768684216)) (node (node (lf 15235113123) (lf 139654889193596) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 139103322218709) (lf 3440927)) (node (lf 129204361732267) (lf 44535120437257) (lf 7315677253) (lf 3375445))) (node (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 31339638579221) (lf 62128917192781) (lf 62129856929871)) (node (node (lf 14832345237) (lf 128656283091016) (lf 14832345237) (lf 14832345237)) (lf 1414162721943142426) (lf 52233044189211) (lf 1720444884026638398)) (node (lf 1368103) (lf 5570601027) (lf 69825364451407) (lf 3244331)) (node (lf 7315267629) (lf 8560262138234951729288) (lf 127558852821190) (lf 3490145)))) (node (node (node (node (lf 145138219417609) (lf 3244397) (lf 145138219417609) (lf 145138219417609)) (lf 7449600047) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 100065759912082) (lf 128654135607336) (lf 100065759912082) (lf 100065759912082)) (lf 105015642742935) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 12819095703) (lf 2064508) (lf 12819095703) (lf 12819095703)) (lf 1482925) (lf 1810525) (lf 3178761)) (node (lf 127005875364007) (lf 46734412161093) (lf 1585320401323032608) (lf 3359035))) (node (node (node (lf 148439304618014) (lf 3506547) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849705) (lf 15906513101) (lf 62129722712141)) (node (node (lf 7969822190145161560200) (lf 139650057355316) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 1531270608053633044) (lf 1728691)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832476190) (lf 68725718556701) (lf 3195157)) (node (lf 128104447385737) (lf 1468216364308684866) (lf 811043) (lf 3342663))) (node (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 14027448523) (lf 132507057873069)) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 136903762026649) (lf 208915598770268)) (node (lf 2751766563) (lf 1564849) (lf 139103053717709) (lf 3293473)) (node (lf 102816082649251) (lf 1477224663142137864) (lf 195720318304324) (lf 3490133))) (node (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 1387139475112869908) (lf 12396716473473078771788) (lf 62129856897071)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (lf 12550824107) (lf 12765570287955625001034) (lf 17114579134)) (node (lf 56628540153895) (lf 6644392003) (lf 140202833862875) (lf 3309873)) (node (lf 1417387) (lf 58829979623499) (lf 127008761233574) (lf 3424613)))) (node (node (node (node (lf 13423018121) (lf 3285391) (lf 13423018121) (lf 13423018121)) (lf 11745452199) (lf 5436448837) (lf 13355938164705535475786)) (node (node (lf 13745439023113) (lf 139649252048936) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 14698586323) (lf 132506990739664)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 2072733) (lf 53332555816989) (lf 3178765)) (node (lf 1035927981531652258) (lf 11953868503918762827842) (lf 123710025113761) (lf 3277119))) (node (node (node (lf 13825851550) (lf 3424633) (lf 13825851550) (lf 13825851550)) (lf 16174686381) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 50031738707987) (lf 1490998) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 119311307415701) (lf 25233924152)) (node (node (lf 6644129827) (lf 136355146301546) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 139103322218715) (lf 3227927)) (node (lf 8560118009301034123400) (lf 127007486189767) (lf 7181459523) (lf 3490121))) (node (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 14966972619) (lf 139104396091565)) (node (node (lf 2214830101) (lf 136351925076026) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 136903761928345) (lf 16980484317)) (node (lf 3557105701) (lf 1515697) (lf 9298167940976811344028) (lf 3227943)) (node (lf 837765199746654370) (lf 114912455614601) (lf 1892455) (lf 3440987))) (node (node (node (lf 954848893111279762) (lf 136349643374616) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170901) (lf 123709085573321) (lf 61030076833871)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 122610379350227) (lf 3187075)) (node (lf 10846928735012546469922) (lf 14161584323) (lf 140202699612367) (lf 3424565)) (node (lf 1417381) (lf 12175328513094859710530) (lf 136904835915977) (lf 3359079))))) (node (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (lf 4228259887) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 1252017190694215698) (lf 102265856147496) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 34638307680295) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 86441664369572614550798358) (lf 139652204838996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1532061) (lf 122610245066907) (lf 3350935)) (node (lf 127004935774371) (lf 14161633475) (lf 1144037465621381278) (lf 3408183))) (node (node (node (lf 147339658756124) (lf 3441009) (lf 147339658756124) (lf 147339658756124)) (lf 62125695672361) (lf 7315628109) (lf 129758144512170)) (node (node (lf 119307280507029) (lf 1474612) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 981901281160872082) (lf 1085497268139327664)) (node (node (lf 10805829785) (lf 128657893703776) (lf 10805829785) (lf 10805829785)) (lf 34638576148511) (lf 68725718605853) (lf 3326221)) (node (lf 10920688686960707141640) (lf 112163609419970) (lf 1013431976714698912) (lf 3178821))) (node (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 7449747535) (lf 68727060930637)) (node (node (lf 120409073885339) (lf 131953610063926) (lf 120409073885339) (lf 120409073885339)) (lf 16711622839) (lf 990909030104334484) (lf 16712007896)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 139103053766861) (lf 3162395)) (node (lf 58827831861283) (lf 126457663250626) (lf 15772442819) (lf 3178833))) (node (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 14832345243) (lf 119860189937736) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 1794139) (lf 210015244632126)) (node (lf 94569275629730) (lf 1597507) (lf 53332690034719) (lf 3522857)) (node (lf 3020251173) (lf 8560262142083443769540) (lf 1612349146650951718) (lf 3408225)))) (node (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 129207314800843) (lf 1080992019110232232)) (node (node (lf 100615985504407) (lf 119858042454056) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 1080987069898670284) (lf 1657386792662171696)) (node (node (lf 10671579287) (lf 1917034) (lf 10671579287) (lf 10671579287)) (lf 16980074677) (lf 999920078253801626) (lf 3514795)) (node (lf 100617059360931) (lf 4899512387) (lf 1585320401457348688) (lf 3211577))) (node (node (node (lf 13691617436) (lf 3391859) (lf 13691617436) (lf 13691617436)) (lf 97318524526761) (lf 15906480331) (lf 1941613)) (node (node (lf 7969822190145161576596) (lf 131953475846196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638497305) (lf 51132995510293) (lf 203416228479026)) (node (node (lf 15100813465) (lf 139653010145376) (lf 15100813465) (lf 15100813465)) (lf 69823216672815) (lf 68725987057741) (lf 3260687)) (node (lf 97318121824421) (lf 1630279) (lf 843875) (lf 3162439))) (node (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 120409073868947) (lf 109963645616186) (lf 120409073868947) (lf 120409073868947)) (lf 12416622761) (lf 123709622493337) (lf 136904768684216)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 123709890928797) (lf 3178785)) (node (lf 102815948431523) (lf 1477224663142154308) (lf 7315677221) (lf 3391829))) (node (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 1810589) (lf 131954818023496) (lf 1810589) (lf 1810589)) (lf 11584834533905444192282) (lf 51133398278219) (lf 2089182)) (node (lf 30239321546787) (lf 6644342851) (lf 69825364451359) (lf 3309867)) (node (lf 7315234853) (lf 8560262142083443769480) (lf 127558852821158) (lf 3514795)))) (node (node (node (node (lf 145140367032329) (lf 3309933) (lf 145140367032329) (lf 145140367032329)) (lf 11879702699) (lf 1679437) (lf 59930565173291)) (node (node (lf 100066162573463) (lf 131952670539816) (lf 100066162573463) (lf 100066162573463)) (lf 855785096552530086) (lf 5704933395) (lf 132507057856721)) (node (node (lf 14966579351) (lf 2080894) (lf 14966579351) (lf 14966579351)) (lf 1482909) (lf 53332555817045) (lf 3211529)) (node (lf 819750800968704162) (lf 5167980613) (lf 123710025212113) (lf 3391803))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 16174686383) (lf 14832738501) (lf 8389501035)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 11511025036863824265240) (lf 12544200348022960848916) (lf 15168323762)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 12819325111) (lf 105180088500219139439820828) (lf 3227925)) (node (lf 6789194545579406164104) (lf 1468229558850871362) (lf 7181492323) (lf 3408201))) (node (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 14027448519) (lf 139104127639757)) (node (node (lf 2214830107) (lf 126456320278586) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 136904298930377) (lf 25502392428)) (node (lf 3557072931) (lf 1564833) (lf 139103053717661) (lf 3178789)) (node (lf 129204361715875) (lf 128106595147973) (lf 195720318304292) (lf 3539285))) (node (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 114912858317001) (lf 69826572574799)) (node (node (lf 4228128799) (lf 1736788) (lf 4228128799) (lf 4228128799)) (lf 12550824091) (lf 12765570287955625000986) (lf 17114579134)) (node (lf 56628003266595) (lf 97322144410151951708749891) (lf 123710025195679) (lf 3326257)) (node (lf 15906218155) (lf 58829979639883) (lf 136905372803303) (lf 3457381)))) (node (node (node (node (lf 13423149193) (lf 3309935) (lf 13423149193) (lf 13423149193)) (lf 12819226795) (lf 6241787981) (lf 13355938164705535475754)) (node (node (lf 10330428900450345598996) (lf 100067638165556) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855784546461073558) (lf 14295916739) (lf 132506990739632)) (node (node (lf 53328528793625) (lf 136354072559706) (lf 53328528793625) (lf 53328528793625)) (lf 16980025517) (lf 51133398294605) (lf 3195149)) (node (lf 1384489) (lf 112713432342723) (lf 123709622460577) (lf 3309887))) (node (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 16174686377) (lf 1695823) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 119858981978166) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974297) (lf 121510330671253) (lf 25233924152)) (node (node (lf 11208532131) (lf 138554169589866) (lf 11208532131) (lf 11208532131)) (lf 12819292335) (lf 123709890977949) (lf 3277079)) (node (lf 8560118009301034107016) (lf 127007486173379) (lf 7181459491) (lf 3195211))) (node (node (node (lf 29139004465171) (lf 3473791) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 14966972615) (lf 1135039063399416012)) (node (node (lf 6241394717) (lf 138550948364346) (lf 6241394717) (lf 6241394717)) (lf 16711622809) (lf 1117015867454554312) (lf 16980476124)) (node (lf 3557138469) (lf 1515681) (lf 9298167940976408625308) (lf 3309863)) (node (lf 1053937981860438178) (lf 128107132035269) (lf 61029808365607) (lf 3277149))) (node (node (node (lf 954862087519248530) (lf 138548666662936) (lf 954862087519248530) (lf 954862087519248530)) (lf 99517816152213) (lf 132505178595529) (lf 61030076833839)) (node (node (lf 6375596059) (lf 128657088397396) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 122610379350219) (lf 3195139)) (node (lf 10847144907794660253730) (lf 15235326147) (lf 140202699612319) (lf 3473717)) (node (lf 15906218149) (lf 113813212455107) (lf 136904835915945) (lf 3408231))))) (node (node (node (node (node (lf 141841429446674) (lf 3391851) (lf 141841429446674) (lf 141841429446674)) (lf 7449485359) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 1252030385236402194) (lf 109962437656616) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11437260579666835947558) (lf 132506252353737) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 1785946) (lf 10805829787) (lf 10805829787)) (lf 2072763) (lf 122610245001371) (lf 3416479)) (node (lf 100617059377319) (lf 8338874188302428700867) (lf 1843297) (lf 3424567))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 1369121227842879528) (lf 14027432139) (lf 129758144315562)) (node (node (lf 119307817394327) (lf 123157382692916) (lf 119307817394327) (lf 119307817394327)) (lf 31339772715033) (lf 1744981) (lf 811091)) (node (node (lf 15100813471) (lf 131956428636256) (lf 15100813471) (lf 15100813471)) (lf 69823216705591) (lf 53332555767885) (lf 3162383)) (node (lf 10920724715757726105608) (lf 116561655931074) (lf 1013431976446263456) (lf 3195205))) (node (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 5302214727) (lf 68727060930605)) (node (node (lf 102815008776339) (lf 136351656640566) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 990910679573102740) (lf 16712007864)) (node (node (lf 15235080355) (lf 138555109113976) (lf 15235080355) (lf 15235080355)) (lf 105015911309487) (lf 139103053766813) (lf 3195163)) (node (lf 10994520702001000833058) (lf 1646665) (lf 15772442787) (lf 3211601))) (node (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 53331750395977) (lf 62129856929895)) (node (node (lf 1319069) (lf 123158724870216) (lf 1319069) (lf 1319069)) (lf 1414164371814629418) (lf 52233044189267) (lf 210015244501054)) (node (lf 98967590576290) (lf 4765294659) (lf 69825498701903) (lf 3162411)) (node (lf 7315234859) (lf 7969930299079227113608) (lf 128108608643239) (lf 3440993)))) (node (node (node (node (lf 13020446866) (lf 3178861) (lf 13020446866) (lf 13020446866)) (lf 4228243495) (lf 129207314768067) (lf 1117020816129196200)) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 1728595) (lf 13577312605488510795824)) (node (node (lf 12819095707) (lf 1966192) (lf 12819095707) (lf 12819095707)) (lf 16980074669) (lf 990912328639266970) (lf 3547567)) (node (lf 127005338427555) (lf 46734412128323) (lf 1585320401457348640) (lf 3277113))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 132503030849709) (lf 14027432133) (lf 7584194667)) (node (node (lf 7969822186296669536392) (lf 136351522422836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 1531274456545771588) (lf 1859795)) (node (node (lf 1008894837821505688) (lf 128658296356966) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216672799) (lf 68725987057693) (lf 3293455)) (node (lf 128104984289447) (lf 56629748359235) (lf 876643) (lf 3211591))) (node (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 7449862223) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 116560715481146) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 136903762026697) (lf 136904768684216)) (node (lf 1351717) (lf 9371806279240076607646) (lf 139103322218701) (lf 3211553)) (node (lf 129204227498147) (lf 1477220814650114056) (lf 6644342821) (lf 3424597))) (node (node (node (lf 117108525670547) (lf 1245208) (lf 117108525670547) (lf 117108525670547)) (lf 31339638464533) (lf 12396644407632502292552) (lf 69826572574823)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 12819325099) (lf 51133398278171) (lf 2089150)) (node (lf 56627600613411) (lf 5033746499) (lf 12913153249393756454942) (lf 3178801)) (node (lf 11879686315) (lf 8560262142083443753096) (lf 1044962122311188646) (lf 3375461)))) (node (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 5167996997) (lf 61030076801099)) (node (node (lf 100066162565266) (lf 136350717116456) (lf 100066162565266) (lf 100066162565266)) (lf 855785096552530070) (lf 6107586627) (lf 132507057856689)) (node (node (lf 14966841503) (lf 123159932829786) (lf 14966841503) (lf 14966841503)) (lf 2072757) (lf 53332555817037) (lf 3293449)) (node (lf 1035923583082487970) (lf 5704851525) (lf 123710025179345) (lf 3440955))) (node (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (lf 11879686313) (lf 15906480325) (lf 7315742797)) (node (node (lf 50031738724379) (lf 109963377180726) (lf 50031738724379) (lf 50031738724379)) (lf 11511308765289750265880) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 3422855203) (lf 139653412798566) (lf 3422855203) (lf 3422855203)) (lf 12819325103) (lf 123709890978005) (lf 3277077)) (node (lf 8560118009301034123428) (lf 113812943986883) (lf 6913024067) (lf 3424585))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 14966989007) (lf 139104127639725)) (node (node (lf 1946378261) (lf 128655343566906) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 123709622395033) (lf 25502392412)) (node (lf 29140078370853) (lf 12819308721) (lf 9298167940976811344076) (lf 3227941)) (node (lf 129205167055019) (lf 119311039013063) (lf 195719646969892) (lf 3359067))) (node (node (node (lf 117110136348821) (lf 128653061865496) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 123709085573325) (lf 69826572574767)) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (lf 12550758555) (lf 12765570287955624935450) (lf 17114579134)) (node (lf 56628540137507) (lf 13356277955) (lf 140202833862863) (lf 3375413)) (node (lf 11879686309) (lf 58829979607107) (lf 132506789404873) (lf 3506533)))) (node (node (node (node (lf 368669) (lf 3342703) (lf 368669) (lf 368669)) (lf 12819226791) (lf 7315529805) (lf 13355938164155175485482)) (node (node (lf 10330428900450345598984) (lf 102266661453876) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 14295916691) (lf 1085497268139327664)) (node (node (lf 53328528777241) (lf 138553095848026) (lf 53328528777241) (lf 53328528777241)) (lf 16980025501) (lf 68725718605909) (lf 3244301)) (node (lf 31338833174565) (lf 117111478853827) (lf 1013431976714764496) (lf 3350935))) (node (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328744) (lf 5436465227) (lf 8389533805)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 11476967587) (lf 139653681234026) (lf 11476967587) (lf 11476967587)) (lf 12819292319) (lf 121510733455565) (lf 3408153)) (node (lf 1400875) (lf 113263121064130) (lf 15772475619) (lf 3260747))) (node (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (lf 12282388643) (lf 999913480378728646) (lf 1135039063399415980)) (node (node (lf 6241361941) (lf 139650460008506) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 1008925627771322520) (lf 2089087)) (node (lf 10773132750418941878306) (lf 1450145) (lf 1826911) (lf 3408169)) (node (lf 1053944579064430763) (lf 128107668906181) (lf 1612349146651181126) (lf 3277151))) (node (node (node (lf 954862087519273109) (lf 139648178307096) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148056213) (lf 132506252353743) (lf 69826438324303)) (node (node (lf 4228112407) (lf 131955623329876) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 122610379350171) (lf 3219847)) (node (lf 10847144912193109418018) (lf 13624729795) (lf 1144037465621479630) (lf 3506485)) (node (lf 1941677) (lf 120410416455883) (lf 128108608430249) (lf 3424615))))) (node (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 120410416439491) (lf 1117024664621465800)) (node (node (lf 87421443301523) (lf 116559507521576) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835947542) (lf 1008921229322191048) (lf 1974385)) (node (node (lf 10805829783) (lf 1835104) (lf 10805829783) (lf 10805829783)) (lf 12550840493) (lf 999920078253867210) (lf 3449251)) (node (lf 127005338443943) (lf 1613893) (lf 53332690051153) (lf 3473719))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 1369155862660497452) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 119309428007061) (lf 126455917625396) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 51132995624981) (lf 811059)) (node (node (lf 10805813401) (lf 136354475212896) (lf 10805813401) (lf 10805813401)) (lf 69823216705583) (lf 68725987057749) (lf 3211535)) (node (lf 10920724719606218145800) (lf 116561924366530) (lf 1013430876934635680) (lf 3227973))) (node (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 7449731147) (lf 8389501005)) (node (node (lf 120407194820755) (lf 138550679928886) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 123709622493385) (lf 16711876792)) (node (node (lf 12013887651) (lf 139654620758136) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 123709890928845) (lf 3277083)) (node (lf 10994736874783114616866) (lf 44535120453701) (lf 1053968771877191842) (lf 3342673))) (node (node (node (lf 10182981046451145187346) (lf 102264782405656) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482805) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 1286293) (lf 126457259802696) (lf 1286293) (lf 1286293)) (lf 1414164371814629402) (lf 52233044189259) (lf 1720444884026638398)) (node (lf 98967590600869) (lf 5033730115) (lf 69825498701855) (lf 3195179)) (node (lf 3288703013) (lf 8560226109437932765320) (lf 128108608413863) (lf 3473761)))) (node (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 981897982156300482) (lf 1117024664621220008)) (node (node (lf 86871620378770) (lf 126455112319016) (lf 86871620378770) (lf 86871620378770)) (lf 101717107859607) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 14966579355) (lf 2031736) (lf 14966579355) (lf 14966579355)) (lf 16980074653) (lf 999919527894007962) (lf 3383707)) (node (lf 127005875298467) (lf 5704818755) (lf 1585320401457250336) (lf 3309881))) (node (node (node (lf 647199) (lf 3473779) (lf 647199) (lf 647199)) (lf 11879702697) (lf 14832771277) (lf 68727060930667)) (node (node (lf 7969822190145161576584) (lf 138550545711156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 1531274456545771540) (lf 1859763)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 11732412989545260630046) (lf 68725718556749) (lf 3326223)) (node (lf 128105521160359) (lf 56630151028807) (lf 811075) (lf 3227975))) (node (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 100949364644900102929465414) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 1523770) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622837) (lf 119311307448473) (lf 2072701)) (node (lf 29139809902627) (lf 1564857) (lf 139103322218653) (lf 3277089)) (node (lf 129205167038635) (lf 1477224663142154248) (lf 7315431461) (lf 3473749))) (node (node (node (lf 117110136283283) (lf 119856968712216) (lf 117110136283283) (lf 117110136283283)) (lf 1387139475112869924) (lf 12396716465226540220488) (lf 62129856897103)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 12819325083) (lf 52232909905995) (lf 17114579134)) (node (lf 56628003282983) (lf 5570617411) (lf 123710025195727) (lf 3211569)) (node (lf 11611234469) (lf 1663051) (lf 127558852591782) (lf 3391845)))) (node (node (node (node (lf 11275534473) (lf 3162479) (lf 11275534473) (lf 11275534473)) (lf 12819243183) (lf 7315497035) (lf 61030076801067)) (node (node (lf 1253401) (lf 138549740404776) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 6107586579) (lf 132506789224625)) (node (node (lf 8191210140627843104918) (lf 126458467762266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2072749) (lf 68725987057755) (lf 3326217)) (node (lf 1035927981531660455) (lf 5704884293) (lf 123710025179297) (lf 3522875))) (node (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 15906611405) (lf 7315742765)) (node (node (lf 50031738740763) (lf 116560447045686) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 121510599237829) (lf 3080313)) (node (node (lf 2886000675) (lf 131957099724906) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 123709890977997) (lf 3211543)) (node (lf 8560118005452542083208) (lf 127007083520195) (lf 6913024035) (lf 3457353))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 13893198023) (lf 139104396091597)) (node (node (lf 6241361947) (lf 131953878499386) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 136904298930329) (lf 208915598770268)) (node (lf 3020234789) (lf 12819243169) (lf 8265136760400524181660) (lf 3309861)) (node (lf 129205167022243) (lf 128107132035271) (lf 195720318058532) (lf 3391835))) (node (node (node (lf 810733705035423890) (lf 131951596797976) (lf 810733705035423890) (lf 810733705035423890)) (lf 1387139475112755220) (lf 132505178595533) (lf 69826438324327)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 12765570287405265141786) (lf 3162371)) (node (lf 56628540203047) (lf 13624713411) (lf 140202833862815) (lf 3391797)) (node (lf 1450157) (lf 12175256455500821782594) (lf 132506789404841) (lf 3539301)))) (node (node (node (node (lf 630813) (lf 3375473) (lf 630813) (lf 630813)) (lf 855780697969082534) (lf 6241755205) (lf 129207851638955)) (node (node (lf 10330428900450345582600) (lf 109963242962996) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772813353) (lf 14698569923) (lf 132506990543024)) (node (node (lf 1297054836638056472) (lf 139652607492186) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1135009372759752860) (lf 51133398294557) (lf 3260685)) (node (lf 31339370061861) (lf 117111747289283) (lf 8302034753247350751392) (lf 3547567))) (node (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 5436465223) (lf 7584194637)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 12416639145) (lf 990910679573217428) (lf 25233924152)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (lf 17114325175) (lf 139103053766869) (lf 3424537)) (node (lf 58827831877675) (lf 126457260597442) (lf 15504007363) (lf 3342667))) (node (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 10537361557) (lf 116561655005256) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 1117012018828214424) (lf 69826438225983)) (node (lf 99517145063587) (lf 12416589985) (lf 53332690034767) (lf 3424553)) (node (lf 1417261) (lf 128106595131529) (lf 1612349146651181094) (lf 3318163))) (node (node (node (lf 30238247673875) (lf 98967321215016) (lf 30238247673875) (lf 30238247673875)) (lf 828761849185206420) (lf 123709085556937) (lf 69826438324271)) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (lf 1532085) (lf 121510733373595) (lf 3227907)) (node (lf 96218610196643) (lf 14161600707) (lf 1008928926708908190) (lf 3522869)) (node (lf 3288719403) (lf 129206509478091) (lf 136905372803273) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17b24a5c15f04fd 0xddc310494d8312 0x215441a494f86f6 0x254635586b91052) (w 0x1b444a9c7071095 0x255e393803092ab 0xc437d88430e4d 0x5d40bb8959800a)) (q (w 0x2576203838492b7 0x1b8a4afc39511c9 0x1abc4a64961864a 0x1954329802a929b) (w 0x259642087c292c7 0x259e38788350d6d 0x1e024b2c9650e49 0x210438c478190aa))) (q (q (w 0x144b4c0230dee 0x25b602e806512d7 0x25be2e1840d0c4d 0x177a37bc6f70009) (w 0x1bf438d49718cca 0x1c9c4bac02312e7 0x7f4215802a92ef 0x324bcc6230c52)) (q (w 0x25f6130897b84c6 0x324bfc5430055 0x25a24c0c4a1093e 0x1aca4b4c00502b6) (w 0x257c47b49838b7a 0x26160b8828492bf 0x17444c3c7090fe5 0x262e06585089313)))) (q (q (q (w 0x1ffa4c6c05504e5 0x26463c3898f904e 0x22924c9c2850bbe 0x20da4cac87100c6) (w 0x26663f789979092 0x266e35882f30a11 0x14324cec42b0db5 0x5a40a5499f8856)) (q (w 0x268e2d6861c9343 0x21144d2c8551005 0x16b43198618934f 0x60c2fd85ec9353) (w 0x16b4316861a9357 0x26be0eb8628935b 0x120ffc1ff0389 0x1bf637e86fb0b5e))) (q (q (w 0x1aaa4cec4291339 0xc4401549b1891e 0x26d62d585d29367 0x1fe24dbc3950ba9) (w 0x90c13749b990aa 0x26f62f986c29377 0x26fe12982bd052d 0x1af44cbc9970eed)) (q (w 0x1ebe41987ae9383 0xb3c36249c38e52 0x271e41d8858938b 0x1ee24e4c83d0d7d) (w 0x1fbc2ea47b98e16 0x273616186c69397 0x273e38788350d7d 0xb943c8c70f0f21))))) (q (q (q (q (w 0x274e16186c493a3 0x17523acc8330eb1 0x1c143f789d58b56 0x1b524ebc6bd106e) (w 0x20ec41149d98a2e 0x266435e48239072 0x27764dc883493b7 0x215442949df8bba)) (q (w 0x1b8c4f1c83513c3 0x1dea4f2c66d0d7e 0x21243e549e7930e 0x1f443f5877c93d3) (w 0x1f3a4f6c27313d7 0x12c43e7c7f3104e 0x272e38289ca8fe7 0x12c44f7c70b0fa1))) (q (q (w 0x94c15c829693e3 0x27d64f186ba93e7 0x1aea4fbc3170055 0x1c343bf49f9906e) (w 0x27ee29a85088eff 0x27ea4fec9c104dd 0xadc14a49fb8932 0x158437249ff84a6)) (q (w 0x280e42488469403 0x281e36a8a05906e 0x154436d4a098d7e 0x283616c86c49417) (w 0xe7c25e4a0f8bf6 0x1d863848760873f 0x284612982bd0529 0xd82509c25b0529)))) (q (q (q (w 0x18f44da4a158476 0x1d164218744942f 0x286601880bd0e4e 0x286e372844d0dc5) (w 0x20e23a1c8410e85 0x17fc3614a1d8e0e 0x271e4e386e2943f 0xaa3a0c7eb0e81)) (q (w 0x21243f74a218cb2 0x1b823d9c7b31447 0x21243bb4a2593ea 0x28a616786c6944f) (w 0x1b1a515c4430dc1 0x1c2c4274a2d857a 0x1f92385c7d10daa 0x87401c4a2f8e0e))) (q (q (w 0x1cf6513873c9463 0x214a4f9c18913e5 0x6242f5496792ce 0x284e1998a129467) (w 0x28d62d5866d0bbd 0x177251bc5ab0bc1 0x28ee3368a398b56 0x1de251ec9530f99)) (q (w 0xcfc4ff4a3f92a6 0x288632b8a209483 0x1d7a521c9e10fd9 0x1a04370475f9076) (w 0x1c363868762948b 0x9ca3b1c46b07a1 0x18f43684a478482 0x12c2525c84b1493)))))) (q (q (q (q (q (w 0x1ecc1e84a4d8d52 0x293e065850e8f67 0x1cba528c46b0b1d 0x28aa381c0310e06) (w 0x18f4369472f8882 0x294e23a84389457 0x1e6639588190f31 0x1fb252ac031065e)) (q (w 0x21243ae4a579372 0x296e4f0884494b3 0x214e38788530dd1 0x20da52ec7ed0cda) (w 0x4ac0574a5f93d2 0x1ede41387b694c3 0x1ada531c9670dc9 0x299e3828a65906e))) (q (q (w 0x12343e5c4b10f96 0x29ae4cc86b694d3 0x26da3bbca590eed 0xee42f44a598d4a) (w 0x298616b8a6094db 0x1bca537c33f0ddd 0x13bc35546f38682 0x1c3c40188290c32)) (q (w 0x15162a2897e9007 0x29c636d897f862e 0x196432b83190055 0xe9a53aca7114e7) (w 0x134c4834a778866 0xafc1494a7991c2 0x29f60c685ea94f7 0x6e24fbc31913ed)))) (q (q (q (w 0x2a0615f8a7f8312 0x282e4fb86571415 0x9fa541c4990a11 0xe9a147c13b051e) (w 0x9ca542c377084e 0x2a1e03181590556 0x2a261fa83f112d5 0x1a1439687df1035)) (q (w 0x1f3c2564a8b8062 0x211a546c5d10f9f 0x2a3e3688a6794ce 0x1744548c9550fe1) (w 0x12ba54ac3951527 0x1b4254bc83f13de 0x1be437b4a998c66 0x1be63f985d08def))) (q (q (w 0x12ba54dc3950ba1 0x255441c4a9d80c6 0x2a8615786ba953f 0x1bb238cc7190045) (w 0x17c1384aa3867e 0x186c20b83f6954b 0x25dc01844178c3a 0x1bee42186fa8c3b)) (q (w 0x16b44bbc62d0ba1 0xa144e38784954f 0x2aa631986d2938f 0x16b431a83970ba1) (w 0x1244249896a8c6b 0x2ab60b885e09557 0x141a557c5270da1 0xe4c2e84ab18aba))))) (q (q (q (q (w 0x2ad633b85de9567 0x1fc255bc46b0d11 0xe543b1495392a6 0x2ae64a98aa88ec7) (w 0x212c38387f10ba5 0x2af633b85dc9577 0x1fca55fc7ed0ba5 0x143a560ca9b072a)) (q (w 0x16b42e94ac38822 0x1c143f785d2958b 0x17c23f7c6bb106e 0x29ac2e94ac7831e) (w 0xb4e16986c49593 0x1baa565ca6b136d 0x12840664acd8aba 0x2b4633386e0959f))) (q (q (w 0x9ca569c3950959 0x28bc41c4ad582b2 0x1c00485c69073 0x1c3c41486aa945f) (w 0x20a641a82410e1f 0x2b5e2d581750bbd 0x1af256cc5bd0c41 0x2b6e0318a97952e)) (q (w 0x56413789e7136d 0x2b7e41d87fc95bb 0x20ec3c24ae190b2 0xa14571c8590f0b) (w 0x2b9e235858a95cb 0x9ca574c1710bbd 0x20e435b4aeb80c6 0x270c0184aed95ce)))) (q (q (q (w 0x2bbe31585d09387 0x1ff438388590dc1 0x1ff64b386e08e0f 0x1aca578c1591369) (w 0xe1c2604af3945e 0x1c243f3858a95eb 0x15457a4709904a 0x26be2e289ae95eb)) (q (w 0x2bde33285b30bb9 0x1ff257cca030fc5 0x2a7c35c4afb8cda 0x2bfe52d86e095fb) (w 0x296c36a4b018da2 0x2c1603980b09607 0x2a7a40fc855103d 0x211c3684b078c7a))) (q (q (w 0xb0c1b047058e0a 0x2c2e31e85d09613 0x2b0e00480cb1585 0x1fa2586c62f0da1) (w 0x2b8c14347e98fd6 0x2b8e19282490dca 0x47a587c6770ff9 0xc439588190e9e)) (q (w 0x209c3ff85dc9623 0x277e4ef86b68fff 0xc2583cb070d6d 0x2c25147298e52) (w 0x18b456244a3800e 0x1adc52f84ac9627 0x2096413882494bf 0x1fe258ac1830bd5))))))) (q (q (q (q (q (q (w 0xc8437149cf939e 0xf2e1ca83ca962f 0xbf258cc04f0199 0x18f43444b1b8c3e) (w 0x1ed641d87b4963b 0x1cfa3ffc7ff10b5 0x20ec3f8473f9076 0x2aee55d86d08fe3)) (q (w 0x208258fc25b0d65 0x1f32382c6890e0a 0xe544aac4ad12aa 0x1f3641d87cc9643) (w 0xa12590c63d1641 0x210440b4b239322 0x2c9619c86f4902f 0x1742593c0e71441))) (q (q (w 0x1042594c5dd14ae 0x279c1374b2b86ee 0x26264c4882e965b 0x1432392c8410e49) (w 0x16b44964b2f81c2 0x2cb45784b318b56 0x10bc34f4b3382b2 0xe544c489b0966b)) (q (w 0x90c12088b29313 0x2ce63008a0c966f 0x1bb2569c48f15a5 0xd1c3764b3b8682) (w 0x26c43f58830967b 0xe5424784ad0fa2 0x264e2d989928fa3 0x2a32415c82b0d55)))) (q (q (q (w 0xb4a4d8c395091e 0x10c42434a8d8c02 0xcf40458294967f 0x9fc07380789683) (w 0x199431786889687 0x153c0154b4588d6 0x1544015454d8a9a 0x114c34e454f8aa6)) (q (w 0x14b436a4553877a 0xaa5a4c84b168f 0x141c0fe80e1133a 0x126429f8a831697) (w 0x9c012865e969b 0x92419282e6969f 0x2d4e0c4829296a3 0x1db23d5c8410f55))) (q (q (w 0x2bca5aac0310e4a 0xa432e405180a2 0x3844bc465b8cb6 0x280c410465d85fa) (w 0x2d5e3458af38da6 0x1a825acc5ab0bbd 0x18143654b5b890a 0x1fe640f87f896bb)) (q (w 0x1a2c0a682210365 0x4940648116903f 0x1ff62b087fc96bf 0x259623789650061) (w 0xcc25b0c6770dc1 0x19bc33880310f32 0x212442386d28663 0x2d8e52d86d28f33))))) (q (q (q (q (w 0x2a25b2c5170da1 0x13643654b67802a 0x1e925b5c60516d3 0x20cc3d347a59086) (w 0x8c4b9876e8f4f 0x124b9c2250edf 0x14ac36846fb8df6 0x2dbe579868896db)) (q (w 0x1a825b8c10906c1 0x23d25b9c69b0862 0x211c5154b758a2e 0x1a942e848479092) (w 0x8c3ef872096ef 0x2de606e82708e43 0x1b925bdc5bd0be1 0x2dfe1968b7d8ace))) (q (q (w 0x2e06108820f0509 0xc25c1c5710ddd 0x79c13747258e4a 0x193c328802a970b) (w 0x26e02b809a970f 0x8a5c4c799106d 0x1c6c369863b0c72 0x19f401887271086)) (q (w 0x21244024639968e 0x1c6e41d87788c77 0x1aea393c0150161 0x209c40447799712) (w 0x2026205845c900b 0x1a82413c40b15b1 0x4ac26f4b8988aa 0x189a5c5c5a30b3a)))) (q (q (q (w 0x540574b8d8816 0x2e4612d8b52971f 0x7fa595c4271655 0x17044d541e183c2) (w 0x26ae2de862883ff 0x2d0253ec5c114f9 0xb745b54b418582 0xa3e12e828e96d7)) (q (w 0x2b6a561c4a11585 0x13c0284adb855e 0x2ca62d58b2880a3 0xcc255dc63d1575) (w 0x16b44c443318cda 0x1bfe37f80049313 0x8a002c7010009 0x1c7401147018e3e))) (q (q (w 0x8e39180228e3b 0xc238fc72b0061 0x1d2408140318e5a 0xdce3d083728207) (w 0x1aaa227c7c1089d 0x20b43554723905e 0x1aae41886aa8e57 0x1e5a1b9c7eb06e5)) (q (w 0x21543ea472d8f3e 0x1e4e42487928e93 0x20aa3cbc8490fad 0x20ec395479f9092) (w 0x1d9642087648e57 0x1d9a398c8430e61 0x210c3dd47679086 0x1eee421880e8f43)))))) (q (q (q (q (q (w 0x1ce2399c8330e65 0x20cc3aa47399066 0x1bfe41986fe8eab 0x1c023dec8190f79) (w 0x206438f47019032 0x1c563ef87148e3f 0xc23a8c7df0ea1 0x1e7438b40318fbe)) (q (w 0x1dce3ce87728e2f 0x8a002c79d0009 0x55c4da40238f3a 0x18840f986288f3b) (w 0x1f06206838483e7 0x13343eac5f90d91 0x9fc0fc81628faf 0x26ea3f5c06f0fbf))) (q (q (w 0x7cc331480f82b2 0x9c06648198c42 0x203c51f86d29057 0x9643f5482d8c7a) (w 0x7b431147eb800e 0x96424e86b2905f 0x20ce407889a9063 0x1aca41dc5bf0bd1)) (q (w 0x15f2420c49b0b86 0x1aca2bec581006a 0x160a2c0c5c504ae 0xc9437248438066) (w 0x18f431989369093 0x2e4e2d685d090ab 0x2cc45cac6330ba1 0x2e665c9893c972f)))) (q (q (q (w 0x18625cdc10f0199 0x2b444604b9d8cca 0x24f25cfc8491186 0x2ad25cccb990c66) (w 0x17d42f44ab58b66 0x18a40f981d89743 0x2e9601b84591747 0x188a5d3cb870c41)) (q (w 0x17c25d4c1d7170e 0x145c48f4bab831a 0x18cc4604bad9256 0xaa41538860975f) (w 0x220415888649763 0x28145544bb19762 0x11a4231861c9767 0x19760eb865c976b))) (q (q (w 0x2ede22a845b07d5 0x2ee649385171235 0xa125ddc1c90c49 0x15844824bbd8492) (w 0x22025dfc913120e 0x226a5e0c87f0546 0x2f065e082a7055a 0x289c4074bc38d72)) (q (w 0x25625e2c6bb106e 0x2f144444bc78b62 0xab44514bc99146 0x2f245e6c8891797) (w 0x2f3e3a289569793 0xfe25e8cbc9119d 0x1c3c27885af0b5a 0x26ec20987750e92))))) (q (q (q (q (w 0x1cbc4ab87a113ee 0xc9c19482430b16 0x1c6c4dd4bd38dca 0x1f625e9cbd30fca) (w 0x36427984af0f9a 0x1c7c3a7811f01a6 0x144c2c5858d0e5e 0x2f4448740d3891e)) (q (w 0x1f662d78bc681b3 0x23e25e3c5ab1211 0x2f563cf8bd18b56 0x14945ebc3970959) (w 0x2f6e51389ba97b3 0x23845eec5f90d89 0x16ac14e83951212 0x27a43cf8bdb095a))) (q (q (w 0xaac5e94bdf8486 0x1b94194832701a6 0x144c5ef87e310ae 0x123c4898911120e) (w 0x143d840d382b2 0xfe43de874e97a7 0x1c043a747bd823e 0x2efc069474f823e)) (q (w 0x2f863cf885681a7 0x9740ca4be39092 0x2414069888897cb 0x2f9e18c896281a7) (w 0x34c4794be98db6 0x2f3c05d40d39146 0x1bbc06988ce8177 0xb6c36340d381b2)))) (q (q (q (w 0x144c5ef885681b3 0x241c3728159091e 0x244c44489051146 0x1ae25e7c8f3177e) (w 0x90c3cf4bcb9796 0x243c5e5888897bf 0x244c3728859143a 0x2f2e5df88cf179e)) (q (w 0x243a5e7c2ad1789 0x1bac5e54bc99792 0x27da069c0d30642 0x2fae5f48bcb8aa2) (w 0x13345f6c5f90d85 0x2fc626880d897df 0x1b1a5f9c0b912d5 0x2fd626882c98592))) (q (q (w 0x24245fbc5f30d89 0x19dc5fcc90d0586 0x21243708ad11172 0x21b415589ba97f7) (w 0x216438d815917e2 0x228c5f5890b17f6 0x2efc48989111112 0x2ff615686b897f7)) (q (w 0x2ffe19483270c39 0xb7c0698bfb1791 0x114c24340d38afa 0x30065f588e897f7) (w 0x1b32601c8570dc1 0x144c25746cd85b6 0x3ac2ab4c0580c6 0x301e0b88ab48aaf)))))))) (q (q (q (q (q (q (q (w 0x162a604c15504dd 0x302e28a846588ca 0x2562606c6771449 0x1e7a607c16f02da) (w 0x304e2dc8c11892a 0x289c2ea8af504e5 0x1a7a57ac1591446 0x278c4244c158472)) (q (w 0xd941d949e38d72 0x192c0118814982f 0x255c2108974902b 0x125c37f4c198baa) (w 0x307603188609837 0x119260fcae710ed 0x124c37b44658a4a 0x27b454e4c218922))) (q (q (w 0x279c13949ed80c6 0x309633689609847 0x12a635284a90ba9 0x90c6044c2784e6) (w 0x25d2614c2ad1813 0x2492292c5290a4a 0x2582615c9210cda 0x146c5eb4c2d8cce)) (q (w 0xac1bb8b2e8a37 0x130c26684350746 0x7f424c853f097e 0x30be0238b9a965f) (w 0x39c015899d0a1a 0x7f424c8b4d165e 0x2caa597c53f0db6 0x25fc5f44b4d88b2)))) (q (q (q (w 0x1b6c5a585089863 0x143461784c29697 0xc644fb899d086a 0x1b6c24c82df1696) (w 0x5642eb4c2f8a7e 0x2bc43418c189867 0xe260cc1590b56 0x11a43444c35831a)) (q (w 0x30bc4794c378c7e 0x30e600783d0985f 0x71c174803d0179 0xb9a3a2c7450ece) (w 0x244261dc27101aa 0x9c2617c0d3185e 0x224261ec24300ca 0x29d444986671862))) (q (q (w 0x17140e68622987f 0x310e26c8bec9883 0x2164622c71b101d 0x2ad2623c8890dc2) (w 0x5644444c4982d2 0x31362d6890a9897 0x1b645a5848d0e1e 0x29c418c86d992c6)) (q (w 0x312c12189bb0eea 0x175a623cc470aba 0x16f43114c4f872a 0x314e333890a98a3) (w 0x315e4b18c55921a 0x311c538831914ea 0x31662fc89d2988f 0x258c4608b3111d2))))) (q (q (q (q (w 0x175c2e983950b5a 0x56462dc62b0632 0x21643f8829f14e2 0x1b643f64c5d8dc2) (w 0x31742ae815918b6 0x1b6618c829f14e2 0x1b6453a8c5714e1 0x90c4448c470632)) (q (w 0x311e397858a8db3 0xe36248838d0959 0x315e249805d152d 0x1c64292838d0dfe) (w 0x316e392872912ae 0x1b8c2b38565064e 0x20d44f089e90dc2 0x1aec41b8a27187a))) (q (q (w 0x2f6c0ad8153187e 0x2f6e44a86bb106e 0x316a61fc36b0f3d 0x316e35d883713d2) (w 0x3176102820f0341 0x29661ca8a590959 0x243a62fc0b30a11 0x1b645ed8c61978a)) (q (w 0x318e1ca84b097b7 0x1b64632c2ad121d 0x9b44db46d997b6 0x1b6636c888884db) (w 0x2f6e12e825f0019 0x2afe2d6870f157d 0x30bc06986d91225 0x1b660a081d881a7)))) (q (q (q (w 0x1bea042c0410109 0x2442617c4910926 0x199c49140d381a6 0x34c4834c67924a) (w 0x1bf62d886fc81a7 0xe3638c838d0df5 0x22aa634c3950799 0x229a635c8a90cce)) (q (w 0x22a2636c8ab0cda 0x34c4514c6f8b5a 0x1c941c6895681a7 0x311e2b28c46871b) (w 0x53c02e838d871a 0x26ec61e8c0904e2 0x1f3419383290486 0x21144f0884b0e36))) (q (q (w 0x149c36a884f0fd2 0xc7c068811e98e3 0xd8439281f70e96 0x1b842c581190886) (w 0x31946384c738b1a 0x2f40e382e898e3 0x1c3c3a187650b72 0x129c38c871d0dfe)) (q (w 0x9c4211814f00ba 0x1b4c61489bb187a 0x280c51387930daa 0xab41218837106a) (w 0x31c449382ad0d72 0x16e6193832909c6 0x149c3a1ca670da9 0x16e62dc888d112a)))))) (q (q (q (q (q (w 0x1b54614cc451095 0x1caa63ac52718e3 0x1fc44ab86fd0952 0x56413a805d1096) (w 0x1c6c19383290486 0x213c3f48c471096 0x149c36a884513c2 0x54c0ad838c8953)) (q (w 0x30f4138805d13c2 0xc9c19482431376 0x9d40a98c2e871b 0x1e2415a8063153a) (w 0x90c623872512ae 0x1fa4254838d0d6a 0x213c3e6871b13c2 0x149c36a884b108a))) (q (q (w 0xe3619383250652 0x1c8a254c5ff0d95 0xe344834c77931e 0x12ba1c6c0d30b72) (w 0x9d22dcc49300ba 0x4cc6174c7980ca 0x2f40328275095e 0x16e438f89570e8e)) (q (w 0x212c38d87cd09c6 0x1e44172820b05ce 0x15942b386e30486 0x1b5442289e10dca) (w 0x27443ba4c7b8a4e 0x9d23bacc0903ca 0x31143ca49d180ba 0x82e121820b05ca)))) (q (q (q (w 0x34c1c68c7b120d 0x47c2c7438d9226 0x1f943a689570e5e 0x19244ba474d90b2) (w 0xf43a380bc8fcb 0x90c60482710e02 0x30240a7896a98f7 0x18e43704c7d9376)) (q (w 0x255c3b58565038e 0x53c4ba872105d2 0x90c4dd8c0918f6 0x14ac5a383270652) (w 0x31fe42c87950daa 0x79417480b31505 0x185c1744c8192ea 0x19c01f803d0e56))) (q (q (w 0x1c7c4ab87350e8a 0x1d164258c7e8c2f 0x15944ab8c8111e5 0xc9c19482430aba) (w 0x1b4c5a387e498ff 0x1d343f2c6d50a56 0x1e54193832918fe 0x14ac28886d3168e)) (q (w 0x26a3a6c84b0daa 0x79417480bd010a 0x255c3a3873b12ea 0x90c2b285890e3e) (w 0x21619383250652 0x1b2c21283d5090d 0x17cc2f486990c42 0x19cc47c88fd0b7a))))) (q (q (q (q (w 0x255a04dc43b148a 0xf5619383290fca 0x22dc47d82c30135 0x133420284868137) (w 0x17cc4de86210d32 0x230446188bf0b7a 0x2914339809b17f2 0xca431c83d50876)) (q (w 0x1b4c3158327064a 0x2d1c27180850dc2 0x1d3436a852b0da6 0x21643a2877d0e82) (w 0x21627187951096 0x163a04dc613038d 0x311c397852b0e9e 0x134443643d58aca))) (q (q (w 0x318462280848b13 0x34c1c68c65010b 0x1cd400080668c27 0x255a30bc71f0c2e) (w 0x27321eac97507aa 0x2fc443246398b12 0x23cc19282ab0c72 0xe3406980850c26)) (q (w 0x90c3ba40859112 0x1e4c63d82e68c27 0x1b8c42c88570e36 0x184c4ba89570416) (w 0x90c36a86d30a56 0x30ea31cc5650ace 0x212c422871b0f22 0x3c237473b968e)))) (q (q (q (w 0x71c317858f013a 0xbc07b80ef00ce 0x1f14399876b005a 0x1c840a7803d18f6) (w 0xb9c17289750e3a 0x1e4c3f489bb04e2 0x215c42e873f0e36 0x184c31c86e510b2)) (q (w 0x90c36a86d30a56 0xbc121873a805f 0x1b1a017c4e31852 0xaac04ec90f0b12) (w 0x23cc017829d055a 0xe3406980851112 0x7a43bb81a8805f 0x1f6a042c1551812))) (q (q (w 0x27a077c5330e02 0x36c06e8aa50e7a 0x1b4c211808501de 0x3c61482430daa) (w 0x2fc4266887111ca 0x2f1449382c30d8e 0x21619288bd11ee 0xaac4938bf110e1)) (q (w 0x23dc042814f855a 0x9c438d8794810b 0x3bc06b80dd05ce 0x1b5436984230c26) (w 0x3ec50c41558486 0x286c06a803d0416 0x9c417386e30dca 0x211438d879113c2))))))) (q (q (q (q (q (q (w 0x53c12181551096 0xbc44688f7010a 0x244c1c684e301a6 0x3dc02080bc805f) (w 0x251c5fa887c8083 0xa7c15682ab1192 0x23e433688fc810b 0x53e52d86e481ef)) (q (w 0x145c2b081558daa 0xe3628b89048417 0x203c3bf88510daa 0x1b92299c02f01a6) (w 0x1e4c4f082e709d2 0x241a309c837106a 0x2dd2299c8890a66 0x2efc63946398a4e))) (q (q (w 0x162c20c87bc8e67 0x1cca39dc4ad0b1a 0x211442789e10fd2 0xb7c36786390daa) (w 0x27419383290642 0xab415580d3005e 0x21ba04ec533053a 0x1f62399c8bb17ea)) (q (w 0x13cc37084470172 0x1cac3a489e109e2 0x123c36a884b108a 0x2fd45df88f70a3a) (w 0x245445e892710e2 0x34c1948327013a 0xab414f802f0486 0x55204ec5330556)))) (q (q (q (w 0x246c3998bbf0c72 0x147458147338416 0x2efc47b86e50e7b 0x22f4493887117ea) (w 0xaac04e8733122a 0xbc069829f055a 0x1bda04ec8890a66 0x10f43a5873b0b76)) (q (w 0xdc42c6858b023e 0x13cc05a80b9016e 0xaac3958bbf09e2 0x24ac1218c75091e) (w 0x1d2442587cd123e 0x1b5442787e9108a 0x2eb46384371975a 0xdc448180851132))) (q (q (w 0x34c017809d1132 0x2162128486805f 0xb8c22387d90e55 0x1d2427984f10172) (w 0x1b4a04ec84b108a 0xb8e4ba80d38c92 0x1e72017c02f1145 0xc9c4ab43718c92)) (q (w 0x794172443d8652 0x15456a45338da6 0x20dc5138ad48b77 0x1cee1218aa48e67) (w 0x15b638f87dd0ad9 0x2de238fc73317f9 0x305c1e847338486 0x89239fc00f079e))))) (q (q (q (q (w 0x11ac344868f03d2 0x15942b38c188e8b 0x37c02380768e97 0x1d3e0c582928e9b) (w 0x1dd62c7841b0b19 0x13da3bbc10f0a19 0x2d4279477d87f2 0x1f662e286b28f7b)) (q (w 0x18c434447db84ba 0x14643de446788ce 0x128412f86b28c63 0x1f762938a088f7b) (w 0x141a3f2c2ad1111 0xf4c1d147778eee 0x2e6c286491f86ea 0x1f863a487e09433))) (q (q (w 0x1daa3eac4d90fa9 0x2be42c54ad58e42 0x1ffc5224b758daa 0x2efa3ffc681075e) (w 0x149c4794b798932 0x2f164238856975b 0x27460ac89d10df9 0x26a5fccbc50dc9)) (q (w 0x14fc25f409b8272 0x16ac49a4c178932 0x30a602a84c29833 0x108623484210d11) (w 0x11a6284874d0985 0xddc61dc4270745 0x16dc0b685de988b 0x31960b88bbc98c3)))) (q (q (q (w 0x69c0d281e7044d 0x81410781a698e3 0x191632286d2841f 0x1b423a7c25d0e9d) (w 0x31e2639c52b0c86 0x8c3e34c758486 0x16cc3cf4c7988da 0x694100822698f7)) (q (w 0x199c37141a98352 0x320618b854c98ff 0x2f3c4874c8397d2 0x3216568890a979f) (w 0xe545534c8793c2 0x322e33a86e29913 0x20943444c8d864e 0x32464c38722991f))) (q (q (w 0x2a9c649ca4315a1 0x2f3e5e78888992b 0x1b84568866d1259 0x27ae4f584b0992f) (w 0x242c589c1591625 0x21643f88c831933 0x24446418c851937 0x27da64ec02f121a)) (q (w 0x14e4538859d0862 0x200c3f64c9f9176 0x199c2d6862d1626 0x157464f8c831182) (w 0x199c641890a9007 0x90c4e6880312c2 0x18c63148039936 0x1dec4c38b1298c7)))))) (q (q (q (q (q (w 0x18c64182731216 0x21b447981590556 0x243440184d70992 0x14d425f48038486) (w 0x200c4884c9b8932 0x200e5e7802f193a 0x10b436183db0911 0x13142d385a108aa)) (q (w 0x27bc3554bcf8a92 0x200e401888893df 0x2e605c80b500cd 0x3276422874909e1) (w 0x327e290852317fd 0x1cb44ab885f1919 0x148429182e712ea 0x90c36a864509d2))) (q (q (w 0x8f2274c56b0ad2 0xf240d1485f83ee 0x8411183990d22 0x1d6402d817d0c2e) (w 0x255c39487a50dfa 0x1c6c12182750ebe 0x174c2d785b11866 0x1df2010c7f102b2)) (q (w 0x1e8404e80b9083e 0x20944ab80210e62 0x21143a48791109a 0x30cc38d824304ea) (w 0x5642e985af0d4a 0xca431e884b0fe2 0x20b41558327064a 0x1b84339866d15a2)))) (q (q (q (w 0x174a010c84513c2 0x255c0ac863d13a2 0x1c6c3f883270652 0x1b8433982431096) (w 0x28ac010884513c2 0x864868bf9121a 0x1bf204ec2ab10d9 0x106421e897500b6)) (q (w 0x30cc13a86890e5e 0x1c6c41289e10ba6 0x213442282230fe2 0x18f43698b571096) (w 0x8436f824302b2 0x35c077405b921a 0x191427482e70c86 0x280c3c986d50da6))) (q (q (w 0xf44ac40b98486 0xb9c09c85af01f6 0x1e442e9827505ca 0x212c42287f10e36) (w 0x286c0ac863d0da6 0x161405c8857191a 0x27444ab40b98486 0xb9c6468a1b01f6)) (q (w 0x1c6c3c889e10ba6 0x1b4c42588450fe2 0x2e412181590c7a 0xbc010890d00b6) (w 0x78c0e340219006 0x265c138405b8266 0x222205cc0631542 0x11403b41398042))))) (q (q (q (q (w 0x88e24185a68347 0x12f21e4c5690dc1 0x13244e644e9870e 0x1cbe3578ba28c2f) (w 0x26ca398c5b312e1 0x91c138475f8626 0xb1c0db477d80ae 0x83414447a58312)) (q (w 0x4044ab4803850e 0x170400649718892 0x1fe434549978b7e 0x18f41068203146a) (w 0x213436947f98cda 0xf1c4d9c5d1130e 0x19b42d5863d0d12 0x27464ba8970878f))) (q (q (w 0xf1e1e3863d15e5 0x2d5e22483650761 0x1b4420d858708d9 0x2d5c2e88987109a) (w 0x1c9438187c30f62 0x4042d5863d0d12 0x11241e386e30ff2 0xf1e3368bc50dc2)) (q (w 0xf1a20dc2bd0525 0x1fea1e3c63d15e6 0x19b41e385dd0f32 0x1e7a1e3c63d0b56) (w 0x17a23fcc5b1048a 0x54c4b44af38b7a 0x2d5e64885d092d3 0x2f3a5d1c4150731)))) (q (q (q (w 0x169a5e2c0e501ce 0x2f14015843106b6 0x2f162a486db03fa 0x2f3e2e986a704dd) (w 0x2fe62d68c911625 0x1742648ca231041 0x13a62d486ad09d2 0x328610381370389)) (q (w 0x1ae2651c1050b3d 0xcc2652c6891046 0x177c144828501fa 0x5c43f689b90f02) (w 0xcc612085ab15e2 0x177a653c1f105f9 0x1e7c3c14ca98ff6 0x32b63f885d09957))) (q (q (w 0xdd41e14caf9096 0x32ce2478c049963 0xc3418784350055 0x32d6597853f0db6) (w 0xc7618d831d0055 0x198265bc5ff07d9 0x2b12330c027004a 0x11642864cb982b6)) (q (w 0x32f638788449977 0x25aa65fc5270da9 0xef2660c397071e 0x19343104cc38bf2) (w 0x331e35284b0998b 0x26dc13986a513d5 0x1bda4f5c159072a 0x1a7a664c5af0b62))))))))) (q (q (q (q (q (q (q (q (w 0xf44315822108be 0x1d843db85d1034e 0x2ef43c187871446 0x572110c5ab02e2) (w 0x6ea3a9cc210ea6 0x15d43754ccb8476 0x333e0ac87ee999b 0x5643f7c5ad0fdd)) (q (w 0x4742c84cd1855a 0x1e7c2e484ac99a7 0x12ac1394cd593d2 0x280c66a86d08957) (w 0x335e0ea862299ab 0x33661958b810dc5 0xa6266dca670da5 0x1b8266ec1850676))) (q (q (w 0x2e266fc6730aca 0xca45be4ce1855e 0x338e387883496fb 0x33961a185770ddd) (w 0x2542673c527160d 0xd9c1fb4ce98b5a 0x1f7615187dc99d7 0x1b42676c34f04fd)) (q (w 0x48c04a4cef8a5e 0x12642614cf1815a 0x33d620f86d099e7 0x1b9267bc6471866) (w 0x3fe196828701fe 0x1b52196c44709ed 0x64c2f84cf98a22 0x33f60c985ea99f7)))) (q (q (q (w 0x25c267fcc2f12ad 0xe3c37f4d018df6 0x34162fd86c89a07 0x1772683c75902f5) (w 0x75417e4d098892 0x341e68387289a17 0x3436247851d095d 0x2a6a687c51d0da9)) (q (w 0x25aa663c395198e 0x10fc23843898712 0x3446123879e88e3 0x1b92689c21d0329) (w 0x1e9207ac0f301ea 0x102c31047a58bf6 0x345e26486c69a2b 0x175268cc47d0d31))) (q (q (w 0x1b8a68dc38b0b5e 0x1a9c4db4d1d8cee 0x23a4f5c15913d6 0x347e1498297067a) (w 0x9da690c51d14bd 0x15ac3724d2380be 0x349e29186d49a4b 0x1fce1ca87f313d5)) (q (w 0x23a4f5c5f71465 0x16f466b4d298216 0x34b630086ca9a57 0x2fb2697c0630fe5) (w 0xafc14c4bed89a6 0x54c12282729a63 0xafc1998b909a67 0x34de0a8896a9a6b))))) (q (q (q (q (w 0x31742ef4d3982ae 0x1e7469b4d3b82de 0x17d41f3479d936a 0xe3c4b44d37890a) (w 0x4dc0bd4969872e 0xa8c12089fc82f7 0x34f60f781d893fb 0x1ada070c0e10199)) (q (w 0x34fe2d68ce399c6 0xe8a647cc8f1079 0xa7c1984d41886a 0x9fc0248b428663) (w 0x242463288ce8093 0x350e073807698cb 0x2a0a68fc6b11a3d 0x2a9a65dc4991976))) (q (q (w 0x169a6a2c6b91332 0x17dc3314d47890a 0xdf42f485f10326 0x94c12a872f0856) (w 0x9642de8257001a 0x352e1db85ec9a93 0x17aa559c6471565 0x131c2ce4d4d830e)) (q (w 0x123c4a84d4f890a 0x1b6c1878a209aa3 0x3e406b80ba9aa7 0x153205dc4f709e2) (w 0x306a6aacd53061a 0x3ac0154c1b892a 0x5c1f34d57886e 0x172c3cf4d5989ba)))) (q (q (q (w 0x322e1018c8a9ab7 0xc1e18383090055 0xa52184c1d70c4d 0x2352689c2971a26) (w 0x357645988dd180e 0x186261dc94f1875 0xb1c3624d5f8c5a 0x1a6a6b1c6011ac3)) (q (w 0x1d6c0bc4d658476 0x32c41f64d678062 0x1cc25f4cb187d6 0x35ae12a86b29ad3) (w 0x2c405780450129 0x35be1bd8d409adb 0x2a526b8c37b0745 0x32442e84d738a4e))) (q (q (w 0x35d623583950d12 0xe9a6bbc0cb0a19 0x14743684d7986f6 0x255631789549af7) (w 0x2a463198a91172d 0x1f26bec63d1525 0x191c36840a7814e 0x360631985d29aff)) (q (w 0x360e35b89990ba9 0x6be14d81af0529 0x16326c2c3810785 0x18c5264d878236) (w 0x2d0a05cc2af0172 0x2b22526c27f008a 0x10342834d898c5a 0x110422686889b17)))))) (q (q (q (q (q (w 0x262e250898a8883 0x1b8a6c6c2bf16a5 0x1aca33ac6750656 0x2f9414c4d8f893e) (w 0xe442564be5852a 0x14c436a43918a5e 0x364e00380cc9b23 0x58a582c4cb1609)) (q (w 0x94c20d4d958276 0x36660b3814a9b2f 0x1646211841d0b21 0x1da5bbcb770959) (w 0x126c1d14d9b8012 0x17426cec4c5097e 0x367e41b85ab1446 0x1a0c371820d16b1))) (q (q (w 0x36262d68d889b43 0x368e2d881310ba5 0x35f26d2c37d0779 0xa226d3c3950a4e) (w 0x1dcc1124da98482 0x36ae19c86ec8ee7 0x2f3a198c63d0661 0x1c9a5e7ca23144e)) (q (w 0x36b616884cf00e6 0x2dda6d7c1810525 0x58a5bbc9e91446 0x279c4dd4db1827a) (w 0x279e14f81591866 0xa4a397c37d0e5d 0x16ac6b94db3867e 0x36d60a181929ae7)))) (q (q (q (w 0x1cc168c2d104fd 0x36e62b28a449b6f 0x36ee03182a104e1 0x2d0c52680071a25) (w 0x145c2c54a4d84a6 0xc945de4dbd8ac2 0x36ce15b8db29b7f 0xe2694c04b1a51)) (q (w 0x2c8445a4a6d94da 0x4f609e8d3c9b83 0x26a36cc2190db1 0xd9c5d1409b83ca) (w 0xd9e15f8cdc83cb 0x2eaa184c5c50611 0x16cc55e4ba38b82 0x2eae2d68d5e957b))) (q (q (w 0xba66ec2ad199d 0x99c09c4d3d8dba 0x8636e80208273 0x156254ac5ab1529) (w 0xaa2aac555004e 0x18dc65c455981be 0x2e5e3088b969973 0x4e26afc2671a79)) (q (w 0x66c01041398dba 0x370e31c86d08043 0x6ea6e2c0150371 0x188442a4dc7802a) (w 0x10b41d34dc98c56 0xf0c6e5c3e907d6 0x373e09585a49b9b 0x6526e8c34b0dd9))))) (q (q (q (q (w 0xa4a6e9c2fd0282 0x31dc57b4dd5830a 0x38c219855a98ef 0x375e542850f0a0e) (w 0x376622884250915 0x38c6edc42f0ab5 0x37766ec850f0a0e 0x18e447b851d1229)) (q (w 0x377e2d58d7c8c73 0x3326f0c5ab0ba1 0x18f446b4de38096 0x379e012855a9bcb) (w 0x220a419c8331101 0xcc44594de982b2 0x37ae46b888311a6 0x10426f6ccbd0da1))) (q (q (w 0x92444d44118852 0xdd453b4def913a 0xb6400b8cb707d6 0x134c254859d05b6) (w 0xef265bc5ff090a 0x2e526f8c40b081a 0xb0c1494b958b5a 0x8442238a8a9be7)) (q (w 0x1d2437286e109e2 0xd0401c4df593c2 0x37e61f789a89bef 0x1ba257fcaff1531) (w 0x17aa6fdc79f10ae 0xe545944dfd8322 0x37fe0c181b69653 0x1a7a700c18514f5)))) (q (q (q (w 0x16662cc8129170e 0x2c82701c3c71155 0x11440424e058d4a 0x381e0888052810b) (w 0x1a8a704c3431bed 0x180c6e24e0b8c06 0x383633b88a89b8b 0x378a707c5ab1535)) (q (w 0x240474de38216 0x384e2fd85ea9c23 0x762696c2d91a59 0x18942e28e158436) (w 0x24408b4e178c42 0x386629e850c822f 0xaa570cae116b1 0x17522a5c5470a96))) (q (q (w 0xa7c2d58159165a 0xebc23083ce965b 0x386e0718de288c3 0xf9c1f184d9002d) (w 0x149c54c43e38bf2 0x2ef407f8d069c3b 0x212422683250492 0x341e4b0866d191a)) (q (w 0x16842d2842f0911 0x10d421b84c28913 0x15e42bd80389c3f 0x388e0fc81649c43) (w 0x326c0c5ad1b01 0x126c24e827f02be 0x14f40154e258d62 0x19343124e278a82))))))) (q (q (q (q (q (q (w 0x38ae1dc85ee9c53 0x56c1374e2d8bea 0x38c6061802a9c5f 0x38ce49385131235) (w 0x2a2e3718a1b1515 0x22240c083330525 0x1ac417f88a3055a 0xa7424e849b001a)) (q (w 0x38de17f88a29c6b 0x1ae471a88b90546 0x2de46aa89109c6b 0x186c370890d0c66) (w 0x242c2d681bd135a 0x127424d800d03ae 0x2aa44854e398dba 0x126c00681d71c77))) (q (q (w 0x153c6a94e3d893a 0x199c4868e3d1222 0x20dc31d8a031c72 0x72c71a883513c2) (w 0x126c00681d71216 0x36ac489454f893a 0x24322a7c54f1c73 0xc144884e3d9456)) (q (w 0x242c31586229c7f 0x2444720caa90da6 0x20dc50186ad1416 0x24422a7c54f1c6a) (w 0x153c48683051456 0x153e71a88371406 0xc3e187830d0055 0x38d618183010055)))) (q (q (q (w 0x21b2721c5b312a1 0x242a722c27f00e6 0x1b6c5f5862b157e 0x228c121814d091a) (w 0x2f2c2a788cf062a 0x391e2fe83bc957f 0x29ec48383211401 0x242c45c81831906)) (q (w 0x16ac2d68d071212 0x20d43cf89e10f02 0x1ae40108139106e 0x228c121890d025e) (w 0x77618b81dc9a0f 0x52c0c18bf91111 0x390c4848b3b03ba 0x341c4898beb1216))) (q (q (w 0x34358848d0d5a 0x1264482849d0936 0x90c55f8a0b121a 0x7762a788cf1146) (w 0x199c39188051359 0x2fac4854d078b5a 0x6f44898d071c87 0x60453d814b067e)) (q (w 0xab415188891172 0x1ab4451824303ba 0x126c00686b1091a 0x24342a788cf093a) (w 0x77618a8abf1416 0x1bb408a85751bed 0x74c01c4abf8dd6 0x341e315877883a7))))) (q (q (q (q (w 0x241455f89d9120d 0x39260ee89110932 0x21b444480731295 0xa8c15482a71146) (w 0x127424d800d0d62 0x1cc147494b853a 0xab415888a310da 0xa4c14a81811112)) (q (w 0x252c45c833f1c97 0x212c50e86b9053a 0x126c00686b11c92 0x39144514e49893a) (w 0x60444481390562 0x126c00686b10276 0x244c2a788cf093a 0x252c45c829d1c92))) (q (q (w 0x183c1dc85f09c8b 0x38941e389090bd6 0x244435a86ad00e6 0x1a1c724891303ba) (w 0x2422726c49d1a3e 0x6c42f58e4f878e 0x1484291861c8363 0x1914728c6d50ad6)) (q (w 0x215c4288c8d0dca 0x9d2396c7930e5a 0x18f402a86d3147e 0x52c0a681b10162) (w 0x132c39682e5037a 0x4e410589070256 0x10ec72688a30486 0xc8419e833b0072)))) (q (q (q (w 0x22e472282931a3e 0x1ac4356829d1296 0x233c24e849b001a 0x244424c89050a9e) (w 0x1a1c724891303ba 0x1b9450d8e508363 0x323441b8a030c8a 0x1b52396c83513c2)) (q (w 0xf22428c645193e 0x278439688510ce6 0xf2641b88351406 0x24141e481b10d71) (w 0x24442a788cf0932 0x6c6724891303ba 0x126c00686b11c95 0x252c45c829d093a))) (q (q (w 0x1cc158886c8e5b 0x4ec0c0827f1112 0x127424d800d0d62 0x21464a588b9053a) (w 0xa4c53d82b71791 0x258419088b9147f 0x2f2648986b50dc6 0x280c12186130da9)) (q (w 0x132c6e74c9f906e 0x327c45182b71a3e 0xe4483855d08fa 0xcec19e8a010dca) (w 0x12743588a3f0642 0x24142a788cf0d6a 0x244c0ee89110932 0x27840d8890d1c92)))))) (q (q (q (q (q (w 0x2a2a51fc6b7106a 0x2e043cf85db0b5a 0x92419280ff050a 0x12345e48a3f1172) (w 0x244c2a788cf0d62 0x278441b81b11c92 0x6c635b88350f02 0x1ab40d881411c81)) (q (w 0x244424e849b001a 0x1adc41b8a0303ba 0x327c42888a28363 0x1cb445c8321147e) (w 0x244c35b81b11296 0x233c0ee89111c92 0x6c624c89050a9e 0x77636d86570639))) (q (q (w 0x2ad2142c62d1215 0x1b222a7c6770e0e 0x176e30284cd058e 0x1b62383c4a10019) (w 0x1014015472d83e6 0x252e28380c310a3 0x142251fc4991506 0x62414b494b9296)) (q (w 0x2f261a186ec9703 0x76264fc2c11425 0x347e31286210292 0x390612c82570019) (w 0x3916265854b097d 0x29b2724c4530779 0x58a725c5eb0322 0x1e65a18079004a)))) (q (q (q (w 0x2d0e12982b91ba9 0xf361e6847107a1 0xfec22e842d0709 0x94c15c8b5287f7) (w 0x3936206862088e3 0xe23aac7550e39 0x394e19e8e518676 0x2e0272ac2170d3d)) (q (w 0x1ebc38e4e57857e 0x396e11781b29cb3 0x25362fe83b71299 0x64a72eca8507cd) (w 0x2d45f94e5f843a 0x2fce3898010816b 0x37fa730c2510e1d 0x10941c24dff82be))) (q (q (w 0x2412731c39b07ce 0x399e2568e65891e 0x14324e0c9c104e1 0x39a624c8cbb1656) (w 0x39ae11d85f70371 0x8bc736c33b06c1 0x31de2d98c769cdf 0x39c60b7867b0bbd)) (q (w 0x39ce30d863b0ff5 0xbf26c5c49f1b15 0x273c5ac4e7584c6 0x9c014831e939f) (w 0x18b42d68b569cef 0xac2028ba69cf3 0x39f621b86209cf7 0x1d3273fc5351a9d))))) (q (q (q (q (w 0xf4c22e4e8184aa 0x12641d383a5085a 0x1adc4874e838a0e 0x2552743c8371d0b) (w 0x23cc486890b0a4e 0x2a9c4854955920e 0x3a2e5118e89921a 0x325449d4e8d9d0e)) (q (w 0x360a747c9411292 0x20f47424e918b5a 0xc247464e93930e 0x3a5e6c4893a9d2b) (w 0x3a561c38a851d29 0x1adc49c8c7f128d 0x1fb44c389e1107a 0x3a6e52185d09d33))) (q (q (w 0x24dc2d68e9d8dca 0x17043594e9f9286 0x3a8e1778cba9d43 0x149c52f4e959d2a) (w 0x25564aa89109d4b 0x3a9e0a58333032d 0x21541908e9d1225 0x117471f8b310aba)) (q (w 0x10b418483d30bf2 0xe1c1d38a85074a 0x3a5674a83390016 0x23220cbc1970295) (w 0x226449a88b10662 0xcc648689111c9e 0x231c45782411659 0x2d12596c933112e)))) (q (q (q (w 0x24f449a8b991922 0x325a5a2c92b11e2 0x21544868b451d36 0x3a5274ec9111662) (w 0xbbc2864e959d46 0x3a0e2bc8e829d53 0xdc13082ed1d4d 0x3a9c17f81669d4f)) (q (w 0x17d43018ea90d5a 0xe9c54283a50052 0x24c274ace950016 0x3a944954ea78d6e) (w 0x3a964a389491206 0x2e624e5c9cb1d0d 0x251c4a486b71332 0x34745218b969333))) (q (q (w 0x3aa649c8931128a 0x1a7a755c63319b9 0x2e544a2435586aa 0x3abe35b8ead9272) (w 0x3aa274acea31d29 0x5644484ea394c6 0x2cc42ea8b971152 0x1b92759c7f11d63)) (q (w 0x3a8c7524eb590b2 0x1ab42468e7b14ea 0x142c286855d0ade 0xc841c385f51d06) (w 0xa401383a5150a 0x15e42854e83874e 0x385c36d89549d47 0x142c286856f091a)))))))) (q (q (q (q (q (q (q (w 0x33401483871d06 0x1c00583a7004e 0x273474a8035150a 0xf740668ea3069a) (w 0xe9c54283a5004e 0xdc01a800b000e 0x153c47c49559d2a 0x1f744514e8391f6)) (q (w 0x1f76483890f1172 0x24ea751c5b30bbd 0x90c1734ea5954e 0x3ae642a85d09d6f) (w 0x3a9675c8ea51281 0x12fa743ce871446 0x5346c14eb987ba 0x9c0668cba9d77))) (q (q (w 0x255400580070746 0x236a75ec0351d2a 0x37c0664ebf805e 0x234c1e388d69d83) (w 0x3afc761c02f11ba 0x220c75588d49d8b 0x12fa755cd5f11b6 0x12640038cbb1d82)) (q (w 0x255475e83dd006a 0x1ac40a549559d2a 0x28c4066821b0a1a 0x142a74ac0070072) (w 0x3a5475ec115021a 0x3b1e00583a49d2b 0x20f437286b9128d 0x3b263f6898713c2)))) (q (q (q (w 0x360c754cea9128d 0x1b6c0a683211662 0x181451481669d97 0x18846fb8ba31d96) (w 0x9c74a80290072 0xe1c1d38a851d7a 0x3b1c1e983dd0016 0x844564e9592aa)) (q (w 0x86e10d86229d8f 0x2434765c66d1211 0x2f0c46c4ecd8dc6 0x28642834bc3805e) (w 0x1ab41d38a85004e 0x286600580071d2a 0x5c43f689b90e61 0x24f44a188c91732))) (q (q (w 0x3a5644c8949126a 0x324767c3350071 0x18b44a04ed18a16 0x3a92769c8551276) (w 0x3b3a752c8590fe2 0x25545428ed1022a 0x7440a54a199432 0x3b4675c83a28297)) (q (w 0x39a40668ec1004e 0x286424c800b000e 0x171410d4ed58066 0x3c3d94ed59daa) (w 0x13242c147b388d6 0x3b6619d8e949daf 0x3b6e08a810d1505 0x286476d8ed50071))))) (q (q (q (q (w 0x10b41d14ed592aa 0x3b3a76ec5ff0d3e 0x3b544aa8a191db6 0x28662ae8a6292ab) (w 0x85c3af842d0d3d 0xf6c21683a89d9f 0xea4004882a9dab 0x2e644a4482b874a)) (q (w 0x3b861e3893e9dbf 0x2502771c8550da5 0x24324bbc93b12ee 0x3b02727c9111c9e) (w 0x2a9c4a14ee5808e 0x251c5358ee7927a 0x160c1a985a69dd3 0x20ac1ee8eeb8682))) (q (q (w 0xcc4c0850d0a0e 0x3b545428955006e 0x251470e89269ddb 0x280c35b88ff1272) (w 0x1b9442c8857143a 0x3bbe2ae856f1332 0x250c49585ad1b4d 0x240c49e88f11292)) (q (w 0x3bce15b87de9de3 0xe42bc89810a0d 0x26042864ef5950a 0x1f7a77cca851def) (w 0x18144888ec304a6 0x3bbc16185ff0bf2 0xe44c085070ade 0xd3477c882b1dca)))) (q (q (q (w 0x3af419083871dea 0x255477686db150a 0x287435c8eac9057 0x3b2476f86e510b2) (w 0x1cc60b887309d5b 0x1434761c0cb0019 0x33ee2fd8cfa9d93 0x2a14764c7071d91)) (q (w 0x3bb424f850c9ddb 0x2554542882b05de 0x109c1bb8ed09057 0x43477284990a0e) (w 0x3bb64158ed19cd2 0x121e1ed842d090d 0x235446c8d4511ad 0x37de2bc8df69deb))) (q (q (w 0x20ac734810d1dda 0x24ec33b89329ddb 0x22743198cd09df3 0x235446d88d91106) (w 0x12c0474cd1805e 0x3bf61ba83bc9df7 0x126401b8b2b0a0d 0x3b947344eff9056)) (q (w 0x16562ca869e9e03 0x3bf2780cf01097d 0x13247804efd87a6 0x3c1662285069e07) (w 0x28747574f0787ba 0x266437288590fe2 0x11541a8869e9d5f 0x20ac76d8ed10b06)))))) (q (q (q (q (q (w 0x353c7824ed19dda 0x3c264158ed10932 0x3c24785c56f0071 0x3b444158edb0676) (w 0x3c3677e85f09e13 0x298c46482a31161 0xe1c7548ead1d9e 0x35c4786855d0642)) (q (w 0x85c34f83db085a 0xd3401b821d1dfe 0x20ac76d8eed1e12 0x383670688a69d9f) (w 0x1dfc7068b3704e1 0x21643748eb10fee 0x244c14e89111d66 0x367402a8a290d8e))) (q (q (w 0x35c47868ecf0c02 0x16542ae83db085a 0x87410b8eff0d3e 0x3b44784834d006e) (w 0x20ac76d8321070e 0x12642834d9d9dda 0xadc0178ef49d9f 0x1fac0174ed1853a)) (q (w 0x311400685fd1da2 0x233c283838706ee 0x17e47824ed18932 0x3b32768c4991da2) (w 0x3bd659889991d4a 0x181412f80451a25 0x12fc1bb8c45001a 0x3b32782c4991d9e)))) (q (q (q (w 0x21544868b451d36 0xb0c78283dd1222 0xe1c7688b311dea 0x11442ce48558642) (w 0x21547838ecf1656 0x1ecc76f44518932 0x23c443e89431132 0x37a444e47b39256)) (q (w 0x3c0274dc02f10ab 0x9fa767cedb0932 0x53474d8ed184a6 0x1b9442c87f10bae) (w 0x3a723d9ced30f66 0xb0c26887b30bf6 0x3b3c1ee84b91d5e 0x11442ae8321070e))) (q (q (w 0x3b6c19d84511e16 0x25245a2894288a3 0x2d1601b85828f67 0x3a6e76d8451069a) (w 0x3b8a74cce991dcd 0x1b9442b8e9d9406 0x3b4c74f8e991d1e 0x3a6c78183870aba)) (q (w 0x3674228834d1dfe 0x12644aa83211dda 0x114636d882b1db6 0x3aba6cec3770019) (w 0x3a6e1908e99870e 0x1aca74cc55d1d31 0x32c17c800d06f6 0x20ac24c84511cd2))))) (q (q (q (q (w 0x4e4451445192aa 0x3adc456482b919e 0x319444448ad91b2 0x844574c659172) (w 0x8646d8949112e 0x2252635cc6b1161 0x3a7e46c89471d8e 0x35764698d5d1105)) (q (w 0x231c4998c07112d 0x12846bb4eaf9276 0x3b1e01c84591aef 0x3b3e4c58d9d0a0d) (w 0x385a773cbbb1c2d 0x2e946bc8eed8052 0x3b9c01c89810a0e 0x24c277fca851d7a))) (q (q (w 0x3b864a389451dc2 0x12fc7728eeb1505 0x3b9c61d83dd07b6 0x3bfc76d8499006e) (w 0x3ae2775c95508a2 0x141c2848c451dca 0x3bb41d14f018932 0x30540154c3b9876)) (q (w 0x9c6b886209ddb 0x3c0e622850d019a 0x3c0c782c39d0019 0x114477f8edb0932) (w 0x3ae461d4f0392aa 0x2401c8cbb1dca 0x3bfc76d84991e06 0x30ee775895508a2)))) (q (q (q (w 0x3bae283840b0071 0x142277fcba50071 0x3c0e086800d0942 0x1432775c4a11dd5) (w 0x188431286ad05f6 0x30ec2288a851e0f 0x362c4c5800c9e13 0x30ec22889551e17)) (q (w 0x3c3e19a8c3a9e1b 0x25547828c451e0d 0x3c347878ec708a2 0x11467848edb1876) (w 0x2556071810d0199 0x288c50186d112ed 0x37de08a8df69877 0x244aa849f0a1e))) (q (q (w 0x2a4e5988a929db7 0x127c2874f059da6 0x2a1453b800912aa 0x3ba2784c4511e0f) (w 0x1a7c76986d1029e 0x85c2ae85110642 0x3ab40ce8d829dd3 0x180c49988970a9e)) (q (w 0x251474785ad0bea 0xc84774893b1292 0x9245ab419d8aba 0x25dc52e89329dd3) (w 0x3b645988f051282 0x6742ff86050bf2 0x25de2ae85110642 0x17e452ecf051221))))))) (q (q (q (q (q (q (w 0x25dc01c8eef0bfe 0xe1c76d8f09022a 0x3b5454285110642 0x114421983a914ee) (w 0xdc4e6834c92ef 0x27dc4bb4ed98b06 0x24fa4bbc4510866 0x143a76dc9451afa)) (q (w 0x3b4c61d495592aa 0x3c1676d8a651877 0x3c262d485f11661 0xd326fbcdf70dd5) (w 0x244aa4f0d806e 0x3c3e0c485f092ab 0x126462289550745 0x1144219897712ab))) (q (q (w 0x3c4e219875e9e23 0x14fc29a860319a2 0x25dc7888df708a2 0x17f43af802e9e2b) (w 0x3c4478a8ef5119e 0x14fc29a8321070e 0x114421989771bee 0x235454888da9deb)) (q (w 0x18142fc875f005e 0x14441c38ef51e22 0x25dc29f85350866 0x3a6a548cdf708a2) (w 0x37dc22889770a7e 0x45476c8a910aba 0x14d425b8df71522 0xea24bbc45112ee)))) (q (q (q (w 0xe24aac43312aa 0x14c0064a919012 0x3b662c0800c9d37 0x24c35784ff00a5) (w 0x3bd610d8ee7001a 0x247c1a183411521 0x25dc4aa83db0866 0x97c0294a9188a2)) (q (w 0x1f6c088810d001a 0x3bce1298ef29e23 0x233a77acef50699 0x343f58f15805e) (w 0x14d47138c4106aa 0x17145c643558c06 0x39420e6c1cd0072 0x3b6a5c6cf111012))) (q (q (w 0xb5c0d9814d1b06 0x16a42de8ef50c12 0x87410b821b1882 0x389c24c8511069a) (w 0x29244a142178a7e 0x278441b8a031d9a 0x3b6a10dc911106a 0x1adc524c9310b56)) (q (w 0x17f478a421b8436 0x3402982590436 0x85c088810d1882 0x389c24c85110642) (w 0x3bd210bc5350a7e 0x389c24c8c4117e2 0x14c12c8ec48437 0x4440868c41001a))))) (q (q (q (q (w 0x85c30285f90436 0xe745488355171a 0x14d425d853f1c4e 0xf7c1ed8f070932) (w 0x10cc48f838712aa 0x3bfa10bc97708a2 0x10cc53b8d790016 0x4542bc80388437)) (q (w 0x1d7c0d98ec486ab 0x4f40f6828d0522 0x209c5ed862500a6 0xd542c1834d001a) (w 0xe8c1ef83db182a 0x14d427e84f90866 0x389c0e6853f0976 0x13ec77381150436))) (q (q (w 0x253c4bb8451042e 0xaec76841cd92ee 0x86e15c8ed0842f 0x2282146c0351e19) (w 0xa4646689030272 0x23721aac53b0055 0x9640064977805e 0x1882548c6b30b02)) (q (w 0x29dc2284b8d89f6 0x20262bc88089ca3 0x3b3635785c51d35 0x394471383010399) (w 0x180c1d14e5188a2 0x250c58589489dcf 0xe42bc845c9617 0xe277ac3470692)))) (q (q (q (w 0x4541908eef033a 0x10cc1d48387129e 0xdd476a8ef508a2 0x6760e68e5106ee) (w 0x127c0ce82ef0a1d 0x29d40e68e5106ee 0x3bbe0e78626833b 0x3a6428782f90d65)) (q (w 0x127c0e683210672 0x114429f837b06ee 0x389c7778e51033a 0xddc0e68451033a) (w 0x3b6a0cece5106f6 0x3a3274cc9390b5a 0x253c0ce8edb870e 0x17fc1d1419d9ca2))) (q (q (w 0x32be5988cae9deb 0x3aba527ca4f0019 0x2cc45498c3b0ff6 0x1172549ce951da6) (w 0xc145494e958ade 0x127c19c8511163e 0xea42ff86050bf2 0x6742288433070e)) (q (w 0x734728894f06f6 0x2a4e1808e26833b 0x6760e68451033a 0x7364978677126d) (w 0x73433686671259 0x114635b8938839b 0x141c78080351655 0x3bfe29a8a769ca3)))))) (q (q (q (q (q (w 0x29da783c2330d3d 0x5644574f0d8a7e 0x3c5e0ce86ec9e23 0x236446283251d51) (w 0xe8c21985069d53 0x2ebc5c94f19988a 0x2e5446a4baf9182 0x231c33b8960972b)) (q (w 0x3c6e46d89331276 0x3abc5d7832518c9 0x288c4c787811aba 0x1adc41b883d106a) (w 0xf6c2ce4d5d9762 0xaa44e4459d87ba 0x232476f887d130e 0x1d7c6684eaf928e))) (q (q (w 0x375c78fc3a11e3b 0x254c54c4f219e32 0x3c8e49e89491dbe 0x33c26aecd5d1d51) (w 0x1672678c0b10fd6 0x3c643018f211dfe 0xc945ca459d9e2e 0xc944634b95975e)) (q (w 0x288c5ca8f2191b6 0x1adc5d888371d5a 0xc941528eac9e4b 0x236444a88c510f2) (w 0x242a792c9991e4a 0x1b8477c8f27972e 0x20dc41a8a2313c2 0x1b92794c90f0d6e)))) (q (q (q (w 0x288c4f08f1b172a 0x1adc78dc837106a 0x3c9c4884f2b9d52 0x3cb635b88371446) (w 0x3aa478d8bb10d71 0x3cac4cc4eaf9d5e 0x17944188cd09e57 0x1faa418c60d0536)) (q (w 0x20c47928cd1059a 0x1fac2fb8f288fd7 0x38645cd8de3009e 0xe8c1d28999004e) (w 0x1fae2ae8387188a 0x65414c82b719a1 0x43c0038583006e 0x14340138b9b1bc6))) (q (q (w 0x20c653b83a7150a 0x278437082b71c19 0x3aac14e86b9106a 0xadc0174e0d9662) (w 0x20c2706ce0d11b2 0xa7405648319e3e 0x2e6c6f186b9008e 0x9c2868ea91e36)) (q (w 0x29dc1d38a851332 0x3aa61c3855d1d5e 0x266478d875f1785 0x180c4188ea90742) (w 0x1fac1ee83df0bea 0x157478b819d070e 0x64414d47eb8b3a 0x14346f18b190072))))) (q (q (q (q (w 0x378c1b380389063 0x15cc418860d0a1a 0x2722418c56f1656 0x22644648987054e) (w 0x2e524a3c9471dbe 0x1ae479088371446 0x35a45e049c99d5a 0x2e4a5cac9c91762)) (q (w 0x231431988491486 0x290e46c8939128a 0x27245ca84cb1761 0x251e2ae89471486) (w 0x20c44a385f71e55 0xe1c1d183a5004e 0x1fac77f855d033a 0xe2418cf170b3a))) (q (q (w 0x3c1c01c49478466 0x3bb24e4c5730ade 0x2722521cd470252 0x16743f5883107b6) (w 0x141c7288a848b3b 0x167450583a48fd7 0x2e560878ee49063 0x1aca5e0ce69182e)) (q (w 0x2e6c2fa8a2f009e 0xe9c542850d004e 0x1fac41883dd1782 0x2ba027c59d1e1a) (w 0x33444ff8d5d059a 0x378c082859f1332 0x1be22cec50b019a 0x3cb449c89450c66)))) (q (q (q (w 0x5a41478e8300aa 0x334470682950526 0x1be62ae8b31001a 0xa4c006818b0071) (w 0x62c047829a8fd7 0x1fac00680390582 0x266437c85730ade 0x9c2ce855d1e56)) (q (w 0xf7c2fa860314ea 0xe9476a8a8507ba 0x12642508a77074e 0x3c5c027848d0d62) (w 0x37ba027c19d070e 0x310400643df966e 0x14242ac80470b3b 0x311456c860c8df3))) (q (q (w 0x141c5ca850c9063 0xac036800c945f 0x31c2ce802a95b3 0x3c1c0ec4b37817e) (w 0xa431086250b8a 0x188a5e0c3a7150a 0x160a5e1c5c503a6 0x12fc517840b1486)) (q (w 0x3c5c5e083a11e02 0x13c41883db07ba 0x18945a281d89063 0x12fc00385951487) (w 0x3c642868a2f1736 0x9c0148427074a 0x20c477386030476 0x275a418cf17009e)))))))))) (q (q (q (q (q (w 0x215444e88d3055a 0x236601788d91106 0x23624ebc1251a8d 0x17d44eb88d98ebe) (w 0x10146228ee707ba 0x13c1c388310eee 0x17d446c48319e2e 0x10cc77f83a31dce)) (q (w 0x20c61c38f171062 0x1ab424c8a850c41 0x13e027883111b3 0x61c2f848319db6) (w 0xa6c1628efa93af 0xe4162c1850526 0x175c15689da968b 0x220c42a889d1bca))) (q (q (w 0x86010802f1d3e 0x182401085bd1521 0x13c0ce83870dda 0x311431040219062) (w 0x188a2ebc5fd0b7a 0x280c36a49db8392 0x2f060ce86ee9523 0x244237cc6f9097d)) (q (w 0x1be42888ee10e86 0x181c6eb83a107ba 0x20c401085d71782 0x149c52446f9809e) (w 0x1d0e4a2892711fe 0x29261658ebb04fd 0x288c2e882e91bc9 0x244435b88370f26)))) (q (q (q (w 0x2d143a18a4907be 0x188431285a9037a 0x143451780b31632 0x29dc1d38a85004e) (w 0x323a1c57b070e 0x2d160368a499786 0x22ac5e0c2a304e1 0x18f42744c179186)) (q (w 0x231c5e088ae89d3 0x6141ef8c1709d2 0x8ac0e489db043e 0x6745118a270072) (w 0x1545a2802b14ca 0x1d0c1d0875f097e 0x202437c857b033a 0x181c1ee83d307b6))) (q (q (w 0x13c41880210bae 0x13ec5dd803889d3 0x1d0c2bd84e91c4e 0x1be41e983db1012) (w 0x842eb8607033a 0x26ca274c04f1062 0x24c449f85ab0c7a 0x13c1c384e9128a)) (q (w 0x13a641880210bae 0x1d0e312803703b1 0x1ddc5cd80071485 0x2a1401380290a1a) (w 0x2c2a404ca77074e 0x278437089b39832 0x276e41b88351446 0x22fa521c1270e4d))))) (w 0x235a585c8d31092 0x2c2c33688c31092 0x276c51189e11366 0x4d9c837106a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(16,343045836711400917791169347757500574154920),(17,224855228514332),(23,1144037462735388731),(24,222656339492894),(32,1270064574820999191),(36,64080853794336300875415704),(39,614091105974093059671572627642),(40,128658296758419),(45,1342130966160039973),(60,4300326452619072284963998948040850),(66,123159329726664),(77,1342132618984276011),(78,83566709350441),(83,8006841792827854389397),(90,27505866598602031528951835),(92,12544330952411214946329),(93,57491017589530227767376192838092308498),(105,25502392365),(108,16711876761),(112,102265185853586),(119,29017651170518961221894172),(122,210015244001311),(123,8855473099851636269140),(127,115463853326510728799469599),(129,126940679326662691903455254),(139,549702808134476043133176184978),(156,1080956278068961333),(158,102266259726501),(165,68311208692247067823997091),(167,209465488687166),(170,572025878461775934),(189,10847144907794861588519),(203,4665513812750333806467795175899299),(206,1062977619862528191),(209,810733705035440277),(212,752757008528485587979675664392),(215,8597038522895112151190),(216,14295916665),(230,1080992568865448047),(233,1058459173606678686),(238,139104395952309),(240,1342104578082299938),(242,1459212463790161989),(249,129207784521901),(255,1121523314097201315),(261,572025878663094334),(263,10920972421984172711944),(267,824258248618221716),(269,824258248953856148),(272,40045082641969566555541831397086142472),(273,8892344074404938490016),(310,107598013890386547947511829),(322,15704399981),(326,1144028117624897718),(327,6752323574330410852500),(328,76775644937549720843518036),(354,57430728741762815776506011),(356,136903694672025),(360,6678523088336269287572),(361,136904768397481),(369,1770123569155112988),(387,13691740341),(388,1062978718233223331),(391,16980213947),(398,16980213941),(406,104576178997238185388007450),(408,628949711139081984649280684090),(426,1013431426891743404),(435,100617059377302),(440,1603350193733214249),(441,129660910084843282132140099),(452,210472778962622732014591377426),(454,119855156830301),(456,12544348966810664149065),(463,8117540287063797637315),(483,69827377897575),(484,13909417057456738754619),(485,1477227412391010374),(486,831994842449487004186045874184),(490,520009945263184042463282894520155323465752),(495,102266796671027),(497,75264155603631956639121576),(509,68312500108465010372034755),(520,1053963822665654466),(523,7343049350197241128486661276581930),(525,9187334333254019203238),(528,13577312605487772573765),(542,1765480878152605755),(544,1657386792527847503),(551,125732343947000001010942022),(552,206724830937194),(560,12101528036446701166600),(562,12986944728738130665545),(563,13577312605488443662409),(564,549711876443420933127109247128),(568,1040435979809628329),(579,1049461872507076805),(580,72543851211628798138712224),(593,119860996235427),(596,1121528812863561912),(597,762599174861357561160967536676),(628,347129889971846417414989654432424754954426),(653,1531273906789957709),(658,1769967986112372780),(665,114859537981652103437107245),(674,139103053766828),(677,123709890928812),(678,139103322218668),(679,572015983461122086),(681,72846488539929276753395888),(682,1135030266232520916),(683,1008927827197329612),(684,112161730027669),(694,3542202753600092225566),(702,139653010940122),(704,129206710608035),(708,136903762026520),(712,1585326998728319008),(714,8892393616750088495280),(716,8892389113150460788897),(718,1062978717696237714),(732,1531274456545533971),(733,11363865416539444756521),(747,8707921676811948826793),(749,1121513418693992617),(777,113945944390558319227920434),(779,136904298897591),(782,2878034374362090684444),(792,104575662488404121520398365),(794,195720251088973),(796,1008926177526521949),(797,3416427),(802,208915598811181),(813,138554573168874),(814,8670987632625430446243),(816,138554371817629),(826,1720444884227645487),(853,235302065684530),(870,136904768684185),(876,102266125508775),(889,17114579119),(891,213859441066002),(892,343045836711400917791280068761486504771770),(893,216058464321554),(894,26374594578),(895,218257487577106),(896,220457182003228),(897,224855362748446),(898,4612194985665668808784),(899,120410684801186),(900,1661881595122647120),(901,22885146716),(902,3547433),(903,227055728476210),(906,3318025),(907,3350793),(908,213310356422684),(909,3449141),(910,217708402933788),(911,4464364296557258154004),(912,222656205258780),(913,233103042428978),(914,213860246470686),(915,65289410679062857581273236),(916,217708537167902),(917,231453774987314),(918,8670987639222433046695),(919,71031734584804994348073122),(920,13208377722364716572713),(921,11363613216609780801565),(924,3252503),(925,11363460092572981239833),(926,210564866072661),(927,812187196989004174504354979865),(928,3514649),(929,71335294259333950820679842),(930,911215751445790204091615789096),(932,3383643),(933,59153221953302242246668974616507392028),(934,98966449619093),(935,855785096552505507),(936,3318049),(937,25692736060538478311809058),(938,161083554103324),(940,3252519),(943,1671349),(944,3481897),(945,12101573072443377524744),(946,3186987),(947,3219755),(951,167680623869980),(953,1841999188716781608),(954,1585320401457225760),(955,990912328639266975),(956,68727597793336),(958,1387139475112665107),(959,3547445),(960,3383607),(962,3449143),(968,3383611),(969,3416379),(971,3416411),(972,27985420396),(974,881445952768691939758376714258),(975,229254751731762),(976,3219787),(978,9187518980837935972488),(979,3252549),(981,3187015),(983,3252551),(985,5152356033651507408396470558113860),(986,3449161),(987,3481929),(988,3514697),(989,3219821),(990,124259512279187),(992,71032730817084561135534275),(997,544982289659494420),(998,3449173),(999,1607835650211070020),(1000,3615976219646274117682),(1002,1121523314298650777),(1003,1121523315104096440),(1004,129206710583459),(1005,129206710624419),(1006,9150593966944107339861),(1007,6789217068525479542932),(1008,2892123),(1010,92367097372725),(1012,3514721),(1013,510089936098419493731738828946),(1015,544994935720837156),(1016,3449189),(1017,25692699261632521009700884),(1020,229253677752355),(1022,572023680512303195),(1023,4685936919366223913033),(1025,11437233557518980341782),(1026,3481963),(1028,345766101784470055298476735748157851844794),(1031,1387141124581662761),(1034,37480832969676653955743772),(1035,3187055),(1036,9298240006267967471818),(1039,7464382347161512546255984665657381),(1041,3088753),(1042,3481969),(1043,1062978720179642575),(1044,1697910941091815477),(1045,1080966177231274111),(1046,4612194957624632320041),(1047,1062978719843754157),(1048,614089594743031565090266038458),(1049,93094003535909572592468022),(1052,3088737),(1053,127558852591811),(1056,129206912049330),(1057,1144037465621381295),(1059,27985420401),(1060,1720444882952609847),(1064,1058466322579816604),(1065,1860056472475123774),(1066,837768498012176421),(1071,131953275027624),(1110,94909827262577444943020058),(1132,1062978719374270661),(1167,128106796474565),(1187,132504977023134),(1189,71032583247640519694049452),(1190,8523301092793580413097),(1191,129758144274627),(1192,544989436484976690),(1193,3121509),(1194,67103537435890781596934330),(1195,215509513912350),(1196,2877989338365145890834),(1197,31132717844420014532444178),(1198,68312389428000567644946627),(1199,1008922878186094661),(1200,1720444884026351671),(1201,139104127639708),(1202,33852911673072115048103966),(1203,3137657),(1204,3136257270044453732370),(1205,2804202360970796040210),(1206,25692477869176789232009237),(1207,1062978719374139562),(1208,1765463285496799278),(1209,2804125800877313556508),(1210,216059135492124),(1211,9371954898027645567102),(1212,129207784259740),(1213,106665178718370),(1214,13020651699),(1215,16980353243),(1216,14698569890),(1217,129208120131762),(1218,93695551328666912121307177),(1219,3481957),(1220,3984978655114875707442),(1221,999920078253678739),(1222,11363865416539444756516),(1223,3481959),(1224,2941239),(1225,272379151208766884959312298022),(1226,8264952076524132671509),(1227,15504007314),(1228,9372081032905695936580),(1229,999920078253678771),(1230,16980222155),(1231,8744747603266966757530),(1232,8338730055519884828711),(1233,1630363545428901930),(1234,3383659),(1235,3121515),(1236,1630371791967707210),(1237,129208120066218),(1238,1630365194897940522),(1239,129206173786275),(1240,3984938123268387938377),(1241,7647097370287818831814962172379204),(1242,195720318345252),(1243,1603335349118509092),(1244,3383655),(1245,1387141124581662756),(1246,136905372786904),(1247,1121496924677259414),(1248,544966344794587156),(1249,179775386009630),(1250,16712007861),(1251,38387453335714659312222246),(1252,8892393616750088511696),(1253,136346019069988),(1254,16711876791),(1255,544996034964029478),(1256,28714792440736857998065692),(1257,16712007863),(1258,195719982514212),(1259,1040455772025512105),(1260,208915598680155),(1262,3088743),(1263,544996034964373574),(1264,3383679),(1265,4686017981958144327735),(1266,4686017992406457630776),(1267,3984802997135208783913),(1268,3416405),(1269,1085494518957400233),(1270,227806659927695040259314450457),(1271,187473309876274),(1272,1932090974889607188),(1273,1040432131384615062),(1274,25703686200),(1275,2072780),(1276,27918278712),(1277,1013431976647631002),(1278,66524144902180),(1279,104465887043734),(1280,1720444883154198590),(1281,3416445),(1282,3121529),(1283,25301065820),(1284,68727597662264),(1285,16980517077),(1286,16712007849),(1287,16711999657),(1288,1121500773102297238),(1289,102816686727318),(1290,1085471976150343840),(1291,1603350194404778020),(1292,122604070314046),(1293,210015244378174),(1294,3449209),(1295,136905372664009),(1296,139104396091548),(1297,3416421),(1298,572023680512278584),(1299,3416373),(1300,16711876789),(1301,25502392433),(1302,136903694672053),(1303,8117553796212875280533),(1304,113262516822174),(1305,1044962122311065769),(1306,1612358493171146790),(1307,196819494158374),(1308,196819964190790),(1309,1612358493171146822),(1310,3121493),(1311,71032583247640519895376044),(1312,140200014946454),(1313,65289410679062857379946644),(1314,1720444883556876367),(1315,11363446581224343371796),(1316,8707921661966058504338),(1317,230905831366748),(1318,569516497928940579173858312344),(1319,67103463608383189422661794),(1320,12987016787982039982112),(1321,71334925383002021839847620),(1322,2877975834164675854366),(1323,2941285),(1324,13135613054937746448420),(1325,3137917),(1326,9298240005718479175748),(1327,544986138151632964),(1328,8302007703607811686536),(1329,69827109306430),(1330,3407993),(1331,3121273),(1332,950326047533465620),(1333,2924665),(1334,8560329705973458780318),(1335,17114579127),(1336,16980476123),(1337,16980517101),(1338,16980517083),(1339,121510263562434),(1340,136903761068104),(1341,855784546461098150),(1342,127558852403363),(1343,70126220762173494508462216),(1344,8560329682332281020552),(1345,999920078253891738),(1346,14228742341),(1347,11363577184513824202777),(1348,32342123319906909152313362),(1349,945824577541351404649922805790),(1350,136905372377257),(1351,68727597793372),(1352,27985420380),(1353,121510733455547),(1354,4612172463818167459913),(1355,4464526443738177142804),(1356,208915598762076),(1357,1603340847549161545),(1358,12544200348022960726041),(1359,207266331328604),(1360,206716306628633),(1361,2089143),(1362,11363446580124630360089),(1363,195720653922372),(1364,25502392427),(1365,3136320333084090449948),(1366,13208332681418425950249),(1367,1711436585126076501),(1368,990912328639266911),(1369,1603350193397932105),(1370,1612358492768493606),(1371,13577312605488510935113),(1372,23958888555),(1373,563012082405703716),(1374,1612358492768493638),(1375,2089185),(1376,3984938119419493163028),(1377,70730351788226115544768659),(1378,195720318378020),(1379,1040455772025577635),(1380,66527702040612),(1381,544989436686442532),(1382,2089055),(1383,8080624266071344644251),(1384,1720444884228071518),(1385,1531274456948449353),(1386,164382088986652),(1387,1612349146650828835),(1388,7859231816388424515733),(1389,4464526443738177118233),(1390,29621818855844508084879401),(1391,3449191),(1392,210563859537958),(1393,4685896365526550503446),(1394,14130485214428430483494),(1395,12987016787982040137801),(1396,13208364209366475661353),(1397,93090424309049696622772249),(1398,4464621025928227291209),(1399,195728975347780),(1400,1603340847884443689),(1401,129208187412678),(1402,8458299659202765819438275137781801),(1403,1612350796187099206),(1404,3121505),(1405,572023680713678942),(1406,563016481123303480),(1407,4686036005155968368732),(1408,4686036005156035477596),(1409,25703719004),(1410,68009936495060139323367560),(1411,68727597834332),(1412,1121500773102256288),(1413,115460902113240587350884446),(1414,1711436585461702748),(1415,572023680311025758),(1416,2877899259225504448536),(1417,1603343596931948585),(1418,1044962122310951075),(1419,210019539738734),(1420,837767947586076827),(1421,71032767638504118662086810),(1422,1657393389933281360),(1423,124258908332215),(1424,4612194975768520573001),(1425,13245041498890372005926),(1426,17114579131),(1427,139104396091541),(1428,4058770141606411051078),(1429,128656686538949),(1430,76170812957749643903467588),(1431,1139547609620979898),(1432,15705358435),(1433,3984960621472765067305),(1434,1085497267401105584),(1435,71335294313378246397517979),(1436,16712081577),(1437,2089135),(1438,17114292399),(1439,1067476271016558792),(1440,100617260621977),(1441,855784546662473897),(1443,208915598680093),(1444,230905831235613),(1445,1139532766281162962),(1446,128657827389637),(1447,131957302050973),(1448,1414200105942573082),(1449,8523251547150365376681),(1450,167680758104094),(1451,486442641329258546),(1452,196819964190758),(1453,1085495068646252720),(1454,1121515067961442473),(1455,68010268694084402667577494),(1456,1720444883825385566),(1457,25703719020),(1458,1711436585126076507),(1459,60755311598650549368701076),(1460,1121523864054464665),(1461,136902687924377),(1462,1711436585126076493),(1463,563012083211141200),(1464,1004407182857732255),(1465,132506722082992),(1466,563003286044246096),(1467,1878060424416108612),(1468,1144037464950333535),(1469,129208120033446),(1470,1720444883153936415),(1471,1720444883153903647),(1472,8523224525002509721750),(1473,140202833830078),(1474,11363446580124630523949),(1475,132507057873052),(1476,1085495068512084144),(1477,74961702850860255914098888),(1478,8707921672963121455323),(1479,65289410679062857581273238),(1480,8523251548799699968169),(1481,195720318378052),(1482,122608030015637),(1483,1603407919570575428),(1484,13135225823437870047300),(1485,1004404981955256466),(1486,109411956125732189210689610),(1487,115461271264294843655635003),(1488,1085494518957547718),(1489,127006881996963),(1490,8670987650768714547362),(1491,1085496717980811420),(1492,8892389113697800577180),(1493,1630365194897940554),(1494,116556621946973),(1495,13135135722857952739382),(1496,819747501359702073),(1497,25301065835),(1498,34155733437280435375947804),(1499,8560293671679284551816),(1500,9150593986731625611357),(1502,11437260581316170539046),(1503,139653010899039),(1505,1062978718501462174),(1506,76473745650161622781173945),(1507,1884259),(1508,2089119),(1509,16980353237),(1510,98967321780281),(1511,1878060421999927332),(1512,126458065084500),(1513,179774580604946),(1514,15385620501941931622450),(1515,1531274456545771597),(1516,1531277205324841037),(1517,13020618931),(1518,136904701452472),(1519,1878054926186668085),(1520,210563054059570),(1521,38387010757986372278476850),(1522,69520245219352135603650710),(1523,16980484331),(1524,16980467932),(1525,16980467925),(1526,136904701649097),(1527,136904701550793),(1528,16711852185),(1529,215506963595273),(1530,136903493345433),(1531,136905372786872),(1532,4169446090902021226537),(1533,1008921229187940551),(1534,206716306628649),(1535,38386272807148185243189276),(1536,1139527817135734856),(1537,228706942304350),(1538,102762273745468080341295129),(1539,13208440772759499759657),(1540,11363460092572981370921),(1541,12986944728738533318729),(1542,4686017989107923009592),(1543,31132717844412317951049746),(1544,1878054926790713394),(1545,1878059874593038386),(1546,132506990543021),(1549,218259165700130),(1550,6198790602642570936341),(1551,871582328814331690534245572632),(1552,213860716535842),(1553,13171227499348166475796),(1554,14093884491596093153335),(1555,881506398395621404264207106084),(1556,990909030104334357),(1557,8855473106448706035808),(1558,14093884491596361588791),(1559,216059739791394),(1560,16980467931),(1561,1603340845535633449),(1562,1040444774828761246),(1563,1657386792662081613),(1564,12101424440460393652249),(1565,126039814934830801083924548),(1566,11363577187812761837597),(1567,1878046129221296178),(1568,129758144077987),(1569,136904701452441),(1570,13624737989),(1571,14094897809208430526543),(1572,1612380484343259239),(1573,11274723365),(1574,1917027),(1575,1603340846676647972),(1576,129758144553130),(1577,128651384201327),(1578,131957099847791),(1579,4464526443736432287763),(1580,136904701452471),(1581,164712784203381060304669810682378391371804),(1582,10920972421984172711972),(1583,999920078253867035),(1584,1612349146650714147),(1585,12544168821175697711129),(1586,93700237360177264957308984),(1587,8855491120847215517792),(1588,1477227411921223688),(1589,9372026982009962094644),(1590,8855473082259450224692),(1591,128654940856372),(1592,752757008528485589079187308552),(1593,1711436585461620813),(1594,11363577187812560371741),(1595,4169446102448839639090),(1596,29017208394613598349262876),(1597,1878059875398467634),(1598,6247170344760138860050336115294226),(1599,1720444884228071486),(1600,16980386013),(1601,16980467937),(1602,1720503709039730782),(1603,1860115297488216158),(1604,1603343596932210761),(1605,1720444884227596335),(1606,1720444884227678255),(1607,1697919189308506192),(1608,3023205),(1609,1607854893543809118),(1610,572019282264440900),(1611,14094366441079263076446),(1612,1603410117788082217),(1613,1013430327178862740),(1614,14056842373115293614154),(1615,102816619372694),(1616,1342104577746755623),(1617,68010268698602297355395227),(1618,4464621033075992297528),(1619,855786745484386458),(1620,1873557925038669862),(1621,170980635459634),(1622,231454446207044),(1623,1716000116324532292),(1624,70126184012814281074090120),(1625,12544222869319833788441),(1626,1139547609620979909),(1627,9187564039927511023817),(1628,195720250826797),(1629,990912328840634522),(1630,209463542431794),(1631,208915598680149),(1632,3136257265096450080786),(1633,9187528014427953094850),(1634,1139543212648317130),(1635,13135613063733839470612),(1636,26106159122),(1637,8892375579807966331016),(1638,17114603727),(1639,4464598508477295796265),(1641,12986944727638283100185),(1642,15385147558010427162674),(1643,1062978719843836079),(1644,115463853326510728799469615),(1645,8389599340),(1646,544994935116832809),(1647,1720444884227989583),(1648,544982287713189913),(1649,66527030820914),(1650,17114603679),(1651,563016481458888789),(1652,544994384287301682),(1653,12175256455500821782597),(1654,860287046576799892),(1655,1711436585125978189),(1656,4381527892462799515929387417632904),(1657,990912328840544404),(1658,1711436585125912645),(1659,14021128846211247677481),(1660,25503178877),(1661,616564568016525613482655465634),(1662,70126220951324128967983266),(1663,3136320334183736295454),(1664,28714607950778122765615122),(1665,1787975785941057554),(1666,1121523315305283753),(1667,130300517490744),(1668,13208364209366475989071),(1669,8670825501388973662362),(1670,1531292598890307604),(1671,208915598630997),(1672,1878054926186618899),(1673,69520023853916902279889046),(1674,1062978719844098255),(1675,136904298897592),(1676,1085497268139466959),(1677,195717969240100),(1678,1720444883825385534),(1679,8707921659766498508972),(1680,4612231004015783723076),(1681,11363446580123690835993),(1682,1720444882751307807),(1683,208915598630941),(1684,10403119255),(1685,1062978720179380399),(1686,136905372663977),(1687,25692699261632521009700889),(1688,855784545857093782),(1689,1387139475112747028),(1690,127006143865001),(1691,72846304040963891955007624),(1692,2804202359321729925138),(1693,886454532439454422123831173156),(1694,1008905283852820539),(1695,66527634800690),(1696,130305551278274),(1697,98966248267922),(1698,544997684500004920),(1699,8892344074404938457248),(1700,623993417325653971002988019884),(1701,8560329705973458952358),(1702,1044962122311000233),(1703,8892344075504718618825),(1704,4464553468634677575730),(1705,139104395952315),(1706,139104395993275),(1707,15906611372),(1708,4706073690776835459157389982630040),(1709,1878060973500547109),(1711,1008898684031033397),(1712,136904768413865),(1713,136905372393641),(1714,132506990739625),(1715,23576045938032805247467550),(1716,8117540287063797440665),(1717,124258908332213),(1718,65288783480752204265234568),(1719,130307363242181),(1720,124808261599429),(1721,4612172463818503004233),(1722,34156213174252132622835785),(1723,990912328102273171),(1724,124808798503109),(1725,1711436585126027349),(1726,563012082405703748),(1727,208915598639181),(1728,195721459228708),(1729,66527030706212),(1730,126459072594119),(1731,12986944728738600050713),(1732,66528037658660),(1733,1058467972988494019),(1734,1040435979809603753),(1735,124259512377522),(1736,208915598581789),(1737,837759151493054619),(1738,94569275646117),(1739,1121500773102297254),(1740,559603305986690145413538037923),(1741,878300893853974677),(1742,111613651992722),(1743,207265190436932),(1744,1720571878760570927),(1745,195720317820963),(1746,113263322398919),(1747,4612194979067860787273),(1748,11437233557519181594646),(1749,2089147),(1750,7859218298442515480729),(1751,7010591510958326489251),(1752,94569476980901),(1753,1148518522441580710),(1754,819753550150434983),(1755,7859128224800700661913),(1756,1720444883556900943),(1757,11363577185613537230873),(1758,12987079853770187432016),(1759,11437553315291949621286),(1760,495231026451139551355619393590),(1761,14020507397294648033377),(1762,72845197051658138817970329),(1763,70125113957525223174865049),(1764,1080988168939872365),(1765,70125667485961969869537416),(1766,574473699432992604957456220296),(1767,1013431976446263449),(1768,17114259631),(1769,569509848947590641309227212954),(1770,7010591510958326538409),(1771,76170591776986187913904325),(1772,131956429430987),(1773,9298167940976408666268),(1774,623994323614149800849548394705),(1775,563012082741248068),(1776,195720318345284),(1777,102265051635863),(1778,1080966173539803194),(1779,9298167940976408625325),(1780,837761893560393765),(1781,594280738954618916048625680437),(1782,4612172461069388365874),(1784,1058466322580046023),(1785,1121500773102272678),(1786,68623971425746554798507030023783464990),(1787,17114554559),(1788,1630414673927848043),(1789,38387453497865138430525490),(1790,1044962122311065775),(1791,70126220762172394527023240),(1792,855784546461147305),(1793,8855247873140889280564),(1794,4612194979617281056841),(1795,63475652987732343903125651),(1796,17114448063),(1797,8892393607402762928297),(1799,1603340847884705865),(1800,107212988154007),(1801,1121523315976249510),(1802,860289794953273506),(1803,8707921659766834151596),(1804,8080633286467893411994),(1805,121508518387863),(1806,1711436585058967637),(1807,1067470223769706644),(1808,140202699612334),(1809,12080947362),(1810,7859263336088862007444),(1811,121510733455532),(1812,1139543212648120490),(1813,1044962121036144806),(1814,1085494517682479270),(1815,1387139475112869933),(1816,986400481130938523),(1817,9150593986731289845845),(1818,1671355),(1819,1531956),(1820,1532030),(1821,25503285373),(1822,25503334525),(1823,1532028),(1824,13020602547),(1825,16980287594),(1826,8301994215350193037460),(1827,8597223183125627551913),(1828,114912388505794),(1829,8560329705973458854046),(1830,1062978719844098243),(1831,138554573111423),(1833,13825990839),(1834,1085497266528575663),(1835,1040432131183288470),(1836,179775251775516),(1837,6789190041979778793608),(1838,70125519893996081396629640),(1839,860287595661549730),(1840,1860040527677186067),(1841,574472490285780533497394913416),(1842,14630428755),(1843,1531343726248108100),(1844,8634067138824910708890),(1845,8892371076208338976904),(1846,828762948562706592),(1847,828762948495548576),(1848,13208350698567593484329),(1849,13245257700263278166058),(1850,855786744947359891),(1851,138552223940788),(1852,508965587268436018),(1853,8892389113699948134556),(1854,1058470172078743754),(1855,8892344075504651509961),(1856,842271547012087957),(1858,3080440),(1859,9298276037814301507652),(1860,195729177788484),(1861,229264282435652),(1862,136355549888580),(1863,76776087785534663959494724),(1864,66527634685988),(1865,2924792),(1866,8302021235850794844358),(1867,9298212923640260730916),(1868,76171477301774759427276868),(1869,63475763668198435427893396),(1870,229264282435709),(1872,127007687327907),(1873,1612349146919657510),(1874,14131340999524713513028),(1875,206724830904422),(1880,107603032057855374236033092),(1881,127248076626593098325008452),(1882,230905965428798),(1883,1414164371814653978),(1884,70428046519326764470673556),(1886,990912328102305951),(1887,76776087713450685401202812),(1888,837756402512601234),(1889,986394983572717723),(1890,628949711139082007739427618984),(1891,67405731997299143102152851),(1892,8117553791814291906722),(1893,126452360945775),(1894,71032767670031512862113940),(1895,67103500542408131735937186),(1896,828762948898160788),(1897,138554573144173),(1898,128107333427397),(1899,76775977028499688161656990),(1900,1058461374173585554),(1901,136355549888709),(1902,75264524664631812515446960),(1904,9372081032906099441784),(1905,208923317321853),(1906,102265185853589),(1908,3984938117769286082615),(1909,71032583247640517277892755),(1910,1085497266528682140),(1911,8707921672961711890605),(1912,628949711139100022139682095230),(1913,824258248886730900),(1914,9187564044324349452482),(1915,990912328102068378),(1916,9298212981914779746415),(1918,128106930692293),(1919,1013431426891686082),(1920,576947161807529617883995259038),(1921,67103500542399335240056991),(1922,76171477301774757950881860),(1923,132506990543023),(1924,128656149364835),(1925,8670969634721742938274),(1926,1139532216458059970),(1927,1040455772025577641),(1928,1135006070465699877),(1929,14832672949),(1930,1144037463138140328),(1931,1148547662989713605),(1932,8191340772507579359426),(1934,628949711434247927318497935528),(1936,9297996782744386895935),(1937,9372081025201866506308),(1939,1603410125640409156),(1940,76171477274750963109576772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18942e281f103b1 0x160c01b840b0c42 0x276e41886f909d2 0xa6c5a2c9b30d6d) (w 0x310431186d9028e 0x3b842ae83870b8a 0x1b47668622828f 0x2eee019802b03b2)) (q (w 0x26ca5e0c1f10c45 0x2f0435786b7035e 0x43c0a3800d1776 0x20241d089db0226) (w 0x1be42ae84e91dc2 0xe1c01085d70c0e 0x86418804f033a 0x2a142cf81051e01))) (q (q (w 0x141c28483dd07b6 0x43e77f85711e32 0x51e15182af10c9 0x3bfc2838f011509) (w 0x8642f844e98042 0xe42de86230baf 0x84274856f1dfa 0x72456c46f99062)) (q (w 0x18842028bc30c46 0x18845428039097e 0xb145a241c99dfe 0x15741c38a850a1a) (w 0x87c0c28b44858b 0x1b430f802b0456 0xb141d084bf145e 0x72435785c5001a)))) (q (q (q (w 0x1824770803907ba 0x15742b786f90c0e 0x3bfc0ce838709d2 0x13c4188021021e) (w 0xf741ed8ca2809f 0x13c2b98f190a12 0x9fa010c0211dfe 0x149c490404f8596)) (q (w 0x20c446c802080db 0x43e78686da8043 0x820e4c0450019 0x2e8c0064021821e) (w 0x37452f422b8072 0x1d540ae42c58f96 0x187e5d6890689d3 0x8240e346f98daa))) (q (q (w 0x1a223aac2e905ce 0x141a0f4c68f03d2 0xc7a404c40b0ade 0x4142d1483183ee) (w 0x26ce424889a91b3 0x142a4edcad111ad 0x142a46cc57311b2 0x233256cc1130216)) (q (w 0x2d1646d88d10a4e 0x22a25d6c04b0019 0x23525ddc8d50272 0x1a2a4edcb9f13b6) (w 0x19dc4844b9f8c5e 0x1b8460bc90b1783 0xa6a60cc83513c2 0xd82050c2930142))))) (q (q (q (q (w 0x22c01c429b8d2e 0x14343bb8b189947 0x1b44994b198d62 0x2504293892480db) (w 0x357630f891099a3 0xe941ee8a291ced 0x1f7a6f7c021074e 0xaf476886b3027e)) (q (w 0x18f44f3413f84a6 0x37ae6f5889c93cf 0x3b92706c4d71451 0x28bc7348b2b006a) (w 0x2b944b04e518932 0x5c433682a5064a 0x229c43f88631136 0x2b92741c1391156))) (q (q (w 0x5c43368961053e 0x225c45788c71e42 0xf7c46d89331282 0x2b947418dea95cb) (w 0x3b647284ae587be 0x326c03784991dfe 0x37ae0108def0992 0x226445889e71191)) (q (w 0x2b9446e89491286 0x37ac30b85a70256 0x3c5c1c383db0c0a 0x846f784c91dfe) (w 0x2b966228a2e93cf 0x326c77f849913ce 0x279e0108def0992 0x12644f385ff15c9)))) (q (q (q (w 0x37bc2648c9b1dfe 0x64414949e78042 0x279c2fc8ae49bd7 0x126477f84c91936) (w 0x1d7a4f3c0211bde 0x18147628def0742 0x2b964f38f170042 0x3a0e24c8a2f097d)) (q (w 0x160c003874300a1 0x141c28687771736 0x1eca3a1c49900a3 0x10cc3a14b9b9c9e) (w 0x31141d180270052 0x279c6f78f1715ca 0x210e01b88428e87 0x9c014843300a1))) (q (q (w 0x1d0c2ff8ef5188a 0x846f784991e2e 0x3a843ef474393ce 0x126474184b90d82) (w 0x9c2198b190bf6 0x39dc2fc8c450746 0x37bc3a185f90746 0x32010c10f0042)) (q (w 0x52c01c410f8612 0x12e66d0861c8297 0x82360cab9172d 0x34ac01c474385fe) (w 0x2ae66268e8693cf 0x23ea572c00d0612 0x57c0274def8a4e 0x1324514404f801a)))))) (q (q (q (q (q (w 0x3a7e0eb82fc9d0f 0x2fe2668ccd111f9 0xe1c5724ea98482 0x2b9654284a10042) (w 0xc1424c83a50bea 0x12645724eab8042 0x3ab6788889695cb 0x272c75686c11215)) (q (w 0xe9430183871662 0x3aac57284990e86 0x2a142508021021e 0x272e01083050932) (w 0x228a572c5f90749 0x1fc43958baf0482 0x244436989cd1096 0xf7424683871da6))) (q (q (w 0x2cc43a183a50bfe 0xc1424c89cb15ca 0x1284542810f0042 0x52a087c0210932) (w 0x2ae20a5c5c1186a 0x9840a549cb860a 0x841c389ca8297 0x2ae622d85f09397)) (q (w 0x2ebe2e082610d65 0x17d46228d77001a 0x272e08780211396 0x3461ac2630d65) (w 0x842de810f1d57 0x32417e4ead9396 0x75c75dc0391d5f 0x209c6958ead04c2)))) (q (q (q (w 0x272e010819d1396 0x141c28484271c61 0x3ab65a68ec89c63 0x2522762c1cd0dc1) (w 0x242a766c93d0d82 0x288c7934ed98c66 0x244448786b7106e 0x824e5c9cb070e)) (q (w 0x252a4e5c9cb060a 0x272c08780210602 0x3a7e1308e9e9dbf 0x3b9e28682f50c4d) (w 0x73c77dc3030055 0x3b9c282897b05fa 0x2c6a773cee7084e 0x3b2458dc6af0a0a))) (q (q (w 0x141474f4ee79dce 0x3b7c7738efd8612 0x272c0878021033a 0x43c58d8eaa9397) (w 0x3b240ce80211dfa 0x3b260ce80211dfa 0x1424064840b1491 0x84764898b0a0e)) (q (w 0x5243594a49821e 0x1dc76b84be8293 0x2c7c0cb407797e2 0x3acc4258e3a832f) (w 0x65c0a28293165a 0x1dc01b8edd06b2 0x3bd41d2802902ce 0xe1c2ff86010be6))))) (q (q (q (q (w 0xbcc06187771aee 0x3ab45a6850d05ea 0x843a1810f1396 0x1b8203bca49033a) (w 0x2cc476681cd1d4a 0x3a842ae838700ee 0x2d3428682f31d5a 0x1de010810f1492)) (q (w 0x1dc2bc8b3d0071 0x43c5248b4d0eee 0x1de01083050042 0x2845968caf1dc5) (w 0x12fc0cb8d43028a 0x2a1476983dd0c0a 0x7e477a80371e32 0x2cac17a8ea1061a))) (q (q (w 0x3b3c718899b084e 0x1dc4c585070a12 0x1d0c0ce83871492 0x1de4e5810f0042) (w 0x2252050c4550d3d 0x324c5c9410f82b2 0x3c1a0cbc939127e 0x18b40cb430d890e)) (q (w 0x221a0cbc939127e 0x35d2213c8a102b2 0x18b43a1c5ad0cce 0x26642ae8f289337) (w 0xa9c45b49cb870e 0x2cae2d6893a9493 0x2242360c6c111a9 0x22a259ecb931866)))) (q (q (q (w 0x1fc459ecb3d1726 0x324e67d8b9a9867 0x248a619cc331095 0x1d0c4944caf9bde) (w 0x1d0e49d88ef1202 0x35de45e8527116d 0xe1c1ce8b1f1925 0x324e1bd83750016)) (q (w 0x15bc6f7c5730071 0x25de41589769c63 0x212c3f88b931215 0xe1c4888ed30da6) (w 0x32b65988cac9727 0x1d0e76987431281 0x1ddc35982f301c1 0x13242d040e18a1a))) (q (q (w 0x25dc5088cfa85e7 0xddc1bd80e09d4b 0x1de03b8009093e 0x38613081cb05f9) (w 0x25ee070897b194d 0x10cc1d384fd1c4e 0x3ab603b819d0042 0x10cc71a4eb3929e)) (q (w 0xc347104ec980ee 0x2a3c0cb430d8af2 0x65e76989991d1e 0x15740cb89d71c41) (w 0x3c720cbc6070c1e 0xc344e589998bee 0x14fc76485350866 0x14fc0cb8eb300ee))))))) (q (q (q (q (q (q (w 0x1dc2888387073a 0x3acc756837b06ea 0x272e58186e0832f 0x164c718822d0d3d) (w 0x1dc219853b0056 0x242c64a890c845b 0xe1c2b8822d1e46 0x3acc2ae80770a22)) (q (w 0x2e5c60c8450845b 0x24441d48e930bea 0x157418683871226 0x10cc0cb822d1d66) (w 0x2c34485419780ee 0x243435b88371406 0x14440cb890f1222 0x65e53a8eb300ee))) (q (q (w 0x65e0cb8eb31db5 0x3bd40f8c1f112dd 0x10cc2ff83a91c4e 0x3afa116c077032e) (w 0x38d4514802f0d82 0x18042f98387045a 0xea429a853f096e 0x1dc0cb84330bfe)) (q (w 0x82116c19d0dda 0x30ec42b430d92f6 0x17e47918b311d8a 0x14d41bd83a90c42) (w 0x10cc28883871dfe 0x65c03b84fb0aba 0x73c0104451845a 0x1dc27d894f0c4a)))) (q (q (q (w 0x13f40ce830c896f 0x73457f430d80ee 0x12dc48887b31216 0x8b42ae8511070e) (w 0x1dc713830d073a 0x12dc71344fb88a2 0x4fc4bb44b780ee 0x17ec25b8cfb1926)) (q (w 0xc34005837b09f6 0x65c27c84bb1c4e 0x1dc219891f045a 0x2e4a0cbc4511086) (w 0x10cc0cb8d79171a 0x3c5c538822d00ee 0x8b6075855a832f 0xea2186c5ff0751))) (q (q (w 0x13fc4bd44518bf2 0x10cc71a8020896f 0x3b6436844bb80ee 0x1adc41b8a0309f3) (w 0x7c4488890f09f7 0x14fc71385110976 0x98c6ce44bb80ee 0x38628780e1194e)) (q (w 0x329a25bc4b71ddd 0x12dc35785c51d86 0x121c60a44b79c4e 0x143c71a80cd006a) (w 0x14d471385410932 0x3bd400485ff188a 0x12ec0cb80770866 0x12dc0e7896e890f))))) (q (q (q (q (w 0x7dc10f44b79c4e 0x72c01c83310316 0x13fc064800d08ba 0xf6c1ce86050196) (w 0xc1c25b8b9b01c2 0x12640ce838705be 0x14d4243853f1c4e 0x65c03b8433123e)) (q (w 0x188452e40e18976 0x384010837706f6 0x121c29f8511070e 0x65c0ce86ef00ee) (w 0x62e23e8e9481c3 0x72e47b846b11bd 0x242c45c81711d45 0x16920fbc8891212))) (q (q (w 0x3b5476480cd020a 0x143c00483a907ba 0x65c6eb853b150a 0x10cc07083a7093e) (w 0x24ea070ca7100ee 0x3a644868e79160e 0xcc678286a70d4a 0xea41d3c5f51d19)) (q (w 0x266419843db870e 0x14441c383db0a6a 0x38c01581f10866 0x8424f83770a1e) (w 0x65c03b84331d92 0x3bbc1d3402181c2 0xe1c5428d790752 0x14fc2a280e10866)))) (q (q (q (w 0x3c520f8c0770042 0x17f429c81f1063a 0x8429f84330752 0x143a010c0e100ee) (w 0x7c624f80390192 0x65c0ce86ef0041 0x17cc2fd8ea48043 0x2c48f8535033a)) (q (w 0x2406680331ae2 0x143c7648de30746 0x150424c8c45032e 0x17e403b843308a2) (w 0x67437780e10042 0xa46f34021832e 0x65e203803880ef 0x676392876d044d))) (q (q (w 0x138218ecca71c4d 0xcc625e84c300e6 0x12f21d3c6771215 0x14dc1aa43db8a6a) (w 0x168c1f085a086ab 0x156a1f0c35507bb 0x389c1aa80eb0852 0x32c4c58ca70a1e)) (q (w 0x14441f78506890f 0x30c200802a896f 0x12ee24f85090a0e 0x143a27fce270985) (w 0x1baa17cc2f9080e 0x3b1c4c545418af2 0x237c29388e48b27 0x389c54146c191de)))))) (q (q (q (q (q (w 0x247e0e686e28f67 0x218a4a7c7a10879 0xb924b7c2ad0562 0x6f431149778486) (w 0x14224bdc79505ca 0x1d427f49998182 0x18ac4bd44ff8932 0x20dc5018a1d0da6)) (q (w 0x275e044800c92f7 0x230a52ec80510b5 0x22e2547c8d712c2 0x1bc6794b8d92c2) (w 0x2e6e15888749727 0x141a60cce530529 0x280c54c85111bf2 0x5646c04c3b8c76))) (q (q (w 0x30bc120879e9927 0x1943cd8d33065e 0x27440188957187a 0x18d468e8101041a) (w 0x288c51389e11972 0x2ad435c8837106a 0x268a4e8cabd0892 0x9441708c0f06da)) (q (w 0x94c15b829286db 0x11241b783b0981f 0x32541b6879e992b 0x1ca43cd87af065e) (w 0x18ec0b8816f0062 0x347433b81010892 0x35c65018aa886db 0x278455a836d1579)))) (q (q (q (w 0x1adc41e8835131e 0x2c3c5328b31078a 0x2c3e5d986b686db 0x215a6bcca75112e) (w 0x35e26cec6e11ae2 0xdb6484860d06da 0x35e61cb86470ba1 0xc0b683b10bc1)) (q (w 0xdb61b6890a8bc3 0x3820f7c1ef1b61 0xf6a070c38715de 0x163a1edc499098e) (w 0x1f1c4ab846f01ea 0x35fa577c02312ea 0x11242b64db18a56 0x368436f81010bba))) (q (q (w 0x20d44f0883d131e 0x344437f4de78b56 0xe3c3d685e11842 0x17544ba87190e3a) (w 0x263c50181591b22 0x288c6bc8371107a 0x37822f0c5ab106e 0x280c511864719ea)) (q (w 0x344629b843899eb 0xf82710c64f080a 0x30521f0c02b0252 0xf8624283e10ca2) (w 0x3a362428e210aba 0x5be0b7868316b1 0x20dc51180e11d19 0x1adc30685ab06da))))) (q (q (q (q (w 0x1f062e187c09d1b 0x20dc5018cbf120d 0x1adc74688f31222 0x20dc5018cbe9d1b) (w 0x193c0108e209d1f 0xf8624283e11d27 0x1b8c101820d0341 0x3a34484420398ba)) (q (w 0x1d7c4514c5d94ea 0x278452289110bc2 0x3bb2746c6b9106a 0x38d44664e95970e) (w 0xdc474a80d117fe 0x1b94746890119ea 0x20d451189e1148a 0x31741e286b9106e))) (q (q (w 0xdb430684851d26 0x4a44a383609d1b 0x121437283211d2a 0xf842b9856f12ce) (w 0x12147498e8d053a 0x3a3662e836d0c1a 0x234474ccd9117fd 0x32fc45283071d4b)) (q (w 0x280c67a83710bc2 0x278437288371446 0xf1448885e1906a 0x162c07a89649d5b) (w 0x144450389290b1a 0x193c20284810872 0x1fa40708ead0826 0x1a043418a2313c2)))) (q (q (q (w 0x289441b8835107e 0x18341e286870d72 0x3a342d58c5d06da 0x29141e285e092cb) (w 0x1834488883513c2 0x27fa2f0cc5d1d1a 0x22bc43d800d0112 0x170c28886d5118e)) (q (w 0x120473d84390b8a 0x9c014864f080a 0x38437283210bc2 0x20d45118a0313c2) (w 0x31741b6860d106e 0xac415682a70b56 0x2ffa2f0c6b712ca 0x2ffc3724965968e))) (q (q (w 0x29145774e7b948a 0x1fa45a4837102de 0x288c67a898f13c2 0x20f441a883f143a) (w 0x23dc35b8ead906e 0xf1434385e11202 0x22247468c5d0c1a 0xe5c20e85d08bc3)) (q (w 0x3d439287c308de 0x1772237c58d0b16 0x29d42f047c3887e 0x12144e483e08bc3) (w 0x272631586d287c3 0x1adc41b83e11406 0x19241088aee87c3 0x1b843728c470c8e)))))))) (q (q (q (q (q (q (q (w 0x27843f48b49155e 0x20d441f8a1d1406 0x1adc490806d106e 0x23e41e2868707c2) (w 0x31742f08a751266 0x3b021f0c36d0c1a 0x362c5c98cf3166e 0x2a4448845e19506)) (q (w 0x178459bc5111523 0x1d2a5c9c8370aba 0x22744688371168e 0x1b8c5c9802f1d7e) (w 0x1d2e41b8a231406 0x1e6c19789650ad9 0x33d422481010062 0x1774574891106e2))) (q (q (w 0x5bc71a874b0dbe 0x20f45118a03131e 0x157473f84e3106e 0x16ac306836d07c2) (w 0x22244b386b70042 0x16ac0708cf28063 0x389c3d9855914d6 0xf842ae80310ca2)) (q (w 0x14f421c403186da 0x193c20284810742 0xcbc0188908865f 0xc6306836d07c2) (w 0x1d2e01083db0c19 0x38d23cdce3511a1 0x3ab475f4b93865e 0xcbc1e2879b1726)))) (q (q (q (w 0x1d7c35b802f0d0e 0xf8419780310e96 0xaa3cdc60d06da 0x291457781df09fe) (w 0x263c4f087e91b42 0x20fc50e8b4919ea 0x1adc41b883d106a 0x38d44414aef878a)) (q (w 0x225c4468aef005e 0xc4010874b0f36 0x18341b683e1065e 0x2e4c46940318d0e) (w 0x1d2c018875f005e 0x18341b683e1065e 0x131c09485a68063 0x13fc03a8eb88e97))) (q (q (w 0x220a27fce270932 0x16ac71a889d19ba 0x183427f802f0c56 0x1e6c71a88d28f37) (w 0x389c3a584ff005e 0xc43288693170e 0x18341b683e1065e 0x28fa018c3e11416)) (q (w 0x254c557432f9c4e 0xcd419b803886db 0xdc4324836c87c3 0xc6018890e86db) (w 0x197227fc263090d 0x388232ec5c504c2 0x10741e8474b8906 0x1d2c71a479b8022))))) (q (q (q (q (w 0xa471a49538042 0x345466b81f0947f 0x293a577c5c3081a 0x101418486270d5a) (w 0x157457780eb0ab6 0x121c70380388c4f 0x143c205800d04c6 0x293a074c0e90186)) (q (w 0x1c1c074855b080a 0x2bbc31381d703aa 0x1ab431140e98aba 0x121c0eb8706890f) (w 0x28fc57780e91296 0xcba074c55d12a6 0x3a6074855d0602 0x168a184c4050611))) (q (q (w 0x383c480448781ca 0x2724313c93311de 0x1adc41b8a231406 0x3a43158651065e) (w 0x3a62ae80310c06 0x1a0c17580fb0ad9 0x4cc5ac86df089a 0x1e4c4c787530262)) (q (w 0x297c41b883d0d52 0x16ac1ca8acb0d6e 0x24cc477890111b6 0x161413386d505d7) (w 0x66c30180e903be 0x113653384e30062 0x12d432580630f35 0x2ddc3db88110e22)))) (q (q (q (w 0x124437f8c2113d2 0x54c41b883d0926 0xe5456586b714be 0x23bc48088af0b56) (w 0x299c67c47079266 0x144422687070f37 0xc4301819b0d0e 0x1d7a226c1df0c22)) (q (w 0x362c2ce48118052 0x379c45f459d8aba 0xf7c4678b5105ce 0x378c063803906ce) (w 0x128428488090166 0x138c41b87930b3a 0x20442c280250aba 0x113407480310d6e))) (q (q (w 0x1676610880c889b 0x233c3ee8b51116d 0x378c0638eeb06ce 0x3425085090166) (w 0x362c01283111882 0x1adc41b879300ee 0x157422689110062 0x350c67940c781d2)) (q (w 0x434082836105ae 0x8dc0128021019a 0x11c67940cd9506 0x1e6c5418811019a) (w 0x3a406380210062 0xb42063c9110aba 0x4842d084df00e2 0x95c0af86031786)))))) (q (q (q (q (q (w 0xac00685c51a2a 0xd546c580210e96 0x12844cc40cd8aba 0xd5401580cd05a3) (w 0x336010855d0e96 0x1c82226c5c31c99 0x1d4c3ab879b858a 0x2a6c4db864902ba)) (q (w 0x16ac67a8395025e 0x248447288f7001a 0x34545e1412f9446 0x3574503415d8b8a) (w 0x141c06088508eaf 0x1d5a3eec4a10a12 0x3360638031019a 0x379c0768a1b0e49))) (q (q (w 0x33d46d0815d0e32 0x138c469800d01a6 0x20f44c788371406 0x22fa3abc83513c2) (w 0x25ec2d583251682 0x137c45182430e1e 0x1684284848d0d62 0x17140ae8121017e)) (q (w 0x20d42ae8757001a 0xac16880d10b0a 0x842ae874b06aa 0x379c4bd4121889a) (w 0x138c490812f0486 0x34c38c412f906e 0x23e46d0872505a3 0x15945a385270a56)))) (q (q (q (w 0x17140ae80ed025e 0x263c41b8a03001a 0x1f7441a89e1107a 0x48436a8511168a) (w 0x66c41b8a03019a 0x11342ae80310c06 0x33635b80e9018e 0x2fc060815d0019)) (q (w 0x1ecc28384050056 0x30622684991c4e 0xac21180d11029 0x138c2c2874b05d6) (w 0x2b2c0f586110d0e 0x240447789330b56 0x2d6436f82e48243 0x1aa43a981310266))) (q (q (w 0x2f641628814825f 0x1a1c0908929025e 0x27a41ca88db0c22 0x7ac41e898f0f26) (w 0x1adc41b8a230c4e 0x23bc49985ab1596 0x203432541219202 0x1c1c3878c210846)) (q (w 0x484133824302a6 0x20d4511862703d6 0x16ac56586b7106e 0x24cc477890111b6) (w 0x66c34380c1019a 0x18442ae80310c06 0x306063802101d2 0x288c50186d30c4d))))) (q (q (q (q (w 0x33ca063c6b7106e 0x1ecc28380df188a 0x180c06384991c4e 0x1944315855d0062) (w 0xf32060c0c1170e 0x25d438987c50022 0x3365d9890a818f 0x242a06fca6b0c4d)) (q (w 0x33435b40e99ae2 0x174a097c0c10243 0xc94650863703c6 0x1d6420b813702f2) (w 0x40439487670f42 0x8342248971075a 0x278455a8abd1a3a 0x20d4511863b131e))) (q (q (w 0x3be435b8837107a 0x4bc499893b11de 0xc4301819b09c6 0x30648780c11662) (w 0x12d425680651555 0x4c64a783f6825f 0x576360846f11c9 0x237c35b8e8f11c9)) (q (w 0xbae2418e92858b 0x180c16283cd8ebe 0x32fc75242c58062 0x288c2d58a9b0c92) (w 0x11be3728cf51406 0x2334295c0d312c9 0x2784372846f11ee 0x20dc41a8a0319ea)))) (q (q (q (w 0xb143ff83cd0d6e 0xb1617f80c10b56 0x280c1e6806d0da9 0xb1447c86b7106e) (w 0x24a4232864a80db 0x1b9421e83cd0f76 0x20d441f89e10fd2 0x1ffc56586b703d6)) (q (w 0x240406f88db0b56 0xbfc036893311de 0x30401886030d0e 0x9ac258406d8c22) (w 0x1c64610870f058b 0x38d21e6cd9102a6 0x57446f446585d6 0xf3465f88a482bb))) (q (q (w 0xe545658a9b03d6 0x280c4f48a230b56 0x29140ae88f319ea 0x263c4f087e91b42) (w 0x20f441a883f1446 0x1a1c23286b7106e 0x1e6a0aec5ab0c06 0x192c40688131842)) (q (w 0x56c0a987070846 0x37c45783951596 0x16ac0ae88ef1202 0x1844301819b0d0e) (w 0x2acc352839082bb 0x112c22183ca88cb 0x119438c88170d0a 0x364437086e50422))))))) (q (q (q (q (q (q (w 0x280c3db89e101a6 0x20f441a8a2313d2 0x23e449986b7106e 0x364473d43cb91ce) (w 0x280c67a89e101a6 0x237c35b8837106a 0x3a6444e44439196 0x2a6c3728649079a)) (q (w 0x27a45018cf513c2 0x1adc41b88351446 0x16ac3ff83951596 0x9d40a98754879b) (w 0x2ffc3b380dd01ae 0x1b5406986e5087a 0x289c3c98cf513c2 0x90c41b88351406))) (q (q (w 0x233445086b708df 0x184422187ff079a 0x167432543cd8b56 0x1c1c41b84230f3e) (w 0x7ac12186b702a6 0x37c46d88af1596 0x16ac1e688ef1202 0xf2c0ae86110796)) (q (w 0x180c0cd868700da 0x1b630880c10062 0x11f40d981850071 0xac74a801903f2) (w 0xd8409481250256 0xafc11d860305d6 0x1b6036890e81bf 0x18920aec4990979)))) (q (q (q (w 0x193c2028e1905ea 0xbd603684991c6a 0xac2f082370b29 0x12f46798075170e) (w 0x22721e5c5350932 0x11bc46743cd9366 0x3841e580df079a 0xc8430885ab148a)) (q (w 0x20dc51182eb0dca 0xc8406f8b0a8797 0xf2c06f8f20879b 0x1b401886b7079a) (w 0xbd406086e50642 0x234423788a481bf 0xf2c29588ce8797 0x20dc50186e519ea))) (q (q (w 0x3841988911148a 0x20dc51184990b56 0x1adc41b8b371212 0x304018860301be) (w 0x259c17a806d0c22 0x9746d74031921e 0x242c33b8d9c80db 0xc4488890901bf)) (q (w 0x90c45240318182 0x90c45140c191a2 0x29d401840e1919e 0xbd613587ca8063) (w 0x288c5138c270f3d 0x141c567850a8797 0x110e1198598879b 0x1c3a237c3fd08b9))))) (q (q (q (q (w 0xf2c3fd45958486 0x16ac0ac829f180e 0xc448945998482 0x308473086f68063) (w 0x28dc22583b08b3b 0x1c620b6c16d18c2 0x133c6b4444b8b3a 0x189e01f80668bc3)) (q (w 0x18de48683c71221 0x192e47e83c71201 0x396a360c0310c6d 0x1b04484417f82fe) (w 0x1c1e1e389248d83 0xc44a18847106d 0x3b8435b86c11292 0x1d2e18a86c18062))) (q (q (w 0x12ba3a9c5ab1591 0x39bc01c47578d52 0xf742b785731ada 0x5429c812b09aa) (w 0xc448643dd85ae 0x188435680508f37 0xc645f38543080a 0xf7418289f7062e)) (q (w 0xc430486070d82 0x19b440f875280a3 0x263c51a8169050a 0x5435b883d104a) (w 0xc4304860705ae 0x2ac2028c0510f36 0x27845d58ad107de 0xf7641b88350c76)))) (q (q (q (w 0x300a028c0511211 0x144487475397be 0x4c08e809e80a3 0x30841cb87130e32) (w 0x2b6c69984b5185e 0x23e40ef892100c6 0x144429f85450a72 0x32520efc873055e)) (q (w 0x34cc6178c970f5a 0x1c4e157806315b6 0x20f4512898f13a1 0x21dc49b82af1542) (w 0xe3c1038d008f77 0x2d8468e85b91b46 0x21d43168aa7135a 0x278451d8a350e26))) (q (q (w 0x27a4513863b131e 0x20dc41e88351446 0x81e47987bb0d6e 0x28d400681bd1341) (w 0x1ac424f84a1135a 0xf7431d898f0d5a 0x1adc0a68837107a 0x22ac454862d1592)) (q (w 0x7343dd88fc8e27 0x1f1653886c08f77 0x33ac64587a112e1 0x28ec7628d1d19be) (w 0x278431a8bab0d16 0x18ec5bb8825131e 0x20dc41e88351446 0x229445488a10d6e)))))) (q (q (q (q (q (w 0x73410381cd1156 0x289c3a081de840f 0x2a8441b883f13d2 0x2cc410388a710e6) (w 0x14fc2a285390caa 0x18ac0cd84e30a22 0x151621f8c7883bf 0x28d40f38da309d1)) (q (w 0x20944c7868b186e 0x2b2441b883d1446 0x31b464188a50d6e 0x1512274c5ab1156) (w 0x1a2451d815b0832 0x20944c789b51bc2 0x19b441b883d1446 0xd943d883b08a8b))) (q (q (w 0x28ec0ad84630046 0x26d46f086890842 0x15145118825131e 0x10863368837107a) (w 0x344274879b0d6e 0x1f14315819b12c6 0x181c1e286c10e96 0x1c4a274c0310c12)) (q (w 0xc1472846558b56 0x1eec2638c9b07b6 0x1dcc3e343db8b56 0x28d4100843f08da) (w 0x7c34586891476 0x1514412898f003a 0xf6c35b801d907a 0x1954315819b0b0a)))) (q (q (q (w 0x1f140ef84e9039a 0x1d2c0288609078a 0xf6e01886070d82 0x14a42c38b6111f5) (w 0x20944f08689040e 0x20f441a8421003a 0x1adc0e685ab0336 0x4c38b87a8840f)) (q (w 0x17c1b2809f0732 0x378451d82af023a 0x263c3a0801f10ea 0x108400e83dd1446) (w 0x1adc41b883d107e 0x243410384a50932 0x13a40e6865507b6 0x77c315819b09c6))) (q (q (w 0x1b043a580510f8a 0xc43048607078a 0x1742009c90f1212 0x762d589b512d2) (w 0x244a00fcbd30761 0x18fc09740138026 0x2d64100868a8063 0x1464c788250ce2)) (q (w 0x1f0202fc0690019 0x1abc17e409f893e 0x1974006412f8c46 0x80616b836083bf) (w 0x24ea103c53b090d 0x13f418e43db995e 0xf76156880e863b 0xb9406a81330895))))) (q (q (q (q (w 0x1924354849105ce 0x26dc6b984ad096a 0x21143c887cd072a 0x1b5442587f11af2) (w 0x345206ac5ab0a4e 0x25547804421970e 0x1bb46fb80128897 0x434772446d8026)) (q (w 0x22e2274ca8319e6 0x151644484fd854e 0x3b922c3c4290a1d 0x128427f4105820a) (w 0x9c21b83cc89ff 0x182674b89408c0f 0x39f231fcd5d0da1 0x18f44864655880a))) (q (q (w 0x20dc50186d10d83 0x22c12981ae8e27 0x1bac00941af8072 0x1c5e20588188027) (w 0x2e723a0c40b03e5 0x2a74432474b8b66 0x24323b9c8b71136 0x2eac3cdc9090cca)) (q (w 0x386c28747bb921a 0x120c3af47c18a0e 0x150470486ee8f8b 0xe9e1d389128a83) (w 0x2ca41d58df908b9 0x24244858633074e 0x18cc1ca8cad100e 0x2384488890b11e6)))) (q (q (q (w 0x17fc146847d0c2e 0x112a146c5410026 0x14d44fd84e9021a 0x394c0fb410d8bfe) (w 0xe542e887ed1372 0x242c47983a70c66 0x2cc448488e11222 0x17fc300810d051a)) (q (w 0x12fa086c5410026 0x27ec26482f3020a 0x1f02082c4990a6a 0x5a414c82930d62) (w 0x7dc55a83ef0586 0x1fb440389b91352 0x18cc1ca8b97195a 0x244448588f3074e))) (q (q (w 0x414489890911c2 0x4c30085ff021a 0xe54758410d8a82 0x32b4425863e851b) (w 0x23841ca890b0c66 0xa9411042f391e6 0x106a110c00f064a 0x2ad468e81690642)) (q (w 0x94c6b887fb10ae 0x112c3fd81f68897 0x233c33b802f1ae2 0x4c3008541021a) (w 0x35c43fd410d9216 0x1504086891289d3 0x722086c9091222 0x4fc3598d130b86))))))))) (q (q (q (q (q (q (q (q (w 0x187209fc58104a6 0x4fa2e8c5dd0d02 0x394c3f5413f857a 0x1a4c22e45dd84a6) (w 0xefc2ee840b1a2a 0x1ab4250849f1682 0x2734129813f09ba 0x177616786010bfe)) (q (w 0x5bc2e883af0c39 0x17465be88890b56 0x23cc45c832501a9 0x3562ff88e1120e) (w 0x4c467810d0bba 0x1bac30088cf005e 0x4ec00645dd8026 0x18fe1ca82208c3b))) (q (q (w 0x222447988b910da 0x22429d807a8d27 0x135c05780b10b42 0x17fc300801b0256) (w 0xaac56e46ef8586 0x21b445182430f83 0x1804377888911e6 0x44414d46ef8b56)) (q (w 0x135c05785a51ada 0x180400d82db0256 0x1bbc349829b8bfe 0xbac3af88e10c02) (w 0x1a4e46780130bfe 0x1772164c4d70591 0x17422eec10d0d26 0x263c42c8371168e)))) (q (q (q (w 0x1e1c3c28a231406 0xa941c98c650f06 0x22e443683250442 0x4fc5f889071112) (w 0x12643758601005e 0x4c08685dd020a 0x4c2ff88e1119e 0xb542688cf0820b)) (q (w 0x414488410d80e6 0x18dc48486eb1226 0x53402a8ed0820b 0x174637589128443) (w 0xe547744105820a 0x24341e389128bbb 0x240c1ca88f08d27 0x1f1e0e487de8ddf))) (q (q (w 0x2aba3eec09300a5 0x132425e47eb94b6 0x106a404c4990a6a 0x94c019833d032a) (w 0x2036037800c8837 0x20460e686651279 0x198a409c6371225 0x8425e4815886e)) (q (w 0x207e1df845c902f 0xb6c24480351ad9 0x2192244c4d70256 0x3192428c29f0556) (w 0x2422465c1f71322 0x3c5418a8105820a 0x253e4f784ac91e3 0x16ac4708d75120d))))) (q (q (q (q (w 0x30c4315881111e6 0x35d2408c68714e2 0x30c43158b31039a 0x239c4a9c68714e2) (w 0x255647c89351242 0x24344aa88111219 0x4c47886050c02 0x23641e64811820a)) (q (w 0xc644fb899d0862 0x23c629c86db0a72 0x1372408c1051022 0x20424aac6c70152) (w 0x18b445448118dd6 0x259e1ca894e92cb 0x4c0828b2f1021 0x41621786a28027))) (q (q (w 0x412408c0130d89 0xb6478a4105886e 0x259a408c811059e 0xb7436449698b56) (w 0x25ee7028da692e3 0x24a449087071255 0x20462a088108e0f 0xd824cccdf71705)) (q (w 0x66410e86a10b36 0x8ec0dc81bb0276 0x22e431f8888843b 0x244c479886d14f2) (w 0x6410e89990b0a 0x204436584d709a6 0x388a10ec9090026 0x8ec0dc81bb0276)))) (q (q (q (w 0x18fe3e088888b37 0x87600989d30439 0x233a4ccc2ab1a5d 0x2b74444421d843a) (w 0x24242d588e11146 0x32dc16782d907be 0x87414e88f30586 0xf1c2e8421d9022)) (q (w 0x1b32408c21d121a 0x204448446cd89ae 0x192e32589029023 0x25c2408c8111221) (w 0x18b46ba497189ae 0x26a64bf88109343 0xf0c16d82d91ab1 0x10d421883cd006a))) (q (q (w 0x8745a7865f133a 0x1b1436d81fd093e 0x20440098b4b0d86 0x87640888f11352) (w 0x1e7a4d4c42b0cbd 0x30c410e49b39662 0xf43aa421d9022 0x19ec0bb8ea29023)) (q (w 0x19c40b985de93a3 0x19c616b8dc682e7 0x33aa4f7c1fd1aad 0x14fc0ae49fb882a) (w 0x281e2e28ba882bb 0x2b1a51fc4991c31 0x90c1744a4f8b82 0x196632c8c1494d7)))))) (q (q (q (q (q (w 0x3c0a53cc5b31ce1 0x16dc0b94a83822a 0xa6e14d86cc82e7 0x7722dbc4c91789) (w 0x6ba0eec31b0a9a 0x56c4da41af9686 0x194257431b8c82 0xc6c4ba85250c83)) (q (w 0x14a425749b597b2 0x874487406580ca 0x762dc801c9557 0xe2558c6051ac1) (w 0x15e42bd8abd9676 0x15ee52d88488af3 0x117c11d86010d41 0x24446ae8b75005e))) (q (q (w 0x29d42ae8579120e 0x13642544ac784ce 0x2b1c4674acf85b6 0x368c21f801e958f) (w 0x254c51a8a3b0d12 0x1be44888a710c56 0x1fc456f8a03104a 0x215c42d84930922)) (q (w 0x19b4370875310b2 0x244c4798907121a 0x15745638579119e 0x1a6a21fc9091556) (w 0x2dc237cc6a1167e 0x8ec5c48583022a 0x2f1c21f475385b2 0x17fc2428698887f)))) (q (q (q (w 0x2b1e14e8b3292a7 0x22222cdc2d90b35 0x34b4254862b158e 0x18fa254c4d312a6) (w 0x12a447080190b36 0x12a6121826710da 0x21b444487c111c1 0x90c25486010bfe)) (q (w 0x224073807a8953 0x6c6b680b1015e 0xb6c26b8acf0c02 0x32c203dc6cd0256) (w 0x1214696863f802e 0x1ec25447c189a6 0x15c4349826711e6 0x2aac21f89110ae6))) (q (q (w 0x169c1ad86c68953 0x4c43dd469389a6 0xebc4f089a50dd2 0x2ca43f68b5706de) (w 0xe9c4858c89072a 0x1a4c48988e1121a 0x27dc209843111e6 0x1b6c3158c3114ea)) (q (w 0x138c12184a90a72 0x2aac21f85710aba 0x2d72098c909119e 0x2f1c098436f85b2) (w 0x2b9a209c90f0263 0x97c047443f95f2 0x8fc6f983de84bf 0x1a4e2bc821c8953))))) (q (q (q (q (w 0x108609f86ad0841 0x357445c857b0da9 0x44c50889131222 0xc5410e855d022a) (w 0x18ac557457b8d26 0x35442b86991406 0x241c48888b91092 0x23cc18a855d1226)) (q (w 0x1a4c2bd858308aa 0xbcc48840d5843a 0x358c2ff83130842 0x15ec2c180d513a6) (w 0x233c3498315043a 0xbce18a881281ab 0x2424451869301aa 0x8540cc40d58826))) (q (q (w 0x1502209c1bb036e 0x35448744218af2 0x15061248be281ab 0x2dca2bcc4d71ad9) (w 0x37c119875f05d6 0x157448989110072 0x15bc18a85710ae6 0x242206fc909043a)) (q (w 0x15c406f82f385e6 0x170c6c740df843a 0x1b94190865c8af7 0x204e2a1830e8d27) (w 0x1dc40a49539aa6 0x2b1e1208cbc9557 0x7c256dc40d0c51 0x4742c64add881a)))) (q (q (q (w 0x2bbe12d8292823b 0x267a0edcca703b5 0x23e24cfc663102a 0x92c681464b8c96) (w 0x1f3439584ad049a 0x2ca616d84dc95f3 0x102c77b4b378d86 0x3404484dc967f)) (q (w 0x274c4e6857b0bfe 0x193c18482c3052a 0x35412d83331c6a 0x17fc4e943098d6a) (w 0x35418286369687 0x18de48989090d6a 0x5bc5bf86810339 0x1fec42b81a116b2))) (q (q (w 0xa7c0b883cb0eba 0x2ce4444815906da 0x23cc18488b90482 0x244434389090b56) (w 0x241c489863714ea 0x255c6998c2e8613 0x82403182a1153a 0x186c371886d1172)) (q (w 0x20144f08acf1686 0x159447087cd0e36 0x212c42688450ace 0x18cc70e8aff1ae6) (w 0x23cc184890b074e 0x24446ae89090b56 0x241c489863714ea 0x36ac35a80d51c6e))))))) (q (q (q (q (q (q (w 0xea206ac6b501aa 0x7f44cf4309886a 0x59e0fc816686db 0x230a0fcc0e700f9) (w 0x22aa31bc8c10c5a 0xd146ea496592ca 0xdec6e54a9d84b6 0x1044284437b87d2)) (q (w 0x322449144118a1e 0x122a5abc92511ca 0x122e1f583e9085a 0x1f6252bca571569) (w 0x18cc1ed47d984c2 0x2cb25acc6d50da6 0x2cb648088ef072a 0x8c45aec1850371))) (q (q (w 0x7c42148e3496e3 0x2e0e01a8033001a 0x29a5c4c2a115d5 0x98c065805301ce) (w 0x9c0128662814f 0x22c470188ae804b 0x2c9410e4663914e 0xcc01a8adc843b)) (q (w 0x13fc74f800c9163 0x21da56ec8b10192 0x36ea5c9c873078e 0x393c4894b978482) (w 0x6ea5d4c305173b 0x85401c4bb38032 0xb0c2cb836115de 0x15e22cbc9cd0666)))) (q (q (q (w 0x228a2bcc2db0256 0x2ea406fc13101be 0x12ea098c0d50d6a 0x7ec0b24bc386aa) (w 0x81e1038b86978b 0x320c5c3bf0315 0xa3204fc65d013e 0x39d404f4bd38fe2)) (q (w 0x193c5c383a90186 0x4bc065809e8753 0x75417583a9061a 0x4be5b186e4813f) (w 0x18042cd89710031 0x12ec1fe818a85d7 0xa4c6948dd28317 0x96c16182c91426))) (q (q (w 0xa6c2b98578861b 0x4a4237802a8537 0xd5425d85a3077e 0x62a1d4c47d182a) (w 0x22120c5c0290a6e 0x239c45a88e90b32 0xe40c58e3488df 0x38c427f809116be)) (q (w 0xbac00d830d0536 0x24609880d51aaa 0xd542d1835f0d89 0x11bc44f418b8472) (w 0x186a186cbd30537 0x2cc418688070c66 0x8cc5b98e34861b 0x284c27f808e86bf))))) (q (q (q (q (w 0xa32237c2c30b2e 0xa6c485890914ae 0x5a40de821e8b33 0x242c5e08599061a) (w 0x8cc1af809f1226 0x11bc47989110782 0xdc019807b1aaa 0x4c404880d505d6)) (q (w 0x1fb44dc81f680f7 0x168a048c29b051a 0x1a8411c835706aa 0x24204fc47d0ade) (w 0xea2048c913182e 0x23cc23e8091040e 0xbac59680391c62 0x1ec19b8333066a))) (q (q (w 0xbfc09880d51aaa 0x1ee06a86b501be 0x271a048c24117c1 0x186a098c24102e2) (w 0x1b3431f41f78b66 0x32da103c4d306de 0x2b3c2ff87c10ade 0x37c06a807b1752)) (q (w 0x189203dc0d50d6a 0x14dc4a540df970e 0xb1c54e421f8052 0x3542b8821c851b) (w 0x115c2f4407b80f6 0xa6e1638b90843b 0x17c411581411d5d 0x6340a08eba861b)))) (q (q (q (w 0x319c495418d8bd6 0xea633388fa866b 0xf0603d898b132d 0x1ec4be830d0019) (w 0x15c656e89e688df 0x77e4c58d8b03bd 0x228444f8c6b1341 0x141a2ccc8a51156)) (q (w 0xdc01a849f032e 0x209c4098aaa832f 0x18fe18084ba8b37 0x18fc3e0c97d0d65) (w 0x262c1de846e8c7f 0x632237c63f093e 0x127c006846f0bf2 0x262c03d863f0d62))) (q (q (w 0x18fe1fe8e3488df 0x38d421c84530bd1 0x23841ca88f2900f 0xbfc5ac88139866) (w 0x17ec4a5c7431da6 0x196c77883a5100e 0x3aa44574971860a 0x25064a088c7112e)) (q (w 0x242c4a08c3316b1 0x7fc1c382ff1da6 0x17e41dc8807149e 0x18fc283848d12e2) (w 0x77c0cb800d0cb6 0x262c18283c108de 0x2aac2b8419780f6 0x77e0cb807b060a)))))) (q (q (q (q (q (w 0xb640c3822f0369 0x36041ca842683ff 0x1fc40b281ff1866 0x1d0c54c88e11096) (w 0x17a41db8ef11216 0x204c36841ff9da6 0x17e41e0cef10e86 0xe46b581ff0bf6)) (q (w 0x14440068b83093e 0x13fc0cb80771da6 0x7fe0ef807b060a 0x11be130818d00f5) (w 0x17e42b8c94b1de1 0x7fc237863f8bf6 0x77e03d830503be 0x25720ffc99700f5))) (q (q (w 0x346eb846f8776 0x204e0ff807b1302 0x15c41f1c3b907c5 0xc140c18e35085e) (w 0x17aa2b8c00b14ee 0x166c40985710c7e 0x13fc0ff819703be 0x320cbc07b060a)) (q (w 0x77e28385e906fa 0xe41db82330df1 0x127c0ef8b830bd2 0x13fc03d85f3001a) (w 0xd6c08b41ff92a6 0x3244e986c505b6 0x17cc0ff8a7d0072 0x45e4a984ff00f6)))) (q (q (q (w 0x1b120ffc39511c1 0x17a422986a106b2 0x1ec2f98997022e 0x45e0cb895309fe) (w 0x1b8a0cbc4a11869 0x17aa1adc61914ba 0xf8408b45719462 0x161e2c38ac28b37)) (q (w 0x65c35982f90019 0x2aac28341979302 0xbe603d88270816 0x65e08b81970b35) (w 0x293a409c45719f5 0xbec6cc445788ae 0x35ac283850f00ee 0x3b4c1e042fb84c2))) (q (q (w 0x141c28883e30783 0x1ec2f5821d0306 0x11724a0cdd71bba 0x1ec2fd82fb0bce) (w 0x16b4333835a85f7 0xfbc1e08cd107b6 0x17ec2fc8ef105f6 0x377417c8ed31282)) (q (w 0x166c190807b1ad6 0xbe608b8305032e 0x166217dc40b135d 0x16b433386e30122) (w 0x1d0c66883db1aee 0xbfc5368ef10782 0xdc01a85eb0306 0x18fc03d82fb091a))))) (q (q (q (q (w 0xc1419982f905f6 0x45c190807b032e 0x326444440918b36 0x262c214830e85f3) (w 0x16fc00680cb0a1e 0x244356807b0b82 0x262c2878429045a 0x16fc2e0800d0196)) (q (w 0x24603d80910d5a 0x17cc187c3370ae1 0xd6e048811700f6 0x17a472483510d41) (w 0x29f41ad803514da 0x17cc08b81970016 0x262a08bc07b0122 0x8b20cbc0cb0b0e))) (q (q (w 0x262c0cb850f07fa 0x1ab42de89970196 0x1ec0488953022e 0x3420688188123) (w 0x8b64588eaa822f 0x262c01c89ef1a55 0xc1410f822d022e 0x45e4c0807b0122)) (q (w 0x1ec08b830f0cb9 0x45c19b865c843f 0x87c2fc83bd0456 0x1ec08b80070016) (w 0x87e5fc8884822f 0x77c115c30106a9 0x2f0a0efc981032e 0x45c0cb800d0602)))) (q (q (q (w 0xef208bc9810122 0x17a4116c6c309a6 0x1c19b830c861f 0x59a186c2610016) (w 0xef4186814b05fe 0x2c507830f0bf2 0x45e048807b022e 0x52e0e786510c45)) (q (w 0x2bcc0a58bc30459 0x17cc0ef41678be6 0x1ec048811702ce 0x5041a782fc82cf) (w 0x1b0c26983bd0bda 0x29f401c80c90d8a 0x17cc0b3800b04c2 0x45e048807b022e))) (q (q (w 0x1d044c083550a0d 0x5a0b3c2fb0816 0x1b3426983eb06de 0x8b61dd85e883bf) (w 0x87428780cb001a 0x204a187c98100f6 0x32c27f850f0666 0x196c010846f001a)) (q (w 0xdc1828981061e 0x1ec048811702ce 0xd6e23c83e2861f 0x23aa1d4c3a911f9) (w 0xf6e43b88931332 0x201a1f1c3fd14a5 0x196c10e830106aa 0x1ec36184d3074a)))))))) (q (q (q (q (q (q (w 0xf8c71a43a58016 0xe94572865b0456 0x59c182830f0016 0x59e03d8091022e) (w 0x17cc23e818b0d41 0x24403d811702ce 0x122403e87dc822f 0x29dc17f835b0036)) (q (w 0x13fc4c583330a76 0x1ec01a800d0196 0x65c4cb407d860a 0x1abc3568a0f00fa) (w 0x45c2de85c10b7e 0x13fa03ec09100f6 0x3204fc00d013e 0x1f42f9809f032e))) (q (q (w 0x1ab42df85c10b7a 0x1ec0488305022e 0x24610a85ea80fb 0xdb204fc1db05f9) (w 0x34ac0ea86290a0a 0x59e1de8ba2822f 0x74417e85710bf2 0x10d4228418b8072)) (q (w 0x74622d85e8832f 0x24447718c871089 0x1f42ae8913121a 0x8ae2008e3483b7) (w 0xe20edc30503b5 0x1ec618856f022e 0xd6e0e88582861f 0x17ec55c8b1f0325)))) (q (q (q (w 0x45c01c8c31022e 0x76c618830f06b6 0xe2187c07b00fa 0x1ec08b830f05f6) (w 0x45e0ed8c3100fa 0x1ec2b7818b1301 0x62e281849f0d62 0x62c00682fb0b05)) (q (w 0x76c08b849f0942 0x199c486411780fa 0x76e4858aff0317 0x1ddc28889130e86) (w 0x15742f483b706fa 0x27c4be83050ae6 0x1ec01981150192 0x15cc31f807d022e))) (q (q (w 0x1ec03e8117060a 0xc34661818c85f7 0xc3601a800b04c2 0xc3404f86b105f5) (w 0x454064803300f6 0x188217dc07d022e 0xc143bb8077102a 0x103403e81170ae6)) (q (w 0x267c310430d85f6 0x98c71a8ca7080a 0x3a7c182830d001a 0x45c08a80c905f6) (w 0xbec74f898100fa 0x1f408b80c9022a 0x7441af8dee822f 0x45c2f981d10b06))))) (q (q (q (q (w 0x1b1217dc07b00fa 0x17b41db89bd1652 0xc362f9800b0326 0xcc0068263013d) (w 0x98c130818c84c7 0x1d4c58f830d03a2 0x15cc06481150be6 0x45c17d803300fa)) (q (w 0x3a7c67e426180f6 0x3240198b1f04c2 0x45c2f98753022a 0x1f417d857300f6) (w 0x1ac40c6898084c3 0x74417d811504c2 0x1f403d81170be6 0x24c053800c822f))) (q (q (w 0x1b3436286c3138a 0x1ec2e085bf0d5a 0x45c03e856f0b2e 0x14c17f81f8814f) (w 0x15e404989970196 0x283c05385f90036 0x1ab403e856f0b2e 0x14e03d81170d5e)) (q (w 0x17bc049ca0f0325 0x1f42c1884308b6 0x14c03d81170b82 0xbfc18283c0814f) (w 0x210c00685930a22 0x16f42e085bf00fa 0x17e42fd8053022e 0x27a053c07b014e)))) (q (q (q (w 0xb0c6f5800d0196 0x16fc35780a70666 0x1ec08b85bd0b82 0x13740c98e2c814f) (w 0x1b0c16d85831086 0x1f40298b390d8a 0x29c2f981170b82 0x29c2f989d300f6)) (q (w 0x454131405380f6 0x17042de80530192 0x1ec03e81170b7e 0x1f616a87d480a7) (w 0x1f7a053cdab00a5 0x65c010407980f2 0x324434440cb80f6 0x57208bc46b1626))) (q (q (w 0x35bc010415d996a 0x31146b78628831b 0x3a0a0cbcc450c4a 0x21020fcc4bd188a) (w 0x986004800b04ca 0x227a132c7f1142d 0x97475042d595ce 0x24e4319894485f7)) (q (w 0x18b464786b6861b 0x280c3698910861f 0xd821adc6b7106e 0x7ec34e435f9062) (w 0x1ada1b6c2370376 0x5840dd43a59b3e 0x84c34e4237846e 0x31141d18625085a)))))) (q (q (q (q (q (w 0xf065018e3c8427 0x6d21f1c49908d1 0xedc1c244518bfa 0x107c20c858a88d3) (w 0x11be0fe865e883f 0x122630c89a71dc5 0x29b227fc2d7171d 0x2d5c47b45038b7a)) (q (w 0x72e0e588fc8a0b 0x248c4528b131119 0x7f4072831e8af3 0x3961b08e350ebe) (w 0xc3a18fcdd91cb9 0x2c544c0430f8cd2 0x164e2e087de8b0f 0x165e45c82a31145))) (q (q (w 0x19c42ccc13b0331 0x17b60a081928b37 0x113231fcb071219 0x23f232fc077102a) (w 0x10423a0c901160e 0x17ec16944118192 0x806091820085a7 0x1d0e35c8e9d106d)) (q (w 0x1a6a321c64319dd 0x244a3a9c651105e 0x321448947d58842 0x157435b883513c2) (w 0x1f76487890d0842 0x3c607980f1050d 0x3c3a079c6671755 0x16a42ea48078d5e)))) (q (q (q (w 0x2d9a409c14d0c42 0x252417c0870246 0x210e1e188318012 0x2540af8181036d) (w 0xbca4a0c00d1163 0xcc04a494b8476 0x254e12c82530332 0x66401b80331085)) (q (w 0xe41da89409087 0x210c5a08089030a 0x6e4338813b12a6 0x252e16b80151296) (w 0xfac1f4842d0ebd 0x24724aec01512a7 0x1a724b8c6390a26 0x10d418a8b9d0476))) (q (q (w 0x180c240894b07ce 0x1d7c00a8315173a 0x262e31c86d49297 0x3a1441b8a031222) (w 0x108426784d909aa 0x243a4a5c3151296 0x244431fc6390c7e 0x344cb8d4a933f)) (q (w 0x26867158039010e 0x1d0442587cd1ccd 0x243c30486391316 0xf9c1c384350d3a) (w 0xe41dc84730a06 0x44c37a49a78842 0x6e40c389a70686 0x6ac4d046f58bfa))))) (q (q (q (w 0xc543af86f5045e 0x37fc26784d5029a 0x252c2fe82d7002a 0x8ec4cf46f589b2) (w 0x108437a8671062a 0x17f426784d509b2 0x14344cf46f59296 0xd341b049a18476)) (q (w 0xbfc4d081b9030e 0x12c18a8a850bfa 0x344178089009a 0x135426c839b0866) (w 0x546ff80a5099e 0x252c37a85fd05ae 0x11cc1f3404b8146 0x12044cf40a38772))) (q (q (w 0xedc73183e7093e 0xd36043800d132e 0x61e0c3822f0371 0x17f400a804b0145) (w 0x61c01c875f1296 0x5416b894b0bfa 0x1d7c025834c8deb 0x17f46ff86f5062a)) (q (w 0x136426a84cf1296 0x254a025c2d7002a 0x12c043800d076e 0x17f416b80151bfe) (w 0xe41dc895c810f 0x542fe8187010e 0x1d7a043c04b05ae 0x1a6c1c90736))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(9,1049465171914481850),(14,881516070650818640474148347932),(15,2878016373708952977426),(16,129758010237125),(17,224855228514332),(18,138554573168797),(23,1144037462735388731),(24,6896299072637069608335755486527522),(32,1270064574820999191),(36,64080853794336300875415704),(37,8006792251032191836311),(39,7158151949999737569426),(40,1914091971288031279),(41,1144051209248342203),(45,1342130966160039973),(47,873797844385079445),(50,12544222866021097578525),(54,855785096552456355),(59,1135030266232471725),(60,524942193923226597285644402834),(61,136904634491092),(62,1121523314298626201),(66,123159329726664),(67,8523301085096059281559),(72,1044962122311016623),(73,9187518980288515727522),(77,1342132618984276011),(78,83566709350441),(79,70729171052474814881349786),(80,1085497267535339696),(81,70126220865768382243831944),(83,136903896236219),(90,27505866598602031528951835),(92,12544330952411214946329),(93,57491017589530227767376192838092308498),(96,1008908583192756275),(99,54500619694764619603040166026785554456),(101,1121524415018467525),(102,25301958781),(105,25502392365),(106,1121522766086627540),(108,16711876761),(111,1085496716369936540),(112,12483723315),(114,9298226478424239046832),(116,27986313341),(119,29017651170518961221894172),(120,11437233557518980227103),(121,1630372891680661578),(122,210015244001311),(123,8855473099851636269140),(127,115463853326510728799469599),(129,126940679326662691903455254),(130,1085495068377850032),(134,75263491403740715653734536),(135,1116985074618114085),(139,279807698323514002842111615017),(142,12986944728738600034329),(144,15704498297),(151,572025879401316414),(152,314470019238834525277763575849),(156,1080956278068961333),(158,102266259726501),(159,75264303276668684913254568),(163,819738703185780789),(164,115460667695267),(165,1085496717980688557),(167,209465488687166),(170,572025878461775934),(174,1139547609621004501),(179,8523323613541234499747),(182,108210888596555718231138339),(183,1612358492499599401),(185,1612350795918204963),(189,10847144907794861588519),(191,6789190041979644567688),(195,8560329682881969725576),(197,131949919068267),(198,1049463522445557957),(203,129206039650474),(206,4132421980222996709406),(209,810733705035440277),(212,752757008528485587979675664392),(215,70427529906895064424325273),(216,14295916665),(228,106663500767381),(229,8855446078258770772049),(230,1080992568865448047),(232,1044962122311393487),(233,1058459173606678686),(237,8855491067520767213660),(238,139104395993269),(239,9187523507529925075142),(240,1342104578082299938),(242,1459212463790161989),(244,1657386792661942317),(247,11476992165),(248,67103463590368790980288686),(249,129207784521901),(251,13355938164705535516714),(252,66499000725603520987332794),(255,13422469189),(256,855780697566339225),(257,115463336817676664395079716),(259,75264192596212490671079625),(261,572025878663094334),(263,10920972421984172711944),(265,596758434229925215344109568175),(267,824258248618221716),(269,824258248953856148),(270,1044962122311262411),(271,495226794768022015288283668530),(272,828762948897120277),(273,8892344074404938490016),(277,120410147938491),(278,1044962122311262403),(283,72846340749793457857699976),(303,824257148703932567),(304,8670929088578986623156),(305,70729318639943150436868250),(306,1896084170183860260),(310,107598013890386547947511829),(322,15704399981),(326,1121499123834806441),(327,6752323574330410852500),(328,76775644937549720843518036),(333,9187518984687434784937),(354,102761830983068566870712357),(356,136904298651801),(360,1747605571018260508),(361,136904701288617),(362,871570240589225271613673144372),(369,1770123569155112988),(373,9187564039926034366633),(377,139654084739253),(378,36573142359167619555549221),(380,1603410121479561269),(381,127007687368867),(387,13691740341),(388,130306356609221),(390,1135043461243666541),(391,544997684500103247),(397,1603343596663513133),(398,67405768890801585246396594),(399,594281344819616400200514977928),(406,104576178997238185388007450),(407,8670969634171584471212),(408,614085967448973810198726082741),(410,9372026982012914884704),(422,7416478426274506924181),(426,123709890977964),(429,16912425068),(431,76169337236240345477677212),(435,100617059377302),(438,72846340857881498182033544),(439,136903694819497),(440,1603350193733214249),(441,129660910084843282132140099),(445,70126073332352037504467080),(452,210472778962622732014591377426),(454,119855156830301),(456,12544348966810664149065),(463,8117540287063797637315),(466,66527702081604),(467,139653681111143),(468,8855491114250145751124),(480,27986362493),(483,69827377897575),(484,13909417057456738754619),(485,126034132639500296744484900),(486,67103500542403732950991004),(490,520009945263184042463282894520155323465752),(493,594271671346753880898440675381),(494,1387175209643450409),(495,102266796671027),(496,13825990843),(497,67103500542409780936212632),(509,68312500108465010372034755),(520,579423041849166354041236054175),(521,574473698252265855907775398024),(523,7343049350197241128486661276581930),(525,75264118597542821405933727),(527,1585320401457225797),(528,2089179),(531,954862088324022309),(542,1765480878152605755),(543,14056927944257194131529),(544,1657386792527847503),(545,8892389113150460780705),(549,75262384594563003753259111),(550,129758144454851),(551,125732343947000001010942022),(552,69822882502621565881204900),(555,1040445327000658083),(560,12101528036446701166600),(562,13135613073079688339529),(563,13577312605488443662409),(564,69823804956933137469309123),(566,136355080093915),(567,131957302051020),(568,1040435979809628329),(579,1013431976714698909),(580,594281945629611461525507948618),(581,594281344819634416248291901576),(593,119860996235427),(596,9187334334903219437619),(597,762599174861357561160967536676),(603,999919527893114955),(604,7748766872050261587590893558546460),(605,8191345281054673428652),(628,24093106283),(636,208922913775708),(637,128651250049116),(638,100063678767145),(639,7969898756287098986646),(641,8671014676764122529950),(642,107603253436822849469349984),(653,1531273906789957709),(658,1769967986112372780),(661,940872817863784683876928446523),(665,114859537981652103437107245),(672,4685914399168258334775),(674,100066833408057),(677,123709890928812),(678,139103322218668),(679,572015983461122086),(681,72846488539929276753395888),(682,1135030266232520916),(683,1008927827197329612),(684,112161730027669),(694,3542202753600092225566),(696,8560329705973794463902),(700,107603032030833776471711840),(701,129207314702514),(702,139653010940122),(704,129206710608035),(707,8560329705974667042985),(708,136903762026520),(712,1585326998728319008),(713,69823841733316148160954516),(714,1860040527677186101),(715,100067638714425),(716,1035927981531652261),(717,4706088541220496656489365472862361),(718,124835942883499305475727394),(731,9335174029560744943801),(732,1531274456545533971),(733,11363865416539444756521),(744,1818750),(747,1040455772025512107),(749,1121513418693992617),(750,32644613074284487991844919),(752,8117526774615043907737),(758,819750801170038951),(771,71637046152936537535758494),(772,9298240005711365873700),(777,113945944390558319227920434),(779,136904298897591),(782,106663836426386),(783,123159530414173),(787,10182981076687983411221),(792,104575662488404121520398365),(794,195720251088973),(795,1080992565644075062),(796,1008926177526521949),(797,3416427),(799,9150666047630440300669),(800,12544200348022960726045),(801,1711436585461522509),(802,208915598811181),(805,9372081028507381694548),(810,1058470172078858445),(812,139104395853997),(813,138554573168874),(814,129205368479907),(815,623994324019987178770394677443),(816,138554371817629),(817,9372081028507381432372),(824,8560194570494699405465),(826,1720444884227645487),(841,14094370921041806483550),(853,235302065684530),(864,16107151469),(870,136904768757913),(876,102266125508775),(887,1144030867007455301),(889,17114579119),(891,213859441066002),(892,8892375601800682209456),(893,216058464321554),(894,26374594578),(895,218257487577106),(896,220457182003228),(897,224855362748446),(898,4612194985665668808784),(899,9372081028507381792864),(900,1661881595122647120),(901,22885146716),(902,3547433),(903,227055728476210),(905,207274048987228),(906,3318025),(907,76171182131347190535807180),(908,213310356422684),(909,3449141),(910,217708402933788),(911,4464364296557258154004),(912,222656205258780),(913,233103042428978),(914,213860246470686),(915,65289410679062857581273236),(916,217708537167902),(917,231453774987314),(918,8670987639222433046695),(919,71031734584804994348073122),(920,13208377722364716572713),(921,11363613216609780801565),(924,3252503),(925,11363460092572981239833),(926,210564866072661),(927,812187196989004174504354979865),(928,9298239993616536404052),(929,1080992561818968120),(930,911215751445790204091615789096),(932,3383643),(933,13355951675504417628234),(934,98966449619093),(935,855785096552505507),(936,3318049),(937,1085496718383661229),(938,777516413555755586005349187610),(939,1531274456545517588),(940,3252519),(943,1671349),(944,3481897),(945,12101573072443377524744),(946,3186987),(947,3219755),(951,167680623869980),(953,841863306497923736609925775414),(954,1585320401457225760),(955,990912328639266975),(956,68727597793336),(958,1387139475112665107),(959,3547445),(960,3383607),(962,3449143),(968,3383611),(969,3416379),(971,3416411),(972,27985420396),(973,131956831281259),(974,881445952768691939758376714258),(975,229254751731762),(976,3219787),(978,9187518980837935972488),(979,3252549),(981,3187015),(983,3252551),(985,999919528095088794),(986,3449161),(987,3481929),(988,3514697),(989,1630435021939368010),(990,124259512279187),(992,124258908389563),(993,13208364209366475874383),(994,132506252353717),(995,58639691468378040452792471),(997,544982289659494420),(998,3449173),(999,1607835650211070020),(1000,3615976219646274117682),(1002,1794174),(1003,1121523315104096440),(1004,129206710657187),(1005,129206710624419),(1006,1117024664688517339),(1007,6789217068525479542932),(1008,2892123),(1010,92367097372725),(1012,3514721),(1013,1724947384008187989),(1015,544994935720837156),(1016,3449189),(1017,25692699261632521009700884),(1020,229253677752355),(1022,572023680512303195),(1023,4685936919366223913033),(1025,11437233557518980341782),(1026,3481963),(1027,1040440377856123049),(1028,1121520016971964612),(1030,959373385405841557),(1031,1387141124581662761),(1032,6369414459848749760555820544860179),(1033,13135144759199433793604),(1034,1135039063399309484),(1035,71335220530913799000727762),(1036,9298240006267967471818),(1039,69521425919072440090689730),(1041,3088753),(1042,3481969),(1043,1062978720179642575),(1044,1697910941091815477),(1045,1080966177231274111),(1046,4612194957624632320041),(1047,60755311598649999612870803),(1048,107214598815895),(1049,93094003535909572592468022),(1052,3088737),(1053,127558852591811),(1056,129206912049330),(1057,8486398590299007107223),(1059,27985420401),(1060,1720444882952609847),(1064,819738698890780713),(1065,1860056472475123774),(1066,837768498012176421),(1071,131953275027624),(1110,94909827262577444943020058),(1112,4705974644691773629529419974590600),(1125,579425458483194352748829589560),(1132,8302025745497803276447),(1144,1139534415682822330),(1167,14094393464882962882622),(1184,4705999404399696450725256631566472),(1187,132504977023134),(1190,8523301092793580413097),(1191,3615976216347537866802),(1192,544989436484976690),(1194,5050874652527313751881152891879560),(1195,215509513912350),(1196,2877989338365145890834),(1197,31132717844420014532444178),(1198,70125667436420723559964825),(1199,1008922878186094661),(1200,1720444884026351671),(1201,139104127639708),(1202,1080992565509857332),(1203,3615976216347537907762),(1204,3800443657084633423922),(1205,2804202360970796040210),(1206,25692477869176789232009237),(1207,810731503931039785),(1208,76170591758967933395247189),(1209,2804125800877313556508),(1210,216059135492124),(1211,1414164371814653994),(1212,129207784259740),(1213,4612194978517769429065),(1214,13020651699),(1215,16980353243),(1216,14698569890),(1217,129208120131762),(1218,93695551328666912121307177),(1219,3481957),(1220,3984978655114875707442),(1221,1711491018334568573),(1222,11363865416539444756516),(1223,3481959),(1224,2941239),(1225,272379151208766884959312298022),(1226,8264952076524132671509),(1227,15504007314),(1228,3136315827835799674905),(1229,4685981960310501318729),(1230,16980222155),(1231,9298276037813631402196),(1233,1630363545428901930),(1234,3383659),(1236,1080994218401947820),(1237,129208120066218),(1238,1630365194897940522),(1239,129206173786275),(1240,3984938123268387938377),(1241,1878129702909657138),(1242,7971868490305941762695229778575413),(1243,1603335349118509092),(1244,3383655),(1245,1387141124581662756),(1246,136905372786904),(1247,1121496924677259414),(1248,544966344794587156),(1249,179775386009630),(1250,16712007861),(1252,25503309949),(1253,572025879535534172),(1254,16711876791),(1255,544996034964029478),(1256,1612347497383387183),(1257,16712007863),(1258,195719982514212),(1259,873798943896707223),(1260,208915598680155),(1261,115461271264297046370148446),(1262,3088743),(1263,544996034964373574),(1264,3383679),(1265,4686017981958144327735),(1266,4686017992406457630776),(1268,3416405),(1269,1085494518957400233),(1270,227806659927695040259314450457),(1271,1941725),(1272,1932090974889607188),(1273,1040432131384615062),(1274,25703686200),(1275,2072780),(1276,27918278712),(1277,1486237360290619461),(1278,66524144902180),(1279,104465887043734),(1280,1720444883154198590),(1281,3416445),(1282,3121529),(1283,1085496715363246236),(1284,68727597662264),(1285,16980517077),(1286,16712007849),(1287,16711999657),(1288,1121500773102297238),(1289,102816686727318),(1290,1085471976150343840),(1292,122604070314046),(1293,210015244378174),(1294,3449209),(1295,136905372664009),(1296,139104396091548),(1297,3416421),(1298,572023680512278584),(1299,3416373),(1300,16711876789),(1301,25502392433),(1302,136903694672053),(1303,8117553796212875280533),(1305,1044962122311065769),(1306,1612358493171146790),(1307,196819494158374),(1308,196819964190790),(1309,1612358493171146822),(1310,3121493),(1311,986405430141468826),(1312,140200014946454),(1313,65289410679062857379946644),(1314,1720444883556876367),(1315,11363446581224343371796),(1316,7822239208911122407465),(1317,230905831366748),(1318,569516497928940579173858312344),(1320,12987016787982039982112),(1322,2877975834164675854366),(1324,13135613054937746448420),(1325,3137917),(1327,544986138151632964),(1328,8302007703607811686536),(1329,69827109306430),(1330,3407993),(1331,3121273),(1332,950326047533465620),(1333,1414162722144469018),(1335,17114579127),(1336,16980476123),(1337,16980517101),(1338,16980517083),(1339,121510263562434),(1340,1612347497383321641),(1341,855784546461098150),(1342,127558852403363),(1343,70126220762173494508462216),(1344,8560329682332281020552),(1345,8117553787416043864223),(1346,14228742341),(1347,11363577184513824202777),(1348,32342123319906909152313362),(1349,945824577541351404649922805790),(1350,136905372377257),(1351,115461271048122061541998702),(1352,27986460764),(1353,121510733455547),(1354,4612172463818167459913),(1355,4464526443738177142804),(1356,208915598762076),(1357,1603340847549161545),(1359,207266331328604),(1360,206716306628633),(1361,2089143),(1362,11363446580124630360089),(1363,195720653922372),(1364,25502392427),(1365,9298240007367345021140),(1366,13208332681418425950249),(1367,1711436585126076501),(1368,136902688039081),(1369,1603350193397932105),(1370,1612358492768493606),(1371,13577312605488510935113),(1372,1040455773703495846),(1373,563012082405703716),(1374,17114448030),(1375,2089185),(1376,3984938119419493163028),(1378,195720318378020),(1379,1715925339601297461),(1380,66527702040612),(1381,544989436686442532),(1382,2089055),(1383,136905372541081),(1384,1720444884228071518),(1385,1531274456948449353),(1386,164382088986652),(1387,1612349146650828835),(1388,990912328102043799),(1389,1058470171944444074),(1391,3449191),(1392,210563859537958),(1393,4685896365526550503446),(1395,12987016787982040137801),(1396,13208364209366475661353),(1397,93090424309049696622772249),(1398,4464621025928227291209),(1399,855786745887121574),(1400,1603340847884443689),(1401,129208187412678),(1402,8458299659202765819438275137781801),(1403,1612350796187099206),(1404,127254089670637592743919671),(1405,572023680713678942),(1406,563016481123303480),(1407,4686036005155968368732),(1408,4686036005156035477596),(1409,25703719004),(1410,68009936495060139323367560),(1411,68727597834332),(1412,1121500773102256288),(1413,115460902113240587350884446),(1414,1711436585461702748),(1415,8389599339),(1416,2877899259225504448536),(1417,1603343596931948585),(1419,210019539738734),(1420,8117553791813754970268),(1421,71032767728592055201939643),(1422,1657393389933281360),(1423,124258908332215),(1424,4612194975768520573001),(1425,13245041498890372005926),(1426,17114579131),(1427,139104396091541),(1428,9187487474335128027321),(1429,138554169589859),(1431,1139547609620979898),(1432,15705358435),(1433,3984960621472765067305),(1434,1085497267401105584),(1435,9187523506980437688505),(1436,16712081577),(1437,2089135),(1438,13135135721761327120452),(1439,8670960626971926872218),(1440,100617260621977),(1441,136905372541111),(1442,9298167936026860560442),(1443,208915598680093),(1444,230905831235613),(1445,1139532766281162962),(1446,128657827389637),(1447,131957302050973),(1448,1414200105942573082),(1449,8523251547150365376681),(1450,167680758104094),(1452,14020660531783251165309),(1453,1085495068646252720),(1454,70124486763723117825433736),(1456,1720444883825385566),(1458,1711436585126076507),(1459,60755311598650549368701076),(1460,1121523864054464665),(1461,136902687924377),(1462,1711436585126076493),(1463,563012083211141200),(1464,72846340749794557503545480),(1465,132506722082992),(1466,563003286044246096),(1467,1878060424416108612),(1468,1144037464950333535),(1469,129208120033446),(1470,1720444883153936415),(1471,1720444883153903647),(1472,8523224525002509721750),(1474,11363446580124630523949),(1475,132507057873052),(1476,93090424304546096995401753),(1477,74961702850860255914098888),(1478,1720475121737383995),(1481,8855473066866287550488),(1482,122608030015637),(1483,1387155418165714969),(1484,13135225823437870047300),(1485,8633760840166997958697),(1486,139654890127590),(1487,13577366650333441122352),(1488,1085494518957547718),(1490,8670987650768714547362),(1491,1085496717980811420),(1494,106663500800151),(1495,127007687401635),(1496,819747501359702073),(1497,70125077064037075755761816),(1498,34155733437280435375947804),(1499,8560293671679284551816),(1500,9150593986731625611357),(1501,72544183090872744565268586),(1502,11437260581316170539046),(1503,139653010899039),(1506,130304208838818),(1507,1884259),(1508,2089119),(1509,16980353237),(1510,98967321780281),(1511,1878060421999927332),(1512,126458065084500),(1514,15385620501941931622450),(1515,1531274456545771597),(1516,1531277205324841037),(1517,13020618931),(1518,136904701452472),(1519,1878054926186668085),(1522,69520245219352135603650710),(1524,16980467932),(1525,16980467925),(1526,136904701649097),(1527,136904701550793),(1528,16711852185),(1529,215506963595273),(1530,136903493345433),(1531,136905372786872),(1532,4169446090902021226537),(1533,1008921229187940551),(1534,206716306628649),(1535,38386272807148185243189276),(1536,1139527817135734856),(1538,102762273745468080341295129),(1539,13208440772759499759657),(1540,11363460092572981370921),(1541,12986944728738533318729),(1542,4686017989107923009592),(1543,104465887043750),(1544,1878054926790713394),(1545,1878059874593038386),(1546,132506990543021),(1548,927842690590458006),(1549,218259165700130),(1550,6198790602642570936341),(1551,871582328814331690534245572632),(1552,213860716535842),(1553,13171227499348166475796),(1554,14093884491596093153335),(1556,990909030104334357),(1557,8855473106448706035808),(1558,14093884491596361588791),(1559,216059739791394),(1560,16980467931),(1563,1657386792662081613),(1564,12101424440460393652249),(1565,126038708035597594008600683),(1566,11363577187812761837597),(1567,1878046129221296178),(1569,136904701452441),(1570,13624737989),(1571,14094897809208430526543),(1572,1612380484343259239),(1573,11274723365),(1574,1917027),(1575,1603340846676647972),(1576,129758144553130),(1577,128651384201327),(1578,131957099847791),(1579,4464526443736432287763),(1580,136904701452471),(1581,164712784203381060304669810682378391371804),(1583,999920078253867035),(1585,12544168821175697711129),(1586,93700237360177264957308984),(1588,1477227411921223688),(1589,9372026982009962094644),(1590,8855473082259450224692),(1591,128654940856372),(1592,752757008528485589079187308552),(1593,1711436585461620813),(1594,11363577187812560371741),(1595,4169446102448839639090),(1597,1878059875398467634),(1598,6247170344760138860050336115294226),(1599,1720444884228071486),(1600,16980386013),(1601,16980467937),(1604,1603343596932210761),(1605,1720444884227596335),(1606,1720444884227678255),(1609,1603350194001715241),(1610,1468225710895726663),(1613,1013430327178862740),(1614,14056842373115293614154),(1615,102816619372694),(1616,1342104577746755623),(1617,927842140230459543),(1618,4464621033075992297528),(1619,855786745484386458),(1620,1873557925038669862),(1621,170980635459634),(1624,70126184012814281074090120),(1625,12544222869319833788441),(1627,9187564039927511023817),(1628,195720250826797),(1629,990912328840634522),(1631,208915598680149),(1632,3136257265096450080786),(1634,1139543212648317130),(1635,13135613063733839470612),(1636,26106159122),(1637,8892375579807966331016),(1638,17114603727),(1639,4464598508477295796265),(1641,12986944727638283100185),(1642,15385147558010427162674),(1644,115463853326510728799469615),(1645,8389599340),(1646,544994935116832809),(1647,1720444884227989583),(1648,544982287713189913),(1649,66527030820914),(1650,17114603679),(1651,563016481458888789),(1652,544994384287301682),(1654,860287046576799892),(1657,990912328840544404),(1658,229256563843149),(1659,14021128846211247677481),(1661,616564568016525613482655465634),(1663,3136320334183736295454),(1666,1121523315305283753),(1667,130300517490744),(1668,13208364209366475989071),(1669,8670825501388973662362),(1670,1531292598890307604),(1671,208915598630997),(1672,71334925378498971968291012),(1673,69520023853916902279889046),(1675,136904298897592),(1676,1085497268139466959),(1677,195717969240100),(1679,8707921659766498508972),(1680,4612231004015783723076),(1681,11363446580123690835993),(1682,1720444882751307807),(1683,208915598630941),(1684,10403119255),(1685,1062978720179380399),(1686,136905372663977),(1688,855784545857093782),(1689,1387139475112747028),(1690,127006143865001),(1691,72846304040963891955007624),(1692,2804202359321729925138),(1693,886454532439454422123831173156),(1694,1008905283852820539),(1695,66527634800690),(1696,130305551278274),(1698,544997684500004920),(1699,8892344074404938457248),(1700,623993417325653971002988019884),(1702,1044962122311000233),(1703,8892344075504718618825),(1704,4464553468634677575730),(1706,139104395993275),(1709,1878060973500547109),(1710,138553499222109),(1711,1008898684031033397),(1713,136905372393641),(1714,132506990739625),(1715,23576045938032805247467550),(1717,124258908332213),(1718,65288783480752204265234568),(1720,27985420395),(1724,1603350193397997645),(1725,1711436585126027349),(1726,563012082405703748),(1727,208915598639181),(1728,195721459228708),(1729,66527030706212),(1730,126459072594119),(1731,12986944728738600050713),(1732,66528037658660),(1733,1058467972988494019),(1734,1040435979809603753),(1736,208915598581789),(1737,837759151493054619),(1738,94569275646117),(1739,1121500773102297254),(1741,878300893853974677),(1744,1720571878760570927),(1746,113263322398919),(1747,4612194979067860787273),(1748,11437233557519181594646),(1749,2089147),(1750,7859218298442515480729),(1752,208915598680141),(1753,1148518522441580710),(1754,819753550150434983),(1755,7859128224800700661913),(1756,1720444883556900943),(1758,12987079853770187432016),(1759,11437553315291949621286),(1760,495231026451139551355619393590),(1761,14020507397294648033377),(1762,72845197051658138817970329),(1764,1080988168939872365),(1766,574473699432992604957456220296),(1767,1013431976446263449),(1768,17114259631),(1772,131956429430987),(1773,9298167940976408666268),(1775,563012082741248068),(1777,102265051635863),(1778,1080966173539803194),(1780,837761893560393765),(1781,8523251547150365376687),(1782,4612172461069388365874),(1784,1058466322580046023),(1786,68623971425746554798507030023783464990),(1789,38387453497865138430525490),(1790,1044962122311065775),(1791,70126220762172394527023240),(1792,855784546461147305),(1797,8892393607402762928297),(1798,136904298635417),(1800,107212988154007),(1801,1121523315976249510),(1802,860289794953273506),(1803,8707921659766834151596),(1807,1067470223769706644),(1809,12080947362),(1810,7859263336088862007444),(1811,121510733455532),(1812,1139543212648120490),(1813,1044962121036144806),(1814,1085494517682479270),(1815,1387139475112869933),(1816,123710025195694),(1817,9150593986731289845845),(1818,1671355),(1819,1531956),(1820,1532030),(1821,25503285373),(1822,25503334525),(1823,1532028),(1824,13020602547),(1825,16980287594),(1826,8301994215350193037460),(1827,8597223183125627551913),(1828,114912388505794),(1829,8560329705973458854046),(1831,138554573111423),(1833,13825990839),(1834,1085497266528575663),(1835,1040432131183288470),(1836,179775251775516),(1839,860287595661549730),(1841,574472490285780533497394913416),(1842,14630428755),(1843,1531343726248108100),(1844,8634067138824910708890),(1845,8892371076208338976904),(1846,828762948562706592),(1849,13245257700263278166058),(1851,138552223940788),(1852,508965587268436018),(1856,842271547012087957),(1859,136904298897589),(1860,195729177788484),(1861,229264282435652),(1864,66527634685988),(1869,63475763668198435427893396),(1871,1058450378587398298),(1872,127007687327907),(1875,206724830904422),(1882,230905965428798),(1883,1414164371814653978),(1886,990912328102305951),(1889,986394983572717723),(1890,14094393464882962882654),(1893,126452360945775),(1895,67103500542408131735937186),(1896,828762948898160788),(1897,138554573144173),(1900,15704498285),(1904,9372081032906099441784),(1905,208923317321853),(1906,102265185853589),(1913,824258248886730900),(1917,13691740332),(1923,132506990543023),(1924,128656149364835),(1925,8670969634721742938274),(1929,14832672949),(1930,1144037463138140328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe404a822f16b9 0x7241a683e9076a 0xb5c00a80691162 0x61442140958096) (w 0x8bc33881b902be 0x257404382d7002a 0x1bc45ce41858096 0x6e411d8357069b)) (q (w 0x1c04483150332 0xe45db83b51282 0x254393895d030a 0x21c02582d7002a) (w 0x5413e8412812b 0x48c39380870116 0x61602582d7012a 0x36b40c2800b1b99))) (q (q (w 0x5404a80350246 0x167a04ac0870096 0x61623f83e514ee 0x24944948639160d) (w 0x1f2c4874199924e 0x29dc56c88f31cca 0xd5e0058387150a 0x1bc67328971095d)) (q (w 0x20dc4f486f591e6 0x210e0cc890f0d6e 0xf946ec842f15b2 0x2c18a818506ae) (w 0x1d7c08986050c06 0x2b6418a8842830b 0xf9423f842f084a 0x180c0c281c90736)))) (q (q (q (w 0x6163af80550c0a 0x196c17f81d90c51 0xa40198439062a 0xc542aa43578ebe) (w 0xc2c2aa48b18026 0xd5c6e788b103e2 0x36141e1837d0016 0x1c9c0c283d307ae)) (q (w 0xd401981230226 0x21c02582d7002a 0x267a0c2c0950c06 0x35b40f8c12b062a) (w 0x12c16b8015030a 0x254302846d0c06 0x3c4c2f04185810e 0xc2e0398e250982))) (q (q (w 0x61602582d7030a 0xc2e02582d70615 0x12c16b81f10e4d 0x254302846d0c06) (w 0x210a0f8c30b010e 0x18141abc46d0c06 0x1541858087012a 0x15d40d741f183e2)) (q (w 0x21c5ce8dcf067e 0x61418a81f10c06 0x1d7a025c04b012a 0xc540f8804b08fe) (w 0xb5c0388a428097 0x15fc2108582810f 0x57c0bf8038812b 0x54530809482ff))))) (q (q (q (q (w 0x61602584ff0246 0x1bc42c686391201 0x20dc41f89e90fd2 0x25147198dde835f) (w 0x1adc753893f11fe 0xf941c38199035e 0x180c2fe860508da 0x6145db845b08aa)) (q (w 0x1cc02a8a610aba 0x46400a82d7015a 0x61618a804b09fe 0x320ccc603133d) (w 0x19c41f5813b076a 0x5411d847b0372 0x6644cf81af85ae 0x2b4034807314c2))) (q (q (w 0xc54025801505ae 0x8d433841f196d6 0x11cc015830b82c2 0x542fe83b907d6) (w 0x398c01543c3810e 0x5844c083b506f6 0x6e4338813b001a 0x3542368069010e)) (q (w 0x298416b80ad00e6 0xdee1e1804b002a 0x141c7708a690c95 0xff41f683870866) (w 0xdec11a802b08e6 0x108406a846d035e 0x1540438a6103e2 0x12c056806900e6)))) (q (q (q (w 0x61418a801505ae 0x376c65841af8786 0x7c606a846d0a0e 0xac24086c5133d) (w 0xd9c658841302c2 0xdfc1be81f10072 0x48c0bf800d076e 0x1cc18a8185035e)) (q (w 0x2b40348a61010e 0x12c27f801505ae 0x666302819886cf 0xdfc1be81f106ce) (w 0x21c530800d076e 0x6bc0bf831500e6 0x1a40c284ff0246 0x12c00a82d7015a))) (q (q (w 0x10b411b802a82ff 0x61665883e90916 0x61c01c41998332 0x48c00a82d70bfa) (w 0x7c60d7804b09fe 0x66406a846d0309 0xc540d7817f03e2 0x2b4530808700e6)) (q (w 0x21e02582d7002a 0x12041f3839b0019 0x5411b802b002a 0x9f4338417f85ae) (w 0x6662108b9c830b 0x10d41f341af9086 0xd5c0d784810d3a 0x5401c875f045e)))))) (q (q (q (q (q (w 0x21c26784d509b2 0x542cd81b883e3 0x8ec0d7423785ae 0x13641ab818506cf) (w 0x21c0c2c4cf09aa 0x5416b81230152 0x49c5b3437b8096 0xdf602582d700e2)) (q (w 0xd9c11b835313fd 0x12c16b8b6706ae 0x21c26784d509b2 0x6141bd81f1006e) (w 0x277451b4185810e 0x5a448789090d6e 0xeac0d7823b1b8a 0x135426c82d7030a))) (q (q (w 0x19c20c2c087099e 0x12c16b8b6706ba 0x2545b9834c835f 0xd4c4ff8237006e) (w 0x48c3af808709aa 0x6ac02582d716ce 0x6160c28055035e 0x6ae301846d133d)) (q (w 0x136426a84cf0c7d 0x149c38941f1810e 0x192c77087070d6e 0x135426781f10842) (w 0x7c6488808709b2 0x7c411d81851b89 0x133c26a82d70356 0xe120c2c08709b2)))) (q (q (q (w 0x6120d5c6af0d62 0x17f41854185862a 0x17f441d41f1830a 0x17f46ff800d030a) (w 0x8de0c282d7002a 0x37fc11b83b70019 0x61416b80150bfa 0x3b8c52d89da846f)) (q (w 0x157437686091226 0x1b64312845d121e 0xd740dc82ff06a6 0x28c18f814d086a) (w 0x2d9c0d784730772 0x8dc034882f0072 0xb5c2fe818709aa 0x12c0c289f3002a))) (q (q (w 0xc541be81f10056 0x21e04384cf09b2 0x120405184350d39 0x5fc1db861c835f) (w 0xe409180a900d2 0x8ec7358671035e 0x37fc0f8802b010e 0xdf40c285fd030e)) (q (w 0x12e16b80150096 0x12c2034c1130129 0x17ec51940878442 0x48e2fd86c48153) (w 0x5fe15182411aa1 0x247449485131201 0x146408e41858c72 0x69404c8272823b))))) (q (q (q (q (w 0x1e04386877f1b52 0x26612087ed0fee 0x61e1d683af12b1 0x6be235862d0d11) (w 0x23ba048c0910d41 0x343425881f1872a 0x8de73288f28443 0x2712185c1930bdd)) (q (w 0x108411b431f8be6 0x31342ee434d9226 0x1e21a9c8b911c2 0x2442022c7df008a) (w 0x3a8203cc907071a 0x280c687435784ae 0xdee269836e86cf 0xdf61f986790c31))) (q (q (w 0x365c4ff818f0089 0x12ba1bfc253059e 0x16640dd438d80c2 0xf0e2a484be876b) (w 0x2d6a1e9c4cd143d 0x178a1ebc23b0c06 0xf9652286810892 0xf9e15381711b7d)) (q (w 0x2d921f4c62d11d1 0x322446043eb8c7a 0x104e1ca886887db 0x10ce23585170e09) (w 0x1b92239c2d71429 0x18a2108c6e10422 0x54c137448b8db2 0x15fe71385e089ff)))) (q (q (q (w 0x2ea2c1c48f1bd9 0x92c12686ff07ea 0x233c12488b88177 0x28bc740850c8b33) (w 0x23844cc88f28b37 0x24122eec86d1112 0x16f42f545e18842 0x18761dc8ba08bc7)) (q (w 0x116455c872d1355 0x18fe2de86eb1b56 0x168c2d0848509bd 0x641da81b889bf) (w 0x6e630084d11ac6 0xed60c485f70bc5 0x168632784830d31 0x188205fc0bf0a19))) (q (q (w 0x16f4327869d084a 0x19e627084c4884b 0x1bc624e849b0019 0x126c027471382be) (w 0x130a027c6b1093a 0x387c3af4727886a 0x3522027c04f0e5b 0x20be2de8d4d0052)) (q (w 0x6ec00c83b70bd1 0x34417802b046a 0x1cc03785bd0596 0x9ec12b807512c6) (w 0xf24482404f809e 0x244448988cf121a 0x6cc1178d4880eb 0x17dc32d82cb0bce))))))) (q (q (q (q (q (q (w 0x6ec0d5800c8377 0x1cc13d8019062a 0xa421584370986 0x96412b86b10ebe) (w 0x10d43af41ab8bfa 0x2eca0d5c1ab0377 0x11a4261807304f6 0x8ec3af842b086e)) (q (w 0x3435882cb0cb6 0x13c12c82570d5e 0x13e0dd83150356 0x11c20d5c35b121d) (w 0x260c32d41bb9ca6 0x8bc2fb8cca845f 0x1cb4039827d0032 0x342df849b08d2))) (q (q (w 0x1d7c21a842b0596 0x1274261404f809e 0x384c0d5406f80de 0x18ac02781830b82) (w 0x1d7c21a843700de 0x1be333893e809f 0x21da027c315009d 0x23220d5c8c30552)) (q (w 0x2dea117c87d0552 0x12211ac5bd0916 0x7ec0b140498d62 0x7ee3168ca482c7) (w 0x2d9212bc5b51821 0x1b8a12cc517193a 0xe2213dc683064e 0x12b41c8806100b2)))) (q (q (q (w 0x3432193c48f1a1a 0x241a1adcd7b147a 0x2e221c4c7cd0dea 0x158458043918482) (w 0x122e65988a288d3 0x7224ec4a31d41 0x23aa00eca2313d2 0xd9c3f145b595a6)) (q (w 0x24746d388e28deb 0x1a9424789151232 0x20be1a28d0a8e5b 0x188c314842b081d) (w 0x9246558bbc9077 0x19bc3e186889087 0x1f0e64e86d08cdf 0x18c15785cf04ed))) (q (q (w 0x20dc51389e90172 0x16fc2f542779542 0x62458c1890bee 0x22473581bb0772) (w 0x27cc2f589970bde 0x238e0c485f70572 0x11441ec8bc50d39 0x38b401c823116e2)) (q (w 0x8c60c485f70bde 0x641b68165036d 0x17bc04482311c92 0x4442f589970b82) (w 0x6242fb8b531702 0x2f6c47182bf0113 0x15dc01c41b79162 0x1ac00642318aea))))) (q (q (q (q (w 0xdb62b08ad080d7 0x2f721ecc5570db5 0x50c24e4451859e 0x104e209886a8287) (w 0x127609584d50b4d 0x39b22abc23114dd 0x20e452845758466 0xd041b045778d6e)) (q (w 0x37442ab43418466 0x227c64488a08aaf 0x85610a869a9073 0x27dc36283590209) (w 0x23400648b18db6 0xe404a86f2811b 0x238e3c28eb48de7 0x228a458ca731161))) (q (q (w 0x144c4b345dd8bba 0x223444285ad1283 0x266445a494b9122 0x226c44088b710ca) (w 0x254e3268e1690cb 0xa7c479894b1115 0x116432c895318ca 0xe43758ccd08aa)) (q (w 0x17fc37683210686 0x18041828b3b0482 0x282c11b88b10be6 0xc5c70b465994ea) (w 0x1bb45e4809508b2 0x252e641864d0dd6 0x8dc32c87831366 0x22c42f98a0b060a)))) (q (q (q (w 0x31f232cc24114ea 0x12b45ef829f06d6 0x22242dc806517b2 0x23cc4838511119e) (w 0x18044d98c8317d2 0x289c4f485f30482 0xdae18288b10f06 0x254e444829f18c9)) (q (w 0x244c4acc325119d 0xdac300895292bb 0x17cc32c830512ba 0x242a1b5ca0b1162) (w 0x23e22a7c9090a9e 0x8da32cc917091e 0x228a4a9ca751416 0xc544a988b906d6))) (q (q (w 0xcf45f2495d9546 0x2cd24b3c0390116 0x29d436d83d906a2 0x2c9c4aa4351894a) (w 0x12942ff86010036 0x288409388b10586 0x22c42ff84a509ba 0x3c1c5f24955939a)) (q (w 0x1b6c1ec8351085e 0x22c42f9860112aa 0xf6616184a514ea 0x65425481ff129d) (w 0x144459883bf0016 0x267436d8d1f08ba 0xd844fb86970d2a 0x254c2ff8601060a)))))) (q (q (q (q (q (w 0xb0c2ba88b10be6 0xefc5398350877f 0x22c18a85750072 0x15f426e83d9014a) (w 0x27344ae88b10bfe 0x29d425283170586 0x22e53986db1902 0x227a052c30507bd)) (q (w 0x22e41b588a712d2 0xc1436d83df0a22 0x22c4a985ff14e6 0x22e18a88b10be6) (w 0x21821a8c4a50bb9 0x282c479436b98c6 0x90c355408b8116 0x13242db86c6877f))) (q (q (w 0x301445343d98116 0x12a643989171242 0x24922dbc8391155 0x2a234ac9230c5a) (w 0xc9410540a98d5a 0x1a5e12089ec8417 0x11ba355c305165d 0x10ae538808b0856)) (q (w 0x11be01a81d10c0d 0x11bc01c88d91e29 0x10c4507831514fa 0x1acc24f800d13ee) (w 0x14c5388b4f1632 0x1ec4cb842b0842 0x59a237c08b0d56 0x127c4788e310ade)))) (q (q (q (w 0x11bc2fc8f150d66 0x2c64359849f001a 0x29c45078b4f062a 0x1084029842b132e) (w 0x59e04586ab00f6 0x1ba42e9815918d5 0x1e543c987f110ae 0x22e4444832516a2)) (q (w 0x10ac16182968857 0x10aa237c5a90bca 0x16a4507846f13a6 0x1acc2ae8913119e) (w 0x143458c80b31bc6 0xc545a589f7133a 0x14c538862b169e 0x22c355807b0842))) (q (q (w 0x22d2029c1670942 0x135c06c416787da 0x242c4cd890c87db 0x14a215c8e1120e) (w 0xdc185405392fe 0x11be63f890a8617 0x1ea24fc5ad1575 0x7d40b244a1941e)) (q (w 0x34120b2c7a514fe 0x5920fac4d105ba 0x22f20b2c5fb058e 0x66216ec8710542) (w 0x1be20ccc053141e 0x8ec26681b9006e 0x6e630082d91a5a 0x12fc73483a10ab1))))) (q (q (q (q (w 0x135e24c8e27097a 0x7842b184970c61 0x1d9439286f70046 0x26c2011c7a30f52) (w 0x4542b841e18a26 0x17a40a08cfa8ab3 0x16f459d8b7b0c52 0x5bc1f2819c8ae3)) (q (w 0x1fec42b81a101fe 0xf960b8875d0f06 0x9042d5829f15e9 0x11a628b84688b53) (w 0x181e16d84d10d91 0x43210bc073042d 0x514689410d8036 0x8d2355c6af052e))) (q (q (w 0x167a11ac5bd03e6 0x18a23cac12b09aa 0x1f6c00641d383a6 0x175c31447a38f7a) (w 0x21c42b0886e8baf 0x12a625488f88f4b 0x21a443887a5183d 0x18c1ad47a590fa)) (q (w 0x1ef6451890510da 0x21ac4378d0f10f5 0x23e003808e9073 0x33a003c007019d) (w 0xec00640098012 0x136026800c8077 0x32023c0470019 0x30c4029400d818a)))) (q (q (q (w 0x33e4a68bda818b 0x15fa417c25b105d 0x2604767457f8932 0x3600682629163) (w 0x166a131c5b306f9 0x39043e3437d8d62 0x19be2d5866e8b37 0x122204cc2a50131)) (q (w 0x1bc435944898c22 0x236668b80948f8f 0x3ee07d81011159 0x22b6353827719b9) (w 0xf2e35286a90795 0x23c6123805d04e5 0x16324a6c5671b0d 0x12e24a7c56701ea))) (q (q (w 0x18454b44b999ea 0x18b43f745318a62 0x4ac16083608fdf 0x54c1e587f892a7) (w 0x36626c80d892ab 0x26fc047c111011d 0xaf4129818f0526 0x13662de87a28223)) (q (w 0x1b2a3d1c4c91379 0x12aa365c4d30586 0x4ac23944ab8b9a 0x25762fb8d6488e7) (w 0x25c6151824101fd 0x25fe35b8a051b21 0x12d41e880630021 0x1c4438c8423083a)))))))) (q (q (q (q (q (q (q (w 0x5640ad81531842 0xe543528d831536 0x29143408d08883b 0x2eb40858008896b) (w 0x2408580068013 0x17d423d8698800f 0x42e76c89108013 0x252223dc2531831)) (q (w 0x13546a346818842 0xe4119869a932f 0x128478a499b9a32 0x108403d831f014e) (w 0x17dc0c485ee933b 0x267c2df8552933f 0x154e2fb89eb0476 0x382a4d0c3951a41))) (q (q (w 0xbaa4d3c23b090a 0x180408649b186f6 0x2bba4d9cbf50c0e 0x1fb419989b91892) (w 0x228c0178c93119e 0x112e48482c30896 0x244a4e3c33315dd 0x17cc30b8b390896)) (q (w 0x2a8c48588b913a6 0x112e59c88891172 0x276e437806311e9 0x8f2193c51d064d) (w 0x8f609283610622 0x214443182a51135 0xefe4f883be90a3 0x26124eec5ab072a)))) (q (q (q (w 0x440849919322 0x8144b9481180ce 0x1a26344869103ce 0x279e7298deb0071) (w 0x2c6a4f5c46b1b79 0x143465d80391506 0x1f6c7858ec3105e 0x96c2bd8499163e)) (q (w 0x17e43cd457b9526 0x1e6c49b49ed9216 0x2424332890a8f37 0x158c4e1479b8f36) (w 0x27c60c589129387 0x2b9c1b289c30765 0x1ed43f483cf1872 0x145c586884b109e))) (q (q (w 0x1764483800f08d6 0x19a43358905157e 0x2fc447a4365921a 0x2afc48a886f1b4e) (w 0x162451488628767 0x2aec0ac88f317e2 0xece1d9851703c2 0x257c282872d0f9d)) (q (w 0x21c45f8818511ee 0x27b41b2890d0766 0x27c455f879b1da6 0xd962d689ed11c2) (w 0xe4c4308cd30d11 0x35f441287e917e2 0x213442788871576 0xfac6d3846b0a2e))))) (q (q (q (q (w 0x222c442888d0b5a 0x27c455f83651126 0x1e6c76985fb13da 0x1cec1c98e5886cb) (w 0xd961b289108727 0x242a1e7cc531279 0xf3c49b436586ca 0x1f540c583650842)) (q (w 0x2a8c489418b86ca 0x1cfc604839286cb 0x1fdc3dc877f1872 0xe4e2358b130fea) (w 0xe4c1e7c3151145 0x21b41528305119e 0x18b40f088f317e2 0x241462689071172))) (q (q (w 0x14c470890b1112 0x25421d81e1957e 0x17642fd85f9157e 0x244c5e486eb06ca) (w 0x16d20c5c90d0316 0x62c3cd43938a26 0x21c2ea418b98aa 0x233a043ca2313d2)) (q (w 0x1416155882d1c72 0x141628286811239 0x244428b849f1215 0x5644868c550a0a) (w 0x242c33481e0893f 0x7863cd85d9121a 0x3154483849f1226 0x228a24fc18b13a6)))) (q (q (q (w 0x20342c94505938a 0x16d635785c10b7e 0x22240c5849f0a09 0x18b41d9887a893f) (w 0x108455181e10b5a 0x21f4438887510c2 0x23844868c55093e 0x1e6c507818b0c0e)) (q (w 0x78459b86c483c3 0x116c2f741e18316 0x45436280390516 0xa2e37586ed0696) (w 0x74471585c10125 0xa2c5e48095006e 0x62c0f089130dd6 0x244a049c79b18aa))) (q (q (w 0x24e62a8093157e 0x1fea03ec07d0219 0x8c0f2418b8b52 0x5760ae807a8047) (w 0x212a0f0c4d31379 0x1aca132c3eb04ca 0x394c1bf428b9302 0x27142fc82f28697)) (q (w 0x12cc01e86fc85e7 0xe3c1fc43b39afa 0x255c3d083b3082a 0x1b94108867301f2) (w 0x278442587cd0dc2 0x13cc31e86d1108a 0x105657f890a8767 0x127e6f58ca30529)))))) (q (q (q (q (q (w 0x39c05f840d1d35 0x2dda05fc98101d6 0xc3a018c9e90062 0x93c38740eb88c6) (w 0x1124278430f8b62 0x1a42222c3b1088a 0x141a259c6b71046 0xa222d4c777012a)) (q (w 0x17f4519416b82d6 0x118c2af858a8bdf 0x162e2fb846c88c7 0x26044588b4d0a19) (w 0x232415388988cd3 0x297c0328cc08cd7 0x1adc41b89e90b72 0xd844f78e5480cb))) (q (q (w 0x2822339c2330256 0xda461f46818a46 0x13442668bb286d3 0x34b430082d90476) (w 0x16ac11b879e8d13 0x31d456a46918486 0x16bc2e580b50eaa 0x289c1218bdf0ff2)) (q (w 0x18cc32386490f26 0x23e468789168e5b 0x48a348ca030d22 0x2a1c138888b053a) (w 0x23d4121886f13b6 0x17cc51589188247 0x289c50181230d9a 0x1b342f98e3c8247)))) (q (q (q (w 0x147439686d68e7f 0x2fdc50188fd046e 0x280c34881231456 0x203c60e84268247) (w 0x90c13889bb04ce 0x48c14e82d90daf 0x1a445138a030e7e 0x1b5a091ca031316)) (q (w 0x1a4614e82d905b6 0x1a4436285f31219 0x1ec5018a2b144e 0xaac44341238246) (w 0x2f2348c86b0dae 0x1cb602d86d7805a 0x220239fc2a115c5 0x10c396479b8d12))) (q (q (w 0x1cb6192854112ee 0xb419481c712ed 0x1e6c3ed803b017a 0x2cc284855d0e5a) (w 0x1c043b587470eaa 0x5640a985cb0e42 0x27643c98243029a 0x34c3088423168e)) (q (w 0x144422681230932 0x280c369862b0daa 0x364c0ec8196838f 0x9c0148a3f0eee) (w 0x13341d18c450426 0x15426184bf0042 0x126422681c704ea 0x48c513824305be))))) (q (q (q (q (w 0x1b54288862b0782 0x9e50186d31db2 0xaac45d8d631115 0x26ec13a88110542) (w 0x12943c98a270486 0x564344888a838f 0x1dac39a81c7029a 0x34c01387210e02)) (q (w 0x2d1c4ec83c10246 0x3b6430886d50846 0x2232013ca030da6 0x71e0a681590d12) (w 0xa7c4388bf51179 0x181c16e42138556 0x84c44686011ac6 0xf0401381c71376))) (q (q (w 0x2182013c123144e 0x99c42888810542 0x2d42908d7e838f 0x95c4bb81e30266) (w 0x223c4458b51064a 0x26ec3c98a031102 0x203c5138243038e 0x71c13880551936)) (q (w 0x90c30b8d2d17e2 0x48c3d184c9144e 0xb6409c41e3804e 0x48c0f184c90d8e) (w 0x7442ac4027804e 0x9e01389128247 0x2540de84590c49 0x1bb4190811512ee)))) (q (q (q (w 0x1e4c3158abf0dd6 0x6f650186d31db2 0x4cc5354027804e 0x3920e8c4ed1836) (w 0x16c4bb41e39cee 0x90c0e88d5a80b7 0x280c36a86d30f26 0x3adc36b809a83a3)) (q (w 0x1e7c05e80f912ee 0x1e4c12184a700ba 0x280c6c886d50da6 0x1dac40887550a3a) (w 0x1c0439087470e6a 0x1e4c12180d30ff2 0x1b5406e86d30846 0x184451382751406))) (q (q (w 0x90c50186d31db2 0x15c66482d08137 0x1b4c211879f0136 0x9d450186d501ba) (w 0x1c0202bca270486 0x1b4c211873501a6 0x25204dca030daa 0x3b428482d19976)) (q (w 0x3bc05e891b0b0a 0x123428880b309da 0x3b6380874711fe 0x26c03382af121d) (w 0x9c02b84a7007e 0x280c36a80dd1376 0x15e513824304ea 0x51a033c08d0071))))))) (q (q (q (q (q (q (w 0x222415188bd08e6 0x645b8409b855a 0x78c09289a70072 0x37611d8e5306c2) (w 0x1b4c0f1c62b0d31 0x3b6213ac47d1406 0xa8e315846d104e 0x23d416ecbff0c25)) (q (w 0xabc6708aa50d72 0x289c36782431072 0x1b4c0f586d50846 0x3ba1d1c0571406) (w 0xabc55286b905ba 0x1b542118a270486 0x15c50186d303d6 0x11b60e8871c85bb))) (q (q (w 0xb7443785598a46 0x7ac15183a3094a 0x280c36986d50846 0xa8e21d8057004e) (w 0x56434f823b1129 0x15c50186d30c56 0x9d42c282a3004e 0x162c087427588fa)) (q (w 0xa8e0ac8056821f 0x1c743aa85231531 0x2acc60d80b50ed2 0x54c12b85ab0f3e) (w 0x17dc476893102b6 0x246c15188950c06 0x280c5118243021e 0x2d602b80270f26)))) (q (q (q (w 0x3384552846d01dd 0x108c5138243055e 0x280c36981eb0daa 0x108c2ac425780ae) (w 0x280c36981eb0daa 0x162c43742a380ae 0x9c12b88610546 0x161451380b507ba)) (q (w 0x95e51383dc816b 0x9c425382a301dd 0x1e7c0f58585144e 0x1b5436984230b96) (w 0xb7612180571406 0xa740a380dd1111 0x1ccc16e40dd84ce 0xb7c36a825701ba))) (q (q (w 0x9d45138a030d9e 0x2d6013890f016a 0x2f402080fb0e7d 0x99c16f8b510086) (w 0x1c043a380270f26 0x1b4c36a842303d6 0x3b2020c0571406 0x2aa422687550076)) (q (w 0x6d40c0830d02a6 0x1e7c02088c5057e 0x56444a85cb0476 0x32fc5a387210ed6) (w 0x2ee449384e3021e 0x5343c9824310f2 0x108c02b81eb0c56 0x1b3c05a86d30daa))))) (q (q (q (q (w 0x2df2020ca03004e 0x1d5441a80bd13c2 0x1d1c3b58aa102a6 0x2a94380872101de) (w 0x1e4c5138243055e 0x1b54211805703d6 0x21b406eca030da6 0xafc0da81810076)) (q (w 0x138c11d8057029a 0x18440208d5f0b16 0x1b4c3158ed9089a 0x12945018027016a) (w 0x204401f80dc8077 0x172c39a876b0f3e 0x9c439987010e42 0x90c252803b028e))) (q (q (w 0x15c0f58793144e 0x138c02086d50846 0x280c3698ed90c22 0xabc3be80dc8077) (w 0x21c201fca2710d6 0x173c01f85270172 0x27a476c86110076 0x2d436a86d300ae)) (q (w 0xee27180411406 0xfe3be8aa901b9 0x1294513886f055e 0x280c36786d5030a) (w 0x2d4020803b0546 0xabc670803e8077 0xec49f88770546 0x9c5138a030486)))) (q (q (q (w 0x3e402d403b908e 0x1d5402180bd005a 0x1d1c3c982431552 0x108c390876b0e02) (w 0x280c36981eb0daa 0xca405e402d80ae 0x409982e505d2 0x172c3cf82a3005a)) (q (w 0x1e4c12187010e8e 0x1b54211805703d6 0x241a000ca030da6 0xc8411d809b12a6) (w 0x1ccc12b82e71112 0xf04000852d01ae 0x289c50182430daa 0xd7a000c03b0f26))) (q (q (w 0xb9c14e812b0642 0x14b406b8733124e 0x90c13382df01a2 0x9c3c98a270d9e) (w 0x1e7c2538626804f 0x5642e582b504e2 0x25c5138243064a 0x9c380878d0e6a)) (q (w 0x108c0f5803b0002 0x15c50186d30daa 0x744016879e807f 0x7ac38e82430b96) (w 0x1b4c36a842300ae 0xfc4bb81331406 0x1e4c50186d5004e 0x6000803b00ae)))))) (q (q (q (q (q (w 0x244a013c4c71a8d 0x204a016c1bd0002 0x89201dc4c3070e 0x3b643bc403f9916) (w 0x10e1ce84bc8083 0x36ca02bc5611d89 0x584722405b84a6 0x36da04dc0731b6e)) (q (w 0x1cbc5ed40b58e26 0x2f621b869e8173 0x120c1a082310b46 0x26e05a809a81a3) (w 0x88a06eca73134d 0x14bc5eb40ed8a8e 0x43e6e088c681f7 0x17a438b8da51031))) (q (q (w 0x18f43de41478b7a 0x180c6b24161921a 0x23cc2898906837b 0x1ec264815c83a3) (w 0x7ae5a08e4a82bb 0x265a111c04b1111 0xd9c53242258256 0x95e67288308463)) (q (w 0x2aa111c4fd0445 0x3904166825704f2 0x2b441d940ab8256 0x1b4442289e10e92) (w 0x1474247863d0f86 0x11fc29b859e84af 0x12143398d4684eb 0x1b4a13cc4d50256)))) (q (q (q (w 0x212417f82a39bca 0x20dc41a8a0313c2 0x22e411189130d72 0x15cc01c82790aba) (w 0x236a15ac2cd0ade 0x320c4a489e305fe 0xe413c82b50fba 0x1ad42ae856f0ae6)) (q (w 0xad645c8223059a 0x4ac26a82750ebd 0x30344854275856a 0x17d468f89131212) (w 0x10a421b80290446 0x4ac26a85a50aba 0x9e43af847f093a 0x10dc34c82ff059a))) (q (q (w 0x9e63af847f093a 0x9e435c82ff00e9 0x1d618a82750446 0x9d6424804111b5) (w 0x27d413a8a091291 0x144421b84290c42 0xe8426084c50d5a 0x1cc17f83150ebe)) (q (w 0x9d645c8223099e 0x61435d8a91106d 0x88c5df8275062a 0x20c0b5418580ea) (w 0x244466a8493185e 0x1ca44ab87391112 0x20fc3f48837188e 0x27843c08cd901fe))))) (q (q (q (q (w 0x5ae48386bb106a 0xb9c2ae80b30a15 0x2d14124832513c6 0x1aec41b87930a22) (w 0x5ac12488da84eb 0x101413a88f30daa 0x20dc501875f05fe 0x1b5446d416b8d76)) (q (w 0x13e4488427585fe 0x357435d88371406 0x25c489831502d6 0x1d445c82230096) (w 0xc442bf4075830a 0x2caa03ac18500ea 0x5ae501879f0daa 0x280c0b5824904e9))) (q (q (w 0x144424686b9106e 0x27bc35684290c42 0x1d7c1d084c1098a 0x5ae03984cf062a) (w 0x23cc0c2cd0f1209 0x20dc50184211222 0x22e403a816b0d76 0x24d203ac3150446)) (q (w 0xb24047416b9616 0xa4a111c9bf1b2e 0x1752047c297011e 0x36044808b2b03e2) (w 0x223c1e3889283e3 0x9e642586d484eb 0x1c7215ac5ab125d 0x13dc27a8c1b0a32)))) (q (q (q (w 0x8ae115877685bb 0x101474f80bf0055 0x24e205fc0c9194e 0x524006406f80de) (w 0x104408a80c905fa 0x3624c897d006a 0x44c18e80bf0eed 0x344be8499022a)) (q (w 0x1ecc19b8ca6801b 0x36064897d001a 0x3424c8a930455 0x3144049806e801b) (w 0x2fe761866880df 0x2d20a4cbcb0db5 0x176c00c40b58d62 0x36d42f5422b82ca))) (q (q (w 0x2ada16fc0370d66 0x12fa174c46b0e12 0x2644398430d901a 0x203420d8e10863b) (w 0x23e12e808e8653 0x23a12ec4c91459 0x142c5df43378276 0x18bc17443418aba)) (q (w 0x18c43f0811c86bf 0xe8e1528984873b 0x8d21d9c4a30b01 0x45a11ac45908b6) (w 0x48c37641178c5a 0x2b8437141238dd6 0x132416c86c68783 0x2a417d822a87bb))))))))) (q (q (q (q (q (q (q (q (w 0x2a417d81648457 0xbee179882a82cb 0x104634f84831c69 0x2ccc513864907c9) (w 0x564120829f04de 0x9747068a4c87cb 0x236212ec2bd063e 0x182c3768343046a)) (q (w 0xb3c51482ff099a 0x2ba11ac6eb138a 0x2edc03480950212 0x30dc011868a80d3) (w 0x8e332874b03ee 0x1782057c0050f51 0x24444868b9d07d6 0x7de6a289248213))) (q (q (w 0x802156c2ad0e3d 0x21460a42018686 0xcbc32881cf0c4a 0x113631e89248837) (w 0x8fe173823f1305 0x2aac03b86d900dd 0x157462f823e80df 0x13e203bc6dd177e)) (q (w 0x126409f423f8a22 0x1d9c4ab413f80f6 0x11b632f8d8a85cf 0x238423383f70911) (w 0x1b745df84e30fae 0xd8c4868441059e 0xbcc21581ca86c7 0x28440c7859b06c6)))) (q (q (q (w 0x10f419087a11b2e 0x110458e8b8d18fe 0xb3c6b8882110ae 0x16b4049863d005e) (w 0x242436e8a0f1216 0x35aa0e5c90d078e 0x1b421b1c2cf0b6a 0x269442680f3096e)) (q (w 0x228c58987ed130e 0x233c053849906c6 0x242c50788890396 0x18f436e8bbf0aba) (w 0x72e48683c71212 0xd8e2de8adb0f81 0xf1c48683d30835 0x12640e783631212))) (q (q (w 0x2efc2ae80a7065e 0x2ce401741cf8dba 0xf1c48689c5065f 0x2efc2ae89090026) (w 0xef2009c8cf0dba 0x2bcc4e9826105be 0xc7c59c83d30be6 0x34f446742618b7a)) (q (w 0x1dc29e814686c7 0x1f5c11588b9064a 0xd8c16c81f50bf6 0x1b3c36988450f22) (w 0x984486863d119e 0x2efc0e784990026 0x14f440c41478dba 0x39042068d8b0457))))) (q (q (q (q (w 0x16f43598261028e 0x1b3c2ae84990026 0x4e0e786dd177e 0x1d7c06a85bd0ca9) (w 0x51e2ae86eb177e 0x2cc23d8b511171 0xf34285803515b2 0x10144228791028e)) (q (w 0x18f4189875f0da6 0x29c4678913059e 0x24342ae86eb177e 0xc942c380768167) (w 0x244c05388cf0b7a 0x1bac5df80d50bf6 0x2a426c40778aba 0x1dc03785ea8153))) (q (q (w 0x1e4405488b912c2 0xd8c51585fb108a 0x16f435a86cf08da 0x442b890d01aa) (w 0x29c46780b31146 0x15743758913177e 0x418f832e8003 0x2efc06a80a7119e)) (q (w 0x244c009855d0dd6 0x72a000c55d0dd6 0x12ea009c00117ee 0xbf476183011c4e) (w 0x51400981950432 0xccc58f825b138e 0x244c24c855d0586 0x30ec65440138842)))) (q (q (q (w 0x242433b81710b66 0x1264489890b0aba 0x233c00988b90002 0x4e4448421005e) (w 0x13e428888b107c5 0x2fc46498987109a 0xbc4678013175e 0x4485855d1112)) (q (w 0x4e21084991146 0x40098b390331 0x15743758bbe8027 0x10cc47040138026) (w 0x2434049862f120e 0x133448280011216 0x1be00984211452 0x244c03bc0010395))) (q (q (w 0x13a4603406f80de 0x2224484844b0ba2 0xb3c0378a8d17ee 0x4485855d0026) (w 0x1be56689128027 0x1bc36e899d177d 0x1654451406f8026 0x18e45868845069a)) (q (w 0x243421085ad0026 0x2c9446780011216 0x157403780771226 0x117c21c875e8153) (w 0x2a47338705070e 0x1f34402861907de 0x2c342d6884b109a 0x108431c855511e6)))))) (q (q (q (q (q (w 0x1b3c32d80771226 0x243431780930026 0x6000890b00de 0x17b2009c13b0329) (w 0xedc41d806f8432 0x16f42f585e90772 0x19bc00f40778842 0x1fec4108a3915ae)) (q (w 0x16ac0c58ae8803f 0x2ce66485d48153 0x35605384a105f5 0x19643bf898d0785) (w 0x2c4c5fc87f7091a 0x229c496824102b2 0x4ee45f888f125e 0x320c09d80a50639))) (q (q (w 0x1814363829d1452 0x2fb4269815d0d86 0x1ec422240a58116 0x1c0c27784e707ea) (w 0x34ec07982630ad6 0x1d2438686e91472 0x1fdc4f089b9134a 0x226c58981590fda)) (q (w 0xf14489862d014a 0x4ec0498b31120a 0x1b1c14e8a291906 0x57455f86c30c0a) (w 0x2960458bed09a6 0x269438784ef01e5 0x1b0c3028888828f 0x22a2052c0a509a6)))) (q (q (q (w 0x29444888c10262 0x320c09d80931226 0x1814363829d1452 0x134c0ae8abf0d86) (w 0x2c8a052c08b17da 0x22ac60381710482 0x29449b88931186 0x28a4641813b1226)) (q (w 0x1b0c30286c7053a 0x2fb4269815d157e 0x2ccc44040a58116 0xf7c19286371136) (w 0x4ec0528305119e 0x244c0458a291906 0x181455f8bed02ba 0x134c363829d0d86))) (q (q (w 0x244426989cd014b 0xfc40df896a8263 0x186430d824f07ea 0x255a09dc9a50e1e) (w 0xb8437d86e90ad6 0x15ac6fd415d84a2 0xe320c5c43d12ae 0x1f240c589750a3e)) (q (w 0x70c0df815d0e1e 0xfcc1fa83f10382 0x4ea0aec6190c36 0x2b043f6825100c2) (w 0x31bc4b285b71312 0x262209dc48f1152 0x90c4cc88910c5a 0x24c247890d0276))))) (q (q (q (q (w 0x314482808b1906 0x4ec03183be8317 0xe540c58a0f1662 0x123c0458c830126) (w 0x57209dc0c5120a 0x31ec3918857100a 0x87c2478a0f11ce 0x23a41f482430b5a)) (q (w 0x244c09d88eb113e 0x123c0458c830126 0x4ee55f80c5120a 0x21dc20982431cf1) (w 0x123c09d886310ea 0x241464183ed0116 0x4ee46788f3018a 0x22240ac8c231625))) (q (q (w 0x4ea0aec90b121a 0x4c409dc31507b2 0x4c648883051222 0x74a0c5c36b1109) (w 0x16f42b785730a02 0x366c6a041c39302 0x73e28989688397 0x243203bca0f00ed)) (q (w 0x215c0e9ca0307d6 0x212431e87ea8433 0x76a10fc90d1172 0x28320edc9070a4e) (w 0x50441d42618c0a 0x34ac2f181930b7a 0xedc3de862b1db2 0x3b643de42e18772)))) (q (q (q (w 0x233c05382e115e6 0x129418f8acf005e 0x2412170c5f904c2 0xbcc1b180a70432) (w 0x241c489826105c2 0x7540c94219894a 0x86434985eb1076 0x29c57983b9076e)) (q (w 0x76c17985bd06c6 0x244c252800105c2 0x24320eac5f904c2 0x1ec482856104ae) (w 0x1a5a0edc913094a 0x1ca210cc2a502b2 0x16ac5bf826195f2 0x1fa42548773188e))) (q (q (w 0x123c425884f0f9a 0x343c2b08211094a 0x149c4e28acf0e7a 0x76c2ff8913120a) (w 0x12940ea807b120e 0x241c2938b0283ab 0x29c19788ce83b7 0x244c000884885c3)) (q (w 0x22d44bd88c285f7 0x241c29382e105f6 0x29c46781db03aa 0x410f42e1894a) (w 0x29c46789071226 0x129403d82e1063e 0xb860498414843f 0x1f3450183eb0725))))))) (q (q (q (q (q (q (w 0xe4a17dc85910ae 0x256218ec5270e16 0x1fa457388b505fe 0x1b9418e83eb109e) (w 0x1584293831f05f6 0x95c1c9431d9226 0x244c2b0884b0f9a 0x1f245bf8df484af)) (q (w 0x95c1f583931186 0x149c17d82e10c22 0x17644898561091e 0x64c0a0862484af) (w 0x178c34c8215010a 0x1b4427c862b1672 0x26bc78a41418be6 0x193c5fd80910326))) (q (q (w 0x2ce457985e30c42 0x22d2048c5f30b7a 0x2ec395421595a6 0x37d422386150e52) (w 0x212423486e50422 0x24476c821516fe 0x27843a484f107de 0x50442588450f9a)) (q (w 0x176418e82570d0e 0x158424781d50a4e 0x241c489821f120a 0x16ac6dc82608123) (w 0x8442478ad311ce 0x149c4898b7f0ac2 0x241c2938279120e 0x2c0c48385270e16)))) (q (q (q (w 0x255a05dc9070a4e 0x1b9410884f301f2 0x19244f0874912ea 0x1f345a487ff0c8e) (w 0x8542d58a950f92 0x24405d88b5117e 0x87c482848f0ac2 0x75448389130a4e)) (q (w 0x158465982d48123 0x244c482890d0f4a 0x227c03188688177 0x7563678b9c8283) (w 0x76c4868ecb0dc1 0x28420edc0011226 0x1b940888321008a 0x36f210ac2bd04a6))) (q (q (w 0xeec22e845f0dea 0x275c482857d0812 0x127c2de818f0516 0xc8462a8a111b2e) (w 0x244c10a86e50dc2 0xaf41298001120e 0x2c0c25281db0122 0x76c16989070a4e)) (q (w 0x2114049885283b7 0xc842f586d50b7a 0x17aa10ac5fb0312 0x17ec10a8a7b0d5e) (w 0xd8a10ac9130312 0x275a10fc91315de 0x96c64f849f045a 0x1b2426e802f119e))))) (q (q (q (q (w 0x854161821f031e 0x241c0ed85270002 0x58210fc091094a 0x76c10f8c4301aa) (w 0xb8206ac4a51226 0x244c00080d50b7a 0x2ea06ac9070a4e 0x11743e687e9093e)) (q (w 0x2d94218884b109e 0xe0c6e488190c42 0x96c2fc8b1f009a 0x284c053857d120a) (w 0x271c2f385e5031e 0x76c10a882b0586 0x241c29389130002 0x35404886cf094a))) (q (q (w 0x244c06a85f90856 0x854199882a8177 0x244c048800103b6 0x75405d89070a4e) (w 0x3e42238a548177 0x1b9410884f109e6 0x272c42289e10e92 0x241424782811a1e)) (q (w 0x35625288cf014e 0x15468783891095 0x241416186cf1da2 0x2444e985f300f6) (w 0x5520b0c4a50176 0x5840098d970642 0x1bd42c681190aea 0x158459c82c30a4e)))) (q (q (q (w 0x274c2f9807b120a 0x244c25280bb0122 0xbc06a4155920e 0x1ec482856102aa) (w 0x149c4e98b390be6 0x2444838913094a 0x2ee55180918176 0x37b421985ad11d1)) (q (w 0x9242b88ed90126 0x233c087845b08b2 0x1b3c4868dab0de6 0x241424789070a4e) (w 0x45462180bb0842 0xb6c5fb40d58122 0x35604886eb01aa 0x242087c1431cbd))) (q (q (w 0x137206ac0d50dda 0x12944e28a290bf2 0x17e42ee414381aa 0x2442108905091e) (w 0x50c50780d5094a 0x129426e86c282ab 0x21b20b0c15501aa 0x370c42587cd0916)) (q (w 0x12942108905120e 0x1dc76c814301aa 0x5840aa80bb0122 0x1dfc5cb88b880ef) (w 0x24144838cb30fa6 0x21b405d80910842 0x2b4c47040d59146 0x9043878acf0f92)))))) (q (q (q (q (q (w 0x243445c88a3178e 0x241424789070a4e 0x2ec03b80910842 0x2f1c56340d581aa) (w 0x1a1c45c88a30212 0x123c48386cf01aa 0x2ec0488421120a 0xfe412c40d580ee)) (q (w 0x1efc4ab86650ac6 0x1437d866f003e 0x144126838f072e 0x35f409a8adf104a) (w 0x212c4268a031bda 0xfac4bd863d04ca 0x3852002c48f0a4e 0x2842e281ed05fe))) (q (q (w 0x116437686210c4a 0x1ac676401f8dd6 0x1abc2e285c302c6 0xecc1838ba480d7) (w 0x7c5c3864f00d6 0x1bac37681150de6 0x3545468421094a 0xbfc06a401f8122)) (q (w 0x3b64247835280d7 0x45403588ce822b 0x2442108905003e 0x17fc4e2401f8176) (w 0x1200fc0d5003e 0x243445c8909178e 0x241405d8077003e 0x1604889070842)))) (q (q (q (w 0x1c74f882f0329 0xccc14a82930606 0x116c10340078586 0x12140f08cb703be) (w 0x17e45ce401f8bfe 0x129455f801f0d9a 0xe42035c0050d9e 0x21b444488b902b2)) (q (w 0x14744868a4b0e36 0x2fb43314077920a 0x134c4e64091957e 0xdec035809100ee) (w 0x1b3c053801f05e6 0x1ae0028abf094a 0xbcc1bd81390121 0x143678abf1226))) (q (q (w 0x129400f806b119e 0x37c44d5406b800a 0x178c57987530db2 0x258441940918b7a) (w 0x212c422871b13c2 0x35607f856c8177 0x19f433f88331092 0x2ec38d878513c2)) (q (w 0x242c71d884b108a 0x233c1ef829d0122 0x1ec05385f317ee 0x244c175858509c6) (w 0x1ac2528005157e 0xc9a05dc1850123 0x21fc4db811582ae 0x904125889f10c6))))) (q (q (q (q (w 0x1fc4252872b10ca 0x296209ac48f0f9a 0x218c43f85b1022a 0x21b208ac51d113e) (w 0x21940c581590722 0x4d408a848f094a 0x212c3f887cd0e36 0x1ac00282eb0176)) (q (w 0xd42048c091120a 0x29c03b40bb80d6 0x244c4518139119e 0x24400284a5157e) (w 0x1dc5078e4e80ef 0x2afc48986cf0122 0x1de00283ed000a 0x343a048c0050592))) (q (q (w 0x8843e681159096 0x2e4c331848f00c6 0x1b3c2508165120a 0x1455f8913094a) (w 0x1ac048801900ee 0x50e59083da826b 0x14742478b211155 0x4d4048806b0286)) (q (w 0x50e482851d091e 0x23ac0a0863d06b5 0x1ac04889050286 0x504053882a8283) (w 0x2afc48984a5026a 0x17cc4e94135800a 0x4d403b84a500f6 0x358c04880ba8283)))) (q (q (q (w 0x2414247813500ee 0x1e7447340778282 0xe5402c8061110a 0x12b4209838f072e) (w 0xd6c42587f10f9a 0x147424784a51af6 0x22d41258cc08123 0x192402c80610e56)) (q (w 0x12b420985c9072a 0x1ac25287cd095e 0x166482851d091e 0x1f1434f862b0121) (w 0x3834546806b0466 0x1418f807b120a 0x112030c4a500ee 0x94c00989bf0446))) (q (q (w 0x3834546831f04ba 0x24402c81148027 0x1ac03082cf0026 0x1ec4828e0d151a) (w 0x129403b8005063e 0x22e458b837e8027 0x2afc489885912c2 0x1403d8a0f1c1a)) (q (w 0x129405388cf00ee 0x25840b38a8e808b 0xff423a8d1080b3 0x21144f080590696) (w 0x1143f8875f0da6 0x244c3678ed90cb6 0x3834009806b157e 0x1ec50789c50196)))))))) (q (q (q (q (q (q (w 0x29c4678077000a 0x3af411e4045894a 0x1acc0e183cd0066 0xc4c1aa84051632) (w 0x29c16783110ebe 0x11202cc07b141e 0x129402c804598aa 0x1dc0028abf1226)) (q (w 0x7fc73340598026 0x35ea030c84b0f9a 0x18628e80610d82 0x1ac0098059120a) (w 0x2afc00981d480b3 0x1ac0304077800a 0x112030c01309c6 0x16f455f89130026))) (q (q (w 0x16403b8061120a 0x17c2c94005800a 0x3692009c5c10b7e 0x18c43a4045843a) (w 0x2fc403d40599152 0x20d44f0894e80c3 0x200a035c83f0fd2 0xbb431240778482)) (q (w 0xe432686eb08b2 0xe2048c349068e 0x33cc5d283750bae 0x29e20685bd1b16) (w 0x1d2c13183f50045 0xf4c02289aa8047 0x178c0378af30b7a 0xdf405340458be6)))) (q (q (q (w 0x2ee2de8122814f 0x1fa40358c4714a9 0x1bc418640cb907e 0x16ac25a84b8822b) (w 0x346068875e8247 0x4ac26580ed0ebd 0x1bc41cf811481db 0x1ac41888e44826b)) (q (w 0x4d20a0c0730136 0x2e1a09aced1066e 0x391a0a1c4110252 0x60c2f585f11572) (w 0x55635686f10936 0x10e37880430229 0x280c08ac0d30971 0x55e5a38b7d1b72))) (q (q (w 0xf4413b852517e5 0x56c0a987b70062 0xe9441b883d02b2 0x16ac35b846b1596) (w 0x5ec1724031872a 0x58e12386fe82c3 0x1bfa048c0910dd9 0xe620b2c71d02a6)) (q (w 0xe3c2ce4167883e 0x1f2a043c087061e 0x2db20bdc6a50b9a 0xc20b41858b22) (w 0x23ca09bc179026e 0x62e4888179800a 0x143254195860a 0x185c0ca41c39222))))) (q (q (q (q (w 0x77e12d898283b7 0x244c28b856105c1 0x261c4268ee283c3 0x77c0f089250af2) (w 0x271c5fb818f0de2 0x65417f8d350586 0x7540edc1db120a 0x2ce4003844a83ab)) (q (w 0x65412d828103aa 0x41c096400783b6 0x36ac0038e3e820f 0x27c0308d28800f) (w 0x96c14d806d052a 0xccc14682c7000e 0x3b64097891280c3 0x14c48884210002))) (q (q (w 0x2fd4708412d800e 0xc8457781450b8e 0x1acc00686ab025a 0x1c12d81950932) (w 0x37ac04f406180c2 0x53c27c409f84b6 0xd1401c8cbb0a22 0x16fc761809f0642)) (q (w 0x244c00680610b82 0x65424c86b30842 0x14c488800104b6 0x6343644053800e) (w 0x1acc02984c91012 0x654003825b0932 0x133418084d680a7 0xb0c003819500a6)))) (q (q (q (w 0x1e0ca80070af6 0x1f641f08a93167d 0x11dc40f40538932 0x18a2030cb9d07a6) (w 0x21042e1840905ee 0x15f4030409f87c2 0xd3c1ff86c70992 0x27c3e085bd1c6a)) (q (w 0x14c5f583e10672 0x11a438340538de2 0x1714181897880c3 0x14e177805303ae) (w 0x12fc26184cd032d 0x27e029865d0de2 0x38d421b84290c49 0x366a04fc09f025b))) (q (q (w 0xddc25e84d101ce 0x1abc12a897d0c52 0x27c029865d0de2 0x11c17e412d825a) (w 0x197404f812d1082 0xf94444404780a6 0x1a1c59c88a31212 0x1c45c82ff173a)) (q (w 0x16f46d589131222 0x2fac029865d0f8e 0x14479804705e2 0x4c2023c3051222) (w 0x51c3f6405382f2 0xdd401085e8813f 0x2ebc05f865b0b7e 0x11c24c85351012)))))) (q (q (q (q (w 0x4b60ca87a307b2 0xe1c44885bb0989 0x1b442888b3d1ae2 0x215c3f8871b1406) (w 0x2c4a097c24110b2 0x242c444890d013e 0x90409786e1189a 0x71c04fc8a3120a)) (q (w 0x5165f88194825f 0x283c00388b9025e 0x244c09884c905fe 0x6543d18093157e) (w 0x27a097c12d008e 0x22e4097887f10a2 0x2afc48981310992 0x4b402387a30126))) (q (q (w 0x65450782ff028a 0x10cc483409f800e 0x205c303412d921a 0x16a2097c49909a2) (w 0x311401085bf05be 0x1d341684021817e 0x4bc01084c307c6 0x1c24c800d175e)) (q (w 0xbfc5078195008e 0x24140f08906801b 0x244c1708511001a 0x244400080470cb6) (w 0x4b4470400d813e 0x27c0068421120a 0x2fbc48880470126 0x1e2006c305032a)))) (q (q (w 0x138c04f800d0116 0x1a1464988a28043 0x22246238703103a 0x15842348b7f0422) (w 0x283c2ec80071172 0x278442587f10d0e 0x1b4442787e9108a 0x3404589110042)) (w 0xbf85fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136904231067743),(2,16711131221),(3,16711639223),(4,1085497268072210633),(6,1121528264114266220),(9,69823841733316148160954521),(14,126034501655466357584994332),(15,1121528813467631817),(16,9187518983032865005659),(17,2256104348320290904778213977706487876501913833658904838178),(18,138554573168797),(19,8892344074404737130656),(22,229256563482677),(23,1144037462735388731),(24,36574175471427284531486773),(29,7221122197631046799549052969328788),(31,115463631965613179963539496),(32,128651250049080),(33,8117540287063193460898),(34,75264524660127114450092200),(35,16712032443),(36,7822369847941442863256),(37,110513066680473),(38,116011497177239),(39,1067480119575486633),(40,1914091971288031279),(41,16711950548),(43,115461271264321231934726235),(44,8633886957998994792469),(45,140200014946470),(47,873797844385079445),(48,42208100627671939541966452901765021787),(50,299610809352771441897492545570),(51,7600932357313037353111),(52,574471886302535611694217109640),(53,1697926885017354271),(54,855785096552456355),(55,100067035119783),(58,905323592807555193),(59,11437233557519181668374),(60,138553499271261),(61,136904634491092),(62,75264155626139508274430105),(66,123159329726664),(67,69294386878628015919047696437473853499),(68,596756921559801500884354351273),(69,16980582641),(70,873798943896756375),(71,828762947891519640),(72,1148557009375551675),(73,136905305702511),(74,123160269275294),(76,107898658781167084682641433),(77,8301994199407677218969),(78,83566709350441),(79,1121523315909288044),(80,1085497267535339696),(81,70126220865768382243831944),(82,1139547610023534774),(83,2620652018292595425482587960381480611450437784),(84,534854480019306721305537454121),(85,77077323008143366404071577),(87,178675068977170),(89,1752095972680564754),(90,959382731254735001),(92,71031734544270948434296994),(93,140203505025255),(94,1085489020191482032),(95,75264155509015676493504603),(96,1008908583192756275),(98,16980582619),(99,54500619694764619603040166026785554456),(101,7748813913771533134155704107974702),(102,25301958781),(103,1040442027123564713),(104,77077913344487221267660960),(105,25502392365),(106,520002966816134370528725340625680806068270),(108,16711753881),(110,1139543211977023657),(111,1085496716369936540),(112,12483723315),(114,9298226478424239046832),(116,27986313341),(117,544997684500242511),(118,1085491219550085273),(119,29017651170518961221894172),(120,11437233557518980227103),(121,1630372891680661578),(122,210015244001311),(123,8855473099851636269140),(125,1531292598487629901),(127,115463853326510728799469599),(129,126940679326662691903455254),(130,1085495068377850032),(131,1008894837687255191),(132,1711506412973899873),(133,16913350765),(134,75263491484806059574755481),(135,69823509818029108781973671),(136,9187518980838741270680),(138,69293758101699968216993410407305822236),(139,34156213169747981628776489),(142,12986944728738532925465),(144,15704498297),(145,8458710699116307488826641302667292),(152,16711950460),(154,4462664967283202665859325071917204),(155,4036884102509738602490587085209888001314062375),(156,1080956278068961333),(157,1139547610023526586),(158,102266259726501),(159,75264303276673632715579560),(160,1013427026294808729),(161,8892389113148044869793),(164,16980476117),(165,1085496717980688557),(170,1040454123764998313),(171,8458710705773921901488453419016251),(174,72544183009739773833527316),(176,6369404555119620378899130421149735),(177,1787965339506991138),(178,22972025781610655969935378),(179,871607714227388233341081264194),(181,115461787755116711727906910),(182,108210888596555718231138339),(183,1612358492499599401),(185,1612350795918204963),(188,16711843965),(189,544989986441961492),(191,4464553468634677567541),(194,14021110831814080569376),(195,31132533399492327435911186),(197,16913473748),(202,16711844027),(204,1121528264315855017),(206,4132421980222996709406),(209,810733705035440277),(212,752757008528485587979675664392),(213,8855256894083771007033),(215,13577312605488443826249),(216,14295916665),(219,132506654793897),(220,9187564042676424319145),(221,1040444775902650537),(222,132506990485673),(225,9372081033455855255764),(228,106663500767381),(229,71636234397104355530702997),(230,1080992568865448047),(231,31133418933301301740118066),(232,123159530152027),(233,1878132994398232667),(238,139104395993269),(241,132506722107501),(242,1459212463790161989),(244,1657386792661942317),(245,70126220951334574932508825),(247,11476992165),(248,107603696158674020622753828),(249,129207784521901),(250,1121523315103834265),(251,72543813863217157588418616),(252,66499000725603520987332794),(253,4464621033075925188664),(256,1148514673345421465),(257,115463336817676664395079716),(261,4686035998008068759607),(263,10920972421984172711944),(264,210015244501039),(265,75263897371675189018271785),(267,959367338091905177),(268,27808430166954411213266969),(269,824258248953856148),(274,1085491220020011161),(277,623994324019996185969649426634),(279,9371765728147974070329),(280,68727597654101),(282,77078208559974434725077160),(283,14631469139),(287,208922914562173),(303,824257148703932567),(305,13355929156956256428111),(310,107598013890386547947511829),(314,8855473075662380572712),(315,544995484000231449),(316,28186746972),(317,1720444883556589615),(322,15704399981),(327,6752323574330410852500),(328,76775644937549720843518036),(337,1711499812279394362),(342,544964695325745172),(346,131956831289443),(354,102761830983068566870712357),(366,7017953911644213741138536682504218),(369,1770123569155112988),(371,164382223220766),(372,34156213174251582665752649),(377,1144051210657538229),(378,36573142359167619555549221),(380,1603410121479561269),(388,130306356609221),(389,70126220865764532677836962),(397,1603343596663513133),(399,136905372786869),(404,41376886850432118198625917501690798229),(406,104576178997238185388007450),(408,614085967448973810198726082741),(410,9372026982012914884704),(416,9371954916720819519583),(422,14228111443),(427,127007687352483),(431,309519166034514816707819438153),(433,1008908583193346175),(434,1499262),(435,229256563744853),(436,229252805451826),(438,14093884491596361900123),(439,136903694819497),(440,1603350193733214249),(441,129660910084843282132140099),(462,29319919523413264909443097),(465,93695551328666362029875225),(466,66527702081604),(467,139653681111143),(468,8855491114250145751124),(474,1085496718316200105),(480,572017632728301606),(484,13909417057456738754619),(485,15384967409075583623204),(487,2072628),(489,136905372639433),(490,520009945263184042463282894520155323465752),(491,132506252288169),(494,136904298897577),(495,102266796671027),(499,93696437038120666986373161),(509,68312500108465010372034755),(520,1085497267669393584),(526,7221379717263090432829185858117660),(528,2089179),(530,8892389116999288594608),(531,954862088324022309),(537,37783101322573159217193033),(542,1765480878152605755),(543,14056927944257194131529),(544,1657386792527847503),(545,8892389113150460780705),(549,9187564044874708656182),(550,1080987064260730976),(551,125732343947000001010942022),(552,136904701452469),(555,1040445327000658083),(560,12101528036446701166600),(561,12987016787981905911887),(562,13135613073079688339529),(567,1720503709039730750),(568,1040435979809628329),(569,1085491218006483097),(573,927842690590482582),(579,1013431976714698909),(591,69823066997088299727077529),(597,762600988545306953025147281458),(601,544997684567212080),(602,14094924830806597451855),(604,69293758047160790948467864244087668764),(623,614091105568215151004823584920),(636,208922913775708),(637,128651250049116),(638,100063678767145),(639,1387139475112869923),(641,8671014676764122529950),(642,16712007732),(653,1531273906789957709),(661,940872817863784683876928446523),(664,37783396357874051482624025),(665,114859537981652103437107245),(672,4685914399168258334775),(674,100066833408057),(677,123709890928812),(678,139103322218668),(679,1053968765165486118),(681,8892393620047079596201),(683,17114603703),(698,1085468677548400800),(699,4464621025928227135520),(700,107603032030833776471711840),(705,37782916801080430097506354),(708,136903762026520),(714,1860040527677186101),(715,100067638714425),(716,12483739699),(720,1085496718383653069),(732,1531274456545533971),(750,7822320306145646018642),(752,2089050),(753,129208187412646),(759,1040455772226904233),(772,9298240005711365873700),(779,136904298897591),(782,1085494518957596873),(783,123159530414173),(794,195720251088973),(797,3416427),(799,140203505017039),(800,12544200348022960726045),(801,1711436585461522509),(802,208915598811181),(805,9372081028507381694548),(816,138554371817629),(821,9371765736944067092537),(824,8560194570494699405465),(826,1720444884227645487),(828,614085967448973804700899147924),(832,563016479982157853),(840,93095110286502005221842997),(842,1080992568462647392),(869,1121523865665216695),(870,136904768757913),(887,1144030867007455301),(888,14295916706),(889,140202766614686),(891,213859441066002),(892,8892375601800682209456),(893,216058464321554),(894,26374594578),(897,224855362748446),(899,9372081028507381792864),(901,22885146716),(906,3318025),(908,213310356422684),(909,3449141),(910,217708402933788),(912,222656205258780),(913,233103042428978),(914,213860246470686),(915,8744747599968431874196),(916,217708537167902),(917,231453774987314),(920,13208377722364716572713),(925,11363460092572981239833),(928,9298239993616536404052),(929,1080992561818968120),(930,911215751445790204091615789096),(935,855785096552505507),(936,3318049),(937,1085496718383661229),(939,1531274456545517588),(940,3252519),(943,1671349),(944,3481897),(945,12101573072443377524744),(946,3186987),(951,167680623869980),(954,1585320401457225760),(955,990912328639266975),(956,68727597793336),(958,1387139475112665107),(960,3383607),(962,3449143),(969,3416379),(970,8302034753246813823129),(971,3416411),(972,27985420396),(975,229254751731762),(976,3219787),(979,3252549),(981,3187015),(983,3252551),(987,3481929),(988,3514697),(989,1630435021939368010),(994,132506252353717),(995,124259109585058),(1000,3615976219646274117682),(1005,129206710624419),(1007,6789217068525479542932),(1010,92367097372725),(1012,3514721),(1015,544997684499906596),(1016,3449189),(1017,25692699261632521009700884),(1020,229253677752355),(1022,572023680512303195),(1023,4685936919366223913033),(1027,1040440377856123049),(1030,959373385405841557),(1034,1135039063399309484),(1041,3088753),(1042,3481969),(1044,1697910941091815477),(1046,4612194957624632320041),(1056,129206912049330),(1057,29621708125842119395303462),(1060,1720444882952609847),(1064,819754098428944425),(1066,837768498012176421),(1071,131953275027624),(1110,4464494900946519007257),(1125,579425458483194352748829589560),(1137,170982581715006),(1144,11363577186163292930067),(1167,14094393464882962882622),(1184,29622261658783015271735346),(1187,132504977023134),(1189,1148557009375551674),(1190,12987079838376688607257),(1192,544989436484976690),(1194,1878047777616207907),(1195,215509513912350),(1197,31132717844420014532444178),(1198,132506990731433),(1200,1720444884026351671),(1201,139104127639708),(1202,1080992565509857332),(1203,69520835515162494309302425),(1206,25692477869176789232009237),(1207,810731503931039785),(1208,115463853326546462927396895),(1209,2804125800877313556508),(1210,216059135492124),(1215,68727597604893),(1216,14698569890),(1218,93695551328666912121307177),(1219,3481957),(1223,3481959),(1225,272379151208766884959312298022),(1226,8264952076524132671509),(1229,1085497268139466910),(1231,1085494517078352041),(1232,4612231004015783723081),(1233,1630363545428901930),(1235,1085497267669508265),(1236,1080994218401947820),(1238,1630365194897940522),(1240,1121528813467369641),(1241,9187564033328964608153),(1242,7971868490305941762695229778575413),(1243,1603335349118509092),(1245,1387141124581662756),(1246,136905372786904),(1248,544966344794587156),(1250,16712007861),(1252,25503309949),(1254,16711876791),(1255,544996034964029478),(1256,1612347497383387183),(1257,16712007863),(1258,195719982514212),(1259,873798943896707223),(1260,208915598680155),(1262,31132976170904537451110420),(1263,544996034964373574),(1264,3383679),(1265,4686017981958144327735),(1266,4686017992406457630776),(1267,8523323604744403304606),(1268,3416405),(1269,106390158162094171938840649),(1271,1941725),(1274,25703686200),(1275,2072780),(1276,27918278712),(1277,1486237360290619461),(1278,66524144902180),(1279,104465887043734),(1280,1720444883154198590),(1281,3416445),(1283,1085496715363246236),(1284,68727597662264),(1285,16980517077),(1287,16711999657),(1292,122604070314046),(1293,210015244378174),(1294,3449209),(1297,3416421),(1298,572023680512278584),(1299,3416373),(1300,16711876789),(1305,1044962122311065769),(1306,1612358493171146790),(1307,196819494158374),(1309,1612358493171146822),(1312,140200014946454),(1315,11363446581224343371796),(1316,7822239208911122407465),(1322,2877975834164675854366),(1329,69827109306430),(1330,3407993),(1331,3121273),(1335,17114579127),(1337,16980517101),(1340,1612347497383321641),(1344,8560329682332281020552),(1348,32342123319906909152313362),(1349,945824577541351404649922805790),(1350,136905372377257),(1357,1603340847549161545),(1359,207266331328604),(1361,2089143),(1363,195720653922372),(1366,13208332681418425950249),(1367,1711436585126076501),(1368,136902688039081),(1369,1603350193397932105),(1370,1612358492768493606),(1371,13577312605488510935113),(1372,1040455773703495846),(1374,17114448030),(1375,2089185),(1378,195720318378020),(1380,66527702040612),(1382,2089055),(1384,1720444884228071518),(1391,3449191),(1395,12987016787982040137801),(1397,93090424309049696622772249),(1398,4464621025928227291209),(1400,1603340847884443689),(1401,129208187412678),(1403,1612350796187099206),(1405,572023680713678942),(1406,563016481123303480),(1410,68009936495060139323367560),(1411,68727597834332),(1412,1121500773102256288),(1415,8389599339),(1416,2877899259225504448536),(1417,1603343596931948585),(1428,9187487474335128027321),(1432,15705358435),(1433,3984960621472765067305),(1436,16712081577),(1437,2089135),(1438,13135135721761327120452),(1440,100617260621977),(1441,136905372541111),(1442,9298167936026860560442),(1443,208915598680093),(1447,131957302050973),(1448,1414200105942573082),(1450,167680758104094),(1452,14020660531783251165309),(1453,1085495068646252720),(1456,1720444883825385566),(1458,1711436585126076507),(1460,1121523864054464665),(1463,563012083211141200),(1466,563003286044246096),(1468,1144037464950333535),(1469,129208120033446),(1470,1720444883153936415),(1471,1720444883153903647),(1472,8523224525002509721750),(1474,11363446580124630523949),(1475,132507057873052),(1477,74961702850860255914098888),(1478,1720475121737383995),(1481,8855473066866287550488),(1482,122608030015637),(1484,13135225823437870047300),(1485,8633760840166997958697),(1486,139654890127590),(1487,13577366650333441122352),(1488,1085494518957547718),(1490,8670987650768714547362),(1491,1085496717980811420),(1495,127007687401635),(1496,819747501359702073),(1498,34155733437280435375947804),(1501,72544183090872744565268586),(1503,139653010899039),(1507,1884259),(1508,2089119),(1510,98967321780281),(1511,1878060421999927332),(1512,126458065084500),(1514,15385620501941931622450),(1517,13020618931),(1519,1878054926186668085),(1524,16980467932),(1525,16980467925),(1526,136904701649097),(1527,136904701550793),(1528,16711852185),(1530,136903493345433),(1531,136905372786872),(1532,4169446090902021226537),(1534,206716306628649),(1535,38386272807148185243189276),(1536,1139527817135734856),(1539,13208440772759499759657),(1541,12986944728738533318729),(1543,104465887043750),(1545,1878059874593038386),(1546,132506990543021),(1549,218259165700130),(1552,213860716535842),(1554,14093884491596093153335),(1556,990909030104334357),(1557,8855473106448706035808),(1558,14093884491596361588791),(1559,216059739791394),(1566,11363577187812761837597),(1570,13624737989),(1573,11274723365),(1574,1917027),(1575,1603340846676647972),(1579,4464526443736432287763),(1580,136904701452471),(1581,164712784203381060304669810682378391371804),(1586,93700237360177264957308984),(1588,1477227411921223688),(1590,8855473082259450224692),(1591,128654940856372),(1592,752757008528485589079187308552),(1593,1711436585461620813),(1595,4169446102448839639090),(1597,1878059875398467634),(1599,1720444884228071486),(1601,16980467937),(1605,1720444884227596335),(1606,1720444884227678255),(1609,1603350194001715241),(1610,1468225710895726663),(1616,1342104577746755623),(1625,12544222869319833788441),(1628,195720250826797),(1632,3136257265096450080786),(1634,1139543212648317130),(1635,13135613063733839470612),(1636,26106159122),(1639,4464598508477295796265),(1642,15385147558010427162674),(1644,115463853326510728799469615),(1645,8389599340),(1646,544994935116832809),(1647,1720444884227989583),(1649,66527030820914),(1651,563016481458888789),(1652,544994384287301682),(1658,229256563843149),(1659,14021128846211247677481),(1663,3136320334183736295454),(1667,130300517490744),(1670,1531292598890307604),(1673,69520023853916902279889046),(1675,136904298897592),(1677,195717969240100),(1679,8707921659766498508972),(1681,11363446580123690835993),(1682,1720444882751307807),(1683,208915598630941),(1684,10403119255),(1688,855784545857093782),(1689,1387139475112747028),(1690,127006143865001),(1691,72846304040963891955007624),(1692,2804202359321729925138),(1695,66527634800690),(1696,130305551278274),(1703,8892344075504718618825),(1704,4464553468634677575730),(1706,139104395993275),(1710,138553499222109),(1713,136905372393641),(1714,132506990739625),(1715,23576045938032805247467550),(1720,27985420395),(1724,1603350193397997645),(1728,195721459228708),(1729,66527030706212),(1732,66528037658660),(1734,1040435979809603753),(1736,208915598581789),(1737,837759151493054619),(1738,94569275646117),(1741,878300893853974677),(1744,1720571878760570927),(1748,11437233557519181594646),(1749,2089147),(1752,208915598680141),(1756,1720444883556900943),(1759,11437553315291949621286),(1764,1080988168939872365),(1777,102265051635863),(1778,1080966173539803194),(1780,837761893560393765),(1781,8523251547150365376687),(1790,1044962122311065775),(1792,855784546461147305),(1800,107212988154007),(1809,12080947362),(1812,1139543212648120490),(1814,1085494517682479270),(1815,1387139475112869933),(1818,1671355),(1819,1531956),(1820,1532030),(1821,25503285373),(1823,1532028),(1824,13020602547),(1825,16980287594),(1829,8560329705973458854046),(1833,13825990839),(1835,1040432131183288470),(1849,13245257700263278166058),(1851,138552223940788),(1859,136904298897589),(1860,195729177788484),(1861,229264282435652),(1864,66527634685988),(1889,986394983572717723),(1890,14094393464882962882654),(1893,126452360945775),(1897,138554573144173),(1900,15704498285),(1905,208923317321853),(1906,102265185853589),(1913,824258248886730900),(1917,13691740332),(1923,132506990543023),(1924,128656149364835),(1930,1144037463138140328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c4528c931119 0x283c05f808b1222 0x1fc46d58913013e 0x244401086d11096) (w 0x11c17f800d0116 0x2fe1ac8bf68043 0x1a8437c84530615 0x283c00383d3017e)) (q (w 0x65424c8baf0be6 0x3404f8021120a 0x3476c8e3e801b 0x184489400d808e) (w 0x24c4888ed9001a 0xb9c0e24021808e 0x27e27787ba80c3 0x8601081991209))) (q (q (w 0x263c4858c071111 0x9040238b310e46 0x2afc48980071172 0x2a205fc00d1c6e) (w 0x2fc2468889074e 0x2afc02380071172 0x242471b80530992 0xf744794053801a)) (q (w 0x14e098800500a6 0xc1459c8dab0041 0x38e2010c053008e 0x242444481710a9e) (w 0x8418289110002 0x22e4023800d00a6 0x3c6384007800e 0xebc392886d0eda)))) (q (q (q (w 0x274439880fd17e2 0x1fec6d48985155a 0xb414f875d0f06 0x5c400388cf0492) (w 0x54460d400d8b66 0x1d745118c7b1b02 0x1c467824918e2 0x19941af402182e2)) (q (w 0x11843dc880a808f 0x1db4010405384c6 0x40a010c7250e52 0xc8c05b82890f0a) (w 0x2a6124811b0102 0x70433d8e7314f1 0x3b6402980a90042 0x21b4152800f008e))) (q (q (w 0x16cc00688a3021a 0x233c140890b11c2 0x145c0b8819b000e 0x2afc4838421120a) (w 0x2fc418a8850801b 0x24c37683211196 0x1c00689110116 0x422006c19b0502)) (q (w 0x2b9c3f180219406 0x177a023c907121a 0x79c5e3819d041e 0x1d844c781a7034a) (w 0xc8421d8c650f0e 0x1a1c5e486ed157a 0xa9400780a9008e 0x21b44708079120e))))) (q (q (q (q (w 0x2afc1408beb17e2 0x1c4678421120a 0x2b3400681710336 0x61c03f8286801b) (w 0x306c63d8c770f06 0x264c0bb81750e52 0xc5419088a30542 0x157c2b189110dda)) (q (w 0x108448282490002 0x241c4858007119e 0x11e4868093157e 0xfd41c583731001) (w 0x61c4ad8af7092a 0x5dc2d9807f0102 0x1cec4b9405382ea 0xc541f881bf1146))) (q (q (w 0x4243dd89ad0d1a 0x280c513863b104a 0x108448287830f0e 0x2afc4838007119e) (w 0x242c486862d0126 0xfcc31d844e8153 0x204029818704c6 0x5d4054828700fe)) (q (w 0x2414124899302ee 0x24c00388cf0842 0x18b455f890708d6 0x11e023890b121a) (w 0x11a029c4331221 0xc5419088a30542 0x21b431680530dda 0x242c210890517e2)))) (q (q (q (w 0x24340498abf120e 0x3447088891672 0x4242ae843e808f 0x24345f586eb00f2) (w 0x2afc48388e10842 0x3444481b9008e 0x1c78a400d957e 0x1f7c1948d12808f)) (q (w 0x7d403e405384a6 0x1ddc053407d97ea 0x4a03fc40d0932 0x145427a40138d5e) (w 0x150445c408185ba 0x2a618d8bb4814f 0x390a05bc00d1211 0x20b404c89111626))) (q (q (w 0x2224484817102b2 0xa74451890d10da 0x1b1c45c836f17de 0x233c4e68bf11452) (w 0x26626683d3000e 0x238205fc131005d 0x2f442a040998132 0x7c4888bbf000a)) (q (w 0x244c00388cf0116 0x233a00fc07b046e 0x8dc4898007014e 0x2945e3807b177e) (w 0x7e45c801f0386 0x2fb45078451005d 0x26400f8007119e 0x2965a182f2803f)))))) (q (q (q (q (q (w 0xb0c14a81071611 0x70c36780be814f 0x29400388cf0bfe 0x1b2c01740bf98b2) (w 0x29400388cf017e 0x7e04c801f1562 0x144443682191111 0xb642828be911e6)) (q (w 0xd340bc89110d8a 0x18c0ae40a58dba 0xb6405288f310da 0x244404586c5053a) (w 0x1c467824902f2 0xb6c5b440a58a0a 0x74410c40a5814a 0x23cc210890510da))) (q (q (w 0x228c55f86dd069a 0x29430280d91112 0x62a052c099003e 0x26405280bf862a) (w 0x26455188b88133 0x1f4200fc8e1003e 0x2f1c00f89050a26 0x228c00388cf0486)) (q (w 0x2660028131120e 0xc9415082d918c9 0x132443688b90d8e 0x244c4798bf10c2e) (w 0x4c40168783157e 0x228c04c8007119e 0x11ac5ba40a5920e 0x145c2b0801f121a)))) (q (q (q (w 0xba06cc0a5120a 0x233c48880d91ac6 0x1b740528585000e 0x24340d7890a81b3) (w 0x1584762885b104a 0x22c5f58093120a 0x36407ec01f014a 0x3f4105891081b3)) (q (w 0x1c46780d91172 0x22e2052c0a5120a 0x244c00f83c5016e 0x2944898aa3014a) (w 0x1df439d8164814b 0x288c5138bcf1972 0x26405288f281b3 0x10840628b9c8133))) (q (q (w 0x1c0fc40a58132 0x1ec24c801f078a 0x132401740fd8132 0x2ce42108007119e) (w 0x40e04c807b014a 0x40c07e8535005d 0x1ec59c8007119e 0x1ee04c8421014a)) (q (w 0x233c488882d1145 0x45c4854099800e 0x4ec04989071146 0xf14003809917d6) (w 0x2dd204cc889003e 0x244c21089050a2e 0x1c48883630002 0x27604e8964814b))))) (q (q (q (q (w 0x2adc4b282ab0b11 0x24c00f87e7104a 0x40e42f836081fb 0x216c412809d156d) (w 0x2fac48980930dce 0xa6204ec01f17e2 0xcc0c88deb04be 0x46404e83210206)) (q (w 0x2a8c5df80fd0b1e 0x2fc4363888910a2 0x11ac05280c517d6 0x26414e801f00f6) (w 0x2294109888c813b 0xa7468b8099013a 0x26ea04cc90d0132 0x1b4c425871b1896))) (q (q (w 0x2fdc14e8007119e 0x17cc4e980451db2 0x264045891100f6 0x11603d8a0f1146) (w 0x261c2f181f111f5 0x1a440d2877b02d2 0xb43ae83c5084e 0x22841558007119e)) (q (w 0x7c4d88887001e 0x1ec2f986cd10d6 0x1140458911000a 0x2fdc59489bc800b) (w 0x1ec022801f078a 0x2fe447d4005800a 0x3c244a088a1110e 0x1c1ef8905120e)))) (q (q (q (w 0x1084087890d046e 0xd0c379845b1546 0x283c022801f0dda 0x2dec03d86eb000a) (w 0xd0c08786f308b6 0x283c21080450dda 0x1603d86eb1546 0x1ec0028a0f008d)) (q (w 0x4c40228178800b 0x1fa44a64005800a 0x25d4372895710ba 0x1c4678b470a56) (w 0x1b9408e8bfe808b 0x211442789e10fd2 0x2acc1b8816f008a 0x1ffc13c87f115be))) (q (q (w 0x11e05f8004808b 0x2a8c45c831f016d 0x11c00f83c5000a 0x1bdc1d68a3680f7) (w 0x944047871902d2 0x14c1b88ab3049e 0x22e43f88adf0e56 0x2f1c2a08279073a)) (q (w 0x241c03c85891112 0x26cc5468007119e 0x2444000801f078a 0x24145148e870116) (w 0xb3c18f807b1226 0xc7c4848047000a 0x1144444053800a 0x242448380790b12))))))) (q (q (q (q (q (q (w 0x1ec48980530d4a 0x7c00388cf120a 0x2444000831f151a 0x28a40238e870116) (w 0x4fc2254045800a 0xc7c54680471172 0x1140458911000a 0x447183a280a7)) (q (w 0x14743808b1222 0x1c4678053064a 0x11421080471226 0x144d9886d0d52) (w 0x2224023801f078a 0x242203cc005151a 0x210a03dc005063e 0xc9418f82a5178e))) (q (q (w 0x140038913119e 0x5c403c80450842 0x21b2022c05300f6 0x7c1e280051366) (w 0x1144444053808e 0x1160028a8d00a6 0x2442029c3150009 0x140238e870002)) (q (w 0x40628bbe8003 0x600280471d0e 0x176402980451739 0x6b418980a680f3) (w 0x222402d8253067e 0x1e44e2800d1172 0x11c743801f078a 0x3604b85d9000a)))) (q (q (q (w 0x11c00685891451 0x2714002400d800a 0x1764006819b0c16 0x36022801f078a) (w 0x62ae86eb0001 0x2dba006c00d1211 0x11ac21089130cce 0x314488863d003e)) (q (w 0x103411540799216 0x1acc1ab8e4100fe 0x3403e80790b7a 0x140238499000e) (w 0x11448680c5008a 0x140238e87120e 0x11c743890680f3 0xba4486407b800a))) (q (q (w 0x14c4888ed30a2e 0x24c03c89050002 0x14e00f807b008a 0x1f412981110f8d) (w 0x14c00685bd000a 0x27ac486407b808e 0x1e4482801f120e 0x1b9442e87e91222)) (q (w 0x400388cf064a 0x14c5f580051d0e 0x1ec45c8045008e 0x244c50782348003) (w 0x11400680530002 0x243c000c005008e 0x1e00a8068800b 0x1bac31f8bc90129))))) (q (q (q (q (w 0x280c4ec400d957e 0x7e35b8015906e 0x241c21089051222 0x2444a54045957e) (w 0x11c022890e808f 0x430640458002 0x14e000860e808f 0x1382034c00111fd)) (q (w 0x44a240798002 0x1f600084da80f7 0xcc203fc0011715 0x426f408b8002) (w 0x600086788123 0x28cc1c086af0111 0x2412049c5f7133e 0x142c48240998a1e))) (q (q (w 0x2962838904813b 0x11ea053c5970009 0xcec70040b7856e 0x31635b807a817f) (w 0x1a203dc60900f5 0x2f6c04440698e82 0x3f616089668113 0x2aa081c5f503d5)) (q (w 0x1b3c5ac40ab84a6 0xe001816c820f 0x241205ec42f0179 0x2604482410d8932) (w 0x4462028904821f 0x241208bc40d1209 0x14d448241198816 0x47629b89048237)))) (q (q (q (w 0x2412096c5391209 0x15bc482412f8a76 0x4ee2b989048263 0x241209fc5431209) (w 0x14fc48241458802 0x3260648904828f 0x2412061c0c31209 0x101c482414f8a7a)) (q (w 0x576761890482a3 0x24120b2c5091209 0x138c20741698a1a 0x5be35384aa82db) (w 0x8a20b8c24509fd 0x46c052403f807e 0x17040c785ea82eb 0x233c016887a82f3))) (q (q (w 0x147454f4187855e 0x5cc381418b8d6e 0xec43d687b10df6 0x194c22c816c82e7) (w 0x64c31186290016 0x2e04009400b80de 0x16fc12982bb13ae 0x13414b406f8b82)) (q (w 0x2e540b4404d811e 0x4fc4fb416d814a 0x286c4ab413f8db6 0x6461f780a4831b) (w 0x168a030c20900c1 0x6a20c9c47d0262 0x34c20cacd230ede 0x4bc01541978312)))))) (q (q (q (q (q (w 0xabc436412f823a 0x15342d34199800a 0x8e0288022833b 0x56c3cb863b104a) (w 0xe9441b883d02a6 0x5ca028c6b71b12 0x124c2248567131e 0x338c57d883d0922)) (q (w 0x5ce33686b713be 0x337c5be8c8d1621 0x322c5aa803e834b 0x159436f868f03d2) (w 0x28642d1403f8ace 0x46409880a4834f 0x6b6097810f0353 0x2ada0d7c1190c41))) (q (q (w 0x6ba0dcc6b71046 0x44471a41af8b7a 0x7062de8621037f 0xf020e1c1110c41) (w 0x5de195868302ee 0x71608b85c30c41 0x30c0e28a0702b9 0x71628e858282bb)) (q (w 0x6cc0da86030031 0x47608e875e8367 0x24320dac1190149 0x29408881c788de) (w 0x51c4fb86e50aba 0x1b6a0e8ca01021a 0x132c095819d0862 0x7dc491419d8aa2)))) (q (q (q (w 0x75e12189c083ab 0x23a0edc5611449 0x60404741df831e 0x78637880b5011f) (w 0x425f83791a81 0x2804483400180f2 0x1b842b0890683cf 0x8c44941e993ea)) (q (w 0x26b2011c825111e 0x2d3c0e5406180c2 0x72c07389628397 0x4440ae816881cf) (w 0x170c20186208397 0x7b6622816c83d7 0x2e63ed80b90d65 0x7c6485828500a1))) (q (q (w 0x59c24b8153015d 0x3a243cf8d891826 0x24345118c4d1216 0x14602888e6815f) (w 0x2dec0c180530bd1 0x2e605c880682cf 0x1820b1c24502c5 0x31fc33384410202)) (q (w 0x123c28d406195a2 0x7d609d80388307 0x20944f08cb900c1 0x20d4511863b0ff2) (w 0x24320fbc837107a 0x16f42f741f9850a 0x32409d816483ff 0x81e2d688fa8193))))) (q (q (q (q (w 0x1902104ccd91515 0x1c62105c48f0a3e 0x82c0c1820f9972 0x1d9465089a28307) (w 0x60c1238ab51512 0x25544c78cb90416 0x288c4f4863b0f3e 0x123c35e8837107a)) (q (w 0x82c66042138cee 0x288c4f48cb90baa 0x33a441b8245048e 0x56424785ad0d7a) (w 0x330416285d4842b 0xdb44524219848e 0x27ec079421d9152 0x87e31d8a23154e))) (q (q (w 0xa0c106824314a9 0x159c2b286e302e6 0x28d441a89e10b56 0xc435b883d131e) (w 0x83e31a820e8443 0x1eac61089b70005 0x20dc51187191a72 0x124c248883d131e)) (q (w 0x12c41358e908447 0x30843cf82471982 0x32e44f485ad12aa 0x338a107ca23041e) (w 0x20dc6dc895519fe 0x16ac35d883513c2 0x25b40bd82728453 0x13ac0b8808082f7)))) (q (q (q (w 0x83a040c4e509da 0x1da115c9e90416 0x1de39b89570106 0x20e2b180f10b19) (w 0x1c9a078c6fb00ee 0x7f44d489f702da 0xc14641810d027e 0x30b445c41fd8a92)) (q (w 0x244c35f883513c2 0x243448580a7119e 0x8b61828c83062a 0x4e45dd8de91b11) (w 0x366c5ed8e568273 0x23c37884c30346 0xafc41b8e8b070e 0x27dc18b8319033a))) (q (q (w 0xc1464188a30272 0x243418a822d0a92 0x242a09cc9130d6e 0x18ec4f086e1013e) (w 0x90c41b883519c6 0x228c0e688cf0d6e 0xc5409c89131662 0x27e0fe8c83060a)) (q (w 0x90409ccc4d19c5 0x23ca0d1c48f033b 0x173c13741fd891e 0x7de31681f6845b) (w 0x90c0fb830511a9 0x15740c841398272 0x3ce4858ad101e6 0x4e435b4191891a)))))))) (q (q (q (q (q (q (q (w 0x278445181910273 0x1adc41b88350c76 0x320c0968315121a 0x7f409c88a2825b) (w 0x27c18a890d025a 0x9c204fc9131906 0x25bc444405d80ba 0xcd436f8ae6825b)) (q (w 0x14440a381e903ce 0xc940e84139813e 0x2bc12088b88323 0x22e40c888ce815f) (w 0x265413b8cc68323 0x288c43888e5114a 0x79e35b883713d2 0x8820f4c1170131))) (q (q (w 0x235c44e88d30cda 0x924192816083ef 0x241a0b0cc251b7e 0x17437e4221813e) (w 0x9044aa8c2f19c6 0x4cc030405d944e 0x229465c89ad158a 0x18649183350d2a)) (q (w 0x642099c22b1181 0x29c35c883513c2 0x64604f8305120e 0x58444e805d1199) (w 0x3fc4ab87290eb2 0x27843c98cdf0cea 0x1ae441b88350f02 0xf7c48381910336)))) (q (q (q (w 0x17604f8305014e 0xbc42a89fd1139 0x17604f830500ba 0x255462d815b1375) (w 0x30f46468b7d19be 0x174459889b116e 0x278451389070322 0x29c35c8837106a)) (q (w 0x83a02ec09f060a 0xc5402e4161987a 0x16f405c405d921a 0x2f6c70880330d62) (w 0x2a2019cd8d032e 0x228c01f89090e76 0x20f44128ecb144a 0x2df441b8a23144e))) (q (q (w 0x1ae441a89e1191a 0xcc0cd88cf10da 0x744190830500ba 0x88435c883513c2) (w 0xce182809f1e2a 0xcc054c1991145 0xda420c80d88067 0x1ae40ea81fb106e)) (q (w 0x234445280c1055e 0x248c43883350d2a 0x12f41c38e8a8173 0x33c47080790272) (w 0x20dc02e8d8d0d62 0x744190883f0fd2 0x2e435c883513c2 0x30604f83050066))))) (q (q (q (q (w 0x15c5bc814701e5 0x18ec4f080c11d8a 0x2e435c8837106a 0x2a404f83050066) (w 0xbc42a87ee8153 0xcc054812d1776 0x359a019c09f060a 0x2bec25a820d0202)) (q (w 0x30ac2d589e5139e 0x25540f381ff1242 0x21c445288f7055e 0x20f44c788370502) (w 0x66c35b883513c2 0x18c15781d68153 0x233c479886d0173 0x75a060cd351146))) (q (q (w 0x3dc467887300c6 0x3043708afb18da 0x36635b883513c2 0x36463682af10e5) (w 0x278406086e115f6 0x8a206cc6b7106a 0x21b40708c8d055e 0x233c451890911e6)) (q (w 0x278406080d90ace 0x2a605486b7106a 0x2a2060c1f71199 0x27c02e8033060a) (w 0x21ac15788a08153 0x22744568aea81b3 0x2154148888310ce 0x3860178305025a)))) (q (q (q (w 0x1adc41b8a270152 0x582054c09f0066 0x229447b8061055e 0x289c511892310e2) (w 0x20f441288370c76 0x18635b883513c2 0x23ec1d481db043d 0x22a410e821e81e7)) (q (w 0x2e410788748203 0x20dc51380f3187a 0x337c64689570f42 0x1adc41a89e116fa) (w 0x21d40c1821e8173 0x40405c80d9055e 0x2df44ab87250f42 0x34d466f88cf191a))) (q (q (w 0x278441b89e91446 0x40206cc6b7106a 0x30421e80b90f42 0x3b1448f8cdf106e) (w 0x17403080d9060a 0x1adc41a89e10152 0x21d205cc09f0066 0x1e84080821f055e)) (q (w 0x247c05c88cf087a 0x36402b830519be 0x20d44f0883700ba 0xcc05480610d6e) (w 0x20dc51380e1013e 0xce04f80330d6e 0x238202bc305119d 0x1c4400888f30ec6)))))) (q (q (q (q (q (w 0x32345be8cdf0e4a 0x20f441a87b713c2 0x66c04b81ff0d6e 0x1d1464a8bde80c3) (w 0x23e45e886e11476 0x263c412883701ee 0x1ebc392876d107a 0x337c6468b7d0e52)) (q (w 0x2a6450883513c2 0x228c121803102e5 0x1adc0548909178e 0x15c01780610336) (w 0x17404f822117d6 0x36c0d240318066 0x11ac01f857715da 0xc846c680cf11c2))) (q (q (w 0x278441e88250336 0x27840e386b7106a 0xfe04b86b7106a 0x1efc48581371469) (w 0x1ca438189090eb2 0x27846468b7d19be 0x20f441a863b131e 0x2cc435b87fd106e)) (q (w 0xbc0cd803f039a 0x174140809f00ae 0xc5411080310066 0xc6729849e805f) (w 0xbe489802f1219 0x34fc24b808101e1 0x1e5c51382411826 0x18b456281531972)))) (q (q (q (w 0x2c2019c0eb1446 0xfe166812700e2 0x40aa80e70979 0x1e44708ae70a22) (w 0x1fa4375855d0292 0x2afc48386bb107e 0x2ba000c0a7005e 0x15742528001078a)) (q (w 0x20fc3f488370dd6 0x17845f589070d76 0x29c01788a3157e 0x25cc1ef8b848003) (w 0x12cc28c8205060a 0x11ac57381b91816 0x20fc3f48837144e 0x22d202bc0a70d76))) (q (q (w 0x178402b8c010066 0x1e0441b81490c56 0x1aec41f87e9106a 0xce053802f1146) (w 0xcc2fe84cf000d 0x241c000809705ae 0x66c55f86eb0aba 0x2b3402b4001805e)) (q (w 0x3002003c8a30bc2 0x228c00384a500a2 0xbc2f081490c56 0xf140f889088067) (w 0x228c2f089070066 0x2fac00084a50336 0x12346144033805e 0x27e4513879f04e2))))) (q (q (q (q (w 0xcc2a489f7086a 0x41828b3107be 0x29c451814917d6 0x116c0b38ba48003) (w 0xc145e485fd0072 0x1bac59d80bb0b7a 0x67409988b68067 0xd3401986bb106e)) (q (w 0xbc45185e10dba 0x5fa019c001014e 0x22f447b89210b56 0x14601788a30bc2) (w 0x20c48489b500ed 0x144c2318c571966 0x2f544f48a231172 0x1b741a6830507be))) (q (q (w 0x1fa405388a30bc2 0x20dc41a8781107e 0xbc02880a70d72 0xcc0178abf00a3) (w 0x2542000c90d0002 0xbc36e8beb069a 0xbc55180008067 0x2c55c80388003)) (q (w 0x2cec2f085bd1792 0x288c17c400b8dd6 0x1f9435e890d106e 0xbc45180010016) (w 0xf7c15a80328017 0x1f945f5830500a2 0xce00588a30002 0x54c44880070045)))) (q (q (q (w 0x2b2459e8cdd02b6 0x18ac2528b310bc2 0x1e5c41e80510292 0x288c2bc800b0c76) (w 0x228c3f286bd106e 0x1e0008033005e 0x24bc0a4862b1665 0x24dc10a88fd0482)) (q (w 0xcc00388c31126 0x43f285e10016 0xbc55f802f1146 0xc54000c02f1546) (w 0x2e326895c800f 0x234a011ca73027d 0x123c2ca8213060a 0x73a017c6bd106a))) (q (q (w 0x1c0024033891e 0x1ff202bca0b00a3 0x17636e8907074e 0x171405f831703b1) (w 0x2146628e290d5e 0xc1411d869f037a 0x1860288c830c9a 0x27dc32b81050db5)) (q (w 0x18402e800480e3 0x1c202ec0510046 0x2422038c23b0bee 0x176028807100ba) (w 0xbc4ee87ed04d9 0x233c47083cf0b2a 0x7f459883051216 0x17406e802311e6))))))) (q (q (q (q (q (q (w 0x14030805100e2 0x144038890900ae 0x159c0bb8228805f 0x22e445188f313c6) (w 0xc141ef88cf120e 0x14418a80a71416 0x15e6418005005e 0x15c028800b1211)) (q (w 0x15e62689508017 0x228a02ec02300a1 0x1aec45c8c4d1052 0x29c02e8a0b03fa) (w 0xbc0028051062a 0xbe1b2800b8016 0x282c02281a311e5 0x244c45c88a30bc2))) (q (q (w 0x1440178315000a 0xbe78a800b8016 0x2a8c017405d860a 0x15a017c315060a) (w 0x174182804507be 0x401780a703fa 0x22240ac83ca805f 0x4017802280af)) (q (w 0xbe00280011416 0xba02ec5b91981 0x90c116402f862a 0x8542ea85d3119a) (w 0x288c51388a302b2 0x2f342d686bf106e 0x31346a840618016 0x22a446a87e50486)))) (q (q (q (w 0x3554005806111f6 0x8c0058889005e 0x1440178c83000a 0x2c50580008017) (w 0x7740034001800a 0x60028001005e 0x4ec092812f0121 0x225c01c8239042a)) (q (w 0x3b640048f070d46 0x424285f50c56 0x9141238cc0800f 0x2222004c9510a62) (w 0xf5c00385ad199e 0x333c35382ac800f 0x24ec44880591db2 0x41eb812d000e))) (q (q (w 0x24043198cce800f 0x1c44388fb040e 0x41eb812d1146 0x8ec2fb8a80800f) (w 0x3b6409687788017 0x1c00c800b1222 0xd6414a40078002 0x63c2818bdb011a)) (q (w 0x37f43508e53076e 0x121430e8ba10bc6 0x1772005c5bd0bea 0x4b435b883700ae) (w 0x33dc00781948033 0x21ac21388df01a6 0x1d844518019110e 0x20f45118a03144e))))) (q (q (q (q (w 0x2c48886b7106e 0x1a1c00383b5025a 0xafc04940078002 0x1e00380048017) (w 0x22007c0011221 0x34cc61084b102de 0x20dc51389e900c6 0x29c3bc40098d76)) (q (w 0x7d2011c00f1db2 0x4bc09484870326 0x16843a982330056 0x16f42fa848516b6) (w 0x18ac66388e0805f 0x3434017801912ba 0x1aec41b89e91446 0x3c4368063014e))) (q (q (w 0x23cc45180070046 0x31bc54d4007800a 0x6600088af1db2 0x892004c0090e31) (w 0x6427c889f0a22 0x22bc41b8a231406 0x1e00386b70002 0x2e053800b0fc9)) (q (w 0x20da00cc041001d 0x62011c6bb06ce 0xba003c0070016 0x228c003800b0046) (w 0x346c4b64007801e 0x222447081590fe6 0x288c02b895501f6 0x20dc50180d313d2)))) (q (q (q (w 0x341c4ae40238d76 0x3c451800b0046 0x33040594007800e 0x364467b88f10e32) (w 0x280c513895501a6 0x5645fe88371446 0x1400388f28017 0x330417a8d82800f)) (q (w 0x1c646108ce3048e 0x34c511897f1af2 0x8e35b88371406 0x3ec66a800910e5) (w 0x8c35286a70b56 0x34c4f4897f12aa 0x66435b88371406 0x264518007001e))) (q (q (w 0x1f9411289ef134d 0x1461eb888e805f 0x2c02885ab0045 0x2e35c883712aa) (w 0x1afc41b89550045 0x1c005800e80a3 0x264518009005e 0x8c3fc841d11c1)) (q (w 0x20f451189e90f6e 0x16ac35b897f106e 0x24005c00f1212 0x572003c0071146) (w 0x23ca004c0c3170e 0x364410c4007800e 0x280c4aa879f01a6 0x12011ca2313d2)))))) (q (q (q (q (q (w 0x8c4884007800e 0x1aec41b86a90d4e 0x15e451802f8002 0x1662d780fb02f5) (w 0x1b4427c862b0381 0x1e7c6ae88cf091e 0x162030c0011406 0x18402cc6a50b62)) (q (w 0x15c007802d01a6 0x20dc4f48a03144e 0x15e00388a30d76 0x30843ba85290e31) (w 0x38bc2b380f500d6 0x368401782290f3e 0x24cc49485ab12aa 0x263c41b8a271292))) (q (q (w 0x1fa441a89e1107a 0xbe00086bb107e 0x20dc35386a90045 0x16402840238d76) (w 0xbc028c0d30046 0x20dc4f48a03144e 0x174256402f8d76 0x27a43fc8cb90416)) (q (w 0x1afc28988371446 0x424789291276 0x1784022802300b3 0x2cc402c8ed9038a) (w 0x15c01785e1008a 0x8e47980071146 0xbe2f785bf0111 0x149c134870b0ead)))) (q (q (q (w 0x19246dc84b880af 0x1ac00e898f13c2 0x25fc41b883d106a 0x241c29389090d6e) (w 0x29c3f2829d005e 0x7601180071146 0x15c2d5834d19c5 0x3c00e892b126a)) (q (w 0x29c45187e5005e 0x1e0038023053a 0x21ec00ecb0f10e9 0xcfc0368e230ce2) (w 0x180c11d8007008a 0xa7445187e5055e 0x23cc0008023014e 0x289c5018050800f))) (q (q (w 0x3c35d883713d2 0x115437540239146 0x17dc11d86f90d42 0x1f94049800a805f) (w 0x29c14e80071146 0x1e00288f30046 0x3c0168de50f31 0x1f9469a86b7106e)) (q (w 0x228c0038023014e 0x40038b9d0017 0x155c0534023957e 0x8e01188f280a3) (w 0x22bc4528ce71155 0x2c47940578002 0x8601088368017 0x8c0058929018a))))) (q (q (q (q (w 0x2e7202cc001000e 0x194226405d8002 0x280c3fc80d30da2 0x1784247851d14ca) (w 0x8c02b805900ba 0x1a202bc0070016 0x240432585e10a2e 0x8c005805711ee)) (q (w 0x1e0028001000e 0x822005c63d0ef1 0x3bea011c32501fe 0x58c1374057884a) (w 0x84406540599a36 0x5c40be40619402 0x56410182270342 0x289c0ac89fd00c7))) (q (q (w 0x20d44f0883d0ec2 0x191c39087710eb6 0x1ae441b8a031a4e 0x176400788890c92) (w 0xcb451240659146 0x291c4ab803d0ad2 0x80c3528cc912e2 0x289c0ac8cdd00c6)) (q (w 0x278441e87610f2e 0x1c644ba88350f02 0x34c39087710eb6 0x1ae441b85211406) (w 0x17644448afd0a46 0xf64518065001e 0x1c74513815900b1 0x280c67b80d31a4e)))) (q (q (q (w 0x16635c88371446 0x359201ec03d1225 0x15a031c5f70c56 0x242c46785bd0296) (w 0x35c448685f70476 0x228c01e8837005a 0x233a01ec6b9001e 0x1b4c3158ed90382)) (q (w 0x1aec41b8a03005a 0xf601e88a3001e 0xf402bc00b001d 0x24340228e3a807b) (w 0xf435c88371406 0xe201ec057001e 0x353c01381310886 0x233c086811b0192))) (q (q (w 0x1a6c0988946804f 0x15e064815d02ca 0x79407c8c1b09ed 0x1eac3d386e50006) (w 0x48c38c871d0ad6 0x12941e280271a4e 0x280c069802d0f2e 0x288c0ac89d519ea)) (q (w 0x16408d80568007 0x233c001804711c2 0xb4578862b0362 0x27845118909131e) (w 0x1ae441b883d106a 0x2e7401e80071112 0xf400780191146 0x2422001c9130002))))))))) (q (q (q (q (q (q (q (q (w 0x6fc0b44027807a 0x349202bc009008f 0x12d467a84b917fe 0x16650180d30b56) (w 0x20f44c788370d02 0x19635c883513c2 0x22e415f814306c1 0x1b94190823b119e)) (q (w 0x349c25c856b12e2 0x12d43c080651146 0x20d44f0883d131e 0x1ae441b8a0301a6) (w 0x15c467406b8b56 0x43408d88a3005a 0x1c35c883700d6 0x9c00c8003001e))) (q (q (w 0x2afc01e805d1226 0x66005890c8007 0xa040658511008d 0x233c004883513c2) (w 0x145c086890b1172 0x27845b086e50196 0x193c0e54009906a 0x2dfc0044047829e)) (q (w 0x241c5a381230ace 0x263c00180071b42 0x34c41a89e1107a 0x1ae441b802d1406) (w 0x3c01388a31226 0x280c08487068013 0x2400086b9106e 0x1ae2004c003007a)))) (q (q (q (w 0x35c449140218042 0x24445018ed916ca 0x178402286b9106e 0x9e00080030012) (w 0x178435c81d3106d 0x15c005892480af 0x2600180270012 0xc494803d0041)) (q (w 0xe00080270012 0x2608680471c69 0x236a005c10d02e9 0x444b40218002) (w 0xf6000855a804f 0x2522023c00111dd 0x449440578002 0x1b6000893280d7))) (q (q (w 0x21ea038c0011201 0x446340778002 0x20e00086608103 0x2d12042c0011ced) (w 0x440a40898002 0x1ee000807a8127 0x392034c00100d1 0x4085409f8002)) (q (w 0x2be00081088153 0x61a012c0010049 0xc00240018002 0x158428b80608007) (w 0x23da030c83513c2 0x2df409140b38a2e 0x16205cca03168e 0x18448340bb9a4e))))) (q (q (q (q (w 0x1adc14088cf0012 0x3a435b8837005a 0x244c35b8837001e 0x228c00180a7000e) (w 0x27bc34f4009800a 0x11f400384cb0b4e 0x29c239812b1ca6 0x1042003c23b0006)) (q (w 0x8ec00087990c56 0x299415780770fca 0x2400187e5000e 0x252000c0051146) (w 0x8ec53782010142 0x1c00e8076800f 0x1f9411d8085013e 0x36ac451829d055e))) (q (q (w 0xc053833f008a 0xa003c0050002 0x6003800100a2 0x2432001c06111a1) (w 0x18f466d40018002 0x60078001000f 0x337c4ab8c7312e9 0x1b4428e88f68013)) (q (w 0x11e43ca401d96ca 0x12028c131005b 0x18613380018002 0x237202cc0591255) (w 0x203477940038006 0x412987db1082 0x25628b8278810b 0x2dfc25c852d1411)))) (q (q (q (w 0x263c4f080d3096a 0x20dc41e88351406 0x237446885ab0d72 0x2d4204fc8d31166) (w 0x28645e80ef01ae 0x92466c868512c1 0x5ac45f881b0aca 0x2845a380b90e42)) (q (w 0x282436984230c7a 0x278441e898f0f26 0x280c06988350f02 0x184425286b9106e) (w 0x22341f388bc8143 0x29e50180d30172 0x1a7a044c0891411 0x30600087c50c56))) (q (q (w 0x212466c8a1b01a9 0xc9412489e10f02 0x1b942ae81b48187 0x2a062c3211ca6) (w 0x8cc08880390276 0x46c0d480c10ebe 0x1740008ed9021a 0x263c05c8779120e)) (q (w 0x278450180d3107a 0x1ae441b8065106a 0x1c6411180868017 0x20dc67a8a0301a6) (w 0x222400088350b56 0x30411d88f31b22 0x2e44838779056e 0x20f44c7883513c2)))))) (q (q (q (q (q (w 0x1ae441b8a0301a6 0x233c005805d0002 0x5b401d827e8017 0x4086814f0222) (w 0x94c1898b870ebe 0x244a01dc001056e 0x248a005c9090016 0x263c33b80a10172)) (q (w 0x20dc50180d3107a 0x1aec41a89e1171a 0x21e005809f1212 0x10e00084c70085) (w 0x233c04fc0c31171 0x2c35c88350143 0x233a043c0870b0a 0x2424043806580ca))) (q (q (w 0x22405c8906810f 0x263c41b8a0301a6 0x1ae441a89e1107a 0x2242c280a08113) (w 0x21c00586b9106a 0x244c48480651212 0x364c04e400b801e 0x102032c0350262)) (q (w 0x342043c00b008a 0x411d82cb0256 0x21e043800e8113 0x241c41b8a03015d) (w 0x1a2050c6b9013b 0x21c05040af8462 0x1cc1478ef2810f 0x16e02d8a410002)))) (q (q (q (w 0x2e0058abf010d 0x2ac058809b0035 0x132c03982cd0256 0xae404740878002) (w 0xd9c47e409b8002 0x94c03781028143 0x12040f140ab8002 0x42fa875f0ef2)) (q (w 0x33644ba818c8163 0x2df46d88b47064a 0x241c45c859901a6 0x278441b8a031226) (w 0x233c35d88350f02 0x2c6058800a8173 0x30e4388aaf10d5 0x392c1db808d016d))) (q (q (w 0x5e42de8af30c3a 0x241a064c0010bea 0x20dc50180cb96ca 0xe421a80a2819f) (w 0x20c11982390056 0x20e2fa899b16b6 0xc446ca8b7b0e85 0xc41dc804b042e)) (q (w 0x28e00082cd04a6 0x147448183c91199 0x284068c63d15fa 0x2c435c8837035e) (w 0x14430f40a18016 0x28c76c8afd0a22 0xb3412980310162 0x14600080750016))))) (q (q (q (q (w 0x233c48183c911f9 0x1ae457e851d01ab 0x28c0508ed900a2 0x1d416682530062) (w 0x14600080b10016 0x2492042c10d0109 0x244c00183c9012a 0xc442a54003943a)) (q (w 0x21400181df0086 0xadc14080b10d72 0x400585bd0bde 0x23408981e88007) (w 0x34a40c78039021e 0x394c05b8c0f1bd6 0x415b8253035e 0x1aec068890c8073))) (q (q (w 0x14400180390162 0x16f40e140038016 0x43c0af80488087 0x27c48940498002) (w 0x14605c8585119e 0xe35d88350006 0x244c48683c9119d 0xe00180b10d72)) (q (w 0x25446883c91249 0x10204fca1d1226 0x32a001cd070006 0x20dc501890d0c7a) (w 0xc2f08abf0d72 0x6bc01840038162 0x415b82530072 0x8e12480228073)))) (q (q (q (w 0x286000804f12b9 0x1d7a021c0430ebd 0x10943af40a38c9e 0x2058c5f70476) (w 0x8c46740b98146 0x278400585d91172 0xe402840238f02 0x178435c88350016)) (q (w 0x1ae441b8a031392 0x2ce28e80b280a3 0xac40684030c49 0x3c1c60a8ef303b2) (w 0xc4c07687c503be 0x241a015c001056e 0xac02886b9002a 0x244a065c00b0142))) (q (q (w 0x184435c88350046 0x32c005800d0d0e 0x23cc4d088e08017 0x144001800b03fa) (w 0x26a001c0010146 0x189409e81d9042e 0x2fc3af802907fe 0x402782530376)) (q (w 0x10400180188017 0x363778b988007 0x1fc09d813113cd 0x412982b70f8a) (w 0x8e55f802e8033 0x9fa001c003001d 0x313c663814d00aa 0x288c15b80390c56))))))) (q (q (q (q (q (q (w 0xbe000825313d2 0x21c2020c0591241 0x2e9a028c88d0562 0x15604c80a501c6) (w 0x21cc02ccdb90229 0x26e5be8a03168e 0x26c1548059117d 0x1665018b4716fa)) (q (w 0x28e45e82a910e1 0x20d44c789e100b2 0x1adc1178837107a 0x223415388bc80b3) (w 0x47c0c282e2814b 0x1fa44678b7d168e 0x20d441f8a0313c2 0x1e3c35b8751106e))) (q (q (w 0xc04b82b30f16 0x32e030819b0502 0x604406814502d9 0xe84261827d0366) (w 0x1d7c0a781e10476 0x7b409a40d18002 0x53c06880790116 0x1e600081e10ebe)) (q (w 0x3140b48d2913fd 0x144413c40c58002 0x20d44f08a1d018a 0x23c03380b6818b) (w 0x4640008253017e 0x33402480c5022e 0xa7406580790d6e 0x12648389130006)))) (q (q (q (w 0x275a033c75f0001 0x394c07e80b70e9e 0x7ac68f80370002 0x19c088864f0052) (w 0x1adc001829d019a 0x55c44740298092 0x144467809b0562 0x280c4c789e10052)) (q (w 0x1adc41b883d106a 0xa648980490006 0x280c4688d270081 0x28744c789e1012a) (w 0x1adc41b883d106a 0xc9429940298052 0x61415983d50492 0x2df43928b110f12))) (q (q (w 0x25c4678b4704f6 0x20dc3c98a030006 0x24246dc883f0fd2 0x106030883513c2) (w 0x16443382a91165 0x10448340498006 0x66c02489130d6e 0x29c46740418052)) (q (w 0x1e0441e898f106e 0x1adc41a89e11212 0xa402080030cd6 0x22dc154886a8053) (w 0x2264158887c8083 0x8ec0608cda8093 0x8c447940598052 0x2ea03cc0ed00cf))))) (q (q (q (q (w 0x20d4501898f13c2 0x233c35b8837107a 0x29e09881f48137 0x15d4053811d0b45) (w 0x2ee00087c50256 0x20dc50180c10da5 0x4bc1ae8090817f 0x2ec1198239014e)) (q (w 0xee01d8e3a8123 0x280c01d8091017d 0xa7435b88371446 0x1fa01dc0290006) (w 0x8e4053812f0f8a 0x1fe00080ed0466 0xc8405e8483034d 0x4ac03f83610ebe))) (q (q (w 0xec5d8866b00ea 0x1640148003053a 0xa403c803b8002 0x26c48440298002) (w 0x16400180490076 0x154a014c00f0052 0x224201dc001009e 0x546b880851736)) (q (w 0x1da024c6b7106e 0xea02cc0270562 0x40c481bb1c5a 0x280c06f8e3a8077) (w 0x7bc35b8457106e 0xc403982171de6 0xec129829d0626 0x12402840798002)))) (q (q (q (w 0xc007803b00f2 0xe4083403b8052 0x280c0a883850612 0x25447b40498776) (w 0x43c024407986ce 0x303c4ff818f13ae 0xa74018806f0642 0x12600082530006)) (q (w 0x5441fd803d0681 0x157402f8ee50776 0x54404c403d8002 0xf405689d71bc6) (w 0x94c5a0803100de 0xf6000855d007e 0x364c1a08055047d 0x2d04037803d08ae))) (q (q (w 0x1f401f82530062 0x15740db80ab0036 0x2e9c485403d8002 0xf40878d7108ae) (w 0x280c03c804914c6 0xfc35b8837143a 0x1bc018807d0036 0x94c001829d0156)) (q (w 0x401d8029036e 0xf605c80388077 0x20dc00a8a031c76 0xc01d80510d6e) (w 0x244c0078029036e 0xee71d8058802b 0x280c01d8b870055 0x3b418986b7106e)))))) (q (q (q (q (q (w 0xa40018015036e 0x19c007402b8002 0xc14e80150176 0xedc69b403b8056) (w 0x2dc3af808d0736 0x40648083006a 0x6401e823e806b 0x1adc41b8a0300ce)) (q (w 0x77c00b8059006a 0xa7400a81b70076 0x5601580290006 0x1da00bca670039) (w 0x20200cc0810552 0x22e200ec027054e 0x54013c86d0552 0x400a80750006))) (q (q (w 0x10bc216808a8057 0x405a875f0002 0x8ec2fb804f0d3a 0xae00080290056) (w 0x41a01ac0b10001 0x3c015803514ce 0x18c368402b8052 0x284020852714ce)) (q (w 0x54007802b0146 0x1a82015c0290006 0x17dc11d802b0f8a 0xa014c0010052) (w 0x5601480150a8a 0x9c001402980ba 0x40278042804f 0x243430f8b068057)))) (q (q (q (w 0xaa01ac015001e 0x280c71d8029013e 0x3c00a86b7106e 0x4740d4402b806a) (w 0x50400040358002 0x53466d807a8077 0x38440fc81c90436 0xa7401d800b011e)) (q (w 0x395c01580150006 0xa4238833d04a6 0x31a4479400b8002 0x1edc2f883ab11c2) (w 0x1c5400886b7107a 0x12c03782b30f1e 0xa040cd8003012e 0x18400580290312))) (q (q (w 0xd4771400b8002 0xa8c0dd890d0792 0x38440c4804d1406 0x11c419e82531cae) (w 0x5401586b7106e 0x2c001829d0052 0x2e00789130002 0x54008c0070355)) (q (w 0x2c015803b0032 0x4400c40358006 0x34c6c880c68023 0x23ac47e839508ca) (w 0x1edc5018a23000e 0x1adc41b89e9107a 0x12c0078015007b 0xac2c2819b012e))))) (q (q (q (q (w 0x2c0088001006a 0x1302005c0150006 0x133c3af83a10362 0x3bca008c00100e6) (w 0x22015c00102f2 0x2df44868c8d0c8a 0xac46780a5168e 0x244c02980730052)) (q (w 0x20d44f088371406 0x2c00180110d6e 0x260078001002a 0x24000812b1609) (w 0xc14e80110036 0xac413a40098016 0x2432008c0591726 0x16400a801b800e))) (q (q (w 0x2600580030012 0x3b8c08c8dc919b5 0x4c41b8a03013e 0x94c14e805d0062) (w 0x5400586b70a8a 0xae00780010006 0x30c55782b1110d 0x280c77180390c56)) (q (w 0x4435b8837013e 0xac02c8bb100a2 0x2c00480031226 0x18ac01c4011802a) (w 0x167c28884f90da2 0x4640f9402b814e 0x2e7c0cf8ac4806b 0x221c31e88fb0752)))) (q (q (q (w 0x135423c802a807f 0x6a2015c0370256 0x23f4034803f0a22 0x20f441288371446) (w 0x54486403f8d6e 0x2384017890a8087 0x36443228bff18fe 0xfc0218643119e)) (q (w 0xac0298179021e 0xa7412980310876 0x278450180290006 0x2c35b8837106a) (w 0x40048011002a 0xac11880d48057 0xae00a80090d6e 0x9404980650359))) (q (q (w 0x9601c8119006a 0x32015c02b001d 0x942888a23005a 0x62c5838837014e) (w 0x240c4a1863d0d6e 0xc401b802b00ae 0x4400a800904a6 0xa7400580290026)) (q (w 0xf2006c0010006 0x3400e807509fa 0x2c0048003012e 0x40088585002a) (w 0x21dc15888928013 0x2402c8007001b 0x1e00580150006 0x2646182a71125)))))))) (q (q (q (q (w 0x1ada005ca49110d 0x2a8c0034011813a 0x178406786b68027 0x1c0228ed90076) (w 0x48400c4015801e 0x1c0018045002a 0xec00840158026 0x460098027002a)) (q (w 0x44050801b001d 0x5676c80168023 0xca00bc0070bc2 0x204023806b0492) (w 0x5c010807100da 0x178402280230112 0x12c0088013000e 0x2cc057401b8002))) (q (q (w 0x2afc00ec0070bc2 0x3c00d8011000e 0x6ac02280148037 0x44020851d160e) (w 0x4c00385e10032 0x1c55f80030036 0x4e02d80008023 0xc2f0801f0149)) (q (w 0x21c00880070026 0x44003801300ea 0x11400b40138002 0x4c00e80070026) (w 0x114054818a802b 0x542ab800b0bc2 0xc0088013000e 0x5c5838008802f)))) (q (q (w 0x542ab800b0a3a 0x1c2f080030026 0x13ea004c00f0022 0x2e2f08517008a) (w 0x145c0058b070019 0x1c02c85e100a2 0x155c00180110012 0x4400180091762)) (w 0x1400082ff000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h94 h96 h107 h114 h119 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1116 7),Z1883,Z2691⟩,⟨⟨Z480,Z4033,Z480,Z480⟩,Z1322,Z2049,Z2823⟩,⟨⟨(R u7 Z706 7),Z4121,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 (R u94 Z1509 94) 96),Z2313,Z3327⟩,⟨Z926,(R u65 Z1682 65),(R Z2431 u107 107),Z3572⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3827,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1163,(R u6 Z1924 6),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,Z1378,(R u121 Z2109 121),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z769,Z4141,Z769,Z769⟩,Z1534,Z2337,Z3378⟩,⟨(R Z973 u52 52),Z1730,(R Z2484 u128 128),Z3629⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1220 57),(R u7 Z1967 7),(R u50 Z2766 50)⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,(R u96 Z1407 96),(R Z2167 u122 122),Z3098⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1569 96),Z2362,Z3437⟩,⟨Z1019,(R (R Z1797 u67 67) u107 107),(R u121 Z2529 121),Z3682⟩⟩,⟨⟨⟨Z434,Z4015,Z434,Z434⟩,(R u121 Z1260 121),Z2016,(R Z2804 u114 114)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),(R (R Z4103 u43 43) u107 107),(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1439,(R Z2274 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z882,(R (R u96 Z1638 96) u128 128),Z2385,Z3512⟩,⟨(R u6 Z1060 6),Z1842,(R (R Z2618 u52 52) u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),Z1890,(R Z2695 u114 114)⟩,⟨⟨Z503,(R (R Z4038 u43 43) u107 107),Z503,Z503⟩,(R Z1346 u59 59),(R Z2060 u72 72),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),(R (R Z4126 u43 43) u107 107),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 Z1513 94),(R Z2325 u125 125),Z3335⟩,⟨Z933,Z1695,Z2439,Z3581⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1189 u8 8) u32 32),(R u70 Z1940 70),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z574,Z4058,Z574,Z574⟩,Z1385,Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u96 Z781 96),Z4145,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1550,Z2342,Z3385⟩,⟨(R Z977 u52 52),(R (R Z1745 u66 66) u114 114),Z2488,Z3641⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3875,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1229 57),(R u7 Z1976 7),(R u50 Z2771 50)⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,Z1411,Z2261,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z837 65),Z4167,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2367,Z3463⟩,⟨Z1034,Z1812,(R u50 Z2547 50),Z3707⟩⟩,⟨⟨⟨Z450,Z4020,Z450,Z450⟩,Z1272,Z2025,Z2809⟩,⟨⟨(R u70 Z677 70),Z4108,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1453 u30 30) u61 61),Z2280,(R (R Z3237 u59 59) u61 61)⟩,⟨Z898,(R u1 Z1649 1),Z2396,Z3521⟩,⟨(R u6 Z1073 6),Z1849,(R (R Z2641 u119 119) u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3813,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2700⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4043,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1365,(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z729 71),(R (R Z4130 u43 43) u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 (R u94 Z1518 94) 96),Z2329,Z3351⟩,⟨Z942,Z1704,(R (R Z2461 u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3840,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1196,(R u70 Z1947 70),Z2756⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,Z1395,(R (R Z2141 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z795 1),Z4155,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1558 u32 32),Z2348,Z3413⟩,⟨Z993,(R (R Z1768 u3 3) u43 43),(R u57 (R u50 Z2497 50) 57),Z3651⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3879,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2783⟩,⟨⟨Z633,Z4082,Z633,Z633⟩,Z1415,Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u50 Z849 50),(R u96 (R u94 Z1615 94) 96),Z2372,Z3473⟩,⟨Z1041,(R (R Z1825 u44 44) u52 52),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3713⟩⟩,⟨⟨⟨Z459,Z4024,Z459,Z459⟩,(R (R Z1292 u30 30) u58 58),(R Z2035 u8 8),Z2813⟩,⟨⟨(R u7 Z691 7),Z4112,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u94 Z1459 94),(R Z2297 u61 61),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨Z907,(R u1 Z1659 1),Z2411,Z3550⟩,⟨(R u94 (R u70 Z1091 70) 94),Z1860,(R (R Z2646 u119 119) u123 123),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3823,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R Z2721 u61 61)⟩,⟨⟨Z529,Z4047,Z529,Z529⟩,(R Z1373 u123 123),(R u121 Z2096 121),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,(R u96 (R u94 Z1523 94) 96),Z2333,Z3372⟩,⟨(R Z950 u67 67),(R Z1715 u2 2),Z2470,Z3610⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3860,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u96 Z1204 96),Z1952,Z2761⟩,⟨⟨Z599,(R (R Z4067 u43 43) u107 107),Z599,Z599⟩,Z1403,Z2158,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4159,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1564 96),Z2358,Z3425⟩,⟨Z1002,Z1778,(R u57 Z2505 57),Z3658⟩⟩,⟨⟨⟨Z425,Z3883,Z425,Z425⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2794⟩,⟨⟨(R u6 Z644 6),Z4087,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1419 96),Z2269,(R u94 Z3204 94)⟩,⟨(R u50 Z860 50),(R u96 (R u94 Z1624 94) 96),Z2378,Z3501⟩,⟨(R Z1051 u69 69),Z1832,Z2594,Z3737⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4029,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u94 Z1301 94),Z2042,Z2818⟩,⟨⟨(R u7 Z700 7),Z4117,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2303,Z3318⟩,⟨(R Z919 u3 3),(R u65 Z1675 65),Z2422,Z3566⟩,⟨(R u94 (R u70 Z1100 70) 94),(R Z1875 u5 5),Z2681,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1118 7),Z1884,Z2692⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4034,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1333,Z2051,Z2824⟩,⟨⟨Z709,Z4122,Z709,Z709⟩,(R u96 (R u94 Z1510 94) 96),Z2315,Z3328⟩,⟨Z928,(R u65 Z1684 65),(R Z2433 u107 107),Z3574⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3828,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1176,(R u6 Z1925 6),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z557,(R (R Z4053 u43 43) u107 107),Z557,Z557⟩,Z1379,(R Z2112 u107 107),(R Z2911 u128 128)⟩,⟨⟨(R u96 Z771 96),Z4142,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1546,Z2339,Z3380⟩,⟨(R Z974 u52 52),(R (R Z1742 u66 66) u114 114),(R Z2485 u128 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R u7 Z1968 7),Z2767⟩,⟨⟨Z616,Z4073,Z616,Z616⟩,(R u96 Z1408 96),(R Z2168 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1570 96),Z2363,Z3441⟩,⟨Z1022,(R (R Z1798 u67 67) u107 107),(R u121 Z2531 121),Z3689⟩⟩,⟨⟨⟨Z437,Z4016,Z437,Z437⟩,(R u121 Z1261 121),Z2019,(R Z2805 u114 114)⟩,⟨⟨(R u70 Z668 70),Z4104,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z894 u66 66) u114 114),Z1640,Z2386,Z3515⟩,⟨(R u6 Z1063 6),Z1846,(R (R Z2619 u52 52) u59 59),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),Z1892,(R Z2696 u114 114)⟩,⟨⟨Z506,Z4039,Z506,Z506⟩,Z1353,(R Z2061 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),(R (R Z4127 u43 43) u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 Z1514 94),(R Z2326 u125 125),Z3337⟩,⟨Z935,(R u50 Z1696 50),(R (R Z2456 u44 44) u64 64),Z3582⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3835,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1190,(R u70 Z1941 70),Z2753⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,Z1389,Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u96 Z784 96),Z4146,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1552,Z2343,Z3386⟩,⟨Z978,Z1746,(R u57 (R u50 Z2490 50) 57),Z3642⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3876,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R u7 Z1977 7),Z2777⟩,⟨⟨Z625,Z4078,Z625,Z625⟩,(R u96 Z1412 96),Z2262,(R (R Z3103 u123 123) u128 128)⟩,⟨Z840,Z1578,Z2368,Z3469⟩,⟨Z1035,(R (R Z1820 u44 44) u52 52),(R u50 Z2548 50),Z3708⟩⟩,⟨⟨⟨Z453,Z4021,Z453,Z453⟩,Z1277,Z2028,Z2810⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4109,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R Z1454 u61 61),Z2281,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩,⟨Z900,(R u1 Z1650 1),Z2398,Z3524⟩,⟨(R u6 Z1076 6),Z1850,(R (R Z2642 u119 119) u123 123),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3816,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),Z1905,Z2707⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4044,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1370 u123 123),(R u57 Z2074 57),Z2897⟩,⟨⟨(R u71 Z730 71),(R (R Z4131 u43 43) u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 (R u94 Z1519 94) 96),Z2330,Z3352⟩,⟨(R Z945 u67 67),(R u50 Z1705 50),Z2463,Z3591⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1198 96),(R u70 Z1949 70),(R u50 Z2758 50)⟩,⟨⟨Z580,Z4063,Z580,Z580⟩,(R Z1396 u32 32),(R Z2142 u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4156,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1561 96),Z2351,Z3415⟩,⟨Z998,(R (R Z1772 u3 3) u43 43),(R u57 Z2499 57),Z3653⟩⟩,⟨⟨⟨Z417,Z3880,Z417,Z417⟩,(R u121 Z1246 121),(R u71 Z1991 71),Z2787⟩,⟨⟨(R u6 Z635 6),Z4084,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,Z2266,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R u50 Z854 50),(R u96 (R u94 Z1616 94) 96),Z2374,Z3488⟩,⟨Z1043,Z1828,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3715⟩⟩,⟨⟨⟨Z463,Z4026,Z463,Z463⟩,(R Z1293 u58 58),Z2038,Z2814⟩,⟨⟨(R u7 Z694 7),(R (R Z4113 u43 43) u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u94 Z1460 94),(R Z2299 u61 61),(R (R (R Z3262 u119 119) u123 123) u128 128)⟩,⟨Z911,Z1661,Z2412,Z3551⟩,⟨(R u70 Z1093 70),Z1866,Z2678,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3824,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u6 Z1920 6),(R Z2722 u61 61)⟩,⟨⟨(R Z550 u44 44),Z4048,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1374 u123 123),(R u121 Z2098 121),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z746,Z4137,Z746,Z746⟩,(R u94 Z1525 94),Z2334,Z3373⟩,⟨Z951,Z1720,Z2479,Z3611⟩⟩,⟨⟨⟨Z368,Z3861,Z368,Z368⟩,(R u96 Z1207 96),Z1958,Z2762⟩,⟨⟨(R Z601 u5 5),Z4068,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1404,Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4160,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1565 96),Z2359,Z3427⟩,⟨Z1003,Z1784,(R u57 Z2506 57),Z3663⟩⟩,⟨⟨⟨Z427,Z3884,Z427,Z427⟩,(R u121 Z1255 121),(R u71 Z2002 71),(R Z2800 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4088,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1420 96),(R Z2270 u107 107),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u50 Z863 50),(R u96 (R u94 Z1625 94) 96),Z2381,Z3505⟩,⟨(R Z1053 u69 69),Z1837,Z2607,Z3746⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4030,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1303,Z2043,Z2819⟩,⟨⟨(R u7 Z701 7),Z4118,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2304,Z3319⟩,⟨(R Z921 u3 3),(R u65 Z1676 65),Z2424,Z3568⟩,⟨(R u70 Z1102 70),Z1879,Z2682,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3803,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1120 7),Z1886,Z2693⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4036,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R Z1344 u59 59),Z2054,Z2829⟩,⟨⟨(R u71 Z714 71),(R (R Z4123 u43 43) u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R u94 Z1511 94) 96),Z2317,Z3331⟩,⟨Z929,Z1687,Z2435,Z3575⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1935 70),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z560,Z4055,Z560,Z560⟩,Z1383,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u96 Z775 96),Z4143,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1547,Z2340,Z3382⟩,⟨(R Z975 u52 52),(R (R Z1743 u66 66) u114 114),(R Z2486 u128 128),Z3633⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u7 Z1971 7),Z2768⟩,⟨⟨Z618,Z4074,Z618,Z618⟩,Z1409,(R Z2169 u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z834 65),Z4165,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1571,Z2365,Z3443⟩,⟨(R Z1025 u5 5),Z1799,(R u121 Z2532 121),Z3690⟩⟩,⟨⟨⟨Z440,Z4017,Z440,Z440⟩,Z1263,Z2022,Z2807⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4105,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R (R Z1450 u30 30) u61 61),Z2277,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1644 1),Z2390,Z3517⟩,⟨(R u6 Z1067 6),Z1847,Z2624,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3810,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1127 7),Z1895,(R Z2697 u114 114)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1354,Z2064,(R Z2882 u52 52)⟩,⟨⟨(R u71 Z726 71),(R (R Z4128 u43 43) u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 Z1516 94),(R Z2327 u125 125),Z3339⟩,⟨Z937,Z1698,(R (R Z2458 u44 44) u64 64),Z3585⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1193,(R u70 Z1944 70),(R u50 Z2754 50)⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,Z1390,(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z787 u72 72),Z4153,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1553,Z2345,Z3388⟩,⟨Z984,Z1749,(R u57 (R u50 Z2493 50) 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3877,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1232 57),(R u7 Z1978 7),Z2781⟩,⟨⟨(R Z627 u69 69),Z4079,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1413 96),Z2263,(R (R Z3104 u122 122) u128 128)⟩,⟨Z845,Z1586,Z2369,Z3470⟩,⟨Z1037,(R (R Z1823 u44 44) u52 52),(R u50 Z2551 50),Z3710⟩⟩,⟨⟨⟨Z454,(R (R Z4022 u43 43) u107 107),Z454,Z454⟩,Z1283,(R Z2033 u8 8),Z2811⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,(R u94 Z1456 94),Z2283,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩,⟨Z902,(R u1 Z1653 1),(R Z2404 u43 43),Z3545⟩,⟨(R u70 Z1086 70),Z1851,(R Z2644 u123 123),Z3775⟩⟩⟩,⟨⟨⟨⟨Z187,Z3817,Z187,Z187⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2712⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4045,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2898⟩,⟨⟨(R u71 Z732 71),Z4132,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 (R u94 Z1520 94) 96),Z2331,Z3357⟩,⟨(R Z947 u67 67),(R u50 Z1707 50),Z2466,Z3593⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3858,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1200 96),(R u70 Z1950 70),(R u50 Z2759 50)⟩,⟨⟨Z590,Z4065,Z590,Z590⟩,(R Z1400 u32 32),(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨(R u1 Z800 1),Z4157,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1562 96),Z2356,Z3417⟩,⟨Z999,Z1773,(R u57 Z2502 57),Z3654⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,(R u121 Z1249 121),(R u71 Z1993 71),Z2788⟩,⟨⟨(R u6 Z638 6),Z4085,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2267,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨Z856,(R u96 Z1618 96),Z2376,Z3491⟩,⟨Z1045,Z1830,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨Z466,Z4027,Z466,Z466⟩,(R (R Z1294 u30 30) u58 58),Z2039,Z2815⟩,⟨⟨(R u7 Z695 7),Z4114,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u94 Z1462 94),(R Z2300 u61 61),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z913,(R u65 Z1670 65),Z2416,Z3563⟩,⟨(R u70 Z1095 70),Z1869,Z2679,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3825,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1153 71),(R u6 Z1921 6),(R Z2726 u61 61)⟩,⟨⟨(R Z552 u44 44),Z4049,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,(R u121 Z2100 121),(R Z2908 u119 119)⟩,⟨⟨Z752,Z4138,Z752,Z752⟩,(R u94 Z1526 94),Z2335,Z3375⟩,⟨Z953,Z1721,(R Z2482 u128 128),Z3613⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3862,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1212 u72 72),(R u7 Z1962 7),(R u50 Z2764 50)⟩,⟨⟨(R Z602 u5 5),Z4069,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1405,(R Z2164 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z824 65),Z4161,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1566 96),Z2360,Z3433⟩,⟨Z1004,(R (R Z1794 u67 67) u107 107),(R u121 Z2525 121),Z3666⟩⟩,⟨⟨⟨Z431,Z3885,Z431,Z431⟩,(R u121 Z1257 121),(R Z2005 u119 119),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4089,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R Z2271 u107 107),Z3211⟩,⟨(R Z866 u2 2),(R u96 (R u94 Z1627 94) 96),Z2382,Z3509⟩,⟨(R Z1054 u69 69),Z1839,(R (R Z2615 u52 52) u59 59),Z3754⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4031,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u94 Z1312 94),Z2045,Z2820⟩,⟨⟨(R u7 Z703 7),Z4119,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),Z2306,Z3320⟩,⟨(R Z924 u3 3),(R u65 Z1679 65),(R Z2429 u107 107),Z3569⟩,⟨(R u94 (R u70 Z1103 70) 94),Z1880,Z2683,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z1889,(R Z2694 u114 114)⟩,⟨⟨Z501,Z4037,Z501,Z501⟩,(R Z1345 u59 59),(R Z2059 u72 72),Z2859⟩,⟨⟨(R u71 Z717 71),(R (R Z4124 u43 43) u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 Z1512 94),(R Z2323 u125 125),Z3333⟩,⟨Z931,Z1693,Z2437,Z3577⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1187 u8 8) u32 32),(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨Z569,Z4057,Z569,Z569⟩,Z1384,Z2124,(R u57 Z2927 57)⟩,⟨⟨(R u96 Z777 96),Z4144,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1549,Z2341,Z3384⟩,⟨(R Z976 u52 52),(R (R Z1744 u66 66) u114 114),(R Z2487 u128 128),Z3635⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u7 Z1974 7),(R u50 Z2770 50)⟩,⟨⟨Z619,Z4075,Z619,Z619⟩,Z1410,Z2260,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z835 65),Z4166,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2366,Z3446⟩,⟨(R Z1027 u5 5),Z1800,(R Z2537 u114 114),Z3696⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4018,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1269,Z2023,Z2808⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4107,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R (R Z1451 u30 30) u61 61),Z2278,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z897 u66 66) u114 114),(R u1 Z1647 1),Z2392,Z3519⟩,⟨(R u6 Z1069 6),Z1848,Z2630,Z3761⟩⟩⟩,⟨⟨⟨⟨Z161,Z3811,Z161,Z161⟩,(R u7 Z1129 7),(R Z1900 u69 69),(R Z2699 u114 114)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4042,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1356,(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),(R (R Z4129 u43 43) u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u94 Z1517 94),(R Z2328 u125 125),Z3341⟩,⟨Z939,(R u50 Z1701 50),(R (R Z2460 u44 44) u64 64),Z3586⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3839,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1194 96),(R u70 Z1946 70),Z2755⟩,⟨⟨Z578,Z4061,Z578,Z578⟩,Z1391,(R (R Z2140 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z792,Z4154,Z792,Z792⟩,(R Z1555 u32 32),Z2346,Z3390⟩,⟨Z986,Z1752,(R u57 (R u50 Z2496 50) 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3878,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),Z1979,Z2782⟩,⟨⟨(R Z628 u69 69),(R (R Z4080 u43 43) u107 107),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1414 96),Z2264,Z3158⟩,⟨Z847,(R u96 (R u94 Z1614 94) 96),Z2371,Z3472⟩,⟨Z1039,(R (R Z1824 u44 44) u52 52),(R u50 Z2560 50),Z3712⟩⟩,⟨⟨⟨Z457,Z4023,Z457,Z457⟩,(R (R Z1291 u30 30) u58 58),(R Z2034 u8 8),Z2812⟩,⟨⟨(R u7 Z688 7),Z4111,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u94 Z1457 94),Z2287,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z905,(R u1 Z1655 1),Z2410,Z3546⟩,⟨(R u70 Z1089 70),Z1852,(R (R Z2645 u119 119) u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3818,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R u6 Z1915 6),Z2713⟩,⟨⟨Z527,Z4046,Z527,Z527⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2904⟩,⟨⟨Z735,Z4134,Z735,Z735⟩,(R u96 (R u94 Z1522 94) 96),Z2332,Z3359⟩,⟨(R Z949 u67 67),(R u50 Z1710 50),Z2468,Z3596⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3859,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u70 Z1951 70),(R u50 Z2760 50)⟩,⟨⟨Z596,Z4066,Z596,Z596⟩,(R u96 Z1402 96),Z2154,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4158,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1563 96),Z2357,Z3424⟩,⟨Z1001,Z1775,(R u57 Z2503 57),Z3656⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2793⟩,⟨⟨(R u6 Z642 6),Z4086,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1418 96),Z2268,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨(R u50 Z858 50),(R u96 Z1621 96),Z2377,Z3495⟩,⟨Z1048,Z1831,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4028,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1295 u30 30) u58 58),Z2040,Z2817⟩,⟨⟨(R u7 Z697 7),Z4115,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,(R Z2302 u61 61),Z3317⟩,⟨Z916,(R u65 Z1673 65),Z2418,Z3564⟩,⟨(R u94 (R u70 Z1097 70) 94),(R Z1874 u5 5),Z2680,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3826,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1158 u119 119),(R u6 Z1923 6),Z2745⟩,⟨⟨(R Z553 u44 44),Z4051,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1377,(R u121 Z2107 121),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4139,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u94 Z1532 94),Z2336,Z3376⟩,⟨Z962,Z1724,Z2483,Z3620⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3863,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1216,(R u7 Z1965 7),(R u50 Z2765 50)⟩,⟨⟨Z610,Z4071,Z610,Z610⟩,(R u96 Z1406 96),(R Z2166 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4162,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1567 96),Z2361,Z3434⟩,⟨Z1013,(R (R Z1796 u67 67) u107 107),(R u121 Z2528 121),Z3670⟩⟩,⟨⟨⟨Z433,Z3886,Z433,Z433⟩,(R u121 Z1258 121),Z2011,(R Z2802 u114 114)⟩,⟨⟨(R u70 Z664 70),Z4102,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R Z2273 u107 107),Z3231⟩,⟨Z873,(R u96 Z1630 96),Z2384,Z3510⟩,⟨Z1057,Z1841,(R (R Z2616 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨Z477,Z4032,Z477,Z477⟩,(R Z1319 u122 122),Z2048,Z2821⟩,⟨⟨(R u7 Z704 7),Z4120,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 (R u94 Z1508 94) 96),Z2311,Z3321⟩,⟨Z925,(R u65 Z1681 65),(R Z2430 u107 107),Z3570⟩,⟨(R u7 Z1113 7),Z1881,Z2690,Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
