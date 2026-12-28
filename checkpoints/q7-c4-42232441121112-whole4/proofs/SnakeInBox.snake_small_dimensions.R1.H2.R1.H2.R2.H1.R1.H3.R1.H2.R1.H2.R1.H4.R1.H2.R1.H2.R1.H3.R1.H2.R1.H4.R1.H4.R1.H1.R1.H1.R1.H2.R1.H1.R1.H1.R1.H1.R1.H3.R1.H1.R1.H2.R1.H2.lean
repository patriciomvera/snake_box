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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128654135607336) (lf 286739) (lf 286739)) (lf 1433771) (lf 6376005711) (lf 17114734799)) (node (node (lf 1252030385236402194) (lf 2080894) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 66524279136297) (lf 136903762026697) (lf 3195139)) (node (lf 86441664369572614550798358) (lf 11732412989545260630046) (lf 9298167940976811344028) (lf 3424567)) (node (lf 100617059377319) (lf 127007486189767) (lf 196819494387750) (lf 3391851))) (node (node (node (lf 147339658756124) (lf 139650057355316) (lf 147339658756124) (lf 147339658756124)) (lf 1466419) (lf 62128917192781) (lf 202317723697232)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297257) (lf 12765570287955625000986) (lf 3244301)) (node (lf 10805829785) (lf 9371806279240076607646) (lf 140202833862815) (lf 3342661)) (node (lf 97318121824421) (lf 128107668906181) (lf 132506789159081) (lf 3473779))) (node (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (lf 12282388627) (lf 1080987069898670280) (lf 1728691)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 68725987057755) (lf 3424537)) (node (lf 12013854883) (lf 13356277955) (lf 1013431976714764496) (lf 3342673)) (node (lf 102815948431523) (lf 120410416455883) (lf 68727060930667) (lf 3506557))) (node (node (node (lf 29139004497941) (lf 1736788) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 1531274456545771588) (lf 208915598770268)) (node (lf 14832345243) (lf 16980074653) (lf 123709890977997) (lf 3162411)) (node (lf 99517413531813) (lf 5704884293) (lf 15772475619) (lf 3440993)) (node (lf 11611234469) (lf 7315497029) (lf 132507057873069) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14027448523) (lf 15772475567)) (node (node (lf 100615985488019) (lf 131956025983066) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119897) (lf 123709622395033) (lf 3350935)) (node (lf 14966595743) (lf 17114325179) (lf 53332690034767) (lf 3211577)) (node (lf 127005338427555) (lf 126457663250626) (lf 15638257831) (lf 3178861))) (node (node (node (lf 13691617436) (lf 1490998) (lf 13691617436) (lf 13691617436)) (lf 3557187603) (lf 12396716473473078771788) (lf 202317723467824)) (node (node (lf 7969714099905612644488) (lf 136355146301546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622837) (lf 122610379350171) (lf 3162383)) (node (lf 123705863938201) (lf 1515697) (lf 1008928926708908190) (lf 3342663)) (node (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 1080992019110232232) (lf 3408249))) (node (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 5704933395) (lf 25233924152)) (node (lf 837756402579759250) (lf 12550824091) (lf 51133398294557) (lf 3440927)) (node (lf 8338730055520019054755) (lf 14161600707) (lf 1013431976446263456) (lf 3473749)) (node (lf 129204361715875) (lf 120410416439491) (lf 7315742765) (lf 3408255))) (node (node (node (lf 10182981046451145187346) (lf 128657088397396) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11437233557518980268054) (lf 121510599237829) (lf 16980484317)) (node (lf 14832345237) (lf 2072749) (lf 139103053766869) (lf 3178801)) (node (lf 1368103) (lf 117111747289283) (lf 15772442787) (lf 3375461)) (node (lf 1417381) (lf 14832738507) (lf 139104396091565) (lf 136349643374616)))) (node (node (node (node (lf 145138219417609) (lf 116560312827956) (lf 145138219417609) (lf 145138219417609)) (lf 11879702697) (lf 1695947) (lf 17114652847)) (node (node (lf 100066162565266) (lf 126458870415456) (lf 100066162565266) (lf 100066162565266)) (lf 12416639157) (lf 1117015867454554264) (lf 3514795)) (node (lf 12819095703) (lf 17114325167) (lf 69825498701855) (lf 3391803)) (node (lf 1035923583082487970) (lf 1477220814650114056) (lf 136905372803303) (lf 3375473))) (node (node (node (lf 1433759) (lf 128655075131446) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 132505178595529) (lf 132506789224625)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416524441) (lf 120410684874907) (lf 3293455)) (node (lf 2885984291) (lf 1597507) (lf 53332690051153) (lf 3162443)) (node (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3506553))) (node (node (node (lf 12013756563) (lf 1638472) (lf 12013756563) (lf 12013756563)) (lf 1387139475112869924) (lf 14295916739) (lf 136904835801273)) (node (lf 1946378261) (lf 102816351084699) (lf 68725987057749) (lf 3293473)) (node (lf 3557072931) (lf 1613893) (lf 876643) (lf 3391835)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 7584194637) (lf 92369177608216))) (node (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 828762948696850582) (lf 8117540287063797563540) (lf 25636626494)) (node (lf 2214846487) (lf 1135009372759752860) (lf 123709890928845) (lf 3375413)) (node (lf 56628540153895) (lf 116561924366530) (lf 6644342821) (lf 3539301)) (node (lf 3288719399) (lf 15906513101) (lf 1135039063399170220) (lf 100066832859176)))) (node (node (node (node (lf 13423018121) (lf 128654940913716) (lf 13423018121) (lf 13423018121)) (lf 132503030833321) (lf 1712209) (lf 1144046262452601006)) (node (node (lf 10330428900450345598984) (lf 138553498501216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416639145) (lf 52233044189259) (lf 3211529)) (node (lf 1318945) (lf 140200551866543) (lf 123710025195727) (lf 3350935)) (node (lf 26940786663461) (lf 110514274869385) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 132506252353741) (lf 679987)) (node (node (lf 50031738707987) (lf 139654889193596) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 990912328639266970) (lf 3211543)) (node (lf 11208532131) (lf 6644342851) (lf 1585320401457250336) (lf 3342667)) (node (lf 58827831861283) (lf 58829979639883) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 29138736029715) (lf 131954818023496) (lf 29138736029715) (lf 29138736029715)) (lf 1387139475112755220) (lf 1744981) (lf 136904768684216)) (node (lf 6241361941) (lf 1532061) (lf 68725718556749) (lf 3227943)) (node (lf 3557138469) (lf 5704818755) (lf 6913024067) (lf 3277151)) (node (lf 7315234859) (lf 5436448837) (lf 8389500973) (lf 109961363914776))) (node (node (node (lf 954862087519273109) (lf 1917034) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772813353) (lf 990910679573102740) (lf 17114587327)) (node (lf 4228112411) (lf 69823216705583) (lf 139103322218653) (lf 3506485)) (node (lf 10846928735012546469922) (lf 56630151028807) (lf 195719646969892) (lf 3457383)) (node (lf 4228243495) (lf 8707854109071898132676) (lf 16175161519) (lf 1376296))))) (node (node (node (node (node (lf 548899) (lf 131952670539816) (lf 548899) (lf 548899)) (lf 12819226791) (lf 5302214727) (lf 17114734767)) (node (node (lf 87421443301523) (lf 123159932829786) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 119311307448473) (lf 3219847)) (node (lf 10805829787) (lf 12819325111) (lf 9298167940976811278492) (lf 3473719)) (node (lf 127005338443943) (lf 127007486173379) (lf 1612345298024710182) (lf 3441003))) (node (node (node (lf 1417373) (lf 102266795671606) (lf 1417373) (lf 1417373)) (lf 3691421747) (lf 62128917192777) (lf 202317723697200)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297241) (lf 12765570287405265141786) (lf 3260685)) (node (lf 123705863954585) (lf 1564857) (lf 140202699612367) (lf 3211591)) (node (lf 128104984289447) (lf 119310502109321) (lf 136904835670185) (lf 3506547))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 1728595) (lf 15168323762)) (node (lf 120407194820755) (lf 12819325099) (lf 53332555816989) (lf 3490073)) (node (lf 15235080355) (lf 13624713411) (lf 8302034753247350751392) (lf 3375445)) (node (lf 129204227498147) (lf 120410282221763) (lf 62129722712141) (lf 3539325))) (node (node (node (lf 46731190542357) (lf 119860995244116) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680295) (lf 1531274456545771540) (lf 25502392428)) (node (lf 1319069) (lf 1482925) (lf 139103322218715) (lf 3195179)) (node (lf 94569275629730) (lf 11953868503918762827842) (lf 15504007363) (lf 3473761)) (node (lf 1417387) (lf 7315628109) (lf 139104127639757) (lf 126454038577176)))) (node (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (lf 62125695672361) (lf 14966989007) (lf 17114685647)) (node (node (lf 86871620378770) (lf 136354072559706) (lf 86871620378770) (lf 86871620378770)) (lf 66524279021593) (lf 136904298930329) (lf 3416479)) (node (lf 10671579287) (lf 12819292335) (lf 69825498701915) (lf 3277113)) (node (lf 127005875298467) (lf 1646665) (lf 15504007335) (lf 3244397))) (node (node (node (lf 385055) (lf 119858981978166) (lf 385055) (lf 385055)) (lf 3959873587) (lf 114912858317001) (lf 16175177961)) (node (node (lf 7969822190145161576596) (lf 138554169589866) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 121510733439131) (lf 3211535)) (node (lf 15100813465) (lf 1515681) (lf 1144037465621479582) (lf 3408201)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 1925227) (lf 3424633))) (node (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 31339638579221) (lf 6107586627) (lf 25233924152)) (node (lf 981871590655615122) (lf 12550758555) (lf 68725718605901) (lf 3178785)) (node (lf 1351717) (lf 15235342531) (lf 1013430876934635680) (lf 3490133)) (node (lf 129205167055019) (lf 129207314800843) (lf 68726792478797) (lf 3441023))) (node (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 119311307415701) (lf 16980476124)) (node (lf 1810589) (lf 2072733) (lf 121510733455517) (lf 3211569)) (node (lf 30239321546787) (lf 117111747322053) (lf 1053968771877191842) (lf 3391845)) (node (lf 1941677) (lf 15906480331) (lf 1135039063399416012) (lf 138548666662936)))) (node (node (node (node (lf 145140367032329) (lf 1474612) (lf 145140367032329) (lf 145140367032329)) (lf 132503030849705) (lf 14966972615) (lf 1144046262452797646)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 1117012018828214424) (lf 3547567)) (node (lf 14966579351) (lf 17114325151) (lf 69825364451407) (lf 3440955)) (node (lf 1035927981531660455) (lf 1477224663142154248) (lf 132506789404873) (lf 3408241))) (node (node (node (lf 1695903) (lf 131953610063926) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 999920078253867210) (lf 3326223)) (node (lf 6644080675) (lf 4765294659) (lf 53332690051105) (lf 3195211)) (node (lf 1400875) (lf 8560262142083443753096) (lf 1630361895557480490) (lf 3187075))) (node (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 1387139475112869908) (lf 14295916691) (lf 16712007896)) (node (lf 6241361947) (lf 855786745484361882) (lf 53332555767837) (lf 3178789)) (node (lf 29140078370853) (lf 46734143692867) (lf 811075) (lf 3440987)) (node (lf 1417261) (lf 1679437) (lf 7584194605) (lf 98966247473176))) (node (node (node (lf 810733705035423890) (lf 1785946) (lf 810733705035423890) (lf 810733705035423890)) (lf 855785096552431766) (lf 990910679573217428) (lf 210015244501054)) (node (lf 4228128799) (lf 1564735) (lf 139103322218709) (lf 3391797)) (node (lf 56628003266595) (lf 116561924391109) (lf 7315431461) (lf 3359079)) (node (lf 4228259887) (lf 14832738501) (lf 16175161575) (lf 102265856147496)))) (node (node (node (node (lf 13423149193) (lf 131953475846196) (lf 13423149193) (lf 13423149193)) (lf 16174686381) (lf 53331750412361) (lf 1144046262184165550)) (node (node (lf 10330428900450345582600) (lf 139653010145376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416639129) (lf 51133398278171) (lf 3326217)) (node (lf 53328528793625) (lf 140200551866527) (lf 140202833862875) (lf 3547567)) (node (lf 10920724715757726105608) (lf 128107132035271) (lf 128108608430249) (lf 3359091))) (node (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 132506252353737) (lf 203416228479026)) (node (lf 10404368998033204142098) (lf 34638576115755) (lf 999919527894007962) (lf 3227927)) (node (lf 11476967587) (lf 5570617411) (lf 1585320401323032608) (lf 3408207)) (node (lf 10994520702001000833058) (lf 58829979607107) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 46730922074131) (lf 136352864600136) (lf 46730922074131) (lf 46730922074131)) (lf 12148170901) (lf 51132995624981) (lf 136904768684216)) (node (lf 10805813403) (lf 2072763) (lf 68725718556701) (lf 3309863)) (node (lf 10773132750418941878306) (lf 46734412161093) (lf 6913024035) (lf 3318163)) (node (lf 3288703013) (lf 6241787981) (lf 110016824881924623630434348) (lf 116558433779736))) (node (node (node (lf 30238247673875) (lf 1966192) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 123709622493385) (lf 17114579134)) (node (lf 6375596059) (lf 69823216705567) (lf 139103053717709) (lf 3522869)) (node (lf 96218610196643) (lf 1468216364308684866) (lf 195720318058532) (lf 3506535)) (node (lf 11879702695) (lf 1695823) (lf 17114734823) (lf 119858042454056))))) (node (node (node (node (node (lf 141841429446674) (lf 136350717116456) (lf 141841429446674) (lf 141841429446674)) (lf 1433767) (lf 6375989319) (lf 17114685671)) (node (node (lf 100615582834835) (lf 126458467762266) (lf 100615582834835) (lf 100615582834835)) (lf 31339638497305) (lf 136903762026649) (lf 3227907)) (node (lf 10805829783) (lf 12819325103) (lf 9298167940976408625308) (lf 3522871)) (node (lf 127005875314855) (lf 113263121064130) (lf 15638257891) (lf 3457387))) (node (node (node (lf 1679517) (lf 109963377180726) (lf 1679517) (lf 1679517)) (lf 3959857203) (lf 12396644407632502292552) (lf 1657386792527724592)) (node (node (lf 119307817394313) (lf 139653412798566) (lf 119307817394313) (lf 119307817394313)) (lf 12416622761) (lf 122610379350227) (lf 3293453)) (node (lf 15100813471) (lf 1564833) (lf 140202699612319) (lf 3227975)) (node (lf 128105521160359) (lf 128106595131529) (lf 1117024664621465800) (lf 3252619))) (node (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 6107603027) (lf 2039929)) (node (lf 120409073901723) (lf 12819325083) (lf 51133398294605) (lf 3162395)) (node (lf 12013887651) (lf 15235326147) (lf 1013431976714764448) (lf 3391829)) (node (lf 129205167038635) (lf 129206375243971) (lf 8389501035) (lf 3359103))) (node (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835947558) (lf 1531270608053633044) (lf 25502392412)) (node (lf 14832378013) (lf 1482909) (lf 123709890977949) (lf 3244331)) (node (lf 98967590576290) (lf 112713432342723) (lf 15504007331) (lf 3490145)) (node (lf 11879686309) (lf 14027432139) (lf 139104127639725) (lf 128653061865496)))) (node (node (node (node (lf 13020446866) (lf 102266661453876) (lf 13020446866) (lf 13020446866)) (lf 1369121227842879528) (lf 1712335) (lf 17114685615)) (node (node (lf 100065759912082) (lf 138553095848026) (lf 100065759912082) (lf 100065759912082)) (lf 11511025036863824265240) (lf 136903761928345) (lf 3449251)) (node (lf 12819095707) (lf 12819292319) (lf 53332690034719) (lf 3309881)) (node (lf 127005875364007) (lf 44535120453701) (lf 15503777959) (lf 3342701))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 3691405347) (lf 123709085573325) (lf 16175145169)) (node (node (lf 7969822186296669536392) (lf 139653681234026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 121510733373595) (lf 3244303)) (node (lf 1008894837821505688) (lf 1450145) (lf 1144037465621381278) (lf 3457353)) (node (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 59930565173291) (lf 3449251))) (node (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 6107586579) (lf 25233924152)) (node (lf 1286173) (lf 105015911276699) (lf 68725718605853) (lf 3211553)) (node (lf 29139809902627) (lf 14161633475) (lf 1859683) (lf 3539285)) (node (lf 129205167022243) (lf 129207314768067) (lf 68726792478765) (lf 3473791))) (node (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552530086) (lf 121510330671253) (lf 2089087)) (node (lf 1302559) (lf 16980025517) (lf 139103053766861) (lf 3309873)) (node (lf 56627600613411) (lf 112163609419970) (lf 7315677253) (lf 3424613)) (node (lf 1433647) (lf 14027432133) (lf 1135039063399415980) (lf 139648178307096)))) (node (node (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 16174686383) (lf 1695943) (lf 1144046262452797614)) (node (node (lf 13745439023113) (lf 131956428636256) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974297) (lf 1117015867454455960) (lf 3383707)) (node (lf 14966841503) (lf 105015911309487) (lf 69825364451359) (lf 3277119)) (node (lf 1035927981531652258) (lf 1477224663142137864) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (lf 12282405043) (lf 123709085556937) (lf 811091)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 16711622809) (lf 999920078253867162) (lf 3227925)) (node (lf 2886000675) (lf 5033730115) (lf 1585320401457348688) (lf 3260747)) (node (lf 58827831877675) (lf 1663051) (lf 15772442827) (lf 3219847))) (node (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363446580124630417428) (lf 14698569923) (lf 16712007864)) (node (lf 2214830101) (lf 1532085) (lf 68725987057741) (lf 3227941)) (node (lf 3020234789) (lf 4899512387) (lf 811043) (lf 3490139)) (node (lf 3288703019) (lf 5167996997) (lf 68727060930605) (lf 100065759117336))) (node (node (node (lf 954848893111279762) (lf 1835104) (lf 954848893111279762) (lf 954848893111279762)) (lf 855784546461073558) (lf 972894631594852500) (lf 210015244501054)) (node (lf 6375612447) (lf 34638576148511) (lf 123709890928797) (lf 3424565)) (node (lf 56628540137507) (lf 1630279) (lf 195720318304324) (lf 3408231)) (node (lf 3154468903) (lf 15906480325) (lf 17114734827) (lf 109962437656616)))) (node (node (node (node (lf 368669) (lf 136351522422836) (lf 368669) (lf 368669)) (lf 16174686377) (lf 62128917192783) (lf 1144042963649282222)) (node (node (lf 101715094462613) (lf 128658296356966) (lf 101715094462613) (lf 101715094462613)) (lf 16711622839) (lf 52232909905995) (lf 3178765)) (node (lf 53328528777241) (lf 140200551833775) (lf 123710025195679) (lf 3490115)) (node (lf 10920724719606218145800) (lf 114912455614601) (lf 136905372803273) (lf 3391859))) (node (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (lf 12550856883) (lf 1080978823360118984) (lf 1859795)) (node (lf 120407194837147) (lf 1414164371814629418) (lf 1810525) (lf 3277079)) (node (lf 15235063971) (lf 6644392003) (lf 123710025212121) (lf 3178833)) (node (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 1941613) (lf 3441021))) (node (node (node (lf 29139004465171) (lf 138551887888456) (lf 29139004465171) (lf 29139004465171)) (lf 12148056213) (lf 46734814781461) (lf 136904768684216)) (node (lf 10537361557) (lf 16980074677) (lf 105180088500219139439820828) (lf 3408169)) (node (lf 95119098552483) (lf 5167980613) (lf 7181459523) (lf 3375457)) (node (lf 7315267629) (lf 7315529805) (lf 139104396091627) (lf 1245208))) (node (node (node (lf 30238650343447) (lf 2031736) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136309) (lf 136904298930389) (lf 3162371)) (node (lf 6375596055) (lf 69823216672815) (lf 139103053717661) (lf 3359031)) (node (lf 100616656707747) (lf 113812943986883) (lf 1892455) (lf 3539303)) (node (lf 1450159) (lf 5436465227) (lf 16175128783) (lf 123156577386536))))) (node (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 1564847) (lf 12322848423588720623686) (lf 15772475599)) (node (node (lf 100615985504407) (lf 128657491050586) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119913) (lf 136904298930377) (lf 3326211)) (node (lf 12819112095) (lf 12819325087) (lf 1826911) (lf 3178809)) (node (lf 100617059360931) (lf 126457663258823) (lf 128108608643239) (lf 3506539))) (node (node (node (lf 1679533) (lf 116560447045686) (lf 1679533) (lf 1679533)) (lf 3557187619) (lf 12396716465226540220488) (lf 1657386792527724592)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 122610379350219) (lf 3326221)) (node (lf 10805813401) (lf 12819308705) (lf 1144037465621479630) (lf 3293511)) (node (lf 6789194545579406164104) (lf 128107668971721) (lf 1117024664621465768) (lf 3375481))) (node (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 5704933443) (lf 3080313)) (node (lf 120409073868947) (lf 12550824107) (lf 68725718605909) (lf 3277083)) (node (lf 15235113123) (lf 13624729795) (lf 1013431976714698912) (lf 3424597)) (node (lf 102816082649251) (lf 129207314784459) (lf 7315742797) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835947542) (lf 1531274456545656852) (lf 208915598770268)) (node (lf 1286293) (lf 2072757) (lf 121510733455565) (lf 3309867)) (node (lf 98967590600869) (lf 117111478853827) (lf 15772442819) (lf 3514795)) (node (lf 1450157) (lf 13758980293) (lf 139104396091597) (lf 131951596797976)))) (node (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 1369155862660497452) (lf 14966972619) (lf 17114652879)) (node (node (lf 100066162573463) (lf 139652607492186) (lf 100066162573463) (lf 100066162573463)) (lf 11511308765289750265880) (lf 1008925627771322520) (lf 3482023)) (node (lf 14966579355) (lf 17114325175) (lf 69825498701903) (lf 3359035)) (node (lf 819750800968704162) (lf 1477224663142154308) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 148439304618014) (lf 126456051843126) (lf 148439304618014) (lf 148439304618014)) (lf 3691405331) (lf 123709085573321) (lf 16175145137)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 122610245001371) (lf 3260687)) (node (lf 2617548835) (lf 104465954111648) (lf 1843297) (lf 3490121)) (node (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 1630362445917470794) (lf 3473785))) (node (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (lf 31339638464533) (lf 14698586323) (lf 25233924152)) (node (lf 2214830107) (lf 105015911211163) (lf 53332555767885) (lf 3277089)) (node (lf 2751766563) (lf 8338874188302428700867) (lf 843875) (lf 3359067)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 8389533805) (lf 3506559))) (node (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530070) (lf 990910679573217476) (lf 25636626526)) (node (lf 2214846491) (lf 16980025501) (lf 139103053766813) (lf 3326257)) (node (lf 56628003282983) (lf 116561655931074) (lf 7315677221) (lf 3457381)) (node (lf 3288719403) (lf 14832771277) (lf 1080994218401956012) (lf 98967321215016)))) (node (node (node (node (lf 11275534473) (lf 126455917625396) (lf 11275534473) (lf 11275534473)) (lf 11879686313) (lf 1827023) (lf 1080992568866095278)) (node (node (lf 10330428900450345598996) (lf 136354475212896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136901614297269) (lf 1794139) (lf 3178761)) (node (lf 8191210140627843104918) (lf 140200551866551) (lf 12913153249393756454942) (lf 3309887)) (node (lf 1384489) (lf 128106595147973) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 13825851550) (lf 138550679928886) (lf 13825851550) (lf 13825851550)) (lf 12550840499) (lf 132505178579145) (lf 811059)) (node (node (lf 50031738740763) (lf 139654620758136) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 999920078253801626) (lf 3277077)) (node (lf 6644129827) (lf 5570601027) (lf 1585320401457348640) (lf 3293515)) (node (lf 58827831894059) (lf 58829979623499) (lf 15772442795) (lf 3375485))) (node (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 14698569875) (lf 16711876792)) (node (lf 6241394717) (lf 1532077) (lf 68725987057693) (lf 3309861)) (node (lf 3557105701) (lf 46734412128323) (lf 7181492323) (lf 3277149)) (node (lf 3020251173) (lf 7315497035) (lf 8389501005) (lf 102264782405656))) (node (node (node (lf 954862087519248530) (lf 1884262) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 990909030104334484) (lf 210015244501054)) (node (lf 2080595991) (lf 69823216705591) (lf 139103322218701) (lf 3473717)) (node (lf 56628540203047) (lf 56629748359235) (lf 195720318304292) (lf 3424615)) (node (lf 4228243499) (lf 15906611405) (lf 16175161551) (lf 116559507521576)))) (node (node (node (node (lf 630813) (lf 138550545711156) (lf 630813) (lf 630813)) (lf 1080961229026328744) (lf 62127843418185) (lf 1974385)) (node (node (lf 119307280507029) (lf 131956831289446) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 12765570287955625001034) (lf 3195149)) (node (lf 1297054836638056472) (lf 140200551833759) (lf 140202833862863) (lf 3178821)) (node (lf 10920724719606218129416) (lf 128107132035269) (lf 136905372803241) (lf 3424627))) (node (node (node (lf 1812127763) (lf 1523770) (lf 1812127763) (lf 1812127763)) (lf 12282388643) (lf 1080987069898670284) (lf 1859763)) (node (lf 120409073885339) (lf 1414164371814629402) (lf 53332555817045) (lf 3408153)) (node (lf 11476983971) (lf 97322144410151951708749891) (lf 123710025179297) (lf 3211601)) (node (lf 102816082665643) (lf 12175328513094859710530) (lf 7584194667) (lf 3473789))) (node (node (node (lf 46732801122323) (lf 139651399532616) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 51132995510293) (lf 2072701)) (node (lf 1286299) (lf 16980074669) (lf 123709890978005) (lf 3522857)) (node (lf 99517145063587) (lf 5704851525) (lf 7181459491) (lf 3408225)) (node (lf 7315234853) (lf 6241755205) (lf 132507057873101) (lf 119856968712216))) (node (node (node (lf 1252017190694215698) (lf 2064508) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 31339772715033) (lf 123709622493337) (lf 3187075)) (node (lf 6375858207) (lf 69823216672799) (lf 9298167940976811344076) (lf 3408183)) (node (lf 127004935774371) (lf 127007083520195) (lf 196819494387782) (lf 3359083)) (node (lf 11745452199) (lf 5436465223) (lf 16175128751) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9a45dc1850b1d 0x18ec324879b0f8e 0x22fe34687bc917b 0x1aac01748c18cc2) (w 0x1a043da86aa9187 0x5dc462c005005e 0xf241a748c782ea 0x232e17b86709193)) (q (w 0x12ca45dc63f1175 0xa2466c3cb0a46 0x191a2f1c5e50bc6 0x1bf2467c6950f4e) (w 0x1ecc34e46fd8f8e 0x14468c0210cfa 0x235602f806711a7 0x235e2b383cd0b75))) (q (q (w 0x1a7a33ec67d0009 0x2366010869f8d06 0x91400646ab8d56 0x178a46ec24311b7) (w 0x13b401448df85c2 0x115c22a800c91c3 0x140ac88d091c7 0x23962b0864291a3)) (q (w 0x1dba473c17104c9 0x23ae2ba88e98d1e 0x952476c0c70969 0x1e643bc48ef80ae) (w 0x1604479c70311e3 0x205247bc26511eb 0x1ea247cc7e100ca 0x23f63b588fb8f76)))) (q (q (q (w 0x23fe32082c90969 0x522480c3eb0cd5 0x15442d9490382d2 0x241e1038036920b) (w 0x1edc484c7c70efd 0x15442e285ae9217 0x243e2fe8036921b 0x24460bf85990b1d)) (q (w 0x244e2a885bf0b61 0x1c7a48ac415120d 0x6ea48bc7310f66 0x154c00241ef83de) (w 0x2402341c6830d02 0x111431d490187d2 0x246e17180289233 0x15e248ec54f0aed))) (q (q (w 0x1f1c3b9491f86be 0x248e11282509243 0x9c2492c5910ca5 0x1bca493c235052e) (w 0x24a632688fb91f6 0x1952392c7a50e49 0x1eb43e5492b8552 0x1cbe348872e925b)) (q (w 0x195a497c76b0af1 0x1e9c3274931853a 0x1a5438749338d2a 0x195249ac2bd0e1f) (w 0x1e9436c4937853a 0x1dac2a785788db3 0x24e632687a90d16 0x1e5249dc4c10cc9))))) (q (q (q (q (w 0x193249ec7ab0f5a 0x24843d3493f91fa 0x1f1c3e249418afe 0x19c44a2c7a71287) (w 0x1bda4a4c64f128f 0x1eec3a2494b91d2 0x1d2c3b386f8929b 0x1d224a8c255129f)) (q (w 0x11943a4c76f0f32 0x24be345892e92a7 0x11944aac6910e95 0x8d4149827092af) (w 0x256e4a2864a92b3 0x192a4aec2e90051 0x1a4c37d495f8f52 0x113c26f84b48df7))) (q (q (w 0x8d4148826e92c3 0x25963dd87b892c7 0x25a633289678f52 0x13ec335496b8c9e) (w 0x25be159865492db 0xda423749718b32 0x25d61e584ba92e7 0x25de11a829704dd)) (q (w 0xcba4bcc23d04dd 0x1ecc362497b843a 0x25f634687aa8d8b 0x19c24bfc59d0ca5) (w 0x1d9c361492d925a 0x26062f480288d87 0x1cac4c1c7bb0ed5 0x26164ad866e8e57)))) (q (q (q (w 0x195a4c3c7bb0de5 0xa5c32b49898552 0x199434887c09317 0x1a343b046918e96) (w 0x1afe4c386be931b 0x1f124acc18512b1 0xc0c4bc48cf919e 0x263e2a7858092f3)) (q (w 0x15fa2c1c54f0b05 0x22fc3a349918a9e 0x265645f86f49327 0x26024cbc30f12c5) (w 0x250c3b449818bce 0x1a4e34986de9333 0x198236fc4230729 0x26763de899b8b9e))) (q (q (w 0xe524cfc63908c9 0x31c25d472b8e56 0x268e4cc866e9343 0x1aca4d2c4230a71) (w 0x25ea344c02f0d12 0x100433746b3854a 0x26a62e78662934f 0xc04357878f0e29)) (q (w 0x24843b44715805e 0x26b63dd86dc9357 0x19844d7c9430f6d 0x26ce4a687a89363) (w 0x1cb24dac12b015d 0x25f4323472d8f32 0x26e63d48646936f 0x11943a289bb8d16)))))) (q (q (q (q (q (w 0x18ca4dfc443137b 0x23f432349c183fa 0x243e2ff890e9387 0x247a379c9ad0de5) (w 0xac44da49ad8c6a 0x2716187867a936b 0x1e6c2d7849d0c75 0x1edc3bfc6950efe)) (q (w 0x13bc47049c78cce 0x19ac470c2e909df 0x179c17580289393 0x272e4e485e98bd2) (w 0x21d24e6c3f306e1 0x9b24e7c851090e 0xbac4ae49d18532 0x274e0c281ae92bb))) (q (q (w 0x1f1446549d58532 0x1f1633287b70d2a 0x25b64ae85e712d9 0x97a4ebc44f0969) (w 0xdc2135c13904d6 0x1cc24ecc34307ce 0xa1412a47318f66 0x234a4edc06502ae)) (q (w 0x11824eec3bb076e 0x1d261af85750e92 0x19844ddc9bb0f71 0x2786460876c93bf) (w 0x27961af89e38aea 0xcba4f3c06504a5 0x255423149e9861e 0x171433049eb8f62)))) (q (q (q (w 0x19f633f867c93db 0x15d233fc9530ae9 0xd7c2ba49ef9386 0x27ce032846293e3) (w 0x192a4fac8c10f55 0x1a7401049f78512 0x27e60b485808d3b 0xef24fdc06104a5)) (q (w 0xf5e2d985b107ae 0x1a022d9c6ab005d 0x16fc2ba46818f6a 0x1c024fec5510d57) (w 0x198a496c265125a 0xd842ba49ff8b8a 0x234a2e3c5510b8e 0x12ca500c4470892))) (q (q (w 0xd742ba4a038a0e 0x2816211862086bb 0x1b7a45fc8bf0ed9 0x22fc4ff46df86be) (w 0x27c41af8952940f 0x282e1e884ba9413 0x15da506c5510aed 0x192c3d4868b0ed6)) (q (w 0x283e4e185768ed7 0x247a508c2ad0ca9 0x1dbc48f49c39386 0x115c064476f8d1e) (w 0x285609e86429427 0x95250bc35f08c1 0x26343d54a1982ae 0x1c004856a8f57))))) (q (q (q (q (w 0x1a543cd863a931b 0x153c0ba85808d2b 0x27ae4f5864c8f37 0x252c48f4a1b80ca) (w 0x1dda50ec15704a2 0x1eb43804a1f8f5a 0x994510c7cb0e03 0x289621185349447)) (q (w 0x952513c1710b01 0x1eac3234a2980ca 0x1d1450b4a2b944a 0x1f2c33747458d16) (w 0x19ba346c7770d1a 0x16dc1694a2d919e 0x28be0ab891c8b6f 0x11d2518c98d0c85))) (q (q (w 0x1d8c29a4a3386a2 0x28ca347c7970d1e 0x155c2bf4a3380ae 0x28de4b2875e946b) (w 0x198451cc9af0cdd 0x1e463e387909477 0x192451ec5cf13e9 0x1a2c3dc8660947f)) (q (w 0x29063db86608d17 0x15d2521c29d065d 0x31c5054a458b9e 0x17043304a0b8012) (w 0x1d963b38764948f 0x8ac3398a2104cd 0x1b3c08f4a2185ee 0x292601786af0f1e)))) (q (q (q (w 0x1de63cc87790afd 0x191a525c651065d 0x28f432349419282 0x1ab6356802e947b) (w 0x1d1632387450f51 0x1182526c5bf1419 0x1e5a4d9c6471366 0xacc2d447978f32)) (q (w 0x24ce4998772949f 0x27c2528c2f30ce1 0x322529c54f0b9e 0x16e41694a5580a2) (w 0x295e2e786208b73 0x1f32382c71b0e09 0x1eb4360471b8ef2 0x1db63d6876c8d83))) (q (q (w 0x1e4a3bcc23d0c85 0x1d1a345c6210d16 0xd7c460c4611182 0x1d1e3d6874694b3) (w 0x99252cc5cf14b1 0x26ac2ba4a5b91e6 0xd0c1e849ab8afe 0x297e4a5825094bb)) (q (w 0x1aa2475c8eb0f41 0x37c25c46a98f66 0x153c2a8889c94c3 0x12dc1a683d094c7) (w 0x297c517434d896a 0x23ac48c4a6582ae 0x88c41148eb86be 0x167c4b74a67844a))))))) (q (q (q (q (q (q (w 0x285e2228a1692df 0x1d2c48c87670f45 0x1d2e1af844508c2 0x18ea47bc55711ed) (w 0x167c508479d8f3a 0x1d262a787489233 0x2846186808704dd 0x29a612f80e700e9)) (q (w 0x29ae21185c10c41 0x13e627b84f90051 0x13f627e84fb0051 0xa2536c4d70cc9) (w 0x12cc0f580df1202 0x113c27489d714df 0x9401185ee94e3 0x29d60c5827494e7))) (q (q (w 0x29de11582f7057d 0x1dde3d687770b01 0x1ba253cc18504d9 0x28c253dc02f0d52) (w 0x9c2f64a3180a6 0x25943c945eb8bd6 0x188c53ec6630bdb 0x2a062d1865a94ff)) (q (w 0x69a3b9c7910ee5 0x1e46311814b0412 0x198a541c50b1459 0x198a542c7bb0f72) (w 0x13043304a87935e 0x2a2e00a80a69513 0x168c546c48d0cb5 0x7cc0f88264951f)))) (q (q (q (w 0x8434f86ea9523 0x1a04002469f841a 0x1bae26a86608d03 0xcba549ca7d0c41) (w 0x13044314a958212 0x2a662e08662952f 0x1ee63dd87b91351 0x1a9254dc6350ae9)) (q (w 0x94a352c0210eb6 0x14443394a9d81b2 0x2a8628d867a953f 0xa2354c6a9005d) (w 0xda551c5df0bc2 0x2a9e2fc8aa58bee 0x151a04bc059012d 0x2a143d44aa98872))) (q (q (w 0x1e063dd87809557 0x2c237ac7ad0de9 0x2aac3254aad802a 0x1e163cc87849557) (w 0x151c2a0812b0925 0x2abe1e585ba8f33 0x29e2558c015015d 0xf9c52e4ab3847a)) (q (w 0x7560ea81ee94bb 0x28420f7c5651221 0x8fc53a49118536 0x29d615b8a8e9423) (w 0x282a135c23f04d5 0xa2450d4a0b88ae 0x28c60288a309437 0x23aa4d5c54f1355))))) (q (q (q (q (w 0x1a140024a8f8aa2 0x1634380048d0b 0x82343c6a30041 0x1a9c01046a18d42) (w 0x1a8e357802e8043 0x402017c6b1005d 0x1c7419f41018d92 0x101e39d8406867f)) (q (w 0x18ea353c7a10c75 0x1e8c31d46af8f3e 0x1ac63b387548c77 0x1d3a19fc767067d) (w 0x1eec38846c98f8e 0x1c763dd87508e23 0x1aba39dc7bb0f39 0x1ecc37046af8f5a))) (q (q (w 0x1b8e3da86e28dc3 0x1ad2399c7b50e65 0x1e9435d46b58f4a 0x1b563d286d48d77) (w 0x1cd2342c7a50d09 0x1e3c34347358f1e 0x1a8e3c786a28d0f 0x1c9a368c75b0da1)) (q (w 0x1d6c39b47278eb6 0xbe3ad802e8e6f 0x1bba34dc7190d35 0x1c6400246ef8e32) (w 0x8638c8020800b 0x196238cc1551239 0x1d46240874f8b2e 0x1d5612f81e902c5)))) (q (q (q (w 0x55c491475b80da 0x1e3e01280c88ecf 0x173c3b389950cc5 0x1c11d875a8f3b) (w 0x8ec22986428eb7 0x11d4074846e8f3f 0x159c2b4800c8f43 0x1e963b3880a8f47)) (q (w 0x190a3d6c1130115 0x149a3d9c4510ace 0x190a293c52b0066 0x14b2295c5690472) (w 0x105c30d87b58062 0x1f1e17b86728f77 0x2ad62e785c5114d 0x15d255bc5510ae9))) (q (q (w 0x2aee5318ab98b8a 0x32255ecab71159 0x17144564abf821e 0x155c2c04abd957a) (w 0x80410281489583 0x2b16084812c9587 0x2b1e44d84c1111d 0x1f42564c5c51061)) (q (w 0x1f52565c2830502 0x2b2e56587f10516 0x16ca566c96713fd 0xec2567c421083a) (w 0x222a568c40b0826 0x992569c8970982 0x142c43942658456 0x1fc256ac88110ea)))))) (q (q (q (q (q (w 0x202a56bc7ef04fa 0x2b5e56b8281050e 0x261c3b34ad98c92 0x1fe456dc64b0f52) (w 0xa1c4094add9026 0x2b74570c7f915bf 0xefa571c83f15bb 0x1a5424f85530aa2)) (q (w 0x248c1e986f10d92 0x269c461873312ba 0xbe417d82250a6a 0x1bd44914ae58ce6) (w 0x1d4a572cae50ec2 0x35425084630e8e 0x1a8c367811f019e 0x12fc29a8537134e))) (q (q (w 0x2b8c43e40cf888a 0x21e4302887681ab 0x21da3a9c54f0aa2 0x153c4334ae38a9e) (w 0x1182574c73b15cf 0x2bb62678aeb86c2 0x1952577c9871245 0x21dc4288af18b2e)) (q (w 0x11842a7827706be 0x8944a6873b15de 0x33c1428ae495e7 0x1f2433982fb05f2) (w 0x21d425f8af30ebe 0x55c222888110fe 0x2b960028728819f 0x47c1df87350d9d)))) (q (q (q (w 0x47c34386ce877f 0x33e56a80ce8d9f 0x1f1c39ac73b0f91 0x2bde11f819095eb) (w 0x33e43980cf0ff1 0x19ac57cc2eb0bc5 0x204c067886095f7 0x2bf61518654819f)) (q (w 0x35433d80cf107d 0x35615a8656819f 0x111425f8af30f91 0x204c43a867302ae) (w 0x2b5444087f910e6 0x2b7c3244aff90c2 0x2c06112873a95bf 0x25f443e8adf0ff1))) (q (q (w 0x2bfc44086730f96 0x21da56fcad5107e 0xa8c2cb882911ce 0x123432b865304ee) (w 0x1941af87dd10a2 0x1a5257fc46308c2 0x1bfc57f87430ea6 0x111411284bf15e6)) (q (w 0x21cc409887502ae 0x21a23a9c2f30ff2 0x153c2a888670c0a 0x1d4e3a9886095e7) (w 0x21f257fc28715b5 0x20fc3a98add95ba 0x33e06782f315be 0x2bec3a9c4fb12b9))))) (q (q (q (q (w 0x2c0e2cb865295bf 0x121406a4b058902 0x2c2613b8252960f 0x195a585c0b911a5) (w 0x2c3e2428b0d8546 0x248a588c5910ca9 0x55c58387dd050a 0x204c33787cb0dea)) (q (w 0x2c4e56a88810ff2 0x16ca58ac2870c91 0x2b7258bc2fb05f2 0x149c15c80cf1626) (w 0x2c4e56f8856819f 0x197258cc7c90cdd 0x12fc231465d856a 0x108c42b4b1b80ca))) (q (q (w 0x5c45604b1d914e 0x2c860a98250963f 0x1574591c44b0e75 0x15e45198254964b) (w 0x55c519c983130e 0x19244a287c6964f 0x176c010878c928b 0x2ca622686848f1b)) (q (w 0x19f2595c0650fa1 0x27ca596c4470892 0x9524a8c06512a2 0x11742bc4b2f9296) (w 0x2cc612a845d8c6a 0xa1c590c2251641 0x134c26788d89667 0x13162628aea899f)))) (q (q (q (w 0xdb4014834314c1 0x11cc23b848107ea 0x29860f5844f09d2 0x12e459ac045157d) (w 0x298407380291202 0x19ac0f5844f14e2 0x103c52e4a6189d2 0x2cde4708afa94e3)) (q (w 0x29be3358a6f0969 0xfd425c8b3508ed 0x29bc175895d1202 0x19ac22782b9166b) (w 0x55c2bd4b3989d2 0x6260c480369677 0x2cf62e884210c41 0xafa59ccb3910c1))) (q (q (w 0x21fa59fc25301a2 0x94a59cc0cf1672 0x2c0a5a0c22500ce 0x1bd43b34b43891a) (w 0x1fe433787cb168b 0x2d260b48ac0968f 0x21e25a5c1570ff1 0x110c34a8b4d8aa2)) (q (w 0x2d3e2f1866914de 0x248c37889c905d6 0x2d1c2838b4b044a 0x2d462cb8936968f) (w 0x178c4188a6310ae 0x15ec2bb835f0aa2 0x55c5a9c5bd05d6 0x1f2c3b682791392)))))))) (q (q (q (q (q (q (q (w 0x2d3c3b44b558cde 0x2d54283815716a6 0x2d1c17582791392 0x14d25a3c2250ff2) (w 0xd5c2304b4f934e 0x17c4f54357888e 0xd5c3428b538892 0x1ab4461869d099e)) (q (w 0x144428782f90d52 0x250c4a6866f0ce2 0x1ea44c38b410f4e 0x2bbc0ac81510c96) (w 0x2bbe402864b0f52 0x11825aac3390e75 0x21f24d6c35f135a 0x2bbe5a38aef15b6))) (q (q (w 0x21f25abc35f08c9 0x2bbc5a38b59850e 0x2d1e127891e95df 0x32577caef0ff1) (w 0x22025adc23f0482 0x33e59c80cf15de 0x202577c13f039d 0x11243404081807e)) (q (w 0x33c43f4b39888e 0x155434140cf90ea 0x1a741ab86808d07 0x2d762a8881886af) (w 0x13a4335844f1669 0x33e0678812966b 0xd5e35483571185 0xd5c5a7c50f169d)))) (q (q (q (w 0x94c0a6805f06af 0x8944918b411642 0x1bd43a382f905f6 0x1d943db89430f7a) (w 0x2d6426886650f82 0x2ec0de82c096bf 0x1a5436286e10aba 0x116c34e86a10d0a)) (q (w 0x94c1f1814d00be 0x198c59989231682 0x25944c387110cca 0xa1c11287a90f4e) (w 0x2d7c44b82870c92 0x157617c82fb092e 0x1344362c9bb0cc9 0x15762ae87fd100a))) (q (q (w 0x1994599cb450f79 0x1aba5b0c4d116bf 0x1db4461868308ba 0x55c12b805f0f7a) (w 0x1bd417c82fb044a 0x1f043b28b4f0f7a 0x134433287b71286 0x5440ac835688bb)) (q (w 0x2d04129805f1286 0xbe417d82251246 0x95c0a88b3886af 0x1c1c147806513e6) (w 0x8945a786a91186 0x1d9422e83570c8a 0x1f043a386f51286 0x134433287bd0f6e))))) (q (q (q (q (w 0xd5e17c82f705f6 0x1a9a22ec59d0cb5 0xd5c43a4b6391e2 0x118a1abc0cf0aba) (w 0x95a2aec44900be 0x250c3384b6580ce 0x13443328b678f6e 0x76449a86f096d3)) (q (w 0x2da443a46f19642 0xd5e44080cf06ae 0x230c4d3811f0a71 0x1b363e587610d9a) (w 0x2ea3b0c5d911b1 0x94c343803b0d8e 0x234a49ac2251642 0x2da64918b21029a))) (q (q (w 0x230c5b5c50f0cdd 0xbe417d8b2111b2 0x1f2c33284d514da 0xb0405989d696db) (w 0x2db25b7c8d903b2 0x2dbc4304b6d8f7a 0x894283850f1186 0x1d825b7c2f905f6)) (q (w 0x199426a866314da 0xbe417d8b6f0d9a 0x12f43318a6d0e26 0x1b363de866509aa) (w 0xb0405d8081012d 0x1b1c35e88d903b2 0x143c29986a31186 0xbe417b82fb044a)))) (q (q (q (w 0x198c53684970cde 0x1b0c366866509aa 0x1ef43e58b6d0df2 0x16b40de40818e26) (w 0x13543678538812f 0x14ce2878b4f134e 0x20235ec4850fb9 0xd5c5ac8081968a)) (q (w 0x14cc46146cd819e 0x1af4498453391b2 0x1b3c58387d48d9f 0x1b3443082f7050a) (w 0x2061ab80cf0102 0x1b363e087650a6d 0x1bc2040c0810ff1 0x24d415f46cf844a))) (q (q (w 0x1f2c3e486f50e22 0x89433284d50ce2 0x1c3c59f46f18a22 0x29b43de87b70dea) (w 0x26400784268df3 0x1a40de85c10a72 0xac01680f701de 0x24d439f86b50dce)) (q (w 0x1a84352814d0076 0x94c15f82bd11b2 0x1bd438887651246 0x1f2c3e487cf0d82) (w 0x135436786f10ce6 0xb611286650cc6 0x2ccc01682250df1 0x1af432b402d892e)))))) (q (q (q (q (q (w 0xa1c142809990fa 0x1fe4430802d04ee 0xb61ab80cf0102 0x2c840ee86f3033d) (w 0x1a1c3ab408182a6 0x1afc04d40ef89ba 0x3bc06b80d913f6 0x199433183e30102)) (q (w 0x214c0078b33044a 0x195c58384810fc2 0x219456d8897053a 0x1f82040c2f7105a) (w 0xa1c1428897160e 0x2064328081029b 0xafc12986f50e25 0x1b3c07780d301b2))) (q (q (w 0x894332866307c6 0x2194040814d16ce 0x125c067802d0ffa 0x2ea016c88106ae) (w 0x1fb201fc0f7007e 0xa1441c88b7161e 0x19ca040c279050e 0x142c33280f7935e)) (q (w 0x1304439414d8982 0x1bec3e1866502a7 0x21d401680cf0ece 0x134454b419f8ff2) (w 0x109e56a866e86af 0x14dc29a83d9077d 0x250c21343bf88c2 0x2641ab86650f6e)))) (q (q (q (w 0xa1c14280cf005a 0x19ba04cc19f04ee 0x28e433244279286 0x2b5443284c709ab) (w 0x20b444b87e1161e 0xb406780991106 0x67c142828704f2 0x157c33e40998ff2)) (q (w 0x47c1fe86cb077e 0x2dc19e85370a6a 0x127c25080b50172 0x111414286af15aa) (w 0x223c44d822516c2 0x1edc36487bd0e8e 0x2b1c33287c10eca 0x20245638b5e8173))) (q (q (w 0x202405c88710102 0xb6067802d0132 0x2364040c5d90cc5 0xb601688128133) (w 0x230a05cc5d90e31 0xaf2067c2fb05f2 0x28620cfc66303b2 0x261c50c433d80ae)) (q (w 0x8944fd43bf8f52 0x1a8c3ac851687fb 0xefe1df8b1489bb 0x83228bc2251539) (w 0x108c310862903ba 0x37402280728d47 0x14e41ed85368d6b 0x1b0608784b88d7f))))) (q (q (q (q (w 0x190a250c0b50941 0x1b3e11f86cb8ad2 0x107e20f85c30c41 0x190a250c4c30941) (w 0x25aa2e1c4570482 0xa1c3fc46f189a2 0x1b0636084b28de7 0x1d3a37cc6c90eb9)) (q (w 0x1a94373474f891a 0x199451b85348eaf 0xde438d866e8eb3 0x1d762278ad48e37) (w 0x94a3b0c4d110c1 0x1ee43e447c3932a 0x25e09b8096911f 0x4de22784e908e5))) (q (q (w 0x11da49ac54f1149 0xf84310499580ae 0x1b3433243e18842 0x12d435a84768843) (w 0xd0c1f3836c8d9b 0x156c0b685809433 0x2a5e0b8826482db 0x6740cd81db041d)) (q (w 0x2b1e51b8660953b 0x11922eac5d50cc5 0x8945b24adb80ca 0x109401087409643) (w 0x2cfe2ab873a9667 0x2bec5a2c2e909f1 0x2bfe57f887c96b3 0x19c25b0c35f13f9)))) (q (q (q (w 0x1e5c31042f985f2 0x2db647486a696cb 0x1fe25b7c9a313f9 0x253c2324aff95fe) (w 0x29360ab8a4c929f 0x1db45ac8b7190f2 0x21fc3378b738f96 0x25725bac02d10f6)) (q (w 0x138c4e4854107e2 0x1dfc3b44b779056 0x15443bfc5bf149a 0x141c5bb8b591062) (w 0x2dcc11289311196 0x2d5e0328b5696e7 0x21e437b88e91499 0xa140328b5904aa))) (q (q (w 0x11f43ee886102ae 0x89443d8b730916 0x113c26f847296e7 0x2dd45b9887e96ef) (w 0x10f257fcaff005a 0x102c1f68653073e 0x13cc23c854b0a8a 0x2dd6095854496e7)) (q (w 0x1fe24aac9550c75 0x133458b4aff95fe 0x79c10f4b798996 0x2df614287dc96f7) (w 0x33c46c805d0d05 0x95c31089a707b2 0x1e5c4a185771676 0x1edc105876d0dea))))))) (q (q (q (q (q (q (w 0x198c53f87bd0f7e 0x21ec11281570b9e 0x173c5b3866280bb 0x17657f887b00ba) (w 0x82e09881d70379 0x1944fb88fb04a5 0x23ee02e87f88d07 0x152a4d3c04300e5)) (q (w 0x144c3374a7f8872 0x2bfe23e89308a27 0x94a48dc2e51235 0x6b25b3c0590452) (w 0x9a25bfc1850542 0x230a5c0c26703f2 0x325c1c40501fe 0x188a5c2c5630aca))) (q (q (w 0x7e40f9898f0ee6 0x1efc33147738b9e 0xe345c3c57511d2 0xe362a785cf0c42) (w 0x29f25c4c8d91705 0xdea1c6c38d0b9e 0x10925c5c4050666 0x1efc33083db0a62)) (q (w 0x1ca45c5857511d2 0x188435486890e7a 0x1dcc07f854f0b9e 0x19bc202838d0ce2) (w 0xa5c136438d911e 0x173c53e838c87b7 0x15fc5428774871b 0xe362e7854f071a)))) (q (q (q (w 0x1cf62aa82270e75 0x15d23b9c15111a1 0xf541b1488f96da 0x38c0738b7291a3) (w 0xfc4195854a94fb 0x19ac0f58a7d0052 0x18dc1284a7d89e6 0x2db45264b738aee)) (q (w 0x260c3c94b6d8aa2 0x7d409a81ba9717 0x2e3e0818542971b 0x2e46310893d0c91) (w 0x5c43b489210b01 0xb4a5c9c54f145e 0x1dd42c04b9583c6 0x2e6639d86fe972f))) (q (q (w 0x1ef45cdc76d0ae9 0x2e7e1a08388973b 0xa258dc4451635 0x19ac16f82e107ea) (w 0xa25d0ca6109d2 0xeca177c2ed05de 0x5645064ba38b3a 0x2e9e20784b8974b)) (q (w 0x19925d4c6950f6d 0xd644694bab89a2 0x2b1c5124bad86c2 0x2ebe184867a958f) (w 0x253a5d8c63508c9 0xd7c48f82550c6a 0x155433e494f82ae 0x23d41324bb38aa6))))) (q (q (q (q (w 0x56a47ac54f02e2 0x1daa369cb2d0da6 0x15443b54bb582ae 0x11823b5c28702ae) (w 0x2ede4a6873b0ada 0x198222fc45f04a9 0x19c25dbc965176e 0x26ec33142fd85fa)) (q (w 0x60418582729773 0x2ef61848aa09777 0x1a0a5dfc2c7039d 0xbec54f4bc18512) (w 0x2f0e0fe821e953f 0x19ea5e2c6950f4d 0x28f25e3c3130a42 0xc9c2a24bc989a2))) (q (q (w 0x2f362a888bc9797 0x1bc25e7c3350779 0x48404846f184fa 0x113c23b4bd1815a) (w 0x2f561ef866097a7 0x19ca5ebc5d71676 0x3f617f826701fa 0x230a17fc4bd0cc9)) (q (w 0x5c45cb4bd99672 0x2f763408b8297b7 0x15fa5efc5990cb1 0x72c1694be1880a) (w 0x1114263846297c7 0x2f9e263866497cb 0x2ec61af8bb113e1 0x10a21a9c35311a5)))) (q (q (q (w 0x112439d4be987fe 0x80c0c84beb845e 0x3cc07a86728407 0x2fb620b84b281eb) (w 0x195a5bfc59916fd 0x18dc48f4bef88fa 0x19ca4a7c157129e 0x13343324bf18a2a)) (q (w 0xd7c4a9894e97e7 0x254e085808a929f 0x253a5fac59f0cb5 0x121c581494f80ca) (w 0x1674243865297ef 0x544113825497f3 0xa641818ab297f7 0x2ffe0a788d297fb))) (q (q (w 0x2ffa600c16f0b01 0xeb238cc91d0e32 0x1dca5ffc43b0b26 0x4b23b9c36106b2) (w 0x7840e740e581ca 0x300e06f80c883c3 0x191a5dfc1e3177d 0x120c0394bc5978a)) (q (w 0x2d965b287ae980b 0x29a2603c3f506d9 0x20fa024c25f0092 0x1ca54bc877152e) (w 0x13c3d64c0981ce 0x113c5d389d69817 0x192447e89fc974f 0x303e21d854a981b)))))) (q (q (q (q (q (w 0x19ea608c21d0c65 0x175c1ae4c138626 0x10ec23d854086bb 0x305e22288bc982b) (w 0x260633582e11301 0x30664c082df09f1 0xa2594c44b1651 0x1f3a60dc3f701d6)) (q (w 0x5c1d646b18d62 0x15bc39d4c1d891e 0x7ce0f98670983f 0x9ba610c1cd0b75) (w 0x2112611c2710406 0x16ba612c823163e 0xa8432a4c278b7e 0x5e2615c59f1853))) (q (q (w 0xeca36dc02f0db6 0x11ca616c3b1173e 0x8dc3214c2f80e2 0x2bc02180909863) (w 0x1343214c338162 0xd14603404d809e 0x30d613c8a64980f 0x15d24f2c4d113c9)) (q (w 0x108c1af86211716 0x1e4c4b28a46986f 0x12e261cca6b09a2 0xd141b84c3b818e) (w 0x30fe2638660987b 0x2aea460c5c11181 0x278a620c5c513c2 0xa641374c438b9e)))) (q (q (q (w 0x175c3304c458c7e 0x31262e28576988f 0x312e32388fd0af1 0x69613a81a504dd) (w 0x14da1a5c34b0711 0x1944cf4c4d8236 0x29a2341c2890d06 0x283a4cfc25f0086)) (q (w 0x1945044c4f8b7e 0x314e1e684b298a3 0x23b2200c4010c41 0xa6453c48ed88ae) (w 0x315e22a864298ab 0x2bde1378af704e5 0xd6e26c835b08c1 0xf6a62cc4db0cc9))) (q (q (w 0x59c0a44c5b846a 0xf8c1ee853a98bb 0x2a6e54d84608a77 0x1ca62fc00900e5) (w 0x15d2630cb071312 0x318e3d4854f1306 0x319633881f9131d 0x2742627c551189d)) (q (w 0x4bc2bb4c67861e 0x13446214c698aaa 0x88c1344c6b86be 0x1bbe377820c98db) (w 0x2dca5c9c5cf1725 0x2ab25b9c983130e 0x31be155848300e2 0x2a6a638c17d04d9))))) (q (q (q (q (w 0x11ca54dc94d1306 0x252c4914c738906 0x252e13c81571676 0x279263ac30f04d9) (w 0x5040c749e58a9e 0x1c4155825e8283 0x19413d8252831f 0x267c0038c228557)) (q (w 0x9b24cfc23514d2 0x14d263bc23d062e 0x99263cc50b0982 0x8ac59f4c7b85ee) (w 0x31d61488c7498fb 0x7824a9c04b12a5 0x5145df41e18276 0x2bbe0ff8aee828b))) (q (q (w 0x234204bc1d9012d 0xa645dd41d9866a 0x23462b48c20866b 0x2ed25ddc551184d) (w 0x19b40164bbf850e 0x23ee12488fa9843 0x140202ec66d00b9 0x185227fc4ff004a)) (q (w 0xa2280c613006a 0x17245d2461381ba 0x2aee2d58aba8c2b 0x23ea5d2c2491841) (w 0x65c02e48fb8cda 0x309e1ab866080bb 0x6ba63fc205006d 0x540d84c81802a)))) (q (q (q (w 0x321608889149907 0xebc1d883ed06e1 0x1522644c389190f 0x81c30b4c8b8256) (w 0x323e1898036991b 0x324e1038c918c16 0x44c63f4c958cf6 0x32663008c8e992f)) (q (w 0x6041364c9b840e 0x2d8e5b18a34993b 0x12cc07083f30a09 0x10fa64fc9d90976) (w 0x1412650c40907ca 0x12cc0708ca387de 0xfe2652cca10976 0x220a1ccc399073a))) (q (q (w 0xd5e1ab8865098e 0x15d21cec54f1885 0x12c06448838a9e 0x32a62e78846994f) (w 0x322655c0230a09 0x32b625d84b301c2 0x1fca3d2c7a50fe1 0x2e4c4114caf82ae)) (q (w 0x32c642387f31086 0xf42659cba90cc1 0x8ac4054cb587d2 0xd044e64cb7901a) (w 0xacc00b8ba30762 0x121c22e8541056a 0x2ae25d1c59d0876 0xa741364ab98aa2))))))))) (q (q (q (q (q (q (q (q (w 0x32ee18880369973 0x27b265ec3b51219 0x1f2433b4cbf9472 0x26aa661c73b1983) (w 0x5fc0d649ab86be 0x331e64d867a998b 0x206a664c18113a1 0x49401b4ccb871a)) (q (w 0x333e31a8a58999b 0x32ea668c11100a9 0x16843194cd38626 0x5c40ba815a99ab) (w 0x32062d08c8099af 0x329a66cc54f13e1 0x240454ca78216 0x3376121800c99b7))) (q (q (w 0x45a5fac2b317e9 0x8040e74cdf811a 0x139c25c41cf8b76 0xa5c021875499c3) (w 0x338e1208007124e 0x13d627884f50051 0x153c0ab8a5f0af1 0x106c1c94a5f84f2)) (q (w 0x384653439386f2 0x9c4642858e8837 0xea42468016990b 0x27b21d4c597075a) (w 0xfbc21e4ce589a2 0x9d2673c5450a92 0x149401b4ce998fe 0x7a40b24ceb8a46)))) (q (q (q (w 0x31262a88c4899db 0x114c12f815f0019 0xa2677c64108a2 0x942678c4eb09ce) (w 0x2fc0144cf382b2 0x225c25f888a99eb 0x33e616a881299ef 0xda67dc9ff10f1)) (q (w 0x26a443d4cfd821e 0x340616d887e99ff 0xa227ec2df09f9 0x34161708d0385be) (w 0x341e16c82d70051 0x21e2684c5571179 0x72401b4d0b95be 0x21dc68488788393))) (q (q (w 0x34365e380369a13 0x1992687c38d10ed 0x251c28985d516f2 0x1ea43d389651286) (w 0x27441488adc8a27 0x232c179882904da 0x274644086450ce2 0x2b7633585e705dd)) (q (w 0x2b025bcc5bf10f1 0x21c08b468d8d1a 0x1962091c123063e 0x34462d184810542) (w 0xa2689c4570019 0x345625980bf078e 0x12d268bc44f13ae 0x6141384d159a2a))))) (q (q (q (q (w 0x346e30080369a33 0x8ec68ec2390019 0x11fc27a84729a3f 0x1d4011816289eb) (w 0xa4c64e416394d2 0x2fa41ca4d21846a 0xb9409643918722 0x348e3008c7e97d3)) (q (w 0x349611a829314f1 0x1a82693c3cd039d 0xc2c01b46d58daa 0x4544834d29861a) (w 0x321462a4d2b882e 0x34be14c8d189a5b 0xc7c698c08704e5 0x34d610881a69a67))) (q (q (w 0x22ee2cd837f1175 0x34de23b809f08dd 0x1e8623a87a100e5 0xc7618e831f006d) (w 0xeb218fc019034d 0x2d45854d3993b2 0x2c2e34c8010816b 0x331269dc2330d29)) (q (w 0xf941a74cc582be 0x21ca69ec365075a 0x35062308d3f888a 0x15c494c92904a5) (w 0x297425c4d4388ee 0x6ba6a2c44f174e 0xcba6a3c21d0b2a 0x352e1088d498616)))) (q (q (q (w 0x1dd25b1c55716c5 0x314a6a6c5b10f02 0x24cc4c74c5388aa 0x9401382f09267) (w 0x16fc2a8888e9a9f 0x354e323887c9aa3 0x29ac4164d558f52 0x355e41288331062)) (q (w 0x21ec43c84d11181 0x21e2460c87510c2 0x260c6acc87b13fa 0x22aa6aecd551ab7) (w 0x2dbe45888b916de 0x354a6afc5511895 0x35726b0c8e90f5e 0x313c4554d6391a2))) (q (q (w 0x359e45888b51acb 0x358e1a889d91ac5 0x1ebc3238671116d 0x35a63b488e91286) (w 0x190a6b5c9990ae9 0xb145d34d6d8aca 0x14026b1cd631adf 0x13444d94d7191a2)) (q (w 0x2306460887e9ae7 0x35d60a483030325 0x27641b785971ae1 0x358e6b183090016) (w 0x297a0c9c1930291 0x201c41b881f0446 0x2e2c5354a5f9146 0x226c42f88ad157a)))))) (q (q (q (q (q (w 0x35c46b5866e9ae3 0x21fc5318ab510f6 0x358e6b78d629aef 0x35d26bcc2c50971) (w 0xb0e01a82430586 0x18f416182d502cd 0x9c2c985a11af2 0x2c1b889d906de)) (q (w 0x191c45042c39ac6 0x21c46b9889a9ac7 0x35526b9c8b71172 0x23f455e492f925e) (w 0x23f645b88b90c8e 0x22d433889991575 0x2ae445a49999152 0xb0a6bac6471152))) (q (q (w 0x55c40042c39ade 0x298c2bc8abb1032 0x35e63e586729adf 0x12da6bdc417096d) (w 0x3246bd4d7d8a46 0x1c0058371004a 0x35fe161803313b2 0x3606434868d10cd)) (q (w 0x21f441486f11025 0x27f445546f190ea 0x361611282be9b07 0x22c26c3cab50ae9) (w 0x260c6c1cd871b06 0x11ca6aacd551b0f 0x3245d34d898742 0x2c003836d004a)))) (q (q (q (w 0x362e01982c31afe 0x3226c6c02d1095 0xe344234d8f81ba 0x3646016884d1086) (w 0x363c2394d939b1a 0xcc2278007174e 0xb0c6bf8d8b0742 0x45408684b68587)) (q (w 0x26664cc88b69aff 0xb0c4ec8d7f120d 0x365602e881c9b17 0x2ad445585bf1161) (w 0x1f2c3b68d829b2f 0x366618d80369b07 0xdb26cdc1c70291 0x3c3954d9d9b12))) (q (q (w 0x11f4296472b8846 0x368613e8c0c9b3f 0x368e08a810d13ad 0xb0e1618d8b120e) (w 0x362e1cf83ed06e5 0xdbc1b980090f1d 0x2af655e88b88f1f 0x198a6d2c38d115d)) (q (w 0x1aac4584da7956a 0x343c43d46ab9156 0x361c3d44d0f90fe 0x1146c74d878c8e) (w 0x22b44fe88b29b1f 0x14b4192854a9b53 0x12cc3c783a10622 0xd401888e30972))))) (q (q (q (q (w 0x36ae6c589d90586 0x22a445a8ce5112d 0x25f44b2864710da 0x23f433987cb0f92) (w 0x226a6d6c5070a32 0x217c45c88b31872 0x1d526d7c871115a 0x238c2594db18522)) (q (w 0x36ce4ec80370a46 0x27646dac8e30971 0x364411a87549b6f 0x16742cb85a310fe) (w 0x12cc28c8dad053a 0x1e3c6c7803711c6 0xd446d983211b6e 0x19ac4ec8d7f05e6))) (q (q (w 0x323c7c2c31b56 0x344c25c8d91818e 0x12e26d9c9d91b57 0x1e3c1628db308aa) (w 0x36723c7c2c313b2 0x113c25983e70686 0x36766a2810d1b1e 0x30344234db38f1e)) (q (w 0x32ea6dbc8451092 0x4346d98cbb8a46 0x1daa6d9c78f1a8a 0x21243f9880d0b8a) (w 0x1dae01688451096 0x113c01a8a5d0965 0x363c6a24db98f1e 0x36f623e8dbb88e6)))) (q (q (q (w 0xe846dfca190965 0x1db44be8d749b83 0x35d647e86730f96 0x36746e1c4170a59) (w 0x36766d9878f1b46 0x36742278c151b7d 0x146401b4c158f1e 0x368c1858c151b8b)) (q (w 0xc8260acd9d0f1e 0x368c60a8d9d840e 0x22ba60acdb30f1e 0x371e45488b51532) (w 0x36da6e4c44f0965 0x36de13b8291005a 0x166c6db875b0059 0xd441a18a19001a))) (q (q (w 0x36de227883f0966 0x113c6db85971b7d 0x23f46c186709b6f 0x10c6114dbf94c6) (w 0x286400685a30482 0x113c6e484730686 0x35c46b586709b97 0xe8443f8ab510f6)) (q (w 0x298c6df829d1b96 0x2ad617983511b6e 0x372452e84090a81 0x10262278ab51b82) (w 0x22cc404872b1579 0x1cae44d885f0fda 0xb442fccaf1019 0x368c2278dba956b))))))) (q (q (q (q (q (q (w 0x35c611a825e9ad7 0x1db42bd814b156a 0x365c39586730f96 0x1cac2cc8d768e57) (w 0x11ac6ba829d090a 0xbcc1a88d6b0742 0x10246e284090a0e 0x14b2204cda30616)) (q (w 0x368c2048321006a 0x2ad66b48da88e57 0x1f246b4c9651b4d 0x141c55a8b6f0ce6) (w 0x36e43958dbd06a2 0x36cc60a84090642 0x368c22782c305e6 0x32204c66b0f1e))) (q (q (w 0xd446ba472b8686 0x2ad260ac2f3156b 0xd143214ab58a0e 0x351406382cd001a) (w 0xb0c3c7844f0812 0x20fc47d88128813 0x21246c2881c8f1f 0x20b458f87fc9ad7)) (q (w 0x1fe26bac8911126 0x207a54bc829152e 0x212c45c880700ba 0x22dc6ca880480bb) (w 0x30943f94d779092 0x2c7c4034c259086 0x365645588371146 0x12ca61dc4571875)))) (q (q (q (w 0x2fb2395c8ed0e56 0x35fc103803711c6 0x36944504da993b2 0x362245bc8b7116a) (w 0x12cc25a8a191b1e 0x105c01b4d89889e 0x36a46d18d891b4b 0xda6d1c2070586)) (q (w 0x12d26d4c4b30796 0x36ce086800d08ae 0x186a6d4c4571b51 0x326dbc59d0b2e) (w 0xb0c6dccc5311da 0xb0e6958da30812 0x1026070810d0191 0x260c4b286610d55))) (q (q (w 0x32ee08a8cba8d57 0x2420484550976 0x36ee53189e29b47 0x115425d4dbd9b2e) (w 0x27644e680090812 0x223a6e2c2c31b83 0x36f443f4dc98456 0x36b42ce85971b7b)) (q (w 0x371408a8207006e 0x12f417983511b46 0xfcc1b989cd13b2 0x24c41904da38586) (w 0x368a6e2c52d006a 0x368e16183f312ba 0x372e45a8c43115d 0xcc0868a5d0975))))) (q (q (q (q (w 0x102620484ba9b9b 0x1aaa6e7cdcd006d 0x372c4dc86ab9b2e 0x37443078a629ba3) (w 0x3226e9c4bd0c02 0x165c20884bb1462 0xdb41888dcf1ba6 0x13a427583f306a2)) (q (w 0x368c2278dcd0586 0x241a184089b9f 0x368c22782c31b9e 0xd41904cbb9976) (w 0xdb400484089b9f 0x368c204c44f1432 0x246a6e9c2c307e6 0x16843b58dd587e6))) (q (q (w 0x32ec16184e909be 0xb26ebcda31ba6 0x36fc41f859b1236 0xbcc1a88dd31bae) (w 0x368c65d84e909be 0x212a6dfc2c307e6 0x246c01688451882 0x36fc6e985a30b2e)) (q (w 0x137c1f984bd06a2 0x32ec1618da309d2 0x368c2748c149883 0x31042838cbb0586) (w 0x32ec62081151b8a 0xb0c6d184df08d2 0xfcc2048372982b 0x310602a800c8813)))) (q (q (q (w 0x1e7c65dc52b0019 0x36fe30580369b47 0x152649cc931829 0x444086800d0482) (w 0x8d46d84dc58d9e 0x17dc18680369b63 0xb441f4dd38bf2 0x12ec2da8da31baf)) (q (w 0x374c2fc8321021a 0x16d626f844f0b42 0x70c01b8569155d 0x160433888a4955f) (w 0x1ebc3d388f11286 0x368c3238dca9b47 0x69c2dd81690a9a 0x85c14c81e903c6))) (q (q (w 0xdc30383cb0b4e 0x153625e82f3040e 0x80c25d8ca704e1 0x2abc1e58b5b053a) (w 0x168c2cb82071b6e 0x375a101cdc50a9a 0x153630d859b0a56 0x2594338899b1165)) (q (w 0x21fc3d389430f52 0x22842a78dca955f 0x2abe55786471b47 0x8ec557859b1bad) (w 0x4342a6800d00aa 0x367401980310222 0x13a422784bd05e6 0xc46db454d89be)))))) (q (q (q (q (q (w 0x80c2a68d9d0066 0x33c41b38c930b6a 0x113c275846d09d2 0xd4420483a51b82) (w 0xda101cc150586 0x4546d2446d8a46 0x80e69582028a9b 0x15222dac1490019)) (q (w 0x17b45354327864e 0x225c42d88af1b8e 0x373a2f6c8a9116a 0x23ec4084aaf8066) (w 0x21ea60ac83d10e2 0x214443a88791872 0x324e27280289873 0x190c295823b0019))) (q (q (w 0x369620b861a9b3b 0x80a6dbc9cd0585 0xb0c6db8cf105ae 0x370608a8dcc9b6f) (w 0x22e26e2c5a106d9 0x346a522c8b3148a 0x241a6e6c3190636 0x241e08a82f31b5a)) (q (w 0x45448382071549 0x241e1018dcd06a2 0x115448382c50975 0x272c1018db70686) (w 0x2a960e285ba920f 0x2ad425d82cd0c85 0x115410182f30612 0xb0c27483450686)))) (q (q (q (w 0x33c45528db7120e 0xd0c10182c3120e 0x11b2483cdb7068a 0x15446e543198632) (w 0xd446ae4ab59152 0x12ea483c9071b5b 0x16ec10382cf0a9a 0x15361a2834308aa)) (q (w 0x241e1018db7120e 0x2e726e5c59d06d9 0x26840064dcd94c6 0x1aac3ba8d949343) (w 0xb6c6cb8a631b76 0x165c22a84bd0ef2 0xd441b9859d0b46 0xd1448382c307e6))) (q (q (w 0x15361018db70a9a 0x1534483c2d719e1 0x22a2101c2030586 0xcc52e42c38c8e) (w 0x27322a6c4b31b12 0x13a44e64db789be 0x373e0ab881e9b77 0x19ec6e9c60319d5)) (q (w 0x26626edc2031bb3 0x2666424883505ee 0x28641b683f30965 0x20c45648ab69bbb) (w 0x2ae655c88449593 0x377e42588cb106d 0x365456482f7152d 0x260c47886fd184a))))) (q (q (q (q (w 0x191c3d487af0f4e 0xe7c2a04c259596 0x246c3b54d958742 0x377464f836b1bc3) (w 0x2af445f89ec9bc7 0x266245fc8ad1172 0x1d6c5e84abd984a 0x36dc6ca475b8162)) (q (w 0x376c6ee85a11bc6 0x2b2417b8ab897a3 0x212c17b88369573 0x378e55d8878984b) (w 0x21f2213c4270f4d 0x2ae43394de5945a 0x1e9c4c189431bbe 0x26664cc86470f52))) (q (q (w 0x1ea44c18de310fd 0x266447e4ab98c8e 0xd446f288fc9333 0x9dc4c24ddf8a0e) (w 0x2124148802c9bcf 0x376c6ef4de79bce 0x15344ec4bd197a2 0x25b41b7454d8966)) (q (w 0x43c6c74de997a2 0x4de6a281371bd7 0x164c4c680510c85 0x276425c8025157e) (w 0x37a41d0813706e2 0x4de5e88dbb0a9a 0x258c55e82a7015d 0x40c2a188fd0ed6)))) (q (q (q (w 0x153625b80c9194e 0x22a445a85c50cfd 0x9ac6c080571572 0x379c137826d02d2) (w 0x141c531800d0ed6 0x340c380368cff 0x22c13a476b84da 0x3401b829b030e)) (q (w 0x19fc28e85190ed6 0x1534283899911fa 0xa546054187804a 0xa56320827504da) (w 0x164c2d089cb030d 0x362c4ec83a1074a 0x115c4e6837106de 0x4dc2218641089e))) (q (q (w 0x4de10183511bb6 0x4da0c3ca67196d 0x37ac25c454d8bea 0x5c4499467f8966) (w 0x9d409f800c9333 0x4da533c10b0186 0xa1c49c4ab9954e 0x1fcc42f880d1086)) (q (w 0x303a49cc02d1092 0x246c49c4abd824a 0xe842c98abd17a3 0x1b041e38a191b8a) (w 0x153409b83511572 0x37142c98bd09573 0x2ae41f98db706da 0x27422a6c3510a9a)))))))) (q (q (q (q (q (q (q (w 0x21f432387a71286 0x210c4cc882293a3 0xa444e888490fe6 0x484534499984ee) (w 0x24e649c8999065e 0x72449c851d1b29 0x17d431785f70276 0x16842dd81cf15de)) (q (w 0xdbc4ec80270b26 0x113c22b89cd06e2 0xd442a6863d0c82 0x297209bc1370406) (w 0x4dc6d6413b8822 0x150c08180c88a9b 0x7240e74939896e 0x276401385bb0d82))) (q (q (w 0x158430389cd06e2 0x15ec143893e9333 0x1fcc42f880d1952 0x17602e802d1aee) (w 0x169c02e85611b39 0x4dc1a885a70c0a 0x182467e457b8a9a 0xdb46ee8ce1127f)) (q (w 0x166c30389991432 0x27464d4889e9333 0x19ea534c9650cc9 0xc430d4ab98406) (w 0x2af625983cb1b12 0x21fa0a4c15d0291 0x12f445b86c58d8a 0x266455c8c9f157a)))) (q (q (q (w 0x2ae609b854d0af6 0x225c43684d11b45 0xb046544abd916a 0x1ea438889830aea) (w 0x183401b4aef8c8e 0x2ae4605c52517a3 0x302a65bc54d0c16 0x173c5c34c0b8c16)) (q (w 0x22d445088af0a9e 0x19bc49a8a44970f 0x1ea43d389831286 0x29160938aac926b) (w 0x266455c8cb70f75 0x15ee09b854d0af6 0x362249ac9350c8d 0xe7c4ec85430206))) (q (q (w 0x377425984b50742 0x1f524cccdb70a36 0x276255cc27d0512 0x15ec6db84b31b12) (w 0x33f63048036996f 0x15ec65b8d778a32 0x8042dd4d818a9a 0x141c1a889349b2b)) (q (w 0x266465b8d81116e 0x2e3a49ac1370af6 0x377425a83a1073e 0x15ec6db89350a3a) (w 0x3246bd81c88af7 0x21ec4d48c24926b 0x1e9c4b289430ce2 0x35cc43e86470f52))))) (q (q (q (q (w 0xa5453384b69333 0x18142cd805d1332 0x17622786410886 0x224214ac2a504bd) (w 0x2bcc2a7899989a2 0x1ea44b2866515de 0x2b6c3f54aef8c8e 0x61c577886f103e)) (q (w 0x1ea44a680a9052a 0xa9405740a98c8e 0x299c054807700ea 0x12dc05981030216) (w 0x169c30d8abd0a4a 0x113c320844300ba 0xcc0f081b308ae 0x17428e893880bb))) (q (q (w 0x36540e7813f126a 0x9c1d083a50b76 0xdbc6c589d9004a 0x113c22b89cd06e2) (w 0xd442a6857b0c7a 0x19aa02ec1370406 0x10c00640759b76 0x17603a805c8153)) (q (w 0x4de4de80d91365 0x21d20adc6d502b5 0x2b0c47142958ec2 0xa5433243a58c82) (w 0x15ee05e80288a9b 0xb0415f81f70379 0x18a40ee86208dab 0x1d8663f827283bb)))) (q (q (q (w 0xbc22dacc7f0b69 0x7242da493583ce 0x24e61e58bec8b6b 0x147425b81030a8d) (w 0x44c08584b694cf 0x2104268883c957b 0x12c0064adb9096 0x211447d881895df)) (q (w 0x9b404e827495e7 0x18c6318832e813b 0x29525c7c087006d 0x295632084b90d82) (w 0x22524ccc9991145 0x21fa5f6c8b109a2 0x26644334cb7852a 0xe844c48d4e9333))) (q (q (w 0x35ce02e837106de 0x11cc33f8bd10275 0x4f43aa4d7b889e 0x8d414b8d710c86) (w 0xdc3068a309b03 0x33842928523157e 0x28641b68ddd004a 0x14946bd4ce1889e)) (q (w 0x35ba6bdc67b0a46 0x266c3de876d17a2 0x200c5af881a9b3b 0x173c4a54b5f9b3a) (w 0x32c6658880c9297 0x35ec25e887f16be 0xa7433d85250a46 0x168c32b82770552)))))) (q (q (q (q (q (w 0x35cc6ec8ce10742 0x2d7e101805d06a2 0x17453089cd0cd5 0x29542c2864299c3) (w 0xdbc01283f3089e 0x2d7c2cb8a1906da 0x26222c2c05d19c2 0xcc6c74b5f8916)) (q (w 0x113c33f8d4514ba 0x1fbc513880a99c3 0xbdc51188ca9af7 0x1f4c405817104fe) (w 0x367647d88170fde 0x5c446582791445 0x201c40f8837184a 0x288e0c3884b1146))) (q (q (w 0x61c5118d9d1961 0x36dc65d8ce09447 0x11f45bb806d089e 0x20e2612c05d1ae6) (w 0x22cc40488211296 0x4ac511884d1172 0x168c6128aff0a96 0x36dc2c28351073e)) (q (w 0x252e02e8d7308fa 0x252c511ca190cfd 0x11f45bb8db7089e 0x288a4a5c05d1ae6) (w 0x36dc227894b0b3a 0x1746b9847d16ee 0x30960c6826c9297 0x2ddc4a585971445)))) (q (q (q (w 0x35cc2278db708fa 0xdac48d494b80ba 0x168c6c98d731447 0x36764a5858500ba) (w 0x368e227867f08e5 0x113c3ddc7bb0965 0x367450c836d07e6 0x36764a58d730b0a)) (q (w 0x28c23dac0350f69 0x1b0455f852d0bee 0x941f984b30972 0x36742ce8dcb1432) (w 0x1746b9844f0b0a 0x2af4045494b9296 0x19446b68754957f 0x16642278da308d6))) (q (q (w 0xdb401283f314aa 0xdb46a785971432 0x1746b9894b0b2e 0x365430d405d80ea) (w 0x11ae468800c80eb 0x16ca30dcd9b006d 0x281c55d45b398ca 0x252e16a805c8ca3)) (q (w 0x2344503cb4d1aa9 0x13444344d73801a 0x367623e89889b37 0x21aa6ddc1cd05a5) (w 0x88c5b64bed97da 0x1741a88d729b8b 0x164c6b9c9d908ae 0x17416d844f06de))))) (q (q (q (q (w 0x35ce2278d729bb7 0x21e26e7cdcf100d 0x298c4978dcf0ca2 0x252c1b785a106a2) (w 0x11ac6ed8d73089e 0x113c4ec845700ba 0xdba497c05d05b6 0x88c4094d738b2e)) (q (w 0x1ef43b686af1592 0x365c43f86631262 0x16741d0844306a2 0x35cc531894b06de) (w 0x17416d844f125e 0x113c22b89d908d6 0x62430d446b80ba 0xb6c50341898aca))) (q (q (w 0x62612181888c37 0x186e02e83510c35 0x24be2b282430c85 0x164c50c8c3b001a) (w 0x186e235805d0c36 0x34503c2450c85 0x1742b0846b1593 0x3141694ddb8c36)) (q (w 0x376c12181cd006e 0x80c30d86070c12 0xf9c67a461b80ba 0x36aa67ac4b3096a) (w 0x194445a4ddb94e2 0x194445c4de79152 0x171443c48ad915a 0x1ea44c18de29bd3)))) (q (q (q (w 0xd4443f887d0c8e 0xb6c02e461b8c36 0xb5c68a461b8c36 0x378e30d846b00ba) (w 0x16ea6ddc2431b75 0xa26f6c4b90596 0x236c16981c505b2 0x37b41f38ded095e)) (q (w 0x18fc25785b89bdb 0x37b66f68dab0b73 0x12be46884af1b75 0x1741018de31bda) (w 0x2b2230dc61b08d6 0x174257846b0b72 0x1742578dab0406 0x15a42da44af8406))) (q (q (w 0x3140f483cb001a 0x12cc25a8d1511fe 0x11ac02e84af11da 0x51e0a38642895f) (w 0x2c1c0398d9f08e5 0x64e3bc81928b6b 0x16741b784170b69 0x12e405f86c11876)) (q (w 0x252c235861b14e2 0x19ba2dac4af00ba 0x16d453188ad1b06 0x376c6b6850706a2) (w 0x12bc53884b90592 0xc7a2dac05d08d6 0x16a458382110566 0x297c5ce8da6863f))))))) (q (q (q (q (q (q (w 0x11cc604809d115b 0xd4418f83a10b46 0x22b218fca631b2e 0xdbc1d085a31262) (w 0x180c6cb8351063e 0x190c09e814314c6 0x35b42da8523006e 0x186c4a582031bb6)) (q (w 0x12e416486c11876 0x17423584af14e2 0x369a09ec05d05b6 0x50c04e8a5f1b9a) (w 0x168c23981931812 0x37744ec8d970742 0xb7c0f48dcb006a 0xf9c52e82cb1ada))) (q (q (w 0x12d43958cf511fe 0x12bc09e88ed0966 0x1744a5820306a2 0xda04ec61b08d6) (w 0x115436089391b2a 0x64e0ab8804827b 0xb2e45489a3156d 0xb2a16fc3691a05)) (q (w 0xb2e45488af0b7e 0xc7e40881570fed 0x16fc1f3c551186d 0x12be140882688d7) (w 0x31822dac5511155 0x1944422461b81ce 0x2adc59d88008ca3 0x22b455b8818915b)))) (q (q (q (w 0x23fe3de876d115b 0x226249ccd9b1125 0x22ac42e886f07ce 0x20b4268882687cf) (w 0x268e1b48d069297 0x146455bc51d006d 0x2cee20b86189593 0x22c25cdca631735)) (q (w 0x300a1f3cd9707ce 0x12e436086430592 0x33d623e854498c3 0x318255fc2a3157d) (w 0x2422a8343068a 0x704169409d813a 0x236c5ca41c18486 0x12a467881c18382))) (q (q (w 0x80c02e83f306e2 0x379444048db813a 0x365401b85250a0e 0xd1404e84a7082e) (w 0xfcc6834c6191b6 0x277c1654d03813a 0xb2e6cb88fd16de 0xb2c47ec61119d5)) (q (w 0x3782165c5a50a0e 0x374c6ef4b6f8b2a 0xb2c630809d09d2 0x12f41a8836709d2) (w 0xb2e63088db013a 0x164c55d84270585 0x220443f83731ac2 0x31842838dd306a2))))) (q (q (q (q (w 0xb0e04e83f30596 0x1ea44b28a4710f1 0x21fc165c87b0c8e 0xb0c6b0c87d11b7) (w 0x272c630809d097a 0xb0c6308dac8587 0x78e0f188d68587 0xdcc630ccf11b96)) (q (w 0x27416183f30b3a 0xb43288d8c9b07 0xd446c18d071312 0x13a4234859f0b22) (w 0xfcc2ce837309be 0x19466e9809d0586 0x1f226c1c1c100b9 0x22fc531866f0d56))) (q (q (w 0x2b241b98d950b2e 0xd446db84df068a 0x129c28383f3097a 0x129e32882c3013a) (w 0x27425482031b05 0x2cec04e8cf103c6 0x1aae25387b50ca2 0x1aac1b985971b49)) (q (w 0x2741f984a70f6a 0x129e4e486510586 0x1aae12382a10cad 0x16a435582ad0cad) (w 0x2c1a283670c86 0xfcc68385850012 0x27423482c3094a 0x129c47e8651094e)))) (q (q (q (w 0x129607585048587 0x2a8404e83f30586 0xb0e4e484a70406 0x702253c59706e5) (w 0x341c02e41c1895a 0x1982256c09d07e6 0x1ea44b285859bd2 0x21fc43e86518c8e)) (q (w 0x33c425e84ad03c6 0x2a92256c09d09d2 0x36445ca41c18382 0x33c40e0863f0ad2) (w 0x2741f98c608383 0xc430e46ab895a 0x1aac68380c90066 0x2864275844f0976))) (q (q (w 0xfcc6e580090b3a 0x12b625682c3013a 0x33c40e081c511ad 0x27425682030a02) (w 0xcc03a8dbc8383 0xd0c1a284bb0192 0xd440e0805d0012 0x13a4275844f097a)) (q (w 0x19ec161809d095a 0x213a0e0c2c30406 0x20a2256c8650846 0x1fe443b8879163e) (w 0x32408185488a03 0xdcc1d08d8b1a06 0x13944ec84bb0012 0xdc422a82c3193e)))))) (q (q (q (q (q (w 0x70604e83f30382 0x7021b8c8f10a01 0x28f445541c19392 0x18d455a887b1aa2) (w 0x35721d0cdd10c6e 0xd441b986ab8b26 0x137c5b783a08f6b 0xfcc25e83510f6a)) (q (w 0x12ec070802903c6 0x340c02e84550686 0x704161809d07e6 0xdcc55286aa80bb) (w 0xfcc1a889d9187a 0x17427484ef0382 0xbbc6eb40e1813a 0xdcc2cd84e301c2))) (q (q (w 0x27402e84e907e6 0x31425d405d8382 0x3582070c455006e 0x19ec02e43a1897a) (w 0x186202ec2c30406 0xcc67881e30b22 0xdb400480c90062 0x286416184bb1a06)) (q (w 0xfcc25384eb089e 0x70402e8597013a 0x17616182030cf6 0xda04ec0271955) (w 0x1ba410741c18792 0x2e5467841e38d52 0x11dc03884948407 0x137c237420f88de)))) (q (q (q (w 0xdb62708c928587 0x1512275c64105a5 0x14121d3c547074e 0x33c41b680eb07d2) (w 0x31c4768b950976 0x1ed61da84b28d57 0xf0c01448bf897a 0x115425a84b3017e)) (q (w 0x26c64d88670956b 0xb3616683c90975 0x33a59dccf113ad 0xa2c3e94b6f8e66) (w 0x89415e4c3d850e 0x204413e882698c3 0x32ae3c287cc9927 0xd36019851d0699))) (q (q (w 0x340e42388cb1065 0x18826aec8cb1051 0x2c764538893163a 0x9ba6b0c06d17a5) (w 0x32f42594d839a52 0x1e044b289ed097a 0x362e0ab8c48997b 0x36365e984830d69)) (q (w 0xc0459c82230e75 0x2d04033871717f6 0x7e45c4802f1186 0x18542e3867101fe) (w 0x1e9c4c189871286 0x101456086490f52 0xa441364b89946a 0xcec1bd4d9b846a))))) (q (q (q (q (w 0x25944ff4d9f880a 0x36b656686469b4b 0x36de3378da50f91 0x36f61b085d70ae9) (w 0xb0e227847b0585 0x3fc2bf840509b9 0x250c3d788f118ca 0x220a6e5c54f0f4e)) (q (w 0x25944c185d717aa 0x373627083f897ab 0x19c26e8c5df078e 0x250c29784971b96) (w 0x5bc4c74dcb8f4e 0x372e6e5864682df 0x1ea44b28bab10e9 0x191c6e5886110fe))) (q (q (w 0x177c02e8dd09b97 0x272c6e588769bb7 0x29b458b4dcb945a 0x37861ff857e9bbf) (w 0x21fa6f1c5bd0cc5 0x377c26e4a6994d2 0x3fc01787170602 0x21fc05c8bd5080a)) (q (w 0x5bc338857f144e 0x1ebc4c1896511e2 0x191c2a784970f52 0x28b443b87f9119e) (w 0x345a017cdcb12da 0xc1c01b430199e2 0xbc43e4717860a 0x233e12286aa805f)))) (q (q (q (w 0xe5268bc4391ba1 0x341a6e5c01107ba 0x341a6e8c05d1a2e 0x17e40704de5804e) (w 0x26826f6c3cd0bee 0xf1c46885bb0c7a 0x141c6f680eb0a0a 0x1aac66880369bdf)) (q (w 0x12ec1e5800d048a 0x2682074c0e9017e 0x344c0748505078e 0x37b46f781cd0396) (w 0xbcc16940e98a0e 0x18f42dd84b10ce2 0x73468945058c82 0x37b40748d150a0a))) (q (q (w 0x191c6f287a71286 0xc02074c5071ba2 0x3a6074850705ae 0x151a282c3c711a1) (w 0x336443746ab81c6 0x378c4d0c8a310ba 0x191c3d4898312ca 0x3a42de85e10602)) (q (w 0x3a6283802f0b42 0x4be369812f131d 0x191c4d987af11e2 0x21bc2a7835f1386) (w 0x1994369c8a310ba 0x65c2d081d30492 0x372a668c9bb005e 0x1a5c23385db00ca)))))))))) (q (q (q (q (q (w 0x253454d872d0f16 0x11242238685165a 0x26cc0a887a90f5e 0x153c1af89c30c8e) (w 0x228c42e886f103e 0xbfe4dd82fe8f17 0x187c25e8cd10f16 0x16ac01785a1032e)) (q (w 0x9c48d4cd183a6 0x17e46668546804f 0x334428385f70c5a 0x2d6c0be8148999b) (w 0x199456d88cb1296 0x209a0a4c5690386 0xcd441f86f114ee 0x2cc65380c31b52))) (q (q (w 0x5240068457096a 0x274629802305c6 0x250c3d4871112ca 0x21fc01786470f4e) (w 0x5260748507199a 0xcbc1588c0917a5 0x174064810d0206 0x3264eb82190046)) (q (w 0x9c064804517a5 0x17401782ff13ae 0x21fc28380e90292 0x151c0948492804f) (w 0xa42d0862d0a82 0x141c1b6805d1a2e 0x2c2b38d26808b 0x11465b89688193)))) (q (q (q (w 0x1a72022c027005e 0x11432341298102 0xa405e8aa6808b 0x33c459d84b3078e) (w 0x3343c64149889e 0x345c369802907c6 0x270c0ef85ab0c3e 0x21bc42e88a30a9e)) (q (w 0x2bb409b878c8387 0x187c0e18899025e 0x23c44a6835f0b56 0x260c4d081df0f5e) (w 0x153c4e186470f52 0x4be437885d1146 0x2cb41f187890bb5 0x8940a8878b0d2a))) (q (q (w 0x26840ef812f0492 0x191c3d487a71306 0x21bc425854f1386 0x52402288a310ba) (w 0xbc2d081970c3e 0x17407485ab0a0e 0x198c4d04027804e 0x191c3d4898312ca)) (q (w 0x37450c8bd2808b 0x113c6788b3b0966 0x141c01785a1008a 0x9c55185e10b7a) (w 0x1cfc0088390804f 0x21e2022c8d90d32 0x369443c40dd959a 0x4be06e864681d3))))) (q (q (q (w 0x75c2bb4137804e 0x5e417b8b8d0b92 0x1ccc36c83d7026a 0xddc07f86ad0dc6) (w 0x19c40fc84051706 0x23c44a18ac1146a 0x1ebc3d389830f02 0x22ac42e86470f52)) (q (w 0x65c24b81371146 0x9c531802f0b42 0x19c500402790fa 0xef2017c46708c2) (w 0x10e46ed413796de 0x70e0408dde8293 0xd6a17fc24d08c9 0x28b21c8c35d0c6a))) (q (q (w 0x11ba013c87d004e 0x8fc63845c9889e 0x17866db88788bb7 0x1b4e2a38103006d) (w 0x1bc642082251029 0x1cfe41f82251025 0x26f2013c9cb004d 0x26345034789849a)) (w 0x261c598873a8f17 0x284c25b478d9306 0x9698966 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(16,224855228514332),(19,9150670556178675359871),(22,1144037462735388731),(23,841827035144198526891679121442),(31,1270064574820999191),(34,54500619694764619603040166026785554456),(36,64080853794336300875415704),(38,15167840403),(46,129758010237125),(58,628946084214071732561583390922),(64,25502392365),(75,1342132618984276011),(76,1770123569155112988),(78,1135030266232471725),(84,106663500767381),(90,27505866598602031528951835),(92,1603350193733214249),(100,8707921669112951423148),(103,1765480878152605755),(106,16711876761),(110,25301958781),(112,67103463590368790980288686),(114,1008927823371681944),(116,27986313341),(119,29017651170518961221894172),(122,210015244001311),(123,209465488687166),(126,115463853326510728799469599),(128,126940679326662691903455254),(145,77077323035165512447508633),(148,1747605571018260508),(151,15704498297),(155,314463973687462309287294394427),(157,15705137349),(158,71335294344912241560207555),(160,819753550150434983),(162,12013912235),(163,115460667695267),(164,8892389117548641870029),(166,572025878663094334),(169,119855156830301),(173,22971509232241996432949276),(177,4300326452619072284963998948040850),(182,196819493920803),(183,196819493969961),(195,102266796671027),(196,8523323606392395554974),(199,7859128224800700661913),(201,1116985074618114085),(207,114859537981652103437107245),(210,8597038522895112151190),(224,986399931912011934),(225,940872817863784683876928446523),(228,1058459173606678686),(231,71335294344902343740719266),(234,1342104578082299938),(236,1459212463790161989),(238,202317723467821),(240,102266259726501),(241,4132421980222996709406),(247,1121523314097201315),(249,210015244132399),(257,66801232166983733471494298),(261,1342130966160039973),(263,614085967448973810198726082741),(306,11437260581316170539046),(309,6752323574330410852500),(330,123159530414173),(341,11363577185613537230873),(353,1013430326977437892),(357,1080992561818968156),(358,549711573879897606298606723251),(367,9335011876332646129820),(375,16980213941),(380,210015244214319),(382,210015244181551),(383,102761830983068566870712357),(384,8670969634171584471212),(396,9408843900718117511326),(398,140201558532279),(399,954862088324022309),(403,8302034751047790485689),(410,100617059377302),(414,11363865416539444756521),(415,129660910084843282132140099),(421,126459072594119),(422,70730462473201304254800026),(425,210472778962622732014591377426),(427,1008926177526521949),(429,12544348966810664149065),(430,1603350193397932105),(438,123709890977964),(440,1914158499929440424),(454,69827377897575),(456,13135613073079688339529),(457,12101528036446701166600),(460,71334740848004541286244489),(462,563012082741248068),(464,1135043461647253725),(466,1017933926470377636),(467,8597196170325365694624),(468,75264155603631956639121576),(479,4464364296557258154004),(491,896368328770778159954463834154),(493,9187334333254019203238),(496,1657386791789502533),(499,76171182126842490926989436),(510,11363460092572981239833),(512,1657386792527847503),(515,15348114451677087088710),(516,67103537435890781596934330),(525,121508518387863),(527,1657386792460591177),(528,563003286044246048),(531,25301082206),(558,1121528812863561912),(559,762599174861357561160967536676),(565,508965588275208265),(566,1148540515224240286),(592,104575662488404121520398365),(594,1135030266232471756),(595,9187528014428355788997),(598,8265096218101628436561),(599,7822239208911122407465),(610,1531273906789957709),(615,1769967986112372780),(618,69827377741916),(622,3542202753600092225566),(629,950363987530563738),(631,139103053766828),(634,8301994215350193037460),(636,139103322218668),(638,139103053717691),(639,1135030266232520916),(640,1612417324895617192),(642,8707921669113622519971),(649,13909417057456738754619),(651,11363613216609780801565),(659,139653010940122),(661,129206710608035),(665,520009945263184042463282894520155323465752),(669,1585326998728319008),(678,208922243399805),(686,1531274456545533971),(701,986400480124199067),(705,196819494158374),(706,208922913775708),(729,7748766872050261587590893558546460),(730,138554169589859),(731,8670992136225057816730),(732,71032767728592055201939643),(737,124259512279187),(739,195720251088973),(740,990912329042010308),(746,208915598811181),(749,855785096552456355),(752,128651384299614),(753,139104127639708),(756,16980517101),(757,138554573168874),(758,76171477301774766407483512),(777,112161730027669),(778,195720250826797),(781,1121515068766462098),(792,8892380097152898498720),(797,235302065684530),(808,128651250049116),(814,136904768684185),(830,213859441066002),(831,8117553796212875280533),(832,216058464321554),(833,12544330952411214946329),(834,218257487577106),(835,220457182003228),(836,224855362748446),(837,563012083076792400),(838,572015983461122086),(839,1661881595122647120),(840,22885146716),(841,3547433),(842,227055728476210),(845,3350793),(846,213310356422684),(847,2804125800877313556508),(848,217708402933788),(849,111232391533902788586487848),(850,222656205258780),(851,233103042428978),(852,213860246470686),(853,1013431976714698909),(854,217708537167902),(855,231453774987314),(856,3137883),(857,1085471975949017248),(858,98966449619093),(861,3252503),(862,136903762026520),(863,1585320401457225760),(864,990912328639266975),(865,3514649),(866,16912425052),(868,3383643),(869,129206710583459),(870,549711876443420933127109247128),(871,129206710624419),(872,3318049),(873,68010268698597899174789275),(874,777516413555755586005349187610),(876,3252519),(877,23576045938032805247467550),(879,12101573072443377524744),(880,3186987),(881,3219755),(885,1711436585126076493),(887,1841999188716781608),(888,1008908583192756275),(889,92367097372725),(890,3449141),(892,2892123),(893,3547445),(894,3383607),(896,3449143),(898,3547447),(903,3383611),(904,3416379),(906,2877975834164675854366),(907,13825990843),(908,881445952768691939758376714258),(909,4685936919366223913033),(910,3416411),(914,3252551),(915,3318087),(917,67103500542408131735937186),(918,3481929),(919,3514697),(920,3187019),(921,3219787),(922,210563054059570),(923,3318091),(925,229254751731762),(926,229253677752355),(927,12483723315),(930,544986138151632969),(931,3449173),(932,3984960641266122113097),(933,3615976219646274117682),(935,1121523314298650777),(936,1121523315104096440),(937,16980353237),(938,6789217068525479542932),(939,164382088986652),(940,563003286044246096),(941,4381527892462799515929387417632904),(942,1144037464950333535),(944,7600914343464887632022),(946,3514721),(947,1387141124581662761),(949,510089936098419493731738828946),(950,3449189),(951,1914083723407073316),(953,3136257270044453732370),(955,231454110662694),(956,124258908332215),(959,279806791260160363900634021929),(960,3416427),(962,3481963),(964,36573142359167619555549221),(965,1053968770736283795),(966,126034132639500296744484900),(967,1080966177231274111),(968,911179485737489324494138736677),(971,3481969),(972,74961702850860255914098888),(973,196819494035491),(974,4612194957624632320041),(975,124259109609619),(976,65289853518029061671288978),(977,15772442770),(978,93094003535909572592468022),(981,3088737),(982,122605748281490),(985,129206912049330),(986,999920078253867083),(988,27985420401),(989,628946083992661258583139827914),(993,1715902247910916116),(994,572025878327287863),(995,1720444882952609847),(1071,837768498012176421),(1089,195720318345284),(1095,486442641329258546),(1110,13135135721761327120452),(1115,9372081032906099441784),(1117,8523301092793580413097),(1118,544989436484976690),(1119,999919527893114955),(1120,76171182126842490926022724),(1121,215509513912350),(1122,2877989338365145890834),(1123,31132717844420014532444178),(1124,68312389428000567644946627),(1125,210015244214327),(1126,9408897944465281007823),(1127,76170517976494144914677907),(1128,1062978718233223331),(1129,2804202360970796040210),(1130,25692477869176789232009237),(1131,1062978719374139562),(1132,216059135492124),(1133,1135039063197163612),(1134,13020651699),(1135,139104127639739),(1136,16980353243),(1137,14698569890),(1138,129208120131762),(1139,93695551328666912121307177),(1140,3481957),(1141,3984938122718229372978),(1142,999920078253678739),(1143,11363865416539444756516),(1144,3481959),(1145,2941239),(1146,3800308534800416170025),(1147,32342565983224481504968742),(1148,8264952076524132671509),(1149,1080956278068961333),(1150,140203236516059),(1151,14057472925446804701252),(1152,16980222155),(1153,8338730055519884828711),(1154,199018785882154),(1155,121510733455547),(1156,3383659),(1157,3121515),(1158,199019994112074),(1159,16175128734),(1160,100617260621977),(1161,199019188805674),(1162,13356228766),(1163,2711877),(1164,136905372377257),(1165,1671349),(1166,195720318345252),(1167,1603335349118509092),(1168,3383655),(1169,1387141124581662756),(1170,136905372786904),(1171,1121496924677259414),(1172,544966344794587156),(1173,16712007861),(1174,4685752248689140056102),(1175,127007687401635),(1176,16711876791),(1177,66527366152230),(1178,1135009372759793820),(1179,16712007863),(1180,8634085149369223168093),(1181,208915598680155),(1182,3088753),(1183,1058472920992039067),(1184,66527366496326),(1185,3383679),(1186,4686017981958144327735),(1187,25301082174),(1188,69827109044280),(1189,8265096208206829166646),(1190,3416405),(1191,25692699261632521009700889),(1192,227806659927695040259314450457),(1193,10403119255),(1194,187473309876274),(1195,1932090974889607188),(1196,1040432131384615062),(1197,25703686200),(1198,2072780),(1199,27918278712),(1200,1013431976647631002),(1201,104465887043734),(1202,3416445),(1203,3121529),(1204,67103500542403732950991004),(1205,68727597662264),(1206,16980517077),(1207,16712081577),(1208,16711999657),(1209,8117540287063797637315),(1210,8670969634171383308442),(1211,1121500773102297238),(1212,102816686727318),(1213,1085471976150343840),(1214,3449209),(1215,136905372664009),(1216,139104395952315),(1217,3416421),(1218,69827109306424),(1219,3416373),(1220,16711876789),(1221,136903694672053),(1222,128658297348243),(1223,24025817126),(1224,24025817158),(1225,3121493),(1226,990909030104334357),(1227,140200014946454),(1228,9298194964223439454301),(1229,208915598811228),(1230,230905831366748),(1231,569516497928940579173858312344),(1233,117111210401979),(1234,12987016787982039982112),(1235,810733705035440277),(1236,25502392433),(1237,486445390309695558),(1238,13135613054937746448420),(1239,3137917),(1240,572025879401300030),(1241,544986138151632964),(1242,8302007703607811686536),(1243,3448953),(1244,3407993),(1245,3121273),(1246,544982289659494420),(1247,950326047533465620),(1248,1085497268139327663),(1249,544989436686442532),(1250,17114579127),(1251,309517654766519300482801557554),(1252,16980476123),(1253,16980517083),(1254,121510263562434),(1255,136903761068104),(1256,1711499815232184422),(1257,70126220762173494508462216),(1258,8560329682332281020552),(1259,999920078253891738),(1260,14228742341),(1261,11363577184513824202777),(1262,32342123319906909152313362),(1263,68727597793372),(1264,196271215050844),(1265,563009333626634308),(1266,4612172463818503004233),(1267,11363577186163293044761),(1268,1148519072331595936),(1269,4464526443738177142804),(1270,208915598762076),(1271,66527702040644),(1272,1603340847549161545),(1273,12544200348022960726041),(1274,207266331328604),(1275,206716306628633),(1276,196823789396066),(1277,11363446580124630360089),(1278,195720653922372),(1279,25502392427),(1281,990912328639266911),(1282,1657386792527863881),(1283,124258908332179),(1284,3984938119419493163028),(1285,70730351788226115544768659),(1286,195720318378020),(1287,66527702040612),(1288,1040435979809480854),(1290,115460667646115),(1291,1531274456948449353),(1292,13624737989),(1293,4464526443738177118233),(1294,29621818855844508084879401),(1295,3449191),(1296,4685896365526550503446),(1297,117111478853813),(1298,12987016787982040137801),(1299,1612345298024587305),(1300,93090424309049696622772249),(1301,4464621025928227291209),(1302,8523817054),(1303,1603340847884443689),(1304,128658296758419),(1305,8458299659202765819438275137781796),(1306,196819762864198),(1307,3121505),(1308,25569517662),(1309,572025879401316444),(1310,68727597834332),(1311,563016481458847800),(1312,226507784814684),(1313,1121500773102256288),(1314,65289410679062857379946644),(1315,1711436585461702748),(1316,2877899259225504448536),(1317,9187528006730297770144),(1318,1603343596931948585),(1319,9187559540726466937017),(1320,25637150847),(1321,13134644792563941941321),(1322,8117553791813754970268),(1323,202318529044560),(1324,4612194975768520573001),(1325,13245041498890372005926),(1326,128656686538949),(1327,76170812957749643903467588),(1328,1139547609620979898),(1329,15705358435),(1330,3984960621472765067305),(1331,8302025745497803276447),(1332,27986460764),(1333,13577366650333239713865),(1334,208915598680093),(1335,1139532766281162962),(1336,128657827389637),(1337,131957302050973),(1338,136902687924377),(1339,1414200105942573082),(1340,8523251547150365376681),(1341,167680758104094),(1342,76473745650161622781173945),(1343,8892344074404938490016),(1344,1121515067961442473),(1345,69827109331035),(1346,27985420396),(1347,25703719020),(1348,1711436585126076507),(1349,60755311598650549368701076),(1350,1121523864054464665),(1351,3984978655114875707442),(1352,11437233557518980358191),(1353,68727060922448),(1354,1004407182857732255),(1355,93700237360177264957308984),(1356,208915598811243),(1357,1878060424416108612),(1358,752757008528485589079187308552),(1359,1720444883153936415),(1360,140202833830078),(1362,8707921672961711890605),(1363,16175161502),(1364,8892344075504718553248),(1365,68727597793336),(1366,65289410679062857581273236),(1367,1144028117624897718),(1368,65289410679062857581273238),(1369,8523251548799699968169),(1370,8191345281054673428652),(1371,1013432526403387566),(1372,819738703185780789),(1373,1603407919570575428),(1374,990912328102043799),(1375,616560638564781914630992879762),(1376,196819762864166),(1377,1017911384065999011),(1378,1008928922883293336),(1379,37783101313559912447180873),(1380,123710025195694),(1381,819747501359702073),(1383,34155733437280435375947804),(1384,8560293671679284551816),(1385,9150593986731625611357),(1386,139653010899039),(1387,819754099503210553),(1388,1693453527530406009),(1389,9298167936026860560442),(1390,139104395952309),(1391,16980467925),(1392,98967321780281),(1393,1884259),(1394,179774580604946),(1395,126458065084500),(1396,15385620501941931622450),(1397,1531274456545771597),(1398,1531277205324841037),(1399,106663500800151),(1400,136904701452472),(1401,72544183090872744565268586),(1402,38387010757986372278476850),(1403,69520245219352135603650710),(1404,16980484331),(1405,16980467932),(1406,136904768413849),(1407,136904298897591),(1408,1878054926186668085),(1409,136904701575369),(1410,136904701550793),(1411,16711852185),(1412,1387210393612861460),(1413,215506963595273),(1414,136903694672025),(1415,136903493345433),(1416,136905372786872),(1417,1139527817135734856),(1418,206716306628649),(1419,38386272807148185243189276),(1420,27918327902),(1421,12544222869319833788441),(1422,111230030895666736187408490),(1423,1612347497383387177),(1424,11363577187812560371741),(1425,1878054926790713394),(1426,1878059874593038386),(1427,8458299659202765819438275137781801),(1428,218259165700130),(1429,6198790602642570936341),(1430,213860716535842),(1431,13171227499348166475796),(1433,29017208394613598349262876),(1434,139102919499962),(1435,16980467931),(1436,216059739791394),(1437,999919528095088794),(1438,202317723607117),(1439,1878059875398467634),(1440,11363577187812761837597),(1441,136904701452441),(1442,16980386013),(1443,107598013890386547947511829),(1444,196823789428839),(1445,11274723365),(1446,1917027),(1447,14094897809208430526543),(1448,136904701452471),(1449,4464526443736432287763),(1450,1878046129221296178),(1451,12544168821175697711129),(1452,16980467937),(1453,13020618931),(1454,128654940856372),(1455,136904298635417),(1456,1603343596932210761),(1457,481941790480973874),(1458,207265526022224),(1459,1387139475112665107),(1460,6247170344760138860050336115294226),(1461,210015244525647),(1462,4169446090902021226537),(1464,1603410117788082217),(1465,1878060421999927332),(1466,1013431976714764441),(1467,1013430327178862740),(1468,15704399981),(1469,131953275027624),(1470,83566709350441),(1471,9187518980837935972488),(1472,11437233557518980341782),(1473,1765463285496799278),(1474,15504007314),(1475,9298276037814033252420),(1476,59485528977008481147796609284627169333),(1477,3023205),(1478,1342104577746755623),(1479,927842140230459543),(1480,544997684567212088),(1481,4612194981813821022249),(1482,855786745484386458),(1483,228705331593254),(1484,170980635459634),(1485,1896144101419352132),(1486,209464213651524),(1487,126457663250629),(1488,1139547609620979909),(1489,9187564039927511023817),(1490,1008898684031033397),(1491,990912328840634522),(1492,209463542431794),(1493,208915598680149),(1494,3136257265096450080786),(1495,17114579131),(1496,13135613063733839470612),(1497,26106159122),(1498,4464598508477295796265),(1499,15385147558010427162674),(1500,8389599340),(1501,199019188805706),(1502,140202833830075),(1503,544994935116832809),(1504,544982287713189913),(1505,131953275011240),(1506,66527030820914),(1507,17114603679),(1508,563016481458888789),(1509,8302034753247350612153),(1510,544994384287301682),(1511,12175256455500821782597),(1512,140203504812190),(1513,990912328840544404),(1514,229256563843149),(1515,14021128846211247677481),(1516,3136320334183736295454),(1517,1873554076412076073),(1518,28714607950778122765615122),(1519,1121523315305283753),(1520,1612345298024915023),(1521,8670825501388973662362),(1522,1531292598890307604),(1523,208915598630997),(1524,1008905833139126424),(1525,1878054926387961875),(1526,9298240000219713241181),(1527,136904298897592),(1528,1720444882751307807),(1529,208915598630941),(1530,136905372663977),(1531,136904701649097),(1532,136905372737737),(1533,1387139475112747028),(1534,127006143865001),(1535,72846304040963891955007624),(1536,1612345298024521769),(1537,102265185853586),(1538,65592084932391524614971538),(1539,130307363242181),(1540,98966248267922),(1541,140203504951515),(1542,544997684500004920),(1543,8892344074404938457248),(1544,1085497268139327657),(1545,17114579103),(1546,76775644937549720843518036),(1547,4464553468634677575730),(1548,139104395993275),(1549,15906611372),(1550,4706073690776835459157389982630040),(1551,1878060973500547109),(1552,1008905283852820539),(1553,69520023853916902279889046),(1554,8523251547150365376687),(1555,14020507397294648033377),(1556,136904768413865),(1557,136905372393641),(1558,70126184012814281074090120),(1559,8117540287063797440665),(1560,124258908332213),(1561,65288783480752204265234568),(1562,3984960620923009253417),(1563,4169450603300694696009),(1564,8855491120852114579541),(1565,990912328102273171),(1566,810731503931039785),(1567,1711436585126027349),(1568,63475763668198435427893396),(1569,563012082405703748),(1570,1022421581300048022),(1571,208915598639181),(1572,195721459228708),(1573,66527030706212),(1574,12986944728738600050713),(1575,66528037658660),(1576,32644613074284487991795737),(1577,1058467972988494019),(1578,1040435979809603753),(1579,124259512377522),(1580,208915598581789),(1581,1121500773102297254),(1582,559603305986690145413538037923),(1583,878300893853974677),(1584,1414164371814653994),(1585,207265190436932),(1586,1720571878760570927),(1587,1148518522240180390),(1588,195720317820963),(1589,4612194979067860787273),(1590,11437233557519181594646),(1591,7859218298442515480729),(1593,8117526774615043678356),(1594,1148518522441580710),(1595,1148520721666203814),(1596,12987079853770187432016),(1597,11437553315291949621286),(1598,15385066499264246931511),(1599,13825794206),(1600,72845197051658138817970329),(1601,70125113957525223174865049),(1602,574474002033287802400930152614),(1603,70125667485961969869537416),(1604,574473699432992604957456220296),(1605,1013431976446263449),(1606,1080992568866095295),(1607,140201558532270),(1608,140203504689326),(1609,7822239241349198676025),(1610,17114685662),(1611,122609372291223),(1612,140203907342510),(1613,17114734783),(1614,7010591510958326538409),(1615,76170591776986187913904325),(1616,131956429430987),(1617,9298167940976408666268),(1618,623994323614149800849548394705),(1619,102265051635863),(1620,1080966173539803194),(1621,3137899),(1622,67103463608383188885553298),(1623,837761893560393765),(1624,594280738954618922648581677114),(1625,4612172461069388365874),(1626,1053963822665654466),(1627,138553499222109),(1628,1121500773102272678),(1629,1058461374173585554),(1630,15385584477001659424875),(1631,572025879334207580),(1632,228706942173246),(1633,4685914399168258359346),(1634,70126220762172394527023240),(1635,17114734814),(1636,855784546461147305),(1637,8855247873140889280564),(1639,4612194979617281056841),(1641,17114448063),(1642,8892393607402762928297),(1643,88255385108873683681992741),(1645,107212988154007),(1646,106665178718354),(1647,549702808134476043133176184978),(1648,70730278001253668527489173),(1649,9187302806956243468435),(1650,1711436585058967637),(1651,72543851211628798138712224),(1652,7600914342914796273814),(1653,140202699612334),(1654,12080947362),(1655,7859263336088862007444),(1656,121510733455532),(1657,1387139475112869933),(1658,9187491980684071444640),(1659,9150593986731289845845),(1660,1531956),(1661,25503285373),(1662,129208120098974),(1663,25503334525),(1664,1532028),(1665,14094393438491462590576),(1666,16980213947),(1667,1671355),(1668,8634112120936322236466),(1669,16980287594),(1670,140202833723566),(1671,138554573111423),(1672,1121513418693992617),(1676,8523224525002509721750),(1677,140203907203230),(1678,106664776065170),(1679,13020602547),(1680,855784546662473897),(1681,140203907145886),(1682,1040435979809628329),(1684,13825990839),(1685,1827007),(1686,574474002033256276653447127206),(1687,1040432131183288470),(1688,7010591510957521100953),(1689,9408668240539762811033),(1690,6789190041979778793608),(1691,8117526774614708134039),(1692,70125519893996081396629640),(1693,1860040527677186067),(1694,574472490285780533497394913416),(1695,14630428755),(1696,1531343726248108100),(1697,544758000333977082968356069426),(1698,8634067138824910708890),(1699,8892371076208338976904),(1700,828762948562706592),(1701,828762948495548576),(1702,1616851647035359274),(1703,138552223940788),(1704,508965587268436018),(1705,3080440),(1706,9298276037814301507652),(1707,911196413097301902852216561718),(1708,195729177788484),(1709,229264282435652),(1710,210018935758907),(1711,66527634685988),(1712,8117553797861740028051),(1713,206724830904422),(1714,9298212923640260730916),(1715,9298276037814301720612),(1716,229264282435709),(1717,94909827262577444943020058),(1718,127007687327907),(1719,107603032057855374236033092),(1720,828762948898160788),(1721,9187528014428355731650),(1722,108207494967686879019073632),(1723,8671010169867437039774),(1724,230905965428798),(1725,108205576281092440229429300),(1726,9408830389920309264538),(1727,990912328102305951),(1728,9187424405246566531220),(1729,927842690590458006),(1730,1414164371814653978),(1731,9298240005711164358724),(1732,576947161807529617883995259038),(1733,1603350194001715241),(1734,544759813981037527127578542235),(1735,102265185853589),(1736,986394983572717723),(1737,628949711139082007739427618984),(1738,1062978719843958959),(1739,138554573144173),(1740,1148531167496462510),(1741,104465887043750),(1742,136904298897589),(1743,1468225710895726663),(1744,4464621031424040296501),(1745,8117553799512148492474),(1746,27985420395),(1747,208923317321853),(1749,8117553791814291906722),(1750,8389599339),(1751,628949711139100022139682095230),(1752,824258248886730900),(1753,67103500542399335240056991),(1754,990912328102068378),(1756,8670969634721742938274),(1757,1058450378587398298),(1758,1603350193397997645),(1759,140203504550046),(1760,8634062630276407222431),(1761,139653010940062),(1762,4169446090902155468841),(1763,14020660539480906481784),(1764,3984938117769286082615),(1766,71334925378498971968291012),(1767,1135006073419169829),(1769,140203907604699),(1770,14832672949),(1771,1144037463138140328),(1772,140203907571902),(1774,8191340772507579359426),(1776,1612345298024800335),(1779,9298276034515498369092),(1780,15704498285),(1781,122608030015637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c683836d1551 0x280611286949343 0x9e458f878d0ee9 0x284e111854f02ae) (w 0x19f2013c0271101 0x1a74551cb2d1a76 0x2b362418c2e9553 0x21fa598c03d00d1)) (q (w 0x21ba5b7c87b071a 0x2dba617c86b071a 0x5ec69a4c71804e 0x31c6638887682f7) (w 0x1ea2666c38d1129 0x22e401388b30f72 0x9c45b864718e2 0x1ed63da8bba9167))) (q (q (w 0x283a638c2e71165 0x79c0d34cd18a9e 0x113c6394cd983d2 0x344e31c846298e7) (w 0xda68ac48308dd 0x146428e8c331a96 0x138c0958489074e 0x21ea68bc2b1002a)) (q (w 0x18f43dd4d27804e 0x1741fc842b00ea 0x257457c84ed078e 0x169c2d288b31a2e) (w 0x1e446684075804e 0x23c44c7816916f2 0x5432387af0f2e 0x9c2d385a50562)))) (q (q (q (w 0x280a03ac0751a4e 0x250c5dd866f076a 0x1e463d487a70f02 0x2c6203ac07510ed) (w 0x1d443e47bb9602 0x4c08e809a80eb 0x2cb41b086990d3a 0x286c5fd84671672)) (q (w 0x219c0e9889100ca 0x12f427484ef09c6 0x367a0e9c7e30512 0x2fec59c866f0e46) (w 0x1a6614480651436 0x1ebc4c288f11711 0x1f9c453828913ee 0xd640fa8bdc9407))) (q (q (w 0x19bc338855d18d2 0x1f942df89fd1226 0x250c4c8898f0d32 0x25344c3878111e2) (w 0x1ea43d787a71306 0x7d64308a030c8e 0x263c00681b31205 0x190422a84571226)) (q (w 0x1e443c088f10c7a 0x191c0a587a90f5e 0x206c40c85bf141e 0x1a66501886a8367) (w 0x2e0a481c9c91165 0x2dac5e781f30e66 0x188c4c8866f0ce2 0x23c44a185c71776))))) (q (q (q (q (w 0x260c3c08a9b0f2e 0x191c3d487af0f4e 0x206c40a88191022 0x1b0c0e941f583ea) (w 0x1ea43d8894d130e 0x7d440b87e313ee 0x13bc27185e514c6 0x65c24b84bd09d2)) (q (w 0xffc59941d38b7a 0x76c634815a89df 0x23c43118b3d131e 0x1ea43d789830f2e) (w 0x2d6440a8647141e 0x13ba0adc54f1036 0x18844c8815907b2 0x1e5c478891d1106))) (q (q (w 0x13be3d487af1306 0x84199872906f5 0xf844c88159083a 0x23c448e88830c42) (w 0x1ebc27789830f2e 0x349c32383e18f52 0x65c2f180cd02b6 0x22cc63889030b7a)) (q (w 0x9c2d385a50716 0x6ce2a781b282b7 0x2ddc16182db19c1 0x178e2a7869908f6) (w 0xffc21286ef0e81 0x18844c8898f03e2 0x23c400e801f0c46 0x763d784ef0f2e)))) (q (q (q (w 0x65c29785e30c8e 0x74c0ad81b30b7a 0x1d42d3838b1206 0x9c2d288b318e2) (w 0x7d4298866e884b 0x743cb89430c42 0x153c0cb87af0f4e 0x1a6c39041f58c8e)) (q (w 0xccc04d83630026 0x2644144811d00c2 0x1b0c00f87e51106 0x743c8898311e2) (w 0x1ea43d787b107c2 0x7d422c844f0c8e 0x56c0d9842510f6 0x74c2de8197092e))) (q (q (w 0x22cc63880751206 0x9c2d385a50716 0x15d2009c87d10ee 0x762a7891d0ee6) (w 0xdea00fc7370dd9 0x19fc5e9402795ca 0xb7417783f507d6 0x186274844f0cd6)) (q (w 0xba009c0131101 0x7c4311402f8ba2 0x1d64788797131e 0x26e2b383cd0279) (w 0x1aaa09ec2b1065d 0x22aa0adc51b09ca 0x12a410141b39272 0x7c6143876683a7)))))) (q (q (q (q (q (w 0xaf406881311551 0x176431c8447057e 0x247c4f2846108ce 0x1edc387874706be) (w 0x19943de876d1b7a 0x3622068c54f09a2 0x8ac61a41f58812 0x376464d80128407)) (q (w 0x363c5e943e18026 0x4346c7440993ae 0x20a2212c9d717a6 0x13be3fc84a98502) (w 0x363a298c3e90975 0x1b4c25a45d18206 0x179622b88ce8bc7 0x25a233fc31b001a))) (q (q (w 0x22c234cc02507ee 0x3624204469b9aca 0x1b0e25e89de8d57 0x26644cd46d39b2e) (w 0x173c43d46ed913e 0x1ea44b286610ddf 0x2fb43da81b28e6f 0x1e0c3de8661097a)) (q (w 0x8323c8cd97136e 0x8d40d2401f803e 0x12ca0d2c037010e 0x182c2088d970d86) (w 0x19ec1038c8f089e 0x31f2361c01307c2 0x2b6c0d9894b0886 0x365c33089c50f22)))) (q (q (q (w 0x1ea464889650dda 0x19ec10386c30c8e 0x277a361c3e10026 0x1b0c43f46ed9b2e) (w 0x36e06d89688d87 0x198425e83a71afa 0x365c32387a912ca 0xe9e019860b0822)) (q (w 0x1b0c1d38cd30cf5 0x21fc00983e10b4a 0x16962ab85ae874f 0x1b0e01980310c2d) (w 0x19ea3c8cd8d0b91 0x325400947b5991e 0x22ce5dd887a9107 0x12cc2088c8d0cf5))) (q (q (w 0x240e20884b6919f 0x2384646841112d1 0x4c175867b0d86 0xe9e1f08883074e) (w 0x32321f0c4e3119d 0x115c33d8c031206 0xf8627186c307c2 0x21f21e8c41107a1)) (q (w 0x106c25d43a7874e 0x10e448d441b8966 0x113c2748a6e8873 0x13841e089689107) (w 0x7d2012c033004a 0x137c4b08425021a 0x34a428041f58b3a 0xd7c2ba87691242))))) (q (q (q (q (w 0x21fc43c88610b8a 0x22a2baca6310a2 0x204c5af892719c6 0x13740b480fb1b0a) (w 0x248433b816f1582 0x2e6c3b487130f96 0x21842e2835f1576 0x21dc428887f10f2)) (q (w 0x2abc440883f0ff2 0x7d42ba803307f6 0x14bc2cf849705e6 0x7d666383a70b3a) (w 0x11f467a85d108e5 0x137622784df12c2 0x9cc13686410835 0x2b041da829d02d2))) (q (q (w 0x1e0c490890d0a02 0xd7c55d8b9b0ed2 0x21fc43c88610b8a 0x7d426e887710a2) (w 0x7d61d3859f0b3a 0x23d220dc35f1add 0xf6a2bac2f704fe 0x2b04338816905e6)) (q (w 0x8d46d287750f92 0x17443ba85008ba3 0x7d441f802d1b4a 0x21e41d3859f198e) (w 0x1c4e6d2877483eb 0x21fc66381f51101 0x159c05441f590ee 0x8d46c086431846)))) (q (q (q (w 0x1daa295c2970a56 0x24442fb82351a52 0x14ac247845708aa 0x167c2ce8931046a) (w 0xbdc068476b8552 0x214443a88611052 0x20fc0fa876b0b3a 0x167c41f802d074e)) (q (w 0x3461d381f50bea 0x1f723b5c1390019 0x15d63fc88290aea 0x151404284e500ed) (w 0x4ac24580af0162 0xa742ce859f0036 0x233e1428a1c8f07 0x21843ee8813044a))) (q (q (w 0x153c2cf87830ff2 0x30cc08886308f07 0x4ac24580af0a92 0x16742cf801b056a) (w 0x21442cf87830aea 0xe9c2ce81491236 0x122c5864149907e 0x7d40a480d08c63)) (q (w 0x14ac583857481a3 0x113c2fa859f005a 0xe9c0fa80d109ba 0x12143ad40d1907e) (w 0x21fa0a4c071055e 0x7d42fa888101a2 0x7d65b780d190ee 0x13760a580571ae1))))))) (q (q (q (q (q (q (w 0x1d6e0fa89c51101 0x1e0e0fa8c951101 0x214443085cf13c9 0x2f6a47ac87b10ea) (w 0x21a43fb88271b4a 0x224c3898d749207 0x1ef450f85009273 0x24e42688661136f)) (q (w 0x365c53189c51206 0x3440fa88810f06 0x168c06888f483eb 0x7d643f83a703ea) (w 0x22023c1c35f1b91 0x24e643d8903871a 0x277e64a89d781a2 0x2a8464680251235))) (q (q (w 0x7d406889df13ae 0x2a43aa402590fe 0x156047805483eb 0x113c26f847d08dd) (w 0xc340c883da811f 0x321edc2350062 0x12044c4406d80da 0x941d380d10b52)) (q (w 0xda40f585f093af 0x22024efcddd00ba 0x283e0688a0396de 0x246a4efc44f13bd) (w 0x19ea554c02509ce 0x283c4ef8aa9084a 0xe9c06889d70b46 0xfdc2f84025804a)))) (q (q (q (w 0x17c613c879c884b 0x21444ebc9e114a5 0x56c4b484bd10c2 0x23d43da8411081a) (w 0x173c33d83130622 0x21fc0688a0f10f6 0x1fe4101882891eb 0x173c2d189df9026)) (q (w 0xe9c2d18cb110f6 0x1d6c06888f510fe 0x34443d48f5804a 0x287c4fc8cd893c3) (w 0x12f4678899b0f7a 0x19ec00c83130d56 0x16a42a78b070566 0xe9c47a8a0f01a2))) (q (q (w 0x17423749e193c2 0x27864f0887e93f3 0x151c4b081030d55 0xb0e26f82c3073e) (w 0x173c3ad89df1961 0xe9c4f085a310f6 0x2c7a1cfc0d1004a 0x28cc45586ab8eea)) (q (w 0x271441b8279192a 0x207c6e7854f044a 0x364c1cf884b100e 0x278424085a30586) (w 0x23d4227802501a2 0xcc6194025874e 0x122c09582b519ce 0x9e414287d481a3))))) (q (q (q (q (w 0x14044798a968587 0x960128876873f 0x1e744e28279105d 0x923adc8170ffe) (w 0x35fc4b448f585ce 0x23d647a8dd693bf 0x21d24aac95508c1 0x21842a78851186e)) (q (w 0x30da4f0c9c90b7a 0x272459b85bd14c6 0x219c4488855141f 0x28cc4f0887a9467) (w 0x23d42d1859f10f6 0x25a247ac025074e 0x257448083f114ce 0x138c33584e305d6))) (q (q (w 0x23d601288f513c3 0x19ec3358a7313bd 0x115c1e884ba9467 0x29c24743d18012) (w 0x272c0124a538cae 0x10443348a329553 0x19ec4e48b37191a 0x19a655488f5004a)) (q (w 0x206247aca3107a1 0xd7c4aa4a338b7e 0x94530866892ab 0xfbc3194025874e) (w 0x19a60128654874f 0x375a1d3c3f7074d 0x2aa633482a90566 0x19624aac54f12a9)))) (q (q (q (w 0x7a40144aaf856e 0x9ec03287c29577 0x206c41987e70cca 0x333c63547c3830e) (w 0x2244666889a95cb 0x331c5544af99132 0x21ac3ce87f6961b 0x279c3e84b199022)) (q (w 0x1e9413281710fde 0x1ef437a87010eb6 0x32c40c387c31336 0x205410187fc8eb7) (w 0x2664268894b0b9e 0x32c458c875b17da 0x9dc15482b3056a 0xbcc4e28b0d0cd2))) (q (q (w 0x19a643f8aa90cf6 0x6523adcc9b1541 0x6c409c87c3840a 0x22024ccc21d035e) (w 0x644cc875b0aea 0x19a432d848b090e 0x33b22bac877004a 0x8740d781b10272)) (q (w 0x266646787f88eb7 0x15d601289370ae9 0x20fa4a7c285129d 0x28743fc45758aea) (w 0x21dc2a788511026 0x2e8c15482b3030e 0x15d413b8861053a 0x275c4e745758cd2)))))) (q (q (q (q (q (w 0x56c4ef84bd10c2 0xc443da8411081a 0xe342e788811542 0x1ed20adc52f10f6) (w 0x2a841888327081a 0x56c32d887b1206 0x56e3348575004a 0x21da2bac48b0cb9)) (q (w 0x30bc438415b82b6 0x56e0ad887e8cbb 0x7866ca81e10b75 0x56a334c48b155d) (w 0x16fc61b48719396 0x273e470815a9207 0xe2415a82b31839 0xfd41f889690066))) (q (q (w 0x21c453985ef1202 0x195433581eb08aa 0x56c0128a6f0ca6 0x21c60ad89e1139e) (w 0x1cea4e7c3eb0bdd 0x2cdc43849d794c6 0xec36a415b82b6 0x5ce0b985808077)) (q (w 0x306a438c2b11905 0xf545e749df83d6 0xe9631e83a487ab 0x352a2e4c4e90b91) (w 0x148409149e18532 0xc6608a83188247 0x30024f3c2250581 0x4546d94a1d8aae)))) (q (q (q (w 0x5ce2ad81729553 0x29f22adc4e90f21 0x13e456e479188fa 0x34840d242ed85da) (w 0x174c0ac891c834b 0x29f603384628ba7 0x2bb42e988d9099e 0x19c2698462955f)) (q (w 0x2b760ad887c80cf 0x30a2586c55d0039 0x26bc3e34b198b46 0x21fc51c854c9667) (w 0x272c2838dd31102 0xad4246845c9707 0x1bd4584832e9713 0x10843de811903fa))) (q (q (w 0x1f7418880650cca 0x21d443f8cb7006e 0x28c46014b09844a 0x59c1f583a50972) (w 0xacc4ae82e913be 0x2cdc18881fd065e 0xbac56280371392 0x148c28382491612)) (q (w 0x32dc2104a318a4a 0x2852210c87510fe 0x69c44781650886 0x295442885a906be) (w 0x277c1f5848d014a 0x257417486570b7a 0x49c21089c90caa 0x31fc0fe832f0232))))) (q (q (q (q (w 0x28c415a80370622 0x21842838249044a 0x20fc5c185230a4a 0x31a41ff8026814b) (w 0x283c4c789910c42 0x153443f89c90b7a 0x1db450f89650f2e 0x1f243e68449088e)) (q (w 0x21ec33787bb0f96 0x20fc440886110ea 0x2b742838b83014a 0x2f4443c40a590ee) (w 0x29657180a487ff 0x10862ce843b1381 0x1d6a2a6c27714c9 0x15343fc475b8566))) (q (q (w 0x10845fa845d0b7a 0x1d6c4cc4421890e 0x1f7421088510032 0x10861128249006e) (w 0x1f743fc88cf10a1 0x894210859f0b3a 0x21407380768843 0x6c61980b1015e)) (q (w 0xad42458b890b3e 0x30b203bc5750256 0x10ec5fa80af802e 0x1dc210445d890e) (w 0x146c49c824910c2 0x29443f851d0a32 0xcac32b442195ba 0x22ca2a6c4870a96)))) (q (q (q (w 0x250c4848677026e 0x1da4447833b06f2 0x21e45b0835f1356 0x1534440885110f6) (w 0x25741e983f110c2 0x19ac2de8b371396 0x125c112842109c6 0x2b74052851b0a0e)) (q (w 0x2a02052c877107e 0x2b8c05241378566 0xef219dc87d014b 0x28921e9cbbb0b8e) (w 0x9040454421946e 0xab42d186548483 0x88465c8186855b 0x15366e9815a8443))) (q (q (w 0x1eee1878c7f18b5 0x30e433082ad136d 0x21fc65b85ab0b82 0x1eec43083ff10f6) (w 0x56c29185250a9a 0x1d1c23142ad85ce 0x20a459986648a9b 0x25dc440887f196e)) (q (w 0x56c28381150226 0xab46e182ad05ce 0x280a156c83f02b6 0xab440947bb85ce) (w 0x7ec0ca42ad8676 0x331a19dc1b1035a 0xab443e488f9ba6 0x233e1158af4855b)))))))) (q (q (q (q (q (q (q (w 0x21fc01b85f90bc1 0x146c28e85071102 0x17860ad851905ce 0x17843ddc7bb10ed) (w 0x315a2f0c15b0a36 0x13b468249398ace 0x27421249819302 0x26ae1118ba89333)) (q (w 0x19fc4e0c3cd01c1 0x3146dd80310a4a 0x170a501c31b0cff 0x47429b4a0f931a) (w 0x149418d867a823b 0x28c611e826c942b 0xda0e8cb9503a1 0x19fe306860b0cfe))) (q (q (w 0x3232ec65d10cd 0x285401b4a37956a 0x31da540c6030c02 0xad42474add853a) (w 0x2c261e58db495eb 0x16740068085091d 0x9bc49b89311272 0x341c2ef8505053a)) (q (w 0x1914156823d0606 0x177e2ce89368a0b 0x191415682db16dd 0x263a599c88110ee) (w 0x9e40b8878d0eea 0x88c4b787f902ae 0x153c43085051052 0x2ce2282cb3310ee)))) (q (q (q (w 0x9ec4f988c317f6 0x1f7441481f700ca 0x2e242ef85b10ce2 0x1d1c37a87851286) (w 0x1edc288850f10a2 0x32fc4f287bd0f7e 0x141443c85c519ca 0x32dc43b854f10c2)) (q (w 0x220459989cb10fe 0x19141568cf910ea 0xcbc071812c8a0b 0x1fe41598a7513cb) (w 0x20a43de8a1f163e 0x30e456e81fd148e 0x19fc63f861707fe 0x21ec2918cb710fe))) (q (q (w 0x2a0433d82db142a 0x218443b85050612 0x59a1ffc645055a 0x16fc41941e983d2) (w 0x28cc40d45059062 0x8f418a8c9c8cff 0xebc1a28c8693e7 0x12ec65a84b4868b)) (q (w 0xebc1f6843e9467 0x1ddc3de443f8762 0x1b2e12186ca8eef 0x199433185c50365) (w 0x21741af8a5e9503 0x26bc5404a5f90de 0x84c0c081ae95bb 0x3841f48d068427))))) (q (q (q (q (w 0x2cce0198031001a 0x19ba5b7c27b1451 0xc2c4f24add95ba 0x332c40f49e5842a) (w 0x56a410c8171042 0xcc4e0415b975e 0x36ec00649c18062 0x27064e080c50bca)) (q (w 0x2e0e3f1838d0fcd 0x2202155c2230555 0x2ea616d8b9b9a1e 0xda5e7c0190361) (w 0x14fc1978a3103f6 0x14fe4988303053a 0x29605285e11025 0x17861ff86451752))) (q (q (w 0x23b40e381bf146d 0x6fc27584b4837f 0x71e1b68ab4837f 0x13ae01989c10c39) (w 0x6230eca870ce5 0x19a62cf875b0cd2 0x209442b8a130fe9 0xcac32a475b90aa)) (q (w 0x1d6c40749a19342 0xffc56489a08eb7 0x373468349a18bc2 0x10444d0862b00ba) (w 0x2b2427580370866 0x10ce2f083ff1832 0x14fc4bc85e50115 0x248428044eb853a)))) (q (q (q (w 0x106e3ad841b0ed2 0x21fc27588610bf2 0xd401880770cd2 0x17841ff8c190866) (w 0x21842fb841a80ef 0xc143348a5f006e 0x306403b83070606 0x29416a85e107fe)) (q (w 0x1cd203bc3ff0c8a 0x5c449643058446 0x155c2d8441b8446 0x13ae08385488867) (w 0x121c09b8575015d 0x117428c8ba2815f 0x1dc5d48b890b3a 0xffc32280a507fe))) (q (q (w 0x29615089f280ef 0x1dc1ff851b02b5 0x56e20a858e80ef 0x2aca22ecc7f0b1d) (w 0x23b45c245018542 0xfe455d453f80ee 0x6fc1d280bf0962 0x23741b786430c32)) (q (w 0x163c10286188bc3 0x1cd64e08cfc8c8b 0x28441368411157d 0x240c407475b8316) (w 0x240e40a881b1022 0xcc22a81c10965 0xb5c55a41c1806a 0x268646e8642925b)))))) (q (q (q (q (q (w 0x1cd403b492d925a 0x11042f049c185b6 0x27042f5892d08aa 0xacc0d7444185b6) (w 0x341c16b839902ce 0xe940df84b105aa 0x19142c6861903fa 0x27042f584410b2e)) (q (w 0x59e16d8077125a 0xfe20dfc3c11a0d 0x21821cccd07081a 0xe9647f885106be) (w 0xf9c6cb82d51502 0x17ac1b783988883 0x371440f44b185b6 0x16364588837100e))) (q (q (w 0x21e42c688ff1501 0x7bc1a882d51b2e 0x12c41c083990eb6 0x17ac0df84b30886) (w 0x181c0e0800d11ba 0x23b416d853f02ce 0x8440d4416780ee 0xc7a0dfc2b30306)) (q (w 0x6fc47f8c4906be 0x21443de876d02ca 0xdfc43c83e713da 0x19820dfcd970c8a) (w 0x165c0e0c3e7074a 0xdc61881bf0b32 0x12f40068b3308aa 0x17940b3809d1b2e)))) (q (q (q (w 0x6fe4e0807705b6 0x80416984ab1ad9 0x7be12180770c32 0xe962cc85970881) (w 0x59c4e081ef037d 0x7be5c28076837f 0x327c255c3831191 0x7bc03b88e3001a)) (q (w 0x14fe1c083a88963 0x5fc68383ef0882 0x110600589cd05b6 0x12c422083a502b5) (w 0x7bc0b381bf0c0e 0x59e03b82db0bca 0x31422e83470019 0x337a0dfc4b3096a))) (q (q (w 0x24dc32a82b50656 0x16442ff8037018a 0x7be4c085e500ee 0x7ba195c35f10a1) (w 0x59e0b380770bfa 0x19c20f7c457140d 0x1172220c5af1956 0x1c5c0b3445d922a)) (q (w 0x14c62988a0a8963 0x7bc32182cd0019 0x181c03b41ef91c6 0x59c0f784b0859b) (w 0x2741678c5c83df 0x90c61884b30976 0x7066cb81c0859f 0x5fc25984bd0a7e))))) (q (q (q (q (w 0x329403b815b0822 0x1624167458d993e 0x1102167c0770b32 0xed40e081b30aa2) (w 0x16642cb8daf059e 0x30c41668d970b1a 0x7bc25882f300ee 0x240a166c16705b6)) (q (w 0x252c2a88671060a 0x36bc0e083e70366 0xea41a888c08367 0xb540d98381081a) (w 0x181c221815b02fe 0xb3430383a500ee 0x1dc0f782db0606 0x5fe258816705e6))) (q (q (w 0x34120d9cb710ff1 0x31c25d88ed07d2 0x1dc2b28563001a 0xfa4252817f0c7a) (w 0x3406388ed0976 0x5fc31e85630aca 0xc1c22e417f80ee 0x5fc0b380770b22)) (q (w 0x59e03b817f0bfa 0x706063853111d9 0x70425d83c10949 0x15845c280c711da) (w 0x5fc4c081670c7a 0xc1c39a416780ee 0x1dc67e807705b6 0x7be5b687f482ff)))) (q (q (q (w 0x7040df82d706d9 0xb5c0e341bf91c6 0x59c0bf81c1001a 0xc430c41c791c6) (w 0x62416a81e8859b 0x5fc0e38971059a 0x16440df417f80ee 0x1dc0b3817f0be6)) (q (w 0x4fc19182d28313 0x194c24383850b1e 0x17fc01b80c50caa 0x16440c4800b0486) (w 0x5fe0b3807702fe 0x121c1d88137002d 0x10341b981898aea 0x31c0068383069e))) (q (q (w 0x104425984bb09c2 0x12ea0dfc8e300ee 0x12ac00680c70822 0x238c0df85eb00ba) (w 0x59c0bf860705b6 0x10bc29f41bf80ee 0x200c4a78858838f 0xdb41cc42cd8fce)) (q (w 0xb3e2f5841105ae 0x2c329848706de 0xc146b982ce860b 0x181c16d81bf0016) (w 0x17f403b816702fe 0x1520bfc07702fe 0x71c00d80d100f2 0xc0c27289cd05aa))))))) (q (q (q (q (q (q (w 0x3406385e511da 0x15616d80770066 0x25c402a81c11709 0x15942b1863f0c7a) (w 0x59c03b817f0ac2 0x17f40e0800c80ab 0x158c2b2856100aa 0x15603b817f0c7a)) (q (w 0x129a03cc1d105a5 0x28e46d340c787ea 0x154283888110fe 0x59e1e18d0681a3) (w 0xb6c068417f869e 0x370c6bb807681a3 0x21e20dfc05501a2 0x135444041c1997e))) (q (q (w 0xf1c36084bd10fe 0x34416d85071a0e 0x36ec4718055037e 0x6fc062811501a2) (w 0x17fc55b40d180aa 0x34420b852d082e 0x1e20dfc07700aa 0x71e018800d048a)) (q (w 0x141c4408add10fd 0x6fc02a851d1302 0x1dc06885f301a2 0x346157874e80ab) (w 0x1dc5d7861108d9 0x6fe02a8a1500aa 0x1720b1c1630ea9 0x34b2063c077018e)))) (q (q (q (w 0x304a0e8c1850542 0xa7457b42af8a4a 0x26243d042cf861e 0xc1658383670902) (w 0x108c5268b8b0c41 0x2274448881706df 0x1dd44c18a2e86e7 0x21521c1ca271026)) (q (w 0x2e2c6ab437386e6 0xdcc4098383145e 0x21ec5318d970ff2 0x91c16d837390fe) (w 0x2a8418285a91256 0xabc01b8311001a 0x91e2278643111e 0x19ec19780e31589))) (q (q (w 0xc1615983110422 0x91c1598bef006e 0x1d82123c2af160e 0x2714187829d0f5a) (w 0x2f441234383855e 0x91e1578b070706 0x341e48baf1959 0xabc22782470a46)) (q (w 0xdc2918974848f 0x39452543858c1a 0x172072c47708ea 0x39622780e50bd6) (w 0x394329848106e5 0x146c18281fd0733 0x2c1c01b8a330622 0x170c3cf8009111e))))) (q (q (q (q (w 0xe141228a61008e 0xabc123864300a2 0x139c1e84047889e 0xe140238523174e) (w 0x190c157824700a2 0x18346df4047889e 0x7f4604839880a3 0x2c1c1888aa1060a)) (q (w 0x8e411f8007111e 0x113c321824314c2 0x8e6157804700a2 0x148c122c4111959) (w 0x1c1218239006e 0xabc2278643008e 0x2a845e58bee808f 0x8e626f847d0a36))) (q (q (w 0x2cd2121c7a3008d 0x24ac1b9424785b6 0x186c07243738b52 0xd2c1b98481087e) (w 0xc44182801703fa 0xabc5838383006e 0x11c1238239111e 0x2ebc12240e58486)) (q (w 0xabc22780e50a46 0xdc306898c81cb 0x11e0728047055e 0x195413b82b3073d) (w 0x19ec01282f30c16 0x11c2918baf138a 0x3961578036808f 0x183c02382398c22)))) (q (q (q (w 0x2e842e44047808e 0x916603805c8487 0x91e2378a191b45 0xabe65e879314d5) (w 0x35b2182cb9f087d 0x171445a434b847e 0x2d9432343739152 0x28ac42e43838b7e)) (q (w 0x259433088b11132 0x22d21c2c6470f52 0x216c44b88af158e 0x12f42748d97070a) (w 0x20d42f8881c870b 0xe6645a88051092 0x183c33d810d006d 0x2c742a885ae874b))) (q (q (w 0x1ea43d787810f2e 0xf262118a928753 0x216c44b88af116a 0xea66cb83a90c8e) (w 0xf464588bbb1155 0x113c25a86110749 0x13a41d043a591fa 0x17ec1d0c047074a)) (q (w 0x113c0bf43a58c0a 0x190c3c58cdc82ff 0xe94291838702fe 0xb7c66e417f889e) (w 0x29c461d844f0c86 0x35540bf8d45017e 0xe94531817f06a2 0x9f46a1417f808e)))))) (q (q (q (q (q (w 0x21f441488130446 0x125469b80a304de 0x113c1078bd308de 0x18fc02383190a36) (w 0x301c33540a382fe 0x379a0bfc17f0146 0xd440bf8d9713de 0x11c1d28a630146)) (q (w 0x11c28d8507070a 0x198c43f40a3966a 0x5fe32387a912ca 0x146c0518d970bda) (w 0x24d419740a3808e 0x28e6e980a285bf 0xea218ccc630c8d 0x113c25983b5008e))) (q (q (w 0xe1605188830c06 0x28c4418d9702fd 0x19ec0868d1a82ff 0xe1422780a3096a) (w 0x12f446d417f82fe 0x12f4362438589d2 0x5fe0bf84e90753 0x86610c81610361)) (q (w 0x22ba1f3c0a31105 0xf9c45a888f055e 0x5fc42d88a9112e 0x5fe0518047089e) (w 0x1b0c5d7813b0811 0x113c26f84b3074a 0x2dd20bfc17f0146 0x18043da42af88fe)))) (q (q (q (w 0x28c663817e874b 0x5fe4b28cfe8147 0x21621f3cc0b0145 0xf9c44144419352) (w 0x1e5c2118a5688bb 0x21d443d86470f5e 0x1ea44b2887f0882 0x1b32220c45d0c8e)) (q (w 0x17d4220445d889e 0x23345e844418146 0x110422784df0146 0x11b401885e288db) (w 0x233425983c7087a 0x110422780a309be 0x21f405185f507ce 0x156c25c40a3808e))) (q (q (w 0xf9e227836b07d6 0x2b0431181db19ad 0x11bc6028bd2887b 0xdfc1a74441889e) (w 0x12964e888a288db 0x129e1ef83d90a69 0x12ae5c2825b0c85 0x190a258cb8508d9)) (q (w 0x12c65c284b11a3a 0xf9c298c1eb0bdd 0x18627480610cd6 0x25946cb866307a1) (w 0x100c1ea43e78f02 0xd8c38f873107ce 0x23c4252857f0666 0x1ea43d783df12ca))))) (q (q (q (q (w 0x298c46d86471b0e 0x1841c58459092e 0xf52030c6110146 0xda199c1d9122e) (w 0x21f4292852300c2 0x4ec2204061808e 0x2fc25988ed0146 0x2fe2278061096a)) (q (w 0xf7e2d7890b1b4d 0x20da05fc907017d 0x22ac458881f1b42 0x1e14199890c87cf) (w 0x15445238c430f7e 0x110603088828667 0x117205fc2d5017d 0x2ac229fc44f1a2a))) (q (q (w 0x18429f455b8562 0x19841e8457f8146 0x26e46cb89650f02 0x21f41c2857e87a3) (w 0x12cc09d8385808e 0x19ea2bfc44f00c2 0x113c30780371b82 0x16360308611070a)) (q (w 0xf9e6cb89e307cd 0x283c361813b1959 0x12f42c68a6307ce 0x18422784410afe) (w 0x4ee1c28351017e 0x16fc2208b9d1b8d 0x4ec45488af0aa2 0x4ee023838506a2)))) (q (q (q (w 0xe1625d80c30961 0x18441f3c60f0f69 0x102636184088963 0xf422bfc0bf00c2) (w 0x1b0c47a8cad076a 0x110405f8061089e 0xe842bf84e7097a 0xf4651180a28743)) (q (w 0x2f4a1d0c3a10276 0x11062278d610956 0xdc2d783b50709 0x291c3df860f0f0a) (w 0x18442a88441097a 0x113c44188b51b2e 0x1841d088a9115e 0xe1609d80470146))) (q (q (w 0x22d4199841d0d15 0x102425e84e90b7e 0xe2c22c8497070a 0x225c45780610146) (w 0x11c05f83a11152 0x363a030c13b07a2 0x11ec23880bf178e 0x146c26f80a312c2)) (q (w 0x150205fc44f00c2 0x12cc05f8a5d085e 0x18426f851b08f6 0x2b7c030c0a3089e) (w 0x4ee5e88060817f 0x182199c5250a46 0x358465d43858c0a 0xf4630680608743))))))))) (q (q (q (q (q (q (q (q (w 0x14fa204c18118cd 0x314c1d080a30666 0xe861998061089e 0x21fa1ccc399115d) (w 0x1b1443e44418cca 0x11c1d084e9097a 0x11c64c888a28743 0x61c2a789291af5)) (q (w 0x2b643d788f115ae 0x373c4cd880288f7 0x153c6bd857902ae 0x11ec02b8c73097a) (w 0x260c4b288f1094a 0xe6456c87a90f5e 0xd442418305002a 0x15ec59d4305804a))) (q (q (w 0x57410b81aa8733 0x1e940b887f882bb 0x11ca0d5cacb1962 0x6ac25e815d0746) (w 0x263c0b4887f0882 0x25944c388f1094a 0x113c32387a90f5e 0x5761b58399004a)) (q (w 0xccc1c280470609 0x3436780bf1406 0x28c1d083670276 0x5720d5c44f00c2) (w 0x8c5c381ab00e6 0x280c00686cf0732 0x18422780bf0276 0xe141b5836706a2)))) (q (q (q (w 0x11c05183a10666 0x12d2011c0610c16 0x182c01b80c30752 0x1840118b87089e) (w 0xccc1c28351017e 0x246c1e880470742 0x8e05183a106d6 0x2334023c60d1a19)) (q (w 0x184011844f09be 0x33ac030c6030047 0x1841d2802280e7 0x12b4435402380e6) (w 0x205452687fc80c3 0x38c17840739126 0xcbc683891b03d6 0x107400f83d28147))) (q (q (w 0x188c219819903ae 0x16fc627838306b2 0x1e5c4788ac11ab2 0x1ea43d789830f02) (w 0x7b424b887b0c8e 0x21e443a861110ee 0x21f4301802310c2 0x7c3088076803f)) (q (w 0xdc00fc60d0046 0x34e205fc5230a4a 0x183c64740c39942 0x7c05f83e681c7) (w 0xdec39386d68277 0x313c5b08359087a 0x28d430f8d590b7e 0x2d045f5877282bb))))) (q (q (q (q (w 0x20fc0ae8c4f04fa 0x20a443c88771ab2 0x23c401b83fb10c2 0x1ebc4c189870f2e) (w 0x187c36186470f52 0xab453189c5003e 0x4ec01180bf175e 0x4ec1d2887a8277)) (q (w 0x1d5209dc01f017e 0x9f4409415d8aca 0x4e40ca41999052 0x19ea0f6c8710357) (w 0x7c01b8313017e 0x21ea00fc13b0c16 0x109406440bf947a 0x28f4435409d813a))) (q (q (w 0x31451940c990de 0x4f6090813c8277 0xab63248d690f51 0x7c28d83110cf5) (w 0xcce5de801e860b 0x4346bf89010699 0x7c28d867b09c6 0xc143078036821b)) (q (w 0x346c1f0434d821a 0x7c28d834d0666 0x43643f810d060a 0x1a821a6c3170cf5) (w 0x3921c1c5cb0b9a 0x36c2a340e5860a 0xcc00f851b1afa 0x1804369840d0822)))) (q (q (q (w 0xccc072810d0cbe 0x11c00f40db90fa 0x7e06d860b01b6 0x8c03b860f0471) (w 0x3c4133401f803e 0x13dc177402381e6 0x105c2a440478cd6 0x48454540db881a)) (q (w 0x242078c08301cb 0x4361c480f38012 0x2440af817d0359 0x8743dd41ad801a) (w 0x65401880908473 0x432048c23b046a 0x4360ca80350062 0x60401b837d0359))) (q (q (w 0x2440868911010a 0x8e40d788710272 0x246a048c2b1002a 0x6561d883af07da) (w 0x12fc44641ad802a 0x1f0c0d7423986ae 0x57c1738b9b043a 0x2141738b9b0b42)) (q (w 0xeb211dc2b1002a 0x542d084370122 0x3417383651736 0x21c448d815f0476) (w 0x21fa048c21d0b42 0x191c3d489651756 0xb9c32e8af9116e 0x120c244848d0122)))))) (q (q (q (q (q (w 0x8ee1ab86648123 0x354c3d4896510fe 0x7c241848d0912 0x21f2048c2e70122) (w 0xbbe6b383570dda 0x2fe1ab80bf10f9 0x1814177430590fe 0x52c173801f0bf6)) (q (w 0x123404884830912 0xb9c10e830485df 0x123400f82ef10e2 0x2442cd84830912) (w 0x87425c830485df 0x60c190832e8667 0x166c16a8333035e 0x13c02582e713b2))) (q (q (w 0xfcc00680f1010a 0x120c244848d06ca 0xac400a8cc50142 0x27c04882ef0b36) (w 0x21621583ac809f 0x10dc182409f8702 0xdfc69e83ad08aa 0xbbe041800d170a)) (q (w 0x60e0c18211035d 0x166c00a804f013d 0x60c01b891b0122 0x5415880910b36) (w 0x246c02782ee813f 0x166c662809f05ce 0x123424484830122 0x652027c2b1002a)))) (q (q (q (w 0x13c041800d06fe 0x166c1588015198a 0xdc1c081ac8107 0x542cd81830106) (w 0x432041c04f0562 0x21c40d7815f0302 0x20c15880150422 0xda048c04f035a)) (q (w 0x13c0d68091082a 0x5412e833a8123 0x4845568083010e 0x27e02782b10122) (w 0x31bc04f800b1911 0x5404880330242 0x150a048c083009e 0x27e21a83ab139a))) (q (q (w 0x225444c83571479 0x26f443e410d912e 0x273455e88611a7e 0x606005835113b2) (w 0x65669f823908c5 0x1ea44a681ad90c2 0x8e6086887d0c8e 0xeac65083ef157a)) (q (w 0x2c173809f0302 0x246c08985a30b42 0x2af41738238813f 0xeac21a83ef07ca) (w 0x168404f80a906ca 0x27e48d80570b46 0x24843de8c2708e1 0x4340d687430e8e))))) (q (q (q (q (w 0x2af41fc85bd05ce 0x2a648d81130a86 0x60601282e709fd 0x60407082dd09fd) (w 0xe241a380a91916 0x27c1ba83970736 0x4840898aad00ae 0xac400a80330062)) (q (w 0x168c2d08083009e 0x7c009409f8122 0x4ac17383048027 0x5404f8c330153) (w 0x4c2d0804f0562 0x27e04180910b46 0x33bc23a8dd51599 0xac404f818180e2))) (q (q (w 0xac40c0409f809e 0x2a45564181809e 0x4c2d0804f0562 0x60404180910b46) (w 0x4c2d082388153 0x20c04885a3035b 0x2a605480570302 0x322c187851f0349)) (q (w 0x2a42d080831736 0x13c048809f05ce 0x13c21a891a809f 0x2912027c2e70152) (w 0x14b2041c2b100de 0xda048c529003e 0x24204fc15f02f6 0x156c0908015136a)))) (q (q (q (w 0xd5c43740a9809e 0x25343b281950a6e 0xe720bdc7a90f62 0x22bc43688b519ee) (w 0x4340bd86471ac6 0x168c00983ab06a2 0x104c20585a10b36 0x26d428380a915a2)) (q (w 0xac4056807100ae 0x13c2ad8119002a 0x168418240a985ce 0x4e41be800c82f7) (w 0x10c40d788710762 0x6061588015043a 0x1c44da817b060a 0x5415880ad00d6))) (q (q (w 0x69653a82e7009e 0xbbe0b0821710e1 0xe041d8842b0052 0xc8604180150b36) (w 0xdf41a28d3d0051 0x4e4006816111c6 0x1ac04181af10e2 0x2b403883ff0026)) (q (w 0x13c00a89b50562 0x26fc32e43338642 0xd441f984b3116e 0xa421583c10766) (w 0x4c0c08333042e 0x26d40d2801f07fe 0x1ac03880570106 0x54158804f015a))))))) (q (q (q (q (q (q (w 0x60619080a905ce 0x4c2598ca31859 0x195418241a587fe 0xcec0b08029086e) (w 0x69401b8335185a 0x341bf8349068e 0x2a40c08121013e 0x26d4041807105ce)) (q (w 0x5415880ad00d6 0x5ea190c04f0ab6 0x694190817b8b46 0x341bf8349068e) (w 0xb9c0388083136a 0x156c0908181013e 0xac4056806b0152 0xa204fc04f002a))) (q (q (w 0xebc21f83ed0432 0x5ee0bd80a9985a 0xac42cd8183006d 0x13c2ad8121002a) (w 0x4c05441a58302 0x27c0d2817b07fe 0x20c03882e70302 0xac400a80ad136a)) (q (w 0xd940064083809e 0x5421b83ad013f 0xac400a82190052 0x2b612e88708153) (w 0x8e40bdc01f1735 0x6b463f81ae8303 0xac400a80370422 0x20c2418489091a)))) (q (q (q (w 0x540f681ae834b 0x8740c041ed8562 0x12340d680ad0303 0x20c056c4830912) (w 0x541588121014e 0x49c5454219809e 0x1be02782b100de 0x6040f6832512c5)) (q (w 0x13c1588a8b035a 0x20c2418489091a 0x2b410c81a5006a 0xcb443840ad8106) (w 0x49e02782b11516 0xc944b1820503d9 0x68402782b11516 0x2b60568057024e))) (q (q (w 0xd9401b837d0109 0x16840098304810b 0x122424180be8303 0x1cda05fc083091a) (w 0x22dc57c864709a2 0x120c05f801f0cba 0x21fc041848d0912 0x8740568c80817f)) (q (w 0x12241588181017e 0x2b6041848d0906 0x2fe31f8641069d 0xbba056c2e70159) (w 0x21ba0c0c0ad0b36 0x1d1c4b281950476 0x21ec31387950f26 0xb5410481cf1b2e))))) (q (q (q (q (w 0x542cd8cc510e2 0x4340c080ad0562 0x123424182e70912 0x11b422a825d0106) (w 0x120c24480c30ac6 0x166c1d683f10832 0x6040148015015a 0x394041805700de)) (q (w 0x60c027800d010a 0xac400a859b198a 0x1bc0c08029015a 0x2141bf800c810b) (w 0x542cd8cc5013e 0x60401480ad0562 0x250c681408580de 0x1a6c6d387b7189e))) (q (q (w 0x181c440887d10f2 0xb9c02789590c1e 0x49c0a58083091a 0x21403580f1006e) (w 0x2b42cd82b10306 0x1daa041c2d5002a 0x29c03580a906fe 0x21c42fe80370242)) (q (w 0x3314041821d1a8e 0x1bc056859b0306 0x13e1588015009e 0x1192035c1130121) (w 0x16640e8406f89ba 0x2162cc86548107 0x27e13e8223182d 0x223444c84bf10dd)))) (q (q (q (w 0x130c08e40a786ae 0x66c04a82548153 0x1bf434986fb18da 0x25611187690ee2) (w 0x2b61bb83791189 0x30e21185bf0c41 0x1194072c35f10b9 0x34fc43040f197ca)) (q (w 0x4762c8892a821b 0x49e440801f0219 0x20a44288b4d0f05 0x1d5402181628303) (w 0x21d40a9887e8087 0x58e4b28be682a7 0x16ba0c1c487026d 0x62c02141958772))) (q (q (w 0x8d41548c5b12c6 0x69603184628343 0x11ca0d5c1ab0361 0x12044bf41ad89e6) (w 0x73e18782728363 0x746140817118f5 0x2a220f6c5bf10ad 0x2d8441842098b9e)) (q (w 0x8e6568843e8433 0x1a2a177c35f0fb1 0x25ea182c4230982 0x33c456642b18562) (w 0xcb62228cb28643 0xcce41f822b1051 0xcee19780df1269 0x1fe4428894f10c1)))))) (q (q (q (q (q (w 0x7c43943458fba 0x151421d8492868f 0x6ac0d743498a8e 0x167c2428c2b0032) (w 0x2f605e84b88357 0x6be22984510019 0xfd423b434f82be 0x165410e81a886f3)) (q (w 0x20cc14187e686fb 0x1fb414188388703 0x1263208048870b 0x2b0a1c4c5bf1721) (w 0x156459143978aca 0x18c02d83528733 0x11145f2846106b6 0x30fc4c98be486a7))) (q (q (w 0xe6e1118b6e86b7 0x204a1cec50b1475 0x253458643a19636 0x8ac4aa43a39306) (w 0xea618a8be2874b 0x9921d5c29912f1 0x1882132c22b1732 0x15cc12c43ad9bc2)) (q (w 0x253434180650512 0x9664fb87a9130e 0x61414c8ced06f9 0xa7e14f8d3086fb) (w 0x34921bec00b06f9 0xdf41498235190a 0xa4e0c285950ac6 0x29e468c8111121d)))) (q (q (q (w 0xa4c5ad829906fb 0xebe29080368527 0x1b0c1d9c4170121 0xeba1e9c67b07a3) (w 0x142c33743af8a3e 0xf961548af087c3 0xda177c2ef0fb5 0x27145e3851f03fa)) (q (w 0xf9e1d789c483fb 0x26921f6c2151a91 0xcba1f7c6470f56 0xf9a1f9c2150622) (w 0xc44f243fb8c06 0x203c5b088108817 0x195419483a6884b 0x32194c66b12ba))) (q (q (w 0xebc33d40898112 0x35e2218c6030857 0x17a4194443d8e02 0x10fe1a288128653) (w 0x2092220cb290d41 0x1fc441387d5129e 0xad41a244519016 0x2443178109065e)) (q (w 0x167433d8431082e 0x25b408683290b3e 0x4263018c991396 0x2c0413c833916d1) (w 0x15740338aed08c2 0x21d425e883f0ff2 0x275c5ac8afb10c2 0x25342c882230b3e))))) (q (q (q (q (w 0xb6c19486ff130e 0x1fe413c8a968673 0x220417b883e8863 0xce42cf843088a7) (w 0x164408482db08a6 0x21e2084c96d0652 0x219a19cc8770d1a 0x432218c885088a)) (q (w 0x204a229c9cb12da 0xb9c22988290212 0xb3c300806a88db 0x180c23689c507f6) (w 0x11b619485910b3e 0xdc043830d15ed 0xfb40508272810f 0x330a1f6c207040a))) (q (q (w 0x28419782f30e7e 0x1f2c02b854c8143 0xbcc192867714a6 0x298c44080a115ee) (w 0x12f41f680870bee 0x18bc17382db0cd6 0x114c2cf801b0c56 0x11b456a8591053a)) (q (w 0x167422c848f1396 0x19ac5a289310652 0xb6c0c340a18bd2 0x205c4aa880e864b) (w 0x61c25e88290212 0x16742f482db0cd6 0xca42c880a108a6 0x116421f40a185ce)))) (q (q (q (w 0xca65ab87d08213 0x286050896d10c1 0x195a1f6c2250c75 0x10fe050847d0f22) (w 0x2252212c4251035 0x23aa229c8930b7e 0x18f4041446d8a9e 0x41c67340838c82)) (q (w 0x11c617b814c820f 0x32a23dc22312a1 0x80416982e10096 0x105c361861719d2) (w 0x12e11e8317069a 0x14c2170c2db14c1 0xfae4e480a107d6 0x124e01984170d31))) (q (q (w 0x124c01b8a671bad 0x25c417381e9072e 0x1154006895d07e2 0x27245398a550c86) (w 0x2e141f5801f00aa 0x7a605082e100ee 0xbdc53b87111981 0xa7413843979052)) (q (w 0xe5a1f5c587072e 0x220441f83eb126e 0x2cc65386430a0e 0x257448084b914aa) (w 0x1544e48a7314de 0x2841708077003e 0x209202ac1e908ae 0x122c06a41e98432)))))))) (q (q (q (q (q (q (q (w 0x21e4235887a8433 0x152170c85110ea 0x25c403b405591c2 0x274c0f28164872f) (w 0xadc5ef416596fe 0xa840b241e5890a 0x9ec41641658b32 0x25c40bd42b78fc2)) (q (w 0xdac309417b80aa 0x33c423784731a8a 0x113425043eb889e 0x19f401081d50a1a) (w 0x1c7c39086e10d52 0x153c13c8b2683ab 0x13041ce44558446 0xad42428658873b))) (q (q (w 0x52600d814888af 0x18fc13881431845 0x9b40fd83e688d7 0x170c367800c83f7) (w 0x19ec30683ae8927 0x136026808c894b 0x22a046c60d07cd 0x1c065408b800e)) (q (w 0x2600480ca800f 0x3201cc0390019 0x304006405380a6 0x30659b8054801b) (w 0xea2065c8bb16b5 0x113c19043a9847a 0x12ae471872a8643 0x6520e3c00d038d)))) (q (q (q (w 0x347c0fa41958aae 0x12b605083d283eb 0x2521d6c54f0759 0x7c025409584fe) (w 0xf7e2d583de8097 0x151a261c1af0c85 0x3fc6b544dd824a 0x9645df40fb81f6)) (q (w 0x18e43c644f78c6e 0x17c12a451b8c6a 0x348c633451f8452 0x144462645219222) (w 0x144407a85368a47 0x14a65ea85b28a4b 0x136e26d806313d5 0x265c359810517d1))) (q (q (w 0x183c686452d861e 0x4ac14d832e8a63 0x54428d873c8a7f 0x35624680d48a37) (w 0x249c045c1110115 0xa5c11a818b04da 0x124e2b084928223 0x196a2a0c47d1249)) (q (w 0x14c22a1c487053a 0x15c422f45318c22 0x151609582b088bf 0x1536323896718b1) (w 0x119c1ca80650021 0x1a5c34e83e307ba 0x55c0ac8151165a 0xd7c31a8c4b13e2))))) (q (q (q (q (w 0x119e5f0866e87bb 0x156e577810b0011 0x42e2ad810b000d 0x360a2adcde910fd) (w 0x1224607457b846a 0x6fc1cb8dd68aff 0x161e00f8077023a 0x163626384450e89)) (q (w 0x163e10e843b19a9 0x5222ccc1830cd1 0x16ce58784570b3e 0x28c22e1cd990cf5) (w 0x1da418189211692 0x204c0168d8b107e 0x172643b829d0ba2 0x22022e5c3031461))) (q (q (w 0x164457f896f0b92 0x1aa2e4c829126e 0x102c16789c5082e 0x21e2205c591053a) (w 0x24dc4b7840b0b92 0x1fe4583882915fe 0x131c3a445c992de 0x21cc33681270b82)) (q (w 0x21e423e8861003e 0x17462438851094a 0x316c3b483330d29 0x21fc16e820516c2) (w 0x49c43b85570ba2 0x218424388510cda 0x1844252887908fa 0x131c6f4874885bb)))) (q (q (q (w 0x47443f88770ba3 0x49c16e887b0142 0x21cc24388510cda 0x129423e8861003e) (w 0x10ae308842a85bb 0x19ac40985bd18a1 0x19ec1d7853d05ba 0x2144336812710fe)) (q (w 0x1f7423e8861090e 0x10ac43b85570916 0x21dc2e884a510f2 0x214443988610856) (w 0x11f40938487003e 0x218a16ec4a50cda 0xd4a252c7df00ca 0xb8c10f4353898e))) (q (q (w 0x202a10fc125065e 0xb0e16187d304fe 0xb7229ec30905b9 0x131c4aa45d1861e) (w 0x11b22f0c33310ee 0x178443f80470b7a 0x121c428866d024e 0x11f4430801f10e6)) (q (w 0x14f42e8833310ee 0xcce4ab83ec808f 0x1941f6c54f06be 0x1f7443b80471026) (w 0x121c245885110c2 0x20fc336847d024e 0xc4407140478a7a 0x80a023c04705ba)))))) (q (q (q (q (q (w 0x38e3fc887f1bd2 0x7c086843f10fd 0xc9c2178c8c8407 0x195c5fc8b030cf6) (w 0x1fe216ec047192a 0x21ec43b887f1726 0x262430188131052 0x18440238931026e)) (q (w 0x1a9a193c2dd075e 0xb6c101822106e2 0x19e449883270cbe 0x18343088a63040a) (w 0x4dc4c482dd075e 0x180c5274203808e 0x195c3298203075e 0x80c5274221808e))) (q (q (w 0xb7602386570ca6 0x180431684eb006d 0x88433d820705ba 0x41a110c0470ca6) (w 0x10ac1d780370066 0x8842fd86110c1e 0x239a023c203008e 0xebc2e1410791e6)) (q (w 0x1a4000803a8407 0x14fc0f38bc28077 0x309401b41e7861e 0x108c63c42219a52) (w 0xdc55485b885bb 0x36441d484b9174e 0x113c3bc86cf1b72 0xc9e483823d1272)))) (q (q (q (w 0x15e21b8c2e71025 0x1be4c1894d00de 0x572215c92b1025 0x18fc2b2856300da) (w 0x21fc52c886082bb 0x3440a4442f90a2 0x115622a877481a3 0x1da0eac1d503b1)) (q (w 0x10441e741d98486 0x121c49242438b76 0x10464718642879f 0x1eea236cd290341) (w 0x90a245c92b0b2e 0x9ba005c00b0ad2 0x3102121cc25171e 0x3ac07380bd079a))) (q (q (w 0x237c33540bd91c6 0xbc54d44eb89fa 0x8c434a402f929a 0x101424f44fd8aaa) (w 0x12ca201c37b0806 0x9a224fc6c10122 0x32c696416b82d6 0x15a62cd853d830a)) (q (w 0x107620e85090a69 0x12e2009c5950025 0x14d647184ab14e2 0x16e641c82811011) (w 0x15744d980671759 0x19e32387a9129a 0x2d522e1c4cd12d5 0x2f1c5534337866e))))) (q (q (q (q (w 0x12142408bce8ba3 0x2fd42cf82b3043a 0x178e2d58de88bc3 0x8942a7810d0e75) (w 0x1b5459087568bcb 0x1cf42a9856f016a 0x1c444c382251602 0x175e2e285d70bb2)) (q (w 0x17944338be71109 0x9dc04245e592ca 0x12944ed82530ff6 0x21643182250fbe) (w 0x15d42c889a91111 0x2164c38965010a 0x12962ba859119fd 0x43426385d70ccd))) (q (q (w 0x26a4588896510d6 0x2164b285e5010a 0x9243b38b2b063d 0x175e11282531246) (w 0x129404282770566 0x8ec2f2898712ca 0xad42eb408592ca 0x21ea11dc2770566)) (q (w 0x261c11d86550b22 0x21403b89651352 0x175c14287f6810b 0xac05d423b8fb6) (w 0x28822ebc20b094b 0x17843f845e584f6 0x318402085d68bdb 0x31822ebc2f7119e)))) (q (q (q (w 0x2ec01582fb037a 0x175c2f686cf0072 0x1b5405984b50a0e 0x1a9434386e70d8e) (w 0x52c0ab81510ade 0x29b449d8711044a 0x113c04085ab07c6 0x199425e809b010a)) (q (w 0x6f64b286630b7a 0x28646ee8417093d 0x15c23b84730902 0x113c04d81bd04ae) (w 0x5fc0428987044a 0x37a433284bd0b7a 0x1fea0dec9650cc6 0x9ec142882b1856))) (q (q (w 0x89449182570076 0x175e22c8711130e 0x52c0ab85e10ff5 0x1a1c37386b70bae) (w 0x21404081bd0d4a 0xf8c536893b02fe 0x198c6f485ab0cca 0x17843fe41bd92ca)) (q (w 0x20b22ebc14b02ae 0xa1413c87e1161e 0x30ac22b82b68bc3 0x248c2f087fd0b3e) (w 0x261c0bf81bd0bae 0x9ec3e841bd810a 0xade12482c30fe2 0x4c405a84cb188d))))))) (q (w 0xbdc1cc8c6103ae 0x1fc43ff87fb14ee 0xadc491871112ca 0x2ddc3b38987044a) (w 0x2c1c15b825300ae 0x261c1128aff17ea 0x6f4042854108fa 0xaf)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(5,8707921668563799457955),(6,873801142920011931),(9,1117025214377189545),(14,107598382906339412232339474),(15,2089179),(16,224855228514332),(17,11437233557518980227103),(18,1049465171914481850),(19,2878016373708952977426),(22,1144037462735388731),(23,1032476148312995015457891516450),(28,13020446739),(29,427444172193749217512072864287099185201173),(31,1270064574820999191),(33,524942193923226597285644402839),(34,54500619694764619603040166026785554456),(35,17114800353),(36,7822369847941442863256),(37,77078356133926475786576055),(38,124257028997271),(39,110513066680473),(40,17114685598),(41,116011497177243),(42,139104932937947),(43,126039704258811136393568309),(46,129758010237125),(48,8855446078258770772049),(51,299610809352771441897492545570),(53,123160269275287),(54,959373385405841557),(55,1032497610104032958599930724420),(57,107603032030833776471711840),(58,1914091971288031279),(59,136904634491092),(60,70729171052474814881349786),(64,25502392365),(65,1121523314969731241),(66,15385706070337602936885),(67,69520835515162494309302425),(68,873798943896756375),(69,105014300442775),(70,140203504967863),(71,1121520016971964612),(72,123160269275294),(74,107898658781167084682641433),(75,1342132618984276011),(76,1770123569155112988),(77,1062978719441445059),(78,5111761502371734968487073197613242),(79,4464553468634677567541),(80,16980582641),(81,9298226478424239046832),(82,1121499123834806441),(83,1135030266031145053),(84,12986944728738532925465),(86,31132533399492327435911186),(87,75264192596212490671079625),(90,27505866598602031528951835),(92,1603350193733214249),(94,581898013720523190951849705622),(95,909835989534924979),(96,16980582619),(97,1657386792460755017),(99,1121524415018467525),(100,9298239993616536404052),(101,1040442027123564713),(103,1765480878152605755),(104,75264155626139508274430105),(106,16711753881),(109,123709555335328),(110,25301958781),(112,67103463590368790980288686),(113,76170960468609500283592757),(114,1135017065582338117),(116,27986313341),(119,29017651170518961221894172),(120,102767992727026588422127636),(121,107214598815895),(122,210015244001311),(123,209465488687166),(125,94909827262577444943290399),(126,115463853326510728799469599),(128,126940679326662691903455254),(131,108504892618946119511457833),(132,7379508369785925312594),(133,119857237680279),(134,14631469139),(136,9187518980838741270680),(142,136905372786869),(145,9408852888124015198361),(147,14228111443),(148,1747605571018260508),(151,15704498297),(155,136903694819497),(157,579423041849166354041236054175),(158,855780697566339225),(160,819753550150434983),(162,12013912235),(163,115460667695267),(164,75263491484806059574755481),(166,572025878663094334),(169,138553499271261),(173,1044962122311262374),(174,8523418196279563821224),(177,229256563744853),(178,75264155491030419136331912),(179,120410147938491),(181,93693817303195486557331478),(182,196819493920803),(183,196819493969961),(185,196819493969955),(189,1121528264315855017),(191,27986362493),(192,70729539964799802055213115),(193,136904298799273),(195,102266796671027),(196,9187523507529925075142),(199,7859128224800700661913),(201,1116985074618114085),(202,13355929156956256428111),(204,100067638714425),(207,114859537981652103437107245),(208,616563962852477393534115446936),(210,12544200348022960529433),(213,41377109999037996752905982617736036521),(214,9335065929974743187604),(215,14295916706),(216,136905372639433),(217,1603410121479561269),(222,126039704182249942728269877),(223,136903896236219),(224,1053912140182437980),(225,940872817863784683876928446523),(227,8633950029289935356063),(228,1058459173606678686),(231,1148519072331514006),(232,93696437038120666986373161),(233,67405768890801585246396594),(234,2121046420888933881729058253486723715152953555982339104802),(236,1139547610359226584),(238,202317723467821),(240,8707921672961711882405),(241,4132421980222996709406),(242,1121523315103834265),(243,9408920465209780666521),(244,107603031922748481235230774),(246,1053952271551668296),(247,495226794768022015288283668530),(248,1387175209643450409),(249,210015244132399),(250,7158165462447820128407),(253,77077322891050875738276017),(254,140202833535153),(257,1148541613863559342),(260,1711436585461620827),(261,1342130966160039973),(263,614085967448973810198726082741),(265,72846340749794557503545480),(268,16711950489),(271,594279227944927364701203267743),(272,8523323604744403304606),(284,594281344819665946943241633928),(285,93095110286502005221842997),(288,824257148703932567),(289,69823066997088299727077529),(290,1049463522445557957),(291,66499000725603520987332794),(300,544995484000231449),(306,29621708125842119395303462),(309,6752323574330410852500),(329,132506654793897),(330,123159530414173),(335,7010586999661312336025),(341,1387155418165714969),(342,1080992561818968120),(343,1013431976714739865),(344,1085471975143637145),(347,819747501359177781),(353,819754098428944425),(357,1080992561818968156),(358,594271671346753880898440675381),(359,77078208514909848531697814),(366,106390158162094171938840649),(367,76169337236240345477677212),(368,1080992568463392853),(374,139104395993269),(375,954873082366435352),(380,210015244214319),(382,210015244181551),(383,102761830983068566870712357),(384,8670969634171584471212),(386,4612194984565418975305),(396,66527702081604),(398,140201558532279),(399,954862088324022309),(400,8080633281518480228505),(402,139100436201523),(403,1058466323251028151),(404,841850007206675450817648435240),(405,13422469189),(406,37782916801080430097506354),(409,29621818896383502203658260),(410,100617059377302),(411,229252805451826),(412,1053968765165486118),(413,76169337236240345477677211),(414,11363865416539444756521),(415,129660910084843282132140099),(418,7822320299547501936693),(419,2089050),(420,614091105568215151004823584920),(421,127007687368867),(422,140202632241335),(423,959382731254735013),(425,841837009003611811611706408985),(427,1008926177526521949),(429,563009333156814868),(430,1603350193397932105),(438,123709890977964),(439,34156139382771686790570025),(440,2072628),(441,1135043461243666541),(444,8744747599968431874196),(446,8892371076209278599337),(448,8855256894083771007033),(449,1783494179231195164),(450,9371765728147974070329),(452,544997684500103224),(454,69827377897575),(456,13135613073079688339529),(457,12101528036446701166600),(459,136903896236201),(460,1878057675569782834),(461,11363577185613537116185),(462,572025879401341019),(463,70730646787499310637891640),(464,12544596671387843338265),(465,126034501655466357584994332),(466,31133234438837317008842807),(467,1085495068377850032),(468,1058448729051619482),(469,102816619503766),(470,13578415989046484197455),(471,140202833862830),(473,15034212510),(479,4464364296557258154004),(484,563012083076833353),(487,1121528813870391497),(488,1080992568866242783),(489,9408920470160737566910),(490,1486237360290619461),(491,896368328770778159954463834154),(493,75264118597542821405933727),(494,7221379717263090432829185858117660),(495,8855000164714815438922),(496,210015244525659),(498,136904701452469),(499,140202833535150),(501,8634062633576015929516),(502,31132976170904537451110420),(503,4464621025928227135520),(505,1148550408480088224),(509,140203907621047),(510,11363460092572981239833),(511,1121522766086627540),(512,1657386792527847503),(513,856753038034392524721389887554),(515,15348114451677087088710),(516,1148518522240229545),(517,631424684560195056263444627608),(520,124259512238242),(525,38387195081297627378524201),(526,12987016787981905911887),(527,1657386792460591177),(528,14056927944257194131529),(530,107603253337730461379420212),(531,25301082206),(533,16712007732),(535,9298113886229363392594),(536,1035947775290556499),(537,1630362445917511722),(540,132506252353717),(542,170982581715006),(543,139104932864213),(544,3357681261968605069340),(552,524947029663407551148345409590),(553,1080992568462647392),(554,888906238060421015303562371113),(555,136904768659609),(558,67103500542409780936212632),(559,762600988545306953025147281458),(563,14094924830806597451855),(565,8486524692189158899862),(566,616563962852549451128153374872),(568,4686035998008068759607),(573,227806659927695041359027404825),(581,1144051210657538229),(585,8671010166568029536439),(591,8265132257350518423754),(592,104575662488404121520398365),(594,10404369007379052978194),(595,1585320401457225797),(596,100063678767145),(597,8191345281054807646370),(598,77078356174458872433213630),(599,7822239208911122407465),(600,17114652894),(609,124259109585058),(610,1531273906789957709),(615,1769967986112372780),(618,69827377741916),(621,37783396357874051482624025),(622,1013431976714698911),(629,139103993241787),(631,100066833408057),(634,8301994215350193037460),(635,4464494900946519007257),(636,139103322218668),(638,227054654545955),(639,1135030266232520916),(640,9187518984687434784937),(642,1080992565644075062),(649,13909417057456738754619),(651,11363613216609780801565),(653,1878047777616207907),(655,11363577186163292930067),(656,9408924945719328317593),(657,12987079838376688607257),(658,14094897809208430526495),(659,139653010940122),(660,69293758047160790948467864244087668764),(661,75264303276668684913254568),(662,77077913339983071884419224),(664,17114652897),(665,520009945263184042463282894520155323465752),(666,70730278001244871763181722),(669,1585326998728319008),(670,70126220951334574999658665),(671,1013414382045364377),(672,1121528813870391509),(673,1121523865665216695),(674,1085491218006483097),(678,68727597604893),(685,16913350765),(686,1531274456545533971),(692,8523413686082866700457),(698,136904768757913),(701,927842690590482582),(703,8892344074403931488409),(705,196819494158374),(706,208922913775708),(707,1121528813400580308),(710,563016479982395465),(711,1085497267669508265),(716,1121528813467369641),(722,1630362445917511754),(729,9187564033328964608153),(730,138554169589859),(731,8670992136225057816730),(732,9371765736944067092537),(737,563016479982157853),(739,195720251088973),(740,9187564044874708656182),(741,102816686727334),(744,140203907703009),(745,1603343596663513133),(746,208915598811181),(749,855785096552456355),(751,136905372541111),(752,75263897371675189018271785),(753,8389501035),(754,38386863026392951834222614),(756,16980517101),(757,138554573168874),(778,195720250826797),(782,572025879401316414),(792,136904298651801),(802,628946084140271246017618886854),(808,128651250049116),(814,9372081028507381694548),(820,9187564039926034366633),(830,213859441066002),(831,1080992565509857332),(832,216058464321554),(833,12544330952411214946329),(834,218257487577106),(835,220457182003228),(836,224855362748446),(837,563012083076792400),(839,1661881595122647120),(840,22885146716),(841,3547433),(842,227055728476210),(846,213310356422684),(847,2804125800877313556508),(848,217708402933788),(849,111232391533902788586487848),(850,222656205258780),(851,233103042428978),(852,213860246470686),(853,1873556275770875945),(854,217708537167902),(855,231453774987314),(856,3137883),(858,98966449619093),(861,3252503),(862,136903762026520),(863,1585320401457225760),(864,990912328639266975),(865,131957100691615),(868,3383643),(869,129206710657187),(872,3318049),(874,777516413555755586005349187610),(876,3252519),(877,23576045938032805247467550),(879,12101573072443377524744),(880,3186987),(881,3219755),(885,1711436585126076493),(887,16107151469),(888,1008908583192756275),(889,92367097372725),(890,3449141),(892,2892123),(893,3547445),(894,3383607),(896,3449143),(898,3547447),(903,3383611),(904,3416379),(905,24093106283),(906,2877975834164675854366),(907,13825990843),(908,881445952768691939758376714258),(909,4685936919366223913033),(910,3416411),(914,3252551),(918,3481929),(919,3514697),(921,3219787),(925,229254751731762),(926,229253677752355),(927,12483723315),(931,3449173),(932,3984960641266122113097),(933,3615976219646274117682),(936,1121523315104096440),(937,16980353237),(938,6789217068525479542932),(940,563003286044246096),(942,1144037464950333535),(946,3514721),(950,3449189),(951,1914083723407073316),(955,209463878107174),(956,124258908332215),(959,279806791260160363900634021929),(960,3416427),(962,3481963),(964,36573142359167619555549221),(967,1080966177231274111),(971,3481969),(972,74961702850860255914098888),(973,196819494035491),(974,4612194957624632320041),(978,93094003535909572592468022),(985,129206912049330),(988,27985420401),(994,572025878327287863),(995,1720444882952609847),(1040,9372081028507381432372),(1071,837768498012176421),(1080,8560194570494699405465),(1110,13135135721761327120452),(1113,199027711631434),(1118,544989436484976690),(1119,999919527893114955),(1121,215509513912350),(1123,31132717844420014532444178),(1125,210015244214327),(1127,4685914399168258334775),(1128,1062978718233223331),(1129,2804202360970796040210),(1130,25692477869176789232009237),(1131,1062978719374139562),(1132,216059135492124),(1134,13020651699),(1137,14698569890),(1138,129208120131762),(1139,93695551328666912121307177),(1140,3481957),(1143,11363865416539444756516),(1144,3481959),(1147,32342565983224481504968742),(1148,8264952076524132671509),(1149,1080956278068961333),(1154,199018785882154),(1155,121510733455547),(1156,3383659),(1159,16175128734),(1160,100617260621977),(1161,199019188805674),(1164,136905372377257),(1165,1671349),(1166,195720318345252),(1167,1603335349118509092),(1168,3383655),(1169,1387141124581662756),(1170,136905372786904),(1171,1121496924677259414),(1172,544966344794587156),(1173,16712007861),(1175,127007687401635),(1176,16711876791),(1177,66527366152230),(1179,16712007863),(1180,129207314702514),(1181,208915598680155),(1182,3088753),(1183,1058472920992039067),(1184,66527366496326),(1185,3383679),(1186,4686017981958144327735),(1187,25301082174),(1188,69827109044280),(1190,3416405),(1191,3136315827835799674905),(1193,10403119255),(1194,3800443657084633423922),(1197,25703686200),(1198,2072780),(1199,27918278712),(1201,104465887043734),(1202,3416445),(1204,67103500542403732950991004),(1205,68727597662264),(1206,16980517077),(1207,16712081577),(1208,16711999657),(1209,8117540287063797637315),(1211,1121500773102297238),(1212,102816686727318),(1214,3449209),(1217,3416421),(1218,69827109306424),(1219,3416373),(1220,16711876789),(1221,136903694672053),(1223,24025817126),(1224,24025817158),(1226,990909030104334357),(1227,140200014946454),(1228,9298240007367345021140),(1230,230905831366748),(1231,569516497928940579173858312344),(1232,124258908389563),(1233,117111210401979),(1235,810733705035440277),(1236,25502392433),(1237,1715925339601297461),(1238,13135613054937746448420),(1239,3137917),(1240,572025879401300030),(1243,1716000116325138600),(1244,3407993),(1245,3121273),(1246,544982289659494420),(1249,544989436686442532),(1250,17114579127),(1251,309517654766519300482801557554),(1255,1080994218401947820),(1258,8560329682332281020552),(1259,1878129702909657138),(1262,32342123319906909152313362),(1263,1941725),(1264,100617059377312),(1267,1414162722144469018),(1268,1148519072331595936),(1270,208915598762076),(1272,1603340847549161545),(1274,207266331328604),(1275,206716306628633),(1276,71335220530913799000727762),(1277,11363446580124630360089),(1278,195720653922372),(1279,25502392427),(1280,1860040527677186101),(1282,1657386792527863881),(1284,3984938119419493163028),(1286,195720318378020),(1288,1040435979809480854),(1291,1531274456948449353),(1292,13624737989),(1293,4464526443738177118233),(1294,1612347497383321641),(1295,3449191),(1298,12987016787982040137801),(1299,1612345298024587305),(1300,93090424309049696622772249),(1301,4464621025928227291209),(1302,8523817054),(1303,1603340847884443689),(1304,855786745887121574),(1306,196819762864198),(1310,68727597834332),(1311,563016481458847800),(1312,226507784814684),(1313,1121500773102256288),(1315,1711436585461702748),(1316,2877899259225504448536),(1318,1603343596931948585),(1320,25637150847),(1323,202318529044560),(1324,4612194975768520573001),(1325,13245041498890372005926),(1329,15705358435),(1330,3984960621472765067305),(1332,27986460764),(1334,208915598680093),(1339,1414200105942573082),(1341,167680758104094),(1342,12544200348022960726045),(1343,8892344074404938490016),(1345,69827109331035),(1346,27985420396),(1347,25703719020),(1348,1711436585126076507),(1350,1121523864054464665),(1351,3984978655114875707442),(1352,11437233557518980358191),(1354,1004407182857732255),(1355,93700237360177264957308984),(1356,208915598811243),(1358,752757008528485589079187308552),(1359,1720444883153936415),(1361,124835942883499305475727394),(1362,8707921672961711890605),(1363,16175161502),(1365,68727597793336),(1367,7971868490305941762695229778575413),(1370,8191345281054673428652),(1372,819738703185780789),(1374,990912328102043799),(1376,196819762864166),(1381,819747501359702073),(1383,34155733437280435375947804),(1385,9150593986731625611357),(1386,139653010899039),(1389,9298167936026860560442),(1391,16980467925),(1392,98967321780281),(1393,1884259),(1394,4612194978517769429065),(1395,126458065084500),(1396,15385620501941931622450),(1397,1531274456545771597),(1400,136904701452472),(1401,72544183090872744565268586),(1402,9187487474335128027321),(1404,9372081028507381792864),(1405,16980467932),(1406,136904768413849),(1407,136904298897591),(1408,1878054926186668085),(1410,136904701550793),(1411,16711852185),(1412,8670960626971926872218),(1413,215506963595273),(1415,136903493345433),(1416,136905372786872),(1417,1139527817135734856),(1418,206716306628649),(1419,38386272807148185243189276),(1420,136902688039081),(1421,12544222869319833788441),(1423,1612347497383387177),(1426,1878059874593038386),(1428,218259165700130),(1430,213860716535842),(1431,13171227499348166475796),(1432,10182981076687983411221),(1436,216059739791394),(1437,999919528095088794),(1438,202317723607117),(1439,1878059875398467634),(1440,11363577187812761837597),(1441,136904701452441),(1443,107598013890386547947511829),(1445,11274723365),(1446,1917027),(1447,14094897809208430526543),(1448,136904701452471),(1449,4464526443736432287763),(1452,16980467937),(1453,13020618931),(1454,128654940856372),(1455,136904298635417),(1457,481941790480973874),(1459,1387139475112665107),(1461,210015244525647),(1462,4169446090902021226537),(1465,1878060421999927332),(1468,15704399981),(1469,131953275027624),(1470,83566709350441),(1472,11437233557518980341782),(1473,8855473066866287550488),(1476,136905372541081),(1478,1342104577746755623),(1482,855786745484386458),(1483,228705331593254),(1485,139654890127590),(1489,9187564039927511023817),(1490,1008898684031033397),(1491,990912328840634522),(1493,208915598680149),(1494,3136257265096450080786),(1495,17114579131),(1496,13135613063733839470612),(1497,26106159122),(1498,4464598508477295796265),(1499,15385147558010427162674),(1500,8389599340),(1501,199019188805706),(1504,544982287713189913),(1506,66527030820914),(1507,17114603679),(1508,563016481458888789),(1510,544994384287301682),(1514,229256563843149),(1515,14021128846211247677481),(1516,3136320334183736295454),(1523,208915598630997),(1527,136904298897592),(1528,1720444882751307807),(1529,208915598630941),(1530,136905372663977),(1531,136904701649097),(1533,1387139475112747028),(1534,127006143865001),(1535,72846304040963891955007624),(1536,1612345298024521769),(1542,544997684500004920),(1544,1085497268139327657),(1546,76775644937549720843518036),(1547,4464553468634677575730),(1548,139104395993275),(1551,1878060973500547109),(1552,1008905283852820539),(1553,69520023853916902279889046),(1554,8523251547150365376687),(1555,14020507397294648033377),(1557,136905372393641),(1558,70126184012814281074090120),(1560,124258908332213),(1566,810731503931039785),(1567,1711436585126027349),(1569,563012082405703748),(1570,1022421581300048022),(1572,195721459228708),(1573,66527030706212),(1575,66528037658660),(1577,1058467972988494019),(1578,1040435979809603753),(1580,208915598581789),(1581,1121500773102297254),(1583,878300893853974677),(1584,1414164371814653994),(1586,1720571878760570927),(1594,1148518522441580710),(1609,7822239241349198676025),(1610,17114685662),(1611,122609372291223),(1612,140203907342510),(1620,1080966173539803194),(1623,837761893560393765),(1625,4612172461069388365874),(1627,138553499222109),(1630,15385584477001659424875),(1633,4685914399168258359346),(1635,17114734814),(1636,855784546461147305),(1645,107212988154007),(1652,7600914342914796273814),(1654,12080947362),(1656,121510733455532),(1657,1387139475112869933),(1658,9187491980684071444640),(1660,1531956),(1661,25503285373),(1662,129208120098974),(1664,1532028),(1665,14094393438491462590576),(1667,1671355),(1668,8634112120936322236466),(1669,16980287594),(1671,138554573111423),(1672,1121513418693992617),(1673,1531274456545517588),(1679,13020602547),(1682,1040435979809628329),(1684,13825990839),(1685,1827007),(1687,1040432131183288470),(1689,9408668240539762811033),(1696,1531343726248108100),(1702,1616851647035359274),(1703,138552223940788),(1704,508965587268436018),(1708,195729177788484),(1709,229264282435652),(1710,210018935758907),(1711,66527634685988),(1720,828762948898160788),(1727,990912328102305951),(1730,1414164371814653978),(1733,1603350194001715241),(1736,986394983572717723),(1738,1062978719843958959),(1739,138554573144173),(1741,104465887043750),(1742,136904298897589),(1743,1468225710895726663),(1746,27985420395),(1747,208923317321853),(1749,8117553791814291906722),(1750,8389599339),(1752,824258248886730900),(1757,1058450378587398298),(1758,1603350193397997645),(1759,140203504550046),(1766,71334925378498971968291012),(1771,1144037463138140328),(1780,15704498285),(1781,122608030015637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f432b82b311f5 0x15e0de808500ae 0x21644a893b1111 0x6f6167860b00d5) (w 0x7c02bc0571101 0x2162e7808483af 0x37a40eb80470bea 0x15e02b89650cc6)) (q (w 0x2164b280850cc5 0x37a20ebc0b50581 0x2144b286630bea 0x4c44f34085803e) (w 0x75a167c49b1652 0x75e3888b250b5a 0x20c43f2830f0561 0xa1c13e82890ff2))) (q (q (w 0x4ac3f242b19152 0xac645482b10512 0x275a2cfc5d10109 0x56435082cf0bf6) (w 0x199c49184cb099a 0x167c6f488870562 0x1c444c38965044a 0xac6042801f00ae)) (q (w 0x75a051cd4f0145 0x1cea0ebc55f0b9a 0x1c4411281d7059e 0x178c15841d787c6) (w 0xe0a158c9650cc6 0x198c33284cd03ae 0x22244c3892312ca 0x7c15889651532)))) (q (q (q (w 0x3ac206854683af 0xbc41d780370707 0xcec4f082170246 0x1f9c187812b0a7e) (w 0x9f414488031066 0x2a640eb8277050e 0x259432f82490572 0x324a091c0850562)) (q (w 0x2ae441582af17ce 0x9f400f8249138a 0x18343f241d7897a 0xc44108832f0256) (w 0x1fe433281d7075e 0x75e13b82870512 0x8464b282b11b4d 0x4cc342855910ed))) (q (q (w 0x1a8449182cf0e76 0x1b9c5f3803b16ce 0x1a1c35b82530d4a 0x1c44112866307c6) (w 0x25942ea86650a2e 0x4ce00f8873130e 0x21ea157cbc71b7d 0x75c10886050266)) (q (w 0x21415889650246 0x48e30682ae810b 0x21602b808510f9 0x307a099c20b18c1) (w 0x198c3888225059e 0x25a0ebc9650cca 0x3e46308d85094a 0x116c02f873b0176))))) (q (q (q (q (w 0x19943318711044a 0x1b54263896518b2 0x1b1c35b86e70076 0x20439e86870d4a) (w 0x198c1f18711044a 0x95c4b2866501b2 0x198c6f485ab130e 0x4a202fc22512ca)) (q (w 0x1cec02f80591766 0x199406c866307c6 0x261c112825712ca 0x1adc040868680b3) (w 0x2594332866307c6 0x2465d3809080bf 0x222c29780ed096a 0x2cc24d80ef0176))) (q (q (w 0x1b1c4368443097a 0xa2443e40978d0e 0x116c01e805f00d2 0x364491805700b2) (w 0x89412b89650cca 0x22401b4059930e 0x20b42a28ab880bf 0x1a614387f904fa)) (q (w 0x163c01b80190425 0x34a419780a3024a 0x17dc6f440a3843a 0x1a8206cc9650cc6) (w 0x82e266812983ae 0x1620c9c0130325 0x13344f6421182ae 0x2d437286a10daa)))) (q (q (q (w 0x153c39d835d1652 0x22840ac81510732 0x20142d0859510b6 0x8940c9888b0422) (w 0x15c38889651306 0x4a407740b580b2 0x8941448bc113f6 0x77c33283e3130e)) (q (w 0x4a602c89650cc6 0x77c33283e30415 0x82e02c89650cc6 0x1f4410580130fbd) (w 0x2d40f880570252 0x7c205ac52f130e 0x82c0774129930e 0x14bc4c3825308b6))) (q (q (w 0xf8c2b7873b03be 0x1644b286650cc6 0x28c3fc41f1844a 0x28e12482771572) (w 0x4a4051851703e1 0x259432f82b90cca 0x21f405a80d9130e 0x3ec2f240a380ae)) (q (w 0x29dc02080bb007e 0x15c38882490572 0xf8c0ef86870d8e 0x1644b286630cca) (w 0x1b5401c8096807f 0xdcc0a889ff0136 0x20d414c81a902fa 0x15bc10e873b007e)))))) (q (q (q (q (q (w 0x1a943738157100a 0x125c0c98bab14da 0x8943f48ad3112e 0x77c2de814b0e22) (w 0x19941f184bd00b2 0x15c32f80a30cc6 0x250c54f403f92ca 0x54436a87a70176)) (q (w 0x3bc36386e713ee 0xa244fd86870d4a 0x77c3888987044a 0x198c33283e300b2) (w 0xe43ee809792ca 0x52c14c81a902fa 0x4c24b821d00b2 0x26c2d5803f174a))) (q (q (w 0x16f433284bd1bd2 0x259402b80a30cc6 0xf404b401388b2 0x1adc373873b0076) (w 0x145c34386a50ade 0x11640098ab904a6 0x77c3888987044a 0xfc33283e300b2)) (q (w 0x198c6f485ab092e 0x2d9c04b401392ca 0xe64c387db0512 0xe426886830fc1) (w 0x37a42d580130ae6 0x19943318059129a 0x125c01f89650146 0x2d9c4ff80968027)))) (q (q (q (w 0x261c3ef82890073 0x197c33280a708b2 0xfc009820b12ca 0x2f0401c40138146) (w 0x22bc3f3820b0512 0x261c4b282250026 0x4ca009c7b900ae 0x10405d802b01f2)) (q (w 0x1c4411289ff0daa 0x1a9437386870d8e 0x198c0ef866507c6 0x2ea015c05912ca) (w 0x4c415e82c105f6 0x1cec105802b0002 0x89434386c70ade 0xf8c02c81df0e22))) (q (q (w 0x64b286630cca 0x874034853f10e9 0x4a415f87f905e6 0x426b80d30a2e) (w 0x2594112866502fe 0x60098711130e 0x9dc09582f305bd 0x34c28b8897057e)) (q (w 0x92415c80cd09ae 0x1c444c3865f044a 0x116c598403980ae 0x15bc14782530e76) (w 0x261c11282f702ae 0x1a1c38586b70126 0x77c00980010072 0x2594331866507c6))))) (q (q (q (q (w 0xac39d403b80b2 0x1a84112856f03ae 0x19941f1805903be 0x318409889650cc6) (w 0x259433280390076 0x400980590e22 0x4e04288810003 0x11d2015c1f30419)) (q (w 0x37a4555403986ce 0xf611a8c748077 0x1c40c7816109e9 0x1061a7818e807f) (w 0xfa02bc3f31931 0x17a42c7403f8082 0x180c300820280b3 0x4944ef854680d3))) (q (q (w 0xebc2c78601006e 0x29fa042c43b0c06 0x1364575409789e2 0x218425f88748137) (w 0x1dc23e81d88147 0x2ee1fd81e6816b 0x1fe2066cde91511 0x4ac2bf40d3809e)) (q (w 0x3be0b189b881b3 0x347c32080710071 0x3ce5e380f28073 0x2aa069c4a901a5) (w 0x347c15380f304b6 0x261444040ab8256 0x12242a4850701a6 0x3ce48d84350256)))) (q (q (q (w 0x3e63e3803b1095 0x256c07c896b1171 0x12f41fb83e903c2 0xdac23a84790c7a) (w 0xe412f82e71236 0xa9c241807105aa 0x1ea207cc82901a6 0xb9c053864b14d2)) (q (w 0x3cc0698ad501f2 0x2ce403f816a814f 0x1fe443f8bb70892 0x2d3c35688c30d76) (w 0x3f43d887650f52 0x1e9c4a186fd05fa 0x12da07cc8750c96 0x251415f85070166))) (q (q (w 0x12f456d822b05ee 0x3ee32587a90e22 0x199407c822b1095 0xb541e380fb10c2) (w 0x192c3d489651236 0xb54332884a81f3 0x25942c2887e81f7 0x3e465b864b0f52)) (q (w 0x13c049888105ce 0x29c079882901a6 0x3cc171832081e7 0x19942da40a7814e) (w 0x3ea079c9650e76 0x1ea44b280f30456 0x78425e84430c92 0x18f412f82d507d2))))))) (q (q (q (q (q (q (w 0xdac23a847913be 0x120c01c82e71236 0x21ca01cc071054e 0x21fc43080f397ce) (w 0x192c3d48965003e 0x34c41480a70072 0x18c4045403985ce 0x9b2053c92718b6)) (q (w 0x2a045c2710116 0x15e2005c8d107d2 0x312443785b501ca 0x17e424081aa81a7) (w 0x3965fa82b3043a 0x78a07cc7bd0cc9 0x59c36040fb83b6 0x36ec05e802881fb))) (q (q (w 0x2f60628b95078e 0x71a094c9ff1169 0x45406282d3028e 0x113c46e80330276) (w 0x74c05e86c08267 0x237422781150226 0xc1c5ca40bd8266 0x31446e80bd1676)) (q (w 0x113c48380fc817b 0x364429a40bd817a 0x4563a9866a81fb 0x62020c6410081) (w 0x56a099c1651a22 0x4ee01a86430282 0x506211868f1409 0x2c7a0a3c06d08e5)))) (q (q (q (w 0xf6c66d4107820e 0x8fc045414b80da 0x56e23e898a8117 0x5020b0c1390115) (w 0x1be405441638b82 0x9fc47341678942 0x2fe05f88dc82d7 0xf4a0bfc5bf06dd)) (q (w 0x11c050818f861e 0x183402381bc8327 0x11f415986568357 0x20c1a58132837b) (w 0x20c1a581648267 0x56c5af899e82cb 0x32520adc297023a 0x18142d441c78a0e))) (q (q (w 0x74e49589890902 0x10cc59e81d50c45 0x1439041d58b4a 0x2e6c1048346800b) (w 0x22520ebc87f10f6 0xa1c1df41d9981a 0x77e14c853c83b7 0x1f3c3b2853710e9)) (q (w 0x4f6189813c83c7 0x22520f3c0bd154d 0x12f42c241f18b9e 0x1dc227852a8407) (w 0x83606f810a8417 0x314a108c6e31185 0xef41ef409d813a 0x125c3a88851083e))))) (q (q (q (q (w 0x1004154866d15aa 0x182109c33110f6 0x7d4109848b05c2 0x1ccc62d89770316) (w 0x357433880cf05e6 0x1e4c3e4840114ae 0x173c01682a91b4a 0x19b44b888790aa2)) (q (w 0x18643d838d10ee 0x576154815d1861 0x1efc5dd88bf0cc1 0x29343b488e91212) (w 0x6fc227815d1026 0x25c43fc8061107e 0x19b456a850710f2 0x21ec1c688770b9e))) (q (q (w 0x181c30480e080c3 0x3862b089a1079a 0x21dc1c681e710f5 0x141c0df844f01c2) (w 0xb2070c66d15aa 0x21ec495815d92de 0x141c43b8025071a 0x9641f866d15aa)) (q (w 0x35720f3cc21107d 0x1f240f381e50266 0x9441f88130002 0xbdc4d8413381c2) (w 0x8d46298829097a 0x21ec2e781331a3e 0x942b086430be6 0x19b456a8507089e)))) (q (q (q (w 0x272012c0e1107e 0x244441440e1837e 0x16ec02481c90f8a 0x12f44cc860703c2) (w 0x190c15481bf107e 0xf1c1ff85610822 0x38468f88811236 0x141c64a8ad50cbe)) (q (w 0x15ec53b882881c3 0x12dc0198abd0166 0x1edc38780e112d2 0xb9448d8663078e) (w 0x20fc44082a90b9e 0x141c64a8ad5037e 0x20c24940e190f6 0x197c04e81e71aba))) (q (q (w 0x204c00087c907fe 0x2b540df883f01c2 0x62838c951102 0x20fc000811d02b9) (w 0x325456a83ff037e 0x325444080250a0e 0x2c4403040018a0e 0x33c455a40258002)) (q (w 0x7fc1698d9105ae 0x172c0a180250322 0xa741818779047a 0x7c440844f0a0e) (w 0x155c65e8b96804b 0x21e4283887702e2 0x944148001089e 0x1fe400f802d107e)))))) (q (q (q (q (q (w 0x12f4255845c804b 0x362c47487bf0b0a 0x20fc012892f160e 0x21e428387f9005a) (w 0x7c22788130002 0x944b7817a804b 0x38c43b40258002 0x197c2e485fb12de)) (q (w 0x2b545d7883f0002 0x20e01288130a0e 0x20c1ef8499138d 0x443c8de90aa2) (w 0x2ebc41f822510e6 0x204c283802515aa 0x21d41828850804b 0x443c887b0b82))) (q (q (w 0x7c4c4848110e6 0x40304083804a 0x20e041888100c3 0x21dc2e48713163d) (w 0x20c48c8b110ff2 0x443c80250552 0x22042838cc6804b 0x19b42c38ad48107)) (q (w 0x204a041c0250106 0x291c3db81271402 0x7c2a8802506ae 0x20fc000887910f6) (w 0x20c0308881175e 0xfe448d409d8a0e 0x350434583510832 0x1e142d783b5013a)))) (q (q (q (w 0x15443de87bf0e8e 0xd5c27f8861148e 0x17ac0308881003e 0x21ec2e080250cbe) (w 0x9600088790106 0x186018831b00f1 0xf4a041c1390321 0x325204ec30f008e)) (q (w 0x9a04ec09d0356 0x1e4c4c8879b075a 0x115451340278eea 0x2ecc2bc40e18a9e) (w 0x1bec47781ac81c7 0x2db43b884430862 0x22741118157149a 0x20bc3ff889f102e))) (q (q (w 0x4cc19281068267 0x195c13b898916b2 0x121c05a86530b46 0x100a083c0a117ee) (w 0x127424c83bb0e52 0x2eec0ca85150d12 0x1b2433b89911802 0x1da44a189211212)) (q (w 0x16fc083880b149a 0x298c439838b1102 0x9dc4c48b590266 0x11c32985a30cae) (w 0x2845fb8487016a 0x194c2d187f8820f 0x2062083c107090e 0x41c40088310836))))) (q (q (q (q (w 0x26245ac81331102 0x194c2d1865704ee 0x2fdc24380b5008e 0x88c52d41078142) (w 0x20cc40d8b1f02e2 0x4cc08388a71006 0x195c13b898916b2 0x121c05a86530b46)) (q (w 0x1fc2083c0a117ee 0xbdc282880b14ca 0x41c16d883f030e 0x2844c48b590266) (w 0x11c5fb80b51102 0x195c13b86530b46 0x121c49880b5890e 0x6d4469410790fe))) (q (q (w 0x16c411883bb076e 0x4ce48486950b5e 0x1a0433b85151185 0x330a09cc2330576) (w 0x57606788c30a2a 0x57446c84c90349 0x6d409c86950e86 0xeec1db81b70372)) (q (w 0x4e62d785b10772 0x1da411980630265 0x19fc2128a8f1412 0x4ce222881916ba) (w 0x253c40085bf151d 0x111443d8133044a 0x30443980a116b2 0x4cc032833282bb)))) (q (q (q (w 0xd7c0ae897114c6 0x21cc22280a116b2 0x1e1409c415d8182 0x215459f86a70f92) (w 0x15440f7844512e2 0x203c42b81ed044a 0x2d64440815d10b2 0x30443984450142)) (q (w 0x8946a84139808e 0x1f4c3f287e705de 0x86405084450272 0x2184060887316b2) (w 0x2cbc5264139907e 0x21e443d87f902ae 0xb9c21f813882bb 0xb6c43f81070273))) (q (q (w 0xca43fa410790fe 0x146428e8cfc834b 0x6b625f89548357 0x172c4bc8417192d) (w 0x21ea0dcc29d069a 0x13520e4c9650412 0x21d444084d1004a 0x9fc0ab847a83c3)) (q (w 0x7be2f9858483db 0x1f620facde90739 0x2e6a0ffc80f00ca 0x167404e42138cbe) (w 0x27614e86551632 0x21d42688691142d 0x21440f0801f10e6 0x123a11fc931091a)))))))) (q (q (q (q (q (q (q (w 0x1164498823f013a 0x2bc4247423f83c2 0x8fc22c829d1262 0x96e4e281e084af) (w 0xecc57e85891a65 0x8fc12b825b0546 0x197c217423f83c2 0x21ec22284d108b2)) (q (w 0x7c43988750bf6 0x123a12bcb4303c2 0x116449589890b2e 0xe843ee425b84ae) (w 0x21d461387bd0e8e 0x95c22c801f10e6 0x7843028de904b6 0x1bec155882884af))) (q (q (w 0x21cc43a8b1b0e9a 0x1f7411f81e1003e 0x285c428425b9026 0x88c34a8b890e86) (w 0x21ec414881315c6 0x21cc222887509a2 0x8fc12b81e1003e 0x2b8c4d5425b84b6)) (q (w 0x187c414881303ae 0x111443a865f04b6 0x8fc0f0801f10e6 0xd64013425b84ae) (w 0x25946598c43045e 0x13441048ae50b9e 0x17d40f04027888a 0x8be16a825a8413)))) (q (q (q (w 0x6066f484450301 0x8240c0822f107d 0x8fc0f0801f10e6 0x6042ce892a8303) (w 0x2b8c013418184b6 0x60443d882910ee 0x7c439823f04ae 0x642013c1e110ea)) (q (w 0xb640858dbb0752 0xa74181826f04da 0x62420980ae8217 0x167421d83cf1746) (w 0x15d42cb8b9a815f 0x197c22c8047015e 0x55c1cd4181804e 0x1bd43ee87f91052))) (q (q (w 0x21cc263887b133a 0x11c5fb88208313 0x624243893083c3 0x122c0c1818103c2) (w 0x116432f81bf015e 0x7820c0c027008e 0x2204245818311f6 0x20fc013865f008e)) (q (w 0x9c22c80af0302 0x250c46587a48303 0x33ec3de87b70dea 0x2c4441f82770be6) (w 0x22043348077037e 0x60422c8027008e 0xd4a079c0f30307 0x1fbc48f815582aa))))) (q (q (q (q (w 0x88c116880f0fa6 0x1db422c86af08a2 0x26b20f0c4450e8e 0x1f4c3f7855502aa) (w 0x1f720aac4c7101e 0x11440d281570736 0x7840aa844508b2 0x1ef43b687470dea)) (q (w 0x604013866901e6 0x422079c18310e6 0x6fc0c441098302 0x220440988fb107e) (w 0x3cc0138459008e 0x5544b88d0e82ab 0x11c440865f01e6 0x3ce0138219004e))) (q (q (w 0x2f9a0aac0270c62 0x3c43a381838f7a 0x2e0c410844500ca 0x197c1cb816510e6) (w 0x9c023888108b2 0x6040aa801901e6 0x59652c82cc81e3 0x131c2228a591035)) (q (w 0x3c40aa818102ca 0x59643984c7088a 0x21640ff85cf06b5 0x6040aa887302ca) (w 0x5940df878e82cb 0x11c440845901e2 0x164449b40f1804e 0x3c4079845900ee)))) (q (q (q (w 0x30ac0aa810882cb 0x21cc22280f101e6 0x1c6442a40f182ca 0xd7c02d80630fea) (w 0x1184177835906c2 0xd6c3de876d0e8e 0x131c2228459187e 0x20941168bac81e7)) (q (w 0x176402d80630d5e 0x1184177856d06be 0x60422c874708c6 0x16e43984c7088a) (w 0x81c2c28c5b136d 0x131c0188aa7040a 0x47422c807710e6 0x10a031c0f11232))) (q (q (w 0x8d40418927014e 0x2d7c48c811d02b6 0x3cc02d81828087 0x60403182a90086) (w 0x1dc4398b5f1232 0x11640788027023a 0x20a452881a08087 0x11c44087cb1196)) (q (w 0x9c03b897116be 0x11640df883f01e2 0x232c0f48d0280b7 0xf042168dcc80c7) (w 0x1edc4a1806308da 0x16c3b6891b0cc6 0x220432f8de90bd6 0x2d7c0218181008e)))))) (q (q (q (q (q (w 0x1dc4b8892b018e 0x6fc41f80f1004e 0x35fc10f405b88b2 0xf1c0d589690062) (w 0xb8c48d82e506da 0x1dc4b881bf0552 0x3c4013845900b6 0xcac6a040278086)) (q (w 0x30fa02dc7bd0e8e 0x21cc263805b0dde 0x9e0c08043004e 0x10e40c80650fc9) (w 0x149202dcb0700ed 0x1ec43b287a71286 0x20e1118b8080c7 0x752053c3b31389))) (q (q (w 0x31e2d281950776 0xc72078c1af028d 0x14a2079c67b0c02 0x246a084c54f08ce) (w 0x51e095847f012e 0x3c60d7897301e1 0xfc32082e309e9 0x584078415580e2)) (q (w 0x83416940f19ae2 0x44c053415b847a 0x5960c28161839e 0x1a030c10f00c1) (w 0x36ec087818181be 0x60e0408528821f 0x29b454f8b6b12ca 0x9642678b0a8313)))) (q (q (q (w 0x544396802f072a 0x1ea43d7815702b2 0x191c21189c30632 0x2eba017c35f0a9e) (w 0x54434241a187a2 0x129c1b141a58d42 0x13f41ac8aa28357 0x15c44de406f80de)) (q (w 0x14ec37541bf8c6a 0x4d400183d6839f 0x9c430400382f2 0xb6c0bcc87f026b) (w 0x21fc013865c83ab 0x7a657f81d483c3 0x22020ffc23d11c9 0x1efc6d341f583ea))) (q (q (w 0x7d444a807311d2 0x2c440c581af03fe 0xb545fe829d0b96 0x1ce0f4887303aa) (w 0x42c2e441e98426 0x8f413081e912de 0x4b2039c07303aa 0x1cc6804105820a)) (q (w 0x16c4a940738372 0x14042ed826f00f2 0x2941508073047a 0x1874440405b8606) (w 0x21fc00f80251bd2 0x336a052c07300aa 0x28c40a1856b161e 0x2f423580a505e6))))) (q (q (q (q (w 0x8f40ea844f0c86 0x1e202dc05b00e6 0x1612052c23d184a 0xdc5d384bd01ee) (w 0x364405282f3062a 0x2f402d85650ac6 0x113c321801f1102 0x21fc012823d03aa)) (q (w 0x196202ac07300aa 0x15423e808f048a 0x1cc11e844f0c86 0xb5c1f5405583aa) (w 0x1cc0ea80550902 0x7540398327053a 0x1c5c4838b0880ab 0x21d202dc44f0d96))) (q (q (w 0xc8c32b847d029a 0x2b7c184887f1102 0x16e02d887305e6 0x2e0e689df0015) (w 0x16a039c39d15f1 0x39c62f405b858a 0x24e2052c46f090a 0x103c5d38dab05a2)) (q (w 0x2f41808cf1006e 0x2a9207bc1cb038a 0x42e31f88dd0686 0x4b646e85b71341) (w 0x2a9c01b86071735 0x16ea08bc527022e 0x4b43d98567058e 0x3ac23b414d80b6)))) (q (q (q (w 0x16c096814d0686 0x3dc46b40e781ce 0x8dc5838c5e81d7 0x16c09680e70f66) (w 0x4640f1866e81ef 0xe1c3028881022e 0xf146ca80bf082a 0x16c25e84690a06)) (q (w 0x1542b3804d0f66 0x1204075887f0002 0xda40858028809b 0x11f4242804c817f) (w 0x2fc23a847709d6 0x1ecc36580e701ee 0x11da026c05b025a 0x1344ef89a3014a))) (q (q (w 0x16c09687b3046e 0x13416487b2809b 0x2fe358866e814b 0x15845538adf1735) (w 0x1344d0800d00a2 0x33d2006c6cb014a 0x1c081800b021e 0x6bc6dd844f01be)) (q (w 0x128a003c05b001a 0x220400083b5017e 0x16f4543866e8017 0x13400588d0809b) (w 0x21fc0008c951102 0x2cc08788730886 0x340d78dbb089e 0x218456f800700b6))))))) (q (q (q (q (q (q (w 0x616d887f004e 0x1912003c135020d 0x14642b1834100ba 0x24bc25580fd0bd6) (w 0x422784df011e 0x7542a0843f008e 0x200419e84788017 0x12f44568da506a2)) (q (w 0x1db437a89650cc2 0x3611187cb0f92 0x21e43fc877f10f5 0x88c006866f169a) (w 0xadc006c81310e6 0x14658381d4809b 0x25c402a8829009a 0x2204083847d05aa))) (q (q (w 0x40ea8541008e 0xb0c006404d8016 0x11f4414804d0fde 0x15040238881020e) (w 0xb54028800b0002 0x2e02a81d512e2 0x3643d830510e9 0x113c24289f908ad)) (q (w 0x158c09d849e809b 0x14607e8a1900ba 0x11dc22e86b50121 0x2f4497804d00a2) (w 0x7540008055089e 0x21d2026c2d512e2 0x12f4026887303ea 0x42f588810382)))) (q (q (q (w 0x136005887f004a 0x7c439800d10a1 0x2c1443f800b009a 0x54a006c2db03aa) (w 0x125c005800d0142 0x2841ce887e809b 0x362c3fe4051801a 0x28443f8893102a)) (q (w 0x2204005897100a2 0x19843de876d0bf6 0x34050887f009a 0x243a005c00105aa) (w 0x2c43981d5017a 0x37a4680400b801a 0x2202005c0010016 0x21fc6f4800b00e6))) (q (q (w 0x8440dd400d8002 0x14624e88b2809b 0x16e00580010341 0x17602d800b1735) (w 0x36006817b10e5 0x23c443c8b1f0ff1 0x88c0008a630d4e 0x2c67c80551052)) (q (w 0x110c07087f880e7 0x11f402a882900e6 0x2c43b8cf9000e 0x1c0de8860800f) (w 0x32003c107004e 0x416d896f00b6 0xb6c02e400d800e 0x1c43a405b800e))))) (q (q (q (q (w 0x66c54880fa80bb 0x1a4c3828393033a 0x3b43bd877d0e5e 0x22045d783b31582) (w 0x21443ee800f0672 0x6c4583817104f2 0x218443b88790ff2 0x9402d861f00ba)) (q (w 0x3416d887f004e 0x2c67c8223000e 0x602a88290002 0x441f80130d55) (w 0x31240a78b28800f 0x2a7436e8983167e 0x5c4000883f0456 0xe4c39787868017))) (q (q (w 0x1ba4005400d832a 0x402005c6a90d5a 0xbd405b82690e02 0x156115811b00fa) (w 0x2c0db8d4d1439 0x58c6f4800d00aa 0x5243ee827f001e 0x21442ab80071026)) (q (w 0x441f826110f2 0x21cc2608171032e 0x1e0238875003e 0xe7c58382e70585) (w 0x1c43f84ad05e6 0x65c02382610002 0x2e4b281d6800f 0x21d443d8a250ebe)))) (q (q (q (w 0x2b7c42881530bea 0x1e003801f008e 0xbcc1cf400d838e 0x1f7443f827f095a) (w 0x1c0068b07004a 0x11c1308001032e 0x2b403d8266800f 0x2ca459f8b630dfe)) (q (w 0x23dc0bb81750d5a 0xb9c179881304f6 0x1424286887f095a 0x7c439822b004a) (w 0x21d443c8001107e 0xcfc3bd400d808e 0x28d422583bb06aa 0x1ec03e80ad118e))) (q (q (w 0x3e0ba81770aae 0x6d440983fd0d3d 0x244c31282e7076e 0x1e043cb81d71166) (w 0x1bfc3818965130e 0x441f801f10e6 0x21ec2df804710ea 0x1e04203405590f2)) (q (w 0x3c05681950772 0x154133807b00fa 0x8ac47b817702ea 0x441f801f10e6) (w 0x16fc02388750846 0x36006887910f6 0x32007c30510fd 0xb9c179881304f6)))))) (q (q (q (q (q (w 0x1f742df800f095a 0x21e400f8873160e 0x25bc43d804710ea 0x3600388510ff2) (w 0x54c0eb85070841 0x7c43d8adf192a 0x34023887510a2 0x1c00687f901ca)) (q (w 0x360008dd6800f 0x8d43aa814b1845 0x2c3c0f280d0801f 0x16e467882880ab) (w 0x21da02ec5d3159d 0x29346854073800e 0x55c3ce809510fe 0x1f743fc887702e2))) (q (q (w 0x2c1413b881310f6 0x262432b8829026e 0x441f8931160e 0xb203dc4810362) (w 0x1ec428407d820e 0x9c57388ce80f7 0x284057887f15aa 0x4344408001107e)) (q (w 0x16c41f408f80ee 0x2b5408688810002 0x78405a8ae300ee 0xb202dc829011e) (w 0x20fc5fb897107ca 0x16e03d805b0002 0x290a047c5df0915 0x24614e826f020a)))) (q (q (q (w 0x16740f0865f00f9 0x2d440478001107e 0x1f42a1802c80fb 0x2c640478001107e) (w 0x1fe202dc07b00b6 0x218425e87dd03da 0x1954159842b15f6 0x19b4093813510fe)) (q (w 0x1f74032815c80fb 0xacc03e8861011f 0x21fc050865504ee 0x441f822b026a) (w 0xad4546407d8856 0x28c0f6407d80fa 0x218400f88730fba 0x204c023866d024e))) (q (q (w 0x1f42d180d50ff2 0x5e203ec07b00b6 0x1ec03e809585ce 0x19542cb809c80f7) (w 0x16c03d8829053a 0x12fc3a5405b90a2 0x894571805b10e6 0x21d44098001107e)) (q (w 0x2a5a03dc027020e 0x195c17b827b0566 0x2bfc23e87dd1052 0x11c4408861160e) (w 0x20fc08380130dfe 0x21d4409807b0002 0x21ec2118758808f 0x1304285805b00fb))))) (q (q (q (q (w 0xb204ec04710e6 0x20fc43f809d1856 0x19b4023852f0002 0x21ec0618878813b) (w 0x142c33787cd0f2e 0x11c0508adf10e6 0x27604e80a380b6 0x20a4051847110fd)) (q (w 0x21cc000883f013a 0x1cc414409d808e 0x220402d838b0147 0x30ac20540a5813a) (w 0x2c1c052807d126e 0x9402d809d1102 0x11c43f84c10a5e 0x64c051404790e6))) (q (q (w 0x274440804715be 0x692023c05b0716 0x2dcc30a8b6707fa 0x218203ec983130e) (w 0x2e6a023c07b008e 0x1ee023801f0182 0x16c1c58001048d 0x2760238077089e)) (q (w 0x441f847d0059 0x1dc03d896f003e 0x137c01640a3808e 0x441f80a3013a) (w 0x7c03d807712de 0x1e744094047808e 0x1de000883f10fe 0x21d4409817f10f1)))) (q (q (q (w 0x403b8adf0272 0x1de3fc805b0716 0x24dc258858902c1 0x21cc260875880f7) (w 0x79c0128881003e 0x19fa04ec00110fe 0xa1435e40a396fa 0x1d8c3cb8a050cfe)) (q (w 0x2dec19740a580b6 0x1e5c0518a04815b 0x2b7c44086750f9a 0x9ca051c05b160e) (w 0xc40c68c250482 0x46405182f3015a 0x1ec56a80a50a72 0x2c1c32b87f90586))) (q (q (w 0x108c04e80c115be 0x1dc13b805b008e 0x20542f087fc813b 0x9dc5f78077013a) (w 0x248a03bc87b00ee 0x198c3de86f51696 0x2c4413b8001107e 0x21fc02385f31bd2)) (q (w 0x25c440980770142 0x34c4344077808e 0x8ec37b88e90be6 0x441f838b063e) (w 0x15d402d85991022 0x21fc01380470b22 0x2492013c0770142 0x16c1c58b1115ea))))))))) (q (q (q (q (q (q (q (q (w 0x9e013804700ee 0x1ee023829d00f5 0x27605681210765 0x20443fb8b6d10d1) (w 0x123c695809c8147 0x1dc02d838b0cae 0x12c401389710c22 0x1814023409d808e)) (q (w 0x23c09987d2814b 0xad443d80a50146 0x20fc086809d04ee 0x9c03b805b0716) (w 0x11c4b8801f10e6 0x9e000807b030e 0x11c01389710019 0x41c03b8134801b))) (q (q (w 0x1d94291400d801a 0x236433988c30f9e 0x441f8a6d0386 0x19cc0548b16804f) (w 0x1edc3e089430eca 0xd7405c816f004e 0x1c6c07c876d143e 0x11e04a800c804f)) (q (w 0x102c414811d00e5 0x16cc6ce892b1232 0x11c02d838b001a 0x19f41bb858280e7) (w 0x8cc045869d02d2 0x3c05c835d0462 0x20a43b68a1f0d5e 0x2b8c46780f902ce)))) (q (q (q (w 0x21d40a986bd0ff2 0x16cc48c8001107e 0x21fc012805b0716 0x21cc4c48d9d0142) (w 0xaa408e80731102 0x47443b8047001a 0x9c3fc400f801a 0x21dc43a81530d7a)) (q (w 0x1cc440800f0c6a 0x16c000883f10e6 0x21fc012811d1232 0x26240238d9d0142) (w 0x82c2e4400f801a 0x47448c80471052 0x3c050887f001a 0x9421e816a804f))) (q (q (w 0x346ce80a110fe 0x441f802705ee 0x3c00f80471102 0x342d987dd0c72) (w 0x1fe4023805b0716 0x21da039c00d1232 0x99203bc00d023a 0xbdc08e827f15c6)) (q (w 0x340008881107e 0x5c4039800f003e 0x1f72007c02700ee 0x16c1c5800d0b66) (w 0x3c3fc4027808e 0x3e0068919004e 0x21fa013c2e70019 0x340238d9d004a))))) (q (q (q (q (w 0x940608ad4804b 0x9600680471b3a 0x15f4013800f1735 0x68c172809080e7) (w 0x1fe401e8235061e 0x1cc49580071052 0x11c6ce805b0716 0x1e049857d001a)) (q (w 0x11c00386bd1311 0x24ac0064007801a 0x15f400381970b52 0x1e007805b0716) (w 0x1c43b84b10049 0x1c43b40258a0e 0x173c1e4805a800f 0x3c43d80c110fe))) (q (q (w 0x340238d9d10ea 0x11c6ce887480e7 0x50443d4077801a 0x9c43f8d970982) (w 0x3c0398873004a 0x130a013c05b00ee 0x3402a82350222 0x11c01380070ac2)) (q (w 0x21d416e887a80ab 0x21fc039887300b6 0xbdc33987cf0eca 0x36740128001107e) (w 0x11c0138adf001a 0x602a8829001e 0x4440897103a5 0x11c0078007004e)))) (q (q (q (w 0x6041694001801a 0x36000887c800f 0x37c00480610699 0x7c508807900a6) (w 0x2242004c23d062e 0x23c42c088a3019a 0x19243d487af12ca 0x1ddc094400f94c6)) (q (w 0x1a400788a91142 0x298c09f80070d86 0x7c43980090322 0x9bc13b827502d2) (w 0x1e000823d062e 0x190c0a1858b0321 0x8f418b8275000e 0xebc1d940078756))) (q (q (w 0x1e003834d0226 0x7c674820102b5 0xc401a8317047a 0x259449d4007800e) (w 0x3e32380098f52 0x21b200fc0010b4d 0x424a40258002 0xc600088b4804f)) (q (w 0x1e6201ac0010921 0x410740478002 0x6000834880a7 0x21ca02ac4bb10e5) (w 0x664006405b8966 0x1a6148857a80c3 0x3322039c59b03bd 0x191c01840778616)))))) (q (q (q (q (q (w 0x1e61fd852c8063 0xdf2012c0c90049 0xa6c043407b96b6 0x23e11a80aa810f) (w 0x21ca048c23503f5 0x238c4394095889e 0x2861e38872813b 0x21ca051c3cd10e5)) (q (w 0x137c43940a58796 0x2ae27088728153 0x21ca056c4e310e5 0x146443940af89ca) (w 0x2d628e88728167 0x21ca05bc4ed10e5 0x13a443940b98786 0x2fe0628872817b))) (q (q (w 0x21ca060c4e710e5 0x18dc22f40c38972 0x2461488090818b 0x27d2064c0a900b5) (w 0x1a22066c647098e 0x1c8c394868102e6 0x37ac06140d186f6 0x2dc4ae40d380b6)) (q (w 0xed402d40b78cd6 0x1360fb804c81ab 0x37e1d884151859 0xa605580af0051) (w 0x2be00682890fb9 0x31a070c4f90a95 0x1c743c0879700ea 0x1ea43d7815102b2)))) (q (q (q (w 0x1d63238c4f0632 0x101428888f101a1 0x28b43d784470892 0x31e3238941178a) (w 0x2dac54f82f91491 0x7cc53d802a81a3 0x1444287862903ba 0x294059805a8057)) (q (w 0x191c49e8a0481cb 0x3ae0508d0681cf 0x284061893f00b5 0x131c19640f78c0e) (w 0x6a42d0801881f7 0x2ac48d40fd834e 0x16e052805a8157 0x4ac07083f10cd5))) (q (q (w 0x224a070c4fb08fe 0x894494410183b2 0x41628589848207 0x25a083c18b0115) (w 0x22a04bc12b08fe 0x6bc020808b82fa 0x13602689128083 0x30c05fc0bf154d)) (q (w 0x2864069410b8142 0x21e45bc8074821b 0x11340a88004821f 0x1cec6278b250356) (w 0x260c5a688791ab2 0x1d442a400590f6 0x100407f804c80eb 0x1312026c66f0ce2))))) (q (q (q (q (w 0x18540264111888a 0x1e0439e87971286 0x1ea43d787a71306 0x4665bc887a822f) (w 0x21a208dc5610ad1 0x132453e411d8aa2 0x185434e4121888a 0x44609081110253)) (q (w 0x27743708b8d1209 0x48408882291582 0x1cec28d88f10c2a 0x1ebc4c1894d0f02) (w 0x4b6222864d0f52 0x18542bc81211759 0x89c1148983129a 0x15443268bcd0f52))) (q (q (w 0x15e2099c157088a 0x4d61148bad05fe 0x2eea09bc3e11029 0x1e044c189fd07aa) (w 0x7e411287148273 0x143c33880c704c6 0x1e9c4a1854f0a22 0x191c3d788f1131e)) (q (w 0x171c094413b805e 0x1a740b68b2c8253 0x357a09fc7af11e2 0x8a45d68465049a) (w 0x154428d8b2d0e76 0x260c0948615129a 0x146c5ec8bc48253 0x1e9c4a187a916d6)))) (q (q (q (w 0x20ba0a0c54f0c96 0x88c1148505003a 0x95200ec1210e76 0x4a20a1c8d5037e) (w 0x20a0a4c94d0242 0x1fe35c88c300fe 0x8e28680230a6d 0x273c4ae80d306f1)) (q (w 0x2d6404a80b703d6 0x3572041c4f305b6 0x220432787a71286 0xb6c1738061107e) (w 0x2bcc6578c4e8297 0x2d6c697414d91f6 0x6bc23b89a718be 0x1ea46ad83510116))) (q (q (w 0xba417580e10532 0x2d64409814d12ba 0xb9c0a584f305b6 0x386440864710f6) (w 0x250c337805110f1 0x1ea43d38bc50f02 0x204c41f8647044a 0xb9c070888114c6)) (q (w 0x1460418b5905b6 0x88c041cb4d1789 0x21820a5c44501c3 0x15cc128414d888a) (w 0x45e2df8116829f 0x89408b82db1089 0x141c06a40838106 0x35643c866f1776))))))) (q (q (q (q (q (q (w 0x20c32341178886 0x250c40981170107 0x191c3d487a70f02 0x2d6405682e710f6) (w 0x5340418812815b 0x144173887b015a 0x1fe2028c88116b2 0x4342394083987a)) (q (w 0x2b605e809508de 0x1600282231051 0x45e41488cb107d 0x205447c82591761) (w 0x25344c187e110a6 0x1520a9c6470f52 0x4ec42140558146 0x21d209dc847101a))) (q (q (w 0x4c4026415980a2 0x205430a8913141a 0x20c2026c89308a6 0x250c08b41318292) (w 0x1840a4c6490f4e 0x2d04094415b85b6 0x56e173815a82bb 0x46c01381050159)) (q (w 0xff402e40ad8532 0x2614409802b10ee 0x260c4c387af0f2e 0x250c17c8a9f0f52) (w 0x20fc3ee86490f4e 0xb6c0ad80ad032e 0x1446eb815900a2 0x2bc409405d85b6)))) (q (q (q (w 0x1f202ec05d015b 0xe243d4833707b2 0x1bc414486490202 0x1f842298841102a) (w 0x2f406a407d9126 0x250c33783e10eba 0x19243d487a70f02 0x14416d805d00fa)) (q (w 0x3fc36d405d815a 0x24cc516846703f2 0x46c448854f1292 0x2194144851b02a6) (w 0x1ea413087e1102a 0x1e9c4a187af11e2 0x40a03ec1970c8e 0x1f74056c0650512))) (q (q (w 0x2ff4409883f10c2 0xbe41448140817b 0x21dc43087dd0e7e 0x28b4288883f1026) (w 0x191c3d38943017a 0x20f203ec29900fa 0xb6c03e40bd8276 0x1f6028815b00ba)) (q (w 0x3563ed82891021 0x1f5c40684f71451 0x20c42f8c150fe6 0x1f407fc02d05b6) (w 0x17432387a9130e 0xa240ae407d80a2 0x1f8440a8865009a 0x1e044c389831126))))) (q (q (q (q (w 0x250c3d787970f52 0x4e2026c6470f4e 0x4e2080c869020a 0x1f92081c819026e) (w 0x4045a080ad0252 0x230c39987a9130e 0x250c54f8b6b05f2 0x4e2056c6470f4e)) (q (w 0x35414487e50222 0x1aa43998103015a 0x20fc17c8a9f1186 0x25344c18bfd16d6) (w 0x191c3d389430f52 0x2b4399810281ab 0x2dac3d480bd019e 0x35416d866f0ce2))) (q (q (w 0x250c03e815b009a 0x14402e86470f4e 0x4e414487e4815b 0x20fc06787330206) (w 0xb6c5b58671015a 0x1e9c4a187a907c2 0x17403e804d0c8e 0x1ea44c380ff00a2)) (q (w 0x136028805d0c8e 0x214202ec2db107d 0x1a5c00888610dbe 0xbe454f8b6b0d52) (w 0x1ebc3d3872d1286 0xa6c049811b0c8e 0x367c5804011832e 0x2b9c33789910d46)))) (q (q (q (w 0x23c43cb87a910ce 0x1c9435486e90f5e 0x2dac17c8a9f0d5a 0x1f640887a71286) (w 0x204c112802f018d 0x191c03e887715c6 0x1740168011032e 0x56c028815915be)) (q (w 0x35c0684011809a 0x108c01583ef1456 0xbcc62a80cb10a2 0x250c3d78797032e) (w 0x250c33886470f4e 0xae04986470f4e 0x1ce443c8003131d 0x1ab434488770db2))) (q (q (w 0x250c17c8a9f16d6 0x1ebc3d3878111e2 0x298c3238a830f52 0x17401681970056) (w 0x1340ad826100a2 0xe17381590022 0x21ea008cd290485 0x2142001c8810006)) (q (w 0x21d408a85bd01ce 0x12015c0030a62 0x141c22c802b0716 0x1ec43b287a90962) (w 0xd1c56f88750c96 0x18400188130a62 0x116403a8b12800b 0x4542de881301ce)))))) (q (q (q (q (q (w 0x21da015c003068e 0x21d4015838b021e 0x1422c8813068e 0x2652015c00315be) (w 0x261c39d82530886 0x13cc4ae83f512be 0x298c0c3802b005b 0x45456f800505b6)) (q (w 0x209a002c0611026 0x192c3d480e10262 0xd1c33681270c0a 0x1403080031026) (w 0x22442a7809e8057 0x204c1a3882d10ca 0x2abc03f402f8006 0x2d4c58d802310ee))) (q (q (w 0x260c41484bf083a 0xb6c0c38ae9129a 0x204c1a3866d024e 0x1bf43d8876500c2) (w 0x18432487a90f4e 0x2182011c003005e 0x260c4a68127003a 0xd1c336864d0f52)) (q (w 0x48c53180611026 0x1401580030046 0x49c45e400590f6 0x8e0168114803b) (w 0xae14c81651389 0x5142dd83e912b9 0x1ac4ef826f188a 0x271420b860d15f6)))) (q (q (q (w 0xac1e88299061e 0x14fc120402b938a 0x7f45e38409066a 0x14187802b07ce) (w 0x260c0d9402b8006 0x1bcc326887b0f52 0xc409802b0c0a 0x1f8c25f8a1a805b)) (q (w 0xd12017c89110ce 0x7c4c883750472 0x23c40178035002e 0x49c043864d0f5e) (w 0x19b40468adf0c1a 0x105c40986f3068e 0xb40018005138a 0x63c002401f8056))) (q (q (w 0xbe00f8003005a 0xac53186f30045 0x12c017883f044a 0x204c00f802d000a) (w 0x20fc112801d0006 0xb400f8a630096 0x19b401586f3000a 0xb9c001c0031026)) (q (w 0x762f480b6800b 0x7e092830d065d 0x280409682db1085 0x8e32687a7088a) (w 0x305c353824f0edd 0x1bc4420854f07da 0x111440a889110a6 0x11140d6402b9506))))) (q (q (q (q (w 0xbe002800c805b 0x2a0c43a403592da 0x168454188528097 0x10dc015884e809b) (w 0xd40268c1112ba 0x2d642ee85f305ce 0x2192026c00d005e 0x1341c58a830056)) (q (w 0x2d642f982e7006a 0x177405b800d005e 0x19aa015c02f05b6 0x1364ae85e7074e) (w 0xbc00e804b0019 0x8742ca804c8097 0xfb43b48b46809b 0x21441b88a010046))) (q (q (w 0x298c16d8879107e 0x16400e8861029a 0xac017804d0096 0x13443b8035001a) (w 0x740174023805e 0xc3c54a80a68057 0x87414c888101e6 0x218201ac023005e)) (q (w 0xd1c4b685f50296 0x3444088291026 0x8c017803505ce 0x8c1fd8880806b) (w 0x3422025c02f006a 0x25b42988223024e 0x220441488130ba2 0x12c1768061001a)))) (q (q (q (w 0x8e0178023006a 0x17d416d80359bae 0x1cfc39d404b805e 0x1bcc531864d0f52) (w 0x25b440985fb029a 0x340178023006a 0xb9c16d802b0096 0xd62ae8bac8057)) (q (w 0x15dc41e8225029d 0x204c0ab81330af2 0x193c3d48983130e 0x12e0118ae10aa2) (w 0x1bcc1128b4d182d 0x12c4348819108a 0x1fe40158c190046 0x2d64006801d0046))) (q (q (w 0xa00ec02f0056 0xe006801d12da 0xc01582ed0009 0x7c4874003801a) (w 0x2002c21d0532 0x4cc05a81250052 0x18cc40380370436 0x16f46f485fd0bfe)) (q (w 0x6001843b0b26 0x136c11382291759 0x2ed43fc401d917a 0x600280010aa2) (w 0x37a45da863703b5 0x445588010086 0x600180050106 0x47443785c51769)))))))) (q (q (q (q (q (w 0x204c00087f710d2 0x600180050106 0x8e10e859513a9 0x21fc6f480831555) (w 0xc00080190046 0x21fa000c00d0be6 0x31400e40298006 0x1945fd8b2d08ca)) (q (w 0x192c3d48987129a 0x37a40308aaa803b 0x3400085f30052 0x37a45ae89f08003) (w 0x1a72015c003103e 0x12f406c401d803a 0x25940158585101e 0xc40f87a91306))) (q (q (w 0x1bca000c0010c8e 0xa2002c061000a 0x4002802b8076 0x2eb407140018be6) (w 0x31645eb851f0d3a 0x25944c3851b0102 0x55c58a87a91306 0x60008860800b)) (q (w 0x32017ca011481 0x1e2462540018002 0x2cb45e28229175a 0x260c2a68dbd0d3a) (w 0x191c3d489650102 0x2edc00e87e28087 0x18d431b854f0136 0x25342a6851b0086)))) (q (q (q (w 0x191c3d489650102 0x204c0008029015e 0x3644ef858e803b 0x5406f404b8de6) (w 0x122421d87ff0b42 0x542a78042802b 0x19243d4851b000a 0x1ea428d8042800b)) (q (w 0x1401440158c9e 0x204c00e804b0002 0x1cf41ee8850800b 0x260c4a6872d0086) (w 0x191c2a687a90f5e 0x7601488770a9e 0x60008813000a 0x2182002c02f0fad))) (q (q (w 0xddc1c740018002 0x1d0433e842906aa 0x4d2010c0210d3a 0x146c39d808118b2) (w 0xbe4c1894d12ca 0x21fa000c0010019 0x1ea431c8637005e 0x50a021c0030c96)) (q (w 0x7ba025c5530136 0x1360018965196e 0x12e31a85550095 0x192c3d4804d0051) (w 0x134c34e404d8002 0x3d40318b2d0d7e 0x50439d8cf30a22 0x153c28d8c650086))))) (q (q (q (q (w 0x261c45c88a31132 0x250c3d788f10f52 0x192c3d887650f4e 0x18e401740438006) (w 0xbe32587a90c6e 0x204017804b0029 0x25944c380430097 0x10e32587a9129a)) (q (w 0x1854090803508c1 0x1ea44c1894d0e7a 0x2264455864f097e 0xbc01ac003088a) (w 0x37a407d83470bea 0xd1c2fa8a63006a 0x4409804d0086 0x158c03d402f90c2))) (q (q (w 0x1a44689403580e6 0x14a2021c4d10496 0x23c44a185d916d6 0x1ebc3d380630746) (w 0x21dc323854d0f52 0x9dc01a887509a2 0x440980610de6 0x49c5e2404d805e)) (q (w 0x226c45280430a9e 0x1bcc01a8029009a 0xbc13b80611026 0x36b43f240018002) (w 0x33b443887eb006b 0x42fa830f0bb6 0x1bcc14485a1043a 0xbc03082771026)))) (q (q (q (w 0x12a000c8610006 0x1ea44a6898712ca 0xbe40980290c96 0x614487830d053d) (w 0x1bcc00e80230032 0xbc03080011026 0x2a12000c00d10c2 0x1ea401480131952)) (q (w 0x1843798bfd0c8e 0x664098001005e 0x7600180011736 0x5440940238a62) (w 0x131c51f889f0a9e 0x8c00e8029068e 0xe0c30b40158002 0x278410b83af05e2))) (q (w 0x131c002812b0a7e 0xc3c5318d970052 0x1bcc144808d000e 0x4011801500c2) (w 0x741a384451026 0x2c8610006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16174973108),(1,253),(2,123709286678649),(4,207266331238491),(5,1878139599186608225),(6,120),(7,68727597703259),(8,8523323604744403304601),(9,229256563482677),(12,1040448074235715669),(15,1013411083510481055),(16,446469076681538150126690701300108426969106),(18,1135039061720531028),(19,123159866572952),(20,124),(21,15704465464),(22,3800466178381506486322),(24,25234997372),(26,1053925884078006296),(28,905323592807555193),(29,128651250049080),(30,140200014946470),(31,8301994199407677218969),(32,7859263336088996323497),(34,54500619694764619603040166026785554456),(35,8302034753247082315976),(36,7822369847941442863256),(39,110513066680473),(41,67707963425193848760467637),(42,8670969629222573916250),(43,1148550408949924000),(45,8670969634721139122266),(47,7600932357313037353111),(48,12215287865),(51,299610809352771441897492545570),(52,113261980065942),(54,959373385405841557),(55,69294386878628015919047696437473853499),(59,100617260753065),(60,9408924945719529644184),(64,25502392365),(66,1148550411231764649),(68,873798943896756375),(69,828762948092846232),(70,140203504967863),(71,9408852906267433656473),(72,9408852891973916729521),(74,14295916634),(75,1085491219550281881),(76,1770123569155112988),(78,14161297498),(80,129206375243866),(81,129206240960602),(82,129206509461594),(84,123709890928730),(85,123709890666586),(89,123710025097306),(90,123710024704090),(92,112713566543962),(93,1148541612319899801),(95,1085496715363180634),(96,121510330736730),(97,990907380299677786),(100,8302034749398657351770),(102,563016481123295317),(105,8117513259417108389978),(109,123709555335328),(110,25301958781),(114,8670983145520021233754),(116,27986313341),(117,129206240895066),(119,68727597654101),(120,4462664967283202665859325071917204),(123,8671010167117785440346),(124,28186746972),(126,72844569826326987182211224),(131,1040432681274597528),(132,8458710699116307488826641302667292),(133,72846451592403431766581338),(134,66498668612143802473422938),(139,210019204644991),(140,16108044397),(145,17114685665),(151,15704498297),(158,1148514673345421465),(159,933437922597352137059278856220),(163,1085491219550085273),(164,837769594772856888),(166,14227824723),(170,1013427026294808729),(193,69293758101699968216993410407305822236),(196,8458710705773921901488453419016251),(202,13355929156956256428111),(207,114859537981652103437107245),(228,1878132994398232667),(231,14021110831814080569376),(232,93696437038120666986373161),(235,1711506412973899873),(248,1080987064260730976),(257,208922914562173),(272,8523323604744403304606),(309,6752323574330410852500),(329,132506654793897),(330,123159530414173),(342,1080992561818968120),(357,1080992561818968156),(380,210015244214319),(419,2089050),(430,1603350193397932105),(448,8855256894083771007033),(450,9371765728147974070329),(456,13135613073079688339529),(466,31133234438837317008842807),(473,15034212510),(496,210015244525659),(509,140203907621047),(531,25301082206),(540,132506252353717),(544,3357681261968605069340),(563,14094924830806597451855),(599,7822239208911122407465),(622,1013431976714698911),(631,100066833408057),(649,13909417057456738754619),(656,9408924945719328317593),(660,69293758047160790948467864244087668764),(664,17114652897),(665,520009945263184042463282894520155323465752),(674,1085491218006483097),(685,16913350765),(710,563016479982395465),(732,9371765736944067092537),(737,563016479982157853),(778,195720250826797),(808,128651250049116),(814,9372081028507381694548),(846,213310356422684),(852,213860246470686),(872,3318049),(889,92367097372725),(894,3383607),(904,3416379),(918,3481929),(926,229253677752355),(932,3984960641266122113097),(946,3514721),(960,3416427),(1144,3481959),(1159,16175128734),(1160,100617260621977),(1165,1671349),(1166,195720318345252),(1185,3383679),(1187,25301082174),(1190,3416405),(1193,10403119255),(1199,27918278712),(1201,104465887043734),(1202,3416445),(1214,3449209),(1217,3416421),(1219,3416373),(1227,140200014946454),(1236,25502392433),(1239,3137917),(1244,3407993),(1245,3121273),(1250,17114579127),(1268,1148519072331595936),(1275,206716306628633),(1277,11363446580124630360089),(1303,1603340847884443689),(1310,68727597834332),(1316,2877899259225504448536),(1334,208915598680093),(1348,1711436585126076507),(1359,1720444883153936415),(1363,16175161502),(1365,68727597793336),(1381,819747501359702073),(1396,15385620501941931622450),(1419,38386272807148185243189276),(1439,1878059875398467634),(1461,210015244525647),(1485,139654890127590),(1500,8389599340),(1508,563016481458888789),(1514,229256563843149),(1528,1720444882751307807),(1529,208915598630941),(1535,72846304040963891955007624),(1554,8523251547150365376687),(1578,1040435979809603753),(1580,208915598581789),(1661,25503285373),(1667,1671355),(1682,1040435979809628329),(1684,13825990839),(1741,104465887043750),(1746,27985420395),(1747,208923317321853),(1752,824258248886730900),(1780,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x207c40a8bc91035 0x6443040078006 0x2e00587a8802b 0x1400a88990062) (w 0x2e6a00cc0030002 0x19c0f8401d8006 0x259439e80810cc2 0xd1c22284c71372)) (q (w 0x140038019003a 0x92003c001002a 0x21bc32e83470982 0x1400a800710ca) (w 0x600680030002 0x21e2002c5cf1555 0x1ea46d2887b0be6 0xa2003c6490052))) (q (q (w 0x341a003c007000a 0x27ec2204015812e 0x199a00cc987167e 0x8a43968021099a) (w 0xd744fb80190f5e 0x1e040ca861512ca 0x664c1891d02a2 0x30a010c00710ed)) (q (w 0x2fc2011c0bf01d6 0x119c5ea8529162e 0xbe4b280810a9e 0x1ebc47887a90b86) (w 0xc632487a71286 0x2fcc29480ed154d 0x250c3d788f108ce 0x1ea44b280810f4e)))) (q (q (q (w 0x20fa021c54f0c92 0x2a440980130046 0x19243d48043012a 0x8401580290002) (w 0x8e003801d1102 0x1ea46d281231139 0xae00188a30c92 0x257c4c18a2f0ff1)) (q (w 0x10e2fa8de90056 0x20fc00c80150fb9 0x14bc009887910a2 0x187c015854f068e) (w 0x10c04285f51bd2 0x1c409802912be 0x21ea00ac0230002 0xa400a8019800a))) (q (q (w 0x8e060810a802b 0x29b40848511084d 0x1ebc478801510ea 0x259404087a71286) (w 0x8444086490f52 0x2c32440218052 0x2a246d288928017 0x1ea443f89651bd2)) (q (w 0x841a385f50c92 0x1ea2015c003002a 0x10e1a386490392 0x8402180051129) (w 0x2a002c0150056 0x1400a8899000e 0x341a002c0030056 0x322003c0950046))))) (q (q (q (q (w 0xc425400b812a 0x860018806802b 0x2262011c00310b9 0xc451402b8006) (w 0x12e001886e8087 0x20da026c0030fd5 0xc01240518006 0x166001855a804b)) (q (w 0x32001c00303ad 0x250c1f04005800a 0x1304432405d8f4e 0x29b454f810880c7) (w 0x2fcc017406592ca 0x1c02e887480cf 0x1ea40098647107e 0x1ea401480e90c8e))) (q (q (w 0x204c00088810c8e 0x11fc06d4007801a 0x15140958d290002 0x1f92000c00500c2) (w 0x87400f8da5154e 0xa2402682770de6 0x1bcc00080611372 0x344098007000a)) (q (w 0x271409e83b28003 0xd40264007843a 0x204c14486f3000e 0x400280610bea) (w 0xfec0304007801a 0x60038001000a 0x21ea002c05d1081 0x173c5dc40018002)))) (q (q (q (w 0x60148001000f 0x2a2433084c710c9 0xd61878c548027 0x924000c0010019) (w 0xbe017889a80bb 0x3e2002c0051099 0x74441640618982 0x259404080650ffa)) (q (w 0x1ce5538de880d7 0x7e0008291003e 0x10e405584dd00e5 0x141c02d40758002) (w 0x16e1798d290ce6 0x28401b80b50015 0x39400f891b042a 0x46f480950152))) (q (q (w 0x1945558875003a 0x259404087af11e2 0x1ea401887a71286 0x4fc037400b8c92) (w 0x2f544b280810d3a 0x43d3854f0f52 0x8744308c590ff2 0x21d45558291003e)) (q (w 0x23c43d3894300ca 0x1ea44b280810f5e 0x2c00e80010c92 0x52443b8881107e) (w 0xea005c0291102 0x1512018c00b0bea 0x4152812b00ae 0xc6018802880af)))))) (q (q (q (q (q (w 0x21d43d489650005 0x92037c64900cb 0xc4037402581de 0x1c41358db080df) (w 0xf601e89970002 0xe00189a91129 0xc403781230559 0xfc00d400b8016)) (q (w 0xa9c095808f0162 0x6e000847f00e2 0xa9c187809113d1 0xe92018c0010256) (w 0x20cc42c84c7088a 0xfe44f884710d6 0x1be413822b15d1 0x21d2005c00b0051))) (q (q (w 0x1c63d489651512 0x1428980611129 0x152002c97d1102 0xdc04e80890226) (w 0x366c61289530316 0x8d43038d2900d2 0x3da01bc0010522 0x12202ac0950182)) (q (w 0x126000809d02be 0x8d401b86070021 0x246a01bc0010522 0x131c031405580aa) (w 0x642f9800a80c7 0x20ec2c6883c8017 0x2e005803a8033 0x11c05a80b30441)))) (q (q (q (w 0x411a82910872 0x2e00580288077 0x1f82017c02f1121 0x60a023c7fd0516) (w 0x29b43f1807b96d6 0x20ba03eca9f12ca 0x2a7c03e828300f6 0x1f8203dc96514da)) (q (w 0x250c03d882d0506 0x1ea43d787a711e2 0x20b203dc647070a 0x26203fc7fd0502) (w 0x2a7c536811f039e 0x25944a18765107e 0x1b443d487a70f62 0xa34384870d0c8e))) (q (q (w 0x65c130800b0126 0x2e4069408380ba 0x97407e817d00da 0x10410e836b08ee) (w 0x1b6000891b0182 0x9c029810d01e1 0x10448d80c100da 0x254c4b140278002)) (q (w 0x106000805b0186 0x25f402084bd01f1 0x1a2020c7a71286 0x8d403b808b00be) (w 0x10405180a50002 0x9c32380dd0092 0x220400582770106 0x2444553402790ea))))) (q (q (q (q (w 0x191c06e8001046a 0xa2c0c487fe8083 0x104023883f00fa 0x1e9c4b288f11286) (w 0x2c32387a90f5e 0xba013c881004e 0x1844b2884117e6 0x1e9c4be88f11286)) (q (w 0x9c32387a90f5e 0x8ac17b819e804f 0x1c1c0e7828d0a66 0xbe454f86a91492) (w 0x2c049883f14da 0x1d943d4871112ca 0x1e9c4a18b6b0f62 0xa0c411402f80ba))) (q (q (w 0x106005807b0fae 0x2204323802f10e9 0xbe01381970082 0x23c43d4806b107d) (w 0x250c43b86fd0f5e 0x2c2dc86470f4e 0x1f6a013c027005e 0x1fb2017c8270506)) (q (w 0x2ee2020c8090516 0x7e013821d003e 0x2ee403a80b500e5 0xa0c4174049804e) (w 0x3bc43040538fc6 0x124013814700b7 0x250c03340278002 0x1ebc3d3896511e2)))) (q (q (q (w 0x17641f86470f52 0x124013838500a6 0x21da00fc00b003e 0x2c020804900ba) (w 0x7e0148027003e 0x86010828b0099 0x2c13b85fd0021 0x9e000801f046a)) (q (w 0x244b2803719f5 0x9c02386470f52 0xa400f82930016 0x17cc67d80208013) (w 0x51c32387a912ca 0x7c00580090526 0xdfc5ff40418002 0x1a448d808906ca))) (q (q (w 0xce000890f0066 0x16c01d80370405 0xcc32387a912ca 0x9c08380170042) (w 0x2c13b80090526 0x4a004c041003e 0xa0c02640139376 0xa0c414401780a2)) (q (w 0x26bc08b40278fba 0x17cc4408de90cc6 0x26004801f0052 0x7200fc2831049) (w 0x28f41c040338012 0x9e013800a806f 0x28f201dc0550001 0x24014887b052a))))))) (q (q (q (q (q (w 0xcc002803a8083 0x191c3d4896519f6 0x1602080290012 0x191a01dc1550001) (w 0x34941798881128e 0xe02019c0010066 0x5c0048041800e 0x2c01980050076)) (q (w 0x10602080168093 0xe440408c590089 0x1c42c886b06be 0x1ebc39689651306) (w 0x2432387a9129a 0x65c049804f0052 0x402480050a5e 0x2400580330082))) (q (q (w 0xce003887a800b 0x1ea44b286071b4d 0x8d413b801d0022 0x24002864709de) (w 0x4601480010016 0x763f3828b1005 0x2c0088021000e 0x200a002c0050012)) (q (w 0x1fda003c8330502 0x8d42904009895e 0x19432340118002 0xc411a80350083) (w 0x4600280110002 0x191c3d489650005 0x23408c8bb88007 0x8d401a80790006)))) (q (q (q (w 0xa400280110002 0xd1c03886468007 0x142fa8de90076 0x4bc00b40118052) (w 0x1400585f50022 0xec02040118006 0x4600180270022 0x442fd80330051)) (q (w 0x37a40094011800a 0x9e00283470027 0x8c015822b0059 0x54025804300a2) (w 0x17d42fd8057004e 0x440018005068e 0x28f200ac001009e 0x141a3803f00c6))) (q (q (w 0x131c09182ca8047 0x191c0a687a900de 0x141a380190046 0x13c00a80110006) (w 0x18c01240198002 0x14c4011c005068e 0x5400880050032 0x17d400940158052)) (q (w 0xbc2638a3d0702 0x141a380170022 0x4e00580150006 0x14c3a4801f0fb1) (w 0x17d429880851bd2 0x4401784c7088a 0x540018347002e 0xdc00280130016))))) (q (q (q (w 0x5c008802f098e 0xd1c0058003002a 0xf40004003800a 0xd1c007807e8023) (w 0xc00280110016 0x1400880390036 0x9a007c0010006 0x8c002800f0bea)) (q (w 0x1640664011801e 0x2ec00483470bea 0xc00780050022 0x28f400340138016) (w 0x2ec00484c70026 0xd1c005800f0022 0x1e0148003000a 0xd1c26085f50ca1))) (q (q (w 0x2451e801c8013 0x841a380470982 0x2c0018007000a 0x24046812e8013) (w 0x2c0038acb0042 0x416a80050006 0x1a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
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
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4043,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u119 (R u71 Z1152 71) 119),(R u7 Z1967 7),(R u119 Z2840 119)⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R (R Z4131 u43 43) u107 107),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1384,Z2263,Z3319⟩,⟨Z709,(R Z1555 u32 32),Z2378,Z3575⟩,⟨Z929,Z1778,(R (R (R Z2616 u52 52) u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4062,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1216,Z2025,(R (R (R Z2880 u52 52) u55 55) u64 64)⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,Z1410,(R Z2299 u61 61),Z3375⟩,⟨(R u96 Z771 96),Z1586,Z2418,Z3641⟩,⟨Z978,Z1839,Z2692,Z3839⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4082,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1258 121),(R Z2062 u72 72),(R u121 Z2944 121)⟩,⟨Z618,(R (R Z1453 u30 30) u61 61),Z2332,Z3434⟩,⟨(R u65 Z832 65),(R u65 Z1670 65),(R Z2482 u128 128),Z3696⟩,⟨Z1035,Z1880,Z2755,Z3878⟩⟩,⟨⟨⟨Z433,(R (R Z4113 u43 43) u107 107),Z433,Z433⟩,Z1322,(R (R Z2138 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z668 70),(R u94 Z1517 94),Z2357,Z3517⟩,⟨Z882,(R u50 Z1710 50),(R u121 Z2525 121),Z3760⟩,⟨(R u70 Z1089 70),(R u6 Z1924 6),Z2783,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,(R u71 Z1988 71),(R u119 Z2845 119)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,Z1391,Z2267,Z3328⟩,⟨(R u71 Z721 71),(R u96 Z1564 96),Z2384,Z3582⟩,⟨Z937,(R (R Z1798 u67 67) u107 107),(R u119 Z2627 119),Z3810⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4067 u43 43) u107 107),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1226 57),(R Z2035 u8 8),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨Z575,Z4159,Z575,Z575⟩,(R u96 Z1414 96),Z2306,Z3382⟩,⟨Z778,(R u96 (R u94 Z1624 94) 96),(R Z2430 u107 107),Z3651⟩,⟨Z999,Z1846,(R Z2696 u114 114),Z3859⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4087,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1269,(R u57 Z2074 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z627 u69 69),(R u94 Z1460 94),Z2336,Z3463⟩,⟨Z840,(R u65 Z1681 65),(R Z2486 u128 128),Z3712⟩,⟨Z1043,Z1889,(R u50 Z2760 50),Z3882⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4118,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1346 u59 59),Z2154,(R u94 Z3204 94)⟩,⟨(R u70 Z677 70),(R u96 (R u94 Z1522 94) 96),Z2361,Z3545⟩,⟨Z898,Z1724,(R u121 Z2532 121),Z3775⟩,⟨(R u94 (R u70 Z1100 70) 94),(R u70 Z1940 70),Z2794,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4052,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u96 Z1194 96),(R u119 (R u71 Z2000 71) 119),(R u119 Z2850 119)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4141,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u96 Z1402 96),(R Z2272 u107 107),Z3337⟩,⟨(R u71 Z729 71),(R u96 Z1569 96),Z2392,Z3591⟩,⟨(R Z947 u67 67),(R (R Z1823 u44 44) u52 52),Z2678,Z3826⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4072,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1234 57),Z2043,Z2904⟩,⟨⟨Z579,Z4163,Z579,Z579⟩,(R u96 Z1418 96),Z2320,Z3388⟩,⟨(R u1 Z798 1),Z1640,Z2437,Z3661⟩,⟨Z1003,Z1850,(R (R Z2722 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4103 u43 43) u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1291 u30 30) u58 58),(R u121 Z2098 121),Z3098⟩,⟨(R u6 Z638 6),Z1471,Z2341,Z3473⟩,⟨(R u50 Z854 50),Z1693,(R u57 (R u50 Z2493 50) 57),Z3735⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),(R u50 Z2765 50),Z4015⟩⟩,⟨⟨⟨Z463,Z4122,Z463,Z463⟩,(R Z1372 u123 123),Z2165,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R u7 Z691 7),(R u94 Z1532 94),Z2366,Z3563⟩,⟨Z907,(R (R Z1744 u66 66) u114 114),(R u50 Z2551 50),Z3783⟩,⟨(R u7 Z1116 7),(R u70 Z1947 70),(R Z2805 u114 114),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4058,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1202,Z2011,(R u119 Z2856 119)⟩,⟨⟨(R Z552 u44 44),Z4145,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1406 96),Z2278,Z3352⟩,⟨Z739,Z1575,Z2410,Z3613⟩,⟨Z952,Z1829,Z2682,Z3830⟩⟩,⟨⟨⟨Z368,Z4076,Z368,Z368⟩,(R u121 Z1251 121),Z2051,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1428,(R Z2327 u125 125),Z3424⟩,⟨(R u65 Z821 65),(R u1 Z1650 1),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z1022,Z1866,Z2745,Z3874⟩⟩,⟨⟨⟨Z424,Z4109,Z424,Z424⟩,(R (R Z1295 u30 30) u58 58),Z2117,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u6 Z651 6),(R u96 (R u94 Z1510 94) 96),Z2346,Z3501⟩,⟨(R u50 Z863 50),(R u50 Z1701 50),(R u57 Z2502 57),Z3754⟩,⟨(R u6 Z1067 6),(R u6 Z1918 6),(R u50 Z2771 50),Z4020⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4127 u43 43) u107 107),(R Z473 u66 66),(R Z473 u66 66)⟩,Z1377,(R Z2169 u122 122),(R u119 Z3257 119)⟩,⟨(R u7 Z700 7),Z1549,Z2371,Z3569⟩,⟨(R Z919 u3 3),Z1752,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3789⟩,⟨(R u7 Z1127 7),Z1952,(R u119 Z2836 119),(R (R Z4038 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4044,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R u119 Z2841 119)⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,Z1385,Z2264,Z3320⟩,⟨(R u71 Z714 71),(R u96 Z1561 96),Z2379,Z3577⟩,⟨Z931,Z1784,(R (R Z2618 u52 52) u59 59),Z3805⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4063,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1220 57),Z2028,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨Z569,Z4156,Z569,Z569⟩,Z1411,(R Z2302 u61 61),Z3376⟩,⟨Z772,(R u96 (R u94 Z1614 94) 96),Z2422,Z3644⟩,⟨Z984,Z1840,Z2693,Z3840⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1260 121),Z2064,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z619,(R u94 Z1456 94),Z2333,Z3437⟩,⟨(R u65 Z834 65),(R u65 Z1673 65),Z2483,Z3707⟩,⟨Z1037,Z1883,Z2756,Z3879⟩⟩,⟨⟨⟨Z434,Z4114,Z434,Z434⟩,Z1333,(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R u94 (R u70 Z673 70) 94),(R u96 (R u94 Z1518 94) 96),Z2358,Z3519⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1715 u2 2),(R u121 Z2528 121),Z3761⟩,⟨(R u94 (R u70 Z1091 70) 94),(R u6 Z1925 6),Z2787,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1176,(R u71 Z1993 71),(R u119 Z2846 119)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4137,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1395,Z2268,Z3331⟩,⟨(R u71 Z723 71),(R u96 Z1565 96),Z2385,Z3585⟩,⟨Z939,Z1799,(R u119 Z2633 119),Z3813⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4068,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1229 57),Z2038,(R u119 Z2886 119)⟩,⟨⟨Z576,Z4160,Z576,Z576⟩,Z1415,Z2309,Z3384⟩,⟨(R u96 Z784 96),(R u96 (R u94 Z1625 94) 96),(R Z2431 u107 107),Z3653⟩,⟨Z1000,Z1847,Z2700,Z3860⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1272,(R u57 Z2081 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),(R u94 Z1462 94),Z2337,Z3469⟩,⟨Z845,(R u65 Z1682 65),(R Z2487 u128 128),Z3713⟩,⟨Z1045,Z1892,Z2761,Z3883⟩⟩,⟨⟨⟨Z450,Z4119,Z450,Z450⟩,Z1356,Z2158,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u94 (R u70 Z679 70) 94),(R u96 (R u94 Z1523 94) 96),Z2362,Z3546⟩,⟨Z900,Z1730,(R Z2537 u114 114),Z3776⟩,⟨(R u94 (R u70 Z1103 70) 94),(R u70 Z1941 70),(R Z2800 u114 114),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4053 u43 43) u107 107),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1196,(R u71 Z2002 71),(R u119 Z2853 119)⟩,⟨⟨Z527,Z4142,Z527,Z527⟩,Z1403,(R Z2273 u107 107),Z3339⟩,⟨(R u71 Z730 71),(R u96 Z1570 96),Z2396,Z3593⟩,⟨(R Z949 u67 67),(R (R Z1824 u44 44) u52 52),Z2679,Z3827⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4073,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1235 57),Z2045,(R Z2911 u128 128)⟩,⟨⟨Z580,Z4164,Z580,Z580⟩,(R u96 Z1419 96),(R Z2323 u125 125),Z3390⟩,⟨(R u1 Z802 1),(R u1 Z1644 1),Z2439,Z3663⟩,⟨Z1004,Z1851,(R (R Z2726 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4105,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1292 u30 30) u58 58),(R u121 Z2100 121),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u6 Z642 6),(R Z1480 u125 125),Z2342,Z3488⟩,⟨Z856,Z1695,(R u57 (R u50 Z2496 50) 57),Z3737⟩,⟨Z1057,Z1905,(R u50 Z2766 50),Z4016⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4123 u43 43) u107 107),(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1373 u123 123),(R Z2166 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1534,Z2367,Z3564⟩,⟨Z911,(R (R Z1745 u66 66) u114 114),(R u50 Z2560 50),Z3784⟩,⟨(R u7 Z1118 7),(R u70 Z1949 70),(R u119 Z2833 119),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4059,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u96 Z1204 96),Z2016,(R u119 Z2857 119)⟩,⟨⟨(R Z553 u44 44),Z4146,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1407 96),Z2283,Z3359⟩,⟨Z746,Z1576,Z2411,Z3620⟩,⟨(R Z975 u52 52),Z1831,Z2683,Z3833⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4078,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1252 121),Z2054,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z602 u5 5),Z1439,(R Z2328 u125 125),Z3425⟩,⟨(R u65 Z824 65),(R u1 Z1655 1),(R (R Z2461 u44 44) u64 64),Z3682⟩,⟨(R Z1025 u5 5),Z1869,(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨Z425,Z4110,Z425,Z425⟩,(R u94 Z1301 94),Z2124,(R (R Z3103 u123 123) u128 128)⟩,⟨(R u70 Z661 70),(R u96 (R u94 Z1511 94) 96),Z2348,Z3505⟩,⟨(R Z866 u2 2),Z1704,(R u57 Z2503 57),Z3756⟩,⟨(R u6 Z1069 6),(R u6 Z1920 6),Z2777,Z4021⟩⟩,⟨⟨⟨Z477,(R (R Z4128 u43 43) u107 107),Z477,Z477⟩,Z1378,Z2260,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z701 7),Z1550,Z2372,Z3570⟩,⟨Z925,(R (R Z1768 u3 3) u43 43),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3791⟩,⟨(R u71 Z1142 71),Z1958,(R u119 Z2837 119),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4045,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u119 (R u71 Z1155 71) 119),(R u7 Z1976 7),(R u119 Z2843 119)⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,Z1389,Z2265,Z3321⟩,⟨(R u71 Z717 71),(R u96 Z1562 96),Z2381,Z3579⟩,⟨Z933,(R (R Z1794 u67 67) u107 107),(R u119 Z2621 119),Z3806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4065,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1223 57),(R Z2033 u8 8),(R (R Z2882 u52 52) u55 55)⟩,⟨⟨Z571,Z4157,Z571,Z571⟩,(R u96 Z1412 96),Z2303,Z3378⟩,⟨(R u96 Z775 96),(R u96 (R u94 Z1616 94) 96),Z2424,Z3645⟩,⟨Z986,Z1841,(R Z2694 u114 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1261 121),(R u57 Z2070 57),Z3052⟩,⟨Z622,(R u94 Z1457 94),Z2334,Z3441⟩,⟨(R u65 Z835 65),(R u65 Z1676 65),(R Z2484 u128 128),Z3708⟩,⟨Z1039,Z1884,(R u50 Z2758 50),Z3880⟩⟩,⟨⟨⟨Z437,Z4115,Z437,Z437⟩,(R Z1344 u59 59),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R u70 Z674 70),(R u96 (R u94 Z1519 94) 96),Z2359,Z3521⟩,⟨(R (R Z896 u66 66) u114 114),Z1720,(R u121 Z2529 121),Z3762⟩,⟨(R u70 Z1095 70),(R u70 Z1935 70),Z2788,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4049,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1184 u8 8) u32 32),(R u119 (R u71 Z1994 71) 119),(R u119 Z2847 119)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4138,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1396 u32 32),Z2269,Z3333⟩,⟨(R u71 Z726 71),(R u96 Z1566 96),Z2386,Z3586⟩,⟨Z942,Z1800,(R u119 Z2639 119),Z3817⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4069,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1231 57),Z2039,(R u119 Z2891 119)⟩,⟨⟨Z577,Z4161,Z577,Z577⟩,Z1416,Z2311,Z3385⟩,⟨(R Z787 u72 72),(R u96 (R u94 Z1627 94) 96),(R Z2433 u107 107),Z3656⟩,⟨Z1001,Z1848,Z2707,Z3861⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4089,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1277,(R u57 Z2083 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z633,Z1466,Z2339,Z3470⟩,⟨Z847,(R u65 Z1684 65),Z2488,Z3715⟩,⟨Z1048,Z1895,Z2762,Z3884⟩⟩,⟨⟨⟨Z457,Z4120,Z457,Z457⟩,(R Z1370 u123 123),Z2161,Z3211⟩,⟨Z686,(R u94 Z1525 94),Z2363,Z3550⟩,⟨Z902,(R (R Z1742 u66 66) u114 114),(R u50 Z2547 50),Z3778⟩,⟨Z1110,(R u70 Z1944 70),(R Z2801 u114 114),Z4031⟩⟩⟩,⟨⟨⟨⟨Z187,Z4055,Z187,Z187⟩,(R u96 Z1198 96),(R u119 (R u71 Z2003 71) 119),(R u119 Z2854 119)⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,Z1404,(R Z2274 u107 107),Z3341⟩,⟨(R u71 Z732 71),Z1571,Z2398,Z3610⟩,⟨(R Z950 u67 67),(R (R Z1825 u44 44) u52 52),Z2680,Z3828⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4074,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1246 121),Z2048,(R u57 Z2926 57)⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,(R u96 Z1420 96),(R Z2325 u125 125),Z3415⟩,⟨(R u1 Z804 1),(R u1 Z1647 1),(R (R Z2456 u44 44) u64 64),Z3666⟩,⟨Z1013,Z1852,(R u119 Z2738 119),Z3868⟩⟩,⟨⟨⟨Z417,Z4107,Z417,Z417⟩,(R Z1293 u58 58),(R u121 Z2107 121),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u6 Z644 6),(R u96 (R u94 Z1508 94) 96),Z2343,Z3491⟩,⟨(R u50 Z858 50),(R u50 Z1696 50),(R u57 (R u50 Z2497 50) 57),Z3739⟩,⟨(R u6 Z1060 6),(R u6 Z1912 6),Z2768,Z4017⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4124 u43 43) u107 107),(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1374 u123 123),(R Z2167 u122 122),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨(R u7 Z695 7),Z1546,Z2368,Z3566⟩,⟨Z913,Z1746,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3786⟩,⟨(R u7 Z1122 7),(R u70 Z1950 70),(R u119 Z2834 119),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4060,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u96 Z1207 96),Z2019,(R u119 Z2858 119)⟩,⟨⟨Z556,Z4153,Z556,Z556⟩,(R u96 Z1408 96),Z2287,Z3372⟩,⟨Z752,Z1578,Z2412,Z3629⟩,⟨(R Z976 u52 52),Z1832,Z2690,Z3835⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4079,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1255 121),(R Z2060 u72 72),(R u121 Z2942 121)⟩,⟨Z610,(R (R Z1450 u30 30) u61 61),Z2329,Z3427⟩,⟨(R u65 Z828 65),(R u1 Z1659 1),Z2462,Z3689⟩,⟨(R Z1027 u5 5),(R Z1874 u5 5),Z2753,Z3876⟩⟩,⟨⟨⟨Z427,Z4111,Z427,Z427⟩,(R u94 Z1312 94),Z2126,(R (R Z3104 u122 122) u128 128)⟩,⟨(R u70 Z664 70),(R u94 Z1514 94),Z2351,Z3509⟩,⟨Z872,(R u50 Z1705 50),(R u57 Z2505 57),Z3758⟩,⟨(R u6 Z1073 6),(R u6 Z1921 6),Z2781,(R (R Z4022 u43 43) u107 107)⟩⟩,⟨⟨⟨Z480,(R (R Z4129 u43 43) u107 107),Z480,Z480⟩,Z1379,Z2261,Z3317⟩,⟨(R u7 Z704 7),Z1552,Z2374,Z3572⟩,⟨Z926,Z1773,Z2594,Z3792⟩,⟨(R u119 (R u71 Z1146 71) 119),(R u7 Z1962 7),(R u119 Z2838 119),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 (R u71 Z1156 71) 119),(R Z1979 u55 55),(R u119 Z2844 119)⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,Z1390,Z2266,Z3327⟩,⟨(R u71 Z720 71),(R u96 Z1563 96),Z2382,Z3581⟩,⟨Z935,(R (R Z1797 u67 67) u107 107),Z2624,Z3808⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4066,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1225 57),(R Z2034 u8 8),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,(R u96 Z1413 96),Z2304,Z3380⟩,⟨(R u96 Z777 96),(R u96 Z1619 96),(R Z2429 u107 107),Z3649⟩,⟨Z998,Z1842,(R Z2695 u114 114),Z3858⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4086,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1263,(R u57 Z2072 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z625,(R u94 Z1459 94),Z2335,Z3446⟩,⟨(R u65 Z837 65),(R u65 Z1679 65),(R Z2485 u128 128),Z3710⟩,⟨Z1041,Z1886,(R u50 Z2759 50),Z3881⟩⟩,⟨⟨⟨Z440,Z4117,Z440,Z440⟩,(R Z1345 u59 59),(R (R Z2143 u44 44) u58 58),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨(R u94 (R u70 Z676 70) 94),(R u96 (R u94 Z1520 94) 96),Z2360,Z3524⟩,⟨(R (R Z897 u66 66) u114 114),Z1721,(R u121 Z2531 121),Z3763⟩,⟨(R u94 (R u70 Z1097 70) 94),(R u70 Z1938 70),Z2793,Z4028⟩⟩⟩,⟨⟨⟨⟨Z161,Z4051,Z161,Z161⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z1999 71),(R u119 Z2849 119)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4139,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1400 u32 32),(R Z2271 u107 107),Z3335⟩,⟨(R u71 Z727 71),(R u96 Z1567 96),Z2390,Z3589⟩,⟨(R Z945 u67 67),(R (R Z1820 u44 44) u52 52),(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4071,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1232 57),Z2042,(R u119 Z2892 119)⟩,⟨⟨Z578,Z4162,Z578,Z578⟩,Z1417,Z2317,Z3386⟩,⟨(R u1 Z795 1),(R (R u96 Z1638 96) u128 128),Z2435,Z3658⟩,⟨Z1002,Z1849,(R (R Z2721 u55 55) u61 61),Z3862⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4102,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1283,(R u121 Z2096 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u6 Z635 6),Z1468,Z2340,Z3472⟩,⟨(R u50 Z849 50),Z1687,(R u57 (R u50 Z2490 50) 57),Z3733⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),(R u50 Z2764 50),Z3885⟩⟩,⟨⟨⟨Z459,Z4121,Z459,Z459⟩,(R Z1371 u123 123),(R Z2164 u122 122),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R u94 Z1526 94),Z2365,Z3551⟩,⟨Z905,(R (R Z1743 u66 66) u114 114),(R u50 Z2548 50),Z3780⟩,⟨(R u7 Z1113 7),(R u70 Z1946 70),(R Z2802 u114 114),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4057,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u96 Z1200 96),(R u119 (R u71 Z2004 71) 119),(R u119 Z2855 119)⟩,⟨⟨(R Z550 u44 44),Z4144,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1405,Z2276,Z3351⟩,⟨Z735,Z1573,(R Z2404 u43 43),Z3611⟩,⟨Z951,Z1828,Z2681,Z3829⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4075,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1249 121),Z2049,(R u57 Z2927 57)⟩,⟨⟨Z596,Z4166,Z596,Z596⟩,Z1421,(R Z2326 u125 125),Z3417⟩,⟨(R u1 Z811 1),(R u1 Z1649 1),(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨Z1019,Z1860,(R u119 Z2739 119),Z3873⟩⟩,⟨⟨⟨Z421,Z4108,Z421,Z421⟩,(R (R Z1294 u30 30) u58 58),(R u121 Z2109 121),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u6 Z648 6),(R u96 (R u94 Z1509 94) 96),Z2345,Z3495⟩,⟨(R u50 Z860 50),Z1698,(R u57 Z2499 57),Z3746⟩,⟨(R u6 Z1063 6),(R u6 Z1915 6),(R u50 Z2770 50),Z4018⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4126 u43 43) u107 107),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1375,(R Z2168 u122 122),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨(R u7 Z697 7),Z1547,Z2369,Z3568⟩,⟨Z916,Z1749,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3787⟩,⟨(R u7 Z1124 7),(R u70 Z1951 70),(R u119 Z2835 119),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4061,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1212 u72 72),Z2023,Z2859⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1409,(R Z2297 u61 61),Z3373⟩,⟨(R (R Z760 u8 8) u32 32),Z1579,Z2416,Z3632⟩,⟨(R Z977 u52 52),Z1837,Z2691,Z3837⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4080 u43 43) u107 107),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1257 121),(R Z2061 u72 72),(R u121 Z2943 121)⟩,⟨Z616,(R (R Z1451 u30 30) u61 61),Z2330,Z3433⟩,⟨(R u65 Z830 65),Z1661,Z2468,Z3690⟩,⟨Z1032,(R Z1875 u5 5),(R u50 Z2754 50),Z3877⟩⟩,⟨⟨⟨Z431,Z4112,Z431,Z431⟩,(R Z1319 u122 122),Z2135,Z3158⟩,⟨(R u94 (R u70 Z667 70) 94),(R u94 Z1516 94),Z2356,Z3515⟩,⟨Z873,(R u50 Z1707 50),(R u57 Z2506 57),Z3759⟩,⟨(R u6 Z1076 6),(R u6 Z1923 6),Z2782,Z4023⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4130 u43 43) u107 107),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1383,Z2262,Z3318⟩,⟨(R u7 Z706 7),Z1553,Z2376,Z3574⟩,⟨Z928,Z1775,(R (R (R Z2615 u52 52) u55 55) u59 59),Z3801⟩,⟨(R u71 Z1148 71),(R u7 Z1965 7),(R u119 Z2839 119),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
