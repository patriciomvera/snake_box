import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2264998 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 119310502125765) (lf 13355938164705535475786)) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 6375989319) (lf 1144045712696983758)) (node (node (lf 4093911069) (lf 139652204838996) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 119311441666201) (lf 17249059064)) (node (lf 2751766563) (lf 1441185969377509408) (lf 69825364451359) (lf 3522857))) (node (node (node (lf 630829) (lf 3359079) (lf 630829) (lf 630829)) (lf 11611234469) (lf 8560262142083443753096) (lf 1071986469458690218)) (node (node (lf 963870386419851410) (lf 119858042454056) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835947542) (lf 663625) (lf 679987)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 12765561280206010400794) (lf 3211529)) (node (lf 10846928735012546469922) (lf 1613893) (lf 811075) (lf 3391803))) (node (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 129207314800843) (lf 8389500973)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 51132995510293) (lf 140754200363192)) (node (lf 855771900802187414) (lf 8523341883) (lf 6241820749) (lf 3178773)) (node (lf 31338833174565) (lf 1630279) (lf 195719646969892) (lf 3162439))) (node (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 13758980293) (lf 7449927727)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 136351858475160) (lf 1540282755446358086) (lf 140754468700348)) (node (lf 2885984291) (lf 140200551833775) (lf 1135028616763703452) (lf 3490077)) (node (lf 8560118009301034123400) (lf 127008023060679) (lf 131407143297191) (lf 3490125)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 119310502125705) (lf 13355938164155175485482)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 14027448519) (lf 1144045712428351662)) (node (node (lf 6241624093) (lf 136353804124246) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 136903762026649) (lf 3195139)) (node (lf 11275640994) (lf 5033730115) (lf 6376104017) (lf 3260715))) (node (node (node (lf 1679533) (lf 3539303) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 58829979639883) (lf 1941613)) (node (node (lf 10330428900450345598996) (lf 139649252048936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717107957927) (lf 5839167571) (lf 2039929)) (node (node (lf 6375612447) (lf 139654620758136) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 14765744282) (lf 3244301)) (node (lf 100617059377319) (lf 5167980613) (lf 6913024035) (lf 3350935))) (node (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 1679437) (lf 139104127639725)) (node (node (lf 7969822190145161560200) (lf 119858981978166) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 1531274456545656852) (lf 2072701)) (node (lf 2214846489) (lf 8523341871) (lf 8389369885) (lf 3277079)) (node (lf 10920724719606218129416) (lf 56630151028807) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 116558434312338) (lf 3473789) (lf 116558434312338) (lf 116558434312338)) (lf 3288719401) (lf 14832771277) (lf 61030076833871)) (node (node (lf 120407194820755) (lf 119860189937736) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 1540282755446259734) (lf 210015244632158)) (node (lf 3422904355) (lf 1144019321196298398) (lf 6376087631) (lf 3195173)) (node (lf 58827831894059) (lf 127008023109831) (lf 1071984270166769830) (lf 3473749)))) (node (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 119310502109321) (lf 130307900334283)) (node (node (lf 100615985488019) (lf 138548666662936) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 16040714439) (lf 7315529777)) (node (node (lf 12684861595) (lf 128657491050586) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 1117012018962432152) (lf 3350935)) (node (lf 30239321546787) (lf 97322144410151951708749891) (lf 193520355475536) (lf 3457327))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 12175328519692063703115) (lf 7315742765)) (node (node (lf 119307280507029) (lf 1736788) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841255) (lf 6107619411) (lf 25233924152)) (node (lf 6375596055) (lf 103916332482716) (lf 1810525) (lf 3162383)) (node (lf 127005338427555) (lf 117111478853827) (lf 15504007363) (lf 3473729))) (node (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 5436448837) (lf 138554371571884)) (node (node (lf 50031738724379) (lf 139650191573046) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 121510330671253) (lf 208915598639164)) (node (lf 270365) (lf 69823216705567) (lf 139103053766869) (lf 3473689)) (node (lf 128105521160359) (lf 12027664488512367419458) (lf 1612349146650951718) (lf 3457353))) (node (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (lf 401453) (lf 8707854109071898132676) (lf 110621361574202983892762670)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 94902964506261946789871642) (lf 14497276054) (lf 1720444884026638398)) (node (lf 15235063971) (lf 4228358177) (lf 8523604055) (lf 3162407)) (node (lf 102816082665643) (lf 1035945575865450695) (lf 128108608430249) (lf 3408215)))) (node (node (node (node (lf 11275534473) (lf 3424613) (lf 11275534473) (lf 11275534473)) (lf 7315234853) (lf 7969930299079227113608) (lf 131407411962027)) (node (node (lf 819742003801809042) (lf 102265856147496) (lf 819742003801809042) (lf 819742003801809042)) (lf 30239992635415) (lf 663631) (lf 202317522141232)) (node (node (lf 12684861589) (lf 128658296356966) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 52233044189259) (lf 3514795)) (node (lf 56628540153895) (lf 13624729795) (lf 193520221159456) (lf 3473719))) (node (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 129206375243971) (lf 1024109)) (node (node (lf 101715094446217) (lf 1917034) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530070) (lf 6107586579) (lf 141303956185273)) (node (lf 12819112095) (lf 1564735) (lf 6241869853) (lf 3293455)) (node (lf 1035923583082487970) (lf 112163609419970) (lf 1053968771877191842) (lf 3490115))) (node (node (node (lf 46731190509587) (lf 3506553) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 7315497029) (lf 7449960527)) (node (node (lf 10404224882845128286226) (lf 119859250413626) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 120960574849172) (lf 141304224653501)) (node (lf 10805821592) (lf 105015911309471) (lf 139103053717709) (lf 3195163)) (node (lf 6789194545579406164104) (lf 118210990497987) (lf 131407277777095) (lf 3195211))) (node (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (lf 11879694504) (lf 6376005711) (lf 140203773485263)) (node (node (lf 1946378261) (lf 126458065109076) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 119311441764553) (lf 17181958334)) (node (lf 12013887651) (lf 3825606689) (lf 52232909938767) (lf 3326247)) (node (lf 129205167038635) (lf 40136939708425) (lf 128108541313192) (lf 3539287))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 128106595147973) (lf 13355938164705535475754)) (node (node (lf 10256632915856673923090) (lf 102264782405656) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405331) (lf 7449731143) (lf 1144045712696983726)) (node (node (lf 6241394717) (lf 119861129461846) (lf 6241394717) (lf 6241394717)) (lf 103916399648939) (lf 136903762043033) (lf 17249042680)) (node (lf 3020234789) (lf 1441184869865881632) (lf 69825364418639) (lf 3162411))) (node (node (node (lf 147339658756124) (lf 3408231) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 11437233557518980268054) (lf 114912858317001) (lf 203416228479026)) (node (node (lf 2214846491) (lf 138554169589866) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 12765570287405265141786) (lf 3227913)) (node (lf 10847144907794660253730) (lf 42336097181763) (lf 811043) (lf 3522875))) (node (node (node (lf 3422773267) (lf 3359091) (lf 3422773267) (lf 3422773267)) (lf 7449468971) (lf 129207314768067) (lf 8389501005)) (node (node (lf 7969822190145161576596) (lf 109963377180726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655849) (lf 1531274456545771588) (lf 140754200232120)) (node (lf 1318945) (lf 4228309039) (lf 8389369941) (lf 3227925)) (node (lf 22542605918217) (lf 47833655337027) (lf 195720318058532) (lf 3211591))) (node (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 14832738507) (lf 8523735119)) (node (node (lf 120407060603027) (lf 139650460008506) (lf 120407060603027) (lf 120407060603027)) (lf 136351858360472) (lf 12617996332616565440534) (lf 139104060407996)) (node (lf 3422855203) (lf 140200551833759) (lf 1135028616763637916) (lf 3490079)) (node (lf 8560118009301034107016) (lf 118211393151171) (lf 1071984270166999238) (lf 3375445)))) (node (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 128106595147913) (lf 131407546245347)) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 16040730831) (lf 7449976913)) (node (node (lf 85837127663781805736280084) (lf 138552827412566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276699) (lf 136903761928345) (lf 3219847)) (node (lf 11544076450) (lf 5033746499) (lf 6376103969) (lf 3309867))) (node (node (node (lf 13691617436) (lf 3359083) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 58829979607107) (lf 893035)) (node (node (lf 10330428900450345598984) (lf 1490998) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015777091751) (lf 6107603027) (lf 3080313)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 11658900734477227884572) (lf 120960977551514) (lf 3260685)) (node (lf 127005338443943) (lf 5704851525) (lf 7181459523) (lf 3375425))) (node (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (lf 91277957943850287122169894) (lf 5436448843) (lf 138554371817676)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 121510599237829) (lf 68726792364093)) (node (lf 270367) (lf 8523341855) (lf 68725718556749) (lf 3375385)) (node (lf 128104447402149) (lf 56630687899719) (lf 1612349146651181126) (lf 3375433))) (node (node (node (lf 116558702747794) (lf 3506557) (lf 116558702747794) (lf 116558702747794)) (lf 401455) (lf 14832738501) (lf 69826438324303)) (node (node (lf 120409073901723) (lf 126457259802696) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 12617996332616565440534) (lf 210015244632126)) (node (lf 11208532131) (lf 1144019321196232862) (lf 8523604059) (lf 3227941)) (node (lf 58827831861283) (lf 963883583378350274) (lf 1071983720075411622) (lf 3490133)))) (node (node (node (node (lf 145138219417609) (lf 3539297) (lf 145138219417609) (lf 145138219417609)) (lf 4094042157) (lf 128106595131529) (lf 130307900334251)) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (lf 837769598262853778) (lf 1071971074416656582) (lf 202317522370640)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 1117012018828214424) (lf 3416479)) (node (lf 56627600613411) (lf 13356277955) (lf 193520355475488) (lf 3359031))) (node (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 120410416455883) (lf 8389501035)) (node (node (lf 101715094462601) (lf 1753174) (lf 101715094462601) (lf 101715094462601)) (lf 105015642841239) (lf 5839151171) (lf 25233924152)) (node (lf 6375858207) (lf 138551150198956) (lf 6241869909) (lf 3211535)) (node (lf 127005875298467) (lf 117111747289283) (lf 15504007331) (lf 3506497))) (node (node (node (lf 801725406134829203) (lf 3424633) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040468655) (lf 6241787981) (lf 1957999)) (node (node (lf 32437673615379) (lf 109963645616186) (lf 32437673615379) (lf 32437673615379)) (lf 8120639513) (lf 120960776315076) (lf 1711436585126035516)) (node (lf 270361) (lf 69823216672815) (lf 121510733455517) (lf 3490073)) (node (lf 101716168319113) (lf 12027736546106405347394) (lf 131407277777123) (lf 3490121))) (node (node (node (lf 47830433718291) (lf 3408255) (lf 47830433718291) (lf 47830433718291)) (lf 401449) (lf 1695823) (lf 140203773485287)) (node (node (lf 981886983818403986) (lf 139651399532616) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455804051498) (lf 118761685827734) (lf 141304358887615)) (node (lf 11476983971) (lf 4228259873) (lf 6376054815) (lf 3211559)) (node (lf 129204361732267) (lf 1035945575865442498) (lf 136904835670185) (lf 3424599)))) (node (node (node (node (lf 13423018121) (lf 3457381) (lf 13423018121) (lf 13423018121)) (lf 7315365933) (lf 8560226109437932765320) (lf 131407411765419)) (node (node (lf 963857191877664914) (lf 109962437656616) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307581975) (lf 5436448841) (lf 202317387923504)) (node (node (lf 14832345237) (lf 136354877866086) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 12765570287955625001034) (lf 3547567)) (node (lf 56628003266595) (lf 15235342531) (lf 1859683) (lf 3506487))) (node (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 129207314784459) (lf 893005)) (node (node (lf 119307280490633) (lf 2031736) (lf 119307280490633) (lf 119307280490633)) (lf 828762948696850582) (lf 1744981) (lf 141303956054201)) (node (lf 10671579287) (lf 4228341815) (lf 68725718605909) (lf 3326223)) (node (lf 1035927981531652258) (lf 116561655931074) (lf 7315431461) (lf 3178821))) (node (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 7315628109) (lf 7449960495)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297241) (lf 990910679573102740) (lf 141304224522429)) (node (lf 10805805208) (lf 140200551866551) (lf 139103053717661) (lf 3244315)) (node (lf 8560118009301034123428) (lf 127007083520195) (lf 131407277777063) (lf 3244363))) (node (node (node (lf 30238650327059) (lf 3539327) (lf 30238650327059) (lf 30238650327059)) (lf 11879678120) (lf 7449747535) (lf 140203773485231)) (node (node (lf 4093878299) (lf 128657088397396) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 136903762043093) (lf 17114710206)) (node (lf 15235113123) (lf 1441185969646010416) (lf 69825364451415) (lf 3375401)) (node (lf 102816082649251) (lf 1477224663142154308) (lf 1925227) (lf 3359067))))) (node (node (node (node (node (lf 141841429446674) (lf 3342687) (lf 141841429446674) (lf 141841429446674)) (lf 1053937981860438178) (lf 110514274869385) (lf 13355938164705535279146)) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 4093878293) (lf 126458199326806) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 136903762026697) (lf 3162371)) (node (lf 1315075283132653602) (lf 1597507) (lf 69825364418591) (lf 3195179))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 58829979623499) (lf 1062978719843958954)) (node (node (lf 18143619768341) (lf 128654135607336) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835849238) (lf 14027440332) (lf 1859763)) (node (node (lf 2214846487) (lf 139653681234026) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 121510733373595) (lf 3178765)) (node (lf 100616656707747) (lf 46734412128323) (lf 7181492323) (lf 3277117))) (node (node (node (lf 82814444134824463330082835) (lf 3391859) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 981897982156300482) (lf 8389500973)) (node (node (lf 7969822186296669536392) (lf 116560447045686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655833) (lf 1531274456545771540) (lf 136904768684216)) (node (lf 2214846493) (lf 4228309023) (lf 6241820701) (lf 3277077)) (node (lf 10920724719606218145828) (lf 56629748359235) (lf 1892455) (lf 3227975))) (node (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 26941189365801) (lf 15906480331) (lf 8523735087)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 1540282755446358038) (lf 2089087)) (node (lf 2886000675) (lf 860289795624386718) (lf 1135028616360984732) (lf 3522847)) (node (lf 1400875) (lf 127007486173379) (lf 1071984270166999206) (lf 3391829)))) (node (node (node (node (lf 13020446866) (lf 3473761) (lf 13020446866) (lf 13020446866)) (lf 3020251173) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 118208171548823) (lf 126454038577176) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 13893198023) (lf 7449976881)) (node (node (lf 10805813403) (lf 139652339056726) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 977398781112287384) (lf 3227907)) (node (lf 11544101029) (lf 5570617411) (lf 6376005665) (lf 3326251))) (node (node (node (lf 647215) (lf 3391851) (lf 647215) (lf 647215)) (lf 12684992677) (lf 12175256455500821782594) (lf 8389501035)) (node (node (lf 10330428900450345582600) (lf 1523770) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015777091735) (lf 5704933443) (lf 25233924152)) (node (lf 4228112411) (lf 139100906021037) (lf 120960977551514) (lf 3293453)) (node (lf 127005875314855) (lf 5704884293) (lf 7181459491) (lf 3408193))) (node (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 5167996997) (lf 138554371817644)) (node (node (lf 32437673631771) (lf 128655075131446) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136281) (lf 121510599237781) (lf 208915598770268)) (node (lf 2214830105) (lf 69823216705591) (lf 68725718556701) (lf 3408153)) (node (lf 128104984289447) (lf 56630687883331) (lf 1612349146651181094) (lf 3408201))) (node (node (node (lf 116558702772373) (lf 3539325) (lf 116558702772373) (lf 116558702772373)) (lf 3288703017) (lf 15906480325) (lf 69826438291535)) (node (node (lf 120409073868947) (lf 128656283091016) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 119311441649815) (lf 210015244501054)) (node (lf 11476967587) (lf 1144019320927797406) (lf 6376087583) (lf 3309861)) (node (lf 10994520702001000833058) (lf 1035941177416278210) (lf 136904835915977) (lf 3539285)))) (node (node (node (node (lf 145140366901257) (lf 3375461) (lf 145140366901257) (lf 145140366901257)) (lf 7315267629) (lf 119311039013001) (lf 130307900137643)) (node (node (lf 118209782145171) (lf 1376296) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 1712209) (lf 202317522370608)) (node (node (lf 10805813397) (lf 138553095848026) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 1794139) (lf 3449251)) (node (lf 30239724216359) (lf 13624713411) (lf 1585318752055590944) (lf 3408183))) (node (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 129206509478091) (lf 7315742797)) (node (node (lf 119307280507017) (lf 1785946) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 5839151123) (lf 25233924152)) (node (lf 86441664369572614550798358) (lf 138551150198940) (lf 6241869901) (lf 3244303)) (node (lf 127005875364007) (lf 117111747322053) (lf 15772442819) (lf 3522881))) (node (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 7315529805) (lf 7449960551)) (node (node (lf 50031738740763) (lf 116560715481146) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 120960776315028) (lf 1711436585126035516)) (node (lf 88521357631641) (lf 69823216672799) (lf 139103053766861) (lf 3522841)) (node (lf 128105521160357) (lf 12027736550504854511682) (lf 128108608643271) (lf 3539273))) (node (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 5436465227) (lf 131407411994831)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 118761685827734) (lf 17181958382)) (node (lf 12013854883) (lf 4094107681) (lf 8523604047) (lf 3227943)) (node (lf 102815948431523) (lf 1646665) (lf 136355080093896) (lf 3473751)))) (node (node (node (node (lf 13423149193) (lf 3506533) (lf 13423149193) (lf 13423149193)) (lf 90673421238059478307651620) (lf 8560262138234951729288) (lf 129207851638955)) (node (node (lf 963870386017198226) (lf 116559507521576) (lf 963870386017198226) (lf 963870386017198226)) (lf 93694038668630720082395158) (lf 5436448841) (lf 811091)) (node (node (lf 14832607389) (lf 138553901154406) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 12765570287955625000986) (lf 3383707)) (node (lf 56628540137507) (lf 15235375299) (lf 843875) (lf 3522871))) (node (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 120410416439491) (lf 892973)) (node (node (lf 119309428007061) (lf 2064508) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 51132995625029) (lf 136904835801273)) (node (lf 12819095707) (lf 4228341807) (lf 51133398294557) (lf 3391763)) (node (lf 1384489) (lf 116561924366530) (lf 195720318304324) (lf 3227973))) (node (node (node (lf 1243008891927830546) (lf 3187075) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040452263) (lf 100344827939109294114947140) (lf 8523735143)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 1761367) (lf 140754468831452)) (node (lf 1335331) (lf 140200551866543) (lf 1135028616763703500) (lf 3277083)) (node (lf 8560081976655523119240) (lf 118211393167559) (lf 128108608413863) (lf 3260747))) (node (node (node (lf 47830836371475) (lf 92369177608216) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 5302214727) (lf 140203773452495)) (node (node (lf 6241361947) (lf 136353669906516) (lf 6241361947) (lf 6241361947)) (lf 105016045559987) (lf 119311441764505) (lf 141304359002361)) (node (lf 8338730055520019054755) (lf 1441185969646010400) (lf 52232909938719) (lf 3424553)) (node (lf 129204361715875) (lf 1477224663142154248) (lf 61030211084363) (lf 3391835))))) (node (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 128107668906183) (lf 13355929156955920744490)) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 14027448523) (lf 1144045712696787118)) (node (node (lf 6241361941) (lf 128657222615126) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 119311307448473) (lf 3187075)) (node (lf 95119098552483) (lf 4765294659) (lf 105785658223678075989245982) (lf 3244331))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 58829174300739) (lf 1071985919098699946)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 14027423944) (lf 1851570)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 14765744330) (lf 3195149)) (node (lf 127004935774371) (lf 5704818755) (lf 6913024067) (lf 3309885))) (node (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 7969822190145161576584) (lf 117659958689846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639543) (lf 1531270608053633044) (lf 1153058409375531192)) (node (lf 2214846489) (lf 8523341879) (lf 8389369933) (lf 3227927)) (node (lf 10920724719606218145800) (lf 47834058006599) (lf 56631493189671) (lf 3293511))) (node (node (node (lf 85772108734610) (lf 3441021) (lf 85772108734610) (lf 85772108734610)) (lf 3288719401) (lf 14027432133) (lf 69826438324327)) (node (node (lf 102815008776339) (lf 117661166649416) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399027) (lf 1540278906820018198) (lf 69826438225983)) (node (lf 3422871587) (lf 1144019321196298414) (lf 6376087639) (lf 3178789)) (node (lf 58827831877675) (lf 127008023044291) (lf 1044962122311188646) (lf 3424597)))) (node (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 128107668906181) (lf 131407546245291)) (node (node (lf 118209782161559) (lf 128653061865496) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 16040714443) (lf 7449747505)) (node (node (lf 10537361557) (lf 126458467762266) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 1117012018962530456) (lf 3326211)) (node (lf 1368103) (lf 6644359235) (lf 6241787937) (lf 3457325))) (node (node (node (lf 148439304618014) (lf 3457387) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 12175328513094859710530) (lf 7315742797)) (node (node (lf 101715094462613) (lf 1638472) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 5704933395) (lf 25233924152)) (node (lf 4228112407) (lf 139100906021021) (lf 14698496154) (lf 3326221)) (node (lf 100617059360931) (lf 11953868503918762827842) (lf 15772475619) (lf 3440961))) (node (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 7315497035) (lf 130307833036972)) (node (node (lf 32437539397651) (lf 138550679928886) (lf 32437539397651) (lf 32437539397651)) (lf 3825541145) (lf 119311307415701) (lf 208915598770236)) (node (lf 2214830105) (lf 69823216705583) (lf 121510733455565) (lf 3424537)) (node (lf 101716168335497) (lf 56630687948871) (lf 1612345298024710182) (lf 3424585))) (node (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 15906611405) (lf 69826438291503)) (node (node (lf 837756402579759250) (lf 136352864600136) (lf 837756402579759250) (lf 837756402579759250)) (lf 32439015923739) (lf 14497276102) (lf 1720444884026638398)) (node (lf 12013838499) (lf 4228358193) (lf 6376054863) (lf 3326245)) (node (lf 10994736874783114616866) (lf 1035945575462789314) (lf 136904835915945) (lf 3359063)))) (node (node (node (node (lf 110512261243017) (lf 3391845) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 8560262142083443769540) (lf 131407411962059)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 31339772698647) (lf 5436465225) (lf 1657385143260282928)) (node (node (lf 14832378013) (lf 139652607492186) (lf 14832378013) (lf 14832378013)) (lf 846779546229620890) (lf 52233044189267) (lf 3482023)) (node (lf 56628003282983) (lf 15235326147) (lf 193520355377184) (lf 3424567))) (node (node (node (lf 13825851550) (lf 3408241) (lf 13825851550) (lf 13825851550)) (lf 3288719403) (lf 120410282221763) (lf 7315742765)) (node (node (lf 119309428007063) (lf 1884262) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530086) (lf 6107586627) (lf 141303956185305)) (node (lf 10805829787) (lf 138551150084252) (lf 8389369947) (lf 3260687)) (node (lf 819750800968704162) (lf 954875284611965122) (lf 15772442787) (lf 3547567))) (node (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 6241755205) (lf 8523735147)) (node (node (lf 50031738707987) (lf 117660227125306) (lf 50031738707987) (lf 50031738707987)) (lf 101717107875993) (lf 118761551593620) (lf 141304224653533)) (node (lf 10805821596) (lf 105015911309487) (lf 139103053766813) (lf 3162395)) (node (lf 101716705222793) (lf 113812943986883) (lf 128108608643239) (lf 3162443))) (node (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (lf 11879694508) (lf 5436465223) (lf 131407411994799)) (node (node (lf 2214830107) (lf 119860995244116) (lf 2214830107) (lf 2214830107)) (lf 11584834534455803985946) (lf 14430027926) (lf 140754603065534)) (node (lf 15235080355) (lf 4094042145) (lf 8523603999) (lf 3309863)) (node (lf 129204227498147) (lf 44535120453701) (lf 136355080093864) (lf 3490135)))) (node (node (node (node (lf 368669) (lf 3539301) (lf 368669) (lf 368669)) (lf 11879686315) (lf 8560262142083443769480) (lf 1071986469458690250)) (node (node (lf 963870386419859607) (lf 117659019165736) (lf 963870386419859607) (lf 963870386419859607)) (lf 11437260579666835947558) (lf 663629) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 12765570287955624935450) (lf 3178761)) (node (lf 56628540203047) (lf 1017924579749298371) (lf 876643) (lf 3359035))) (node (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 129206509461699) (lf 8389501005)) (node (node (lf 6789122479188201341064) (lf 2080894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855784546461073558) (lf 46734814781461) (lf 140754200363224)) (node (lf 12819095703) (lf 4228341791) (lf 68725718605901) (lf 3522835)) (node (lf 26940786663461) (lf 116561924391109) (lf 195720318304292) (lf 3342661))) (node (node (node (lf 1243039678521843730) (lf 3219847) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 16040583343) (lf 14027432139) (lf 7449927759)) (node (node (lf 120407194837147) (lf 136351925076026) (lf 120407194837147) (lf 120407194837147)) (lf 101717040758936) (lf 52232641470535) (lf 140754468831420)) (node (lf 2617548835) (lf 140200551866527) (lf 995415378645057692) (lf 3391773)) (node (lf 8560118005452542083208) (lf 127007486189767) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 47832446984211) (lf 1245208) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 7449731147) (lf 140203773452463)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 136903762043081) (lf 17249059068)) (node (lf 1351717) (lf 1441185969645944864) (lf 69825364451407) (lf 3457321)) (node (lf 129205167055019) (lf 1477224663142137864) (lf 61030076801099) (lf 3440987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22aa496c10f0055 0xb1c359492f858e 0x24c60d685e68d67 0x187a499c08f09e5) (w 0x213a49ac397072a 0x1a8c356884310e2 0x24e638a8866926f 0x1ccc017493b8d9a)) (q (w 0x1c2442f8732927b 0x67c49fc005005e 0x10f41cf4941833a 0x13ba1ebc3d71287) (w 0xd34375494587c2 0x24c63528930928f 0xaa4a4c4410a4d 0x172a4a5c6490c8e))) (q (q (w 0x213c355494d9042 0x1e4a4a8c71d129f 0xa7c427895390e2 0x217439249558d62) (w 0x255e00280230e0a 0x25662da84430c49 0x1732382c7050009 0x1c2c393495b8caa)) (q (w 0x1cce39987278046 0x1be24aec43b0055 0x96c0be495f8dfa 0x8c4232802a92c3) (w 0x252a4b1c6210c4e 0x15540154965865e 0x253638e894c92cf 0x124b4c71d0fc5)))) (q (q (q (w 0x16bc353496b8e12 0x25a64b487ee92db 0xa824b7c199053d 0x1c5c40d497180f2) (w 0x25d642b85bd12e7 0x14a24bbc3a70b79 0x474189497981da 0x25f61af86fa92f7)) (q (w 0x1e644bfc83d104d 0x20403f89409303 0x205c43288509307 0xd7c1ae8036930b) (w 0x26260f88314930f 0x1b724c5c3050a51 0x21c43bd498d88ca 0xda3bdc1c51042))) (q (q (w 0x21c4415498f84be 0x167c31986009057 0x69c2f785e69323 0x167c31586029327) (w 0x265e1008626932b 0x263a4ccc491006d 0x8dc0f6499b8922 0x267e27d84f0933b)) (q (w 0x1c2c38485a10009 0x2636231898c9343 0x158c231846f0c49 0x16742df49a3823a) (w 0x269e1d585c0934b 0x1e224d4c8711041 0x13ca3c4c75d1062 0xf3c27049ab89f2))))) (q (q (q (q (w 0x1f122bcc4b10af2 0xf842f347c5909a 0x26be42a8874935b 0x12142e549b18fe6) (w 0x1f4a4d9c3cf09c2 0xf844d547d38e32 0x1c7442786b49357 0x1e7e38e879e936b)) (q (w 0x17023bac84d0ee9 0x14dc36849b78b3a 0x214c42a88389373 0x172c4d4884e9377) (w 0x26fe438886e937b 0x1ad437589c1909e 0x271643287e49387 0x20f43f449c78f9a))) (q (q (w 0x1c643f5481b9036 0x27264e086ae8fd7 0x1baa4e5c8510d5d 0x1bb24e6c71d10de) (w 0x13ec36149cf8ad6 0x274e27d86c493a3 0x14dc38988630da1 0x275e432886293ab)) (q (w 0x1ad436889d990a2 0x1c7443786e893b7 0x277e220852e93bb 0x1b423bfc7170efd) (w 0x25fc2e649e18642 0x20d434a49e390ae 0x1bb24f2c86f0e3a 0x1ba24f3c71d10de)))) (q (q (q (w 0x120c37449e98cc6 0x270437649eb89c2 0x18e44d249c18d5e 0x1d6642f875893db) (w 0xdf4298831b0dc1 0x1bb424286ea93df 0x1c5442986ac93e3 0x1eba4fac7af13e7)) (q (w 0x1d5a4fbc85310aa 0x1c54429475790ba 0x27ee43887aa93f3 0xed426949fd8f26) (w 0x28064d4880693ff 0x1d4a501c9af0dd5 0x219440b47539022 0x281e4e486e8940b))) (q (q (w 0x164a23dc47b0dd1 0x1c544054a098a6e 0x28363f385991417 0x201a507c25b006d) (w 0x284e3748a11937e 0x25444374a158b26 0x285e1f085e292a3 0x1bb250cc67d0de9)) (q (w 0xd6c1894a1b8ae2 0x6b42f24a1d8512 0x167432e85cc943f 0x288e2ce85ce9443) (w 0x1974512c59d0b95 0x28a64df8814944f 0x1ba23bec8550ef9 0x1c6c3c04a2b8cda)))))) (q (q (q (q (q (w 0x28b607683188f03 0xfb2517c6390d99 0x21944044a318726 0x28342644a338fca) (w 0x28d616086c2941b 0x188251bc0ed0a5d 0x21c43e54a398d4a 0x12842cb4a3b9042)) (q (w 0xbc388873a947b 0x11ee23c847a8e23 0x172a39dc32105e9 0x29062d28a3f8796) (w 0x1fba521c9a91029 0x21543f94a4590e2 0x291e4d884e08fe7 0x15c4524c3470dd9))) (q (q (w 0x1a5e31486969497 0x2182526c5030d89 0x29463668a4f937e 0x2142529c3470dd5) (w 0xd3450d4a55938a 0x29662b3859294af 0x1f4252dc18f0bd5 0x254437647d1907a)) (q (w 0x297e42886aa94bb 0x131c3f28a618e26 0x1f960d282ba898f 0x269a531c9850d55) (w 0xf7c2f14a658d3a 0x259e2ab896694cf 0x13dc026855701dd 0xef2534c52f0a4e)))) (q (q (q (w 0x11ac1db4a6b88d6 0x29b60d681e0876f 0xcca537c04f0131 0xef2199c335004a) (w 0x1f5a19ac39508c2 0x10944ab47d790ba 0x34406b8a718856 0x79c0f5851d0a36)) (q (w 0x16f440d84c294e7 0x2984431481b8756 0x18b453ac6cd14c3 0x16f449d881894ef) (w 0x131253dc3ab14f3 0x1b3253ec8590fd6 0xf2c2704a7f8c66 0x1c1638387049503))) (q (q (w 0x16f2383c3390621 0xeac2de4a8394c6 0x2a1e49d8852950b 0x178a392c7250045) (w 0xd141c04a898be2 0x113c2164a8b8296 0x20d2227c6090c06 0xf2c2508693129a)) (q (w 0x85c10883828c13 0x2a3603c84e6929b 0xdea547c3c109cd 0xba548c2170422) (w 0x2a4e0a887338e66 0x1c2e38583a712d5 0x16f2384c85f0e11 0x2a562cf896b8c56))))) (q (q (q (q (w 0xa7c54bca030f2d 0x1a8a54dc3471533 0x18cc3674a9d84fe 0x1e4c438874a953f) (w 0x18d41d685bc8e97 0x6642e746358b3e 0x14c41d084d88f27 0x2a8e2a186cc9543)) (q (w 0xcec1504aa58c66 0x1732554c079154f 0xf2c2e74aab8cce 0x2abe250869a955b) (w 0x2062558c4a10d25 0x6fc34a49399272 0x2ad613f82a09567 0x1ba254fc939153d))) (q (q (w 0x20642df4ab78ae2 0x2ada55cc8670e2a 0x199c2e54abb8cae 0x1c7440a85be957b) (w 0x1c6c3da4abf90de 0x1ed62dc86a68e37 0xdf2560c2d30d61 0x2b161a08ac382a6)) (q (w 0x14ba563c341139d 0x111c2934ac9888e 0x1c4c40b85be9597 0x28f240bc6af10a2) (w 0x2afc3744acd82a6 0x6cc2f34abf8cae 0x2b460d985ea959f 0x16fa49bc4a9126d)))) (q (q (q (w 0x12a42624ad394c6 0x2b5e18d86e295ab 0xaea531ca63134d 0x194c37a4ad985b2) (w 0x167c3158abe95b7 0x2b762a88526957f 0x1ba256fc3c10835 0x5c43534ae18cae)) (q (w 0x2b962b3859095c7 0x12a42614ae78942 0x2bae1d584c295d3 0x1392576c2730d29) (w 0x29144274aef80f2 0x2bce0a9859295e3 0x1fbc38e88070b25 0x2bd603c815309ca))) (q (q (w 0x214a57bc273038d 0x25a426148539416 0x12a41e583ab09c2 0x1fc4432884492d3) (w 0x1c00485b89417 0x1c7442186a295f3 0x1fdc408879a95f7 0x2abc38c883e95fb)) (q (w 0x16740ce85cc8e33 0x1c744378a4895ff 0x2c0e2d7861e9603 0x130a53eca7d0d61) (w 0x2092582c8790fd6 0x2c2643a8b0790aa 0x21d43cbc8550f2d 0xd1c524829f1617))))))) (q (q (q (q (q (q (w 0x2c3e2508590961b 0x1b12588c1990b99 0x214c3554b1389fe 0x18a42de4b15961e) (w 0x1c5443a86e8962f 0x19743744715904a 0x2c6e4a886e89633 0x1a9a58ec6190631)) (q (w 0x194c37b4b1f95f2 0x1c6638c880e9643 0x20ec38b880d0b21 0xc6c31486de8e2f) (w 0x265e2db89969647 0x2c9632a85a50b95 0x1b44593c9d71011 0x197458d4b298b26))) (q (q (w 0x27ce4f988669657 0x1b34596ca4f0dd1 0x2cc652786d0965f 0x21bc38e8861145d) (w 0x2cce43888348e3b 0x2cd6349886f90de 0x218259bc69f0b99 0x18e45434b399352)) (q (w 0x1b3259dc6ad150f 0x201a389c71310c6 0x14c45174863948a 0x2cfe31c86d4967b) (w 0x110c4ac830f0a5d 0x2d0e03782a09683 0x2d1600480ed1591 0x203a5a3c17f0b81)))) (q (q (q (w 0x2d262cc880f9022 0xa82429c8530d69 0x28442c94b4b9616 0x21c44038af2969b) (w 0x54c2cc4b4f8fde 0x172a5a9c4a116a3 0x13843fa883d104e 0x214e4298b0e904f)) (q (w 0x1aaa4dec9bd0d55 0x1cd40174a87950e 0xa844c1829e8e6b 0x2c8e591837a96ab) (w 0x2bbc1a38afd0541 0x28925abc079058a 0xd043754b598796 0x1aac52a84c296b7))) (q (q (w 0xf2c25083fa94ab 0x2d7e41e883a96bb 0x2d8e43b8b618d32 0x2d9632b8b3515c1) (w 0x2d9e5138b090dd9 0x1a8c37489af108d 0x2da65af87b0935f 0x1a9a5a1cb4309e1)) (q (w 0x26d44104b6b8526 0x2db60268312936b 0x2dbe25083ab07f5 0x2a162ce86391509) (w 0x13da5b8c6730de9 0x2dce00483e70132 0x7825bac68f0701 0x18e43494b7785c2))))) (q (q (q (q (w 0x240268ac896f3 0xd1c16389c296f7 0x1e763db879c9387 0x25125bec6531449) (w 0x21543e74b7f89f2 0x2e0630e852e8f9f 0x1ba23a7c8550e9d 0x2e0e3fb881110f2)) (q (w 0x1b3240cc8551031 0xa243534ab99572 0x1a4c3898836970b 0x130c49d87e68e27) (w 0x1f9a5c3c3ab1277 0x18e45c347e790aa 0x2e26139869a970f 0x2b525c5c6fd0de9))) (q (q (w 0x18f42df4b8d814a 0x2e460bf89a4971f 0xeac1fd89c70985 0x2e5625083cb1727) (w 0x20c39b88310e91 0x1c0c37a4749805e 0x1a8c50584e0972f 0x172c52185bc9417)) (q (w 0x2e661ca84469487 0x2462398c85d0e61 0x2daa5cdc59d0b3e 0x4fc27b4b9d8016) (w 0x2e8627d84d4973f 0x2a725d1c4ab15d5 0x1a8a421c8711086 0xcec14f4845908a)))) (q (q (q (w 0x2e96161827f153b 0x237240dc59d1035 0x18b43494ba78642 0x13c25d4c4a10caa) (w 0xa41984bab811e 0x11dc2704bad804e 0x10825d7c56f0b2e 0xaa0e9c1d503a6)) (q (w 0x8120eac55b0ab2 0xd644cd4bb184b2 0x280e50188249767 0x13a2567c5b3159d) (w 0x2ed61e586ab15e2 0x2bbc1be89fb0fdd 0xd9a3f7c2c502a6 0x267a1b3c3690062))) (q (q (w 0x159c45a4369827e 0x27ee29885510b26 0x2ede088898d0055 0x2ee629485270462) (w 0x193a5ddc5510dc2 0xafa5dec027004a 0xd3417a4bbf8366 0x20942e64bc184fe)) (q (w 0x6b415b482590aa 0x1f0642e87c09787 0x192e32580290c99 0xc64188811112c5) (w 0x258e4eb88368c9b 0x17325e2c6950d9e 0x12c447b4bc78b3a 0x2f2e21f839e9793)))))) (q (q (q (q (q (w 0x1a4c410cb331041 0x2f1631c8bc49667 0x98c5e6c18f03b1 0x2db61488b6c979f) (w 0x2c6a5e8c2010621 0x7e418a4bd38ad6 0x2f5e33386e897ab 0x13fc3634bd98ad6)) (q (w 0x15c458d4bdb8be6 0x2f7632986fa9637 0x1b325efc6730df5 0x142c0634be18a6e) (w 0x163c34d4be3802e 0x5d40b9831097cb 0x5b60b6818a97cf 0x2fa6024810f00d5))) (q (q (w 0x1b1e2f9850b0d8d 0x2bba5f5c62b11f5 0x8e414f4bed8d42 0x21343de4bef8476) (w 0x28e651c83108f7b 0x2032384c7090009 0x2ada41dc83b107a 0x23da59ac4a1166a)) (q (w 0x1a742de4bf18a6e 0x15ec25884e097e7 0x8c401872c97eb 0x2fde2d785ea8e5b) (w 0xa7a5fcc5770dd9 0x8125fdc249048e 0x1cc40174bfd844a 0x2ffe0fc83108e63)))) (q (q (q (w 0x20ba416c8651059 0x1104249482f907a 0x16bc33a861e9803 0xfdc3494c038882) (w 0x301e43786ea980b 0x1892604c3e90bd5 0xa419b4c0b8882 0x303e08e8565181b)) (q (w 0x9da608c2891785 0x6142df4c13843e 0x17a260ac69f0502 0xa840c786a1151e) (w 0x11845cc4a8f854a 0x2676105899c9733 0x264a0b6c22102d9 0xb745f149938b66))) (q (q (w 0x2efe1458bbe97c7 0x2902363c2dd0d8d 0x14458f4a418caa 0x290e2ce8a42963f) (w 0x1255cc6391571 0x1c3c002470d8e1a 0x1c3e3958022800b 0x8a394c7290045)) (q (w 0x1cdc01740238e5e 0xbe39c802e8e57 0x112397c73f0089 0x1d8408540458e7a) (w 0x42e3af810a8e6f 0x4d239cc7630269 0x1e3c10e41358eca 0x92e3c8824a843b))))) (q (q (q (q (w 0x11721c8c7b90721 0x2124351445d8fc2 0x1cfe42386a28e7b 0x872351c84b0d45) (w 0x20f4125421d907a 0x1d7e40887f68497 0x1cda3b0c8111001 0x204439c47379022)) (q (w 0xe4640883908e73 0x1d5222ec81108b9 0x1edc3d147558f6e 0x1cbe3db872e8ec7) (w 0x1fea09ac7b70269 0x21943d0476590e2 0x1e4643287fc8f1f 0x42a022c8650089))) (q (q (w 0x2194422410b90ca 0x1cfe42a873e8f43 0x1e0a3b8c85d0ee1 0x217c3b4478390ba) (w 0x1e1642f87848ed3 0x1c8a3d1c85f0fb1 0x21343a14723909a 0x1d1e42687468e87)) (q (w 0x1c323b5c84d0ed5 0x20c43ee470d909a 0x1c3e418870e8f6f 0x1f1a395c8310e55) (w 0x200c01747b99006 0x1de63d48778805f 0x1e323b7c7a90edd 0x1ea4002478d8f52)))) (q (q (q (w 0x8e3d48022800b 0x2692126c24d1825 0x27f41bd47a98306 0xcec1618199053e) (w 0xb3c1c147c784fe 0x89431347d982a6 0x110c1cf47dd8c3e 0xa2c146800c8fc3)) (q (w 0xcec161837a8fef 0x1ff62838baa8ff7 0x1414400c5ed0d89 0x204616d88aa9007) (w 0x1f74328483190fe 0xe541d9883d8c3e 0x211e29b88b4908b 0x212626b811b09a5))) (q (q (w 0x212e424856309a5 0x189a426c5b70019 0x21560058179088a 0x217644580791191) (w 0x217e16782c31101 0x217c44b82c510f9 0x21962d885e290bf 0x1a9a438c3b50831)) (q (w 0xd343764c138b6a 0x30662cf85bc982f 0x16f260dca491181 0x249260ecb9b0c66) (w 0x19543004c1f9832 0x308e31989249843 0xd043764c1f983e 0x2aaa60dcc1b184b)))))))) (q (q (q (q (q (q (q (w 0x1f741014aab8b4a 0x6c42f54c278c4e 0x30ae31988cc9853 0xbd2274c07909d1) (w 0x1cca616c8dd0676 0x1932617c49f0932 0x7cc3114c318402 0x30ce13f829e83e7)) (q (w 0x30d64868567122d 0x30d42b585711205 0x225416588aa986b 0x225261cc6ad186f) (w 0x1e8c2174c3b85a2 0x1d6449e4c3d927a 0x22d42b388b2987f 0x310e2ce87a09883))) (q (q (w 0x10bc622c70d0fb5 0x31261d684c2988f 0x143e44c4b8a82 0x313e23e83d3189b) (w 0x313a628c8731849 0x1ea2629c59d0b46 0x1f6c394842f0c6e 0x1e84142870d189e)) (q (w 0x314e502847d18a6 0x24f43d085a30e11 0x1ba41a782ed08fe 0x13843af88790dda) (w 0x35406880d718a6 0x146c1d583ad074e 0x27143c884c30a3a 0x22cc29984ab18a2)))) (q (q (q (w 0x22fc4588895116a 0xb6c3604c51986a 0x18de31b821c98ab 0x49402080f701b1) (w 0x316661f80d898af 0x180a628cc511159 0x316e3b2882b14e6 0x314a628c6f918a1)) (q (w 0xeb41d380ff0076 0x139428d85930756 0x203c2618ad509c2 0x21e43f387f30f22) (w 0x1bb4299887510e6 0x22d425488bf112a 0x31764588c351166 0x11341d58c531129))) (q (q (w 0x164c07f803b0716 0x14cc262851b0986 0x31744564c5f8f22 0x20c457f83d298bb) (w 0x1d0436187c10e0a 0x21fc02e88af0a16 0x29407f83ab074e 0x29626284c30076)) (q (w 0x167c45b86731171 0x60c31b4c618b3a 0x1f6c394842f04ca 0xbbc384870d127a) (w 0x112c351828505d6 0x146c06880d70716 0x1fa43f587650a3a 0x11dc09280a50fc6))))) (q (q (q (q (w 0x138427285910b26 0x12a43f888091046 0x2d3c02e40a58a66 0x1c14629874109c2) (w 0xeac1d683a701a2 0x147428d8285050e 0x1e443d084c50986 0x194c63080a5138a)) (q (w 0x14cc44a88bd1716 0x29645988b50952 0x167c47c867311f5 0x29445842658b3a) (w 0x1f1e13987c6814b 0x203c2708c5f09c9 0x213c42c89c5148a 0x22ec45a86ab10a2))) (q (q (w 0x29445888b30952 0x19cc46e40a59882 0x2d3e2ce859f11b6 0x314e16d850b0d85) (w 0xce462e80a51159 0x17b435f40a598a2 0x234262ec50518a3 0x1042914c5f8676)) (q (w 0x120c121873498c3 0x35406b8aed0e1a 0xc6c31482f505e6 0x255a631c6e10dba) (w 0x544104844b01ae 0x75428d85910a3a 0x1384631853113f6 0x1e3c3c88b5f101e)))) (q (q (q (w 0x21cc43b88790fe6 0x168c1a08a1b10ea 0x27ee258869f0b42 0x164c22981090e49) (w 0xe0418e82670e62 0x54c2cb8baf06fa 0xae4160883100ee 0x9f413f806f1156)) (q (w 0x1cfc407871b09ca 0x21d443c887b0fe6 0x22f44fd83411436 0x2ebe25888bf112a) (w 0x1424631c2db0d85 0x9cc5f2837e98cb 0x1b8436e831b0c52 0x79c31b4be58a62))) (q (q (w 0x18de0c1831d04da 0xf0c45b8c5d115d 0x2d7c5f24c67879a 0x1ca431b842e98d3) (w 0x147423e844b01a2 0x1f6c634851b0b22 0xa141438c670e1a 0x1e44407871b09c2)) (q (w 0x21e443d87f30e7e 0x27ec43a887310ee 0x12c445f88951436 0x22d45d788bd0672) (w 0x1c3231bcc351166 0xbb439a85230716 0x1bb4241812f069e 0xa1414384e109ca)))))) (q (q (q (q (q (w 0x1e443d08a45137e 0x1aac5e98851109e 0x22ec45a84b113f6 0x22cc61a88bf112a) (w 0xb940528637117a 0x9a61348698814b 0x26ba176c49107d5 0xa8231bc5a50cce)) (q (w 0x1c6c43d49af869a 0x2ebe4318b0e93f7 0x2c3a5e9c11d0abd 0x1642633c65d1426) (w 0x28cc2614c69901e 0x31b625088ec98d7 0x1f62637c2730d31 0x1f043dd4c7184e6))) (q (q (w 0x31d604782b898e7 0x164263bc27306f5 0x31e629a849b8936 0x31ee0cb8193127d) (w 0x16ac25bc4b70f41 0x31fe27e8baa98fb 0x1a4a640c4fb0d7d 0x2d92641c4a10cae)) (q (w 0x1ab25b2c62b0942 0xe1c1ea4c859876 0x322625088ae990f 0x22ec1a082d11381) (w 0x322e13983809383 0x323627d86c30582 0xc6c36f8629155d 0x314445782730ff6)))) (q (q (q (w 0x323e6198199116e 0xb0464681531062 0x1c6c4e084fb0d86 0x21dc43d879716be) (w 0x15ac1a086ed10ea 0x22fc44a88bd116a 0x1bc4cf40a5814a 0x12ac2998aea9383)) (q (w 0x126e2a0849a95d7 0x323625684af0e09 0x17023a8c7d10ea1 0x1c9a648c69d097e) (w 0x311a649c5450a82 0x16441d680d708ea 0x168c2cf851d0a36 0x1e4440784c30b42))) (q (q (w 0x21cc43c87e70e7e 0x309429984ab10ea 0x9bc10e4c478ad6 0x1c1439281830c7a) (w 0xeb417780d105d6 0x1e44261851d074e 0x21d443988770fce 0xa1c14285330956)) (q (w 0x9be1d588ae843b 0x15ac623821d1849 0x22fc44a88b1116a 0x2eec36e40a5814a) (w 0x252c36f421d8aa2 0x1b845dc86dc9777 0x18ec24f86929773 0x325600883fe988f))))) (q (q (q (q (w 0x1cfa64bc1510b25 0x151464b4c998952 0x326e0a5837c992f 0x188264ec4a909c9) (w 0x252c64fc5b703ee 0x12341cc8447001a 0x23404480ef0a5e 0x328628184f109de)) (q (w 0x3142651c4ff0841 0x167c4834ca58a16 0x36c3c481ee994f 0x32a627f8c508f13) (w 0x130a655c47b0b21 0x13221d2c4ad074a 0x24f43928c93075a 0x91c0e24cad8e62))) (q (q (w 0x29942614caf847a 0x18f46494a658756 0x28144e28a650b86 0xfa401b4a658756) (w 0x32ce1e08a249963 0x2432631c50318c5 0x1e545a14cb58952 0x32e60b98202996f)) (q (w 0x1c343928c930749 0x32ee398893d0e6a 0x1c2265ec5711631 0x3272256c4ad095e) (w 0x168c4d04cbf8ae2 0x1704142870a9343 0x24f2385c9a115f6 0xe943844cc18f46)))) (q (q (q (w 0x2ad445543a58e4a 0x1404278806f011e 0x1c2a661c8af156b 0xc7465680571922) (w 0x21fc0a9837d063e 0x32bc49e8a651986 0x1c2e4a989c5140a 0xe9c39280590e11)) (q (w 0x12b453e84c3075a 0x2996398893d1926 0xeac648c3c107f5 0x2ad404788af09ee) (w 0x32b60a9887e956b 0x30cc2c688ab156a 0x299413382470702 0x30ec38581810306))) (q (q (w 0x286c24285771166 0x26fc38d86eb0dda 0x27143bf87d112a6 0x214442b884f10b6) (w 0x1c2e44a83410d56 0x2d2a55ac05b0159 0x194c13f894700de 0x140c65088ab09e2)) (q (w 0x155c2aa82e518c6 0x22e25a5cbb912ce 0x32be3248ca18cae 0x3144661c65d116d) (w 0x203c2cc8c8909fe 0x1b7c18d837d0f66 0x322c3d589cd195e 0x259c5a5887f02a6))))))) (q (q (q (q (q (q (w 0x15c44598bb90a62 0x140c64788aa8f57 0x167c45c4b4b98c6 0x9cc5918aec98a3) (w 0x22dc0c78bf69647 0x2afc32e81c51172 0x164255fc65304e6 0xc7c0a58be5185e)) (q (w 0x9cc332837b0702 0xf045918abf0306 0x203c3f9877d09c2 0x2d7c43d871b10f2) (w 0x1eac376887510ee 0x27bc2c94abf8952 0x22cc5a5887f02a6 0x2d7c407871b157e))) (q (q (w 0x21dc43c887b0f2e 0x1eae3d586ed10ea 0x1b745d682310c9d 0x2f9426149ef8dc2) (w 0xeac3f38b5f0e36 0x22bc43a887710f6 0x22cc28584a91436 0x21fc4558c630d86)) (q (w 0x1eac16082cf0586 0x225438588bb0682 0x874458470b917a 0x29445f88bd0e16) (w 0x1cc41d2893c814b 0x1c2e2ba8caa874b 0x1eae2c18a471455 0x27aa55fc48309c1)))) (q (q (q (w 0x140c5d549eb8b06 0x2d2e3ab87249647 0x2f9625a804109c9 0x1392631c4970b2d) (w 0x1b3a25ac03b096a 0x203c2c94c8b9272 0x14243614c8f90d6 0x125c1e383fc9957)) (q (w 0x4ac02080da892f 0x4ae52786ec8083 0x1c9a5f8c54317e1 0xd3c657c93d0c86) (w 0x331e2a18b3a998b 0x32ba664c54313c1 0x332e2ba85770cca 0x140c455827f196d))) (q (q (w 0xc845614ccd9646 0x22cc666887f1587 0x275c4df871b1436 0xd04664886110da) (w 0x30ec663ccc71176 0x286c59188b29993 0x33464eb89e0999f 0xd046678cd390e6)) (q (w 0x333e43f88bb0a86 0x1b3419183251995 0xb0c4554ccb8da2 0x33246638895199e) (w 0x331e44a8cc7059e 0x2d0a4aac19912a9 0xd34357884f12a6 0x31fc4558c3704fe))))) (q (q (q (q (w 0x2d0e2b888b309fa 0x332619186450d9d 0x2d0c6124ccf8e4e 0x21fc45d8cc71162) (w 0x15d42bb8cc49687 0x2dfc00888ae998b 0x19bc12388b7038e 0x1bac6578cd5847a)) (q (w 0x1b341918325198a 0x1dfc42889d70da2 0x225416a86af10ae 0x15c445985750aee) (w 0xd3c667893c995f 0x333e16a8cd4998b 0xbcc17b828701b5 0x1c9c19186cf041e))) (q (q (w 0x1bac667893d0eb2 0x32bc2a38549198a 0x15dc2ba85711166 0x21443c789d70a2a) (w 0xb5435788570efe 0x22c45a18c25112a 0x22ec05288bf198e 0x2d0e35588ba85ab)) (q (w 0xb5616a887513f2 0x22cc4eb8a351999 0x305c4a38a571996 0x319428488ab069a) (w 0x2b0a51accc71162 0x9fc4d74c178682 0x305e1608c16935f 0x15c445984fb0d86)))) (q (q (q (w 0x2784436871b184a 0x331c4588a3510fe 0x2a43a883fa946b 0xe84201887f115e) (w 0x1541e082c1015e 0x13bc36184d300de 0x13ec4cf8c811742 0x15c42c585891166)) (q (w 0x28d461287518a62 0x22fc66388b105aa 0xd3c49e4a35814a 0x19941344caf86a2) (w 0x2f9402f42698942 0x1dc0a48135014e 0x1d0c6578269127a 0x125c66487270e52))) (q (q (w 0x141445988af0022 0x21fc60b86c309f6 0x17e38d88b118ca 0xb0415080410e75) (w 0x1c943ab86c304fe 0x29e1a685490a8e 0xc8c367820f05e5 0x21fc28480a68293)) (q (w 0x29e13f834d0292 0x16ac33584270c01 0x1c1449e86cb03de 0x6440ca82f505f6) (w 0x30cc03a80710082 0x1e0c05382c90542 0x52439387250eae 0x17c455827f069a)))))) (q (q (q (q (q (w 0x33442a385490ea2 0x275c3c7882d16be 0x1d3c3cb87cf0fe6 0x21d4439887710f6) (w 0x225428a82d5146a 0x29445f8cc71162 0x334c56388b480bf 0x22fc02f88b50a6e)) (q (w 0x794310405f814a 0x29e649893c814b 0x441fe8c8707fd 0x83e08784d883df) (w 0x9a6087804900cd 0x17aa16ac1af056d 0x114c2c94323836a 0x9a4296434d8b2e))) (q (q (w 0xff46438c94884f 0x125e068851c88a7 0xa2c39dc5b70d4d 0x127431786928e87) (w 0x2c3c08185968ea3 0x14e424b4a358942 0x2b1e14686a6892f 0x3260bc49f0b21)) (q (w 0x9a42944c8787ce 0xee2662cba1195f 0x1a52663c3930806 0x12242524ccb8c7a) (w 0x333e2ce873e999b 0x2512668c765100d 0x1b5c293494589fe 0xf4a66ac61f19a7)))) (q (q (q (w 0x142c400438f871e 0x23c28180c69003 0x33663e183d099af 0x285a66dc0910571) (w 0x12a42704cdd8bda 0x31c08a815699bf 0x29143e54ce1818a 0x339625984e099c7)) (q (w 0x1352673c4a11135 0x13f426a4ce98aa2 0x33b627c84d299d7 0x1a4a1e1c3c319c9) (w 0x166222cc49f08b2 0xfea672c5910252 0x1c6c4094ce399c6 0xcf419f893e99df))) (q (q (w 0x33ce391872899e3 0x136267ac3cb07f5 0x33e62948cf784d2 0x33ee1ca84610771) (w 0x64c2e64cfd89a6 0x1c0402f41938b52 0x34062808baa99ff 0x340e16781530701)) (q (w 0x30bc393863b0d35 0x34163328663127a 0x65c4188801116d 0x1c8400a81c7032a) (w 0x1a6424f8c2f0e4e 0x21d43be88af1a0a 0x340c43f887716be 0x52c1bd831d063e))))) (q (q (q (q (w 0x1c6c44a82730702 0x6561a086ed10f6 0x198c49e863b0e4d 0x128455786990cca) (w 0xc7c18e814b032a 0x2254139837b0702 0x21ec38d887716be 0x1ce20cac3410dda)) (q (w 0x1c140a580d300fa 0xebc45987bb0e62 0x34e45784bb0ffa 0xc7c067828705e9) (w 0x12640cb8c2f18f6 0x1c14143873e8e43 0xdfc18f8725191a 0x34c45887210296))) (q (q (w 0x18f424c89b7070e 0x2bb434c81c1032e 0x2d9c2ce8c471442 0x200445b865d0326) (w 0x2c1c40c8879115e 0x2d7c439878f10ea 0x1c6c681887f10ee 0xd0413986ed10f6)) (q (w 0x34e16188ab0582 0x16541bf853115ad 0xa1c04184e48e43 0xbcc45987470d42) (w 0x52c1ba8cd70e6a 0x18840f287210286 0x198c45c88b70b5e 0x194c33286570cba)))) (q (q (q (w 0x7455786990c52 0x22ac06983f50942 0x21fc0ca82c10586 0x2d7c407871b1a06) (w 0x21e443d87f30f1e 0x1bb443a887310ee 0x20e44a82730682 0x1bac43a8b07144d)) (q (w 0xf041f088b70cba 0x114a069c4ff09de 0x340c00887af0f9e 0x1884115827a832b) (w 0xdc0bc817504c2 0x13c4027808d001a 0x21fc591850306ce 0x1a9c2208443032a))) (q (q (w 0x22dc3e485af19aa 0x195c32e87111172 0x9cc45f86530cca 0x65625088951166) (w 0x12840ca8b630dd5 0x22d445980d3115e 0x15ac2bb85750ae2 0x33fc1a082730106)) (q (w 0x225402f82e5117a 0x2acc4d24083917e 0x3272069ca210c72 0x6563f987e7171a) (w 0x1b4216ac28b05a9 0x1b321bac549064a 0xdd439285470c7e 0x1bfc02f43759992))))))))) (q (q (q (q (q (q (q (q (w 0x138202fc0830d92 0xf2c041c5cb0d3a 0x1c8632b86ea88a7 0x1baa39cc3ab1529) (w 0xd3e1a787478cca 0x1cf23fecb5f0d25 0x167c39f49b792e6 0x28a45704ab390ea)) (q (w 0x1fcc2294a29952a 0x1fac3514453960e 0x1d8e3b1886c8d47 0x2b5e43087650a35) (w 0x14725b1c04700cd 0xe842694b678956 0x33261da8cec971b 0x256a613c6a5184d))) (q (q (w 0xb640ef495b8b4a 0x9141514cd5835a 0x4cc49e4cd78542 0x32683c4811a0b) (w 0x342e2d88d098b66 0x1bea686c13b0131 0x208434a4d0f8cfa 0x18e4122823b1442)) (q (w 0x84c3934d118cba 0x1b3c6888d070212 0x26fc43486eb0d9a 0xfdc2de881512e6) (w 0x18e43498695093a 0x341a1fbc65d0b3a 0x4246888d138e4e 0x1b3c37582170752)))) (q (q (q (w 0x26fc4d285bd0d9a 0x20dc41a881913ae 0x19742ce86391072 0x30142de43f787ee) (w 0x21d443b881916be 0x167431c83f70dd2 0x1db40c243f78cba 0x115c0848c058e5a)) (q (w 0x1b34367821702be 0x26942de8a2101a6 0x206458389d716be 0x18e443a887310ee) (w 0xf42069c65d0b3a 0x345624083870ae2 0x25cc43485890d99 0x1c443e48d150b7a))) (q (q (w 0x4cc2ce86390d26 0x12041fb86eb1a22 0x4ce32e80d30dd2 0x115c08482171a25) (w 0x26942de86cd0d9e 0x20e441b881913ae 0x1ba42ce86390266 0x197406986eb1a22)) (q (w 0x1b3c1b786948267 0x208c58389d71072 0x34c37581330b96 0x34e31c859d0cba) (w 0xeba099c9b70b79 0xd6c18843f7889a 0xca40a68382936f 0x344e50288369a23))))) (q (q (q (q (w 0x167c32b85bd15da 0x345e147800c9a2b 0x2e362cd8b8d0b79 0x8fe11f816503d9) (w 0x1a4c68cc9bb0d59 0x347619087c69a37 0x347e18982230631 0x1e52690c113062d)) (q (w 0x15bc2744d238f42 0x219c40c85bc89d3 0x349e1c983f29a4b 0xaa694c0e50a59) (w 0x11b436e4d2b88da 0xcb419781d50056 0xf341e7893e9a5b 0x2ac1b982a49a5f))) (q (q (w 0x1dfc3aa879d038e 0x4454687f50ff2 0x1fe60cc80790796 0x2a3632283270da9) (w 0xd92677ccef06f9 0x2bec4304d31827a 0x34d62f986c49a67 0x34de435880f15e5)) (q (w 0x17aa69cc5ed07d5 0x333421042b18562 0x9cc3fd4ccd883a 0x34ee5af8aae8ff7) (w 0x1b0a69ec2730389 0x35062818d3f85ba 0x32346a1c7670309 0x1ebc4fc8ac09a8b)))) (q (q (q (w 0x2fa560c15306fa 0xd1c14f4d478286 0x352e0ff86209a93 0x1b3a6a6c4a10b31) (w 0x2fec34a4d4f8642 0xc0c1014d5184d6 0x198c2ba86e89aa7 0x355e28084f09aab)) (q (w 0x3566084810515a9 0xdf408180ff15a9 0x4041bd40ff9ab2 0xd445fc4d5b8702) (w 0x278e4f186ac86a3 0x1a9a5fccafb109d 0x254c1514d5d8b36 0x358604084e49abf))) (q (q (w 0x10b23cec79d0545 0x152c3664d638712 0x1e9638787a49acb 0x147419c80cb0625) (w 0x13626b3c56b0dda 0x2bc42734d698aa2 0xd5403a82a095e3 0x35ae22b86cc80eb)) (q (w 0xd5415081310dd9 0xd560db85ea8263 0x2bba6b6c56f18c5 0x27643594d6f8ace) (w 0x35c61d3870c93b3 0xdf26b9c5ef0d89 0xc5a4fbc6af13ee 0xd7418c4d75840a)))))) (q (q (q (q (q (w 0x97c1b64d7783fe 0x35ee24085ca9af3 0xc62679ccf30025 0x6ac2f44d7d83fe) (w 0x36061ae83109aff 0x9cc6c1c4a10d31 0x361e29d86d09b0b 0x2a3e3cb87f3151d)) (q (w 0x1e826c4c6910705 0xdea6c5c283095e 0x1eb26c6c2450472 0xdec3678d8f93ae) (w 0x364e12e81b89b23 0x1bea6cac25b0371 0x94413b4d9786b6 0x366e33c86fa9b33))) (q (q (w 0x2ba266ac5ef19a9 0x159c2724d9d8a86 0x15ec3764d9f8962 0x368e1a587329b43) (w 0x13926d2c26b185d 0x199c3754da78af6 0x369e2588da69b53 0x36ae13681830389)) (q (w 0x4d606a833f0269 0x36b6258856709c1 0x15ec5704daf8796 0x36ce09d809a9b63) (w 0x36d632283270d9d 0x352a6dbc18f1b55 0x2a26a5c5af0cee 0x6044ab4db980f2)))) (q (q (q (w 0x12042724dbb8306 0x15c42c84dbd89ce 0x16141a586ee9b7f 0x34ee69d87b09b83) (w 0x370e2d786730bd5 0x3ba682c4791a09 0xb4c5604dc58222 0x371e11482769583)) (q (w 0x1aaa6a9c2231aa5 0x141c0334dc997f2 0x37226e5c4d309b2 0x15ec3744dc98b3e) (w 0x1ff63fe88569b9b 0x19a6e7c46d0771 0x44c18a4dd18232 0xc6c1c14dd3823a))) (q (q (w 0x9c43994dd58dc6 0x77435e81d89baf 0xede20783b69bb3 0x22dc45587c71159) (w 0x195445c4ddb912a 0x127c2a08dbe9bbb 0x10bc3db875c9bbf 0x1ab44c28a948f6f)) (q (w 0x362c140870c9bc3 0x1b442c589f69bc7 0x5c67f458b93e6 0x6ac2f249f3818e) (w 0x4b407e8c5899ff 0x1e8207ec5230a36 0x1c344d080d9050a 0x1cac39a893d0eba))))) (q (q (q (q (w 0x4b401e80f90492 0x146c5b386ed08fe 0x474015472b8f22 0x13ec269475d88de) (w 0x1ab44dd869498b3 0x1d8443c4de584e6 0x26a452280829bcf 0x8ee11d87468107)) (q (w 0xd743a3c67b0df5 0x37ae148800c9bd3 0x25843264ded851e 0x19362db860d045e) (w 0x1ba4270848307a5 0x1c4441944838ae2 0xaec6ca82b89067 0x3656315860092c3))) (q (q (w 0x6826f7c2d90d81 0x2826f8c02f0eee 0x37ce06480c7008e 0x1a9a4f4c9bf13d1) (w 0x2f9c0db4df5809e 0x37e61cb8dce9bef 0x29ea6fdc3970771 0x344c2de4a7b8a86)) (q (w 0x37f625083ab0d26 0x20dc6ffc9d714fd 0x14b2700cba90a86 0xe5c1de4e0381da) (w 0x2d360a98b4c9c0b 0x172a703ca451b59 0x18b449d4e09960e 0x382e31c8a789277)))) (q (q (q (w 0x16fa706c9851719 0x3b418b4e0f8c66 0x1aac4c285c09c23 0xafc0e882b89c27) (w 0x1b8c18d837a83a3 0xdea70ac6290d1a 0xe6c1f64e17842a 0x36266c485969c33)) (q (w 0x2aba70dc62b15a5 0x9cc1c1437986f2 0x387e22185269c3b 0x2d6a710c34712e1) (w 0x12143494e238cae 0x26fc4f5447988f2 0x121455f49eb948a 0x1dc2c284e4957f))) (q (q (w 0x19941a986ea9c4b 0x38a602a80be9c4f 0x1a52715c4a914a9 0x375a320c64104e2) (w 0xb6c3624dd784d6 0xca42a686d09c5b 0x1bb409784e48a9b 0x40e081837c825f)) (q (w 0x2922717c39907d9 0x5ac0c54e318ad6 0x1a9a0b5c1e303c2 0x6644124e33861e) (w 0x195c6038aec904b 0x66450185cc980f 0x1c92501c3470b3a 0xb443564e358c7a))))))) (q (q (q (q (q (q (w 0x38e629b8a7e9c6f 0x5f271dc56b0dd1 0xd2c3764e3d831a 0x318a720c5771c7f) (w 0x11542cc4c638aea 0x86c1c14e4388b6 0x16ec5574e45842a 0x1f3c5af81c9192a)) (q (w 0x165c405880d0efa 0xb3c0a982730942 0x2fcc2614e478022 0x392658486ee97e7) (w 0x16f2725c00900cd 0x3936428859d140a 0x19bc3758245178d 0x386e2cf8e1a9c9f))) (q (q (w 0x19c2728c62b0d29 0x57c2df46719066 0x150c70548338b46 0x1e0469e4e538756) (w 0xf3c2744781903e 0x69415b44e98e62 0x27145028bf2903f 0x395603784f697e7)) (q (w 0x135272bc2010c41 0x1e941954e598a0e 0x396e5af8b888f4b 0x20a253dc59d14f5) (w 0x5d40db479d8f3a 0x85c10981c49053 0x3976023899e838b 0x19840534e5f9742)))) (q (q (q (w 0x39860038066814f 0x398e144835b056d 0x36fa732c9c515d1 0x52c5494e679422) (w 0x2a43aa87ec9527 0x1fb60268db28eab 0x230a533ca67006d 0x12242104db3970e)) (q (w 0x1346864e69883a 0x354e0bc8d529a1b 0x32e2735c48d1c5d 0xa244db4cb984aa) (w 0xfde1c483f6936f 0x2af2614c5b31851 0xe2c6274abd8b4a 0x36562cf8d94989f))) (q (q (w 0x211242ac6a510a9 0xb0c3fc4845872e 0x378e34f8de28ff3 0x15762ae80270ac1) (w 0x158634080350d05 0x3882340c5fb1839 0x18ac68a4683858a 0x345612e8036983b)) (q (w 0x1a12710c13f1335 0x338c5404e6d84be 0x12a41e583ab0942 0x39c633d86f69cdf) (w 0x39c2739c6790de9 0x5cc0dc4e7186c2 0xcda73ac2d90632 0x5c0624e778232))))) (q (q (q (q (w 0x39e60ab8159022a 0x13c273dc1a9056d 0x11ac2b24e7d811a 0xcd429785270226) (w 0x121c22f84a49cff 0x44c234856488bf 0x121e22f852f0a4e 0x382a6eecddd116d)) (q (w 0x3a0e47c8e818b3a 0x189a742c59d0b79 0x289445b4e8784ae 0x3a2e54288ae9d13) (w 0x23aa746c8b1116e 0xcec5614e8f96de 0x21fc4568e91858a 0x388437a4e939156))) (q (q (w 0x1340774e958df2 0x21b438d8e929d2f 0x3a6e01285649d33 0x14bc293811301dd) (w 0x3a7e09f83649d3b 0x3a8645683211bb5 0x12a4699cd330d99 0x16742a186391d47)) (q (w 0x3a9e23184469d4b 0x3aa6456827f1155 0x290a40dc4a91035 0x3ab61d58eab8796) (w 0x280a757cc251159 0x163439b4eb18cce 0x35c02c8497064a 0x12b4384899d085a)))) (q (q (q (w 0x30bc49e87850f46 0x5841068499046e 0x16fc3498695074e 0x18cc2cf8e0b0c6a) (w 0x2d7c433881910d6 0x26544c888610eca 0x150c53f8869105e 0x12b61d08e0a864b)) (q (w 0x1bc239bc4231321 0x353a759c7a110e6 0x3ad64568b5b149e 0x30ba75bc1e50c05) (w 0x2c044304eb98296 0x3aee06988be9603 0x2c043664ebd916e 0x3afe02f88ac9603))) (q (q (w 0x3b060748bbf0019 0x2e1a042c0850019 0x3b0e1d58e0b0d3a 0x14a0ebc1d70031) (w 0x9fc5fc4ec5827e 0x143a358c6b10952 0xea41fd4bf9802e 0x9c41bd449d893a)) (q (w 0x6740c24ec7864e 0xd8401b4ec98332 0x3112766c3631d97 0x310c45b4ecf83d6) (w 0x3b4609e85289887 0x1472769c6671171 0xf7427742eb85d6 0x3b5e19088ac9dab)))))) (q (q (q (q (q (w 0x3a5a76cc5771279 0x19fc37d4e978276 0x3b76004809a9db7 0x26b276fc095057d) (w 0x33c39749ad8be2 0x166393870900b2 0x812067c5ef0bc9 0x1112397c00b087e)) (q (w 0x32f2770c48d0732 0x80a65ec97f10ee 0x3b962db8ee384ae 0xcec5aac2c716a9) (w 0x187c77286229dcf 0x332e1388cca9dcb 0x2882774c3470ddd 0x139a724c65d1c92))) (q (q (w 0x9740db4ce399c6 0x1a942f388651dd7 0x3bbe02380989ddb 0x149c778c1131d2d) (w 0x123c779c52f09ee 0x179c71085e49deb 0x10dc2934e218576 0x26277bc02b12ce)) (q (w 0x3be627784f70a02 0x6277dc94b0c41 0x17b420d84170a16 0x52c2b98c8e9dfb) (w 0x11b423784d8991f 0x3c06116818a9dff 0x1cd2707c59f1c1d 0xaa066c729019a)))) (q (q (q (w 0x17a2781c5530a9e 0x18472c4f0587be 0x3c260fa83109e0f 0x3c4015813d065a) (w 0x1e3c5e088aa9e17 0x27cc02f887305ae 0x1aa428386e516b6 0x544623872c93e7)) (q (w 0x6144fb8b5f0eda 0xb1c3e3833b10ae 0x167445586ab1c26 0x19cc35388b70516) (w 0x16dc0ae89f3117e 0x1e3c5e049f38ca6 0x200c5ad883110e6 0x22ec37e8689117e))) (q (q (w 0x188418d865313e6 0x16dc4a581f70dc6 0xc409b85271732 0x3a5c0778bb90066) (w 0x28c06588ad01e6 0xec400680650742 0x135449682091e0e 0x27ce28384d3076a)) (q (w 0xb0c14081911a91 0x2f0610d8e168323 0x75270bc63917c1 0xd1c4634f0d865a) (w 0x3c4621287329e1f 0xcbc789c32d0055 0x3c5e33f86f69e2b 0x179a0fec1fd006d))))) (q (q (q (q (w 0x340a176c5e505da 0x1c545554f1984e6 0x2a2c61747158cce 0x3c6e1b08eda9557) (w 0x14cc1d58c6b15c9 0x3c760d2800c98d7 0x3c7e16982c71101 0x17cc28282d90d89)) (q (w 0x2ffe1968bfe9e43 0x62791c4fb09dd 0x2572792c2db05b2 0x2576294852701ca) (w 0x2e8462c81191a55 0x3c9e0d682ba9a57 0x2bc62548af10d55 0x772505c4a91415))) (q (q (w 0x1652794c17502de 0x4340ab4a139426 0x19fc01b40bf817e 0xd8415b410d8cfa) (w 0x12241f54f2b836a 0x3cb64eb8be08913 0x9da797c5b10019 0x3cc60f081df044e)) (q (w 0xc8456189d50f59 0x27d64fa8f1893ab 0x13da799c7030df1 0x302279ac1b51962) (w 0x6cc2d980370cfa 0x3ade75b83109813 0x3cde04b85e109ed 0x2ad279cc09509ed)))) (q (q (q (w 0x9b40e4414d829a 0xf9c2f541c99522 0x2ad61ea83fc84db 0x3cee1ab8359006d) (w 0x25c0864f3d87d2 0xd8c04582bc9e7f 0x3c1633e8f049e83 0x3d0e01b83e309ed)) (q (w 0x3c125fec17b17f9 0xb5c7a04f458be2 0x17c41ed89309e8f 0x136405884d29e93) (w 0x135c42480668163 0x3d361b180369e97 0x134a7a7c4f91da9 0x3ac01b4f51872e))) (q (q (w 0x3d56145800c9ea7 0x1be23b1c76305e9 0x3d6650c8f579d9a 0x16c47a182b50bd5) (w 0x1bcc6048cb1001a 0x13da604c36106c6 0x1bec79f8bbf190e 0x178476f4c099812)) (q (w 0x3d0e79c828d0df6 0x3d0c1b083631961 0x30247ac4f439e72 0x27142614c099e86) (w 0x3d6e04480529e87 0x106a7aecd0b0bd5 0x96c0db4f5f866a 0x31de1688c769ec3)))))))) (q (q (q (q (q (q (q (w 0xe0268ccd19155d 0x54c6794eb99d72 0x23401b4cf382a2 0x3d8e27784f107d2) (w 0x3d9616882731a31 0x3d9e2d78673142d 0x240a7b4c28715f5 0x3dae57484c30956)) (q (w 0x4ca4dac9b5178d 0x282099c62b0b3e 0x37827b6c13b009a 0x22ec45588b9058e) (w 0x24ee2a1893a9edf 0x248a7b8ca95120d 0x1a9a7b9c92b1452 0x1c0436e4f7582ee))) (q (q (w 0x3de619a85269eef 0x1a9a59ac6571669 0x15c44844f7b8b66 0x1aac31c8e0c9efb) (w 0x73445d817d117a 0x3dec2fb81870466 0xac20786e3051e 0x2c21983b901ca)) (q (w 0x14a418683010a4e 0x24ec47e41cd9ef2 0xa3c353493b9242 0x247465e8a409c1b) (w 0x3dfe495890b1246 0x8ca4fdc9fb1e31 0x24127c0c03504f2 0x22fc0698f838ae2)))) (q (q (q (w 0x24ac2b8890a9f0b 0x3e027c2cf851f0f 0xee401585f315c6 0xc3400585270866) (w 0x734294830101ca 0x3dfc47841cd851e 0x3dfe709892895c7 0x24ac3558985183d)) (q (w 0x1a0445c49859252 0x3bc2954f819032 0x1c1de8335004e 0x3e260e680330016) (w 0x3e2e207840309dd 0x3e3646b84a911a9 0x314063811500d5 0x17ac0ba86a680d7))) (q (q (w 0x22e452088ae9f1f 0x2ea27c8c8b71166 0x2c1dc4f939042 0x3e5e54a89229f2b) (w 0x28147cb86390b79 0x3e6e20784d49f33 0x10cc077810f1f2a 0xcc00385270a52)) (q (w 0x23ca0e6cf89039a 0x2ab6486891f155a 0x23827c4c05f11bd 0x32f47c84f9580be) (w 0x3e7645b88b3117e 0x236a7cfc10f01dd 0x3e8602f88e301a6 0xd41b54f959f2a))))) (q (q (q (q (w 0x1c6c78c4fa38066 0x19541908bc49f4b 0x247c471892504e6 0x18827d3c8a91256) (w 0x3e0a7d4c25f04ae 0x3eae37686eb0cba 0x231447c8eb11139 0x3c7c3564fad91f6)) (q (w 0x18e431589229f5f 0x3ece1af80369f63 0xee27dac1fb02f9 0x16dc7d44fb79f36) (w 0x3eee37f86c29f73 0xa3c7bd4fbd855a 0x7345cc85269f7f 0x73476880371f72))) (q (q (w 0x100c1c983ba839b 0x307e60f892a9f73 0x353a7e0c9511f55 0x18e43674fc39272) (w 0x25ae4b589229f8b 0x249c48484a91275 0x3e64428493b91fa 0x21a46a74f998d56)) (q (w 0x341cb86a69f8f 0x3e7e0248f9e9f93 0x23cc495859f1ca5 0x3f22729c901124a) (w 0x256a7e4c0ed0616 0xc2c3534fcb8332 0xd562f783549f9b 0x14b47e7c0ed0019)))) (q (q (q (w 0x3f4e0c482329fa3 0x3eda7eac3330465 0x3e7c2938461072a 0x3ede7bc8529027a) (w 0x237e46e8de111bd 0x22e27ebc04d0135 0x2540064fd99bc2 0x3b4e76988b69fb7)) (q (w 0x14a27eec3950019 0x7367db81cd1f92 0x22c27dbc03506c9 0x22dc45788b91c02) (w 0xccc119802a9f93 0x197446d4fdf80c6 0x3f8e65088be9fc3 0x13dc27785031a19))) (q (q (w 0x23cc700891e9fcb 0x3806492892b1202 0x3f9e4bc8fdd0a4d 0x3b927f4cb091b51) (w 0x246a772c25f03e6 0x24a47f5c92701a6 0x33ec7cf8f9a9fdb 0xda7cdc5270a52)) (q (w 0x387c0064fef9292 0x25e40064ff192f2 0x3fd61d8800c9fe7 0x3fde089813d01dd) (w 0x28144eb86cd12d5 0x3fe67d88a7892d7 0x14ba53ccb9b14f1 0x3ff60048ffb9fee)))))) (q (q (q (q (q (w 0x24227ffc33514d6 0x215c35588fd15d2 0x1fae40e89730fd6 0x249a40ecfff0399) (w 0x17b438150019c16 0x14bc07786f5163e 0xd4018825f1732 0x73440e85510aa6)) (q (w 0x40163fb86a6a007 0xcc09e8b990a5d 0x2242804c037200f 0x21444eb86d11582) (w 0x2be47fd4ac18d56 0x40145cb867d091e 0x3ec44b5500b86ca 0x40368008a5f12d7))) (q (q (w 0x16e40bd81711fa9 0xd9413c87f70d4e 0x402480585f30bda 0x154423583b92006) (w 0x207480381cd1e06 0x241ca8ffa9fab 0x2e6a7eac1cd1faa 0x14ba801c59b0bd6)) (q (w 0x402e27a90099d2e 0x96c12f90032019 0x8cc40c8b46a01f 0x3e9c7d5833310ea) (w 0x2e6c12882570672 0xee480785f30bda 0x3c0c2a885310742 0x331c2658fd509de)))) (q (q (q (w 0x20760e6881d08d6 0x2b8e7d88a7915c5 0xd45cc8ffd1039 0x3ff41dc481d839a) (w 0x401c1b54b4799f6 0x307a40ec81d1faa 0x218440c89bf0dda 0x3ec47b986cd10ce)) (q (w 0x154c265900a9ee7 0x3e9e23583bf19f6 0x331c7d3840f09dd 0x2d1a7d3c1cd08d6) (w 0x19e401b4b4788d6 0x3ff660080369fab 0xd8c1b0900b9faa 0x4046029800ca01f))) (q (q (w 0x22b41908ac11175 0x3a7c09c80c1117a 0x1c0c37a825f06ca 0x2b062a885310672) (w 0x404e352852500a5 0x154480acea11179 0x403c56085f30bda 0x104c207846b198e)) (q (w 0x2d1c7ff84d1081a 0x14a560c1cd103a 0x4fc09e800d051a 0x3f04800500f8e86) (w 0xab40ec817f1efe 0x1a9429285f700a6 0x3b940068bf70b36 0x3ff450782511f52))))) (q (q (q (q (w 0x14c419c8c01193e 0xdc2db8c0a9eff 0x97c1b54c0b83ee 0x404a7bfcf7f1ffb) (w 0x3ea4772800d1f7a 0x3dfc7fe8c9f06d6 0xec45608367201e 0x3ffc26885511e06)) (q (w 0x2d1c2078413081a 0x7342358cc70742 0x27d21b5cfa7103a 0x5f4006441385a6) (w 0x23547c68a54903b 0x24724facf8900be 0x248c478890b1482 0x3dfe53f88b89583))) (q (q (w 0x3fea7c4c05f11c5 0x25527d3c0090886 0x27f478c42cb8596 0x2ade55b88d692ab) (w 0x8ca1dbc4cb076d 0x1a227dec30905fa 0x7e431086250882 0x29ac0e64ffd9f52)) (q (w 0x9e47de86a69fff 0x2e6c8064fbd86ba 0x7e47ea8620a01f 0xd747de85f1201e) (w 0x174c5cb501386be 0x19e460050178bee 0x17c4805900e9803 0xd7480990172033)))) (q (q (q (w 0x38340c4501386be 0x10348099019202e 0x14c41d08cc70772 0xd74781855108d6) (w 0x7347ff836b06be 0x13bc4cd86f4a027 0x1a942db9010a02f 0x406e1478188a033)) (q (w 0x3dcc8068571194d 0x37b43534985930a 0x2dfc4c285af194f 0xce41d083b90bee) (w 0x3ffc80985310aa2 0x26160e6846b06d6 0x3faa7b9c571120d 0xce427788bf1f82))) (q (q (w 0x331c1dc85f10aa2 0x404c2358985076e 0x18921dbc1cd1ffe 0x3f34297498583f2) (w 0xe5c1ca836b1f83 0x20dc34a43b7876e 0x40027e6c5bd140a 0x24827f5c9210b3e)) (q (w 0x1fac7b88e2b152a 0x3ffc54a88fa9fff 0x3ffe27787eb8fd6 0x35d61ab82891ae9) (w 0x400612b82510465 0x29e67d88a791179 0x29e2692cb9b1a49 0xef41dc85510bda))))))) (q (q (q (q (q (q (w 0x11ac1db85310742 0xd7c8055013839a 0x28dc006501d86ba 0x22fc5988faa946f) (w 0x3c8c18b831b117a 0x1a942db8a370a4a 0x17b40fc901d1ffa 0xee42a88f03081a)) (q (w 0x14c419c8cc7077a 0x73423583b706d6 0xe547e041cda026 0x7361b581cd072e) (w 0xdae7c88b391efd 0xede3688a7f174d 0x149c7cd80331731 0x2ce67c08866946f))) (q (q (w 0x23727c0c55114d5 0x11ac2934fc18682 0x30627feccfb0772 0x29fa809c8cd1856) (w 0x24944958c1f1272 0x149c51b83349273 0x40765d686e2983f 0x407e4838fc11435)) (q (w 0x32031c0630019 0x327c00650218096 0x14a449680492047 0x409e55388aaa04b) (w 0xaa814c1991369 0x408e06f80e92046 0x40ae2db81f70c49 0x40b62db81fd0c41)))) (q (q (q (w 0x13cc817c0470019 0x40ce1a388c0a063 0x3f627bcca6b1ef1 0x166c35387f7186e) (w 0x28dc2988feb201a 0x2e627bcc3a11ef2 0x2a0c49d5035891e 0x103c2f884ef1736)) (q (w 0x3ec41d083bb1f72 0x17c4807493b946e 0x24ec298846b0772 0x3f5a49dc3a11ef2) (w 0x6a415b82bf05ae 0x2f7c75f41a9806e 0x2a0e49d81cd0bee 0x3cca7bcc5f11ff9))) (q (q (w 0x3a40064fd7839a 0x40e60188688a06f 0x110426a8f9b204a 0x197458d50258a4e) (w 0x2a1c485891d1256 0x409429884ef1fda 0x39fc1da8403081e 0x2a0c7bc8fd70bea)) (q (w 0x14c454344039276 0x187c12c86249277 0x2c6e2db902e9507 0x33a429489f304d1) (w 0x149c19a8cfb081e 0x32201c4031f02 0x29527bcc0371852 0x2312083c4c7020e))))) (q (q (q (q (w 0x18f460244c78676 0x23d2709ce130b7a 0x2a044724fd78a86 0x232a81dc8f911ea) (w 0x232a67ac8c319ea 0x33d281ec8c31502 0x33d646188c70942 0xf2c6ce89c707f5)) (q (w 0x37c01549c78942 0x387670e889ea07f 0x41064438c711139 0x85634c82150d25) (w 0x410e4828aef1119 0x20763108d151039 0x2ada822c06509a9 0x32d44804ab796b6))) (q (q (w 0x411e09d852a996b 0x24a2824c13b09ed 0x150c46a4f7d9efa 0x317c471504b91c2) (w 0x41363e9883e98bf 0xda827c04d0019 0x357c3f150518116 0x242c5ae88f08fc7)) (q (w 0x12441f64d5f923a 0x1b42829c4ef0df6 0x6645d250559dae 0x415e2a1891c974b) (w 0x235a7ebcfd71215 0x238446d88d5138e 0x150c45e49c791a6 0x3a0448250599162)))) (q (q (q (w 0x415443387e715d2 0x3a0c47f505b917a 0x103c277905920b6 0x3a0e1d083bb1f72) (w 0xda7dcc33b1195 0x1ae44b0505b8cf6 0x185c2db86f7205e 0x12c7aa505d8d4e)) (q (w 0x1354293901520ba 0x3d562f9840f146e 0x14c4740ce81116d 0x3a0c1d08f5520bb) (w 0x3ff445e8403039a 0x87453586dc9d07 0x3ff27aac4030dfa 0x100c7aa8e830bda))) (q (q (w 0x2e640198f9e9d07 0x22aa7aac5270a52 0xada82fc8951622 0x19745015061836a) (w 0x17cc7418f94a0c7 0x26a832cffd0806 0x17bc75f5047a08e 0x4196741840320ca)) (q (w 0xee451b85ed2049 0x1b8c35b8bad077a 0x3a0c8328f810dba 0x2a0c34443bd8806) (w 0x3ed401b44038c3e 0x241c75888c6946f 0x1cca758c905113e 0x2a7c3404e4f9c9e)))))) (q (q (q (q (q (w 0x2a7e2a188fa8d03 0x1d527c0c2010631 0xd1c465475580f2 0x72e0e582609f6b) (w 0xda812c1f502f9 0xa3c2d98a370362 0x2b8432b89e48363 0x28de7df800c93cb)) (q (w 0x1a9a832c52901da 0xcb437150678522 0x41ae1a388cca0d3 0x14a423080e50055) (w 0x3b4c374506d8a4e 0x8b4426881ca0df 0x7e407589791316 0x20746f68310903b))) (q (q (w 0x14a44ae844103f2 0x20761de81cd0a4e 0x2f42426c28f1f01 0x38cc3124bd1851e) (w 0x173c34e8a809c67 0xc3c3124f81948a 0x41ce0bd86a6a0e3 0x3f9c836828f1e11)) (q (w 0x3f12784c3bd039a 0xcb47d888bd1a4a 0x3f9c836898b1ef6 0xe8440e8f090636) (w 0x2924466481d877a 0x3c2612785ea9a4b 0x72e0f881cb0465 0x3492836c4a91501)))) (q (q (q (w 0xecc789507595c2 0x9642f54f138dc6 0x37f283bc20504aa 0x18ac83cc59f0cae) (w 0x41f62cf8922a0f7 0x349637486671a49 0x406c11982531e11 0x7c42fc86a7060a)) (q (w 0x206460c88b89e13 0x42067d8887520ff 0x23fa83fd07f10cd 0x41e649188f120f2) (w 0x234a841c5431189 0x17c45988b9166a 0x41e259acfb11f12 0x2bb44534f899f62))) (q (q (w 0x411e16d9046a0f3 0x207640e83950a4d 0x421614781f50631 0x421e8428deb1a3d) (w 0x26fc35586e91251 0x4154433886113f2 0xe844fa4929917a 0x415445e49f58a62)) (q (w 0x4226355885113ae 0x23c24c4c32d1311 0x275c4078a2f161e 0x422e55b887310f2) (w 0x23cc4548e471125 0x2d8440648a9a116 0x1a8a5b0c4a104e6 0xefa845cae90952))))) (q (q (q (q (w 0x14c453c508d88d6 0x42462f683bea11f 0x3c0c3128525210d 0x16dc7e78d1ea127) (w 0x3c0c0fc90930d4a 0x347c1488fdca127 0x24aa7eec52f210a 0x275c4df9055156e)) (q (w 0x3df43558851109e 0xc8447149299252 0x24a63298928a12b 0xec41de9093201d) (w 0x14c40e683a10bea 0x238a807c81d0aa2 0x26fc3cf8ab705f2 0x425217cc6d110c2))) (q (q (w 0x7e44ac4ab7956e 0x41ba849cf032126 0x24e44b588731f0a 0x7341d090931736) (w 0x331c79185510a62 0x24e6807881d08d6 0x3bc019840315c5 0xe541cb83b10a5e)) (q (w 0xe8449c83bd0012 0x3c8c2a885530a62 0x403c40e846b198e 0x23c4755891c9273) (w 0x38cc7d8836b1216 0xe8467d8dfb0a5e 0x3ac6f4900a86d7 0x22f459c86d492d7)))) (q (q (q (w 0x16e40fa83110636 0x25ac7d88d170d4e 0x10341d8908701da 0x3c0c29883a106d6) (w 0x73437d86530aa2 0x11ac6638f231272 0x41521b5d00f103a 0x22dc5e3882313ae)) (q (w 0x2d6451d8d5e881b 0x103448588f1123a 0x87c11081d9031e 0x1a1406189590036) (w 0x3bc0198031026e 0xec429785f91d2e 0xdac7418009072a 0x1ae43298cc71e46))) (q (q (w 0x403c49c86f90df6 0x154c2688f030aa2 0x14c40e683a10996 0x2392061c81d08d6) (w 0xd0462f421f8942 0xdae0618e7e8443 0x22ec4598e2b1161 0x331c29883a109de)) (q (w 0x207423583bf081e 0x422c758440d8186 0x1a9c13e88bf1f5a 0xe844c28b851736) (w 0xcd44b38e050a62 0x10347c5836b0be6 0x30c40e846b077e 0x11ac1df85f31d7e)))))))))) (q (q (q (q (q (q (w 0x257c20680c3103a 0x30e0e6836b081a 0x3fac0998a871245 0x4ce806869f0d3a) (w 0xe5c684436b930a 0xe8429780ed06d6 0x30c40e8f030a62 0x14947ee436b9cfe)) (q (w 0x73473f8f0306d6 0xe84099436b903a 0x24a449a41338a62 0x44c74b84f70266) (w 0xdac1de83950a5e 0x20742358531198e 0x26142078ffe8267 0x331c19a8e05077e))) (q (q (w 0x259c23585310742 0xdae40e81330aa2 0x14bc74b84f713e9 0xef41c98557072a) (w 0x11ac1df85f106d6 0x30c40e81330aa2 0xdc075852e8267 0x734799813286d7)) (q (w 0xefc7c587ea877b 0x4cc5ef83bd0aa2 0x11ac29881cd0742 0x3f32099c0c3103a) (w 0x1b3449183bd8b3e 0x8cc329826320fe 0xc141878fb106aa 0x38cc5c28f092036)))) (q (q (q (w 0x331c2f785310742 0xee400585511e06 0x37ec3538cfb0a5e 0x207423590910bda) (w 0x2cd2206c0c30266 0x2ada494c5ef0bda 0x22a47c382f90e3a 0x24d44ac865303ca)) (q (w 0x3c8c2a885311252 0x1a9c13e80cb198e 0x3bc09b80c11bf6 0x134426583b90012) (w 0x33ec297840d1d2e 0x207423590910aa6 0x4cc2f685ef003a 0x167c61642f98186))) (q (q (w 0x170c0bf82330636 0x218440c879f2026 0x3ec47bf8ff910ce 0xef613983bc8e3b) (w 0x3ec438e8923114e 0x22a68268c948e3b 0x176c15e82790e39 0x1bec10386b90ca6)) (q (w 0xc417c8bdf0df2 0x9f42068e9701de 0xe8429786a70196 0x37ec67d8531039a) (w 0x154478185530bde 0xee400580092122 0x11ac06181330bda 0x8b419b4133903a))))) (q (q (q (q (w 0xbe60148e9a839b 0x32206c43d006d 0x39ac27b471d887a 0xf5e1eb800c903b) (w 0x3c0c08e84630ac9 0x25e468f83130a5e 0x10dc015492981da 0x24e6294852701ca)) (q (w 0x1baa4b5c3d9073d 0x124420149f594a2 0x100e221839f0c3e 0x3d4a51dc2911c21) (w 0x2946147831904c2 0x279c7c18da91ee5 0x10f42974a87937e 0x1c742934ab78616))) (q (q (w 0x2b8e2a188e48e3b 0x3ed259acf030a51 0x2ce637686e90cba 0x33da616c0e30a51) (w 0x13c267bcb351e06 0x172a203c4f7080e 0x21c0064de98b4e 0x38460398d2e9c0b)) (q (w 0x225a719c82f10ed 0x2d6c4564e8398ee 0x3aae63686929d37 0x3ac604a83d90019) (w 0x149a784c06f0575 0x275c53f85310e6e 0x13e42774737905a 0x136428382689ee7)))) (q (q (q (w 0xe341e84f8389a6 0x38da1c6c48109be 0x16f27c2c87513f2 0x24f27e6c3ad0c86) (w 0x326e39387a51936 0x30e1d08b170185 0x3a1258bc96712b9 0x275c50286431ad6)) (q (w 0xca408186d08c87 0x216c38d885113ae 0x116e22d85bc8207 0x35ae0cb866f178d) (w 0x1c9c2a483290da1 0x3fae2ba8577127a 0x37523f0c5b50fc1 0x11dc2e54dd58a62))) (q (q (w 0x3ffe1438d2e9ff3 0x134c26c8507195d 0x16d4221896aa017 0x2576781895c92d7) (w 0x30c2807c2911251 0x2cd2618c5b7051e 0x16c05450139a3e 0x345e51d8d16a037)) (q (w 0xa444948ec5006d 0x3b164f088d29253 0x1f72826c9e111b5 0xffa843c5b50886) (w 0x7dc119508b8026 0x33ec26c5093830e 0x3d6e0308f5aa12b 0x207a84bd00f0019)))))) (q (q (q (q (w 0x1f241c6481f8516 0x15c447350998e22 0x4276618800ca137 0xc5a836d06d1165) (w 0xcb40fc89850d4a 0xe341d38106a13f 0x2be4833410787a2 0x42860f88310871b)) (q (w 0xc5a851c2570625 0xa3c81250a5851e 0x32347b48704a04b 0x242a853c7251ed3) (w 0x34c47f50a981a6 0x220c4f08890a157 0x42be06988bca15b 0x151c34986651fd5))) (q (q (w 0x2d7c6da86cd0b12 0x18e4428885713ae 0x368a7f5c91d0d56 0x1bb42a385490cca) (w 0x36d436686e91aaa 0x214442789d7137e 0x24747f586ab0c72 0x5f26d1cfed215e)) (q (w 0x59c6f8417d8402 0x91637587a1048a 0x3d6a6d1cda3117d 0x25727adc0ed0522) (w 0x20b46ca4feb8fba 0x2d6c52988c09fdb 0x42be2ce8ad294a7 0x762774c5711dd1)))) (q (q (w 0x1312858c22d0452 0x108c29350b38d42 0x42d6428882d1b2a 0x42de12a81730375) (w 0x98c40c8b9103b1 0x1c544f28875031e 0x1b7a5c8c62b20de 0x91285cc5551e2a)) (q (w 0x15dc1a789472132 0x289c7578481115a 0x1c0485c865d1442 0x25fc42789bf10a2) (w 0x6f42ce86ab10ae 0x368c2fa83f50bee 0x48b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(17,224855228514332),(23,222656339492894),(32,1270064574820999191),(34,126033542186047456325828627),(44,589434359556566214159681816629811368706070),(47,17047027771),(49,959373384130732181),(53,65289816507423682427240584),(58,93696436745360302324047897),(65,15237506057474258165830),(66,873787398823288983),(82,1071986469458690091),(83,33551491942466643590217758),(88,990909029164458135),(95,55616417571542299204288648),(97,13135131245652913725538),(102,119686534176229797346508827),(103,9187550532427431878822),(105,8523849831),(126,57491017589530227767376192838092308498),(127,102770500975310554949681181),(129,1697925783156621341),(131,6612365140995113058910304561848349),(133,126033911165968225795260436),(134,140203773452446),(149,209465488687166),(151,115465033918152339079446559),(152,115463853326510728799469599),(153,129758010237125),(154,130869688371029469389119510),(164,114859537981652103437107245),(166,10330559518033947336712),(181,8560118009301235474568),(182,1400997),(190,71032730672951778725888163),(200,1396185707164540963),(201,1612349146650714147),(202,127242910916704578211946521),(212,529900603504439915668638515355),(216,8523323606392395554974),(226,10920747242002669969446),(228,96724986320915936273833992),(229,39549320100205198233345256197312585897),(230,138551150026908),(232,8597038522895112151190),(233,65289669010055928265121957),(234,139103053717676),(235,101716705083529),(247,6653437517734143567478510691098649),(249,8781713157803979694253),(254,1058459173606678686),(263,990909029164490907),(266,202317522141229),(270,140754468692181),(271,116561655005265),(272,1144016572147818555),(285,210015244132399),(287,1342104577746755623),(290,42208019488130911537150744813122822247),(293,128452426897000134244384806),(294,1450155),(306,1148549310846885972),(308,10403119253),(310,8781690634858913095846),(311,13422469189),(344,71939609680754869964038323),(357,4464575970687882510377),(362,855785096552505507),(373,856682920336854876228518633523),(374,70126220951341722899071142),(380,138553297895597),(401,8781690634857772146863),(402,563010433742184478),(409,16912982202),(410,14228742341),(422,193520355352608),(423,210015244214319),(424,210015244214303),(426,5050909321196418182810300444950690),(435,139650796044470),(436,1121514519010992287),(437,986401581649322158),(442,213330758180923),(444,1657384041399656481),(454,128658297020563),(455,12027736557651680100423),(456,129660910084843282132140099),(466,56494056013015842981386567069385064466),(475,1711496513744511068),(478,495455339819860009),(481,1540282755446284355),(491,68312389414486470093455506),(507,1459212463790161989),(513,628944875251336109587359629507),(515,128107534688406),(518,986399931912011934),(521,66524614565913),(531,990912328101986453),(551,7343049350197241128486661276581930),(553,15532653962653610991689),(556,202317522116677),(557,1603335349655412804),(558,129661279064764051601571908),(559,1712331),(572,202317388046415),(573,210015244394575),(577,7748727318113949533057877208006722),(579,138553163677905),(580,963885232645791938),(587,12765570287405265018909),(589,1585318751585804361),(590,180325074935878),(598,108310284746844),(602,1540282755445858323),(603,1878054926790713394),(611,954863182198333499),(628,963220717522024027257361907737),(678,208915598581789),(686,138553297944788),(688,139654017663206),(700,1540287703517159503),(709,4612231006213263294520),(772,4058770141607283581001),(794,195720251088973),(795,4685954936513512489010),(800,202318529019949),(801,229256563843149),(805,16913375466),(806,4807512969243795248667651682418851),(824,38085258972482823352860702),(832,1035896640953155644),(833,11437553330685045260313),(843,1657454962382864432),(849,187473309876274),(856,36573621997040880392273975),(857,25233924151),(867,1153058407294771353),(898,213859441066002),(899,846779546229620799),(900,216058464321554),(901,1720568580225597519),(902,218257487577106),(903,220457182003228),(904,224855362748446),(905,563010433809350736),(906,572015983461122086),(907,202866204311632),(908,194071050657840),(909,3547457),(910,990912328437612690),(912,210015244607550),(913,3252489),(914,213310356422684),(915,216059135492124),(916,217708402933788),(917,567654461237064957555474871973295283519509),(918,222656205258780),(919,7637866384454172639403),(920,213860246470686),(921,2878034374362090684444),(922,217708537167902),(923,1878121449526247531),(924,195720251088969),(925,15772041379),(926,233103042428978),(927,231453774987314),(929,15772082339),(931,140203504681135),(932,23576045938027306682605586),(933,2547993),(935,3449113),(936,1657385143193149513),(937,3514649),(938,103064136107847780455882772),(939,3186971),(940,3219739),(942,130306960498860),(943,3514711),(944,3514715),(945,14056698240332883968026),(946,3383643),(948,3219749),(949,3252517),(951,3350821),(952,3186983),(954,3252519),(956,3350823),(957,13245014472893621649444),(958,3449129),(959,3481897),(960,1607815856048619556),(961,3186987),(962,3219755),(964,17614096474918247351157474233877225490),(966,3350827),(967,3416379),(968,3416411),(969,13208332681418425950249),(971,3449143),(974,13245014476742516326422),(975,3383611),(976,229254751731762),(977,3219787),(978,4575134837390646280220),(980,1603340847884378153),(981,4685936913318104653894),(986,1053968769662468258),(987,10441334570166161858626),(988,3318087),(990,3252549),(992,3187015),(994,3252551),(995,463903750927867945),(999,3449161),(1000,3481929),(1001,3514697),(1003,3187019),(1004,1441184869328953369),(1006,1071985919098699949),(1008,1058466322244468931),(1009,12580931690088972468246),(1010,6789226075724801400982),(1011,3449173),(1013,9150639020534714302532),(1014,117658147291287),(1015,28412966863741869399400473),(1017,3449175),(1019,13020618931),(1020,31133049957880832020783129),(1021,1441184870067265577),(1022,207265324695632),(1024,1121523314298650777),(1025,1121523315104096440),(1031,3514721),(1032,136901614051382),(1035,544994935116857380),(1036,3449189),(1037,3984960641266256355401),(1038,1035946125419937942),(1039,855785096552456355),(1040,3023207),(1042,15532653962653879164969),(1043,33249260510085932840009798),(1044,819753550150434983),(1045,3383659),(1046,3416427),(1047,3481963),(1048,136901613240344),(1049,195720317820963),(1053,3023201),(1054,9298230999068712730826),(1057,1860040527677186103),(1058,9298230999067840258243),(1059,14630756445),(1060,118761551593629),(1061,9298140916629932441796),(1062,1058450378587398298),(1065,544987238132949048),(1066,71939757218683061540380835),(1070,8043600154838470156311),(1071,100066833662009),(1073,2892119),(1074,1071984270166769859),(1079,3137905),(1080,65289853509026811628535944),(1108,13614057454504576884761),(1135,9150639005131887558712),(1172,623987976089356386662974914707),(1174,112161730027669),(1175,12214804537),(1176,8560329690579088072873),(1177,972895730301067417),(1178,1071986469458452675),(1179,4464553466435654320178),(1180,990912327632511148),(1181,14832083065),(1182,215509513912350),(1183,2877989338365145890834),(1184,31132717844420014532444178),(1185,8338914723447854104771),(1186,136904701567177),(1188,129207382008015),(1189,139104127639708),(1190,1441182670104338464),(1191,3375225),(1192,3137657),(1193,3383607),(1194,170978219204633),(1195,2804202360970796040210),(1196,1062978719374139562),(1197,196819762864166),(1198,1058466323251028140),(1199,140204713124030),(1200,69520023853916902279889046),(1201,3121521),(1202,1139541013624758459),(1203,139103053766828),(1204,3800452668132514504777),(1205,8670956121172873871555),(1206,15772475570),(1207,93695551328666912121307177),(1208,93694961032856553415655449),(1209,3481957),(1210,207265190395972),(1211,1603340847549161539),(1212,120960977428627),(1213,8154316667325106069658),(1214,140203705983135),(1215,3481959),(1216,2941239),(1217,31133049939862585220587543),(1218,8707921672961711890605),(1219,140201558532283),(1220,9334908288042316177562),(1221,990912327229857971),(1222,140754468577483),(1223,131405465510046),(1224,1630371791967707210),(1225,1121523314097201315),(1226,199018987479082),(1227,1071985917487964323),(1228,131404995608734),(1229,131404995747998),(1230,1342104578082299938),(1231,136903627808918),(1232,26374594578),(1233,76170997623371307947630762),(1234,195720318345252),(1235,1603335349118509092),(1236,3383655),(1237,1040449725718405270),(1238,8523413693780588830886),(1239,11437553315291949621270),(1240,3137879),(1241,108211478892380371997573199),(1242,544996034964029478),(1243,1148521271623344298),(1244,208915598630972),(1245,3088753),(1246,544996034964373574),(1247,3383679),(1248,136903627808791),(1249,69827109437495),(1250,3416405),(1251,623991300930620836359040434234),(1252,25703686200),(1253,27918278712),(1254,227057674862654),(1255,210015244476478),(1256,1153058408234655928),(1257,1121523864994226360),(1258,4612095880082298961945),(1259,3416445),(1260,25569468471),(1261,563016480049299512),(1262,227057674862686),(1263,129207314800794),(1264,208915598639163),(1265,4464607518428148203558),(1266,572016533485371440),(1267,227057674731582),(1268,227057674731599),(1269,1860056470931521615),(1270,195721459195940),(1271,1153060608533037242),(1272,210015244378174),(1273,76472675617394961534902425),(1274,4686036005156035461182),(1275,544969643799281696),(1276,3449209),(1277,210560637804569),(1278,2629943),(1279,990910679573176521),(1280,2941281),(1281,572017632728244265),(1282,3416421),(1283,572023680512278584),(1284,1585335794620129312),(1285,3615985224646505578546),(1286,3394583759515912765460),(1287,113262516822174),(1288,3137889),(1289,4685968442364458041376),(1290,572017632124567584),(1291,8781695141208057897161),(1292,140754603008207),(1293,210015244443710),(1294,1148521271623344282),(1295,8781695141208057634985),(1296,196821105041446),(1297,196819494158374),(1298,196819964190790),(1299,196821105041478),(1300,69826169782340),(1301,1720444883556876367),(1302,8080529691030267969683),(1303,25502392412),(1304,1035941177416278213),(1305,2892117),(1306,193520355319837),(1307,127006613659794),(1308,71939794188723605458084010),(1309,986391685037899923),(1310,193520355319840),(1311,13208364209366475923529),(1312,1612347497383649353),(1313,495455339551440964),(1314,3383639),(1315,1724930340168548422),(1316,210015244501047),(1317,210015244443703),(1318,1121523864993988761),(1319,3137917),(1320,4827755765672994872631162500858019),(1321,1720477324451766382),(1322,544986138151632964),(1323,1720444882482847799),(1324,1585317652476911648),(1325,1071983720075411495),(1326,69827109306430),(1327,3407993),(1328,3121273),(1329,544989436686442532),(1330,6896318872423626617281830531121182),(1331,71939646596776409353797790),(1332,76472638732914563931914398),(1333,121510263562434),(1334,70126220762173494508462216),(1335,819753549076562071),(1336,32342123319906909152313362),(1337,856686849419560108617013616683),(1338,68727597793372),(1339,68727597785180),(1340,1135035764393607236),(1341,563009333962121289),(1342,4464526443738177142804),(1343,208915598762076),(1344,12618036868861838114889),(1345,1062978719843958959),(1346,1603350193733541961),(1347,15238064573655093862462),(1348,8781690634857973596329),(1349,1441182670775517215),(1350,208915598639149),(1351,8539483772722273414750446920589334),(1352,1441185969377484837),(1353,351322555464122401),(1354,23891632196),(1355,170982581846078),(1356,38387453335714659312222246),(1357,4685968421471253839910),(1358,11437247068867953836070),(1359,1053958869426716765),(1360,117107921231941),(1361,208915598770261),(1362,208915598762069),(1363,11437247068867953836054),(1364,93694961019345754533543961),(1365,792306107956773632802568896540),(1366,886441843404343959966637113382),(1367,202317387866160),(1368,202317522370633),(1369,210563658039346),(1370,6653437517734143567478510691303432),(1371,8080606256622852333747),(1372,68726054158372),(1373,210015244607575),(1374,1612358492768493638),(1375,1540292101295194191),(1376,108208159068491231755042940),(1377,11806479191216354689049),(1378,11806488197316097802265),(1379,15168102547),(1380,8634062628077853753498),(1381,8634067138824441004226),(1382,193520355319833),(1383,1044962120432017571),(1384,8781690634857772146851),(1385,66527702040612),(1386,1531274456680013844),(1387,14056842373115293614154),(1388,9187302805307043135638),(1389,17181958255),(1390,139102919499978),(1391,8560226109437798056007),(1392,210015244607582),(1393,954873080554692680),(1394,1585317652476911696),(1395,1585317652476911689),(1396,1531274456680013892),(1397,186923084324937),(1398,202317522370601),(1399,12617996332616565317657),(1400,544983389372465174),(1401,193520355475481),(1402,3468402264857372975129),(1403,1333096278779019272),(1404,128658297348243),(1405,227055728476210),(1406,2810167),(1407,1612349146650828835),(1408,4686036004055584309303),(1409,1071986469458731210),(1410,1724929240522702916),(1411,3449191),(1412,3137895),(1413,3137847),(1414,4685896363877215911974),(1415,193520355475529),(1416,13208364209366475661353),(1417,1121523864994128056),(1418,66526762467401),(1419,1139539913039372460),(1420,210015244574814),(1421,1058470720022175893),(1422,72241988714110318246510746),(1423,128658296758419),(1424,140754602672239),(1425,136903627563161),(1426,196819762864198),(1427,3121505),(1428,563001636642324512),(1429,69827109380190),(1430,209465488818270),(1431,4686036005156035477596),(1432,210564866080828),(1433,197369720045648),(1434,120410818838682),(1435,1612349146650796070),(1436,1720501513707577438),(1437,68727597662264),(1438,25503178877),(1439,208915598639164),(1440,8707921669112951431347),(1441,3080440),(1442,8634062628077853696147),(1443,8154447278862400741562),(1444,235851418828832),(1445,155585995964444),(1446,210562785706009),(1447,1148549309102055482),(1448,193520221159449),(1449,193520221102105),(1450,6287846589754574833312759177207858),(1451,38386863152508584941994009),(1452,1612349146651091017),(1453,210015244632123),(1454,1477237308465422404),(1455,3481969),(1456,194071184875561),(1457,85772108750997),(1458,69826169782345),(1459,12765570287955625025562),(1460,3023169),(1461,1017915782582255762),(1462,855787295843999891),(1463,180325611806790),(1464,140754603040999),(1465,8523364143188296319128),(1466,11806416151267133292576),(1467,614088383898493834126666432648),(1468,202318529019984),(1469,8634062628077853401235),(1470,196828621234246),(1471,127008023158985),(1472,1058470721700061338),(1473,188574767890526),(1474,15168135351),(1475,563000536661114953),(1476,202317387923497),(1477,140204713124078),(1478,13135104218557390168172),(1479,195719646781476),(1480,4746653355289385468459341755244638),(1481,3394583760616230035526),(1482,3800443658184346452041),(1483,140204646007022),(1484,128656686538949),(1485,15705358435),(1486,1017920730653180050),(1487,118210789105823),(1488,1121517267924459668),(1489,1531274456948449353),(1490,1396172513293557801),(1491,1053944575775555645),(1492,1657393389530570825),(1493,118761685704857),(1494,13758865594),(1495,188572553150537),(1496,1076488965346123938),(1497,1076469725167837367),(1498,4464575988282216226838),(1499,9445872488058130366619),(1500,140754468700379),(1501,1153060608599883932),(1502,15906717853),(1503,1040435979809480854),(1504,1441211808303480877),(1505,8523251547150365376681),(1506,68726859202608),(1507,196819964190758),(1508,981901272838471763),(1509,8670987641972017627331),(1510,6789194545579271716903),(1511,6789163017631221293095),(1512,1058450378654703779),(1513,995415378645057725),(1514,8670825501939333439642),(1515,1720444883825385566),(1516,1720444883825385563),(1517,9445854480257496055977),(1518,17114316911),(1519,140203505017022),(1520,208915598770267),(1521,9187383865151929393302),(1522,1540282755445907475),(1523,855787295844130979),(1524,14228349077),(1525,128657088421972),(1526,12617996332614753345561),(1527,11437233557518980358191),(1528,119860995530845),(1529,1878060424416108612),(1530,1540300897656692806),(1531,1071985919434211494),(1532,74961407666921880757280905),(1533,11437481256048577101871),(1534,1067481769782395051),(1535,9335110951675620638893),(1536,9408897943914786971846),(1537,1062978720179642575),(1538,2804103279580172009500),(1539,572016533485109289),(1540,140203236450487),(1541,71335294313361752313847966),(1542,138552223965340),(1543,138553297895613),(1544,8523251548799699968169),(1545,15772180658),(1546,107605171330660042675683368),(1547,193520355475533),(1548,195720318378052),(1549,1720477324451766366),(1550,69826169569321),(1551,8634125686170224992442),(1552,13355929156956256485450),(1553,1144042956669296749),(1554,210015244501051),(1555,71939757146614470708412578),(1556,1071983718196175011),(1557,1053942376752324662),(1558,120960977182867),(1559,364816861537484828),(1560,1071985916682657955),(1561,11437260581316170539046),(1562,139652608213087),(1563,100066833408057),(1564,206720401211513),(1565,11275280441),(1566,32039412254177979615526942),(1567,155586130198558),(1568,14631485535),(1569,229263610101810),(1570,181973603860498),(1571,24696963149),(1572,1531274456545771597),(1573,186922681647181),(1574,179774580604946),(1575,3763473600595984924690),(1576,1917027),(1577,1153058407294886041),(1578,1153058409375260825),(1579,1270046982970499095),(1580,1121517267924459716),(1581,68623626614880074489707731788935872571),(1582,1153058409308397769),(1583,1144016572148334655),(1584,104575551794423932041486355),(1585,1585336893124976672),(1586,1153058408100192409),(1587,572013783833870409),(1588,235851553144912),(1589,3357699281317467390025),(1590,128656283091025),(1591,202317522141225),(1592,175925887311897),(1593,2679109),(1594,7932955736791659724953),(1595,1441218405373280297),(1596,1585318751988457545),(1597,31132717844412317951049746),(1598,1878059874593038386),(1599,118211795673241),(1600,1153058409375523029),(1601,1657394489109340233),(1602,25234309241),(1603,1040449724778561682),(1604,1638481),(1605,196271215050812),(1606,213860716535842),(1607,209463139819551),(1608,1477290084553793604),(1609,216060276678700),(1610,12101424440460393652249),(1611,193520355418141),(1612,1896069325031907378),(1613,53171635043329105730034357416740880412),(1614,1540282755446382614),(1615,1071986469458256035),(1616,15704514671),(1617,75264192528649149941842056),(1618,1153058409308299417),(1619,15168192699),(1620,1153058409308414153),(1621,1153058408100200601),(1622,1245217),(1623,120960977141909),(1624,1040449724778659998),(1625,196825936937063),(1626,1144031967324389459),(1627,125736255201669285199405106),(1628,102266125508775),(1629,6896229738623997239905925789351954),(1630,197370860855383),(1631,1540300897388240918),(1632,181974409265182),(1633,15436079215),(1634,9187469461036331606168),(1635,128106796474565),(1636,990910129817362633),(1637,24696963117),(1638,8560262139884420497544),(1639,231454110531634),(1640,2892123),(1641,1157564208361726154),(1642,9187518980837935972488),(1643,11437233557518980341782),(1644,14462634706242028232770),(1645,7010591510958326407315),(1646,9187550532427432255689),(1647,1540282755446382662),(1648,7969822189045649948808),(1649,26297162202974379978555414),(1650,193520221159455),(1651,109962437730344),(1652,1139531116745236628),(1653,990910129816936596),(1654,990910129817329860),(1655,1589804757349236768),(1656,2877989347712672481298),(1657,342297763620593673),(1658,99140403674553782354083894),(1659,986405429537243288),(1660,990912328840544408),(1661,13624737989),(1662,990910679573160136),(1663,8781695141208057569449),(1664,118210990366873),(1665,1441185968840581145),(1666,1765463286167887918),(1667,1765463285496799278),(1668,127008828309650),(1669,15504007314),(1670,100065961246871),(1671,140203236384958),(1672,11806479187917081387033),(1673,3023205),(1674,131405465313438),(1675,8080547705979137319082),(1676,544994933439135792),(1677,544996035299770424),(1678,563006582230016041),(1679,855786745484386458),(1680,8154307660125851435165),(1681,170980635459634),(1682,14094366414690983927902),(1683,1035945575865442501),(1684,990912328102273181),(1685,75264377018611734270156972),(1686,9445872493556225515707),(1687,31133049908326391303356434),(1688,860289795624386715),(1689,4612172461069388365874),(1690,1121515067961442473),(1691,209463274078233),(1692,75264229494198190269325506),(1693,176478864613424),(1694,1333096278779019300),(1695,1153058408301404313),(1696,1153058408234295449),(1697,1747420847360221218),(1698,3136320315491635994658),(1699,6789090952341407989793),(1700,11437553313642615029798),(1701,1062978720179380399),(1702,193520221102112),(1703,208915598770235),(1704,111232612872291133767958575),(1705,103915862737067),(1706,25636626511),(1707,118210990121110),(1708,1531271707766530077),(1709,1441185969377509405),(1710,1458275),(1711,99141215403358317402095684),(1712,12617996332616565317663),(1713,12175256455500821782597),(1714,1711436585125978189),(1715,7748737179928536990979777603788882),(1716,1139531116543770772),(1717,1612358492499599401),(1718,1585314902892421152),(1719,12617982821817683206169),(1720,1787975785941057554),(1721,1121523315305283753),(1722,579413671530262612657850040474),(1723,9408897926320587399322),(1724,1144045709810909342),(1725,13208364209366475989071),(1726,8670825501388973662362),(1727,8781695141206178521257),(1728,9408686257138100986026),(1729,202317522083888),(1730,202317522083881),(1731,1711436583985127484),(1732,106397278533238581944057888),(1733,1878054926387961875),(1734,1441184869865873447),(1735,3121473),(1736,4612172441276031369264),(1737,1076486766054400162),(1738,199018987479114),(1739,140203705983159),(1740,12819243180),(1741,140203504820414),(1742,1531292598621872196),(1743,188022595969046),(1744,1720444882751512638),(1745,139654890193126),(1746,364818510804926492),(1747,1540300897656692758),(1748,1720444883825385534),(1749,1333096279047479334),(1750,188022595969094),(1751,1540287703517159497),(1752,1720444883825287255),(1753,60453006158574825673211958),(1754,25502392365),(1755,1333157302681051177),(1756,84628017358724685541613588),(1757,2804202359321729925138),(1758,1540278906820091926),(1759,1585336893997506640),(1760,1720444884026581023),(1761,1148547113099509926),(1762,851282594758877330),(1763,12685025454),(1764,66527634800690),(1765,8117526769666905833618),(1766,1720444884026613847),(1767,130305551278274),(1768,103914050592914),(1769,995399983804268701),(1770,96723400684572274118230048),(1771,351322555665334300),(1772,75263638950665110362030216),(1773,1035930181091786812),(1774,15705358447),(1775,1585336893661945933),(1776,66527634686008),(1777,15386372533259505950771),(1778,544996035299573801),(1779,3137883),(1780,1612349146650951747),(1781,106665178718370),(1782,13020651699),(1783,1153058409375260841),(1784,23576045938032805247467550),(1785,534854781291855223646099546248),(1786,15167840403),(1787,57430913249739798144680103),(1788,130307363242181),(1789,124808261599429),(1790,495455339216019529),(1791,229256563875932),(1792,76776087758510873078464638),(1793,990912328102273171),(1794,873798943896707223),(1795,227055258755142),(1796,1896075923175522374),(1797,68726054158404),(1798,15168135331),(1799,195721459228708),(1800,255041944849009797557095964695),(1801,881449881593138247665543561244),(1802,96723400612524579241836600),(1803,25502392411),(1804,1035952722691031239),(1805,8121049124),(1806,96721961532285902089814048),(1807,129207382008003),(1808,574474002033287802400930152614),(1809,210015244607547),(1810,12618144951404268347417),(1811,210015244181551),(1812,6789122479188201242645),(1813,544986138285875268),(1814,1121523865061089433),(1815,1035941177617612999),(1816,210015244476471),(1817,3137899),(1818,213312571277340),(1819,25233924137),(1820,208915598762075),(1821,210015244632155),(1822,68310876623829394643009699),(1823,210015244501023),(1824,25636626463),(1825,193521361985568),(1826,1441211807900737568),(1827,51681945788441),(1828,572013783833624614),(1829,107212853936277),(1830,207265190436932),(1831,7748766872050261587590893558546460),(1832,202317522362416),(1833,9372081025207638753406),(1834,14430027799),(1835,8781713157805590405283),(1836,990909029500002452),(1837,233653469315113),(1838,1121514519010648211),(1839,1121517267924459667),(1840,89620667891861),(1841,1148520721666203814),(1842,1878051627987542084),(1843,1724948482445992016),(1844,8560262141533687939208),(1845,126457461932231),(1846,1076488969238724799),(1847,463922444504834121),(1848,1153061708111470767),(1849,140754603040975),(1850,41376886793488085464959554867162308762),(1851,138551150084245),(1852,65289410679062857648423062),(1853,7010591510958326538409),(1854,118761685508249),(1855,138553163677893),(1856,126452226555972),(1857,96720780940684426266247222),(1858,195720318345284),(1859,8781708649256550129839),(1860,196828017311814),(1861,1603391426896126037),(1862,1603407925409808509),(1863,12102100050225769652294),(1864,1441220604195168281),(1865,1441254147555000445),(1866,140754602746007),(1867,102265051635863),(1868,1715973724824600701),(1869,210019204194414),(1870,986399381552087186),(1871,860289795624386711),(1872,1035930181091786877),(1873,37782916801080429829070898),(1874,563006584109310002),(1875,1053963822665654466),(1876,12483739699),(1877,13577857590521580322922),(1878,4058770141606545367113),(1879,210019204194398),(1880,7933005284633897877655),(1881,38387453497865138430525490),(1882,837739358068785260),(1883,7342702750563246543845719276347490),(1884,792306108178139065286710886428),(1885,17046675559),(1886,17047535741),(1887,17047175336),(1888,571994493996662073095202496662),(1889,68725651447881),(1890,14020426318207704072264),(1891,1441220604396503085),(1892,10773362440047520178213),(1893,1148531167496429726),(1894,140201558532279),(1895,12212226498243695304722),(1896,120960977461407),(1897,128658296529007),(1898,118761685901513),(1899,12483272765),(1900,1765480879293579310),(1901,140203236245679),(1902,963877533245440151),(1903,7932955736241568268435),(1904,119860459299015),(1905,860289794953273506),(1906,8707921659766834151599),(1907,6287846589754574833312758975881266),(1908,1720444884026581047),(1909,1076460377775333538),(1910,574474001000288147571924598946),(1911,819742003801809045),(1912,121508518387863),(1913,986406529451737274),(1914,8818530073762952954042),(1915,1139531115335614620),(1916,7933005284084074922130),(1917,9335124487216131555484),(1918,75264155603631956639121576),(1919,130306423758996),(1920,12684927138),(1921,121510733455532),(1922,9408884439712907468966),(1923,990909029500002451),(1924,828762948696850455),(1925,5131989433243117727418520215707794),(1926,1139532216055341243),(1927,963870384338944063),(1928,264946674347497482404600463388),(1929,626468994619286449688080244892),(1930,139101912670395),(1931,1153061707843092655),(1932,175926021529625),(1933,140203236188335),(1934,873798944366583954),(1935,100065759666233),(1936,1121513418693992617),(1937,136903627808966),(1938,136901614297225),(1939,8523224525002509721750),(1940,8560095491302897246344),(1941,9408879910273146044591),(1942,229256563884123),(1943,127008828047506),(1944,8560118008201522495624),(1945,140204646006974),(1946,8523364136590219919510),(1947,8818584116956870533279),(1948,118210789040275),(1949,113262516986039),(1950,8523364145387923792055),(1951,9408915964910835785879),(1952,9408668240539762811033),(1953,1878051627853299780),(1954,9408879922918737649830),(1955,9408663729243554046105),(1956,8523301092793580413097),(1957,972894630654967954),(1958,1148531167496429742),(1959,118211795869897),(1960,1022438076189417667),(1961,986401580642582683),(1962,8634067138823836876949),(1963,140754602803383),(1964,140754603008183),(1965,8080642295315207233683),(1966,1071983718196101266),(1967,70125519893996081396629640),(1968,860287595661549730),(1969,1040450275608215705),(1970,66527701835817),(1971,9408897951063156121801),(1972,124835942883499305475727394),(1973,12544767872495180750916),(1974,117659959255191),(1975,136355146809412),(1976,1603410124566347844),(1977,118211795820742),(1978,11946746019),(1979,1144053410217951452),(1980,71939609590682877617750162),(1981,15503605923),(1982,1144050659156230239),(1983,208922913775708),(1984,1022646675111032281760608600102),(1985,990909029500354715),(1986,25703686185),(1987,1144052858179518559),(1988,9298212972024074068092),(1989,128107534688453),(1990,963886880972759098),(1991,1071983720075411619),(1992,1612417324895879368),(1993,1616860992884236361),(1994,1144052859253768360),(1995,1603420021513486404),(1996,1135035757078790212),(1997,70428046546350011233812638),(1998,1144042963649347784),(1999,102265185853589),(2000,1144040761672925309),(2001,139651869827258),(2002,238048428498969),(2003,8670965130570749173946),(2004,1062978719843868847),(2005,1720501515855061054),(2006,70730646904592900950057044),(2007,206720401080441),(2008,16913350765),(2009,1148531167496462510),(2010,1035927978377003071),(2011,932350138709885086),(2012,1035927976698961979),(2013,1144052860529082552),(2014,631420754997689814981354520740),(2015,15503679651),(2016,1053944575909773375),(2017,196271215050811),(2018,25502392380),(2019,233104854581307),(2020,1053968770870607997),(2021,1612347497383387177),(2022,1603350193397997645),(2023,986394983572717723),(2024,8117553791814291906722),(2025,71333560125763489681965218),(2026,1148549312391004318),(2027,1135024768069378134),(2028,128650981179448),(2029,968380584794800279),(2030,8080561217877531009178),(2031,41875469043315430606043839568937132179),(2032,1035930177400332346),(2033,17047568495),(2034,1121514518004285595),(2035,990912327766728866),(2036,1616862092395864126),(2037,71939757254719005989093563),(2038,229255557242954),(2039,1058466873409388702),(2040,1058466873409495202),(2041,990912327565402274),(2042,959377234770280594),(2043,995400533492850834),(2044,13208364209366475874383),(2045,8154447279961509675154),(2046,120409946628290),(2047,255041944849068353699174432798),(2048,8707723493685574607012),(2049,1071985367463542883),(2050,15168192695),(2051,1053962722549948575),(2052,986399381552070807),(2053,990912328840585412),(2054,9298276034506639769668),(2055,1135027515372822675),(2056,7158138430403755819156),(2057,8080633275471568978074),(2058,1135033562418299048),(2059,9445881502405955674270),(2060,8670992138421866250388),(2061,84627943571735746118361110),(2062,1139540462862442682),(2063,14094366432287129591914),(2064,106664641708181),(2065,589330793994154389098380648603),(2066,8338770589565932830883),(2067,11437801013271454957590),(2068,4464607518425329623081),(2069,1062978718233108643),(2070,8781713157804248031390),(2071,106663500767381),(2072,7969961822627082551445),(2073,837769594772381754),(2074,131407344656581),(2075,986394981894971547),(2076,1144045712428351647),(2077,846820508001989285834708910162),(2078,846820507485345285507434299446),(2079,986400480124199067),(2080,11806871062664293548092),(2081,846820508001719015980996902967),(2082,990910679572783257),(2083,5050864751123136243077158024700050),(2084,118210788843675),(2085,1135023666812919866),(2086,14020561426196525269084),(2087,106663500800151),(2088,927842140230459543),(2089,77077507475602246716637374),(2090,208919692550236),(2091,1135033556780425301),(2092,16913170525),(2093,1148549312391266462),(2094,126458669277252),(2095,13208688504274579939426),(2096,8523251547150365376687),(2097,69825901027369),(2098,1040452474900070587),(2099,15168135315),(2100,1139540462862295213),(2101,1053942376886517823),(2102,12618536773368748351561),(2103,1720503715952058462),(2104,71335294344902343807885467),(2105,11946778787),(2106,1720503712730832990),(2107,70730683861140239514165410),(2108,13577938637723626487916),(2109,69826169708617),(2110,138554169589859),(2111,209472669450308),(2112,210573390069828),(2113,954863184950042678),(2114,855786745148760218),(2115,1071985918628880557),(2116,138550948339804),(2117,99141657449598617896943640),(2118,121510263587013),(2119,1135035764394664004),(2120,9187528014428355788997),(2121,71335294173751263377039523),(2122,990909029634605204),(2123,9298145408133388263586),(2125,963880279943667784),(2126,8781708631663558746258),(2127,76473266012285061865775258),(2128,7010609527555859275949),(2129,6936818042713390014618),(2130,846779545692692634),(2131,8376877828248317688804182776365084),(2132,1135024762365206614),(2133,1135023662853578836),(2134,14020660505390139277336),(2135,66527702081572),(2136,6973698017312745242760),(2137,1531274456545517588),(2138,1697978020495474795),(2139,126456052408487),(2140,9445872506202220093627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264998,get4 s2264998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a4203804d1b89 0x368c1228f768903 0x42d43554245916e 0x1e8c68349479172) (w 0x36a46aa8d630476 0x365434a8a2720de 0x2d7c4bf89bf0c6a 0x213c502882d17e6)) (q (w 0x22c4355885110ae 0x192445b8ed31172 0x1454298855112ce 0x20cc602423b8c52) (w 0x1a546238a210422 0x215c5028b5f12fe 0x330c3558ad310a2 0x6f44a580f50b3a))) (q (q (w 0x17dc6d182450c52 0x36a613484d49a0f 0x8ec6838ed3128d 0x8ee45b8da3048a) (w 0x155c122c9650dc1 0x8ec45d4d079296 0x3116622842c8477 0x24f211dc23b117d)) (q (w 0x3396330868b19ca 0x19845e382390d29 0x39626d1c97f16be 0x2240064e5980ca) (w 0x3f5c4f088d69eef 0x2e0451d50999216 0x3e7c26c4b8181da 0x42ee6a788aca16b)))) (q (q (q (w 0x22f285ec35d2139 0x101c40e50bf876e 0x430e31988b8a183 0x43161db904b1a9e) (w 0x14ba863c1531b71 0x430609f813d2182 0x24005839d16d5 0x23d45ac88e4a193)) (q (w 0x29fc45e50cb91f2 0x433642889d71172 0x2bea54fca9f1245 0x325a14cc5cf0532) (w 0xeac45850cf8ae6 0x429e14290a6a1a3 0x292869c51109ad 0x1e3c6a782f30c52))) (q (q (w 0x2502052c32113ae 0x11047f550d58ae6 0x382670488669fd7 0x3e7a85ad0b50a51) (w 0x435e29484d9027a 0x436644a8199116d 0x413286dc4630a5d 0x425a826c8f920ae)) (q (w 0x11bc293505786be 0x233c2548842a12f 0x210e47088ff1216 0x42d23bcc7790fbd) (w 0x4f437d4f9b9f36 0x29d62988a74a1bb 0x13bc74b83d91591 0x3ec453a4ac9880e))))) (q (q (q (q (w 0x14a409d8406a1bf 0x2b4c1088694a1c3 0x31a02cc0590c7a 0x3b9a871c139027e) (w 0x3bd401b4ee784fe 0x439612f90c11336 0x123c7d88a750a4d 0xf344c14a758cf2)) (q (w 0x24ec29450e7879e 0x97c53a8037027a 0x8ec38186f90dea 0x20f6220883c9277) (w 0x29d638186f50475 0x311c6b183891d9d 0x20b45af86010c06 0xe4806885110ae))) (q (q (w 0x44c07785310d56 0x3ec4491852f0a4e 0xcc2398679091e 0x3b3e32988e10a2a) (w 0x403637c825f1e99 0x242c1e783cd1dcd 0x254c2e583c11ee6 0x167442b884f12fe)) (q (w 0x403446786ab123a 0x8ec53a86531d9e 0x167447087030bea 0x358a53ac93b123a) (w 0x180414a81a10ef2 0x3bcc4218da31066 0x123c7d889231f2e 0x2f1c28a84730cf2)))) (q (q (q (w 0x25fc32985cb0782 0x439437c47798b3a 0x15cc02c893c9d9f 0xf3c1e68983193a) (w 0x67c767890b0952 0x4034467827f15fe 0x311c5e385cb0ef2 0x25fc5228b970ca6)) (q (w 0x216c502882d16be 0x1aac4288857109e 0x23842ce8a7511fe 0x6f411d893b123a) (w 0x1f7202cc7030bee 0x169461047798882 0x14bc23185289277 0x3bd2026c04d16f6))) (q (q (w 0xc43424a758922 0xe7c0064c218066 0x408a77ac491091e 0x149c06f843b1296) (w 0x15442948f9b1c3e 0xacc39d800c9f2f 0x3e2c4b58407012a 0xce415088aa8567)) (q (w 0x25ae20386fb00de 0x24dc62583a7214d 0x16742548ae901fe 0x82445b88b11166) (w 0x5c0438e289f17 0x22cc006887f15aa 0x3e2c16082d31162 0x3e9c6058157115a)))))) (q (q (q (q (q (w 0x14c44b385570dae 0x3b32605c339138a 0xd8c1598c0b1292 0x3e5c37a86fb06c2) (w 0x216c38d8851109e 0x8ec02c85f50d56 0x25ae754896a8567 0x235c605c59d126d)) (q (w 0x231a714c8db11aa 0x131c19d88cb1816 0x6144d2500d9c52 0x302c4595023916e) (w 0x25ac605c8b71162 0x3e5c1598ea9125e 0x17d4355884f12a6 0x22da159c23b00b2))) (q (q (w 0x115c22d496b8b3a 0x185c80481d088b7 0xf043f041d18d4a 0xa3445b800d0b96) (w 0x194c0e886a70516 0x259c32481330aae 0x215c4bf823b0de6 0x7464b580590d56)) (q (w 0x254c203806f204d 0x3e2a7cbc6ad109e 0x22b47cb8f8ba01a 0x213c42d89c50e36) (w 0x3aa449786ad10a2 0x14c415985f503a2 0x74602c89670aa2 0xdf411b81230f11)))) (q (q (q (w 0x24bc605423786f6 0x7447678f571d52 0x154411d82b30cf2 0x403417a41d180b2) (w 0x21443c78f831c52 0x43843fb892f0d5a 0x9f4028831b1b8a 0x183435381330dc6)) (q (w 0x387c29380cb0c2e 0x17d402c81d10a52 0x40ac00641d18566 0x7460e885f68567) (w 0x21fa3c4c6551b29 0x37747284c0b85a6 0x215c5af88b91ca3 0x5c411982630d56))) (q (q (w 0x1fdc35385b902f6 0x8ec37a86db12ce 0x14ba7abc1d100b2 0xcc004843d01de) (w 0x213c7548f8a887b 0x2714456885b0e36 0x1bea7c5c6ad10a2 0x10f47ab8f9786ca)) (q (w 0x1642ab823b0066 0x40261b186fa9eaf 0x259a806d0c10df5 0x403429885511f16) (w 0x3d5c01b9009125e 0x1bea7abc0590476 0x2dec04c4f8b86c2 0x2b262038ac90a02))))) (q (q (q (q (w 0x2dee45889371165 0x24bc5648b9b1d52 0x3d5c01a80311f16 0x15440e885f50476) (w 0x2b2602c85570aaa 0x1bd27abc0331f6d 0x16411d8ac90dae 0x3ede5de86e29593)) (q (w 0x402458f8dc501de 0x3a5c2408fb69b8b 0x2dec2948407201a 0x3e0c6e28ea9125e) (w 0x8ec5648c1f0a52 0x7445cd85f500b2 0x235c86388828903 0x19544824ac99182))) (q (q (w 0x307e16388cc96f7 0x5fc6e2ce1b1171 0x1a1412c82530466 0x3b3c53a86d70db6) (w 0x3da43b34ecf92ce 0x386c315815f2046 0x22dc4588bc7074e 0x213c5cd88ad1172)) (q (w 0x215c4bf8851140a 0x82476787eb0d56 0x8ec298855112ce 0x17dc0de81d100b2) (w 0x194c4a384810ca6 0x1be202cc1d10902 0x154485a41d19cda 0x251e0a9888e8903)))) (q (q (q (w 0x2f12767c48f088d 0x1bea5e2c26b0cc2 0xcec3b14ecb9d96 0x1d8e13f83211a9e) (w 0x22ea751c5431d45 0x1dbc0c2405980b2 0x3da641588348edf 0x3e0e70f90370a51)) (q (w 0x3bc62938ef10a5d 0x1bd437c8a751cd9 0x23ec3338900a01b 0x408e76988be8ccf) (w 0x13bc81bce6b1de1 0x267c81b8f22a14f 0x429e85384f0a06f 0x2abc0bf800f179d))) (q (q (w 0x2d7c4f683fd1446 0x21a440c87cf160e 0x18e41e58d4f10ce 0x2a125e7c8e50942) (w 0x18e453d4a859f86 0x431e47388f51f87 0x235446983ab138d 0x2d6410c80a6938f)) (q (w 0x28144d489a70b7a 0x15bc2b987cd0f96 0x12847378d5f1726 0x167447883ab0796) (w 0x238a053c90b0952 0x20845884d5f81a6 0x2a1447950e195da 0x2a1631c80d31202))))))) (q (q (q (q (q (q (w 0x263a872c0d31c01 0x403437a90c11ce6 0x263e85386b70df2 0x2b8e84d8ae3165d) (w 0x16485386b72019 0x3b4c32a8924a183 0x1bd47ab8e6ca1d3 0x10f41f850eb8df2)) (q (w 0x29c47f50ed8fc2 0x43be2378650814f 0x17cc45e8a851abd 0xcc81c4a8580b2) (w 0x2a165428f949abf 0x380670090e51f11 0x3bc281cc5f31f29 0x43961ee83d9088e))) (q (q (w 0x14a42938e6b1fc9 0x2f3e5e788d4a1e3 0x353c43388191d15 0x29ec4694e8b8c72) (w 0x431c5e786391d16 0x29ee2fc82d9014e 0x26cc6dd90cf1279 0xa1c14288950e12)) (q (w 0x16743f984a90e7e 0x22cc6d18bcf960e 0x27b42de8fcd074e 0x21a44358819101e) (w 0x16742f98d4f10ce 0x431e45888ad0c72 0x3d3253dca7b117a 0x39c637c8e711ce6)))) (q (q (q (w 0x16486090a70d6e 0x1ae41b082d4a183 0xf6474a8037001a 0x25404b84ef07ba) (w 0x164860840709fe 0x2a1402c8a7b05ab 0x271c74588b0880f 0x431c02c40a7814e)) (q (w 0x162053c0a7117a 0x17cc80a498f931e 0x101c05389c7931e 0x289a053c059150a) (w 0x242c203c3cb197a 0x29ee75d88f11256 0x98c2e7800f1799 0x128455783cb07fa))) (q (q (w 0x1f3c31c859d115e 0x5fc4348b5f160e 0x98e433881913da 0x98a542cf9f13bd) (w 0x98e32986f50d72 0x2c1c1318b59115d 0x22b431c8d4f10ce 0x16453d85f91166)) (q (w 0x2a147664263917a 0x194c6ee86fb06c6 0x30c26b889515da 0x219c434881916be) (w 0x16742f985051a9e 0x3e5445680590c72 0x16405382630be6 0x16413185f31d42))))) (q (q (q (q (w 0x29c81b80c3917a 0x29e02c903900b2 0x30c05382d5138d 0x3e4c45c40a780b2) (w 0x22da061c8af1f22 0x18ac60340a7814e 0xb563158aec84c7 0x39ba4e3ccbd16b1)) (q (w 0x37f44804a7b8ae2 0x351439f4a8591e6 0x16f410c815f04fe 0x20641d589a719ea) (w 0x439c64e49a78f9e 0x269c84d88e71186 0x2c1c86585cb0b9a 0x16745ad88750fe6))) (q (q (w 0x271c46949a78cba 0x269e32e89a711ae 0x2ab42e582971c29 0x28144d4871b0b7a) (w 0x1f343e587d50a62 0x12845b78b9319c6 0x234462f83ab0796 0x24344798cb51202)) (q (w 0x130a14bc59d134e 0x32f486546a38d46 0x29ec45747cb91ea 0x1f3632e87cb1166) (w 0x3afc2f988b7117e 0x21dc74d49a780b2 0x42c40c78a2112fe 0x16746fe86290dbe)))) (q (q (q (w 0x22c400d88af0cba 0x259c4e3c8bf116e 0x2c8c85386b71772 0xb642f980a7134e) (w 0x271a53dc0591d7e 0x259c35e86b70a06 0x3afc2f990f1214e 0x29ec0538059134e)) (q (w 0x24767852e934f 0x29ee21e8a6a938f 0x271a556caed1129 0x18ac45c49c7963e) (w 0x15544e38ffa9727 0x39c4736848f0a4e 0x1645c586fd0df2 0x301e4d38bcd814e))) (q (q (w 0x2eec65ec31b1bb5 0x1bf460390eb0aae 0x338e02c80a7134e 0x2e2c36e860d0a55) (w 0x4f46718cf58dfa 0x1be45c5825f06ca 0x269c37e8c0721d6 0x22ba603c0a700b2)) (q (w 0x22dc45888b31036 0x338e1d586a29037 0x22bc5cac4a91729 0x14c445b88b11166) (w 0x43ac1b2813d19ea 0x301c2f9898f179a 0x2e2c37e86f904be 0x263e0538059134e)))))) (q (q (q (q (q (w 0x43c099894b1ea9 0x1adc26a852909a6 0x29c4c7821d0aa2 0x1674671405980b2) (w 0x263e74c9054814f 0x140c4d3c2dd0d89 0x301e28586c4979b 0x1b0264ccc9910e9)) (q (w 0x3aec45e4ce380b2 0x4fc40e852e9cdf 0x207627f8037027a 0x1cfc745c4a91165) (w 0x3aee2a1905510ce 0x1c242c985731279 0x26cc43f83a702a6 0x1b142858d9d178a))) (q (q (w 0xa141438e8d1166 0x22b435085430642 0x1fcc3f388191d76 0x21ac4078867160e) (w 0x164458854320aa 0x3a3275dc8b70b3a 0x3f0c7624e8d9032 0x3a362a18e8d10ce)) (q (w 0x3aec02c8b131162 0xb645e74ebb916e 0x3aa41d683a713da 0x2f147058819101e) (w 0xc84433886b1d46 0x22b44598a2f0c72 0x2f16458859d0a86 0x13fc2108f25131d)))) (q (q (q (w 0x40525e7c5431d1a 0x3a3675d8b2305ba 0x22dc5e28bcf1161 0x2f1473f84871d1a) (w 0x22f475d88b700b2 0xf0424a8416978b 0x9fc1628aa8979f 0x3a3685589009553)) (q (w 0x2b0c75dc9fd1551 0xb1447a88c5110e 0x3b1626388c5110e 0x1bea7c9c33b1101) (w 0x3c56f4f959eae 0x2ba405584e70742 0x1e6c4e287530ebe 0x1e41628aa90f2a))) (q (q (w 0x21fa3cdc4a902a6 0x15c431b4fc3858a 0x19ec40e463791ba 0x1bd480686f91ce6) (w 0x39ce3ab80da903b 0x2f147fdc6fd21d5 0x22ac3cd887ea073 0x143445688b31162)) (q (w 0x1e6c16e8dda8f37 0x155c2528bbb0636 0x4f467a85310aaa 0x97c81c867906ca) (w 0x20743608b8b0df2 0x2f1402c86fd0d7e 0x149c2ab8a7a8f37 0x122c20d8b8b091e))))) (q (q (q (q (w 0x1afc40e8e6d0a1a 0x1643608f2518aa 0x2e2c3cd83631336 0x39c45e286fd0df2) (w 0x1e6e5e286fd0f36 0x220c460857116ad 0x207646b8f8d11c6 0x1e844398fab117d)) (q (w 0x22c411088b30952 0x22e253dcea9103a 0x3f9429784231b2a 0x20b445b8a270782) (w 0x2d6c43a8873160e 0x18ac6fe4b579da6 0x235446e88d319eb 0x13fc45f8ed316ae))) (q (q (w 0x3eb67d6890096af 0x23e448086670f95 0x12a414b89048ccf 0x2e6c5ab8a7a852f) (w 0x439485347cb8f36 0x29ec3e584f109de 0x2f142aa879b1736 0x23ec2b88b908f97)) (q (w 0x29ee74588f911ea 0x29ec00b82970ccd 0x3aa45ad88750e7e 0x3afc16e81bd1736) (w 0x22fc45682979da6 0x1f2c75f82dd149a 0x199e5e2879b00b2 0x1f2e5ad8c991165)))) (q (q (q (w 0x21fc74d85711699 0x29ee45f8ed31166 0x22c45c98dfd115d 0x13fc45f8ed31736) (w 0x16416c86c514f6 0x3afc3cd86670a62 0x142c7ce4a7b8f36 0x2c8c16d8b578d8a)) (q (w 0x199c3cd805914f6 0x13c475884ee8ccf 0x11943274a7b89fe 0x2e463e588b08c9f) (w 0x326645f8ea9103a 0x193c37181110661 0x2e465c888be8663 0x236c46b8f8d0c6d))) (q (q (w 0xae413e8b910c6f 0x9474b80ef027a 0x14a42938b1f0662 0x22fc7698c9905b2) (w 0x2f145cd86671d7e 0x13fc7174b918f36 0x3bc27884f70066 0x2c7c19880251d2e)) (q (w 0x2f145c885290a4e 0x410c46546678cce 0x22fc14b86669723 0x22fc31b879b178a) (w 0x1e8214bc79b1d52 0x1645ab46379736 0x1e6c333829705b6 0x246467a88ea852f)))))))) (q (q (q (q (q (q (q (w 0x3afa64cc8f916af 0x199c14b8a4d05ba 0x301a14bc79b00b2 0x1e6c45f466785ba) (w 0x38be4b5873e980f 0x3eac45988750952 0x3aa440e82211162 0x63c7848cbe903b)) (q (w 0x21d4724827d0fe6 0x3a6c2b883410f96 0x19742ce88b11166 0x22dc75f82d9115a) (w 0x1f2e603879b103a 0x1643e586671d7d 0x1f3445b46678f36 0x37d2333cc070cce))) (q (q (w 0x424c119800d0c3a 0x14a44b386db0dae 0xb7c68681d703a6 0xcd46518f250166) (w 0x1afc77883d908be 0x13fc27884ef0d8a 0x9ac6498ed883a7 0x1a642cc859718c6)) (q (w 0x21fc5af880f02a6 0x1284375887710f2 0x19742ce8dfd0c7a 0x301c45888af0682) (w 0x199c0e990a70a06 0x22dc5e2829700b2 0x15c45eb41d3915a 0xd2433786ee83af)))) (q (q (q (w 0x13842b78430852f 0x24f21c8c75f0722 0x36342e644318cbe 0x66c2e646678cc2) (w 0x52c2c9419b8cc2 0x3cc23cdc5730cdf 0x1f2e40f81a506c2 0x1f3619f814b13ed)) (q (w 0x8644a6858d0d35 0x16341c042198422 0x9ac4fbc699103b 0x15cc6728a65067a) (w 0x21444e284b50982 0x213c522885716be 0x216c38d8859101e 0x631e80010d56))) (q (q (w 0x1c9449e819b0e09 0x8c43ae44b58e4e 0x1d762268d628983 0x134a397c0350e5d) (w 0xb941104a658aa2 0x6d60da8cb08443 0x34aa568c5b315a1 0x3e9c70f4bc58462)) (q (w 0x318e2e290e8980f 0x3962672c67b2179 0x14cc5724d2b8aa6 0x358e0058eec95cb) (w 0x66a6c6c4d11ea9 0x804326419b8b52 0x39662d98f8e8c9b 0x27a23d5c3cf0f55))))) (q (q (q (q (w 0x3c2c07945838b06 0x30e2e280c281e7 0x24a24f4c4a918d5 0x3c545b5492981da) (w 0x2fe7cf80be98d7 0x2f12758c28d1dbd 0x16d480c4bc58982 0x3b7e324909e9db3)) (q (w 0x3792326c28f0c99 0x1c0794de585a2 0x1cae255872a81e7 0x33d26f7c5f31bdd) (w 0x18d42164eed8caa 0x347444f4f099b2a 0x3c2e5938b0e9a3b 0x36e27aac1d31175))) (q (q (w 0x54c1628aa90e96 0x77c12781ba8e97 0x34c4674f8f83c6 0x110c100800c9f4f) (w 0x111c0058204a033 0xc5c08d89292032 0x118c60782f90aca 0xc407585290a5e)) (q (w 0x40e67d986f8a033 0x1ba419c86531861 0xb640dc50938dda 0xafa84fc2b9057e) (w 0x39d614482b91cea 0x1c92853c2f921dd 0x3704665c7311996 0x20e443a8ddf052e)))) (q (q (q (w 0x12a441383cf1016 0xf341d742978b3a 0x167451f85cb188e 0x37061868622947f) (w 0x149c29782f921de 0x42ae6cd84410cf2 0x16d4858c4430c4d 0x339633d81ff19ca)) (q (w 0x269a85ec44306d5 0x431e28590c18be6 0x432e01890bd20ad 0x35da867c0eb109a) (w 0x3396672829101da 0xc926bbc35f219d 0x22e47bf8ddd191e 0x35dc01b43258a86))) (q (q (w 0xc9467290ab191f 0x22c445e80d3117e 0x1aa47aa88b71166 0x42e685c86dc864b) (w 0x2b1a872c26b0d29 0x15c86a4af995f2 0x2bbc6de8bc7074e 0x1fcc58385bd1b72)) (q (w 0x1e425488190e9e 0x16c3aa8ad49b73 0x1d560a9879b185e 0x151464d8345185d) (w 0x9c413584990eaa 0x20e47288c470d26 0x54c6dc87af1016 0x1b04455887f0582)))))) (q (q (q (q (q (w 0x2e6c2f98def0d8e 0x377475688af1172 0x5343d24755916e 0x21fc0e181c10fb2) (w 0x16fc31a87a9178e 0x1d3c583871b18a6 0x20e442088ab1032 0x2254556827321c2)) (q (w 0x22c475688af0eaa 0x22e46ee88b71166 0x2e6c31486c905ca 0x3d5437e90b91a0e) (w 0x29020e0c3250d52 0x70e32a84a11666 0x2dba192c28915b1 0xdcc34c47558796))) (q (q (w 0x52c2cb47a98dde 0x202c3d485969483 0x164a3d4c8751072 0x3894708414f829e) (w 0x22544188d6b0326 0x22ac14483250576 0x2884037818f1306 0x12a43f98b07197e)) (q (w 0xa5a0c9c3cd079e 0x209c0c9880b192e 0x22fc2548cc30ae2 0x22dc45988b112d6) (w 0x64e3548f550382 0x7062a485471bad 0x375c0a585730b2d 0xa5e472821f155e)))) (q (q (q (w 0x37a22a3c35f0df1 0x375c34c46a9879a 0x326e14482b6904f 0xe02413c4a1104d) (w 0x36226b5c34304d6 0x14c42c786e30636 0x3626314880b0f5e 0x1b8a6dccd1f0409)) (q (w 0xe0418d858f0d2e 0xda34bc53106f6 0x36f66728d9b219e 0x27926f4c5250629) (w 0x150c57a4e2584e6 0x70c4914ead8952 0x100a86ac91d11e2 0x3a3447c44039cfe))) (q (q (w 0x439e76986ee9d1b 0x240447d82631139 0x43ce1ad881ea1d3 0xa7a6c7cd8f0fb1) (w 0xa046b84b37966e 0x1f9c39f84c30506 0x37a66f489849ae3 0x2d044a586d71a51)) (q (w 0xa3c148800d0886 0x43de50782baa1eb 0x380a87ad0f50d4d 0x380e36d8f150876) (w 0x16d42db800d1702 0x341c85c50f5a1ea 0x1afa85cd0f51a0f 0x43e627f90f58be6))))) (q (q (q (q (w 0xefa85cd0b91179 0x23c3f250fb88da 0x43f611883368fcb 0x1b2420190a71c3d) (w 0x43fe12981e08807 0x100e85c8403194d 0x44062778e6b0a4d 0x632881c22f0319)) (q (w 0x303c4bc5105845a 0x16d42db800d1702 0x100e85c86c90806 0xe6485ccd0d0a5d) (w 0x1e62883c4ef09e2 0x389444b510996be 0xc2c0e54e25919a 0x31ac36b852f04ea))) (q (q (w 0x23401b855512ce 0x13c4880839907c6 0x72e147800d09de 0x247c4798eed1249) (w 0x72c3534c6b9736 0x29342f98b231a7e 0xc420e5c19305ba 0x23436d803506da)) (q (w 0x13bc278910107da 0x443631588cca217 0x443e4658eed1185 0x442a888ceed115d) (w 0x442e35285b902f6 0x444e37184711e29 0x72c885839b09dd 0x17cc5918d3f0ac2)))) (q (q (q (w 0x100c0c982dd149a 0x26740b482a68397 0x10b43ef878d047e 0x1a54349827108ea) (w 0x2e6c88788cc847f 0x1e367698a96885b 0x1bc3c690d90549 0x1e36455834709e2)) (q (w 0x22ac54bc2c31129 0x228a3c6c8bf0f1a 0x2c8c3c650d985aa 0x72e20181930396) (w 0x2d5c55ecfe91579 0x3440f83391172 0x2e6c27783c10736 0xd5c73d4fe99da6))) (q (q (w 0x3fa46354e7b8512 0x240455e88fa9fd3 0x207c19c8fe911f2 0x13bc1e0839b001a) (w 0x100c16c86c50be6 0xc427f4c193170a 0x1afc36286db055a 0x13c414485f92202)) (q (w 0x9ee114827aa217 0xf7479d8a510622 0x340bb817b2216 0x2e1414484ef0736) (w 0x223c72388a4a217 0x1b6475b510f91da 0x3fa48854eb78c52 0x3fa620185610326))))))) (q (q (q (q (q (q (w 0x14bc29480331d4d 0x13c48838d0d0132 0x289486c8918a217 0x442a86ccb0716be) (w 0x100c0c981cb1fd2 0x124c2aa84a68397 0x14945dc4fe98a4e 0x5ec79883170d6e)) (q (w 0xe7478a800d034a 0x25c01b8fe90866 0x140c27f801b09ee 0xb6473d8b850512) (w 0xe6c78e8324834b 0x6965c281a509da 0x5b412681bb1bb1 0xc409f8315210a))) (q (q (w 0x6c7f284f70132 0x16620ddc50309fe 0x2312192c94718da 0xd1c55e44ed885a) (w 0x32642e58a01064a 0xc962768b9b1da6 0x6ea4a3cc6b1201 0x259c1928f150782)) (q (w 0xe3487885310aaa 0x6ee0c984ff0a06 0x226a192cb9b1931 0x28063158eed15da) (w 0x31b41d588a91b09 0x22a6476888f114a 0xc945cd8ed32222 0x15840d288b11da6)))) (q (q (q (w 0x72c27f89470a06 0x6962018193071a 0x280c4548eed1135 0x69427681bb1f5a) (w 0x13fc4a38ed3064a 0x2e6c1c681cb0a06 0x2d5a0d2c4030326 0x2e6c7298e011da6)) (q (w 0xb645ed41bb9d1a 0xc4413d82608397 0x3cec01b81fb035e 0x13c453d83dd012e) (w 0x6ec0e5828909de 0x69437f85610326 0x1bfc87a41cb8806 0x100c0d281bb04c3))) (q (q (w 0x14bc753852884f7 0x1e32454cd0d09db 0x100c0c981cb04f6 0x9ee08d806c8397) (w 0x6ea3c6c2050629 0x100c0d281cb09fe 0x34d20d2c1d30326 0x35143d041bb85b2)) (q (w 0x18ac4ca89a503ce 0xb1446241cb905a 0x17cc5e64403910e 0x107423384a4928f) (w 0x39ac85c441f883e 0x22a2501c4ef09e2 0x13bc278910707ba 0x2d5e65685929153))))) (q (q (q (q (w 0x2ee66928fb50dd9 0x2f6e45e85431efd 0x2d5a39dc28f0e75 0x3f942974c6b901e) (w 0x1b3c3198a9e98db 0x22427946338da2 0xe741cd8c6c9933 0x376639d8a7a9a4b)) (q (w 0x2472700d0a3062d 0x43dc63a4e8da09a 0x34d2753c08f05b6 0x16746fe4d3589fe) (w 0x943284f1d91e2 0x39bc45b4fad804e 0x266c2478c6c9cdf 0x1be42a3835b1cda))) (q (q (w 0x3ed637e8b8b1a0e 0x13ba826c0332031 0x345470c8e630d76 0x38661ad86f91b2e) (w 0x413470c90ab1f91 0x3ed41448b85117a 0x38660c981a503a6 0x25f41af90cf1841)) (q (w 0x3c7447f50858066 0x2c1c41c8eab0e6e 0x31b41e085cb1046 0xc946e9856508c6) (w 0x3ec45cd865304b2 0xdc1ae8ce50df6 0x3ed48428e1921e2 0xc960c981a503a6)))) (q (q (q (w 0x3f244788eed1245 0x42ac5cd88b1116e 0x6940e98fb5064a 0x1ae465143258326) (w 0x3a9c0dd8e630032 0x2cc2104c6d89fe 0x2fa40644ca38d8a 0x264651840b0d72)) (q (w 0x39fc072815718da 0x964006828f0632 0xd7437d900f1a2a 0x1bf42439085006e) (w 0x13c41ee83d91d2a 0x74c19284ff09de 0x42f2064c193034a 0x320c9c0310066))) (q (q (w 0x64c075900f109a 0x23447d388ca834b 0xc96069888c83a7 0x1afa5f4d0a91209) (w 0x24e40064c6d8bf2 0x7c64bc81fb03e2 0xc62117c22f0315 0x28b2651c2bf0fda)) (q (w 0x43644344a2d8522 0x194c4fa4e1990ce 0x345e68b8e009d4f 0x2242776c5a50c05) (w 0xb6473d4325864a 0x179a78ec0371cf7 0x37da7d3c5e50922 0x37de2aa8f15170a)))))) (q (q (q (q (q (w 0x3ed6247848d0bc5 0x3f261f589930019 0x428e2f38d150bc5 0x14a4854c39901d6) (w 0x17bc4bc8fc90a4e 0x2d064a58b409f93 0x37f2867cb6f11d9 0x231446188cd0b3e)) (q (w 0x239c84d8a0a9bfb 0x22e42cf8cf5150a 0x87c7338ee89417 0x37f450588f51202) (w 0xf042f286531726 0x17bc1b5839f0356 0x26243434a0b8192 0x259c1cc85250bc6))) (q (q (w 0x345a08a0b150b 0x1a9c13e828f0522 0x155c2aa83bf170a 0x3242f78fc90a62) (w 0x2d142aa89789417 0x282c733c5af1a16 0xb646084a0b8192 0x262c32486e29dd3)) (q (w 0x37b27e4c6a7162e 0x1a9c29385292152 0x436606485ef2153 0x155c4a581f91bd1) (w 0x37a62aa8f1512ce 0x2a142f381ab06d5 0x1a9c6f48ded07b6 0x282c06485ef21b2)))) (q (q (q (w 0x292a505c0c91cce 0x22cc6fe84a91566 0x3f8c45888b9117e 0x262c3718629150b) (w 0x3f245c286a704fa 0x262c2f690a89317 0x1a1c1aa498b8192 0xe7c29289891567)) (q (w 0x2a124c4c9671bd2 0x1a9c13e8b851726 0x358a4c5c98b1bd2 0x37b44c585ed07b6) (w 0x282c0648b850d4e 0x3244bc8d0a9317 0x399e5a28d0a9417 0x3f262d78a0b0aaa))) (q (q (w 0xda4c5c0c91316 0x387c0068c310cee 0x42a680780c9034a 0x2e14353827d1509) (w 0x43664c590a91f62 0x179c2f1825d0d0d 0x43c41ed8ca6a1e3 0x42a486c85ed21ef)) (q (w 0xda854c98b0192 0x3240d2c1a51a96 0x426c868907ea1b3 0x21844df8b8520ea) (w 0x3e247d885310d9a 0x42a485390d91ca6 0x69487b50d19316 0x42a485390d10bda))))) (q (q (q (q (w 0x403c685898b0192 0x42724c5c0c91316 0x42764bc86751c3e 0x22bc45c8b5f1905) (w 0x22ac1a386eb10ee 0xadc24790469907 0x411e0d98ad1177e 0x22fc32b862b1905)) (q (w 0x37b400690471172 0x262c4bc80c9213a 0xcb41838e3ca153 0x18a47f18c829c7b) (w 0x320e7d381b3117e 0x389646385711c49 0x22c44578fe319e9 0x326c45c8a850d3e))) (q (q (w 0x177471e86e10d72 0x14ac3148c830bde 0x42a4244848d2226 0x25e46f6800d0776) (w 0x1776064898b213a 0xd4019840d0a4d 0xd1c84086ea950b 0x3e2457188b10756)) (q (w 0x3f8c571cfb11c4a 0x3244c990471907 0xeac8744e259ca6 0x41d4571909b0dce) (w 0x69c0d989bf20fe 0x734319902510c2 0xac0fa83110636 0x1234238852b01ca)))) (q (q (q (w 0x346f68e250912 0x3ec454283bb12f2 0x42747298f890c96 0x2a142ee80c91316) (w 0x10347f441b39316 0xa446f68ef507ca 0x15541df86a7051e 0x73606480350066)) (q (w 0x329c2068e7f073d 0xeee0e680350066 0x403c1dd83e5146d 0x262c06481b3039a) (w 0x22e460e88948367 0x264c77e83a1117e 0xf7c4bc8a85001a 0x17b4533848b0cea))) (q (q (w 0x32401a80330366 0x3f0c54d43bb9316 0x1e43f143bf9156 0x23444498ae91f86) (w 0xe841df8901121a 0x9f41488be307ae 0x264c353852f1eda 0x155c6fb81571dd2)) (q (w 0x3e9c0c78fb507be 0x6cc2f68a670ca6 0x3244c580350066 0xf5a1dfc3bb0a62) (w 0x29ac77e44899cfe 0x403c244800b1326 0x299c24583bb077e 0x3240d985ed07be))))))))) (q (q (q (q (q (q (q (q (w 0x6ce4c580350066 0x403c4bc8d1f12cd 0x16c42d9800d01da 0x6ce06481b30d4a) (w 0x2e141478c871fc9 0x14a468583bb8d4e 0x262487843bf92f2 0x37b41dd8c871fba)) (q (w 0x2e143538b45051e 0xeee4b385551bd2 0x15541dd85af1ccd 0x2db468581cc8777) (w 0xfa427784f709fe 0xefc2aa8f150776 0x374a0e6c0c90366 0xe7c231856520ee))) (q (q (w 0x383417c800d190e 0xefc85381a50777 0x7348078d0b1cfe 0xeea0d2c0c90366) (w 0x39fc68581a51806 0xefc0e6900f214e 0x3220d2c0c90366 0xf944a141b39a16)) (q (w 0xeee1ef8efc839b 0x3ac85183990019 0x5021dfc5270a52 0x43c2244c09d02b6) (w 0x155c2978b410732 0x3435383bf0616 0x17765a0800c8aab 0x97c319c25b0bd5)))) (q (q (q (w 0x177400683991566 0xc2c294852f0aae 0x419c2aa86a7170a 0x180471986ea8aab) (w 0x177612f86868aaf 0x6940648fbf0aa9 0x24a22aac0c91f92 0x3408d82911c02)) (q (w 0x303c23184430aca 0x17923f1c5290a5e 0x250e8518a0f1336 0x37b23f1c0eb0fc5) (w 0x3ac826852f0732 0x3244a187e321e2 0x323f1c555034a 0x15947d4811b1252))) (q (q (w 0x14a42318443214e 0x24a62aa81a50a5e 0x3470f90a712b1 0x69449480ed061a) (w 0x18cc55949298aaa 0x303c2238d750732 0x14bc294846305f2 0x1f8c49485dd0aaa)) (q (w 0x320a319c0c9034a 0x283c1ab85eb190e 0x18cc07580ed006e 0x394c0d285dd0bde) (w 0x3243f185ed1252 0x40644a145dd8aaa 0x177414785550192 0x440c6a54633834a))))) (q (q (q (q (w 0x32480c80370362 0x17bc2ee8555051e 0x2b2a3f1c0c90c66 0x6c40c6802905f2) (w 0xa3c00580c92032 0x18cc2f785dd0fc6 0x2d120d8c5550192 0x282c0768555a1b6)) (q (w 0x3240d885af0366 0x1a9c55b800c8363 0x6c60d281b120ce 0x2b420d9c1f5062d) (w 0x6c22eec48f091a 0x18ac2ab41b19c1a 0xce445f8fe31172 0x108c2d7859b034a))) (q (q (w 0x16c400680ed0a5e 0x6960d880c90b66 0x1594102811d1475 0x9c60641b185f2) (w 0x18ce60785288aaf 0x1556076855512f1 0x17923f1c739115d 0xc62127c253049e)) (q (w 0x26266f689299b72 0x22aa4c5d0cf11f5 0x1b3445e49939492 0x1c4a54dc9d71417) (w 0x2cc43744ab38942 0x26260188988956f 0x2b2e33e83e50bc5 0x2b2c4a18edb006d)))) (q (q (q (w 0x3e944424ae3801a 0x1b345c3886d1136 0x2d064b18b889663 0x6c25a2c35d1db5) (w 0x19f422084331716 0x3b44bc80370a5e 0x3240d28b45000e 0x7345c58e7e8363)) (q (w 0x694064867d001a 0x30362cf8cf496db 0x6945a28b6d006d 0x6c468581b10192) (w 0x20dc5c441b18192 0x3247df81b096db 0x341ed88648363 0x21a45524c0f8cfe))) (q (q (w 0x30a260ec7e312e6 0x2c01b83eb0cfe 0x320e2d885e49853 0x14a431982f90f19) (w 0x1e36075835f0062 0x1e3414786330625 0x3ac2a38bdf0dfa 0x3240d281b106be)) (q (w 0x149c089843c8363 0x110c74e443d8a5e 0xb647108bc28c67 0x19d441e4cf5835a) (w 0x33fe33b8cfe907b 0xb2403c879d0f25 0x1a4a3c9c3cb0332 0x30c45b479d9a26)))))) (q (q (q (q (q (w 0x344e32581328187 0x1b0c36085050bf1 0x141487a4db985be 0x33a468984d69bef) (w 0x97c37c4e0d8d7e 0x37e40994e218dea 0x14bc86484ec9c4b 0x2b0a719c365027a)) (q (w 0x1be24fec97113fa 0x1fe2561ce211c66 0x2b0a3c9c7930d42 0x1be23fcce212072) (w 0x1fe671087f91e9a 0x23c456088211b09 0x141416c80c3114e 0x43ac02c86bf0d82))) (q (q (w 0x1be44cd8f230ca6 0x1fe410e86f50066 0x8cc0b881889043 0x5c610e864b04f2) (w 0x141406190d51215 0x34fa561c2691c1a 0x5c45618e0d8a12 0xc041868fb10d4e)) (q (w 0x14bc78188210616 0x266c2478f230a4e 0xd437c86f5043a 0x189a0b8c7f90066) (w 0x33ec3118cfb1bf2 0x208610e90148ff3 0x1bd4561c679130d 0x341c6de81711042)))) (q (q (q (w 0x1bd2410c1711042 0x39c44104e219faa 0x3a6485d482182e2 0x22443a5890a9c7b) (w 0x38f4729c8e1119e 0x22f4298898e9ccf 0x19ec1b2813d0a52 0x5c410e86f90dea)) (q (w 0x165a4c7c8211c1a 0x151c7104ef590c6 0x338a0b8c17119ca 0x20840b8898f05b2) (w 0x22f431c8e3c82e3 0x263e03084d69043 0x345487f4ce3801a 0x2c7c74e4e21806e))) (q (q (w 0x38846cd848f0a5e 0x304a6cdc6fb00b2 0x3db6004800b0526 0x36a659a8f031b51) (w 0x271c74e90351e95 0x271e6d480291842 0x3e260b886fd1041 0x5c47d2c6fd2029)) (q (w 0x16428486c505ba 0x16743c94f899f12 0x2abc2b981c08f27 0x20dc6b685970b32) (w 0x277a0e0c4a11012 0x415c006803701da 0xcc86549df99ca 0x45408b84d49adb))))) (q (q (q (q (w 0x19e47f54fc982ae 0x33944ef80370b6a 0x30c4efc73b1ada 0x35b60b886fd1f12) (w 0x3fac29785b51f9d 0x29fa7eac6790882 0x28144eb8b8d0a62 0x3f7640c89ec971b)) (q (w 0xf341e78983047d 0x311c4ca88b306de 0x2c944ad893b0d2a 0x20ac4d486550d02) (w 0x281441b881512a6 0xe8445588b91d0a 0x145445b8fb11e96 0x8fe1c6850505ca))) (q (q (w 0x22e432a90e11129 0x430445b8b9b1156 0x277c2828fb1047e 0x35b47c481710dfa) (w 0xdbe1c98ffc847f 0x22e439b88371751 0x1a0645b8ddd115e 0x339439d8fd5006d)) (q (w 0x1bf484286811057 0x1b52340cf8902e2 0x111c29385311c32 0xc44329831b0aae) (w 0xd740fd828f0df6 0x3d6c01b8fb1001a 0x22a47a783d92182 0x42141e0882b0d02)))) (q (q (q (w 0x1bf411f84fb1e46 0x1bf445e8f8902e2 0xd6c6de41fb82e2 0xb6c02c86c4847f) (w 0x1bf40fd823f0a12 0x336c006468182e2 0x30047668d9b0fee 0x9425390ed07de)) (q (w 0x6c3e58cf70052 0x1bf411f868100b2 0x387a3e5c1fb02e2 0x1f2c415cffd0996) (w 0x1bf411f80590d8a 0x3b2a3e5c17103f6 0x258477880910c2e 0x3004006828d158e))) (q (q (w 0x9425390ed07de 0x20ac3e58cf70052 0x1a0402c86c50e86 0x7ec37e80c3047e) (w 0xd8413c47cb82e2 0x184430e86fb0466 0x9a4563852f0c2e 0x8fc19984d71e96)) (q (w 0x36a40b886fd03f6 0x185e3148e84847f 0xe847fe905d1c3d 0x62435d8681047e) (w 0x5c40fd874305b2 0x22f2061c0c30f96 0x30c0b886818dfa 0x398c0bb8d928187))))))) (q (q (q (q (q (q (w 0x1f2e02c8d97170a 0x2be406185051e95 0x1f2c362482b83f6 0x7ec0618f210a0a) (w 0x22a63f682be8f97 0x16e40bd81771945 0x277e1ad8b850512 0x277c6c6908f09a9)) (q (w 0xb6c41583a10762 0x14140b886fd0f96 0x8fa415c1fb0186 0x20ac3a181890a0a) (w 0x1f2c16d80c31e42 0x349c20f423f83f6 0x14c474088bc93bf 0x8fc1d089df1292))) (q (q (w 0x20ac3e586b91e4a 0x5c437e80c30a0a 0xe6c82940c383f6 0x7ec81b835b170a) (w 0x8fe0618f2309f6 0xe8418d907f0da9 0x3d2c4db88bd0a62 0x9647d889c7198a)) (q (w 0x3b3401b87430df6 0x25c11f8f4f14f6 0x2c8c27d899f012a 0x5c437e81fb0186) (w 0x2e142e986fa8187 0xda0b8c0c306b6 0x3c6c33e85db1e82 0x10342ee800c83f7)))) (q (q (q (w 0xd8c74e8037047f 0x176e78d81fb0df6 0x176a36acb0f115d 0x4cc26b806102e2) (w 0x319436286fd0c96 0x24a20b8c0c30a12 0x16cc15c8f2b0fda 0x176e1ad8b850512)) (q (w 0x2b1c02385d70575 0x1b1426b8f4b051a 0x1adc7ac40478186 0x6b4798428d8186) (w 0x8fe11f8e9c8baf 0x3dea3e5c2071fa5 0x1f2c67b482b8516 0x175c13c89c78666))) (q (q (w 0xa3436086fd0c96 0xa36061882b1e36 0x300601b83611e2d 0x176c00d828d008d) (w 0x344a023c0c302e2 0x149a146c6c519d2 0x36341468ca38996 0x5c42ed804719f6)) (q (w 0x403c7a540478186 0x151c600417194ca 0xd6c0b886bb1432 0x3f7a0b8c2db0186) (w 0xd410382790c96 0x153c134800909da 0x299426984d71e96 0x81e061882b0312))))) (q (q (q (q (w 0x81c35d8f590185 0x5c616c82db02e2 0x16c46fd854f1fa1 0x33ec061882b170a) (w 0xaa435c85e6840f 0x10f476686a70df2 0x33ec1b78ffd0b62 0x11c0618171040e)) (q (w 0x1f747818526808f 0x19cc563800d0886 0x30c41580470b5e 0x5c67e48df2808f) (w 0x20dc103c9d71efd 0xdbe45e828d955a 0x5c487186fb0ca6 0x134c7d8801d0a62))) (q (q (w 0x30c2848d7314ca 0x2e340e04171808e 0x21fc45788b902a6 0xa4435388bd1166) (w 0x5c45328fb11e96 0x12260758488887b 0x342d88ae306be 0x25e426680528bb7)) (q (w 0xa440769057013e 0x154c1df47dd8012 0x342ed85b11596 0x1bf479881a70fba) (w 0x30c5a285ef0d82 0x154e50c9038877f 0x2b8e06185db968a 0x1bec33e8489006d)))) (q (q (q (w 0x3cbc7de4489968a 0x192c01281890912 0x2b8c37e87dd0dfa 0x30c7df804719ee) (w 0x5c400d843d077e 0x16c435343bf808e 0xfaa21ec293001a 0x17a44a184898b62)) (q (w 0x3b6c37a825b0d6e 0x3e523eec0370cfe 0x11c3ee8c018cfa 0xfac2f147dd8186) (w 0x2ab400585b30ca6 0x192c7d88279138e 0x339a4e3c86916be 0xeda66dc69315da))) (q (q (w 0x3aec78c49c7938e 0x229c47088910676 0x271e4e388cf1216 0x2d7c41789911d55) (w 0x3652673c3b710d2 0x229c4918aed1ed2 0x14bc2118d2799ce 0x1be437a813d0ca6)) (q (w 0x15447d889c70d6e 0x11c60081710a62 0xefc06187dd0062 0x20bc7e38ac8938f) (w 0x1cde39b8d950e9a 0x241c46e874b111d 0x394c42f8737119a 0x1bec37e86531f62)))))) (q (q (q (q (q (w 0x435c02a84230df2 0x11c4e384d90a4e 0xd5239bc171077e 0x14bc00585b10732) (w 0xc437d813d09da 0x1c6c0238e928e97 0x15472983b710da 0x299426984d70a62)) (q (w 0x5c41df80470e6e 0x14bc1cc88648e6f 0x1d3637d813d09da 0x230c4428e9111a5) (w 0x21b45af871b1562 0x1a4a1dbc3b710d2 0x22442508aa92212 0x233c48588f111c2))) (q (q (w 0xedc2988cf8938f 0x3ec43a68653138e 0x35cc36087dd0dfa 0x5c460087370bde) (w 0x5c61df80c3008e 0x1b0c36286fd1a25 0x1cde7df8fe6877f 0x5c467d8ca3077d)) (q (w 0x5c435d855282e3 0xdf21dfc0c3168a 0x1e2c18d872d02a2 0x7940b081ed1476) (w 0x1eb41d4882f0c0e 0x2e347058ab910d2 0x196c2cd82e514fe 0x22bc45c84a10e26)))) (q (q (q (w 0x1a9c19c8423117a 0x9a4148900f0a5e 0x3ec40b882c11e96 0x82426b853114ca) (w 0x154e1df84d31e06 0xa343298c830019 0x2b8c0db86b9117a 0x14c42a982dd00c2)) (q (w 0x299426984d71f62 0x5c40238b45077e 0x271a146c0c31f7e 0x435c37c43bf876e) (w 0x1bd432983bf0a62 0x142435d821d1f62 0xefe1468171008e 0x3d2c134800909d9))) (q (q (w 0xa3402380c31802 0x30a22a9c3bf09ae 0x8cc13c80350062 0x10f47bd817902de) (w 0x154c16e80610666 0x134c26b864b1e06 0x11c06183bf14ca 0x192a0b7c28d02e2)) (q (w 0x87635c8133043a 0x3ff42d88acb06d5 0x5c4061821d168a 0x2daa0b8c16f19f6) (w 0x3ff4004800b0b62 0x5c40b780470186 0x3f5485e800c82df 0x25b439d8ce50522))))) (q (q (q (q (w 0xd52146c0c302e3 0x370c2f18e5904b6 0x2f7c6008c0707d6 0x5bc14686730b5e) (w 0x32023c0c3008e 0xfa47df828d0aaa 0x5be0618f2307ce 0x111c27680271d2d)) (q (w 0x2945b6436b9de2 0x22bc45688950942 0x40b40678629117a 0x3419c8369141e) (w 0x25b45ef827d009e 0x5bc1b585af0ce6 0xfa41f38e950dfa 0x30c023899f1e46))) (q (q (w 0x12941ed8416808f 0x3fd4269854f001a 0x14a067c555014b 0x3b404f841d09a2) (w 0x3fcc00690c1039e 0x365c43281b70d4a 0x19f41ef8f0514ce 0xa345a280cf0066)) (q (w 0x30c2f688031f7e 0x399a067c0470a0a 0x12942108f250172 0x134c26b854f00aa) (w 0x3a647bf416f8a0a 0x73e20280c1117a 0x20ac0ba81370bce 0x29474e85b31ef6)))) (q (q (q (w 0xec4276836b1732 0x5bc6c684d50a62 0x14142f688031f62 0x283c0e785e8814b) (w 0x3f2433f8f1b1db6 0x14c405280e9006e 0x3634276836b09aa 0x33c401816f0762)) (q (w 0x17b435f86fd1f62 0x29602380c30a0a 0x300478282ab0df5 0x200c2f680a50cfa) (w 0x29606780c3008e 0x283c09c80c11041 0x13c26b840517be 0xaa40ba800d0096))) (q (q (w 0x178c2f283db07be 0x2942d7867312da 0x1afc37e8803019e 0x11c28280c30bda) (w 0x11e061804716fe 0x40e2025caaf115d 0x2e5c33e8b450e06 0x249a060c047014b)) (q (w 0x3ec4061c8ef1566 0x3ed42d9871c819f 0x149c4bc80eb006e 0x2d1406085510a52) (w 0x5be2d88aca8183 0x14a40e7c5510e05 0x73401b854701d6 0xa365a280470b62)))))))) (q (q (q (q (q (q (w 0x13b2154cd090d4d 0x15445cb867d1ea6 0x11c5a2828d20ca 0x33ec56e864a851b) (w 0x306060828d0266 0x7362d881cd006d 0x1aaa0b8c1710181 0x226a146c62b0ffa)) (q (w 0x17a21dfc8c30ff6 0x6ac2f2841d8912 0x275c85f44218cfe 0x12260188f9a887b) (w 0x174c0fd8b9d088d 0xcc401986fb0052 0x435c2888049017a 0x5c45328d691f36))) (q (q (w 0x11c2938cfb0a52 0x1be409e803683f7 0x167c30044a59432 0x215c4168b5f1d56) (w 0x151e7d88b4310a2 0x12240fd87030949 0x7ee294804702e2 0x248a244d0d70df5)) (q (w 0x26445d344a59b2a 0x275c41684a51f8a 0x154e33f8b968a9f 0x11c0fd8551172d) (w 0x1b3455888f08ba7 0x214442b89d716be 0x194c06786ab0e3b 0x14c42a88fb10ba6)))) (q (q (q (w 0x42d2067c04703f6 0x149c01a80311732 0x242c55488ce83f7 0x30a2e9cf7f215a) (w 0x2ab2061c71d0d56 0x1e2e42b871d96be 0x2e4c3c58c851175 0x1a9c14989310f17)) (q (w 0x194c00585b10732 0xcc3a68029088e 0x35a424083310092 0x149c67d8529008e) (w 0x1bec32985468527 0x108c67d829321ae 0x11c06781710a4e 0x1bd402387028527))) (q (q (w 0xd946008420888f 0x3c9c16b90d28a8f 0x4f47cf80510a8e 0x11c778852f1fee) (w 0x1f7637d80cf02e2 0x6b401b848d0bd1 0x151e37d854706c2 0x1f723fec0330e99)) (q (w 0x33c3fe81710a8e 0x96c1f585e8819f 0x1f7637d83651802 0x22ec21e8c3b1395) (w 0x1f742d88942887b 0x10f23eec6fb1802 0x14c40238171019e 0x30a067c2930aa2))))) (q (q (q (q (w 0x33c32980471f62 0x33e14985510a62 0x15440678b471e65 0x33e0b880470526) (w 0x19cc37a8047039d 0x3ff45ef90d7039f 0x5c60b88bdf180e 0x103451b40cf819e)) (q (w 0x149c5a2897901d6 0x41247cd42938a52 0x33ec14984890bb2 0xa4e06785270a52) (w 0x14c45cb86530185 0xa4c2a880c39f62 0x15440fd4293808e 0x1ff402380370aa6))) (q (q (w 0x3ff4240844683f7 0xa4c3fe81fb02de 0xa467b416f8182 0x13c41f384fd1d9e) (w 0x33ec85a813b09ee 0x30406785270a52 0x11c06140c182de 0x8fa060c0c10aa2)) (q (w 0xd41f48c011e72 0x33e7b486928187 0x3020b7c97d006d 0x70c48d40c182e2) (w 0x5c647789091242 0x215c0e1c97f1f21 0x34b437041fb8d56 0x24843158170847f)))) (q (q (q (w 0x5c6060804703f6 0x375a149ce4d0d55 0x13f40fd440d8296 0x2994087804900ce) (w 0x2e6429480c11ad2 0x1bd20fdc0350a4e 0x11c0fd870303a2 0x1bea0e8c0350182)) (q (w 0x33ec24041fb86ba 0x34342478b971b2e 0x13dc27e813b006e 0x14a402381712202) (w 0x74406085271cd6 0x25fc3668ac082e3 0x1aac428885713ae 0x154429880c11f62))) (q (q (w 0x2d6447641d182e2 0x81c428443d920e 0x13f485c42078d5e 0x266c80b848f09ee) (w 0x421437c835b1cda 0x3040238703172e 0x42240b8855103a2 0x5c60b885510a62)) (q (w 0x22ea0e8c7032019 0x5c60b88489808e 0x24622eccc2121b9 0xa4c45b443d887a) (w 0xafc0c78a228527 0x120470f8ffc9043 0xc45cb84818aa2 0x11c0b88ce50cf6)))))) (q (q (q (q (q (w 0x154432490689237 0x5c44ae8447124f 0x266c33c8c8e9337 0x246c0b8895d124e) (w 0x2ec0ee8dda9237 0x1364269817500ce 0x8b467d86a70e86 0x16dc371831b0452)) (q (w 0x3e0c074802b1296 0x149c240843b01be 0x1640b885510a52 0x2ee48d88bd0182) (w 0x2ec45686391a9d 0x246c355885113ae 0x11044cb8fd48177 0x1dac76440c18cf2))) (q (q (w 0x1206074852e82e3 0x1e41668cd709d1 0x2ee05d8488859b 0x256c34a82111d91) (w 0xed46e544e98caa 0x2e6c7cc491b804e 0x115c2288590932f 0x303c2d985e488af)) (q (w 0x21420d5c5f10356 0x14c47d886ab1536 0x11f43ae499b8aa2 0x1ab43148974938f) (w 0x246c78a892f0dc6 0xa3c6ae8d970742 0x3946e590351fce 0x149c05d89790a52)))) (q (q (q (w 0x40d42468e59132e 0x372c1d08fe71732 0x39429389790176 0x154486f491b8a52) (w 0x246c2a888bd1236 0xd7c0758d1e9237 0x122648d848892eb 0x19546d181ed0c09)) (q (w 0x7c60f88d809237 0x324e5c35d2141 0x402c05d4a37886e 0x13b24cdc99b1477) (w 0x22ea54dc48d0732 0x3f624cdc0471336 0x17a460081ad1876 0x33a420784010742))) (q (q (w 0x40d405d84891b1a 0x266c2a885271732 0xcc01280ef163e 0x14a42938b990662) (w 0xcc64cd84890aa2 0x178c200c59b1f31 0x40d432581330742 0x266c5cc848d0662)) (q (w 0x266c1d089970a4e 0x1004533440f8662 0x192c09983a10ffa 0x2ec4cd83310aa6) (w 0x401c7994133808e 0x266c099867d006e 0x29e402383310aa6 0xe84198840f0a62))))) (q (q (q (w 0x4ce02388bb1336 0x22f2198c92f1175 0xb341ba44019c7a 0xdd633d8b96859b) (w 0x103e42b897f1d11 0x110474e44898d56 0x28bc45e47fd8066 0x1aac42889d7132f)) (q (w 0x154429888bb1337 0x1b3251dca3b008e 0x29e631c859d1c12 0x22ea554c7430019) (w 0x3de2559c6290526 0x25247688943198e 0x73c5ef85af0ce6 0x2ec1da83b10266))) (q (q (w 0xac49380ee839f 0x44455986e281df 0xe84099804701de 0x28ec0e780bb076a) (w 0x14a2077c5510a52 0x376a493c55113e6 0x5d449382e103b6 0xc6c114822d0d4e)) (q (w 0x252c2db87430dc6 0x37c00680590056 0x154429480ef01d6 0x73c1da83b10266) (w 0x3be02380bb1476 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4371110773690412616143231332442948608928686099),(2,224854557343762),(17,224855228514332),(23,222656339492894),(32,1270064574820999191),(34,126033542186047456325828627),(35,140204444442837),(37,202323562168368),(38,1053962723153600659),(44,128108541468858),(47,17047027771),(49,959373384130732181),(53,65289816507423682427240584),(58,93696436745360302324047897),(65,15237506057474258165830),(66,873787398823288983),(82,1148556460089467067),(83,3800443657084633423922),(88,990909029164458135),(93,140202431127752),(95,56221839725553345283408008),(96,9408897943915122516155),(97,77077544382601193487548574),(100,136904634491092),(102,119686534176229797346508827),(103,199568743301200),(105,8523849831),(119,1148557007898976402),(121,76472601789873624123146395),(126,57491017589530227767376192838092308498),(127,102770500975310554949681181),(129,1697925783156621341),(131,6612365140995113058910304561848349),(133,126033911165968225795260436),(134,140203773452446),(149,209465488687166),(151,115465033918152339079446559),(152,115463853326510728799469599),(153,140203437809877),(154,130869688371029469389119510),(164,114859537981652103437107245),(166,10330559518033947336712),(167,1585318752055173145),(181,8560118009301235474568),(182,1400997),(183,1148548760689139886),(184,14647178695526526017573),(190,71032730672951778725888163),(200,1396185707164540963),(201,1058466322043068575),(202,127242910916704578211946521),(205,196819493969955),(210,1144051209248342203),(212,529900603504439915668638515355),(213,77077802691053722220699794),(216,136903896236219),(217,6936818042713255731354),(218,8523364145387386757278),(221,1121515067961434281),(224,15348254078659235225632),(225,1914158499929702600),(226,10920747242002669969446),(228,96724986320915936273833992),(229,567650140901267792516799682376953502171170),(230,8523382158137434161310),(231,9408879929516612952210),(232,631425591512818691167837937850),(233,1144052859253735478),(234,139103053717676),(235,1720444883825385559),(247,6653437517734143567478510691098649),(248,77077138554216727128195247),(249,8781713157803979694253),(253,140203705983151),(254,1058459173606678686),(259,1053911040402358328),(263,990909029164490907),(266,202317522141229),(268,13578244842361549332517),(270,75264266396696286191984825),(271,116561655005265),(272,139650191056955),(279,15906152610),(283,3568263526443546791099684667418792828747341842),(285,1144050660432199899),(287,9445872497405590020283),(290,9445872506752915439803),(293,128452426897000134244384806),(294,1450155),(295,1044962122311016623),(304,9372081033454244405417),(305,69826169520169),(306,1148549310846885972),(308,10403119253),(310,8781690634858913095846),(311,13422469189),(317,121510263193749),(326,66527836332112),(329,126451958251588),(331,61151627739233642474434901494880370716),(332,1022646675111050293410137563159),(340,127006613586066),(344,71939609680754869964038323),(345,8707921659767035371666),(357,4464575970687882510377),(358,4237607145508886678188373459007987007562694681),(362,202317522362409),(373,856682920336854876228518633523),(374,70126220951341722899071142),(380,138553297895597),(401,8781690634857772146863),(402,1135033560136146968),(408,16644489273),(409,16912982202),(410,14228742341),(422,193520355352608),(423,210015244214319),(424,210015244214303),(426,5050909321196418182810300444950690),(435,139650796044470),(436,1121514519010992287),(437,8634062628077182599319),(439,9298212947828778303580),(442,1148556460089499823),(444,1657384041399656481),(454,128658297020563),(455,12027736557651680100423),(456,583979374441334612521726152001377157021763),(466,56494056013015842981386567069385064466),(475,4746579079491970942852573571154012),(477,75264155603635255375331496),(478,495455339819860009),(479,96721445086547313787633723),(481,1540282755446284355),(491,68312389414486470093455506),(507,1459212463790161989),(512,1135009372893806700),(513,954863186761908281),(515,69825901289545),(518,351322555665358876),(519,207273377775686),(521,66524614565913),(526,589329584920796856174912274598),(527,8560262140983932141704),(528,631419546256441234327877312681),(531,990912328101986453),(534,8634112164373742657590),(536,1765472083737165854),(542,108207494967681382668419178),(547,1148556459418280149),(551,7343049350197241128486661276581930),(553,15532653962653610991689),(555,193520355352645),(556,202317522116677),(557,195719647174733),(558,129661279064764051601571908),(559,1712331),(572,202317388046415),(573,210015244394575),(576,120410080534675),(577,7748727318113949533057877208006722),(579,138553163677905),(580,126451958267974),(587,12765570287405265018909),(589,1585318751585804361),(590,180325074935878),(594,13356577745122995585098),(598,108310284746844),(602,59485042142223985992118412634090602514),(603,1878054926790713394),(608,15906611389),(611,954863182198333499),(628,911232078548280378273810538533),(630,1053962723153952922),(675,42373970153603864136989746115965690014),(678,208915598581789),(679,15385719593235207012426),(681,1148556460089467055),(682,1053962723153895571),(683,16913113277),(686,138553297944788),(688,139654017663206),(700,1540287703517159503),(705,227057674674255),(709,4612231006213263294520),(745,63144617970753145837085606511232385083),(747,70126220762173494374244488),(748,1148546563276267675),(749,140754603008187),(750,1040445327000658083),(772,4058770141607283581001),(779,195728975388740),(793,8670956110176750649490),(794,195720251088973),(795,1878129702909657138),(800,202318529019949),(801,229256563843149),(805,16913375466),(806,71637525696214962529476771),(807,130307833028780),(819,108210667235641126965149743),(823,193520355475487),(824,38085258972482823352860702),(832,141304358969468),(833,11437553330685045260313),(843,911220592314157001047227695152),(849,3615976216347537866802),(852,1612349146651091011),(856,36573621997040880392273975),(857,25233924151),(867,1153058407294771353),(874,193527469031516),(898,213859441066002),(899,846779546229620799),(900,216058464321554),(901,1720568580225597519),(902,218257487577106),(903,220457182003228),(904,224855362748446),(905,563010433809350736),(906,572015983461122086),(907,202866204311632),(908,194071050657840),(909,3547457),(910,233657496092780),(912,210015244607550),(913,3252489),(914,213310356422684),(915,216059135492124),(916,217708402933788),(917,69293757475227655951596053707677515797),(918,222656205258780),(919,932356736383549611),(920,213860246470686),(921,2878034374362090684444),(922,217708537167902),(923,1040452474900095163),(924,195720251088969),(925,15772115107),(926,233103042428978),(927,231453774987314),(929,15772082339),(931,140203504681135),(932,23576045938027306682605586),(933,42374193274965692172256069843632439455),(934,631421359755932199252360020127),(935,3449113),(936,1657385143193149513),(937,3514649),(938,1477237308465520713),(939,3186971),(940,3219739),(942,1486237360290619461),(943,3514711),(944,3514715),(945,563009331009085466),(946,3383643),(948,3219749),(949,3252517),(951,1841996439535001634),(952,3186983),(954,3252519),(956,8781708649257691111597),(957,13245014472893621649444),(958,3449129),(959,3481897),(960,1607815856048619556),(961,3186987),(962,3219755),(964,199018786119754),(965,136355146694766),(966,631425590996242293211807367327),(967,3416379),(968,3416411),(969,3800421132487614603289),(971,3449143),(973,193520221216799),(974,196270208417872),(975,3383611),(976,229254751731762),(977,3219787),(978,4575134837390646280220),(980,1891581669866717264),(981,572013783364026447),(986,1053968769662468258),(987,10441334570166161858626),(988,3318087),(990,3252549),(992,3187015),(994,3252551),(995,463903750927867945),(997,4787228079226556281432398798061730),(998,544968544220545055),(999,3449161),(1000,3481929),(1001,3514697),(1003,3187019),(1004,1441184869328953369),(1006,5172603778516096696408230910673054),(1008,1058466322244468931),(1009,195726492393557),(1010,64986552030362042941857945),(1011,3449173),(1013,9150639020534714302532),(1014,117658147291287),(1015,28412966863741869399400473),(1017,3449175),(1019,13020618931),(1020,1071985917353828522),(1021,1441184870067265577),(1022,1058466322848366738),(1024,1121523314298650777),(1025,1121523315104096440),(1031,3514721),(1032,136901614051382),(1035,544994935116857380),(1036,3449189),(1037,8486466160788306231388),(1038,11806344093673095364656),(1039,855785096552456355),(1040,108205871442513919176663110),(1042,15532653962653879164969),(1043,111225234039564657450270748),(1044,819753550150434983),(1045,15503646883),(1046,3416427),(1047,3481963),(1048,136901613240344),(1049,195720317820963),(1053,3023201),(1054,76170997645892054930809036),(1057,1022614642672521157640169947234),(1058,9298230999067840258243),(1059,14630756445),(1060,118761551593629),(1061,9298140916629932441796),(1062,1058450378587398298),(1065,544987238132949048),(1066,71939757218683061540380835),(1070,8043600154838470156311),(1071,100066833662009),(1073,2892119),(1074,1071984270166769859),(1079,3137905),(1080,65289853509026811628535944),(1108,64684541936387269961408664),(1135,9150639005131887558712),(1165,70622580246195086011991601031240056866),(1172,70729171052474814881349786),(1174,112161730027669),(1175,12214804537),(1176,8560329690579088072873),(1177,972895730301067417),(1178,1071986469458452675),(1179,4464553466435654320178),(1180,990912327632511148),(1181,1630362445917511754),(1182,215509513912350),(1183,2877989338365145890834),(1184,31132717844420014532444178),(1185,8560329705973794463902),(1186,136904701567177),(1187,1121514518205505689),(1188,129207382008015),(1189,139104127639708),(1190,1441182670104338464),(1191,3375225),(1192,3137657),(1193,3383607),(1194,170978219204633),(1195,2804202360970796040210),(1196,1062978719374139562),(1197,196819762864166),(1198,1058466323251028140),(1199,140204713124030),(1200,69520023853916902279889046),(1201,3121521),(1202,1139541013624758459),(1203,139103053766828),(1204,3800452668132514504777),(1205,1884259),(1206,15772475570),(1207,93695551328666912121307177),(1208,93694961032856553415655449),(1209,3481957),(1210,9408825868726549455007),(1211,1603340847549161539),(1212,120960977428627),(1213,8154316667325106069658),(1214,140203705983135),(1215,3481959),(1216,2941239),(1217,31133049939862585220587543),(1218,8707921672961711890605),(1219,140201558532283),(1220,70729318639943150436868250),(1221,12102118071227925741638),(1222,140754468577483),(1223,972894630654976147),(1224,1630371791967707210),(1225,210018935758942),(1226,199018987479082),(1227,25503432796),(1228,131404995608734),(1229,16912425052),(1230,1342104578082299938),(1231,136903627808918),(1232,26374594578),(1233,76170997623371307947630762),(1234,195720318345252),(1235,1121523865060974745),(1236,3383655),(1237,1040449725718405270),(1238,8523413693780588830886),(1239,11437553315291949621270),(1240,3137879),(1241,108211478892380371997573199),(1242,544996034964029478),(1243,1148521271623344298),(1244,208915598630972),(1245,3088753),(1246,544996034964373574),(1247,3383679),(1248,136903627808791),(1249,69827109437495),(1250,3416405),(1251,1486237360089260101),(1252,25703686200),(1253,9408686257138100986029),(1254,227057674862654),(1255,210015244476478),(1256,1153058408234655928),(1257,1121523864994226360),(1258,4612095880082298961945),(1259,3416445),(1260,25569468471),(1261,563016480049299512),(1262,227057674862686),(1263,574473699433001612156710985864),(1264,208915598639163),(1265,4464607518428148203558),(1266,572016533485371440),(1267,227057674731582),(1268,409875400551432265),(1269,1860056470931521615),(1270,195721459195940),(1271,1153060608533037242),(1272,210015244378174),(1274,4686036005156035461182),(1275,111232981816201248160284720),(1276,3449209),(1277,210560637804569),(1278,309511306245583695217347149849),(1279,990910679573176521),(1280,911184321403622077340695937109),(1281,69521315274641192764489880),(1282,3416421),(1283,572023680512278584),(1284,1585335794620129312),(1285,208924121595996),(1286,3394583759515912765460),(1287,113262516822174),(1288,3137889),(1289,4685968442364458041376),(1290,572017632124567584),(1291,8781695141208057897161),(1292,140754603008207),(1293,210015244443710),(1294,1148521271623344282),(1295,8781695141208057634985),(1296,196821105041446),(1297,196819494158374),(1298,196819964190790),(1299,196821105041478),(1300,69826169782340),(1301,1720444883556876367),(1302,986392784549527699),(1303,25502392412),(1304,1035941177416278213),(1305,2892117),(1306,193520355319837),(1307,986401031960412306),(1308,71939794188723605458084010),(1309,140202431127748),(1310,193520355319840),(1311,911232079728881003990379823173),(1312,193520355377183),(1313,495455339551440964),(1314,3383639),(1315,1724930340168548422),(1316,210015244501047),(1317,210015244443703),(1318,1121523864993988761),(1319,3137917),(1320,4827755765672994872631162500858019),(1321,1720477324451766382),(1322,544986138151632964),(1323,1720444882482847799),(1324,1585317652476911648),(1325,1071983720075411495),(1326,69827109306430),(1327,3407993),(1328,3121273),(1329,544989436686442532),(1330,1139531116745236676),(1331,71939646596776409353797790),(1332,76472638732914563931914398),(1333,121510263562434),(1334,70126220762173494508462216),(1335,819753549076562071),(1336,32342123319906909152313362),(1337,856686849419560108617013616683),(1338,1076480721894891706),(1339,68727597785180),(1340,563010433473806406),(1341,1121514518205620386),(1342,4464526443738177142804),(1343,208915598762076),(1344,12618036868861838114889),(1345,1062978719843958959),(1346,120960977592515),(1347,15238064573655093862462),(1348,8781690634857973596329),(1349,1441182670775517215),(1350,208915598639149),(1351,8539483772722273414750446920589334),(1352,1441185969377484837),(1353,351322555464122401),(1354,23891632196),(1355,11274756151),(1356,38387453335714659312222246),(1357,1053962722952667290),(1358,11437247068867953836070),(1359,1135035763185762397),(1360,117107921231941),(1361,208915598770261),(1362,208915598762069),(1363,11437247068867953836054),(1364,129205636882578),(1365,792306107956773632802568896540),(1366,202321414701164),(1367,202317387866160),(1368,202317522370633),(1370,6653437517734143567478510691303432),(1371,4686036005155095937084),(1373,210015244607575),(1374,572015983460925502),(1375,1540292101295194191),(1377,1148549312391143611),(1378,11806488197316097802265),(1379,15168102547),(1382,193520355319833),(1383,1044962120432017571),(1384,1071983718196240547),(1385,66527702040612),(1386,1531274456680013844),(1387,14056842373115293614154),(1388,9187302805307043135638),(1389,17181958255),(1391,8560226109437798056007),(1392,210015244607582),(1394,1585317102452645968),(1395,1585317652476911689),(1396,1531274456680013892),(1397,186923084324937),(1398,202317522370601),(1399,12617996332616565317657),(1400,544983389372465174),(1401,193520355475481),(1402,3468402264857372975129),(1403,1333096278779019272),(1404,128658296987795),(1405,227055728476210),(1406,2810167),(1407,1612349146650828835),(1408,4686036004055584309303),(1409,1071986469458731210),(1410,1724929240522702916),(1411,3449191),(1412,3137895),(1413,3137847),(1414,4685896363877215911974),(1415,193520355475529),(1416,13208364209366475661353),(1417,1121523864994128056),(1418,66526762467401),(1419,1139539913039372460),(1420,210015244574814),(1421,1058470720022175893),(1422,72241988714110318246510746),(1424,140754602672239),(1425,136903627563161),(1426,196819762864198),(1427,3121505),(1428,563001636642324512),(1429,69827109380190),(1430,209465488818270),(1431,4686036005156035477596),(1432,4056897914527327290375495385497662),(1433,197369720045648),(1434,120410818838682),(1435,886458763938100011655152197670),(1436,1720501513707577438),(1437,68727597662264),(1438,25503178877),(1439,208915598639164),(1440,209464213504041),(1442,140203236221103),(1444,235851418828832),(1445,155585995964444),(1446,210562785706009),(1447,1148549309102055482),(1448,193520221159449),(1449,193520221102105),(1450,6287846589754574833312759177207858),(1451,193524247806044),(1452,1612349146651091017),(1453,210015244632123),(1454,1477237308465422404),(1455,3481969),(1456,194071184875561),(1457,85772108750997),(1458,69826169782345),(1459,12765570287955625025562),(1460,3023169),(1463,180325611806790),(1464,140754603040999),(1465,8523364143188296319128),(1466,11806416151267133292576),(1467,614088383898493834126666432648),(1468,202318529019984),(1469,1035945569489346646),(1470,196828621234246),(1471,127008023158985),(1472,8670992152168043602067),(1473,188574767890526),(1474,15168135351),(1475,563000536661114953),(1476,202317387923497),(1477,140204713124078),(1479,195719646781476),(1480,846820508001854151458145681490),(1481,1917037),(1482,463921344993206345),(1483,140204646007022),(1485,15705358435),(1487,118210789105823),(1488,1121517267924459668),(1489,1531274456948449353),(1490,1396172513293557801),(1492,1657393389530570825),(1493,118761685704857),(1494,13758865594),(1495,188572553150537),(1496,1076488965346123938),(1497,1076469725167837367),(1498,4464575988282216226838),(1499,9445872488058130366619),(1500,14094366441082954178654),(1501,1153060608599883932),(1502,15906717853),(1503,1040435979809480854),(1504,1441211808303480877),(1505,8523251547150365376681),(1506,1121526613773295805),(1507,196819964190758),(1508,981901272838471763),(1509,8670987641972017627331),(1510,1121523864993865881),(1511,8560262138234816569415),(1512,1058450378654703779),(1513,995415378645057725),(1514,8670825501939333439642),(1515,1720444883825385566),(1516,1720444883825385563),(1517,208924122628181),(1518,17114316911),(1519,140203505017022),(1520,208915598770267),(1521,9187383865151929393302),(1522,1540282755445907475),(1523,855787295844130979),(1524,1135033564296896598),(1525,128657088421972),(1526,12617996332614753345561),(1527,11437233557518980358191),(1528,119860995530845),(1529,1878060424416108612),(1530,1540300897656692806),(1531,1071985919434211494),(1532,74961407666921880757280905),(1533,11437481256048577101871),(1534,1067481769782395051),(1535,9335110951675620638893),(1536,1148544912465543350),(1537,1062978720179642575),(1538,2804103279580172009500),(1539,1058466322043101370),(1540,140203236450487),(1541,10201538617),(1542,60480320872521),(1544,8523251548799699968169),(1545,15772180658),(1546,107605171330660042675683368),(1547,193520355475533),(1548,195720318378052),(1549,1720477324451766366),(1550,109959552262229),(1551,1053942376483864633),(1552,131407344877727),(1553,1144042956669296749),(1554,210015244501051),(1555,71939757146614470708412578),(1556,77077544360078247078420638),(1557,1053942376752324662),(1558,120960977182867),(1559,364816861537484828),(1560,1071985916682657955),(1561,11437260581316170539046),(1562,139652608213087),(1563,100066833408057),(1564,206720401211513),(1565,11275280441),(1566,32039412254177979615526942),(1567,155586130198558),(1568,14631485535),(1569,229263610101810),(1570,27203708975719462916603922),(1571,24696963149),(1572,1531274456545771597),(1573,186922681647181),(1574,179774580604946),(1575,3763473600595984924690),(1576,1917027),(1577,1153058407294886041),(1578,1153058409375260825),(1579,1270046982970499095),(1580,1121517267924459716),(1581,68623626614880074489707731788935872571),(1582,1153058409308397769),(1583,1144016572148334655),(1584,104575551794423932041486355),(1585,139653681111143),(1586,1153058408100192409),(1587,572013783833870409),(1588,235851553144912),(1589,235855445475420),(1590,9445854488504840028328),(1591,202317522141225),(1592,175925887311897),(1593,2679109),(1594,7932955736791659724953),(1595,1441218405373280297),(1596,1585318751988457545),(1597,31132717844412317951049746),(1598,1878059874593038386),(1599,118211795673241),(1600,1153058409375523029),(1602,25234309241),(1603,1040449724778561682),(1604,1638481),(1605,196271215050812),(1606,213860716535842),(1608,1477290084553793604),(1609,216060276678700),(1610,12101424440460393652249),(1611,193520355418141),(1612,972895730300821651),(1613,855786745887121574),(1614,1540282755446382614),(1615,1071986469458256035),(1616,15704514671),(1618,1153058409308299417),(1619,15168192699),(1620,1153058409308414153),(1621,1153058408100200601),(1622,1245217),(1623,120960977141909),(1624,1040449724778659998),(1625,196825936937063),(1626,1144031967324389459),(1627,125736255201669285199405106),(1628,102266125508775),(1629,6896229738623997239905925789351954),(1630,1035931830627778728),(1631,1540300897388240918),(1632,181974409265182),(1633,15436079215),(1634,9187469461036331606168),(1635,128106796474565),(1636,990910129817362633),(1637,111225234039564655638331420),(1638,8560262139884420497544),(1639,231454110531634),(1640,2892123),(1641,1157564208361726154),(1642,9187518980837935972488),(1644,14462634706242028232770),(1645,1657434625310310508),(1646,9187550532427432255689),(1647,1540282755446382662),(1648,7969822189045649948808),(1649,7969952814328316182681),(1650,1148547112294113455),(1651,579416391539290505965287997514),(1652,1139531116745236628),(1653,990910129816936596),(1654,990910129817329860),(1655,1589804757349236768),(1656,2877989347712672481298),(1657,342297763620593673),(1658,75264192600716638376313001),(1660,990912328840544408),(1661,13624737989),(1662,990910679573160136),(1663,8671014676765800259753),(1664,118210990366873),(1665,1441185968840581145),(1666,1765463286167887918),(1667,1153060608600137915),(1669,15504007314),(1670,100065961246871),(1671,140203236384958),(1672,11806479187917081387033),(1674,131405465313438),(1675,66195846807381092649484442),(1676,544994933439135792),(1677,544996035299770424),(1678,64683730018398011298111543),(1679,855786745484386458),(1680,8154307660125851435165),(1681,170980635459634),(1682,9187500986233723052214),(1683,5111746636511760430995456589004874),(1684,990912328102273181),(1685,986405429872664729),(1687,31133049908326391303356434),(1688,860289795624386715),(1689,4612172461069388365874),(1690,1121514518205628585),(1691,209463274078233),(1692,75264229494198190269325506),(1693,176478864613424),(1694,1333096278779019300),(1695,1153058408301404313),(1696,1153058408234295449),(1697,1747420847360221218),(1698,3136320315491635994658),(1699,6789090952341407989793),(1700,11437553313642615029798),(1701,1062978720179380399),(1702,193520221102112),(1704,111232612872291133767958575),(1705,103915862737067),(1706,25636626511),(1707,118210990121110),(1708,1531271707766530077),(1709,1441185969377509405),(1710,1458275),(1711,139654017630367),(1712,12617996332616565317663),(1713,70126220825230486764150952),(1714,1711436585125978189),(1715,7748737179928536990979777603788882),(1716,1139531116543770772),(1717,1441182670775509024),(1719,12617982821817683206169),(1720,127254089670637592743919671),(1721,1121523315305283753),(1722,579413671530262612657850040474),(1723,77078319217912082282799263),(1724,1144045709810909342),(1725,13208364209366475989071),(1726,8670825501388973662362),(1727,8781695141206178521257),(1729,202317522083888),(1730,202317522083881),(1731,1711436583985127484),(1732,126946545602981403048943672),(1733,1878054926387961875),(1734,8634062631925674623125),(1735,1715904446598553625),(1736,4612172441276031369264),(1737,1076486766054400162),(1738,199018987479114),(1739,140203705983159),(1740,12819243180),(1742,1531292598621872196),(1743,188022595969046),(1744,1720444882751512638),(1745,233653469503535),(1746,364818510804926492),(1747,1540300897656692758),(1749,1333096279047479334),(1750,188022595969094),(1751,1540287703517159497),(1752,1720444883825287255),(1753,60453006158574825673211958),(1754,25502392365),(1755,1333157302681051177),(1756,77380439969829999036661912),(1757,2804202359321729925138),(1758,9408974513905283350715),(1759,1585336893997506640),(1760,71939794188730202729177243),(1761,1148547113099509926),(1762,15704465444),(1763,12685025454),(1764,66527634800690),(1766,1720444884026613847),(1767,130305551278274),(1768,103914050592914),(1769,995399983804268701),(1770,96723400684572274118230048),(1771,351322555665334300),(1772,9187537012830779170999),(1773,1035930181091786812),(1774,15705358447),(1775,1585336893661945933),(1776,66527634686008),(1777,15386372533259505950771),(1778,66527836340265),(1779,3137883),(1780,76473229078274965308424379),(1781,106665178718370),(1782,13020651699),(1783,1153058407294886057),(1784,23576045938032805247467550),(1785,534854781291855223646099546248),(1786,15167840403),(1787,1153058408100339881),(1788,130307363242181),(1789,124808261599429),(1790,70729982767763047985283126),(1791,229256563875932),(1792,846779546229661850),(1793,77682819021207543148404883),(1794,873798943896707223),(1795,227055258755142),(1797,68726054158404),(1798,1153058408100077721),(1799,195721459228708),(1800,255041944849009797557095964695),(1801,881449881593138247665543561244),(1802,96723400612524579241836600),(1803,25502392411),(1805,8121049124),(1806,96721961532285902089814048),(1807,129207382008003),(1808,72241877939066984071413896),(1809,210015244607547),(1810,1049463522445557957),(1811,210015244181551),(1812,569517103424881532422330974258),(1813,544986138285875268),(1814,1121523865061089433),(1815,231462633357362),(1816,210015244476471),(1817,70730241049206630586433710),(1818,213312571277340),(1819,25233924137),(1820,208915598762075),(1821,210015244632155),(1823,210015244501023),(1824,25636626463),(1825,193521361985568),(1826,1441211807900737568),(1827,51681945788441),(1828,572013783833624614),(1829,107212853936277),(1831,7748766872050261587590893558546460),(1832,1657453321168707632),(1834,14430027799),(1835,8781713157805590405283),(1836,130857387475107),(1837,233653469315113),(1838,1121514519010648211),(1839,1121517267924459667),(1840,89620667891861),(1841,1148520721666203814),(1842,1878051627987542084),(1844,8560262141533687939208),(1845,126457461932231),(1846,1076488969238724799),(1847,17047716070),(1848,140754603040951),(1849,14351972229807048187922),(1850,616563659809352239834249511062),(1851,138551150084245),(1852,65289410679062857648423062),(1853,1121499123834806441),(1854,118761685508249),(1855,138553163677893),(1856,126452226555972),(1857,96720780940684426266247222),(1858,195720318345284),(1859,8781708649256550129839),(1861,14361993299),(1862,14020660529583422390374),(1863,12102100050225769652294),(1864,1441220604195168281),(1865,1441254147555000445),(1867,102265051635863),(1868,1715973724824600701),(1869,210019204194414),(1870,986399381552087186),(1871,860289795624386711),(1872,1035930181091786877),(1873,4612172461069052846130),(1874,563006584109310002),(1875,8818115693112566972478),(1876,12483739699),(1877,13577857590521580322922),(1878,4612109404626821242905),(1879,210019204194398),(1880,968378385771577491),(1881,38387453497865138430525490),(1882,837739358068785260),(1883,60152780015004877472015828802689917026),(1884,792306108178139065286710886428),(1886,17047535741),(1887,17047175336),(1888,571994493996662073095202496662),(1889,68725651447881),(1890,64685353588608617151103035),(1891,1441220604396503085),(1892,10773362440047520178213),(1894,140201558532279),(1896,120960977461407),(1897,128658296529007),(1898,118761685901513),(1899,12483272765),(1900,1058470717337813140),(1901,140203236245679),(1902,963877533245440151),(1903,9335110958272690364570),(1904,119860459299015),(1905,860289794953273506),(1906,8707921659766834151599),(1907,767559398163400248207123898423),(1908,9187518984687434784937),(1909,1076460377775333538),(1910,13355938164705535516714),(1911,819742003801809045),(1912,120410080755863),(1913,986406529451737274),(1914,188572553052192),(1915,1139531115335614620),(1916,7933005284084074922130),(1917,9335124487216131555484),(1918,75264155603631956639121576),(1919,130306423758996),(1920,12684927138),(1921,121510733455532),(1922,9408884439712907468966),(1923,990909029500002451),(1924,7343113789570314768062400013385794),(1925,209463274078281),(1926,1139532216055341243),(1927,963870384338944063),(1928,264946674347497482404600463388),(1929,626468994619286449688080244892),(1930,139101912670395),(1932,175926021529625),(1933,140203236188335),(1934,9187406393047214530718),(1935,100065759666233),(1936,1121513418693992617),(1937,136903627808966),(1938,136901614297225),(1939,8523224525002509721750),(1940,8560095491302897246344),(1942,229256563884123),(1943,127008828047506),(1944,8560118008201522495624),(1945,140204646006974),(1946,8523364136590219919510),(1947,8818584116956870533279),(1948,118210789040275),(1949,113262516986039),(1950,8523364145387923792055),(1951,9408915964910835785879),(1953,1878051627853299780),(1954,9408879922918737649830),(1955,9408663729243554046105),(1956,8523301092793580413097),(1957,972894630654967954),(1958,1148531167496429742),(1959,118211795869897),(1960,1022438076189417667),(1962,1035948325047058552),(1963,113812272791734),(1966,1071983718196101266),(1967,70125519893996081396629640),(1968,860287595661549730),(1969,1040450275608215705),(1970,66527701835817),(1971,9408897951063156121801),(1972,3023211),(1973,12544767872495180750916),(1974,129205704016054),(1975,136355146809412),(1976,1603410124566347844),(1977,118211795820742),(1978,11946746019),(1979,968380583385440407),(1981,15503605923),(1982,1144050659156230239),(1983,208922913775708),(1984,1022646675111032281760608600102),(1985,1058466873409290399),(1986,25703686185),(1987,1144052858179518559),(1989,140203705950383),(1990,963886880972759098),(1991,574473698252265855907775398024),(1993,819738699293483032),(1995,9408911436569982124190),(1997,8597173650677491515550),(1998,1144042963649347784),(1999,102265185853589),(2000,1144040761672925309),(2001,139651869827258),(2002,77682892871240279882383528),(2003,1044962122311262374),(2004,1062978719843868847),(2005,1720501515855061054),(2006,16913375389),(2007,206720401080441),(2008,16913350765),(2009,1148531167496462510),(2010,1044962122311262411),(2011,1139539363350675613),(2012,1035927976698961979),(2013,1144052860529082552),(2015,15503679651),(2016,1053944575909773375),(2017,10201014327),(2020,118761551306910),(2021,1612347497383387177),(2022,1603350193397997645),(2023,986394983572717723),(2027,1135024768069378134),(2029,968380584794800279),(2030,231455587098660),(2032,1035930177400332346),(2033,17047568495),(2034,1121514518004285595),(2035,990912327766728866),(2038,229255557242954),(2039,1058466873409388702),(2040,1058466873409495202),(2041,990912327565402274),(2044,13208364209366475874383),(2045,77078356174458872432902326),(2047,255041944849068353699174432798),(2048,8707723493685574607012),(2049,1071985367463542883),(2050,15168192695),(2052,140203705950367),(2056,7158138430403755819156),(2057,8080633275471568978074),(2061,84627943571735746118361110),(2062,1139540462862442682),(2063,14094366432287129591914),(2064,106664641708181),(2065,139653682085999),(2067,11437801013271454957590),(2068,4464607518425329623081),(2069,1062978718233108643),(2070,8781713157804248031390),(2071,106663500767381),(2072,7969961822627082551445),(2073,837769594772381754),(2077,846820508001989285834708910162),(2078,846820507485345285507434299446),(2079,986400480124199067),(2080,11806871062664293548092),(2081,846820508001719015980996902967),(2082,990910679572783257),(2085,1135023666812919866),(2087,106663500800151),(2088,927842140230459543),(2090,208919692550236),(2092,16913170525),(2093,1148549312391266462),(2095,13208688504274579939426),(2096,8523251547150365376687),(2097,69825901027369),(2101,1053942376886517823),(2102,12618536773368748351561),(2103,1720503715952058462),(2104,71335294344902343807885467),(2105,11946778787),(2106,1720503712730832990),(2108,13577938637723626487916),(2109,69826169708617),(2110,138554169589859),(2112,210573390069828),(2113,954863184950042678),(2115,1071985918628880557),(2117,99141657449598617896943640),(2118,121510263587013),(2120,9187528014428355788997),(2121,14094370921041806483550),(2122,990909029634605204),(2123,130306826412234),(2124,14020660520787329368150),(2127,616563659809334222686961025174),(2128,7010609527555859275949),(2130,846779545692692634),(2131,138554371711188),(2133,77078319217912082685616315),(2135,66527702081572),(2136,8781708649257691013290),(2137,1531274456545517588),(2139,126456052408487),(2145,15704498285),(2146,14020660531782445645949),(2147,136902687924377),(2150,207274855186524),(2160,4058770141607283318825),(2161,7969853728537095381128),(2162,202317522370607),(2163,14094366441079262920766),(2167,138554371711148),(2169,9408681751889541669027),(2172,1153058408234557609),(2173,130306356609221),(2174,138554371448988),(2178,12684951717),(2182,128655075156022),(2183,8633977038790722404446),(2185,76473265944734366996922555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c0998375006d 0x185c64f41db81de 0x25fc2ce905e845b 0x8b43298c3910ae) (w 0x30e44288a05116e 0x277c01580171176 0xed41d085071a56 0x40fc59a461780b2)) (q (w 0x61c17081de924f 0x227c166887c830f 0x3aa445688ab0332 0x61c20884d4859b) (w 0x22f44cb82cd0a62 0x8b43298bc7031e 0x25fc4a98a45116e 0x215c4278a0513ae))) (q (q (w 0x4841d086ab10a2 0x8b61da892700b2 0x11c2838e7d0c2d 0x1d0c0778d77039e) (w 0x28ec1d881db001a 0x30e2166c1330176 0x194c0ba8187081e 0x2e5c35383c1080a)) (q (w 0x19c11684f909de 0x249c01288bb059a 0x3402c85b70e86 0x4cc07781db1aee) (w 0x28ec0e783b50762 0x1ff2077c0470176 0x30609980ef0182 0xc6c7808f8f1bb5)))) (q (q (q (w 0x22ec14986290dc6 0x19ec2088f8b05c2 0x1247f7896d19d2 0x25e47838f9b00a2) (w 0x11c2a885291f06 0x2ec51d83a10266 0x4ca028c0c1000e 0x2ee023805106ea)) (q (w 0x266a077c051088d 0xdc07485290a62 0x30445d80ef0cf2 0x2ec02380510266) (w 0x6bc14582be808f 0x8144db405186c2 0x22ec8668fae8177 0x3be54d852e8183))) (q (q (w 0x278a099c1ad1e09 0x7740f1818f0582 0x2f7c2d78942830f 0x181a0d7c031006a) (w 0x271c60c41cf9726 0x2c5445741db8c0a 0xa4e2f88d7e845b 0x1c12166c65918dd)) (q (w 0x375c419872500fa 0x325c1e78c9d04e2 0x173462386a90106 0x2e4c45b88b31ca2) (w 0x2e6c45888b91bba 0x25fc5af8851140a 0x203c4278a4510ae 0x30ba170c6ab10b2))))) (q (q (q (q (w 0x36ec5c4818300fa 0x234c1d382931132 0x18ac39c8a950c6a 0x165a149c2351c36) (w 0x12841e38aaf081a 0x1efc138876e86eb 0x28fc57686951066 0x386c54a865512b6)) (q (w 0x281447d88f90c56 0x215c4bf8b5f10a2 0x29fc485440f8d56 0x17bc21044479fae) (w 0x185e02388b08843 0x4312271c4a909c5 0x3b1447f476f94c2 0x36ec707492791aa))) (q (q (w 0x29dc4854997874e 0x30ba4cdc9071fae 0x3b9a4e3ca8b063a 0x20c270865f0966) (w 0x67403f80811a5e 0x254c5228c330542 0xb1c13f86b5109e 0x24da041c8c5098e)) (q (w 0x20469785a90502 0x138427282c700fe 0x3e3446d88d71182 0xf3477388aa8967) (w 0x420c4f045a9879e 0x2f9411b4937919e 0xbcc17a8c3302ca 0x254c522871b0292)))) (q (q (q (w 0x213c42d89d70f1e 0x1acc13f810310a2 0x231419084c7058e 0x40e47a88ff11aa) (w 0x52674689d91195 0x8de84c89d9118d 0x27662d785ef19fd 0x30b24efc3991d39)) (q (w 0x23724f1cefb0dae 0x214450286b10526 0x203c64b885716be 0x337c1e08c9d10b2) (w 0xb1c357884f148a 0x337c1e08dc32006 0xb1c357884f148a 0x2d1445d88ab0cfe))) (q (q (w 0x185c76d836104b6 0x16c44ef85ea8527 0x72439346b18012 0xe924f9c8991896) (w 0x30cc0d181c91926 0x1ddc391801513e6 0x3fc017893d0e6a 0x12a4163807f00f2)) (q (w 0x215c3bf8851138a 0x216c38d884f12a6 0xc7439340158d56 0x24f46258d590393) (w 0x1c6c00a88c11d06 0x1aac428885b138a 0xf041fa81ab15e2 0x342f5815d1852)))))) (q (q (q (q (q (w 0x171411a80311a16 0x96c25483610672 0x5601a84dd0cfe 0x1c9c10c863d15a5) (w 0x21444e28c4b1342 0x216c38d885716be 0xc741bd41ab8d5e 0xbc21d2cdd70e4e)) (q (w 0xbc618e837b0416 0x1c6c07f81ab1279 0x1abc428885b138a 0x15bc2b984a9058e) (w 0x27ce07f83a48357 0x271438d8c4b125e 0x24f4355885110b6 0x5401c81ab1182))) (q (q (w 0x12a41b08339046a 0x27ca00ac56f0ae6 0x216c4e2871b1896 0x22ea51dc4a910a2) (w 0x1ac430b8293002a 0x3b6c12d8031168a 0x103c47e40158cfe 0x7c44e589668527)) (q (w 0x103e22f8f5e83e3 0x113c3d081eb1ffd 0x25fc59286a909be 0x1aac4288857105a) (w 0x1aa477344df8caa 0x215c427897f12a6 0xb824e5c2c70d6a 0x8640c24a3f89ba)))) (q (q (q (w 0x1c6c42b8b5f1c36 0x2bfc559c6ab10b6 0x1aac42b897f1f96 0x24bc017876d1156) (w 0x291445b89b30ae6 0x215c4bf84a9109e 0x280255ccb9b0d56 0x2dc05985f7083e)) (q (w 0xafc18c809b0352 0x22e455c82891cc6 0x28fc45b85cb0782 0x194c68a8259145a) (w 0x215c5af897f03f6 0xc401a8b9b0d56 0x137400a8047046a 0x2ce30b835d19ca))) (q (q (w 0x30ba0fdc751104d 0x22ea2fbcc6f0c62 0x137c45640b38166 0xb842b987110fbe) (w 0x213c52289b3046a 0x215c4bf84a91736 0x145445b84dd0d56 0x11c00a80b31eaa)) (q (w 0xcec51d44df8c2e 0x137e26f88b88ea3 0x137427085a90965 0x1d4445544b38952) (w 0x1aac26e893d1c52 0x15bc2b9892f1d52 0x29144a988b70966 0x24f2259c6ab109e))))) (q (q (q (q (w 0xe9c1c845a993e6 0xe461408de31a5e 0x312c1638e291b16 0x12a426e88c10b3a) (w 0xc0d54751938a 0x27ce2b7833b1dce 0x137c33d8f8b0965 0x5430b80b31eaa)) (q (w 0xb3200ac235008e 0x1dcc49e81a30932 0x2042d585ad0e12 0x2a7415087a100fe) (w 0x2144163833b04fe 0x213c4a9885716be 0x232c13f86368103 0x431483e88428167))) (q (q (w 0xb36428884f13ae 0x248a259c5731ac1 0x3cca26fca9f167e 0x2a9448c45ab86ba) (w 0x85c56945ad923a 0x27146ac87250436 0x162a421c6ab10a2 0xb34355458b858e)) (q (w 0x10602082f0859b 0x22ca178cb45116d 0x2804452491d802a 0x2d405b8b111c42) (w 0x3be404c842d0bea 0x172c1e084f709de 0x15545a280311736 0x1bec329803519ca)))) (q (q (q (w 0x2d7c4bf891d06ba 0x185c49786af10ae 0x17dc57640b785e2 0x387444f81510296) (w 0xc401a89070352 0x9c448d41a9846a 0x1e145af8b931ca2 0x17340de81a10ee6)) (q (w 0x166c45c82e30846 0x6a4353808f0a4e 0x20b45af897f0e36 0x1abc428885710b6) (w 0xb0477b800d02ba 0xc6c36d832f065a 0xc6473182bf145a 0x194c68a825903e2))) (q (q (w 0xa546cb82890df2 0xc401a82f1016e 0x33941728015046a 0x2de2d5835d168a) (w 0x1f8a0d4c73911a5 0x1abc0f8c851140a 0x215c3e8898b125e 0xf041f088b10d56)) (q (w 0x96c358836b09ee 0x11c76d867f06c2 0x247405b8031006a 0xa841e08e5485c7) (w 0x213c4bf8953164a 0x9fc16386b510ae 0x23e446a84c7118a 0x13477c42f1808e))))))) (q (q (q (q (q (q (w 0x6a459283c109ee 0x2814018803511b6 0x6a642b897f10a2 0xf0453484231b29) (w 0x20b47dc842d964a 0x16ae42b897f10a2 0x57c24c83a71889 0x378431a8d95053e)) (q (w 0xb1c6c58e1b051a 0x20b450288cb04fe 0x17d6427895310a2 0x145432985ab085a) (w 0x25fc428882d0062 0xbc40d48b9b10ae 0x54418f810a8b57 0x32343868725019a))) (q (q (w 0x57c1d384bf097a 0x19643d0829f1522 0x362c70d8de10c6a 0x232c2fa827f058e) (w 0x213c4a98851140a 0x10b2066c85b0e36 0x1bec19c80cd0caa 0x14545cd81a90b56)) (q (w 0x20b417882350062 0x33642b897f10a2 0x3320d4c00913bd 0x1aac05b891d05c6) (w 0x3fb442840cd9172 0x3ac474e84230ca6 0x3341b08f8b1a2a 0xd401880b7123a)))) (q (q (q (w 0x2e22066c6ab1172 0x1c6c3fd8273138e 0x215c42d889f16be 0xfac35582c70be2) (w 0x8d401a88d7118e 0xbc65b788ae85c7 0x1aac42b87d11162 0x18a417183e1085b)) (q (w 0x3bec31083c101ea 0x96c12b8c070bd6 0x11c76d85af035e 0x19ec7c580b7002a) (w 0x6a41f942e3819a 0x1ca20d4c031006a 0x2b4c1d68a9102e2 0x3bec31480f51d0a))) (q (q (w 0xd42db81fd205a 0xcec2ce82c70062 0xc4319800c82e3 0x95c4f18fa883fb) (w 0x12f633d86fb0dea 0x105a25fc61119a5 0xcd422f840f17f2 0x3c0bf81868b57)) (q (w 0xeac1ff8a630b92 0x16ac47384a116de 0x12f437a84bf1dca 0x1f442ce874704a2) (w 0x7f40d482cb113e 0x213c4a9829f02e2 0x1c6c163833b04fe 0x2144502885710b6))))) (q (q (q (q (w 0x3e2c46389050d56 0xb8c02c88f511ae 0x33400a867b008e 0x10245bb4171816e) (w 0x2dc45641878a02 0x228c209888c8353 0x13c41f681870a02 0x9fc150806f09ee)) (q (w 0x22520fec8cb058e 0x13dc27883ed030e 0x9fc5d282a100de 0x1aac42789531156) (w 0x213c4a981fd125e 0x94460380590d56 0x5c437d833904b6 0x33433d8f8b05c6))) (q (q (w 0x3360d48035016e 0x3344cd855303a1 0x5605b8047002a 0x5433d80cd172d) (w 0x307445c40159176 0x1ae405f8927117a 0xd8421087dd003a 0x19fc76d86f51716)) (q (w 0x34ca05bc031006a 0x3e34470904b1d52 0x5c63b188aa819b 0x250c2cd80cd117a) (w 0x13b406580b70bda 0x2e2c7d8836106d6 0x96c01881b10d62 0x54064867f1db6)))) (q (q (q (w 0x370a05bc035008e 0xd405b81af1a72 0x6c476d825b0d62 0x11c00a80c90cfe) (w 0x3a6486240b78062 0x13c428180cd917a 0x2e2c1b0803506d6 0x6c476d825b0d62)) (q (w 0x11c06480310cfe 0x3a5a0c3c015016e 0x19442788529004a 0x189c35b90a708ca) (w 0x61c2d781af1f52 0x95c5c586f5016e 0x3240d88edb0cfe 0xa3200ac047002a))) (q (q (w 0x2de47e88fb043e 0x21644078c890b31 0xeac47741878d56 0x7468868dfc8353) (w 0x61c2c68b931a35 0x2dc0d4892f045a 0x3ac29485310fd6 0x194c00a8047006e)) (q (w 0xda0c3c6fb0cfa 0x17c43c541a98cfa 0x7f42d58d6283fb 0x14bc2768a9b0d4e) (w 0x540d480eb1a16 0x19f42aa8653008e 0x7320c3c1870df6 0x7f60238a85211a)))))) (q (q (q (q (q (w 0xc2c01b822d8552 0x1faa128c35f01da 0x944294853104de 0x11c00a81871162) (w 0xa3c0fe800c84a3 0x96e67983fe83fb 0xf7c72c8f2f07ad 0x108c0f2860684df)) (q (w 0x3b436d852f062e 0x9bc2cf89790522 0x1bd43158de10742 0x24bc3558851105a) (w 0x94400a8fb31172 0x540d488bb030e 0x22120c3c18706be 0x2e4c302425182a6))) (q (q (w 0x9be428882d1172 0x3ac4ba89670a51 0x365c144867d006e 0x3dba0c3c015030e) (w 0x202148c8af0756 0x369434a40819aa2 0x202154c62b051a 0x2e4c45c88ab0952)) (q (w 0x215c5af88b3115a 0x24bc754884f12a6 0x171449786af1162 0x2afc49e4081808e) (w 0x3fc15487270cb6 0x215c5af89c50952 0x281431a884f148a 0x1c6c70d8a9110a2)))) (q (q (q (w 0x202171c6af10b6 0x15bc66f4081830e 0x20604088ba87af 0xe021ffc1ad1e89) (w 0x225417182730296 0x214450287e307fe 0x22cc357885b0e36 0x1bec19c88b11172)) (q (w 0xb8e02380810cfa 0x3302204c1ad1e8d 0x265424c875d03d2 0x20b46f0828d1b2a) (w 0x22e4357812110a2 0xd8c37d8653115a 0x5428a82e3006e 0x21fa0c3c081030e))) (q (q (w 0x19f401b8c3b0812 0x7c4355428d8df6 0x22c461d803707fe 0xa341b188b9008e) (w 0x20400a818705a6 0x327409285968103 0x203c4278a450ae6 0x356c1d2412590b2)) (q (w 0x20604088ba830f 0x5ba0f8c19f178d 0x195445b416f8d0a 0x9ac55c82e0851b) (w 0x215c5af862b0d2a 0x11c146892f0d5e 0xa3602380810526 0xb8649e87691565))))) (q (q (q (q (w 0xb8e13886310d29 0x13a41e887b90ed9 0x18ac70d8739074e 0x5bc2398b251ee2) (w 0x215c5028b5f12fe 0x231c48286ab10a2 0x11c00a828d11ea 0x15bc041416f8102)) (q (w 0x231432a89cb005a 0x236a016c8f911aa 0x1aac42884a90166 0x18ac2748e1a8107) (w 0x12cc0cf893d0ed2 0x29144bf89b312b6 0x2d7c25485a5109e 0x3c22059c6ab10ae))) (q (q (w 0xa1c142870d0fb6 0x26cc05988c10f42 0x20c32a85a50d52 0x2814416897f148a) (w 0x1aac4288857109e 0x72a016c02d0952 0x215c502897f15fe 0x1aac2d282cb10a2)) (q (w 0x2dec482827f0676 0xb447a88d7118e 0x204023851502de 0x362c6258390805b) (w 0x12a448c8b9b0f42 0x24f439a87a3138a 0x246428a86610107 0x2914259885110b2)))) (q (q (q (w 0x23ec25486af109e 0x20c428416f808e 0x213c52284b310b2 0xd0c59b40838952) (w 0x14540b78083033e 0x254c42b897f1232 0x11c47d86af109e 0x5be1e783d68107)) (q (w 0x1abc4278a450106 0x241c4668c1f1232 0x204023802d11f6 0x14c4293402d9176) (w 0x1abc42c880f0f36 0x72e2c48d888107 0x2bb46d1883305c1 0x2d7c4288a051726))) (q (q (w 0x1aac42b897f12b6 0x1bc30b8083193a 0x63c73182bf0582 0x11cc247828912b6) (w 0x25fc4278a450d0a 0x22dc32986ab10ae 0xb400a835b1b2e 0x20e45988b90102)) (q (w 0x1a14146d009006d 0x196c2b9873485c3 0x1f7c1e98f0919be 0x1c24002870d0f86) (w 0x1ce41438285074e 0x24642548637152a 0x4921c8c82d140a 0x216c38d814b16ea)))))))) (q (q (q (q (q (q (q (w 0x1c6c42889c50b52 0x29141c843a590b6 0x14543558851109e 0x11cc02388f911b6) (w 0x6821c8c01505c2 0x113c0f482e918ee 0x1c2400287730fbe 0xa146788287050a)) (q (w 0x22b41ebcafb050e 0x215c4bf895b0d52 0x216c38d85a50caa 0x1aac4278851105a) (w 0x145414a84730952 0x1f441987048813 0x49464e88430396 0x27e42b987cd0f36))) (q (q (w 0x203c4278a45140a 0x21444e28c4b10b2 0x5c798407d8952 0x185c20488b8824b) (w 0x20c1c8801505c2 0xf5a0e5c02d0102 0xe9c57688331a8a 0x16947b8862b1c36)) (q (w 0x3ae21c8c90705c6 0x11cc1c843d79ab6 0x25fc38d895b05c2 0x216c502882d16be) (w 0x1aac4288857109e 0x241c5bd890511ae 0x145404181cb11ea 0xa540408047002a)))) (q (q (q (w 0x294016c8bb005a 0x2060168047059a 0x275c55280b3119d 0x1cca041c6ab10a2) (w 0xca41938fcd1b46 0x2a7c49184df0f36 0x16b425489b30106 0x28147d88b9b0526)) (q (w 0x215c4bf885113ae 0x2164407884f148a 0x11c01680810d56 0x20422389068103) (w 0xb4355885113ae 0x1fc02e4081808e 0x1d146f182a112e2 0x2a341d3870f0e52))) (q (q (w 0x275c4e284a91896 0xd6c799408381fe 0x206040802d014b 0xd8c1ff85470a4d) (w 0xb445e40b38df6 0x72c023876e8397 0xb645d802d0102 0x3702040cc0d11e1)) (q (w 0x1104293852f0dae 0x25f437d86f5006e 0x2e046f441cb802a 0x341c00689791c06) (w 0xdc0c980eb109a 0x72c33c8293930e 0x7e431141cb802a 0x11042938b170dae))))) (q (q (q (q (w 0xb8600a8036859b 0x1bd20e5c1cb0059 0xb2166c679059a 0xb821c8c1cb1b7a) (w 0x2e5a1c8c39106be 0xb41c883ff8cf2 0x1e8c3a841cb8396 0xcec1a1893d0e6a)) (q (w 0x17244f98cde8723 0xe4461989cb033e 0x5bc428895310b2 0xb1c355884f148a) (w 0x2fbc5fd89f68813 0x17ac1e08cdf0356 0x2a74150818f00fe 0x2d7c2d788ad04fe))) (q (q (w 0x213c522895310ae 0xb1c357885b0e36 0x72c37d83391156 0x71a0d5c617005a) (w 0x103c44c800f0332 0x312c6eb88d30b56 0x12a446d816f0eaa 0x102620488b68843)) (q (w 0x17ec16380ff0842 0x16429781210672 0x291442b87d10efe 0x271442d871b109e) (w 0xd9469886ab10a2 0x11c0e5802d002a 0x65c0e344218a2a 0x225c00785a904e6)))) (q (q (q (w 0x230c2d5840f186e 0x23040b787551896 0x291438d84211196 0x216c4e2877f0fa2) (w 0x1aac4288857109e 0x14bc0908339008e 0x12a400a83651a62 0x6ac1f981cb00b2)) (q (w 0xb437d8c070c2e 0xf3c4e5400f8396 0x231447c82650b96 0x25fc339865311aa) (w 0x6ae02386ab10ae 0xe444a0828316a9 0x236c0b786a9178e 0x215c4bf885910a2))) (q (q (w 0x213c52284b312a6 0x10220e3c4a90d56 0x12a44278a450966 0x29520e3c6ab038e) (w 0x387c3f085310742 0x18f40a8872684cb 0xe461398de50706 0x16ac0ae84810019)) (q (w 0x102602388970342 0x210c20482d10721 0x24f439a87310eea 0x312c090885b0e36) (w 0x9943558851138a 0x2b52168c02d0952 0x1a5c25a8e130002 0x2d7c5028a3b01fe)))))) (q (q (q (q (q (w 0x1aa44278a4502de 0x312c2ce885712fe 0x18f42548851138a 0x3c7a000c85b0e36) (w 0x225c00082c1024a 0x368c0cd8239032e 0x172c1e082d1067a 0x4842ce88c3031e)) (q (w 0xdc0b78b59178e 0x14540e388cb1182 0x25fc02c86530bf6 0x1aac4278a4510ae) (w 0x5402381cb0356 0x6016800f0ce6 0xa32007cf4d17bd 0x3c45b4125802a))) (q (q (w 0x32cc1324197802a 0x1aac42b897f0952 0xcd420b88ae8337 0x22c2878ef108be) (w 0x2d645e3818f057e 0xb843fb8653008e 0x1640cb819b07e6 0x25fc0e581250ca6)) (q (w 0x3c355861710ae 0x3d3401680150002 0x64598001002a 0x2b441e083df0859) (w 0x16bc3bc86271dc6 0x72c22086fb1eae 0x11c01680010cf2 0xe9c03e8bc68117)))) (q (q (q (w 0x368c74283a50b52 0x1c6c42b897f140a 0x21444e28c4b10b6 0xe9c25a407d8952) (w 0xe42988ae90f36 0x1f431e87fd1292 0x1bec19c847301fe 0x203c42b897f0cf2)) (q (w 0x312c42d871b10b2 0x1f62548851138a 0x3cc415a80bf0a5d 0xb4c61d887f002e) (w 0x1d54457807d0582 0x1647ab803312d6 0x1aac45b88570fa2 0x5433c84410df6))) (q (q (w 0x22c45888b3115a 0xb40e58001008e 0x1660b981b68003 0x254c38d80831b39) (w 0x213c42d8a7d138a 0x230435982c710a2 0x1f625488e12096 0x40168673172d)) (q (w 0x131c190858a8107 0x23fc08188d5118a 0x1cc44218b3e8117 0xeb40b7807d0686) (w 0x213c71589d7148a 0x1acc090859d10a2 0x238482588c1006e 0x1d640208cba80fb))))) (q (q (q (q (w 0x67c0ce893d00fe 0xcec54e80ff0542 0x24dc0b784b304fe 0x1e3c4a98a450e36) (w 0x213c42d89c513ae 0x10625486af10a2 0x1041638a61126d 0x8dc0a4808b00fa)) (q (w 0x1f633081f08083 0x5428a80830081 0x40e5802d0bf6 0x3d347994041808e) (w 0xffc00a80410002 0x645d802d0002 0x108c329826f1f5d 0x79454d84f7011a))) (q (q (w 0x14a429786db062a 0x1bec01b80eb0df2 0x13dc04b80150002 0xdc075852f1536) (w 0x13b2016c001002a 0xdc075878d0016 0x540238fb3005a 0xa847f68794805b)) (q (w 0x3bcc27b842300de 0x9fc47d865307ce 0x2da020c04711aa 0x1041b584f707c2) (w 0x235446284c7058e 0x1a14329802d008e 0x10600a80010df6 0x220c0a9901b0551)))) (q (q (q (w 0x3654466408391ba 0x9f40418aa70117 0x20b45af89530ea6 0x213c42c82090d4e) (w 0x3ebc4b3885110ae 0x23409d85291e3e 0x3bcc27b842300de 0xdc09083e70b62)) (q (w 0x1bec3428653005a 0x20e02080150002 0x2fe46e8c0d11a5 0xdac27b83e10521) (w 0x1a1401680410106 0xb600a80010df6 0x13dc5df8eb1190d 0xb4020cf3f1e6e))) (q (q (w 0x401b86fb0d0a 0x3bc27b402d802a 0x3cca041c13f027a 0x5401b8083005a) (w 0x1f44178402d8002 0x22c4357885701ff 0x13dc1e083e1125e 0x11c5ef800f027e)) (q (w 0x54000802d006e 0x49651288f88207 0x12220b7c08d1aad 0x40c37d86530782) (w 0x254c81388ac832f 0x3c7c7d78ea9109e 0x65c27b806f011a 0x400a8293006e))))))) (q (q (q (q (q (q (w 0x25ac4de4197805a 0x25fc09287d11d1e 0xf0402386ab10ae 0xdc0cb809709ee) (w 0x408186fb0ca6 0x174445b4125802a 0xf643fb82bf031e 0x1aac42b897f024a)) (q (w 0x65c04b84f70782 0x194c0818015006e 0x24f204bc0010df6 0x1a3c1eb4125830e) (w 0x1c4440285870b22 0x22dc244865f0cc2 0x216442d871b101e 0x1b9428a8f1f1f5e))) (q (q (w 0x14c419c812109ba 0x3b444b382090782 0x13dc1f6816f06c6 0xb41498c070206) (w 0x5401b8097027e 0x2df45cb80978002 0x5247d7885712fe 0x13dc1e083ed02de)) (q (w 0x11c7998c07027e 0x401b80971aee 0xb6081802d002a 0x25c01683631e65) (w 0x8b2016c015006e 0xcc044850103fa 0x2261f484ef09ee 0x357445c81e5039d)))) (q (q (q (w 0x1b6c211882d062e 0x3ebc4bc852f10a2 0x22404c8d0d14de 0x286401980151802) (w 0x401683e909ee 0x3ce415a8f5c8113 0xfa433e84f70112 0x22601680011a1e)) (q (w 0x23ec47c8655016d 0x25e04480470522 0x404b85011da9 0x144c5014097805a) (w 0xe3477c40b7808e 0x404b80b707ba 0x25e044802d0066 0x5404b8a751f2d))) (q (q (w 0x25e01680010066 0x1f0c3d1862b03b5 0x22e445b89bd07a2 0x16e4502882d070a) (w 0xfd40f281f510a2 0x144c4db8b850d56 0x13bc4b386db011e 0x123c248852709ee)) (q (w 0xd6c6cb86f90ca6 0x11c23984dd0a2a 0x2245cd802d0002 0x2be474e40b7812e) (w 0x22e43c488b68207 0x108c3558851105a 0x22404b80b70206 0x10b2044c02d0066))))) (q (q (q (q (w 0xb3477983c107ba 0x402380890882 0x36144514089805a 0xcc061409791d6) (w 0x21444eb8bda816f 0x11c458892f0d5e 0xb402390ab0112 0x29604480a50112)) (q (w 0xb453a8089172d 0x13b2000c0a50002 0x445d402d81d6 0x22650c82e08003) (w 0x11c00080c90dfa 0x87c0678d94814b 0x5471940c391f6 0x19cc50c81b1019f))) (q (q (w 0xd8c02380c91716 0x437e86f9014a 0x540d486fa814b 0x40e00080470192) (w 0x7041d48151052d 0x275c7058b5f101e 0x167c32c886910d6 0x23fc47d88e51efe)) (q (w 0x234a090cfb111ea 0x5267c688e1170e 0x61e45e8e8b1661 0x65e7d882db05b2) (w 0x32415d85df158d 0x3bc40cb8001008e 0xfac24687f71d3a 0x73408183650672)))) (q (q (q (w 0x29406480151cfe 0x65e02380010362 0x2ca0cdc2790f95 0x11c0d880c90bde) (w 0x2cc199819a8167 0x3421980e30056 0x6c42948527006e 0x61a059c64b008e)) (q (w 0xad404385e90bde 0x14942b2811b00a6 0x1fdc249800d0866 0x65c56880b3006e) (w 0x40c1b286f30672 0x7342438fb10362 0x32400a80a51cfe 0x1c4a029c0470002))) (q (q (w 0x14c47f821f0242 0x14e0528fb1008e 0x149c05985dd1d99 0x39fc0e680530a62) (w 0xd9437980a50192 0x40d880150206 0x121c1dd4053808e 0x17b401b81331cfe)) (q (w 0x32400a836500a6 0x29400080470362 0x22406440538206 0xda043c001008e) (w 0x540438053016e 0x11c00081b10192 0x3243a5874c80a7 0x1bec1b18033008e)))))) (q (q (q (q (q (w 0x2260008053010f 0x349a059cce720f1 0xedc45e40b79f62 0x14bc7788137018e) (w 0x1ae400e80b70846 0x6c406485ef0d6e 0x194c0008fb100a6 0x2de02380a50112)) (q (w 0x38e47f821f0e25 0x7443b180811245 0x1bc15340819f62 0x179c08b818f0282) (w 0xe7413f833b0aca 0x153c3ca84ed086e 0x3bc29785290846 0x38c0a480810196))) (q (q (w 0xcc0d880c9016e 0x194c6fe86f300a6 0x40528fb10112 0x20406140b7808e) (w 0x14a429380cb0846 0x2dc061c5312096 0x47d880470362 0x2de0448653014a)) (q (w 0x4ec15e82d906dd 0x3ec406485e101de 0x14c3298047014a 0x24c467a41038002) (w 0x28dc015819b0bde 0x342c199800d073e 0x4ec07480df177e 0x17bc05940df8c96)))) (q (q (q (w 0x6b41b740b39f62 0x20dc7d880b30bce 0x14bc2d884230a9e 0x5408180df09da) (w 0x14c01981b10192 0x29473f86530002 0xe641f540b3808e 0x14a429380df01d3)) (q (w 0x39fc05b80b30a62 0x11c0d880c9002a 0x40298033014a 0x3a8a059c0890de6) (w 0x2de46b88e1169e 0x22c7488991111d 0x174c434882f094a 0x1e543d6827d016e))) (q (q (w 0x142c2a786a7124e 0x16c41cf84170846 0x194c2f68fb107b6 0x22f40b888ac8117) (w 0x22c27680cb1f62 0x14c01981b10192 0x121c73f80890166 0x22e0008047014a)) (q (w 0x1fdc7a483db1df9 0x16c467a8efc816f 0x13b206fc5ed07b6 0x2dc06f836b1d82) (w 0x416404540b78066 0x32473f8487016e 0x402980470362 0x22437980b3014a))))) (q (q (q (q (w 0x22e41b8aac8113 0x1be40198363019d 0x40d880530112 0x63c1534089808e) (w 0x1adc2a785e70f2a 0x13dc277842300de 0x13b4077852f1a4a 0x20419d827f0196)) (q (w 0xcc0d880e3017e 0x194c6fe80830df2 0x21c0528fb1128a 0x406480530112) (w 0x25140d880c3008e 0x2240438fb10ca6 0x11c00080c900a6 0x20c0438041014a))) (q (q (w 0x406480530112 0x30040644041808e 0x1002029c0470362 0x31c0b986210c52) (w 0x1adc35c8355003a 0x4e46e185e30bde 0x14c74f836507d6 0x2f7c60385af002a)) (q (w 0x10433986f50362 0x29402380010192 0x300c84b883c80a7 0x3e2d7800f0882) (w 0xbe48538cb90c41 0x17b42f28ed10103 0x3c1b285af00a6 0x1045ef8673014a)))) (q (q (q (w 0x40d880150192 0x1adc2f24053808e 0x14c29484f10102 0x540078d311d3e) (w 0x16bc5ef80a50362 0x32402086730dea 0x3592000c001008e 0xd6c37c400f8c7e)) (q (w 0x2d7c24a8b88802b 0x18d44cb8c188083 0x19ec7c540478c5a 0x20632b8d9480a7) (w 0x20e2a8856b11b1 0x4152043c4b11add 0x189a044cc1b149e 0x1a9442a862108ca))) (q (q (w 0x1dec58840a582f2 0x340a059c2c30332 0x243205bc267067a 0x14cc48a40bf97d2) (w 0x12a448140c397e2 0x30c26240cf8956 0x411d40c3819e 0x38e237855e81bf)) (q (w 0xf4a081c6a5073d 0x327427087490006 0x48638887c90952 0x33d209bc5331ed5) (w 0x1b020a4c5af0bde 0x102c00e41718bde 0x245429988fe830f 0x6fc602419797e2))))))))) (q (q (q (q (q (q (q (q (w 0x269434a88330422 0x53e29c814e8337 0x67e1e283c9127d 0x38d20d4c1ad1359) (w 0x14244c741ab8c76 0x135c72e8f4a837f 0x242ac83b88383 0x266777809909aa)) (q (w 0x71e0198a311e45 0x267c04cc4fb0132 0x17bc16c81cb8382 0x37dc64086c31c1a) (w 0x154421341cd89f6 0x19c5d041cf99d2 0x3c8c66380270ab2 0x17bc4cf8099012a))) (q (q (w 0x25627d81c10be6 0x20a04ccf6d0565 0x22da041c6e916b6 0x20c43a8b070b96) (w 0x2647698b9b0107 0x39ac1e086fd117e 0xa46638c590dae 0x6ce14781b28133)) (q (w 0x12844f283731425 0x2324461910d0ad6 0x1a4a0e8c34720d6 0x23ac48c84a10c56) (w 0x21dc5838b5f0b96 0x74437541db90ea 0x7465cd8ed303b6 0x40ac4c2839b0019)))) (q (q (q (w 0x172c3158b3283b7 0x247c49284a118c6 0x76c5cd81d111e6 0x299429886d70132) (w 0x39ac66381bf18b2 0xa437e84fb0782 0x6fe5c98ab08133 0x26627d809909dd)) (q (w 0x20e43e78c911e45 0x3b4c45781bf0942 0x74639d901c837f 0x318c315879d1d09) (w 0x23cc48f89250942 0xecc00681d1037e 0x194030802b08da 0x75462c8ba10742))) (q (q (w 0x25463f86fd0132 0x2560e685f30bde 0x20a04cc4fb0395 0x166c2dc81f30ca6) (w 0x1b5c68f86a7117e 0x397c049804f006e 0xf047a786fd000e 0x3b4c04141bf9e46)) (q (w 0x40ac0d98b9b117e 0x19c26a86db0dae 0x343437e84fb001a 0x1b6c70083668107) (w 0x24c0278037037e 0x1bf401580831cbe 0xf047a78d0d0762 0x2641da8f231dc2))))) (q (q (q (q (w 0x1a9c2db8bbc8107 0x9dc794855b0dc6 0x37448178eef0062 0x942ad8ba11cbe) (w 0x73479184050106 0x1b1416c80990762 0x20e04a8bcd09f6 0x2f3404185511989)) (q (w 0x38041b64083812a 0x704041899e8127 0x20e27d8095179a 0x19a04cc1c71ddd) (w 0xe4c1dc80271cbe 0x2dfc62c8ba109de 0x2545e684fb0106 0x13c1dc8f4a804f))) (q (q (w 0x13ec791899f07ce 0x40bc4cf404f8d4e 0x16cc6fd84d7037f 0x9c2ac804f0b62) (w 0x2545e6808316fe 0x264c45f402789f6 0x20e1c984ee809f 0x25668f8e770625)) (q (w 0x22220e5c3210da5 0x33c5e441cd95e6 0x76e1a388c883a3 0x240a0f8c3ab11e1) (w 0x88481941f590ba 0x33c47a41fd98be 0xc440fe40cf83a2 0x406741d18672)))) (q (q (q (w 0x26c466f4211996a 0x1a0a110c5711436 0xe1c626422d97da 0xff464a81ef00e2) (w 0x1e5c3e780ab0322 0x64600881530e9e 0x21d43cb87f30459 0x8b62b881ef9496)) (q (w 0x7be4958f8703dd 0x14dc48189391fe5 0x240a11bc5311216 0x27f211cc90b0a6e) (w 0x243444988e310be 0x8ee0fe88d11256 0x1bb20f7c1ef119d 0x2242132c6d106e2))) (q (q (w 0x39943f841ef83de 0x9be0d8891684cf 0x158a0e4c31f0391 0x9fc11d428d804a) (w 0x360a11dc8d111c6 0x2d7c57b83fd0b92 0x202c406877d0f9e 0x128400881530b32)) (q (w 0x17e4640429184e6 0xa5e63488788527 0xa9e0a880fb0705 0x159c46880011191) (w 0x19a430042a98ae2 0x3bac2f342b38852 0x18f469d837e8587 0x375c3988725063a)))))) (q (q (q (q (q (w 0xd044f88351069e 0x3c643738d84859b 0x1f543e7871b1072 0xb462508e47192a) (w 0x38a170c72b0dd1 0x150c49542f1977a 0x7bc48542f99202 0x135c2358ba083df)) (q (w 0x12ac5828e30863b 0x1fcc43a8e30863f 0x159c57a43339b4e 0x2e0a1a7c533066b) (w 0x20921b2cda70af6 0x1bac54c88750d3e 0x252c37143678332 0xdbe115827686d7))) (q (q (w 0x2e8a007c00f0e4d 0x14cc1b8cb0f1466 0xdfe25089e886e7 0x134c26a846d1259) (w 0x1f1457383d2871b 0x11dc06c838b0eb6 0x2b943cd851d0a36 0x2bd21c8cc970a66)) (q (w 0x223c48888cd0962 0xe964f38806873f 0x134a1d4c03506d9 0x14dc38943b788da) (w 0x92437643bb8942 0x4cc01b43c58dd2 0x158a099c36106c6 0x36821e8c46b023a)))) (q (q (q (w 0x369a1f6c57b148e 0x2a621ffcda11362 0x100632985e7031e 0x144a1f6c4b107d9) (w 0x101627b84f107c2 0x10262f28fa70d0d 0x224c44583651111 0x105e2d384b68817)) (q (w 0x108629b8ad717c1 0x22ba213c2012149 0x15ac45a442da0da 0x22fc21bc1b10867) (w 0x16c1fc84c8888f 0x2d7c59281fb029a 0x202c406874f160e 0x12842b68fc316a2))) (q (q (w 0x21fc45a88af1172 0x22ba0a6c8ab116e 0x20241fcc87f16a6 0x43e46a0814d138a) (w 0x11cc33e86791882 0x194c12f835f006e 0x111c37a80150df2 0x53645881b10a62)) (q (w 0x21e4223c80f07f1 0x22fc1a386ed089f 0x53429890f90bb6 0x138222fc17105ba) (w 0x2d9c0e68be50722 0x21e43f98791101e 0x22d4524887510e6 0x6c406782e5117e))))) (q (q (q (q (w 0x5c416e845f0bb6 0x22c40a685310b8a 0x21fc57a88b28723 0x5340d88531019e) (w 0x22d41b988ae88bf 0x6c422f90f906e7 0x22ca22fc8b1029a 0x350445b88af12d2)) (q (w 0x14c41c8845f0d8e 0x240a1c8c8b1029a 0x14c4457896906e2 0x117e0d888b1029a) (w 0x243c482837f11d5 0xdfe45881b108be 0x143222fcdef1155 0x17bc0b886bf05ba))) (q (q (w 0xdfe1c8845f06fe 0x22c487c814d06e5 0x38c20a6c1b106fe 0x11d43db4373969a) (w 0xdfe3cd859101b2 0xe465b3851b1bbe 0x2c3a22fc65d1b99 0x4f41b644759422)) (q (w 0x304223bc3170622 0xa246b344818672 0x12261b888ea890f 0x2c3c45790c716ad) (w 0x292424388aa894b 0x20244038791137e 0x22fc255856b094a 0x1bf436d88b1116a)))) (q (q (q (w 0x6c4298855d029a 0x330c19c8ee8829b 0x292445586e90dda 0x121e2528807137e) (w 0x34e47880d311d5 0x10ce0d88433090d 0x26720cdc63d0335 0x18ac4f2899514e6)) (q (w 0x1c343c387db085e 0x2d9c28d804308fa 0x59c4398791105a 0x1974513873f0dd2) (w 0xeb458384ab1442 0x3c9a243c59d074e 0xfcc20f44a59262 0x2f8c0048e790066))) (q (q (w 0x142c00b85f300d6 0xfce5d78dae80d7 0x135a20fc3571af9 0x1e044f644b788d6) (w 0x12fe2468626897b 0x188431384650889 0x9fc6918c3288cb 0x15ec29d8b0089bf)) (q (w 0x22fc45588b31162 0xcc1d444e9916a 0x3b1c2a6800e8753 0x68a007c7af10ce) (w 0x1a4a276c59d0b46 0x24ca287c65f1ff2 0x2c9c573451387b2 0x2c2d982ec8a4b))))))) (q (q (q (q (q (q (w 0x38040bc8dea8a77 0x33bc5a945479a2e 0x153e2f78bcc8a9b 0x1b7a2a9c3390825) (w 0x146a2aac6dd17a6 0x5d47bd455d9bce 0x159600088be82eb 0x15be4598c410ae2)) (q (w 0x1b7a14bc2971849 0x492071c6e101c6 0x1ebc5578a8b0c5e 0xcec3cc879716be) (w 0x15ce5b08ae6824b 0x15360a982c50a99 0x178a2c3c71916a5 0x1ce445842c38586))) (q (q (w 0x20c463a458b915e 0x2aec3ec88b310fe 0xa2413983110636 0x98c19c83471156) (w 0x20d44df88bb115a 0x27e471b88410e36 0x20b44ca81e51072 0x167e3158aed106e)) (q (w 0x32025c2730095 0x14cc45a40918122 0x22d46d088b28b4f 0x16ae3728ebe8b53) (w 0x16b645a84ab1161 0x22d218fc533063d 0x12c446445d38962 0x174c45945dd918e)))) (q (q (q (w 0x137e19d84de8bc3 0x17d636f8bad0aa9 0x176a214c4291e21 0x1bf445f45f78dfa) (w 0x28cc5a94605a1f2 0x27bc17885f48c23 0x111e223886a8c2f 0x361a319c67920b5)) (q (w 0xfe445e8ed7164e 0x18d60cb88b51162 0x27ba31bcfc31155 0xb3c44a42f185e2) (w 0xc94449463f90fe 0x98e13188b8864b 0xd9a325c6fd16e1 0x225445f8cc3068e))) (q (q (w 0x218c57743678b8a 0xb740b846698b2e 0x2f8c0dd80a08cff 0x1a0e22987a88143) (w 0x1a162a8873709a5 0x225401380a11f39 0x55c34286570b3e 0x3ac674826901ca)) (q (w 0x15942a8852901da 0x149a050c00105ca 0x3b6282855119f6 0x37447db459f8142) (w 0x15444bc468580ce 0x14242cf8d690d0a 0x28645c85510142 0x2846c680ed19d1))))) (q (q (q (q (w 0x35a42a88cae8143 0x2860508a650a12 0x3afa076c3e710c9 0x284000859f834a) (w 0x1a1e16c8d728d0b 0x407a168c3ab05a1 0x3034457468f8e42 0x128414b46978cae)) (q (w 0x239c83d89068d63 0x1b1e4a280c88d67 0x21cc387cc510f41 0x22c445984a90d1e) (w 0x22e434b88b08d1f 0x6941a0868f0d8e 0x69445680010142 0x132347c0010142))) (q (q (w 0x342c5e18f271f46 0x9f47548cf505b2 0x1a142f785650d1e 0x2840648001034a) (w 0x3f8c75a88be809b 0x26fc2b88eae8143 0x22f486288611166 0x1342b28001034a)) (q (w 0x29b4113818a8d0b 0x20ac00d868f99aa 0x1a5e2f782d91a6a 0x1a1434b804d0199) (w 0x33600081a50192 0x40d2c6ff02e1 0x33416e80c9009a 0x142416e8d72819b)))) (q (q (q (w 0x13400086fe8d0b 0x231a363c5ef0d7e 0x8b445942a98552 0x1c6645f871390fe) (w 0x1c62394c347117d 0x1cae45584fb0002 0x1caa38cc7191155 0x1b1c0668685035a)) (q (w 0x17bc16c868e8e57 0x28623b80a08d1f 0x9d411484090d4a 0x9347d8800103de) (w 0x94c20e824e84eb 0x93e13a8277006a 0x22fc2f485311d4d 0x37ec0e883eb19f2))) (q (q (w 0xd40f786a50b62 0x383c83541d18002 0x1b34433881913ea 0x383c49242539f62) (w 0x1b34433881904a6 0xe4c03384d90a62 0xbb42f386530012 0x3ec400081ef0bca)) (q (w 0x1a940e880a080cf 0x62c014802500ce 0x7740bf816d1e02 0x14ec00d8fb1049e) (w 0x14ec347800103de 0x13ec2f7804d0e56 0x1a1436385050036 0x322c2e14067819a)))))) (q (q (q (q (q (w 0x33627d8fba8143 0x39ba0c5c6ff1901 0x74602680670002 0x165a0eec509134d) (w 0x14147dd41ef82a2 0x14a41da892c849f 0x94e78184d309aa 0x125a13ac1d10bf1)) (q (w 0x8c4ce856d0972 0x1efc3c187310e0a 0x9c0c540238f76 0xf842008a1685db) (w 0x175464c43eb8bda 0x1bf435f44019a16 0x33a4032836a8813 0x1076284804d0aa2))) (q (q (w 0x314871806502ad 0x2eea062c2b9018e 0x1b72063c6e10ab6 0x31c196896503aa) (w 0x3140c38a4c8b87 0x23c16d82891266 0x21146e7861e818b 0x1424362418799f6)) (q (w 0x1b1e37e8c6c8bcf 0x40608081090b25 0x2582395c0551a8d 0x1cde35282bb02ee) (w 0x329239cc7c107a5 0x2b1c55447458dfe 0x1d2e2bd8f0e8e8f 0x23dc46a89d5110d)))) (q (q (q (w 0xefc469474d91fe 0x221457a88c2877f 0x347446b475191ce 0x1d56463890b120a) (w 0x22123acc33b13a9 0x40f42728a8100f2 0x37d404e475b9722 0x1d8e0a98890813b)) (q (w 0x22aa3b6c963155d 0x30947f0476f8e52 0x12c419a47738dd2 0x165c29b8762866b) (w 0x1d8e2b384a115ce 0x1de648a85671215 0x19ba3bdc86f1561 0xb3c148466f8a66))) (q (q (w 0x26e003809a8523 0x3c2003c00701e1 0x2403440f18012 0xe601c800c8013) (w 0x32024c0490019 0x39c006406180c2 0x36070800c80d3 0x2c0a070cf490fed)) (q (w 0xa2420f40e78ce6 0x1e060348988883f 0xaca3c3c28b0fc9 0x9d406f42b38b4a) (w 0x9d62ce90e081bf 0x1d6a287c59d0a1d 0x1b2486245a589ba 0x30e25d80c28eb7))))) (q (q (q (q (w 0x66a3c4c0011169 0x1bf437b419b8042 0x19941a486ea8f17 0x190e3218e4e8f1b) (w 0x1c6c5c48d111555 0x8f4398479996be 0x1284558869b08f2 0x1a7c2e382a2847b)) (q (w 0x171e2998b9488f3 0xeac25586110985 0x1f9c24384c28c23 0x14cc255845f10ea) (w 0x3f6c4cf44878ad6 0x1e7639881aa8f37 0x165c1ba86650296 0x15c42c18cdf0f52))) (q (q (w 0x1e722c1ca450942 0x375c413869b0cca 0x15dc520479d8942 0x391436587a48f5b) (w 0x9cc0a9871b0fb2 0x142472546cb859e 0x1ee609f809a8f6f 0x51e1a281470701)) (q (w 0x20023a3c5af0e8d 0x160471f47c185b6 0x1f2e0b181848b03 0x19b6515866d1af5) (w 0x3c23e6c46b0771 0x1a3ead04f0276 0x4ba09dc7d50276 0x2c2c52b412f8b0a)))) (q (q (q (w 0xac635282b08b0b 0x172a246c48d0a4d 0x37ea123c5cf048e 0x15244ed47d588d6) (w 0x1dc27243298652 0x34ca03bc4b10afa 0x14dc25884210bfe 0x15f62d88fda8a93)) (q (w 0x287a2ffc5af1709 0x66426f47db8bde 0x22545c9827489bf 0x10c633084308fbb) (w 0x22dc4558a9706cd 0x1f8608c831486cf 0x1f8e7258e612061 0x25ba1b3c6e506cd))) (q (q (w 0x27ec37547e59302 0x21fc372876f112a 0x13ec2fc86c48fd7 0x21fc45787931166) (w 0x22ac44a82df116e 0x60c6d187988f27 0x12f431c886910da 0x1bf445a88bd1c2e)) (q (w 0x9cc83188bf0002 0x14140c1c1990d86 0xb7c43f8a970f26 0x12f644a88ab116e) (w 0x22c4455834f10fd 0x12f406485ad116a 0x22cc27f8182869f 0x22ac54b8895069e)))))))) (q (q (q (q (q (q (w 0x60e45b82df10fe 0x22bc1a7c5330521 0x225445b887f0306 0x12f406488b51162) (w 0x22fc75686808307 0x13fc459822d0ade 0x200c36286c11162 0x8b445f44bd8bda)) (q (w 0x19a2340c87f1156 0x159c334c1530942 0x1a0400088b50962 0x22ac43f84bd115e) (w 0x161e29b85868d03 0x1b0c37e88bd0c72 0x3c62361c001116a 0x1c6c0558af70536))) (q (q (w 0x202c409874f0efa 0x13ec458853307f2 0x22d40a982730d86 0x12f445780110002) (w 0x64443a40ab90fe 0x22bc2e28e310942 0x1fac43f8663097a 0x1a0445980ab117e)) (q (w 0x60c4558895152e 0xf9c277419185be 0x6c46f684fb097b 0x16bc353805f115a) (w 0x1fac0c888b51fc6 0x1a0445980ab117e 0x22ac54b88950306 0x47f140ab85be)))) (q (q (q (w 0x1dbc209887e8307 0x22ec44a88b50002 0x3e1471841918156 0x22ac340c8bf112a) (w 0x1b0e05588bb0322 0xfe472185390d95 0x12e43f81530096 0x85c0c78dc31b89)) (q (w 0x2e220e2c3e1038a 0x1b2e3d28c2f1c86 0x2dfc45885ad14f9 0x71436581050a72) (w 0x203c38d87d90096 0x216442d8b5f0efe 0xd141a1833b10ae 0x1b0c0a98413190a))) (q (q (w 0x22ac54b889504e6 0x145405588bb10fe 0x3212025c6c90322 0x1e46cf875f10b2) (w 0x21fc455804b1166 0x12e0c880ab1176 0x7164278a45010d 0x16bc4be8b73194d)) (q (w 0x275c71c88b90ce6 0x38dc0e288b310a2 0x12c45e88ab112a 0x21fc05588bb0322) (w 0x38dc42d871b1d26 0x2ac45d804b117a 0x38c445f404b912a 0x38dc42789bf0096))))) (q (q (q (q (w 0x22ec45588950322 0x13dc459404b8156 0xa941e0806f00f2 0x1a7c4bf89530b9e) (w 0x3ebc1658857109e 0x1dbc455819910fe 0x22ac54b88950002 0x12c45b80ab1176)) (q (w 0x71681488aa8323 0x22ec44a85530df5 0x22ac54b81c50ca6 0x22ec02588b710fe) (w 0x22d434088950156 0x22ac05588bb0322 0x198c2bf8a068157 0x117c5848a208323))) (q (q (w 0xa961348094838b 0x23ca165c5f114d9 0x275c70b434596a6 0x3fc222fc8090827) (w 0x17b46ee45538e86 0x385c2508b408aff 0x1b0e3b68a7e8d03 0x1b2e13988bd115e)) (q (w 0x225436588471179 0x37747d885ef0afe 0x229434089108e9f 0x15fc3a7892311da) (w 0x60c6ee8fb10bde 0x1bf402686168307 0x22fc5c581828aff 0x2bf44b841838ca6)))) (q (q (q (w 0x22d443f88ab010e 0x60e65081828d03 0x1a2c0ca88671545 0x1d3e2b88dbf0b26) (w 0x1ebc00781471279 0x4042007c2cf04e6 0x1bea0a3c06f0196 0x25141fc475f8672)) (q (w 0x1db46ff88088edb 0x14dc05188b91bba 0x251436588948edb 0x21fc45c86390a9e) (w 0x1db63b685371bba 0x1db445088470d95 0x416e8ddd128a 0x22fc45e88b90c5a))) (q (q (w 0x102445f46cb9942 0x60c65085030d96 0x17dc27d857e8d97 0x60c6ee8fe30812) (w 0x29fc59383448aff 0x1bfc6548c8105f2 0x60c65088931256 0x15fc36588b91bba)) (q (w 0x2e843e684d685f3 0x60c32980ed19ba 0xa721a2c4fb1bba 0x3e4c13f8273024a) (w 0x496442888110fa 0xcec13f89550539 0x30ac2c388c2853b 0x9cc14e88cf1192)))))) (q (q (w 0x14dc19d854c853b 0x228444d88970642 0x69c092829d114e 0x1bc1578345205e) (w 0x22e432c865b0582 0x33742bf80010d96 0x329c45685e5031e 0x37740c1865301da)) (q (w 0x13ba092c99f05f2 0x135a14ec4fb0bbe 0xd1627d8ba10faa 0xa742f483e1037e) (w 0x194c07681250b66 0x76cddd0306 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(2,224854557343762),(3,981874339568910491),(4,116561320018069),(6,873801142919995547),(7,8518921544236074561266355527819289),(10,140754602647735),(17,471004797551800011191103465346832666026018),(19,1139547609352544425),(22,8634062628077182607519),(23,222656339492894),(28,13020446739),(32,233660247539753),(34,126033542186047456325828627),(35,107599010113652316061270034),(36,106663500800149),(37,127005808197784),(38,139104932937947),(39,210023768047710),(40,1148518522038804630),(41,140203504623791),(44,819750801170038951),(47,17047027771),(48,959373384130699413),(49,959373384130732181),(51,1121524965579645097),(52,873801142920011931),(53,5050889508412690884683924377903254),(58,93696436745360302324047897),(59,1540281106178498585),(62,196819494035503),(64,199020128329802),(65,118761685819587),(66,873787398823288983),(67,1540281106178695193),(68,6863008520379512373340),(69,228709693767788),(72,873798943896756375),(73,628931273101677823104461815962),(74,9298014799895098245269),(75,13577839576126963171430),(76,41376886855392946000521438505370574997),(77,963859941059395735),(78,1017931175744962711),(80,563009331613106212),(82,8781708644858771955875),(83,3800443657084633423922),(85,12215189656),(88,990909029164458135),(89,33249260510064489745686564),(91,1441184319506030617),(93,631420149132809441467375648930),(95,1144052859253997654),(96,9298276034512277405788),(97,12544920997089721884692),(98,616559429491437888107554603161),(99,1153060608600088764),(100,136904634491092),(102,9372081033454177394872),(103,119861130461267),(105,1135033563357372488),(111,1053970421346164936),(112,1040442027123564713),(113,9445872496306011209884),(115,1148547663124029642),(116,963883583579685063),(118,9187532509231957090415),(119,128657558921370),(120,981891931754954907),(121,76472601789873624123146395),(126,57491017589530227767376192838092308498),(127,233659643371590),(128,193520355221533),(129,909835989534924979),(131,6612365140995113058910304561848349),(133,126033911165968225795260436),(134,140203773452446),(144,465523227511552005697920345700783280603160),(149,209465488687166),(151,14094852773211485650975),(152,115463853326510728799469599),(153,77077581330124838779936937),(154,130869688371029469389119510),(155,12544767872495113642052),(157,119857237680279),(163,7158138430403352158231),(164,9187537021625664159913),(166,1121517817478733993),(167,1585318751988064281),(181,8560118009301235474568),(182,1400997),(183,118210990170265),(184,1153058409308160169),(186,15503515811),(190,71032730672951778725888163),(193,136904903041135),(195,76171108344370895294890181),(197,9372081033455318261973),(200,572023679237087288),(201,1058466322043068575),(202,127242910916704578211946521),(203,138553096568925),(205,111234309981778952153522204),(207,31132533399492327435911186),(210,9372081033455250899113),(212,8523413693780588945577),(213,26039132188),(215,1148547113166889135),(216,136903896236219),(217,846779545894019226),(218,8523364145387386757278),(221,1121515067961434281),(224,9187451444438664511640),(225,1914158499929702600),(226,572013783632502822),(227,75264118741675603815604383),(228,216059135631419),(229,1711436585126035515),(230,12987471681780974321750),(231,9335038908376978899096),(232,136904902926505),(233,1144052859253735478),(234,139103053717676),(235,1720444883825385559),(237,981884782848458815),(238,1121523864859648153),(247,193520355377181),(248,1135017065582338117),(249,8781713157803979694253),(250,8043744286523381202967),(253,111225234170170146155642908),(254,139650460467263),(259,1053911040402358328),(263,990909029164490907),(264,117661972283475),(266,202317522141229),(268,13578244842361549332517),(270,75264266396696286191984825),(271,116561655005265),(272,572004987136688190),(278,69824827285529),(279,15906152610),(283,76170222684452884885250134),(284,1135026967226851414),(285,628949710179653134431974260862),(286,14353224273388907339806),(287,9445872497405590020283),(290,9445872506752915439803),(291,1612345298024710191),(293,128452426897000134244384806),(294,1450155),(295,9372081033454043078840),(296,109961363914785),(297,986407079945773228),(301,812112847091835652280317968417),(304,9372081033454244405417),(305,128651383783465),(306,115466435870718983905443873),(307,1544785255562125380),(308,10403119253),(310,8781690634858913095846),(311,9372067502312450408538),(314,495455339551318057),(317,121510263193749),(326,1135028616763637933),(328,463921344053321753),(329,77380439969831100628926632),(331,572008835897229371),(332,1022646675111050293410137563159),(338,9298014799895098228885),(339,1441182670305599515),(340,117659958763574),(344,8781690619464139595955),(345,13355929156956256428111),(353,70126220951332925597876386),(357,69822882502625414641688712),(358,115457101588505516224806940),(360,572003886819516441),(362,202317522362409),(368,8458710629299623772347559611744277),(369,202317522362413),(373,856682920336854876228518633523),(374,9372067513309446447273),(376,77380587575319333393039546),(380,9372067514408957845615),(398,9187451444438664585364),(399,572007186159927351),(401,8781690634857772146863),(402,1144052859253489688),(404,68727597367325),(408,16644489273),(409,572007186294038550),(410,414381199336071193),(418,9187500984034565619860),(422,193520355352608),(423,3800439153484401811481),(424,210015244214303),(426,5050909321196418182810300444950690),(434,572017631923200022),(435,126456052383871),(436,1121514519010992287),(437,1139539913106489500),(439,15906250926),(440,423388948615307337),(441,4685896383670841171993),(442,7464798276575937133061916492095516),(444,1657384041399656481),(447,3925075450285259298399631540656125106509275154),(454,8744747601617900372123),(455,12027736557651680100423),(456,263429277475473543756511254859675344831881180965208082),(463,579421831558026414196873986135),(466,194072325898302),(468,139651869827254),(475,1067474072463122637),(477,563010433809342537),(478,495455339819860009),(479,96721445104569415321059388),(481,1540282755446284355),(482,210015244501039),(488,1135028616763580605),(491,96717054220964241368006700),(501,41376907165037835015958206011352211506),(502,572007186294161470),(505,3800452668132782956617),(507,1459212463790161989),(508,193527469506652),(511,572007186294095894),(512,8597223194671640666265),(513,954863186761908281),(514,9150625510285588496534),(515,69825901289545),(516,1148557009912398040),(517,76774833289798980481515542),(518,351322555665358876),(519,8560244124936155218056),(521,27985420379),(523,1878057675569782834),(526,9335174018015067340953),(527,1058448729051619482),(528,4612172458870298001482),(531,1058449279075770522),(532,32342123319908009335046172),(534,12618536826695666352213),(536,215511728971806),(537,9187433414644038885468),(539,1121512867998195807),(542,108207494967681382668419178),(547,209470388109404),(551,210569899737180),(553,15532653962653610991689),(555,193520355352645),(556,202317522116677),(557,195719647174733),(558,129661279064764051601571908),(559,23690453083),(562,71939757254718455763452074),(570,210562785706057),(571,76773726363573865208463530),(572,93695551495308344738373654),(573,210015244394575),(576,8523238036351483191359),(577,7748727318113949533057877208006722),(579,572013783632502869),(580,69520613784889506579308629),(582,120960977592519),(587,12765570287405265018909),(589,1585318751585804361),(590,180325074935878),(594,70126220825224439517225110),(598,108310284746844),(601,1540278906819895327),(602,59485042142223985992118412634090602514),(603,995414279200546964),(606,127008090284227),(607,8781708649256885739690),(608,15906611389),(611,954863182198333499),(623,31133455786242757116747817),(625,12617996332616766767126),(628,76774833289831970663014508),(630,1324112719359836199),(647,1657521482702315599),(649,7969961824276417274009),(658,1715922041670656073),(669,8560329699376321839267),(675,8080547705979137286298),(676,309518561497818031448925069362),(679,1121523315238051993),(681,1058466873409495223),(682,9445872506202018709708),(683,16913113277),(686,14130629349410131820618),(688,139654017663206),(690,1794174),(695,1753183),(697,4058698077415437574185),(700,1540287703517159503),(702,8523418197379008184471),(703,1139547610627629167),(704,210015244476447),(705,69792847325104650539365785196781183004),(706,1400689308939542583),(709,195727298461803),(719,1144051209248342184),(722,846820507485345317393741307986),(723,14630494293),(724,1720494918785294398),(725,12483625087),(726,14631469139),(737,1153060608600088763),(739,463920795237392457),(745,14630445139),(747,70126220762173494374244488),(748,1148546563276267675),(749,140754603008187),(750,981902378725433398),(752,14631485523),(755,1121523864859771033),(762,9445872506202018709690),(763,1148557009912389819),(767,129208119943351),(770,9335174015815238623358),(772,4058770141607283581001),(776,414381199202000921),(779,9445872505102507081914),(793,140203773485214),(794,9298140914430036623512),(795,12215058489),(799,11275534393),(800,202318529019949),(801,69293758047160790948467864244087668764),(805,1148557009912422631),(806,71637525696214962529476771),(807,130307833028780),(819,108210667235641126965149743),(820,3468379744109853073433),(822,14094924830806597451855),(823,1585318751988523039),(824,38085258972482823352860702),(831,1153058409308037273),(832,65893172468435096575606834),(833,38387453520383136903069769),(834,1121523315103834265),(835,1121523315305275561),(839,9187518980837935956104),(843,9187518998431061581976),(849,3615976216347537866802),(852,1612349146651091011),(856,572008835897172027),(857,8634040106776013750357),(865,4612172466017190617136),(867,77078356174456672470237352),(874,193527469031516),(898,213859441066002),(899,846779546229620799),(900,216058464321554),(901,1720568580225597519),(902,218257487577106),(903,229263878537266),(904,224855362748446),(905,117657945759799),(906,572015983461122086),(907,202866204311632),(908,139652339515544),(909,3547457),(910,233657496092780),(912,210015244607550),(913,3252489),(914,213310356422684),(915,216059135492124),(916,17046167607),(917,6789090952340601839637),(918,222656205258780),(919,932356736383549611),(920,213860246470686),(921,2878034374362090684444),(922,217708537167902),(923,8486524692189158899862),(924,14352026299393808851010),(925,15772115107),(926,233103042428978),(927,231453774987314),(929,15772082339),(930,9372081033455251038361),(931,129208120000695),(932,23576045938027306682605586),(933,7896026188505233973311),(934,623987674079257896191242256440),(935,871548175663866446574680449049),(936,529898789820422930772418773064),(937,3514649),(938,76170813101868131454091350),(939,3186971),(940,4612095878432830185497),(941,1711496515489841277),(942,1486237360290619461),(943,17114710079),(944,3514715),(945,12987642818566613033033),(946,3383643),(948,3219749),(949,3252517),(951,17047142463),(952,3186983),(953,1720501513976012894),(954,3252519),(956,1135026967227105375),(957,210563859578953),(958,3449129),(959,3481897),(960,8633950029289935356063),(961,3186987),(962,3219755),(963,7932928714643200041113),(964,2089050),(965,1148557009912447166),(966,25636626479),(967,3416379),(968,3416411),(971,3449143),(973,9187446939738250338466),(974,111225861228863163575025692),(975,3383611),(976,229254751731762),(977,3219787),(978,4575134837390646280220),(980,1891581669866717264),(981,572013783364026447),(982,193522569969695),(986,1053968769662468258),(987,9187455946937571967125),(988,963875334557728919),(990,3252549),(992,1121523314298642585),(994,3252551),(995,463903750927867945),(997,1315079131691810853),(999,3449161),(1000,3481929),(1001,3514697),(1003,3187019),(1004,1441184869328953369),(1005,9187550532427431993513),(1006,1053934679164248119),(1008,7010605014608973611157),(1009,7969961822624532332693),(1010,108504892618946119511457833),(1011,3449173),(1014,117658147291287),(1015,28412966863741869399400473),(1017,3449175),(1019,13020618931),(1020,1071985917353828522),(1021,1441184870067265577),(1024,1121523314298650777),(1025,1121523315104096440),(1031,3514721),(1032,136901614051382),(1035,544994935116857380),(1036,3449189),(1037,8486466160788306231388),(1038,11806344093673095364656),(1039,855785096552456355),(1040,108205871442513919176663110),(1043,111225234039564657450270748),(1044,819753550150434983),(1045,15503646883),(1046,3416427),(1047,3481963),(1049,195720317820963),(1053,3023201),(1058,9298230999067840258243),(1059,14630756445),(1060,118761551593629),(1061,9298140916629932441796),(1062,1058450378587398298),(1065,544987238132949048),(1071,100066833662009),(1079,3137905),(1080,65289853509026811628535944),(1108,64684541936387269961408664),(1135,9150639005131887558712),(1172,70729171052474814881349786),(1178,1071986469458452675),(1181,1630362445917511754),(1182,215509513912350),(1183,2877989338365145890834),(1184,31132717844420014532444178),(1185,8560329705973794463902),(1186,136904701567177),(1187,1121514518205505689),(1189,139104127639708),(1190,1441182670104338464),(1191,3375225),(1192,3137657),(1193,3383607),(1195,2804202360970796040210),(1196,1062978719374139562),(1198,1058466323251028140),(1199,140204713124030),(1200,69520023853916902279889046),(1201,3121521),(1202,1139541013624758459),(1205,1884259),(1206,15772475570),(1207,93695551328666912121307177),(1209,3481957),(1211,1603340847549161539),(1213,8154316667325106069658),(1214,140203705983135),(1215,3481959),(1217,31133049939862585220587543),(1218,8707921672961711890605),(1219,140201558532283),(1222,140754468577483),(1226,199018987479082),(1227,7220847336251717979489314869051410),(1228,131404995608734),(1231,136903627808918),(1232,26374594578),(1233,76170997623371307947630762),(1234,195720318345252),(1236,3383655),(1237,1040449725718405270),(1239,11437553315291949621270),(1242,544996034964029478),(1243,1148521271623344298),(1244,208915598630972),(1245,3088753),(1247,3383679),(1248,136903627808791),(1249,69827109437495),(1250,3416405),(1252,25703686200),(1254,227057674862654),(1255,210015244476478),(1256,1153058408234655928),(1257,1121523864994226360),(1259,3416445),(1260,1121525515335098537),(1262,227057674862686),(1264,208915598639163),(1266,572016533485371440),(1268,409875400551432265),(1269,1860056470931521615),(1271,1153060608533037242),(1276,3449209),(1279,990910679573176521),(1282,3416421),(1283,572023680512278584),(1284,1585335794620129312),(1285,208924121595996),(1286,3394583759515912765460),(1287,113262516822174),(1290,572017632124567584),(1292,140754603008207),(1293,210015244443710),(1294,1148521271623344282),(1297,196819494158374),(1298,196819964190790),(1299,196821105041478),(1300,69826169782340),(1303,25502392412),(1306,193520355319837),(1308,71939794188723605458084010),(1310,193520355319840),(1313,495455339551440964),(1314,3383639),(1316,210015244501047),(1317,210015244443703),(1320,4827755765672994872631162500858019),(1321,1720477324451766382),(1324,1585317652476911648),(1325,1071983720075411495),(1326,69827109306430),(1327,3407993),(1330,1139531116745236676),(1331,71939646596776409353797790),(1333,121510263562434),(1334,70126220762173494508462216),(1335,819753549076562071),(1336,32342123319906909152313362),(1339,68727597785180),(1340,563010433473806406),(1341,1121514518205620386),(1343,208915598762076),(1344,12618036868861838114889),(1345,1062978719843958959),(1347,15238064573655093862462),(1348,8781690634857973596329),(1349,1441182670775517215),(1351,8539483772722273414750446920589334),(1352,1441185969377484837),(1353,351322555464122401),(1355,11274756151),(1356,38387453335714659312222246),(1360,117107921231941),(1362,208915598762069),(1367,202317387866160),(1368,202317522370633),(1370,6653437517734143567478510691303432),(1371,4686036005155095937084),(1373,210015244607575),(1374,572015983460925502),(1375,1540292101295194191),(1377,1148549312391143611),(1378,11806488197316097802265),(1382,193520355319833),(1383,1044962120432017571),(1385,66527702040612),(1386,1531274456680013844),(1388,9187302805307043135638),(1389,17181958255),(1391,8560226109437798056007),(1392,210015244607582),(1395,1585317652476911689),(1396,1531274456680013892),(1397,186923084324937),(1398,202317522370601),(1401,193520355475481),(1402,3468402264857372975129),(1405,227055728476210),(1407,1612349146650828835),(1408,4686036004055584309303),(1411,3449191),(1414,4685896363877215911974),(1415,193520355475529),(1417,1121523864994128056),(1420,210015244574814),(1421,1058470720022175893),(1422,72241988714110318246510746),(1424,140754602672239),(1425,136903627563161),(1428,563001636642324512),(1429,69827109380190),(1430,209465488818270),(1431,4686036005156035477596),(1434,120410818838682),(1436,1720501513707577438),(1437,68727597662264),(1438,25503178877),(1442,140203236221103),(1444,235851418828832),(1445,155585995964444),(1449,193520221102105),(1451,193524247806044),(1452,1612349146651091017),(1453,210015244632123),(1454,1477237308465422404),(1455,3481969),(1457,85772108750997),(1458,69826169782345),(1459,12765570287955625025562),(1460,3023169),(1464,140754603040999),(1468,202318529019984),(1471,127008023158985),(1474,15168135351),(1475,563000536661114953),(1476,202317387923497),(1477,140204713124078),(1479,195719646781476),(1481,1917037),(1485,15705358435),(1487,118210789105823),(1488,1121517267924459668),(1489,1531274456948449353),(1490,1396172513293557801),(1492,1657393389530570825),(1493,118761685704857),(1494,13758865594),(1496,1076488965346123938),(1497,1076469725167837367),(1498,4464575988282216226838),(1499,9445872488058130366619),(1500,14094366441082954178654),(1501,1153060608599883932),(1502,15906717853),(1503,1040435979809480854),(1504,1441211808303480877),(1505,8523251547150365376681),(1506,1121526613773295805),(1509,8670987641972017627331),(1510,1121523864993865881),(1511,8560262138234816569415),(1512,1058450378654703779),(1514,8670825501939333439642),(1515,1720444883825385566),(1516,1720444883825385563),(1518,17114316911),(1519,140203505017022),(1520,208915598770267),(1522,1540282755445907475),(1523,855787295844130979),(1525,128657088421972),(1528,119860995530845),(1529,1878060424416108612),(1530,1540300897656692806),(1531,1071985919434211494),(1534,1067481769782395051),(1535,9335110951675620638893),(1538,2804103279580172009500),(1540,140203236450487),(1541,10201538617),(1545,15772180658),(1546,107605171330660042675683368),(1547,193520355475533),(1552,131407344877727),(1553,1144042956669296749),(1554,210015244501051),(1555,71939757146614470708412578),(1560,1071985916682657955),(1562,139652608213087),(1565,11275280441),(1566,32039412254177979615526942),(1567,155586130198558),(1569,229263610101810),(1571,24696963149),(1572,1531274456545771597),(1575,3763473600595984924690),(1576,1917027),(1577,1153058407294886041),(1578,1153058409375260825),(1579,1270046982970499095),(1580,1121517267924459716),(1581,68623626614880074489707731788935872571),(1582,1153058409308397769),(1584,104575551794423932041486355),(1586,1153058408100192409),(1587,572013783833870409),(1589,235855445475420),(1591,202317522141225),(1592,175925887311897),(1593,2679109),(1594,7932955736791659724953),(1596,1585318751988457545),(1597,31132717844412317951049746),(1598,1878059874593038386),(1599,118211795673241),(1600,1153058409375523029),(1609,216060276678700),(1610,12101424440460393652249),(1611,193520355418141),(1613,855786745887121574),(1616,15704514671),(1618,1153058409308299417),(1619,15168192699),(1620,1153058409308414153),(1621,1153058408100200601),(1622,1245217),(1623,120960977141909),(1624,1040449724778659998),(1627,125736255201669285199405106),(1630,1035931830627778728),(1631,1540300897388240918),(1633,15436079215),(1635,128106796474565),(1636,990910129817362633),(1637,111225234039564655638331420),(1638,8560262139884420497544),(1639,231454110531634),(1640,2892123),(1642,9187518980837935972488),(1644,14462634706242028232770),(1645,1657434625310310508),(1646,9187550532427432255689),(1647,1540282755446382662),(1648,7969822189045649948808),(1649,7969952814328316182681),(1653,990910129816936596),(1654,990910129817329860),(1657,342297763620593673),(1661,13624737989),(1662,990910679573160136),(1664,118210990366873),(1665,1441185968840581145),(1666,1765463286167887918),(1670,100065961246871),(1672,11806479187917081387033),(1676,544994933439135792),(1679,855786745484386458),(1680,8154307660125851435165),(1684,990912328102273181),(1689,4612172461069388365874),(1690,1121514518205628585),(1691,209463274078233),(1694,1333096278779019300),(1695,1153058408301404313),(1696,1153058408234295449),(1697,1747420847360221218),(1700,11437553313642615029798),(1701,1062978720179380399),(1702,193520221102112),(1705,103915862737067),(1706,25636626511),(1709,1441185969377509405),(1711,139654017630367),(1713,70126220825230486764150952),(1717,1441182670775509024),(1720,127254089670637592743919671),(1722,579413671530262612657850040474),(1724,1144045709810909342),(1730,202317522083881),(1731,1711436583985127484),(1735,1715904446598553625),(1736,4612172441276031369264),(1737,1076486766054400162),(1738,199018987479114),(1739,140203705983159),(1740,12819243180),(1743,188022595969046),(1744,1720444882751512638),(1745,233653469503535),(1747,1540300897656692758),(1749,1333096279047479334),(1750,188022595969094),(1752,1720444883825287255),(1753,60453006158574825673211958),(1754,25502392365),(1755,1333157302681051177),(1756,77380439969829999036661912),(1757,2804202359321729925138),(1761,1148547113099509926),(1763,12685025454),(1764,66527634800690),(1766,1720444884026613847),(1767,130305551278274),(1769,995399983804268701),(1770,96723400684572274118230048),(1771,351322555665334300),(1772,9187537012830779170999),(1773,1035930181091786812),(1774,15705358447),(1776,66527634686008),(1779,3137883),(1782,13020651699),(1783,1153058407294886057),(1784,23576045938032805247467550),(1785,534854781291855223646099546248),(1787,1153058408100339881),(1788,130307363242181),(1789,124808261599429),(1792,846779546229661850),(1794,873798943896707223),(1795,227055258755142),(1797,68726054158404),(1798,1153058408100077721),(1799,195721459228708),(1800,255041944849009797557095964695),(1802,96723400612524579241836600),(1803,25502392411),(1807,129207382008003),(1809,210015244607547),(1810,1049463522445557957),(1811,210015244181551),(1814,1121523865061089433),(1815,231462633357362),(1816,210015244476471),(1821,210015244632155),(1824,25636626463),(1825,193521361985568),(1827,51681945788441),(1828,572013783833624614),(1829,107212853936277),(1835,8781713157805590405283),(1836,130857387475107),(1837,233653469315113),(1840,89620667891861),(1841,1148520721666203814),(1844,8560262141533687939208),(1845,126457461932231),(1846,1076488969238724799),(1847,17047716070),(1848,140754603040951),(1849,14351972229807048187922),(1850,616563659809352239834249511062),(1853,1121499123834806441),(1856,126452226555972),(1858,195720318345284),(1859,8781708649256550129839),(1865,1441254147555000445),(1869,210019204194414),(1872,1035930181091786877),(1873,4612172461069052846130),(1874,563006584109310002),(1876,12483739699),(1877,13577857590521580322922),(1879,210019204194398),(1881,38387453497865138430525490),(1883,60152780015004877472015828802689917026),(1886,17047535741),(1887,17047175336),(1889,68725651447881),(1892,10773362440047520178213),(1894,140201558532279),(1897,128658296529007),(1899,12483272765),(1900,1058470717337813140),(1902,963877533245440151),(1903,9335110958272690364570),(1904,119860459299015),(1908,9187518984687434784937),(1910,13355938164705535516714),(1911,819742003801809045),(1914,188572553052192),(1917,9335124487216131555484),(1918,75264155603631956639121576),(1919,130306423758996),(1920,12684927138),(1921,121510733455532),(1922,9408884439712907468966),(1925,209463274078281),(1926,1139532216055341243),(1929,626468994619286449688080244892),(1930,139101912670395),(1932,175926021529625),(1933,140203236188335),(1934,9187406393047214530718),(1936,1121513418693992617),(1937,136903627808966),(1938,136901614297225),(1939,8523224525002509721750),(1942,229256563884123),(1944,8560118008201522495624),(1946,8523364136590219919510),(1949,113262516986039),(1950,8523364145387923792055),(1953,1878051627853299780),(1959,118211795869897),(1960,1022438076189417667),(1968,860287595661549730),(1969,1040450275608215705),(1970,66527701835817),(1971,9408897951063156121801),(1972,3023211),(1973,12544767872495180750916),(1974,129205704016054),(1977,118211795820742),(1978,11946746019),(1979,968380583385440407),(1981,15503605923),(1982,1144050659156230239),(1983,208922913775708),(1984,1022646675111032281760608600102),(1987,1144052858179518559),(1991,574473698252265855907775398024),(1999,102265185853589),(2000,1144040761672925309),(2002,77682892871240279882383528),(2004,1062978719843868847),(2005,1720501515855061054),(2006,16913375389),(2008,16913350765),(2010,1044962122311262411),(2011,1139539363350675613),(2015,15503679651),(2016,1053944575909773375),(2017,10201014327),(2020,118761551306910),(2021,1612347497383387177),(2023,986394983572717723),(2029,968380584794800279),(2030,231455587098660),(2033,17047568495),(2034,1121514518004285595),(2035,990912327766728866),(2040,1058466873409495202),(2041,990912327565402274),(2045,77078356174458872432902326),(2048,8707723493685574607012),(2050,15168192695),(2056,7158138430403755819156),(2057,8080633275471568978074),(2064,106664641708181),(2065,139653682085999),(2071,106663500767381),(2077,846820508001989285834708910162),(2080,11806871062664293548092),(2081,846820508001719015980996902967),(2082,990910679572783257),(2087,106663500800151),(2088,927842140230459543),(2095,13208688504274579939426),(2096,8523251547150365376687),(2103,1720503715952058462),(2104,71335294344902343807885467),(2105,11946778787),(2106,1720503712730832990),(2112,210573390069828),(2115,1071985918628880557),(2117,99141657449598617896943640),(2120,9187528014428355788997),(2121,14094370921041806483550),(2122,990909029634605204),(2127,616563659809334222686961025174),(2128,7010609527555859275949),(2135,66527702081572),(2136,8781708649257691013290),(2137,1531274456545517588),(2139,126456052408487),(2145,15704498285),(2147,136902687924377),(2161,7969853728537095381128),(2162,202317522370607),(2163,14094366441079262920766),(2167,138554371711148),(2169,9408681751889541669027),(2173,130306356609221),(2174,138554371448988),(2178,12684951717),(2183,8633977038790722404446),(2185,76473265944734366996922555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2264998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c4b988691415 0x4944a2858a824b 0x3b445c8ddd1f62 0x3b617c857f0002) (w 0x13c437d813f1285 0x22e20dfc5e307d2 0x1bf47d881250b16 0x1b1427f8fe30002)) (q (w 0x60c07689d30d82 0xadc1138d9881db 0x6b416c8a6d0d4a 0x179a092ccd50fb6) (w 0x154550429d85b6 0x203c0568c9516a6 0x54c25087530fa6 0x1e2a008c2cf0022))) (q (q (w 0x2e246818fb10672 0x9cc008883f0f66 0x49444a84a10ca6 0x60c6ee829d0036) (w 0x396c40640ad8ca6 0x222c44887630c5a 0x2b4447887d1112 0x49400080ed0942)) (q (w 0x3f8c5c5829d0036 0x2b632981831bba 0x3444193812d0851 0x1b4c28e851b1a06) (w 0x204c4eb87910e36 0x18b429b85931012 0x9cc16785670962 0x23a4478865b02a6)))) (q (q (q (w 0x23b444288e71136 0x6c0928b8b015a 0x37740c18653053a 0x2b67f1800101da) (w 0x147464b803d008d 0x1f9c3b2880f15aa 0x219c430886b1032 0x23a44788567154a)) (q (w 0x23b447288e71136 0xbe631686c2808f 0x2d7c28d85fd1711 0x2b9c404880d0f22) (w 0xbe448589150ef2 0x2a9217cc4a104e6 0x227c45088a70a4a 0xbe60cb82f9113a))) (q (q (w 0xbe447d8b871245 0x2b62023c197008e 0x49428686a5016a 0x49634387db035a) (w 0x8447f18001008d 0x3b405681251942 0x2e2c32981831bba 0x2222023cfe30ca6)) (q (w 0x2222056c8e7159a 0x2e245a9889f0d0a 0x21a44358b5f101e 0x8e4250862d14fe) (w 0xbe648388e71216 0x465082110ba6 0x37740768fe31716 0x117c57343e98ca6))))) (q (q (q (q (w 0x445a853708bf 0x313c27045259fc6 0x219c14182810fe6 0x159c5f085490842) (w 0x230c474862d0a93 0x42e2852511da 0xfa46ee8fe3008e 0x194c7f18b8b117a)) (q (w 0x14965c388f4808f 0x239c11c890b05f2 0x2e2c00083e9008e 0x194c6ee80ed1fc6) (w 0x239c292890a808f 0x99e1338cde8473 0x194c45e8b8b1fc5 0x21a4020849285f3))) (q (q (w 0xaac401875b081e 0xdc1ef8f051f62 0x2f741ad836106c6 0x60c32987c10032) (w 0xbe436480471bba 0x8ea020cca1117e 0x844285854904de 0x308c37f8c5d0d7e)) (q (w 0x32840c1892511a2 0xfd40768ddd0b8a 0x8ee17c86c9008e 0xaa44408d3714fd) (w 0x1524445426f919a 0xaae1cf8af50c5a 0xce432d8a8f001d 0x244444581f511ee)))) (q (q (q (w 0xaac24285670df6 0x8442e2865304de 0x32840c1800117e2 0x11c1fa80ed1bba) (w 0x10442f823b05f2 0x219c3af8a8e801f 0x1e419a891114fe 0xb7c40141f58002)) (q (w 0x1040238ddd001e 0x10c1538dba801f 0x1474707849f0e7e 0x2d7c3b2871b1712) (w 0x21a4430886d1032 0x10ac13986cd10ce 0x314425885370842 0x3ec445a856f1172))) (q (q (w 0x3b46ee88030582 0xa9e17c86c9008e 0x204445a85491171 0xbe41fa85c51002) (w 0xa9c1088ddd008e 0x10411d8001001e 0x1b247d880ed1942 0x2f0a007c89505f2)) (q (w 0x10609982d901c2 0x222c0fac2c503e9 0x431c13782ab0ace 0x194c401821117e2) (w 0xfd407685c51942 0x3c020800105f2 0x8ee0c18ddd008e 0x194c43f884703e9)))))) (q (q (q (q (q (w 0x3c11d82dd0002 0x7d60c18ddd05f2 0x7d4464853704dd 0x4020823b05ba) (w 0x11c0768ddd0306 0x328445f800f05f2 0x20fa007c0ed1166 0x3cec18840118022)) (q (w 0x3b61318894808f 0x1884312848f0889 0x7d609e80068307 0x267a11dc06109a9) (w 0x252c78940af815e 0x9be26a84d300ca 0x3842153cfdd10cd 0x36b403b8d9f016e))) (q (q (w 0x202c40987f30e36 0xa9e1538e16816f 0xc5c2db804909ad 0xa240fc8c13170a) (w 0x337a155c1d5065a 0x2ba41d08591179e 0x1bac3a581da85f3 0x16dc0c141db8dd2)) (q (w 0x414415c41838016 0x91436e4361a0c2 0x168c1428afa848b 0xfa62b6866e850b) (w 0x103e1e98c73075d 0x121635589bb0d35 0x1642247c389085d 0xc5a292c4990ad2)))) (q (q (q (w 0x392c26b45499bda 0x16843d0454d8762 0x161e1d084da8aff 0x73e5328cfb039d) (w 0xaa2c5c3b109a5 0x152c62445d3801a 0x52614481488a97 0x25f41b485030c69)) (q (w 0x33746588bdf037e 0x19cc2f180011716 0xcd445941bf8b5e 0x17bc4ec81bf0a6e) (w 0x18a4073433590fe 0x1e4428d842317c2 0x54c2c9880913ae 0xcd42ee82a90a6e))) (q (q (w 0x1f6c4ec81bf0002 0x21fc2f786730b5e 0x2e2c45e8001116a 0x7c413343358ce6) (w 0x65c485877911fe 0x2c3c70b88e883e3 0x1fc43f989d71016 0x159c474426789c2)) (q (w 0x3fc3f445dd8756 0x413385dd15d2 0x16bc33985e30782 0x239207fc6e50422) (w 0x407f88f708be 0x178c1e081f10472 0x40cb85af0ce6 0x2e2c40086e50422))))) (q (q (q (q (w 0xb744ec81bf0d0a 0x3fe19a85ef0ce6 0x65e0b6822f0c41 0x6fe0ed81b114a5) (w 0x8e20f8cdb3119d 0x11c23b421184ce 0xaa023c0310066 0x7e403480dd0872)) (q (w 0x14cc47a43358402 0x11de16b878688bf 0x17761f0850109dd 0xada279c13b09e5) (w 0x2d6215bc2bb0f72 0x8b444245df960e 0x177e2ef88748bcf 0xc9605f822d0649))) (q (q (w 0x11e41a98071033d 0x22241648a9900ea 0x1a7434f85a511ce 0x2c1c2e68aff0ba2) (w 0x1ba443a87970fe6 0x1e41b240718332 0x1e6482890f111a 0x1c20cccec90b81)) (q (w 0x179c47340718cba 0xd9c16e806a833f 0x2a04474406b917e 0x2b9c45742c9921e) (w 0x40ec164853305bb 0x1bc43c880f00d6 0x1fcc06788b309ca 0x22fc61a8b3910ea)))) (q (q (q (w 0xb2640782f880d7 0x1c9214cc29909cd 0xbe60a8814b1ce6 0x3df42b380011225) (w 0xcc01643539212 0x11e652588b2805b 0xc940e942a98552 0x133403084f1117e)) (q (w 0x1cec35390110b5e 0x40168359027e 0x15446f68b351a3e 0x13a016c0eb0a52) (w 0x13e45d83311392 0x3e1c2948531040d 0x22ec19880eb009e 0xd64494404f8002))) (q (q (w 0xc4027828903a7 0x13e016800b01d6 0x3020c9c1930059 0xe745c284f7011a) (w 0x14a429780ef0a62 0x64c01680eb009e 0x3060778f22809f 0xaa40009075117d)) (q (w 0x3dfc43089bf117e 0xe745c288bd0002 0xb4294852f0a62 0x3ac0c9804f0182) (w 0xb42a88528805b 0x74c01b402d81d6 0x19408f404f8512 0x64e75788be81df))))))) (q (q (q (q (q (q (w 0x202c51e840d155d 0x9cc44a41d39072 0x1fdc1579010840f 0x69e0d3853a8553) (w 0x2bd445f85370f11 0x72449e422d845a 0xabe38988aa8393 0x3d8a192d0012141)) (q (w 0x3c8400d44cd89fa 0x15ac72344e78d1e 0x21fc44a88af116a 0x128438b8ab08a5f) (w 0x1b5c822894a8a77 0xd6c4548a1c8b4b 0x17463398c268b9b 0x2f62146c0290519))) (q (q (w 0x1fdc15f45e78ef6 0x5440a581fa8bfb 0x10f6315843c83f7 0x2ac231acc5b1069) (w 0x1f947e5466f9076 0x19743c588be8d1f 0x331c79146c38ca6 0x3f6c4b046c588d6)) (q (w 0xa2c15b46cb8fee 0xade4e089ae8517 0x267a366c7c50e69 0x14ac61a40998132) (w 0x7a40f384288a57 0x34606880d503cf 0x53e24b8cd1029d 0x1a844d48a450531)))) (q (q (q (w 0x59c0b4824a83d3 0x92e0818dec82d3 0xb3214ccef51501 0x16c5f989bf0c76) (w 0x2d4c5068809100e 0xb360a983ab0942 0x13ec62c88490ac5 0x139e41584e68853)) (q (w 0x26662c80991741 0x267c0c388451635 0xb22369cc591742 0x219c43587e70fe6) (w 0x1c4e331893c8593 0x1c5e31c82731b21 0x34123a5cd8f0d9d 0x340c19387270492))) (q (q (w 0xb3c579874b1a22 0x1b7c5de80e2859f 0x314c2fc8c54864f 0x77c11381e08e97) (w 0x1a5401183f683bf 0x195449d8eed188e 0x78607880488047 0x7542a881f70305)) (q (w 0x3cc0d941f78ab2 0x15640ea85511e2a 0x6ce1f18bca81e7 0x299a113c4a111d5) (w 0x176c61a475b8bda 0x1d8e3c488be8ebf 0xaf22b8c5710ace 0x142405a81250de6))))) (q (q (q (q (w 0x1a1c02085d70036 0x17bc16c8f1b035a 0x175e088813a824b 0x267a343c7851279) (w 0x19e43b6c037011a 0x118c877861f1506 0x42148c590052 0x61c0e386328ef3)) (q (w 0x16dc03047798ef2 0x1de63bc83450b6a 0x61e2148dfb030d 0x10a600786530002) (w 0x10a43bdc46b0381 0x3c32984fb0da6 0x61c27d877a8853 0x61e7d880010da6))) (q (q (w 0x19ec01b81c70381 0x13ec7d881870cf2 0x201c14280b6830f 0x71e1f08f22816f) (w 0x119402cc25500b1 0x17942f183df07b6 0xa1600085af0ce6 0x143c1efc70919b1)) (q (w 0x208c41b8a2515fe 0x19ee2858e2c8cf3 0x26ba369c4450c45 0xb640d245858b0a) (w 0x14723bdc0c9034b 0x1f9c29e84c501f2 0x14f6439879110ea 0x2ba426283a705c1)))) (q (q (q (w 0x1fc43f989c510ea 0x6c43bd85aa85c3 0x1e1e37f8ca88ef7 0x373a3c9c11502b5) (w 0x14cc05347999c96 0x3aa445788b10b5a 0x14cc30840a785ca 0x184643f88af1162)) (q (w 0x22aa142c0ff0509 0xdce2b5887f06e6 0x2240d8863909d1 0x22fc25d85430ade) (w 0x22ba044cebd128a 0x21d43f384e99746 0x6c476b47b98a86 0x22d23e6c4bb0da2))) (q (q (w 0x21cc4eb87cd0f72 0x38c446147b98a86 0x219c13285928fa7 0x2e8c4e287e71012) (w 0x22fc2a1856b0fa6 0x30fc06d42658f72 0xbd417980f90486 0x132435084af0642)) (q (w 0x1c2c52983510986 0x7f445687b90756 0x219c3f384bb0362 0x21ac40788610f3e) (w 0x22413288b50f9a 0x2244578543117e 0x3c5968f7e8113 0x90e209887281b7)))))) (q (q (q (q (q (w 0x36601e80f901b1 0x99645a856b0da9 0x22da179cb230111 0x22d42b5854318ce) (w 0x22bc45f84bb0192 0xb6469a82f30d2e 0x150c51742f38112 0x15ac58c88b686a3)) (q (w 0x22fc25d80c9116a 0x104e1a88861137e 0x167c132c265117d 0x21ac40784130f0e) (w 0x12ec36482f306a2 0xb8465f42f38a86 0x69636481a485c3 0x3e401e8abb06fd))) (q (q (w 0x14740e684570712 0x203c0618f6b0a36 0x21ac3f389bf0eca 0xb94517886710c2) (w 0x1dec2d588b5019e 0x69436486ff18aa 0x22fc04482f30ade 0x482061c4bb0a86)) (q (w 0x203c0978b0f0e9e 0x218443589eb0fe6 0x8e437483c510ce 0x33c2e28295145e) (w 0x16ac0d888b50486 0x2243648543034a 0x17b4179856f0976 0x22675e80c3117e)))) (q (q (q (w 0x2bcc64b803d00b9 0x1d9440784c50a3a 0x219c430886b0fce 0x2c8c34b405d8956) (w 0x150c2238a2e8187 0x184207ccb2309fe 0x2c8c00088b50976 0xb3c34a41218112)) (q (w 0x9cc31c854b0b32 0x150c43f889502a6 0x1f9c5af880f0e36 0x219c434886b10da) (w 0x445a84ab1c2e 0x2c8c09081bb0112 0xcf40b440f981f2 0x1c1406c842f0cb6))) (q (q (w 0x1d043ab87d70e62 0x48c1c4805d1bae 0x130c292845701ee 0x1f9c4348b29098a) (w 0x146c435880f10ce 0x21843b2851d0086 0x2bec25585431b0e 0x15bc2558d8710c2)) (q (w 0x22400088b501f2 0x218470b405d92d6 0x28740658b670eca 0x22d42a1831b1dae) (w 0x22407c856f0002 0x3c2c6c3405d80ba 0x22400088b50a86 0x17b40208efc81b3))))) (q (q (q (q (w 0x65466f88850782 0x1f9c26183a10fe6 0x128400088b50956 0x164c044886700ba) (w 0x15bc0e68591092a 0x1062a1886b101e 0x1040008e171169 0x22402e8c090112)) (q (w 0x3e637d80888083 0x2c3c1b1875b115d 0x174591856f0a86 0x336a090c0410112) (w 0x1f040078169a186 0x2d7c40781210b5e 0x494517886910d6 0x10478d8b230a86))) (q (q (w 0x286404480f900ba 0x17404480f91d9a 0x3b5c06c88ae81f3 0x3b341b082890f82) (w 0xb6c04480f90cfa 0x1740208b230ade 0x2d7c5b881688083 0x2b6c2a18a2f10d2)) (q (w 0x1760448ca50cfe 0x3c7bf896302d1 0x329a07cc5ef01b3 0x4862d780e7087e) (w 0x3eb40ab8f631be5 0x4865a280370242 0x22b41908ba3077d 0x21b43f3871b0242)))) (q (q (q (w 0x438c07c8e1710ce 0x17bc35c86b7003a 0x445a85430d92 0x76044805d0082) (w 0x17947b088291ef5 0x22ba07cc5af035e 0x49686181218776 0x1042a180f901b1)) (q (w 0x74044805d0de6 0xa045878c4e81b3 0x1084751880f04ce 0x430c0f8823910d6) (w 0x166c2d880391efe 0x171425585430d92 0x1b2410840398976 0xe42f183c10976))) (q (q (w 0x2f340d380ff0ade 0x12ac2a1801d01b2 0x1bcc0208001116a 0x3d8200ec08900ba) (w 0x1540a3403982ea 0x1d9426284e30a3a 0x219c43087e70fe6 0xf041ed86a50b66)) (q (w 0x17a42f28f7f1166 0x431c142856f0072 0x1bcc00e85ed128a 0x22d4255854300ba) (w 0x7602080890002 0x22400081251169 0x22400e8bdf001e 0x22cc1648f7e803b)))))))) (q (q (q (q (q (q (q (w 0x142c02082850a86 0x15bc044801d0bda 0x336a00ec01d0bba 0x184445a405d96be) (w 0x12ec04489450002 0x31ac43540d9803a 0x3642b785431efe 0x3e604480ff003a)) (q (w 0x16bc37d80390bc9 0x265c43e40398ce6 0x325c01e8457073e 0x130c28e81cd15e6) (w 0x1f9c3b2880f098a 0x219c430886b1032 0x12ac2a180391efe 0x1040448001116a))) (q (q (w 0x3e400e80d90ade 0x17b476187508073 0x22d425585430072 0x15bc02080890002) (w 0x1cd200ec01d01b2 0x368c0f4847d0966 0x218421087f31ae2 0x18e4752886710d2)) (q (w 0x22ac45b896b1c2e 0x12ac2a1856f1166 0x1040448001116a 0x10bc2104039803a) (w 0x1f7c49e86550ada 0x14384850f0cf2 0x368c14183a7075a 0x382c0b18b0716be)))) (q (q (q (w 0x219c43489d71a66 0x385c7618639054e 0x22dc4b584ab0a86 0x22400088b51156) (w 0xe426e801d0082 0x125456f8cde803b 0xc5a01cc591039a 0xdbc0f1403d83ea)) (q (w 0xa82020c1970c3e 0x3ed407440898076 0x31fc5b1899e81b3 0x155c0c140e99742) (w 0x25ea07cc20117a2 0x49623585630226 0x135426b83d11c01 0xdc2788eef1a1a))) (q (q (w 0x135409284d6828f 0x2a448574125854a 0x49c1c141579782 0x10ac011412786f6) (w 0x387a0b4c93b0566 0x91c6f841758aa2 0x29da0c1c59d1446 0x196c49e41958a6e)) (q (w 0x15440ba8ff2832f 0xed4031802a82eb 0x5f20d2c4d309aa 0x175c15f417d851e) (w 0x96412e841f0622 0xcbc09d41a78512 0xa7a0d7c3110632 0x190a0f4c8330502))))) (q (q (q (q (w 0x174a0f8c59d0cda 0xcd401b84350e5e 0xc62108c1ff03f2 0x162c0d242398bae) (w 0x90e07b8dd6834b 0x29212ccb5f05a9 0x25b472c8179097e 0x3ca052c6730b6e)) (q (w 0xddc5a440f38ab6 0x12843558d1910b2 0x28e40fc81d484bb 0x99a140c6e304cf) (w 0x1c12133c5c30dae 0xbe40d582fb02ca 0x59631d863d02a2 0x6d2044c03f0111))) (q (q (w 0x2efc05e82a900d2 0xf9c79e8c75057e 0x23c1448bab09ee 0x3f6c79a82be817b) (w 0x25b42d985b10f02 0x395a0dac289170a 0x196c87242858b6e 0xa860ea81a4851f)) (q (w 0x17e2154c5331161 0x136c20480b910e2 0x36e437e8cab0a12 0x392c3da40b98dfa) (w 0xb3e26c82c99cc2 0x11b415480b91c1a 0x2ef478a82fd0922 0x176c37c8e6d0916)))) (q (q (q (w 0x91436e80150dc2 0x2e629886fd1716 0xb3a02ec05d10ed 0xb3e007805d09ce) (w 0x141462e82c909b5 0x37ec1d98dce85e7 0x22ca17ccc59170a 0xbee00788bf1b9a)) (q (w 0xc5c26d81f503c1 0x28a40f283590742 0x14245cd86031d6e 0x3c14488bf0d0a) (w 0xbe461a86d9177a 0x28a41d082ce83c3 0x20b45af8eab03c2 0xbec439887700ba))) (q (q (w 0x14545de82f9186a 0x7860078289117e 0xb2435b85871451 0x22fc00d84e702d6) (w 0xe8423841f585b2 0x2e6c3008a290846 0x371c24a81f50d0a 0x39ec7558693186a)) (q (w 0x1744168b5f004e 0xa2445f887310ee 0xcbc78a832d001e 0x3a417d41f58dc6) (w 0x784371832f03ea 0x1cec3cd40e98a2a 0x22ca0f0c2891826 0x22dc374887508a6)))))) (q (q (q (q (q (w 0x78461a8cc3115e 0x2e445f85150bfe 0x78637e80148173 0x18a45de82f3059d) (w 0x319414486dd047e 0x78461a88bf20de 0x11c07841f5809a 0x1b7c2dc8225062e)) (q (w 0x156c079832d0d4e 0x13414481f503aa 0x265448341f583c2 0x147402384b103ca) (w 0x11e45a80cb01e2 0x311c28e81230485 0x1a6445984b10b2a 0x13c2398493092a))) (q (q (w 0xe6c1ce80471c02 0x156c07986a70b72 0x3c14485310db6 0x20b43c88561116a) (w 0x203c43b8b5f10e6 0x22fc0fa906f10f2 0x11e02681e1186a 0x13e26987b709b1)) (q (w 0xc42078c6a7072e 0x3c84452403d807a 0x7943018aed1d56 0xa243718629007a) (w 0x13a201ec00f009a 0x373443a87e70a66 0x48e00788b50d66 0x22d40918b230c21)))) (q (q (q (w 0xe8401c41238976 0x1f9c3f9880f15d2 0x14cc6e6887510f2 0x640f2c8b30073) (w 0xd9445941f5801e 0xb64793806f0487 0x17b44a28c3503ea 0xa2445a81230f82)) (q (w 0x121c0e64123801e 0xb6486385f31626 0x7d645f85330ad6 0x1ba443c880f04ca) (w 0x15ac00788b70a66 0x5a2167c8bf116a 0x1e444168b5f1066 0x21dc6d182711032))) (q (q (w 0x2794514887510e6 0x2fac5eb85e70e2a 0x15ac16788fb11f2 0xb3e00788b5117e) (w 0x22f4179c01d1161 0xffc09188f485f3 0x398c19c806f117e 0x30c0d68ee91e4e)) (q (w 0x6c445a82890292 0x3f6c278414985b2 0xbee5c2873b0b6a 0xce42998e490911) (w 0xb6456c82b9031e 0xd944734335916a 0x12242998c670cba 0xcd403788b50a66))))) (q (q (q (q (w 0xa240dd82fb186a 0x22c40d882cf117e 0xcf617c814903c2 0xad45ff827702d5) (w 0xcd414480b51e62 0x39ec16c82890a1a 0xcf435b88b1117e 0x6c461a82cf048a)) (q (w 0xbe40a6814903c2 0x10d42089112816b 0x3c546e3816b0946 0x47a15ac6e3065a) (w 0x131428e80550196 0xad44a589650b4e 0x21d443987e70f22 0xd647d58f1d02b2))) (q (q (w 0xb6414482b90672 0x22c425588bf1cf6 0x91419e86b7116a 0x7840d88c35059e) (w 0x2d4863814d0292 0x203c0fa405585f2 0x3eac1ff8879120a 0x10e404841f5917e)) (q (w 0x105415a9113006e 0x5ac78a89650822 0x207c5ff831304ee 0x22d414481f50672) (w 0x1adc4588e7b05b2 0x7841678245067a 0x1bc0a681490362 0x2d486380550fda)))) (q (q (q (w 0x371c0b5405585f2 0xdbc0b540b5865a 0x2d41b586e3004a 0x15469a8bcd0036) (w 0xb3c122833d0d6e 0xbe40a6814903c2 0x1560d882d91cf6 0x52639d85b50d95)) (q (w 0x25b40b5c1231161 0x1bf445f81b10512 0xc5c7008bfc83eb 0x1cdc0a48bbd0276) (w 0xa2436086d903ea 0x7d65c280550362 0x22fc2b5805d20dd 0x1540d888b503c2))) (q (q (w 0x5ac45f42b5801e 0x6c415a816b8bee 0x91435d82fa856b 0x184c69042b5856a) (w 0x1b5c260832701c6 0xa2431481f5056a 0x188a071cb850362 0xc0418382bf1b26)) (q (w 0xcbc4c6806d2022 0x1aec7ed86df0aaa 0xbec39d85b50292 0x2c8c0d8828912da) (w 0x5aa036cb8500aa 0xaa413241498362 0x15ac8378879101e 0x22d40a481e1117e))))))) (q (q (q (q (q (q (w 0x17e407141498362 0xa240a4896d00da 0x3418b406d80aa 0x1b2071c5b50c26) (w 0x29ec03641499bb2 0x11f41c583de82d7 0x2d9c28d8043144a 0x21cc583873f0f22)) (q (w 0x22dc25586e910ea 0x5ac0ae88b10a66 0x2e6c0f088bf0ad6 0xfd44a28149001e) (w 0x13740d888b500da 0x15ac63388ae80db 0x326c0ff81b88293 0x1540d88289035e))) (q (q (w 0x188c0d381b882d7 0xc04183898d057e 0x44c4a58bbb0abe 0x7d612282892022) (w 0x2c1c45b86c30b95 0x410417081cc84cb 0xf0413287af1016 0x1bdc20c88bf186a)) (q (w 0x6bc0b586190d7a 0x17e406788b50512 0x14c400c806d0b36 0x9ec0fa806f14d6) (w 0x2e142db85b50e96 0x11a45dd831b00aa 0x99612281b10abe 0x22fc15ac3ff1165)))) (q (q (q (w 0x6c445a833906b6 0x992167c06f00da 0x413c1678313065e 0x1d2c122827b03ea) (w 0x16dc02a81b10512 0xad20facb850b6a 0x1cdc0b5806f0672 0x7d437e86b9117e)) (q (w 0x15445a8b850b6e 0x187a0b5c1b100da 0x7d678a8965131a 0x5ae144896d02d5) (w 0x23d422f837111cd 0x6bc30c86a684cb 0xafc0d88289035f 0x4dc820427b8512))) (q (q (w 0x1f9c38d86e30636 0x21d443d83a114d6 0x30d424586ef0836 0xd6c5d98037117e) (w 0x6e413d833906b2 0x6c43a185ff116a 0x19ec00c806d0ca6 0x182c2da805502d6)) (q (w 0x69e1ab81a6826f 0x69c14481370d4d 0x121c04b41378362 0x21dc3f98b5f2076) (w 0x30d4377826510ea 0x22d419c835b117e 0x25e02a81b1019e 0x4dc04b81af057d))))) (q (q (q (q (w 0xa2432981a70372 0x1b43a185ff00aa 0x71445b41378362 0xd9403782bf031e) (w 0x30d466188b504ca 0x6c4144878b117e 0x25c66188be834f 0x73204bc1a706b6)) (q (w 0x197445880390a66 0x1bb443c880f116e 0xce41ad88bf186a 0x15400c81b1116a) (w 0x22c466181e48073 0x1e2c45f8c350032 0x4dc04b867b0072 0x15445a816b0bfe))) (q (q (w 0x22fa01cc1b100da 0xe40d881e10246 0x22dc24388b28073 0xe40f088bf00ab) (w 0x22c403681b1116a 0x1c7443b403985f2 0x227c72388e680db 0x25e45a840b06ca)) (q (w 0x17fc29b856b01b5 0x732091c8bf116a 0x21ac3f9880f1b4e 0x367c0e6413790ce) (w 0x21e40b5c7f3101e 0x3cb443941a790ea 0x48e0918ebc835f 0xa24609873b1fb5)))) (q (q (q (w 0x7961448f74838b 0x3cc3718bbd0079 0xf65cd80390512 0x98a13dc28920e5) (w 0xa2413d83190672 0x44140be4263917e 0x79413185b7084e 0x9ee849906e84c7)) (q (w 0xcbc180813b057d 0x6340be42b58512 0x1b8c01e86490b6e 0x20b401c828901e6) (w 0xf643b8b5f10e6 0xf415a82631129 0x48c45e88bf04f6 0x22fc45a856b03ca))) (q (q (w 0x3c21e80e8807b 0x2c1c3a188bd0072 0xa2c13d8c6510ea 0x9c79082d9186a) (w 0x3cc45a88bf007a 0xe41448123117a 0x9e201ecfbf03ca 0x19240fc8233064a)) (q (w 0x31402340e9865a 0x3a42dc80f10a9a 0x14140c482a1004a 0xe414486a71e42) (w 0x70402384d2818b 0xa2435385b9072e 0x113c7d5417d8072 0x107c0c6d09f0672)))))) (q (q (q (q (q (w 0x135405c8269205e 0x304c07482fb03aa 0x6242fc829d02fa 0xe445a88bf0512) (w 0x48c45e803d018a 0x1354817818c81d3 0x304c73d8027018a 0xaaa0bec0390512)) (q (w 0x5f20c4c5591bf6 0x2e40c484d500c2 0x1a9c45a88bf1826 0x22f401e80c50512) (w 0x2e601c80e90246 0x2e42dc80471ea1 0xf435380e9004e 0x48c45e80390512))) (q (q (w 0x3c41978fb68173 0xa2435385b9008e 0x39ec05a40478072 0x10d42338492816b) (w 0x107c01b84d90ca6 0x1fb4048902f012e 0x3c5405a896100de 0x142400d8c35117e)) (q (w 0xfbc2e186b70d76 0x31414480471826 0x13ec09188bd007a 0x136204bc0390172) (w 0xdac37180631bf2 0x304c06286a7012e 0xf405c84fb008e 0xe409188bd0512)))) (q (q (q (w 0x147425881cc812f 0x21cc43c8791101e 0xc5c19c80cb1f56 0x1b6c0ea81f917fe) (w 0x11c2e180970a62 0x2e427d8509186a 0x22d445f80390512 0x11e01e8123117a)) (q (w 0x3dc62b844b1695 0x203c1b285930b22 0x21e43b0851b0a3a 0x25e2b584b11b9a) (w 0x1a9c02385b10f35 0x2d601c8289007a 0x22fc45a82e5012d 0x22cc0ea82090a62))) (q (q (w 0x11c2ff800f016a 0x25e09188bd0072 0x8ea05cc68509cd 0xc0415c40c58a12) (w 0x8fc6fc86bb0dc6 0x135426c90110a0a 0x3a601c82890d4e 0x22fc06285050a5d)) (q (w 0x11c2d880b9012e 0xf401c82890d4e 0xcb4150852e81ef 0x1a9c2d888bf018a) (w 0x25c01e80f70512 0x22f401c80470172 0x8946ba40f78246 0x3dc37183170626))))) (q (q (q (q (w 0xd9403780e904d2 0x2d44598097018a 0x11c2ff85b1001e 0x48c45e803d0d4e) (w 0x22d401c8289117e 0x5cc11c8be6807b 0x25e6108d96808f 0xa9404b8ba10135)) (q (w 0xa240238e6305b6 0xf40f0835b0072 0x4442ec8006808f 0xafc0288be71cea) (w 0xd6c1448fbf008e 0x1aec00a4047807a 0xd6c15c82db024a 0xf401c828903c2))) (q (q (w 0x347c5d886fa802b 0xe5c05840518632 0x146028904f0fda 0x1447ed839718b1) (w 0xa2402386a7002a 0x5601e835b0072 0x37ec0dc85570b99 0x2e8426c850500a6)) (q (w 0x3144b682a5024a 0x304c0f0835b0d4e 0xe401e8289002a 0x44487e80f8808f) (w 0x540238bd1109a 0x5601e835b03c2 0x2f442db82011345 0x14608e8336808f)))) (q (q (q (w 0x28742ec8113000d 0xa340238fbf00a2 0xd6c01c828901e6 0x812003c015007a) (w 0xafc12a81b912da 0x26dc50e81130276 0xa34028835b0512 0x7840038015007a)) (q (w 0x78401e4007807a 0x219c0b5886a802b 0xc6c45a85310da2 0x5fc31c80a0808f) (w 0x13541d086b703c6 0xc6c37b804709b2 0x287400d8633049a 0x244817856f0632))) (q (q (w 0x304c0e2904f1c0a 0x1bc01c90f31e42 0xa2400382d90572 0x5445e803d06b6) (w 0x9408880ba802b 0xae400a89290276 0x1c16c8e7b21e6 0x1e144803d06b6)) (q (w 0x2c4657401583a2 0x3dfc1d0853109b2 0x2a1c40a88610b7a 0xe4353859b117e) (w 0x22f400090c30512 0xa7201ec007009a 0x5dc2dc8edd01be 0x1cdc01e83391936))))))))) (q (q (q (q (q (q (q (q (w 0xa2401c86a7005a 0x24a201ec015000e 0x3dfa023c28920c2 0x25e29880918256) (w 0x3f3c02383390a52 0x22fc01e85b30b62 0x15bc14486a70002 0xf6003804d117a)) (q (w 0x3982023cf230071 0xe6c2ea86cb1646 0x389426b8849008e 0x1a9c01e84fb13a6) (w 0x5414480070072 0x13401c8001049e 0x13447344015800e 0xab401b90110a52))) (q (q (w 0x3f3c2f68d1f06ae 0xa24353802d0b72 0x94c012854d1e4a 0xb6c01c8505000e) (w 0x15bc376403d802a 0x22fc19c82ad09e2 0x14c47bf8861137e 0x9401e8e6109aa)) (q (w 0xe416d850504a6 0x13445e8001002a 0x290c48c4047800e 0x24f43c281ed0c06) (w 0x8d455b85770aea 0xf0452880370ca6 0x13bc18d82291e9e 0xc6415f83110fda)))) (q (q (q (w 0x166c45f802d05ca 0x3efc0ae90c30412 0x135c1d0817b02ee 0x14c47bf8869105e) (w 0x398414486a709aa 0x14141298025007a 0x400a803905b6 0x11c003804d117a)) (q (w 0x14c42b78090807b 0x445f80c10a52 0x439a023c04d117a 0x3f3c1d08acf2102) (w 0x3c426c848d0d7a 0xd142b7809709aa 0xdc02380e504d2 0x22fc016833906ae))) (q (q (w 0xa2401c86a70002 0x13445e803d05b6 0x36a023c015000e 0x5dc7e780f10a62) (w 0x22fc07287ed057e 0xa941a2856f0002 0xf400a82db008e 0x22f414480390d4e)) (q (w 0x11c8098007009a 0x5600380390512 0x154c3a385511cdd 0x1c00080151826) (w 0x93a003c2890072 0x3ddc735826105be 0x15bc27d899f09de 0x7cc43089bf0dda))))) (q (q (q (q (w 0x16bc18d84c10da2 0x3c0c8438ca70a8e 0x5d445e80070a62 0x14a400088bf0e76) (w 0xce4003836d1af2 0x35e200ac02d0002 0x13ec18e40398c66 0x142425b80c4807b)) (q (w 0x357a023c03d013e 0x16bc003803906be 0x1440494091994e 0x314808828d027e) (w 0x1466f6800700c2 0x1c6427d8369028d 0xea46f6801500a2 0x25943114051800e))) (q (q (w 0x188a049c2571c02 0x18c4a5836b05fe 0x24c01b813f1db2 0xea40288edf03aa) (w 0x2446538ded000e 0x24e37e85c28123 0x338a04bcf4f0689 0x25c04f8509095a)) (q (w 0x25e45e859b2022 0x15bc2f0822d10fd 0x1844cf809b9166 0x22f44558097205e) (w 0x24c45e80978a6e 0x2441af835d006e 0x37b400a88b5000e 0x3b842774091994e)))) (q (q (q (w 0x187418b80150aae 0x13ec6f68ca70122 0x1b6c2308c58813f 0xc5c04f85c31e2a) (w 0x37b465380910c3a 0x22fc06282ae813f 0x1c2e180930db6 0xd7c04b84448143)) (q (w 0x28445e80510aae 0x24430e8317013e 0x22d40038ded194e 0x14241574051802a) (w 0x3682048c007117e 0x22cc2f0857b0aba 0x134c2988423116a 0x10fc4c388bf0122))) (q (q (w 0x14400a8339072a 0x22fc0d781da8123 0x194c01c862906be 0x22f404886270c4a) (w 0x16d400a88b5000e 0x2460288c130612 0x56204bc0ef055d 0x27e09c8fc90a12)) (q (w 0x22fc003809706d5 0x178428d40978126 0x14c436b86250846 0x21cc3c8809f012e) (w 0x24c61a88bf0dda 0x22d419c80910b86 0xc2417e85b5002a 0x3c8a00ac0511826)))))) (q (q (q (q (q (w 0xda401c86270732 0x304c2da8309002a 0x225200ac00700a2 0x52028c8af1b0a) (w 0x261c73740158e76 0x5418586a70b5e 0x136428287f88123 0x3bfc311409789aa)) (q (w 0x3f3c0488563086a 0x4f401c8097001a 0xc2c6098049000e 0x24600a830d0e76) (w 0x252c2ac83a90da5 0xe404b80910126 0x1cec7e78049001a 0xc2c186813d1826))) (q (q (w 0x25a00ac007002a 0xac3528bff0ac6 0x158c26c4039802a 0xe46538efb108a) (w 0xe600a80971ba6 0x24623784630c45 0x25201cc0970072 0x3c5435285b50092)) (q (w 0x25e6188a390c42 0x24404b894b0ac5 0x25e01c80151ba6 0x142472582690fc1) (w 0x37b4313839509a6 0x25c01c80150d4a 0x304c0248318812f 0x30c401c8097013f)))) (q (q (q (w 0x3f3c18c4039802a 0x42c46f640979826 0x30c401c80970d4a 0x7e44ae4039802a) (w 0x2c61f784928143 0x135426c850508ce 0x7fc03480370c3a 0x7e4006802b007a)) (q (w 0x16bc60980490072 0x2d600a8c310d4e 0x11a426b85050161 0xdc01e80b508d6) (w 0x3402480690056 0x187460981ff03f2 0x5461886a70b5e 0x11c80840b18072))) (q (q (w 0x304c0038033012a 0x2c4189811d0056 0x30c401c81f903aa 0x2c404a4047802a) (w 0xe400a81f903aa 0x22fc09b86d0816b 0x1bc042856f0df6 0xdc05a9011007a)) (q (w 0x75401588bd008e 0x7fc0fc8531023a 0x304c01c80a1116a 0x2c4189831b1862) (w 0x69c5244047802a 0x1c4558333046e 0x7e403786fb117e 0x22d46098047018a))))) (q (q (q (q (w 0x5461880390142 0x4042042c4fb0ade 0x304c0588085012a 0xd9a042c0151862) (w 0x5b445f86bb03b2 0x2143c585c31b8e 0x42dc0ff85050036 0xe400386a70b5e)) (q (w 0x11c06280b10626 0x21600a8c311826 0x56c2498141006d 0x119c058861d03fe) (w 0x40bc03184d31bf6 0x69404c83ef09aa 0x31401c81f9010a 0x16bc00380471826))) (q (q (w 0x11e00a8c310d4e 0x212c23784630c3d 0xf94737406389a6 0x54422824b0df6) (w 0xe430a80471bda 0x1fcc5fa88b2810b 0xf041f28b3910ea 0x124c1d884a6812b)) (q (w 0x14ac45f80950206 0x2143c582670c8e 0x5405088b5000e 0x11c18783031bda) (w 0x9ba042c0390c2a 0x1a7482140958a12 0x20643f985bd1d0a 0x1046b18b3910ea)))) (q (q (q (w 0x45426a86bb0d6e 0x25404e801b0282 0x170c133852b117e 0x30c400388ab0f16) (w 0xc3c18186a5002a 0x7fc04280370c52 0xecc01583b10742 0xe430a81f90206)) (q (w 0x2822020c0471bda 0x2f8443580b1901e 0x133c2b7811f0286 0x135408a8140816b) (w 0x2d645a809d016a 0x2d605a815501dd 0x22ac37d8b01117d 0x30604e81408177))) (q (q (w 0x2d4298856f0175 0xecc0158041117a 0x2840fc80070206 0xc0c6f686a5002a) (w 0x18543148047061e 0xe40ff8085006e 0x142408b80c08083 0x1c23780630056)) (q (w 0x1a9400a80a103f2 0x7fc0428037061e 0x37b402083930072 0x1e4c0a040b5808e) (w 0x13642698509013a 0x1a9400a8007016a 0x7fc0428037061e 0x37b402083930072))))))) (q (q (q (q (q (q (w 0x45406040b5808e 0x99c4a584d9012a 0xdc0208393016a 0x540ff8007010a) (w 0xc3c1818ded0d4a 0x2aa020c039008e 0x1adc13b808583c6 0x45426c40958d76)) (q (w 0x142404e8141022e 0x10fc01580371092 0x10430f89350872 0x540ff81f9000e) (w 0x11c1878ded0d4a 0x212401540418072 0x2d630f89350872 0x212205dc46f076d))) (q (q (w 0x2d405d802b0106 0x1a946f6804109f6 0xe601c81f9008e 0x1060128dd30719) (w 0x39ba023c4fb0105 0xf641f382690ef2 0x252c023824b09ae 0x1a9c65383150082)) (q (w 0x182c307860d178a 0x20e27d8039002a 0x26144ac839909e5 0xc4418a86a51bda) (w 0x25c2b140b583f2 0x7e4014873b060a 0x13ec04180b5065a 0x25642b14097802a)))) (q (q (q (w 0xa404b8d1f1bda 0x20c05a832d03f2 0x261204bc01509f6 0x2d63528ded072a) (w 0x25c2698ba1013e 0x1cec27d801503f2 0x10e483840978106 0x27e0248c130b6a)) (q (w 0x6cc541876d1c95 0xf42da83b30872 0x2ee04180970056 0x3066f68b1d194d) (w 0xac01e809f0176 0x1cec01c8015012e 0x11c42440838106 0x34060409789f6))) (q (q (w 0x5439d8083012e 0x90c45f40838072 0x3a1411340978ca6 0x21a45af8b790c72) (w 0x385c43388191c2e 0x1bc04b809f81ce 0x22d404180390ca6 0x194c04f4097917a)) (q (w 0x34a04fc8bd116a 0xdc33a86e908ea 0x25c04f88bf0282 0x14c40ea81170ade) (w 0x212426a83a10762 0x2a0c01280830ca6 0x3042da86250142 0x266204bc0150072))))) (q (q (q (q (w 0x45c05dc24b0282 0x2c443c40df8996 0x47c45e81430dd2 0x22fc61a80df0dc6) (w 0x304c1818a830ca6 0x27431280a1116a 0x3042da80970a12 0x20c00380150072)) (q (w 0x1aec35b80848163 0x5b404a86f8810b 0x1414284801b0162 0x1c3128a83012e) (w 0x5401c80c10b6a 0x374c26c4095804a 0x30404a83950c36 0x304a04ac0150072))) (q (q (w 0x5401c80c10176 0x2fc2ef80d2812f 0xdc33a86e900f2 0x194c45588bf0282) (w 0xec404f80b18ade 0x7fc30d80970742 0xc547f886e3013a 0x46408d8065022a)) (q (w 0x1cec0418007012a 0x5401c80c10b6a 0x1b6c5ea81d4812b 0x27e2e1826f012f) (w 0x256205dc0831165 0xe5426940a18142 0x16d418a86251346 0x1fc07d8956817f)))) (q (q (q (w 0x86c275851d0b46 0x2adc3f9873f0f22 0x1ba443a8873165e 0x22fc45584b1117a) (w 0x22da069c3c10ca6 0x14c4069867314f2 0xecc12584d30782 0x7e430d802b0892)) (q (w 0x22f42b780bb017e 0x1c7258509013e 0x9f41c280830ca6 0x28445a80951826) (w 0x27e00a80390182 0x22fc05881431429 0x92c24883f10ce6 0x132c2b184391506))) (q (q (w 0xe432980150a62 0x1c2da809d1826 0x141405080830ade 0xecc05a802a813b) (w 0x25e04b85c28163 0x136404b85090139 0x25404f80b109ae 0x5401c80c11826)) (q (w 0x134c08c87b6812b 0xecc328409789b2 0x8c42608965012e 0x30404a860f062a) (w 0x67a04ac039002a 0x1ba443b8b5f1562 0x142431988bf186a 0x22ac694804101ba)))))) (q (q (q (q (q (w 0x20c3298015000e 0x18343148095061e 0x6c04240418072 0x21844ee88be810b) (w 0x22f445a8be10df2 0x15bc0428ff1012f 0x194c00a80070a12 0x21639d80830072)) (q (w 0xdc016856f012d 0x34fc2fc86750cee 0xe432980150d7e 0x1472016ce4b0106) (w 0x21843b285370bc2 0x1bfc00088b517c2 0x32c04188bd0ade 0x21426a802d012a))) (q (q (w 0x1044a5802b0456 0x1cec1d983b1045e 0x1eda016c6291826 0xb426c84d3021e) (w 0x2cbc2b2402d812a 0x22f4298856f0ac6 0x18a404180390ca6 0xb46e9894b08de)) (q (w 0x5404a8c13061e 0x147c6f386e8805b 0x158c04988bf186a 0x20c01c86530a62) (w 0x284065804f116a 0x18941ca84390846 0x304c18785b5005a 0x374c1074041812a)))) (q (q (q (w 0xb431283950082 0x5460985b5061e 0x2d7444d402d812a 0x21d403887cf113e) (w 0x1adc0ed80791f1e 0x3c0473785c30d76 0x1c2d786531156 0x546f686190622)) (q (w 0x30d426c83a1117e 0x3f3c01c80690c66 0x1354282801b0106 0x31404a8049194e) (w 0x158a00dc73b005a 0x2adc45e40419e2a 0x22fc61a80410ab2 0xc4400d85310636))) (q (q (w 0x3f3c03486190c66 0xb46f68ca7001a 0x194c00a873b012a 0x29ba006c0830072) (w 0x5627784f70a06 0x1ac0ac8009023d 0x6e50785eb002a 0x1ac016c3550bc5)) (q (w 0x4e45cf811f0012 0x1c185801b0062 0x21cc524401b8362 0x30d429180318f22) (w 0xc540658fe5019e 0x108c1cc86a70036 0x259439d84650c4e 0x1c45586d71296))))) (q (q (q (q (w 0x6c445a86fd117e 0x1eac4c1401b801a 0x22dc4598d4909ca 0x18dc43a87970fe6) (w 0x22fc455806b1672 0xfb201ccc35019e 0xf041ed8265068e 0x22c2020c8ab005a)) (q (w 0x22d461a804100aa 0x12ac7174041917e 0x2ce443a88b1116a 0x12645a88bf0ad6) (w 0x9f402483e70059 0x6c400380410d4e 0x7fc653802d8dfa 0x6e39d800d0036))) (q (q (w 0x1a9c027c6a501c5 0x15639d89651296 0x124433a80150071 0xb0a034c27d0066) (w 0x40c87d9091218e 0xf6c5fa826480d7 0x47c004806b0782 0x1fcc06e83150272)) (q (w 0x6fc33b8875006e 0x13c3238c350072 0x1b5c39d89651296 0x194c13e88b5117e) (w 0xe14034860f0c1a 0x6c437e80551bda 0x40a004c007001a 0x1a61f3894521f6)))) (q (q (q (w 0x1c30680090092 0x9f400681b10dfa 0xb2004c0551bda 0x37b4004801b006a) (w 0x252c027800d00aa 0x122004c73b12ca 0x340d8800704fa 0x1647b083148037)) (q (w 0x1bd4136801a805b 0x252c089802d009e 0x340048245029a 0x37b4003873b12ca) (w 0xc243c580408037 0x17ac1cc862703fe 0x44c016804f0362 0x24122814d1296))) (q (q (w 0x1c39d8965001a 0xe2016c01b1bda 0x1c00d802d1716 0xe1413e800d0362) (w 0x1b4378401b9bda 0x194c0a68629186a 0xc5456188bf0672 0x91408989650c1e)) (q (w 0x6c400d894b0012 0x1a4344402d801a 0xd63068ded001a 0xd401984910029) (w 0xc5412f8ac3005a 0x2594003801b0c1e 0x252c00482450226 0x25944a5804f0d4e)))))))) (q (q (q (q (w 0x2b0c37c40098e76 0x30d400acb8b0dfa 0x3d0a00dc00d0362 0x9d405988230b76) (w 0xb644a827320be 0x194c59082ff0121 0x1b7c2aa896b005a 0xd9c45f86fd048a)) (q (w 0x1c45585c51162 0x340d880cf0012 0x22bc3298572805b 0x22d436f8ca503ea) (w 0xce2d7800d0362 0xe1c3c8880f0721 0x21cc43c853d00fe 0x16a41f683ff063e))) (q (q (w 0xcc37e88bf0e52 0x22cc45b804b112a 0x1c45582e51162 0x33c00488b50bf6) (w 0xb400d800d0362 0x108c018851a805b 0x431c45740319156 0x203c1b98b0f0067)) (q (w 0x6c445a800710f2 0x16bc018861e806b 0xd40df8b390ca6 0x53412286fd117e) (w 0x2445a8007005a 0x6c00681b1019e 0xb615488b48037 0x6e00681b10036)))) (q (q (q (w 0xb600681b10059 0xf9c25e86b70585 0xe600684368063 0xe601c8015117d) (w 0xd1c54b820706f5 0x1c455887b0e36 0x16bc32981f48083 0xc6c0208b390dd2)) (q (w 0x2412286df029a 0x3400a88bf000e 0x6dc13640498072 0x16bc6a58653194e) (w 0x240208b390dd2 0x5445f80070e76 0x10cc18d80390036 0x3400a88bf005a))) (q (q (w 0xe62d78366805b 0xc445f800706cd 0x1b8c0a68039194e 0x1cec0048049005a) (w 0x6c00a88bf000e 0x344584009801a 0x2600488bd003a 0x22d4299856b0069)) (q (w 0x1c45583470dd6 0x360d88009001e 0x3b200ac8bf1162 0x22ac45f8009068e) (w 0x22f42fb8015000e 0xac8b1003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(2,224854557343762),(3,16711639223),(4,16712032443),(6,9187433414644038885461),(7,16712024175),(8,1661945365387354137),(10,136904701542587),(14,16711131221),(17,2256104348320235151553423326045882111123167787221537620002),(19,1139547609352544425),(23,222656339492894),(25,136900540309576),(30,1121514519011106964),(34,126033542186047456325828627),(35,1121514519011041475),(37,127005808197784),(38,139104932937947),(40,202323562659950),(41,140203504623791),(46,1724988619720867948),(47,17047027771),(48,959373384130699413),(49,623993719557086377005593305284),(51,1121524965579645097),(54,210567751909484),(58,93696436745360302324047897),(59,1540281106178498585),(62,196819494035503),(64,199020128329802),(67,1540281106178695193),(68,11437260579666835709971),(69,228709693767788),(76,616563660916283001540808458392),(77,981902376712511543),(82,1148547113099673763),(83,65894279489304530816557115),(85,12215189656),(86,12987471708173145718870),(87,9187446939737646112917),(91,874016800933032830446686511129),(92,1121523315103948969),(94,1040449723973427353),(97,1121523315238166697),(98,9187469457736387018905),(99,1153060608600088764),(100,136904634491092),(102,9372081033454177394872),(103,119861130461267),(104,3948013100575580577819),(108,70126220951341723100446919),(109,9187532460847539142748),(112,1040442027123564713),(120,9187469457736454258844),(126,57491017589530227767376192838092308498),(127,1148554809949610153),(128,193520355221533),(131,6612365140995113058910304561848349),(133,126033911165968225795260436),(134,140203773452446),(144,900788652333695067),(147,1441184869865881631),(151,14094852773211485650975),(152,115463853326510728799469599),(153,77077581330124838779936937),(154,130869688371029469389119510),(164,900789751375429723),(167,3468397758507422818329),(171,11806461199358034903085),(178,52174409840053902678604733238026182674),(180,33618574564460443728468169660059814119691465883682),(183,118210990170265),(184,1153058409308160169),(193,886396200846194710691126198302),(195,5172638445975094531440702051778669),(197,9372081033455318261973),(200,572023679237087288),(201,210023768080478),(202,68727597785179),(203,1765472084005863454),(204,881501563356493292992666632231),(205,111234309981778952153522204),(212,8523413693780588945577),(213,26039132188),(216,136903896236219),(218,1040449724174786743),(221,1121515067961434281),(224,9187451444438664511640),(225,1914158499929702600),(227,1121523315238412489),(228,2878034382609434656798),(229,1711436585126035515),(231,9335038908376978882712),(232,136904902926505),(233,126941195979637235634479132),(234,139103053717676),(235,1720444883825385559),(238,1121523864859648153),(239,8560118007651766681736),(243,32342123319915156093517852),(244,107605835413450544845873187),(247,193520355377181),(248,8458710699116307488826641302667292),(251,9335115480016541622435),(253,13577299093038347919393),(254,139650460467263),(259,1376305),(264,8670884048183659610267),(266,202317522141229),(268,13578244842361549332517),(270,75264266396696286191984825),(271,116561655005265),(272,572004987136688190),(286,14353224273388907339806),(287,9445872497405590020283),(291,1612345298024710191),(293,909835989534859443),(296,109961363914785),(297,986407079945773228),(300,233653603754025),(301,812112847091835652280317968417),(302,4464598505179901829176),(307,626469599635634616806730596539),(308,10403119253),(320,626469599672591155348932886715),(322,1071986469458370723),(327,202317388144687),(328,463921344053321753),(329,77380439969831100628926632),(331,572008835897229371),(332,31133308234820811571666976),(334,1121523864859762841),(336,9335025395928023793826),(339,68726389694500),(340,14227841115),(343,117659959230591),(344,8781690619464139595955),(345,13355929156956256428111),(347,767598087922266069342267834423),(356,8634112152277370470549),(357,69822882502625414641688712),(358,4685887372622087807001),(360,572003886819516441),(362,202317522362409),(366,1585377026171953239),(369,202317522362413),(373,856682920336854876228518633523),(374,9372067513309446447273),(376,77380587575319333393039546),(377,16711843965),(380,16913473748),(401,8781690634857772146863),(403,9445872505102507081916),(404,68727597367325),(408,16644489273),(422,193520355352608),(423,3800439153484401811481),(425,136353804124255),(437,1139539913106489500),(442,7464798276575937133061916492095516),(444,1657384041399656481),(455,12027736557651680100423),(466,194072325898302),(477,563010433809342537),(478,495455339819860009),(481,1540282755446284355),(482,210015244501039),(491,96717054220964241368006700),(500,193520154091551),(501,41376907165037835015958206011352211506),(502,572007186294161470),(505,3800452668132782956617),(507,1459212463790161989),(508,193527469506652),(512,8597223194671640666265),(513,954863186761908281),(514,9150625510285588496534),(515,69825901289545),(516,1148557009912398040),(518,351322555665358876),(519,252565158334463871949644275778),(523,1878057675569782834),(526,9335174018015067340953),(531,1058449279075770522),(532,631425591549626601575212580975),(534,12618536826695666352213),(536,215511728971806),(553,15532653962653610991689),(555,193520355352645),(556,202317522116677),(557,195719647174733),(558,129661279064764051601571908),(571,968374536541331609),(572,210021083242551),(573,210015244394575),(576,8523238036351483191359),(577,7748727318113949533057877208006722),(578,66527701893168),(583,12175328513094859710533),(587,12765570287405265018909),(589,1585318751585804361),(590,180325074935878),(594,70126220825224439517225110),(601,1540278906819895327),(602,59485042142223985992118412634090602514),(606,127008090284227),(608,15906611389),(611,954863182198333499),(614,1040449725718184089),(623,31133455786242757116747817),(630,1324112719359836199),(647,1657521482702315599),(649,7969961824276417274009),(658,193520221249615),(661,9371936899023775154271),(669,495455338947641417),(676,873801694353637530),(678,7969952817077162311832),(679,1121523315238051993),(690,1794174),(695,1753183),(696,778327),(697,4058698077415437574185),(700,1540287703517159503),(702,8523418197379008184471),(703,229253677867058),(704,210015244476447),(705,69792847325104650539365785196781183004),(706,4685864840329158909974),(722,77682819030223540308320409),(726,14631469139),(737,1153060608600088763),(739,463920795237392457),(744,631420452950751891107704324258),(752,14631485523),(762,9445872506202018709690),(763,1148557009912389819),(766,873802793596797078),(767,129208119943351),(770,9335174015815238623358),(772,4058770141607283581001),(776,116561655562331),(779,9445872505102507081914),(794,61312872638063037188736792957393977403),(795,12215058489),(799,11275534393),(800,202318529019949),(805,1148557009912422631),(806,71637525696214962529476771),(807,130307833028780),(819,108210667235641126965149743),(820,3468379744109853073433),(823,194071185162313),(824,38085258972482823352860702),(832,65893172468435096575606834),(833,38387453520383136903069769),(834,1121523315103834265),(835,164382223220766),(839,32342565983224481504968745),(849,3615976216347537866802),(852,1612349146651091011),(856,572008835897172027),(866,9187528008930999050437),(867,77078356174456672470237352),(870,179775386009630),(898,213859441066002),(899,846779546229620799),(900,216058464321554),(902,218257487577106),(903,229263878537266),(904,224855362748446),(905,1765480880367058974),(907,562984042308763689),(908,139652339515544),(909,3547457),(912,210015244607550),(913,3252489),(914,213310356422684),(915,216059135492124),(917,6789090952340601839637),(918,222656205258780),(920,213860246470686),(921,2878034374362090684444),(922,217708537167902),(924,14352026299393808851010),(925,15772115107),(926,233103042428978),(930,9372081033455251038361),(932,23576045938027306682605586),(934,623987674079257896191242256440),(937,3514649),(938,76170813101868131454091350),(940,4612095878432830185497),(942,1486237360290619461),(943,9445773417114343268447),(945,1032282),(946,3383643),(948,3219749),(949,3252517),(951,17047142463),(952,3186983),(953,1720501513976012894),(954,3252519),(956,5172638445975279066436533942288537),(958,3449129),(959,3481897),(961,3186987),(962,3219755),(963,9372081033455251153097),(964,2089050),(966,25636626479),(967,3416379),(968,3416411),(971,3449143),(972,8744657519176167129237),(974,111225861228863163575025692),(975,3383611),(976,229254751731762),(977,3219787),(978,4575134837390646280220),(980,1891581669866717264),(982,193522569969695),(990,3252549),(992,1121523314298642585),(994,3252551),(995,463903750927867945),(997,1315079131691810853),(999,3449161),(1000,3481929),(1004,1441184869328953369),(1006,1053934679164248119),(1009,7969961822624532332693),(1015,28412966863741869399400473),(1017,3449175),(1019,13020618931),(1020,1071985917353828522),(1021,1441184870067265577),(1031,3514721),(1035,544994935116857380),(1036,3449189),(1037,8486466160788306231388),(1038,11806344093673095364656),(1040,108205871442513919176663110),(1043,111225234039564657450270748),(1046,3416427),(1047,3481963),(1049,195720317820963),(1053,3023201),(1060,118761551593629),(1065,544987238132949048),(1079,3137905),(1135,9150639005131887558712),(1178,1071986469458452675),(1181,1630362445917511754),(1182,215509513912350),(1183,2877989338365145890834),(1184,31132717844420014532444178),(1186,136904701567177),(1187,1121514518205505689),(1189,139104127639708),(1190,1441182670104338464),(1191,3375225),(1192,3137657),(1193,3383607),(1199,140204713124030),(1205,1884259),(1206,15772475570),(1207,93695551328666912121307177),(1211,1603340847549161539),(1215,3481959),(1219,140201558532283),(1226,199018987479082),(1232,26374594578),(1234,195720318345252),(1237,1040449725718405270),(1242,544996034964029478),(1244,208915598630972),(1247,3383679),(1249,69827109437495),(1250,3416405),(1252,25703686200),(1254,227057674862654),(1255,210015244476478),(1256,1153058408234655928),(1257,1121523864994226360),(1259,3416445),(1264,208915598639163),(1268,409875400551432265),(1271,1153060608533037242),(1276,3449209),(1279,990910679573176521),(1282,3416421),(1283,572023680512278584),(1293,210015244443710),(1297,196819494158374),(1298,196819964190790),(1299,196821105041478),(1303,25502392412),(1306,193520355319837),(1310,193520355319840),(1314,3383639),(1316,210015244501047),(1324,1585317652476911648),(1325,1071983720075411495),(1326,69827109306430),(1327,3407993),(1336,32342123319906909152313362),(1344,12618036868861838114889),(1348,8781690634857973596329),(1349,1441182670775517215),(1352,1441185969377484837),(1353,351322555464122401),(1355,11274756151),(1367,202317387866160),(1368,202317522370633),(1370,6653437517734143567478510691303432),(1374,572015983460925502),(1375,1540292101295194191),(1378,11806488197316097802265),(1385,66527702040612),(1386,1531274456680013844),(1392,210015244607582),(1397,186923084324937),(1398,202317522370601),(1401,193520355475481),(1407,1612349146650828835),(1411,3449191),(1414,4685896363877215911974),(1415,193520355475529),(1425,136903627563161),(1429,69827109380190),(1437,68727597662264),(1438,25503178877),(1449,193520221102105),(1451,193524247806044),(1453,210015244632123),(1455,3481969),(1457,85772108750997),(1458,69826169782345),(1460,3023169),(1464,140754603040999),(1468,202318529019984),(1471,127008023158985),(1474,15168135351),(1476,202317387923497),(1479,195719646781476),(1481,1917037),(1485,15705358435),(1490,1396172513293557801),(1492,1657393389530570825),(1494,13758865594),(1498,4464575988282216226838),(1499,9445872488058130366619),(1500,14094366441082954178654),(1502,15906717853),(1505,8523251547150365376681),(1519,140203505017022),(1520,208915598770267),(1522,1540282755445907475),(1529,1878060424416108612),(1531,1071985919434211494),(1535,9335110951675620638893),(1538,2804103279580172009500),(1540,140203236450487),(1541,10201538617),(1546,107605171330660042675683368),(1547,193520355475533),(1554,210015244501051),(1555,71939757146614470708412578),(1562,139652608213087),(1565,11275280441),(1566,32039412254177979615526942),(1569,229263610101810),(1571,24696963149),(1576,1917027),(1577,1153058407294886041),(1580,1121517267924459716),(1582,1153058409308397769),(1584,104575551794423932041486355),(1586,1153058408100192409),(1591,202317522141225),(1592,175925887311897),(1596,1585318751988457545),(1597,31132717844412317951049746),(1598,1878059874593038386),(1599,118211795673241),(1600,1153058409375523029),(1609,216060276678700),(1611,193520355418141),(1620,1153058409308414153),(1621,1153058408100200601),(1622,1245217),(1627,125736255201669285199405106),(1630,1035931830627778728),(1631,1540300897388240918),(1633,15436079215),(1636,990910129817362633),(1637,111225234039564655638331420),(1638,8560262139884420497544),(1639,231454110531634),(1645,1657434625310310508),(1647,1540282755446382662),(1648,7969822189045649948808),(1653,990910129816936596),(1654,990910129817329860),(1657,342297763620593673),(1661,13624737989),(1662,990910679573160136),(1664,118210990366873),(1676,544994933439135792),(1694,1333096278779019300),(1696,1153058408234295449),(1697,1747420847360221218),(1700,11437553313642615029798),(1702,193520221102112),(1705,103915862737067),(1706,25636626511),(1709,1441185969377509405),(1717,1441182670775509024),(1730,202317522083881),(1738,199018987479114),(1740,12819243180),(1743,188022595969046),(1744,1720444882751512638),(1745,233653469503535),(1749,1333096279047479334),(1750,188022595969094),(1752,1720444883825287255),(1754,25502392365),(1755,1333157302681051177),(1757,2804202359321729925138),(1761,1148547113099509926),(1764,66527634800690),(1766,1720444884026613847),(1770,96723400684572274118230048),(1771,351322555665334300),(1773,1035930181091786812),(1774,15705358447),(1776,66527634686008),(1783,1153058407294886057),(1784,23576045938032805247467550),(1787,1153058408100339881),(1789,124808261599429),(1795,227055258755142),(1797,68726054158404),(1798,1153058408100077721),(1799,195721459228708),(1802,96723400612524579241836600),(1809,210015244607547),(1811,210015244181551),(1821,210015244632155),(1824,25636626463),(1825,193521361985568),(1829,107212853936277),(1840,89620667891861),(1845,126457461932231),(1848,140754603040951),(1856,126452226555972),(1858,195720318345284),(1859,8781708649256550129839),(1865,1441254147555000445),(1869,210019204194414),(1872,1035930181091786877),(1876,12483739699),(1879,210019204194398),(1881,38387453497865138430525490),(1887,17047175336),(1894,140201558532279),(1897,128658296529007),(1899,12483272765),(1910,13355938164705535516714),(1917,9335124487216131555484),(1926,1139532216055341243),(1930,139101912670395),(1932,175926021529625),(1936,1121513418693992617),(1939,8523224525002509721750),(1942,229256563884123),(1959,118211795869897),(1970,66527701835817),(1971,9408897951063156121801),(1972,3023211),(1974,129205704016054),(1977,118211795820742),(1984,1022646675111032281760608600102),(1999,102265185853589),(2000,1144040761672925309),(2002,77682892871240279882383528),(2004,1062978719843868847),(2008,16913350765),(2015,15503679651),(2016,1053944575909773375),(2017,10201014327),(2023,986394983572717723),(2033,17047568495),(2035,990912327766728866),(2045,77078356174458872432902326),(2050,15168192695),(2064,106664641708181),(2065,139653682085999),(2106,1720503712730832990),(2117,99141657449598617896943640),(2122,990909029634605204),(2137,1531274456545517588),(2145,15704498285),(2147,136902687924377),(2183,8633977038790722404446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2264998 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c056862b0cdd 0x19a443f401b920e 0x1d7c00d84b1115e 0x1a1400388ab18ba) (w 0x22d40078015004e 0x1c6200dc009009a 0x6c016c0070dfa 0x6e00a8685004e)) (q (w 0x1c455809b1179 0x19c00a86850036 0x14dc1fc40318012 0x164c2508250806b) (w 0x11c1dc40398b22 0x13ec01ec03d09ae 0x21ac40780348083 0x22d40e390c317c2))) (q (q (w 0x22f434280090002 0xd600a80310036 0xd400a85ef0315 0x3cb200dc01b0062) (w 0x1743744031a186 0x3c00d856b006b 0x11e4a288bf0012 0x21a45af81c719b5)) (q (w 0x11c2fb88bd17c2 0x54004800f0036 0x275c59e8c58808f 0x27446408837043a) (w 0x6c00a86ff19b6 0x1343c388bd001e 0x11c45a80010012 0x3c01a88be808f)))) (q (q (q (w 0x6c023856f0012 0x409088b4806b 0x22f4004800f006a 0x6c796808a806b) (w 0x22d445e8009001e 0x33342988fe68093 0x3efc01480db0032 0x412988bf0e8a)) (q (w 0xd428285ed0092 0x5400488bd0ade 0x22ba00cc0470036 0x1b437440299562) (w 0x3c00d88bf186a 0x2400c804d008e 0x9ac1a1837a806b 0xb040ae870d0e6a))) (q (q (w 0x3c40258cab018a 0xcbc196864f0496 0x1fc1e083c70636 0x12cc37086dd047e) (w 0x14c41e184e509c2 0x210429d87f30e36 0x22bc01484b11072 0x1bf462e875f1166)) (q (w 0x6402688b5006a 0x1c455800f008e 0x2e4c00d80150012 0x3445f40158012) (w 0x18146a08610801b 0x22d400686e50dfa 0x22c400e88bd0362 0x190457f81688033))))) (q (q (q (q (w 0x22dc03e8e851752 0x2d7c41787651172 0x21a44308819160e 0x1c4558be110ce) (w 0x3c86184bb002a 0x22f400481d1116a 0x22da00cc019004e 0x2400788ab0fba)) (q (w 0x6400dc007002a 0xa600a88b68033 0x70a01ac0091725 0x21c01687f51bee) (w 0x1c00c88ab0146 0x2400a81d1116a 0xb46fb8884808f 0x182402380330032))) (q (q (w 0x3c01480151736 0xb6004801b006a 0x22e2019c68703d9 0x2bfc320850f0046) (w 0x368c3b28e850d52 0x2c1c2298b5f105e 0x219c43488611032 0xb445e856f17c2)) (q (w 0x12ec00380191156 0x74401a88b5001e 0x22cc01480090036 0xa645880238032) (w 0x206c3f790c710fd 0xc6c154856f1166 0x257c37e8339064e 0x5400388ab001a)))) (q (q (q (w 0x6c45a8019019e 0x7445e80230362 0x245c980090052 0x2e940188794800f) (w 0x1c4568001116a 0x247fd88bc8013 0xb7a004c295000e 0x17e420489d30ef2)) (q (w 0x1bf4063400d89f6 0x343e387550636 0xa5400388ad0012 0x1c7fd4009837a) (w 0x21a45af8ab0802b 0x3ec400388ad0396 0x22f429b88bd001e 0x26200cc001116a))) (q (q (w 0x6e27d84d5015e 0x13ec00c80270d8d 0x6c36281c08033 0x13ec4e88c811a82) (w 0x3bb406882f48037 0x2184417879f1276 0xcec19081cb10d2 0x9c45e85370c5a)) (q (w 0x3c00c889b11da 0x445a827f1166 0x260048007115a 0x70200cc0270ef1) (w 0x6404c804109a2 0x2445984fb001a 0xd0438b4009852a 0xd3c458400d912a)))))) (q (q (q (q (q (w 0x2c8c44a88af10fe 0x6600088b5116e 0xa42011c0070be9 0x2254457887f0a6e) (w 0x31fc14986fd117a 0x445a88b70032 0xa60038ebe8033 0x87a016c0270199)) (q (w 0xc62cb85930a66 0xd600087591169 0x1c45684c70e99 0x722020c8bd003a) (w 0xd346b58ac50932 0x203c38d80750b2e 0x21d443c887b0f2e 0x11e16281531492))) (q (q (w 0x54c6b581c91589 0x79c3004049858a 0x18ac887404f8c06 0x1bbc437805599b6) (w 0xe202cc3410ad6 0x103202ac0551076 0x14dc1f9405d82a2 0x21e4407803880cf)) (q (w 0x22fc2b580070ee6 0xc201cc0c9116a 0x221c1a08153074a 0x22fc01c856b0a66) (w 0x32445a8007115a 0x10400e84028063 0x1f461e4039917a 0x1cf4351897f074e)))) (q (q (q (w 0x149422580d50b3a 0x202c28d851d0b22 0x22ac13f8ccf0ffe 0x12ac2998007115a) (w 0xc601680308083 0x2392027cf69009d 0x22f47d8801d0776 0x14dc02a4069801e)) (q (w 0x445a88bd0ade 0x440284055801e 0x3c44a88af10fe 0x14614e8b710023) (w 0x2942f180d90ba1 0x16bc029867312da 0x1bf402a8001000e 0x18a028c29d00a2))) (q (q (w 0x174437e86b719f6 0x19cc4b680a516e2 0x1c00885af00a6 0xb72008c0510002) (w 0x28bc459886b101e 0x319437e88bd0a6e 0x4600088b50022 0x3b5c44a8c7110fd)) (q (w 0x1c517886d0e36 0x317437e88bd0a6e 0x445a80110f82 0x257c45e40118052) (w 0x3c643ec83390642 0x1461398007115a 0x1cc25a8c7b1b55 0x36b4272834d079a))))) (q (q (q (q (w 0x2c1c407857900ee 0x1ebc3d9877d0fe6 0x17840a7896b00a2 0x1c4568001116a) (w 0x4445b85710c7e 0x22cc43f8153112a 0xe246dd40518052 0x225474082a7089a)) (q (w 0x147428d80d70a6e 0x21843b284b1092e 0x14dc00388ad13c2 0x22dc45e856f1166) (w 0xa400088b50dfa 0x46008805118ca 0x14600880b9116d 0x54c37e8e0d10fd))) (q (q (w 0x17840338299117a 0x22cc2b78001116a 0x330c34140538942 0x22bc2508053117e) (w 0x2e402888b30ade 0x1292008c0111e42 0x2d5a028c2d90bde 0x10b445a90c70a66)) (q (w 0x1bc02888b70192 0xf043f9880f197e 0x17c110887510f2 0x22b445f8341184a) (w 0x22cc00888b1000e 0x5c440d40518ade 0x2bca02ac2d91bde 0x22bc629887f016e)))) (q (q (q (w 0x12a42b788b70b8e 0x225400388ad1166 0x14cc011862900aa 0x14437e8001116a) (w 0x44458801d117a 0x2bcc12c880c80c7 0x15cc45787c110fe 0x18c5b8800f1172)) (q (w 0x8c3148055112a 0x445a86fd0a66 0x15bc00e88bd00a2 0x4600888b11166) (w 0x14645c8b930779 0x22e45c9863505a9 0x3c028889480ab 0x1fdc16484d70742))) (q (q (w 0x39c44f7855b0a9a 0x13ec00386fd18ca 0x17e400880270b8a 0x13ec2e280290812) (w 0x42028c011004e 0x31fc00840638032 0x1fdc1e0882080cf 0x135c2a687e316c6)) (q (w 0x167470583a11092 0x18c7a78ecd00ce 0x14dc4dc8867160e 0x13ec7d08001116a) (w 0x1c45e8ed70022 0x22ba028c0510b8a 0x14645880511e42 0x1441fa85c500c5))))))) (q (q (q (q (q (q (w 0x18e00388ad00be 0xb64008802d1161 0x39c4178402d80c6 0x10a41dd40678046) (w 0x22d401388bd030e 0x441fa8b230002 0x18c02885c51162 0x12f4802402d805a)) (q (w 0x22d2028c4fb0b5e 0x73c028800f00b2 0x22fc27d8007115a 0x4459180b916fe) (w 0x22f476b800c80a3 0x2e4591863f00a2 0x22fc0088007115a 0x22da006c02d116e))) (q (q (w 0x440068c09005a 0xb443b1400d9162 0x22bc44a887f0c22 0x12ec4a280c31646) (w 0x19a016c011001a 0x1c01880518dfa 0xb6425d802d0192 0x3400e88bd0022)) (q (w 0x22fa018c0111646 0xc445b81490032 0x32445a85330022 0x6600684bb005a) (w 0x7445e800700a1 0x3425d802d0192 0x6427f81bb00be 0x3600388ad0022)))) (q (q (q (w 0x19742ce84ab1d65 0x22d42b588b71162 0x22fc0fe8ea90192 0x1e1a008c007001a) (w 0x32dc3d085ad009a 0x3aa41f5859b0b5e 0x251c31b81fd09fe 0x22b445588bf00be)) (q (w 0x46008800d000e 0x17c00885f305d9 0x3a4a008c007115a 0x1c6c2f9800d03ba) (w 0x445a89b910da 0x1b9430288bd1dae 0x7445880070022 0x443728605117a))) (q (q (w 0x25ac2d684de8033 0x1c45688b7112a 0x400688ab152e 0xbcc45e86fd1952) (w 0x3e9200ec0190022 0x4400e81c7000e 0x3a82008c019001a 0x22e2016c00d000e)) (q (w 0x225418d868f018e 0x3aa401688bd1bb6 0x2a5c00388ad0676 0x7400888ab038e) (w 0x71c45b800d0032 0x192c0074011803a 0x4401e4019917e 0x3b5c38b401d89f6))))) (q (q (q (q (w 0x22ac00388ad0676 0xadc00c4031801a 0x1ec43cb8b5f1b0a 0x22ac00388ad0f5e) (w 0x13c6c24019801a 0x3c45c8b9318a2 0x408201ec007115a 0x1944a5836b03ee)) (q (w 0x16bc3538f6d003a 0xc6c20e88b5007a 0x643fd8a8b1ab6 0x22541398031117a) (w 0x22b419d8a970096 0x22bc00688ab000e 0xd443f40198022 0x153c45e82ed0c6e))) (q (q (w 0x22dc00c80270bde 0x344558007115a 0x1714004805e8033 0x22ac00c801109ba) (w 0x7600388ad001a 0x7401386ff0035 0x22ac00c85c50012 0x2600884dd001a)) (q (w 0x1c00cc6fd0c2d 0xe200dc0010012 0x407f801b0a9e 0x12200dc009001a) (w 0x15d42bb879d16d2 0xb3402385450a82 0x153c45888af10fe 0x44004801b117e)))) (q (q (q (w 0x22b400688ab1d52 0x64034401b800e 0x22d40048011000e 0x1bf417c40198002) (w 0xa4004801916e2 0x29a00cc8b70036 0x171406488b50022 0x3445680090032)) (q (w 0x15c40204009800e 0x542fd88b31162 0x2400685c505f2 0x460148001116a) (w 0x1bf40118b7105e1 0x22f40148001000e 0x4445b401985e6 0x32f406340118032))) (q (q (w 0x1c00886fd002a 0x22f2008c00d0b8a 0x22dc2e28011005a 0x314429880548023) (w 0x1bf45b8800f13de 0x178444a8031117a 0x22d44558a970ade 0x1c456800d0002)) (q (w 0x3e01480110012 0x88424d816506e9 0x22dc34288b10a66 0x2c3c1e18a350b2e) (w 0x2d7c40784a1080e 0x1fc45787f30f1e 0x21d4439887710f2 0x3abc5868585218e)))))) (q (q (q (q (q (w 0xcec0078ea9055e 0x22cc2b78007115a 0x4600688ab0012 0x22c43428053116d) (w 0x22bc250801593d2 0x445a8681218e 0x3c7548011117e 0x22ac00388ad0676)) (q (w 0x4600488b3001a 0x22cc00080151169 0x431c45784a10012 0x18f412d4015801e) (w 0x22c41bc83ab0936 0x2d7c40786850b2e 0x21dc43c88b70f9e 0x22fc0c9840710ea))) (q (q (w 0x431c45784a1002a 0x3c0de80071f86 0x22ac00488b30ade 0x22ec003c011001a) (w 0x1884108861e8013 0x3e0d58832801b 0x350a008c0070e05 0x105c4b784b90e0a)) (q (w 0x3b342fe40158f42 0x242200cc3dd07b2 0x1c288401b800e 0x8e00388ee803b) (w 0x1c02013c0071241 0x1c46f4029800e 0xc60038404805b 0xcc201ac00706a5)))) (q (q (q (w 0xb5c15d4007800e 0x36645e14039811e 0x6b407082cb03be 0x10613e8c42807b) (w 0x14cc56a872b14b1 0xd8c67085071162 0x367c03780410572 0x21644e28a45101e)) (q (w 0xb043558851109e 0x6b4169887f002e 0x178445a80071876 0x22fa023c4dd0002) (w 0x13742b780471656 0x30ec00381ad116e 0x213c4bf8f80808f 0x22bc1e586ab10ae))) (q (q (w 0x63c0d688b7008e 0x13742b78c3b000e 0x178450d8564808f 0x291415e8a810672) (w 0x2ed4427806f137e 0x1bb2024c4dd0d56 0x445f81930902 0x30ec00382c10bc2)) (q (w 0x64c33e8ecc8097 0xaf479382890562 0x138427283c100de 0xb044df8a450096) (w 0x253c26e8c3b000e 0x13742b78049116e 0x13da024c0070582 0x12e79387f707ce))))) (q (q (q (q (w 0x3b3442789cd117d 0x194c27b84910d56 0x1c169887f011e 0x3a1c613404d8672) (w 0x3b3445f8abd1172 0x22dc1e083e31cd6 0x21fc04784770096 0x1a941608c3b05a6)) (q (w 0xce400387f70512 0xe415e804d09ee 0x30ec169887f011e 0x13da01cc2c1000e) (w 0x173a026c007011e 0x1aac42b897f12d6 0x12c45b804d0782 0xb04169887f011e))) (q (q (w 0xe461d8007031e 0xb4c43f80071a02 0x22cc02380488073 0x10415d40498072) (w 0x213c52284e500de 0xb042e286ab10a2 0x1c45980470ade 0x601c80010bc2)) (q (w 0x3842f881331785 0x1c1608001116e 0x602488af1876 0x22da01ec5f10079) (w 0x445f803d1656 0x15bc02488af002e 0xb04169887f0072 0x22d2000cc3b000e)))) (q (q (q (w 0x156466440178a4e 0xf610082108073 0x662020c387081d 0x10ec45a40478b3a) (w 0x12e22188b48093 0x22d2026c4411169 0x3ac45a404f8aa2 0x14e07288b480a3)) (q (w 0x22d202acfcf1169 0x14b445a40598a52 0x36142800c80bf 0x160a00fc01f0335) (w 0x115434c40639072 0x1ad400440658d2a 0x165c63c805c80cf 0x1742cc40698942))) (q (q (w 0x15a429c873280d7 0x33cc51e85990ada 0x31bc1fe83fb08b2 0x128434c826b042a) (w 0x1c629c8dd680db 0x422a039c5991c86 0x1cc02e815308b2 0x1a42b687350e46)) (q (w 0x1a64135806d0792 0x1b62508c6f0d26 0x5140948a710a45 0x82c0f586a1050e) (w 0xbdc17a837b06fa 0x2203ac33f01aa 0x1ec02240778002 0xcfc25c82830112)))))))) (q (q (q (q (q (q (q (w 0x1c140d081ed01aa 0x1d9c3b887830e62 0xacc57681850856 0x254c00f8d95132a) (w 0x28144168b5f1b46 0x214442b884f02be 0x2e4c35689b5102e 0x2445b896b1bba)) (q (w 0x36b445940459172 0x1e2403b804480f3 0x1e2429b8b3a808b 0x2400088bd0012) (w 0x674548801480f7 0x14e46a64015853e 0x18ec0d583af02a2 0x1eec00a89a50b82))) (q (q (w 0x281414f819d0e0a 0x2164407884f12a6 0x12ac20b885b0e36 0x1ab442887a10972) (w 0x54c4a08748802b 0xa6c00a407d8296 0x28f428b8598802b 0x64457807f8942)) (q (w 0x63c03e80151156 0x289451182470cbe 0x25fc03784f70782 0x105c42c880f10ae) (w 0x12c445984b9116e 0x1dc35688510f42 0x563c4896b0012 0x667a78ecd0df5)))) (q (q (q (w 0x1cc403ec1ab155d 0x52c0a88dd70107 0x60a042c07f093a 0x250463d8731001e) (w 0x197c511814b02a2 0x64455400f944a 0x197c3298a231282 0x1ab442b897f144a)) (q (w 0x6645b800900ee 0x3c5415086490501 0x4d4456873b130e 0x13e400780190ada) (w 0x2144578f4f0072 0x289412386530cbe 0x281442d88b712d6 0x25fc3e88b5f10a2))) (q (q (w 0x1ab442c880f10ae 0x12e4022800900ee 0x22cc03d84ab1162 0x22aa007c7890962) (w 0x54c151887f011e 0x22cc036807f0b92 0x3dcc45740198962 0x3c1e084f70032)) (q (w 0x12c445888b3002a 0x1e243d084170956 0x2d7c42888b712d6 0x213c4a988570fa2) (w 0x1dc3568859101e 0x14cc292400f8012 0xf3c4598f731162 0x216440788b70f12))))) (q (q (q (q (w 0xf0400480770d5a 0x7bc0a58082802b 0x662508a3d00d2 0x205a034cd5b00f9) (w 0x1a4139868d0f96 0x1cc419c876902ae 0x642b686fb0862 0x1b4329865f0cc2)) (q (w 0x2d7c45b896b0f12 0x216440788570fa2 0x1dc356885b0e36 0x3012034c00f0012) (w 0x115c2c9806d8a72 0x1d9c398814b0ada 0x205c2de8163030a 0x21644078851140a))) (q (q (w 0x9ac13880090d5a 0x15b42cb407d84e6 0x1ab442c880f0f12 0x11a03fc00900ee) (w 0x1dac1418941070e 0x59c03f87351be2 0x1a4402e89b5144a 0x9cc03e863b0d1a)) (q (w 0x25ac3c4827104d6 0x25fc4288a05116e 0x2403b86ad10ae 0x7544584047801e) (w 0x14e408286e32166 0xc6c45687a517fe 0xe041c1833905ce 0x271403d86c90f12)))) (q (q (q (w 0x1ab442d871b10a2 0x3c13e800900ee 0x11431e863b0c52 0x163c2c682ea80bb) (w 0x10c433386990656 0x52c0a886a1127a 0x544393872d0f4e 0x1e2431d863d00ba)) (q (w 0x1ec36488b712d6 0x25fc5af88510f22 0x1ab442d871b10ae 0x11c007800900ee) (w 0x146c3d1848e80bb 0x52c2c7858d127a 0x1564458407f88a2 0xf44a590b308e2))) (q (q (w 0x3d429c81050056 0x1e945ff83110626 0xce4173831b115a 0x1fc1c08383129a) (w 0x1a6c1d0849508a2 0x17440b8da30b7a 0x22dc4b58789008e 0x281403d86c90bf6)) (q (w 0x2d7c4288791138a 0x1ab442d871b10ae 0x9f4022800900ee 0x2892007c00f0d42) (w 0x22bc007865f002a 0x1ab442b897f00d2 0x3e00488b700ee 0x9f4007896d1725)))))) (q (q (q (q (q (w 0x146c22d806c802b 0x1a4c0b1827108fe 0x5440b869b1712 0x215c502879116be) (w 0x2400086ad10a2 0x1e242b486a10d3e 0xfa449f40158932 0xbbc290403d874e)) (q (w 0x1e44350869f0c0e 0x9741d74045905a 0x1439a87bf00ea 0x11421584250e1a) (w 0x1e443c78287007a 0x1c6c42c880f1bc2 0xf5a002c6ad10b6 0x165428e807d025a))) (q (q (w 0x1a7c0a5856d129a 0x1c6c42c880f0d42 0x11600486ad10b6 0x11e250806b1a31) (w 0x148402ec42507ee 0x1a84021803f2166 0x7b201fc791138a 0x17428d86070432)) (q (w 0x1ef43c2803f007a 0x140228735127a 0x378441687910d42 0x281434f85bf02c6) (w 0x216c38d8859101e 0x1ab442b8b5f051e 0xba409340058012 0x24f43c1827303da)))) (q (q (q (w 0x8343938725180a 0x33b403c403d82c6 0x146400c88af0082 0x14cc458803d0c0e) (w 0x1429885350a72 0x2914407871b051e 0x216442d83a116be 0x37842df8857109e)) (q (w 0x1a7c0048b930d5a 0x1e244168a051172 0x24000800f0b8a 0x9f43534005802a) (w 0x19c42880050b5e 0x1600780090002 0x385200acb71001d 0xdd441386710492))) (q (q (w 0x2d7c3728dad078e 0x1c6c4278a4510ae 0x7bc3c48c7910b6 0x52c42985310942) (w 0x1ad442c880f147a 0x24d40bc80608033 0x13f42d284d30c42 0x644598ceb0d4e)) (q (w 0x14cc0a988b110fe 0x1e244298a3d0a62 0x19cc2d785fb0b8a 0x1ad442c880f001e) (w 0x5400880090002 0x1b8c7d48d528033 0x9ac338403d8c42 0x215c5af8d191562))))) (q (q (q (q (w 0x13341fc403f8d6a 0x19cc353803d0a62 0xf600785af1f52 0x18a401e8aeb1161) (w 0x15a42b78bdf007e 0x5400880190ada 0x214442c89c5101e 0x1e2437285fb0d6a)) (q (w 0xfd4000800f0b8a 0x1c9c0cb40118012 0x18c4317815103f6 0x16640398dd4802b) (w 0x65445e84a1002a 0x2164407885716be 0x2435a885b0e36 0x1c200ac5690ada))) (q (q (w 0xe8c1ea40198a6a 0x4c212845d07fa 0x1f1400c8b53008e 0x8f4147871f0e6a) (w 0x159c00a8d191eca 0x2d7c250856d0ad2 0x216440788570fa2 0x2ac200ac0090d6a)) (q (w 0x18ac01ec1d30cb2 0x203c00a8c7903de 0x215c42c89f916be 0x17143c484a10d6a) (w 0x22e40048001001e 0x4c55a40158022 0x1cd438f8b530f8a 0x3d94147823d0032)))) (q (q (q (w 0x15a42b384a11a32 0x31f400785c50ada 0x2d7c00888b9000a 0x216440788570fa2) (w 0x18a400086af10a2 0x4e0048789002a 0x31e425081ef0079 0x27e45af880f0026)) (q (w 0x4357885710b2 0x1e2400888b90012 0x381a008c0150c52 0x178c459884f0782) (w 0x16bc3398f6700ce 0x22bc00480010f12 0x22c2009c00f0022 0x21443d084ab16fe))) (q (q (w 0x1e247b38c5100ce 0x22bc00280090002 0x1c3a00ac00f0022 0x12c435788510026) (w 0x43c480151166 0x296a009c0050012 0x1bc04682a3021a 0x2ac280840109ea)) (q (w 0x561f08c091156 0x254c2f880050ade 0x2400086ad109e 0x3c00888af0026) (w 0x17c400280148033 0x4356884f12a6 0x4445780130012 0x4040854015801e))))))) (q (q (q (q (q (q (w 0xec5f281510a72 0xf4c3e187090e4e 0x36b46cf8499093e 0x6ac55f87388077) (w 0xec0f78b8918de 0x6042bf8dad0962 0x370c0c78dab1a7a 0x36b41e08dc91172)) (q (w 0x6400a88b30962 0x2d7c3bf8a45101e 0x214442b884f10b2 0x4c2f886ad112a) (w 0x40028011115e 0x3c2e280090f12 0x3e28389fe800b 0x462d985b100c1))) (q (q (w 0xca009c423002d 0x2afc36640158482 0x37341e2812f0906 0x199438940198962) (w 0xee02680168067 0x8c400b8bb700b1 0x1b7a01ec6dd0dc2 0x1b8201fc6dd1e1a)) (q (w 0xd1c39040418052 0x41d2021c907118e 0x213c4df80430af6 0x36c47e040438d6a) (w 0x388c46b40459b42 0x1164e48045120e 0x1e0038043117d 0x162023cbbd0f31)))) (q (q (q (w 0x94150404d84d2 0xa8202ec36b084e 0x17408c832d1cc2 0x5a02ec4d504d2) (w 0x270c455406199fa 0x33ec02f40679fc6 0x17e08c811109b2 0x64a008c0111709)) (q (w 0x1abc42789bf0af6 0x46406340699816 0x134c36e80471296 0x11e00e802909aa) (w 0x1ae1348e4b0a91 0x2d92003cb85000d 0x9e0118027006a 0x1ac26b8dfb000e))) (q (q (w 0x3c5401f85c3044a 0x13c00e8029117e 0x11c2ac855b03aa 0x7603488b2800f) (w 0x8c45680350d61 0x13c003801d006b 0x1e45f80470a62 0x3b4a00ec0290079)) (q (w 0x740218e3b0022 0x4357884f137e 0x13642e18007117e 0x1c1a003c029047e) (w 0x10c4e782250512 0x13c0ea84c1137e 0x43578007109e 0x22fc01f85c3004e))))) (q (q (q (q (w 0x402240078052 0x1dcc19182028023 0x7f432989bf0ff2 0x1abc52e8a07109e) (w 0xdd200ec8bf0002 0xa5c5af880f0a6a 0x12841f6887710f2 0x6c4568341184a)) (q (w 0x2c1c9801d0046 0x33ec1dc8dfb0a56 0x17c08c811109b2 0x8c4314894b01ea) (w 0x27bc06386dd175a 0x2e0038029117e 0x1dca008c011004d 0x194c3738efb0b5e))) (q (q (w 0x44e48e3b139e 0x440638223006a 0x14c402781d50ab6 0x22fc01480070016) (w 0x2e3b78a5c800f 0x213c4df856f0325 0x13f413490948023 0x13c0308059002e)) (q (w 0x762b5801b800e 0xce400581b52045 0x213c4df86e90dda 0x1c00e80010d5e) (w 0xa42e140078012 0x1e45f80070017 0x1abc42789bf0325 0x6c00ec0010ad6)))) (q (q (q (w 0x1e45f8009000e 0x136200dc04f0081 0x3c541da800f009a 0x10200dc04f0036) (w 0x1a007c00f1e2a 0x10ac07e401b8036 0x19ac25880190006 0x1b9c45988b903ae)) (q (w 0x21443c882e50492 0x1abc4278a45137e 0x26fc4e78e3b0016 0x1c1fa86af109e) (w 0x2ee2001c01b0002 0x15f44d5400b96fe 0x16e4289854c8033 0x5ec15080250032))) (q (q (w 0x2c1448b850622 0x2e01c8f1509f2 0x2c133800f00b9 0x273c37483390ca6) (w 0xc01c8f1509f2 0x272400d856b000e 0xe45f80090002 0x2e00086af0022)) (q (w 0x1647cf816f04d1 0x13c27c84d50006 0xc00e80070016 0xe00288bf0012) (w 0x199c6ad80650f49 0x3a12003c34904d6 0x1cc439381ab075a 0xf845fb400b927a)))))) (q (q (q (q (q (w 0xb8c0b08014801f 0x180c6aa87211c82 0x314445c8fe315a6 0x2d7c428882d117e) (w 0x1abc42789bf10ae 0x465c9800105ca 0x15ac016875d0101 0x1e8c32b8ae116b6)) (q (w 0x4720878d127a 0x22fc41688b91aaa 0x464a8801114be 0x2200ac0031161) (w 0x150460b40118022 0x25da00ccc970e4a 0x2a4c2cb401b871e 0x352200ec63b0d16))) (q (q (w 0x1da43bb8c150346 0x1eb41388033005e 0x198c2508f65155e 0x22aa011c2c70cca) (w 0x1662012c8bf08f2 0xcc013ca931926 0x18f431d868b0f5a 0x13bc28080aa8053)) (q (w 0x194c45783e11512 0x16bc2e281e90046 0x8e1638347140a 0x18ec3468a930701) (w 0xd1c16380230c7a 0x4445586650cc6 0x254c407871b117e 0x216442d802516be)))) (q (q (q (w 0x1aac4288857109e 0x18c00d84828047 0x22cc01084a919be 0x1cc438880190f92) (w 0x199433186ed0696 0x213c5228a0513f2 0x203c428856f192e 0x7200dc6ab10b2)) (q (w 0x198c2b7801b0c7a 0x1aac42c880f0cca 0x81c6ad401b8b8a 0xeb445787270352) (w 0x766498bf30756 0x74138881d0909 0x1c6c2bb86e70066 0x76355885110b6))) (q (q (w 0x6a40078db71129 0x6401081d3115e 0x325c376834b0e62 0x198c32985af003a) (w 0x215c3bf89f90cca 0xa43558859101e 0x216440786650cc6 0x8c000801b0d56)) (q (w 0x3e00a8011117e 0x462ba84990f51 0x325c1a583491995 0x2164407856f0dde) (w 0x1aac42b8b5f188e 0x22fc35589f90022 0x6600780150023 0x2e3a00dc76f0dd5))))) (q (q (q (q (w 0x16c39989a10432 0xc403780a900ae 0x3a6c05e887f195a 0x28143758349127a) (w 0x1c6c42c875310a2 0x2d7c623800110b6 0x15dc2ba86ab10ae 0xd2424c8cca803b)) (q (w 0x1bbc3d48c970696 0x311c00d801d0043 0x21644fc8b5f101e 0x22fc00186ab10ae) (w 0x254400c800f002a 0x5645f8cc3001f 0x9c3e484a1020d 0x1c005893d0e22))) (q (q (w 0x25ac4da8a27003e 0x2164407897f116e 0x2144502885b0e36 0x311c42789bf16b6) (w 0x15d4356885716be 0x4426e80210aee 0x215c5af89f9188e 0x2164407884f137e)) (q (w 0x400a88b10d5a 0x1b2400188bf001e 0x202001c0050012 0x14401b40078026) (w 0x2de2005c03b00b2 0x3e49e803308f6 0x1e34008c5810e4e 0x275c45e853f1b6a)))) (q (q (q (w 0x26fc42b8b5f10a2 0x22e2009c003109e 0x4c76b80070bfe 0x275c41686cf0212) (w 0x2cec356853110a2 0xc45f88bd0c72 0x2e242c48a48800f 0x2d7c4df86391676)) (q (w 0x22543568857109e 0x1c45588bf117a 0x1b9c63040138006 0x10bc276829f0546) (w 0x1cd43d189a10eea 0x1a7c2d08131001e 0x383c40b86950d3a 0x281431c82170426))) (q (q (w 0x215c5af88510f22 0x213c4df8e2712a6 0x4459d853f0d5a 0x215c5af81910a7e) (w 0x42442789bf1c4e 0x1ab442889d70d9e 0xaa007cb3b0c72 0x14c02a800d0c9a)) (q (w 0x16400580490096 0x1bac2d78653002e 0x3c1a380671dae 0x213c4eb89bf0d9e) (w 0x2cec356853110a2 0x22ac00981bd0c72 0xc45e88bf000e 0x85c2df4007800a))))))))) (q (q (w 0x7c2005c6450d9e 0x22f40058e410652 0x21444eb8a050b3a 0x213c4df885712fe) (w 0x22dc45f80030d5a 0x40048005000e 0x12 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h105 h111 h114 h120 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u56 := (R (R (R Z4059 u26 26) u90 90) u120 120)
  have good : Claims4 f s2264998 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z1827,(R Z2721 u61 61)⟩,⟨⟨Z493,Z4017,Z493,Z493⟩,(R u57 Z1231 57),(R u7 Z1976 7),(R Z2853 u120 120)⟩,⟨⟨(R u6 Z647 6),Z4122,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2258,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u50 Z849 50),(R (R u32 Z1612 32) u64 64),Z2398,Z3515⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3784,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1851,(R Z2748 u125 125)⟩,⟨⟨(R Z526 u67 67),Z4039,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1345 u59 59),(R u56 (R u48 Z2028 48) 56),(R u57 Z2928 57)⟩,⟨⟨Z686,Z4159,Z686,Z686⟩,(R u32 Z1485 32),(R Z2301 u61 61),Z3352⟩,⟨(R Z919 u3 3),Z1693,(R u57 (R u50 Z2496 50) 57),Z3591⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3832,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1892,(R u56 Z2768 56)⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1375,Z2135,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z735 u111 111),(R u32 Z1538 32),(R u48 Z2340 48),Z3412⟩,⟨Z953,Z1746,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3642⟩⟩,⟨⟨⟨Z451,Z3873,Z451,Z451⟩,Z1158,(R u70 Z1938 70),(R u56 Z2813 56)⟩,⟨⟨Z612,Z4088,Z612,Z612⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z798 1),Z1578,(R Z2378 u112 112),Z3456⟩,⟨Z1002,Z1780,Z2639,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1834,(R Z2726 u61 61)⟩,⟨⟨Z504,Z4022,Z504,Z504⟩,(R u121 Z1255 121),(R u71 Z1991 71),(R Z2857 u120 120)⟩,⟨⟨(R u6 Z653 6),Z4129,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,Z2265,Z3319⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u1 Z1647 1),(R u48 Z2437 48),Z3522⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3792,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),Z1866,Z2753⟩,⟨⟨(R Z550 u44 44),Z4047,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1350,(R u57 Z2067 57),Z3052⟩,⟨⟨(R u7 Z695 7),Z4166,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3375⟩,⟨Z929,(R u50 Z1705 50),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3839,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1905,Z2788⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,Z1383,(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨(R u48 Z746 48),(R u32 Z1543 32),(R u48 Z2345 48),Z3427⟩,⟨(R Z977 u52 52),Z1752,Z2613,Z3651⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3877,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u56 Z1170 56),(R u70 Z1946 70),Z2818⟩,⟨⟨Z619,Z4104,Z619,Z619⟩,Z1433,(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z809 1),(R Z1583 u96 96),(R u48 Z2384 48),Z3489⟩,⟨Z1019,Z1789,(R Z2645 u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨Z161,Z3763,Z161,Z161⟩,(R u6 Z1069 6),Z1840,Z2732⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,(R u121 Z1261 121),(R u71 Z2003 71),(R u56 Z2875 56)⟩,⟨⟨(R u70 Z667 70),Z4135,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R Z2274 u112 112),Z3328⟩,⟨Z900,Z1661,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3540⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R Z1876 u5 5),(R u56 Z2757 56)⟩,⟨⟨Z557,(R (R Z4052 u26 26) u90 90),Z557,Z557⟩,Z1359,(R u57 Z2076 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u7 Z704 7),(R (R Z1528 u90 90) u96 96),Z2329,Z3382⟩,⟨Z937,Z1721,(R u121 Z2528 121),Z3617⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3859,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,(R u32 Z1393 32),Z2161,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1550,Z2361,Z3436⟩,⟨Z986,(R Z1768 u3 3),(R (R Z2619 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨Z477,Z3881,Z477,Z477⟩,(R u56 (R u32 Z1178 32) 56),Z1952,Z2832⟩,⟨⟨(R Z628 u69 69),Z4111,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1449,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z828 65),(R u32 Z1590 32),(R u48 Z2388 48),Z3498⟩,⟨Z1032,(R Z1797 u67 67),Z2683,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3778,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1847,Z2739⟩,⟨⟨(R Z521 u67 67),Z4034,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1336,(R u56 (R u48 Z2019 48) 56),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4153,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),Z2278,Z3337⟩,⟨Z907,(R u65 Z1679 65),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3577⟩⟩,⟨⟨⟨Z368,Z3828,Z368,Z368⟩,(R u7 Z1116 7),Z1884,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨Z567,(R (R Z4058 u26 26) u90 90),Z567,Z567⟩,(R Z1371 u123 123),(R u57 Z2083 57),Z3096⟩,⟨(R u71 Z720 71),Z1534,(R u48 Z2333 48),Z3388⟩,⟨(R Z947 u67 67),(R (R Z1742 u66 66) u114 114),(R Z2537 u114 114),Z3629⟩⟩,⟨⟨⟨Z428,Z3863,Z428,Z428⟩,(R u71 Z1152 71),(R u6 Z1924 6),(R u56 Z2809 56)⟩,⟨⟨(R Z601 u5 5),Z4081,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,(R (R Z2168 u105 105) u122 122),Z3199⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1572,Z2372,Z3443⟩,⟨Z998,Z1774,Z2626,Z3663⟩⟩,⟨⟨⟨Z484,Z3885,Z484,Z484⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u7 Z1967 7),Z2846⟩,⟨⟨(R u6 Z638 6),Z4117,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),Z2251,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u65 Z835 65),(R u32 Z1604 32),Z2393,Z3506⟩,⟨Z1039,Z1803,(R (R Z2696 u114 114) u120 120),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),Z1828,(R Z2722 u61 61)⟩,⟨⟨(R Z495 u3 3),Z4018,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1232 57),(R u7 Z1977 7),(R Z2854 u120 120)⟩,⟨⟨(R u6 Z648 6),Z4123,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1459,Z2259,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R u50 Z858 50),(R (R u32 Z1613 32) u64 64),Z2399,Z3517⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3786,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),Z1852,(R Z2750 u125 125)⟩,⟨⟨Z527,Z4042,Z527,Z527⟩,(R Z1346 u59 59),Z2038,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z688 7),Z4160,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,(R Z2302 u61 61),Z3353⟩,⟨(R Z921 u3 3),Z1694,(R u57 (R u50 Z2497 50) 57),Z3596⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3833,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1126 7),Z1895,(R u50 Z2770 50)⟩,⟨⟨Z576,Z4065,Z576,Z576⟩,(R u32 Z1380 32),(R (R Z2138 u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨Z739,(R u32 Z1539 32),(R u48 Z2341 48),Z3415⟩,⟨Z954,Z1748,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨Z454,Z3874,Z454,Z454⟩,Z1163,(R u70 Z1940 70),(R u56 Z2814 56)⟩,⟨⟨Z613,Z4089,Z613,Z613⟩,(R (R Z1427 u90 90) u96 96),(R Z2192 u44 44),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z800 1),Z1579,(R Z2379 u112 112),Z3465⟩,⟨Z1003,Z1783,(R Z2641 u123 123),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),Z1835,Z2727⟩,⟨⟨Z506,Z4023,Z506,Z506⟩,(R u121 Z1257 121),(R u71 Z1994 71),(R u56 Z2862 56)⟩,⟨⟨Z656,Z4130,Z656,Z656⟩,Z1466,Z2269,Z3320⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u1 Z1653 1),(R u48 Z2439 48),Z3524⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3801,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),Z1869,(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R Z552 u44 44),(R (R Z4048 u26 26) u90 90),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1353,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4167,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1506 u26 26),(R (R Z2326 u111 111) u125 125),Z3376⟩,⟨Z931,(R u50 Z1707 50),(R u57 Z2505 57),Z3614⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3840,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1132,(R u6 Z1909 6),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z580,Z4071,Z580,Z580⟩,Z1384,Z2154,Z3178⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1544 32),Z2346,Z3432⟩,⟨Z981,Z1754,(R (R Z2615 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3878,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1949 70),Z2820⟩,⟨⟨Z622,Z4107,Z622,Z622⟩,Z1434,(R Z2196 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z821 65),(R Z1584 u96 96),(R u48 Z2385 48),Z3491⟩,⟨Z1022,(R Z1794 u67 67),(R Z2646 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3764,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),Z1841,Z2733⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,(R Z1263 u90 90),(R Z2005 u111 111),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4137,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R Z2275 u112 112),Z3331⟩,⟨Z902,(R u65 Z1670 65),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3572⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3825,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1880,(R u50 Z2758 50)⟩,⟨⟨Z561,(R (R Z4053 u26 26) u90 90),Z561,Z561⟩,Z1360,(R u57 Z2078 57),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨(R u7 Z706 7),(R (R Z1529 u90 90) u96 96),(R u48 Z2330 48),Z3384⟩,⟨Z939,Z1724,(R u121 Z2529 121),Z3618⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3860,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2806⟩,⟨⟨Z592,Z4078,Z592,Z592⟩,(R u32 Z1394 32),(R (R Z2164 u105 105) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1552,Z2362,Z3437⟩,⟨Z991,(R Z1769 u3 3),Z2621,Z3658⟩⟩,⟨⟨⟨Z478,Z3882,Z478,Z478⟩,(R u56 (R u32 Z1181 32) 56),Z1958,Z2843⟩,⟨⟨(R Z631 u69 69),Z4112,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1450 u61 61),(R (R Z2220 u105 105) u123 123),Z3246⟩,⟨(R u65 Z830 65),(R u32 Z1595 32),(R u48 Z2389 48),Z3500⟩,⟨Z1034,(R Z1798 u67 67),Z2693,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3780,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1848,Z2742⟩,⟨⟨(R Z522 u67 67),Z4036,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1339,(R u48 Z2022 48),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4155,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R Z2297 u61 61),Z3339⟩,⟨Z911,(R u65 Z1682 65),Z2488,Z3578⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3829,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),Z1886,(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z568,(R (R Z4060 u26 26) u90 90),Z568,Z568⟩,(R Z1372 u123 123),Z2117,Z3097⟩,⟨(R u71 Z723 71),(R u32 Z1535 32),Z2335,Z3390⟩,⟨(R Z950 u67 67),(R (R Z1743 u66 66) u114 114),(R u50 Z2560 50),Z3632⟩⟩,⟨⟨⟨Z434,Z3864,Z434,Z434⟩,(R u71 Z1153 71),(R u6 Z1925 6),(R u56 Z2810 56)⟩,⟨⟨(R Z602 u5 5),Z4084,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1411,(R Z2169 u122 122),Z3200⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1573,Z2374,Z3445⟩,⟨Z999,Z1775,Z2627,Z3665⟩⟩,⟨⟨⟨Z486,Z3886,Z486,Z486⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u7 Z1968 7),Z2847⟩,⟨⟨(R u6 Z641 6),Z4118,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),Z2252,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u65 Z837 65),(R (R u32 Z1609 32) u64 64),Z2394,Z3508⟩,⟨Z1041,(R (R Z1820 u44 44) u52 52),Z2700,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3757,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1053 u69 69),Z1829,(R Z2724 u61 61)⟩,⟨⟨Z501,Z4020,Z501,Z501⟩,(R u57 Z1234 57),(R u7 Z1978 7),(R Z2855 u120 120)⟩,⟨⟨(R u6 Z650 6),Z4126,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2263,Z3317⟩,⟨(R (R Z866 u2 2) u26 26),Z1640,Z2401,Z3519⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1860,(R Z2751 u125 125)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,(R Z1347 u59 59),(R (R (R Z2061 u72 72) u112 112) u120 120),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z691 7),Z4161,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,Z2311,Z3372⟩,⟨Z926,Z1698,(R u57 Z2499 57),Z3602⟩⟩,⟨⟨⟨Z391,Z3835,Z391,Z391⟩,(R u7 Z1127 7),(R Z1900 u69 69),(R u50 Z2771 50)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,(R u32 Z1381 32),(R (R Z2140 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u32 Z742 32),(R u32 Z1540 32),(R u48 Z2342 48),Z3417⟩,⟨(R Z973 u52 52),Z1749,Z2594,Z3645⟩⟩,⟨⟨⟨Z460,Z3875,Z460,Z460⟩,Z1164,(R u70 Z1941 70),(R u56 Z2815 56)⟩,⟨⟨Z616,Z4102,Z616,Z616⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨(R u1 Z804 1),(R Z1581 u96 96),(R Z2381 u112 112),Z3467⟩,⟨Z1004,Z1784,(R Z2642 u123 123),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3761,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1063 6),Z1837,Z2729⟩,⟨⟨Z507,Z4026,Z507,Z507⟩,(R u121 Z1258 121),(R u71 Z1997 71),(R u56 Z2863 56)⟩,⟨⟨(R u70 Z661 70),Z4131,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R Z2271 u112 112),Z3321⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u1 Z1655 1),(R u48 Z2444 48),Z3525⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3803,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R Z1874 u5 5),(R u56 Z2755 56)⟩,⟨⟨(R Z553 u44 44),(R (R Z4049 u26 26) u90 90),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1354,(R u57 Z2072 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z700 7),Z1516,(R (R Z2327 u105 105) u125 125),Z3378⟩,⟨Z933,(R u50 Z1710 50),(R u57 Z2506 57),Z3615⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u6 Z1912 6),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z583,Z4072,Z583,Z583⟩,Z1385,Z2156,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u32 Z751 32),Z1547,Z2348,Z3433⟩,⟨Z984,Z1760,(R (R Z2616 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3879,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u32 Z1174 32),(R u70 Z1950 70),Z2823⟩,⟨⟨Z625,Z4108,Z625,Z625⟩,Z1440,Z2205,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z824 65),(R Z1585 u96 96),(R u48 Z2386 48),Z3495⟩,⟨(R Z1025 u5 5),(R Z1795 u67 67),Z2681,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3775,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),Z1843,Z2736⟩,⟨⟨Z516,(R (R Z4032 u26 26) u90 90),Z516,Z516⟩,Z1322,Z2011,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4138,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2276,Z3333⟩,⟨Z903,(R u65 Z1673 65),(R (R u48 Z2459 48) u64 64),Z3574⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3826,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1881,(R u50 Z2759 50)⟩,⟨⟨Z562,(R (R Z4054 u26 26) u90 90),Z562,Z562⟩,Z1365,(R u57 Z2080 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z709,(R (R Z1530 u90 90) u96 96),(R u48 Z2331 48),Z3385⟩,⟨Z942,Z1730,(R u121 Z2531 121),Z3619⟩⟩,⟨⟨⟨Z421,Z3861,Z421,Z421⟩,(R u71 Z1148 71),(R u6 Z1921 6),(R u56 Z2807 56)⟩,⟨⟨Z596,Z4079,Z596,Z596⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨Z766,Z1553,Z2363,Z3439⟩,⟨Z992,(R Z1772 u3 3),Z2623,Z3660⟩⟩,⟨⟨⟨Z480,Z3883,Z480,Z480⟩,Z1190,(R u7 Z1962 7),Z2844⟩,⟨⟨Z633,Z4113,Z633,Z633⟩,(R Z1451 u61 61),(R (R Z2221 u111 111) u123 123),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u65 Z832 65),(R u32 Z1599 32),(R u48 Z2390 48),Z3501⟩,⟨Z1035,Z1799,(R (R Z2694 u114 114) u120 120),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3782,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1079,Z1849,Z2745⟩,⟨⟨(R Z524 u67 67),Z4037,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1343,(R u56 Z2023 56),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z679 70),Z4156,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),(R Z2299 u61 61),Z3341⟩,⟨Z913,(R u65 Z1685 65),(R u57 (R u50 Z2490 50) 57),Z3579⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3830,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),Z1889,(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z569,(R (R Z4061 u26 26) u90 90),Z569,Z569⟩,(R Z1373 u123 123),Z2122,Z3098⟩,⟨(R u71 Z726 71),(R u32 Z1536 32),Z2336,Z3403⟩,⟨Z951,(R (R Z1744 u66 66) u114 114),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3866,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u71 Z1155 71),Z1926,(R u56 Z2811 56)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,Z1421,Z2170,(R (R Z3205 u122 122) u125 125)⟩,⟨Z792,Z1575,(R Z2376 u112 112),Z3446⟩,⟨Z1000,Z1777,Z2630,Z3666⟩⟩,⟨⟨⟨Z487,Z4015,Z487,Z487⟩,Z1216,(R u7 Z1971 7),Z2849⟩,⟨⟨(R u6 Z642 6),Z4120,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1455,Z2253,Z3291⟩,⟨Z840,(R (R u32 Z1610 32) u64 64),Z2395,Z3510⟩,⟨Z1043,(R (R Z1824 u44 44) u52 52),Z2703,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),Z1833,(R Z2725 u61 61)⟩,⟨⟨Z503,Z4021,Z503,Z503⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R Z2856 u120 120)⟩,⟨⟨(R u6 Z651 6),Z4127,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2264,Z3318⟩,⟨Z872,(R u1 Z1644 1),Z2408,Z3521⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1864,(R Z2752 u125 125)⟩,⟨⟨(R Z549 u44 44),Z4046,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1348 u59 59),(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4165,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1496 32),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3373⟩,⟨Z928,(R u50 Z1701 50),(R u57 Z2502 57),Z3603⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3837,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R Z1901 u69 69),Z2787⟩,⟨⟨Z578,Z4067,Z578,Z578⟩,(R u32 Z1382 32),(R (R Z2141 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨(R u32 Z745 32),(R u32 Z1541 32),(R u48 Z2343 48),Z3425⟩,⟨(R Z976 u52 52),Z1751,Z2610,Z3649⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3876,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u32 Z1168 32),(R u70 Z1944 70),Z2817⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1429,(R (R Z2194 u44 44) u59 59),Z3231⟩,⟨(R u1 Z806 1),(R Z1582 u96 96),(R u48 Z2383 48),Z3488⟩,⟨Z1013,Z1786,(R Z2644 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨Z141,Z3762,Z141,Z141⟩,(R u6 Z1067 6),Z1839,Z2730⟩,⟨⟨Z510,Z4027,Z510,Z510⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u56 Z2869 56)⟩,⟨⟨(R u70 Z664 70),Z4134,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R Z2272 u112 112),Z3327⟩,⟨Z898,(R u1 Z1656 1),(R u48 Z2450 48),Z3531⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3806,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),(R Z1875 u5 5),(R u56 Z2756 56)⟩,⟨⟨Z556,(R (R Z4051 u26 26) u90 90),Z556,Z556⟩,Z1356,(R u57 Z2074 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z703 7),Z1517,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3380⟩,⟨Z935,(R Z1715 u2 2),(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3858,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R u6 Z1915 6),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z586,Z4075,Z586,Z586⟩,(R u32 Z1392 32),Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u48 Z752 48),Z1549,Z2360,Z3434⟩,⟨Z985,Z1763,(R (R Z2618 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨Z474,Z3880,Z474,Z474⟩,(R u56 Z1176 56),(R u70 Z1951 70),Z2824⟩,⟨⟨(R Z627 u69 69),Z4110,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1445,(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z826 65),(R u32 Z1589 32),(R u48 Z2387 48),Z3496⟩,⟨(R Z1027 u5 5),(R Z1796 u67 67),Z2682,Z3716⟩⟩⟩,⟨⟨⟨⟨Z187,Z3776,Z187,Z187⟩,(R u6 Z1074 6),Z1846,Z2738⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,Z1330,(R u48 Z2016 48),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4139,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1479 u125 125),Z2277,Z3335⟩,⟨Z905,(R u65 Z1676 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3575⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3827,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1113 7),Z1883,(R u50 Z2760 50)⟩,⟨⟨Z563,(R (R Z4057 u26 26) u90 90),Z563,Z563⟩,(R Z1370 u123 123),(R u57 Z2081 57),Z3095⟩,⟨(R u71 Z714 71),(R (R Z1533 u90 90) u96 96),(R u48 Z2332 48),Z3386⟩,⟨(R Z945 u67 67),(R Z1741 u66 66),(R u121 Z2532 121),Z3620⟩⟩,⟨⟨⟨Z425,Z3862,Z425,Z425⟩,(R u71 Z1150 71),(R u6 Z1923 6),(R u56 Z2808 56)⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,Z1409,(R (R Z2167 u105 105) u122 122),Z3198⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1571,Z2365,Z3441⟩,⟨Z994,Z1773,Z2624,Z3661⟩⟩,⟨⟨⟨Z481,Z3884,Z481,Z481⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u7 Z1965 7),Z2845⟩,⟨⟨(R u6 Z635 6),Z4114,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1452 u61 61),(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z834 65),(R u32 Z1601 32),(R u48 Z2392 48),Z3505⟩,⟨Z1037,Z1800,(R (R Z2695 u114 114) u120 120),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3783,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1850,(R Z2747 u125 125)⟩,⟨⟨(R Z525 u67 67),Z4038,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1344 u59 59),(R u56 (R u48 Z2025 48) 56),(R u57 Z2927 57)⟩,⟨⟨Z682,Z4157,Z682,Z682⟩,(R u32 Z1484 32),(R Z2300 u61 61),Z3351⟩,⟨Z916,(R Z1687 u105 105),(R u57 (R u50 Z2493 50) 57),Z3589⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3831,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),Z1890,(R u56 Z2767 56)⟩,⟨⟨Z574,(R (R Z4062 u26 26) u90 90),Z574,Z574⟩,(R Z1374 u123 123),Z2126,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u71 Z729 71),(R u32 Z1537 32),Z2337,Z3410⟩,⟨Z952,(R (R Z1745 u66 66) u114 114),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3868,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R u56 Z2812 56)⟩,⟨⟨Z610,Z4087,Z610,Z610⟩,(R (R Z1422 u90 90) u96 96),Z2181,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z795 1),Z1576,(R Z2377 u112 112),Z3452⟩,⟨Z1001,Z1778,Z2636,Z3670⟩⟩,⟨⟨⟨Z490,(R (R Z4016 u26 26) u90 90),Z490,Z490⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z2850⟩,⟨⟨(R u6 Z644 6),Z4121,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,Z2257,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z845,(R (R u32 Z1611 32) u64 64),Z2396,Z3512⟩,⟨Z1045,(R (R Z1825 u44 44) u52 52),Z2712,Z3737⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
