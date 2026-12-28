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
private def s2264998 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (lf 11879686309) (lf 981897982156300482) (lf 13503584176538449985582)) (node (node (lf 100615985504407) (lf 136353804124246) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 121510599237829) (lf 141304224653533)) (node (lf 14832345237) (lf 4228341815) (lf 121510733455565) (lf 3195173)) (node (lf 100616656707747) (lf 56630687899719) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 630813) (lf 139649252048936) (lf 630813) (lf 630813)) (lf 7449600047) (lf 15906480331) (lf 16040960233)) (node (lf 10330428900450345598996) (lf 101717107875993) (lf 12617996332616565440534) (lf 141304359002361)) (node (lf 10671579287) (lf 140200551833775) (lf 6376054815) (lf 3408183)) (node (lf 26940786663433) (lf 1035941177416278210) (lf 136904835670185) (lf 3359083))) (node (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (lf 1369121227842879528) (lf 7449731143) (lf 1153052362329948336)) (node (lf 50031738724379) (lf 11584834533905444192282) (lf 1117012018962530504) (lf 3547567)) (node (lf 2885984291) (lf 1441184869865881632) (lf 1585318752055590944) (lf 3490115)) (node (lf 1400875) (lf 128107668906183) (lf 129207851638955) (lf 3252619))) (node (node (node (lf 117108525670547) (lf 119860189937736) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 114912791199944) (lf 141303956185305)) (node (lf 1286173) (lf 1548349) (lf 14698496154) (lf 3326223)) (node (lf 3020234789) (lf 46734412128323) (lf 15772442787) (lf 3391829)) (node (lf 1417261) (lf 58829979623499) (lf 15906726093) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 139648178307096) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 5167996997) (lf 16040943791)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 120960776315076) (lf 140754468700348)) (node (lf 2214846491) (lf 8523341871) (lf 139103053766813) (lf 3309863)) (node (lf 127005875314855) (lf 12027736546106405347394) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 1679533) (lf 1736788) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 14832738501) (lf 17248936169)) (node (lf 119307280507029) (lf 101717040758936) (lf 118761685827734) (lf 141304291885304)) (node (lf 1318945) (lf 1144019321196298398) (lf 52232909938719) (lf 3522871)) (node (lf 10920724719606218145800) (lf 1646665) (lf 13355938164705535475786) (lf 3342701))) (node (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 97318457409704) (lf 16040730831) (lf 811059)) (node (lf 10404368998033204142098) (lf 103916399648939) (lf 1794139) (lf 3227913)) (node (lf 11208532131) (lf 5033746499) (lf 843875) (lf 3424585)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 5704933395) (lf 140754200363224)) (node (lf 2214830101) (lf 68723570860077) (lf 8389369947) (lf 3277077)) (node (lf 11544076450) (lf 5704884293) (lf 195720318304324) (lf 3539285)) (node (lf 7315234859) (lf 12175256455500821782594) (lf 16980484301) (lf 3441023)))) (node (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 6241787981) (lf 17114718415)) (node (node (lf 963857191877664914) (lf 138553901154406) (lf 963857191877664914) (lf 963857191877664914)) (lf 8120639543) (lf 1761367) (lf 210015244632158)) (node (lf 2080595991) (lf 69823216705567) (lf 995415378645057692) (lf 3260715)) (node (lf 127005875364007) (lf 118211393167559) (lf 15638257865) (lf 3424613))) (node (node (node (lf 1433759) (lf 1917034) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 1695823) (lf 17248919785)) (node (lf 119309428007061) (lf 1531963) (lf 119311441764505) (lf 3219847)) (node (lf 270365) (lf 4228358177) (lf 69825364418591) (lf 3522875)) (node (lf 128105521160359) (lf 1477224663142137864) (lf 13355938164155175485482) (lf 3342703))) (node (node (node (lf 801725406134829203) (lf 117660227125306) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691405331) (lf 1071971074416656582) (lf 1851570)) (node (lf 120407060603027) (lf 105015911276699) (lf 12765570287955624935450) (lf 3260685)) (node (lf 11476983971) (lf 13624713411) (lf 7181492323) (lf 3195211)) (node (lf 129205167038635) (lf 128106595131529) (lf 7315742797) (lf 3187075))) (node (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 6107586627) (lf 1153058409375531192)) (node (lf 6241361941) (lf 11658900734477227884572) (lf 68725718605853) (lf 3473689)) (node (lf 56627600613411) (lf 112163609419970) (lf 1892455) (lf 3473751)) (node (lf 4094009381) (lf 129206509478091) (lf 69826438324327) (lf 92369177608216)))) (node (node (node (node (lf 110512261243017) (lf 126455112319016) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 7315628109) (lf 140203773485263)) (node (node (lf 1253401) (lf 139653681234026) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 1540282755446358086) (lf 17181958382)) (node (lf 6375858207) (lf 105015911309471) (lf 6376087639) (lf 3244337)) (node (lf 1384489) (lf 127007486173379) (lf 128108608430249) (lf 3408231))) (node (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 7449747535) (lf 17248886961)) (node (lf 7969822186296669536392) (lf 94902964506261946789871642) (lf 136903762026697) (lf 3416479)) (node (lf 10805821592) (lf 1441185969646010416) (lf 6241787937) (lf 3440961)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 1513254010252525640) (lf 25233924152)) (node (lf 120409073901723) (lf 855787295844221082) (lf 120960977551514) (lf 3211535)) (node (lf 15235113123) (lf 15235375299) (lf 15772475619) (lf 3211601)) (node (lf 837765199746654370) (lf 8560262138234951729288) (lf 8389501005) (lf 3416479))) (node (node (node (lf 10256777031044749778962) (lf 139652204838996) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 101717107859607) (lf 1531274456545771588) (lf 208915598770236)) (node (lf 14832345243) (lf 138551150198956) (lf 8389369933) (lf 3195163)) (node (lf 56628540137507) (lf 47833655337027) (lf 1612349146650951718) (lf 3391835)) (node (lf 11879686315) (lf 120410416439491) (lf 69826438324271) (lf 109961363914776))))) (node (node (node (node (node (lf 548883) (lf 128653061865496) (lf 548883) (lf 548883)) (lf 12685025453) (lf 1053955576194228418) (lf 16040943847)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530070) (lf 121510599237781) (lf 141304224522429)) (node (lf 14832607389) (lf 8523341883) (lf 139103053766869) (lf 3309861)) (node (lf 127004935774371) (lf 56630687883331) (lf 131407143297191) (lf 3375457))) (node (node (node (lf 147339658756124) (lf 1490998) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 14027432133) (lf 17248936173)) (node (lf 10330428900450345598984) (lf 136901614297257) (lf 14497276102) (lf 17249067261)) (node (lf 12819095707) (lf 140200551833759) (lf 8523604047) (lf 3424567)) (node (lf 31339370061861) (lf 1035945575462789314) (lf 1117020816129196200) (lf 3391851))) (node (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 11879702701) (lf 7449862223) (lf 1153052362061512880)) (node (lf 50031738740763) (lf 105016045559987) (lf 977398781112287384) (lf 3383707)) (node (lf 3422855203) (lf 1597507) (lf 193520355377184) (lf 3162439)) (node (lf 58827831877675) (lf 119310502125705) (lf 1071986469458690250) (lf 3375481))) (node (node (node (lf 117108525703317) (lf 126457259802696) (lf 117108525703317) (lf 117108525703317)) (lf 837769598262853778) (lf 5839167571) (lf 141303956185273)) (node (lf 1946378261) (lf 4094124077) (lf 1810525) (lf 3178773)) (node (lf 1315075283132653602) (lf 5704818755) (lf 1053968771877191842) (lf 3424597)) (node (lf 3288703019) (lf 58829174300739) (lf 15906726061) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1376296) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 6241755211) (lf 17114718439)) (node (node (lf 118209782145171) (lf 139652607492186) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 120960776315028) (lf 139104060407996)) (node (lf 2214846487) (lf 8523341855) (lf 139103053717709) (lf 3457321)) (node (lf 100617059360931) (lf 12027736550504854511682) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 13691617436) (lf 1753174) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 15906480325) (lf 16040927409)) (node (lf 101715094462601) (lf 136351858475176) (lf 14430027926) (lf 3162371)) (node (lf 2214846489) (lf 1144019321196232862) (lf 69825364451407) (lf 3359035)) (node (lf 10920724719606218129416) (lf 1477224663142154308) (lf 13355938164705535475754) (lf 3162479))) (node (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 13893198023) (lf 679987)) (node (lf 102815008792731) (lf 103916399648923) (lf 51133398278219) (lf 3178765)) (node (lf 11476967587) (lf 5570617411) (lf 876643) (lf 3457353)) (node (lf 129204361732267) (lf 114912455598217) (lf 1071985919098699946) (lf 3473785))) (node (node (node (lf 30238247673875) (lf 139651399532616) (lf 30238247673875) (lf 30238247673875)) (lf 11437233557518980268054) (lf 6107619411) (lf 140754200363192)) (node (lf 4093911069) (lf 68723570860061) (lf 6241869853) (lf 3227927)) (node (lf 11544101029) (lf 117111478853827) (lf 195720318304292) (lf 3359063)) (node (lf 3288703013) (lf 12175328513094859710530) (lf 16980484269) (lf 3473791)))) (node (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 7315529805) (lf 17114718383)) (node (node (lf 963870386017198226) (lf 139653412798566) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339772715033) (lf 52232641470535) (lf 210015244632126)) (node (lf 4228112411) (lf 69823216672815) (lf 1135028616763703452) (lf 3309867)) (node (lf 819750800968704162) (lf 127007486189767) (lf 15638257833) (lf 3457381))) (node (node (node (lf 1695903) (lf 2031736) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 5436465227) (lf 15906709713)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 136903762043081) (lf 3227907)) (node (lf 270361) (lf 4228325409) (lf 6376104017) (lf 3277117)) (node (lf 101716705222821) (lf 114912455614661) (lf 131407546245323) (lf 3482023))) (node (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 1712209) (lf 2039929)) (node (lf 120409073885339) (lf 105015911211163) (lf 12765570287405265141786) (lf 3293453)) (node (lf 12013854883) (lf 15235326147) (lf 6913024067) (lf 3244363)) (node (lf 129204361715875) (lf 119311039013001) (lf 7315742765) (lf 3219847))) (node (node (node (lf 47832446984211) (lf 128657088397396) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 6107586579) (lf 2072701)) (node (lf 6241624093) (lf 139100906021037) (lf 6241820749) (lf 3490073)) (node (lf 30239724216359) (lf 116561924366530) (lf 1612349146651181126) (lf 3490135)) (node (lf 7315234853) (lf 120410282221763) (lf 61030076833871) (lf 1245208)))) (node (node (node (node (lf 11275534473) (lf 128654135607336) (lf 11275534473) (lf 11275534473)) (lf 7449468971) (lf 14027432139) (lf 140203773485231)) (node (node (lf 18143619768341) (lf 138555109113976) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 1540282755446358038) (lf 140754603065534)) (node (lf 86441664369572614550798358) (lf 140200551866551) (lf 8523604059) (lf 3309873)) (node (lf 26940786663461) (lf 127008023044291) (lf 16712016073) (lf 3424615))) (node (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 5302214727) (lf 1153052362330144976)) (node (lf 7969822190145161576584) (lf 11584834534455804051498) (lf 119311307448473) (lf 3449251)) (node (lf 10805805208) (lf 1441185969646010400) (lf 193520355475536) (lf 3506497)) (node (lf 8560118005452542083208) (lf 119311039013063) (lf 131407411962059) (lf 3473779))) (node (node (node (lf 1243008891927830546) (lf 139650460008506) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12282388643) (lf 14027448525) (lf 25233924152)) (node (lf 120409073868947) (lf 855787295844155546) (lf 14765744282) (lf 3244303)) (node (lf 8338730055520019054755) (lf 1017924579749298371) (lf 15504007363) (lf 3244369)) (node (lf 1053937981860438178) (lf 8560262142083443769480) (lf 8389500973) (lf 3441021))) (node (node (node (lf 87421443301523) (lf 119861129461846) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841255) (lf 1531274456545771540) (lf 208915598639164)) (node (lf 10805813397) (lf 138551150198940) (lf 8389369885) (lf 3277083)) (node (lf 56628540203047) (lf 56629748359235) (lf 128108608643271) (lf 3440987)) (node (lf 11611234469) (lf 129206509461699) (lf 69826438291535) (lf 116558433779736))))) (node (node (node (node (node (lf 548899) (lf 136349643374616) (lf 548899) (lf 548899)) (lf 15906250925) (lf 1679437) (lf 17114718443)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 119311307415701) (lf 140754468831452)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 121510733455517) (lf 3211559)) (node (lf 100617059377319) (lf 56630687948871) (lf 1071984270166999238) (lf 3408225))) (node (node (node (lf 1417373) (lf 1523770) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 14832771277) (lf 16040960209)) (node (lf 10330428900450345582600) (lf 136901614297241) (lf 14497276054) (lf 17249067257)) (node (lf 12819095703) (lf 860289795624386718) (lf 8523603999) (lf 3473719)) (node (lf 26940786647049) (lf 1035945575865450695) (lf 1925227) (lf 3441003))) (node (node (node (lf 10134659219) (lf 128655075131446) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 14027448523) (lf 1153051262549885104)) (node (lf 50031738707987) (lf 105016045559979) (lf 1117012018962432152) (lf 3178761)) (node (lf 2886000675) (lf 4765294659) (lf 193520221159456) (lf 3227975)) (node (lf 58827831861283) (lf 128106595147913) (lf 1071986469458690218) (lf 3408249))) (node (node (node (lf 85772108734610) (lf 128656283091016) (lf 85772108734610) (lf 85772108734610)) (lf 1499191) (lf 6107603027) (lf 141303956054201)) (node (lf 4093878299) (lf 4094124061) (lf 6241869909) (lf 3195157)) (node (lf 95119098552483) (lf 5167980613) (lf 7315677253) (lf 3473749)) (node (lf 3020251173) (lf 58829979639883) (lf 139104127639757) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 7315497035) (lf 16040911055)) (node (node (lf 118209782210711) (lf 128658296356966) (lf 118209782210711) (lf 118209782210711)) (lf 3825655849) (lf 118761551593620) (lf 2089087)) (node (lf 4228128799) (lf 69823216705591) (lf 139103053717661) (lf 3162411)) (node (lf 127005338427555) (lf 118210990497987) (lf 1071983720075411622) (lf 3375461))) (node (node (node (lf 647215) (lf 1785946) (lf 647215) (lf 647215)) (lf 12819226795) (lf 15906611405) (lf 17248936145)) (node (lf 119307280507017) (lf 136351858475160) (lf 119311441764553) (lf 3187075)) (node (lf 270367) (lf 1144019320927797406) (lf 69825364451359) (lf 3391803)) (node (lf 101716705222823) (lf 1477220814650114056) (lf 13355938164705535279146) (lf 3285391))) (node (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 16040714443) (lf 203416228479026)) (node (lf 120407194837147) (lf 103916399583387) (lf 12765570287955625001034) (lf 3195149)) (node (lf 12013838499) (lf 97322144410151951708749891) (lf 811075) (lf 3490121)) (node (lf 102815948431523) (lf 128107668906181) (lf 1941613) (lf 3506553))) (node (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835849238) (lf 5839151171) (lf 140754200232120)) (node (lf 6241394717) (lf 8389107757) (lf 68725718605909) (lf 3277079)) (node (lf 1368103) (lf 117111747289283) (lf 195719646969892) (lf 3408215)) (node (lf 4094042157) (lf 12175328519692063703115) (lf 1135037413930401964) (lf 3506559)))) (node (node (node (node (lf 145140366901257) (lf 117659019165736) (lf 145140366901257) (lf 145140366901257)) (lf 4228259887) (lf 6241755205) (lf 140203773485287)) (node (node (lf 963870386419859607) (lf 136355146301546) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524279136297) (lf 52232641470487) (lf 210015244501054)) (node (lf 4228112407) (lf 69823216672799) (lf 1135028616763637916) (lf 3457325)) (node (lf 1035923583082487970) (lf 127008023060679) (lf 136904835915977) (lf 3539301))) (node (node (node (lf 1695919) (lf 2064508) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 5436465223) (lf 17248919761)) (node (lf 7969714099905612644488) (lf 34638576115739) (lf 119311441666201) (lf 3326211)) (node (lf 88521357631641) (lf 4228259873) (lf 6376103969) (lf 3350935)) (node (lf 128104447385737) (lf 119310502125765) (lf 131407546245291) (lf 3359091))) (node (node (node (lf 46730922074131) (lf 128655343566906) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 5436465225) (lf 3080313)) (node (lf 102815008776339) (lf 102816351084699) (lf 121510733373595) (lf 3326221)) (node (lf 15235080355) (lf 13624729795) (lf 6913024035) (lf 3342667)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 47832447049751) (lf 136353669906516) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091751) (lf 1744981) (lf 68726792364093)) (node (lf 10537361557) (lf 139100906021021) (lf 8389369941) (lf 3522841)) (node (lf 56628003282983) (lf 116561924391109) (lf 1612349146651181094) (lf 3539287)) (node (lf 7315365933) (lf 129206375243971) (lf 61030076833839) (lf 100065759117336)))) (node (node (node (node (lf 13423018121) (lf 136350717116456) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 13758980293) (lf 140203773452495)) (node (node (lf 18143619751945) (lf 139654620758136) (lf 18143619751945) (lf 18143619751945)) (lf 8120639513) (lf 1540278906820018198) (lf 17181958334)) (node (lf 10805829787) (lf 140200551866543) (lf 6376054863) (lf 3195187)) (node (lf 31338833174565) (lf 127008023109831) (lf 16712016041) (lf 3457383))) (node (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 3288719401) (lf 7449731147) (lf 1153052362330144944)) (node (lf 7969822190145161560200) (lf 11584834534455804051482) (lf 136903762026649) (lf 3482023)) (node (lf 1335331) (lf 1441185969645944864) (lf 1585318752055590944) (lf 3522881)) (node (lf 8560118009301034123400) (lf 128107132035271) (lf 131407411962027) (lf 3506547))) (node (node (node (lf 1243039678521843730) (lf 116561655005256) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 12282388627) (lf 14027448521) (lf 25233924152)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 120960977551514) (lf 3260687)) (node (lf 1351717) (lf 1613893) (lf 15504007331) (lf 3342673)) (node (lf 1053944579064430763) (lf 8560262142083443753096) (lf 13429788191944845393964) (lf 3473789))) (node (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 1531270608053633044) (lf 1711436585126035516)) (node (lf 14832378013) (lf 138551150084252) (lf 68725718556701) (lf 3522847)) (node (lf 10846928735012546469922) (lf 47834058006599) (lf 131407143526599) (lf 3490139)) (node (lf 12684992683) (lf 129207314800843) (lf 69826438291503) (lf 117657945423896))))) (node (node (node (node (node (lf 141841429446674) (lf 138548666662936) (lf 141841429446674) (lf 141841429446674)) (lf 12684992677) (lf 5436448843) (lf 16040943823)) (node (node (lf 100615985488019) (lf 126458467762266) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 121510330671253) (lf 140754468831420)) (node (lf 1302559) (lf 8523341879) (lf 139103053766861) (lf 3227943)) (node (lf 127005338443943) (lf 12027664488512367419458) (lf 1071984270166999206) (lf 3440993))) (node (node (node (lf 1679517) (lf 1638472) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 15906513101) (lf 16040960177)) (node (lf 101715094462613) (lf 136901614182553) (lf 118761685827734) (lf 17249050873)) (node (lf 855771900802187414) (lf 1144019321196298414) (lf 69825364451415) (lf 3506487)) (node (lf 10920724719606218145828) (lf 1035945575865442498) (lf 61030076801067) (lf 3457387))) (node (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 14027448519) (lf 811091)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 1117012018828214424) (lf 3211529)) (node (lf 6644129827) (lf 5033730115) (lf 1859683) (lf 3342663)) (node (lf 10994520702001000833058) (lf 119311039013061) (lf 1071986469458493610) (lf 3424633))) (node (node (node (lf 116558702747794) (lf 136352864600136) (lf 116558702747794) (lf 116558702747794)) (lf 11437260579666835947558) (lf 5704933443) (lf 136904835801273)) (node (lf 6241361947) (lf 8389107771) (lf 6241869901) (lf 3227925)) (node (lf 11275640994) (lf 5704851525) (lf 7315431461) (lf 3490133)) (node (lf 4094009387) (lf 58829979607107) (lf 139104127639725) (lf 3408255)))) (node (node (node (node (lf 13020446866) (lf 102265856147496) (lf 13020446866) (lf 13020446866)) (lf 1433647) (lf 5436448837) (lf 16040911023)) (node (node (lf 819742003801809042) (lf 136354877866086) (lf 819742003801809042) (lf 819742003801809042)) (lf 3825655833) (lf 120960574849172) (lf 69826438225983)) (node (lf 6375612447) (lf 69823216705583) (lf 1135028616763703500) (lf 3195179)) (node (lf 127005875298467) (lf 127007083520195) (lf 16712016103) (lf 3391845))) (node (node (node (lf 148439304618014) (lf 1884262) (lf 148439304618014) (lf 148439304618014)) (lf 16040452267) (lf 8707854109071898132676) (lf 17248936113)) (node (lf 119309428007063) (lf 136351858360472) (lf 136903762043093) (lf 3195139)) (node (lf 2214830105) (lf 4228358201) (lf 69825364418639) (lf 3440955)) (node (lf 101716168335497) (lf 1477224663142154248) (lf 13355929156955920744490) (lf 3309935))) (node (node (node (lf 12013756563) (lf 116560715481146) (lf 12013756563) (lf 12013756563)) (lf 3691405347) (lf 16040714439) (lf 1859763)) (node (lf 102814874558611) (lf 105015911276715) (lf 12765570287955625000986) (lf 3244301)) (node (lf 15235063971) (lf 13356277955) (lf 811043) (lf 3162443)) (node (lf 129204227498147) (lf 119310502109321) (lf 8389501035) (lf 3539321))) (node (node (node (lf 47830836387863) (lf 119860995244116) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579116744491030) (lf 5839151123) (lf 136904768684216)) (node (lf 4093878293) (lf 8389107741) (lf 68725718605901) (lf 3424537)) (node (lf 30239321546787) (lf 117111747322053) (lf 1603340847549022244) (lf 3424599)) (node (lf 7315267629) (lf 120410416455883) (lf 1957999) (lf 3539327)))) (node (node (node (node (lf 145140367032329) (lf 119858042454056) (lf 145140367032329) (lf 145140367032329)) (lf 7449485359) (lf 7315497029) (lf 131407411994799)) (node (node (lf 963870386419851410) (lf 138554169589866) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524279136281) (lf 52232641372183) (lf 1720444884026638398)) (node (lf 6375596055) (lf 105015911309487) (lf 1135028616360984732) (lf 3178801)) (node (lf 1035927981531652258) (lf 118211393151171) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 13825851550) (lf 2080894) (lf 13825851550) (lf 13825851550)) (lf 8781505959783715651750) (lf 6376005711) (lf 17248886993)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 136903762043033) (lf 3350935)) (node (lf 10805821596) (lf 4094107681) (lf 6376005665) (lf 3375425)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 130307900334251) (lf 3391859))) (node (node (node (lf 46731190509587) (lf 136351925076026) (lf 46731190509587) (lf 46731190509587)) (lf 11289668611578869858322) (lf 5436448841) (lf 25233924152)) (node (lf 120407194820755) (lf 855787295844221098) (lf 14765744330) (lf 3162383)) (node (lf 12013887651) (lf 15235342531) (lf 7181459523) (lf 3178833)) (node (lf 129205167022243) (lf 8560226109437932765320) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 10256632915856673923090) (lf 138552693194836) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 105015777091735) (lf 46734814781461) (lf 208915598770268)) (node (lf 12684861595) (lf 103916332482716) (lf 6241820701) (lf 3162395)) (node (lf 56628540153895) (lf 1630279) (lf 1612345298024710182) (lf 3359067)) (node (lf 90673421238059478307651620) (lf 129207314784459) (lf 69826438324303) (lf 102264782405656)))) (node (node (node (node (lf 13423149193) (lf 138549740404776) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 14832738507) (lf 140203773452463)) (node (node (lf 10330320810210796666888) (lf 139654889193596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 66524279021593) (lf 1540282755446259734) (lf 17114710206)) (node (lf 12819112095) (lf 140200551866527) (lf 8523604055) (lf 3359031)) (node (lf 22542605918217) (lf 963883583378350274) (lf 15638012073) (lf 3539303))) (node (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 6375989319) (lf 1071986469257216176)) (node (lf 1269787) (lf 11584834534455803985946) (lf 136903761928345) (lf 3514795)) (node (lf 2617548835) (lf 1441185969377509408) (lf 193520355475488) (lf 3547567)) (node (lf 8560118009301034107016) (lf 114912455614601) (lf 131407411765419) (lf 3539315))) (node (node (node (lf 117108257235091) (lf 117661166649416) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 14027432137) (lf 25233924152)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 120960977551514) (lf 3293455)) (node (lf 2751766563) (lf 4899512387) (lf 15772442819) (lf 3375445)) (node (lf 1053944579064422562) (lf 1663051) (lf 16980484331) (lf 3506557))) (node (node (node (lf 118207768879251) (lf 128657222615126) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 1531274456545656852) (lf 1711436585126035516)) (node (lf 12684861589) (lf 1564735) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 10847144907794660253730) (lf 56630151028807) (lf 131407143526567) (lf 3178845)) (node (lf 15906218155) (lf 129207314768067) (lf 13503516619794991923246) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208a450c0f50055 0xa4432e48a38522 0x22960c485888cbb 0x1622453c085094d) (w 0xd442e148a98306 0x1f943e148ab86a6 0x22b632686570f6a 0x19dc457c6bb0fb5)) (q (w 0x22ce36c802e9163 0xbc35787d30db1 0x5e40bd88b5800e 0x22e61fc835a916f) (w 0x1a4a45dc3950945 0x193c45248bd861a 0x22fe1fe84d6914b 0x17962f385e50055))) (q (q (w 0x1952460c7d10ead 0x231636188c38f86 0x15aa460c8c10dad 0x1c7a463c5cd02ba) (w 0x232e3e188c98fca 0x1b2a466c65b04ce 0x1c01186ab0fa2 0x157c1ff85c8919f)) (q (w 0x1aae355800691a3 0x1b3601186b10d99 0xfdc01546d98db2 0x235625a84a691a7) (w 0x172c10584210055 0xbd42f248d78b8a 0x236e283802a91b3 0x1a46ec6c30ebd)))) (q (q (q (w 0x156432848df8d5e 0x237646e876a91c3 0x1e4a471c07104d1 0x239e2b488e58d7a) (w 0xb62474c0db09b5 0xc7c34f48eb8206 0x23be3d9879c91db 0x1cc45b47258e4a)) (q (w 0x1f643e248f180ea 0x1a8c34c48f38f1e 0xda47bc61111eb 0x136a47cc31f063a) (w 0x108434248fb8596 0x23fe2a585b091fb 0xda480c6a50d31 0x1f943d04903846a))) (q (q (w 0x173c2d447a18faa 0x180c2e549058a96 0x24260eb85ca920f 0x240a485c44f006d) (w 0x12bc2524903889e 0x1abc2a68006921b 0x107c47e490f8d62 0x2446232864c91fb)) (q (w 0x145420f842d0b91 0x15242b549138206 0x245e1b3856c922b 0x1c4248cc7e50f2d) (w 0x129a388c6fb0f5a 0x1f043a2491b895a 0x24763e487e88e8b 0x126434b891f8ede))))) (q (q (q (q (w 0x126422185729243 0x1afc3a64923870a 0x24961ca891a8e9b 0x1b0c493c7c30cbd) (w 0x1cae361872a9253 0x15b2383c7c10e0d 0x13a433d492b8a92 0x24be48c87c2925b)) (q (w 0x1f943f149318ae6 0x1d8249ac7c31267 0x1ecc3b249378fb2 0x1afc3b347938f26) (w 0x1d9e49a86588d7f 0x138249cc7c50cb1 0x1f8c349493b87fe 0x146c34a493d8d86))) (q (q (w 0x250635c8798927f 0x19ba4a1c4af0cd9 0x1f643eb4945895e 0x19ec4a4c7c5128f) (w 0xff4270494b8cbe 0x1af635e870a929b 0x1a52385c2e70cf5 0x1a424a7c6c30fc6)) (q (w 0x1a524a8c4990882 0x1be24a9c659126a 0xb8434446f98fa6 0x1a4a4aac33b09c6) (w 0x195a4abc6950886 0x1ce24acc6bb0f8e 0x1bda4adc7c70f92 0x1aec3e346f78fa2)))) (q (q (q (w 0x257e3f2873692bb 0x19a24b0c36f0911 0x247434949638b36 0x1bce3c586f2923b) (w 0x1e3a4b2c5eb0055 0x1d9c348478f8fb2 0x25a621c869092cf 0x14fa4b5c58f0cd1)) (q (w 0x1aec3c3496d89d2 0x25c6118803692df 0x1a444b9c9330f05 0x23143f149758a7e) (w 0x25e61ca858492ef 0x1a524bdc44f0c85 0x6242c3497d8a3e 0x26062a4857692ff))) (q (q (w 0x25924c1c5490ae5 0x24cc3c649658bd2 0x261e2fd8690930b 0x249c36187971301) (w 0x26261a783a0924f 0x13824c5c28b0cd9 0x193c2e2498d81b6 0xbc35b86e0931f)) (q (w 0x10de21b89688d6f 0x15ca370c2e70579 0x24643c649698702 0x264e3f2876a9323) (w 0x12623b7c7c90edd 0xe0428f897d123e 0x265e1838694932b 0x181448049998a3e)))))) (q (q (q (q (q (w 0x267625b866e9337 0x19dc4cfc9330fa9 0x268e18386929343 0x25f24d2c9370f89) (w 0x18342c249a7861a 0x1d2e3d9874a9353 0x19524d5c9770d29 0x26be35c89ad8f8a)) (q (w 0xa1223ec47d0ec2 0x23cc32a49b18302 0x26d62c885869367 0x16124dbc647122d) (w 0x142446d49b98726 0x12941dd84aa91b7 0x26f630786429377 0x64a4dfc42906e5))) (q (q (w 0x27062c285890c1e 0x26a24e1c00d0736 0x6342c349a9873a 0x6240de418d8c1e) (w 0x1a1c2868964938b 0x9417c49c78d12 0x10741b942f985f6 0x1f443a742fb86a2)) (q (w 0xf9c1f088ce8e9f 0x133c26680c1018a 0x1eba1f0c1c3038a 0xbc2ff86df0f02) (w 0x15a43c984789393 0x26bc3eb479386ce 0x1e424e5c677135f 0x273e2b489cd9162)))) (q (q (q (w 0x1afc23d49d186ce 0x173c33b49d38f9a 0x275e1c0849893ab 0x15a2355c6ad0d55) (w 0x13d44e546ad86ce 0x22c43e349cb8b9e 0x1b2e36580229163 0x1e5a4ecc1330145)) (q (w 0xfa2462c575118a 0x10362d885ab081a 0x12724edc0710939 0x7ac19c49dd86ee) (w 0x1b6401741eb83e2 0x237a4efc1310db3 0x1aba358c6b106c6 0x93432646af8fa6))) (q (q (w 0x27862e7867891bf 0x152c2e883690ad1 0x119c23488ce8ba3 0x27960bb857693c7) (w 0x19da4f3c4e30d15 0x27ae2e789e989ea 0x27b6038830104d1 0x15a24f7c46d0d55)) (q (w 0x17c42ba436586ca 0x22be457879093e3 0x27824f9c24d04d1 0x147c34849f5915e) (w 0x27e62f8857293ef 0x1942360c6c10e79 0xa7432d473d8ac6 0x27f6351868493f7))))) (q (q (q (q (w 0xc0c4ffc1330675 0x280e181893e9403 0x15aa502c40309c1 0x63c2c64a078a96) (w 0x22b623188ac9413 0x11ea505c9b30ad5 0x26cc48b4a0d88c6 0x28461518284941f)) (q (w 0x11e2509c2ff0d29 0xd9c23c4a1588c6 0x28661ac8400942f 0x1f0a50dc0710935) (w 0x4cc29f4a1d9326 0x1d8435c8785143f 0x1b0c3c1853e9443 0x4cc24d8a238ed6))) (q (q (w 0xb8433d4a2580e2 0x14fc4b787c6944f 0x11e24b7c1330cb2 0xe041b3849911ba) (w 0x1f643db48dd88c6 0x2c2b14a298eda 0x1ed43264a2b8012 0x2bc0284a2d8d86)) (q (w 0x1e2c3934a2f8162 0x5e42ba47278ee6 0x1f8c4cb4a318a92 0x15642e146c38d86) (w 0x274e4e9865a8fc7 0x28ce3f686bf08f1 0x1fa451ac7c90f35 0x1c8e3e48722946f)))) (q (q (q (w 0x25043db4a398fd2 0x28ee0bb85749283 0x285a51ec5cd0ad1 0x1a4235cc6b90ec2) (w 0x1aee3cd86bb0fd2 0xb7a3b0c9770d21 0x28ac3284a3f8b7a 0x290e198853e9483)) (q (w 0x15d417f85ef0d35 0x291638f879704ce 0x1e12484c5611211 0x14fc33d8a47928e) (w 0x25664ac87da9493 0x1902458c8b10cad 0x267c3484a4b8d52 0x19ea527c677149b))) (q (q (w 0x1a41344a51933e 0x2c06d8a0494a7 0x1e263c5878894ab 0x1d8252bca3904d1) (w 0x25cc29f4a598be2 0x1f943c18a1e92e7 0xccc32f4a5b8ed6 0x297e29f897d14bb)) (q (w 0x1952530c51b143d 0x1e1c53047c78f8e 0x15ca3e3c7c70f92 0x1dc4530c7b30f3a) (w 0x260a531c3810932 0x19523cec7b30f3a 0x1b6c01749319262 0x9a447882668db7))))))) (q (q (q (q (q (q (w 0x195435c87c491e3 0xc1c39382688d73 0x2996038828f1436 0x1a4a533c3811305) (w 0x269423c4a698606 0x294c25249a58caa 0x29ae131865094a7 0xe84005800d06ae)) (q (w 0x1e5e494879694db 0x24a6351860b0d31 0x12aa3cec79d0f95 0x29be005839b011e) (w 0x2812538c04f01b9 0x1952502c00b0096 0x1cfc394479d8f3a 0x29ce075853e8e53))) (q (q (w 0x1d2253ac4ad1175 0x170427047498f92 0x298653087ea94ef 0x1a42377c7c90ddd) (w 0x29e63b9878b0fda 0x19423c8c7c90f21 0x1f243b14a7b84b2 0x29f6271870a8ec7)) (q (w 0x1a6253fc5cd0ced 0x1f443d54a818d42 0x122c25788328f57 0x20ac4b28a8381fe) (w 0x2a164fe86891052 0x28a63268a290931 0x15a2543c0ff12c9 0x100a4c8c5731322)))) (q (q (q (w 0x239c3dd4a8986a2 0x1b5e3e886d691cf 0xe0432689410ae5 0x15242a5888c9283) (w 0x2c0068a6a9517 0x29b653684aa951b 0x1a12547c1250955 0x18ce3198461084a)) (q (w 0x239e1b388e71221 0x204a548c4af0915 0x2a2c408881711ce 0x190c2f4846091cf) (w 0x80c17b4a938c7a 0x2a5634286450206 0x258a54bc3550805 0x119450b49638966))) (q (q (w 0x184c18e869a942f 0x12ac2838a969533 0x48c09284db09c2 0x1a644cd8613006e) (w 0x2a5e47b86a50d3a 0x23e4494896314d9 0x1a94092832311ee 0x2a6e154866a94db)) (q (w 0x1ed63f287b511bd 0x237e47b8a6d006d 0x24442b4836710c1 0x40c4e388289223) (w 0x1edc4888a8512ca 0x1c843f287d90f1a 0x194c2488267148a 0x2a2c2e682ff152e))))) (q (q (q (q (w 0x2a4c31986410bbe 0x184c35288f712c6 0x5dc49488df044e 0x40c5414911851a) (w 0x17344738965138e 0x1edc32648e78bbe 0x93448888e68f6f 0x2a4c31986410ca6)) (q (w 0x2a5c46f8613044e 0x1a944b188f71252 0x208c47b88f9104a 0x24a441788df0642) (w 0x184c1138a930b3a 0x23dc352896311be 0x99a319c6a50d3a 0x239e12688df8602))) (q (q (w 0x15243c94911851a 0x109e21384608f27 0x19a2522c2e710a9 0x2142524a6d8d4a) (w 0x9c01482f69507 0x150c21a8498950b 0x13943e34a938a3a 0x1434285802a8f8f)) (q (w 0x1e6e48e879a952f 0x247618a85310d29 0x1e1c27d8a730cf5 0x287424f4a738fb6) (w 0x1daa54ec3810caa 0x4cc50d833b12be 0xc4193495f851e 0x49448643278652)))) (q (q (q (w 0x14fc28c882c8653 0xaa54fc4e30a06 0x135c10580f711fa 0x140c34488fd89b6) (w 0x93418682bc9543 0x2a960c482809547 0x235a3a1c7d10e85 0x235e16f82d701ee)) (q (w 0x21ba553c5490ae9 0xfec1ad4aa988d6 0x2ab628d87609557 0xba557c1d105b5) (w 0x1a42460c4591182 0x2ace28d8ab18be2 0x1a7a55ac5ef0d3d 0x1f5c33c4ab78c2a))) (q (q (w 0x13a433b47d78fb2 0x52e0a581689573 0x2aee02380f500cd 0x2af62d084bf0ce1) (w 0xb5a55fc64b1435 0x84c1334ac183aa 0x263c16b4ac3842a 0x2b161bb84aa931f)) (q (w 0x1db2357c6af000d 0x13a44374ac7928e 0x2b2e32385689593 0x2b36293846b0931) (w 0x1b4e01187810da5 0xc54567c5250d29 0x88410f826695a3 0x2b560ff81da95a7)))))) (q (q (q (q (q (w 0xb5a36bc6d7005d 0x178c0154ad783a2 0x1f5c3e24ad98bc2 0x1e8e3ec87a28faf) (w 0x196256dc0190179 0x1ecc3d347d78fae 0x2b761fe84508f4f 0x112631e84490c89)) (q (w 0xbf256fc7e912f9 0x40c28b8ae18052 0x2b9612c8aa495c7 0x5b432589dd0b15) (w 0x1c7c3b5826d04d2 0x1c432c87c30fca 0x1dae20e8a888e3f 0x241a0a5c1fb0295))) (q (q (w 0x15740c641fb8ab2 0x241e1538abc831b 0x26424eec04f1481 0xa5c38f49918a92) (w 0x1ace3598006852f 0x8a003c6b5000d 0x1b3c01146b58da2 0x8e36a80228d9f)) (q (w 0xba368c6dd005d 0x1bf408d402f8dbe 0x7de38a81f68237 0xd3212bc71d04ad) (w 0x1eec326434d8e82 0x1b763dc864c8dab 0x193236fc7bd0c99 0x1ecc0fb464d8f7e)))) (q (q (q (w 0x1bf63c5877283ef 0xd3238ac78b0ef9 0x1cfc37a434d8f16 0x1c7639f87308deb) (w 0x1dda08dc73f0235 0x1f64396471f8fca 0x1cc63ec87788e5b 0x1b7239fc7d90f6d)) (q (w 0x1f4438646dd8f92 0x1b963e986e48e1b 0x1c3a380c7d30e01 0x1f4c3a8470f8fa6) (w 0x95e3e982568e83 0x1b9a364c7c10d91 0x1f0437546e78f82 0x1ace3e086b28dd7))) (q (q (w 0x1b4235ac7ad0d69 0x1e0401746d18f5a 0x1e39a8006805f 0x270a011c7350045) (w 0x58448a47358ab6 0x4cc14c83408ea3 0x170c0ff85ca8ee7 0x96c12e800e8eef)) (q (w 0x1df62ca866e8ef3 0xa9441147818972 0x22c141478b8fe6 0x123408084888f5b) (w 0x1ecc28a84888f67 0x1ee62b0800e8f6f 0x1eee3ff80711081 0x1ef614c828d0fe9))))) (q (q (q (q (w 0x1ef4406828f0fe1 0x1efe2ad85848f7b 0x170a3e0c55f0ca1 0x1a523e4c6290c62) (w 0x152c2b447d1861a 0x1f664cb88388fa7 0x1f9654585cf0ad1 0x226248ac7d31131)) (q (w 0x245648a89c38b9e 0x1f64520c3030d29 0x27c62a889f08fb3 0x762544c5910b09) (w 0x170a55ec5cb0eee 0x2b642e24ae795b2 0x173c4224ae983ae 0xf1c1e6863e95d7))) (q (q (w 0x235e0eb88d6878f 0x99a576c1cb0b8d 0x14644454aef849a 0x147c43d4af1910a) (w 0x208a578caf10a36 0x195c579c80b052a 0x2bde14d880a95eb 0x20aa57cc6f91165)) (q (w 0x1cfa57dc82d0a32 0x1acc3a94afd8a92 0xda423c4aff87d6 0x1c3a34b0189e6) (w 0x1f9a003c43b0712 0x2902581c7d10e7e 0x1bac36d4b058fce 0x15242a780068dd7)))) (q (q (q (w 0x2c262e98750960f 0x1c3a986cf07d6 0x2c1c39f82530d66 0x1aba003c78f0876) (w 0x10f4459873f0a9e 0x1a54348830f056a 0x1c24c86fd0fda 0xd8c06180c1018a)) (q (w 0x133c266836706d2 0x2c1449b873108f2 0x20b441584e508ca 0x2bc441b88291016) (w 0x2c16152866a8187 0x31a0fbc5d303ed 0x30c4124b0795f2 0xe400340c38d3a))) (q (q (w 0xd9c1b4836301d2 0x126424d84cd0a7e 0x1cc43c48479141a 0x1f9c3f687630ede) (w 0x202c34a84e50fd2 0x20ac4168463106e 0x202a585c82915e2 0xd242048367000e)) (q (w 0x11e429f80e90072 0x1cc4272847b099a 0x2c2e5858824961b 0x1aac3c58a310711) (w 0x12fc371866d0e86 0xd8c3f9805b104e 0xe404d80e906ce 0x20c204dc47b08f2)))))))) (q (q (q (q (q (q (q (w 0x15242a5882f0c2a 0x8ec0b081f68e87 0x22cc3a986cf07d6 0xacc15b86af0d66) (w 0xd2420386df04a6 0x133c26680c1018a 0x1d7c3b286bf0e3e 0x14fc21a810b0136)) (q (w 0x1e6424c849b0a76 0x1394231876d0f0a 0x126452d805a8137 0x30435580070dc6) (w 0x9541b3836906c6 0x11e426784cd04a6 0x24dc398873f08f6 0x2a042f787430136))) (q (q (w 0x118c272880b106a 0x1e414882b105a 0x1e2424c8b0d0935 0x1f0c3e689371326) (w 0x20cc41686550f8a 0x1c414882b08c6 0xbfc585882515f6 0x165433440078186)) (q (w 0x212a061c4b90137 0x177c342423b8602 0x101c06288ce856f 0x14ec267813103c2) (w 0x138c54f8a97099a 0x1fb43988789056e 0x20c4181897d0fce 0x11ac2a6854f0a96)))) (q (q (q (w 0x104407986ca8e87 0xb8c11e86d70a7e 0x150c549833b067e 0xa2c3c5806f0266) (w 0x93403488230506 0x1e24360849b0496 0x1fb43f7876f0dba 0x1d0c181897d0fd2)) (q (w 0x11ac41b880b106a 0x296e152866c8ecb 0x138c15b4a93897a 0x8fc0e181f6953f) (w 0x209a0fbc16105c6 0xe0c1bc882f0186 0x7dc54f88308187 0x1acc27584e70d9e))) (q (q (w 0x7dc1f544e78186 0x10ec20380c10d9e 0x139c266853b099e 0x95406186b30ea6) (w 0x1cc43c4849904a6 0x1fac3f6876f0dba 0x25f43a187e90fce 0xbfc23588371016)) (q (w 0x19aa060c765106a 0x30441640c38b1e 0x1aca060caf11056 0xad436d84d30692) (w 0x1a542208115061e 0x94c12a84990936 0x1cc439f89931266 0x195455687c50f86))))) (q (q (q (q (w 0x20cc416846b0e86 0x20d44158af1106e 0x1e15880070182 0x9a2060c44f073d) (w 0x115436c41f7861a 0xfae36087ee856b 0x1b2a273c1030a21 0x5dc4f844eb8e9e)) (q (w 0x1d0e04282828a23 0x19023a9c4570a75 0x12c4541476588a6 0x2c2e2578668953f) (w 0x24d632b89350fa1 0xe2a586caf70cad 0x8c3d44345868a 0xa6c4a9438b8bba))) (q (q (w 0x11cc35949538606 0x2c3e4a9883288e7 0xa2c19d82e1138d 0x20ba588c4af0cda) (w 0x2c4e577817712d6 0xa2c58881330f16 0x1b0458784af0cda 0x1a543f487ef0e46)) (q (w 0x20d4416851b0606 0x1e00388371016 0x1d4a587c0691219 0x11a43554b1189e6) (w 0x1d2c3784b1588ce 0x191c23b856c8de3 0x13dc27986cc88ef 0x2c663018584962f)))) (q (q (q (w 0xda4062843315fd 0x152c26784cd0a76 0x1e2423c854d0a9e 0x1fb43b186dd0e62) (w 0x139423287e90fce 0x1162062c51b1482 0xd9c21986ab0eae 0x133429d836306d2)) (q (w 0x1d8c398878908f2 0x11943f487e70fda 0x10ce12a825309ca 0x290257fc367104d) (w 0x20b428d80c50866 0x1e00388371052 0x3162818aa10d09 0x1a12219c5e50d0d))) (q (q (w 0x14fa47ec68911fa 0xcea550c4f70262 0x118c24d4b1b825a 0x15840e785c4963b) (w 0x100c00785e5163f 0x374270844b06aa 0x1294251808300fe 0x12cc1ee4b21896e)) (q (w 0x26e25f809a9647 0x722592c54b10fd 0x14ea388c0c90e22 0x1bac03c4b27886e) (w 0x11e203cc26915a6 0x11fa1b0c46706c2 0x22cc3658b1706d2 0x87c0d346eb8dae)))))) (q (q (q (q (q (w 0x26dc23c4b29842e 0x2fc26d49b786ce 0x152c2a485fe9657 0xda596c78f122e) (w 0x12dc52d4b2f873a 0x2cc6231888494b7 0x762599c72114a5 0x2c5c1b04b3582a2)) (q (w 0x22cc36d86b30d96 0x11a43574b378dae 0x147c58e4b3988ce 0x281e50388309677) (w 0x1ac2487c54f121d 0x243c516856d04a6 0x1b2c1b086ae8d63 0x274a02cc05900aa))) (q (q (w 0x22cc58b80591672 0x27cc41140598dae 0x12d42528069010a 0x2cf62c8897886c3) (w 0x1ac259fc361104d 0xb8c375805508ee 0x1fcc099833b05ca 0xbc3d78b2d167e)) (q (w 0x24dc3c78b291166 0x15c35740559192 0x11e41b483630d96 0x22cc58b8b3913a6) (w 0xddc1d544778dae 0x21441384ab06ce 0x4cc3f946b186c2 0x14dc41186b1165b)))) (q (q (q (w 0x8f410f833f15de 0x1540af816108ee 0x110c292882b15ee 0x1b04349869512fa) (w 0x1af43a588c91266 0x1f2c3e187cf126e 0x202c18186550f8a 0x22f40348a56967f)) (q (w 0x208c25285ef049a 0xac452d84b71642 0x23f446d85090a0e 0x1e243b2854494af) (w 0xb84101833b0e76 0x1cee2f785eb0d0e 0xb84590c9650d0d 0x1cec49e4b418676))) (q (q (w 0x1fcc0998b410e6e 0x138c28488db14ae 0x1cee28f882b11fa 0x296c25b8b131045) (w 0x1a1c2cd8a9494af 0x26dc4b28453104e 0x2a5627185090a76 0x281a589c54b1061)) (q (w 0x2a5434285cd0bbe 0x2a5612a86aa940f 0x1b2c2b486dd068e 0x3842a585d10b52) (w 0x17342ef89651062 0xda436c4b418f22 0x4b4098823d086a 0xcec19c853b142a))))) (q (q (q (q (w 0x1a1c34282e109c6 0x281c0af81611682 0x12643b187910562 0x2a5221ac76f08c6) (w 0x15a436e86cb06c6 0x20c4070854b0ba2 0x1e442e685df12ca 0x14ec1018764952b)) (q (w 0x1a1c34284e311b6 0x281c0af8161152a 0x1d8c15884350bde 0x1fb43c487e70f46) (w 0x1fa43c887ef0d82 0x10d6231873b0d2a 0x1fcc09989550a7d 0x1b0421a882b14ae))) (q (q (w 0x1fb43f787230f12 0x10d639d86950fd2 0xe0439dc58f105d 0x209c3f4876f0932) (w 0x12fc28f846312fa 0x2c1452d866d1056 0xa6414687f31046 0x20cc18184350516)) (q (w 0x10d641a880b167e 0x20d421a80c51051 0x2c9a003c007106e 0x110424c44358a46) (w 0x14be29789508ecb 0x7224a8c4b71505 0x1bdc36545a78b4e 0x281e37d80c892ab)))) (q (q (q (w 0x295e237803f0935 0x118221bc4370a81 0x13e43a94a9587ee 0x46428e88b28ea7) (w 0x11541be83ae964f 0x44401f80c886fb 0x11564cf86948223 0x1b32564c4f51591)) (q (w 0xc3c59fc8b30bb2 0x11e25a1c3111683 0xd9c2ec815f13c6 0x2bbc41149b7936e) (w 0x20bc2ac8b3c968b 0x20c441388b30bfa 0x17642e789b70d9a 0x25e454a49b78bde))) (q (q (w 0x25e62e1863b1352 0x1a544158525136d 0xbac5a1897d0d26 0x19ec33b843505d2) (w 0x24dc4a389330f12 0x1f143e187cd0f1e 0x1c2a4dbc4f50cb2 0x163c4bc4a9589ea)) (q (w 0x17e441788310ab2 0x173459f85ef0bfa 0x147c41585230a4a 0x208c1268b3292f3) (w 0x27fa5a1c951096e 0x2d0c3f989ff85ce 0x24cc360897d1056 0x2a543ea87e1128e))))))) (q (q (q (q (q (q (w 0x202c4db88330606 0x2a5620d8460936f 0x20aa5a3caf7136d 0x1c2a5a4c97d12a2) (w 0x2d363f38b4b928e 0x20cc27a83031692 0xbac4bc4b4f8fe6 0x25e633d867705d2)) (q (w 0x2d3c5a8c28d1045 0xa645a389b71016 0x23324dbc80b136e 0x232452948cd82ee) (w 0x93418686590f86 0x12c454f882315e6 0x19e2529c51f1056 0x1b3454fc2e90bb6))) (q (q (w 0x20a45298a4095e7 0x294e3f98833136e 0x2d0629185251681 0x6a453a8013104d) (w 0x85c2fe821f105e 0x2d043498b3f042f 0x19ec33b82e905d6 0x1f2c35e87c5128e)) (q (w 0x1494405829f0cb2 0x2cfe28f882b0a46 0x2bce1878af31165 0x32210bc29f042d) (w 0x7a415d82bf04aa 0x1be436682e90cf2 0x2bcc34982171166 0x20ac59f84f909f6)))) (q (q (q (w 0x132429285230a3e 0x1af43e2872d128e 0x202c14f86590f96 0x26dc4148a531482) (w 0xafe4198007106e 0x2574529c6551065 0x2d0a15fc2bf0fd2 0x25e441589471316)) (q (w 0xc343e888bd134e 0x20a454984bd1046 0xc0c4ff4979936e 0x7de12681f69317) (w 0x19b4579c28b1315 0x2cfe28f882b095e 0x29025a0c5db0ea1 0x1c2c3f086c1167e))) (q (q (w 0x26dc41489790fe6 0x28437883aa92f3 0xd741db87f3104e 0x14c1bb828b014e) (w 0x128c336848900d2 0x12bc4868b0b1522 0x147c29a85331056 0x25e4520853389c6)) (q (w 0x20dc4db8829057e 0xc3c45946f1800e 0x17f44c149798622 0x260e2c7882f0702) (w 0x46c04f8a5700b9 0x260c459806f0256 0x1b3436786e712f2 0x209c009837d153e))))) (q (q (q (q (w 0x19b425784b91056 0x2a4c3f98af30cd6 0x1b8204fc6c11052 0x93414582690222) (w 0x13e436586f70cda 0xaea08dc30d09f6 0x4ae174867903d2 0x4ac3f984bd0235)) (q (w 0x16a208dc24d061a 0x7242ab85f707c6 0xb0435588b30cea 0x4440b78173057a) (w 0x9a4577806d00d6 0x1bdc386811b0526 0xc3409586cd0d96 0x14cc04f8823049a))) (q (q (w 0x1e8c5a584f909f6 0x1dbc51a89470e5a 0x1fbc37787230e92 0xafc37887e90fce) (w 0x26dc414880b0992 0x20b2035c007106e 0x13a45a6809f9406 0x1c41b806b105a)) (q (w 0x1ae0e085c4800f 0x79c10d8b171165 0x2bba08dc2c1057a 0x5ce0bb86571196) (w 0x4c1d783450761 0x7a607a848e8393 0xafe07a804700c9 0x14fa1a2c1910b19)))) (q (q (q (w 0x19421bec5430822 0x104612d83e38ac2 0xaf2299c25d0ca1 0xafc26d45578222) (w 0xdc2373ca910dc3 0x2a421dbc34f076e 0x9c432846f1857e 0x198e2ac86630b0e)) (q (w 0x1df245dc4b31175 0x118c24c477d897e 0x2ec07d81369197 0x29844c349798172) (w 0x27fa1bfc5fb06fe 0x122a4c1c7e10d82 0x12b424449b78a06 0x4c4078853e94c3))) (q (q (w 0x2bce15f848e953f 0xd8415f4b3f89b6 0x140c26d84ad136e 0x1f0c416882b1192) (w 0x254c32b851b0a3e 0x20dc4058af70606 0x1724dbc833104e 0xb9445980390dca)) (q (w 0x280410b80a50146 0x17623a80130266 0x85e1a8841d06e1 0x1fcc2588b478912) (w 0x20b428184d700ba 0x25f428d85251056 0xc0c4a989570d26 0x1f2c35e83a9106e)))))) (q (q (q (q (q (w 0x1f3437987c31266 0x26dc32a87cf0d82 0x20cc57b88331016 0x15540b8857480bb) (w 0x5142bb85fe8aab 0xe1c16081c5028e 0x1be43a387b10192 0x1adc000800504a6)) (q (w 0x149411e80591166 0x25f419f82e505c6 0x280434a89570d26 0x202c18187c70266) (w 0x1f143968937106e 0x1f0c49987cb11de 0x20a432c87cf0d82 0x166419883500ba))) (q (q (w 0x20aa0a3c17715dd 0x2a0a0e2c97d06c2 0xc0c0e24361896a 0x232449980590fe6) (w 0x20cc41b86590f86 0x1664198af7104e 0x2c5c36684570a89 0xb94171823d1166)) (q (w 0xc0c0998a01067e 0x14dc0d2833e838b 0xd9c02a86b1075a 0x232404284ab06ee) (w 0xfc08d89d280ab 0x9a403c84690072 0x1544114039849a 0x20ac0e287f30072)))) (q (q (q (w 0x255c349897d0a4a 0x1b0457b830312a6 0x1d2c46489330f12 0x1f343e7872d0d7a) (w 0x19543e287cb0f86 0x20cc02e882900b2 0xe641a88371016 0x15614c8133067d)) (q (w 0x1c41a86a70071 0x19cc35480068073 0x291c33b40598072 0x1d4c365405d8a76) (w 0x19ea08dc78714e6 0x2d120d2c4fb05d6 0x161c145866302da 0xcf20e2c7810ab2))) (q (q (w 0x22cc096833b0346 0x20bc2fd85fd1256 0x68e18185ef038a 0x7162cd86030389) (w 0x15d40cd819d0671 0x66e41785491256 0x20c436681a3038a 0x12244f085db06ba)) (q (w 0x1e44181859b0972 0x1b043f48a350e46 0xb9c33c81a50fde 0x13d441484f909c6) (w 0x6763f389470e16 0xec20d1c2991315 0xce457785390342 0x686145878b0676))))) (q (q (q (q (w 0x234a0e2c58f0cdd 0x15842e285c3039e 0x17c441888ab001e 0x17bc0d081c5105e) (w 0xd7441383031016 0x122c031805f0912 0x14de3f984e3097a 0x14dc0d081c50335)) (q (w 0x1fcc25e848906ba 0x20b40ce88270346 0x13d427485cd1052 0x1b04385867909c6) (w 0x1c8c3a48a35128e 0x1fa43f387ef0f22 0xc0c173880b0d2a 0x7844508a908337))) (q (q (w 0x136c366882907ee 0x138c27c84f509ae 0x2d0a0d0c70b034a 0x1fcc5a4853796a2) (w 0x1f844a386c10346 0x17f441888b30342 0x128c1ca882f0be2 0xc0c0ce84b30d26)) (q (w 0x13642258988833b 0x18c05380dd038a 0x128c02286e70106 0x12bc548890d0912) (w 0x68627184f51052 0x68c3f989510a6d 0x1c2c3f089470d82 0x20b4415819d0342)))) (q (q (q (w 0x146c29285230a3e 0xe402c83030336 0xac400388371016 0xe6011875c800f) (w 0x1b5202cc5510e7d 0x112c1cf419b91ca 0x1afc36f419d86aa 0x136638e87e08343)) (q (w 0x19229bc21b1165 0x11942674539808a 0x1ac61ae84888cc7 0x261a35fc6030b0d) (w 0xdbc530452b8a56 0x1c763278abc8dcf 0x6ea3a4c01907b1 0x12723c0c1890546))) (q (q (w 0x22ca1bcc46d06f2 0x3a236c43f0232 0x24ae2ad87c78aba 0x58a4dbc121011d) (w 0x2c62523c6d30e06 0x66c2b44abd8ab2 0x2c6612f800e8337 0x71a358c6b10ad1)) (q (w 0xb7a5a1c219028a 0xe9a0fec2d903fa 0x10ac01543a7869e 0xe0c1c288b4968b) (w 0x28c19a826c916b 0x1af437a87290352 0x4c4ed87710eea 0x2d260bb80710702))))))))) (q (q (q (q (q (q (q (q (w 0x17b601380250bd9 0x19fe2ed82ed0cfd 0x1f525a5c51f0fb1 0x16843374b4d945a) (w 0x9ee13d858c969f 0x193c13886670b11 0x2d4e30a869a96a3 0xe0436f86fd13b5)) (q (w 0x12dc153866c93b7 0x2c5437f816296ab 0x1ce44ae89fa8dff 0x11e24fdc1330676) (w 0x159649b873f0aca 0x19da5abc6031679 0x99a2b2c9470aca 0x7542e24b59860e))) (q (q (w 0xc4c569869296b7 0x2d7617386788627 0x28325afc4b50949 0x28325b0c0f301de) (w 0x2d8419d80ed01d2 0xcfc075833881d3 0xc461888ace96c3 0x126a567c4b1011d)) (q (w 0x1ca4135407580ea 0xd1e1a383e896c7 0x28a25b2c5cf0fad 0x1cca5b3c3810a92) (w 0x2fc16c4b698d6a 0x146c34a84cf05fe 0x196450e849c96d7 0xc540368268943b)))) (q (q (q (w 0x2dbe20a867696db 0xc5413481170d29 0x2dc62fb86d6862b 0xaa25b9c1930b19) (w 0x146450d4b758b3a 0x2de64a4865c96ef 0x19ba5bdc3630d65 0x256c19d4b7d8b2e)) (q (w 0x76c16e495b8cb2 0x2bf657e872096ff 0x2e060ea831d05bd 0x15ca5c1c2350659) (w 0x75416f4b85887e 0x2e262c98586970f 0x26625c5c1870b15 0x13b423d4b8d8fd2))) (q (q (w 0x13b433d4b8f88ca 0x944234873e9723 0x87410983389727 0x2e5627186768427) (w 0x1a7a5cbc2310329 0x18a434e4b998636 0x43c34a4b9b8d3e 0x186434f410d821a)) (q (w 0x1e062cb8780973b 0x2e7e1fe86070b85 0x126a5d0c4f51429 0x1a725d1c46b0a32) (w 0x149c34a4ba58d46 0x2ea618586d8974f 0xce25d5c5270935 0x114c1eb42398472))))) (q (q (q (q (w 0xd7c2a6856c975b 0x15362f8869286bf 0x12625d5c46b1755 0xe045d7c46b0a32) (w 0x2ece09080909763 0x2ed62ed82ed0cf1 0x2d6a5dbc6a30d35 0x2825dcc5590c2e)) (q (w 0x57c46740a180e2 0x147c29d4bbb82c2 0x156430a858c977b 0x27ee14e89fa977f) (w 0x2d25e0c41d0801 0x149c3484bc38976 0x2f1e2158370978b 0x2f2608180f905b5))) (q (q (w 0x2f2e43e814710a1 0x2e4e5c9824f0d65 0x2f3642c88df1091 0x256433d853512b5) (w 0xd962ec836492b3 0x1a2434282f512c9 0x44c0738b0692b7 0x2302073c4d3099a)) (q (w 0x10d429d81130442 0xda41b386630d2a 0x269439889330f12 0x1f143e187cd155a) (w 0x1cfa269c51b0caa 0x1acc48780c704a6 0x1b4436d88b30df6 0x44c01d80e30442)))) (q (q (q (w 0x13343318695087a 0x11c423941138e62 0x10b4081802a84a7 0x11ce257848888e3) (w 0x3a37dc7150fd9 0x230612f871584c2 0x1a4424c84410711 0x1adc3d843898a3e)) (q (w 0x2ab60eb85c8921f 0x2c1e1428b970505 0x2e5e2ce82a30cd5 0xe9e1ed83a707b9) (w 0x2f405d8045012d 0x1360268650979f 0xdc25e8c353178d 0x13d44e84bd386a6))) (q (q (w 0x2f5e06d84de97ab 0x25ca5ecc35306e5 0x147c35d4bdb8266 0x173c4e687e497bb) (w 0xe601c8458939b 0x15aa5efc5d90ced 0x36c16e4be18b9e 0x1954479856c97c7)) (q (w 0x2f9e0f7833897cb 0x2dc25f4c3570741 0x1a4436583090616 0xffc26b4beb8d2a) (w 0x2fbe18388e297db 0x1a4a5f8c2ed0671 0x14ba5f9c3090bfa 0x1d92297c9931266)))))) (q (q (q (q (q (w 0x118c4d247658886 0x2fde152866e97eb 0x13f617784fd0cf5 0x45634a81150935) (w 0x2fe6235852713ad 0x1942076c0ed0675 0x1dbc5c640498092 0x2fee1aa83a0971b)) (q (w 0x5a25fec51b132d 0x2ffe0df81bd0292 0x15d2600c23d0dad 0xc1c2a481770f36) (w 0x300e14d86568f37 0x1a42602c4e913a9 0xc2c34a4c078a36 0x902605c5251813))) (q (q (w 0x104c2a241ed83da 0x7d41a04c0d8832 0xda44d2434183de 0x304625e81c4981f) (w 0x11e2609ca510d25 0x2c0324acb9596 0x1a4c10e8aa6982b 0x182c4da4c178bfa)) (q (w 0x153c09f856a936b 0x27ce18089f29833 0x2b2a60dc1810501 0x1712565c9370f1e) (w 0x12ec2454c1d83ae 0x2da65b482f0983f 0x1e7a5eac54917a9 0x54c0c94b6396c6)))) (q (q (q (w 0x308e022890c9843 0x22c2454c39f1151 0x240324c2589ea 0x127c48f897c984f) (w 0x146c274853a9853 0x277e09689de9857 0x142616c51d0931 0x12c5d94c2f80be)) (q (w 0x26e64dc80369767 0x30c61ec844707b9 0x2fea4dbc04b136d 0x8ac59a4bfb8896) (w 0x2ab62b08aac966b 0x2d224fcc55113f1 0x15244e84b49851a 0x2e4e3248b9293a3))) (q (q (w 0x143e28780270a25 0x1f92289c25d0f59 0xa3c5f747ad8b4a 0x25be14d896e8fcb) (w 0x2fbe2e7860510fd 0xdca619c233006d 0x30d61ec83db0846 0x207c4348907100d)) (q (w 0xe0c39488f0986f 0x118c514864d070a 0x30ee07f82fc9873 0x129261ec1850501) (w 0x10a428b4c3f8106 0xbec27084d701f2 0x310e2a485689883 0x27fa622c22d0b95))))) (q (q (q (q (w 0x1fcc412828f0602 0x12c06e4c479046 0x1f843608c469893 0x313601285169897) (w 0x138426b80f901b9 0x31460928324989f 0x118c629cb4d0ced 0x315e20f840298ab)) (q (w 0x3166412824d1045 0x1e4a62dc24d18a5 0xe044c84c5d88c6 0x29044124c5f86ce) (w 0x88421e89c898c3 0x1c7c34a8691099a 0x17c43cd443d9266 0x318e4cf8a408e3f))) (q (q (w 0x17c44c84c6596ba 0x1c340e34c678702 0xf7c4824c698d96 0x293652689d498d7) (w 0x31b639f87e70d2d 0x273e2a584f5139d 0x31be534899f16b9 0x1f52638cacb0f09)) (q (w 0x2092361c6770d86 0x1ec0074c73800e 0x114c2e6805c80f7 0xe202ec6430c7a) (w 0xda407783850bb6 0x126433b867b177a 0x251c3c48a15141a 0x1f9c3f687630ede)))) (q (q (q (w 0x147c46e84630fd2 0x114c31d48dd89ea 0x4940284c758b9a 0x31e60b68aa698ef) (w 0xda63dc6110d31 0x136a63ec3230642 0x17c44184c7f8246 0x320e1c884a29903)) (q (w 0x2092642c5250db1 0x7c46424c8785ce 0x17e42b5836501e6 0x152c4f085cf13aa) (w 0x32262a486ac990b 0x134a624c1211891 0x1a7a269c4e508ca 0x2c0484c8b8c3e))) (q (q (w 0x32362cb85868123 0x323e00683fb03b5 0x324622583550801 0x1584649c22d03b1) (w 0xc0414888f0992b 0x170c64a85c691e3 0x170c11781d8992b 0x11404741d98b92)) (q (w 0x326607c8c48992f 0x326e27084ab09ae 0x12fc00d4c9d889a 0x327e2ca83d707aa) (w 0xe629d8a9f0071 0x23244f2864904d5 0x173c4e849199232 0x32861038168953f))))))) (q (q (q (q (q (q (w 0x12325f0c54b17c1 0x14040154ca38962 0xe4c4b84ca58a0a 0x329e30589b50b0a) (w 0x1834654c3930b15 0x11a445b4cab8b22 0x17c60f4cad88ce 0x181c3048036995f)) (q (w 0x32ce1698c929963 0xa34127816f16b1 0x2f9e0fa8be682df 0x32d634989571391) (w 0x2a5a65bc6a312b5 0x1a8c65b89c705e6 0x63e0c7832c996f 0xaa65cc307107d))) (q (q (w 0x32f617a8cbb85e6 0x16220e9c1d3006d 0x2ff2060c5870182 0x27c265fca0107d6) (w 0x29b235dc5f10d76 0x1fd2660c4b90b36 0x19ba661c29d0522 0x33162d084b90546)) (q (w 0x128a56bc2f315ad 0xa8c00d4cc7895e 0x34c469401b854a 0x2d12469c4db09ae) (w 0x2d16548847301fe 0x332631c86310419 0x2574499878914bd 0x147c3ed87d50fbe)))) (q (q (q (w 0x25cc4be4a5f89ea 0x25ce28f832f066e 0x24cc3c48a4312f9 0x25cc32c87c30f9a) (w 0x147c27a8a5f0cf6 0x290e0c4828492e7 0x2dc252fc611006d 0x5340dc4b718bf2)) (q (w 0x91431f414d82a6 0x25243854ccb8c12 0x3336223839e9293 0x297a667c9471571) (w 0x138c5954a5f8c26 0x12aa595c70b057a 0x334e0c88cd1965e 0x9220ecc3ff03b1))) (q (q (w 0x816321863b040a 0x3356306860f006d 0x6aa66bc08b0955 0x190266cc1eb047e) (w 0x33542c64cdb844e 0xc6401b4cdd8aba 0x2e22670c31719bf 0x2041434b898c16)) (q (w 0x32a2672c32319c7 0xe3c4524ca98c3a 0x2a42444ce78b32 0x1ecc03240a9891e) (w 0xc8c01b4ce9891a 0x320e2568c8299d7 0xda676c6f7018d 0x136415e4cef81b2))))) (q (q (q (q (w 0x33c603e82ae89b3 0x21ea12ac2551459 0x33ce50a847908ca 0x2a9a67ac5f50ae9) (w 0x1d3436f47978f2e 0xeae1c084630756 0x25a3a6c54b0335 0xcb267bc1210096)) (q (w 0x48416f4cf98462 0xfdc5734cfb824a 0xbd40154cfd8056 0x340617d84d699ff) (w 0x2202681c55d0ca1 0x1aec4484d058a3e 0x194235dc89f112e 0x147c43e4d0784be))) (q (q (w 0x227c28f88829a13 0xaac5e782be9a17 0x128c18d81370916 0xdc41e683d10b3e) (w 0x3426b83ef0896 0x2f3e26d80d30066 0x227c32a88f31229 0x26143d64d0d913a)) (q (w 0x2254447889b0a9a 0x343e3d68830930b 0x343c44b854d1121 0x1f143e1878f1266) (w 0x26166868985161a 0x167c1ae868b05fe 0xfbc1fe83710b22 0xb1c5e7800d09ae)))) (q (q (q (w 0x343a5e7cd0109b6 0x24643c64d0d8f22 0x1eb40bb80710526 0x224c42588090702) (w 0x208444c889f110a 0x107426b482190d6 0x2f3c48cc59b06e2 0x37426e4bcf801a)) (q (w 0x241b982fb004e 0x13765e78033001a 0x34464288463109d 0x19422bac5510ae9) (w 0x341b84d1382a6 0x345e3c78d0e9a2b 0x345468cc3cd0915 0x136c1f780dd01ea))) (q (q (w 0x2f3c019800909ae 0x1c42c44dd89ba 0x345607a80dc979f 0x346e11a822d0b89) (w 0x34763f888cd0fe9 0xda68fccc30cad 0x34641b84d21863e 0x34962b08d1a9a47)) (q (w 0x349e11382351495 0x340a0d1c3eb0345 0x1dac26b43eb84be 0x31fc01b8d2509ba) (w 0x245444f44dd89ba 0x224c4e18bd4922b 0x270e43c886b113e 0x1942692c7dd16b9)))))) (q (q (q (q (q (w 0x3452694c00f06a6 0xb446944d15808e 0xb443284d2981b6 0x34b606d800e9a57) (w 0x832697c1670419 0x18e42cf816705f2 0x10741a88d229a63 0x136c0918d1509ae)) (q (w 0x108c2304d019a02 0x17c44484d238792 0xd3c1cf4d33912e 0x68e0d18a409a6b) (w 0x319a69bc08b001d 0x219c440888f0b9e 0x20ba633c8951136 0xd440074c819902))) (q (q (w 0x137469484da9a73 0xd419244dd9a02 0x2d413b80bc9a03 0x214450d87f6817b) (w 0x28dc4fc4d299a22 0x20fc5e588149a77 0x24cc34a88369797 0x128c25b89b69a7b)) (q (w 0x34e426b4d3f8956 0x28dc2a64d4191d2 0x8d45768c949a87 0x85c68a8d189a8b) (w 0xda68cc4d709b6 0x2fb40074d47917e 0x23a40074d4991d2 0x3e409180dc9a97)))) (q (q (q (w 0x2c6a7c4e11a9b 0x354e17d89bf1aa3 0x16444ee4d5589ba 0xc43b584e101ba) (w 0x13746aa8505006a 0x35663bc86509aaf 0xcc091876b09c1 0x201a6aec0371ab7)) (q (w 0x1f144a3867b13f6 0x23943d649fb8caa 0x225444d85cf1a4a 0x83417089fb10ae) (w 0x1a640ac814f0c72 0x2f42c886110ac6 0xbfc19281371ab2 0x355c6ae859b09c6))) (q (q (w 0x10a41ae837107a2 0x140c24084870a0a 0x35546ad84dd194a 0x2c1a88d4e817b) (w 0xaa205ec4dd017a 0x312427049fb816a 0x166c69344a98952 0x10a405e850306e2)) (q (w 0x13746aa80351a46 0x137401a876b1aa2 0x85c6a883709a47 0x2f46ad832a9a4b) (w 0x273442c40bd9a46 0x336a4e6c00710aa 0x349c1954cdb846a 0x141424084a89a47))))) (q (q (q (q (w 0x12a62148375042e 0xedc25483cd0945 0x3492254c4dd0852 0x51c4234d258852) (w 0x195c42b881d111e 0x215a0a3c72312ba 0x5cc40f4d278e16 0x216442488911136)) (q (w 0x19042b08d3082e7 0x181411682271a36 0x208c4718bca9a63 0x195c68e87c31192) (w 0x51c3ed882f1a4e 0x14412587bd02e6 0x47c09180b5001e 0x31f4698832518a2))) (q (q (w 0x24042c8859f05fe 0x329456e8b1f0c0a 0x22ac1b984870a06 0x10a41db84e30c0a) (w 0xf241e883cd0952 0x51e26e80bd1a4a 0x1421b9c051001d 0x494091800f04ba)) (q (w 0x166c1938d230822 0x121c1b581470a06 0x137469283c91aa6 0x56c00740bd817a) (w 0x214403887f6828f 0xf46003885a84bb 0x12a600583ff1a9d 0x21423dec2951199)))) (q (q (q (w 0xb0c10648cd93ee 0x26fc26e4add859e 0x345e68b87c4937f 0x348e4198d1d8caa) (w 0x171c693c3fd006d 0x20d469181d10c0a 0xdc418f831d0b22 0x3294281842906ba)) (q (w 0x348e26e89bf017a 0xdc65883fd0b8d 0xc644c281d11a63 0x18ac56e498585fe) (w 0x18ae0e886510b8a 0x2b76327856106e5 0x1944315825f02cd 0x49406c8d5b15ba))) (q (q (w 0x1aa466d8985065a 0x140c24380bd06ba 0xf2469189bf194a 0x137421483710b22) (w 0x18ae68b8af48793 0x21fa4c2c8c10ca1 0x167c1b849bf8a3e 0x137421483c91a2f)) (q (w 0x348e22880368793 0x13826a7c1d10b91 0xd4405e8d2b9a56 0x2dfa1e4c3c906a6) (w 0xdc25bfc31704b2 0x10a41e48d518b36 0x263400743c989ba 0x263606984e089bb)))))))) (q (q (q (q (q (q (q (w 0xf241a983511a55 0x275452240bd817a 0x2f45cd43c98cf6 0x3464019876a9a57) (w 0xc040b94d1989ae 0x226c40f8849052a 0xc0c42a417390b2 0xdc421484d69aa7)) (q (w 0x22bc4ea4d55842e 0x245644c889f122a 0xbea6abc4950e7d 0x25f217dc4d71a32) (w 0x3a68cc87f1aa6 0x2c7c007406180c2 0x168c30187e29ab3 0x2bdc4b34d5d842e))) (q (q (w 0x35866958c729abf 0x3a6b1c1770f2d 0x33c6144828119e2 0x33406b8d590055) (w 0x35842cf8d549acb 0x15840e985c49ac3 0x359e022800e83a7 0x18145db4d69894e)) (q (w 0x35ae1838838976f 0x66a6b6c44d0ed5 0x35b426b4d6f88c6 0x72c2e24d718d3e) (w 0x4dc5e14d738c36 0x35de0b2815a9aeb 0x35e62e1822f0b91 0x2992694cd291071)))) (q (q (q (w 0x26926bdc463049a 0x20f2078c47d01e2 0x13d4436447d8602 0x21b44eb885c9afb) (w 0x275c4214d7f90e2 0xc045e54d819076 0x27925e5c851107e 0xaac0594d838702)) (q (w 0x35ce6b9802a9b0b 0x361e43f8a1b1005 0x362643e8a1b1001 0xab600e82ad036d) (w 0x51e2e28c33028d 0x21e2466ca691199 0x341444e4b319662 0x362e18188529a0b))) (q (q (w 0x363642c84f5109d 0x3a11dc23b10b5 0x17c46c54d8f8096 0x21ca6c8c6951aa6) (w 0x364e44b887f1742 0x25a26cac3031099 0x19ea497c5f1125e 0x5dc4884d97990e)) (q (w 0x318e631870a9223 0x220a6ccc4f51121 0x36644384d7d9afa 0x367627a88349b37) (w 0x34526cfc61b006d 0x135c26d876b0066 0x368e0c882809b43 0x20f267ec60519f9))))) (q (q (q (q (w 0x21c440988730e3e 0x21fc38f883e9b4b 0x1b6238fc87d102a 0x27d43d64da7982e) (w 0x36a627a887293eb 0x21a432a8551125d 0x227c4488883112e 0x75c16f492f9136)) (q (w 0x36b609988009b57 0x27da6d7c3071085 0xfac0074db19902 0x36ce6b084db01b6) (w 0x1e3c3e985cf1069 0x36d641986550f8a 0x35726dbc2610ca1 0x21126aec5910b26))) (q (q (w 0x34c0154db9860e 0x36ee26b84db083a 0x226a6a0cd411ac1 0x20d24fac89513ea) (w 0x36f63e2878f1a1e 0xbcc4198dbf961a 0x36ec2cf81cd05ae 0x97c05e835d1aaa)) (q (w 0x35066d98d611a82 0x27d61708dbf13e9 0x36ce40c85f11035 0x24cc6ddcc810d21) (w 0x1ee40a34dbf8f86 0x36447488fb040e 0x230416b414783a2 0x234c1fe81d1028e)))) (q (q (q (w 0x358405e84d709b6 0x97c6d541479a82 0x15dc32389d68f73 0xb542e448fb9326) (w 0x36ae0ac86509a83 0x51a54cc6a51531 0x265c42241479232 0x36d66da88309233)) (q (w 0x32ea6e0c46313ad 0x1a4265dc68b06da 0x152c44b4d919b22 0x1a442f889189b87) (w 0x34343f48dba9b8b 0x1f4c4184d0d906a 0x371e27a883c9b77 0x51e0a3835109ad))) (q (q (w 0x372612f81cd05bd 0x372e6e4871503f9 0x24cc32a86911139 0x365c3ed87d512ba) (w 0x365c41a489d906a 0x373e3e28dcd928e 0x36b429f4dd18caa 0x218c488883a9b5b)) (q (w 0xdd26e9c84d1022 0x13546e54dd58b36 0x7f26e5cca50b92 0x372c32785611a5a) (w 0x34e26e5cca503a2 0x13846e481fd04c2 0x7344fa82d69b93 0x372406d800f04be)))))) (q (q (q (q (q (w 0xd746b08d171b96 0x140c6528429017a 0x233444f41cd828e 0x1f0c4a389331b2e) (w 0x227468286550f8a 0xd444558d4f0bde 0x36c443f489d86a6 0x251c49986770b9e)) (q (w 0x319c32a87c50f86 0xdac44e8915125e 0x3294271835d039a 0x128a0e6c1470a06) (w 0x120421481cd076e 0x23320e6cd2b028e 0x2f3c1e88d97133e 0x138c4558d4f0bde))) (q (q (w 0x2f4c6a88503194a 0x10a41db8cc70b3a 0x7342cd8217028e 0x1c7c28f8d0c913b) (w 0x33dc09b80b51042 0x273400f8a7b01b2 0x138c1ae84e1113a 0x140c24385050902)) (q (w 0x166c2ce8bd3042e 0x51c21483b7198e 0x251c6cb41cd839a 0x2f45cd81cc8e3f) (w 0x204c0bb883c817b 0x208607786ca839b 0x21fc41f81770ae9 0x361244ec81510fa)))) (q (q (q (w 0xc0c11d48cd803e 0x24be4ea888c922b 0x20cc4158bf51051 0xedc271835d0946) (w 0x51c2148375079a 0x51c2148dd5017a 0x35746da40bd817a 0xdd21e6c0bd06ba)) (q (w 0x140c05e84290b22 0x13820a3c147079a 0x51a1bac03701b2 0x22520a3c0bd0b1e) (w 0x31321e6c88f13f2 0xfe401b49cd8052 0xfe61fc800e93eb 0x2b02626cbfb0955))) (q (q (w 0x18245ad4ac19a36 0x40c20f851696b7 0x7f416c84e1194a 0xaa633c0db11d2) (w 0x136c26b80d307e6 0x34166b3848c87e7 0x1a4a686c38d06b5 0x9845f149a19342)) (q (w 0xb7c11b8cee97c7 0x15344df4d1784be 0x253e499894f1a12 0x21721fcc3f909ad) (w 0x136a4dfc86909ea 0x4bc36c4d2b994a 0x45c08780a2825f 0x45e06884da821f))))) (q (q (q (q (w 0x2bce6958ca515e5 0x12926aec0f909c1 0x15ca1e0c4ab0782 0x1f400745538aa6) (w 0x1fae3d387ea80fb 0x3a6b0ca69109d 0x135a6c2c08b071a 0x251c4ea84e318d6)) (q (w 0x12b42514c6b8f46 0x20bc2f88c6a9b63 0x20d44188b0d0f8a 0x16c42e98b429b6b) (w 0x95c00183e90b52 0x1c3c3a08b390e7e 0x14442aa83030ba2 0x1324405882908da))) (q (q (w 0x1f143d1878f1516 0x17c46af89f9087e 0x1f0c499854d043a 0x2c343e588ef13e2) (w 0x123c25d82be84af 0x136c31881470912 0x168c12b850311fa 0x95e418882f1b6a)) (q (w 0x10fc249834b070d 0x10ec27583468697 0x241420a81f101e6 0x29345f087ad13c2) (w 0x1e8c4a387e90f22 0x11da21dc6910fce 0x257460144938a4a 0x17642b444eb8fd2)))) (q (q (q (w 0xe1c2bb45b186d2 0x520b8c00502e2 0x7d436481ab0ee6 0x1b6c3a8816103de) (w 0x1a3c18485550926 0x7be14d85250a46 0x5c423b8be70ea1 0x1a4c2fe86db0e8a)) (q (w 0x1494291851f03de 0x13f45d445558536 0x2da458d88b28ee7 0x4c42a04a4d8d9a) (w 0x1506366845909f6 0x2f61ae8a3d0179 0x22cc22c810d0a85 0x28f601186cd0eba))) (q (q (w 0x5c258dc4f917bd 0x8fc5f841718e8a 0x2f7e1fb842e847f 0x310a5f8c8db11a5) (w 0x251c3c785d916de 0xbbc076867a96df 0x1f3c36087c5128e 0x36d60e8802a81db)) (q (w 0x2a9a20cc4190ad1 0x19ea0bac1750bfa 0x22cc36684fb05de 0x251c6e4c5230a4a) (w 0x2dbc3e588ef02ea 0x372e3e2878f1682 0xea46e5855510ed 0x1f0c49986bd126e))))))) (q (q (q (q (q (q (w 0x1f143c787cf0d82 0x15563e588ef0a92 0x149424981710db5 0x1f1449b851f0a46) (w 0x1f2c47781750a92 0x372e22c854482e3 0x168a6eac75701d6 0x37222aac6550aaa)) (q (w 0x24cc4f48c170bb6 0x1f0c4a38b6f11de 0x207c32a87c50f96 0x1b622aac5551026) (w 0x278a6eac6d71baa 0x159c23f89a501de 0x8740d3456782be 0x69e5948693042a))) (q (q (w 0xa7c42183611001 0x37542b381a7052a 0x149433d85d90bb6 0x366468489e90a46) (w 0x251c35e89330f12 0x1f2c3e187cd126e 0x21c444886550f8a 0x168c1d485551032)) (q (w 0x5c61d48170834f 0x1af449b81ef17cd 0x1f2c47787cf0d82 0x5c43e2878f0ea2) (w 0x103c62141718752 0x1e3c0998c0d0a8a 0x7be3e687890f8a 0x85612c8ad717e1)))) (q (q (q (w 0xc0c183884f107a 0x5c4414429585fe 0x2d820b8c29b0cae 0x1b5c36687170482) (w 0xa7e34985fd1166 0xc1c40782151019 0xb722aac2ff0606 0x97c5cf8ac119de)) (q (w 0x23445f1800f0ac2 0x177c5f881d105e6 0x7bc02d86ea8acf 0x124c58b80210002) (w 0x24cc3e28937053e 0x1b943e786c10f86 0xa7e29285231166 0xa7c0f58be70ad5))) (q (q (w 0x1b043e2878f0a92 0x1fc214fc6550f9e 0xa4414e880d06c2 0x155453485fd053e) (w 0x1f0c4998567101e 0x204c28f8655102a 0x303c366417182e2 0x5436286c7162a)) (q (w 0x1540af81a90a6a 0x2ca410f8b61067e 0x149465a8693047a 0x362c10a8dae80ab) (w 0x58459441a985fe 0x6a45348055196a 0x159c42985250b4a 0x1f3c35e89330d82))))) (q (q (q (q (w 0x195414d87cb0f86 0x69c0b8881910e2 0x15612b85a30752 0x20d44a38b6f0ee5) (w 0x1f0c49989870d2a 0x1f2c47781750f8a 0xb5c0698db482c3 0x2d0441a417185b2)) (q (w 0x300c3e2878f02c2 0x1b5c3ab854082c3 0x261c34a830b1166 0x58443b8bb516de) (w 0x23bc499878902ea 0x1f2c3e187cd128e 0x168c1d48c030f8a 0x176c51e416180aa))) (q (q (w 0x1e244f48c17130e 0x251c5b788ef1266 0x1f0c3e6895d14e6 0x207c32a87c50f96) (w 0x168c1d481611026 0x57c0d5416180aa 0x78419a801508ee 0x138c46d853f12de)) (q (w 0x5636b86c50536 0x9640b88ad719fd 0x69e412882302e3 0x6ae1fb845f085d) (w 0x265c1858015034e 0x261c2ef83a912a6 0x15a200ac69505fe 0x1d5c22c83690826)))) (q (q (q (w 0x14fc29d810d0dae 0x117c283842e834f 0x5210ac5df07ee 0x24dc35e89330f12) (w 0x1f2c3e187cd0bfa 0xa6c60189670f8a 0xbfc0b8883c802b 0x213c4998695132e)) (q (w 0x5c660189530f86 0x5c214fc4d505b9 0x177c0a38215002a 0xac17a868a802b) (w 0x28f400381e1101e 0x69c27184f309ee 0x152434889870bfa 0x1f343c789330f12))) (q (q (w 0x204c32a87c50f86 0x51c10a83a9002a 0x95c2d181610bbe 0x171a00ac82f00aa) (w 0x15665281d1053e 0x190468583bd1b61 0x15417082030cf6 0x32940e885c50c9e)) (q (w 0x1562d186a909c6 0x2fb44748d5911a5 0x5434985ef00aa 0x36c4685405584ae) (w 0x2d045b78dc882c3 0x1a3c2b9837702c2 0x251c2d1801500aa 0x5d42a487c50f1e)))))) (q (q (q (q (q (w 0x195463987cb11de 0x305c6e4405592ee 0x2dbc4778933176a 0x1f143e587c3128e) (w 0x15440f865502c3 0x152405e848e80ab 0x329469588a11366 0x95c00a80550bc6)) (q (w 0xdbc280842e80ab 0x2f62f083f708be 0x5405e8055105d 0x150202ac5a304ae) (w 0x20d43c78b6f1682 0xc2c45986d70eae 0x17f449987890d2a 0x1f143e187cd0bf6))) (q (q (w 0x202c1d48b0d1abe 0x15641785a300aa 0x122424784bb0dc1 0x140c2ef814702e3) (w 0x168c12b801500aa 0x157c1ff8d0c802b 0x5d665288d280ab 0x16c40d3c8af13d1)) (q (w 0x98463342158bb2 0x158412f88d684af 0xcd60fe8d2a853f 0x5441943bd81b2) (w 0x1a4451b83cc802b 0x223c44a85f10876 0x6044518796879b 0x2c7c0ad85ef02da)))) (q (q (q (w 0x11de2b0816504be 0x2c7c6bb85ef18f1 0x744007856104be 0x27345f688e9105e) (w 0x181c30483748927 0x292a279c3f70b8e 0x2d6c1ba44f788c2 0x15062af83ff173e)) (q (w 0xb742aacbe31631 0x145a2b3c0d30206 0x13ce2a0856709e6 0x9846338c77006d) (w 0x13841fe800f0acf 0x1372362c10101a6 0x754362851707ee 0x234c2a084f303ae))) (q (q (w 0x19543e588ef0926 0x65c1564493802a 0x32c42b3831900be 0x1aa4230864119b6) (w 0x2f8c270820707fa 0x3c06d826118ce 0x91c0e880290a82 0x5d40e8847702ea)) (q (w 0x542cf8493105e 0x124e1fb8aac88ef 0x22444348c8910ed 0x19dc27188d289bb) (w 0x1e3c4a384dd0b9a 0x178c0ba86550f8a 0x542cf84770b9a 0x13ce385884c88ef))))) (q (q (q (q (w 0x1dda320c70b10a5 0x365a362c55f07fe 0x73c10646c789c6 0x1b96007816582ca) (w 0x17bc5344751944e 0x1d446c6800f163e 0xff465884f68ea3 0x1d4426d84d701ae)) (q (w 0x5412380290b3e 0x1f144a389cd17da 0x13de32a87c31266 0x136c26b8c491899) (w 0x167c4e684f71a16 0x13de0128477002a 0x20941758da7105d 0x19dc2ec85230a4a))) (q (q (w 0x251c47789330cf6 0x19543e287cb0f86 0xbae23b81e109c6 0x91c00782f902c9) (w 0x11c247416597da 0x5417584db02ca 0x20d423b84f7028e 0xbae30481d282cb)) (q (w 0x76227bc16110a5 0xda0ecc00d0abe 0xbae2b08b9f05d6 0x252427a816110e1) (w 0x58632a847709ee 0x135c1fb88a1091d 0x281a3a8cca51a56 0xb0415d86d101ca)))) (q (q (q (w 0x504553868f0bfa 0x192c23486ff027e 0x2c04078838a8ee7 0x132429185250ee6) (w 0x24dc1b388590b4a 0x7cc3e588ef0e5a 0x19543e2878f09ba 0x21a44488549141e)) (q (w 0x1d440b0838b90ee 0x11dc00a859f0332 0x21c20b0c165028e 0x149427a84f91b4e) (w 0x19e433b82e90a46 0x23bc4a3838b09ee 0x1f143e189330f96 0x123a0b2c0e10caa))) (q (q (w 0x135c07a82e9842e 0x6640b28ca51a56 0x173423b80150b3e 0x5860b08ad90bc6) (w 0x17c42fb8c8510c5 0x20c44a3878f18d6 0x5432a859f0f8a 0x7942b5416582c2)) (q (w 0x5f41868b430ba6 0x1d04383840d028a 0xdec08c86db0e1e 0x153410e843f08da) (w 0x23bc49989f113f2 0x1f2c3e1878f0f46 0x34cc32a837b8f8a 0x594448889710d2)))))))))) (q (q (q (w 0x542cf81990992 0x1b920b0c1611516 0x20ca0b2c1d117c6 0xc2c36b416182c2) (w 0x95c007411b8236 0x11dc0b08c608617 0x306a1c5c83312ee 0x34cc3b0446d84b6)) (q (w 0x282c0f8867888ef 0x251c08d84dd8bb6 0x219432a87c512ba 0x1a544c385f10bfa) (w 0x11dc54589770d22 0xd9426e8bea8237 0x1e3c4a3893314e6 0x19543e287c312ba))) (w 0x2a2c08d8863111a 0x58400a859f08ee 0x11b8716 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,17047027771),(10,76775940180054684244181119),(13,136901614297225),(17,224855228514332),(23,222656339492894),(28,871538200808220889434355499029),(36,15167824019),(38,15167840403),(42,8670956121172873871555),(44,1878059875398467634),(46,77380034150447231890341980),(48,959373384130732181),(53,1071986469458690091),(58,12617996332616565317663),(60,421968579764885573702909716409178833223698),(61,873787398823288983),(62,873798943896707223),(72,963877533245440151),(77,1153058409308299417),(79,210021351678011),(80,84628017358724685541613588),(84,990909029164458135),(94,1058466323251175625),(96,70126220951341722899071142),(97,140754200355000),(98,140754468692181),(115,57491017589530227767376192838092308498),(116,102770500975310554949681181),(118,1697925783156621341),(120,544982289659494429),(134,210015244001311),(135,10330604554030355259400),(136,1270064574820999191),(137,567654461237064957555474871973295283519509),(138,115465033918152339079446559),(139,120960977182867),(141,628949711434243427018411597945),(149,114859537981652103437107245),(151,23576857594774247088308249),(163,129758010237125),(165,1400997),(166,8560095491302897246344),(176,628949711434243427018411597919),(178,4787230564476105156161846608502953),(183,1396185707164540963),(184,990912328840585412),(185,76171477256712379035877500),(186,1058466323251028140),(198,127558852403363),(199,76775312801574203954585758),(205,486442641329258546),(206,117661368910023),(208,187473309876274),(209,4686035996356653686809),(210,208915598368797),(211,196271215050837),(212,76473229096288258131542079),(213,71335294317890093100638404),(226,136904701575352),(228,6653437517734143567478510691098649),(230,7822239234750920949799),(233,8781713157804248031390),(236,8707921669112951423148),(244,990909029164490907),(245,1441185969377484837),(246,1369127825113989160),(247,1697913690542153753),(251,11437553315291949621270),(253,129208120066218),(254,855786745484386458),(258,9445804950007913496744),(265,1441184869865873447),(266,68726054101069),(267,13624737989),(284,1441249191698858040),(285,1144016572148334655),(287,11806479191216153272361),(297,218259165700130),(298,1860040527677186067),(299,1135027515372822675),(302,7896044216645155479575),(317,71939609680754869964038323),(330,76473229046744813939621951),(331,589329584920319404785757773849),(335,1071985916682657955),(342,614078712491936917093268881560),(346,24483552081083509158166556),(347,140754468823260),(351,10403119253),(372,990909029634605204),(373,1062978719373877406),(380,16912982202),(381,8634125686170224992442),(389,9298145408133388263586),(392,210015244214303),(393,115463853326510728799469615),(394,115463853326510728799469599),(403,139650796044470),(404,1121514519010992287),(410,8080633275471568978074),(416,1441211807900737568),(418,8781690634857772146863),(419,12175256455500821782597),(421,1468225710895726663),(422,129660910084843282132140099),(431,195717969240100),(432,118210990366873),(434,1603350193397932105),(441,7158138430403755819156),(442,986401581649322158),(444,1540278906216013846),(445,62642445439762975481664785005347938344),(446,193520355352608),(447,4685936919366223913033),(452,7748727318113949533057877208006722),(453,628949711434252435867672731775),(467,574473699433001613256558190728),(469,255045269985485213823152980018),(475,128106796474565),(478,8080633275471568978079),(480,128107534688406),(483,8781713147908308115632),(484,1711496513744511068),(486,614088990132070371943286292570),(488,139650460352638),(496,856686849419560108617013616683),(497,15772041379),(501,15503679651),(505,990912327632511148),(508,990912328437612690),(518,7343049350197241128486661276581930),(520,15772082339),(524,1603335349655412804),(531,130306155331784),(537,1153060608599883932),(538,1720568580225597519),(539,115465402853033813605998624),(541,569490806078229164146473779271),(542,8376949635118416150647697652203550),(548,1153051262549876912),(554,209465488687166),(566,855785096552456355),(568,130306960498860),(569,1121517267924459716),(574,954863182198333499),(585,8707921669113622519971),(596,8670965130570749173946),(617,69827109281877),(620,14056698240332883968026),(627,995415378645057725),(629,25703686185),(633,14020426318207704072264),(638,208915598581789),(647,138553297944788),(648,13208440772759499759657),(649,968378385838825619),(661,1720444883556851791),(663,1860056470931521615),(665,15168102547),(667,1765472082059419678),(668,85772108750997),(672,1062978719374139579),(678,1720444883825385534),(681,1612349146650951747),(682,8080547705979137319082),(683,6369374840931900075437193016082455),(690,15385147558010427162674),(691,623987976089356386662974914707),(698,1612349146919657510),(723,90069069184355891866329122),(728,1603350193397997645),(744,195720251088973),(754,139104127639708),(758,138554371817629),(789,70730646769477212661817412),(793,140204713124055),(800,14020561426196525269084),(806,237501088940082),(814,25233924151),(817,12765570287955625025562),(831,208915598639149),(853,213859441066002),(854,1603340847549161545),(855,216058464321554),(856,13135072691160773132386),(857,218257487577106),(858,220457182003228),(859,224855362748446),(860,544986138151632969),(861,76776087758510867172016166),(862,3481897),(863,1058473471284887718),(864,3547457),(865,4686036004055584309303),(866,1071985918628880557),(867,208922041860221),(868,3252489),(869,213310356422684),(870,216059135492124),(871,217708402933788),(872,220457316237342),(873,222656205258780),(874,233103042428978),(875,213860246470686),(876,2878034374362090684444),(877,217708537167902),(878,231453774987314),(879,235302065684530),(880,120960977141909),(883,990910129817362633),(885,841824919265624663074185379860),(887,3449113),(888,9187469458837173657752),(889,3514649),(890,3547417),(891,3186971),(892,3219739),(893,3137883),(894,3514711),(895,3136320315491635994658),(896,3219749),(901,208915598639163),(902,3186987),(903,3219755),(904,17614096474918247351157474233877225490),(906,106665178718370),(910,71939757146614470708412578),(911,229260657664092),(913,3449143),(914,2941239),(915,2810167),(916,3547447),(917,3383611),(918,3416379),(920,3416411),(922,8560329699925742239912),(925,16712015974),(926,1053968769662468258),(927,229254751731762),(928,3219787),(929,7932955736791659724953),(930,3252551),(932,70125667436420724566597785),(933,3481929),(934,486447589131583538),(935,3187019),(937,1585335794620014665),(945,3449173),(946,1540292101295194191),(947,25703686200),(949,128656686538949),(951,3449175),(955,1071985919098699949),(956,13020618931),(958,1121523314298650777),(960,9187518980837935972488),(964,3514721),(965,136901613240344),(967,3416421),(968,3449189),(969,3984960641266122113097),(971,544996034964029478),(973,572017632728244265),(974,66527836299334),(976,3121515),(977,3416427),(979,3481963),(981,3187055),(982,1603407919570575428),(985,118761551593629),(986,1860040527677186103),(987,9298140916629932441796),(988,1058450378587398298),(989,8043600154838470156311),(990,4464575970687882510377),(991,1071984270166769859),(992,15772180658),(995,127008828309650),(996,1157554312488698058),(1000,1720444882952609847),(1001,195720318378052),(1003,563016481123041336),(1004,1720477324451766366),(1009,1071986469458731210),(1010,11437553330685045260313),(1013,3137899),(1040,1747438440955609109),(1102,886435798775245876927977603158),(1104,112161730027669),(1105,12214804537),(1106,8560329690579088072873),(1107,972895730301067417),(1108,4706091024657542326584349174341795),(1109,1071986469458452675),(1110,4464553466435654320178),(1112,563016481123303480),(1113,215509513912350),(1114,31133049908326391303356434),(1115,31132717844420014532444178),(1116,8338914723447854104771),(1117,136904701567177),(1118,1720444884026351671),(1119,129207382008015),(1120,13020651699),(1121,3375225),(1122,544996034964373542),(1123,195728975896674),(1124,3383607),(1125,1540282755446382662),(1126,614078712491900883347575062676),(1127,2804202360970796040210),(1128,1062978719374139562),(1130,968384434092056726),(1132,1139541013624758459),(1133,139103053766828),(1134,14130777986340582252629),(1135,11437247068867953836070),(1136,15772475570),(1137,93694961032856553415655449),(1138,3481957),(1139,1396148323836420134),(1140,120960977428627),(1141,8154316667325106069658),(1142,140203705983135),(1143,3481959),(1144,6287846589754574833312758975881266),(1145,3088741),(1146,17114833134),(1147,17114833103),(1148,140201558532283),(1149,1022646675111032281760608600102),(1150,140754468700379),(1151,1630363545428901930),(1152,17114800366),(1153,131404995747998),(1154,1630371791967707210),(1155,1153058407294771353),(1156,1071985917487964323),(1157,131404995608734),(1158,136903627808918),(1159,201765618565150),(1160,1396172513293557801),(1161,76170997623371307947630762),(1162,1144016572147818555),(1163,1603335349118509092),(1164,14094366414690983952478),(1165,968391031363518614),(1166,1720444882482815007),(1167,3137879),(1168,38387453479846891630411838),(1169,108211478892380371997573199),(1170,1040449725718405270),(1171,544992184458739750),(1172,17114833127),(1173,15504007314),(1174,208915598630972),(1175,14020579464784290562140),(1176,544996034964373574),(1177,3383679),(1178,4686017981958144327735),(1179,3416405),(1180,27918278712),(1181,129207314702490),(1182,227057674862654),(1183,210015244476478),(1184,33249260510082084213694514),(1185,1153058408234655928),(1186,1121523864994226360),(1187,3416445),(1189,563016480049299512),(1190,129207314800794),(1191,15238064573655093862462),(1192,136903627563161),(1194,155585995964444),(1195,210015244378174),(1196,4612231006213263294520),(1197,140754468700347),(1198,3449209),(1199,28412966863741869399400473),(1200,990910679573176521),(1201,140754200223945),(1202,16980484252),(1203,572023680512278584),(1204,13208364209366475923529),(1205,140754200355032),(1206,1585335794620129312),(1208,113262516822174),(1209,572025880273674325),(1210,572017632124567584),(1211,3137657),(1212,7969822189045649948808),(1213,9445777915215942836400),(1214,210015244443710),(1215,8781695141208057634985),(1216,196819494158374),(1217,14056981968208919986201),(1218,15168192699),(1219,1720444883556876367),(1220,1035941177416278213),(1221,11806488233050225704985),(1222,120410080764061),(1223,71939794188723605458084010),(1224,495455339551440964),(1225,3383639),(1226,4685936913318104604734),(1227,210015244501047),(1228,210015244443703),(1229,17114800363),(1230,1121523864993988761),(1231,3137917),(1232,4686036005156035461182),(1233,210015244632119),(1234,544986138151632964),(1235,1720444882482847799),(1236,1044962122311327951),(1237,69827109306430),(1238,3407993),(1239,3121273),(1240,6789226075724801400982),(1242,1148544913740734630),(1243,100065961246871),(1244,71939646596776409353797790),(1245,118211527385238),(1246,9445777927860393476271),(1247,1135023667752443976),(1248,70126220951332925597876386),(1249,76776087758510873078464638),(1250,70126220762173494508462216),(1251,140754468643004),(1252,4095654622004349616158),(1253,68727597785173),(1254,138553297895597),(1255,563009334230556740),(1256,4612172463818167459913),(1257,4464526443738177142804),(1258,208915598762076),(1259,12618036868861838114889),(1260,1261038683667218440),(1261,255045269985471699174772064281),(1262,128658296758419),(1263,351322555464122401),(1264,208915598762044),(1266,13208332681418425950249),(1267,139104060145757),(1269,208915598762069),(1270,93694961019345754533543961),(1271,1751948089373245458),(1272,1612358492768493606),(1273,1396148323836420118),(1274,986399931912011934),(1275,210015244632151),(1276,1612358492768493638),(1277,534846016505812990894424621192),(1278,140204713017564),(1279,11806479191216354689049),(1280,11806488197316097802265),(1281,210015244476475),(1282,8634062628077853401235),(1284,8781690634857772146851),(1285,66527702040612),(1286,1531274456680013844),(1287,544989436686442532),(1288,9187302805307043135638),(1289,210019539738718),(1290,1531274456680013892),(1291,1531274456948449353),(1292,1022436976006627531),(1293,12617996332616565317657),(1294,4464503924089967542294),(1295,193520355475481),(1296,187473041522713),(1297,188572553150496),(1298,3468402264857372975129),(1300,3615985224646304251954),(1301,128658297348243),(1302,227055728476210),(1303,8006720191787879833747),(1304,1612349146650828835),(1305,1724929240522702916),(1306,3449191),(1308,3137847),(1309,13208364209366475661353),(1311,72241988714110318246510746),(1312,210015244501051),(1313,8523224525002509721750),(1314,1053944575775555645),(1315,2804103279580172009500),(1316,563001636642324512),(1318,53171635043329105730034357416740880412),(1319,4686036005156035477596),(1320,210564866080828),(1321,3080440),(1322,8634062628077853696147),(1323,1540282755445907475),(1324,572023680311025758),(1325,1153058408234410137),(1326,206716306710561),(1327,17114718366),(1328,990910129817329860),(1329,33249260510085932840009801),(1330,38386863152508584941994009),(1331,1612349146651091017),(1332,210015244632123),(1333,1017915782582255762),(1334,140204444549336),(1335,8523364143188296319128),(1336,837767947586076827),(1338,127008023158985),(1339,1058470721700061338),(1340,188574767890526),(1341,15168135351),(1342,208922041360443),(1343,208923115102300),(1344,140204713124078),(1345,118761685704857),(1346,13758865594),(1347,139104127262869),(1348,1071983720075436230),(1349,15705358435),(1350,124257901691062),(1351,118210789105823),(1352,1121517267924459668),(1353,1153058408100192409),(1354,114912791191752),(1355,139103053717676),(1356,140204444180655),(1357,9445854489602069692568),(1358,4464575988282216226838),(1359,4612167960218540089417),(1360,193520355418141),(1361,11585127268431583174682),(1362,8523251547150365376681),(1363,196819964190758),(1364,981901272838471763),(1365,8670987641972017627331),(1367,8670825501939333439642),(1368,1720444883825385566),(1369,1720444883825385563),(1370,17114316911),(1371,140203505017022),(1372,208915598770267),(1373,14228349077),(1374,129208187412678),(1375,12617996332614753345561),(1377,11437233557518980358191),(1378,14429634631),(1379,3121495),(1380,119860995530845),(1381,1878060424416108612),(1382,1540300897656692806),(1383,65592158773412114627485842),(1384,210015244181535),(1385,11437481256048577101871),(1386,1067481766225600674),(1387,9335110951675620638893),(1388,15906726044),(1389,65289410679062857581273236),(1390,8670992138421866250388),(1391,230905965371454),(1392,138552223965340),(1393,138553297895613),(1394,8523251548799699968169),(1395,1071985919098699932),(1396,8781708649255543267484),(1397,1053942376752324662),(1398,8781713157803979694253),(1399,11437260581316170539046),(1400,139652608213087),(1401,986405429537243288),(1402,206720401211513),(1403,11275280441),(1404,155586130198558),(1405,14631485535),(1406,170980971003954),(1407,13422469189),(1408,186922681647181),(1409,38387010757986372278476850),(1410,1153058409375260825),(1411,69520023853916902279889046),(1412,1603340298128564265),(1413,1153058409375523029),(1414,25234309241),(1415,136903627808791),(1416,1585318751585804361),(1417,1917027),(1418,213860716535842),(1419,216060276678700),(1421,25502392397),(1422,1540282755446382614),(1423,1071986469458256035),(1424,140754468438172),(1425,75264192528649149941842056),(1426,128657222557782),(1427,1765463286570541102),(1429,940929338613965645640641241138),(1430,1245217),(1431,1040449724778659998),(1432,1144031967324389459),(1433,125736255201669285199405106),(1434,102266125508775),(1435,6896229738623997239905925789351954),(1436,216059739791394),(1437,1540300897388240918),(1438,1071983720075550921),(1439,990912328840544408),(1441,1342104577746755623),(1442,75264377018611734270156972),(1443,990910679573160136),(1444,31133049957880832020783129),(1445,1720477324451766359),(1446,209463542431794),(1447,1121515067961442473),(1448,75264155644162703145492659),(1449,1153061708111863998),(1450,1153058408234295449),(1451,1058472921193439433),(1452,11437553313642615029798),(1454,208915598770235),(1455,118210990121110),(1457,13245014476742516326422),(1458,563016481055932472),(1459,3800452665383399792690),(1460,4575134837390646280220),(1461,7748737179928536990979777603788882),(1462,93696436745360302324047897),(1463,229256563843149),(1464,1751970081485447198),(1465,589329282504743889796995547298),(1466,1121524412736520344),(1467,12617982821817683206169),(1468,25569468471),(1469,1787975785941057554),(1470,1121523315305283753),(1471,579413671530262612657850040474),(1472,9408897926320587399322),(1473,1144045709810909342),(1474,13208364209366475989071),(1475,8670825501388973662362),(1476,1148544913740472486),(1477,8781695141206178521257),(1478,188574767702071),(1479,1531292598890307604),(1480,1711436583985127484),(1481,15386372533259505950771),(1482,208922041360492),(1483,140754199961769),(1484,140203705983159),(1485,17114669246),(1486,140203504820414),(1487,1062978719844098255),(1488,1531292598621872196),(1489,188022595969046),(1490,17114833086),(1491,1720444882751512638),(1492,38386272807148184370774044),(1493,1540300897656692758),(1494,8560194582591139020881),(1495,188022595969094),(1496,1540287703517159497),(1497,117658147291287),(1498,25502392365),(1499,140204713009342),(1500,1062978720179380399),(1501,2804202359321729925138),(1502,1585336893997506640),(1503,1148547113099509926),(1504,981897982089142466),(1505,64382716206256697879199880),(1506,1720444884026613847),(1507,130305551278274),(1508,995399983804268701),(1509,767592345487607844760214749240),(1510,767598993546580010801077567526),(1511,1144052856300830844),(1512,130307363242181),(1513,124808261599429),(1514,563009333962121289),(1515,990912328102273171),(1516,124808798503109),(1517,210562785706009),(1518,197370860912727),(1519,71335294317890093301997764),(1520,195721459228708),(1521,986391685037899923),(1522,66527030706212),(1523,1441211808303480877),(1524,1035952722691031239),(1526,129207382008003),(1527,9408915955558946545750),(1528,1139539913039372460),(1529,210015244574767),(1530,544986138285875268),(1531,1121523865061089433),(1532,12618144960200965808201),(1533,126457461932231),(1534,210015244476471),(1535,8560118009301235474568),(1536,1751943139289276446),(1537,25233924137),(1538,208915598762075),(1539,210015244632155),(1540,210015244501023),(1541,25636626463),(1542,193521361985568),(1543,544986138151632973),(1544,1121523315103957145),(1545,4686036005154961473596),(1546,107212853936277),(1548,195720317820963),(1550,8781713157805590405283),(1551,990909029500002452),(1552,819753550150434983),(1553,1121514519010648211),(1554,563016481123246136),(1555,89620667891861),(1556,4685896380920652873750),(1557,1585336896212131920),(1558,1540278906820091974),(1559,7859114700806605160595),(1560,8560262141533687939208),(1561,131405465313438),(1562,70125667485961969869537416),(1563,77380550735813898563551256),(1564,2089330853836788865453115123884082),(1565,138551150084245),(1566,7010591510958326538409),(1567,118761685508249),(1568,138553163677893),(1569,195720318345284),(1570,8781708649256550129839),(1571,1441254147555000445),(1572,102265051635863),(1573,1715973724824600701),(1574,1035946125419937942),(1575,986399381552087186),(1576,860289795624386711),(1577,4612172461069388365874),(1578,37782916801080429829070898),(1579,1053963822665654466),(1580,12483739699),(1581,37782916801080429493313591),(1582,3984960641266256355401),(1583,4058770141606545367113),(1584,210019204194398),(1585,572025878461775931),(1586,572025879401316411),(1588,22971730602180279628218396),(1589,1878121449526247531),(1590,38387453497865138430525490),(1591,572025879535648827),(1592,1589830048264396868),(1593,17047175336),(1594,1153052362060701777),(1597,17181958351),(1598,140201558532279),(1599,120960977461407),(1600,128658296529007),(1601,118211795869897),(1603,12483272765),(1605,140203236245679),(1606,9187550532427431878822),(1607,7637866384454172639403),(1608,119860459299015),(1609,860289794953273506),(1610,71939794188730202729169068),(1611,819742003801809045),(1612,121508518387863),(1613,986406529451737274),(1614,8818530073762952954042),(1615,75264155603631956639121576),(1616,12684927138),(1617,968391031027605652),(1618,121510733455532),(1619,77077581330138583346438302),(1620,9408884439712907468966),(1621,127007486189734),(1622,31132976175410885589000222),(1623,990909029500002451),(1624,16040943774),(1625,860282098304696475),(1626,115457101723629448165965854),(1627,140204712829115),(1628,963870384338944063),(1629,626468994619286449688080244892),(1630,139101912670395),(1631,38386752350434308429111321),(1632,140204444393673),(1633,100065759666233),(1634,1121513418693992617),(1635,136903627808966),(1636,9482675895965591093412),(1637,8707921676260649328809),(1638,963885232645791938),(1639,229256563884123),(1640,1040449723100807318),(1641,8523364136590219919510),(1642,16040911006),(1643,118210789040275),(1644,96724986320915936273833992),(1646,1040440376715141278),(1647,927846539149631662),(1648,113262516986039),(1649,7010591510957521100953),(1650,9408668240539762811033),(1651,8523301092793580413097),(1652,972894630654967954),(1653,1148531167496429742),(1654,14351828114618972332050),(1655,986401580642582683),(1656,614076899398386930474187800738),(1657,12544767872495180750916),(1658,13208350698567593484326),(1659,117659959255191),(1660,1144019320927740062),(1661,842270998262964375),(1662,9408897947763815579804),(1664,932350138709885086),(1665,15503605923),(1666,7969952814328316182679),(1667,15168135331),(1668,1035945570563047519),(1669,1144052858179518559),(1671,1603410125640409156),(1672,963886880972759098),(1673,15167971491),(1674,102265185853589),(1675,4827755765672994872631162500858019),(1676,14094366432287129591914),(1677,1062978719843868847),(1678,1053968765031489604),(1679,206720401080441),(1680,1148531167496462510),(1681,8781587038872203018398),(1682,8154447278862400741562),(1683,1058466322579832990),(1684,846815672224806747541147992122),(1685,120410818838682),(1686,986394983572717723),(1687,71333560125763489681965218),(1688,8707921669111542005918),(1690,963883583378350277),(1691,968380584794800279),(1692,111613651992722),(1693,1724948483452756038),(1694,227066197557310),(1695,1121514518004285595),(1696,71335294344902343807885467),(1697,1616862092395864126),(1698,8707921659766834151599),(1699,1058466873409388702),(1700,1058466873409495202),(1701,990912327565402274),(1702,995400533492850834),(1703,8707921672961711890605),(1704,1121524414011711682),(1705,1053944575909773375),(1706,120409946628290),(1707,15385025962469889556503),(1709,1053962722549948575),(1710,121510733365405),(1712,14094267337698205089876),(1713,4464607518425329623081),(1714,589330793994154389098380648603),(1715,106663500767381),(1716,7969961822627082551445),(1717,837769594772381754),(1718,131407344656581),(1719,3984938120519206076466),(1720,9408893440865653530814),(1721,77077728922105571733528732),(1722,527423211087881405179851079816),(1724,1062978719843958959),(1725,38386863152510234477912089),(1726,1135024768069378134),(1727,846820508001989285834708910162),(1728,846820507485345285507434299446),(1729,108202661326189092441350185),(1730,7933005284633897877655),(1731,846821716927538632809194864695),(1732,846820508001719015980996902967),(1733,1035930177400258623),(1734,1135023666812919866),(1735,106663500800151),(1736,14094366441083222614110),(1737,102767992880216604240855108),(1738,900822188578897983),(1739,208919692550236),(1740,1135033556780425301),(1741,1135033564162474077),(1742,16912195669),(1743,1148549312391266462),(1744,8634067138823836876949),(1745,8523251547150365376687),(1746,70730646904592900950057044),(1747,7748766872050261587590893558546460),(1748,1053958869426716765),(1749,11946778787),(1750,12987543739375549136988),(1751,1035927978377003071),(1753,8634112146777865838632),(1755,15168135315),(1756,1053942376886517823),(1757,195728774103108),(1758,1697995613689135172),(1759,1697985717815205982),(1760,12618036868861838139465),(1761,138554169589859),(1762,14094366414690983927902),(1763,954863184950042678),(1764,114852638899386679147479084),(1765,106397868752478951965261856),(1766,229265087348828),(1767,207274854793308),(1768,138550948339804),(1769,93700237423229859704143944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264998,get4 s2264998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c4348843b1a75 0xf3444d443b90ca 0x13240b0838b0236 0xbcc12381648237) (w 0x5862ef854117e2 0x30341d8809d00b5 0x1774234802108ae 0xd9c35689a508fe)) (q (w 0x1f343c4874b126e 0x19543e587c50f1e 0x2c5c37487a90a92 0x7cc36886b71166) (w 0x14944148a0f0d5a 0x169433984430bfa 0x209c2a487c50f1e 0x2c5c4d240218caa))) (q (q (w 0x4fc0f988b31672 0x10fc1b38a0f0d5a 0x2a9c08c821d052a 0x209c01086930ae6) (w 0x1f143c787c31266 0x152432a87cb11de 0x12c415f409d905e 0x140c26d8489091e)) (q (w 0x299c415409d813a 0x1f2c4778021104e 0x147c42f40218caa 0x34242cf80208233) (w 0x167c2ef8147013a 0x35941798d148043 0x123c1fb86291142 0x135c3458bed0d0a)))) (q (q (q (w 0x177c0a3850309b6 0x46c00a8021013b 0x2a845d440219066 0x29040b2c84f1622) (w 0x1a544c385fd1b2a 0x58446d81e10d22 0x1f343c487c31266 0x6a434a41618caa)) (q (w 0x1f0c49981610353 0xa7c00741618caa 0xec65f688e90717 0x1ab450781f302c9) (w 0x1f143c78a41109a 0x261c3e687890a92 0x24cc34a86910bfa 0xec414a86550f86))) (q (q (w 0x1a442f7869505fe 0x59632a87c31266 0x59214acdc11055 0x2762cf809d02c2) (w 0x19543e189330351 0x8408d8015013a 0x353c32782dc8043 0x20ca04ec2f303a2)) (q (w 0xd8c07840218042 0x1b2c3a383870696 0x174410e86b70dae 0x27c428f85230a4a) (w 0x219442e854d13f2 0x5862f8837a81e3 0x1f0c49980f11062 0x1f143c787cb11de))))) (q (q (q (q (w 0x594558883082cb 0x2a2c3e18933105e 0x236c28181e10caa 0x3c20d4c1990992) (w 0xf7c2d485d31266 0x135c3c787a311de 0x19543e287cb0f86 0x592078c8650be2)) (q (w 0x21cc50786ad03e6 0x19540b087c50f1e 0x167c0cc84c901e2 0x299c1bd887e81e3) (w 0x4644a788ef0d1e 0x195425887cb0f86 0x85c244848f00ca 0x3c426d84d701a6))) (q (q (w 0x23a454581990992 0x542cf80210352 0x296441840f18236 0x20bc01080f102c3) (w 0x8766ca854c81e3 0x3c432a87c31266 0x542cf802110ca 0x364426481648697)) (q (w 0x1e3c49986ad03e6 0x283c32a87c50f86 0x596545819910e6 0x312449984ab1a31) (w 0x19545fd80f50f86 0x136c17d84d7091e 0x167c08d81a902ca 0xd2c01080f1002a)))) (q (q (q (w 0x24cc1bd8ab081e3 0x132432a85f10f86 0x2a2c0cc834b01e2 0x564178021002a) (w 0x20ca010c70d1685 0x28ac6db4015802a 0x2b643048aec81e3 0x596231883c8237)) (q (w 0xb720d4c22d05b1 0x2b6417542fb84be 0x17d40a08c688697 0x5600a883686f7) (w 0x372a1c3c16d0f2d 0x1b3436b8759025a 0x17d463443b18d96 0x2c5412a86aa879b))) (q (q (w 0x11a402d42558d96 0x1fdc385880688ef 0x13de3bb817489bb 0x28741c188b704d5) (w 0x29a44d188388a9b 0x17d62a48a0a8bbb 0x1aae2838cbd0d0d 0x179428488d90d11)) (q (w 0x1b960318c1e8d5b 0x3a383ccb309c1 0x13cc434475180fe 0x35f438588508eb3) (w 0x31ec01b47619106 0x26fc2794773863e 0x23e45cd44f390d2 0x18140e885c707fa)))))) (q (q (q (q (q (w 0x31fc6a34777802a 0x33240e587a99736 0xbe43028b1f02ce 0x1a6400a89cd0eee) (w 0x181447a80150c0a 0x253447c480d802a 0xac06980151736 0x171c3838b9a901f)) (q (w 0x181440783f70926 0x5ca249c80d002a 0x2cd467887079b2e 0x193c1fb8c950b8e) (w 0x543028cfd0056 0x251c406849303b2 0x203e2718b0d0f8a 0x49469883210e0d))) (q (q (w 0x324c2e2864f00a2 0x1f144a3800f0c0a 0x2e6c27181d9161a 0x203440780f90202) (w 0x1942383c0150926 0x203e2b085c502ae 0x1c1e00a86050e0e 0xaea40ccdcf1619)) (q (w 0x31646cb8d8d05ce 0x70417f832302e6 0xbac2b085c51736 0x1cb43028117001e) (w 0x51c0d5802b03b2 0x2c343e28947101a 0x542d184930e0e 0x45c46d89fc822f)))) (q (q (q (w 0x2f8a08bc015101a 0x19440d5c0db14ee 0x2b8c0e0c00f04c2 0xc7c17585411a96) (w 0xc743b941d99736 0x7660ec80148927 0x7645db86a30925 0x1c2c41c41d9802a)) (q (w 0x1dce13488490e0f 0x34c419088a318b2 0x4040288069024a 0x13542e2802b0c9e) (w 0x3c64a8c9307ee 0x138c4e6880f0952 0x23243e289470c0a 0x203617f86550f86))) (q (q (w 0x2d4623891710ed 0x834260815d036a 0x312401581370956 0x136c2a38abb01a2) (w 0x346c11683210742 0x31fc3d4800f006a 0x1f3c360878f05f2 0x19543e2894709e6)) (q (w 0x2fb431b814717be 0x7643518639101a 0x2d600a81170b3e 0x2d41758d6509b5) (w 0x18144068bdf17da 0x7643518637028e 0x2d600a8b9b002a 0x2d408bc6050d31))))) (q (q (q (q (w 0x1ddc0ba40b5802a 0x3454247415d816a 0x37320eccd65036b 0x5432a87c50d46) (w 0x1f12260c4e302ba 0x1dde32a871f8e3e 0x2fb426d8bdf03b1 0x51c00a86050982)) (q (w 0x45c0ae8637016a 0x2d7441240b5802a 0x7663e2894702bb 0x45a1c5c31d0715) (w 0x2d600a80b50c62 0x3132260c3c91069 0x173c41847a98782 0xf246c68b5d101b))) (q (q (w 0x762457c835101f 0x2d432a81d9901a 0x5435188d3906a 0x48c3d484e091af) (w 0x2e6c3098037024a 0x33aa4a4c69918f6 0x1a645cd89538c26 0x184c190869a92df)) (q (w 0x25be63d896e9347 0x26ce34c862113f9 0x278e006835914d5 0x138420189e98016) (w 0x141c01b81230646 0x31ec34c8b9b0c26 0x235c46980b51366 0x275441a48d3802a)))) (q (q (q (w 0x251c4f8c83111af 0x195c503c7c513fb 0x1a8c4f84a0b9146 0x1f144a388d693e3) (w 0x1f144a389f091af 0x138c00a80b50caa 0x289e503865493e3 0x1ea42518b99159d)) (q (w 0x1b2c01085769457 0x13ec1c082ed0b5e 0x20ac1b289e10b9e 0x235c4178827106a) (w 0x1f143d189470f1e 0x8632b87cb11de 0xf7c5fd8a2b1062 0x2a2c26d84d701b2))) (q (q (w 0x27c447482b1016a 0x234c3148b991146 0x225a515c0150d46 0x5540db4a379b52) (w 0xfe405780ad029e 0xdc32884a3011e 0xc741688bfb0f52 0x23b434f84db09ae)) (q (w 0x82056c8e91732 0x28dc05684d707be 0x195c3e28a2b13fa 0xac405a8a8b1146) (w 0x18a45cc86a30c72 0x27c42d1801511a6 0x2b646b8b0c8043 0x3cc2d781f106f5))))))) (q (q (q (q (q (q (w 0x173c5f08c6b082a 0x2a2c687882f13c2 0x1f143d189470f1e 0x138c26b83df161a) (w 0x20c415880ad106a 0x234c35180210b3e 0x2e6a010c015016a 0x5401088d30926)) (q (w 0x131424640159066 0xaec2e6806a8043 0xb9c4a3872d16ba 0x2b6309869a80d7) (w 0xaec071814104a9 0x176c3258467057a 0x245c5ea847908fe 0x1f54395876306ce))) (q (q (w 0x19ec3ed87910b62 0x2e7a05ac54909ea 0x1a8c08b414f95b2 0x6de1fe84f6822f) (w 0xff40a78d5d117d 0xdee249869c84ab 0x6d426d44938d46 0x123c0918d14836b)) (q (w 0x2bbc41e44f789b6 0x13820e6c84f039a 0x47401b45b1883e 0x21c46cc8640823b) (w 0xc2e18f830a8c53 0x1c96488872513c9 0x1c923d4c3211735 0x118c3da47258702)))) (q (q (q (w 0x216443b88831092 0x47c09280ba8f6b 0x235e12688f091a7 0x136a478c9530d39) (w 0x12c50284e1083e 0x27c62278c9c92a7 0x10624fec549105d 0x4243884419882a)) (q (w 0x42619c833b0422 0x1fca108c9550221 0xc8434f4711853a 0x28160198d0092ab) (w 0x200a515c2911089 0x238c4014a3d8266 0x244440d480390fe 0x100a525c88d108a))) (q (q (w 0xc0426c4a59889a 0x136612682e716ba 0x211a535c4f518a9 0x32642704a7389b2) (w 0x9346b74a7789ae 0x218c42185cf06ce 0x204a556c87110fa 0x2b0642e883d0e4a)) (q (w 0x1ca4567c9691ba5 0x2c4636a864d11de 0x2c442318ac11a21 0xd9c56587989623) (w 0x220c436889d17de 0x2242565c5ef10be 0x2a2c429888d155a 0x20ec5758c5e955b))))) (q (q (q (q (w 0x2b06560824d1092 0x21346c685cf0f25 0x2b0442a884f10b2 0x2ab45458b110c96) (w 0x1e4c6be8aca8f27 0x16742cd896f0bde 0x5435286991292 0x1ca44828a4a8f27)) (q (w 0x1e7e3cc879f0f46 0x21a440f87251091 0x28d4567472590b2 0x1f6c1e4496f8e46) (w 0x1c96545872512de 0x173c48287a116b9 0x1e86429888d1122 0x2144441879f1139))) (q (q (w 0x13841ef87a10e4a 0x138c01b83230246 0x18840a3879309ee 0x31ec34c85ef0c26) (w 0x166c352869d1292 0x21e2392c0150b3a 0x21aa3c9c8730be2 0x20da3cfc8650be2)) (q (w 0x173c637496f9902 0x213c43988790f26 0x69c3d6479390ee 0x2d20d3c3670b9e) (w 0x69c42a8a451aa6 0x69c10e8864834f 0x1e4c40787d51266 0x54392859b1386)))) (q (q (q (w 0x54392859d179e 0x173c1b389ce834f 0x21c44318891043b 0x542cd81a7111a) (w 0x251c5ca8472834f 0x27e44c8879906ba 0x21523c9c5cf0be2 0xddc3c98799800e)) (q (w 0x2f744b44793998e 0x10ea4b4c8510f5b 0x31bc4b441198232 0x1e4c08c85cf0be2) (w 0x167439281a71516 0x1e6426480150b36 0xf4400a859d0e4a 0x2f3c39280150b3a))) (q (q (w 0x20bc39280150b3a 0x69e2ce8c728233 0x46600a81191336 0x9b20a4c149001d) (w 0x147c0d143d19472 0x10ee2ce80068347 0x65a392cd0918c5 0x335c00747938462)) (q (w 0x135c3288bfb0ac2 0x2fec69f479997da 0x66a4b4c4db09ae 0x68423c419b86ce) (w 0x69e0d380148343 0x270e0058a5909c1 0x2ce33680b30985 0x19c059866713f5)))))) (q (q (q (q (q (w 0x314408f81231386 0x141c2848c7d064a 0x45c47b801f1366 0x1a7411a859b0c66) (w 0x540d38a810d42 0x27744e140678232 0x20ac62e88268167 0x6820d3c82f1052)) (q (w 0x167403341a186ce 0x17946d04067802a 0x136c24480f5028e 0x31428186610916) (w 0x19e00a811900ce 0x1fea05ac2e70169 0x21e4409886d0346 0x147c63140f590ee))) (q (q (w 0x15241268b4c8233 0x68e4258b310e16 0x216441c88dd1331 0x1c94449466190b6) (w 0x2142392c8531122 0x46443646618cc2 0x6824d9c87710f2 0x23745a541a18a92)) (q (w 0xa3c4ff49cf907e 0x147c3f087fd0d82 0xc0c4e78c630e16 0x342c6bd8806939f) (w 0x273e4e788491106 0x365a0d1c1a3113d 0x260c320489f9896 0x22444498d8b1002)))) (q (q (q (w 0x26cc427480190a6 0x20ac08c88349307 0x273c0d14119906e 0x68e4c186611306) (w 0x12dc330c2a70cdd 0x15a42f78c749367 0x23941b38a670756 0xeae23185490daa)) (q (w 0xe043258557093d 0x127e6be89bf1afe 0xcf422c802d0481 0x1fec0cc81330a86) (w 0x127c1d484bf01ea 0x1cb43f4876f0606 0x1b043f687890fce 0x35f428f8a410fde))) (q (q (w 0x1c6c36586f710f2 0x176c011875d0da6 0x147c27d84f918ca 0x213c436898305ce) (w 0x13d408c8824805b 0x132441b866f005a 0x1c92016c83500ce 0xb601680f59b36)) (q (w 0x209441383030169 0x20a433780b58966 0x20d441b802d00ce 0xa9c0d1402d905e) (w 0x20a427a8c730546 0x3d601680f5106a 0x20944c581f70f15 0xa2c05a84a500d2))))) (q (q (q (q (w 0x1f8436087db0e46 0x20a441b84f51b2e 0x2d641a80f5005a 0x12dc62c8b331085) (w 0x1904400894712a2 0x22444498d9b1b16 0xb407a80b50516 0x2d64828872805b)) (q (w 0x2d4231890510fd 0x1f6c3ee86dd0f4e 0x48c1ef84e0816b 0x31f462c8325016a) (w 0x49462684e0816b 0x3d625980370246 0x266c54580b5101d 0x19c53680f50bde))) (q (q (w 0x1a7463d89010c26 0x30da05ac02d0d4a 0x1ca41d588e31222 0x93436a864d11de) (w 0x23c4441884908c6 0x2d442c889110ee 0xa2c17f899b1516 0x19c53680f50cd6)) (q (w 0x1a7463d89010c26 0xf52016c02d0d4a 0x27b205ac37708a6 0x1a7a08cc24d051e) (w 0xa9c33541a3940a 0x127e14787f28757 0x3d22abc46f13dd 0x1a6434e8c7b0c26)))) (q (q (q (w 0x2cc4f1840281eb 0x45c47e84e10a0e 0x1bdc06440b398f6 0xc9409180b28c83) (w 0x1a84540869d046a 0x1a7463d8c7d005a 0x2992059c02d0d42 0x216c3fb88390a3e)) (q (w 0x257a37bc8511a22 0x208c41b84630a3e 0x1a1c170882b0fe6 0x23f2392c50912ca) (w 0x1c9441448018d4e 0x1bdc48a86a71002 0x1bde0168c590166 0x1c96322844908c1))) (q (q (w 0x142446d824712ca 0x19ac47e82a90a0e 0x1a9c03386f712c6 0x241c00346f7805a) (w 0x1a1c101872491e3 0x141c28488db12ca 0x147c1838c3891fb 0x213c428885b1072)) (q (w 0xa2c62c88f110a6 0x258c54584bf0ce2 0x19c37b880111fa 0x19c601686a70166) (w 0x19c437bcb9718e5 0x19c6059802d0d4e 0x6e40cb85611a25 0x19ac33482a907a6)))))))) (q (q (q (q (q (q (q (w 0x18f43048645040e 0x1a1c46d88fd0406 0xf4e35382b70bbe 0x23f41e984bf0cd1) (w 0x19c437b86a7056e 0x2cc01680670d4e 0x12946c284a2805b 0x46441e40b38966)) (q (w 0x210a15bc86d0ff6 0xddc5d643d39b12 0x1bde4fe86dc8ce3 0x200647b8c7d1749) (w 0x2ac219ec2410679 0x14741f648f18a3e 0xd3637e834d0932 0x4b6290812d0a7d))) (q (q (w 0x2f021f6c20b08e1 0x10241a3447186a2 0x102601a8c8e868f 0x2ba2483c2b11229) (w 0x157450449158ac2 0x260e1058b4492bf 0xe2a254c4a917d9 0x9408d438b8c36)) (q (w 0x1b9628286e48237 0x36824c5c591194d 0x36c2b349bf890e 0x260e1f689828acf) (w 0x2724e7c55f15b9 0x646ba409d8bce 0x44e23281128bcf 0x2776005800d04c5)))) (q (q (q (w 0x278e2cd84bf14d9 0xeae353859d0755 0x212a056c6a50159 0x18f2404c8091436) (w 0x2b2213c643084e 0x1c9c08c40ad8642 0xb441947279436 0x27be1268b0293db)) (q (w 0x27ee1ff81d7001d 0x27ec201800d03b5 0x145c16e81010ace 0x138420f8ae3139a) (w 0x27ee01880d909b6 0x53e1fe898d029d 0x2a644c6cd210d39 0x27fe3528c7b0d4a))) (q (q (w 0x19ba504c65313da 0x28e625f8a1b8b36 0x17bc14f4a45854a 0x292e34a869105fe) (w 0x95c14f87c1001d 0xbfc2f78c8104b2 0x26644be89f71046 0x20a441a883711ba)) (q (w 0x194c4f6882f1056 0xa8c0ca48dd9412 0x3a504c2830512 0xff430387c11212) (w 0x142465e8b2094b3 0x2996353895b0a0e 0x194e32989ed11ba 0x172a46ec2d30b8d))))) (q (q (q (q (w 0xe2c2af8a6787fe 0xdd21c5c61b03aa 0xc41858a9987fe 0x2e02185c0d90f72) (w 0xe2e1c5826101b6 0x1a12556c31f0615 0x96450846ab8d56 0x2b0618f869c9423)) (q (w 0x154a565c3051169 0x96414045538706 0x23f647e895a8503 0x1802567c1fd03b5) (w 0xc2c01b490f921e 0xb6a185c38b173a 0x13d45124add89aa 0xfb45cf4ae988c6))) (q (q (w 0xcb401b88e905b2 0x9443594aeb81b6 0x4c4177833c8d67 0x1f84366871b0d82) (w 0x17f46e488b3005e 0x1a4c4ab8ad1132e 0x93c5bd433d860e 0x1d8c36e847904a2)) (q (w 0x138406985168e37 0x2b746a747e189ae 0x25344b8828495a3 0x144c06d808b0632) (w 0xa8c3e08561001e 0x2f5a045c25914f6 0x144e3418cbd07ee 0x19a2355c6ad0d55)))) (q (q (q (w 0x2144d846ad8b42 0x2b7610582fc9363 0x12941aa89b709c1 0x10bc65e4b038946) (w 0xa34405442f8d16 0x22343cd881a9623 0x2c666a189f8962b 0x2c8612c83171879)) (q (w 0xf661ec83531869 0x2ca62708c5709b5 0x76c16d4b33936e 0x2ce61518b4e966b) (w 0x9a25a0ca010fe5 0xe445994b45860e 0x2cce25184a51606 0x1a525a5cb2d0a7d))) (q (q (w 0x2e5a5a6cdc51b5e 0x203433b4b5b8d4e 0x209c54f883096c3 0x20a441a8a9f89ea) (w 0x2dee329808b16b6 0x20d45c0c4f516c1 0x2dee5bd882e972b 0x23f23aec75d08b1)) (q (w 0xcf441148fd8d4e 0x209c4e882150bb6 0x97c1f142158a92 0x15040e0c1c1067b) (w 0x1f9c4a386770b9a 0x138c5718835042a 0x2d2a1f1c65312d2 0xf8a4e8c7ed0f12)))))) (q (q (q (q (q (w 0x20a42ce88fd0332 0x251c5c043e3905e 0x367441a82150fce 0xf8c41788290332) (w 0x20dc5bd859d11fa 0x2bac1168be2842b 0x22412b82610356 0x2b8c2528b03001e)) (q (w 0x1a9c581800f11d2 0x26cc045833d12c6 0x194c2ce82150966 0x26cc59c8b328113) (w 0x194c2ce82150966 0x1a9c35540898112 0x1e6457181c08117 0x85632982590f82))) (q (q (w 0x7045ea85cd0a81 0x25a4571882f104e 0x194c0458215106a 0x2a7c417408b9052) (w 0x22c5328829106a 0x20443cd883a8117 0x9220e0c8630f3e 0x856322863b0452)) (q (w 0x8a6329833d0165 0x3104201841b1645 0x56416b8ae309ae 0xe441c6800f19c2) (w 0x6c11483d901e2 0x19bc532825914f6 0x194c04584b30b36 0x129402a875081e3)))) (q (q (q (w 0xaa4532833d1882 0x166c33780f10112 0x156329808b0966 0x1f820d4c1a905b9) (w 0xe34591845f0806 0x129425180ab0722 0x166c3378a651882 0x22415480550966)) (q (w 0x194c259859b0cde 0xa2202ac0f10116 0x16744d940898c9e 0xb602a802c8117) (w 0x15627a8a1f09b9 0x6f2055c6291121 0x2d3a078c245030a 0x5dc35d41858966))) (q (q (w 0x8a6448881f1092 0x1a944a480f50cd1 0x2a6207ac653005a 0x3a1ecc0310066) (w 0xf6406c82570f72 0x5960b2883e87c7 0x15060ff8add05b9 0x6a2314c20902d1)) (q (w 0x7fc5f145558aaa 0x194e22583d483ff 0x162235dc2a31641 0x16123ccc587089e) (w 0x16123cfc44d0896 0x2b923f0c5891866 0x74456848fd8546 0x32f446d85090bca))))) (q (q (q (q (w 0x2ee401b49498a0e 0xe6445c43e387c6 0x36457182da9173 0x16143078c3303b6) (w 0x273407a858f0b12 0x34c49d496994ca 0x95c1f18ad9001e 0x1f841aa800e87c7)) (q (w 0x2a7e26b84db01b2 0x89421684250c7d 0x183c06985870a2e 0x25a41aa837509c2) (w 0x163c1f1800f153e 0xf8e532825701ea 0xb6417e810309b5 0x63401b80d903fa))) (q (q (w 0x3d42c783e304be 0x266441e43e394ca 0x341c007496990da 0xf8c30685850732) (w 0x95c07a858f1256 0x1fac34943e394ca 0x6a42b345a98b52 0x145c007810104c2)) (q (w 0x1384571841f07fe 0x240c2c3456789b6 0x159a3f0c7e112e2 0x27ec3f0456781b2) (w 0x16c62d88a548fd7 0x1136226844b12bd 0x145c0ed810317c5 0x1f824afc9cd1207)))) (q (q (q (w 0x163c0a780f50ace 0x370a0a7ca6501ea 0x1f9c23186dd0aca 0x20dc349882b0fd2) (w 0x161425585ef1052 0x984271800f06aa 0x27ec27084db0496 0x49406c814f05fe)) (q (w 0xf8c07a858f0fc2 0xe64696414f94ca 0x18343cf858509c2 0x53e07a858f029e) (w 0x136a2b3c02715c1 0x163c3f549fb95c6 0xf8c532825f01ea 0x63c3cc47eb829e))) (q (q (w 0x53c0c687eb0066 0x53e07a858f07c6 0x63e06d85b111d1 0x273401a83ef1205) (w 0x36c474818f09c2 0x53c2ae85591256 0x17120a7c0f514ca 0xb7a1f1c1d10bc6)) (q (w 0x178e46085b1959e 0x1a423f5c9971045 0x63401b490394a2 0x178e01885e2831b) (w 0x1612528c32d0b61 0x322a52ac61d0732 0x2a044af4a65863a 0x138430e83fd07de))))))) (q (q (q (q (q (q (w 0x2406d88e9006e 0x257e07a814f14ca 0x3c45c8a811881 0xdc0a780f50c3a) (w 0x257c07a814f14ca 0xfac07a895f1256 0x273459a495f81ea 0xc7c01884db13f6)) (q (w 0x27ec16c4a8181b2 0x2adc3508a8104be 0x257c18f80d91582 0x172a12fc0f5029e) (w 0xd9c3a646178c2e 0x213c688884d10aa 0x257e1ff8c4e8e9b 0x279254fc79f09c1))) (q (q (w 0x5dc149807116c6 0x12e435642938702 0x1a6411a869c8d5b 0x2b3e5e881469583) (w 0x2ca2568c6131201 0xc9409184e113d2 0x2d224f4cac10d3a 0x27a2570c2930c96)) (q (w 0x1a724c6cac1131a 0x2b044c689e999d6 0x2f442e5498d98f6 0x23bc4c04ac1842e) (w 0x26364cd898c95c7 0x2b0610b8ac10b8d 0x1232575c4bd0551 0x2b82581c00f00be)))) (q (q (q (w 0x3f42454ae18a92 0x34b2590c13701f6 0xff40db84e10abe 0xd3c6aa41b78c32) (w 0x1fde09987f69647 0x3a4c6c6a51319 0x113662789f5089a 0x340a0efc1df1a5d)) (q (w 0x182c4804b3584b6 0x2d262ad86509673 0xe7a5a7c6a50185 0x18740d14b638ab6) (w 0x13841aa87be8347 0x2dee34f81231652 0x9840db8a99001d 0x2a66470833d0716))) (q (q (w 0x31225c0c18f001d 0x29dc2018b29004e 0x257457a88329753 0x22542e7889a95eb) (w 0x2ede230863e975b 0x2f063cf855d07f1 0x96430e83bd006d 0xef65328b990636)) (q (w 0x7fa52ac55b14a9 0x64c123863f0416 0x1384222844b0b16 0x1f6a0ffc00f01b6) (w 0x225444d89d515ea 0x32941f581fe95eb 0x23a45e04bcf806e 0xdc52a8bcf09ae))))) (q (q (q (q (w 0xef4305869f063e 0x5246644a5594ca 0x112c1f78cdd0056 0xb4c4fa8037001e) (w 0x136c47480d3058e 0x22e401b414989ae 0x289c57a42c78ab6 0x1a6418f814909c6)) (q (w 0x29941de8b9b1252 0x263452a860b0b26 0x162a1deca990293 0x61c2c388b996c6) (w 0x1a8c06249f58c3e 0x13064a384c094ab 0x4b409884570569 0xf24441853f0a76))) (q (q (w 0x1f344a387890eb2 0x4c415a47598f8a 0xd9429f853b025a 0x1f6c3ef87910f12) (w 0x225444d854b0792 0x1d6432a88671102 0x355c13442b5841e 0x21242a5829b049a)) (q (w 0x220c44b8859103e 0x1f0c4a388c90792 0x9a214dc6550f8a 0x1f6c6298723092a) (w 0x152c4ea824d051a 0x20745d68857108e 0xa6c44088951136 0xbfc2c987a9056a)))) (q (q (q (w 0xd545b9429b9736 0x2ca4270800d0ab6 0xad601981230646 0x113400482f903bd) (w 0xa6c15a8037064a 0x13dc2718ca503c2 0x1a6431c8631028e 0x182c52a8b9b0b26)) (q (w 0x21220efc3bd131a 0x3a14dc8830232 0x1a7a1b2c92b1152 0x85c27b86398c16) (w 0x1ea61de875989ae 0x207619281a313e9 0x207452182a10041 0x35340918d15009e))) (q (q (w 0xef44c68a7709c2 0x162a010c69f03be 0xc840c480370896 0x2dea027c69f103a) (w 0x13c010481d8066 0x860ef881d077a 0x20cc2608af71271 0x26341de8021009f)) (q (w 0x182c3d4850309c6 0x355430587be8043 0x860ef80211646 0x185c3e4822d16a5) (w 0x18c42e241df8ab2 0x2efc4b8822b16a6 0x15640ef83ff073e 0x73c0c941df8c2a)))))) (q (q (q (q (q (w 0x48c19185c51a56 0x25c411885930c62 0x9541cf8bbf0b0a 0xef455b86990952) (w 0x8601086150ab2 0x1d6206bc0d71651 0x29c432841cf8292 0x14142c6839b1652)) (q (w 0x326a1dec69f12e2 0xef42ad857b0806 0x335c22644038a02 0x68e01a839d0346) (w 0x82465182ad009d 0x24ac31f8b29008e 0x100c19082270ab6 0xdc4b88461077a))) (q (q (w 0x138c52a898d0346 0x73c6928501194a 0x840a4860b0d3e 0x20742c982b48043) (w 0x182c34f80210062 0x52627b8ab68043 0x5242718dd11065 0x2a64254898d1aaa)) (q (w 0x860108117156e 0x21fc4328d831035 0xc7434f4149911a 0xc40da81a38c26) (w 0x135c01a876b039f 0x16bc07983cc8413 0x20c44f085cf120a 0x20d45138419105e)))) (q (q (q (w 0x1e8c4a3878f1516 0x78445186590f8a 0xfbc1fc802b027a 0xf7c52f8b99006e) (w 0x34c47482b10042 0x135c10484db01b2 0x23143d0420994aa 0x339434f816d0bde)) (q (w 0x76432c42ad9516 0x2c441a82ad1146 0x6d42478489057e 0x82426b83df09b6) (w 0x82427b8a550042 0x2d820dac4d7042e 0x76632c87c5128e 0x184467742099146))) (q (q (w 0x9645cc81fd0c26 0x7e41018be2855b 0x270c27084450c7e 0x374215ac0db031e) (w 0xc6c15643bd89c6 0x6d42818834855b 0x329427182ad0412 0x140c2718dd1036a)) (q (w 0x263441941b5836a 0x18fa0dac1b50413 0x210a1e6c5c703f2 0x100e448885309b2) (w 0x18641fe8909036d 0x6dc47c869e836f 0x11360da81b78c0a 0x6d43acc1171069))))) (q (q (q (q (w 0x140456c8bb68f43 0x89c6aa84f70a0a 0x6d4302869f0952 0x844c68015006e) (w 0x1b1c45f4021889a 0x19543e289470042 0x863d081b5089a 0x45c09183bd09b5)) (q (w 0x860da844d0042 0xfdc0668ad91ac9 0x3365f684d709b6 0x6d430280210d3d) (w 0x6d61f181748043 0x14ea010c0210411 0x2821dec415081e 0x82050c133051e))) (q (q (w 0xd54594428f82e2 0x640c944158896 0x208c050882a889b 0x20ca050c6f30fe6) (w 0xff462744f79146 0xa6c42c46c78066 0x1e86208800e8537 0x20d21d3c019074d)) (q (w 0x46440247a9988e 0x179c15580b68233 0xa8400c80f08bcf 0x201626087c48f93) (w 0x2dc5e180190555 0x62c12d8288816f 0x2eb4539418b8642 0x211a155c8571136)))) (q (q (q (w 0x347c42b88810232 0x46626087210f8a 0x1d22260c5910029 0xf2414d47498976) (w 0x1f0c4a388c909ba 0x46214dcd1f0f8a 0x13c3a4808f0956 0x10544aa84e314aa)) (q (w 0x68c627850501ba 0x1304309828f0062 0x179a06ec98d0042 0x2cca1e4c1370976) (w 0xaaa2f3c021095a 0x34541e485e70536 0x2c4a98b29017e 0x14140d1895501ba))) (q (q (w 0xc4309828f09c6 0x263452a8021006a 0xdc22e865281bb 0xa6e26b84db01b2) (w 0x138c52a8a0b1065 0x12ec14d8ca5055a 0x844c684c101ba 0x20cc5038d1e81bb)) (q (w 0x37452a84e30537 0x26341478ca5055a 0xaae20a84e081bb 0x179c08c42ad8246) (w 0x32a208cca55131a 0x201452944158312 0x138c4c68a550bcf 0xda06ec0dd051e))))))))) (q (q (q (q (q (q (q (q (w 0x18ac419428f81ae 0x12ec1ed8019106a 0x20cc6de8d1e8c57 0x2f0422e862b0ca7) (w 0x135c474876b0896 0xd744c68a550982 0x18ae5cc802101ba 0x25c13085410569)) (q (w 0xc7401b8c8319ee 0x2e6452a80210d3e 0xdc2ae81fe812f 0x194c5cc80211372) (w 0x25c1e4869f063a 0x1414652848711da 0x29542608b990c56 0xdbc1b5835d131a))) (q (q (w 0xdd204bc02101ba 0x25c6b686130c22 0x28146b8409781ba 0x37426b876b012e) (w 0x19d411c83c683ff 0x251c360815d0b9a 0x2c343e287cf100a 0x347420a848b15ee)) (q (w 0x35c417f88351066 0x130426b876b03fe 0x2954010835d131a 0x57606e8097137e) (w 0x29540ae84e30bcd 0x2f0a0aec097131a 0x60414441ff8032 0x3c0ff81190ef2)))) (q (q (q (w 0xdc027828f1ab6 0x138453b811d09c6 0x35b4309861109ae 0x263404b89bf02ba) (w 0x8406e836b14aa 0x25e005828e809f 0x32bc372834b001d 0x46656c8d7281bb)) (q (w 0x2b640158243078d 0x2adc2ac87e0823b 0x100a0aec031006a 0x3c17585cd1886) (w 0x4743e280d10f1e 0x2f406e848b1a3e 0xd740188d15017e 0x2554260815d0716))) (q (q (w 0x136c0278bed0c0a 0x840e7898d14aa 0x14c05040dd8412 0x25468f80510f9a) (w 0x23243b940a19066 0x31643e287c3128e 0x60632b8832823b 0x2b6c034828b023a)) (q (w 0x28425d805f185e 0x12941d98d048143 0x59a08ec4ad0946 0x47417c820d0142) (w 0x18fc007869f05fe 0x90c175864f09aa 0x464362811b0396 0x14146528ad9026e))))) (q (q (q (q (w 0xe2c4aa80dd09c6 0x2f43028a550062 0x263401084c1009e 0x181406680368143) (w 0x2f602788bf0142 0xf32066c5591371 0x2b6401b845d07fa 0x2f43028ca50a0a)) (q (w 0x263401084c10142 0x17c05b40dd809e 0x1c7c68f40b78976 0xc8c62880b7106a) (w 0x3c419869f023e 0x8452a81b701ba 0x1b1427180a1131a 0x18142828ad9163e))) (q (q (w 0x8605e8ca5009e 0x20a2027c5991715 0x251c45740a18042 0x21da05ec7c5016f) (w 0x37643a887316ca 0x1d8208cc9af101d 0x1f0c4a389931196 0x3664497411b8f8a)) (q (w 0x59e08d8654823b 0x6de4248dc70e15 0x295c08441cb91ae 0xaec15e8aef028a) (w 0x23244c986c10256 0x1f0c3e789470e5a 0x197412680ed0f8a 0x20f4173847d0522)))) (q (q (q (w 0x4264368877109e 0x14ec35b83bd0eb9 0xe141c08ba1025a 0x1f3408d89370f12) (w 0x363441c865d0f8a 0x210a08dc85310b2 0x2ae055812d96f2 0x1f0c4a388c90395)) (q (w 0xe141c186550f8a 0x83c08d80ab02ce 0x1d845bc883e8237 0x1694084811b02cf) (w 0x72e1aa8c4e8237 0x73e005855b0b1a 0xae20ffc2e30d99 0x78e171833903c6))) (q (q (w 0x23bc464855311ad 0xa4432f87cb0f86 0x83630988f48413 0x15dc45b83630699) (w 0x1524231849700e6 0x156403542398a42 0x197412680dd0f8a 0x213c41e82e70522)) (q (w 0x370c3da406b90ee 0x1f143e18947101e 0x5744da81de8487 0x8c401880350ab2) (w 0x13d462d41df9916 0x211c5d684630a96 0x21d442b88951136 0xc840ef82430caa)))))) (q (q (q (q (q (w 0x8342488c8b14ca 0x148403a41df8042 0x4b408e889080eb 0x4b61488958823b) (w 0x20f423e82e70236 0x251c3098955101e 0x21dc42786550f8a 0x1244010820d0992)) (q (w 0x1952147c1df0346 0x243c10442438486 0x2164424851d0a42 0x2e4c11c854c8413) (w 0xa4402b87550473 0x20e41d886b70db6 0x23bc4a3870b0cfe 0x1f343c488c90f96))) (q (q (w 0x118c3e185210a3a 0xda41b384f5141a 0x1f1449b8ba106c6 0x2ac10482b58caa) (w 0x255412185a50236 0x1a34264828f0c26 0x1244010820d041e 0x78a08dc1df0346)) (q (w 0x22d461642098222 0x1dbc38d80750db6 0x29ac3ed8251049e 0x118c27a8bad13d6) (w 0x211c44d88950aa2 0x21d41c5861312aa 0x77c08d888f13da 0x46e1078021041a)))) (q (q (q (w 0x3a0e5c00b0395 0x59a0efc03112be 0x2132147c61312aa 0x87642c8855043a) (w 0x2f3409f819f0dfd 0x78c507873f075a 0x370c1b3824d0522 0x1b0440784f31092)) (q (w 0x251c396874b1192 0x1f143e587c30f9e 0xe54035821d0caa 0x2ca425580bf06ee) (w 0xd401881cf1752 0x1a7c11882ff12aa 0x68c106828f0c26 0x9a209fc0210236))) (q (q (w 0x17542eb82bd0422 0x3b43eb872d1192 0x93414887c50f86 0x21cc41e82e70cba) (w 0x203a0e7c877109e 0x78e42c883916f2 0x201c2f9806d1959 0x72c1d084b50ae6)) (q (w 0x1a425584a506ee 0xa4439f8bcd04d2 0x203c44b8849049a 0x1f0c4a388ef1192) (w 0x2ac01887c50f96 0x78c54584c9039e 0x72e32a8021006a 0x72a0e7c2e71655))))) (q (q (q (q (w 0x255434f82ff027e 0x68c08d828f0c26 0x346a09fc021041a 0x5762ac815d0c62) (w 0x1f144a3872d039d 0x213c41e865d049a 0x1fda0e5c02110ee 0x114c4dd854500fe)) (q (w 0x351431f81df152a 0x89c018803505d6 0x19c42c8d8d14fe 0x1a7c34c815d0042) (w 0x1e243e289470c36 0x231c665407f8f9a 0xe841e183bb0372 0x9a403484ab094a))) (q (q (w 0x5cc12685490522 0xbfc4aa80351092 0x19c25482270462 0x186c34f869902ba) (w 0x1f0c46487c50f1e 0x12c53e84da82e7 0x18fc0ef8a951376 0x2d742e682eb1a8a)) (q (w 0xc401a807f02e6 0x5740558067044e 0x46c0b3869f0d32 0x8409f861b12aa) (w 0x1f144a381a3041a 0x197441e404b8caa 0x12e025883280ff 0x46e41a8c4b101d)))) (q (q (q (w 0x12c07a861f1201 0x60c3cc404b8042 0x8f419c413f8aba 0x232a0aeca4d16d2) (w 0x22b20b9c3850a3a 0xa442a881a398b2 0x68a0e7c0a1105e 0x73c42185511146)) (q (w 0x20ac49480a10926 0x33aa0d1c8331062 0x20040d141cf91ee 0x241429b85ae8347) (w 0x1d542ab834700ea 0x1b3401186cb027a 0x138c27c88e907f2 0x27542a587d305da))) (q (q (w 0x21dc26480dd0b9e 0x264c218802110e6 0x1f0c3c789470f46 0xa4432e80ed0f8a) (w 0x8443b883d11f2 0x8e305869f05fe 0x15741eb844d100d 0x32ac1c9845d052e)) (q (w 0xd9c43484c11316 0x212417f860b06ba 0x5740b140dd806e 0x5763698703049e) (w 0x57456182f10671 0x2c5c35a88b30e66 0x26945f287d303e6 0x174421880e901ba))))))) (q (q (q (q (q (q (w 0x212401b829100ea 0x1e3c23182ff1b86 0x1b043e189931192 0x19543e289370f9e) (w 0xc7c158804b13d6 0x1f144a3860b0d3e 0x16a06ec0230caa 0x2e4c13488e300e6)) (q (w 0xd8c35a86cf0dd2 0x24dc2318b010cfe 0x28340aec0e9128e 0x225c4228a2b1b26) (w 0x232436080dd146e 0x1f143e187cf126e 0x182c34f82ff0caa 0x8e01081a30046))) (q (q (w 0x1f1406ec94713d5 0x220c41f887f0cba 0x840d1802310da 0x8e01081a30486) (w 0x1b6c3a080570471 0x1f341828b270db2 0x1d446487cb11de 0x2c044e987c31326)) (q (w 0x251c27a867f08c6 0x1f1449b8ba106c6 0xe40ae82910cb2 0x374580867f06ce) (w 0x248c27a8ba113a6 0x1f2c477894708c6 0x1e243e189931192 0x24dc3e786c10f9a)))) (q (q (q (w 0x20d414886590f8a 0xe608e8a8b0992 0xe442489cb1089 0x8e01181a30142) (w 0xe606c831f05b1 0xe2011c0231055 0x184401b80d913f6 0x68c0258b9904b2)) (q (w 0x20d2011c0230042 0x8408c40398346 0x20cc0d180230072 0x138434088dc8047) (w 0x1a6401b83fd09ae 0xe602588ed0d3e 0x23a428981ab1291 0x3643dc86ab001e))) (q (q (w 0x186447c803707b2 0x171a01cc04b0072 0x12c01b405783a2 0xe601c80228143) (w 0xe601c830b0045 0xe601c831f0141 0x138432780db14b1 0x8c01c83fd04aa)) (q (w 0x28608b80228073 0x64a06ecceb156d 0xe7c2e28bbf02a2 0x18542c885930c62) (w 0x13d438341198ab2 0x251c4648bcd04ce 0x228c32c87c50f86 0x5745d0411d98b2))))) (q (q (q (q (w 0x274c49b88c90d82 0xa443e287c30f9e 0x21646c688390cba 0x5b408e415188c6) (w 0x12a403581190b0e 0x18542ac869905fe 0xe4011804b156e 0x4b2035c0210142)) (q (w 0x213c41e847d05ce 0x2a82084c8770212 0xc1445986cd056a 0xda433f817302a2) (w 0x2fd44a389930f12 0x41c3e287c30f9a 0x363441c80370cba 0x82459b411990b2))) (q (q (w 0x5e445980730df2 0x237c074826902f6 0x5cc03a824d0602 0x23244c986c1036e) (w 0x1f3c49b89470e5a 0x118c32c87c50f86 0xa444d781b680eb 0x2ac084811900ea)) (q (w 0x12c264806b02ce 0x28401c80230b4a 0x181434f406b8042 0x8c0358ceb00eb) (w 0x2b6464a406b8096 0x22fc27089cd01a2 0xff430c80210d8e 0x2840358b9d01a3)))) (q (q (q (w 0x8e41980390046 0x364540800d1651 0x846908ba5006e 0xaac25540398096) (w 0x18e4035c1250246 0x286011804b006e 0xddc0558a8b1261 0x1a7c05080390bde)) (q (w 0x12c01b806b174a 0x1372074c0210046 0x444a386f313b2 0xf5c3e287cd09c6) (w 0x131c6618d1f09b6 0x35b403480830242 0x3a464d84ab0946 0xe40338ba50042))) (q (q (w 0x1a7c34e80a10c5a 0x8c025803700d6 0x2a2c498882e8023 0x1ac34f80a10bde) (w 0x4404684ab06ee 0x46011804b006e 0x1e744294039822e 0x1ae0418b5e80cf)) (q (w 0x474466816d1711 0xfdc0e585170202 0x129427084db098e 0x49408f8123167a) (w 0x18542ac80dd05fe 0xe45568021156e 0x440258023006e 0x110c10f83b0811b)))))) (q (q (q (q (q (w 0x1540f789270cfe 0x251c26e878910b2 0x20d202ac7cd0f8a 0x138c3e289470e16) (w 0x1ac68f812309b6 0x12a404684ab0742 0xe403a8125155a 0x8c02580370022)) (q (w 0x28402a80668143 0x2ac1d484e306ee 0x330c17f81cb1a3e 0x49425583a100d6) (w 0x38455684a9011a 0x136c27083f70a2e 0xdc00880750246 0x8401c80230096))) (q (q (w 0xe419180748073 0x4602580370022 0x251c5ca403991ee 0x20a445186590f8a) (w 0x2342025c0390042 0x36c169800f15b2 0x25345ce890901a6 0x44025861907fa)) (q (w 0x12c3088b988097 0x2f432a404b8022 0x1a7c01c80d10042 0x12c011801113e2) (w 0x8606c8b288023 0xe7a008c0111065 0xe3c64f402386aa 0x4201cc77919ce)))) (q (q (q (w 0xeec2c54011931a 0x15618d869c8097 0x365a033c46b16ed 0x222a046c7d9133e) (w 0xd7433840a188ca 0x1e2450a8baf0a76 0x1f0c3e689371326 0x195427285190f8a)) (q (w 0x1194231887a8157 0x346327835a817b 0xce419d823d025d 0x20fc26c885081b7) (w 0x7e1e2801e81bb 0x2b2444484e510ed 0x12346118ce881d3 0x16743538b0a8213))) (q (q (w 0x2c28583708233 0x23e64b808f0916 0x4760198989198d 0x42448684af011e) (w 0x4b62718472811f 0xcb2047c4af011d 0x47464b412f8352 0x1c8c5878b44823b)) (q (w 0x1ea441181518e72 0x1fac41b415d98b2 0xd3c013837082cf 0x24340228ce900ca) (w 0x128a013c4af198e 0x10a41b88045869e 0x12bc013848b091a 0x7f461d82d8804f))))) (q (q (q (q (w 0x5ce01a824880cb 0x2aa20d1ca1f0ff9 0xc1c42041ab817a 0x72e3dd887a836f) (w 0x77e577825d04d9 0x78e11d89071ad5 0x2f60d580bd10d9 0x2f20d5c54b1005)) (q (w 0x232a0f9cb310022 0x300440b42098a4e 0x146c29185250d96 0x151419f84130682) (w 0x1b0427e86770a7e 0x1fb43f789470f12 0x32fc437420d8fce 0x20f43fd8879109e))) (q (q (w 0x8761a789c08423 0x87211ccabf0fc9 0x173c06e421d8ab6 0x1dbc11c40dd90fe) (w 0x147c4cc87e90e46 0x21ec1f98d4a8473 0x8ee271888309d2 0x8f633d83310d29)) (q (w 0x7fa121ccab006d 0x28f429f41ff85ca 0x976012851484ab 0xa3e23080290491) (w 0x146442580111081 0xf42b242978a3e 0x105c35a86e900b6 0x19dc23c81f501de)))) (q (q (q (w 0x251c49b84651722 0x196c4798be0807b 0x77c3918ade80b7 0x44c34842b590a2) (w 0x109c14782048227 0x21641268848840b 0x10a4548428f979a 0x167433742b9891a)) (q (w 0x11945198bfc85c7 0x1dbc3f48bfc85d7 0x2e3459d42f19756 0x146451242f980e2) (w 0x149c53c430b89ca 0x93c56543219756 0xd06135826d04a2 0x15e21a5c5e50d15))) (q (q (w 0xd364c385fb087e 0x1e0c398893316d5 0x10ac450435b8f0a 0xcb21b4c4890916) (w 0x10ac2444375806a 0x1a4411086948707 0x10a40818514870b 0xe860058ce88717)) (q (w 0x23243e8849503ed 0x156457343b19266 0xf162c98192877b 0x17fa1e3c5590d7d) (w 0x1adc36687b116de 0xe4c54443c99166 0x31641d88a2c879b 0xf1a1d8c823104a)))))))) (q (q (q (q (q (q (w 0x6e21e3c1890b26 0x16cc2c2414b8296 0xf5e2ac84211922 0xf561c7836b07a9) (w 0xc3e2fe830f0d25 0x19217dc1d705f5 0x141407a43f39576 0x100e28d8a4e87f3)) (q (w 0x20b214ac295104d 0x20dc12f84138a36 0xc7c47b8036882b 0x105434c869d046a) (w 0x265a11ac25f0a1e 0x2d6c411883713a2 0x2ff220ac63316aa 0xeac287441797b6))) (q (q (w 0x117c65e442184be 0x177c30286870c76 0x101c1f284588857 0x20c4364875b099a) (w 0x14f41d4842b002e 0x1bd43c384c30146 0x1dd43b78a6d0e62 0x19c09988370eda)) (q (w 0x1fcc41682f900e2 0x143c24f80bd09c6 0x1084411882b04be 0x10542ce8b5b0332) (w 0x97c271850f046a 0x247c5fc40179052 0x48c196423591e2 0x2b921f2c2dd05ae)))) (q (q (q (w 0x9641ad440785fe 0xbe409988230a7e 0x20a43f9882d1056 0x1a9c00b42f9817a) (w 0x290a00bc25f0a1e 0x142c4ad435b914a 0x2e1a210ccbd0d4e 0x10a4246442b862e)) (q (w 0x127428c87ba8863 0xf3c068443f8932 0xa9c0dc801d0786 0x149c27686c28787) (w 0x20dc411882b1052 0xcc1ba43cf905a 0x11361c688a686eb 0x11f6006855d0181))) (q (q (w 0x25ea249c2a119c5 0x1c5224ac39f199a 0x55e2aa81a902ae 0x18fa254c5971365) (w 0x139c34344c78492 0x1bec26644d58d0a 0x1376008883689b3 0x139e4158afb0a3e)) (q (w 0x20ac41185270e4d 0x20dc3f9882d104a 0x85400b82f689e7 0x40c014850b084a) (w 0x25c49542f78d4e 0xb455e860f09f3 0x12e41dd84d50022 0x191431e84490e4a))))) (q (q (q (q (w 0x19a417b802b0406 0x1a9c34286870206 0x1c8c0ef88228a1f 0x9c40a9826283bf) (w 0x183c2c480970ca2 0x1354008802d157a 0x112439284b90776 0x32f410186450c7a)) (q (w 0x19ac33482f70056 0x1a9c34286870206 0x316437b402d8a1e 0x21f42938886812f) (w 0x286050887882a7 0x3042c282331841 0x98e32789dd092a 0x19442ae8a2f001d))) (q (q (w 0x248459242719692 0xbfc17bc83718da 0x182c66a8af1024e 0xddc1cc84270bde) (w 0xfac13089c1001e 0x9c4327824b04c6 0x12dc04d80af017a 0x177c15486690cd6)) (q (w 0x3e42f58a9711b6 0x19ac016896501fa 0x31c450f409b8d4e 0x20a43f9851b06ce) (w 0x9864138837105a 0x5642c342638966 0xb745bf827519aa 0x9c612c82d90632)))) (q (q (q (w 0x1734131c63304c5 0x17ac54b88db09c6 0x12e0258642884f 0xddc64f8bd90b11) (w 0x17bc31282f70893 0xbde17f82750096 0x49c5ec82790b11 0x12563128cd5193e)) (q (w 0x1efc3e3827900a1 0x2d4424a8a890b16 0x21e043800e84f3 0x49c01c815b82b6) (w 0x33542be858303ba 0xeec1da8643137a 0x2bc417b8279071e 0x24a426180bd02d6))) (q (q (w 0x2a5c46d85e9084e 0x2c14334810101fa 0x1a9c335809b04e2 0x17ac1f6896501f2) (w 0x126201cc02d0bbe 0x1dbc3c481a30892 0x189434b87e90fda 0xbfc13a804b0bde)) (q (w 0x56c093404b8986 0x33542c1857d03ba 0xe3c1dd8643137a 0x2bc441b804b04f2) (w 0x138c2f484c31252 0x19a408080fd152e 0x26c1388b0502d6 0x259407c86a70cd6)))))) (q (q (q (q (q (w 0x177c2f588db07da 0xe4325824b005a 0x173404d8b0504c6 0x17ac54b88db09c6) (w 0xe63538669005a 0x2bc441b82f918e5 0x173458282610966 0x2a5c46d83ed09c6)) (q (w 0xb435386690bd6 0x19ac25f82a88097 0x69a04dc6a70cd2 0x12c04d8a9b096e) (w 0x17ac54b84e30b9a 0xb401c86a70cd2 0x2a5c27181a68137 0xb42f585cd0c66))) (q (q (w 0x2e9201cc09b0072 0x5ae154815b8646 0x5ac0d3cad1006d 0x26c47b803913c6) (w 0x72a01cc6a70cd6 0x361c4f985ab07c2 0x208c273809b9a52 0x1c843b687a70ef6)) (q (w 0x2a2c39f86d50dba 0x7cc34c85ef0c16 0x138c2e6868d0c66 0xa8c62c83ab0516) (w 0xe400b86a70cd6 0x177c2f588db152e 0x2f4279416b805a 0x105420988368397)))) (q (q (q (w 0x5c151816b0396 0x1a9c33580390756 0x17ac54b88db09c6 0x12c1544039805a) (w 0x1a9c33484b70cd6 0x12c20984148097 0x17ac46d84e3106e 0x31ca025c6a7005a)) (q (w 0x92411382231792 0xb42f5803912ca 0x2e5c1d581ca82d7 0x1a9c025816b002e) (w 0xb42f58a9711b6 0x1a9c01c86270d32 0x125c04d4017805a 0x20ac411843f04d2))) (q (q (w 0x1ca436e87a50ef6 0x316432686df0dfa 0x12e272882c8073 0xbfc5d240398072) (w 0x1ca441282b70072 0x17bc3058a8b0c9a 0x443538c590d32 0xe6346863303e6)) (q (w 0x123c5e38bd31519 0xe0414b8a288137 0x5ae421883f1076 0x173401c8cc10135) (w 0x1a2454385e90bbe 0x5c4ad8b97005a 0x1a9c335828b0756 0x2a1c2f4809a8073))))) (q (q (w 0x5c344895b172e 0x15ba0eec02d0d4e 0x66c413422395fe 0x98662c80f50422) (w 0x84411181e502c5 0x1be438081110992 0x51410c817f0e0a 0x9a413382bd0576)) (q (w 0x1ca44728823104a 0x1b7432686d50e5e 0x9842b881e318b2 0x3842e681dd1626) (w 0xa2c1d5819905c2 0x2e5c01c85df0cd6 0x1a9c00b868912b6 0x70c02d12ca)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,17047027771),(8,2089179),(10,136355080093915),(11,139104932921565),(13,136901614297225),(15,128106460676233),(16,8634062628077182607519),(17,963883583579685063),(19,1121514519011066008),(22,139104932954344),(23,222656339492894),(28,1148557009912397993),(30,126035128795224718052622357),(34,118761685819587),(36,15167824019),(37,14630494293),(38,15167840403),(39,8781690621113876734121),(42,140754602647735),(43,8781713157803979792557),(44,1878059875398467634),(45,563016481055899684),(46,77380034150447231890341980),(48,959373384130732181),(50,9298014799895098245269),(51,1540281106178695193),(53,118210990170265),(58,17114685630),(60,421968579764885573702909716409178833223698),(61,873787398823288983),(62,873798943896707223),(63,1693470020338655316),(67,873798943896756375),(68,1022421581300023446),(69,136903627448473),(70,6863008520379512373340),(71,626472923997144094702772338840),(72,963877533245440151),(75,1896141899443912786),(77,586850077400580874594692808852),(78,9335110958272690364570),(79,210021351678011),(80,1144034166347645011),(84,990909029164458135),(85,70125113741322199256195157),(86,140204444147887),(89,1121514518205620386),(90,8560262138234816569415),(91,1878139598783807674),(94,119861130461267),(96,70126220951341722899071142),(97,140754200355000),(98,140754468692181),(102,71939757281747200017547422),(104,909835989534924979),(107,8634062628077182378131),(109,53170702047531346281888693449975382041),(110,70730056491688949046755354),(112,9335174025161020350546),(115,57491017589530227767376192838092308498),(116,138553096568925),(118,1697925783156621341),(120,8560118013149727498376),(122,136904634491092),(132,9187451444438664511640),(134,210015244001311),(135,10330604554030355259400),(137,8458710629299623772347559611744277),(138,115465033918152339079446559),(139,17114833131),(140,1139547609352544425),(141,9298212972023134994584),(142,41376886855392946000521438505370574997),(149,114859537981652103437107245),(150,1121514519011033181),(151,628931273101677823104461815962),(159,1044962121035882659),(163,129758010237125),(164,7261682063566814304858785549402167),(165,8560081977755236089992),(166,8560095491302897246344),(167,1144051209248342203),(168,794832768786544435389847232562),(169,8486484176281428344927),(171,8080547705979137286298),(173,140204712583327),(174,5111783779247407021242921948012600),(176,1053912139914076254),(178,963886880704323638),(179,210023768047710),(181,569517102982141647612019130418),(183,1396185707164540963),(184,990912328840585412),(185,113811333152936),(186,1058466323251028140),(192,25234964536),(194,1121514518205628585),(197,1148518522038804630),(198,1044962120968724638),(199,1053962723153895571),(205,3984938119419493163058),(206,117661368910023),(208,3800443657084633423922),(209,12987471681780974321750),(210,208915598368797),(211,140204444336286),(212,846779546229661850),(213,6288126397753542994863820967960626),(218,8781708649257691160763),(219,981884782848458815),(224,628944270603823729354176716872),(226,136904701575352),(228,6653437517734143567478510691098649),(229,76774833289831970931916952),(230,6288071919930440816244659912687672),(231,1148557006019682478),(233,8781713157804248031390),(236,1053911040402358328),(239,1042410197472648108245088927782),(241,139650460467263),(244,990909029164490907),(245,1441185969377484837),(246,1369127825113989160),(247,1697913690542153753),(249,117661972283475),(251,11437553315291949621270),(253,129208120066218),(254,855786745484386458),(255,216059135631419),(258,77380034150463729598578856),(260,12618144953603627589702),(262,63641212279482684686183116680615886880),(264,5152271845264584161591924760215608),(265,1441184869865873447),(266,9445795942808658739368),(267,13624737989),(270,70126220820726887136690338),(276,628949710917721055763960397918),(282,4685954936513311203401),(284,69824827285529),(285,76170222684452884885250134),(286,115466435870718983905443873),(287,11806479191216153272361),(289,1040442026519478430),(297,218259165700130),(298,12987561753774327054428),(299,1135027515372822675),(302,1135028616763637933),(303,136903896236219),(317,71939609680754869964038323),(320,855786745887121574),(327,93701049016916505224740902),(329,255045269985431156882185461785),(330,12618536826695666352213),(331,100061934182454),(333,9298276034512277405788),(335,1071985916682657955),(341,128657558921370),(342,1053962722684166303),(346,4340896214819938529792671607087142),(348,9187451444438664585364),(351,10403119253),(355,8523382158137434161310),(369,136903694680233),(372,990909029634605204),(373,4685887375921428070455),(376,572007186294038550),(381,1058449279075770522),(389,3357699281317467185177),(391,1720444883556589615),(392,210015244214303),(393,115463853326510728799469615),(394,115463853326510728799469599),(400,572017631923200022),(403,139650796044470),(404,1121514519010992287),(410,8080633275471568978074),(414,15772115107),(416,6287802019076866886268746677338134),(418,8781690634857772146863),(419,1486237360290619461),(421,1139539913106489500),(422,14094924830806597296166),(429,70126220825224439517225110),(431,195717969240100),(432,118210990366873),(434,574474001590633507423142617234),(436,8744747601617900372123),(441,7158138430403755819156),(442,139651869827254),(444,1540278906216013846),(445,17181958331),(446,193520355352608),(447,4685936919366223913033),(449,1067474072463122637),(450,210015244501039),(451,752167665607172152),(452,7748727318113949533057877208006722),(453,1135028616763580605),(464,972894630655320216),(467,4706088545755149215797724698714265),(469,139104932405401),(472,124828453883730839988789304),(475,128106796474565),(478,1071985919434244252),(480,128107534688406),(481,338959789466915542880078902795948510199972),(482,8597223169929810075810),(483,129208119910569),(484,8458074323284170467210377245736988),(486,1071983720075485385),(487,76774833289831970663014508),(488,14130485214428430385174),(489,846820508001854151458145681490),(490,70126220906305177406480579),(491,8744815164409612288203),(492,1058466322043068575),(497,1071985919098577069),(498,76773726363573865208463530),(501,15503679651),(502,15906611389),(505,9298113880736772014229),(508,1121522765885300893),(513,4686036005156035461211),(515,8523238036351483191359),(516,932356736383549611),(518,7343049350197241128486661276581930),(520,15772082339),(521,14630772831),(522,77380587629352080271720540),(523,4685896383670841171993),(524,195719647174733),(528,1139547609218130107),(533,8670811988391068295322),(535,76473265944734366996922555),(536,995414279200546964),(537,1153060608599883932),(538,1720568580225597519),(539,115465402853033813605998624),(541,139654688743483),(542,8376949635118416150647697652203550),(550,7969961824276417274009),(554,209465488687166),(566,855785096552456355),(568,119860593516741),(569,1121517267924459716),(571,10182985580287610781717),(574,8560329699376321839267),(585,7010586999661312336025),(591,10201014327),(596,1121523315238051993),(608,136355080003785),(611,71939794175222701240975528),(617,69827109281877),(620,14130629349410131820618),(622,1794174),(627,1753183),(629,25703686185),(635,16644489273),(636,8634116682819261022382),(638,208915598581789),(648,13208440772759499759657),(661,1720444883556851791),(663,1860056470931521615),(665,15168102547),(668,85772108750997),(691,16913113277),(698,1612349146919657510),(723,90069069184355891866329122),(724,38387453542908282603651134),(728,70729171052474814881349786),(744,195720251088973),(750,1720477324451766382),(753,70729318639943150436868250),(754,139104127639708),(758,138554371817629),(762,66527702081572),(779,8671010170415783207082),(788,15906152610),(793,140204713124055),(800,14351972229807048187922),(816,1121523865060974745),(817,12765570287955625025562),(854,1153058408100339881),(855,216058464321554),(856,13135072691160773132386),(857,1787965339641208866),(859,224855362748446),(860,544986138151632969),(861,1121499123834806441),(862,3481897),(864,3547457),(865,4686036004055584309303),(866,1071985918628880557),(869,213310356422684),(870,216059135492124),(871,217708402933788),(872,220457316237342),(873,222656205258780),(874,233103042428978),(875,213860246470686),(877,217708537167902),(878,231453774987314),(880,120960977141909),(883,990910129817362633),(885,841824919265624663074185379860),(887,3449113),(888,9187469458837173657752),(889,3514649),(892,3219739),(893,3137883),(902,3186987),(903,3219755),(904,10201538617),(910,71939757146614470708412578),(913,3449143),(914,9445795942808390533296),(916,3547447),(917,3383611),(918,3416379),(920,3416411),(922,8560329699925742239912),(925,16712015974),(926,1053968769662468258),(927,229254751731762),(928,3219787),(929,7932955736791659724953),(930,3252551),(933,3481929),(934,579420623739227660753790517298),(935,3187019),(936,968380583385440407),(937,1585335794620014665),(940,17114685564),(945,3449173),(946,1540292101295194191),(947,25703686200),(949,128656686538949),(951,3449175),(955,102262970982492),(956,13020618931),(958,1121523314298650777),(960,9187518980837935972488),(964,3514721),(965,136901613240344),(967,3416421),(968,3449189),(969,1035932929870848162),(971,544996034964029478),(972,1044962122311262374),(973,572017632728244265),(975,1044962122311262411),(976,129205636882578),(977,3416427),(979,3481963),(981,3187055),(982,4685968447312663076937),(985,118761551593629),(987,9298140916629932441796),(990,4464575970687882510377),(991,1071984270166769859),(992,15772180658),(996,8560194574343392796825),(1000,1720444882952609847),(1004,1720477324451766366),(1009,1071986469458731210),(1010,11437553330685045260313),(1024,17114833079),(1028,846827760376045096232773410898),(1030,15704498285),(1031,14020660531782445645949),(1036,1135009371954028636),(1040,1747438440955609109),(1102,886435798775245876927977603158),(1103,837769596450611292),(1104,112161730027669),(1107,972895730301067417),(1109,1071986469458452675),(1110,4464553466435654320178),(1112,563016481123303480),(1113,215509513912350),(1116,589329584920796856174912274598),(1117,136904701567177),(1118,1720444884026351671),(1120,13020651699),(1121,3375225),(1124,3383607),(1125,1540282755446382662),(1127,2804202360970796040210),(1128,1062978719374139562),(1129,7969853728537095381128),(1130,968384434092056726),(1132,1139541013624758459),(1136,15772475570),(1139,1396148323836420134),(1141,8154316667325106069658),(1142,140203705983135),(1143,3481959),(1144,1720444883825385559),(1146,17114833134),(1147,17114833103),(1148,140201558532283),(1149,1022646675111032281760608600102),(1150,9187518984687434784937),(1151,1630363545428901930),(1152,17114800366),(1153,4686036005155095937084),(1157,131404995608734),(1158,136903627808918),(1160,1396172513293557801),(1161,76170997623371307947630762),(1162,1071985916481134748),(1163,1603335349118509092),(1164,14094366414690983952478),(1165,968391031363518614),(1166,1720444882482815007),(1170,1040449725718405270),(1171,544992184458739750),(1172,17114833127),(1173,15504007314),(1174,208915598630972),(1177,3383679),(1178,4686017981958144327735),(1179,3416405),(1180,27918278712),(1181,129207314702490),(1182,227057674862654),(1183,210015244476478),(1184,33249260510082084213694514),(1185,1153058408234655928),(1186,1121523864994226360),(1187,3416445),(1189,563016480049299512),(1191,15238064573655093862462),(1192,136903627563161),(1195,210015244378174),(1197,140754468700347),(1198,3449209),(1200,990910679573176521),(1201,140754200223945),(1202,16980484252),(1203,572023680512278584),(1204,14094276359194802118740),(1205,140754200355032),(1206,1585335794620129312),(1207,139653682085999),(1209,572025880273674325),(1210,572017632124567584),(1211,3137657),(1212,7969822189045649948808),(1214,210015244443710),(1215,8781695141208057634985),(1216,196819494158374),(1217,1121526613773295805),(1218,15168192699),(1219,1720444883556876367),(1223,71939794188723605458084010),(1224,495455339551440964),(1225,3383639),(1226,4685936913318104604734),(1227,210015244501047),(1228,210015244443703),(1229,17114800363),(1230,1121523864993988761),(1232,4686036005156035461182),(1233,140754602614959),(1235,1720444882482847799),(1236,1044962122311327951),(1237,69827109306430),(1238,3407993),(1240,64986552030362042941857945),(1243,100065961246871),(1245,118211527385238),(1248,70126220951332925597876386),(1250,70126220762173494508462216),(1251,140754468643004),(1252,4095654622004349616158),(1255,1058470717337813140),(1258,208915598762076),(1259,12618036868861838114889),(1261,255045269985471699174772064281),(1263,351322555464122401),(1264,208915598762044),(1265,140204444295321),(1266,13208332681418425950249),(1267,139104060145757),(1268,1153061706165313710),(1271,4685914399168258334775),(1275,210015244632151),(1276,1612358492768493638),(1278,1884259),(1279,17114800315),(1280,11806488197316097802265),(1281,210015244476475),(1284,616563659809334222686961025174),(1286,1531274456680013844),(1287,544989436686442532),(1288,9187320822454331687062),(1289,210019539738718),(1290,1531274456680013892),(1291,1531274456948449353),(1292,1022436976006627531),(1293,136903694819512),(1294,4464503924089967542294),(1295,193520355475481),(1296,187473041522713),(1297,188572553150496),(1298,3468402264857372975129),(1302,227055728476210),(1304,1612349146650828835),(1306,3449191),(1308,136902688047257),(1309,13208364209366475661353),(1311,72241988714110318246510746),(1312,210015244501051),(1313,8523224525002509721750),(1314,136902688039065),(1315,2804103279580172009500),(1316,563001636642324512),(1317,14094370921041806483550),(1319,4686036005156035477596),(1320,5152311451789907329214400867582106),(1325,1153058408234410137),(1326,206716306710561),(1328,990910129817329860),(1329,33249260510085932840009801),(1331,8781708649257691013290),(1332,210015244632123),(1334,140204444549336),(1335,8523364143188296319128),(1338,127008023158985),(1341,15168135351),(1345,118761685704857),(1346,13758865594),(1347,139104127262869),(1348,1071983720075436230),(1349,15705358435),(1350,124257901691062),(1351,118210789105823),(1352,1121517267924459668),(1353,1153058408100192409),(1355,139103053717676),(1358,4464575988282216226838),(1359,8560329705974667010202),(1361,11585127268431583174682),(1362,8523251547150365376681),(1363,196819964190758),(1365,8670987641972017627331),(1367,8670825501939333439642),(1368,1720444883825385566),(1369,1720444883825385563),(1370,17114316911),(1372,208915598770267),(1374,129208187412678),(1376,1071985917353828522),(1378,14429634631),(1379,3121495),(1380,119860995530845),(1382,1540300897656692806),(1383,1049463522445557957),(1385,11437481256048577101871),(1386,1067481766225600674),(1387,9335110951675620638893),(1388,15906726044),(1390,138554371448988),(1392,3800421132487614603289),(1393,233653133688870),(1395,1071985919098699932),(1396,4612109404626821242905),(1397,9187455946936901091496),(1398,8781713157803979694253),(1400,139652608213087),(1401,986405429537243288),(1403,11275280441),(1404,155586130198558),(1405,14631485535),(1406,170980971003954),(1409,7969952814328316182681),(1411,69520023853916902279889046),(1412,1603340298128564265),(1415,136903627808791),(1416,11274756151),(1417,1917027),(1418,70730646706404276883505207),(1419,216060276678700),(1420,572015983460925502),(1421,25502392397),(1422,1540282755446382614),(1424,118761551306910),(1430,1245217),(1431,1040449724778659998),(1434,15503646883),(1436,17114800359),(1437,1540300897388240918),(1438,1071983720075550921),(1439,990912328840544408),(1440,11806600824140488728632),(1441,1342104577746755623),(1443,990910679573160136),(1445,193524247806044),(1446,14094366441082954178654),(1447,140204444541112),(1451,1058472921193439433),(1452,11437553313642615029798),(1454,208915598770235),(1456,208922913775708),(1459,3800452665383399792690),(1462,93696436745360302324047897),(1463,229256563843149),(1464,1751970081485447198),(1466,1121524412736520344),(1470,1121523315305283753),(1472,8634062628077182607522),(1473,1144045709810909342),(1474,13208364209366475989071),(1479,1531292598890307604),(1480,1711436583985127484),(1483,140754199961769),(1484,140203705983159),(1485,17114669246),(1487,1062978719844098255),(1489,188022595969046),(1491,1720444882751512638),(1493,1540300897656692758),(1496,1540287703517159497),(1497,117658147291287),(1498,25502392365),(1500,1062978720179380399),(1501,2804202359321729925138),(1502,1585336893997506640),(1503,1148547113099509926),(1506,1720444884026613847),(1507,130305551278274),(1508,995399983804268701),(1509,767592345487607844760214749240),(1512,130307363242181),(1513,124808261599429),(1520,195721459228708),(1521,986391685037899923),(1523,1441211808303480877),(1524,1035952722691031239),(1526,129207382008003),(1529,210015244574767),(1531,1121523865061089433),(1533,126457461932231),(1534,210015244476471),(1535,8560118009301235474568),(1537,25233924137),(1538,208915598762075),(1539,210015244632155),(1540,210015244501023),(1541,25636626463),(1543,544986138151632973),(1544,1121523315103957145),(1545,4686036005154961473596),(1546,107212853936277),(1548,195720317820963),(1550,8781713157805590405283),(1552,819753550150434983),(1554,563016481123246136),(1555,89620667891861),(1556,4685896380920652873750),(1557,1585336896212131920),(1560,8560262141533687939208),(1562,70125667485961969869537416),(1567,118761685508249),(1568,138553163677893),(1570,8781708649256550129839),(1571,1441254147555000445),(1576,860289795624386711),(1580,12483739699),(1583,4058770141606545367113),(1584,210019204194398),(1585,572025878461775931),(1593,17047175336),(1597,17181958351),(1598,140201558532279),(1601,118211795869897),(1603,12483272765),(1606,9187550532427431878822),(1608,119860459299015),(1610,71939794188730202729169068),(1611,819742003801809045),(1616,12684927138),(1618,121510733455532),(1622,31132976175410885589000222),(1624,16040943774),(1626,115457101723629448165965854),(1627,140204712829115),(1628,963870384338944063),(1629,626468994619286449688080244892),(1630,139101912670395),(1632,140204444393673),(1634,1121513418693992617),(1635,136903627808966),(1639,229256563884123),(1640,1040449723100807318),(1641,8523364136590219919510),(1642,16040911006),(1644,96724986320915936273833992),(1647,927846539149631662),(1648,113262516986039),(1650,9408668240539762811033),(1652,972894630654967954),(1654,14351828114618972332050),(1657,12544767872495180750916),(1658,13208350698567593484326),(1660,1144019320927740062),(1661,842270998262964375),(1668,1035945570563047519),(1669,1144052858179518559),(1674,102265185853589),(1675,4827755765672994872631162500858019),(1677,1062978719843868847),(1679,206720401080441),(1681,8781587038872203018398),(1683,1058466322579832990),(1685,120410818838682),(1686,986394983572717723),(1690,963883583378350277),(1691,968380584794800279),(1692,111613651992722),(1694,227066197557310),(1696,71335294344902343807885467),(1698,8707921659766834151599),(1700,1058466873409495202),(1701,990912327565402274),(1703,8707921672961711890605),(1704,1121524414011711682),(1712,14094267337698205089876),(1713,4464607518425329623081),(1715,106663500767381),(1716,7969961822627082551445),(1724,1062978719843958959),(1727,846820508001989285834708910162),(1728,846820507485345285507434299446),(1735,106663500800151),(1739,208919692550236),(1743,1148549312391266462),(1745,8523251547150365376687),(1746,70730646904592900950057044),(1747,7748766872050261587590893558546460),(1749,11946778787),(1750,12987543739375549136988),(1751,1035927978377003071),(1753,8634112146777865838632),(1756,1053942376886517823),(1757,195728774103108),(1759,1697985717815205982),(1767,207274854793308),(1769,93700237423229859704143944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316446481ab1459 0x27bc28f87fc8223 0x1cdc4128b131402 0x12cc41b88230222) (w 0xeac33482e101c2 0x78c2ef866b0516 0x1a244ad8b970072 0x38601686a7002e)) (q (w 0xb8420a804b0421 0xe407b84db0396 0x2e5c1d5866b0516 0x256c01689650d12) (w 0x28420986a7002e 0x1a2401c80f709b6 0xb44b286a7002e 0x1ab404d403981c2))) (q (q (w 0x2a1c4ad85e90072 0x2e5c01680170d12 0x2d0441240398d4e 0xa2c3f7804b8d82) (w 0x2865d3882a8137 0x1a34578809b0d29 0x152c49488988137 0x298c41740e19516)) (q (w 0x23dc10285ef0c16 0x2bec41389a308d6 0x31441b882d1056 0x12e425785df01c2) (w 0xb433484bd0552 0x38601c86a70cd6 0x26c088c3031049 0x31425784bd01c2)))) (q (q (q (w 0x5c34482e112b6 0x26e35386690cd6 0x1a9c04d84c30cd1 0x1f9c0cd896881c3) (w 0x136c05e41638e7e 0x5fc0b1882682ff 0x3841528c591626 0x259407b895b0b9a)) (q (w 0x1a2401685df0136 0x386353866b002e 0xd9c6dd804b0f29 0x38425b88271052) (w 0xb844ad85df0b9a 0x19a401680170d12 0x26c353866b0516 0x130c31988368097))) (q (q (w 0x374c62f81cc81c3 0x1c84180882f113a 0x1cfc0b5874d11de 0x17bc3058a8b0daa) (w 0x20dc62c86a70d32 0x38425b82a503e6 0x256c2ef85cd0096 0xa2c01c802d002e)) (q (w 0x26c35386690cd6 0x23dc0ad81a6805b 0x12fc15488370097 0x1a9c3358669005a) (w 0x1a34639402d8072 0x5c4ad8039005a 0x119441440178d4e 0x1394175402d905a))))) (q (q (q (q (w 0x1a9c21089c68073 0x1a9c06280f48137 0x20aa062c0170b1e 0x2f462c882f16ce) (w 0x5c2c7859b104e 0x1cec00b40e1818a 0x33cc3af8993052a 0x5c2cd80c506ce)) (q (w 0x1a9c070895b09c6 0x38600b859b104e 0x5dc1c08ae30ee1 0x204c438883d1afe) (w 0x2f4070886d10ba 0x163c062859b0b3a 0x316436a40bd802e 0x20b2070c8ef0a92))) (q (q (w 0x386070815b88d6 0xe042a489e51015 0x31405e809b01c2 0x20bc41180170b3a) (w 0x38641580170b1e 0x218c6e9846b15f9 0x3164070885f10c2 0x163c2ce80bd0136)) (q (w 0x2f606280170b36 0x20dc4168bfd1045 0x18cc06287230fd2 0xd9c01c40e1817a) (w 0x2444412809b1052 0x20dc405882d1046 0x16742cd8827018a 0x2f431980e1002e)))) (q (q (q (w 0x2f600b858f105e 0x1ffc4208293110d 0x191c2358861102e 0x23c41540e18c96) (w 0x163c2ce80c501c2 0xeda070c0170b36 0x29c245848d0a16 0x1a9c336890d0946)) (q (w 0x20aa0b1c4bd002e 0x3840b1815b82b6 0x3140ad40e1818a 0x19445428bd282d7) (w 0x19b44868273138e 0x166c54981090136 0x5ac25786a7002e 0x386062802d01c2))) (q (q (w 0x20b405e851b106d 0x67c405416b818a 0x15244c083ad122e 0x1db43c7838106ce) (w 0x275c3b888ef0e96 0x16744158527105e 0x20dc00b858f01c2 0x285a0bfc0c5105a)) (q (w 0x1fcc272851b1442 0x5ac0bf8a5b106e 0x209c062882d0d4e 0x209a0b5c0170b36) (w 0x20ba0bfc0170b36 0x17bc545882b1282 0x163c62c89011336 0x66e31980e1002e)))))) (q (q (q (q (q (w 0x66c4d181cf1735 0x5fc0b580170d4e 0x23dc18f81a682ff 0x5ac00b817f1736) (w 0x5fe0d0882682d7 0x31643f982931055 0x166c2c7808f0a92 0x5c2cd8827002e)) (q (w 0x20544ed87f0833f 0x3842ce819f1022 0x166c047854918b2 0x20a441180170b1e) (w 0x66c44940e182d6 0x21c404780bd02a6 0x166c2c780e110c6 0x23e0b580c5002e))) (q (q (w 0x23c04dc09b1051 0x20a2047c16302d6 0x146405e40e182d6 0x23c41580c5105a) (w 0x10ec00b408f81c2 0x26c412808f0096 0xe34251401782d6 0x18646cf404b8966)) (q (w 0x19a45ba866c811f 0x2f624f88228137 0x31ca062c39b0f7d 0xcc06b40e1829e) (w 0x147c63040d78016 0x203c3ea882b1266 0x1374008814f106a 0x8040b44153802e)))) (q (q (q (w 0x740b1c781138a 0x165c1518185166a 0x5ac00b811a82d7 0x440a780f502a6) (w 0x124c156835a8237 0xa9c2cb81890102 0x177405b87e682a7 0x12dc61f416b906e)) (q (w 0x33540a9816a830b 0x440a780170bde 0xd920b5c11b01ea 0xcc06b892b151a) (w 0x25f406e8d0a8337 0x78c05b87e70fb2 0x139c3ec40b7906e 0x53c0cd40dd906e))) (q (q (w 0x3d408d81850b2e 0x2fc05b41858022 0x67e00889a9153e 0x1c8c36e826f02c9) (w 0x37402887e900d2 0x162c28b816d0202 0x138426d82ab07de 0x193c25480b7017e)) (q (w 0xb1c007819f0a8e 0x78c0b580171882 0x61401b8c59027e 0x53c07a85970236) (w 0x12a41cf40518022 0x61c646858b0ab6 0x2a9205bc597006a 0x54c4bf832b0c9e))))) (q (q (q (q (w 0x53c0b580b700a2 0xa9c07a85970022 0x46c153877d0236 0xa9c5be405181ea) (w 0xec441540b7897a 0x365c3ea88371626 0x3c12b84d709c6 0xdc67c879f0732)) (q (w 0x34d41d040dd8022 0x374019839f0203 0xa2c2c385850306 0x46e06b892a81bb) (w 0x138c15f8065113d 0x135a09fc489091a 0x4fc10b83710a02 0x193c2ad811b065a))) (q (q (w 0x2dc008883501ba 0x165c5be82a3002e 0x2dc01340dd80a2 0x61c45c8c8c8237) (w 0x14408d80dd006a 0xee40a540dd8b2e 0x63c193813f046e 0x193c4958835048a)) (q (w 0xd40c3804f191a 0xa8c05b80170022 0x374028859716fa 0x6bc22e83da809f) (w 0x123209fc3930b16 0x1f6a024c00f0092 0x216a0a5c1e303be 0x52c5ae8823056a)))) (q (q (q (w 0x2b7456a8be303c6 0xecc31f85cd0bda 0x4400b88350092 0x60c0d6838f001e) (w 0x22ec2c3858502da 0x374027813f09f2 0xa8c1458597016e 0x532024c05116fa)) (q (w 0x35c0078ce90772 0x335405b85890ca2 0x19a431683d50c5e 0x13e2cb80510092) (w 0x13c0d7858307b5 0x165c3348b7d0c5a 0x3640cd404f8092 0x138469c8ce881bb))) (q (q (w 0x35e0c180dd01ae 0x35c2c481010181 0x183466a804f0236 0x165c5be82a3016e) (w 0x13e2027c04900a2 0x124027860f0c1a 0x13e14b883e8093 0x3063f982391055)) (q (w 0xc1c41b40d7906e 0x12bc00880d681bb 0x91c0b441019046 0x46e0de81bb08fa) (w 0x40206bc0d71045 0x12402880b70312 0x165c15181628203 0x46e2cb811a827f))))))) (q (q (q (q (q (q (w 0x18a40b480290e49 0x33542c5414b8366 0x135c10b8af2829b 0x740dc8247194a) (w 0x11f408d86650296 0x7425785970202 0x14405b80490972 0x46e25e86608203)) (q (w 0x286a0a5c1310a85 0xdbc450414f8972 0x3294244848b09b6 0x234c031813682a7) (w 0x2ee14180bb0172 0x4de344850d0865 0xbcc46c8a970d09 0x7c4ce4137826e))) (q (q (w 0xa9412c88a70176 0x13a4201401f810a 0x58e25e866e8177 0x3ae07580f30a7d) (w 0x193c1428155160d 0x5ae231852e82cb 0x32e20c1c5330f41 0x1c43fc41858a4e)) (q (w 0xf4c6c0849b13ae 0x1360268092830f 0x23520c7c0dd1045 0x2406f419b8722) (w 0x24e00580928013 0x3a005c00b01bd 0x17c0074047808e 0x35606a800e80bf)))) (q (q (q (w 0x1f8a007c0cf001d 0x96421540cf8c2a 0x67e30183bc81bf 0x26c20d0c0d50bc5) (w 0x185406641a784b6 0x6ae006821c819b 0x61a0d7c51f1851 0x1a340e041878922)) (q (w 0x706008882c8367 0x2e3a06dc29901b5 0x11fa01ec937007a 0x43429f41cb81de) (w 0x2dbc6d3410d8a4a 0x73e20c8c0e839b 0x5c04580bd02b9 0x77615182e282bb))) (q (q (w 0x13a428c8a231761 0x79669b890c83bf 0x60a0f9c4bd1829 0x14b460441838ab2) (w 0x261c2fd8b84840b 0x363c090800a8423 0x86409080088433 0x8664bb88f08243)) (q (w 0xf208ac5310229 0x2241a2403d89da 0x193c13d40898322 0x164c0c4858a843b) (w 0x15744d4818c8447 0x31666a80c51a5a 0x25aa061c2a90185 0xacc676418d897a))))) (q (q (q (q (w 0x133c08580410d96 0x126c075853f0e7e 0x19ec0fa873108d6 0x1f344a389930f12) (w 0x146427487c50f86 0x9e045802681d7 0x252a045c42917a5 0x126a085c2ef09f6)) (q (w 0x8de235852900de 0x20dc3d6801f1055 0x12f44b7882f18e6 0x1a94545859d104e) (w 0x2a4c608866f1472 0x208c00fc4bd054a 0x19dc1ae812c84af 0x4b63c789470ad2))) (q (q (w 0x29ea12dc55b1a6d 0x3fc16d42618ab2 0x9a609687e684c7 0x1a340c784eb0d25) (w 0x20b41e88bfc84df 0x1a940a38837031e 0x19bc33680690c62 0x20ac2578109121a)) (q (w 0x5dc3f9882715c2 0x202c58882a9105e 0x51e154814f1046 0x20a4411830b0fe5) (w 0x51c07a802d105a 0x20ac2598a1a84e3 0xa3a138c2a904e2 0x23243608017188e)))) (q (q (q (w 0x20dc3af876913fe 0xd9c272803908f2 0x5dc5888271104e 0x20a44058823105e) (w 0x51c07a802d105a 0xe61068bfc805b 0x1fcc4118239106d 0x4cc01c4147969e)) (q (w 0x20d42578ac91052 0x1fcc2648017038a 0x20ac5a78837031e 0xb44118b11028e) (w 0x12bc07040398552 0xe441682a9038a 0xb40a3882b169e 0x31416f402d8552))) (q (q (w 0x2094018822b0462 0x15742c580070326 0x2cf41ca84c10c9e 0x115c41040398022) (w 0x4cc0e480a50676 0x43c5b886b70e8e 0x1bcc360869519b2 0x1f3c35e874b1266)) (q (w 0x197c3e587c30f9a 0x17dc01c88270026 0x2c4440588310bf2 0x4441b85711046) (w 0x20ac2f78833105a 0x22cc0ff80da8073 0x230421c840f104a 0xddc1cd83af075a)))))) (q (q (q (q (q (w 0x2db466c816d0b1a 0x23243608b5915a6 0x1f0c3e786bd0e96 0x17bc009865f0f96) (w 0x2cf441340a58496 0xe42ac8651014a 0x9bc2f7818f0fe6 0x2c444168011106e)) (q (w 0xb4419880b1046 0x130441340399056 0xddc357858b06f2 0x14bc48e849d1166) (w 0x300c3e189331326 0x192c128816d043e 0x63c3f2816f04da 0x4441b826f0bde))) (q (q (w 0x208c3f980711066 0x1ca43e78c02814b 0x202c4168039014a 0xb441988231622) (w 0x202c2758bfc8073 0x208c49480a5906e 0x31601c802d1066 0x19e3e1899300cd)) (q (w 0x15644768a6f1309 0x251c60288310c2a 0x300c033882b0f8a 0x31441a88231016) (w 0x1fcc01688330072 0x300c3e786c1188e 0xb441980c5106a 0x2ff441b40679016)))) (q (q (q (w 0x1f0c4998067018b 0x208c40580391806 0x28ea01cc02d1066 0xbfc06e8649156a) (w 0x19e0bb826d04d6 0x17bc2ba80751061 0x1d617f80dd0d3e 0x99c3248ac50aed)) (q (w 0x19c034817700ea 0x1f2c47787c31192 0x287411b834080cf 0x19c415807108d6) (w 0x264c464883302ee 0x1b41e440678f86 0x2fcc076823f04da 0x63c1378511069a))) (q (q (w 0x19c4168011106e 0x23bc49988c90d82 0x1f143e587c30f9e 0x5dc3f98b111a3e) (w 0x20cc01c882f1046 0x20aa033c80b005a 0xddc03480710956 0x23bc464857704da)) (q (w 0x1ef43e587c30c92 0x208c0bb87f31a3e 0x2c444058011031e 0x20bc01688331046) (w 0x358c411406d8072 0x1c42f788f480e3 0xe441788231622 0x20d4405802d1066))))) (q (q (q (q (w 0x1b441680a500ce 0xb6411802d1066 0x3522033c2bf00c9 0x22c246406d8822) (w 0x58a038c4af1522 0x338416b4075854a 0x29602f848a8117 0x28e09982990145)) (q (w 0x122403185e51975 0x37c66f40db8916 0xf7415f845d00ca 0x232a070c259091a) (w 0x28541ae853b016a 0x1a4c0c281b6816b 0x3fc015410f8d22 0x30542464147840e))) (q (q (w 0x26dc486418586d6 0x1b4a0dbcca503fa 0x19ec33b82ef0bb2 0x13c427786d28393) (w 0x15645ab41c98392 0x81e1b5848883ff 0xf92106c00f0055 0x87e01880330116)) (q (w 0x35406583f50055 0x1aca0ebc1d703a2 0xa840d34231849e 0x8de4068ab8834f) (w 0x2a8c16081e70b4d 0x10c01f87130e7e 0xc542218079005e 0x1f4418681f70626)))) (q (q (q (w 0xfe396824d117a 0x2d32021c121094d 0x20ac3ea89330a3e 0x2d20f3c80d0cee) (w 0x190436541f78f12 0x860198020847f 0x13e02789991055 0x19ec3ea89330d2a)) (q (w 0x138c41b8329106a 0x87c170831905fe 0x23040fe802103a2 0x136c2818d2b0022) (w 0x5431e425181b2 0x138432885590b76 0x74410f820307da 0x4412886a90042))) (q (q (w 0x136c28188c11a56 0x29c246401581b2 0x63c34a4021815e 0x13dc3b38166814f) (w 0x138c0ec40af9066 0x3640578d0b09b6 0x2be008883309ee 0x2bc12c83190b61)) (q (w 0x5400680d90062 0x7661ec8014815f 0x29ec25580830535 0x138415584e306b2) (w 0x5406c80af09b6 0xaac66340af83b2 0x79c6858228843f 0x12f401082e3038a)))))))) (q (q (q (q (q (q (q (w 0x2702010c8370126 0x20dc5a680490b1e 0x24cc41b804f0022 0x1260088b610faa) (w 0x253c2f7858f0f7d 0x4ec09382ff1342 0x2d843ea8049097a 0x29ec0108835101a)) (q (w 0x138c282876b06b2 0xcc26d84e10556 0x4441b8015001a 0x3640ec80af043e) (w 0x3428184da801b 0x18c082400d81b2 0x866308836802b 0x289441b84e90381))) (q (q (w 0x5cc23040498472 0x208a027c2150e4a 0x331400e40938182 0x30843cc40af827e) (w 0x972060c0350ca2 0x1844263413f8052 0x34dc5834173806a 0x1d1436d41c58ef2)) (q (w 0x47608e890c83b3 0x14520f3c0d11181 0x8a625784730f66 0x2a42057cb35015d) (w 0x7da08ec473023a 0x2ca0fbc7630ede 0x8040de40b38822 0xe5c55541bb8376)))) (q (q (q (w 0x80607b8120837b 0x20e01b80831219 0x2fda009c0130145 0x37c69340a3897e) (w 0x2b640e88d2d0b8e 0x3d41e380508473 0x8141c288b280a3 0x97606a82d884a3)) (q (w 0x7de3f481f70fd9 0x285423d83630225 0x1db43b789370fd2 0x9ae07d813a8227) (w 0x146c3f984171045 0x20341e7426f89ea 0x44c1048377157a 0x234231825f105a))) (q (q (w 0x20dc23a84f51056 0x82645d859509ce 0xb640d4806b0659 0x1cc412584cf017e) (w 0xb843f487e70dba 0x9c628d89030d22 0x1b3419681071165 0x2fc07282d90352)) (q (w 0x2c6c26781f505c2 0x1cc412586771722 0x1fa43f386dd128e 0x29c28d846509ea) (w 0x152427a851b011a 0x152413885fd0bf6 0x119427a882f011a 0x11d407a882d0a36))))) (q (q (q (q (w 0x9bc416408d906e 0x82441b847501ea 0x236104808d014f 0x12fc0b381f71055) (w 0x20b428d84f5014e 0x166c41b847501ea 0x209a046c08d0412 0x13d43f48763142e)) (q (w 0x19ec12f8c86814f 0x29c416410788ea 0x13d43f38947020e 0x7de5fe883a82cf) (w 0x1e143ed823d0a7d 0x7dc50b89370ec6 0x59c41b84f50a36 0x86c57c80c883ef))) (q (q (w 0xb9c15e82bb01c6 0x11e423f864b08d2 0xd9c21a85dd0622 0x97c0f1882502ce) (w 0x1cac3ed876308ea 0x41c3ef87890faa 0x20dc04681f7105a 0x236046882709ea)) (q (w 0xee01d80e3018d 0x31e03481131675 0x97c4128051000d 0x2d2a028c08d08ea) (w 0x1fb405387890146 0x146c27a86910147 0x13d405140c9906e 0x20aa051c8370a36)))) (q (q (q (w 0x1e2c3a18283018e 0x146c23282650fe6 0x251c4ea843c818f 0x31c50f87850f06) (w 0x318c412825908ca 0x20dc028882d0a36 0xbfc2b8808d09ea 0x163c0518695040a)) (q (w 0x20dc028882d0a36 0x29143f940c7811a 0x1e2450b8a1f104e 0x38e3ed87df0ec6) (w 0x32405185fb04a1 0x942051c8370a36 0x166c41380a706fe 0x2c6c5da86cd0146))) (q (q (w 0x27f441780e309fa 0x20b428d808d09ea 0x146063883700a2 0x27a202ac6a500a9) (w 0x1a9402880ad18f6 0x2ce4028408d80a2 0x208c574882a8147 0x29e27387f3011a)) (q (w 0x209c5d8803d0ed9 0x20b4415882f13c6 0x26405180510022 0x31640bf403d814e) (w 0x20bc35289ff12c6 0x44416846509ea 0xf4051808d00a2 0x8e3cf8022807b)))))) (q (q (q (q (q (w 0x1f041fc82391949 0x3419e8cb100da 0x3e4475405184b2 0x6dc036c4290a2a) (w 0x236033848b091a 0x28e0d48d8f0949 0xefc1e58d690919 0x32844c181b90c7e)) (q (w 0x32c412280a30b42 0x1e4c1ba8329006e 0x23040ee833d011a 0xe2c0d4404b8096) (w 0x325c4db848b091a 0x1232046c037094a 0x1b6033848b00da 0x17d2051c25701e9))) (q (q (w 0x432053cbe703d6 0x1f343c487c31266 0x5ec1828266815b 0x3262ce811a818f) (w 0x140c6a5850317d9 0xdbc030802a81c7 0x5c207ac4890916 0xb72083caf1194a)) (q (w 0x1f52086c2bf028e 0x80416b41139a7a 0x306412782668237 0x152410881cc828f) (w 0xfc4204820c82cf 0x7540e881d7006e 0x22c10082de82e3 0x36c02f408b84b2)))) (q (q (q (w 0x3d610380f482f7 0x532004c0f70011 0x159c50c414d873a 0x5fe4c785c70b8a) (w 0x6de4c781d1152d 0x1a040db41b98d16 0x403c41b7826e 0x64ab824d007e)) (q (w 0x68469b8cd30511 0x29ec470855d0ab6 0x52c27f403f84b2 0x103203cc4590a76) (w 0x5160be8145000a 0x16b20a5c5611839 0x1c343a781c7068e 0x5ee0bd848a82fb))) (q (q (w 0x123a0ebca9701e9 0xd4c0fbc48903e6 0xc8441542018ca2 0x8262958250840f) (w 0x83641a803d1051 0x832108c55f0389 0x984406420d802e 0x9d40a680368437)) (q (w 0x8344a28319062e 0x964257806d0b1e 0x536106858f00ea 0x53427384e91695) (w 0x1e24106858f00ea 0x86c3398ab90fbe 0x2eac0d1414d905a 0x1f6c3ef876f0f12))))) (q (q (q (q (w 0x1e245d181a28473 0x68e3f487ed0ede 0x202c3f98013104d 0x8f622d84508027) (w 0x3c17f85b705bd 0x139c52586950ca2 0x91612c87c1106e 0x9140598bc70451)) (q (w 0x2b6455c87d51266 0x19cc41685cd0bc2 0x2ce10682590f82 0x83412c87c103c9) (w 0x324402b82488453 0xdc22e83db0c7e 0x1b418c83171962 0x331425c80750036))) (q (q (w 0x1f041b88d51029e 0x83433980b304b2 0xa9400d80e080af 0x8340a784b90b36) (w 0xb74023848e81c3 0x13c101813f03a2 0xa8c33386650e4a 0x8343db82590f82)) (q (w 0x167408681be809f 0xac58381d1048e 0x9643e080611ace 0x68c34a410d841a) (w 0xdcc16c806905fe 0x138c28a80f90206 0x12f400e810d091e 0x15c07087b7009e)))) (q (q (q (w 0x534416822909ce 0x158412c87c1106e 0x83433980b314f6 0x15e6588d22809f) (w 0x21e5d9808701be 0x2ffc169862f0b8d 0x2c1c1418b970b3a 0x199410a40f984b2)) (q (w 0xdcc07c82a30cce 0x109420f8483010e 0x12bc01482590f82 0x8f2043c20d097a) (w 0xc6401b85c10b7a 0xafc03380df05ba 0xe8c00e8087091e 0x1f040a684af097a))) (q (q (w 0x2cc53d856104b2 0x3840278567041a 0xe8c02b40878ce6 0x109420f8319062e) (w 0x2c0c244806d0212 0x1f040a680e1010e 0x19cc53d856104b2 0x15a036c04f041a)) (q (w 0x282202bc319062e 0xb5c16c81d51b1e 0x108c0f283a300ae 0x159c036836f042e) (w 0x1f0453d8561009e 0x534339820d04b2 0x15e66787e6809f 0x24cc3c48ab11b59))))))) (q (q (q (q (q (q (w 0x20dc4ea87d50fbe 0x13a412a882d09d2 0x20b44068ccf0f0a 0x99402782570a36) (w 0x20dc0a6882d041a 0x1f0419e8d36809f 0x2dc057406d84b2 0x29625e80a4810f)) (q (w 0x13c057c0171069 0x40c17e404f80aa 0x331c0518bb280ab 0xa0c2d88d2d06ae) (w 0x194413288fd08da 0xa8c0278259041a 0x6ec69540a38d76 0x34b2059c27f1766))) (q (q (w 0x55426d80d30402 0x7405986511422 0x16744a2825900ea 0x83466282a3009e) (w 0x138c5b040e18146 0x290c4a787d501c2 0x1d44a2801d0166 0xa8c05182ff0b3a)) (q (w 0x20dc1068259198a 0x13c00b88350022 0x123c05486e0803b 0x15a45b0835d09c6) (w 0x20dc4a7878d0faa 0x96410686510a8e 0x5c41a8011101a 0x7c0484075809e)))) (q (q (q (w 0xbfc14081550ac6 0x1944006816500ea 0x740278259041a 0x9646d185b0803f) (w 0x24622a8b6080eb 0xbfc26d80a389c6 0x15742ad8d2d00ea 0x19440088837003e)) (q (w 0x5c41a84e704b2 0x331c106401f809e 0x7144a88c2680eb 0x1ecc03a83570af6) (w 0x12bc4a28acf091a 0x13c1068651003e 0x8340a7801d04b2 0x136c2438c30803f))) (q (q (w 0xc5c13b803706e6 0x158c696859503fa 0x6c12c8651001a 0x13c0a98025030a) (w 0x7c152820d0972 0x129427386948037 0x24cc41b82ff04ee 0x122c2718b610faa)) (q (w 0x54c012801b184e 0x7c10682a50972 0x13c00b88350022 0x16ac4c8888c80eb) (w 0x148c459870f038e 0x17bc10789030a4a 0x320c1bb8d17006e 0x2ecc25182e10406))))) (q (q (q (q (w 0xac416f828905ae 0x7842a38837001a 0x5541f5813d101a 0x1e9c246835d02b2) (w 0x122c2718b610fba 0x6c61382590ca2 0xa9425c8153004a 0x20d4008801f041a)) (q (w 0x6e03a804f002e 0x136c27184e70121 0x20d40088837043e 0x108c10a4075802e) (w 0x199c1b88bd10052 0x122c100848f0cca 0xafc03884e70146 0x20dc17f807501a6))) (q (q (w 0x96410686510022 0x20d400d82a5003a 0x1d600f804f002e 0x8cc332866700b9) (w 0x65424684e3044a 0x34b42ad83530402 0x34c5d9828902aa 0x19c03884e7003a)) (q (w 0x6c00f82a500ea 0x20d412c820d0ca2 0x1d419a804f002e 0x6e027820d04b2) (w 0x6c3e0818300a1 0x6e12c820d009e 0x2fec02582a9029d 0x12bc48684a30ea2)))) (q (q (q (w 0x1f54499869509ce 0xb841f6867b15da 0x1b144c281570ab2 0x20d400d84e3194a) (w 0x4441b833d01c6 0x6c1968b8309b6 0x76006801105fe 0xae200fc08f1705)) (q (w 0x10c4052404b895e 0x13e0258095097a 0x20d441684e91825 0xc7c1708837002e) (w 0x17bc2de801f05ba 0x230400e82ff0036 0x1540974051930a 0x2941b9813f024a))) (q (q (w 0x156460801b00be 0x35c25783290119 0xdd4460801d00aa 0x23642e340558036) (w 0x171a02ec22d0352 0x1842f2834b058a 0x17401b8125139e 0xdd402a809d152e)) (q (w 0x1444c288c10036 0x19e350813680bb 0x14602e80510d31 0x139c0ad80490fe5) (w 0x1a9402840499056 0x3244251405180ba 0x170416e801d0ace 0x12bc460898500a2)))))) (q (q (q (q (q (w 0x1a0c20e847280bb 0xb7402e8137197a 0x23044c280510b82 0x20dc052809280bb) (w 0x6c09b80670d06 0x1c44cd805480e3 0x1442e082dd00ba 0x24a028c8c1130a)) (q (w 0x15600d8837097a 0x56c29384d9174d 0x138c1ef882d1056 0x23e441b80550912) (w 0x7417f835107f6 0x15c087405580a2 0x7c2e6831f106e 0x1542e585c90bde))) (q (q (w 0x74416801b106a 0x1443e082cf0abe 0x15e00a809280ab 0x47c59084bd0271) (w 0x6c02b834a80bb 0x133202bc067106e 0x1a042e483df02b6 0x1cc402e805709c6)) (q (w 0x2bc441b86950fce 0xbfc02a813700ce 0xb0c2af801d105a 0x7602887c1059e) (w 0x7c2e58355198d 0x157c167801d0652 0xcf400d80510f82 0x1464808374803b)))) (q (q (q (w 0x1004238841f091d 0x7c56c85c700a2 0x34b4023800f0246 0xb4c16887c1067a) (w 0x2b0200ec01b003a 0x7e245848f0972 0xac3278ad70a2a 0x2f2401583e3003a)) (q (w 0x171a028c01d003e 0x14402ac42d083e 0x11c032401f803e 0x171465e864f0abe) (w 0x1452028c29f131e 0x2f2402a80510bca 0x98a028c01f003a 0x122425e8c15057e))) (q (q (w 0x193c46085cb06a2 0x146028801f003a 0x1563e0804705bd 0x7414f801f00a2) (w 0x1f0469682de803f 0x193c53388c080a3 0x7414f801f00a2 0x15e0e88174803f)) (q (w 0x108c02ec3a308a1 0x1704245848f0972 0x12c0ea80d5006e 0x7c0e8800f0056) (w 0x19442ac87c1008e 0x172038c01d053e 0x10a4212848d0972 0xac01b804b00e2))))) (q (q (q (q (w 0x744007804701aa 0x15642e087c103aa 0x7c00e829f0ca2 0x194027837280bb) (w 0xac3e0801b0066 0x2a5c02e82d90206 0x7414f801f03a2 0x2a5c02e8064809f)) (q (w 0x1c600f801d03a2 0x1a7c41b82390cf5 0x12c034807b09ce 0x13c01b807106e6) (w 0x40c54b802b106a 0x20b40ea81d109c6 0xa7c3e0801f00ae 0x7402e82d905c2))) (q (q (w 0x8ec0d18996809f 0x20dc00d882305e2 0x2940e880690d3e 0x15c41687c1009e) (w 0x139c00e829f003e 0x1941b94071895e 0xa7c3e0805d00e2 0xda032c017003a)) (q (w 0x75409d8451024e 0x2f4c211805d0b82 0x122c6b380610912 0x19407a811d0746) (w 0x1f04052801f03a2 0x19442ac801b009e 0x170a027c01d053e 0x12243db842d083e)))) (q (q (q (w 0x2b345638ab880bb 0x1861bb869f106e 0x121404d863508a1 0x184415406581a2) (w 0x20b4573806300ca 0x6c41a85cd0c9e 0x13c460801d00ae 0x18600b801f0b72)) (q (w 0x114c3ef87891855 0x20b42e684511572 0x1a9434d4065906e 0x7402b80af00ca) (w 0x1b0a032c01f0b72 0x2a5c41b883509ce 0xd3c247869f09c6 0x7400d882300ca))) (q (q (w 0x13c460801f03a2 0x36a030c0610b9a 0x1e244b64065897a 0x4a455c87df00e3) (w 0x1d624284e7020a 0x1d424580fb024d 0x5203ac82d009a 0x20da03ac075026a)) (q (w 0x236411869f0d86 0x232047c04d024d 0x20d403a84e309ce 0x3441b6802b002e) (w 0x7402b81d10036 0xb5416488c10c9e 0xdc2dc85cd009e 0x1d600f81d500c2))))))))) (q (q (q (q (q (q (q (q (w 0xac25e80fd011d 0x74400d842d00ba 0xb54327801d00ae 0x7c0ea8061006e) (w 0x13c4608075069e 0x134135812680bb 0x1742478489097a 0xb54327801d0036)) (q (w 0x7c0ea8061006e 0x13c4608075069e 0x19407d808e80bb 0x1740db85e5091e) (w 0x18401b8075069e 0x193c00e81d50036 0x13c16a82c91182 0x3ec247405d803e))) (q (q (w 0x12f4026812701fa 0xfec01580370f66 0x1742e188ab07ea 0x740ea81d10036) (w 0x13c16a88c10c9e 0x1ecc015405d803e 0x1862e188ab07ea 0x1eca032c42d0705)) (q (w 0x184032802b008a 0x193c460805d095e 0x7e00f81d1009e 0x13e0128bc906d1) (w 0x2b62022c4af0089 0x16d44c182db009e 0x13e257801f003a 0x353c46883550085)))) (q (q (q (w 0xb5c16d864f1182 0x14428a404383a2 0x744014833d0596 0x12bc027804305e6) (w 0x234428a4051803a 0xa402881fd1182 0x13c02182f303a2 0x353a021c01d095e)) (q (w 0x14632788c106a2 0x10c2448a9100aa 0xcf4257801d03a2 0xfd46a04043809e) (w 0x11e02387c10abe 0x6f46bc80831829 0x12c2af836d07ea 0x15602780430056))) (q (q (w 0x1764608a3f1309 0xac025804700aa 0xcf400f801d0086 0x1143d94043809e) (w 0x3c02e4045895e 0x7419e8043008a 0x81c41b400f803e 0x7c03486050bde)) (q (w 0x32c2021c82d001e 0x3f40218045824e 0x157c2e480570916 0x10e00e801f00ba) (w 0x3f40f381271215 0x1c43f640478902 0x41441a81290d22 0x20dc57880470d16))))) (q (q (q (q (w 0x1f041648d790bde 0x1342e48057105a 0x1742af8043097a 0x3c00d801d003e) (w 0x123a021c01f0c0a 0x10c1a885bf1792 0x10e00e801f00ba 0x18c07d804d0089)) (q (w 0x157c007801b0086 0x10e00e801f00ba 0x11e3418aaf152d 0x20aa025c13701b6) (w 0x15c468404f801e 0x244c1a8848880ab 0x15e2af82db0b92 0x153c03980e5119d))) (q (q (w 0x1cc40fa84a1099e 0x293c481876f0dba 0x20d434887e90fce 0x17bc41b882308d6) (w 0x1224271860506ee 0xac202836d03ce 0x13c02b81d10b7e 0x305425e804b09ce)) (q (w 0x92c1a1800f0036 0x15441680430f82 0x12e00e801f00ba 0x20dc022812912e9) (w 0x79c22783a50c2a 0x138c240851507ea 0x1f0400f85ef003a 0x139c00d855f009a)))) (q (q (q (w 0x11625c8055001e 0x1361b680510055 0x112023c047026d 0x12342478047097a) (w 0x1f04021804b009a 0x10e00e801f00ba 0x123c24480ff03e5 0x19ac1e18aea808b)) (q (w 0x189c310848b032e 0x3fc0fd86090c46 0x1141b6802b02d2 0x16cc16d820b07da) (w 0x1743e080430b6a 0xcf400f801d0036 0x10c0658cb08087 0x1a42022cad9003e))) (q (q (w 0x20dc57884d10df6 0x17bc271851500ce 0x7dc416800f003e 0xfd41ef8055017e) (w 0x157c02285c906a2 0x3e02187c105aa 0xd440078bc903d1 0x157c16a80450b92)) (q (w 0x3e021801d0f82 0x10c00f80d51961 0xf4414833d001e 0x185a007c017106a) (w 0x15640ea8bb907ae 0x7e01e80ae803b 0x10e00d818f0225 0x6c41180491069)))))) (q (q (q (q (q (w 0x40410680b7002e 0x9c1064045801e 0x333a013c0451176 0x13a441a4045901a) (w 0x312024c017008f 0x6c41184bd14da 0x1f54499858f041a 0x5c41a80490cee)) (q (w 0x9c00d80388093 0x63406140398092 0x156c6968a508093 0x12e01a80c10c9e) (w 0x163c59c83eb1702 0x9c106800d001e 0x138c361404d8036 0x1cd40d584e70912))) (q (q (w 0x20d42c78665009a 0x208c59c8837002e 0x6c10680270092 0x138c02186768093) (w 0x139c0b181ab167e 0x1244a28017106a 0xe441680270b1e 0x2e04106801b1672)) (q (w 0x20b400683eb0096 0x9c106800f0072 0x3600d8b390b1e 0x3c006880d015d) (w 0x3c4b780ba801b 0x137a013c00d106e 0x20b427183df0de2 0x37401389a10b52)))) (q (q (q (w 0x27fc418896f106e 0x2a2c00d88230192 0x3c08c8835101a 0x3694013c00d041a) (w 0x3400d89ff106e 0x3c00b8835007a 0x36bc13486928073 0x6c4ff88371516)) (q (w 0xe4007880d001a 0x291a021c017106a 0x16ac2b780f30282 0x1e8c1ae8679176a) (w 0x102c2398791128e 0x16a427187e90fce 0x1e6c58a89a10d26 0x9c5458823060e))) (q (q (w 0x3400d89ff106e 0x20d401c800f101a 0x9b2021c043002e 0x4b41468721161e) (w 0x208c2f881771b72 0x20d4406801b1516 0x10c6d98039002e 0x3c4ff8837001a)) (q (w 0x9e006882f004e 0x3441740399056 0x1fa451a81488087 0x20dc18389991632) (w 0x2a2c013801b1046 0xe041d4800f001a 0x1db45d840498086 0x124008882d008a))))) (q (q (q (q (w 0x5c41a800f0086 0x12666088268087 0x12e427187910d61 0x26640d986c30fd2) (w 0x208c0218049106e 0x20340068a8b0036 0x5c41a84e7001e 0x6c0494043804e)) (q (w 0x61a024c0c9004e 0x33042358ab9158e 0x12441b8011105a 0x3c406800d0036) (w 0x9c00b883509ce 0x20a401c80430192 0x114390400d803e 0x2094008882d1222))) (q (q (w 0x3e4cd80af001a 0x12bc536859d1015 0x4a007c00f1056 0xa94377890d00d2) (w 0x24b441189430fb6 0x44416800f0d4a 0x34643882f18e6 0x20a400b88350922)) (q (w 0x3e00b8835007a 0x20b409981df015d 0x20ac41387f30022 0x346394013905e) (w 0x7e54980128037 0x1c8c04b846b1795 0x266c406867d0fb6 0x1674145800f003e)))) (q (q (q (w 0x346438a6d0cda 0x13a4352820d1982 0x5c41a8011105a 0x12bc25e8012801f) (w 0x3e1068cc1001e 0x1d4c11f40138036 0x1bc0d2812b057a 0x6bc4a3872d0f12)) (q (w 0x1fb40ef864b08de 0x4cc4ca83810fce 0x209c41580210606 0x12bc273882f0fe6) (w 0x321c41281dd198a 0x6e41b800d106a 0x2f40498151188d 0x32400d882318b2))) (q (q (w 0x83400788370026 0x3e0068017106a 0x20dc006815d0125 0x3c043800f016e) (w 0x5c41a803d1052 0x2ce40068825000e 0x3e419800d801e 0x373c00787110cb1)) (q (w 0x24ec46083728027 0x5e2718a0d00a6 0x6e2e281710b85 0xa0c144828b070d) (w 0x7e00685ef1136 0xb7a013c8c104b9 0x2667d82d70012 0x16c40ed80250241))))))) (q (q (q (q (q (q (w 0x6542bf8b988073 0xc6c144865102aa 0x7c448403d84b2 0x1f6c4ae8180803f) (w 0x2e6400f880d1572 0x6241458011105a 0x96418d82830512 0x46a00fc03d001a)) (q (w 0x2201cc5b10072 0xc6c00f80391b56 0x2e62004c2590022 0xc6c008808b045e) (w 0x2a00fc009006a 0xb5c16f873d01ee 0xa240c5822b0322 0x440048031003e))) (q (q (w 0xe9a004c31b04b2 0x1764075400b8b3e 0x744d48036803f 0x195466787c4803b) (w 0x1734008882d0eb2 0x156400e4039801e 0xf60748012803b 0x251c021cc871259)) (q (w 0x20b441a86550f8a 0x3408b88330022 0x44021882c808b 0x8c2c24043928e) (w 0x32442b380268047 0x2a24066838f11f2 0x45c00883cd0b22 0x18140a580cf0ab2)))) (q (q (q (w 0x9e01c80451772 0x8c2c98b990325 0x2efc5dc814b0ab2 0xe40678027033a) (w 0x2efa011c605008a 0x2cbc00e8b99078a 0x52c5dc802311da 0xe43028011008a)) (q (w 0xfec69b802c803b 0x2a3c25a803708a2 0x168c34f83c10946 0x12d401e4023801a) (w 0x4462884a71236 0x66c00940278d3e 0x1a7c63e8c8301d2 0x21400940498022))) (q (q (w 0x31f464180e90092 0x168c011814b004e 0xe408b80110c6e 0x181434f8699003a) (w 0x11140b94013801a 0x19442b082108047 0x74255827704fa 0xc92013c6050d3e)) (q (w 0x181434f8027151e 0x170c1f18022804f 0xb2011c0390c0a 0x12ac011855f0ea2) (w 0x9c0a58b9911f2 0x181434f80390026 0x18fc0fc81728027 0x112c22385a30b8e))))) (q (q (q (q (w 0x7401c86050722 0x26ec31f4023801a 0x171c64a8be903f2 0x23e400e80390b86) (w 0x131a013c6050d3e 0x9c64880290836 0xdc09280390022 0x181434f80130046)) (q (w 0x9c1e085a2804f 0x4c0118037024a 0x3400e86050d3e 0x29843a8803c8027) (w 0x106c31f85a30782 0x157c2388401083e 0xc7468d82271a8a 0x74c00e81170022))) (q (q (w 0xd401c86050062 0x11a011c00d0026 0x9e008882d022e 0x9c00688191065) (w 0x7540bf4027822e 0x4c01a8023004e 0xe408b86050022 0x8e3028b988027)) (q (w 0x1802013c0431359 0x5e451889270882 0x23bc39f80c704a6 0x195c3e188c90f96) (w 0x209c64188288053 0x15b41af88f906c6 0x93c1188a470d3e 0x72436787af0052)))) (q (q (q (w 0xbbc17689fd0bb2 0x44416868d0b4a 0x2ae449689470f1e 0x20bc008882d128e) (w 0x24e400684f71046 0x7408b84f7106a 0x8c00780130332 0x4e0068605008a)) (q (w 0x2ae441589fd003d 0x195441a87c5128e 0x45c4198011105a 0x4e0068013003a) (w 0x7660583850dad 0x131200fc00d10e9 0x341574023801a 0x3600684f68053))) (q (q (w 0xb604282a10509 0x1f2c4778ac513f1 0x20aa018c0850caa 0x4441b80310432) (w 0xa743f9882f001a 0x243bb40319062 0x9a01cc04712de 0xcdc29f40098012)) (q (w 0x146c3f689030f12 0x3400488371566 0x11c4188835105e 0x3401c8031105a) (w 0x26018882d106a 0x1f405c805f07e5 0x343bc828b053e 0x8454184e6804f)))))) (q (q (q (q (q (w 0xc6008800d12ee 0x157c02381b51059 0xcbc19980271492 0x25f441485ef05fe) (w 0x20ac273897313ee 0x2bdc00c800d06c2 0x240098837106a 0xe64b98828804f)) (q (w 0x9c4128031013d 0x25dc0048013106e 0x12ec01c882a804f 0x4c41b8027096a) (w 0x82004c8350012 0xc6273802792ee 0xa0a01cc68d096a 0x177c5cf80370632))) (q (q (w 0x5c6a5403d84b2 0xf42b0855f1a5a 0x24dc4c98b1d00d2 0x134c3e287c3105a) (w 0x1f2414580390caa 0x139c0068af70b3e 0x12d441584bb1052 0x5e25a84e702c2)) (q (w 0x20dc00880ab1059 0x12ec4158829002e 0x2bdc00c859f096a 0xe61b08030802f) (w 0xddc2718bed1869 0x134c46580b5105a 0x32f44f3403d88ea 0x10e229845f177a)))) (q (q (q (w 0xdac4bc814b00f9 0x2c1ee80330c0e 0x177c01e88290086 0x264c3c488f11062) (w 0x1f0c3e689371266 0x20ac01c86550f8a 0x642cf836109ce 0x20bc00b8801106e)) (q (w 0xa2c0068af70012 0x3418c80268013 0x2041458ce5050e 0x2e006829d0fe6) (w 0x62414e80090fe5 0x23ea00bcaf7001a 0x19543e587c311de 0x20bc00b88270702))) (q (q (w 0x2bdc006816d0312 0x137200bc49109ce 0x275c17f815b12fa 0x1a44998993050e) (w 0x124432a8a9d0f86 0x842038694804f 0xa2c0ad8011106e 0x31f2008caf7001a)) (q (w 0x96410e80210c3a 0xddc03482871486 0x264c00884990936 0x2bdc006828b1266) (w 0x9c41788c30922 0x34145849109ce 0x1de41cd84aa8023 0x24f441b40279486))))) (q (q (q (q (w 0x113c32a8c7d0f86 0x1fcc04285ef0956 0xce17f800d053a 0x2c644188c450e39) (w 0xe5c5fd8c7d106e 0x69c013882f06ee 0x2bdc14e87f3010a 0x1de412c864f0516)) (q (w 0xcc25582ff001a 0x1fcc042802d050e 0xa2c0068af7053a 0x3404284aa805b) (w 0x23bc4fe85768067 0xcc1bb86550f96 0x1fcc0428027105e 0x340b6828b053a))) (q (q (w 0x341b0802d15ee 0x42013c29d0fe6 0x46013882b002e 0x242cc80f10485) (w 0x2c00888270032 0x9c41584e7002e 0x34145829d0fe6 0x135c416400995ee)) (q (w 0x3628586e68017 0x20b2008c07f003d 0xffc416401787ee 0x7e1fe882c8033) (w 0x20b2013c5071059 0x364416402d8a06 0xe6069882c8067 0x20b201ec5091059)))) (q (q (q (w 0x34b441640438a0a 0x12626d882c808b 0x6a025c4df1059 0x197c007401b8296) (w 0x13e03d8036809b 0x1462a8821319e9 0x3162029c009001d 0x209202ac2b11002)) (q (w 0x164351805506f6 0x14c32b87c51062 0x90202ac00f105e 0xce412981c30e32) (w 0x244447381790576 0xb8441180510602 0x32dc4e38801104a 0x15432584651052))) (q (q (w 0x1cb447788c90d82 0x1f143e587c30f9e 0x20c4007882f0cae 0x1460e080530d46) (w 0x20d440680471161 0x3c0e0805300a2 0x20d2028c9290026 0x4c0e08051046e)) (q (w 0x2402687c5128e 0x12ec4b04013801e 0x15742ad805e809b 0x10341a489f880a3) (w 0x22cc3a0854b11fe 0x302c4ab88b280a7 0x15e34985f900ab 0x76202cc0450091)))))))) (q (q (q (q (q (w 0xe1408a83890eca 0x12a02ec46b178a 0xe400a40618072 0xf8c00b802a802b) (w 0x11416e40658b86 0x170a033c64f0abe 0x11200cc0190abe 0x11601c8019122a)) (q (w 0x16bc2d585f707d1 0x1c600f800a80df 0x2212039c51b12cd 0x1a2a03ac5190a36) (w 0xafc024407b92ca 0xbec01281d680ff 0x309c0eb40818696 0xafc04080ff05e6))) (q (q (w 0x63c05040818916 0x2165a3800a8107 0xfc401b8319024d 0x121429c80df085e) (w 0x1a2c17a8cbd057e 0x1460288a7a810f 0x209c4158235105d 0x63c4d5408b9062)) (q (w 0x2a9a047c4e7011b 0x259a048cd090d1e 0x5b4048809392de 0x1444a782ff050e) (w 0x122405480b1011e 0x19643e588ef0f86 0x2a047c07f0012 0x23e0478091842e)))) (q (q (q (w 0x23e0478091091d 0x19643e189330105 0x22404540838012 0x14e42d880351a6a) (w 0x96416c82f5184e 0x8c15f84890106 0x24fc17f8c070bde 0x19643e18933011e)) (q (w 0x14404940358012 0x24fc603868f011a 0x2432c87c31266 0x29ea01ac08f006a) (w 0x1604691405197a2 0x68403e82890322 0x22c12c8a7b0aba 0x1a2c65e836d0846))) (q (q (w 0x8c10b808300a2 0xbfc01a848b091e 0x23c603893f0bde 0x2432c87c31266) (w 0x32c201ac00f106e 0x12c022c0450066 0xe8c6914017802e 0x108c560819f03aa)) (q (w 0x14e42448127042e 0x8c13582bf182a 0x157c1fa85c28097 0xa7c02f804a80a3) (w 0xdcc228804e8097 0x67c0ea82cd0746 0x8c10b84231582 0x2304025848b091e))))) (q (q (q (q (w 0xbfc2f7829f00a2 0x24cc00b893f180e 0x8e00486590f86 0x202410b805f091d) (w 0x9840cf814b00a2 0x2ec423588930c06 0x8c435888500ea 0x2432c87c31326)) (q (w 0x32f417a800f002e 0x8e01a85df0d16 0x2fc267846b1055 0xbfc041825905b2) (w 0x301c49f87310d1e 0x2432c87670f8a 0xb454b82f309c6 0x8e41b800f0046))) (q (q (w 0x24fc2f782ff036d 0xbcc0048767180e 0x8201ac02d152e 0x12e3e1893309ce) (w 0x8e00780230061 0x2c25882bf05d1 0x8c01680850092 0xc6469b8cd08017)) (q (w 0x29ec01f855b062e 0x13e28d800a8063 0xbfc046803f12dd 0x1f0c49986910d2a) (w 0x8c02780090cb2 0x2cb42a1403f801e 0x6c40d6863f08a6 0x1b414482830052)))) (q (w 0x32f402888c1011a 0x1a4417f85ef0372 0x24cc3c4804f0d2a 0x8c32c87c30f9a) (w 0x13e004803f0bbe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(3,17047027771),(4,991289),(5,1144053407868846170),(6,1139528917520589001),(7,120),(8,206722414592084),(9,255),(10,544757999522279832775745019994),(11,8707921669663378333786),(12,1071986469458436186),(13,8781713157805590405275),(14,1752110270291624014),(15,129206509461594),(16,210023768080478),(17,1144053407936061640),(19,139103053652058),(20,12416516248),(22,139103053717594),(23,222656339492894),(24,1040449723973427362),(25,102815008776282),(26,76473229055752566977060985),(28,102814874558554),(29,1270046982769172501),(30,139103053258842),(31,76776124651989673843318911),(33,121510330343514),(34,1062978717226328154),(35,16912195675),(36,14765211738),(37,207274989240506),(38,990909029768831129),(39,628950012374277603084337143929),(41,492788352830468668895249913766291731464222),(42,1765621069173473326),(43,1765621069173841982),(44,990898583200088154),(45,563016481055899684),(46,7748727257968967633999792628629570),(48,990902981246558298),(50,71939794188743396600021082),(51,71032767570948473843105882),(53,118210990170265),(55,60154260318906063223797990903155015722),(56,129207381909594),(57,572023680512254008),(60,58493090925011555757651898540992593992),(61,139102986403996),(63,120956480823386),(64,626468692387845065626164355224),(65,9371909859828791451739),(67,2821365533219032236938844945599360830033559701),(70,1144014369434050654),(83,11806461199358034903085),(86,207266465415199),(111,1058448729051619482),(115,57491017589530227767376192838092308498),(118,1697925783156621341),(131,76774685711369734985187423),(133,68727597367325),(136,12483289151),(155,1153060608600088763),(162,4036884102509738602490587085209888001314062375),(163,107605835413450544845873187),(165,1071986469458370723),(179,8458710699116307488826641302667292),(181,1860056470931546191),(183,1396185707164540963),(189,626468692387845065625224626329),(190,4337987688260583427149951919310364642023669794),(193,129208120000695),(194,7969952817077162311832),(199,17047142463),(219,626469599635634616806730596539),(229,12544200348022021267485),(230,69293758047160790948467864244087668764),(231,13134626769917887266893),(235,9335025395928023793826),(241,139650460467263),(245,1441185969377484837),(246,1369127825113989160),(247,1697913690542153753),(255,129208120172745),(258,210015244476447),(260,14463967798671845343323),(269,1040434330541727853),(273,1071983718196240553),(301,8523418197379008184471),(304,129208119943351),(351,10403119253),(391,1720444883556589615),(392,210015244214303),(393,115463853326510728799469615),(446,193520355352608),(450,210015244501039),(483,129208119910569),(524,195719647174733),(538,1720568580225597519),(539,115465402853033813605998624),(542,8376949635118416150647697652203550),(550,7969961824276417274009),(571,10182985580287610781717),(627,1753183),(744,195720251088973),(750,1720477324451766382),(817,12765570287955625025562),(859,224855362748446),(860,544986138151632969),(864,3547457),(869,213310356422684),(870,216059135492124),(872,220457316237342),(875,213860246470686),(885,841824919265624663074185379860),(892,3219739),(920,3416411),(927,229254751731762),(935,3187019),(947,25703686200),(964,3514721),(967,3416421),(971,544996034964029478),(977,3416427),(981,3187055),(1000,1720444882952609847),(1030,15704498285),(1110,4464553466435654320178),(1112,563016481123303480),(1113,215509513912350),(1124,3383607),(1125,1540282755446382662),(1143,3481959),(1144,1720444883825385559),(1160,1396172513293557801),(1164,14094366414690983952478),(1170,1040449725718405270),(1177,3383679),(1178,4686017981958144327735),(1179,3416405),(1183,210015244476478),(1187,3416445),(1189,563016480049299512),(1195,210015244378174),(1203,572023680512278584),(1207,139653682085999),(1209,572025880273674325),(1225,3383639),(1227,210015244501047),(1235,1720444882482847799),(1252,4095654622004349616158),(1263,351322555464122401),(1264,208915598762044),(1281,210015244476475),(1287,544989436686442532),(1289,210019539738718),(1302,227055728476210),(1312,210015244501051),(1315,2804103279580172009500),(1326,206716306710561),(1332,210015244632123),(1338,127008023158985),(1341,15168135351),(1349,15705358435),(1385,11437481256048577101871),(1388,15906726044),(1412,1603340298128564265),(1417,1917027),(1419,216060276678700),(1421,25502392397),(1437,1540300897388240918),(1441,1342104577746755623),(1446,14094366441082954178654),(1454,208915598770235),(1456,208922913775708),(1464,1751970081485447198),(1498,25502392365),(1501,2804202359321729925138),(1520,195721459228708),(1538,208915598762075),(1539,210015244632155),(1541,25636626463),(1554,563016481123246136),(1580,12483739699),(1593,17047175336),(1603,12483272765),(1622,31132976175410885589000222),(1626,115457101723629448165965854),(1630,139101912670395),(1674,102265185853589),(1712,14094267337698205089876),(1757,195728774103108),(1759,1697985717815205982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2264998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5ec17f8683036d 0x17bc499814b0d2a 0x4dc32b89670f86 0x2402784b10a36) (w 0xfc2ef800b0046 0x15740184023801e 0x8c41b403194f6 0x1f0c49980208047)) (q (w 0x86004851b0cb2 0x20dc00780230016 0x32f41b781068017 0x12401c807b05e6) (w 0x5c65e4023805a 0xfe01685df0d16 0x4cc03d80150fe9 0x10141be8cbd0252))) (q (q (w 0x743ab877f00f2 0xb423a8673132e 0xea434889190bee 0x1e243e189330016) (w 0x5600486590f9a 0xb403d803905b1 0x13403f848e803b 0xb400e8cbd06de)) (q (w 0x32f4031807a803b 0x13625d804d0916 0x5412c8a130039 0x8c32c87c31266) (w 0x56005803f0012 0x54256807f0915 0x56005802d009a 0x17400183e701cd)))) (q (q (q (w 0x20c447885f708d6 0xac4110868f1056 0x264c49987c50e62 0x123a001c6590f86) (w 0xdbc22f813b010e 0x177c3458cbd05ea 0xc01a804d0102 0x24cc49f8c070106)) (q (w 0x2c1d486590f86 0x2d32001c0150012 0x96c492401d94ea 0x158c22681848047) (w 0x5640eb80250046 0x7412c8a7b05ae 0x760068cbd095a 0x740db804d0101))) (q (q (w 0x24fc34882ff0bde 0xc0068cbd095a 0x1d9c00a851b0016 0xe41b800f0012) (w 0x3600486590096 0x12468a806b057d 0xb4256848b0006 0x20ba005c00b001a)) (q (w 0x84005400d83fe 0x4c41b800f0006 0xcfc0f6833a8007 0x561898cb48017) (w 0x151200ec0031051 0x1a4a010c9df162e 0x7ac2b54023831e 0xd9c0e540258ba6))))) (q (q (q (q (w 0x844ef84590676 0x17440128b170d96 0x1f1449b878f0eae 0x1f3c36087cd0f12) (w 0x2dc402b854b0cb2 0x1a3c29285230bf2 0x20c432c87c31266 0x8600180091052)) (q (w 0x8a012c0311049 0x2432c87c31266 0x24cc53480250047 0x8400486590f86) (w 0x2c245a1402189ce 0x8a016c14500a6 0xb43cb402392de 0x1c243898755105e))) (q (q (w 0x1a4c184802f0d6e 0x23bc3e287a30f1e 0x24cc53482650f96 0x25bc41886590f86) (w 0x148c29280231516 0x8628d80210012 0xddc14182230051 0x20ac59d88cb00d2)) (q (w 0x1da011c7c31326 0x20ac59d88ad0082 0xa62a582650132 0x92c12c88ad10a1) (w 0x1bb400480290046 0xbfc2f785f70da2 0x1a5434883851816 0x24cc52089930a96)))) (q (q (q (w 0x5ac4e440238f86 0x24cc34883851816 0x1f0c2b8802310fe 0x24cc52080250042) (w 0x8400e808d0f86 0x19540108dbf0caa 0x11ec01d86628043 0x8441b40238e62)) (q (w 0x1c5c0054021801e 0x24dc01140258266 0x297429f402388ca 0x1be401187850f8a) (w 0x146c49f8209040a 0x1b5c012402389ca 0xc3c18884430002 0x35843e88911134e))) (q (q (w 0x24cc46486c1109e 0xa443e287c30f9e 0x20f44388011060e 0x24cc46480148003) (w 0x93449a87c30a4a 0x210c42986550522 0x19401e80588023 0x180c2ac80190296)) (q (w 0x208a00ac0210bbe 0x17746058cb515a6 0x540f18c590012 0x24cc01085a50ae2) (w 0x2432c87c31192 0x32f40e88066802b 0xf4013802b00ca 0x17bc00c814b00b2)))))) (q (q (q (q (q (w 0x24cc0c785df0d26 0x8400486590f86 0x208c6568266804b 0x255c00885490e7e) (w 0x232449987c51816 0x2462c86590f86 0x5401281e30002 0x601085a50006)) (q (w 0x4609882e50675 0x182000c001106d 0xdc015801f007a 0xb6416e831903a2) (w 0x5606f8259197a 0x11400a8027002d 0x640c140158bbe 0x441785df0c06))) (q (q (w 0x7bc23b40178042 0x152437586cb039e 0x19643e289370f1e 0x14d405386d70dc6) (w 0x66436b87170016 0xc44187801112ae 0x1b0441280071482 0x19543e187cf1266)) (q (w 0x5400e80170012 0x5408880210002 0x3c41b80210002 0x24cc011843c8003) (w 0x146c23287c3015a 0x1694501882909ca 0x2432c87c31266 0x20dc00180010042)))) (q (q (q (w 0xda000c013001e 0xe03880490066 0x2e29185f712cd 0x25cc0e6800d1055) (w 0x1e2433d843505de 0x1f344a388ef1266 0x176c3e287cb0f86 0x13d432c80ad101a)) (q (w 0x4c41a8837184a 0x3600488290002 0x202c18983c71045 0x1b345dd882f1166) (w 0x11fc21a80ef039a 0x24cc4648789141e 0x11a4233893711de 0x17644a586470c96))) (q (q (w 0x1f34056880d0bb6 0x1ae43e287cb0f86 0x13d432c8c2506ce 0x4c41a8837104e) (w 0x20a4004800d0002 0xcc421b400d801e 0x30144a583851392 0x11c28d8073127e)) (q (w 0x1e243e28947106a 0x1f0c4998c0b0f9a 0x20d2008c0010cae 0x5f200ac0010436) (w 0x2c02b8b710612 0x1e8c3c788311b76 0x1b343e189331816 0x2c6c45884fb0d96))))) (q (q (q (q (w 0x195c3e28947176a 0x16a005c001106a 0x20d4418800b02be 0x5413080011016) (w 0x15c40038c730022 0x132c2d74007906e 0x50c0a08a2d00de 0x1b2c523874f000a)) (q (w 0x2f844f0841901e6 0x20c4589880d16c2 0x2ed40038199078e 0x1f0c3c789470f46) (w 0x20dc41a86570f8a 0x15c400840058002 0x10c0014007906e 0x83c1898c5900ca))) (q (q (w 0x156436587ab0bfe 0x173440685cf0bb2 0x3446489330ae2 0x2b6400d400d8bde) (w 0xa008c5471626 0x1b3402a800b041e 0x12401c80110832 0x19e45ae84e3190e)) (q (w 0x3b42f7800d1162 0x2ed40b7869312ae 0x20dc41a8007031e 0x251c3c780051046) (w 0x1f0c46489330f8a 0xe000880b0cae 0x4420c8a470ad5 0x138c41280490072)))) (q (q (q (w 0x34458814716ba 0x2ed434989570bde 0x1e3c4a389331192 0x195c3e287c301da) (w 0x63c0008823106a 0x6640028837000e 0x15aa001c0130006 0x162ed867903e2)) (q (w 0x14605810b02cd 0x251c3c78549106a 0x24cc3e588ef0f8a 0x20dc00086570f86) (w 0x3c0098003105e 0xf0012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2264998 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4026,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R Z2830 u56 56)⟩,⟨⟨Z506,Z4129,Z506,Z506⟩,(R Z1370 u123 123),Z2154,Z3198⟩,⟨(R u70 Z677 70),(R u32 Z1535 32),Z2360,Z3489⟩,⟨Z926,Z1754,Z2636,Z3756⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4047,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u120 Z2886 120)⟩,⟨(R Z550 u44 44),Z1409,(R Z2196 u59 59),Z3291⟩,⟨(R u71 Z723 71),Z1578,(R u48 Z2389 48),Z3574⟩,⟨Z957,(R Z1795 u67 67),Z2693,Z3801⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4068,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1186 u8 8) u56 56),(R u7 Z1977 7),(R u120 Z2909 120)⟩,⟨Z590,(R Z1454 u61 61),(R Z2270 u112 112),Z3339⟩,⟨(R u1 Z798 1),(R (R u32 Z1613 32) u64 64),(R (R u48 Z2459 48) u64 64),Z3629⟩,⟨Z1004,Z1833,Z2745,Z3854⟩⟩,⟨⟨⟨Z454,Z4104,Z454,Z454⟩,(R u121 Z1261 121),(R (R Z2059 u72 72) u112 112),Z3095⟩,⟨Z633,Z1481,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3390⟩,⟨(R u50 Z858 50),Z1698,(R u121 Z2532 121),Z3708⟩,⟨Z1057,Z1860,(R u120 Z2782 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R u120 Z2836 120)⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,(R Z1374 u123 123),(R (R Z2164 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z688 7),(R u32 Z1543 32),Z2365,Z3505⟩,⟨Z933,(R Z1769 u3 3),(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4052 u26 26) u90 90),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u70 Z1949 70),(R u120 Z2890 120)⟩,⟨Z557,(R (R Z1422 u90 90) u96 96),(R (R Z2221 u111 111) u123 123),(R (R Z3313 u96 96) u112 112)⟩,⟨Z739,(R Z1583 u96 96),Z2395,Z3579⟩,⟨(R Z976 u52 52),Z1799,(R Z2721 u61 61),Z3817⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4075,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1994 71),(R u57 Z2927 57)⟩,⟨(R Z602 u5 5),Z1459,Z2276,Z3353⟩,⟨(R u65 Z821 65),(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57),Z3654⟩,⟨(R Z1027 u5 5),Z1837,(R Z2751 u125 125),Z3861⟩⟩,⟨⟨⟨Z474,Z4111,Z474,Z474⟩,(R Z1345 u59 59),(R u57 Z2074 57),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z644 6),Z1490,(R u48 Z2332 48),Z3417⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u50 Z1710 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3715⟩,⟨(R u6 Z1067 6),(R Z1874 u5 5),(R u120 Z2793 120),Z3883⟩⟩⟩,⟨⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R u120 Z2840 120)⟩,⟨⟨(R Z522 u67 67),Z4156,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1382 32),Z2170,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z697 7),Z1550,(R Z2377 u112 112),Z3522⟩,⟨Z942,Z1777,(R u120 Z2679 120),Z3778⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4058 u26 26) u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),Z1958,(R u120 Z2896 120)⟩,⟨Z569,Z1428,Z2253,Z3320⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1590 32),Z2401,Z3596⟩,⟨Z986,(R (R Z1825 u44 44) u52 52),(R Z2726 u61 61),Z3825⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4080,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1232 57),(R Z2005 u111 111),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z613,Z1466,(R Z2300 u61 61),Z3376⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),(R u57 Z2499 57),Z3663⟩,⟨Z1039,Z1841,(R u50 Z2759 50),Z3866⟩⟩,⟨⟨⟨Z484,Z4117,Z484,Z484⟩,Z1350,(R u57 Z2081 57),(R Z3103 u123 123)⟩,⟨(R u6 Z651 6),(R Z1506 u26 26),Z2339,Z3436⟩,⟨Z902,(R (R Z1742 u66 66) u114 114),Z2594,Z3721⟩,⟨(R u6 Z1074 6),Z1881,Z2817,Z4015⟩⟩⟩,⟨⟨⟨⟨Z187,Z4042,Z187,Z187⟩,(R u7 Z1122 7),(R u6 Z1925 6),Z2846⟩,⟨⟨Z527,Z4161,Z527,Z527⟩,(R u32 Z1392 32),(R (R Z2191 u44 44) u59 59),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u7 Z706 7),Z1572,(R u48 Z2383 48),Z3547⟩,⟨Z951,Z1784,Z2683,Z3786⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4063,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u7 Z1968 7),(R u120 Z2903 120)⟩,⟨Z577,Z1449,Z2263,Z3331⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R u32 Z1609 32) u64 64),(R u48 Z2450 48),Z3616⟩,⟨Z1000,Z1829,Z2736,Z3837⟩⟩,⟨⟨⟨Z434,Z4088,Z434,Z434⟩,(R u121 Z1255 121),(R (R Z2034 u8 8) u56 56),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z622,(R Z1477 u125 125),(R (R Z2324 u105 105) u111 111),Z3384⟩,⟨(R u65 Z837 65),(R u65 Z1685 65),(R u121 Z2525 121),Z3690⟩,⟨(R Z1051 u69 69),Z1849,(R u50 Z2770 50),Z3875⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4122,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1356,(R (R Z2138 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z668 70),(R (R Z1529 u90 90) u96 96),(R u48 Z2343 48),Z3443⟩,⟨Z913,Z1748,(R (R Z2619 u52 52) u59 59),Z3735⟩,⟨(R u70 Z1086 70),Z1889,Z2821,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R u120 Z2833 120)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,(R Z1371 u123 123),Z2156,Z3200⟩,⟨(R u70 Z679 70),(R u32 Z1538 32),Z2361,Z3495⟩,⟨Z928,Z1760,Z2639,Z3758⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4048 u26 26) u90 90),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u120 Z2887 120)⟩,⟨(R Z552 u44 44),Z1410,(R (R (R Z2217 u105 105) u111 111) u123 123),(R u120 Z3292 120)⟩,⟨(R u71 Z726 71),Z1579,(R u48 Z2390 48),Z3575⟩,⟨Z962,(R Z1796 u67 67),(R Z2697 u114 114),Z3803⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4071,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u120 Z1193 120),(R u7 Z1978 7),(R u120 Z2910 120)⟩,⟨Z596,Z1455,(R Z2271 u112 112),Z3341⟩,⟨(R u1 Z800 1),Z1640,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3642⟩,⟨Z1013,Z1834,(R Z2747 u125 125),Z3858⟩⟩,⟨⟨⟨Z460,Z4107,Z460,Z460⟩,(R Z1263 u90 90),(R u57 Z2067 57),Z3096⟩,⟨(R u6 Z638 6),(R u32 Z1483 32),Z2329,Z3412⟩,⟨(R (R Z866 u2 2) u26 26),(R u50 Z1701 50),(R Z2537 u114 114),Z3710⟩,⟨(R u6 Z1060 6),Z1864,(R u120 Z2783 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4032 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u6 Z1914 6),(R u120 Z2837 120)⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,Z1375,(R (R Z2166 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z691 7),(R u32 Z1544 32),Z2372,Z3512⟩,⟨Z935,(R Z1772 u3 3),(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4053 u26 26) u90 90),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R u120 Z2892 120)⟩,⟨Z561,(R (R Z1423 u90 90) u96 96),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3317⟩,⟨(R u48 Z746 48),(R Z1584 u96 96),Z2396,Z3589⟩,⟨(R Z977 u52 52),(R (R Z1820 u44 44) u52 52),(R Z2722 u61 61),Z3818⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4076,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R u71 Z1997 71),(R u57 Z2928 57)⟩,⟨Z609,Z1460,Z2281,Z3372⟩,⟨(R u65 Z824 65),(R u1 Z1655 1),(R u57 (R u50 Z2493 50) 57),Z3656⟩,⟨Z1034,Z1838,(R Z2752 u125 125),Z3862⟩⟩,⟨⟨⟨Z477,Z4112,Z477,Z477⟩,(R Z1346 u59 59),(R u57 Z2076 57),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z647 6),Z1491,(R u48 Z2333 48),Z3425⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1721,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3716⟩,⟨(R u6 Z1069 6),(R Z1875 u5 5),(R u120 Z2794 120),Z3884⟩⟩⟩,⟨⟨⟨⟨Z161,Z4037,Z161,Z161⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R u120 Z2841 120)⟩,⟨⟨(R Z524 u67 67),Z4157,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1383,Z2181,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z700 7),Z1552,(R Z2378 u112 112),Z3524⟩,⟨(R Z945 u67 67),Z1778,(R u120 Z2680 120),Z3780⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4060 u26 26) u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u7 Z1962 7),(R u120 Z2897 120)⟩,⟨Z574,Z1434,Z2257,Z3321⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1593 32),(R u48 Z2437 48),Z3602⟩,⟨Z988,Z1826,Z2729,Z3830⟩⟩,⟨⟨⟨Z421,Z4084,Z421,Z421⟩,(R u57 Z1234 57),Z2011,Z3052⟩,⟨Z616,Z1468,(R Z2302 u61 61),Z3378⟩,⟨(R u65 Z832 65),(R u65 Z1676 65),(R u57 Z2502 57),Z3665⟩,⟨Z1043,Z1843,(R u50 Z2760 50),Z3868⟩⟩,⟨⟨⟨Z490,Z4118,Z490,Z490⟩,Z1351,(R u57 Z2083 57),Z3158⟩,⟨(R u6 Z653 6),Z1516,(R u48 Z2340 48),Z3437⟩,⟨Z903,(R (R Z1744 u66 66) u114 114),(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨(R u6 Z1076 6),Z1883,Z2818,(R (R Z4016 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4043,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u70 Z1935 70),Z2847⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,(R u32 Z1393 32),(R (R Z2193 u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨Z709,Z1573,(R u48 Z2385 48),Z3550⟩,⟨Z952,Z1786,(R u120 Z2690 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4065,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1164,(R u7 Z1971 7),(R u120 Z2906 120)⟩,⟨Z578,(R Z1450 u61 61),Z2264,Z3333⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R u32 Z1610 32) u64 64),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3618⟩,⟨Z1001,Z1830,Z2738,Z3839⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4089,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u121 Z1257 121),(R u120 Z2040 120),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z625,(R Z1478 u125 125),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3385⟩,⟨Z840,(R Z1687 u105 105),(R u121 Z2528 121),Z3691⟩,⟨(R Z1053 u69 69),Z1850,(R u50 Z2771 50),Z3876⟩⟩,⟨⟨⟨Z501,Z4123,Z501,Z501⟩,Z1359,(R (R Z2140 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z670 70),(R (R Z1530 u90 90) u96 96),(R u48 Z2345 48),Z3446⟩,⟨Z916,Z1749,Z2623,Z3737⟩,⟨(R u70 Z1089 70),Z1890,Z2823,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4029,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1099 70),Z1905,(R u120 Z2834 120)⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,(R Z1372 u123 123),Z2158,(R (R Z3205 u122 122) u125 125)⟩,⟨Z682,(R u32 Z1539 32),Z2362,Z3500⟩,⟨Z929,Z1763,(R Z2641 u123 123),Z3759⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4049 u26 26) u90 90),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R u120 Z2888 120)⟩,⟨(R Z553 u44 44),Z1411,(R (R (R Z2219 u105 105) u111 111) u123 123),(R u120 Z3295 120)⟩,⟨(R u71 Z729 71),(R Z1581 u96 96),(R u48 Z2392 48),Z3577⟩,⟨Z963,(R Z1797 u67 67),Z2700,Z3805⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4072,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1196 120),(R u71 Z1988 71),(R u120 Z2911 120)⟩,⟨Z599,Z1456,(R Z2274 u112 112),Z3351⟩,⟨(R u1 Z804 1),(R u1 Z1644 1),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3645⟩,⟨Z1022,Z1835,(R Z2748 u125 125),Z3859⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4108,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1322,(R u57 Z2070 57),Z3097⟩,⟨(R u6 Z641 6),(R u32 Z1484 32),(R u48 Z2330 48),Z3413⟩,⟨Z872,(R u50 Z1705 50),(R u50 Z2547 50),Z3712⟩,⟨(R u6 Z1063 6),Z1866,Z2787,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4033,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R u6 Z1915 6),(R u120 Z2838 120)⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R u32 Z1380 32),(R (R Z2167 u105 105) u122 122),Z3211⟩,⟨(R u7 Z694 7),Z1547,Z2374,Z3517⟩,⟨Z937,Z1774,(R Z2646 u123 123),Z3775⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4054 u26 26) u90 90),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1150 71),(R u70 Z1951 70),(R u120 Z2893 120)⟩,⟨Z562,(R (R Z1424 u90 90) u96 96),Z2251,Z3318⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1585 u96 96),Z2398,Z3591⟩,⟨Z982,(R (R Z1823 u44 44) u52 52),(R Z2724 u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4078,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z610,Z1462,(R Z2297 u61 61),Z3373⟩,⟨(R u65 Z826 65),Z1661,(R u57 (R u50 Z2496 50) 57),Z3658⟩,⟨Z1035,Z1839,Z2753,Z3863⟩⟩,⟨⟨⟨Z480,Z4113,Z480,Z480⟩,(R Z1347 u59 59),(R u57 Z2078 57),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u6 Z648 6),(R u32 Z1496 32),Z2335,Z3427⟩,⟨Z898,Z1724,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3718⟩,⟨(R u6 Z1071 6),(R Z1876 u5 5),(R Z2804 u114 114),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4038,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R u6 Z1923 6),Z2843⟩,⟨⟨(R Z525 u67 67),Z4159,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1384,Z2183,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z703 7),Z1553,(R Z2379 u112 112),Z3531⟩,⟨(R Z947 u67 67),Z1780,Z2681,Z3783⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4061 u26 26) u90 90),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u7 Z1965 7),(R u120 Z2899 120)⟩,⟨Z575,Z1440,Z2258,Z3327⟩,⟨Z766,(R u32 Z1595 32),(R u48 Z2439 48),Z3613⟩,⟨Z993,Z1827,Z2730,Z3833⟩⟩,⟨⟨⟨Z425,Z4085,Z425,Z425⟩,(R u57 Z1235 57),(R u48 Z2016 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z618,Z1471,Z2311,Z3380⟩,⟨(R u65 Z834 65),(R u65 Z1679 65),(R u57 Z2503 57),Z3670⟩,⟨Z1045,Z1846,Z2761,Z3873⟩⟩,⟨⟨⟨Z493,Z4120,Z493,Z493⟩,Z1353,Z2117,Z3178⟩,⟨(R u70 Z664 70),Z1517,(R u48 Z2341 48),Z3439⟩,⟨Z905,(R (R Z1745 u66 66) u114 114),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨(R u6 Z1077 6),Z1884,Z2819,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4045,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u70 Z1938 70),Z2849⟩,⟨⟨Z538,Z4166,Z538,Z538⟩,(R u32 Z1394 32),(R (R Z2194 u44 44) u59 59),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1575,(R u48 Z2387 48),Z3555⟩,⟨Z953,Z1789,(R u120 Z2691 120),Z3789⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4066,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1168 32),(R u7 Z1974 7),(R u120 Z2907 120)⟩,⟨Z579,(R Z1451 u61 61),Z2265,Z3335⟩,⟨Z792,(R (R u32 Z1611 32) u64 64),(R u48 (R Z2457 u44 44) 48),Z3619⟩,⟨Z1002,Z1831,Z2739,Z3840⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4102,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u121 Z1258 121),(R u120 Z2043 120),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨(R Z627 u69 69),(R Z1479 u125 125),(R (R Z2326 u111 111) u125 125),Z3386⟩,⟨Z845,Z1693,(R u121 Z2529 121),Z3696⟩,⟨(R Z1054 u69 69),Z1851,(R Z2777 u56 56),Z3877⟩⟩,⟨⟨⟨Z503,Z4126,Z503,Z503⟩,Z1360,(R (R Z2141 u44 44) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z674 70),(R (R Z1533 u90 90) u96 96),Z2348,Z3467⟩,⟨(R Z919 u3 3),Z1751,Z2632,Z3739⟩,⟨(R u70 Z1091 70),Z1892,Z2824,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4030,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R u120 Z2835 120)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R Z1373 u123 123),Z2161,(R (R Z3206 u122 122) u125 125)⟩,⟨Z686,(R u32 Z1541 32),Z2363,Z3501⟩,⟨Z931,(R Z1768 u3 3),(R Z2642 u123 123),Z3760⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4051 u26 26) u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R u120 Z2889 120)⟩,⟨Z556,Z1421,(R (R Z2220 u105 105) u123 123),(R u120 Z3301 120)⟩,⟨(R Z735 u111 111),(R Z1582 u96 96),Z2394,Z3578⟩,⟨(R Z973 u52 52),(R Z1798 u67 67),Z2713,Z3806⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4074,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1202 120),(R u71 Z1991 71),(R u57 Z2926 57)⟩,⟨(R Z601 u5 5),Z1457,(R Z2275 u112 112),Z3352⟩,⟨(R u1 Z811 1),(R u1 Z1647 1),Z2488,Z3651⟩,⟨(R Z1025 u5 5),Z1836,(R Z2750 u125 125),Z3860⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4110,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1344 u59 59),(R u57 Z2072 57),Z3098⟩,⟨(R u6 Z642 6),(R u32 Z1485 32),(R u48 Z2331 48),Z3415⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u50 Z1707 50),(R u50 Z2560 50),Z3713⟩,⟨(R u6 Z1065 6),Z1869,Z2788,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4034,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1110,(R u6 Z1918 6),(R u120 Z2839 120)⟩,⟨⟨(R Z521 u67 67),Z4155,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u32 Z1381 32),(R (R Z2168 u105 105) u122 122),Z3231⟩,⟨(R u7 Z695 7),Z1549,(R Z2376 u112 112),Z3519⟩,⟨Z939,Z1775,(R u120 Z2678 120),Z3776⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4057 u26 26) u90 90),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1152 71),Z1952,(R u120 Z2894 120)⟩,⟨Z563,(R (R Z1427 u90 90) u96 96),Z2252,Z3319⟩,⟨(R u32 Z751 32),(R u32 Z1588 32),Z2399,Z3593⟩,⟨Z985,(R (R Z1824 u44 44) u52 52),(R Z2725 u61 61),Z3824⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4079,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1231 57),(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨Z612,Z1465,(R Z2299 u61 61),Z3375⟩,⟨(R u65 Z828 65),(R u65 Z1670 65),(R u57 (R u50 Z2497 50) 57),Z3661⟩,⟨Z1037,Z1840,(R u50 Z2758 50),Z3864⟩⟩,⟨⟨⟨Z481,Z4114,Z481,Z481⟩,(R Z1348 u59 59),(R u57 Z2080 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u6 Z650 6),(R u32 Z1497 32),Z2337,Z3434⟩,⟨Z900,Z1730,(R (R u50 Z2566 50) u58 58),Z3719⟩,⟨(R u6 Z1073 6),Z1880,Z2806,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4039,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2845⟩,⟨⟨(R Z526 u67 67),Z4160,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1385,Z2188,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z704 7),Z1571,(R Z2381 u112 112),Z3545⟩,⟨(R Z950 u67 67),Z1783,Z2682,Z3784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4062 u26 26) u90 90),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1158,(R u7 Z1967 7),(R u120 Z2902 120)⟩,⟨Z576,Z1445,Z2259,Z3328⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1599 32),(R u48 Z2444 48),Z3614⟩,⟨Z998,Z1828,Z2733,Z3835⟩⟩,⟨⟨⟨Z428,Z4087,Z428,Z428⟩,(R Z1237 u26 26),(R u48 Z2022 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z619,(R Z1476 u125 125),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3382⟩,⟨(R u65 Z835 65),(R u65 Z1682 65),(R u57 Z2505 57),Z3689⟩,⟨Z1048,Z1848,Z2762,Z3874⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4121,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1354,Z2126,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z667 70),(R (R Z1528 u90 90) u96 96),(R u48 Z2342 48),Z3441⟩,⟨Z907,Z1746,(R (R Z2618 u52 52) u59 59),Z3733⟩,⟨Z1079,Z1886,Z2820,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4046,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u70 Z1940 70),Z2850⟩,⟨⟨(R Z549 u44 44),Z4167,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1395,(R (R Z2195 u44 44) u59 59),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1576,(R u48 Z2388 48),Z3572⟩,⟨Z954,(R Z1794 u67 67),(R u120 Z2692 120),Z3792⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4067,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1174 32),(R u7 Z1976 7),(R u120 Z2908 120)⟩,⟨Z580,(R Z1452 u61 61),Z2269,Z3337⟩,⟨(R u1 Z795 1),(R (R u32 Z1612 32) u64 64),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3620⟩,⟨Z1003,Z1832,Z2742,Z3841⟩⟩,⟨⟨⟨Z451,Z4103,Z451,Z451⟩,(R u121 Z1260 121),(R u120 Z2049 120),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),(R (R Z2327 u105 105) u125 125),Z3388⟩,⟨(R u50 Z849 50),(R u50 Z1696 50),(R u121 Z2531 121),Z3707⟩,⟨(R Z1056 u69 69),Z1852,(R u120 Z2781 120),Z3878⟩⟩,⟨⟨⟨Z504,Z4127,Z504,Z504⟩,Z1365,(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u70 Z676 70),Z1534,Z2354,Z3488⟩,⟨(R Z921 u3 3),Z1752,Z2633,Z3742⟩,⟨(R u70 Z1093 70),Z1895,(R Z2829 u56 56),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
