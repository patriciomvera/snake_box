import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2227492 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 1035945575865450695) (lf 69826438324271) (lf 136354877866086)) (node (lf 6241361941) (lf 132505178579145) (lf 141304291885296) (lf 6241361941)) (node (lf 8560118009301034123428) (lf 1810525) (lf 3227987) (lf 8560118009301034123428)) (node (lf 12819341467) (lf 136905372803303) (lf 3506557) (lf 12819341467))) (node (node (lf 1695903) (lf 8560262142083443753096) (lf 1085497268139327664) (lf 1695903)) (node (lf 6375596055) (lf 1531270608053633044) (lf 3211529) (lf 6375596055)) (node (lf 11879686315) (lf 1135028616763703500) (lf 3162463) (lf 11879686315)) (node (lf 16980091037) (lf 61030076801099) (lf 116559507521576) (lf 16980091037))) (node (node (lf 1237015) (lf 5436448837) (lf 140754200363192) (lf 1237015)) (node (lf 2886000675) (lf 122060287959190) (lf 3309863) (lf 2886000675)) (node (lf 11879702699) (lf 140202699612367) (lf 3441003) (lf 11879702699)) (node (lf 175926021586976) (lf 62129722712109) (lf 136352864600136) (lf 175926021586976))) (node (node (lf 119309428007061) (lf 5302214727) (lf 2089087) (lf 119309428007061)) (node (lf 6912532515) (lf 1794139) (lf 3424567) (lf 6912532515)) (node (lf 97318457409704) (lf 6644342821) (lf 3506547) (lf 97318457409704)) (node (lf 1630279) (lf 1135039063399416012) (lf 131955757547606) (lf 1630279)))) (node (node (node (lf 110512261243017) (lf 1477224663142154308) (lf 110621361578709332567638062) (lf 136355146301546)) (node (lf 14832345243) (lf 5839167571) (lf 3187075) (lf 14832345243)) (node (lf 1400875) (lf 68725718605853) (lf 3473749) (lf 1400875)) (node (lf 1564827) (lf 136904835915945) (lf 3441023) (lf 1564827))) (node (node (lf 1812111379) (lf 14698520779) (lf 24831082578) (lf 1812111379)) (node (lf 14966595743) (lf 120960776315076) (lf 3244301) (lf 14966595743)) (node (lf 15906250925) (lf 1135028616360984732) (lf 3375461) (lf 15906250925)) (node (lf 516127) (lf 13355938164705535279146) (lf 126455112319016) (lf 516127))) (node (node (lf 5838659603) (lf 7315628109) (lf 2072701) (lf 5838659603)) (node (lf 3020234789) (lf 136903762043093) (lf 3195179) (lf 3020234789)) (node (lf 12819226795) (lf 1144036915530088654) (lf 3342701) (lf 12819226795)) (node (lf 1663175) (lf 7584194637) (lf 119860995244116) (lf 1663175))) (node (node (lf 7969822186296669536392) (lf 14027448523) (lf 210015244501054) (lf 7969822186296669536392)) (node (lf 11678318759) (lf 12765570287955625000986) (lf 3440961) (lf 11678318759)) (node (lf 20670021652) (lf 195720318058532) (lf 3408249) (lf 20670021652)) (node (lf 56630687948871) (lf 62129856929895) (lf 1785946) (lf 56630687948871)))) (node (node (node (lf 630813) (lf 119311039013063) (lf 1657386792662171696) (lf 138554572243056)) (node (lf 14832345237) (lf 5839151123) (lf 3293443) (lf 14832345237)) (node (lf 15772016811) (lf 12839492372788972978204) (lf 3408215) (lf 15772016811)) (node (lf 1548349) (lf 132506789159081) (lf 109961363914776) (lf 1548349))) (node (node (lf 5704425491) (lf 15772278987) (lf 3080313) (lf 5704425491)) (node (lf 12819095703) (lf 1761367) (lf 3162383) (lf 12819095703)) (node (lf 1433647) (lf 69825364451359) (lf 3506533) (lf 1433647)) (node (lf 8523341871) (lf 15839617226) (lf 138549740404776) (lf 8523341871))) (node (node (lf 14362542231) (lf 14027432133) (lf 1711436585126035516) (lf 14362542231)) (node (lf 1376421) (lf 136903762043033) (lf 3375413) (lf 1376421)) (node (lf 7583703087) (lf 1144036915261587614) (lf 3408241) (lf 7583703087)) (node (lf 5704851525) (lf 110016824881924623630434348) (lf 131955623329876) (lf 5704851525))) (node (node (lf 1270031589472165906) (lf 14966972615) (lf 17181958334) (lf 1270031589472165906)) (node (lf 1333091880732508196) (lf 122610379350171) (lf 3227975) (lf 1333091880732508196)) (node (lf 20804255766) (lf 1612349146651181094) (lf 3539321) (lf 20804255766)) (node (lf 15503794375) (lf 69826572574823) (lf 1884262) (lf 15503794375)))) (node (node (node (lf 1679533) (lf 128107668906181) (lf 141303419314385) (lf 139654889193596)) (node (lf 6375612447) (lf 51132995624981) (lf 3482023) (lf 6375612447)) (node (lf 4094042157) (lf 139103053766861) (lf 3391835) (lf 4094042157)) (node (lf 8389107741) (lf 1080992019110232232) (lf 136349643374616) (lf 8389107741))) (node (node (lf 117108525703317) (lf 1679437) (lf 141303956185273) (lf 117108525703317)) (node (lf 88521357631641) (lf 1540278906820018198) (lf 3326223) (lf 88521357631641)) (node (lf 3154468903) (lf 12913288357382577569822) (lf 3424615) (lf 3154468903)) (node (lf 139650795946142) (lf 15772237994) (lf 1638472) (lf 139650795946142))) (node (node (lf 1261025489527685128) (lf 15906480325) (lf 140754468831452) (lf 1261025489527685128)) (node (lf 56627600613411) (lf 136903761928345) (lf 3506485) (lf 56627600613411)) (node (lf 97318524526761) (lf 7181492323) (lf 3359091) (lf 97318524526761)) (node (lf 14295834821) (lf 139104127639757) (lf 119861129461846) (lf 14295834821))) (node (node (lf 1946378261) (lf 1513254010252525640) (lf 141304359002353) (lf 1946378261)) (node (lf 128105521160357) (lf 122060556427418) (lf 3342667) (lf 128105521160357)) (node (lf 16644513960) (lf 15571148966) (lf 3391869) (lf 16644513960)) (node (lf 14430101703) (lf 69826572574767) (lf 2064508) (lf 14430101703))))) (node (node (node (node (lf 145138219417609) (lf 1646665) (lf 69826438291535) (lf 138553901154406)) (node (lf 6241624093) (lf 114912791199944) (lf 141304291852528) (lf 6241624093)) (node (lf 8560081976655523119240) (lf 51133398294605) (lf 3375445) (lf 8560081976655523119240)) (node (lf 1548459) (lf 132506789404873) (lf 3359103) (lf 1548459))) (node (node (lf 1695919) (lf 1663051) (lf 1153054011597390000) (lf 1695919)) (node (lf 6375858207) (lf 121510599237829) (lf 3227913) (lf 6375858207)) (node (lf 11611234469) (lf 995415378645057692) (lf 3318163) (lf 11611234469)) (node (lf 138551150084252) (lf 61030076801067) (lf 117659019165736) (lf 138551150084252))) (node (node (lf 1677910035) (lf 6241787981) (lf 140754200232120) (lf 1677910035)) (node (lf 6644097059) (lf 118761685827734) (lf 3408169) (lf 6644097059)) (node (lf 11879702695) (lf 140202699612319) (lf 3457387) (lf 11879702695)) (node (lf 175925887369248) (lf 8389501035) (lf 138551887888456) (lf 175925887369248))) (node (node (lf 6789122479188201341064) (lf 6375989319) (lf 69826438225983) (lf 6789122479188201341064)) (node (lf 6912598055) (lf 52233044189259) (lf 3473719) (lf 6912598055)) (node (lf 131953275027628) (lf 195720318304324) (lf 3539315) (lf 131953275027628)) (node (lf 47834058006599) (lf 1135039063399415980) (lf 136353804124246) (lf 47834058006599)))) (node (node (node (lf 11275534473) (lf 1477220814650114056) (lf 1974385) (lf 138554169589866)) (node (lf 10805813397) (lf 6107603027) (lf 3195139) (lf 10805813397)) (node (lf 1342097980676988962) (lf 68725718556749) (lf 3490133) (lf 1342097980676988962)) (node (lf 12819194011) (lf 128108608430249) (lf 3473791) (lf 12819194011))) (node (node (lf 5570207763) (lf 15772262603) (lf 3080313) (lf 5570207763)) (node (lf 10671579287) (lf 120960776315028) (lf 3260685) (lf 10671579287)) (node (lf 15906218149) (lf 1826911) (lf 3391845) (lf 15906218149)) (node (lf 1040447) (lf 13355929156955920744490) (lf 128654135607336) (lf 1040447))) (node (node (lf 5838725143) (lf 14027432139) (lf 208915598770268) (lf 5838725143)) (node (lf 3020234789) (lf 119311441764505) (lf 3309867) (lf 3020234789)) (node (lf 12819226791) (lf 1004422578034032798) (lf 3285391) (lf 12819226791)) (node (lf 13557612740) (lf 7584194605) (lf 1736788) (lf 13557612740))) (node (node (lf 7969822190145161576584) (lf 14966989007) (lf 1720444884026638398) (lf 7969822190145161576584)) (node (lf 15436464295) (lf 12765561280206010400794) (lf 3522881) (lf 15436464295)) (node (lf 20669825044) (lf 1892455) (lf 3424633) (lf 20669825044)) (node (lf 1468220762757857351) (lf 69826572574827) (lf 126458467762266) (lf 1468220762757857351)))) (node (node (node (lf 147339658756124) (lf 128107132035271) (lf 141303419347177) (lf 139654083887216)) (node (lf 14832607389) (lf 6107586579) (lf 3350935) (lf 14832607389)) (node (lf 128654538801323) (lf 121510733455565) (lf 3424599) (lf 128654538801323)) (node (lf 499757) (lf 136904835670185) (lf 1245208) (lf 499757))) (node (node (lf 1946361877) (lf 129207314800843) (lf 3080313) (lf 1946361877)) (node (lf 14966579351) (lf 52232641470535) (lf 3211535) (lf 14966579351)) (node (lf 3288719399) (lf 69825364418639) (lf 3539301) (lf 3288719399)) (node (lf 8523341855) (lf 15839617194) (lf 139649252048936) (lf 8523341855))) (node (node (lf 14362591383) (lf 14832771277) (lf 1711436585126035516) (lf 14362591383)) (node (lf 1409189) (lf 136903762026697) (lf 3391797) (lf 1409189)) (node (lf 7583703085) (lf 843875) (lf 3441009) (lf 7583703085)) (node (lf 5704884293) (lf 139104396091627) (lf 136353669906516) (lf 5704884293))) (node (node (lf 14698127515) (lf 999913480378728646) (lf 140754602934462) (lf 14698127515)) (node (lf 1333088032240467976) (lf 121510733373595) (lf 3457353) (lf 1333088032240467976)) (node (lf 20804059158) (lf 1612345298024710182) (lf 3187075) (lf 20804059158)) (node (lf 118211393167559) (lf 62129856897103) (lf 1917034) (lf 118211393167559)))) (node (node (node (lf 13691617436) (lf 128107668971721) (lf 141303419314353) (lf 13691617436)) (node (lf 2080595991) (lf 46734814781461) (lf 3514795) (lf 2080595991)) (node (lf 7315267629) (lf 139103053766813) (lf 3490139) (lf 7315267629)) (node (lf 8389107757) (lf 1117020816129196200) (lf 138548666662936) (lf 8389107757))) (node (node (lf 10470228117) (lf 5436448843) (lf 141303956054201) (lf 10470228117)) (node (lf 10805821596) (lf 1540282755446259734) (lf 3375385) (lf 10805821596)) (node (lf 4228243495) (lf 122610245099727) (lf 3457383) (lf 4228243495)) (node (lf 4228358193) (lf 1941613) (lf 126457259802696) (lf 4228358193))) (node (node (lf 101715094462613) (lf 15906611405) (lf 140754468831420) (lf 101715094462613)) (node (lf 56628003282983) (lf 977398781112287384) (lf 3522869) (lf 56628003282983)) (node (lf 132503030849709) (lf 6913024035) (lf 3391859) (lf 132503030849709)) (node (lf 14295867589) (lf 139104127639725) (lf 1753174) (lf 14295867589))) (node (node (lf 2214830101) (lf 1513271052884099148) (lf 141304358969585) (lf 2214830101)) (node (lf 128104447385737) (lf 999920078253801626) (lf 3178833) (lf 128104447385737)) (node (lf 16644513944) (lf 127558852591782) (lf 3416479) (lf 16644513944)) (node (lf 15503843527) (lf 69826438324327) (lf 2080894) (lf 15503843527))))) (node (node (node (node (lf 145140366901257) (lf 44535120453701) (lf 69826438291503) (lf 139653412798566)) (node (lf 10537361557) (lf 131955422773448) (lf 141304157634800) (lf 10537361557)) (node (lf 8560118005452542083208) (lf 68725718605909) (lf 3391829) (lf 8560118005452542083208)) (node (lf 1548443) (lf 132506789404841) (lf 3383707) (lf 1548443))) (node (node (lf 13825851550) (lf 1486237360290627659) (lf 1153054011328954544) (lf 13825851550)) (node (lf 10805829787) (lf 119311307415701) (lf 3178765) (lf 10805829787)) (node (lf 15906218155) (lf 1135028616763703452) (lf 3342687) (lf 15906218155)) (node (lf 1564735) (lf 13355938164705535475786) (lf 119858042454056) (lf 1564735))) (node (node (lf 2080579607) (lf 6241755205) (lf 136904768684216) (lf 2080579607)) (node (lf 1351717) (lf 122060220711062) (lf 3457321) (lf 1351717)) (node (lf 12819243183) (lf 140202699579599) (lf 3178861) (lf 12819243183)) (node (lf 1630405) (lf 7315742765) (lf 139651399532616) (lf 1630405))) (node (node (lf 7969714099905612644488) (lf 7449731143) (lf 210015244632158) (lf 7969714099905612644488)) (node (lf 10847144907794660253730) (lf 52232909905995) (lf 3522871) (lf 10847144907794660253730)) (node (lf 131953275027624) (lf 195720318304292) (lf 3252619) (lf 131953275027624)) (node (lf 56630151028807) (lf 1080994218401956012) (lf 138552827412566) (lf 56630151028807)))) (node (node (node (lf 13423018121) (lf 1477224663142154248) (lf 62129856946257) (lf 139653681234026)) (node (lf 14832378013) (lf 5704933395) (lf 3219847) (lf 14832378013)) (node (lf 11745468587) (lf 68725718556701) (lf 3539285) (lf 11745468587)) (node (lf 1400987) (lf 136905372803273) (lf 3539327) (lf 1400987))) (node (node (lf 1812127763) (lf 129207314784459) (lf 3080313) (lf 1812127763)) (node (lf 12819095707) (lf 118761551593620) (lf 3293453) (lf 12819095707)) (node (lf 15906349229) (lf 69825364451415) (lf 3424613) (lf 15906349229)) (node (lf 8523341871) (lf 13355938164155175485482) (lf 131952670539816) (lf 8523341871))) (node (node (lf 118208171548823) (lf 14832738507) (lf 208915598770236) (lf 118208171548823)) (node (lf 335909) (lf 136903762043081) (lf 3326251) (lf 335909)) (node (lf 855780697969082534) (lf 1144036915530088606) (lf 3309935) (lf 855780697969082534)) (node (lf 1613893) (lf 8389501005) (lf 126458065109076) (lf 1613893))) (node (node (lf 7969822190145161560200) (lf 13893198023) (lf 141304358756543) (lf 7969822190145161560200)) (node (lf 1384489) (lf 12765570287405265141786) (lf 3547567) (lf 1384489)) (node (lf 169328817504276) (lf 61029808365639) (lf 3449251) (lf 169328817504276)) (node (lf 13893181639) (lf 62129856929871) (lf 131956025983066) (lf 13893181639)))) (node (node (node (lf 1417373) (lf 119310502125705) (lf 132507057856721) (lf 138555109113976)) (node (lf 8117414157133615939732) (lf 12470404365078758055954) (lf 3416479) (lf 8117414157133615939732)) (node (lf 1417261) (lf 139103053766869) (lf 3473751) (lf 1417261)) (node (lf 499741) (lf 1117024664621465800) (lf 126454038577176) (lf 499741))) (node (node (lf 5704458261) (lf 15772377291) (lf 3080313) (lf 5704458261)) (node (lf 14966841503) (lf 1540282755446358086) (lf 3244303) (lf 14966841503)) (node (lf 4228259887) (lf 69825364418591) (lf 3359079) (lf 4228259887)) (node (lf 17114325167) (lf 129758144315562) (lf 116561655005256) (lf 17114325167))) (node (node (lf 1253401) (lf 15906513101) (lf 141304224653533) (lf 1253401)) (node (lf 1368103) (lf 119311307448473) (lf 3424565) (lf 1368103)) (node (lf 7583703081) (lf 876643) (lf 3457393) (lf 7583703081)) (node (lf 1459212463857270853) (lf 132507057873101) (lf 138552693194836) (lf 1459212463857270853))) (node (node (lf 14698143899) (lf 62127843434569) (lf 17114579134) (lf 14698143899)) (node (lf 128104447402149) (lf 122610245001371) (lf 3162443) (lf 128104447402149)) (node (lf 136901614182553) (lf 128108608413863) (lf 3219847) (lf 136901614182553)) (node (lf 127007486189767) (lf 62129856897071) (lf 1966192) (lf 127007486189767)))) (node (node (node (lf 148439304618014) (lf 8560262142083443769540) (lf 1153054011597586640) (lf 148439304618014)) (node (lf 6375596059) (lf 1531274456545771588) (lf 3547567) (lf 6375596059)) (node (lf 4094009381) (lf 139103053717709) (lf 3277149) (lf 4094009381)) (node (lf 8389107741) (lf 1117024664621220008) (lf 139648178307096) (lf 8389107741))) (node (node (lf 14228324501) (lf 5167996997) (lf 136904835801273) (lf 14228324501)) (node (lf 10805821592) (lf 12617996332616565440534) (lf 3244315) (lf 10805821592)) (node (lf 7449468967) (lf 140202699612375) (lf 3359083) (lf 7449468967)) (node (lf 175926021685296) (lf 7584194667) (lf 128656283091016) (lf 175926021685296))) (node (node (lf 119309428007063) (lf 8707854109071898132676) (lf 140754468700348) (lf 119309428007063)) (node (lf 6912548903) (lf 1117012018962432152) (lf 3359031) (lf 6912548903)) (node (lf 132503030849705) (lf 7181459491) (lf 3424627) (lf 132503030849705)) (node (lf 117111747322053) (lf 139104396091597) (lf 126458199326806) (lf 117111747322053))) (node (node (lf 6241394717) (lf 132505178595533) (lf 141304224751857) (lf 6241394717)) (node (lf 128104984289417) (lf 120960977551514) (lf 3293521) (lf 128104984289417)) (node (lf 1564861) (lf 127558852591782) (lf 3441021) (lf 1564861)) (node (lf 15503909063) (lf 61030076833871) (lf 128658296356966) (lf 15503909063))))) (node (node (node (node (lf 145140367032329) (lf 40136939708425) (lf 110620845065368920025317422) (lf 131957099724906)) (node (lf 12684861595) (lf 131955422757064) (lf 3162371) (lf 12684861595)) (node (lf 8560118009301034107016) (lf 68725718605901) (lf 3424597) (lf 8560118009301034107016)) (node (lf 1564843) (lf 136904835915977) (lf 3408255) (lf 1564843))) (node (node (lf 1543675923) (lf 1486246156383649867) (lf 811091) (lf 1543675923)) (node (lf 12819112095) (lf 121510330671253) (lf 3195149) (lf 12819112095)) (node (lf 12685025453) (lf 1135028616763637916) (lf 3514795) (lf 12685025453)) (node (lf 516143) (lf 13355938164705535475754) (lf 1376296) (lf 516143))) (node (node (lf 5838675991) (lf 7315497029) (lf 1153058409375531192) (lf 5838675991)) (node (lf 303139) (lf 119311441764553) (lf 3522857) (lf 303139)) (node (lf 11745452199) (lf 140202699579551) (lf 3309933) (lf 11745452199)) (node (lf 1663173) (lf 8389533805) (lf 117661971955796) (lf 1663173))) (node (node (lf 7969822190145161576596) (lf 7449862223) (lf 210015244632126) (lf 7969822190145161576596)) (node (lf 127005338443943) (lf 12765570287955625001034) (lf 3350935) (lf 127005338443943)) (node (lf 20670021668) (lf 195719646969892) (lf 3375481) (lf 20670021668)) (node (lf 56630687899719) (lf 1135039063399170220) (lf 139652339056726) (lf 56630687899719)))) (node (node (node (lf 13423149193) (lf 128106595147973) (lf 1657386792662171728) (lf 136355548954736)) (node (lf 12684861589) (lf 6107619411) (lf 3227907) (lf 12684861589)) (node (lf 15772000427) (lf 12839352759550854397980) (lf 3359063) (lf 15772000427)) (node (lf 104466222497946) (lf 136905372803241) (lf 92369177608216) (lf 104466222497946))) (node (node (lf 1220629) (lf 14698537163) (lf 3080313) (lf 1220629)) (node (lf 14966579355) (lf 120960574849172) (lf 3326221) (lf 14966579355)) (node (lf 8707709976289488486564) (lf 69825364451407) (lf 3457381) (lf 8707709976289488486564)) (node (lf 8523341855) (lf 130307900137643) (lf 136350717116456) (lf 8523341855))) (node (node (lf 10604445847) (lf 15906480331) (lf 208915598639164) (lf 10604445847)) (node (lf 368677) (lf 119311441666201) (lf 3309873) (lf 368677)) (node (lf 1450033) (lf 1144036915530023070) (lf 3375473) (lf 1450033)) (node (lf 5167980613) (lf 8389500973) (lf 128657088397396) (lf 5167980613))) (node (node (lf 1269787) (lf 14966972619) (lf 17181958366) (lf 1269787)) (node (lf 26940786663461) (lf 122610379350219) (lf 3227973) (lf 26940786663461)) (node (lf 20804255782) (lf 1612349146651181126) (lf 3473785) (lf 20804255782)) (node (lf 14430052551) (lf 62129856929839) (lf 138553095848026) (lf 14430052551)))) (node (node (node (lf 1679517) (lf 128107132035269) (lf 141303419347153) (lf 139654620758136)) (node (lf 4228128799) (lf 1744981) (lf 3449251) (lf 4228128799)) (node (lf 3020251173) (lf 121510733455517) (lf 3359067) (lf 3020251173)) (node (lf 1024061) (lf 1117024664621465768) (lf 128653061865496) (lf 1024061))) (node (node (lf 5704491029) (lf 1053962173398221003) (lf 141303956185305) (lf 5704491029)) (node (lf 8191210140627843104918) (lf 1540282755446358038) (lf 3293455) (lf 8191210140627843104918)) (node (lf 7449485359) (lf 12913148743045081579550) (lf 3408231) (lf 7449485359)) (node (lf 17114325151) (lf 129758144315562) (lf 117661166649416) (lf 17114325151))) (node (node (lf 13745439023113) (lf 14832738501) (lf 141304224522429) (lf 13745439023113)) (node (lf 2751782947) (lf 136903762026649) (lf 3473717) (lf 2751782947)) (node (lf 11216124826914795126824) (lf 811043) (lf 3482023) (lf 11216124826914795126824)) (node (lf 13758963909) (lf 132507057873069) (lf 139652204838996) (lf 13758963909))) (node (node (lf 119857371906203) (lf 62127843418185) (lf 141304359002361) (lf 119857371906203)) (node (lf 128104447402121) (lf 122060556427466) (lf 3195211) (lf 128104447402121)) (node (lf 12416516248) (lf 15571148998) (lf 3375485) (lf 12416516248)) (node (lf 127008023060679) (lf 69826572574799) (lf 2031736) (lf 127008023060679)))) (node (node (node (lf 1433759) (lf 8560226109437932765320) (lf 1153054011597586608) (lf 1433759)) (node (lf 4228112407) (lf 1531274456545771540) (lf 3383707) (lf 4228112407)) (node (lf 7315365933) (lf 139103053717661) (lf 3342685) (lf 7315365933)) (node (lf 16980091053) (lf 1925227) (lf 109962437656616) (lf 16980091053))) (node (node (lf 14228357269) (lf 7315497035) (lf 140754200363224) (lf 14228357269)) (node (lf 10805805208) (lf 122060287959238) (lf 3211559) (lf 10805805208)) (node (lf 7449600047) (lf 122610245099679) (lf 3391851) (lf 7449600047)) (node (lf 175926021685280) (lf 68727060930667) (lf 131954818023496) (lf 175926021685280))) (node (node (lf 119307280490633) (lf 1695823) (lf 139104060407996) (lf 119307280490633)) (node (lf 56628003266595) (lf 1117012018828214424) (lf 3408183) (lf 56628003266595)) (node (lf 132503030833321) (lf 7315677221) (lf 3473779) (lf 132503030833321)) (node (lf 116561924391109) (lf 139104396091565) (lf 128657222615126) (lf 116561924391109))) (node (node (lf 4093878293) (lf 132505178595529) (lf 141304291885304) (lf 4093878293)) (node (lf 6789194545579406164104) (lf 122060489179290) (lf 3342673) (lf 6789194545579406164104)) (node (lf 12819341483) (lf 15503769766) (lf 3473789) (lf 12819341483)) (node (lf 127008023109831) (lf 69826438324303) (lf 131956831289446) (lf 127008023109831))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a30dc1c70761 0x10a421685590b0a 0x187e24b857c8c3b 0x12cc00e46218896) (w 0x122c2ba84b28c47 0x38c312c001003a 0x8bc0e5462781c2 0x18ae0e885b88c53)) (q (w 0x1132316c1f7057d 0x18c61e3862f832e 0x8cc319c34105ed 0xf6c1ec801a8c6b) (w 0x18e62b3842a8c6f 0x18f6287863b893e 0x159c31fc58509b9 0x1292320c43102de))) (q (q (w 0x190e00984870ae6 0x191e01b86458002 0x2324c235076d 0x12240188487890e) (w 0x19361f483708c97 0x129e009848d094d 0x11dc23944b38966 0x19460d086368c9f)) (q (w 0x190a329c3190035 0x140a321c001019e 0xd040124655893e 0x172a32cc3430caf) (w 0x1954287462b8c56 0x196e06e816e8cab 0x14ba32ec04702e1 0x19861b1865f8932)))) (q (q (q (w 0x198e0db834708e9 0x138c332c5570a75 0x19a601a85928ccf 0x19ae02580490c4d) (w 0x14ac336c57b0ad1 0x19c623c846e8cdf 0x6dc339c1b50049 0x19de086818e8ceb)) (q (w 0x116233cc18505f1 0xfa42f8424f849e 0x19f623d846e8cf7 0x19fe1aa83c30749) (w 0x1a061aa83bd074d 0x2341c2c90581 0x93a245c48d0916 0xa2c214424f849a))) (q (q (w 0x1a161a98364891b 0x14d2343c1d106cd 0xdcc26886898b0a 0xb0a345c0dd02d6) (w 0x134a346c1f7059a 0x13c2336c4310cda 0x15b42c444f18aca 0xd9a348c5130d1f)) (q (w 0x7941b7469386a6 0x1a5e19e82c48d2b 0x1a662b5856d0aa5 0x160a34dc6890acd) (w 0x1a7e2b3869d8b0a 0xfc4350c43508ce 0x135e32f84d68d47 0x1362352c57b0a09))))) (q (q (q (q (w 0x142226cc50b0a4e 0x1a9e150852f0aae 0x10ba24dc49b0a15 0x15a4217450b8d3e) (w 0x136e24e84da8d3f 0xb02354c66d02cd 0x125429b46ab8656 0x1abe166843e8d5b)) (q (w 0x15a4358c57b0af1 0x10d435ac44f0d67 0x1ae611982fe8d6f 0x10a426885850ab1) (w 0x131624c84c48d77 0x160c24f854f0821 0x1afe11a82fc8d7b 0x119a360c3c70d09))) (q (q (w 0x15aa133c46904ce 0x7741544497892e 0x1b1634784668d87 0x14aa363c3df0035) (w 0x142c23246c98af6 0x134e2bd84d28d97 0x92366c381087d 0x7dc1bb46cf8296)) (q (w 0x1b4e1a2846e8da3 0x1b561a983f106e1 0xdba36bc35306e5 0x187c28346d986a6) (w 0x1b7630f84d48db7 0x14a21eec3dd0d8d 0x100c23246c78d3a 0x131e24e84c68dbf)))) (q (q (q (w 0x18e424f85350dad 0x7424984b88c73 0x148225cc5250927 0x79c1b745218ae6) (w 0x14a2370c3590a4b 0x161428746e38d12 0x144e2b685128dcb 0x11a2348c6910569)) (q (w 0x161429446e78356 0x1bae2be86308dd3 0x112c376c69d0aed 0x126429783668ddf) (w 0x6ac23344998a12 0x1bc635285688a5f 0x13ca379c0d502dd 0x142c23444f38aae))) (q (q (w 0x1bde24a869e8deb 0x10aa282c2a10a0a 0x7d41bb46f98cde 0xe9417284288df7) (w 0x15dc24f853d0ab2 0xc6c32942e588a2 0x179c16485d688a3 0x194e0fe83768a7b)) (q (w 0x117422d831f07b9 0x13d62b984f48dfb 0x101c25b85230a99 0x1bdc2bc4407803a) (w 0x14b237fc44b0def 0x1c0e1b187018c42 0x113a382c03502d1 0xf0c2254707832e)))))) (q (q (q (q (q (w 0x1c2e0f382b48e13 0x18ba243c489090d 0x15a4244c4950af2 0x7441b1470d8862) (w 0x1c4601a829e8e1f 0x18842b547138512 0x129625280128ad7 0x14ba1c5c38b06ed)) (q (w 0xf0c317471587f6 0xe9c11f82248e2f 0x12cc00e43ad875a 0x1c661de83628967) (w 0x1b14270471b86aa 0x116238ec1ab02de 0xf0c226471f88fa 0x1c8e06e83728e43))) (q (q (w 0xdc2392c1cf06c5 0x187c296472787f6 0xdba394c7210c3f 0x1274275472b87f6) (w 0x13ae1aa8364893b 0x15a424a852b06c9 0xa2414f4495885e 0x1cb6195846e8a57)) (q (w 0x1192397c31505ed 0x1b94268473187d6 0x1cd6144829c8e67 0x104239bc19102cd) (w 0x1ccc0b4473982aa 0x127c28782b68e67 0xada287c503008e 0x1b942b3473b808e)))) (q (q (q (w 0x1cfe066816a8e7b 0x74415a86550539 0x10a23a0c28903ce 0xdc22acc49f0ab2) (w 0x1b9a3a1c35301c2 0x1a1a24fc49f0b06 0x1d16066816709ae 0x16243a3c56d0a71)) (q (w 0x13862b684e08e93 0x6ac373816f0b12 0x1ab6356855a8e97 0x1d36215849f0acd) (w 0x13723a7c3bb06c5 0x33434244dd8dd2 0xfa41ac836e8dd3 0x1d4e37684648ea3))) (q (q (w 0x160c3aac5850a9d 0x10b41e3856a8b07 0x1d5e0c183b68ad7 0x8d4324818d05fd) (w 0x1d6e1df844a8eb3 0x14ee2ab853b06dd 0x1d760f382b50a2a 0x116a25ac4b50039)) (q (w 0xef4275475f8322 0x1d8e0f386d88ec3 0x1bc621586f10539 0x15722aac5570aa9) (w 0x1a3e21484650d1e 0x145231dc63b0a69 0x74410447658cca 0xd4c1e3870e8413))))) (q (q (q (q (w 0x7f402782c48ecf 0x1a860d586a08ed3 0x5c2272c4ed09c9 0x18b2276c57d09c2) (w 0x13b4383462d858e 0x1dae0bb844489db 0x162a3b6c0cd0d15 0x15b4296453b8a76)) (q (w 0xa7431085068a5b 0x15b4283462183a2 0x18861e386208a0f 0xa723b7c47708dd) (w 0x69423a44998932 0x1dce242846e8ee3 0xd8a3bac08f07b9 0x59a371c36f0dc6))) (q (q (w 0x19842af44d789ae 0x12c23bbc4290cc3 0x1ab41b744b18ae6 0x17f22b9c1e70852) (w 0xb12356c35306aa 0x135c37447798162 0xd1c23944d7819a 0x12323bdc0250cea)) (q (w 0xaaa246c1d10cc2 0x74424c46618592 0xd14012477d819a 0xd143384347868e) (w 0x1e060da84708eff 0x1dfe3bf847b0ef6 0x10a23c1c33d08dd 0x954141455b8ab6)))) (q (q (q (w 0x1e1623d843e84ab 0x1e1e18f831d0035 0x11a229cc6c50a71 0xaea0d9c1b3066a) (w 0x1b160f3842b0e7a 0x1a0e05880b50d05 0x4b4043824f0035 0xf923c4c2f905ee)) (q (w 0xf8a3c5c017002a 0x15421f0c3e10032 0xf8e208844d0d62 0x17223c6c35306e1) (w 0x8c40e545c9851e 0x14d63aa85348f1f 0x11d21f1c3c707c5 0xfec2324755867a))) (q (q (w 0x15ec2bc844c8f23 0x1e4e042803e8af3 0x111e1c982d9088d 0x1442277c56509dd) (w 0xefc22647958d62 0x1e6614782b48f2f 0x148c256479b865a 0x4f40b744ad8026)) (q (w 0x12c400e479d827e 0xf541eb801a8963 0x15e62bc85688f3f 0x135229fc57b0a7d) (w 0x1e860b384d58ada 0x150a2bcc579085d 0x8cc1d845438aae 0x1e8e102840e8aaf))))))) (q (q (q (q (q (q (w 0x68a2c1c58308cd 0x1e9604983290032 0x34a3d3c12102c5 0x5d422341238246) (w 0x1ea61f486e0888f 0x1232371c3530dc5 0x123c000448d86aa 0x62488000891f)) (q (w 0x4a248c4ab0025 0x12bc00944a98952 0x7625b801c8027 0x10a214ac5010529) (w 0x157421444ab8abe 0x12de2b08428895f 0x146a214c5630851 0x161428b45018a4e))) (q (q (w 0x14662bd85188a2f 0x12ba28dc57b0ab5 0x15d426444af8ada 0x13de2ba84f68993) (w 0x123a251c5650945 0x159414a448f8aca 0x12462a58490852b 0x227ec52309f9)) (q (w 0x148c00e40018a46 0x133627384cc803b 0x1e9a009c4e70025 0x32c34244e78282) (w 0xec409283b88197 0x149e1d883e70a47 0x149a2a5c6dd0899 0xeca293c1c703b6)))) (q (q (q (w 0x244154455b8242 0xc9c1544091855a 0x19ec2f9455d8122 0x158605980528abf) (w 0xd222b1c4130761 0xd421a4c34d0042 0xf0c303434d803e 0xd541b14565878e)) (q (w 0x1ab41e183628adb 0x15ee2b6860c8aeb 0x15ec2c2c3c30c19 0x19ee1ac87268af7) (w 0x72a142c26b0509 0xec2393c27104de 0x11c15d47a78f3e 0x1eb60e282c28f57))) (q (q (w 0x17ec2f4832d0bb5 0x1ec614782b68f5f 0x146a3d9c3530bb9 0x74c14e47b586a6) (w 0x1ee628d85868f6f 0x17c23ddc48f0979 0xe1c21f47bd8702 0x1f061c084408f7f)) (q (w 0x1a3e1ac83fb0d1d 0x12923e1c0930645 0x37433d44f589ea 0x32606481668f8b) (w 0x10fa3e3c3e90e71 0x4c2a447c98592 0xa4c247454987a2 0x1f3614684868f97))))) (q (q (q (q (w 0x5ac213829b06cd 0x17c41f885f48f9f 0xc0e18187b68fa3 0x116a3e9c35b0c49) (w 0x1e2422c47d58c6e 0x3341b4478988ba 0x1f6601b81688faf 0xada3edc289095d)) (q (w 0xb643df47dd8512 0xda60e883688f7f 0x4f609b813d01e1 0x3ca3efc2890bcd) (w 0x1625180d9000a 0x5c423480410d55 0x122a355c4df0b0e 0xfac2f947e1851a))) (q (q (w 0xfec2f947e38bea 0x1f9e2af85f48fcb 0x1b423f4c3570915 0x1a4436f47eb8706) (w 0xd4c3a247ed8666 0x1fc633284aa8fdf 0xa361468031053d 0xc3e18784910a39)) (q (w 0xa0a248c6ed08d1 0x374320424b8496 0x19061e7844c8a3b 0x1cfa065c3cf0195) (w 0x129a376c56909a6 0x1bb4216473f8492 0x1fce042803a8ddb 0xbf23fac0af05f9)))) (q (q (q (w 0xfac2fa47f78fe6 0x1fd63fa82f68ff3 0x1fee1d8845505ed 0xad2368c3870da1) (w 0xa3c28d47fd8512 0x200635886aa8fff 0x100c0f2853b0dbd 0x14ee36e816883cb)) (q (w 0xaaa36ec4d502d1 0xb1c15448038596 0x201e3f982ae900b 0x71c154480985f2) (w 0xd6c06c83709017 0xd6e1c0844481b3 0x20361b784270569 0x203e0e983c90fad))) (q (q (w 0x146a325c64b0949 0x74438d481186b2 0x205632f84aa9027 0x1c6c40bc6c70e61) (w 0x136626c82a09033 0xcda3b0c0cd0ec1 0x126c25b43378972 0x15dc28b82e6896f)) (q (w 0x145e14582e88973 0x201240dc32f08c9 0xd64326481d83ba 0x98c05186228c9b) (w 0x2086055804e903f 0x5bc02180450c4d 0x1042411c63f02e2 0x4ec09a86d50a6a)))))) (q (q (q (q (q (w 0x129a29ac3f1078e 0x14d440f80830232 0x15fc233844b089a 0xd8c294865f0d3a) (w 0x103c2088277040a 0x9de1f88353078e 0x14d436ac4a7103d 0x119c08e81cf0106)) (q (w 0x1a141b1844b089a 0x153c29686b10d3a 0xd4c1e385530aa2 0xd8a0e7c27707e2) (w 0x162c29685550f46 0xf1c0e784650b12 0x161a0e7c3f106a6 0x9e213bc3c70912))) (q (q (w 0x9e2244c2630482 0x197c2bf844b0486 0x12c427d848906c6 0x28c1a983c7081e) (w 0x98c0e784670a6a 0x73e1f8827708ca 0x914041811d0da9 0xd8c225844d0487)) (q (w 0x154429686b10d0a 0xd4c1e381cf0aa6 0x9dc233853508ca 0x6ec20841cf87e2) (w 0x1d1c3588553089a 0x119c0e7836f0a6e 0xf1c1a983f104ee 0x9de1ab851a839f)))) (q (q (q (w 0x190a0cdc19b0c81 0x20543b04489818e 0x1b242a844fb86aa 0x3343d045358e72) (w 0x304085454f832e 0x1a6421640c18272 0x65c26b4139881e 0x1676023859c89af)) (q (w 0x19062be852d06c5 0x6a321c07305f9 0x11640cf81a104b2 0x116234cc31508ba) (w 0x6843c3801b04b2 0x7a431246d5833e 0x13ae06784ea8f47 0xbf2412c0a90175))) (q (q (w 0x209417c482784de 0x1c42052c0bb014a 0x15da32ac73b0caa 0x74c32247118ab2) (w 0x1e8427481bc9053 0xd4399873a9057 0x152c0b447338512 0x20b60cb81688a97)) (q (w 0xa82322c3570c89 0x5d4221482f884e 0x1362419c2d11063 0x744343816b084e) (w 0x2bc0c744d9819a 0x33424a40af816a 0x20d60d5816e8d0f 0x119a41bc1110765))))) (q (q (q (q (w 0x59a3cec1b10f3a 0x14aa41cc0cf0326 0x14aa41dc08300fe 0x20ec0df807d00f6) (w 0x20f618a82ae80f7 0x112a41fc02900e1 0xffc2584841848a 0x2116074837e9087)) (q (w 0x143a423c3eb0d01 0x143e1458713065a 0x1c1a389c38f02ed 0x21260b484d50afa) (w 0x1c2a425c3890889 0x6543ec473d8e7a 0x6a402581708fb3 0x213e0cb81bc909b))) (q (q (w 0x1c1a428c32d0e95 0x214e182832d0922 0x59c0b780ef109d 0x163426a84e1093a) (w 0x3be0cb81ab0b12 0xdba42ac1110771 0x39c1be485784c6 0x3260c980c886fb)) (q (w 0x21661458305053d 0x20be0e8882f0e1d 0x11a242dc3010895 0x11d204bc0970132) (w 0xcb4234485d8682 0x21860d784b290bf 0x5b2431c3fb08cd 0x1362432c193019e)))) (q (q (q (w 0x18ba26cc1d10d4e 0xd426c46a78afa 0x31c0b548678512 0x36c09e837090d3) (w 0x12260e98488827b 0x1262435c19708a5 0xb54032486d86aa 0x21c616a803a90df)) (q (w 0x1192439c3550c39 0x2240c74875865a 0x10f407f48778126 0x23c01d48798206) (w 0x209e41382f890f7 0x21f6216866f0e35 0x188a43fc35f02cd 0x119c1338097026e))) (q (q (w 0x2206059804e826f 0x220e1c280e706f1 0x117422c81a107b9 0x96c049801a910b) (w 0x222616482a8910f 0x203634486e51019 0x1aa445c3bd0749 0x1ee442f488d80a6)) (q (w 0x137c32e488f851e 0x15fc31848918a36 0xa243ae48938cbe 0x22561e387028ebb) (w 0xd9239ec73d0855 0x19bc1b348978786 0x46c0de48998856 0x227611a82f69137)))))))) (q (q (q (q (q (q (q (w 0x15f244fc1ab0cb9 0x228e31788a18a9e 0x1b9a378c2890de1 0xc3422748a581de) (w 0x27c15b48a78332 0x1f40df409f88d2 0x22ae16582c09153 0x160e1f585830e71)) (q (w 0xd4c06e853906e1 0xf2c25245398356 0x22b60d784688e73 0x1e3208cc11902ad) (w 0x22be20284670276 0x55a458c51b0a21 0x4d60df81c3026a 0x920abc43d00c9))) (q (q (w 0xd6439541c38df6 0x1bee1aa888a887b 0xc8619080170649 0x13aa192c0850035) (w 0xe7c2ba44eb878a 0x68e04781a28aeb 0xca2395c7f10ea1 0xbfc17b808904ae)) (q (w 0x53c080488b838e 0x172c18285e89167 0x1b6636c85f0916b 0xca245bc35306c5) (w 0x1c4422548b9802a 0x22ee0f386e28e23 0x22f62be85130569 0x1b8a45fc3fb0a71)))) (q (q (q (w 0x230e0f388c187f6 0x1c22462c2230cfd 0x74437147538ea6 0x231e0f0843c8dc7) (w 0x58224fc49f0aed 0x127c22548c98242 0x225421386209197 0x9a4125462183a2)) (q (w 0x9a60ad84228497 0xbac173809d107d 0x20fe0f982be813b 0xde2466c3530e1d) (w 0x1d9415d48cf8712 0x1e323b2c1e70f52 0x59a235c46b0e92 0x136c0b780f10376))) (q (q (w 0x14a4299863f098e 0x3741a980cd06ce 0xb14167804e81e3 0x18dc1d941bb857e) (w 0x1d443338170898f 0x199e06e85f08a67 0x923d4c1ab0c25 0xd5444b48d18686)) (q (w 0x234e04682aa912f 0x6a46ac2cb0559 0x59a46bc3170626 0x23660678685023e) (w 0xd9c03f82470951 0x226a03fc16702d6 0x99c203411f823e 0x11e4442440788ce))))) (q (q (q (q (w 0x1bf40cf87869137 0x6a46dc4791136 0x237e0d088dd833e 0x2386169838d0f09) (w 0x1cfa471c2c9057d 0x1c1c08d813700fa 0x162442781bf0c5e 0x46e0cb84e90afa)) (q (w 0xbdc039822d0035 0x104c097413785f2 0x100442144e98836 0x210e11a83b08e7f) (w 0x109420e812902c1 0x23960fe837e909f 0x239e15680910075 0x14d241fc2c7107d))) (q (q (w 0x3a229ac761077a 0x1bdc31848e98296 0xa7414585d88def 0x19b40b448eb8e6a) (w 0xabc476c02f0cdb 0x23c60e382fc91df 0x1e32395c3590e55 0x334079463b8c76)) (q (w 0x23ce055805281e7 0x23d600d822d0f4d 0x208c2ac81b10fa5 0x178438d85de8363) (w 0x186440c860a8fa7 0xd5444c48238c22 0x23e621585f691ef 0x23ee1b1865f0ade)))) (q (q (q (w 0xd8a47ec1cf0be1 0x240623488ff8d8e 0x240e2ff81e70b7d 0x241630180f10b61) (w 0x181c2f089031181 0x23062b286130bfe 0x185c2d980cd1131 0x241e21586009207)) (q (w 0x11a42c4849711f1 0x10ac337857a91f3 0x17c2484c6170c32 0x242e34e85f310c6) (w 0x185443186c70ae9 0x16aa363c6090c02 0xd9c2ba890d819a 0x14b4488c6ad121f))) (q (q (w 0x244c2c484689227 0x86410782be922b 0x199e33385a6841f 0x245e2e882890bc1) (w 0x1a4035808b007d 0x246e38d860a9233 0xd8a48ec6c91221 0x246c308491f8aca)) (q (w 0x247e364891b923e 0x2262490c7d108cd 0xfac29c49238d5a 0x173c2e885cd0b42) (w 0x14a4344864c924b 0x1834309857b01ba 0x1a262d986190c0a 0x185c306887d0c25)))))) (q (q (q (q (q (w 0x182c1de8610924f 0x14b448d49298aca 0x1ab434484690b12 0x6dc012491b8656) (w 0x166c02387649257 0x182c30185e50c22 0x161426b47658b86 0x241448a85b30c0a)) (q (w 0x184c449857a89af 0x23fa302c5651202 0x182c3088469077a 0x135c1c786050c32) (w 0x94421144d78d5a 0x85c12881de8c0b 0x15ee2bd86189127 0x18422b2c5650899))) (q (q (w 0x15a238cc60b0e32 0x23fe2fb842b123e 0x2422480c28909f5 0x245619588f991f2) (w 0x247e0e3818905f9 0x2112337c66f0ae9 0xd54481492d8712 0x944141492f8c1a)) (q (w 0xfec3014217842e 0xf0c46149318c16 0x230e2e085e30c02 0x23e2499c6090c2a) (w 0x108c1ca4935839a 0xcac49a493788fe 0x24e61438272926b 0xb1415f82d11041)))) (q (q (q (w 0x180c3e285b09277 0x71c17b493d8c16 0x25063a48862927f 0x250e1da818b05f9) (w 0x1b24358844b0e31 0x179437886148e33 0x1ab438149458baa 0x174c39a85e28e07)) (q (w 0x197c24d856f0856 0x2254307449b8a62 0x71c17f45318c2a 0x1c624a3c0ad112b) (w 0xdfc35647199252 0x252e38185f89293 0xdfa4a6c2ef0761 0x253e05a833b0d9e))) (q (q (w 0x25460c3817d025d 0x15a24a9c33d057d 0x11c276491d923a 0x255e08783b292ab) (w 0x5960da816512a1 0x19762f2865d0b35 0x251a48ec91d0859 0xd041394947816a)) (q (w 0x25660da81b7004a 0x186c48ac1a51229 0x7144498959039a 0x9cc012495b838e) (w 0x256e4ad888a92bb 0x18242d788bf0c01 0x4bc06289230c2e 0x25640dc8149028a))))) (q (q (q (q (w 0x71c0e68947033e 0xe441c18893038a 0x247c228825703be 0x43c1db492392b6) (w 0x256c228892312bf 0x11ba491c1c7123e 0x2564012841904d6 0x62417f4959836a)) (q (w 0x251c4ac893512b7 0xc540e281c7034a 0x235c4af8923123e 0x248e0e3891f1246) (w 0x245432bc1b50cad 0x18241aa8530922b 0x73448a895a8a63 0x183a48ac947038e))) (q (q (w 0x1f4c37886090e36 0x1c6c2e747d38936 0x1c6e24d87d30ba2 0x120c22d47d392a6) (w 0x24543e98451033e 0x248c0e28301039a 0x247c12b81df0432 0x1ac422585f88fa7)) (q (w 0x14c448ac42b0ad2 0x1f4c18a85319252 0x247c18081cd1246 0x51409747d38c36) (w 0x195c13941498292 0x24d632b895a9247 0x6c039891b05fd 0x52248dc1a508a2)))) (q (q (q (w 0x25660cf81b901a2 0x1c0c38c85371279 0x256434489290d5a 0xe1c49a891b0602) (w 0x7340ef838d0726 0x71c3e9891f04ae 0x19f2344c61b128e 0x3444a847038cae)) (q (w 0x1c0c0dc838f028a 0x247c34488d7128e 0xcac17f47038fa6 0x6940a484d70302) (w 0x52407c84428293 0x52c1bf84810732 0x3e4496894a81f3 0x7643818929126a))) (q (q (w 0x1a24151831511ae 0x1f4c48f8301039a 0x186c4a381c5038e 0x17fc1fd860681f3) (w 0xfc41f585fc8293 0x79c31c41498292 0x170c30186150bca 0x15ec30f87088303)) (q (w 0x17ca2bdc60d0c32 0x1c2c2e145ff8aea 0x11d2303c5e50c06 0x1214238468981f2) (w 0x1f4e35688fa8e07 0x15a4364856d0be5 0x24a40e685f70856 0x246e073837e91f7))))))) (q (q (q (q (q (q (w 0xdfc1d981470049 0x247e23a85570686 0x16d2437c0bb10dd 0x24d62e685c70e16) (w 0x1c8a49ec0470b25 0x1cec2ca494783ce 0x5ec07f45958bba 0xe4155473b801a)) (q (w 0x1f7e3ef85d69297 0x17cc4acc3fb0be1 0x25862b3869d08ca 0x178c1fd83590eb9) (w 0x10ac30485c10ba6 0x14923aec961120e 0x179234dc3fb0d36 0xafa378c5d50de2))) (q (q (w 0x11ec23848c7918e 0x14e61f88538920f 0x17ec2fc88fd1181 0xd36011834c9183) (w 0x173a363c1ab0d8d 0x23f62e685a1117e 0x17742d188bf0bbd 0x12ce45784b292c3)) (q (w 0x15d244cc8990bed 0x1f1c30547298e52 0x15942d886030c22 0x197c364857f0aa2) (w 0x1546356892906c6 0x170c21583590d35 0x186430185e50c16 0x65c3cb45658c2a)))) (q (q (q (w 0x1e5e06685b08d37 0x16ca07ac0f50299 0x9c41bf47c781e2 0x1cc41f586bc92c7) (w 0x16ac06686a88d7b 0xf0c3cb49658c12 0x1b2447bc8f70ada 0x117a4b3c42b0ad2)) (q (w 0x1d742fd4969833e 0x18523aec32b0676 0x11924b5c6090e52 0x1e5c1b3496d8292) (w 0x15a436486ad121e 0x1ca430c490f885a 0xf0c2f947298c1a 0x15a436485fe92df))) (q (q (w 0x230c30449718856 0x230e484856512e2 0x3342d483fb0b55 0x1b2435686cb06ce) (w 0x1e024b8c42d0ad2 0x61417e497388f6 0x434302801a92eb 0x1ca40d588f88c0b)) (q (w 0x23e613584228e53 0x3d608680f5025d 0x6a0aec15d0845 0x1d7447c81db02be) (w 0x9410b815c8ebb 0xec4039839b0eba 0x5760e382fd0fea 0xe44497890f0d8d))))) (q (q (q (q (w 0x71c1d881cd02ba 0x94074896282bb 0x56c302812e8d8f 0x50c1bf46058d8e) (w 0x1b1c487c4230ebb 0x714302801b04a2 0x1cc1c2818501a2 0x5740e387f505fa)) (q (w 0x946144870a82bb 0x18f42e785fd0bbe 0x23dc2f946058b7a 0x18f621585690d92) (w 0x572497c1cd0bee 0x205c2b6415d88fe 0x23ea40bc6090c1e 0x5760e383b102ba))) (q (q (w 0x6c0ac818501e9 0x25de0ec81db0736 0x4340ad8185025d 0x19bc30249798036) (w 0x181a302c5f70856 0x10ac14485670dca 0x181430a85e50baa 0x2264062897903ae)) (q (w 0xcac0e686ad12ee 0x13a606884e883af 0x1cc0ed801b030a 0xe1423881c705fa) (w 0xd540cb87448c0b 0x18242e085d30b5e 0x51c302863d0c2a 0x75c1c1838506fe)))) (q (q (q (w 0x940e280f9039a 0x57419e87f50682 0x71c17e80730762 0x5760e383b111f6) (w 0x75e22f81db11b9 0x182430783bd102d 0x5740c2845e8c0b 0xdfa0aec1c705fa)) (q (w 0x18f60898607828e 0xcfc10b890f0049 0xbda337c1c50676 0x1b9a0aec1c702ba) (w 0x1d1648289130b12 0xd0440bc9730049 0x17ec0d584d69133 0xec41c0832b039a))) (q (q (w 0x5740e387f51132 0x165a26bc15d0e3e 0x16ac2ef85cf10ce 0x1f5c2d545978b7a) (w 0x1d74097471f8ada 0x4341cc818501a2 0x2266296871e8ebb 0x15f247dc9290b12)) (q (w 0x23ec37348999132 0x17e444c862e91f7 0x18ba44cc1cd1252 0x17e435689290c82) (w 0x5740e688990712 0x5760e384d70762 0x135e19d833f0049 0xbda44cc97508bd)))))) (q (q (q (q (q (w 0x5760e3889902ba 0x48449b8385125d 0x235c0ec861b031e 0x57418a80f905e2) (w 0x11fc47c412184d6 0x235c1a88121024e 0xe6a090c15d062a 0x7c4618385108a)) (q (w 0x186c0e281cd0242 0x4860ae831503b2 0x18542d788a10e41 0x602450c96512ce) (w 0xe144b5842b0d6a 0x63c06a81911142 0x19640ad810d029a 0x186c18081cd0242))) (q (q (w 0xbc446b831503b2 0x19ba090c0f902ba 0x63c0c8872908fe 0x4844a984d7021a) (w 0x186c0e2832b039a 0xbc446b83150546 0x1812090c0f902ba 0x24a448488230dfe)) (q (w 0x181648d86588303 0xe541ce832b0302 0x71418081cd0242 0x57418a81d90c36) (w 0x251424d89108243 0x7340ef83830722 0x95c090861b0602 0xfec3a9449b82ba)))) (q (q (q (w 0x241448e86090c02 0x15ec1c183910602 0x73424d833d03be 0x48430d832b0602) (w 0x17ca24dc15d04ae 0x10ac2b486b10eb6 0x19be2fb86f10bea 0x126c337833d0301)) (q (w 0x5741958301039a 0x16ba0c0c1210c36 0x240c4b8860101e2 0x77c1c183910d5a) (w 0x9224dc32b039a 0xd0c23c821704d2 0x5740c084510682 0x186c12b849a842f))) (q (q (w 0x85e10b815d0242 0x135c134c19f0ced 0xc040e6871a8937 0x57409082170c36) (w 0x60424d84508243 0x48407c815d05e2 0xc043a2857a8243 0xe040e6861b0656)) (q (w 0xe340ef8315071e 0x241c0ae812104ae 0x161a0c0c12101f2 0x1d4a10bc96d0e32) (w 0x17e42fd85f30292 0x60419583010c36 0x43c324449b82ba 0x24b424d45af91ae))))) (q (q (q (q (w 0x126e1a681c50242 0xa24347890d0931 0x17c43e3892512c2 0xe1c4a686ad0656) (w 0x126c18a81df0726 0x57412b8301039a 0x114a24dc1810242 0x24a435687650c82)) (q (w 0x19040ba80668c83 0x4340c78191104a 0xcac0e68399004a 0xc044af81d90ac2) (w 0xd0407c82f105de 0xc5c15181210686 0x126c0ae88d7054e 0x114c2fc43998302))) (q (q (w 0x64438f865f0afe 0xdfc0a38929031e 0xe641c4891f004a 0x5741788301039a) (w 0xd0c07c81210302 0xe6624d8341038a 0x15462a881971209 0x77c1c983870762)) (q (w 0xbbc12b81cd0732 0xe66090818102ba 0x15862d085350b9d 0x190639a8289096d) (w 0xe64337c47708e1 0xe6609080f90936 0x17ec356832b042d 0xe2447d857a842f)))) (q (q (q (w 0xc040e683b1042e 0xcf40c082ef0656 0x57418a81210732 0x57412b81de842f) (w 0x9a42284217842e 0xe1c01283b10aa2 0xcec19f82170726 0x3e40e681810732)) (q (w 0x4840ae82f105de 0x6061c681de8243 0x112a10bc38703bd 0x15a4358833b92de) (w 0x159449983998856 0x7340ec861b0af6 0x126e0ae83150602 0xafa2a8c10d12b9))) (q (q (w 0xa8c090849b038a 0x484344449b82ba 0x15f419d449b8936 0x73430d89051226) (w 0x5741c783150602 0x76446045658936 0x159418a81cd0b5e 0x4840ae81c511c6)) (q (w 0x48407c84750936 0x159606e85a08937 0x126c2bdc1211115 0x116c2a884e88cef) (w 0x77c44981c50722 0xbfc03a8451033e 0x57412b81210cee 0x3d2274c49b038e))))))))) (q (q (q (q (q (q (q (q (w 0xe5c139802502b2 0x3e40cf807509d2 0xbfc2288893038a 0x71c0ae81210cee) (w 0x19044b043978936 0x1ab42f887c7124a 0x114418081cd12be 0x60433b8393038e)) (q (w 0x95c0ef8397041e 0x193c090849b02ba 0x48407c8677072e 0x23dc383860a81f3) (w 0x10ac2b486c90d62 0x73430d83850bee 0x60607c815d0602 0x7340c0895f0a61))) (q (q (w 0x15ec0ae88d70602 0x60417988948303 0x1c6a0c0c15d0242 0x257c10c8383057e) (w 0x7340e281c703be 0x3e409082570602 0x5740c0831508a2 0x9403a82fe8303)) (q (w 0xe043ae892c841f 0xbfc46b81c50712 0x85c1c381c70242 0x3e40c0815d04ae) (w 0x180421e86088243 0x16c428e861482bb 0x46c30541818c06 0xe5e00c88b88433)))) (q (q (q (w 0xaa224dc22f0049 0x235c274c2af10e2 0x1cc114801a8a3b 0x72a298c2f905ee) (w 0x1bbc233455183de 0x19061a0846e8af7 0xbe2327c22f0c65 0x6ac30b467791ae)) (q (w 0x834120827a8d13 0x26402c420b8416 0x13fc10540598142 0x235c403420b8926) (w 0x22417f42418cee 0x13fe2a1858a84f7 0x1c2418088c505ed 0xc3a347c53f0d62))) (q (q (w 0x1f8428d46b58106 0xabc16a87f28ddf 0x1bbc40f46f18552 0x1a742b486cb08ce) (w 0x199406c836f0ace 0x131409e842d0ade 0x334216856f0cca 0x25c0ca81be81b3)) (q (w 0x15142a384b1095a 0xf422a3c11f07a2 0xf46258854511b2 0x100c1e881af0a8d) (w 0x159c34e84d301b2 0x131409e8571093a 0x1a1c123856f0cca 0x10b42b486c906ce))))) (q (q (q (q (w 0xacc0f540d9819a 0x12d4278851b04c6 0x28c13180db027b 0x199434e843d10c6) (w 0x1b2c2b4856f0ace 0x80c1fd842d0c76 0x90c43141eb8d5a 0x1c24390843d115e)) (q (w 0x199434e88970aea 0x15bc2b386c90d62 0x28c09e42438ad2 0x10f44318263035a) (w 0x15bc2b386650d3a 0x89209ec42d0ad2 0x474041826109ea 0x15d4390867f048a))) (q (q (w 0x16242968753112e 0x11942c3853f0d62 0xe6c0f585a68567 0xf341b141eb8be2) (w 0x20ec22743d183a6 0xcd431184a7061a 0x7ae0f585f2861b 0x3e2278c8a710c1)) (q (w 0x97207cc1cd0e9e 0x114409b44f5845a 0x98c18683368a8b 0x1a9423180a306de) (w 0x15bc33288af0d62 0x1b241e885670d3a 0x22da051c3530ad2 0x1ac436483cd1082)))) (q (q (q (w 0x664454844e8a8f 0x15c424e85690d62 0x18ee12483628aeb 0x36e06d84050f19) (w 0x19fe2258301026d 0x53c21183bb07ae 0x99c31180990382 0xb8445384a70146)) (q (w 0x159c34e86b10656 0x199406d8571093a 0x1b2406585470ade 0xafc2ed40998ad2) (w 0x99c109821b061a 0xb842e580a30132 0x1a7435886a50656 0x15bc33280db0ace))) (q (q (w 0x15a436480cb0a8e 0x7ac1cd847f0bf2 0x2662f885a70856 0xd4c224839f01b1) (w 0x17c42d385cb0816 0x13c204cc1eb0132 0x364051c6b10a8e 0x1a741cf86df08d2)) (q (w 0x36c1a985690ace 0x36206dc56f0cca 0x1b241cf80db0196 0x10b420583530ad2) (w 0x169c04c81eb0b96 0x16bc44e40998be2 0x3660f580990656 0x1be41a980f9055d)))))) (q (q (q (q (q (w 0xf5c46b8677064a 0x7ac04c832b01b2 0x774189825c81b3 0x36e1ea822d0502) (w 0x26406d80d90be1 0x5b206cc39b03d6 0x66422780cd0102 0x1b242a380cb094e)) (q (w 0x188c2fc84d30d62 0x101434e8469035e 0x1b2c2b485670806 0x364065c5a7085a) (w 0x5b401782ae81f3 0x15a426985af032e 0x16a430180cd085a 0x7ac04c812101f2))) (q (q (w 0x16a4451860281f3 0x36407c83bb0196 0xabc04788dc8197 0xc541e9812108be) (w 0x7ac04c80db0196 0x8d42a840998736 0x36646b81368197 0x13c204cc0990bed)) (q (w 0x44401240db835a 0x11943a4815c81f3 0x180430483fb0566 0x53e1958758826f) (w 0x180c2e188cd0ba9 0x5741dd867e82bb 0x10ac2b486c90d62 0x53c1dd83d701b2)))) (q (q (q (w 0x53e19580990722 0x1e9a0aec2350a45 0x71c15741eb846a 0x17c412185f28427) (w 0xd9210dc14f0856 0xeb406083c5022e 0x98c40f84c909ee 0x19ec21e88630276)) (q (w 0x1b2429f86650d3a 0x45e2b4856f0ace 0x180c30589310856 0x53c35682e10436) (w 0x22ac39d413b8bee 0x2641c885b8829f 0x11a41e780a28133 0x199434e870f115e))) (q (q (w 0x15a42b785670d92 0x172c1a981e50856 0x17e42f8813b0132 0x79c3d540998bee) (w 0x1cc18b82fc8147 0x26604c823503d6 0x79628587e508c9 0x7ae04c813b0be2)) (q (w 0x185203ec07d0269 0x4ec04c81eb026e 0xf4c3ac409985c2 0xbbc4af41358132) (w 0x117a09bc3d308a2 0xf4c09dc3b30306 0x26604c8135026e 0x10ac2f983fb022d))))) (q (q (q (q (w 0x79404c86ad05c2 0x2662fb85f10132 0x1b2426987cf0a35 0x21c47882ae822f) (w 0x1bf422c83dd0eea 0x45c29b4087862a 0x4d61a980cd0f8a 0x17ea09bc1410845)) (q (w 0xff433540998132 0x17840e785e483cb 0x17e40e785f483d7 0xc4210dc0990be2) (w 0x162121c0130a3e 0x14842508339000e 0x17ea003c4a5094e 0x148c06c40598436))) (q (q (w 0x4f609e87908437 0x164241831b0fa9 0x164228819f0132 0x99e31b845e84c7) (w 0x16404c848308b9 0x194422c428184c6 0x98c02c80990906 0xef42f940598502)) (q (w 0x1a7409e85f284c7 0xaa209ec42f0ace 0x80c09e428185aa 0x2641ca80590d5a) (w 0x3aa02cc5f70be2 0x237c22d4099828e 0x12241b1413d8632 0x194422e42b38d0a)))) (q (q (q (w 0xc4631b831b061b 0x1222159c3530565 0x1642fd43258062 0x1e34099841080b3) (w 0x4ce332855507ea 0x24aa19cc6410049 0x1e041c8c4710c82 0x250c20c8470872b)) (q (w 0x48400d822d09ea 0x11d435c8674845b 0xbbc2b1439b80b2 0xeb600d80730736) (w 0xe541d6801711e9 0x3e41d943ad80b2 0xe6c1a1834101f3 0xeb4116807300b2))) (q (q (w 0x11c2116c95700b2 0x104c1ca439b8ce6 0x17e2116c059045a 0xa4431343ad8e12) (w 0xeb42f943c58a36 0xf560cb8964875b 0x10ac2b486b10e2d 0x10662f985f9080b)) (q (w 0x8b602c8479045a 0xe6a244c05908de 0x1224250c3430682 0x1662fb8059045a) (w 0x86a116c79f0aad 0x9ec31a421b8466 0x22da116c233045a 0x1aa13dc57d0a5a))))))) (q (q (q (q (q (q (w 0x254a035c0a70162 0x91431d448983e6 0x13d61b785f089e3 0xf8a27bc78b08bd) (w 0xc920a8c15107ea 0x1fc43914325806e 0xa84040824287c7 0x1f6a121c6a50e6a)) (q (w 0xf24121451f86a6 0x1d8c45d85370796 0x1712121c28903a2 0x17ea290c5d703a2) (w 0x1a2a291c5f5039e 0xf9a2b1c0cd006a 0x72449d45af84b6 0x1baa313c2f905ee))) (q (q (w 0x14e42d3454f8a9e 0xef42c146358bf6 0x18ee40985b88b07 0x17142d987df0ef9) (w 0x12de25b829c8b67 0x19ce2dc82430bb5 0x19de221806305b5 0x17ca25bc1d1096d)) (q (w 0x172c2fd85a7026a 0x169c45f85f2826b 0xd4c25b467b8bf6 0x164c1a98562896f) (w 0x11122b1c5cb0b4e 0x1ae6168867f82ea 0xd436ec6dd0235 0x1bbe257811a8dd7)))) (q (q (q (w 0x148e2fc85230be1 0x1a2e2d887970d15 0x121a37cc1750881 0x4d42f846ff8522) (w 0x49e093841e826b 0xc6c22883dd08b6 0x172c14485da8e33 0x1c7e16884448e37)) (q (w 0xb12390c7db0bb5 0x1ab428d47298392 0xfd406f83708e6b 0x129c2528623090e) (w 0xdc6096888681bf 0xaa211ec23d0449 0x2d432b4487862a 0x8b61a0822c894f))) (q (q (w 0x1fb232bc3150de1 0x6dc49146f183d2 0x1d160fe894e8e77 0x21ba3a4c3db12bd) (w 0x8bc39d474f8012 0x1bae0cb86ea8e77 0x33e1e580cf0d09 0x1e12146c28d0565)) (q (w 0x1be2159c38d05b2 0x5a21e5c47d071e 0x95420f42998532 0x50c0754255884a) (w 0x11ca082c107020a 0x234423d89731256 0x10964b9847b0c82 0x18ba342c68f0b0d))))) (q (q (q (q (w 0xc940b344918922 0xd4c0d586ee8d1f 0x10942fd85f10512 0x1bbe2fc85db0b96) (w 0xc6c46f83dd08b5 0x1be623e88850632 0xfcc25a46ef8dde 0xa443d1848f06de)) (q (w 0x1d1c270884d095e 0xdbe1cb85ae8523 0x14b436080c70521 0x18c40a8c1510afa) (w 0xa460cb83530b8e 0xe5c2d7818b0769 0x2174119863305fe 0x8d41dc418b8682))) (q (q (w 0x17423adc1110ea7 0x83a148c5cd0522 0xe4c33f475d846a 0xd4c390467f85b2) (w 0x7c1a1875c8e43 0xf1c39086a68ecb 0x1bbc14885f10bea 0x4f422c42918bf2)) (q (w 0x1f6400387dc827b 0x14440e981e9019e 0x1cac29484d10976 0x11c2ac851b0eee) (w 0xa2407684470b26 0x13ec2d340078bb6 0xa241218673000e 0x176c2fa855f0be6)))) (q (q (q (w 0x11dc23084490be2 0x1bbc17085cb0d5a 0x11dc09e83110776 0x6ac49040078522) (w 0x1c2fd851f0b12 0x176c2f885cb0dde 0xd0c0db8472800f 0x90e370860a819f)) (q (w 0xae2148c7191109 0xbcc0c742b98092 0x17c431a85f48977 0x14a60a486d88a3f) (w 0xca22afc67b0be1 0x12ec4af463580e6 0x18dc22a86428977 0x4f2321c2351086))) (q (q (w 0x148c32183118622 0x19ce0e482f68c87 0x208417f46a7857e 0x1b6615f82c10392) (w 0x226422f822911bd 0x5640c480f48dc3 0x114446f845505fe 0x7e402680250632)) (q (w 0xafc16086a70392 0x14fc1d285f281eb 0x1bbe0a4896d0b0e 0x5644a880fb00d9) (w 0xbc401f80bb04d2 0x5d4370831b08a2 0x3dc0c4814c81f7 0x1b417e810901fa)))))) (q (q (q (q (q (w 0xfc0528223074e 0x1e2c22a86ef0be6 0x161c29f80fb0776 0xcac19f84d712da) (w 0x1c7c41886ad01ea 0x3d60a4800702ea 0x3ee22f825d11bd 0x138412ec1ab02e1)) (q (w 0x1c664b686ef8b12 0x147c32180f50bf5 0x10f64a0843c81eb 0x14a22b0c5610ba1) (w 0x17ec4b685890e8e 0xcfc02782c303c2 0x1c07a86d90656 0xc6414340f58c86))) (q (q (w 0x21e2294c2f704e6 0x63c09184e701d6 0xb14027801f0162 0xb44166800d1276) (w 0x17cc0d5843c81d7 0x78407544e78be2 0x189c18c84e711be 0x18ec2fa40eb800e)) (q (w 0x14b4273c5f30b96 0x3ac195896d0b12 0x17ec28f8007059a 0x3ae291864301ea) (w 0x17e407ac69b0be5 0x22fc2d8451f8bea 0x1baa2e8c60b0c06 0x172c2fc85930356)))) (q (q (q (w 0x40e06281028c77 0x412148c47d0521 0x1ae431d410581a6 0xa461c78291000e) (w 0x134c28d8299089d 0x65c0d586ab0d62 0x17ec14880ea8533 0xc4623e83108523)) (q (w 0x17542e181d11209 0xbfc03988f48c87 0x189c15f83970392 0x169a34dc00705a2) (w 0x190c34d832b114a 0x190e07583110522 0x3ac32183110c75 0x17cc1ac82988623))) (q (q (w 0x1c2e882d10be2 0xa4407586f90622 0x18ec188829111fa 0xc462fd80eb0df2) (w 0x135a065c88b0195 0x1be4065823510aa 0x4d4003831101d6 0xe3c35c40cb8522)) (q (w 0x4d60fc895281d7 0x1d52148c33d0edd 0x32c3318025036a 0x6243aa4311800e) (w 0x13c39485d185fe 0x16f231dc33d0d72 0x1b8a299c5bf0a66 0x1752299c5330fce))))) (q (q (q (q (w 0x13b430145bf89da 0x1d540d285bf0a66 0x254c16081e10082 0x10dc3c142c1867a) (w 0x1c0658311026a 0x7842b185f0826b 0xb04168804f0d2e 0x4d431d89290602)) (q (w 0x198c18886270316 0x1c065833d0522 0x1c065833d0cfa 0xb340f78952826b) (w 0x1e00380cb026a 0x32e00f80210eb9 0x34a09ac1eb0bb9 0x219c2cd40d38256))) (q (q (w 0x17942ea85c30b62 0x7ae084814c8317 0x18442d885830c15 0xd641d341ef8c32) (w 0xb06136821c8523 0xbdc188c1c906ed 0x1d62299c38909db 0x98c2fa45638c6e)) (q (w 0xa240e8886c84c7 0x172c2ed85b90be6 0x56408080c50b07 0x1c1c4820f01ce) (w 0x3408185828203 0x404073815902ea 0x11442b18311041e 0xe2429983010636)))) (q (q (q (w 0xf6c22f4101800e 0x12ea081c5450cf2 0x114418d8637021e 0x83a25dc31911be) (w 0x7c4188837b01ce 0x40608080070712 0x17d42ed89010b4d 0x17ea299c5610b2e)) (q (w 0x14ce29985970ff2 0x23cc21c803f00d2 0xbe4276843700e6 0x40400780070f12) (w 0xe1c27640698206 0x17ea034c00700d2 0xd542d941038e3a 0x158e3f185fa8ac3))) (q (q (w 0x1c1bc80d50206 0x160e03484bb0207 0x72c17982691259 0x19429942f388a2) (w 0x534094845b086e 0x7c08688f30176 0xdd40e4820f05fe 0x3c0ef858305e6)) (q (w 0xc6408088df007e 0x12ec00384510636 0x7c41bb403f80d2 0xfc080c38700d3) (w 0xe241be403f800e 0x14cc0ab86768253 0x94094800f06ee 0x29403a88f30f26)))))))) (q (q (q (q (q (q (q (w 0x1c29882f9002a 0x19cc01f889d0902 0x172a052c0070202 0x17e42fa85b90c42) (w 0xfe01f80a50602 0xfa052c0cb01f1 0x16f201fc0070202 0x126c29440f986d2)) (q (w 0x1c011802103f6 0x126c44581ca8253 0x7ec09480230042 0x70a094c03f000e) (w 0x840038129070e 0x24ea01fc03f0046 0x55e17c812983fa 0x7f444a82f306ed))) (q (q (w 0x1c01f81570252 0xca431e88768253 0xe5c0fe81cb049a 0x55c1b780a503bf) (w 0x1c01f81291116 0x2942ab81de814b 0x55c094836f1116 0x18a201fc007007e)) (q (w 0x1e940c740a583f6 0x55e1c083768253 0x94c21041df800e 0xde4194814304b6) (w 0x72410782ff00e6 0x1c1c084ed03be 0x2fc05b41df8df2 0x7ec1bb420f80a2)))) (q (q (q (w 0x1c1c081df05e7 0xc4417f403f807e 0x52c1bf41df8312 0x62417f81c9125a) (w 0x13fc233414b83be 0x52c00341df874a 0x1b3c1bc403f807e 0xd541f581de8297)) (q (w 0x18640d581ee83bf 0x3e644b80f883df 0xc6e08783d70765 0xca62eb85610c19) (w 0x9c41bb838901d1 0xfc003802312c6 0xdf60a3837886d3 0x184c30688130b89))) (q (q (w 0x14b434e86e70bae 0xde21d2c57d0aee 0x216c3fa41438286 0x1ac449481c90bf2) (w 0x942fd86e70b0e 0x13fe1b4803f0656 0xddc27f81fd0699 0xec227fc03f000e)) (q (w 0xdbe11a87f506de 0x194c1a844ff89fe 0xfc00384ff0a53 0x24a431744ff86d2) (w 0xe2419581ef074a 0xfc00384ff070e 0x1d6c1b7802483df 0xbf20f7c36903de))))) (q (q (q (q (w 0x96410b436f8452 0xbc417a86e10396 0xdbc46f4217800e 0x85c134818f08a2) (w 0xd440fe87450c0e 0x1c01f8529004a 0x178448b82b4842f 0xdbc42385f286df)) (q (w 0x16242c385130a7e 0x12ec35f436f8dce 0x4241b78328874b 0xc0418c88df015e) (w 0xe1c0f081c90fea 0xe94081892d0712 0x7c19f8075016a 0xda401f832b042e))) (q (q (w 0xdda081c00703de 0xe0429481ef84e2 0x1c0ab8102842f 0x1e9408980ae8633) (w 0xc640e487f5072e 0x1be401f8217003e 0x9210bc0070206 0x1e5443543198eb6)) (q (w 0x179c3ef8619056a 0xec418083bb0e96 0xc6419f82350fea 0xddc1bc81e101aa) (w 0x7bc37c832b042e 0x1c01f81030702 0x40e3998592807f 0x11d210bc3710841)))) (q (q (q (w 0x1daa194c2f30296 0x2ec032433f85b6 0x18a1b4c0730f26 0x6d423a40638876) (w 0x2943b7888a86df 0xdbc012803f000e 0x187c28f4397807e 0x12ee0348006874b)) (q (w 0x1e4c1b4882500c5 0x4a417e406380e6 0x4a4031833e8253 0xde41be80e7001e) (w 0x6d41bb84710392 0x14c1a08007004a 0xfc1cb833d0976 0x18c23b839a80c7))) (q (q (w 0x18e01f83970682 0x204c07c80cd0b3d 0x165c2e58929074a 0x10e448c85f50316) (w 0x1d6c2388477086e 0x3c1a08025036a 0x1c03183870712 0xfc1cb833d00a6)) (q (w 0x11ec4b9833880c7 0x11d2031c03f00c6 0x18c1a180f9836e 0xf84090403f807e) (w 0xb4c1c9843e80c7 0x62e43d818e8253 0xee219cc2d71061 0x199436b433f838e)))))) (q (q (q (q (q (w 0xe5e42e802486d3 0x5421d2c3c70be9 0x176c3188353032e 0xe5423d85f50be2) (w 0x12ee29d886a82a3 0x234a27fc0210ec9 0x86a294c0bb0116 0x1d6c012821b8682)) (q (w 0x12ea27fc4ff0a63 0x65c42444bb832e 0xbc49484ba8a67 0xc0447181c511aa) (w 0x14c416486d90d4e 0xe5423b847b0cc6 0x11dc2fc8151067a 0x1d842d34151872a))) (q (q (w 0x14c60e28376872b 0x11d22abc5291119 0x212c007855700d6 0x83a035c15105ae) (w 0x83e19481b700ea 0xe24107831709d9 0xdbc1c8420f82a2 0x3440b284748653)) (q (w 0x22320b2c47707c2 0x2441a1800f104a 0x54416b806b1096 0x9040b2832880d7) (w 0x59633e806b041e 0x94107c0e7119d 0x17cc1ca85f48483 0x17e4229857d0a5a)))) (q (q (q (w 0xc0446b812f0322 0xaba097c3e11252 0xdf40a1812f0fee 0x11c423b84370622) (w 0x5440688659036a 0x5441a083430482 0x205c035816511ce 0x1ae0b283410686)) (q (w 0xdda068c47b0f81 0x19640da8471086e 0x11dc031412f82a2 0x4ba031c443088a) (w 0x18c151893f038a 0x18e035815101a2 0xd0c1a0843b0735 0x64429d851e80d7))) (q (q (w 0x11b4012837d031e 0xd0403181510872 0xbc25082f10686 0x1ac24382a9055a) (w 0x10ec1c8406b80c6 0x17e2068c36f00c6 0xc0424389290976 0x34415482ad005e)) (q (w 0x52a035c42500d6 0x190423784710686 0xf82068c47b0702 0x4be21c81210d32) (w 0x1ac097853102a1 0x13fc0a880d100c6 0xcf40fe88e280c7 0x544080815100c6))))) (q (q (q (q (w 0xd0c242839a80c7 0x1a1c2d3406b8682 0xeec2f983550bee 0xc441bc80fb01ce) (w 0xd0c0318285004a 0x18c03583150682 0xa0c10b818e80d7 0xc4c178810d02b6)) (q (w 0x65c2a540d191ae 0x65c33641018c2a 0x4bc3cb816a825f 0x4be216856909a6) (w 0xf0c30a41438202 0x50c09781518c12 0x344157802f1106 0xe6c012847908da))) (q (q (w 0x18c1a0834300d6 0x4be031877280d7 0x920b2c70907a9 0xdbc23a81b705e6) (w 0x1212035c53100d6 0x8f41d54217862a 0x1bfc15a423d84ea 0x42c106823d0bc2)) (q (w 0x132c27c800303aa 0x4c25284a309de 0x15b427584a9095a 0x21a40ca85f306aa) (w 0x14fc364829711de 0x159c372856f09e6 0x17dc215856909a6 0x5340ac83e50472)))) (q (q (q (w 0xbc0c683bb00aa 0x121c41e80fb05ba 0x7840e482fd090a 0xa1419582e11236) (w 0xe74073813101da 0x6d4238821700d6 0xd0c1a0802500c6 0xc0e286048007)) (q (w 0xe0358063073a 0x33c03a821705f1 0xdbc03180a5004a 0x1cbc1f040138006) (w 0x1ac0098121038e 0x6340a640038006 0x4e0e582fd06ea 0x544052c19111dd))) (q (q (w 0xdfc0a38143031e 0xbc00982f50392 0x106c2098121055e 0x18c253865908e2) (w 0xc44d806b070a 0x4841ba81ca8027 0x4340ad8413029a 0xbbc253865908e2)) (q (w 0x1ac001801311ae 0x4c4ad84748027 0x33c1368844819f 0x6dc1b78385004a) (w 0xc009806b08ea 0x24542fb400389fe 0x4e18083151252 0x2112035c479010d))))))) (q (q (q (q (q (q (w 0x18c10b40878392 0x1d424d40cf88de 0x4c634385b081f7 0xafc0acc2cb0ed1) (w 0xdbc331802503fe 0x6a001c003067a 0x72c17a822904d2 0x121c16e80390cb2)) (q (w 0xd041008063107a 0x18c2428003067a 0x75c1dd87d283ab 0x1cc0e680630006) (w 0x23fc23881d511e2 0x1ab423881d5039a 0x11720eac0630006 0x129c0ea41ff8daa))) (q (q (w 0x18e2009c0630026 0x1b142b3880d03ca 0x170c305842b03ce 0x16aa0eac6030bca) (w 0x17f42ef85bd128e 0x8041e181428403 0x1ab400c81050287 0x416217856f0cca)) (q (w 0x57c083812b0841 0x199435681430257 0x414141842f0ade 0x17c0ea81050036) (w 0xbc16e803900c2 0xd0419582af0552 0x4c001805900d6 0x1b5a02fc33d00c6)))) (q (q (q (w 0x79c362852503ca 0x180c2f285c30c16 0x1c5c2fe40618d5a 0x10841dd88b7020b) (w 0xa0c00d865902b6 0x1ac4332806103b6 0x10bc2b4856f0d92 0x1ac19e83410656)) (q (w 0x4c001806300b2 0x17c4788073039a 0xaec0f2837280bf 0x15dc2898747101a) (w 0xd6430a862f0afa 0x18040a881e70c12 0x18c02f85e30b82 0x1ac19e832b0006))) (q (q (w 0x6d4068405f8026 0x16402f86590682 0x4e009800300c6 0x3ec17b405f86de) (w 0x17e009805f05f2 0x180c2f282430b85 0x177c3b185bc80c3 0x1ac403081050e12)) (q (w 0x1862b786650ad2 0x21340f383c50c71 0x17942e1860b07fa 0x159c31f85690c06) (w 0x1ac438340d18d5a 0x34407dc42f0ad2 0xc04001842f00c2 0x53a030c05f062a))))) (q (q (q (q (w 0x5c40af80d50082 0x1d540d2818102de 0xa52068c00300c6 0x125403f851b0056) (w 0xb8406880c502d6 0xd641588115052e 0x18fc2b484d30d92 0xc30184310ace)) (q (w 0xc54030812f0c16 0x3ec009805f11ae 0x17da001c05f0602 0x1962001c00300c6) (w 0x25a2009c0030eb6 0x11d2015c31507b6 0xc009821b0cea 0x147432b82688007))) (q (q (w 0x1e2c0da800303b2 0x77428e401387c2 0x117c46f819f0342 0x1c0a009c0130006) (w 0x940318013036a 0x72a009c3430682 0x24a448a405f83e2 0x4c030c3150602)) (q (w 0x1fe3f9818a8027 0x34615482af05aa 0x4e03180130bed 0xbe4039893f09d1) (w 0x18400980fb8006 0x2022009c0630bee 0xc6400940618502 0xa082c3430682)))) (q (q (q (w 0x2274009411580c2 0x4e08280cf020a 0x17e42f983c30755 0x33e21685690a7e) (w 0x252406781510201 0x6d40688109028e 0xc009806300d6 0xbf411182af005e)) (q (w 0xabc04282fd0392 0x180a042c00309d2 0x17f430183c30af2 0x5442a540cf8c72) (w 0xab401780cf0c2a 0x1640f084210422 0x72c0c8837101aa 0x4340c7814d00be))) (q (q (w 0x1ac0018063036a 0x235c0ad82ef05e2 0x19a02fc013010a 0x1962042c74f02f2) (w 0x17e00181d900be 0x45202cc38300b1 0x54425d40cf80be 0x17c1b740d18c2a)) (q (w 0x2ec16a80848203 0xc16386d8810b 0x9413f82c0820b 0x42617b82f900ea) (w 0x1ac40b2868b0c05 0x1ab4068842f0ad2 0xbc029806681a3 0x7d4068883f02f2)))))) (q (q (q (q (q (w 0x88410e800903c2 0xb5405d802504fe 0x42418b830100d6 0x18c02c810105aa) (w 0x3e402f80130006 0x25542cc406780be 0x9ca05dc6150bc6 0x9fc09582150936)) (q (w 0x2c0f6821e81a3 0x2c06888e68017 0x235c02c802504fe 0x19c08080f902f6) (w 0xc009805f019e 0x72417f400b80c6 0x18fc2ff865c80cf 0x10b42b485670d92))) (q (q (w 0x17c49f800a819f 0x4063aa805281a3 0x6d4012883f00a5 0xa029c0030202) (w 0x33c05d41018386 0x11d40d281b50202 0x3e40298085020a 0x3441808317054e)) (q (w 0x4c035805f00b2 0xc00581cd00c6 0xd0c1a083190007 0x574001400b81f6) (w 0x176a001c00b11ae 0x17c42e585b904a2 0x4e1ca85f28017 0x172a029c3550ab1)))) (q (q (q (w 0xd5428d40598006 0x16421582890ad2 0x17dc2f9833d0bb6 0x164001803e80b3) (w 0xd041a180250eb6 0x14a02fc36f00b3 0x10bc2b385db0512 0x17dc00185cb0be6)) (q (w 0x18e071878c80a7 0x1ae0a983c10821 0x18cc2a2845512bd 0x2ee02f8024810b) (w 0x11bc05d82330109 0x21602c80f900a6 0x14c065805f072d 0x6dc05d40cf80b2))) (q (q (w 0x8b43b940bb819e 0x21402980590176 0x216379837880a7 0x2ee11987fb08dd) (w 0xa72031c3f500c5 0x33e35284d30d1e 0x2c405680670d2d 0x14c02f80250eaa)) (q (w 0x19c4273405f80b2 0x15a4364800300b2 0xb3c24440ad8856 0x2b602f8053015a) (w 0x2c600182df0db1 0x2b405881f30375 0x17c010805300b2 0x8602f80590176))))) (q (q (q (q (w 0x14c02c826d0ba1 0x9f431a40ad80be 0x193c117873b05fe 0x843aa87730006) (w 0x14c02c80ad00be 0xe001803f0bee 0x107a010c3250cd9 0x25d2029c3d70ab6)) (q (w 0xc5422e88df049e 0x1cc202cc0030906 0x186430a860b0a16 0xcac001805900bf) (w 0x7fc052845c80b3 0x1643078611062a 0x182202cc0030906 0x29649383eb0e9a))) (q (q (w 0x29440c86cb0c11 0x1d3430740a5924e 0x1d141a640ad8c26 0x494057818f0372) (w 0xc178845106e2 0x175c19281688163 0x159c269869d0e62 0xd5421684950ad2)) (q (w 0x135414d81688177 0x1cc42c485870a36 0xd5405d85d30c2e 0x182401086a88177) (w 0x64405280bb0b9e 0xeec058848308ba 0xc241832b027a 0x29600185fa8043)))) (q (q (w 0xc02f80590041 0xcac00180ad0656 0x294285896c8043 0x30202cc0210656) (w 0x8ec11284f9099a 0x14fc2aa8681081e 0x161c2c5815304c2 0x10f423586bd03be)) (q (w 0x18041f483bd12da 0x182430b860f0d12 0xcac00182e100b2 0x138408d40218042) (w 0x17e0d5889f00b3 0x136401880370c89 0x1bc0cd0932 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27179368466),(1,2089179),(2,983013855503596981728575774744),(3,136904634491092),(5,12618608891993601409118),(9,195728774594673),(14,222656339492894),(16,9150666053128334041212),(21,1139539913039585453),(27,227806659927785123248186163241),(31,16711901396),(41,1153054011530477741),(44,170982581968958),(47,69827377684505),(48,8191345281055881502916),(49,196820165517359),(51,122060489154714),(52,15571149001),(53,1657386792662163501),(61,12545227169837714227229),(62,792373507637423628017304141853),(63,104465014390933),(66,170439873454142),(67,127007217533096),(72,118761551593629),(75,210015244001311),(76,15436439719),(78,856739739850376763800601985045),(79,115465033918152339079446559),(81,12618036868861838041113),(82,1794174),(87,122608164356255),(96,163830185680935),(100,20669898793),(101,129207516225695),(103,15384998935374231732245),(105,1941669),(108,1058467972921335980),(109,940872817863730640681400000556),(111,59485244978705467604606540292580147218),(117,1121528812796190873),(119,210565000568873),(120,6912770089),(121,162730472685576),(122,208922913775729),(129,684598826245988412),(139,229254751756324),(140,11216124833512066236456),(141,230905965682750),(143,175929175818285),(144,129758010237125),(145,1400997),(147,9445818463007429599405),(148,1153058408100339881),(152,9297915686064854237282),(153,1914091971288031279),(154,9298240003518382465110),(155,9445818463005818871979),(156,544997684701659216),(157,139104060530908),(164,1080992568865448047),(165,1044962120968954014),(171,136905372786886),(172,8523395680482530861214),(174,15772377261),(205,25502392365),(209,138551150084245),(216,1022576859644895488779552497682),(217,210015244443679),(225,1044962120633270430),(231,69827377897575),(235,9335115471769667412124),(245,855780697969049643),(247,127558852796623),(260,1477227412391010374),(261,812122518572179546708199587848),(263,136904701239465),(265,120960574906516),(268,15496400057673504866366),(293,14027415752),(295,140754468577483),(298,9445818460806661603504),(302,20804788246),(305,16108044397),(307,1139539913106489500),(315,27985068067),(317,209464213692484),(326,107606942218117509823504412),(328,13355938164705535516714),(332,7969961783589788729429),(345,1148554810352017561),(348,1540278906820018195),(370,2535573579910046760885642238582844),(377,15571149007),(385,1531273906789957709),(390,1153060608734486748),(391,3431499767861028945948),(392,15571149003),(397,16175161517),(400,138553297944788),(411,3505286745255513014302),(412,1153058408100077721),(413,208922913775708),(415,15772197034),(419,140202699579566),(420,139652943790294),(429,1121528813870317752),(436,233653133688870),(439,17114579119),(453,127007083511977),(460,128651250049116),(466,16107151469),(470,208924122628188),(485,1139547611097014425),(488,1603350193397997645),(494,139104396091548),(497,463924643192422441),(514,8389599339),(515,945824577541351404649922805790),(524,16913350777),(532,28991832146),(547,1153058407294771353),(552,139103053766828),(579,1139531116745236676),(581,26374062098),(582,486447589735702601),(583,26642497554),(584,572025879401316414),(585,224855362748446),(587,3449209),(590,3547457),(591,25569517662),(594,213310356422684),(596,217708402933788),(597,28454961234),(598,222656205258780),(599,28253634642),(600,213860246470686),(601,7748766872050261587590893558546460),(602,217708537167902),(603,463921344858964041),(604,14056842373115293614154),(605,68726725246996),(610,3481897),(611,139103992889500),(612,3219755),(617,3416373),(618,3449141),(619,122610245099694),(621,3547445),(622,2924855),(624,3449143),(626,3547447),(627,1603413424444440776),(632,195719647174733),(633,3481929),(634,1612415117818609734),(635,9335133493865227976861),(637,62129588289577),(638,3318097),(640,3514715),(642,544982289659494420),(643,3449173),(647,4685887375921562427417),(649,3449175),(651,12765570287955625025562),(652,3416411),(653,27985199186),(656,1144030867007455301),(657,139654890127590),(659,1135039063265026245),(660,118761551306910),(661,1531274456680013844),(662,3449189),(663,25636626542),(665,8389361684),(666,62129789820969),(668,69826572509225),(670,9372067505057135509588),(673,3481963),(675,229256563843149),(676,37480832969676653955743772),(677,68726724984852),(679,8389533737),(680,118211057623236),(684,27716763730),(686,9298140916629932441796),(687,139653682086056),(689,139654084771951),(690,954855486892179495),(693,68727597834332),(697,4058747620859629420617),(698,207266330951709),(701,4686036005156035461182),(706,1144042956669296749),(714,103371644043178590817992786),(718,1143997876692246551),(727,1135039063399309484),(740,981901272838471763),(781,15839617221),(782,8120975442),(785,215509513912350),(786,351306061984284690),(789,14228717637),(790,1040453574143418569),(791,25502392428),(792,25502392433),(795,139104127639708),(796,66527366266918),(799,3383607),(803,3136288790293841616914),(804,129758144454826),(805,3136288790293841674261),(806,1612350796187099174),(808,139104127639741),(809,15571149015),(810,3468402264857574522905),(813,170431215026217),(815,3481957),(816,1121517267924459668),(817,17114521759),(818,3481959),(819,15436415015),(820,10201243669),(821,463918595609780247),(823,140204713124030),(824,140204713058526),(826,17114448063),(829,139653681578087),(830,140204444623070),(831,136902687924377),(832,1630365194897940522),(833,1121514519010992287),(834,14131205879983705538667),(838,1121523315238314134),(840,1724930340168548422),(841,195719982514212),(842,13208364209366475857993),(846,3383679),(847,3407993),(848,8523817070),(849,572023680713678910),(850,3416405),(853,1873616206671372350),(854,15705358435),(855,1153058409375523017),(856,3416445),(857,3121529),(858,3431499767861029085228),(859,68727597662268),(860,1121523864993865881),(861,20737441874),(863,129207382007962),(864,1603350194404778020),(865,990910679573176521),(867,1040454121147400350),(868,3416421),(870,1153058409979633880),(871,113262516822174),(872,136904701567177),(873,140754602877135),(875,196819494158374),(877,3121493),(878,572025876314030100),(879,1720444883556876367),(882,3383639),(883,25636626526),(884,195720318345257),(886,8120508436),(887,25703735318),(888,572013783364026447),(889,20805115966),(890,69827109306430),(891,8389599345),(892,139104932995291),(893,1630365194897940554),(894,1153060609002741948),(896,196271215050844),(898,169330495422489),(899,25502392412),(901,12618036868861838114889),(902,8389599340),(903,1603340847549161545),(904,563009333626634322),(905,1121528814004281496),(906,210015244607591),(908,8855491124145750261782),(909,14363033683),(913,1612345298024710185),(914,1603340847549096009),(915,14966972612),(917,508965588677836870),(918,17181958239),(922,229263879749714),(923,20671078436),(924,1747458785142210588),(926,4464575988282216300617),(927,1751970081485447198),(928,3800452668132514504777),(929,196819964190755),(931,3449191),(932,139103993151661),(933,8523595814),(934,8523817054),(936,1612350796187099206),(937,15772377258),(939,129758144315581),(940,129758144479451),(943,140754468831293),(947,13134644792563941941321),(950,463924642386878484),(951,140204713124062),(952,17114579007),(956,999917328065355935),(957,1153061706769481902),(959,1148557009912471767),(962,1148554810352271576),(963,139103053717676),(965,131957302050973),(967,129206509420740),(968,1720444883825385566),(970,3121495),(971,138549740404773),(972,1540282755714834502),(973,1540300897656692806),(974,210027525693487),(976,28253323300),(979,132506923384988),(980,139654083772479),(982,118761685819542),(983,139652608213087),(984,1540282755714834454),(985,126458199302230),(986,27985240146),(987,1531274456545771597),(988,25703497810),(989,18992087058),(990,136905372803174),(991,1153058409308299417),(993,995415378645057725),(995,1144006672785399876),(996,1153058409375523029),(997,218259165700130),(998,213860716535842),(1000,131956831412335),(1002,1153060608599883932),(1003,195720318058537),(1004,20670226461),(1010,128651384184935),(1011,131957100691567),(1012,26374594578),(1013,132506655056073),(1015,463917495762780201),(1017,10403119253),(1018,120960977551519),(1022,1540282755446382662),(1023,229254751805527),(1024,1715990219713404990),(1025,990910129816936596),(1026,990910129817329860),(1029,120960776315083),(1031,1603343595455750185),(1032,229255355883602),(1034,23958667346),(1036,572019282264440900),(1037,1720444884026613839),(1038,990910129817362633),(1042,14966595740),(1043,120960977592474),(1044,3136257265096450080786),(1045,34088887386148),(1046,20670554132),(1047,13135613063733839470612),(1049,1153058408234295449),(1050,20804788262),(1051,15839617199),(1052,2523181),(1054,1139531116543770772),(1055,999917329072120009),(1061,1121523315305283753),(1062,20804460575),(1063,9445818460806795608232),(1064,69825095983142),(1065,4686035994709265653822),(1067,13208364209366475989071),(1068,1531292598890307604),(1071,1720444882751512638),(1073,1720444883825385534),(1074,20669898772),(1076,20669816852),(1081,8121049170),(1082,1720444884026613847),(1083,121508786946205),(1085,12684820629),(1086,66528037658692),(1087,169332106354748),(1088,14966522007),(1090,140754468872412),(1092,1121517267924459716),(1095,572011034853433406),(1096,441400597741551641),(1102,129207516233947),(1103,170432825843737),(1105,8389492777),(1107,208915598581789),(1109,999917329071677590),(1110,210015244501023),(1111,1720571878760570927),(1112,23019143250),(1113,8560118005452542083121),(1114,119860995530845),(1115,195720318345284),(1118,1715923140913807430),(1123,108207052182773763712835687),(1124,97318457401512),(1125,572025879401316444),(1127,136904701190310),(1131,121510733455532),(1133,140204713058517),(1135,16980213949),(1136,1148554810352115913),(1137,1121518367436087494),(1138,15503909030),(1139,118761551593624),(1140,12819169447),(1141,12544767872495180750916),(1142,10000212028),(1144,120960977510554),(1150,8634112170969873244244),(1155,140204444623038),(1157,1860115304400543806),(1164,7969948304128867483784),(1168,1720507014486941758),(1172,138554573144173),(1174,1121524415823659182),(1178,846820508001989285834708910162),(1180,72543740463603764132643014),(1181,1121518367435964571),(1182,10201260055),(1189,990910679572783257),(1196,126452360929387),(1199,129758144315565),(1207,15704498285),(1209,140204444623023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227492,get4 s2227492 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227492 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1762056c1350bcd 0xc8a058c28b0512 0xc1a840bb84b6 0xe2422040d18696) (w 0x3ee0cb86dc81f3 0xa5c16b859d0a79 0x4161e487388203 0x4261c7847d0f91)) (q (w 0x13c05981c511c5 0x45647387ad021b 0x1eb2092c2c90672 0x13d2086c10d0592) (w 0x452095c5890e8e 0x4ac29741158592 0x257c2fd86ad0292 0x7240e2888908aa))) (q (q (w 0x2222095c47703c2 0x9bc3a4412f8602 0x4842434135869e 0x48600a8637026a) (w 0xcac09087190bf5 0xb0c15f8041009a 0x13623b82c90256 0x198401c81db0035)) (q (w 0x45402687871112 0x13609281090712 0x13602686b90229 0x239a084c6e70bf5) (w 0x1bbc3734115838a 0x49605885c88243 0x171a095c5850c31 0xa72058c1250162)))) (q (q (q (w 0xcac33e41258c56 0xa0c00c8160826b 0x203c325816a8033 0x14b426a8193032a) (w 0x1d2c2c4882b01ae 0x55406681ab0dce 0x95400c884e81af 0xab412b86608033)) (q (w 0x11141c78480827b 0x43c26341438886 0xa3c27d4149802a 0x3ee0d580fa829b) (w 0x15ca0a7c2590551 0x4fc2344151851e 0x1a4442f413f88ca 0x1de20a9c28f065a))) (q (q (w 0x1b6c42c415b816a 0x5961c986ae82bf 0x3540bcc8cf0be1 0x18fc233816f07e2) (w 0x5e20bdc1ab0d3a 0xf2c2c980430362 0x5c40b785f501aa 0x494281863f02f6)) (q (w 0xa2c198832f0356 0x1ebc0b283010bd2 0x5e62fd803f0642 0x5e20c0c28b0bd1) (w 0x5e62e5832b08de 0x62e369867508e1 0x11a42c485070249 0x62c2fd81ab0302))))) (q (q (q (q (w 0x172c0bc830102ca 0x143c2c94125807e 0xfc2fd85e90bb6 0x176c32a85928303) (w 0x11c405a81c28327 0x6041c4846f041e 0x10fc0ba812505b6 0x172c180838901f2)) (q (w 0x1b24352828c824b 0xeec3af80ce8303 0xc040588192819f 0x6c62e58179007e) (w 0x17c42dc828b096d 0xc040d881650bd2 0x59609285cb007e 0x17c42ed87410b71))) (q (q (w 0x604067852a8363 0x20cc0d840cf8d4a 0xc040928165088e 0x1c2092c5cb02f2) (w 0x1f6428c85170f76 0x12406184d10b0e 0x6ac44786e70096 0x17ec090885102f6)) (q (w 0x1ebc2f485f50bb6 0x49423b847d0602 0x12e2e5803f0642 0xd4c25785890a5d) (w 0x212c2f883f102cb 0x17ec2fa817505a2 0xa7c0bd850282f3 0x164c01a85fb0bea)))) (q (q (q (w 0x12c2f4828b02f2 0xc84092847d08ee 0x12e2e58301007e 0x2616c80091231) (w 0x237c23e831d1109 0x5e63dc86e6824b 0x5ee37484dd0cb5 0x6061a9835701c9)) (q (w 0x20a20d8c4b90895 0x116a002c4a9000a 0x116a0dcc4590f86 0x107205dc45d0176) (w 0x6a0ddc47d04a6 0x116c04981bb024e 0x17aa049c47d08b2 0x952093c5dd065a))) (q (q (w 0x6ee3df837703f6 0x17a42dc848d0b95 0x6ec0bb41c38be6 0x1ba20ddc47d0882) (w 0x2c42f885a7102a 0x11441dd81c3059a 0x11f421f83df0f0e 0x6ec04983d30d5a)) (q (w 0x11c405a846e8377 0x1e1c02581ba8387 0x21da0ddc09307be 0xf740b081450282) (w 0x12c04983df0376 0x221404983df0f0e 0x49437e409388fa 0xe3416d812588fa)))))) (q (q (q (q (q (w 0x5dc23e84430126 0x6e20a2c093071e 0x3241dd80370472 0xe3c23e85a90fae) (w 0x24c0e886f90702 0x1c2c07885a2806f 0x1b9432f84db006e 0x23ac28185090a1a)) (q (w 0x1be4058838f03a2 0x11f444283010126 0xc42618004806f 0x3243ec816b019e) (w 0xd4c35d81d3019a 0x16dc2cf85bb01e2 0x1541c0838f006e 0xe3437c80b1028a))) (q (q (w 0x11f444283010126 0x79c1b48514800b 0x16842e6893501ba 0x2c400285c70b6a) (w 0xe0437c838d071e 0x116a002c1250126 0x137c1dd84d30e6e 0x3740d5883502f6)) (q (w 0x167c2dd85c5019a 0x3cc1038692806f 0xd4c06e8723019a 0x199426284df0d92) (w 0xe3c2d3805589c6 0x143bf80370126 0x24c1c78381071a 0x4942d0403788fa)))) (q (q (q (w 0xe3c2d281790516 0x6ac32d86f90126 0x49429087c68193 0x143bf838d0192) (w 0xdc1a98093071e 0xde3de8092800b 0xa3c2f44005800a 0xa2c2e640c98bb6)) (q (w 0x20d43e340cf8bd6 0x7442d380dd00aa 0x16e401b8093071e 0x1201bc093071a) (w 0x4942e58037026a 0xde23b818a800b 0x15621f87130885 0x24e45a815f0e0d))) (q (q (w 0x2062078c17501f1 0x7340e382f70656 0x29418a82a901e7 0x29418a80f281f3) (w 0xec43d84f6814b 0x3e416b80a5107a 0x482052c315000a 0x2942fa40f3808e)) (q (w 0x29601f85f3000a 0x3e616b81751095 0xe2407c811506ed 0x4ac3174125807e) (w 0x5cc41a81008257 0x6ac1e182188203 0x1ac40cb812b089a 0xc08084df09c2))))) (q (q (q (q (w 0x35405285f9014a 0x4064678125007e 0x148a092c1ab0921 0x4ae0808003014a) (w 0x17ea09ac10112b1 0x52a0a2c5f10fca 0x65c3d0414b816a 0x5ee066815f8236)) (q (w 0x6ee22e831f0fa9 0x67c328878708b1 0x1640b741bb8376 0x74616b844480b3) (w 0xadc38580470b21 0xb5c03241d38b2a 0xd1c15f40658072 0x77e0d5861883ab))) (q (q (w 0x18920e9c2b103a5 0x7961d483ef07da 0x1fa41b280c70915 0x39626080e483e7) (w 0x119a08bc427022d 0x151c25941ad835a 0x31c08b827683eb 0xd601a8092822f)) (q (w 0x46a0ffc3311159 0x1acc45342018356 0x100c42b42078856 0x2ac03b420d8dbe) (w 0x27e19a809e80ef 0x1c12055c2d70d99 0x1b4c3bd42118d76 0x4ba10ac47b12e6)))) (q (q (q (w 0x1ac41b1844b039a 0x2004317412f8d92 0x1cfc40d42178356 0xee210cc1ff0962) (w 0x6ac0bd421b84de 0x8762a785a682f7 0x1f9c1c485f50bf2 0x8861478890843f)) (q (w 0x17a42d3814d0be5 0xe242ed80a5029b 0x172a112c5f5043e 0xdc112422d8516) (w 0x87e3f3821f0ac6 0x89610f86530fcd 0x176c2f482210b25 0x2d40f780d08443))) (q (q (w 0x32205ac76f0cde 0x32611285630006 0xddc0f281e10571 0xd741d083a3109a) (w 0x12bc27085130a86 0xefc07a857d0afe 0x1f9c10f80c90be6 0x158c05a85f90bea)) (q (w 0x176c10f87e7044a 0x52c33740b5844a 0x3441b740c98ede 0xb0a0a5c023003e) (w 0x79616488e31102 0xaa401c863703ad 0x64c2e541d78556 0xcb40e785ee83df))))))) (q (q (q (q (q (q (w 0xf420e7c0ad024e 0x116210fc3cd0e02 0xf342564225861a 0x8be227844b0332) (w 0x8bc18483070959 0x14c0a08160845f 0xaa2029c3b3083e 0xfa409c414183b2)) (q (w 0x58618587b68273 0x164c015805f0bf1 0x1ebc01f80f901b2 0xae15884610656) (w 0xfc07c80f30b25 0x784379837a80bf 0x138428983890f36 0x17a40d586e70b12))) (q (q (w 0x176a015c02b00be 0xae1c4802b0ca6 0xeec19588bd0c5d 0x6dc1d8828f08ea) (w 0x7840e485db0bf2 0xddc32980c9004a 0x17ec00182f30bd2 0xae10783890056)) (q (w 0x17e09180d30765 0x180a03bc0770585 0x36a064c5a902f6 0xb9c1e785010b02) (w 0xc1410f82270362 0x124c27c8353065a 0x11a43c8813f03fe 0x17b2069c6f1065a)))) (q (q (q (w 0x2b6056832d039e 0x167a06dc0fb0bc9 0x14440b980a301ba 0xd4c214851b09ca) (w 0xd4c1f140a3808e 0x28c2c8858f03ce 0x173406b85a88147 0x5d400440d7824e)) (q (w 0x241a980d68013 0x12bc00585f50bf6 0x2c42ed82b70082 0x1ebc37385890a26) (w 0x237c0d140098bf6 0x1fd415780af0452 0x2e00f88d70226 0x16e02e805b0559))) (q (q (w 0x186202ec70d0bed 0x17206bc1df0dea 0x1762fb80d712de 0x17e417c83010731) (w 0x17dc03a805d0656 0x4b4057405d8006 0x1fd446b810f12be 0x174065c0cb046a)) (q (w 0x135c03388e280bb 0x12041ad855e81af 0xb5c02d81430886 0xbc25d405b80a2) (w 0x2d206ec96f055a 0x6942bd890b02ae 0x37416b80bf016e 0x17e44b7833b0aee))))) (q (q (q (q (w 0xc0418b81c700b6 0x17ec17c82ff00ce 0x32c02e80d70006 0xea02dc01f00ea) (w 0x71c157800b002a 0xcea00ac0cb05de 0x543fa8301093e 0xcac2fd82d70bf2)) (q (w 0x32c02d800300ba 0x1760018108802b 0xaa2033c3010759 0x161c358806711e2) (w 0x16c195801500ba 0x117a00ac0cb00ea 0x8400588df07be 0x1fd417c88f10452))) (q (q (w 0x542248315014a 0x252005c0cb00ea 0x34423740158072 0x164c44f85da8043) (w 0x11544a5863680b7 0x19e1a2883e80bb 0x8623b81c30041 0x213a03ac0af069d)) (q (w 0x11ec33e801904d6 0xcac17d87ae8033 0x8c00f80d0815f 0x3460ba81d08197) (w 0x2ea06bc3f70c45 0x133a05dc45b0f16 0x21f42fa40dd895a 0x44e0fc878e81e7)))) (q (q (q (w 0x148a091c3890439 0x11242fa81230e5a 0x3641eb87588247 0x1ebc01f867b01b3) (w 0xe3c23785f10656 0x48e19581230702 0x49e195846f0f5d 0xcac0d5868508cd)) (q (w 0xc2fd85f507d6 0x138402d412d824e 0x112c0a1c57d027f 0x4b42f9889d0602) (w 0xfc2fd843f05ae 0x48c19581270006 0x4072412d874a 0x39609f85888003))) (q (q (w 0x6ac072813508cd 0x17ec1cf803f0672 0x5da093c1270006 0x218c2f884410156) (w 0x4b409180ef007e 0x17ec0d581270b4e 0x19f43d740ab8006 0x2ae195812d0156)) (q (w 0x19f43d780d9007d 0xcac09680ab0be6 0x36619580d88157 0xcac1fd868510c5) (w 0x120401f80d90be6 0x17ec0d580ab0892 0x5ec2d341238006 0x48c2f881010bf6)))))) (q (q (q (q (q (w 0xc240803f01b2 0x191a06cc0ab0892 0xd5417241238062 0x11ec05a85e905c6) (w 0x17cc05580d90f5e 0x3d42bf85430df6 0x2d42fa83bf032e 0x1ebc01585f308f6)) (q (w 0x12ba07ac0ab01b2 0x18c42be85db051e 0x1ebc23d83530bea 0x17c406c85e90156) (w 0x153c2fa40f581ea 0x36405587af08f6 0x188a055c0f50b4e 0x9341d840d98992))) (q (q (w 0x19f4065801881eb 0x32e0a380e88033 0x17c205fc08b017d 0x153c3b385a70056) (w 0x102c2dc829709ce 0xae318857d0a5a 0x49e2ed80ab0e81 0xfc2f481ab10a5)) (q (w 0x85a096c2970bb6 0x6ac14c815f06be 0x4d62fd812d05a2 0x1fbc2f883810031) (w 0x17c407885a70b72 0x11ec0cb85b9024e 0x4d410a8003116a 0x6614b802b0bea)))) (q (q (q (w 0x17a2015c0350bd1 0x19a401f82970126 0xfa00cc2970032 0x1efc0f74035852e) (w 0x6409685fb08f6 0xd445a871b0156 0x3bc2d34035852e 0x24e055867f08ca)) (q (w 0x24c2c982970055 0xd414b80070032 0x146c1b687fc8057 0x34c2c485870a26) (w 0x1c2f4871b0156 0x17c401585db052e 0x1c6c0c9402b806a 0x2ac00c82b3052e))) (q (q (w 0xa5c01a8007116a 0x199a015c02b0bf6 0x164334867f0da2 0x1e142fd81ab01f6) (w 0x641c6802b059a 0xd603480188057 0x17d41a983c70e21 0x17a445a828b0056)) (q (w 0xd4003c0070be2 0xe1c003402b852e 0x1e14b80190056 0x66014807900e1) (w 0x108a015c54f0b45 0x5c201ac3b31192 0x3942344027804e 0xaac017816880b3))))) (q (q (q (q (w 0x135435887070602 0x172c08485890b0e 0xafa034c007032e 0x1a419580ab022a) (w 0xaaa034c0070b96 0x2f4045808d05ae 0x5ba03cc0a9104a 0x116a049c0e3034e)) (q (w 0x19c413783b502fe 0x6dc0da802507a6 0x3461c780d08153 0xcac3d788d700c1) (w 0x34e0d4862280c3 0x38e1a9820d03e9 0xa8412287d90949 0x11c2077c52b10ca))) (q (q (w 0x1e1a054c4790152 0x117c07dc3b3021e 0x6ec22a80fa8213 0x109c1b0850481f7) (w 0x5bc06a837e822b 0x4b60ca8168824f 0x1cd209ac7870281 0x4fe05285e9051e)) (q (w 0x17d42f985350b4d 0x140a3c0b50283 0x57e14785da82af 0x57635f815d11ad) (w 0x6ea09ec2c90279 0x2ac02c416988ee 0x1662fd85f905ae 0xab4180802f0a65)))) (q (q (q (w 0x8c433a80590552 0xee42fc81a5038e 0xb5c05e4059830e 0x16a0bbc0a70a52) (w 0x16242708267002a 0x5ee0b485fb08d2 0xedc111815f05cd 0x5dc0bd830108aa)) (q (w 0x17ec23485870a32 0x1640dd81690f5e 0x5f40ae85e9034a 0x19d41a74059830e) (w 0xee40e4823111c6 0x5740c380590d06 0x57619f82ae80b3 0xaba02cc18900b1))) (q (q (w 0x131c18d8527064e 0x1640ae88770036 0x96c12683b482bf 0x5760ae815f02d3) (w 0x5a41d98637064d 0x1fa0afc05910ee 0xee40e382a905ae 0x1d4c0af815d00b2)) (q (w 0x940c6882680ff 0x444087800b11ae 0xa3c45882b68017 0x157412d80f482bb) (w 0x1ecc3b640f58552 0x18ba0afc5dd0b46 0x11d42fd879b0f2a 0x9ca0b4c1e104e2)))))))) (q (q (q (q (q (q (q (w 0x15423d84170692 0x179a0bbc1cb054a 0x9c40b4847501b6 0x17a43d3803902ee) (w 0x36e2fc802f0776 0x7ec2fd80ad0249 0x149c39381cb08ea 0x16400585f901b6)) (q (w 0x2b603f83af0776 0x3fc289879b02bd 0x264373843b0b12 0x7140fd800d0552) (w 0xa1a04cc1e103da 0x2640e5827303b2 0xd242fd805f0072 0x18dc1ec8163015e))) (q (q (w 0x1433781bb01f6 0x444087802f015a 0x63402c800b0bd2 0x24e204cc07f075e) (w 0x17e4002866f0692 0x138416b805a815b 0x105c20a857d087e 0xeec1a482730c5e)) (q (w 0x112429389070bf6 0x72c0ec81db015a 0x1fc1d780590016 0x17e405588ca815b) (w 0x11d418087870bf6 0x2b40e28271055e 0xeec03f810f00b2 0xb5c0eb40998132)))) (q (q (q (w 0x22dc2138594815b 0x1624296851306c6 0xaac21b83770dce 0x2b402880b70116) (w 0x3ec05785fb0692 0x164005866f0376 0x26401283bb031a 0x76c00d81cd0222)) (q (w 0x1fc1d7810f0396 0x17ec0a1862e815f 0xa9404a807908ea 0x22c1a480b680f3) (w 0x1e402a82ab08f6 0x2e400a407980a2 0x232c2fd401580f2 0x3c03280b308ea))) (q (q (w 0x11ec1a4400f81a2 0x3c0288055016e 0xc04151808d0156 0x2bc2fc8527002a) (w 0x72c0ec81db0036 0x60c02c800b021e 0x941d783bb031a 0x3e03f81110132)) (q (w 0x2dc1a489070b5d 0x6c16b808d00a2 0x2c087825b01ea 0x264012818d00b2) (w 0x3c0e2807f0222 0xd2448383e6802b 0xec05f80b7002e 0xabc15482d700a2))))) (q (q (q (q (w 0x164005810f002a 0x44404c8025031a 0x5600781c500fe 0x2b40458051016d) (w 0x3ec31b8349055e 0x3c0e280150cde 0x2c0888099004a 0x3e03f818d00b2)) (q (w 0xac14780a30be1 0x58c2fa810706ee 0x11c423d843b086e 0x362f485f9001a) (w 0x2dc046808b055d 0x17e4055800d0692 0xb4c16b80510212 0x17c00d80250122))) (q (q (w 0x186c11581c90462 0x444087800f0762 0x6340c180590016 0x24400d400b80fe) (w 0x361d8861b0456 0x322007c25b029d 0x3ac31786c704f6 0x1e1c0e685f90a4e)) (q (w 0x2cc2fd80391006 0xb0c15f81d503ca 0x3c00d8091038a 0x2c164800d0776) (w 0x2e03f810f0222 0x257c32481c900ed 0x13a006c10f031e 0x3e15f82c505a2)))) (q (q (q (w 0x2405e803d0129 0x3e367837f001e 0x2400ac92d06ed 0x29c0ad8095007a) (w 0xfc0c4800f003e 0x14642c386e6801f 0x24ec05887af05da 0x724007818f00de)) (q (w 0x1403a83b90446 0x17ec22a86370ca2 0x2c01f85e908ee 0xadc378866a801f) (w 0x144c2f885db106a 0x17ec373858909c2 0x54a00bc7af0162 0x540f085db0356))) (q (q (w 0x7e2fd85e9002e 0x172c2f8828b02c9 0x962f485fb0fa2 0x7c01281fd0029) (w 0x5623b8005007e 0x3e005800f0222 0x2c00780230029 0x2c01f8024801f)) (q (w 0x23a40c74015800a 0x239400a40238196 0x18dc04480230316 0x2c00782250096) (w 0x19bc00f40158ca2 0x7241dc8111030e 0x224011803f06fe 0x3c112804b0c6e)))))) (q (q (q (q (q (w 0x7e00a86510016 0x1dbc0c3821b0ce9 0x5400f801708e2 0x3e007800b007e) (w 0xfc195876f0f5d 0x4b403840158016 0x26c24784bd0032 0x135428c82e9005a)) (q (w 0x1d2c2c485870186 0x5e373812102f2 0xfc05885e90bf6 0x6e200cc0150016) (w 0x6423b83b1049e 0x66007800b007e 0x3140de83891165 0x59c004817501aa))) (q (q (w 0x13540d5805b02de 0x163424e858909c2 0x169a00fc5fb0dce 0x127400f81bd02aa) (w 0x6ac37385f50b1a 0x8940c884770bf6 0x5400c830108be 0x3c002800b007e)) (q (w 0x6840c184c6802b 0x3c180813a8033 0x20dc07488e4803f 0x169c29c85f10047) (w 0x17d400c845f0096 0x5400780050016 0x643b785fa8033 0x8ac3ab40198656)))) (q (q (q (w 0xae007802591be 0x20d41458565019d 0x13842fd85e9002e 0x1b9c2c48023007e) (w 0x64015845f0096 0xdc2fd801f001e 0x172a007c00b002a 0x3c2fc80070016)) (q (w 0x104346805a8017 0x1384273825d0cfe 0x6ac23385890a5a 0x17e40058005016a) (w 0x3e2fd85cb000e 0x14b4007800b0025 0x1c2fc80050bea 0x6ac23385890b96))) (q (q (w 0x142fd800b016a 0x3e2e580070bf2 0xfc2fa814d0bb5 0x17e401b800b000a) (w 0x4e00785cb000e 0x11740c881030bb5 0xcac009804b01e2 0x3c01b847708de)) (q (w 0x3e2e580070bf2 0x69419584730f5d 0xd54023822102ba 0x2c2f985db0b26) (w 0x3c02680f90bd2 0x14ba009c00b014a 0x2c00280b501ca 0x4c00ac4770bf6))))) (q (q (q (q (w 0x4e00780f9009a 0x5cc00bc93d0bb5 0x25bc317857d09c2 0xaf200cc00b0bf2) (w 0xa3c1bd81e1002e 0x144c05583890bb6 0x18bc00c80d50afa 0x17e400585e912de)) (q (w 0x40400780f90026 0x43415640178016 0xbc41640198592 0x18bc2be84d50032) (w 0x17e407c800b12de 0x3e00780170026 0x2c009c0b50282 0x3c45185a6802f))) (q (q (w 0x3e00b80050bf2 0x25bc2fc80050025 0x85a007c00b001e 0x1c52009c5fb0592) (w 0x1ab42fd851b0b0e 0xfc2f4828b001e 0x8442c940178016 0x11740c885e90516)) (q (w 0x1ab400b84771066 0x12c01f800f0016 0x3c2f880070bf2 0x7e2e5800b0be6) (w 0x3f41d3846d03d5 0x17cc15f81d501ee 0xce40ba81c500da 0xc9c04680190d72)))) (q (q (q (w 0xbc09e82ad0556 0x15fc009854b0a86 0xb24356862f032e 0x1342fc800f12de) (w 0x2c09580b5003e 0x34410a80688027 0x1342fc82c90026 0x2d40a08013803e)) (q (w 0x4c47e40198016 0x1c00782150bf6 0x2c00c80050bf2 0x1ab409786aa8027) (w 0x17e400982c912de 0x17ec00781ab000a 0x4e0058019042a 0x14490813f0b0d))) (q (q (w 0x66005800f0356 0x51a00fc00f0be1 0x11dc09440238016 0x54400c85bd0bf6) (w 0x1ab400983bd0bbe 0x17a405a801f001e 0x2c49480230256 0x36408540198bea)) (q (w 0xa44035884d0e86 0x137c29b813303d2 0x12ac39585410aa6 0x1ab42f984af0a36) (w 0x17d400c80b5001e 0x4ac2f4828f003e 0x4c2ed800b0046 0x7c005867a8033))))))) (q (q (q (q (q (q (w 0x14dc33386d68047 0x17a414785f31022 0x3c0f380230006 0x16e2011c00b003e) (w 0x7c011867b11c2 0x492011c0190016 0x17e4055800b12de 0xae00c8013000a)) (q (w 0xa3c317879503a5 0x17ec00185e911c2 0x2c4b7800f0056 0x4c00285f90156) (w 0x176c00c802301a2 0x55c2fc40198026 0x642e5800b000e 0xae00c85ca8047))) (q (q (w 0x30426584fd04f1 0x1a04207806b0c9a 0x146c2a085530a6e 0x237c11c848d095e) (w 0x8423b825f0176 0x2c400786ad002e 0xfc2fa85e90026 0x17e400280b50032)) (q (w 0x5e005802b000e 0x2e00b800b0be5 0x116423b80090029 0x12c00f800b0776) (w 0xac00385f9000a 0x4c00c803f0046 0xc2f44005801e 0x2600285f6800f)))) (q (q (q (w 0x17e2005c96f0c5d 0x241dd80a90e1a 0xc441c28086801f 0x3e00788370762) (w 0x1d0c31c82650811 0x146c04987cb01c2 0x159c31f856f0cca 0x8bc254854d085a)) (q (w 0xc2418383cf10fe 0x11841cf8197089e 0x17a4358862f09a6 0x17e434f85f10006) (w 0x2400780a90816 0x3e002839c8007 0x1852009c00505b9 0x1423f4015800a))) (q (q (w 0x160028482802f 0x17ea00cc2f70bd1 0xc7440e401f8006 0x5609880148043) (w 0x17a2011c2350bd1 0x1cc2f4402b862a 0xbe17c85e8805b 0x8da01bc2fd0bd1)) (q (w 0xf6c084403b85c2 0x8416388df026a 0xfe3e584a8807b 0x35a023c2d50d85) (w 0x8c1d8404b87f2 0xaac047845e8047 0x17ca00dc01b0f0e 0x69c069404d81e6))))) (q (q (q (q (w 0xd4c1f98694809f 0x156002845c80a3 0x4e202cc85f0bb5 0x17d42f88751040a) (w 0x13602685f30b72 0x159c34e85630a5d 0x1a8202dc5fb086a 0x117a02fc5fb028a)) (q (w 0xda02ac05507ba 0x21d42ed4037838e 0x1a63f9803680cb 0xeda035c80b0031) (w 0xe4009406d838e 0xb401b82af0552 0x1540c888ec8027 0x61401b406f8026))) (q (q (w 0x4c02a806f055e 0x19423186e68027 0x159c34e803780b2 0x17ec0098059885e) (w 0x16401540138012 0x4e2fd80090026 0x6416587f30425 0x1d3200cc06b005e)) (q (w 0xac00c80658656 0x662fd80090026 0x20d402186ed0001 0x17c12e836b0f3a) (w 0x21a42b3863f0d3a 0x6216856909a6 0x15c16281e10415 0x420580410f3a)))) (q (q (q (w 0xcbc195805b04ba 0x1a742b784f30662 0x16e421685670c7e 0x10445540018b26) (w 0x159c31f825d0002 0x64009832b085a 0x422000c0090e9a 0x6ec00283d3004a)) (q (w 0x182000c5fb0002 0x1540cf88df03ba 0xac195802f005a 0x661e980228027) (w 0xaac46f803900a9 0x1d32011c2d5008e 0xaaa009c0010026 0x4c163880500d2))) (q (q (w 0x164000802b0046 0x17c446385f28027 0xf4c0a4801a8047 0x199401181bb000a) (w 0xb1c316842d0ade 0x19400080130042 0x19d2000c5fb0012 0x35423a837f03f6)) (q (w 0x10b42b3863f02de 0xcac3b880010656 0xd4c2ac40058002 0x176c14780050be2) (w 0x42168567000e 0x122c0278126800b 0x7840f185f10092 0x1ec43cc873d04ee)))))) (q (q (q (q (q (w 0x1c2ed85b9051e 0x159c31f86e5000a 0x4e000842d0ad2 0x2200dc3c90e49) (w 0xd4c3ff40138026 0xe2c07440238be2 0xad40f0814b06fe 0x1b9400385db051e)) (q (w 0x176c011842f0ace 0x142178569000e 0x1600480130002 0x39c1a3815903a9) (w 0x7f432988e5001e 0x1400088db0cc6 0x1f2c01988688027 0xa4c1a984b501be))) (q (q (w 0x6a402281708047 0x14400d851b0046 0x164c2f8806306a6 0x17d426986c91072) (w 0x18fc2b78665000e 0x16e421685690ace 0x6e00088db0026 0x19d2011c2630099)) (q (w 0x43c006806d0226 0x75c3c3831f08ae 0x3616581bb00ba 0x10b42b786650045) (w 0x446d801b001a 0x1542006c013000a 0x19c003803b03b2 0x14006803d0042)))) (q (q (q (w 0x3a000c0090002 0x146c042818101da 0xa2c181400582de 0x3bc01881f2801b) (w 0xfdc0d9804b0962 0x1a74352828907f2 0x15a436484d30ace 0x1a9403d81050856)) (q (w 0x10ac2b8849d0ad2 0xccc1fc84b108c6 0x70408c81be801f 0x6e0fb837e8027) (w 0x18fc0ff879d080d 0xa2c43940218d3a 0x176c04f800e8047 0x159c37285cb0e36))) (q (q (w 0x12fc002400f8866 0x1c3c01384270fd2 0x1a943648203105e 0x7842dc8209081a) (w 0x5bc06a837f0036 0x159c279863f001e 0x6ac21985690ade 0xfe400085cb0dce)) (q (w 0x14ba002c5f50bf6 0x159c34e80050d3a 0x1a8a002c5fb0856 0x142fa85f10356) (w 0x21ca002c0090bf6 0x3e2f980010e36 0x2842b3863f04b9 0xac41ff8401066e))))) (q (q (q (q (w 0x10b42b3869d0a5e 0x172a007c00f0be6 0x3c00085f30046 0x3e00485fb0e9a) (w 0x6600780190009 0x159c28d83530041 0x10cc00dc1ab0ad2 0xe7c20585cb0516)) (q (w 0x3c00080090bf6 0x5aa002c019000a 0x9dc007c123022a 0x134c352800d1072) (w 0x15a428d842f0ad2 0x8b400385cb085e 0x240028001000e 0x160f8838a8003))) (q (q (w 0x1872003c96f0e19 0x81c1e884a50f9a 0x15a4358819b0d92 0x10d42b481170856) (w 0xd5c0b0800e801b 0x360cd800d084e 0x34007c0010bf1 0x15a426986b10d4a)) (q (w 0x3600485cb085e 0x66040808302d9 0x129439f81ad0431 0x59a010c1ff0a92) (w 0x15a42698021032a 0x8621685670d3a 0xbac25e8029091d 0x5ac2138357013a)))) (q (q (q (w 0x91c124823f06ce 0x77c08f40118022 0x127400880210002 0x15c436484d30a32) (w 0x43cb842d0ad2 0x10b424b82008023 0xd5400d40118022 0x4400a842d084e)) (q (w 0x17ec008870d0002 0x563d4811a8023 0x1fac00dc24b0761 0x2c1dd841d006e) (w 0x541c280170c5e 0x159c24b86b10d3a 0x400780110ad2 0x101430c4011885a))) (q (q (w 0x184c000801f0c1a 0x6418740118022 0x92c09b8034802b 0xecc1d880530706) (w 0x3c38683bb12de 0x5200fc001002e 0x1adc1e783cd09a6 0x3340cb88a30ad2)) (q (w 0x7c30885ad085a 0x4008800d052e 0x5600d841c8023 0x1c00a83bb0e19) (w 0xe140078017000a 0x1bdc2fa80010022 0xc0054005801e 0x10b42b486b10bea))))))))) (q (q (q (w 0x3a002c00f000a 0xd92002c0050dee 0x1e1e7844d023a 0x664267807d0d6d) (w 0x83445780e3003a 0x374009400b86a6 0x2c04b81af0aea 0x1ac40038571093a)) (q (w 0x15a42a383530d92 0x1a742b78665115e 0x1ad2005c42d0ace 0x13c40638083007e) (w 0x15ac3da86c1089a 0x1ac40cd86c9078e 0x3e1a9842d0ad2 0x125c07181af0235))) (q (q (w 0x159c34e856f0cca 0x1ac41a986c9000e 0x62003c42d0ad2 0x67435b800b019a) (w 0x1c216856909a6 0x17ec00085f90816 0x1429180050be2 0xc20c40078002)) (q (w 0x17d2001c001000e 0xc0068297001e 0x142f880010bf2 0x12) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h89 h93 h105 h112 h114 h119 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u26 := (R (R (R Z4055 u48 48) u90 90) u112 112)
  have u27 := (R (R (R Z4069 u48 48) u91 91) u112 112)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u28 := (R u32 (R u27 (R u26 Z1376 26) 27) 32)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2227492 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1797 u67 67),Z2821,Z4155⟩,⟨(R u6 Z651 6),Z2049,(R (R Z3314 u96 96) u112 112),(R u6 Z651 6)⟩,⟨Z999,Z2329,Z3701,Z999⟩,⟨(R u93 Z1457 93),Z2678,Z3878,(R u93 Z1457 93)⟩⟩,⟨⟨(R u71 Z312 71),Z1851,(R Z2908 u119 119),(R u71 Z312 71)⟩,⟨(R u7 Z704 7),(R (R Z2141 u44 44) u58 58),Z3352,(R u7 Z704 7)⟩,⟨(R u70 Z1086 70),(R Z2376 u112 112),Z3750,(R u70 Z1086 70)⟩,⟨(R u93 Z1517 93),Z2712,Z4037,(R u93 Z1517 93)⟩⟩,⟨⟨Z474,(R u6 Z1918 6),(R (R Z3100 u122 122) u123 123),Z474⟩,⟨(R u1 Z804 1),(R (R Z2219 u105 105) u123 123),Z3505,(R u1 Z804 1)⟩,⟨(R u71 Z1139 71),Z2422,Z3805,(R u71 Z1139 71)⟩,⟨(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2757,Z4110,(R (R u32 (R Z1612 u28 28) 32) u64 64)⟩⟩,⟨⟨Z569,(R u7 Z1971 7),Z3211,Z569⟩,⟨(R u27 Z913 27),Z2276,Z3575,(R u27 Z913 27)⟩,⟨(R (R Z1210 u72 72) u96 96),(R u50 Z2551 50),Z3840,(R (R Z1210 u72 72) u96 96)⟩,⟨Z1746,(R Z2800 u114 114),Z4128,Z1746⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1820 u44 44) u52 52),Z2830,Z4159⟩,⟨(R u70 Z668 70),(R u57 Z2067 57),Z3318,(R u70 Z668 70)⟩,⟨Z1004,Z2339,Z3712,Z1004⟩,⟨(R u93 (R u89 Z1466 89) 93),Z2682,Z3883,(R u93 (R u89 Z1466 89) 93)⟩⟩,⟨⟨(R u1 Z373 1),(R u97 Z1883 97),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R u1 Z373 1)⟩,⟨(R u71 Z721 71),(R (R Z2164 u105 105) u122 122),Z3375,(R u71 Z721 71)⟩,⟨(R u70 Z1099 70),(R Z2381 u112 112),Z3775,(R u70 Z1099 70)⟩,⟨(R u32 (R u27 Z1540 27) 32),(R Z2724 u61 61),Z4042,(R u32 (R u27 Z1540 27) 32)⟩⟩,⟨⟨(R u27 Z490 27),(R u6 Z1925 6),Z3158,(R u27 Z490 27)⟩,⟨(R u26 Z856 26),Z2252,Z3519,(R u26 Z856 26)⟩,⟨(R u71 Z1150 71),(R Z2429 u112 112),Z3817,(R u71 Z1150 71)⟩,⟨(R u97 (R u65 Z1679 65) 97),(R u50 Z2765 50),Z4114,(R u97 (R u65 Z1679 65) 97)⟩⟩,⟨⟨Z577,(R u71 Z1988 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z577⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R Z2299 u61 61),Z3616,(R (R (R Z945 u67 67) u81 81) u91 91)⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58)⟩,⟨Z1763,Z2807,(R (R Z4132 u48 48) u112 112),Z1763⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1830,(R (R Z2881 u52 52) u64 64),Z4163⟩,⟨(R u70 Z677 70),(R u57 Z2080 57),Z3325,(R u70 Z677 70)⟩,⟨(R u93 Z1045 93),(R Z2353 u48 48),Z3718,(R u93 Z1045 93)⟩,⟨Z1481,Z2692,Z4020,Z1481⟩⟩,⟨⟨(R u26 Z431 26),(R u97 Z1890 97),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u26 Z431 26)⟩,⟨(R u71 Z729 71),Z2170,Z3382,(R u71 Z729 71)⟩,⟨Z1110,Z2398,Z3782,Z1110⟩,⟨(R u27 Z1552 27),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4046,(R u27 Z1552 27)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),(R u70 Z1944 70),(R (R Z3183 u58 58) u61 61),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),Z2259,Z3563,(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114)⟩,⟨(R u32 Z1172 32),(R Z2433 u112 112),Z3827,(R u32 Z1172 32)⟩,⟨(R u50 Z1707 50),Z2777,Z4119,(R u50 Z1707 50)⟩⟩,⟨⟨(R (R Z601 u5 5) u29 29),(R u71 Z2002 71),(R (R (R Z3259 u119 119) u123 123) u125 125),(R (R Z601 u5 5) u29 29)⟩,⟨(R (R Z973 u28 28) u52 52),Z2306,Z3645,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3864,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59)⟩,⟨(R u97 Z1775 97),Z2811,(R (R Z4141 u48 48) u112 112),(R u97 Z1775 97)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1839,Z2902,Z4167⟩,⟨(R u7 Z695 7),Z2124,Z3335,(R u7 Z695 7)⟩,⟨(R u6 Z1071 6),Z2363,Z3735,(R u6 Z1071 6)⟩,⟨(R u32 Z1497 32),(R Z2696 u114 114),Z4029,(R u32 Z1497 32)⟩⟩,⟨⟨Z460,Z1905,Z3096,Z460⟩,⟨Z766,(R (R Z2194 u44 44) u59 59),Z3390,Z766⟩,⟨(R u7 Z1122 7),(R Z2406 u48 48),Z3787,(R u7 Z1122 7)⟩,⟨(R (R Z1585 u91 91) u96 96),(R (R (R Z2752 u113 113) u119 119) u125 125),(R (R Z4105 u48 48) u112 112),(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R u70 Z1950 70),(R (R Z3205 u122 122) u125 125),(R (R Z552 u28 28) u44 44)⟩,⟨Z902,Z2269,Z3569,Z902⟩,⟨Z1190,(R u57 Z2499 57),Z3833,Z1190⟩,⟨(R u97 Z1721 97),Z2787,Z4123,(R u97 Z1721 97)⟩⟩,⟨⟨(R u6 Z638 6),(R (R Z2033 u8 8) u48 48),Z3292,(R u6 Z638 6)⟩,⟨Z992,(R (R Z2325 u105 105) u125 125),Z3670,Z992⟩,⟨(R (R (R Z1423 u90 90) u91 91) u96 96),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3874,(R (R (R Z1423 u90 90) u91 91) u96 96)⟩,⟨(R u97 Z1783 97),Z2815,(R (R Z4145 u48 48) u112 112),(R u97 Z1783 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1799,Z2823,Z4156⟩,⟨(R u6 Z653 6),(R (R Z2059 u72 72) u112 112),(R (R Z3315 u96 96) u112 112),(R u6 Z653 6)⟩,⟨Z1000,Z2334,Z3707,Z1000⟩,⟨(R u93 (R u89 Z1459 89) 93),Z2679,Z3880,(R u93 (R u89 Z1459 89) 93)⟩⟩,⟨⟨(R u71 Z313 71),Z1852,(R Z2909 u119 119),(R u71 Z313 71)⟩,⟨(R u7 Z706 7),Z2154,Z3353,(R u7 Z706 7)⟩,⟨(R u70 Z1089 70),(R Z2377 u112 112),Z3756,(R u70 Z1089 70)⟩,⟨(R (R Z1533 u90 90) u96 96),Z2713,Z4038,(R (R Z1533 u90 90) u96 96)⟩⟩,⟨⟨(R u27 Z477 27),(R u6 Z1920 6),(R (R Z3101 u122 122) u123 123),(R u27 Z477 27)⟩,⟨(R u1 Z808 1),(R (R Z2220 u105 105) u123 123),Z3509,(R u1 Z808 1)⟩,⟨(R u71 Z1142 71),Z2424,Z3806,(R u71 Z1142 71)⟩,⟨(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u50 Z2758 50),Z4111,(R (R u32 (R Z1613 u28 28) 32) u64 64)⟩⟩,⟨⟨Z574,(R u7 Z1976 7),Z3231,Z574⟩,⟨(R u27 Z916 27),Z2278,Z3577,(R u27 Z916 27)⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3841,(R (R Z1213 u72 72) u96 96)⟩,⟨Z1751,(R Z2801 u114 114),Z4129,Z1751⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1823 u44 44) u52 52),Z2859,Z4160⟩,⟨(R u70 Z670 70),(R u57 Z2070 57),Z3319,(R u70 Z670 70)⟩,⟨(R (R Z1025 u5 5) u29 29),Z2346,Z3713,(R (R Z1025 u5 5) u29 29)⟩,⟨(R u93 Z1468 93),Z2683,Z3884,(R u93 Z1468 93)⟩⟩,⟨⟨(R u1 Z377 1),(R u97 Z1884 97),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z377 1)⟩,⟨(R u71 Z723 71),(R (R Z2166 u105 105) u122 122),Z3376,(R u71 Z723 71)⟩,⟨(R u70 Z1102 70),Z2382,Z3776,(R u70 Z1102 70)⟩,⟨(R u32 (R u27 Z1541 27) 32),(R Z2725 u61 61),Z4043,(R u32 (R u27 Z1541 27) 32)⟩⟩,⟨⟨(R u27 Z493 27),(R u70 Z1935 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u27 Z493 27)⟩,⟨(R u50 Z858 50),Z2253,Z3524,(R u50 Z858 50)⟩,⟨(R u71 Z1153 71),(R Z2430 u112 112),Z3823,(R u71 Z1153 71)⟩,⟨(R (R (R u97 Z1687 97) u105 105) u113 113),(R u50 Z2766 50),(R (R Z4115 u48 48) u112 112),(R (R (R u97 Z1687 97) u105 105) u113 113)⟩⟩,⟨⟨Z578,(R u71 Z1993 71),(R (R Z3236 u59 59) u64 64),Z578⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R Z2301 u61 61),Z3619,(R (R (R Z950 u67 67) u81 81) u91 91)⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),Z2594,Z3860,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R Z1768 u3 3) u33 33),Z2808,Z4134,(R (R Z1768 u3 3) u33 33)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1831,Z2896,Z4164⟩,⟨(R u70 Z679 70),(R u57 Z2083 57),Z3328,(R u70 Z679 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z2360,Z3719,(R (R Z1053 u69 69) u81 81)⟩,⟨(R u32 (R u26 Z1492 26) 32),Z2693,(R (R Z4024 u48 48) u112 112),(R u32 (R u26 Z1492 26) 32)⟩⟩,⟨⟨(R u26 Z433 26),Z1892,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u26 Z433 26)⟩,⟨(R u71 Z730 71),Z2181,Z3384,(R u71 Z730 71)⟩,⟨(R u7 Z1116 7),Z2399,Z3783,(R u7 Z1116 7)⟩,⟨(R u27 Z1553 27),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4047,(R u27 Z1553 27)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R u70 Z1946 70),(R (R Z3184 u58 58) u64 64),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),Z2263,Z3564,(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114)⟩,⟨(R u32 Z1178 32),(R u57 (R u50 Z2490 50) 57),Z3828,(R u32 Z1178 32)⟩,⟨(R u50 Z1710 50),Z2781,Z4120,(R u50 Z1710 50)⟩⟩,⟨⟨(R u93 Z616 93),(R Z2005 u119 119),(R (R Z3260 u123 123) u125 125),(R u93 Z616 93)⟩,⟨(R (R Z975 u28 28) u52 52),Z2311,Z3656,(R (R Z975 u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R Z2618 u52 52) u59 59),Z3866,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,⟨Z1777,Z2812,(R (R Z4142 u48 48) u112 112),Z1777⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1842,Z2903,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z697 7),Z2126,Z3337,(R u7 Z697 7)⟩,⟨(R u6 Z1073 6),Z2365,Z3739,(R u6 Z1073 6)⟩,⟨(R u26 Z1499 26),(R Z2697 u114 114),Z4030,(R u26 Z1499 26)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u6 Z1909 6),Z3097,(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z2195 u44 44) u59 59),Z3432,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1127 7),Z2419,Z3789,(R u7 Z1127 7)⟩,⟨(R u32 Z1589 32),Z2753,Z4107,(R u32 Z1589 32)⟩⟩,⟨⟨Z556,(R u70 Z1951 70),(R (R Z3206 u122 122) u125 125),Z556⟩,⟨Z905,(R Z2271 u112 112),Z3570,Z905⟩,⟨Z1193,(R u57 Z2503 57),Z3835,Z1193⟩,⟨(R u97 Z1724 97),Z2788,(R (R Z4124 u48 48) u112 112),(R u97 Z1724 97)⟩⟩,⟨⟨(R u6 Z644 6),(R (R Z2035 u8 8) u48 48),Z3295,(R u6 Z644 6)⟩,⟨Z993,(R Z2326 u125 125),Z3689,Z993⟩,⟨(R (R (R Z1424 u90 90) u91 91) u96 96),(R (R Z2644 u113 113) u123 123),Z3875,(R (R (R Z1424 u90 90) u91 91) u96 96)⟩,⟨(R u97 Z1784 97),Z2817,(R (R Z4146 u48 48) u112 112),(R u97 Z1784 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1800,Z2824,Z4157⟩,⟨(R u70 Z664 70),(R (R Z2062 u72 72) u112 112),(R (R Z3316 u96 96) u112 112),(R u70 Z664 70)⟩,⟨Z1001,Z2335,Z3708,Z1001⟩,⟨(R u93 (R u89 Z1460 89) 93),Z2680,Z3881,(R u93 (R u89 Z1460 89) 93)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1874 u5 5) u33 33),(R Z2910 u119 119),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z714 71),Z2158,Z3372,(R u71 Z714 71)⟩,⟨(R u70 Z1093 70),(R Z2378 u112 112),Z3757,(R u70 Z1093 70)⟩,⟨Z1534,(R Z2721 u61 61),Z4039,Z1534⟩⟩,⟨⟨(R u27 Z480 27),(R u6 Z1923 6),(R (R Z3102 u122 122) u123 123),(R u27 Z480 27)⟩,⟨Z845,(R (R Z2222 u105 105) u123 123),Z3512,Z845⟩,⟨(R u71 Z1144 71),Z2425,Z3810,(R u71 Z1144 71)⟩,⟨(R u97 (R u65 Z1670 65) 97),(R u50 Z2760 50),Z4112,(R u97 (R u65 Z1670 65) 97)⟩⟩,⟨⟨Z575,(R u7 Z1977 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z575⟩,⟨(R Z921 u3 3),Z2287,Z3579,(R Z921 u3 3)⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3854,(R (R Z1214 u72 72) u96 96)⟩,⟨Z1752,(R Z2802 u114 114),Z4130,Z1752⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1824 u44 44) u52 52),Z2862,Z4161⟩,⟨(R u70 Z674 70),(R u57 Z2074 57),Z3320,(R u70 Z674 70)⟩,⟨(R u93 Z1032 93),Z2348,Z3715,(R u93 Z1032 93)⟩,⟨(R u93 (R u89 Z1471 89) 93),Z2690,Z3886,(R u93 (R u89 Z1471 89) 93)⟩⟩,⟨⟨(R u1 Z379 1),Z1886,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u1 Z379 1)⟩,⟨(R u71 Z726 71),(R (R Z2167 u105 105) u122 122),Z3378,(R u71 Z726 71)⟩,⟨(R u70 Z1103 70),Z2394,Z3778,(R u70 Z1103 70)⟩,⟨(R u32 Z1543 32),(R Z2726 u61 61),Z4044,(R u32 Z1543 32)⟩⟩,⟨⟨Z507,(R u70 Z1940 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z507⟩,⟨(R u50 (R u26 Z860 26) 50),Z2257,Z3525,(R u50 (R u26 Z860 26) 50)⟩,⟨(R Z1158 u119 119),(R Z2431 u112 112),Z3824,(R Z1158 u119 119)⟩,⟨Z1693,(R u50 Z2770 50),Z4117,Z1693⟩⟩,⟨⟨Z579,(R u71 Z1997 71),Z3247,Z579⟩,⟨Z951,(R Z2302 u61 61),Z3620,Z951⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),Z2606,Z3861,(R (R (R u26 Z1295 26) u28 28) u58 58)⟩,⟨(R u97 Z1773 97),Z2809,Z4136,(R u97 Z1773 97)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1834,Z2897,Z4165⟩,⟨Z682,(R Z2086 u33 33),Z3331,Z682⟩,⟨Z1057,Z2361,Z3721,Z1057⟩,⟨(R u32 (R u26 Z1493 26) 32),(R Z2694 u114 114),Z4026,(R u32 (R u26 Z1493 26) 32)⟩⟩,⟨⟨(R u26 Z437 26),(R u97 Z1895 97),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u26 Z437 26)⟩,⟨(R u71 Z732 71),(R (R Z2191 u44 44) u59 59),Z3385,(R u71 Z732 71)⟩,⟨(R u7 Z1118 7),Z2401,Z3784,(R u7 Z1118 7)⟩,⟨(R u93 Z1575 93),(R (R Z2750 u119 119) u125 125),Z4102,(R u93 Z1575 93)⟩⟩,⟨⟨Z527,(R u70 Z1947 70),Z3198,Z527⟩,⟨Z898,Z2264,Z3566,Z898⟩,⟨(R u32 Z1181 32),(R u57 (R u50 Z2493 50) 57),Z3829,(R u32 Z1181 32)⟩,⟨(R (R Z1715 u2 2) u33 33),Z2782,Z4121,(R (R Z1715 u2 2) u33 33)⟩⟩,⟨⟨(R u93 Z622 93),Z2017,(R (R (R Z3263 u119 119) u123 123) u125 125),(R u93 Z622 93)⟩,⟨Z981,Z2317,Z3661,Z981⟩,⟨Z1421,Z2630,Z3868,Z1421⟩,⟨Z1778,Z2813,(R (R Z4143 u48 48) u112 112),Z1778⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1846,(R Z2906 u119 119),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z701 7),(R (R Z2138 u44 44) u58 58),Z3339,(R u7 Z701 7)⟩,⟨(R u6 Z1074 6),Z2372,Z3746,(R u6 Z1074 6)⟩,⟨(R u26 Z1500 26),(R Z2699 u114 114),Z4031,(R u26 Z1500 26)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),(R u6 Z1912 6),Z3098,(R (R (R Z471 u66 66) u73 73) u90 90)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z2196 u59 59),Z3445,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1129 7),Z2420,Z3801,(R u7 Z1129 7)⟩,⟨(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u50 Z2754 50),Z4108,(R (R u32 (R Z1609 u28 28) 32) u64 64)⟩⟩,⟨⟨Z563,Z1952,(R (R Z3207 u122 122) u125 125),Z563⟩,⟨(R u27 Z907 27),(R Z2274 u112 112),Z3572,(R u27 Z907 27)⟩,⟨Z1196,(R u57 Z2506 57),Z3837,Z1196⟩,⟨Z1730,Z2793,Z4126,Z1730⟩⟩,⟨⟨(R u6 Z648 6),Z2040,Z3301,(R u6 Z648 6)⟩,⟨Z996,(R (R Z2327 u105 105) u125 125),Z3694,Z996⟩,⟨(R u93 (R u89 Z1455 89) 93),(R (R Z2645 u119 119) u123 123),Z3876,(R u93 (R u89 Z1455 89) 93)⟩,⟨(R u97 Z1786 97),Z2818,Z4153,(R u97 Z1786 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1803,Z2829,Z4158⟩,⟨(R u70 Z667 70),(R (R Z2063 u72 72) u112 112),Z3317,(R u70 Z667 70)⟩,⟨Z1003,Z2337,Z3710,Z1003⟩,⟨(R u93 (R u89 Z1465 89) 93),Z2681,Z3882,(R u93 (R u89 Z1465 89) 93)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1875 u5 5) u33 33),(R u57 Z2926 57),(R u1 Z370 1)⟩,⟨(R u71 Z720 71),Z2161,Z3373,(R u71 Z720 71)⟩,⟨(R u70 Z1097 70),(R Z2379 u112 112),Z3763,(R u70 Z1097 70)⟩,⟨(R u32 (R u27 Z1539 27) 32),(R Z2722 u61 61),(R (R Z4040 u48 48) u112 112),(R u32 (R u27 Z1539 27) 32)⟩⟩,⟨⟨(R u27 Z484 27),(R u6 Z1924 6),(R Z3103 u123 123),(R u27 Z484 27)⟩,⟨(R u50 (R u26 Z854 26) 50),Z2251,Z3515,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1148 71),Z2427,Z3816,(R u71 Z1148 71)⟩,⟨(R u97 (R u65 Z1673 65) 97),(R u50 Z2764 50),Z4113,(R u97 (R u65 Z1673 65) 97)⟩⟩,⟨⟨Z576,(R u7 Z1978 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z576⟩,⟨Z931,(R Z2297 u61 61),Z3613,Z931⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3858,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58)⟩,⟨Z1754,(R Z2805 u114 114),Z4131,Z1754⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1828,(R (R Z2880 u52 52) u64 64),Z4162⟩,⟨(R u70 Z676 70),(R u57 Z2076 57),Z3321,(R u70 Z676 70)⟩,⟨(R u93 Z1039 93),(R Z2351 u48 48),Z3716,(R u93 Z1039 93)⟩,⟨(R (R u93 Z1478 93) u125 125),Z2691,Z4015,(R (R u93 Z1478 93) u125 125)⟩⟩,⟨⟨Z421,(R u97 Z1889 97),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z421⟩,⟨(R u71 Z727 71),(R (R Z2168 u105 105) u122 122),Z3380,(R u71 Z727 71)⟩,⟨Z1105,Z2396,Z3780,Z1105⟩,⟨(R u32 Z1544 32),Z2736,Z4045,(R u32 Z1544 32)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R u70 Z1941 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R u50 (R u26 Z863 26) 50),Z2258,Z3550,(R u50 (R u26 Z863 26) 50)⟩,⟨Z1163,(R Z2432 u112 112),Z3826,Z1163⟩,⟨(R u50 Z1705 50),(R u50 Z2771 50),Z4118,(R u50 Z1705 50)⟩⟩,⟨⟨Z580,(R u71 Z1999 71),(R (R (R Z3258 u119 119) u123 123) u125 125),Z580⟩,⟨Z952,Z2304,Z3635,Z952⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3862,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,⟨(R u97 Z1774 97),Z2810,Z4138,(R u97 Z1774 97)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1837,Z2899,Z4166⟩,⟨(R u7 Z694 7),Z2117,Z3333,(R u7 Z694 7)⟩,⟨(R u6 Z1063 6),Z2362,Z3733,(R u6 Z1063 6)⟩,⟨(R u32 (R u26 Z1494 26) 32),(R Z2695 u114 114),Z4027,(R u32 (R u26 Z1494 26) 32)⟩⟩,⟨⟨(R u26 Z440 26),(R Z1902 u69 69),Z3095,(R u26 Z440 26)⟩,⟨Z735,(R (R Z2193 u44 44) u59 59),Z3388,Z735⟩,⟨(R u7 Z1120 7),(R Z2404 u48 48),Z3786,(R u7 Z1120 7)⟩,⟨(R u93 Z1576 93),(R (R Z2751 u113 113) u125 125),Z4103,(R u93 Z1576 93)⟩⟩,⟨⟨Z529,(R u70 Z1949 70),Z3200,Z529⟩,⟨(R u27 Z900 27),Z2265,Z3568,(R u27 Z900 27)⟩,⟨(R Z1186 u8 8),(R u57 (R u50 Z2497 50) 57),Z3830,(R Z1186 u8 8)⟩,⟨(R u97 Z1720 97),Z2783,Z4122,(R u97 Z1720 97)⟩⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z2023,Z3291,(R (R Z628 u69 69) u73 73)⟩,⟨Z987,(R (R Z2323 u105 105) u125 125),Z3663,Z987⟩,⟨(R (R (R Z1422 u90 90) u91 91) u96 96),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3873,(R (R (R Z1422 u90 90) u91 91) u96 96)⟩,⟨Z1780,Z2814,(R (R Z4144 u48 48) u112 112),Z1780⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1848,(R Z2907 u119 119),(R u71 Z311 71)⟩,⟨(R u7 Z703 7),(R (R Z2140 u44 44) u58 58),Z3341,(R u7 Z703 7)⟩,⟨(R u6 Z1077 6),Z2374,Z3749,(R u6 Z1077 6)⟩,⟨(R u93 Z1516 93),Z2700,Z4036,(R u93 Z1516 93)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R u6 Z1915 6),(R (R Z3099 u122 122) u123 123),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z2217 u105 105) u123 123),Z3500,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1130 7),Z2421,Z3803,(R u7 Z1130 7)⟩,⟨(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2755,Z4109,(R (R u32 (R Z1610 u28 28) 32) u64 64)⟩⟩,⟨⟨Z568,Z1958,(R (R Z3209 u122 122) u125 125),Z568⟩,⟨Z911,(R Z2275 u112 112),Z3574,Z911⟩,⟨Z1202,(R u50 Z2548 50),Z3839,Z1202⟩,⟨(R (R Z1745 u66 66) u114 114),Z2794,Z4127,(R (R Z1745 u66 66) u114 114)⟩⟩,⟨⟨(R u6 Z650 6),Z2043,(R (R Z3313 u96 96) u112 112),(R u6 Z650 6)⟩,⟨Z998,(R (R Z2328 u105 105) u125 125),Z3696,Z998⟩,⟨(R u93 Z1456 93),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3877,(R u93 Z1456 93)⟩,⟨Z1789,Z2820,Z4154,Z1789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
