import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2462923 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15704342545) (lf 548883) (lf 548883)) (lf 7449468967) (lf 1712209) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 131953878499386) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015777091763) (lf 119311441666201) (lf 3178761)) (node (lf 6241394717) (lf 1135011022429847708) (lf 17248788641) (lf 3277117)) (node (lf 11745435815) (lf 1646665) (lf 1071985919098699946) (lf 3539315))) (node (node (node (lf 109961364504713) (lf 119856968712216) (lf 109961364504713) (lf 109961364504713)) (lf 7583703081) (lf 6107619411) (lf 136904835801273)) (node (node (lf 100615985504407) (lf 128657088397396) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280873) (lf 51133398212635) (lf 3195157)) (node (lf 2214846487) (lf 140200551833759) (lf 1892579) (lf 3244363)) (node (lf 1333091880732508168) (lf 8560262142083443769540) (lf 1024045) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 131952670539816) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550840499) (lf 12544200348022960848916) (lf 17181958382)) (node (node (lf 101715094462613) (lf 138553095848026) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 51133398294605) (lf 3227941)) (node (lf 1318945) (lf 1613893) (lf 131407277777095) (lf 3359067)) (node (lf 1342104577880981547) (lf 119860593524939) (lf 132507192058063) (lf 16643981317))) (node (node (node (lf 1712273) (lf 109963377180726) (lf 1712273) (lf 1712273)) (lf 103916265447573) (lf 1540278906820018198) (lf 1157564759124410608)) (node (node (lf 50031738707987) (lf 17047715964) (lf 50031738707987) (lf 50031738707987)) (lf 8389107765) (lf 139103053766861) (lf 3277107)) (node (lf 3557105701) (lf 56629748359235) (lf 132506789159081) (lf 3457383)) (node (lf 368677) (lf 1695823) (lf 1974385) (lf 2080775)))) (node (node (node (node (lf 303109) (lf 16643981329) (lf 303109) (lf 303109)) (lf 11745452199) (lf 12396716465226540220432) (lf 1728691)) (node (node (lf 117110136348821) (lf 116561655005256) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552530086) (lf 14564368537) (lf 3244301)) (node (lf 10805813403) (lf 4228341807) (lf 140752254075040) (lf 3375425)) (node (lf 127005338443943) (lf 1477224663142154248) (lf 7584178221) (lf 3424633))) (node (node (node (lf 1286289) (lf 136349643374616) (lf 1286289) (lf 1286289)) (lf 797232803100295312) (lf 6107586579) (lf 136904768684216)) (node (node (lf 100066162573463) (lf 17047388244) (lf 100066162573463) (lf 100066162573463)) (lf 1116994424628740264) (lf 12765570287955625000986) (lf 3277079)) (node (lf 6375596059) (lf 4228358193) (lf 6644342821) (lf 3342673)) (node (lf 101716705222821) (lf 8560262142083443753096) (lf 62129856897103) (lf 10200743941))) (node (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 1532083) (lf 121510330671253) (lf 140754603065534)) (node (node (lf 101715631349909) (lf 136354877866086) (lf 101715631349909) (lf 101715631349909)) (lf 846779546229620890) (lf 68725718605853) (lf 3309863)) (node (lf 10805829785) (lf 46734412161093) (lf 1071984270166999206) (lf 3162463)) (node (lf 129205167038635) (lf 630859) (lf 140203773485287) (lf 11274616839))) (node (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 828761849185206420) (lf 118761685926038) (lf 3219847)) (node (lf 120409073885339) (lf 68723570810909) (lf 14832803997) (lf 3473717)) (node (lf 12148088997) (lf 47834057990211) (lf 1080992019110232232) (lf 3162479)) (node (lf 12684992683) (lf 6375989323) (lf 141303419363561) (lf 12215001142)))) (node (node (node (node (lf 319495) (lf 2080785) (lf 319495) (lf 319495)) (lf 16040452263) (lf 16174948557) (lf 3080313)) (node (node (lf 1237015) (lf 128656283091016) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 16711885001) (lf 3162383)) (node (lf 10805813397) (lf 34638576148511) (lf 1859683) (lf 3547567)) (node (lf 15503646887) (lf 128107132035271) (lf 8389484621) (lf 3539321))) (node (node (node (lf 1679517) (lf 100066832859176) (lf 1679517) (lf 1679517)) (lf 3691421747) (lf 119861130461395) (lf 208915598639164)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 121510733439131) (lf 3522841)) (node (lf 86441664369572614550798358) (lf 175926021685296) (lf 56631493189671) (lf 3473749)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 13503521126143666798638) (lf 12482723845))) (node (node (node (lf 1187857) (lf 119858847760436) (lf 1187857) (lf 1187857)) (lf 29140480991253) (lf 972894631594852500) (lf 17249067261)) (node (node (lf 6789122479188201341064) (lf 136355146301546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124077) (lf 12839492372788972978204) (lf 3506473)) (node (lf 1400997) (lf 97926090784102505085681668) (lf 136905372803303) (lf 3514795)) (node (lf 15772115115) (lf 630853) (lf 140203773485231) (lf 14227767303))) (node (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 34638307680279) (lf 14564384981) (lf 3326211)) (node (lf 119859250954395) (lf 139100906021045) (lf 139103053717661) (lf 3408183)) (node (lf 1368103) (lf 118211393167559) (lf 7449960491) (lf 3342703)) (node (lf 846773498580123812) (lf 100949364644900102929465414) (lf 1153054011731804368) (lf 13422960712)))) (node (node (node (node (lf 79790579942186610048679940) (lf 102264782405656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719401) (lf 5839167571) (lf 3080313)) (node (node (lf 47832447000599) (lf 17047289928) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 9150562459341049888920) (lf 3293455)) (node (lf 14832345237) (lf 140200551866551) (lf 7181492323) (lf 3408201)) (node (lf 26940786663461) (lf 114912455598217) (lf 925741) (lf 3391869))) (node (node (node (lf 385041) (lf 117659019165736) (lf 385041) (lf 385041)) (lf 3691405331) (lf 51132995510293) (lf 140754468700348)) (node (node (lf 1261025489527685140) (lf 126458467762266) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11584825526706189451290) (lf 120960977617050) (lf 3178785)) (node (lf 10671579287) (lf 4765294659) (lf 1612345298024710182) (lf 3408215)) (node (lf 8560118009301034107016) (lf 120410416455883) (lf 140203907735787) (lf 14630469637))) (node (node (node (lf 663569) (lf 136351522422836) (lf 663569) (lf 663569)) (lf 1387137825643986964) (lf 52232641470535) (lf 141304224751857)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 14832853149) (lf 3260715)) (node (lf 1859751) (lf 14228750533) (lf 136904835915945) (lf 3457381)) (node (lf 3020251173) (lf 14027432133) (lf 9372026984762366017710) (lf 15704342535))) (node (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036711958) (lf 14564384969) (lf 3482023)) (node (lf 4093878299) (lf 139100905971869) (lf 1576312102422429726) (lf 3522871)) (node (lf 56628540203047) (lf 117661570236615) (lf 130857656139978) (lf 3391859)) (node (lf 7449485359) (lf 13893198023) (lf 9445818464106941382832) (lf 14362484822))))) (node (node (node (node (node (lf 1161964988953313284) (lf 15704662122) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 7449600047) (lf 62127843434569) (lf 203416228479026)) (node (node (lf 83418980840616371454885892) (lf 136351925076026) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015777091751) (lf 136903762043033) (lf 3227913)) (node (lf 4093878293) (lf 1135011022027194524) (lf 14564335777) (lf 3162431)) (node (lf 12282306727) (lf 40136939708425) (lf 925803) (lf 3252619))) (node (node (node (lf 109962438246537) (lf 126454038577176) (lf 109962438246537) (lf 109962438246537)) (lf 91882494582086001678942224) (lf 5839151171) (lf 140754200363224)) (node (node (lf 118208171548823) (lf 131955623329876) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280857) (lf 52232909905947) (lf 3227925)) (node (lf 4228128799) (lf 860289795624386718) (lf 1925347) (lf 3342667)) (node (lf 1333091880732491784) (lf 7969930299079227113608) (lf 13429788193594112835628) (lf 57349))) (node (node (node (lf 1302673) (lf 138549740404776) (lf 1302673) (lf 1302673)) (lf 1482931) (lf 1531274456545656852) (lf 140754603065534)) (node (node (lf 119307280507029) (lf 17047437402) (lf 119307280507029) (lf 119307280507029)) (lf 105015911211163) (lf 68725718605909) (lf 3162407)) (node (lf 2214846489) (lf 46734143692867) (lf 131407277777063) (lf 3391835)) (node (lf 1342130966160048171) (lf 128656686547147) (lf 132507192058031) (lf 16912449541))) (node (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 1540282755446259734) (lf 3162371)) (node (lf 10404224882845128286226) (lf 8389107757) (lf 139103053766813) (lf 3375413)) (node (lf 3557138469) (lf 47834058006599) (lf 136904835670185) (lf 3539303)) (node (lf 499757) (lf 5436465223) (lf 7584211025) (lf 10201735192)))) (node (node (node (node (lf 565253) (lf 16644186232) (lf 565253) (lf 565253)) (lf 12819226795) (lf 14027448521) (lf 15168323762)) (node (node (lf 98966516727957) (lf 117661166649416) (lf 98966516727957) (lf 98966516727957)) (lf 855785096552530070) (lf 136903762026697) (lf 3260685)) (node (lf 10537361557) (lf 4228341791) (lf 140752254009504) (lf 3408193)) (node (lf 127005875314855) (lf 1477224663142137864) (lf 1024107) (lf 3449251))) (node (node (node (lf 1417361) (lf 138548666662936) (lf 1417361) (lf 1417361)) (lf 1080961229026328720) (lf 14430150867) (lf 1153058409375531192)) (node (node (lf 117658348617879) (lf 119861129461846) (lf 117658348617879) (lf 117658348617879)) (lf 1116994424628641944) (lf 12765561280206010400794) (lf 3408153)) (node (lf 4228112407) (lf 4228259873) (lf 565285) (lf 3375445)) (node (lf 128104984289445) (lf 1663051) (lf 62129856897071) (lf 11274616837))) (node (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 990910679573217476) (lf 17114710206)) (node (node (lf 119307817394325) (lf 138553901154406) (lf 119307817394325) (lf 119307817394325)) (lf 855786745484361882) (lf 68725718556749) (lf 3375401)) (node (lf 10805813401) (lf 5167980613) (lf 1044962122311188646) (lf 3277151)) (node (lf 12550791339) (lf 5436448837) (lf 131407411994831) (lf 12214255623))) (node (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 846776247694688404) (lf 972895731106496662) (lf 3227907)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 16980353229) (lf 3506485)) (node (lf 12148121765) (lf 56630151012419) (lf 1117020816129196200) (lf 3211631)) (node (lf 11879686309) (lf 6375989319) (lf 132507192074449) (lf 12482723857)))) (node (node (node (node (lf 581639) (lf 2080913) (lf 581639) (lf 581639)) (lf 16040583343) (lf 16174948553) (lf 3080313)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 14564270233) (lf 3211535)) (node (lf 12684894365) (lf 11732412989545260630046) (lf 843875) (lf 3391811)) (node (lf 127005875364007) (lf 128107668906183) (lf 8389484589) (lf 3187075))) (node (node (node (lf 1679533) (lf 102265856147496) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 1744981) (lf 141304224522429)) (node (node (lf 18143619768341) (lf 136353804124246) (lf 18143619768341) (lf 18143619768341)) (lf 94902964506261946789871642) (lf 121510733373595) (lf 3162395)) (node (lf 10805829787) (lf 175926021685280) (lf 61029808136231) (lf 3490133)) (node (lf 8560081976655523119240) (lf 12175256455500821782594) (lf 13503521126143398363182) (lf 13422362629))) (node (node (node (lf 139273) (lf 126455917625396) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 990909030104334484) (lf 141304358969585)) (node (node (lf 7969714099905612644488) (lf 138554169589866) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124061) (lf 14832853205) (lf 3522857)) (node (lf 1859749) (lf 117111747322053) (lf 132506789404873) (lf 3375461)) (node (lf 1053944579064430763) (lf 761933) (lf 140203773452495) (lf 14362001415))) (node (node (node (lf 46730922074131) (lf 17047142454) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 119311441764553) (lf 3350935)) (node (lf 1286173) (lf 139100906021037) (lf 9298154428528259072156) (lf 3424567)) (node (lf 30239724216359) (lf 127007486189767) (lf 13355938164155175485482) (lf 3457393)) (node (lf 3288719403) (lf 14027448523) (lf 1153054011731804336) (lf 14227767313)))) (node (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7583703087) (lf 6107603027) (lf 141303956185305)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 1794139) (lf 3326223)) (node (lf 14832607389) (lf 140200551866543) (lf 6913024067) (lf 3457353)) (node (lf 22542605918217) (lf 128107668906181) (lf 8389533773) (lf 3416479))) (node (node (node (lf 647185) (lf 119858042454056) (lf 647185) (lf 647185)) (lf 3959840787) (lf 1531274456545771588) (lf 140754468700348)) (node (node (lf 1261021641035644936) (lf 128657491050586) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834533905444192282) (lf 120960977551514) (lf 3211553)) (node (lf 12819095707) (lf 5033730115) (lf 1612349146650951718) (lf 3473751)) (node (lf 1400875) (lf 129206509478091) (lf 132507192090831) (lf 15435874309))) (node (node (node (lf 1187977) (lf 138550545711156) (lf 1187977) (lf 1187977)) (lf 1387141674136010772) (lf 47834326425623) (lf 17249050873)) (node (node (lf 1269787) (lf 17047617648) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 121510733455565) (lf 3309867)) (node (lf 1017911383730471076) (lf 116561924391109) (lf 128108608430249) (lf 3539301)) (node (lf 368683) (lf 14832771277) (lf 8855513644349823500462) (lf 16107044871))) (node (node (node (lf 46732801155093) (lf 119859250413626) (lf 46732801155093) (lf 46732801155093)) (lf 1396146124410372118) (lf 16711885015) (lf 3514795)) (node (lf 6241361947) (lf 851282596235411612) (lf 1576312102153994270) (lf 3359035)) (node (lf 10846928735012546469894) (lf 126457663258823) (lf 130857656139946) (lf 3424627)) (node (lf 3154468903) (lf 16040714443) (lf 1153054011328954544) (lf 14630920282))))) (node (node (node (node (node (lf 73733) (lf 16107044881) (lf 73733) (lf 73733)) (lf 11879702699) (lf 62127843418185) (lf 1859795)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 14564368585) (lf 3178765)) (node (lf 6241361941) (lf 1564735) (lf 140752254075088) (lf 3309887)) (node (lf 15503532199) (lf 1477224663142154308) (lf 8389533803) (lf 3375481))) (node (node (node (lf 368669) (lf 128653061865496) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 5839151123) (lf 140754200363192)) (node (node (lf 118209782161559) (lf 136353669906516) (lf 118209782161559) (lf 118209782161559)) (lf 136901614182553) (lf 50033349713947) (lf 3277077)) (node (lf 6375612447) (lf 1144019321196232862) (lf 811077) (lf 3408207)) (node (lf 101716705222823) (lf 8560226109437932765320) (lf 1957999) (lf 139269))) (node (node (node (lf 1433745) (lf 17047027752) (lf 1433745) (lf 1433745)) (lf 12550856883) (lf 121510330785941) (lf 17181958334)) (node (node (lf 101715631349911) (lf 128658296356966) (lf 101715631349911) (lf 101715631349911)) (lf 855787295844221098) (lf 51133398294557) (lf 3211559)) (node (lf 2214830105) (lf 4899512387) (lf 128108608413863) (lf 3277149)) (node (lf 12550774955) (lf 128657491869899) (lf 140203907735759) (lf 2080773))) (node (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 846777897163571364) (lf 119311441748167) (lf 3187075)) (node (lf 10404368998033204142098) (lf 8389107741) (lf 14832804045) (lf 3391797)) (node (lf 10773132750418941878276) (lf 56630151028807) (lf 1117024664621465800) (lf 3391851)) (node (lf 11879686315) (lf 6376005711) (lf 7584210993) (lf 11275477032)))) (node (node (node (node (lf 73735) (lf 16912449553) (lf 73735) (lf 73735)) (lf 16040452267) (lf 16174948559) (lf 2039929)) (node (node (lf 116558702772373) (lf 119860189937736) (lf 116558702772373) (lf 116558702772373)) (lf 828762948696850582) (lf 119311307448473) (lf 3293453)) (node (lf 12684861595) (lf 4228309039) (lf 140751985574048) (lf 3440961)) (node (lf 12282355879) (lf 128106595147973) (lf 876621) (lf 3473785))) (node (node (node (lf 1679505) (lf 17046896664) (lf 1679505) (lf 1679505)) (lf 1080961229026295952) (lf 14698586323) (lf 2072701)) (node (node (lf 117659959230615) (lf 126458199326806) (lf 117659959230615) (lf 117659959230615)) (lf 1116994424494424216) (lf 12765570287405265141786) (lf 3473689)) (node (lf 6375596055) (lf 4094042145) (lf 195719646969892) (lf 3391829)) (node (lf 128105521160357) (lf 58829979623499) (lf 61030076833871) (lf 12080021509))) (node (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 33538661834789) (lf 8117540287063797563540) (lf 141304359002361)) (node (node (lf 119309428007061) (lf 17047535718) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 68725718556701) (lf 3408169)) (node (lf 725166411895472272) (lf 5704851525) (lf 1071984270166769830) (lf 3318163)) (node (lf 15772016811) (lf 6241787981) (lf 131407411994799) (lf 12482723847))) (node (node (node (lf 82814444134824463330082835) (lf 131953610063926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163456660) (lf 118761685827734) (lf 3260675)) (node (lf 102265185861787) (lf 103916399665325) (lf 16980353181) (lf 3522869)) (node (lf 99517413531813) (lf 56630687883331) (lf 1117024664621220008) (lf 3285391)) (node (lf 12685025453) (lf 7449731143) (lf 141303419314385) (lf 12483436602)))) (node (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 3080313)) (node (node (lf 30238650343447) (lf 136352864600136) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 16711884953) (lf 3244303)) (node (lf 14832378013) (lf 105015911309487) (lf 876643) (lf 3490115)) (node (lf 1035927981531660455) (lf 119310502125705) (lf 1024113) (lf 3219847))) (node (node (node (lf 112161730035856) (lf 109962437656616) (lf 112161730035856) (lf 112161730035856)) (lf 3557187603) (lf 51132995624981) (lf 17181941980)) (node (node (lf 18143619768329) (lf 138552827412566) (lf 18143619768329) (lf 18143619768329)) (lf 11584834534455804051498) (lf 120410684874907) (lf 3277083)) (node (lf 10805829783) (lf 175926021586976) (lf 1612349146651181126) (lf 3539285)) (node (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 13503516619794991923246) (lf 14227767301))) (node (node (node (lf 270353) (lf 128654940913716) (lf 270353) (lf 270353)) (lf 1387141674136125476) (lf 990910679573102740) (lf 17249067257)) (node (node (lf 7969822186296669536392) (lf 17047568490) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107771) (lf 14832853197) (lf 3162411)) (node (lf 1400999) (lf 13691846853) (lf 132506789404841) (lf 3391845)) (node (lf 1417261) (lf 13758980293) (lf 140203773452463) (lf 14630469639))) (node (node (node (lf 46732801122323) (lf 109963645616186) (lf 46732801122323) (lf 46732801122323)) (lf 34638307581975) (lf 136903762043093) (lf 3416479)) (node (lf 2214830107) (lf 139100906021021) (lf 52232909938767) (lf 3473719)) (node (lf 56628003282983) (lf 127008023060679) (lf 131407411962059) (lf 3482023)) (node (lf 3288719399) (lf 14027448519) (lf 1085498367650955440) (lf 14228267092)))) (node (node (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 3288703017) (lf 5704933443) (lf 141303956185273)) (node (node (lf 47832447049751) (lf 119860995244116) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 52233044189211) (lf 3358995)) (node (lf 1302559) (lf 140200551866527) (lf 7181459523) (lf 3490121)) (node (lf 1333091880732508196) (lf 128107668971721) (lf 8389533741) (lf 3441021))) (node (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (lf 11289668611578937106450) (lf 1531274456545771540) (lf 16980345020)) (node (node (lf 1261025489527685128) (lf 131956025983066) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559963) (lf 120410617757850) (lf 3277089)) (node (lf 12819095703) (lf 5033746499) (lf 13208364209366475784230) (lf 3490135)) (node (lf 58827831877675) (lf 129207314784459) (lf 132507192090799) (lf 15704342533))) (node (node (node (lf 1319057) (lf 17047126068) (lf 1319057) (lf 1319057)) (lf 103916265447603) (lf 1540282755446358086) (lf 17249050865)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 4094074925) (lf 139103053766869) (lf 3244337)) (node (lf 1351717) (lf 1630279) (lf 136905372803273) (lf 3359079)) (node (lf 3288703013) (lf 14832738501) (lf 9372026984762097385646) (lf 16643981319))) (node (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036613654) (lf 14564384921) (lf 3547567)) (node (lf 2214830101) (lf 1135011022429913260) (lf 14832836817) (lf 3391803)) (node (lf 10847144907794660253702) (lf 126458200129735) (lf 130857655943338) (lf 3473779)) (node (lf 4228243499) (lf 16040714439) (lf 811091) (lf 15435874321))))) (node (node (node (node (node (lf 172037) (lf 16107315312) (lf 172037) (lf 172037)) (lf 12819243183) (lf 12396576851988690042896) (lf 1859763)) (node (node (lf 117110136316053) (lf 17047175226) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 16711885013) (lf 3195149)) (node (lf 6241624093) (lf 4228341815) (lf 120960776274080) (lf 3350935)) (node (lf 100617059377319) (lf 1477220814650114056) (lf 7584178253) (lf 3408249))) (node (node (node (lf 9887797121271134814212) (lf 131951596797976) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030833321) (lf 6107586627) (lf 140754200232120)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 833265998702641304) (lf 12765570287955625001034) (lf 3162391)) (node (lf 2080595991) (lf 1144019320927797406) (lf 811045) (lf 3211601)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 62129856929895) (lf 1187845))) (node (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (lf 1499315) (lf 121510599237781) (lf 140754603065534)) (node (node (lf 88520954912905) (lf 131956831289446) (lf 88520954912905) (lf 88520954912905)) (lf 855787295844221082) (lf 68725718605901) (lf 3227943)) (node (lf 10625473221738958618640) (lf 5704818755) (lf 1071984270166999238) (lf 3342685)) (node (lf 15772000427) (lf 1679437) (lf 140203907735727) (lf 1187847))) (node (node (node (lf 3422724115) (lf 119858981978166) (lf 3422724115) (lf 3422724115)) (lf 846777897163571348) (lf 118761685926086) (lf 3195139)) (node (lf 120407194837147) (lf 68723570810925) (lf 16980353237) (lf 3424565)) (node (lf 11611218085) (lf 56630687899719) (lf 1117024664621465768) (lf 3342701)) (node (lf 11611234469) (lf 5302214727) (lf 1657386792661942320) (lf 12080783412)))) (node (node (node (node (lf 188423) (lf 16912621692) (lf 188423) (lf 188423)) (lf 12819226791) (lf 14027432137) (lf 3080313)) (node (node (lf 116560313417877) (lf 126457259802696) (lf 116560313417877) (lf 116560313417877)) (lf 855785096552431766) (lf 136903762026649) (lf 3326221)) (node (lf 14832345243) (lf 4228309023) (lf 1153042465383121056) (lf 3522881)) (node (lf 15503581351) (lf 110514274869385) (lf 876589) (lf 3506553))) (node (node (node (lf 1417373) (lf 98967321215016) (lf 1417373) (lf 1417373)) (lf 1466419) (lf 14698602707) (lf 8389369917)) (node (node (lf 117659959279767) (lf 128657222615126) (lf 117659959279767) (lf 117659959279767)) (lf 1531963) (lf 121510733439179) (lf 3490073)) (node (lf 6375858207) (lf 1441185969645944864) (lf 1892455) (lf 3424597)) (node (lf 101716705222793) (lf 50033081278531) (lf 61030076833839) (lf 12214255621))) (node (node (node (lf 113261375897744) (lf 117659824472116) (lf 113261375897744) (lf 113261375897744)) (lf 33538661834773) (lf 990910679573217428) (lf 141304359002353)) (node (node (lf 101715631349897) (lf 131957099724906) (lf 101715631349897) (lf 101715631349897)) (lf 4094124085) (lf 12839352759550854397980) (lf 3457321)) (node (lf 1368229) (lf 5704884293) (lf 1071983720075411622) (lf 3342687)) (node (lf 129205167055019) (lf 663629) (lf 140203773485263) (lf 13422362631))) (node (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 118211594469526) (lf 3293443)) (node (lf 119857371906203) (lf 103916399665309) (lf 139103053717709) (lf 3359031)) (node (lf 98967590600869) (lf 56630687948871) (lf 1925227) (lf 3309935)) (node (lf 12684992677) (lf 7449862223) (lf 141303419314353) (lf 13422362641)))) (node (node (node (node (lf 40134926082057) (lf 100065759117336) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 1728595) (lf 3080313)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 136903761928345) (lf 3260687)) (node (lf 12684861589) (lf 105015911309471) (lf 811075) (lf 3227973)) (node (lf 1384489) (lf 128107132035269) (lf 925773) (lf 3375485))) (node (node (node (lf 253969) (lf 116559507521576) (lf 253969) (lf 253969)) (lf 3959873587) (lf 46734814781461) (lf 17181941948)) (node (node (lf 18143619751945) (lf 17047404630) (lf 18143619751945) (lf 18143619751945)) (lf 11584834534455804051482) (lf 120960977617098) (lf 3522847)) (node (lf 12819112095) (lf 175925887369248) (lf 1612349146651181094) (lf 3359063)) (node (lf 8560118009301034123400) (lf 12175328519692063703115) (lf 132507192090855) (lf 14362001413))) (node (node (node (lf 401425) (lf 131953475846196) (lf 401425) (lf 401425)) (lf 1387141674136125460) (lf 1761367) (lf 17249067249)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 16980353243) (lf 3244331)) (node (lf 1466535) (lf 14228717765) (lf 136904835915977) (lf 3424613)) (node (lf 3288703019) (lf 14832738507) (lf 9372026984762366017742) (lf 15435874311))) (node (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036711974) (lf 119311441764505) (lf 3449251)) (node (lf 1946378261) (lf 139100905971885) (lf 52232909938719) (lf 3506487)) (node (lf 56628540153895) (lf 127008023109831) (lf 131407411765419) (lf 3359091)) (node (lf 4228259887) (lf 16040730831) (lf 1153054011731607728) (lf 14362001425)))) (node (node (node (node (lf 92369178460297) (lf 117657945423896) (lf 92369178460297) (lf 92369178460297)) (lf 7583703085) (lf 5704933395) (lf 141303956054201)) (node (node (lf 84023517438318590189256710) (lf 126458065109076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973658265) (lf 51133398278171) (lf 3178773)) (node (lf 2214846491) (lf 140200551833775) (lf 15772475619) (lf 3162443)) (node (lf 1333088032240467976) (lf 128107132035209) (lf 1024077) (lf 3539325))) (node (node (node (lf 647215) (lf 128654135607336) (lf 647215) (lf 647215)) (lf 12282405043) (lf 1531270608053633044) (lf 141304358887615)) (node (node (lf 1261025489527668744) (lf 136354072559706) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399648923) (lf 1810525) (lf 3178789)) (node (lf 855771900802187414) (lf 97322144410151951708749891) (lf 128108608643271) (lf 3539287)) (node (lf 58827831894059) (lf 129207314800843) (lf 140203907735783) (lf 16107044869))) (node (node (node (lf 1450129) (lf 102266795671606) (lf 1450129) (lf 1450129)) (lf 103916265447589) (lf 1540282755446358038) (lf 17249018097)) (node (node (lf 50031738740763) (lf 17047683192) (lf 50031738740763) (lf 50031738740763)) (lf 4094074909) (lf 121510733455517) (lf 3260721)) (node (lf 3020234789) (lf 47833655337027) (lf 136905372803241) (lf 3408231)) (node (lf 401453) (lf 990906280989769924) (lf 9372022478413690945710) (lf 16912449543))) (node (node (node (lf 83417800140907063963435012) (lf 128655343566906) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3383707)) (node (lf 4093911069) (lf 1135011022429913244) (lf 17248788697) (lf 3440955)) (node (lf 10847144912193109417990) (lf 126458200178887) (lf 129207784521898) (lf 3506547)) (node (lf 4228243495) (lf 1071971074416656582) (lf 811059) (lf 15436226662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e12471c1850a95 0x180c30887770f42 0x239e33b879c91cb 0x1a4a474c6930081) (w 0xc02086670f2a 0x119a476c17911d7 0xefc25b48ef86ea 0x23ce3c2860e91e3)) (q (w 0x23de39b88f58cfe 0x1e1447cc7a10ddd 0x198c3c9868491f7 0x23fe00188fd804e) (w 0x198c001490180fa 0x24162d385369207 0x1a1e01386690d0d 0x138401a49078d26))) (q (q (w 0xc0b188fc9213 0x243633f872a9217 0x243e33a872d0879 0x95a488c51f0c15) (w 0x1cda489c6750dca 0x26413c490d921a 0x245e33c8758922b 0x1d8248cc31d0c95)) (q (w 0x247637a891b8eea 0x247e04e809b11d9 0x1d54490c79b0f0d 0x171432786409247) (w 0x182415f84b8924b 0x1d743d086ca857f 0x249e32986408d97 0x152a494c213009d)))) (q (q (q (w 0x1602495c1850ab2 0xff4027492d83a2 0xff4494492f8baa 0x10ac23a84689253) (w 0x24ce1eb86349263 0x195449ac4950c4d 0x24e61a6852c926f 0x1b8c49dc7a10eb9)) (q (w 0x8c40bb82590a72 0x8cc16c8254927b 0x1ad43b686d8927f 0xe1c1f1838a8db3) (w 0x250e32f86229283 0xa5c14649458aa2 0x144a04947847e 0x248437249418016))) (q (q (w 0x11724a4c6151243 0x252e21084f506de 0xdbc22e83ef0a69 0x19e43c68618929b) (w 0x1c724a8c71b129f 0x1d5429649538cf6 0x253e4a786ce92ab 0x1bea4abc22f0c05)) (q (w 0x1e0c36346fb8cfe 0x1040bf86950d8f 0x1e320bfc7a50f46 0x14b23d1c71b0eea) (w 0xd9429a47a58a26 0x248e491861492b3 0x24ec3c2495b8a5a 0x245c374495d8a6a))))) (q (q (q (q (w 0x144c12c852d12bf 0x258e150862892c3 0x1baa4b2c79b0e59 0x25a639989678ea2) (w 0x10fc3ac87750e61 0x255633a895492d7 0x10fc4b6c67b0e65 0x8fc149828c92df)) (q (w 0x1e6c372825892e3 0x184a4b9c6150f0e 0x25de33a89758f0e 0x19f437649798e5a) (w 0x25ee26984b88ddb 0xa1e11f8293050d 0x25ea4bec94904a9 0x23d4377497b885a))) (q (q (w 0x253e4a7819e92ff 0x26063d58009000a 0x260e215847108d1 0x1b8a4c2c6750ebd) (w 0x2554366498791f2 0x188c1c8837a92ab 0x1954286846d07ea 0x1e6c3cc498988f6)) (q (w 0x18c44c6c7871317 0x16fc321498f8c32 0x260614989809323 0x180c37187a10eed) (w 0x265633c86ce9327 0x10fa4cbc2d50c61 0x62c3dd49998832 0x67c1c387ab06ce)))) (q (q (q (w 0x1cb433a86cd0e32 0x1ed43d98419087e 0xa5c31384870922 0x240038005128e) (w 0x1c4cc499b8016 0xbc4163499d8016 0x26862b18962933f 0x268e33b87890c21)) (q (w 0x1e2c38649a58e1a 0x1e4c35949a78f12 0x26a633b87888d67 0x26ae37787a10e11) (w 0x11b24d6c3530895 0x157431149af86ea 0x26ce3a886ae9363 0x1c643aac79b0ea9))) (q (q (w 0x26de1ae8386936b 0x10fc4dcc41708d1 0x26f63cd86e49377 0xa5c31349bf8e16) (w 0x270e2a886229383 0x13a4e2c6550f89 0x62c4b849c7841e 0x27261ba854692e3)) (q (w 0x68a4e5c5d30c81 0x1eec110851312aa 0x15742ab87ab0f7e 0x1431386230536) (w 0x266a4aac00b0012 0x15224cdc94702e2 0x144c29c49cd8316 0x14d24e8c367139f)))))) (q (q (q (q (q (w 0x239c39749d38a26 0x2c00487a491cf 0x1b4e33e86d293ab 0x23cc33f875d139d) (w 0x2c00389ba91e7 0x275e14b86289377 0x24a42a081371311 0x11b431186450c82)) (q (w 0x1edc04887c50f4e 0x180421f49d9938a 0x1edc23d89d893b7 0x27764ea87ba93b3) (w 0x5fa4efc42f08d1 0x67c0d1821906ce 0x1ecc3d58941070e 0x2431389550536))) (q (q (w 0x1c6c36787af0016 0x1c05f86ad0cf2 0x1d644ea417f800a 0x1ba42a886790f76) (w 0xcb4110825b0f7e 0x1ed2196c009000e 0x143c25f84e70886 0xe2c17084010f86)) (q (w 0x1b94396871d04b6 0x1b3436886750cf6 0x1ecc3d5832d0346 0x189c31189550536) (w 0x2c0048007000a 0x5fc0a089c10f5a 0x18dc3e1417f8f5e 0x1bac12d82cd05c2)))) (q (q (q (w 0x1eb44ce87330cf6 0x1c24387b51336 0x2444e2817f0012 0x276404c87af012e) (w 0x260c4dd87b482ff 0x104339869a865b 0x1a6e4db846e8ce7 0x2602356c7930e91)) (q (w 0x1b46148828b02e2 0x11e420b869b0f65 0x1cb438d832d087e 0x1e1c3c686750cf2) (w 0x2c00380050c22 0x11ba196c9830f6a 0x244196469b882e 0xcb60bf87c10f6e))) (q (q (w 0x24003823112e5 0x1b4611f86d08e3b 0x1f0c3a4c5950f7d 0x14d23d5c6510cae) (w 0x250628c87bb86ce 0x12fc27389970f85 0x1eac32083f70a16 0xc6418f87b1009e)) (q (w 0x18da3d5c7a70642 0xb3417087c30ca2 0x1eac36887ad04b6 0x267405f87b50282) (w 0x1b9439687990d5e 0x1e1c3c786750cf6 0x2400380050c26 0x5fc3e080910f8a))))) (q (q (q (q (w 0x5fe19680990f5e 0x24d2196c2210345 0x1e8439b46d18546 0x14e4365819e8f57) (w 0x24d62dc89268d97 0x1eda4aac1710519 0x1d642964973933a 0x18924c0c7310cf2)) (q (w 0xa8c313499b8546 0x14440b88548936f 0x27162c587bc9377 0x11b24eac1910519) (w 0x25441c349d986e2 0x27863ba871a92a3 0xa324f1c979087d 0x17f449c49e58306))) (q (q (w 0x27a61b9854693cf 0x19224f5c4930a19 0x138c48446498b8e 0x12dc27180ec9213) (w 0x17ea4f6c42f097a 0x11ec28649ef80c2 0x27c602e80610ff2 0x222a4f9c3dd06b1)) (q (w 0xf024fac49108f6 0x63c2a449f79266 0x62c0db49f98b86 0x27f621684b893f7) (w 0xbf617f802f05f9 0x1c7a17fc3d506b1 0x25dc3cc471f8f26 0x280603d825693ff)))) (q (q (q (w 0x10f2501c2e10c61 0x17ec4034a0592da 0x2816502878e940f 0x240a504c36708b9) (w 0x1ec21e49038cca 0x183c4054a0b8832 0x283e3428026941b 0x952508c18b0521)) (q (w 0x1fe2509c233059e 0xb3c1994a1588e2 0x23d647a875c942f 0x1ec4cc4a198a6e) (w 0x106c26b87fa9333 0x286e25f87f50876 0x9c0b2807704ad 0x198c33286850d7e))) (q (q (w 0x14430084290006 0x191250ec7c70f4e 0x1fa43f68a1f8632 0x1fb2510c2310466) (w 0xa4c17887e9046e 0x28743018a210fce 0x137423b87fb0fc6 0xd9c1b087f91436)) (q (w 0x1e1433f875d0a6a 0x1de437285150c2a 0x202c3f8872d032e 0x5c450c46e5859a) (w 0x18dc31a86e50362 0x177c2af85611016 0x17dc2fd880f0b4a 0x162c2c7858d0a56))))))) (q (q (q (q (q (q (w 0x17c02d8047008a 0x574401851500c2 0x195c40946e58a5e 0x15cc1e483b29433) (w 0x15ce50c86e48767 0x274372c23104f1 0x121c3fa4a1b861e 0x201a510c34d143b)) (q (w 0x200c2b98a238b06 0x51434f80828ae7 0x17d2041c0bd0cca 0x2896030805f0b7e) (w 0xcc2513c09908c1 0x241c02041dd83ba 0x28a63ca8666920f 0x28ae0a280770171))) (q (q (w 0x28b623083830175 0x204a517c5551445 0x28bc2c18807144a 0x15ce2b987ff1006) (w 0xbc4192864d0c69 0x180a022c0450086 0xbc43f68a25846e 0x28c632c8634945f)) (q (w 0x144039807911fd 0x1fc2519c7c70f4e 0x28865108a358922 0x281a51bc58b101d) (w 0x1884030805f0b06 0x9a2503c8030c3e 0x10644ab843f00de 0x10844ab4a398a2a)))) (q (q (q (w 0x137422387fb04d2 0x160c40788071462 0x1fd440185150b16 0x28ca223c8031472) (w 0x110c21d8a3b883a 0x203c4038a31097e 0x1fd42c5858d0b06 0x1fe424184750fc6)) (q (w 0x200c5108a07088e 0x57c3bc872d02ba 0x15cc3f281610fce 0x10ec2c68a3a888f) (w 0x12fc2854a218886 0x28ee47d82789463 0x114a51ec1770a71 0x19742854a3f8682))) (q (q (w 0x160c5108807097e 0x17423c87f1069a 0x1cb43f1880300c2 0x57c3fc8a150fea) (w 0x200c51b85730fca 0x1fa250ac7f908fa 0x33414a826b145e 0x28be11d8602819b)) (q (w 0x201c520c65d0c69 0x162c40784bf0b06 0xd1c5194a439006 0x290c2c68a21087a) (w 0x162c40780cd0fc6 0x145420c895702ba 0x5843f38a150fea 0x1de42b987e502be))))) (q (q (q (q (w 0x232510c8030e5a 0x9a41a687f10926 0x10644ab8a211472 0x200c28a80290fea) (w 0x1f9c3bc872d02ba 0x28542b987e502c2 0xc0a288fc9443 0x1fc400b8345017e)) (q (w 0x1f1c3d38051090a 0x109451748fd82be 0x34411f80ae945f 0x16c021808704d2) (w 0xc1c13c4a3980ba 0x1fa4522c0991487 0x23f2523c22f047e 0x5c1c383890796))) (q (q (w 0x68410c804091fb 0xa3433481710d26 0xd7c1b180030cce 0x48404c87e911fa) (w 0x1bc05f80bb0156 0x1fc400b8a4704d2 0xbc43f68a2f090a 0x1f1c3d380510086)) (q (w 0x1e1433f86ef0a2a 0x1e3433c871b0d9e 0x18543c7867b0d5e 0x1f9c22b8a390fc6) (w 0x200c51b815d02c2 0x202c2b987e50ef2 0x8665108a15088e 0x26413d819b0175)))) (q (q (q (w 0x8bc11f806f0fd2 0x1abc10c826504da 0x1e3c33f867b0dde 0x28e43f186150f0a) (w 0x1f940b087e702ba 0x202c50a84570ae6 0x1fc210cca21088e 0x2ec333c017090a)) (q (w 0x1f943338a208cd3 0xd7c1c346678ae6 0x16340134693868a 0xc33186650d0a) (w 0x12143f886658d26 0x24c33380bf028a 0x1e9c028806f0cd2 0x28840af88030f8e))) (q (q (w 0x1abc3c686790e36 0x1f9430a878f0cf6 0x111c4058a150ae6 0x66c04186628ccf) (w 0x26413d80030cd2 0x255c3f48423084a 0x199c135822f047e 0x200c28a87c70f4e)) (q (w 0x5843f3877902ba 0x19fc3778a210866 0x1e3c33d86af0f0a 0x28542b987e50c2a) (w 0xe1a041c4471016 0x116c0cd84dd147e 0x1fec13c8277101e 0x1fb421083070b16)))))) (q (q (q (q (q (w 0x8bc304824112ae 0x123413587e90fe2 0x20c3f18087052a 0x1de40ae88030a2a) (w 0x1bbc51081610fce 0x19e438d87850cfe 0x1f9410c86150f1a 0x111c4058a150ae6)) (q (w 0x9dc0cc83308107 0xbc430087ed060e 0x974166815d019a 0x145451b82950fd2) (w 0x19fc37781610fce 0x1e2433b870d0f0a 0x14dc3ff40cd8c2a 0x190c2d285bf0337))) (q (q (w 0x66440988070c9e 0xccc19b83050442 0x1fc400b866484bb 0x1e9c0288145090a) (w 0x1fb4517825d0f8e 0x14542c5880f05e2 0x1e1433f875d02be 0x1c6c3c486770e1a)) (q (w 0xb3430a878d0cf2 0x3343f181610fce 0x285451082190106 0x15cc3f284471016) (w 0x14da041c8030ef2 0x25dc04140cd8b4a 0x201c48287fe8433 0x6e40b8855f0ab2)))) (q (q (q (w 0x97602f805b0362 0x28d2223c23704f1 0x202a2b9c0bb002e 0x1fe2331c219140e) (w 0x3443f18a4708f6 0x1fa418382790122 0x16c134822f047e 0x232068c15d00ba)) (q (w 0x34401480b1090e 0x150c0cd46658fda 0x18cc2fb86250b4a 0xc04022880702e2) (w 0x9942c189470516 0x1ddc51289570fd2 0xd3421f872b0cfe 0x30c3fa87f10832))) (q (q (w 0x19943f1848f092e 0x344037847b0ff2 0x17c01580290fda 0x1f940b087e700c2) (w 0xae28a815d04ba 0x204a022c65f0bed 0x2643f4828b0632 0x12543f185730122)) (q (w 0x9a4037847b0ff2 0x5843f3802b0482 0x202c331825d0fca 0x1aac378875f0432) (w 0x14540ae80830cea 0x19f4387402b9006 0x30e4a4825a8107 0x18e2068c64f0c69))))) (q (q (q (q (w 0x6442a5419b89ae 0x9760c8854e8433 0x10f22b9c41911c9 0xa8431246338832) (w 0x199649189388cc7 0x14d2333c5a50c81 0x54c30546698b4a 0x19ee20c843a8cef)) (q (w 0x121c3f887f5069a 0x186c31a84bf0922 0x19e63ac86790e62 0x15743f889391439) (w 0x145433c8583100e 0x200c51b802b1006 0x19e61a6843a8057 0x18402f85b90bed))) (q (q (w 0x1a1647b845e8cfb 0x18ca357c09908bd 0x1eac3c246cf92f2 0x1c6e1a687f08e1f) (w 0x682342c4190d09 0x58412d47598442 0x1174486843a91fb 0x241620c8367069a)) (q (w 0x243639c879b0ef1 0x1ddc3014923944a 0x255e118867f8cfe 0x1bde39e87510ded) (w 0x15e24bbc2cf056d 0x281430a4a078a3e 0x24e250ac07b140b 0x28760b0825512be)))) (q (q (q (w 0x1de2379c78b0de5 0x5dc29b4985930a 0x28d603d82589443 0x28de21d893b0e55) (w 0x19e633a872d0cf1 0x114251cc483136d 0x21c1554a3f8682 0x1bc51f42ab8552)) (q (w 0x19a61ae8668947f 0x952523c2cd0c6d 0x148c4964a498462 0x169c28c8534925b) (w 0x29360b082549497 0x201a527c08701b1 0x1bb412a4a518b2a 0x1e7e31881610f3e))) (q (q (w 0x200a529c5131479 0x16fc2dc87ff0a32 0x27be02f89ee94ab 0x19d633a87991405) (w 0x1aba52bc2d90c61 0x27fc5014a598842 0x29762c5880294b7 0x294252fc42b11dd)) (q (w 0x298e4078a618cae 0x78c19e806911fd 0x129c25483c901f2 0x1e9c25f880f0c62) (w 0x1d0c3cc87c700a2 0x117c22e87870f36 0x10843c287a10e6e 0x291c19940f98ff6)))))))) (q (q (q (q (q (q (q (w 0x1f8c0598645060a 0x117c3c4878b0e1a 0xcf63c287a10e6e 0xcf41e4c4930e35) (w 0x139c3fa86330876 0x1e1c3cd872d01f2 0x108427f84bf0c26 0x183a07cc8130ff6)) (q (w 0x1ffc1b3833d92ba 0x1c6e2d285bf14aa 0x17da39bc36708c1 0x18402f8a510e36) (w 0x1214273880f0fe2 0x10238dc81309fe 0x247c13b47998d2a 0x9d429d491f84f2))) (q (q (w 0x2641e487e284eb 0x257617886368793 0x8c411b87e70fda 0x191418283c904f2) (w 0x1e8439686ef0876 0x184c3c387850f36 0xf263fd88130842 0x172440385831005)) (q (w 0x7d402047e78b7e 0x1e0c16886950662 0xc3f1866b1466 0x28bc29b87f10926) (w 0x144c1a6834f068e 0x18cc21d87e70ffe 0x1cb43bc87610e1a 0x1e243cd87750f16)))) (q (q (q (w 0x1e9c30987870f1a 0x1fb42d287c700a2 0x183c33c878680a3 0xc1418c80508cf3) (w 0xf243f486410c8a 0x204c38d87f509e6 0x12fc07c84f509ee 0x108427f8029005a)) (q (w 0xd9c4e940518ff6 0x16943f387ff01f3 0x1e843ae88130c82 0x1fc41a6843b0e56) (w 0x202c24384910fea 0x1fec25f842100a2 0x25e421d405189fe 0x1ccc4b382568793))) (q (q (w 0x1c6e20d86788d2b 0x11e440587f50fe2 0x1443fc89f108e2 0x1463fd84bf09fe) (w 0x1432399c42b08cd 0x1dd43b947898ca2 0x165450c88068ee7 0x203c030805d0a1a)) (q (w 0x6142a447a780a2 0x1f9e32a88128f8f 0x19023fdc91b0e75 0x25e632789678b7e) (w 0x204a3d3c4e70f4d 0x1443d384f30f12 0x18402e8029005a 0xe12028c4d70053))))) (q (q (q (q (w 0xd342214789869a 0x1442ca880e8f4f 0x28be2e486409433 0x2972532ca630c81) (w 0x28644038a650b72 0x19e43f84a5d901e 0x2a413c84810c02 0x299604880430fd2)) (q (w 0x299418c83c313d9 0x14d41ae846708de 0x1dd43d087610dde 0x2954307878d0f0a) (w 0x19043ff83050b4a 0x19f44bc87f50c8a 0x12fc52e84dd0c9e 0x10bc0218047005a))) (q (q (w 0x10e50c88070052 0x263a33ec7110df1 0x25fc13e46ef859a 0x1d8626980288df3) (w 0x297a021c0431025 0x10c3fc477588e6 0x202c3f389f08087 0x1e2c3ab40438086)) (q (w 0x201c2c2880e8eaf 0x13fc028880313de 0x182a015c0430056 0x1f9c31147f9848a) (w 0x1544511402b8056 0x201a015c8030056 0x28ba401c5511432 0xde42a349ed8caa)))) (q (q (q (w 0x1e2c39749ef8a3e 0x27bc2db8a508e5f 0x200c22b80470702 0xac01484d7101e) (w 0xd641d4402b8086 0x134c01587f10922 0xa4030805b005a 0x157c2fc402b9006)) (q (w 0x169400b88070fca 0x1c6429a83870b2a 0x1cb43d0879b0eba 0x144c1a6843b0e56) (w 0x1fc41b3806100be 0x143424a84910fc6 0x12fc3fa84190fce 0xac3ff806100ba))) (q (q (w 0xa4269880f0086 0x260421d402980a2 0xb611982548057 0x1172023c7930ed1) (w 0x1a42396c603121a 0x261429a46918f26 0x8cc3aec3670c06 0x144c28a88c48ed3)) (q (w 0x1ffe1e184ba8fcb 0x1912401c13d08dd 0x10c06848078642 0x11d4227490d88ae) (w 0x8c442f49818856 0x11ec31149858466 0x5841a6802a93df 0x4dc09e898893e3)))))) (q (q (q (q (q (w 0x171c2df804f0c8a 0x194c48689270b8a 0x262623f89b0921b 0x17e611285c70bf1) (w 0x28662e3831b0c85 0x28924dac9b5070d 0x180a3bbc7a10eee 0x157c33147798ef2)) (q (w 0x289618382769447 0xb5443f4a51846e 0x99408b808c94ab 0x194c3114a5d84d2) (w 0xc401982fa94bf 0x13ac276803494cb 0x13c4277803494cf 0x29ae18b892894d3))) (q (q (w 0xa4210cc5210431 0x62c1444a6d8322 0x29c6289853694df 0x2272539c5fd08c1) (w 0x16544514a758842 0x29ce539853494ef 0xb1253cc42f0c15 0x7441624a7b8482)) (q (w 0x29fe207850694fb 0x2a062a5817104f5 0x192a541c5a50c95 0x79c1624a858b92) (w 0x2a2604c881c950f 0x2a2e00e849701ad 0x55e0ab81550589 0x2a362b184970c55)))) (q (q (q (w 0xb12547c5831141 0x1e0c38b4a91839e 0x28a651480028e2f 0x1172549c609058d) (w 0x1d343464a958842 0x41412b468d804e 0x2a6628f854e952f 0x2a6e101820104ed)) (q (w 0x29ca54ec2e90c61 0x1a440204a7386ce 0x1d963cd87648d23 0x119a373c78b0dcd) (w 0x741d34a9f885e 0x17cc1fb85fa9543 0x2a961df85789547 0x8aa553c3770a9d))) (q (q (w 0xf541e14aa983ca 0x8ae02f822a9557 0x8b20a6c05d0299 0x17c114422d80be) (w 0x105603084148453 0x1fa02fc05f1551 0x1400d407f800e 0x102602c84088037)) (q (w 0x24aa00cc0050031 0x164203492b8a42 0xd460058350880f 0x5f20bdc01102f5) (w 0x240b2417d8022 0x206003808082cb 0x88a0a3c055028d 0x3c04f422380ae))))) (q (q (q (q (w 0x27e629089f8813f 0x2a2a4cfc241133d 0x91c5364a8b854a 0x2a361528a8c94db) (w 0x23b2554c5a71281 0x19ac00148ed8022 0x19b633680028cd7 0xa337c66f0005)) (q (w 0x1a2c01340038ce2 0x1a2634480268ce3 0x102013c68f004d 0x1a64020468b8d2e) (w 0x1b634e806c8083 0x8f2098c6b70261 0x1c5419f423d8dc2 0xcfe389833e8d1f))) (q (q (w 0x180a1f8c72507e1 0x1dec30146978efa 0x1a763bf86028d33 0x1cf2301c7810c05) (w 0x1d4434746b78ea2 0x1ac638886b08d1f 0x1d02098c7110261 0x1e8403646e18f42)) (q (w 0x1bf63cd86fc80db 0xcfa388c79b0e85 0x1e6c3bc433f8f36 0x1a663c586988e27) (w 0x1b0a353c7930d4d 0x1e4c36a46c38f26 0x1c0e3c987028dab 0x1a0a350c7950d41)))) (q (q (q (w 0x1e0c35146838f06 0x1b063c186c08d47 0x1b7a335c7830cd5 0x1db433646df8eda) (w 0x19c63b686708cdb 0x19ba345c76d0d15 0x1d34020466f8e9a 0xe38380028083)) (q (w 0x6a013c707004d 0x3400c401b801a 0x6e029801a8033 0x17a00cc0530031) (w 0x26ac198405f840a 0x8dc183817704ee 0x1c1e1838330840b 0x9ea38ac2331499))) (q (q (w 0x5dc389853908b6 0x464225445b8a26 0x264433411988a2 0x16c01147259042) (w 0x182c0a982648047 0xd4c1d1405b8486 0x1d06121860a8e7b 0x294c43947438a46)) (q (w 0x233a3a6c845119a 0x1db62ca87518b16 0x15ea3bcc58b11a9 0x63c2a7477b83a2) (w 0x834108815a8efb 0x1e062c5886a8eff 0x9da231c09908c5 0xb3c38a4783846e))))))) (q (q (q (q (q (q (w 0x22bc2e488ac8e2b 0x1c4c28988ac8f17 0x1e5628987128f27 0xd3c21d479b8f0e) (w 0x180c37687148f43 0x8cc38949ab8466 0x816110820494a7 0x2ab614e84970c4d)) (q (w 0x21ca557c5570c45 0x38447f4ab1860e 0x2ad614e86269567 0x14543894ab7891e) (w 0x2aee4a487149573 0xcc255ec3fd06f1 0x8842f34abf8442 0x109c06f88ea9583))) (q (q (w 0x2941454ac38852 0x2b1e1678256958b 0x1c4a564c17511d5 0x2b3628e8acb884e) (w 0x11dc567c0a508d1 0x28fc12c4ad18856 0x28fe3aa89bd0a5a 0x11d43114ad382c2)) (q (w 0x168c013876695ab 0x1d9e214866a8b47 0x107620e841f1205 0x14b256bc9870e29) (w 0x10de12c85fd086e 0x1e8256cc5b70a8d 0x137431a4adb8982 0x5844a4802c95bb)))) (q (q (q (w 0x2b8600b838a95bf 0x95a571c0170341 0x8cc16b8ae580fa 0x2ba620c869895cf) (w 0x15ea575c41908bd 0x70a576c523038e 0x67236cc0e50db2 0x10ea577c1f90402)) (q (w 0x12e24f3c34d13ce 0xdd42354af181b6 0xd744e9446b8902 0x2bd634a863295e7) (w 0x24e257bc419116d 0x154c4e44af98a26 0x2bee1a683869393 0x215257ec079017d))) (q (q (w 0xfb422e4aff8a2a 0x2c0e2898a1c9603 0x10f2582c91b0d2d 0x2b3a583c41f00ea) (w 0x2c2e2178b098906 0x283a586c6b3141d 0x5fc05d4b0f8b42 0x117a0bfc007000a)) (q (w 0x1eba588c063084a 0x19c43a2471d8e3a 0x7dc0d044cf899e 0x49c03480e483ef) (w 0x1d164c58996824f 0x76e16d81db0569 0x2b1a16dc1bb0af5 0x184c03d8787137a))))) (q (q (q (q (w 0x8cc16b8a968f5f 0x184447d878285af 0x42c04548fb82ee 0x2b1e0c68288952f) (w 0x153a0cfc161033d 0x1a2c35e4b138326 0x2c5e00b8386962b 0x91c58cc5230c15)) (q (w 0x2c7636a81c29637 0xd5258fc3f90785 0x11fc4774b21871a 0x2c9620c845c9647) (w 0x113a58acb15028d 0x11cc2254b2788ee 0xc2c4754b298856 0xf541aa4b2b8612))) (q (q (w 0x7e410081a0965b 0x2b1e1238ac6965f 0x1052477c47911dd 0x130447f4b31877a) (w 0x12b425380e101ba 0x2cce28c8712895b 0x2cd6009800f08c1 0x2cde02e80610a19)) (q (w 0x139c59cc42b089d 0x184021850a9677 0x25a421f404380ba 0x2cfe2728354967b) (w 0x113a5a0c3f906f1 0x2c825a1c42d09a6 0x26064c0845109ca 0xcc257dc01715f5)))) (q (q (q (w 0x25b434e4b458436 0x7660ec81c2968f 0x184c490c92104ad 0x12a25a5c07b1693) (w 0xd042254b4d8836 0x2d462db8548969f 0x95a594c3531651 0x6d25a9c071046a)) (q (w 0x11825aac18b0536 0x9ea1afc42306be 0x23a25abc27903fe 0x4e40544b59825e) (w 0x2d762e9864a96b7 0x130c12b89690879 0x11c4225496985b2 0x2d8614b828896bf))) (q (q (w 0x18d256cc51f15b1 0x17fc12a4b6389ce 0x7060fd81c096cb 0x8125b3c1330a0d) (w 0x7a41654b6985aa 0x5844224b6b858e 0x244e48986f096db 0x1d7c29b4b6f84f2)) (q (w 0x2dce38986f096e3 0x106403d8695087d 0xbdc17c803496eb 0xdb41b788ea96ef) (w 0x2de62ae83a891d7 0x68405e832b04f9 0x1cfc4ca86b10cfa 0xd9c00b8a270e76)))))) (q (q (q (q (q (w 0x14e205ec1770132 0x99a0d0c4610ff6 0x11c459c432b810e 0x2ce609b86448ff7) (w 0x4ec1914b7b829a 0x1e5e33f879696fb 0x2dfe1a7834711fd 0x158c3144b8180fa)) (q (w 0x2e161678b749707 0x2e1e34e86b7144d 0x141a383c2210e0d 0x2dd25c4c50b0c36) (w 0x145c47f4b8b85c2 0x2e3e110819c971b 0x120c5c8c2a50c4d 0x9642fe8b3c9727))) (q (q (w 0x2cf60b0834d1272 0x19125cac5171205 0xc743224b97860a 0x1c4c292843a9733) (w 0x16dc4e4452592ca 0x2e7621c82589737 0x15ea5cfc42111c9 0xb7412a4ba1839e)) (q (w 0x19443224ba382c6 0x2e9e2408468974b 0x2ea608381030c65 0xccc08080fd0c65) (w 0xf3433d4ba99752 0x19443204bab8796 0xcd407f8330975b 0x25a603d896881ff)))) (q (q (q (w 0x25a25d7c367144d 0x145447249698836 0x2ece33e827a9763 0xd9c396c5130e59) (w 0x1c063388700976b 0x11825dbc42d08a5 0x38a5dcc6130e1e 0x12fc3184bbb80ca)) (q (w 0x5dc5b84bbd859a 0x2efe32d863496e3 0x1a5603d86951415 0x19125e0c55f054d) (w 0x26cc5164bc38caa 0x95c37186eb0f56 0x28b603d841916ea 0x1b9c5e2c79d1405))) (q (q (w 0xb845a54bc784ae 0x2f2e2ac86289793 0x18d2057c135015d 0x2f3e3288bcd89ae) (w 0xcca50bc307142d 0x19024d3c613134e 0xb7c5724bd18cae 0x2f4e3ca86f095cb)) (q (w 0x1c2a5eac213064d 0x77412a46758cea 0x130c21e41dd85ba 0x130c3184bd78836) (w 0x2e5e32a8b9697b3 0x191a5edc2f104d5 0x107c3894bdd8cae 0x1bdc2304bdf8472))))) (q (q (q (q (w 0x7fc0fa83308def 0x2f860b8829083eb 0x192a5f1c14d0a19 0x11f44ef4be58632) (w 0x17a43224be7814a 0x81c1154be98c96 0x2fb62e7864a97d7 0x18925aac55916a9)) (q (w 0x16ec2bc4bef8cbe 0x193c3224bf1877e 0x121c32a862697e7 0x2fde1b0838697eb) (w 0x2fe61a285170a59 0x58459e85ff1271 0xba403b825a967b 0x2fee053829080ef))) (q (q (w 0x2de25fbc01717ed 0x57c0ce4bfd8826 0xc2c098421d843a 0x58c12d413181be) (w 0x124431142dd85ba 0x2cf2600c65b17ff 0x2e82601c34d12d6 0x300a602c51f0b9a)) (q (w 0x301e20c8c0380f6 0x2ffa604c491155d 0x26405c4c0b8aba 0x57e0af88fe981b) (w 0x303e0ba8aef0a6d 0x304623083eb08bd 0x242e1a783471215 0x18e2609c6510c69)))) (q (q (q (w 0x17242a74c158ca2 0xf945ac4c178a3e 0x25f6118897c96b3 0x3b260cc4e71481) (w 0x7b41154c1b821a 0x307647a8aa88457 0x142a60fc8f708b9 0x241a610c06100ba)) (q (w 0x4f40554c23843e 0x1824612c289051a 0x30a61188276984f 0x2d92396c2310e59) (w 0x2f7c3354c2b8a4e 0x22145128870985b 0x6260c48548944b 0x11c43994c2f8aaa))) (q (q (w 0x104c24285049863 0x1b9c5b2852c9867 0x106c4724c358eae 0x30e61798636986f) (w 0x1d9a61dc63514ce 0x11d42254767884e 0x149c3894c3d8856 0x31062ac8962987f)) (q (w 0x310e18d85d10c95 0xd2622c6730ee1 0x15fa623c2ed05de 0xbc453d4c4983a2) (w 0x157c14d862494f7 0x31361bf83a69897 0x313e29685ff04b1 0x8f2628c087089d))))))))) (q (q (q (q (q (q (q (q (w 0x1bc448a423d8cda 0x1f9c6104c538e26 0x265c3f640298052 0xa440d3828a8fcf) (w 0x142c3288812834f 0x146028806100ba 0x276a0efc1df0661 0x276e5a587ed80f6)) (q (w 0x298a5a5c2f10c79 0x30864098a6380a2 0x5c1964c558086 0x2c061f78b00865b) (w 0x13e262bc07b04b5 0x1f9a62cc6730e9e 0x2643f486450632 0xf440f18a328fcf))) (q (q (w 0x118419c843d0c62 0x10ec3c287ab0fce 0x315420c89650fc6 0x18402e850b097e) (w 0x308440987871316 0x283219cc051101e 0x28c2014c3390052 0x19e219cc06100ba)) (q (w 0x202c24987f10832 0x10c0148b37092a 0x10641e440298672 0x51c0928b108087) (w 0x298c014433980fe 0x1f8e10d8c228053 0x18c2014c0291025 0x1fa617287e7899a)))) (q (q (q (w 0x1fd23f8c12b08bd 0x17428580290ec2 0x414267402980c2 0xb84118825680bb) (w 0x203c530802880c3 0x404199402980a2 0xa6014881280a3 0x2d823b0c599141d)) (q (w 0xd3c1e447f5847e 0x203e11889149017 0x16d2409c7130e71 0x8c413d4a0d988a) (w 0x28ce18384469463 0x11ba530c1830511 0x1c041754a63885e 0x1c065d9876285d7))) (q (q (w 0x2c46043829f04d1 0xa3259bc23f14b9 0x2ece11f80a5052a 0x308612283190511) (w 0x182a232c4650c45 0xb845244c238856 0xb341828330988b 0x315611f82670512)) (q (w 0x9ea62dc2371665 0x1ac439a4c5d846e 0x271e01489c68d63 0x27a4027c029009d) (w 0x317e1fc837a93d3 0x312259dc4711675 0x14843be4c618a46 0x2d6602c8b588efb))))) (q (q (q (q (w 0x25a2617c5c3185d 0x4456449698466 0x23ae00988ea9593 0x57a485c0091215) (w 0x17fc616415f8012 0x12b620d84ac985b 0x175e2eb804d0bb1 0x1766014810b0069)) (q (w 0x165445785b91161 0x29c2344c638b16 0x319e108804e98cb 0x1902634c5951161) (w 0x4f44944c6b8caa 0x244e489891498db 0x2212637c2130bb5 0x17443214c71859e))) (q (q (w 0x31d62e7864098e7 0x31ca638c31d18e1 0x61c1444c73863e 0x31e61a3891e98ef) (w 0x215a63dc1611491 0x31b43204c7d8b2a 0x220263fc0290c8a 0x43c0764c818b2a)) (q (w 0xc8a641c4bd096e 0x5844194c85827a 0xf5e1eb83c2990f 0x32264248237108d) (w 0x6d2645c47b08cd 0x7941144c8d830a 0x1412648c5f3191f 0x6bc00f4c93882a)))) (q (q (q (w 0x17c20d7cc4d0052 0x15842fd4c958802 0x32662e28640992f 0x12ac25381291775) (w 0x283c0fa8b1c8253 0xad41e980fb0b0a 0x265c2ce8783056e 0x1bf44c582d5046e)) (q (w 0x20c3c288f90f0e 0xd2c1c240fb8f22 0x1e6c3074b1d880a 0x2eee11b8bb08f37) (w 0x12e255cc2371571 0xdc42334c9b8276 0x327e07482c8993b 0x3b2650c1110299))) (q (q (w 0x17543254ca38272 0x136407384b8994b 0x329e01483bd006a 0xa42708b770c6d) (w 0x32ae183891e9953 0xa427284e90069 0x114c2428354995b 0x11ec2344caf889e)) (q (w 0x67419482549963 0x23e436986ed04ee 0x58429687530eb6 0x192a194c1770a26) (w 0x1d6e18d82c5041a 0x2a4234842b0119 0x32d60878ca29967 0x10bc25e8a63096e)))))) (q (q (q (q (q (w 0x31b42a44cb787f6 0x31b6014828d0a96 0xc02350c6a10d75 0x311a65cc1ef0236) (w 0x197c4c44c478052 0x24a4054846c9313 0xa43228641063a 0x11b41c8850c9977)) (q (w 0x84c1918c85026e 0x184265ec6450c82 0xf6c20a40fb81f6 0x19121edc5090a1a) (w 0x4340774cbf8cae 0x13c3ad820d0596 0x29c325846707fa 0x10ac122898308e2))) (q (q (w 0x330611988e4821b 0x330e215847708a1 0xa426f84db0069 0x17041b9854c89b7) (w 0xa401a44df8aa6 0x15360148928806b 0x7a010c0290041 0xa4497401f8052)) (q (w 0x242601489089253 0x29aa497c02914cd 0xa45344a678052 0x29ae0148b7694d3) (w 0xb12014c0291875 0x4ec1798b77838a 0x77a077c0ef006a 0x197401441df83c6)))) (q (q (q (w 0x994155826a9877 0x3442c188b08557 0x74445781c514d2 0x22d2662c42b116e) (w 0x7444578cc50b16 0x318c5e84cc58856 0x2192634c42b18d2 0x213c0ae829112fa)) (q (w 0x29ec0ad82cd0272 0x18fc0b882c50596 0x1e2c4fb804f14e2 0x31842d285d10b9e) (w 0x22c42c188af0af6 0x246c21686090c0a 0x22d466286110f1a 0x29a24fbc42b18d2))) (q (q (w 0x193c068863705e6 0x31a445a89f7198b 0x18142bd49f78856 0x10ac4fb88b698d3) (w 0xbd4179803493ef 0x17b62f6850885eb 0x20e43c381850f25 0x1e4e1198adf0c22)) (q (w 0x98c3838c5510c9 0x305411082cd04be 0x184445b87910106 0x306445889f710f2) (w 0x20e40b58a69029e 0x284a12fc42b02d2 0x57412f884f1292 0x97e21589f710f2))))) (q (q (q (q (w 0x305c2a4855b06f1 0x22b4457878b16ba 0x1c4c18285130a2a 0x20e437f8787056a) (w 0x6ec56f89a30c22 0x8cc167879302b6 0x1e2e30484170c0a 0x182413584450c79)) (q (w 0x97c43c878b109e 0x304a222c9f70856 0x213c22282f714d2 0x27dc43c825f0f16) (w 0x97e21588b70856 0x13a222c4e71825 0x3ec43241cd839a 0x22c432283050642))) (q (q (w 0x17442dc85cf009e 0x1e2e3fb87b70c82 0x185c4328c5b0f0d 0x171402788ad0642) (w 0x191432082130b7e 0x22bc20b85851162 0x21e412f88b50f16 0x22d23c5c42b13ee)) (q (w 0x195c458825f0b2a 0x3ea12fc42b0f16 0x7c1d140fb860e 0x10ac12f88b68f17) (w 0x152455e854a84bf 0x18d42778a6a8f27 0x157452f49f78c6e 0x60c6134abd8916)))) (q (q (q (w 0x315623a8732982b 0x316e14e829b003d 0x26fe19889bf04a9 0x266c4db84970ad1) (w 0x3a41de80349337 0x7c2663c4b9096e 0x8b40f845ef8bde 0x13401a85ef045b)) (q (w 0x12ae26184aa8bdf 0x13a664c4191771 0x265a665c5d30baa 0xfd41bc4ccd931a) (w 0x8fc1498c76999f 0xadc25f8af098ef 0x174c5534af1932e 0x33460c88521009e))) (q (q (w 0x334e11f829314dd 0x13a66ac6c10d11 0x13a2e1c5c10b86 0x2bf266bc5cd0b96) (w 0xeac2534afd828a 0x81e10385f699b3 0x2fea256c3430959 0x29c6654bfb8642)) (q (w 0xc84050828e9997 0x464045428f8532 0x11cc64e411988a2 0x1904190854c88e7) (w 0x29423e846d0c8a 0x336e190804e993b 0x272c3228cdd863e 0xc7c1908cd099bf))))))) (q (q (q (q (q (q (w 0x192c6658a6c99a3 0xc843254cd199a2 0x2ace06e8ab299c3 0xada661c0871985) (w 0x1c141894ce39566 0x9b60b6826c8e0b 0x113c1ee8a6914d6 0x339623b8cc3010e)) (q (w 0x97c23bc47718a1 0x33a611d867e99cf 0x32324f5c41313d5 0x106c4554c8d82d2) (w 0x13a675c67b0876 0x2d22676c5bb0b7a 0x2f6a677c45300de 0xbdc31b4bdb8482))) (q (q (w 0x33ce2d7853699e3 0x23d45384cf582ea 0xe144a9869c91eb 0x22e24a9c3670832) (w 0x327a67bc8cb0986 0x23b413b4c9f988e 0x33ee1df8c6099f3 0x4dc31f804f0bae)) (q (w 0x33f610985070a0a 0x17ba67fc42d06b1 0x19842b1860b02a6 0xb0c15e80e90c7a) (w 0xee41248cff0972 0x235c2ca88dc99ff 0x215c2c188549a03 0x23642c188d29a07)))) (q (q (q (w 0xefc683c76d1a0b 0xf641c683fe9a13 0x12dc216835906ae 0x342631f8d091a17) (w 0x34361cb839b0a09 0x342668489cb0aca 0x18f22a2c54502b5 0x18f2687c4bb057a)) (q (w 0x343c1dc8d1185ea 0xe6c2ab8cfc9a27 0xbfc1ab83d91a16 0x344c6848cfd86b2) (w 0x19042b185ee9a2b 0xee41fd815306aa 0xaf407484b70c16 0x34544fe842d0586))) (q (q (w 0x17be6898d090492 0x232684c583115d 0x3456132826b053e 0x344c330c6610a09) (w 0xd5c1ac839b07b2 0x14843054d138bde 0x34663bc88e09a2f 0xaf431e85ef18c2)) (q (w 0x1412689cd1313fa 0xfcc1aa839b19fe 0x17be2f78d130772 0xd9c4494cfd99fa) (w 0x1341164cff918e 0xca61188328845b 0x232c421887110b6 0x158c33b822c9a27))))) (q (q (q (q (w 0x12dc1dc8355006a 0x27f415e80e90586 0x9242f78cfd085a 0xb0e2e28d0a845b) (w 0x342c2f7c5e90a09 0xd641ec83570736 0x141233bc22d05fe 0xd541cd8cfd8cae)) (q (w 0xb0e16183b907e6 0x10b425b83bf1a31 0x27f415e863d0586 0x20fa116c22d0cee) (w 0x14b42c5885502c2 0xc407684ba8587 0x12c1ac82ff0cef 0x106443b4d0b845a))) (q (q (w 0x146444f4d1b90f2 0x10644584d1d9142 0x4440474d1f9146 0x212a088c0d501ae) (w 0x214c42788551552 0xd541cd844e9553 0xee4076810b1a43 0x8b402584b713fa)) (q (w 0x3b2116cd0b085a 0x1341924d0b8216 0xc7c0274d238096 0x349e09d84ba9a4b) (w 0x2384694c59511b5 0xbfc69386769a57 0x82c2bd467786b2 0xc6c68c420b8426)))) (q (q (q (w 0x12ec0758d2d809e 0x236a687cc611a1e 0x343a697c8d50b06 0x19de33b822d05fe) (w 0x343e18d831d009d 0x3482698c1cb02b5 0x27f40768d0b0062 0x12433b8d21885a)) (q (w 0x34d6291820a9a67 0x236269bc13b13f9 0x234c46588b5183a 0x34cc0274d39912e) (w 0x34ce11686771a6e 0x34b269dc2491a2d 0xaf431e822d1a6e 0x34b6699867713fa))) (q (q (w 0x7c202dc61d00b5 0x34d46964d3382d6 0x8b433b8d37009e 0xe361c68356845b) (w 0x19de01880330601 0xd6e1cb83d906b5 0x99a696c2290bed 0x160c4404d35853e)) (q (w 0x2aac25b4d3790fe 0x321e64388489a7b 0x12da134c23f04d1 0x1341914d3f965a) (w 0x216c11987ae9a83 0x25de11989768f5f 0x1ea26a1c0bd1031 0x307445b417f82fe)))))) (q (q (q (q (q (w 0x235444c88db119a 0x184411989208f53 0x9aa490c88710ba 0x4ec0764d45988e) (w 0x10c46e410f821e 0x8b26a3c8a7116a 0x165446b4d4993e6 0x43e08784bc9a97)) (q (w 0x81a6a6cca30979 0x134c6a442078426 0x23ec421422d845a 0x221443888cb11ba) (w 0x352614a826891f7 0x19026a7c58511ad 0x2aa442b4d518426 0x21e404c88189553))) (q (q (w 0x355614982689aa7 0x19ec28c8233168d 0x22cc46488590832 0x355e452888311a2) (w 0x356645384191169 0x13a6adc4d90069 0xefc2ee4d5d827a 0x35126afc57b0afe)) (q (w 0x15343204d458482 0x7242bf4d61953e 0x2a3e54788a29ac7 0x35961ee84d306b1) (w 0x2956318858b14a9 0x2cb41aa83dd096d 0x21c418388fa9acf 0x58442d48fb910a)))) (q (q (q (w 0x35ae23889de9ad3 0x2be06c80af01a9 0x35625d8b6701d9 0x21c206cc9851911) (w 0x282444b4b67860e 0x23d2644c8b51196 0x2bb401a4d6d82ee 0x71c2bf4d6f81ce)) (q (w 0x7342bd4d718a46 0xfec55541cd8a46 0x35d61218d169ae7 0x12da6bbc16d04c9) (w 0x2aa6bcc64b1ae6 0x61c14482910532 0xe6c06a4d7b809e 0xd5c1ad82ff0062))) (q (q (w 0x35621689f306b2 0x17726bec595118d 0x59c0ad4d7f8092 0x216c4cc882a9b03) (w 0x215a6c1c8b5114e 0x4cc6904d8584ae 0xe6c1cb82ff0a0e 0x35946b384b70972)) (q (w 0x1df402740d581aa 0x361e11b87128efb 0xf226c4c23710dd 0x218a6c5c9e3020a) (w 0xc1c4364d8d860e 0x335666a81649b1f 0x278a6c8c95b0b32 0x18243bf4d9380f6))))) (q (q (q (q (w 0x218450488689b2b 0x36662dc86469b2f 0x21a44358c1d10c9 0xd260ec86110da) (w 0x15dc0e384bb01ce 0xadc0fe81c281cf 0x33fc51341fd8572 0x208a6cdc82710da)) (q (w 0x133a357c8ad0d5e 0xa4c1324d9d85ae 0x17ac2854d9f847e 0x27f46b781330bd2) (w 0x2bde57b88a89b43 0x221a6d1c1390975 0x5fc6ce4ab19562 0x36963d18ae09b3b))) (q (q (w 0x31426d3c101066d 0x10bc25b4da98912 0xb5417088489b57 0x36be0bb8a509b5b) (w 0x11b2666cccd0c1d 0xa8c0464db186f6 0x21a26d9c26b04ca 0x1c544294db5860e)) (q (w 0x2da44394db7907a 0x221c46688db108a 0x211410288729b73 0x81644388cd11b6) (w 0x23820c9c1930511 0x30744374db99b72 0x3294075804e983b 0x13a5aecb5d0976)))) (q (q (q (w 0x13a6cac77d1b2a 0x31846834d319a62 0x12ea6decb4b1b77 0xbfc6de4dbf81d6) (w 0x33f468c4dbd81aa 0x2d2c6de835b18c2 0x34c26dec0d505fe 0xd5a6e0c04f0302)) (q (w 0x36f64f98dbd0736 0xd4c6238b770069 0x10b422780890482 0x3546de842d1ace) (w 0xe6c6b34b77845a 0x2dde6de842d16ee 0x136c6238a871a89 0x36f45bb83dd0892))) (q (q (w 0x112606a822d0482 0x3702543c1d10595 0xffa5bbc6090c0a 0x55c69885050bd2) (w 0x55e6df86090c0a 0x56c698c2c10975 0x36f630486050a86 0x12ec1ff82c10a89)) (q (w 0xb066de86090c0a 0xbfc06a822d16b9 0xe6c1ad8661085a 0x151621683570aa6) (w 0x36fc30282c11b29 0x156c0b785450c7a 0xd6c1ab80d50892 0xd64019838d05fe)))))))) (q (q (q (q (q (q (q (w 0x162c46842c1885a 0x36ea330c8dd0a8b 0x8525aec42d05fe 0x2ddc0e581810356) (w 0x175c6df83ff009e 0x6ae5ae80d48303 0x210a0abc30302ad 0xd6c0ab42159ad2)) (q (w 0xe6c018838d05fe 0x11241ab856102de 0x6ac21683590066 0x304c0abc22d01aa) (w 0xbfc1ad822d0302 0x159c06a842d071a 0x34c42bf41818582 0x10b417f86050302))) (q (q (w 0x30ec06a81570c7a 0x21ca0c0c0d502ae 0x6ae422885d0652 0x55e0c08bbf02ad) (w 0xb2a0c0c18f009d 0x9240e8804f01d6 0xd2160cc05031f 0x12dc25c83d501d2)) (q (w 0x55c1168d788653 0xa240d6815a86b7 0xbcc68c438d8306 0x8b419481c5058a) (w 0xd6c06a824902ae 0x1dec3bf804e85e7 0xd6e15f81ef0a46 0x8b41ad82490589)))) (q (q (q (w 0x12e407584b7077e 0x3540ab8cc70392 0x92454340d585e6 0x8b61248a7c82af) (w 0x2822179c6531431 0x311c162435b8832 0x112604c8a308737 0x18c22ebc2e11439)) (q (w 0x17b4283477f87a6 0x29f628a88d28bdb 0x21544508c071049 0x2a1e448883f115e) (w 0x3522f6c4870bd9 0x36bc4304b5d89a6 0x2dde43a8835111e 0x22125dfc91d1b5d))) (q (q (w 0x79c1cd4b6796ce 0xffa1cdcd450482 0x9046d94d31881a 0x12c45b54d69988e) (w 0x4d41ed44b18c12 0xd626cac04b1af3 0x35606a83dd16ba 0x11ba1acc4d30895)) (q (w 0x13546ad4b5d98be 0x2a461058a909ab7 0x1cda5d0c5bd1741 0xe742844dbb8832) (w 0x292c46c439d8a16 0xc540274a4b91a6 0x17143234dbd862e 0x225c1b388b49b7f))))) (q (q (q (q (w 0x370e26d89fc9b83 0x371621684d31b51 0xe1c1c483cb0811 0x7de0ba81f6870f) (w 0xe1e3398729070d 0x9d61b3827514e5 0xe4e237839308d1 0x6360aa818d1abd)) (q (w 0x1ffa1e5c51b0a69 0x134c6194d5f8096 0x2edc2468a969b8f 0x372e11887129b93) (w 0x373620984790a09 0x4cc6e7c1090299 0x374e26b8a409ba3 0xd626eac09108d9))) (q (q (w 0x1f9a1acc42d090a 0xef41ef42e985d2 0x4c00885388fcf 0xb9402886309baf) (w 0x1e4404187871316 0xef426a83de80a3 0xd3c1e98d469bb3 0xdc40e64d47914e)) (q (w 0x277c0538ced153e 0x29ac31e4ddb88f2 0x2edc6b78d0a9bbb 0x15c19a4d6f93fa) (w 0x71c6994ddf80aa 0x1dee291877a9a67 0x37626f0c0d506b1 0x12bc6b14dd98822)))) (q (q (q (w 0x5c447a4d638c0a 0x90464f80349bc7 0x327c1de857e993f 0x37961de8c60993f) (w 0x7c60b381c703e1 0x25ec6d08d0b195d 0x3686216803309a6 0x12626f3c5bd0399)) (q (w 0x379c0274de98296 0x2fc62918bf11bcf 0x12dc1de85d9176d 0x136e21684db1b86) (w 0x19fc2ecc251087d 0x370e1748a0f083a 0xe226f5c42d0895 0x16402987f706ce))) (q (q (w 0x134c2168b5e80a7 0x2d7e2698dab165a 0x213a530c24714c1 0xcc26d5c8790466) (w 0x9444f14ded859e 0x7060e083b29bdf 0x37c602a8057066d 0x1d544de84370e25)) (q (w 0x37ce3788276886f 0x29226fac2330cfd 0xb226fbc52d12be 0x268c46f4df98492) (w 0xb2409d8bf09347 0x1de40e88249045a 0xdb419f4dfb91c2 0x8ec1db8903068e)))))) (q (q (q (q (q (w 0x22dc57b8573129a 0x1eac6d788731bb6 0x1e343c2891b11f2 0x158442286110f0e) (w 0x144c3f087c50936 0x59219fc71f1152 0x1e1c3c289651b86 0x65c1a686650c1e)) (q (w 0x1b0419f856b1132 0x22a43f48a0f0d12 0x237c3f087c51022 0x1de42c588cd0a26) (w 0x1e7444385a10b3e 0x136a19fc8e11346 0x1de419f80d51b42 0x23821dbc8e11bf6))) (q (q (w 0x4dc28544db977a 0x3ac2f485eb0596 0x148c15f8bf10af6 0x23842c588d503a2) (w 0x378c0ad42bf89b6 0x16942bb857504c6 0x3541218d6f176e 0x18c421684bf096e)) (q (w 0xafc33b833f05fa 0xedc166858b11aa 0x233447089a30f3a 0x327a15fcdd311be) (w 0x240a19fc15302a2 0x14121dbc41d19d2 0x148c0ad44db881e 0x1c7e0e8815a8d83)))) (q (q (q (w 0x2ef6013874709a1 0x23825f8c2510a59 0xafc6954c9f8b2a 0x32a6654863499d3) (w 0x37726b7c40f0fcd 0x7b40d84da18062 0xbd431b4dc383de 0xc3c48f44e189c2)) (q (w 0x3546b78d109ba7 0x103c1d14ddb89ae 0x37ee09081469bc7 0x2f9c4398a171486) (w 0x1d1c2688043116e 0x165c34380270d76 0x2e8c49080751216 0x8cc1678a1315ce))) (q (q (w 0x126c0588ddb110e 0x1f843e288110c5a 0x1e1c4de83591152 0x1e44041878511f2) (w 0x35bc6ee885d0c26 0x134646d84d701aa 0x1d1e44382cf1241 0x13444168ddb00f6)) (q (w 0x35bc4548ddd10ba 0x159426b80d506b2 0x134615f88df19d2 0x236c268858311a9) (w 0x1d448542bf857e 0x1074295843e89a3 0x24862cb8a0f04b2 0xafc5f3c5b917a1))))) (q (q (q (q (w 0x35be32b82be99d3 0x2eda6edc5b90c81 0xe4c5ae4dfd9a16 0x342c09d8be896bb) (w 0x12f26ffc9fd176e 0x2d7609e813b16ba 0x19045f485c719b5 0x171c18f86429c03)) (q (w 0x12dc5968dfe9c07 0x35bc21684d31b8e 0x171c0274dff857e 0x19045ae8c991c0b) (w 0x13a703c42f0c8a 0x19045f485c70276 0x337406c4e099932 0x105c33f8c9917d2))) (q (q (w 0x12fc3c28e090972 0x38263c3898b14aa 0x33f42858de901d9 0x19045f485eb0276) (w 0x1e1c4c58a55097e 0x35bc6ff8e070c1e 0x34d2076c2bf19d2 0x33f428584990196)) (q (w 0x32641e185eb0cee 0x12e425d86090c82 0x295425f8e0901da 0x262c2b58ce90fca) (w 0x35bc703860f0f0e 0x3e2065cdff057e 0x225c45a80ed8cce 0x1e3448d80cb1196)))) (q (q (q (w 0xafc6b78e070c1e 0xc408487fe8197 0x33f42498c9916f6 0x295224cc413073a) (w 0x3264700456b93fe 0x12fc2b588fb13ff 0xafc06585610932 0x191a065cd6f19d2)) (q (w 0x12c02685c50646 0x32c26b80d08933 0x109447640cb857e 0x19fa2b5c7130846) (w 0x1902323c53904e6 0x2dee18e8c991c0a 0xafc6b780cb17d2 0x33a664c804e8197))) (q (q (w 0x14e3fe80530fdd 0xb5437e82db0569 0xc8418f8ce88fdf 0x23746ed85448ffb) (w 0x151615f86570196 0x31e26f4c64f1bb5 0x1f743e08d57129a 0x1d7c39c86f11012)) (q (w 0x106444182370e26 0x232428988b3114a 0x34425f890919e2 0xc147038add1bd2) (w 0xafc32787fd10de 0xafc5f480cb0a8a 0x13c6b78c988197 0xafc065831b063a))))))) (q (q (q (q (q (q (w 0x27f2065c2bf17d2 0x4ec68540d19bfa 0xc8a2a2c9fd176e 0x4cc68549fd826e) (w 0x25ec5db850b18f3 0x247451e4d5789a6 0x37a61b38d6f9b5e 0xafc2e785230af1)) (q (w 0x342c2264dfd877e 0x134c4bd84851bff 0x10643bb4e01885a 0x221445388b510e2) (w 0x32c6fe8d068eef 0x348669080d09bfb 0x37860658de10ac9 0x382668f8d8710d9))) (q (q (w 0x382e31882d51901 0x141c651814b16b5 0x262c7054e0d8972 0x383425f86110f0e) (w 0x2a7c0278391063e 0x10bc23c8b5d0726 0xe460658565057e 0x383664085951c11)) (q (w 0x3832707c5130642 0x144c707804f063e 0xe44307864b0f0e 0x37846fe80cb0c96) (w 0x144c7064391857e 0x7a41804e0d8f0e 0x2bcc54f43018af6 0x383e3c6891b08f2)))) (q (q (q (w 0x15dc0e38d5b1b45 0x69c0d6852302b6 0x5c402782470512 0x38342e885a514e2) (w 0x16943c6891b1c1e 0x28411f81a6835b 0x6b43074577809e 0x15942b383910c7e)) (q (w 0xafc6f08dfd0196 0x6b60658d7d1a0e 0x13c18f844710e1 0x1694325830516ba) (w 0x11a41ae80910a6a 0x232c2178479153e 0x1e1447c878d1236 0x111e6708d248723))) (q (q (w 0x10c6c88ba31779 0x8dc48f8ba9068e 0x192c182844710e2 0x144c40687df0f86) (w 0xa2414987ae888f 0xa3e14782471056 0x13a3d7c2371955 0x216a147c5d1051e)) (q (w 0xa3c2ed8cc118ee 0xdb40b887af10e2 0x169431f85350a6e 0x23640cb849b088e) (w 0x221440687df0f86 0x253420c88cb0a26 0xe4445a8d470832 0x246c47c87ab0106))))) (q (q (q (q (w 0x1e143c88965137a 0x159c2b287870f1a 0x229c44280cb1bfa 0x232c28982bf1bc2) (w 0x13a0d6c60f035a 0x10bc5ae854d196e 0x190415f428f8426 0x84c66d4391835a)) (q (w 0x173c68344478c8a 0x2a7e1478644923f 0x34341ce81331c01 0x35f21cec4d312f6) (w 0x2a7c1ce84471c1a 0x6b41c8891f0c1e 0xe4615f80cb0aca 0x1dda63bc7770f09))) (q (q (w 0x183c3c2891f088e 0x232c2898641153e 0x15940d6839d0722 0x32da0d6c0cb057e) (w 0x329c25b439187fa 0x1242ed439d9ab6 0xfec2ed47778096 0x329e33b83c2953f)) (q (w 0x215a655c2950155 0x5b46cf4cb7859e 0x349628985729a1b 0x69a6a3c51310a5) (w 0x15d630385751a9a 0xccc0f9811f0db1 0x37246f5411f8662 0x13c073838c83e7)))) (q (q (q (w 0x18d431e863f14ca 0x49a303c5d10b9e 0x15dc60a4127961a 0xafa2bbc42f0526) (w 0x192a0d6c1ad179e 0x12c6a046d9863e 0x28ee1838a3a961b 0x306c63783fb0975)) (q (w 0x2eb43bb819b0c8a 0x20926a0c65109ae 0x21026a6c8af122a 0x231c6c8c86d1b5e) (w 0x2ba657488b29b47 0x372630284af0af1 0x37860d680cb1a01 0x37ae6f08bad057d))) (q (q (w 0xada6fec6d503b1 0x1d45b74e018dfe 0x160c4684b6f8136 0x134603e84d09c1b) (w 0x37ac15f828f1749 0x15d4123860a851f 0x17442e7804f0642 0x91c0d344e389c6)) (q (w 0x29c449d8708834f 0x15d610d81790662 0xad45b7807d023d 0x2bd437f870d12ee) (w 0x22944378ae9060e 0x126c25f84dd09c6 0x8cc2cc856f0a26 0x159c4598883059e)))))) (q (q (q (q (q (w 0xa3c46480cb11ae 0x37ac15f8de110b2 0x1bfc4bb44e3835a 0x22944378ae9060e) (w 0x36c09c81f3034e 0xa3c27184b91936 0x159c44188590466 0x232428980cb0aca)) (q (w 0xafc2e885cf009e 0x3546f081ad1bd6 0x12bc6b841a78e86 0x299407341f39212) (w 0x5740b8815b0c7a 0x26f433e8a491852 0x23ac29a875f0ec6 0x21bc183857516de))) (q (q (w 0x216411982cf0c0e 0x144c44188090f82 0x173c027811d0b4a 0x2452147c8b30ba2) (w 0xa7c37f88290de6 0x55406d81b10566 0x15fc25d839f0376 0x8dc18383bd0fce)) (q (w 0x3546ee82cd0456 0x36842bb8d1510de 0xa3c65481690c7e 0x10bc45288b303e6) (w 0x69c3028609085a 0xafc2e785d11bc2 0x159c44188d71192 0x6b46f580cb0aca)))) (q (q (q (w 0x32c0d688d71c1a 0x69e04c827a8197 0x6b625b8cb50979 0x2ef20f9c39118dd) (w 0x17ac6ab422b820a 0x7cc322428f8c82 0x37a441b41f38c82 0x2dda15fc88910c6)) (q (w 0x180c48d867d0f76 0xafc68d44af8d2e 0x22d215fc4af0832 0x162c46544af98c6) (w 0x1e0443844e3918a 0x217a2bac2370acb 0x15d441988751a86 0x12bc27182bf0c02))) (q (q (w 0xc8c09b850d092a 0x194c3f2855f0aba 0x27fc2f585c70b4a 0x194c3208e070c8a) (w 0x194c06a828f0196 0x317c0d6428f8196 0xafe21789df08ce 0x8ac21f44af88f6)) (q (w 0x17b463c844e8457 0x10b4269897b090e 0x2594115867a8aef 0xa3e1478d188457) (w 0x134c24380d50895 0x35bc43945ed885a 0x53e0a78c268c0f 0x24e231fc4d9011d))))) (q (q (q (q (w 0x8cc0b0867f0ea6 0x53e0a78b368de7 0x270414b8743092a 0x1c3611b8b868e13) (w 0x28723f3c4951569 0x242641c884f0466 0x2ba4ffca3f0ebd 0x2be04382a3091e)) (q (w 0x144c42287090c0d 0x2172303c8b706ce 0x12bc57b86070de6 0x157c42288a90cbe) (w 0x144c443855d1132 0x15dc065828f126a 0x24d446645778196 0xa3e0658577051e))) (q (q (w 0x9a60ae806f04d1 0x21044368e0916e1 0x4f410583248aef 0x8fc0c6894716c2) (w 0xa3c6dc87430c0a 0x16542bb418d8196 0x19042d28c810a26 0x12440c686551382)) (q (w 0x63614780cb0ad2 0x1ce22bbc28f1a51 0x209c4368a271c12 0x22044588d1f19fe) (w 0x173c66d86078b2a 0x195449b86410ba2 0x158c15085771786 0x32c1478513031a)))) (q (q (q (w 0x15de1478d2a831b 0x15a44cd84910f15 0x305408784b68de7 0x1bcc1508937161a) (w 0x31bc2a683f707f6 0x2f0c32a86410eee 0x63406a85770196 0x165c115410f851e)) (q (w 0xd3407c875f0b32 0x2efc510418d8832 0x210c4e088710457 0x63444b85630922) (w 0x238432a86410b4a 0x236445388b50a26 0x43c44287c3101a 0x43e14780cb0936))) (q (q (w 0x1bce0f581ed04d5 0x1c26454834d1131 0x182c2918ca700b5 0x90c0d6837118fe) (w 0x15a423f839308ce 0x16e21780cb051e 0x2d7463a8213009d 0x186c32281f30c82)) (q (w 0x16c2b181f3857e 0x15dc21780cb051e 0x121c225405b821e 0x16a087c42d09a6) (w 0x217202dc0cb0bda 0x63445a42bf8466 0x203446c88a7112e 0x12c6bf45ed8f86)))))))))) (q (q (q (q (q (w 0x181e28986068c37 0x1e2e6398c7519b5 0x1da442b499b8c8a 0x22044588d1f1126) (w 0x16942ca87698a26 0x215a2f6c5a50bda 0x220468f88411356 0x111a51fc5950a26)) (q (w 0xa3c32a8641123e 0x31aa574c5770196 0xa3c2ca87690b4a 0x1da62bb80cb00b6) (w 0x22d432a86670319 0x203446c88a7112e 0xa3c24d87690f86 0x28fa3b4c5770196))) (q (q (w 0x289251fc0cb0ac6 0x21c442d817715ae 0x158c51f88851086 0x36414780cb0ed2) (w 0x32a02dc05b15d2 0x31fa0f9c42f03e6 0x11fc23387698caa 0x16c21781f30726)) (q (w 0x16e14780cb0aee 0x10b42698d3f021d 0xe4e02d80cb03e7 0x2e244bd81331a41) (w 0xe4c2698359072e 0x35f202dc0cb00b6 0x16e02d88cb051e 0x26fa147c58b1189)))) (q (q (q (w 0x196c5e643938442 0x16e02d80cb072f 0x22644228af713e1 0x144c4d540cb90ba) (w 0x15de5a3843a88ff 0x231c42b8ad71b21 0x15da4d5c8411102 0x18a251fc513069a)) (q (w 0x2ba62418ad7854a 0x3252046c10b0119 0xd3407c89530b4a 0x2dcc6d7410b8a26) (w 0x2bdc33f4953846e 0x20b403d82570dc6 0x2fba57ac2d50a26 0x8cc57a4b4780b6))) (q (q (w 0x2c16582810a95eb 0x144c40d881f0832 0x21cc1b3870c96bb 0x2bdc44c88b7105a) (w 0x205c11b8b5c8e1b 0x162c49a88a096bb 0x16c3114b619152 0x2454085886096df)) (q (w 0x144c38986f10ebe 0x24d418285750832 0x1c342bac65f1786 0x124424a8b5d0a26) (w 0x318c4934b5d8cbe 0x12545ae870d16e3 0x144c5b0805b0922 0x12c0d785fa96bb))))) (w 0x14342828115029a 0x1c340d7c65f0826 0x1c36289805b14be 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008532686258180),(12,145138219417609),(13,145140367032329),(15,11275534473),(16,13423018121),(17,13423149193),(19,15089778950057228369924),(20,17181941947),(21,3615976216347537866788),(22,1387141674538803236),(26,13691617436),(32,14942214005766452543494),(33,544986138285875268),(34,1121528814340014256),(35,3187055),(39,13825851550),(40,207266330951709),(41,1477307135977652241),(45,128108541468858),(46,230284051237417362433218052100),(47,16107577515),(48,1387177408398270484),(54,124824616366432827151122451),(59,11363757328497979400217),(63,10182836931263069331474),(64,10182981046451145187346),(65,3547457),(70,116558635663509),(79,10256777031044749778962),(87,75263528436841002149552264),(94,31133049957880832020783129),(97,544968543817728020),(101,5152261941744786378385387212734549),(102,1612420065151172646),(104,8117553797861740069022),(106,15638159557),(108,102266796671027),(115,72241988682601064914313375),(118,13209021818475291271241),(119,76472601789878572932104347),(124,1612349146651091017),(125,37783396483962196598063108),(127,175926021586973),(133,7261736536253752511424069399814194),(134,77077064749239777877254327),(135,136903896244420),(136,65289816507438526035574920),(140,7969952822025031942296),(143,53171269989662569628597167924030169106),(147,222852178285380721557119303684),(148,7018411948854286449054533474811925),(152,130869688371029469389119510),(163,1297054836638056472),(166,88521290514584),(167,64685353719230602424000664),(171,129205368479898),(175,188186834760201105790816354310),(178,1315079681447624741),(189,1324087980348211239),(190,1324114368627277863),(191,18791727109),(192,127007418802334),(196,8781695141208057569449),(198,20605326119329350472211445822240456708),(199,8670956116224333275310),(201,8523251547150365376687),(205,140754468692156),(207,1333094629511577608),(208,31133455808773400576704534),(211,11437373169107428753433),(213,9371765743543955284036),(214,986403780672569495),(215,5050916748534385501672946221392024),(224,4036884103174352600383045021661798129329340455),(230,130857655976094),(236,1342130966160039973),(237,11585118262331840020525),(238,11807303349947760787501),(239,21475344429),(248,1058449278337654953),(249,136903896244424),(250,175925887361063),(251,10920936397035444445192),(254,777516413555760094553181618202),(258,76775645018614514270404668),(259,1153054009718202543),(261,129207784431791),(266,1135006073419169829),(268,127558852591799),(270,162730741145638),(273,11216124826914795126824),(276,97318457409704),(277,4058747620857750151209),(278,129205368488123),(286,163425616602537183589726994436),(302,1071983720075411639),(303,117112149319766),(308,828762948897120277),(310,6936804533563641110676),(314,886468435344656942433586110519),(323,7010587006258583486614),(327,128658296512614),(341,614082641722238621718240624804),(351,139650056806451),(352,8671010166567761068219),(353,107603031832668792911839300),(363,1387159816480661533),(365,130857656139819),(366,169328347815956),(372,1711436583582212125),(373,2515206976177037316018260806860804),(377,1148554810351902895),(378,139101912670395),(382,138551150198964),(383,14228742341),(384,76171108344370893684162716),(404,8117553796212539744428),(405,7859159753297432559769),(406,10920981438528873594905),(412,6937297221330591185111864796446741),(414,544996034964373574),(415,8670956105778368708773),(424,11953868503918762827842),(428,120410819076292),(429,12618036868861838139465),(431,1540278906216013846),(451,54500619650197871383622213826284421126),(454,70428267776658012605071529),(456,1076480721894891706),(457,34154442070623532225994788),(459,16980582619),(461,7527127368819182772372),(462,1058466323049578655),(473,7343049350197241128486661276581930),(475,1022656044101626310457158582276),(484,544986138151632964),(485,1612349146650951747),(491,128657693196491),(493,9445813948410941210784),(504,125732343947000001010942022),(515,1513254010252525640),(516,1513271052884099148),(522,1080978823360118984),(526,1751946989861388292),(539,15385025956970049716260),(546,17114833109),(547,1153061708380094647),(548,11437373169107630080025),(557,1032550203062307902870994173993),(561,12617996332615760011289),(562,9445854489604284637383),(565,8523364151435908554902),(569,968391031967572169),(571,8117535783464170070169),(575,463915845555757097),(588,9445881516149314109622),(597,104576695492558151838416922),(598,3858156880637452716454861192648068120201707524),(599,9187514497032605204666),(600,8154447284909244899501),(615,230284051237417362433687814148),(616,25692219556204164505796614),(621,1153042465383096521),(623,1085494517682479270),(624,1153060607660613819),(625,138554170458214),(658,1878051627853299762),(674,8117553797861740110010),(678,131404995747998),(690,138554170064950),(693,567608103822462654149554688961554375901188),(697,544989436820758578),(698,2843688058815620760501592992546063791440748569),(699,3615976216347537866802),(721,307042983576775559181114671108),(737,132507192058014),(747,37782547807641712839770153),(748,102761830983068566870712357),(758,41875550237329750529453133246753464410),(759,8892407131946815783120),(764,77380661380308926557708457),(769,237501088940082),(771,39881505357658733333429451759561973863),(781,1144046262788341919),(793,1531274456680013844),(799,995415928400674965),(803,1022646675111050293410137563159),(804,1153061708514181295),(816,138555110015096),(817,1153058409375244457),(818,544989436686442532),(819,17181958255),(820,1612420071593664610),(821,1787965337157812228),(822,1805979735667294212),(823,1823994134176776196),(824,14794631044877875544068),(825,15089787958356128956422),(826,176480005619765),(827,138552223965370),(828,544986138151632969),(829,1531274456680013892),(830,3547447),(831,227055728476210),(833,3252489),(834,544987237797502998),(835,14499483139698522718212),(836,14610163604140780027908),(837,14794640053176776130566),(838,14942204997467551956996),(839,129660910084843282132140099),(840,14351918195407746891782),(841,1477228511432826888),(842,27808503967444253712728089),(843,233103042428978),(844,231453774987314),(845,118210788769875),(846,235302065684530),(848,2367765),(849,3252501),(851,3186967),(854,3187039),(855,846820508001719015980996902967),(856,2793753),(857,3186971),(859,3514711),(864,1058443780376805540),(865,3186983),(867,3252519),(869,31133455732189664775536648),(871,544986138285875220),(872,140754199945369),(873,3547433),(874,3186987),(876,140203705950383),(879,3285297),(880,3383643),(882,1396149973036736534),(883,3449141),(886,3547445),(887,103912238424156),(889,815249400968618132),(891,1400667318371532822),(892,544969643463589910),(893,3383611),(894,3416379),(896,1616822506151526422),(897,3187007),(898,14905252970223303507998),(899,11806425146921314607145),(900,139652205445189),(902,22747306783854769169811775527030805143484988448827),(903,3088727),(904,3416411),(905,229254751731762),(906,169328750534697),(907,3252549),(909,544986138554310729),(910,100063678734341),(911,8670987630975558926500),(914,8043600154838470156311),(918,31133308234820810900430901),(919,3449173),(921,118761685950662),(923,12618036865013211799574),(926,65289853509026811628535944),(928,15168323765),(929,15772303541),(930,229256563753019),(931,9371783757939310239764),(932,16107151365),(934,13209012797537443446854),(936,131957099831408),(938,3416421),(939,3449189),(940,1333127614860410888),(941,1148521271623303343),(942,33249260510082084213694514),(944,14315182349739825954820),(946,3416427),(947,1787979085415235588),(948,140204444278935),(950,16108044413),(953,3481969),(954,127008023158985),(955,1080995317913796767),(956,17047568509),(957,15973834939),(958,1071983718733234334),(959,208915598516284),(960,128655075287094),(961,1396149973305188390),(964,1477227412391010374),(965,1153061708111536311),(969,8560329705974331408550),(970,229255087276082),(971,209463542431794),(972,14610172612439680614406),(973,66527366365234),(975,4612100382582012002345),(976,1531274456545771597),(977,3088713),(978,195719982514212),(979,1531274456545697812),(980,76775645036653104183443577),(981,3383639),(983,51509674140279809521450803599419424772),(989,13208364209366475923529),(995,1071984270166999209),(1009,2292105426830165765949484571869188),(1010,15705358435),(1011,140754199961753),(1012,208915598581789),(1014,12544168813477774123033),(1015,1032513932521261816584677580850),(1016,12617996332616565383199),(1018,1121500773102297254),(1020,124258908332215),(1021,120960709206164),(1022,1153061708514189495),(1023,8634067138824441004186),(1025,968389381894693023),(1027,140754602614943),(1029,544986138151632973),(1031,11437373172956055117849),(1033,188572821504050),(1137,1044962122311188649),(1138,66527030820914),(1139,3121493),(1140,14462598659850004201478),(1141,255041944849009795357267329028),(1142,2089281327771555914135819929124868),(1143,127008023134409),(1144,1058466873409683663),(1145,66527366266918),(1146,66527836299302),(1147,2809977),(1148,3383607),(1149,76171477256712379035877500),(1150,1387141674136051732),(1151,188186834870841032338734891012),(1152,14124589081768713752743324105119416324),(1153,1751936540138848260),(1154,3800452668132514504777),(1155,1582216129875072045039775274549252),(1156,4340881364374100580632849967185979),(1157,210470662604424519479910858758),(1158,1148557009912471767),(1159,1878051627853299732),(1160,129208120131762),(1161,215420307399717210549720915988),(1162,11437373172956055093273),(1163,3481957),(1164,140203705983135),(1165,3481959),(1166,2941239),(1167,1148556459552661711),(1168,3791545930403322106763063441053969913460342788),(1169,1544788553761251383),(1170,140204713058511),(1171,140204444623086),(1172,1148549312122773662),(1173,136904701427881),(1174,130857655943355),(1175,16980353196),(1176,136903627808918),(1177,140754468577483),(1178,140204444623083),(1179,140204444156057),(1180,1603335349118509092),(1181,3383655),(1182,255045269358160792482652389396),(1183,1387177408666705956),(1184,13208364211565834723401),(1185,136905372795096),(1186,136905372786904),(1187,1121496924677259414),(1188,2531449),(1189,1540287703517159503),(1190,108211478892380371997573199),(1191,544958097450631176),(1192,544975691784421384),(1193,3800470677031586553897),(1194,828762948696719399),(1195,1860040527677153333),(1196,13208364209366475857993),(1197,66527030706212),(1198,140754468430005),(1199,2924853),(1200,3800335553099242700820),(1201,1121523865061073065),(1202,3416405),(1203,140754603090151),(1204,4612095892726682656793),(1205,1607831801718931476),(1206,3514709),(1207,1932090974889607188),(1208,1040432131384615062),(1209,186931338715141),(1210,3407993),(1211,1414164371814653978),(1212,140204713058535),(1213,14698586266),(1214,544968543952085028),(1215,2547833),(1216,616564567463073759923684302996),(1217,14430150806),(1218,102266795630643),(1219,2548021),(1220,136905372655817),(1221,3416445),(1222,3121529),(1223,68727597662268),(1224,1153061708514517182),(1225,169881123831858),(1226,3481897),(1227,208915598639163),(1228,12544177830023884349465),(1229,140754603040951),(1230,186922815889413),(1231,1139515171880214682),(1232,1121515067961417897),(1233,28254912760),(1234,2629753),(1235,66524614721568),(1236,3449209),(1237,72544035516921255206125680),(1238,8117540287063797637321),(1239,1040450275608436886),(1240,1153058409979510985),(1241,3514649),(1242,1607825203843858440),(1243,1153058408301502617),(1244,118761685434451),(1245,1071984270165958695),(1246,3416373),(1247,2287666510258040602660),(1248,1153058408301519029),(1249,1153058409979633880),(1250,15704498181),(1251,113262516822174),(1252,8892402627248079429833),(1253,140754603008207),(1254,8781695141208057634985),(1255,196819494158374),(1256,1612345297286537254),(1257,196819964190790),(1258,1040432681274720406),(1259,1121523865061089461),(1260,972895730905194646),(1261,102763159162152673310318617),(1262,23892639749),(1263,120411020517526),(1264,3481929),(1265,544982289659494420),(1266,828762948696875158),(1267,13135613054937746448420),(1268,71939646596776409353797790),(1269,1153054009248186521),(1270,140204444573927),(1271,140754200363223),(1272,29622077164319030540410921),(1273,14832795845),(1274,136903760986184),(1275,140754468642997),(1276,132506722295983),(1277,70126220762173494508462216),(1278,860289795624386721),(1279,888906238060421012554649059364),(1280,11363577188362316300313),(1281,208915598639157),(1282,544986138151632916),(1283,130857656180938),(1284,12618036868861838114889),(1285,12544200349122673680409),(1286,274854729019061305799199555590),(1287,14315015698961427202052),(1288,8523251546600273944726),(1289,169328750534692),(1290,4464526443738177118233),(1291,1441184320042999840),(1292,1153061708514156719),(1293,1396163716932083743),(1294,29621818855846707108134953),(1295,140754602647735),(1296,13208364209366475661353),(1297,1153058409979224233),(1298,93701049016916505224691750),(1299,12617964804669589348377),(1300,1769950938648330244),(1301,1261037034668236822),(1302,215427259202817858582060670998),(1303,140754603040999),(1304,1396146124611698710),(1305,170428262178838),(1306,11363577184513824161817),(1307,1616842849465811012),(1308,1153058408234393753),(1309,1697889498803093526),(1310,13208332681418425950249),(1311,3800443657084633423922),(1312,16980517084),(1313,1396148323769270294),(1314,11437373171306787651609),(1315,17181941821),(1316,1387141674270367780),(1317,108208159095515022501929030),(1318,1387141674136125481),(1319,65289853400927223680278664),(1320,170428262178854),(1321,1878054926186668085),(1322,1711496513744511068),(1323,1711436584052023349),(1324,12617996334815924117529),(1325,68727597662261),(1326,7822248249102035091608),(1327,1148554810352271576),(1328,104465954169001),(1329,120410953269398),(1330,112712626946228),(1331,1076469725167837367),(1332,139103053717676),(1333,139101912670389),(1334,127006345191574),(1335,8523251547150365376681),(1336,196819964190758),(1337,108211478923908318168162326),(1338,981901272838471763),(1339,131955623436372),(1340,124259512541362),(1341,1139515171880214698),(1342,138554169589859),(1343,990910679036272800),(1344,767592950577887103354531102742),(1345,17114316911),(1346,140203505017022),(1347,579420623739227657459282935914),(1348,7822104082230603603991),(1349,9187383865151929393302),(1350,1153058407294771353),(1351,131957100544084),(1352,8670987631525918818479),(1353,950363987597811866),(1354,1540282755714834502),(1355,98966449619093),(1356,1071985919434211494),(1357,1396176911071592495),(1358,1711436584051974173),(1359,8855513644349823475886),(1360,70125667467947571359850649),(1361,1153054011328946352),(1362,1071985919098839247),(1363,8781690634858913194150),(1364,886437612311621326649788104756),(1365,128656686538949),(1366,1153058407294886041),(1367,1153058409308422345),(1368,139650460467263),(1369,1845887460767726323996291728719876),(1370,1153058408301519001),(1371,1153058408100192409),(1372,1878059873988993079),(1373,66524413337641),(1374,1148554810352115913),(1375,1441214007326769193),(1376,1657386792661942313),(1377,1845904795555053787171227095318532),(1378,7932955736791659724953),(1379,104465954169007),(1380,2089281327771039405301756061679620),(1381,1878054926790713394),(1382,1878059874593038386),(1383,972895731106373785),(1384,118211795673241),(1385,1032507282617525124442947469353),(1386,1153058409375523029),(1387,1121523865060974745),(1388,1085496718383702214),(1389,1531273906789957709),(1390,140754468692181),(1391,544968544220520489),(1392,12101424440460393652249),(1393,10920801280799883444249),(1394,1387155418031472669),(1395,1387155418434150429),(1396,1121523864993865881),(1397,1540282755446382614),(1398,15973834925),(1399,1333126515751460900),(1400,7708093141928742799308539774328882),(1401,196825936937063),(1402,5152261941743015243220596589813813),(1403,139652339761235),(1404,1603338097897578532),(1405,12101446958458664722457),(1406,1261054626854281224),(1407,128654940856372),(1408,1540292101295194191),(1409,31132976130364993576517673),(1410,42540184500267099669719219820374335538),(1411,1531274456545533971),(1412,1121514518809600153),(1413,1121516718168400025),(1414,113812272791734),(1415,14315236392935354400772),(1416,7859128224800700661913),(1417,8781690634857772146863),(1418,193132549993065123368197554182),(1419,12101392913613734617113),(1420,15772303538),(1421,15772303543),(1422,1477242805352472646),(1423,128656552321223),(1424,128106796474565),(1425,1121523315238387913),(1426,1540282755446382662),(1427,8117535783464169840788),(1428,990910129817362633),(1429,193138595729098439827742834692),(1430,13624737989),(1431,1333126515751460872),(1432,72544220132995625156960456),(1433,1878059875398467634),(1434,188022327492615),(1435,7822248250201748045976),(1436,140754602434719),(1437,139102651064468),(1438,13134464626585258762260),(1439,121510330695877),(1440,117661368910023),(1441,120411020501140),(1442,1441214007326769199),(1443,9187564042676088553656),(1444,544968543817842708),(1445,139102986395829),(1446,12765570287955625025562),(1447,990910679573217349),(1448,8892389116999288766630),(1449,1387141674135920659),(1450,9187518980837935972488),(1451,1396146124410445846),(1452,14462675240287337824262),(1453,100065961246871),(1454,23021427558809359483337686284364792821058634571835),(1455,120410953392328),(1456,1121528812594503764),(1457,17181941973),(1458,1387163115082653732),(1459,1135009372893577279),(1460,4612194981814089474089),(1461,855786745484386458),(1462,139649251450917),(1463,9445854488505041486010),(1464,9408961006404600045654),(1465,170980635459634),(1466,26297272829388478740840473),(1467,93700237423229859704143944),(1468,75264524574546076341141640),(1469,1153061708514189499),(1470,860289795624386715),(1471,210470662272342588258800156676),(1472,1724175668055703886471264297074692),(1473,1121515067961442473),(1474,26297272829387928985026585),(1476,1121524415085543584),(1477,37782141979269342450565145),(1478,245135098992517561557031370756),(1479,1333127614860410916),(1480,1153058408301404313),(1481,1153058408234295449),(1482,1751954682080706564),(1483,17114800191),(1484,140754602647711),(1485,8892389116449197318345),(1486,93090719587568061463805988),(1487,544989437089210418),(1488,1085496717980688559),(1489,169328347856941),(1490,17114833086),(1491,968389382095708310),(1492,12545227169837714227229),(1493,1531271707766693965),(1494,17114833134),(1495,103366957998188231062380569),(1496,66527634800690),(1497,968374537346662553),(1498,3800452665383399792690),(1499,990912328840544404),(1500,544983389171138582),(1501,544994384287326263),(1502,307037240588836579333829165060),(1504,75264524651094624347521176),(1505,17114800318),(1506,230905831194677),(1507,4612100382582012002324),(1508,4612231000715101093913),(1509,1121523315305283753),(1510,17181941979),(1511,17114833115),(1512,17114734830),(1513,170980971003954),(1514,1144045709810909342),(1515,1531292598890307604),(1516,1711436583985127484),(1517,1139513522209980564),(1518,140203907727550),(1519,1878054926387961875),(1520,855784546460942375),(1521,9445705857618616221848),(1522,140203705983159),(1523,17114734827),(1524,140203907686590),(1525,131954214576300),(1526,140203504820414),(1528,13134523170631635591189),(1529,140204713058494),(1530,140204444393656),(1531,99135717566478937183559705),(1532,195717969240100),(1533,9408807852129016660127),(1534,9187564034978299281544),(1535,140754200363209),(1536,139104932921545),(1537,3136315827835799674905),(1538,129208119943343),(1539,3210116314929519992857),(1540,140754200355017),(1541,140754200436937),(1542,10330568524683647590420),(1543,108209781791925588034134052),(1544,1540278906820091926),(1545,17114833116),(1547,1148547113099509926),(1548,16980517077),(1549,103916332368027),(1550,614090803668837666171980791862),(1551,544987237797478470),(1552,1148520721666203814),(1553,124259244089522),(1554,7896035226496384942232),(1556,1396149973036736550),(1557,169331434946613),(1558,1032561981787847661557481783300),(1559,1085494518957334697),(1560,14430150854),(1561,1153054010523689161),(1562,1896052830545289252),(1563,544989437089194034),(1564,140754468429997),(1565,16980517051),(1566,1121517267924459716),(1567,229253677727781),(1568,1121523315305259177),(1569,140203504656559),(1570,1387177408398270500),(1571,112162871140533),(1572,129207784521915),(1573,1153058409979240617),(1574,574473699433001613256558190728),(1575,13135468926553383272468),(1576,8117540287063797440665),(1577,29621892683356498238521369),(1578,136903627808966),(1579,11363577188362316185625),(1580,28715308981086772334297094),(1581,136901614297225),(1582,1396148323769171990),(1583,126457461932231),(1584,15772238011),(1586,972895731106373791),(1587,131405465313438),(1588,130857656017066),(1589,17114800366),(1590,574474002033287802400930152614),(1591,8855513644349823500479),(1592,77078319019720707825705013),(1593,1153061708111470767),(1594,140754603040975),(1595,933482959843973777847433003106),(1597,1387141674270367785),(1598,131953475952692),(1599,140754602746007),(1600,131953878605882),(1601,986403780672569502),(1602,860289795624386711),(1603,837768498012176421),(1604,846827157684301983855143534674),(1605,136903627784390),(1606,8560329682882372378760),(1607,97318457401512),(1608,77380144857964061526417576),(1609,77380107883402326869377224),(1611,9445818447612186329257),(1612,140754603090127),(1614,1153061706769293465),(1615,17047715953),(1616,88521290481813),(1617,102265051635863),(1618,140203236245679),(1621,7896039730096213573783),(1622,14832804012),(1623,990909030104400020),(1624,136903627784342),(1625,65289927178883674611581077),(1627,1080962874132111419),(1628,1135028614817333413),(1629,77380661267709588615381144),(1630,633902377732270767437392593078),(1631,17114734782),(1632,544989436485001269),(1633,968391031027835033),(1634,1148557009375371451),(1635,8670960626972128403628),(1636,544983389372465174),(1637,9408915964910835785879),(1638,68727597662267),(1639,117661771563207),(1640,140203236450487),(1641,1040435979809628329),(1642,188182603630526434778317717508),(1643,131407411994782),(1644,12766061181414587195474),(1645,1148531167496429742),(1646,140201558532279),(1647,140754603008183),(1648,140203705950367),(1649,3501340871579871807335051175619423905853259780),(1650,626462647500465537906331951257),(1651,66498853138122536416911446),(1652,1153061708514050206),(1653,12544767872495180750916),(1654,132507192090782),(1655,544758000333977082968624504882),(1656,140754468380845),(1657,13208350698567593484326),(1658,13208350698567593484329),(1659,9298194960917522522197),(1660,421967250374600801396843684066801486004228),(1661,129207314800827),(1662,1148550410896343248),(1663,8855473093253559672903),(1664,138555110064248),(1665,131957100281908),(1666,138554573144188),(1667,16913400042),(1668,128657222672470),(1669,102265185853589),(1670,846777347407716521),(1671,140201558532283),(1672,139102986535099),(1673,76170812957749643903467588),(1675,15503868082),(1676,17047716074),(1677,963886880972759098),(1678,1053968770869780564),(1679,1080981572541087827),(1681,139651869827258),(1682,544992185599828018),(1683,990912328102305951),(1684,17047617661),(1685,17047716080),(1686,77380144857950867386892456),(1687,17047617770),(1688,1085498365973184710),(1689,1058449278673223853),(1690,6936791021115222990996),(1691,131957100331066),(1692,623994323983120708371173310585),(1693,15503868091),(1694,8634067138824709456069),(1696,77078356133926475786838202),(1698,918837140468826260),(1699,126455917600820),(1700,824258248618221716),(1701,136355548995704),(1702,767593554413274295213503209522),(1703,1117024657372807275),(1704,140754602680495),(1705,7896044216645155479575),(1706,824258248953856148),(1708,1135024768069632083),(1709,14832853164),(1710,113262516879511),(1711,8634067138824306417818),(1712,77380661281220939132428446),(1713,8670965130571822882989),(1714,14832853189),(1715,120410617741509),(1716,75263454609335059444170908),(1717,120410953392278),(1718,544996034964021289),(1719,3800470670434516787241),(1721,131407344656581),(1722,15503868085),(1723,6936804533563976687785),(1724,77380107865382430398734487),(1725,64685132263725575643144350),(1726,131956831395942),(1728,8338730057169554972838),(1729,841875396936855634204349661252),(1730,93096143358191336641937428),(1731,1878054926186668087),(1732,1116992771199557683),(1733,544982289659494429),(1734,954863182198333499),(1735,1080963973643755579),(1737,4464494916890578559001),(1738,9445813948410538221719),(1739,846820507485345285507434299446),(1740,1153061708514549950),(1741,6937178365188342412731275467743314),(1742,419274402109605202848720471413712147021840),(1743,846777347407683748),(1745,93700606493217122753052731),(1746,13909205359683929710617),(1747,1441203012076175389),(1748,990909030104211609),(1749,963872586918969395),(1750,102266662002749),(1751,1396172513293557801),(1752,8486475169637231820950),(1753,75263454537274166670033052),(1754,1035927976698961979),(1755,11364230276286700634171),(1756,76776087785532469097709736),(1757,12618036865013413126166),(1758,113262516986039),(1759,1153061708514320574),(1760,9298122893429356421191),(1761,6973698017312745242760),(1762,120410818912409),(1763,1153054010456580297),(1764,1071985918763294931),(1765,1878054926186635317),(1766,1153054010523705545),(1767,88521290506392),(1768,10805797016),(1769,421967250557172199599577386624103122780164),(1770,118761685827607),(1771,196819494387719),(1772,1085496717511073988),(1773,140754603090155),(1774,139102986535093),(1775,21475344401),(1777,7969916788280345002120),(1778,129207314784443),(1779,132506923417758),(1782,1441185969578876976),(1783,36573142359167619555549221),(1784,21475328017),(1785,1873531533537984550),(1786,1860040527677186101),(1787,3615868116210773565476),(1788,103366643761306),(1789,1297054836503805975),(1790,1751958532250755109),(1791,544758907139085350017688649883),(1792,15495544278082228994074),(1793,1153061708514123951),(1794,1148550412171329694),(1797,1711499812279394396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462923,get4 s2462923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14140678d6516f1 0x2de632f841313d6 0x1d7c5bc810b16ed 0xa9406c87130de2) (w 0x16c20c870d0546 0x42e2898b610cbe 0x2d740858b71116d 0x24d4271410b968e)) (q (w 0x42e08588cd09c7 0xa844b289991091 0x2f451388330e72 0x6ba386c34d06ce) (w 0x206438688750922 0x6be43c887d00b6 0x36441985d710e9 0xa8c1528b791092))) (q (q (w 0x217c28981af092a 0x2d84085887d1a36 0x1ff45e1410b968e 0x2bd442e41af8cbe) (w 0xa5c14e8b61035e 0x2ff20d7cb470216 0x2dd444783410922 0x208c20c82331806)) (q (w 0x6bc4568853107a 0xa6c14b8b6105aa 0x2d1c0858c5b053a 0x300c5ff8874835f) (w 0x346c42488331032 0xa5c14d829d035e 0x2d8432f805b0216 0x4d40a6410b968e)))) (q (q (q (w 0x14342828115026b 0x11a4257841316f2 0x197c085842f08f6 0x300c43a410b968e) (w 0x12be4198819035f 0x2dbc2ebc6551a51 0x188a386c4910216 0x8dc5224af58caa)) (q (w 0xa8c2ca89aa948b 0x181c24a862b054a 0x2d1e386810b00b6 0x181c6dc849515ad) (w 0x42c02d8b470caa 0xa5c31246078e1a 0x126c2f68640968f 0x42c694805b168e))) (q (q (w 0x1c3408586070bae 0x221a2f6c10b1afa 0x2dba303c49115ea 0x42c2eb85ed08f6) (w 0x11a43b48c8a8217 0x15d22ebc42f08f6 0x63446c8c99088e 0x124424a88971056)) (q (w 0x195432085a50c46 0x1f0c442805b0936 0x42c46588a7101a 0x10642898b04831b) (w 0x22d40c688e08aeb 0x175c470418d8216 0x1892085c10b031a 0x5442bf418d854a))))) (q (q (q (q (w 0x142c6e784ba8baf 0x1c3620385e68bdb 0x226a3b4c07b1225 0x1acc07249139512) (w 0x95c6fa86e29513 0x2d7632c8bcc960b 0x29125b0cbcd0215 0x218a5b8c23716e6)) (q (w 0x2de644d881d148a 0x1c4a357c6af10d1 0x196c5b04b878fca 0x16a4474410b8216) (w 0x16ac0fa853696c3 0x2f3622b8ce6977f 0x972239c42b08e5 0x8c4521425d8a42))) (q (q (w 0x43618c810c97df 0x33d25fec42b19c9 0xcc1cd4c158a32 0x309e0e88c688737) (w 0x3c21c6c2470719 0x11e465e40ef81de 0x24862cc892081e3 0x9e404e809b19f1)) (q (w 0x33c4497863498b7 0x12aa63cc65d18c7 0xa7c5fe44ab8836 0x53e217814e97fb) (w 0x2d8a3b4c2310ed1 0x1f421e4c958cb6 0x329e18589769937 0x2a8624984131541)))) (q (q (q (w 0x142624981490a11 0x10f458381d51201 0x17ca480c4bf1ab6 0x157c0c64ca98abe) (w 0x222c1678908996b 0x1c544c38dae9213 0x19263298648930f 0x20b2654c2251951)) (q (w 0xc7c3244cbd9402 0x2da65b488388c93 0x2b5a672c75f1479 0x339e24b8ad78ac6) (w 0xc74678c0eb02ad 0x18d267cc04f19eb 0xdb41e544e189c2 0x345611088448797))) (q (q (w 0x33e2690cbe510d9 0x37946234d3f9886 0x13c07582c91a87 0x7445d0857b0b76) (w 0x19aa6abc2410a46 0x194c5114d658472 0x35fe0a882c49ae3 0x12f24f2c0a513c9)) (q (w 0x160c4364d9196b6 0xf5c25c4da190d6 0xa6c5c143d7897a 0x368e6d188809707) (w 0x119c2348c5f1b21 0x92458c4db9885e 0x373e053804e9633 0x344a6f0c58b10a9)))))) (q (q (q (q (q (w 0x37964538897069a 0x2ba2581c2311605 0x2be44654de98abe 0x210c6d7887095f3) (w 0x61c0db4deb910a 0x20044834187844a 0x1382112c7bd0fb2 0xc418144e18cb6)) (q (w 0x7440aa8d5f0fea 0xb2c5b582c71ab6 0xb1e0758245062e 0x141a3fac231178d) (w 0x4dc0258d271662 0x2cc66e48b18920f 0x3ac5b5cc270971 0x12c02485dd1662))) (q (q (w 0x3182598c4e11a32 0x36f225ac157096a 0x346458c84b519f6 0x2f546134bc789c2) (w 0x2f1c68c8b19096a 0x331a25acb3109c2 0x8c45004b319ab6 0x331e3718a48978f)) (q (w 0x188a67dc7691059 0x12545c88dc98ad2 0x12d625a810a9c0f 0x53425c81131525) (w 0x17c2089c50b1ba2 0x177c09f86230a06 0x6346258cf1015a 0x3ac025865f0abe)))) (q (q (q (w 0x21cc67d885c815b 0xb2416688a9116e 0x13f425c80e70c12 0x3ac32f85f30bf6) (w 0x39e1ab8dd9060a 0xe7430286090e3d 0x39c11381a9034a 0x63462586230c4a)) (q (w 0x2b425a865f0abe 0x157c4a140ad896a 0x104427e8d5e81cf 0x177c07385f1027f) (w 0x197c02580eb015a 0x2a8a056c4b50abe 0x10340898d5b044e 0x312c0568327009e))) (q (q (w 0x12d432f855f031a 0x2b625a865f1446 0x32a40c6c5bd1a31 0x12d40568c3b0cbe) (w 0x12c67885de815b 0x7940f682c4834b 0x125431141a98452 0x20aa1abc4b50cbe)) (q (w 0x225c42d8843180e 0x1de2281c8b5114e 0x13c20685f10b76 0xd5c281865f058e) (w 0x16f625a8c3b015a 0xd5c2de82a70c49 0xd5e05684b50cbe 0x17cc0d28aa3009d))))) (q (q (q (q (w 0xd5c12080ad0352 0xb222dec4b50cbe 0x17c42088c471922 0x355c2ef45f38482) (w 0x12c07585f31287 0xd5c5a385bd064e 0xd5e05684b50cbe 0x6a4027840d0bed)) (q (w 0x30ec32f8245058e 0x44c24a85048b7b 0x21141708b028227 0x22a444c887310ba) (w 0x16f42f9cde5119a 0x16f625a8c3b015a 0x1fe405581590521 0x12c42f982450fce))) (q (q (w 0x17ac0d281131ab6 0x2b41ab865f0b7a 0x34c20acc4b51876 0xb245c484b306fa) (w 0x7b401781e5029a 0x13c20685f70452 0x197c12287e7058e 0x2dac6af402f9876)) (q (w 0xbc2f941a581d6 0x12d461d80ad06ae 0x12fc06588a8805f 0xfec2dd85ed0fca) (w 0x197c3f382c7009e 0x2b41ab802f0bd6 0x2c62065c4b51876 0x177c5c48d5b1ac6)))) (q (q (q (w 0x32c193804b026e 0xd5c0ac802f0bd6 0x54c3fc402f896a 0x1f9c14b814f166e) (w 0x53e0d485f68197 0x5ac6b441538482 0x2e2426a84d91ab6 0x54e32f8153026e)) (q (w 0x197c0a98327029d 0x5446d9414f8482 0x3ac0d282c909b2 0x10340278c470482) (w 0x32c1ab814f0822 0x12d432f80ad005e 0x53e0258942815b 0x13646238d7f1ad1))) (q (q (w 0x53c193811309aa 0x90406580ad0bd6 0x12d432f8357005e 0x30ec3bd8d18805f) (w 0x30ec017818d096a 0xbd2017c10b096a 0x196c26b863909b6 0x2b60178d2b0922)) (q (w 0x217441682e10ed1 0x32e45488b710e6 0x4dc286411391c2 0x2b432f89b0829f) (w 0xbe085802f0922 0xdec6e8840d0a19 0x12f432f847b1616 0x10bc645898918be))))))) (q (q (q (q (q (q (w 0x1434206837a815b 0x189c0568db9018a 0x11a4645865f1312 0x12d4056c42f08f6) (w 0x197c65a402f805e 0x5661b3872c82a7 0x343a0b5c2a3126d 0x19543208bc3123e)) (q (w 0x2dec017810b09c2 0xbc08586551786 0x15241fe854a805f 0x6361bc892a8217) (w 0x6962a58c670a8d 0x20b20d4c5cd009d 0x226442e88451806 0x15342a442299152))) (q (q (w 0xb220d2c1a5138e 0xfe412e41c5838a 0x345c01742c787f6 0x32c28143578492) (w 0x241c31f80d28197 0x63401180cb092a 0x4dc09e8305005e 0x44e54581128197)) (q (w 0x216c10a82310725 0x34a446c88711086 0x4f418280cb0226 0x350c01781a5026e) (w 0xc5c07582c9059a 0x9241ab842f034a 0xbc27082c103a2 0x56c176833e8227)))) (q (q (q (w 0xb2461385430196 0x36f40e8824901d6 0x10bc2ab84e10582 0x32e01781131a76) (w 0x32c02785cd0ef9 0x155c69d842f06f2 0x341a065c02f0226 0xde2065c0cb09c2)) (q (w 0x15ea089c6230922 0x10bc08942c18392 0x16dc56c82c11662 0x311a089c65f0aa2) (w 0x4dc153850b09aa 0x8640aa82c90596 0x4fc0c683790a96 0x18943118491092a))) (q (q (w 0x13c07583d7085e 0x197c089824913f2 0x32e01780cb0aa2 0x32c68385cb1549) (w 0x322a089c4e1005e 0x300c449413f86ee 0x228c68f88271082 0x203c416418d90ae)) (q (w 0xb2e45b885d10e6 0x197c2e0840d0be1 0xbc06581130aa2 0x1522065c02f0a42) (w 0x1172089c209041a 0x8a2104c8b11a3e 0x27e4027420d95ee 0xd5e18d8ca4867f))))) (q (q (q (q (w 0x29ba1bec65b0c45 0xe4e0c5829b18da 0x28f20c4c5cd0311 0xd9c0bb80990e02) (w 0x12ce2b186228963 0x34f408744b58916 0x21f226dc42d09a6 0x180405e44e19b6e)) (q (w 0x123c5c840bd8962 0xfec26984b68a07 0x136e21684db0c82 0x343a2a1c48716dd) (w 0x16f632085bb8b9e 0x2e642de8bed009d 0x136e26d85431886 0x2f22a1c29b17e9))) (q (q (w 0x5844ff40bd8a26 0x177e2898231147a 0x136a2f6c8ed1461 0x91c68b44db8caa) (w 0x18fe2df89268be7 0x351417681e70591 0x151432241e78482 0xf5c0188ca28a8b)) (q (w 0x2bd20d6c1ad0786 0x122c26d87018aae 0xb845a4448b83e6 0x1cb62df8bd089b7) (w 0x2b723bec9771109 0x1cb468389078ca2 0xde44e38c16923f 0x25ec4788a850276)))) (q (q (q (w 0x247e216891f09a6 0x24a40d68d0f0c95 0x25ec618813906ee 0x6b648f842d1ad6) (w 0xd5c5528919009d 0x37fa494c5c90a3e 0x35ac4bd8471027a 0x24a42168d6709a6)) (q (w 0x6b60d6891f150a 0x13c0e58d0f0589 0x3e444b41cb8492 0x15ac479491f916a) (w 0x16b450d83670462 0x225c469887110b6 0x232c3e1880d116a 0x1f943c288f90f0e))) (q (q (w 0x89c0b681b88ad7 0x16945f2856a8373 0x183c3c6891b0f76 0x225c46988b50a32) (w 0x15ae48381ad1196 0xc0c01a83b90395 0x36143df805c8607 0x161411885911be2)) (q (w 0x20c5548a0305c2 0x1e444c589bd1236 0x307430887870f1a 0x304244844c80bb) (w 0xa246bd8291055a 0xc641fd8d7318ce 0x172494c24517ca 0x10cc24d830303aa)))))) (q (q (q (q (q (w 0x15ac48380e9035a 0x25ec25b80eb1252 0x176216848b09a6 0x134c2168b2d0899) (w 0x16a41af85ec8607 0x209413a809916a6 0x286c18184891a9a 0x246c47c87ab00de)) (q (w 0x1e343c28b49137a 0x184c17082310f0e 0x22bc44888cf10aa 0x17446287bd1002) (w 0x24a42b581ad183a 0x134c4bd84b701d6 0x374202ec42d0916 0x134c67e850b0912))) (q (q (w 0xf0a13ac65712f6 0x12dc13a8411081a 0x34e2181c42d09a6 0x6b448383030b16) (w 0x2f943ad8a9e8787 0x5142ce88fe889b 0x289c606835f084a 0x3072285c3670132)) (q (w 0x72c130850b158e 0xee4687804f00de 0xca401a8bb7078e 0x122c21684d3096e) (w 0x1ef44bd80e901d6 0x209445788010fb2 0x1e3c4d987850f56 0x23146e288cf0c1e)))) (q (q (q (w 0xc3c47641cb835a 0x16a429c89150653 0x29cc2fe8601084a 0xd9c04c8a2706be) (w 0xee42268c1c8773 0x23e43d581cb05da 0x183c3c687851236 0x200445788cf104a)) (q (w 0x12dc1e188c50f7a 0x904245842d09a6 0xc0c02e8dc51a72 0x224202ec1ad120e) (w 0x34e402e88930b0a 0x17648381ad0606 0x9d42068aab0a89 0x241c02e8d070cae))) (q (q (w 0x17621684d3096e 0x23742c2830311ad 0x241c245805d11a2 0x134c25b8c5f1862) (w 0xa2a02ec1ad085a 0x5c44e741cb852a 0xc0e07c887884eb 0xee62e783bf1259)) (q (w 0xf0e02e8c4319f2 0x134c1e18d6701a1 0x247c46540d1885a 0xc0e18188748787) (w 0x31f452b83d31b39 0x16941e18d7d0606 0x4ec219849b0c96 0x122467a839d03aa))))) (q (q (q (q (w 0x246c3c389bd1316 0x2784029878f1366 0x2d7c483860f0f1a 0x3440998507035a) (w 0x12dc1de841512f6 0x10b402e84d311e2 0x225c4e888b481a3 0x1743a180d0835b)) (q (w 0x34602e8be7085a 0x122c06889071a01 0xe9202ec05d17ce 0xe962b380d1803e) (w 0x22021e1c38f0365 0x113646c885705b2 0xa421ebc3f907ad 0xd6402e450b848e))) (q (q (w 0x5340638b4286b3 0xfe428383a70212 0x2aac06a804b0816 0x12144bd84b706b2) (w 0x31e02e842d09a6 0x20ac42d844910e1 0x274c46540d5916a 0x1242e881cc8213)) (q (w 0x179c2268d848093 0x2bb42d281f1042e 0x1e1c3c689bd0ee6 0x36406b86110552) (w 0x32bc58d806f152e 0x4e41ce84b7077a 0x141c200848b1a02 0x12144bd813305fa)))) (q (q (q (w 0x31c2698cf500ba 0x141c1cc8907085a 0x12141ac804f0266 0x10b426988f10092) (w 0x736063897b00ba 0x732024c049009d 0x31e063842d0e86 0x371a0e6c3d70979)) (q (w 0x17602e80c70cae 0x1094300832918b5 0x7c6484884e818f 0xaa6450858b114d) (w 0x29c217ecc770c1d 0xb4434343298b56 0xcc40eb82b286b3 0xf2c3d741d785a2))) (q (q (w 0x1e343c2891b11f2 0x32ac14842b38c32 0x2e1a144c23f0512 0x9cc29c4399846e) (w 0x146417e439d9772 0x49c13c42fd91a6 0x23e42c88593056e 0x1e1c3c280510dfa)) (q (w 0x218c16a8617046e 0x1fcc45388771142 0xb5457841278f6a 0x11264c586fd07af) (w 0x15ca1ebc23707ad 0xd344f1444d8462 0x3c66487d28917 0x26c60845458026)))))))) (q (q (q (q (q (q (q (w 0x72a2b5c6911206 0x29c20e5c23f0142 0xdb461645ed82f2 0x99229ec53d04ee) (w 0x2afc0bd475b853e 0x1c8c1d981bf0562 0x8ec51480030d8a 0xe33f823b1656)) (q (w 0x49e43b8d8d024d 0x2392158c3210395 0x26c5ab43b394fa 0x1a24507866b0ad6) (w 0x221411b83b28ad7 0xbf617e88ca8767 0x63e18c8bed031d 0x15ac35a80e503ad))) (q (q (w 0x8dc13c809b0cda 0x75e66d8a8481cb 0x1e1a362c2330575 0x1ebe30b82370fde) (w 0x17b23f7c2370f35 0x73453145ed8b56 0x1fce217813d0276 0x1182478c0a3174d)) (q (w 0x1bdc5bc46b78d6e 0x226c43b88631226 0x245428a8b728def 0x242632b8d06920f) (w 0xf46e949138ca2 0x10642b9851b0ad6 0x24a66a788dc923f 0xf5c436494391a2)))) (q (q (q (w 0x363c4c586fd1102 0xf5e21789751102 0x244c4bdcd510c89 0x194432b8d049227) (w 0x1c4c4dd82769313 0x5cc58a83349363 0xecc43849bb8442 0x1c840e043b38832)) (q (w 0x1d943898c2d0dae 0x14dc1b6836f0832 0x161c48041c18a32 0x216c24980c50a0e) (w 0xa441fb82890156 0x91461085db0eee 0x704438831917ca 0x1f0c406849b055e))) (q (q (w 0xdb420c8d390fbe 0x259445a88a7067a 0x14dc0b885890f0e 0x174307878d1236) (w 0x234c46585a70a32 0xacc00140ab91b2 0x20c29b80ab110a 0xdbc1b687651236)) (q (w 0x1e1c3c687850f22 0x22d43078419067a 0x203402e88a70936 0x169c28c87df0f86) (w 0xe46c88d31196 0x2ae4e58d0f0c89 0x4ec69389331abd 0x1ffa0e0c64509ae))))) (q (q (q (q (w 0x66c60d84bb1266 0x70426b89cb0156 0x12ec15e819a8513 0x191426b8bad07f6) (w 0x704489804f0337 0x3504492804e8567 0x70448982890566 0x111c18e83b28513)) (q (w 0x272c3208645009e 0xace02e88b5114e 0x2e6467442bd8006 0x262414482bd067b) (w 0x33a400142bd9226 0xacc15e82fd100e 0x244c4c4828900ba 0x11f418c8b5a8007))) (q (q (w 0x35841c88a63097a 0x1fcc027854d07f6 0xc21786450c82 0x1db2001c9131312) (w 0x13e2144c0030cae 0x8245dc82b3825a 0x17fc1b6839c8413 0x1064344891f185a)) (q (w 0x36ea15ec98b0fd2 0x217a159c35b0566 0x13c42488190562 0xbf64e5804e8563) (w 0x9cc5dc435b9732 0x1064616853d06da 0x16442c9868884e7 0x16bc13943918fd2)))) (q (q (q (w 0x1d3c04e82710ce6 0x30b41b682091772 0x21b459985190722 0x1efc4588d1f118e) (w 0x1eac4c588050fb6 0x1e343c2891b11f2 0x326445186170f0e 0x2e6424d804f07c2)) (q (w 0xa242c2835b143e 0x826489800300ba 0x1f643de859f0579 0x1e3448d87871002) (w 0x185c3c287ab11f2 0x22bc462805d1142 0xc64c88cf0b3a 0x13c4e58a1f10d6))) (q (q (w 0x82414489131732 0x298c23e8d908413 0x13c2a68d6107f6 0x82421786450c82) (w 0xa244898b99143e 0x19042df876c8413 0x21f2138c0030512 0x9cc59942bd8732)) (q (w 0x377c1c882bd0a32 0x1eac041899d166a 0x25944c5891b11f2 0x1e1c3c687850f22) (w 0xc143c084190c2e 0x126c09386410b4a 0x49e322805d0c5a 0x25d459984170891)))))) (q (q (q (q (q (w 0x22b44328237060e 0x13a093c12710f2 0x9c40938273900e 0xc10482891226) (w 0x20645e38848824f 0x247c2df88c484e3 0x265c0ed86410996 0x262c37e88f90f56)) (q (w 0x233c02887870f0a 0x1ef407d83070c2e 0x17445088010fb2 0x21fc403886b046e) (w 0x244c09388af009e 0x3ee00182090512 0x3ec32287f3009d 0x341a07dc2891226))) (q (q (w 0xc31681279932 0x2372001c28901f6 0x194449440fb8b0a 0x82600188d10cae) (w 0x234432085bf1a9d 0x13c10481c111ba 0x250a144c0031226 0x244c02782090382)) (q (w 0x15d444a41c18006 0x2914414814913d6 0x232459986f100b6 0x22cc20c88d10512) (w 0x21bc11b805d114a 0x8245cc8883100e 0x7040018913009e 0x7043f986448383)))) (q (q (q (w 0x706489804f0412 0x3ec4e5819b1a81 0x23440e082090bc2 0x2ccc6f940fb8006) (w 0x3ec64c88d68337 0xe10481c10006 0x26ec58083e51581 0xde422e855b1086)) (q (w 0x27460b854906ba 0x28945218ba902e2 0x23e43d58083148a 0x1e143c889650ee6) (w 0x8dc30987870f1a 0x20343ef88850832 0x172443888b5114e 0x2a1418285950a3e))) (q (q (w 0xc328805d1a7e 0x12e41058b7c81f7 0x290c04889df09fe 0x8dc307878511f2) (w 0x147c3288871110a 0x3ec2ca842f150a 0x21b207dc0031a7e 0x3ec44088d90f5e)) (q (w 0x2a142e4851f060a 0xc32b86511a7e 0xf441e9804281f7 0x316458083cb01ca) (w 0x27404d88eb164a 0x2ea4512827902f2 0x246c47c87ab0106 0x1e143c889650dfa))))) (q (q (q (q (w 0xc1c11b87870f1a 0x1f7c44284190c1e 0x22d4453880d0f86 0x1654072c8711196) (w 0x298c23c837a8383 0x8dc51d420993be 0x192a105c8850c22 0x165410540cd819a)) (q (w 0x126c0e082090122 0xa2602e86511a7e 0x12e43c384bf0e89 0x12421781390c22) (w 0x824144887110be 0x34fc02e849b0382 0x132c48f40498ca2 0x23e43d5899703b6))) (q (q (w 0x1e14028898b0dfa 0x22c40e0c6130f0e 0x21b46c7823707ae 0x20143ed87bf118e) (w 0x12444088d91146 0x195c0018d3f01f6 0x63a024c05d0ca2 0xc7c0eb40fb9886)) (q (w 0xacc386418f950a 0x1c9c189803f0436 0x283c34387030d5a 0x1e1c4c5859b0fd2) (w 0x1dcc2ce87850f56 0x13c08e860f0f1a 0xc1432585a50ba2 0x1b6201fc7eb0f62)))) (q (q (q (w 0x136c15841d78ba2 0x2baa144c09300c6 0x240c1448c1109f2 0x1ec42cd8a0f0d5a) (w 0x13c08e87eb0f9a 0x2ea430787850f56 0x1e44041878712ca 0x1e3448d83cb0b3a)) (q (w 0x1c9c38642898c1e 0x25343dd86870fc6 0x2ea414485ff0b36 0x246c3d580830b3a) (w 0x1e143c889650ee6 0x183c2d287870f1a 0x13c01f811d19c2 0x221443c8d1b10fa))) (q (q (w 0x21dc3d887cd0fd6 0xfe0eb818f04de 0x5c457580910a15 0x126c4a6853718b2) (w 0x1694190811d0832 0xa4c530428999c2 0x5d46f6884310b6 0x14dc14483090436)) (q (w 0x194445387df101a 0x33842d2832100ba 0x246c3d580830a26 0x183c3c687850f22) (w 0x63c46588b5009e 0x194407d803f03ae 0x1242ca849b00ba 0x373c104403f8006))))))) (q (q (q (q (q (q (w 0xfc104c1d7031e 0xa2201fc0030092 0x1eac041853703ea 0x1e143c885ff1236) (w 0x13c3098d250f1a 0x337416a864b0b4a 0x228c40287db118e 0xfc458888111b2)) (q (w 0x3ec0c781d70412 0x194432b80030092 0x1814641403f80ba 0xefc2e7804b154a) (w 0xfe001803f0772 0x298c25e847918bd 0x2445be804993be 0x82c217864512f6))) (q (q (w 0x126c4cd887101ca 0x34fc2ca8a2f00ba 0x4ec02440e5979e 0x19144bd804f027a) (w 0xfc0724049885e 0x316464440e58006 0x2740bc894d1542 0x290c51285131056)) (q (w 0x246c47c87ab148a 0x184c3c6878506fe 0x21c447d8419046e 0x266c4658885116a) (w 0x2364453880d0fbe 0x16c07280490936 0x28bc02e8bcf1a7e 0x70202dc003007e)))) (q (q (q (w 0x22044368d8f046e 0x1f6c3df88b1118e 0x1746ed88a3100a 0x1265178d3f0092) (w 0x16a07dcc7304e5 0xfc07280fb0092 0xc01f8c750006 0x237432b8d4a807f)) (q (w 0x3402024c03f0ca2 0xc32085b9179e 0x341a001c03f0092 0xbc4f683970c7e) (w 0x9e2001c00300ba 0xdea01fc1230242 0x1a52024c5cf0b92 0xcc202dc2e10986))) (q (q (w 0x17617082210cea 0x3966588c7f1915 0x277a07dc90b087d 0x1b8c47c8bef0122) (w 0x32c44382cf1402 0x21cc118882d1152 0x130c3fa413d90ba 0x230c1be88e105c2)) (q (w 0x21cc152882d00f6 0xa8442e88a90536 0x1da409e88b6831f 0xa944168887059e) (w 0xa8442e88731152 0xa6c0c780cb1562 0x4f45e5802e827b 0x7062758a6a831f))))) (q (q (q (q (w 0x196c63142098c6a 0x9ce20d88c28417 0xa26033810311fd 0x962158c3f70a19) (w 0x22aa038c23500e2 0x10fa159c41b0832 0x10fa15ec8a915ee 0x15641c9426984d2)) (q (w 0xd6e2ac86248627 0x8d448182df141d 0xe464de871304b6 0x30da1c9c65b0051) (w 0x12445c143998462 0x1ec439825b16da 0xe7637388a9178e 0x221a088c0a50221))) (q (q (w 0xb8416788e11876 0x20b43f68cbc8767 0x24e21dcc6e70e5e 0x54c422816116ca) (w 0x22a437387570772 0xece1d983810e12 0x1cbc21d84bf0c79 0x32c461841b059a)) (q (w 0xb8416788e1110e 0x185446f83810e12 0x2112065c9a91152 0x1f9c5c8887318f6) (w 0x32c1dc84950cb6 0x22a41c087090dce 0x32e1d988db193e 0x268a1d9c5970ec1)))) (q (q (q (w 0x10ac08c40cb8196 0x12c1bd8c548773 0xa6c1ebc9310152 0x2b5431385030ab2) (w 0xd2223c475096a 0x9240e244499aee 0x111e32d8446838b 0x24c41bd804b0151)) (q (w 0x136e2af8962897b 0x29d227cc65f13dd 0x17042f844ff8566 0x14f61a688968a07) (w 0x22ea2bacbd7087e 0x226a2c3c8c10b16 0x346227fc4ff0566 0x31e431f855115b2))) (q (q (w 0xde466785028b13 0xb1409d8bd48a07 0x140c2c445918592 0x197c27c86230922) (w 0xc27f45038aa2 0x137c027458995ee 0xd66169835889bf 0x2d341f4c3e90769)) (q (w 0x600080650956 0x1c4a255c0670a49 0x12ac03f824f172a 0xf4450786710d4a) (w 0x2f6421d81e30206 0x40e4c589650836 0x532255c25f089d 0x14142868525822a)))))) (q (q (q (q (q (w 0x6ec290815a8b27 0xb3c119815d056a 0x1bf44de83051426 0x95a140c2830502) (w 0x28c2e142838c02 0xcfa235c46b1392 0x8dc438433f8146 0x29fa2d3ca25110a)) (q (w 0x17c0d845af89ca 0x11e44d741b182a2 0x176e00b819e8b83 0x1476211851d0e25) (w 0x1cf230bc4e7089d 0x12fc31a463f881e 0x1a9620d867e8ceb 0x1ab651382311025))) (q (q (w 0x6ca36bc4c3131d 0x106c3cd41e583ca 0x1c0e47b87368dcf 0x194460981c10c6d) (w 0x1c36295843a8383 0x2572390c017070d 0xd3440d472f8cb6 0x15f427583c08e6f)) (q (w 0x135c2dc89251826 0x18d4497863703d2 0x1d1638a883a8e7b 0x189a352c5130d49) (w 0x12cc058824b054e 0x223a259c65b0922 0x1e9a352c88d0d4a 0xbc352474f8cea)))) (q (q (q (w 0x27d431382a70ab2 0x10cc3a78861148a 0xdf2352c8f90162 0x196c3a7475788f6) (w 0x29144fa837c8e9f 0x1d3c43a88610d4a 0x1b8c47c807b0496 0x261450086eb12da)) (q (w 0x196c31b82cd0052 0x27f41ed44b38966 0x1bc1a089608d4b 0x58427386170896) (w 0x1d86210875c8e9f 0x21c3b2c4890c2d 0x149629285048f03 0x260c27480a717c5))) (q (q (w 0xa54562479b8a0a 0x21e411b88648f5f 0x21b46b688408fdb 0x300c44d47f3918e) (w 0x1fd640f88391116 0x21f44348a451045 0x20944f688228fff 0x2d42403c5150a26)) (q (w 0x130c46148138a3e 0x12544a248239152 0x28d44af8b3c9053 0x225603d81610462) (w 0x22ce0c585551025 0x1f1a47bc1071241 0x24062db85550a3e 0x2972489c4c319d5))))) (q (q (q (q (w 0x13a4227491f8c12 0x7946c040898112 0x195c64c416782ce 0x146e28d8aca83cb) (w 0x2f5a490c1d11bf1 0x36bc44348e791ce 0x24a64668873108a 0xc9a499c2311469)) (q (w 0xc9e16482c50276 0x206c3978b7110e9 0x8c45df817a8e5f 0x14b466a824d19aa) (w 0x16643448b7f0d8e 0x250e28984c1098a 0x30024aec61f0279 0x13bc31a495f8ac6))) (q (q (w 0x315a4b0c2f50cb2 0x10ac3a1496385c2 0x16024cec08d1313 0x11a4236860507f2) (w 0x13c2e78c750c3e 0xb24193813b16b6 0x90414b81d1058a 0x5444ce82c88c3f)) (q (w 0x90430f826504ce 0x84c6348b188593 0xb2412081cf058a 0xb262e58aa6839f) (w 0x18142bd83fb0afd 0x8dc5b987828c3f 0x96c0838b7e933b 0x268e03d852b00e2)))) (q (q (q (w 0x278c4ed860111ed 0x259403d85991346 0x23de3098787137a 0xe424d1c65b0fcd) (w 0x9641e883470c02 0x1d544de852d05ba 0x2dfa1c8c1610a26 0x96412d823505be)) (q (w 0x17ac2f742dd85ba 0x26a632f8c4a8bdf 0x34624d7c5210f25 0x31b24ddc8b318f2) (w 0x62c2aa8a6f0a42 0x6ec0ae815a938f 0x1bfc37182b51426 0x105c4e4c6990cfe))) (q (q (w 0x27224e8c2cf0466 0x27261678233060a 0x12941f883cf1565 0xfc656184270946) (w 0xfc40e6c1cd1185 0xadc15a81bd037e 0x1f843e286e30df6 0x6fe1ae88d51022)) (q (w 0x841ca838f0231 0x22a40ad81d302ce 0x6fc5098cbd02ba 0xb3c14089d11392) (w 0x299c09d88870466 0x42c61781a50b4a 0xc14290854b0a92 0x235428a818b0aaa))))))))) (q (q (q (q (q (q (q (q (w 0x271c14c885d1166 0x1a72085c2471376 0x10840e641198d6e 0x4e445b8bb9082e) (w 0x15241ae85c3014e 0xa4404888df0a96 0xa6c0858521048e 0x22cc0c58247138e)) (q (w 0x1564574410b8aaa 0xa142a6846c82cf 0x11ec1908627175a 0x272c35286550c8a) (w 0x2e9423d897b0156 0xa5413341a59812 0x11ec3134085810a 0x73623d8af4837f))) (q (q (w 0x20fa0e9c7371039 0x45464942678b16 0x11b208ac3db0062 0xa0632a86410a82) (w 0xd40f684fd0bf5 0x18dc08d862309d6 0x20c208dc6590c6a 0x22a20f6c847149a)) (q (w 0xafc443427384e6 0x217c1388876857f 0x209450088a084e3 0x336a1c7caff0a2a) (w 0xe564928bf31c06 0x20ca1f8c0bd10f9 0x6be4248877035e 0x18da213c7f5109d)))) (q (q (q (w 0x2182251c65912c2 0x20c443188171806 0x2b7401744a5908e 0x227c23f884c89fb) (w 0x223a2a0c877106e 0x212c43a883508fe 0x20e423f88ac8bf7 0x2332352c879109e)) (q (w 0x2174443884508fe 0x15445ae84ff0d6f 0xb6a39bc11b0abe 0x14443f282b50b72) (w 0xb3c3718a1d0df6 0x214c41e84e11b6a 0x2ed40f842db81b2 0x13fc06c82db0a26))) (q (q (w 0x7c627f85410bf6 0x21e443a8bb510f9 0x157c06c873703e2 0x13fc08d85510aba) (w 0x1a5a0f8cc3b16ba 0xb6e48d851301b2 0x1084428874510f5 0xb6e3af89bd05b6)) (q (w 0x20ec417842102b1 0xb6c1b38513147a 0x157c5ae81f10946 0x108423f41598236) (w 0x211c418885f10ce 0x46c5ae855f02b2 0x33620acc1f10946 0x6ec31a857f097e))))) (q (q (q (q (w 0x19fc15a85110fca 0xb3c37186fb0dc2 0x22e42708db50842 0x19640ac885310fa) (w 0x46c2a88b5d0abe 0x5660f884a301b2 0x219441c89871159 0x157c0ac8879109e)) (q (w 0x7c4251811b0aa2 0x2ddc2108bd282b3 0x564445888d111e 0x157c0f884a301b2) (w 0x2d7408d855d0aa2 0x67c1c187a482b3 0x144c0bb8a3d02c2 0x246c4ca86f10eaa))) (q (q (w 0x157c42281f18dea 0x7b216dc90d0236 0x243444c82db148e 0x46c2af855d02b2) (w 0x7b637889bd0cb2 0x584251893910c5 0xb6c0f6883101b2 0x15740ac890d1132)) (q (w 0x1d54289811b0abe 0x564486885d0de2 0x128c38481aa83db 0x564486855d1252) (w 0x7b408d855f0aa2 0x15440ac890d119a 0x108446141598236 0x12c445c41ab916e)))) (q (q (q (w 0x223441d882110ce 0x7b630085fd0842 0x36bc0f889f7109d 0x219441c88ad10f2) (w 0x7b41eb82db9116 0x15442af84a316ba 0x7b632c811b0aba 0x113c22884ef1641)) (q (w 0x189c49887330182 0x306247811b0cb2 0x219c45c84590bbd 0x10840ac883b10a2) (w 0x123c06082db015e 0x8c2a8865903da 0x2d7408d855d0abe 0x213a060c4a3082e))) (q (q (w 0x105c41c88ad0e9e 0x1d3c45c41598c02 0x564210883b10a2 0x2d7408d85510abe) (w 0x27dc2438601082e 0x29941aa41598cb2 0xee4251863703db 0x46c2ae8ab71382)) (q (w 0x3040ac84750cb2 0x13fc48682728183 0x1ada060cb5d0182 0x46c2a8855f1876) (w 0x17ea0accc790182 0x1574060855f18f2 0xb6e61d811b0aa2 0x1a94371875d09c1)))))) (q (q (q (q (q (w 0x24d42d287e50cfe 0x15442af80d9124e 0x30648680c10236 0x380c5f4892519b5) (w 0x46e0ac811b0cb2 0x30ec08d8c790181 0x1a72060c15905b6 0xde4589411b8466)) (q (w 0x193405541598a3e 0x1564232892a85b7 0xf5c15381be87af 0x2f0c32a89cb19ba) (w 0x173c2e8804e837f 0x188c5e0862687af 0x11b4142862688b3 0x32145868db088cb))) (q (q (w 0xff4232447f9976 0x25ec320847f19ba 0x6fc5e1865508f6 0xfd40258592837f) (w 0x4540a6446586f6 0xa6c114411587b6 0x6fc215847b0c4e 0x243c355447f882e)) (q (w 0x8a2247cafd098a 0x128e0df84170856 0x225c29e896b15f1 0x574416807b1a52) (w 0x6c40ad88a910ba 0x196c251829b0306 0x105c302847f0cbe 0x6fc010842b0c12)))) (q (q (q (w 0x182430283128363 0xf6a0d8c1b10946 0x45608a8313826e 0xfde15883f70a49) (w 0xa9a23fc5590945 0x128e311862912ba 0x11ec0df842b08fe 0x10ac251447f8362)) (q (w 0x128e0df81b108f6 0x2a20dfc1bf1a55 0x196c232846d1b2a 0x6c423d855f037e) (w 0x15a2054c4a308fe 0x2a415386270cbe 0x11ec0d8847f0946 0x6c625788768153))) (q (q (w 0xf6a0dfc8e71405 0x24dc14089cb018a 0x120c232caf50caa 0xa74088447f9052) (w 0x236a088c4830856 0x1f92251c8c708fe 0x5846fb88cd1bb6 0x232c43482e1069a)) (q (w 0x197c414889f111e 0x2e5c02e44af8856 0x227c4658cf7119a 0x327a02ec42b085e) (w 0x12bc251805d08fe 0x17605480230222 0x17441e847f1089 0x119442e405d8152))))) (q (q (q (q (w 0x120c02e88531052 0x69442e405d8152 0x119632d80c110a6 0x18e44438c39125d) (w 0x2ac223fc2cd059e 0x58423f89bf0052 0x44432d82210462 0x119623280a90046)) (q (w 0x1d5c06081a50ad1 0x211423281a58cb6 0x8c0888873034a 0x69446d81a50152) (w 0x233202ec05d0182 0x1740b382a5126e 0x195464f405d8152 0x1196062846c82cf))) (q (q (w 0x12663a804907b6 0x31bc15883fd08c9 0x327c32286410092 0x2a424181670c4e) (w 0x59e02e85e10a5e 0x14bc054865b1c0d 0x59e0b385e100ba 0xf6e06089a310d9)) (q (w 0xa7408889e50045 0x2f12088c0a90c12 0xb841a68161186a 0x10bc43388710986) (w 0x37a4418842b10c6 0xf6c430884710da 0x11960b381110152 0xdec02780a308d9)))) (q (q (q (w 0x28c223fc1e512f6 0x7c60bb809103e2 0x52c27980331a59 0x1341fe850d0a0a) (w 0x7c4236837b07ea 0x136297842b085e 0x52e29787791bc9 0x52c026877b0bf5)) (q (w 0x105c215852f08fe 0x17ac0a4850c809b 0x10ac0a5804d19da 0x11fc42e852f08fe) (w 0x197c23f88450a5e 0x444054848309f2 0x66c467404d8a5e 0x191432083050092))) (q (q (w 0x5dc46d8655126e 0x13442b88410462 0x59c0548483082e 0x3722024c05d08ca) (w 0x120c02480c10cb6 0x12602e852f0152 0x2e44026c65511b5 0x120c0b380491bd2)) (q (w 0xa941ad40498152 0x44620583a68153 0x37a41dc847509b5 0x5745aa414b88ea) (w 0x2c2430489d482cf 0x189a0cdc29d014a 0x1720f8c483009a 0xa8c29788db0e02))))))) (q (q (q (q (q (q (w 0x293a02ec48303e2 0xa8c2418c510a02 0x136026862283e3 0x2acc4bb42a38906) (w 0xd2c1a2858f0df6 0x145438a8df70dc6 0x233c1828cb702c2 0x28bc322888110ae)) (q (w 0x1efc32682db136e 0x66c43688050fb6 0x236c00188bd1126 0x2104241805d1646) (w 0x1d4202ec2a30ab2 0x17446c88db145e 0x1e7a02ec8db0caa 0x341a0cdc2e10462))) (q (q (w 0x215a151c62d13da 0x9bc1ed42db82d6 0x331a1a5c2a311b2 0xf6e11881610cfe) (w 0x27b4467851505b6 0x18dc166834b10da 0x22c400188bd0842 0xa8c46c80a91082)) (q (w 0x17646d805d0caa 0x2a632d8497136d 0x2a3455683931355 0x236402e80a90cb6) (w 0x236c0b589aa8153 0xa7449b42a380ba 0x236a14ec8db0546 0xc645e142a382d6)))) (q (q (q (w 0x31ea14ec29d11b6 0xb8461486f1137a 0x21b40bb82a310ae 0x210402e88c7053a) (w 0x339c46d8b970152 0x67e0bb819e8153 0xa76118851315a5 0x28e2151c0871a91)) (q (w 0x8c057842b03e2 0x14645998ce4815f 0x2a402e856883e3 0x2a6152893680bb) (w 0x125402688db00ba 0x17623c89d8809b 0xb6e02785cb13d1 0xb6a1a5c419183d))) (q (q (w 0x33dc44f41898312 0x19542de8bc285b7 0x22b45b4887888cb 0x11fe4588865116a) (w 0x117c50480991035 0x13a24bc6af1b2e 0x27457544a39732 0x2a0c47044af89ee)) (q (w 0x19441fb8bac89c3 0xdc4240846c89e7 0x14062e48a0689f3 0x432292c23f0f5d) (w 0x8fc042410d8006 0x150612389e4810b 0xa220c7c003031d 0x115c24b4289800e))))) (q (q (q (q (w 0x123e03c848e892f 0x2b3a063c423018d 0xfd439945bd88fa 0x14fc1bd43f5882a) (w 0x1746364817c882b 0x177e42480d900b5 0x35c428183f11065 0x21d443b88190bbe)) (q (w 0x297c6058487092a 0x2214137800310f6 0xfc60e688790182 0x10da2efc6511335) (w 0x2f5a21bc5fd0c02 0x13a081c9650206 0x18a619085fb8b8a 0x170231cc0791409))) (q (q (w 0xf41da40a38146 0x12a4253800101c6 0x62c28540018836 0x142e1e9880a876b) (w 0x2ec232cc0c11a6d 0x20621cac39501b2 0x1c4c50a8985193a 0x194431a8515097e)) (q (w 0xc43d88770836 0x70442486110f0e 0x2d8c32c888310fe 0x15842fc46978ca2) (w 0x194463c83948d4b 0xc43d84211106 0x21fc34b88791a6e 0x36447243958cb2)))) (q (q (q (w 0x1a5e64088848cb3 0x14c62ff853104f5 0x21fa054c0a9110d 0x304442858b126a) (w 0x1abe32a8e068d57 0x82c13847018d56 0x21fc37682cd0bbe 0x10ec2c187350c6e)) (q (w 0x193443b834d0836 0x221432687010cea 0x21d435588811902 0x2122355c02f10f6) (w 0xb3441983db0412 0x188c31b885f0ac6 0x144c24883950bbe 0x106c43e82098c9a))) (q (q (w 0x1aac43b802f10f6 0x19546058c808c9b 0x193632688850d56 0x221a355c65f1569) (w 0x2d4c47f464d8c9a 0x1de4de85a100ee 0x11844a58097070d 0xd9c21087190e72)) (q (w 0x167c5fc80768e03 0x105c5a740778eaa 0x66c1ed8df7097e 0x105c104419b9b5a) (w 0x2214060874f0d5e 0x364643885f0336 0x144c0b58ab71092 0x1954243887d1066)))))) (q (q (q (q (q (w 0x1a5a0b5c64d110e 0x31520cdc64d192a 0x82632a898318fe 0x192443a80bd10bd) (w 0x18a442f43db957a 0x21d405e86450c82 0x21e40cd8abd07b6 0x20cc326887d0412)) (q (w 0x5ac40c88870caa 0x2fd415080d882d7 0x16943218305122a 0x1cfc48d867d0606) (w 0x10841b384610e76 0xc43d88791aa6 0x217c054881910fa 0x221c0b584b510ea))) (q (q (w 0x111c34b40a98c9a 0x19540b5864d0152 0x157c1f840a9910e 0x221c42f80a90ca6) (w 0x221c0b5854302d6 0x1e2c5e140a98c9a 0x21ec001888682d7 0xdf4442819b8986)) (q (w 0x28b2181c4910413 0x217c06c8099148e 0x196c31281af0536 0x2124219819b110a) (w 0x206418188750832 0x221a0cdc209092a 0x66c43c81af839a 0x6960d288868337)))) (q (q (q (w 0x160c43f89ed110d 0x1544181c8810413 0x2ea0cdc0a90336 0x1cc05dc43f0d62) (w 0x10140af43db8126 0x2784196869315c2 0x21ea1f8c017132a 0x132c2608885072e)) (q (w 0x1f341af815e872f 0x14b21afc8790fd6 0x1b343aa8599171a 0xfc439d835f065a) (w 0x1fac3e680bb020a 0xf6c28188810f62 0x2a43688819002e 0x21e42198d1b069a))) (q (q (w 0x251a05dc19b072e 0x24404c885f0322 0x21e436888190176 0x2ee054819b1066) (w 0x21d405d8655110d 0x12540108c8c8177 0x2ec62082a10ab2 0x69205dc0a90336)) (q (w 0x696054847b1882 0x119c20a824314f1 0x130c43d842f027e 0x11ec0d781a5110a) (w 0x2ee054819b0176 0x2a405d85570c0d 0x121c4a283028177 0x2a405d8877027f))))) (q (q (q (q (w 0x66e1ec83f48177 0x251209fc13f0151 0x59c13841a5890e 0x1bb40d88dad12c6) (w 0x21e468d8a0b0e6a 0x84281847b1092 0x21dc05d80a91032 0x12540608885027e)) (q (w 0x251405440bb8922 0x82405440bb8176 0x2e02054c0bb1102 0x4fe319843b160e) (w 0x23920b3c5291739 0x263417441af8462 0x1ec00c41b18c1e 0xf4c1e784430716))) (q (q (w 0x58c20e8681141e 0xd342fe895b02c2 0x8263c5864282c7 0x119a113c227192d) (w 0x2092138c47106ee 0x197c55b43038b16 0xe2e2c5889086bf 0x27c21cbc58b1141)) (q (w 0xbc2c384ff0986 0xfc62c588ae87b7 0x8962c585a10449 0x238a19fc377067d) (w 0x101623383f58c0a 0x1c6a081c4c30205 0x27cc28244198986 0x1db42df8d18888f)))) (q (q (q (w 0x2f443b644b58c5a 0x12d63168d19096a 0x150e1188993178d 0x2a72147c4b5051d) (w 0x32b461946078992 0x190e32f876c8c53 0x14e43b186d30bb5 0x99c14783670fca)) (q (w 0xd3416145db896a 0x176c1818ab7072e 0x14e43af87550c86 0x92c14783670fca) (w 0xf6c1cb42c3896a 0x12d413387e50c5a 0xd7e22b876d06be 0x85c20085a50089))) (q (q (w 0x1d7c0d183890f76 0x200403b86cd0e32 0x27143b6858b02c2 0xa3c1b384b50fca) (w 0xd7c181801705c2 0x11613382c30022 0x11602289a90ed9 0xb0e2618905051d)) (q (w 0x13dc11281750d95 0x57424782c309ea 0xbc27f8b370b0e 0x99c2438017072e) (w 0x1b4462589c10606 0x167c3b6862d0cbe 0xd9c22b84b50fca 0x1146f08297051e)))))))) (q (q (q (q (q (q (w 0x35c46e58de0808b 0xc0c51387391a32 0x12d43f2876d02a6 0x1142b2828f06ce) (w 0x3782161c4210c5a 0xc0c38982310da2 0x99c51e80bd0ebe 0x1db4210865f0586)) (q (w 0xa3c1b384b50fca 0x11631680450aca 0x1142c380031a31 0x2b43b640458c5a) (w 0x2b602283f1096a 0x2f63b6865f1381 0xe5c03d84c3037d 0x1141f883030772))) (q (q (w 0x378431680ad0b0e 0x2f63b686ab017a 0x1140dfc47b07e1 0x10441ee85048587) (w 0x1db432f835f86aa 0x2f61618381017a 0x37dc0b0815304cd 0x2f42b287e50eda)) (q (w 0xb0e17084b50c5a 0x265449e8383033d 0x1144374826700de 0xe5c622842b0296) (w 0xb0c1a0834d0a56 0x2f42b287e50eda 0x1141f884830c5a 0x26da0a5c28f096a)))) (q (q (q (w 0x120c0a58de10cbe 0x52e02283f10eda 0x1cc448189e117ed 0x283c161c43b0472) (w 0xd3451f87d91002 0x15da1c4c58b0b42 0x123c1c442c38586 0x167c1cb841b0986)) (q (w 0xa3c0568587138a 0x5c31680bd0aca 0xe260a5830304ce 0xbce32982f30679) (w 0x2ec6b7835d0e65 0x1f943b68d1905e6 0x159402283f1051e 0x99c25a862d017a))) (q (q (w 0x12f464542f38712 0xbca19ec42b096a 0xfc423d876d09b6 0xcf41cb42f3808a) (w 0xc0c25a87e50a86 0x18b42b28de105c2 0x11643298d18867b 0xcf420d839708ea)) (q (w 0x161c05e814b05e6 0x18b402283f1015a 0xcaa022c3810eda 0x31fc23340ad852a) (w 0x14e41008534817b 0x8940bc85648297 0x14dc08e832106ca 0x169402780510a6a))))) (q (q (q (q (w 0x19044bd8c99060a 0x18643c6891b197e 0x198414787e50b3e 0x195c31684b5008a) (w 0x263a179c7790eda 0xc17285870992 0x2952195c62d1a32 0x18543c3898b1732)) (q (w 0x18a402783970986 0x17e411385f10b8a 0xc2c384130cae 0xe2c2b0862d1a32) (w 0x13a113c76d05e6 0x17da19ec47311e2 0x5dc2d2819d042e 0x2b40ae85651442))) (q (q (w 0x2954166824104d6 0x99c14787e5131e 0x246c4ca87871316 0x12d411386110f1a) (w 0x195c179838b0826 0x21c3168d190eda 0xe2625f850486cb 0xbcc1c5841306ca)) (q (w 0x18b468c876d0cae 0x37841c48a0286cb 0x1db4209865706ca 0x262c68c82f30716) (w 0xd9631686110f0e 0xdc01c803b0449 0x12341b240378b3e 0x27141818103072e)))) (q (q (q (w 0xc2c382f30716 0x246c6eb87871a32 0xa3c31686110f1a 0xcac01b84b50fca) (w 0xee3cd8cba8073 0x108427b809708bd 0x57450f82aa8607 0x252c1818225181e)) (q (w 0x3784120803b07e2 0x263c5018a55059a 0x183414787e50b3e 0x99c19580030b0e) (w 0x246c4ca87871316 0x18443c287ab0f1a 0x104c05884b5044e 0x18b468c876d0cae))) (q (q (w 0xbcc1c58039090a 0x104c32b84850712 0x3464179838b0eda 0xcec14440398c5a) (w 0x78c50786b30252 0x265c1e48a050e26 0xe5c261841b17b2 0x246c6eb80370072)) (q (w 0x1e1c3c6898b0e22 0xc2c3832b0c22 0x27142cf862d1a32 0xde14784b50fca) (w 0x194c1798c0b0715 0x18b401b86610eda 0x2bd201bc62d1a32 0x211a01cc4910ac6)))))) (q (q (q (q (q (w 0x218c41889690cc6 0xee438881710ce 0x896410807b1139 0x46433e835d1501) (w 0x2ebc43542278c06 0x22c2133c891104a 0xe4c68342899b36 0x13c32a86410b8a)) (q (w 0x11945e1831d0636 0xa242898922851f 0x361a144c8c710da 0x2a423d84870b12) (w 0xe12179c739051e 0xd9c18dc0f90bc6 0x218c430832b869a 0x1cec4f0891b05e6))) (q (q (w 0xbce28984870922 0x1654675867510e1 0xc6a1b2c34d12ca 0xd9c1b287190ebe) (w 0xc6e4318861069a 0x1cbc47680730ae9 0x9fc425896d06da 0x264407869d0232)) (q (w 0x2224446881b09ee 0x14c4a680ed0f66 0xc1437887190ebe 0x8dc24b85131786) (w 0x162414482f30636 0x11ec24384950922 0xa3c05480030caa 0x144c18d82370e26)))) (q (q (q (w 0xa3c05482890caa 0x125424884870b12 0xb6a076c00308f6 0x259467584bf0c6a) (w 0x1bc43ff4119913e 0x223c44f834d0232 0x125432a800301da 0x11ec14784870922)) (q (w 0x46606084e281db 0x8dc0f88a270031 0x162c438401986ce 0x1e641c386830032) (w 0x52c029894d025a 0x125c289836708c2 0x29144304019966a 0x24d413380191036))) (q (q (w 0x1bc438c87390ebe 0x6606085e10b12 0x2e1a029cd8710c1 0x642c48237126a) (w 0xa3c05480ed0232 0x11ec24384950922 0x21c41a68912825b 0x14c096886310ce)) (q (w 0x464289801912ca 0x125400180ed0182 0x2a424385890922 0x49a00cc47b051e) (w 0xc84027865502d6 0x14e5e18019063e 0x347442682330ec1 0x3b644f8889113a))))) (q (q (w 0x212c11982cf0d29 0x160c46341199036 0x1f94119875d118a 0x3b425f81191a06) (w 0x19042d2820b0c6a 0x640b580530182 0x124424a86550006 0x2a423d84870b12)) (w 0x19851e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,258938084672289295428763177134649706772803397490016277),(1,2089179),(12,1148554809613951063),(13,145140367032329),(15,11275534473),(16,13423018121),(17,13423149193),(19,15089778950057228369924),(20,17181941947),(21,3615976216347537866788),(22,1387141674538803236),(23,136904634491092),(26,13691617436),(27,1917053),(28,140204444295337),(29,348491019459802672818265828166190139621416),(31,1396146124410331167),(32,14942214005766452543494),(33,544986138285875268),(34,136904902156361),(35,3187055),(36,1121514518876848308),(38,136905305038960),(39,13825851550),(40,207266330951709),(45,37782289562238477230555161),(46,118211393167510),(47,16107577515),(48,1387177408398270484),(54,124824616366432827151122451),(56,1387137824704372755),(59,69288544762246577912390691141183389700),(63,10182836931263069331474),(64,10182981046451145187346),(65,3547457),(66,846777347407585433),(68,972894631594729629),(70,116558635663509),(79,10256777031044749778962),(81,1040449724912754841),(84,16711630906),(85,140754603008187),(86,7859159752747676745881),(87,75263491484806059574755481),(93,136905372418106),(94,9445881502405955829911),(96,16980582641),(97,544968543817728020),(99,6287802019077309707205707575721988),(101,1896155095327383605),(102,13209017279141536088102),(104,70125372288515545213763736),(106,767598994579597709721581092902),(108,102266796671027),(114,1153061709051257042),(115,136905372663977),(119,9335034398177932574875),(120,77380661344270783220236470),(124,1612349146651091017),(125,56493914028713421065495267738692747270),(127,175926021586973),(129,1032479775053560347006257381380),(132,13209003790334295916614),(133,1144046812006899881),(134,1148536116775182519),(135,136903896244420),(136,8560262141533687955592),(137,1044962122311000235),(138,77380107865382430398996632),(141,1927594522087743541),(143,53171269989662569628597167924030169106),(148,7018411948854286449054533474811925),(152,130869688371029469389119510),(154,88521156264087),(158,76775977069031534984896681),(159,56494056017969720086918524970389782532),(163,1297054836638056472),(165,1612345298024710191),(166,88521290514584),(167,1153040265822855327),(169,136905372278937),(171,129205368479898),(172,589330491615103015953188184239),(175,188186834760201105790816354310),(177,462838519814685528797413378485517975339012),(178,1315079681447624741),(179,93090940984534540164177970),(181,1153061709051420855),(189,1324087980348211239),(190,1324114368627277863),(191,18791727109),(192,127007418802334),(195,72846340749794557503545480),(196,71032952232065437472727198),(198,594275904210652220758072426608),(199,9187523504231927152809),(201,8523251547150365376687),(205,72543519138708624909074629),(207,10920936392637800587272),(208,31133455808773400576704534),(210,136905372786901),(211,11437373169107428753433),(212,1076489519061647518),(213,139652608213075),(214,108208158978402740492623910),(215,544989436484968501),(216,563016479579480093),(220,72846340749793457857699976),(223,1121524964639350870),(224,17114833077),(226,103366643785882),(229,855784546662342809),(230,140204444549335),(231,75264303209102596143227032),(233,954873082366435352),(235,140203504623791),(236,1342130966160039973),(237,11585118262331840020525),(238,11807303349947760787501),(239,21475344429),(242,17114734799),(243,7527113854721228750996),(246,900828240054534324),(249,136903896244424),(250,175925887361063),(251,10920936397035444445192),(254,777516413555760094553181618202),(258,76775645018614514270404668),(259,1153054009718202543),(260,1153061708313223351),(261,16980582581),(262,76774685706865584528228504),(266,1135006073419169829),(268,127558852591799),(270,162730741145638),(273,11216124826914795126824),(274,8043735262827290992661),(275,4706091024653262145966012386131990),(276,76774611865835098239860818),(277,4058747620857750151209),(278,129205368488123),(286,163425616602537183589726994436),(302,130857387475127),(303,117112149319766),(308,841854844054084389118438572069),(310,6936804533563641110676),(312,1040449725718479055),(313,139652608196691),(314,196823789396038),(320,77078208528447038511833238),(321,1387154318989631508),(323,7010587006258583486614),(327,17114800315),(334,1032507282617525127191860781097),(337,959367338091905177),(340,138554170310740),(341,614082641722238621718240624804),(344,1153052910743576736),(345,119861129420883),(350,12544930002089819013140),(351,139650460450867),(352,1071985919098577069),(353,35533907179391277205086141337326913482576705404932),(355,127007486206135),(356,8671010170416655884454),(357,93701122929993593388204094),(363,1387159816480661533),(365,9298194960924904570973),(366,6247192628587318910587235498770436),(372,1711436583582212125),(373,2515206976177037316018260806860804),(378,139101912670395),(382,1153061707842961566),(383,14228742341),(384,76171108344370893684162716),(385,1540281106178498585),(393,77380107865382430398996639),(403,76773726363573865208463530),(404,1612350795918204966),(405,108210962428585053182926921),(406,10920981438528873594905),(412,6937297221330591185111864796446741),(414,7933059333877948334233),(415,72846340961481333786484887),(421,544987237797503046),(424,11953868503918762827842),(427,140203236221103),(428,14499483149046451929092),(429,1153058409308160169),(431,1153054010255147205),(446,139104932921560),(454,8597200656330323738793),(455,762641794182471923899885387826),(456,8458019846062468561463897093095428),(457,16980582587),(458,1148557008905388090),(460,4464553468634677567541),(461,855786745685713044),(462,1042422289055269142750961246233),(466,5030631862445380626379100524970136),(473,1747458779705901060),(474,1040435979809530006),(475,1022656044101626310457158582276),(476,7969961830873554124952),(481,574464934093543529900582158500),(484,544986138151632964),(485,1612349146651091011),(491,140203773485214),(500,12175328522440708546626),(506,1044962121304555689),(507,9445809444811380605080),(514,8560329700476840362153),(515,1513254010252525640),(516,1513271052884099148),(522,1049463521573142727),(524,563016479982395465),(526,1751946989861388292),(531,529902417262090702789009915986),(539,1878047779428147236),(546,17114833109),(547,1153040266091430085),(548,61662153604879651886669980),(550,4464553466435654311989),(557,1032550203062307902870994173993),(561,12617996332615760011289),(565,72846304045475188969119897),(569,118211795869897),(571,8117535783464170070169),(575,623994323835474682793088581718),(581,544982289659535380),(583,3357690272465387986952),(588,9445881516149314109622),(593,1153061706165346478),(594,524947029663407551148345409590),(597,8117540287059636199510),(598,3858156880637452716454861192648068120201707524),(599,12617982821817884532767),(600,255045269985431156882185461785),(601,9335173997665511186457),(606,616563660731806546457565511832),(615,230284051237417362433687814148),(616,25692219556204164505796614),(623,8892371085554523357342),(624,138551216799855),(633,9408979007058744688792),(636,968387732828266646),(638,1153060609539752155),(639,119861130461267),(640,140203505017034),(641,136905372786869),(644,1153042464376086681),(645,66526158405709),(653,1878057675569782834),(654,1878059874324602930),(658,968378385771700377),(664,11437445250892131917846),(670,1135017065582338117),(672,968375087236718745),(674,117655865040903),(678,131404995747998),(693,255943100267607752214615134993464952008542155515674628),(697,544989436820758578),(699,3615976216347537866802),(707,138554170359898),(708,14363033683),(712,76775607935975732257636522),(713,1153040265822584984),(721,307042983576775559181114671108),(723,11438116335072815579174),(727,972894631259349152),(733,1148549312391143611),(734,118211594346649),(736,127008023060630),(737,132507192058014),(744,1819510327638032423),(747,129207784521893),(748,102761830983068566870712357),(751,140204713009335),(758,1612350795918270511),(759,1085498917473976536),(761,15503868087),(765,1148550412171067550),(771,1711436583984865309),(779,1139529467276443796),(781,1144046262788341919),(783,129206777929898),(788,1153054010053828780),(793,1531274456680013844),(796,4464526443738176921625),(799,7969952819276588564616),(803,1022646675111050293410137563159),(812,6863008549516302106706),(816,138555110015096),(818,544989436686442532),(819,17181958255),(820,1612420071593664610),(821,1787965337157812228),(822,1805979735667294212),(823,1823994134176776196),(824,14794631044877875544068),(825,15089787958356128956422),(827,138552223965370),(828,544986138151632969),(829,1531274456680013892),(830,3547447),(831,227055728476210),(833,3252489),(834,544987237797502998),(835,14499483139698522718212),(836,14610163604140780027908),(837,14794640053176776130566),(838,14942204997467551956996),(839,129660910084843282132140099),(840,14351918195407746891782),(844,231453774987314),(845,118210788769875),(848,2367765),(849,3252501),(850,77380661380295731948413097),(851,3186967),(854,29621892683360896285057049),(855,9408961005855918588057),(859,9371981919625409790034),(864,1058443780376805540),(865,3186983),(866,11584834533905645518874),(867,3252519),(871,544986138285875220),(872,140754199945369),(874,3186987),(875,563016479982395452),(876,140203705950383),(879,3285297),(880,3383643),(882,1396149973036736534),(883,544992185868263474),(887,103912238424156),(889,815249400968618132),(891,529902416745590867123740753990),(892,544969643463589910),(893,3383611),(894,3416379),(896,566248469837696112585378001374178724347910),(897,4464575984433589985302),(898,14905252970223303507998),(899,11806425146921314607145),(900,139652205445189),(902,1531274456545771557),(903,3088727),(904,3416411),(905,229254751731762),(906,169328750534697),(907,3252549),(910,100063678734341),(911,8670987630975558926500),(912,446469076174420962374633225212215601266694),(914,8043600154838470156311),(918,17114734823),(921,118761685950662),(926,1153061709319905515),(928,15168323765),(929,15772303541),(931,9371783757939310239764),(932,16107151365),(934,13209012797537443446854),(938,3416421),(940,1333127614860410888),(941,6936791021115223081113),(946,1139527817807208596),(947,1787979085415235588),(948,26297272802366881110859801),(953,3481969),(954,127008023158985),(955,1080995317913796767),(956,17047568509),(957,15973834939),(958,94909974836499244401467418),(959,208915598516284),(960,1139527817807437977),(961,1396149973305188390),(964,1477227412391010374),(969,8560329705974331408550),(970,229255087276082),(971,209463542431794),(972,14610172612439680614406),(973,77379222417167141540651160),(976,1531274456545771597),(977,3088713),(978,195719982514212),(979,1531274456545697812),(980,76775645036653104183443577),(981,3383639),(995,1071984270166999209),(1009,2292105426830165765949484571869188),(1010,15705358435),(1011,140754199961753),(1012,208915598581789),(1014,963872587053187123),(1015,544992185264070711),(1016,12617996332616565383199),(1017,72544035498899156155367534),(1020,124258908332215),(1021,120960709206164),(1022,1153061708514189495),(1025,968389381894693023),(1027,1148554804378492952),(1033,1085496718383702182),(1041,1144034166347636829),(1098,3136275285543548690457),(1113,1085496718316200105),(1138,66527030820914),(1140,14462598659850004201478),(1141,255041944849009795357267329028),(1142,2089281327771555914135819929124868),(1143,127008023134409),(1145,66527366266918),(1146,66527836299302),(1147,2454451364601392108476928763150340),(1148,3383607),(1149,76171477256712379035877500),(1150,1387141674136051732),(1152,132506923622569),(1153,1751936540138848260),(1155,32341975777489413881610265),(1156,141304358994154),(1157,210470662604424519479910858758),(1160,129208120131762),(1162,11437373172956055093273),(1163,3481957),(1164,140203705983135),(1165,3481959),(1166,2941239),(1167,7822369847941442863256),(1168,129205234262170),(1170,140204713058511),(1172,11438125366461595041960),(1174,130857655943355),(1175,16980353196),(1176,136903627808918),(1177,11363577185613537116185),(1180,1603335349118509092),(1181,3383655),(1183,1387177408666705956),(1184,13208364211565834723401),(1185,2194800034577685302439424401989650783882141682244998184964),(1188,2531449),(1189,1540287703517159503),(1190,108211478892380371997573199),(1191,544958097450631176),(1192,544975691784421384),(1193,3800470677031586553897),(1194,828762948696719399),(1195,1860040527677153333),(1196,13208364209366475857993),(1197,66527030706212),(1199,139104932667561),(1202,3416405),(1203,140754603090151),(1206,3514709),(1207,1932090974889607188),(1208,1040432131384615062),(1209,186931338715141),(1210,3407993),(1211,1414164371814653978),(1212,140204713058535),(1214,544968543952085028),(1215,2547833),(1216,616564567463073759923684302996),(1217,14430150806),(1220,129207046414517),(1221,3416445),(1223,68727597662268),(1224,1153061708514517182),(1226,3481897),(1227,208915598639163),(1228,12544177830023884349465),(1229,140754603040951),(1230,3615931167705336832038),(1231,1139515171880214682),(1232,1121515067961417897),(1233,139104932520089),(1234,2629753),(1235,66524614721568),(1238,8117540287063797637321),(1239,1044962121505898662),(1240,8458532399486750099253676430778418),(1241,3514649),(1242,1607825203843858440),(1243,1153058408301502617),(1244,118761685434451),(1246,3416373),(1248,1153058408301519029),(1249,1153058409979633880),(1254,8781695141208057634985),(1255,196819494158374),(1257,196819964190790),(1259,1121523865061089461),(1262,23892639749),(1264,3481929),(1265,544982289659494420),(1267,13135613054937746448420),(1270,140204444573927),(1277,70126220762173494508462216),(1280,11363577188362316300313),(1281,208915598639157),(1285,12544200349122673680409),(1286,274854729019061305799199555590),(1287,14315015698961427202052),(1288,8523251546600273944726),(1289,169328750534692),(1290,4464526443738177118233),(1291,1441184320042999840),(1292,1153061708514156719),(1293,1396163716932083743),(1294,29621818855846707108134953),(1295,140754602647735),(1296,13208364209366475661353),(1297,1153058409979224233),(1299,12617964804669589348377),(1300,1769950938648330244),(1301,1261037034668236822),(1303,140754603040999),(1305,170428262178838),(1306,11363577184513824161817),(1307,1616842849465811012),(1308,1153058408234393753),(1311,3800443657084633423922),(1312,16980517084),(1314,1396163717200535577),(1316,1387141674270367780),(1317,108208159095515022501929030),(1320,170428262178854),(1321,1878054926186668085),(1324,12617996334815924117529),(1325,68727597662261),(1326,7822248249102035091608),(1328,104465954169001),(1330,112712626946228),(1332,139103053717676),(1333,139101912670389),(1334,127006345191574),(1335,8523251547150365376681),(1339,131955623436372),(1341,1139515171880214698),(1342,138554169589859),(1345,17114316911),(1346,140203505017022),(1347,579420623739227657459282935914),(1348,14351972229807048187922),(1351,131957100544084),(1352,8670987631525918818479),(1354,1540282755714834502),(1355,98966449619093),(1356,1071985919434211494),(1357,1396176911071592495),(1367,1153058409308422345),(1368,139650460467263),(1369,1845887460767726323996291728719876),(1372,1878059873988993079),(1373,66524413337641),(1375,1441214007326769193),(1376,1657386792661942313),(1377,1845904795555053787171227095318532),(1380,2089281327771039405301756061679620),(1382,1878059874593038386),(1384,118211795673241),(1386,1153058409375523029),(1387,1121515067961319577),(1389,1531273906789957709),(1391,544968544220520489),(1393,10920801280799883444249),(1394,1387155418031472669),(1395,1387155418434150429),(1397,1540282755446382614),(1399,1333126515751460900),(1401,196825936937063),(1402,140204444549336),(1405,12101446958458664722457),(1406,1261054626854281224),(1407,128654940856372),(1408,1540292101295194191),(1410,29621708116834919939194900),(1414,113812272791734),(1415,14315236392935354400772),(1416,7859128224800700661913),(1419,12101392913613734617113),(1421,15772303543),(1422,1477242805352472646),(1423,128656552321223),(1424,128106796474565),(1426,1540282755446382662),(1427,8117535783464169840788),(1428,990910129817362633),(1430,13624737989),(1431,1333126515751460872),(1433,1878059875398467634),(1434,188022327492615),(1435,7822248250201748045976),(1436,140754602434719),(1437,139102651064468),(1438,13134464626585258762260),(1439,121510330695877),(1440,117661368910023),(1442,1441214007326769199),(1444,544968543817842708),(1445,139102986395829),(1446,12765570287955625025562),(1449,1387141674135920659),(1451,1396146124410445846),(1452,14462675240287337824262),(1453,100065961246871),(1456,970579147049783329211019296774),(1458,1387163115082653732),(1459,1135009372893577279),(1462,139649251450917),(1466,26297272829388478740840473),(1471,210470662272342588258800156676),(1474,26297272829387928985026585),(1476,1121524415085543584),(1477,37782141979269342450565145),(1479,1333127614860410916),(1481,1153058408234295449),(1482,1751954682080706564),(1485,8892389116449197318345),(1487,544989437089210418),(1488,1085496717980688559),(1489,169328347856941),(1490,17114833086),(1492,12545227169837714227229),(1493,1531271707766693965),(1494,17114833134),(1496,66527634800690),(1497,968374537346662553),(1500,544983389171138582),(1501,544994384287326263),(1502,307037240588836579333829165060),(1503,108210667280679874568093743),(1505,17114800318),(1507,11363577188362450542617),(1508,4612231000715101093913),(1510,8117535783462223683705),(1512,17114734830),(1514,1144045709810909342),(1515,1531292598890307604),(1516,1711436583985127484),(1517,1139513522209980564),(1518,140203907727550),(1519,1878054926387961875),(1520,855784546460942375),(1522,140203705983159),(1523,17114734827),(1525,131954214576300),(1527,1396148323769294870),(1528,13134523170631635591189),(1529,140204713058494),(1531,99135717566478937183559705),(1532,195717969240100),(1533,9408807852129016660127),(1534,9335020892327054221465),(1535,140754200363209),(1537,3136315827835799674905),(1538,129208119943343),(1541,140754200436937),(1543,108209781791925588034134052),(1544,1540278906820091926),(1545,17114833116),(1546,1612347497383321641),(1547,1148547113099509926),(1548,16980517077),(1552,1148520721666203814),(1553,124259244089522),(1554,7896035226496384942232),(1556,1396149973036736550),(1557,169331434946613),(1563,544989437089194034),(1565,16980517051),(1566,1121517267924459716),(1567,229253677727781),(1570,1387177408398270500),(1571,112162871140533),(1572,129207784521915),(1574,574473699433001613256558190728),(1575,13135468926553383272468),(1577,29621892683356498238521369),(1578,136903627808966),(1581,51509674140279809521464314400583319556),(1582,1396148323769171990),(1583,126457461932231),(1584,15772238011),(1586,972895731106373791),(1587,131405465313438),(1589,17114800366),(1591,8855513644349823500479),(1592,77078319019720707825705013),(1596,16980517045),(1598,131953475952692),(1600,131953878605882),(1603,837768498012176421),(1605,136903627784390),(1607,97318457401512),(1610,16980582613),(1613,12544200348022960726045),(1614,1153061706769293465),(1615,17047715953),(1616,88521290481813),(1619,1414162722144378906),(1622,14832804012),(1625,65289927178883674611581077),(1628,1135028614817333413),(1630,93096659740909767536058418),(1631,17114734782),(1632,544989436485001269),(1633,968391031027835033),(1634,1148557009375371451),(1636,544983389372465174),(1637,9408915964910835785879),(1638,68727597662267),(1640,140203236450487),(1641,1040435979809628329),(1642,188182603630526434778317717508),(1643,131407411994782),(1646,140201558532279),(1647,140754603008183),(1648,140203705950367),(1649,3501340871579871807335051175619423905853259780),(1654,132507192090782),(1655,544758000333977082968624504882),(1657,13208350698567593484326),(1663,8855473093253559672903),(1665,131957100281908),(1667,16913400042),(1668,128657222672470),(1669,102265185853589),(1670,846777347407716521),(1671,140201558532283),(1672,139102986535099),(1673,76170812957749643903467588),(1674,139649251942449),(1675,15503868082),(1676,17047716074),(1680,9408920472356874223670),(1681,139651869827258),(1684,17047617661),(1685,17047716080),(1687,17047617770),(1689,1058449278673223853),(1690,6936791021115222990996),(1693,15503868091),(1698,918837140468826260),(1699,126455917600820),(1706,824258248953856148),(1708,1135024768069632083),(1710,113262516879511),(1714,14647012062340782800900),(1719,3800470670434516787241),(1722,15503868085),(1723,6936804533563976687785),(1724,77380107865382430398734487),(1726,131956831395942),(1729,841875396936855634204349661252),(1732,1116992771199557683),(1733,544982289659494429),(1735,1080963973643755579),(1737,4464494916890578559001),(1740,1153061708514549950),(1743,846777347407683748),(1744,131957100298294),(1745,93700606493219322716291184),(1746,13909205359683929710617),(1747,1441203012076175389),(1748,990909030104211609),(1749,963872586918969395),(1751,1396172513293557801),(1752,8486475169637231820950),(1758,113262516986039),(1759,1153061708514320574),(1760,9298122893429356421191),(1761,6973698017312745242760),(1766,1153054010523705545),(1767,968387181864665239),(1768,10805797016),(1770,118761685827607),(1774,139102986535093),(1777,7969916788280345002120),(1779,132506923417758),(1781,93701049016916508178088039),(1782,1441185969578876976),(1783,36573142359167619555549221),(1786,1860040527677186101),(1787,3615868116210773565476),(1789,1297054836503805975),(1790,1751958532250755109),(1792,15495544278082228994074),(1794,1148550412171329694),(1795,9445854494003337691289),(1797,1711499812279394396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127425081bd0959 0x25dc15a843d087e 0x1bac37d86e112da 0x1ec1678a010dc6) (w 0x1edc3fb884f1b56 0x22bc10580538fa6 0x226c24a881f02d6 0x124444580031156)) (q (w 0xc1414780a90032 0x11ec24385891786 0x11445a40ed8caa 0x222c32a816b01da) (w 0x11623d80190922 0x1fb445684c3147d 0x3b410588b481db 0x22ac248888b0b12))) (q (q (w 0x114243889b0006 0x11623d8019051e 0x144c1a6896f0235 0x11442780ed80f6) (w 0x222c44d881f115a 0x162424884950032 0xa3c054847b090e 0x26428a82268033)) (q (w 0x22c4413886d119e 0x26f4167838e808b 0x245411386f115fe 0x36418285890132) (w 0x160c41241199b42 0x46e00c89ed092a 0x342431081190151 0x125431080450236)))) (q (q (q (w 0x2f0c23d84870b12 0xa3c06c801913da 0x109c4838a86808b 0xd6c0c6811b094a) (w 0x124424a8655008a 0xc1423d84870b12 0x36400c89ed1786 0x2641134045851e)) (q (w 0x22d208cc84f15fe 0x49e1828c710ed2 0x49c1678769037d 0x125437b83230232) (w 0xc1423d84870b12 0xa3c06c89ed0152 0x83c2a3835d0182 0x1142a885bf0a92))) (q (q (w 0xea08ccbc30032 0x218c43088471806 0x125432a80030232 0x11ec24385890922) (w 0x1544060828f0152 0x267201dc019008a 0x5c401d8817100e 0x1142df85510a92)) (q (w 0x11ec2438589092a 0xa3c0548bc3060a 0x304415403b8032 0x46c2bb88270986) (w 0xc410881d03a6 0x121c2c48491092a 0x14c457404588f6 0x314c44588ab1136))))) (q (q (q (q (w 0x2e12029c0d90152 0x218c4308847069a 0x1444022805310ca 0x162424880030076) (w 0x2f0c182847b090e 0x36400c89ed0152 0xc8417e403b851e 0x195401d8045863e)) (q (w 0x341a01dc0191786 0x644f6803b0a06 0x216a00cc03b0416 0x144c4a9403b98fa) (w 0x21b442088c70842 0x18b423f8595117a 0x1432029c0030152 0x17142f5804f1672))) (q (q (w 0x12407241198b8e 0x46431385690542 0x195400c8c6b039a 0xa046bc804e8093) (w 0x46402485d50ba6 0x195400c8c6b039a 0x343c66e80f08093 0x1240e686550c8a)) (q (w 0xac4062859281cb 0x394025840b00ba 0x6432a86270092 0x314313404998d6) (w 0x12c20582b10b26 0x31663580190caa 0x31432282131ab9 0x8aa062cc6b0caa)))) (q (q (q (w 0x21c446588430a26 0x2a4683816b00a6 0x302c63580490b4a 0x195400c8039155e) (w 0xd042ca8d128093 0x33c368804d0746 0x102c15883fd0b26 0x12418c8d0f063a)) (q (w 0x302c3138bc318d6 0x6401c8655155e 0x13ca029c3930093 0x31bc3bb8b0d0fce) (w 0x34a067c0190caa 0x13b4273839f011e 0xa9c09b85090a1a 0x14c067816b0646))) (q (q (w 0x2abc01c80490416 0x195457a86271816 0x2f0c10980c50032 0x12c1fb403998d6) (w 0xe463586af022a 0x13a024c6550032 0x1242e285eb029e 0x195457a86450426)) (q (w 0xc4a024cc6b0032 0x174c5e1804f0096 0x195402485bf0baa 0x6601c8c6b0032) (w 0x13201cc5ab16c1 0x30f2024c019193e 0x139c064850f0336 0x14e32d847b1676)))))) (q (q (q (q (q (w 0x135c28b8ce31185 0x2ac41678635143a 0x16642cb83930152 0x20443e287e10cb6) (w 0x1bfc00c88730462 0x217442288a90196 0x2e4c4d180191132 0x196c31380530cb6)) (q (w 0x136026847b0092 0x1344db865b0091 0x4d45c4404988f6 0x11ec21580891262) (w 0x12459084e507b2 0x10542158740809b 0x10ac0448cb30096 0x60c6e1405388f6))) (q (q (w 0x15a2047c23f1aee 0x32b4029808f0be6 0x187402684510896 0x11ec21580490042) (w 0x90c2158d16809b 0x1344eb84bd00a7 0x10ac645847b0092 0x315429f8740809b)) (q (w 0x2b5431382a10ad2 0x136215847b009a 0x23e215847b1301 0x1fec1aa80310115) (w 0xc60268049187a 0x13a4045835508a1 0x11ec026803109ca 0x2aa018c42b0092)))) (q (q (q (w 0x323c2fa404d8ca2 0x5743d240ab8226 0x3262ad89cc818b 0x32e27a84f70f31) (w 0x4c2067c55b13f5 0x9a429640e5812e 0x602078c75512ca 0x18142a3854906ee)) (q (w 0x22dc0d388728227 0x46632f8c0a822b 0x1ada08dcdbd0589 0x3254695412784e6) (w 0x34aa096c1190032 0x464248855706fa 0xe4c09681268233 0x4641258d2b09fa))) (q (q (w 0x34aa08ccbff0aba 0x157408c885d0416 0x196c64f411997fe 0x46432f88db024f) (w 0x4b607c88cc8233 0x75407a81c30d89 0x1ae436d82fb1bf6 0x34c481866f022e)) (q (w 0xcbc048809b0282 0x2ac445b8bef02e6 0x268c24a804910e6 0x2fe4196819d105a) (w 0x265447c86fb0e16 0x1ba437189bd122e 0x217411081610e2a 0x18dc10580a9059a))))) (q (q (q (q (w 0x1654470865b0726 0x211401187c50fc2 0x34bc2b781191132 0x19f408a40238bc2) (w 0x289c0d0873f0bfe 0x21cc04c836702ee 0x18042584049916e 0x21cc45b80490bfa)) (q (w 0x236c281820c8093 0x46424a847b0046 0x1c042ff814a81a7 0x1cac4b2805b1276) (w 0x5c40887e11416 0x30447084c306ce 0x144c015405b91b6 0xa5c59b870902ba))) (q (q (w 0x230c261805b10ba 0x34c466802f0092 0x125445b8589105a 0x46444c884508f6) (w 0x8c46d80c111c2 0x28dc3a6405b9152 0x233445b83670e12 0x130c13981191132)) (q (w 0x304470802f1186 0x197c02d89c11152 0x2c3a069c02311b6 0x144c24782c30b3e) (w 0x28e44168709002e 0x1f844e0887301a6 0x226442288110f8a 0x233402d865f0232)))) (q (q (q (w 0xbc46184c304e6 0x8c46d80c111c2 0x255c43940d39152 0x144c3d287530fce) (w 0x2114384822902c2 0x236c466865f0232 0x217401782730046 0x197c02d89c301a6)) (q (w 0x1d3202dc02311b6 0x1b343af819f0706 0x21cc170829d1bee 0x304470865f0fce) (w 0x58408c8899090e 0x6944668513108a 0x16c215802311b6 0x34c1af83b881a7))) (q (q (w 0x16c243865f0232 0x34e42e802311b6 0x1c0207ac9b50f49 0x230c03b875f0296) (w 0xb8407a8341021e 0x20443e287e1002e 0x144c0b080c111c2 0x69446688b706ce)) (q (w 0x26f4622407791b6 0x1f9c439874d0ebe 0x22dc1b38077105a 0x197c42e816101a6) (w 0x69446680c111c2 0x211401188db00b6 0xda03bc1191132 0x35bc13080bb039e))))))) (q (q (q (q (q (q (w 0x144c62a835d011e 0x20b40248ad50c4e 0x1dc4e08873015e 0x16c0d28487119a) (w 0x236c060865f11c2 0x211408c88990046 0x126055857a8047 0x16e45d84c31141)) (q (w 0x209c4368a451161 0x7bc08b803480ef 0x2ae0528a6c811f 0x2be50184bf08a9) (w 0x15416c89a5066d 0x6440840bb80ae 0x2ee05d80d39012 0x18aa07ac56f006d))) (q (q (w 0x260a087c55f027a 0x24fa05ec471017a 0x3d40fe4115937a 0x95c21a84cf093e) (w 0x1a3436d86fd137a 0xf4c293871303c2 0x244c582d90c62 0x2ee11980bb022a)) (q (w 0x262c16c82d70c61 0x186205dc0bb137a 0x15640c740f59b4a 0x1ab44394115805e) (w 0x8c152829b105a 0x121c07380228233 0x6ac1b3811881cf 0xc44668513116e)))) (q (q (q (w 0x188c150855910ba 0x121c44c80230c4e 0x34a2018c1f301ce 0x196c073c8e101ce) (w 0x3b441640318062 0x82c703888710ba 0x49c2ca88e10726 0x22a4017827311b6)) (q (w 0x3b646688990062 0x57449d82750369 0x4644cc802b0e56 0x20b4010885d0986) (w 0x54c2af8a2311c2 0xd9c07680c10cbe 0x226438488a90046 0x9cc46188cd0a26))) (q (q (w 0x43a010c031005e 0x327a015c0230cbe 0xa6c42e882d0966 0x22a401182a1054a) (w 0x236c09386270062 0x8445b847b0056 0x196c31240218062 0x8c45c588b6805f)) (q (w 0x20b442e847b10e6 0x54c511802b0216 0x238464f88db0cbe 0xc438488a9005e) (w 0xae01180210ab2 0xb3c4708393110d 0x8c445b8b7505c2 0x2174416847b10e6))))) (q (q (q (q (w 0xa84152813d0536 0x1c2401085590056 0x8601888a90046 0x8424889a110b9) (w 0x257c073402b8046 0x20b2017c0230042 0x2f643ce839d15ae 0xb8445481151186)) (q (w 0x8c4af88e10056 0x860108491005e 0x8e01a8cad1359 0x18c4172859f0d19) (w 0x1324263868c8057 0x147c5cd402b8056 0xc60538cd6805f 0x2c42060c1e9125d))) (q (q (w 0x5a452e40e782d2 0x42e05d897481db 0x1dcc32886670bcd 0x164308878d1022) (w 0x1654406405980ae 0x204202cc80500b2 0x15419a8305197e 0x1714251405580ae)) (q (w 0x195c02bcbd11432 0x1644d28054821f 0x166302879280ab 0x34a08ac3051851) (w 0x132c3d0405580aa 0xc94109815881a7 0x1c3c59a41199a46 0x90c07341278c2a)))) (q (q (q (w 0x4400988f28263 0x643f041358fba 0x150209ac135027b 0x1ec59e414f8532) (w 0x4f42a287dc82a7 0x1f7a0acc4570fa2 0x1f5425f84c31826 0xfd4477416b8006)) (q (w 0x25420b9c3750ab6 0x4c0b987cf069a 0x1f7409a87d7001a 0x5643e987d1027a) (w 0x253c4b2870c8027 0x4400686190f0e 0x5ac00187d50836 0x4f43ee80130f92))) (q (q (w 0x13a006c7e10fa2 0x9c466580a70db2 0x4d43eb800d1306 0x49c3ee40138fc2) (w 0x4c3e98421027a 0x4e3f080030faa 0x1f7412f8417024d 0x340098127827a)) (q (w 0x1f642c187da8027 0x1f343f08911021e 0x3c13d8a33045e 0x1f2c09a87d70022) (w 0x4f43ee897f0026 0x3c093800c801f 0x3e290846a801b 0x622008c2c90351)))))) (q (q (q (q (q (w 0x220a009c55b0a3e 0x32b43fd41279b12 0x4f62dc8208826b 0x8f2068c49301a1) (w 0x1544764159801a 0x60602a8ac882d7 0x1a1a0c4c055141d 0x154344418d80aa)) (q (w 0x9e02a8026831f 0x1020cec0550ce1 0x1a2a020c00d00aa 0x19ca0cfc00d00aa) (w 0x1a420d0c00d00aa 0x1e620d2c055001a 0x23a20d3c00d00aa 0x240a0d4c00d00aa))) (q (q (w 0x3433541ab801a 0x3402a8ac2837f 0x73e0068a28839b 0x19ba0e9c00d0cd9) (w 0x15426741e9801a 0x7ce006841c83e3 0x2d620fec05511d5 0x1544854209801a)) (q (w 0x1540af420b801a 0x343b3415f801a 0x84e02a82ea841b 0x2aca113c00d1729) (w 0x2ef2114c00d00aa 0x34268422b80aa 0x341db423d80aa 0x3402a87e284cf)))) (q (q (q (w 0x9ce02a85a284d3 0x15aa13ac05518b5 0x31a13fc00d00aa 0x15466a40c780aa) (w 0x3402a87208503 0x15400680fa8513 0x3402a8b7e81f7 0x1540068a0c851f)) (q (w 0x15400682dc852f 0x3402a83908537 0xa8602a83b2853b 0xa96006805511ed) (w 0xa9e00680551285 0xe2158c05506b1 0x4fa01cc00d00aa 0x40a09fc055001a))) (q (q (w 0x32a081c00d00aa 0x58a065c00d00aa 0xaa0b1c00d00aa 0x346b2402b80aa) (w 0x1560d58188801b 0x19fa161c64708c1 0x74436042c5824e 0x2eb42dd8ba485af)) (q (w 0x237c47a88cc85b3 0xbae291857e85bb 0x2c5a179c48d08a9 0x11c43cd42fb86ba) (w 0x10ac0c8805885fb 0xc6e30480e68627 0xc7628f85cb0b01 0x2b2136c29f04d9))))) (q (q (q (q (w 0x5a46aa40ad847e 0xc7e2158b2682d3 0xb0a191c2471849 0xb0e300893b0f56) (w 0xcb60d386c702f5 0x22fa00cc0190041 0x6da197c0190c1e 0x2ba0dac1b503d6)) (q (w 0x2d94037852d0682 0x35a057c2e104b6 0x113a099c1330272 0x3bc0e241398c0a) (w 0x13bc53484dd05ea 0x3e42d2857a81df 0x178c3c441b78c0a 0x7a60f485d0838b))) (q (q (w 0x7ae03a807d00a9 0x11521acc91b15e5 0x9c394435b995a 0x60c16b435f880e) (w 0xd3c260867a85af 0x19407b80e286cb 0x654108877a81c7 0x8460b08932832b)) (q (w 0x35e0a480a101ad 0x8620a4c06304f1 0xcc210cc3750aa6 0x240d143778c5e) (w 0x2a0c4114005800a 0xb946d3437d860a 0x5c0fb81a48707 0x11e416d88890806)))) (q (q (q (w 0xc1425f8507150a 0x7fc3ac41f78802 0x117c1f180b5034a 0x7dc27f889b08ba) (w 0x1e143d5862d1046 0x161402d81891582 0x63435d81470282 0x166c4ca80050b3a)) (q (w 0xdf431783370246 0x20c3c687730706 0x16e11086110f22 0x7de0ff8ae3080d) (w 0x826393820907ca 0x141a0fbc1f70349 0x2c9444688ab08f2 0x130c0fb83e30806))) (q (q (w 0x48c0a3820900b6 0x1aec39383370282 0x6240c684010c5e 0x12fc1be859d1582) (w 0x265400287850f56 0xe0c3c687730b36 0x88430887910106 0x8843c8808306ee)) (q (w 0x5dc37c40058c22 0x6ac173818880b7 0x1c603d807104b6 0x10fc12681670e25) (w 0x1ec4de8965087a 0x5045a981aa8283 0x132c4de859d0312 0x1ec4b2843d099a)))))))) (q (q (q (q (q (q (q (w 0x25943dc843f068e 0x1c20a0c89d00f6 0x132c3dc8141068e 0x10fc4de843d099a) (w 0x1c644e807b12ca 0x48e1988123066d 0x23e4187803f0665 0xfe3c880830f0a)) (q (w 0x5060bc830d04ed 0x59e452841b1665 0xcb20fbc23f1221 0x82628989cf0296) (w 0xcb430c87a30511 0x1dbc2d983670a72 0x1eac580893b0082 0x9de0208704849b))) (q (q (w 0x6ce00e81850365 0x15ec30d83fb18cd 0x92438f42db8afe 0x10fc6c5807e85cf) (w 0x9e4097868480ff 0xe0c0f8409d813a 0x10cc041859d0b36 0x263c30880050f22)) (q (w 0x6445f87b90442 0x249466e432d85aa 0x1b7c354437797e6 0x1af21bec09f0446) (w 0x26c07e8dfb03a6 0x14745198a17148a 0x1cf41bb88bb10ce 0x23e43dc88c30cba)))) (q (q (q (w 0x95c3c880830f0a 0x230411982cf137a 0x74e43d87870176 0x230450b837710cd) (w 0x1e1c3c880bb0106 0xe1e00c88bf0c22 0x22fc1bb810b1181 0x2cc1be410b8032)) (q (w 0xcc40fa819900c6 0x95c5288a3303ba 0x26f447c80831426 0x1e143c881d3007e) (w 0x219c183832f0f0e 0x8cc15783870216 0x18e46188bd059e 0x25dc0328583023d))) (q (q (w 0x18c0ee86fd056a 0x1e1c4de825701fa 0x1e4404183330466 0x230a031c2cf065e) (w 0x18c032c305174a 0xcbc3c380bb1182 0x2ce3288a1e80c7 0x632085c10f1185)) (q (w 0x109438941998b3e 0x18c61d887a83a7 0xcbe63c885084af 0x23021bec51f0ff1) (w 0x7840f843878b2a 0x230a1c4c10507a6 0x304c461438b888a 0xe463288cde871f))))) (q (q (q (q (w 0x7c21c9cbe111e9 0x1e1c028898b0efe 0xe5c04181de872f 0x18c19743978f22) (w 0xe32197cc3b10f6 0x7442b682c71b7a 0x147c488831318c2 0xc146cc4313848a)) (q (w 0xb544cb83970b0e 0x1e1c4c5810b10f6 0x230c32b87b90c22 0x31e400c88bf1182) (w 0x165422288c0871b 0x2274461838d117a 0xe2e1c5889c871b 0xe245a44397870e))) (q (q (w 0x219c4be823114b6 0xe5c45e8657143e 0x2304170806310f6 0x230c1c688510716) (w 0xe2600c88bf0f72 0x1845248435187d 0x184c52d8787137a 0x8c400c88bf0712)) (q (w 0x95c460406185c2 0x2a22030c8bd00c2 0xadc01f818900d2 0xc1c11b8a3303b6) (w 0x42c2cf887b05aa 0x1ee463c88c10fd2 0x23e43c386fd1316 0x22fc1c486130f0a)))) (q (q (q (w 0x22f403088510032 0x1a619788bc80c3 0x42e20984790b25 0x278a034c0691181) (w 0x266c01b41db97e2 0x18443380690cae 0x2baa030c8c3117a 0xe1a034c12b025e)) (q (w 0x182032c06100ca 0x165c030412b8b2a 0x1664115813e84af 0x2ea409582b30f72) (w 0x1e1c4b287910106 0x19403088ab0c26 0x95c00c88bf0712 0xbdc037826c8567))) (q (q (w 0x9b625f892f0c66 0xcbe095838f1181 0x219c3928a3310f5 0x9b40b68d9f1a8a) (w 0xbdc275878511f2 0x23041598851125e 0x12fc319806f0256 0x1e1c4b283891156)) (q (w 0x2dc0af81a284db 0x88419a833900e6 0x1aec351826d1076 0x7541a3818d031e) (w 0x12fc49780430c66 0x1943dc8ba9065e 0x2594159812b1182 0x1eac3c689950f0e)))))) (q (q (q (q (q (w 0x183c3c880830f0a 0x22fc1c488ab00c2 0x8ec0df40658032 0x19612b8064816f) (w 0x2e20c6c12b1181 0x2d2a0eac143012a 0x24ba0b6c16d125e 0x70446142578392)) (q (w 0x160c45d418d831a 0x744164811a84db 0xace11f851f0322 0x230c37783190459) (w 0x161445d832d10f6 0x18441d8433000a 0x1600c88bf0712 0x58c1e483d30455))) (q (q (w 0x1e1c4b28599069a 0x58e308878d13c2 0x2b9403e86010915 0xb263088787137a) (w 0x2084112828300e1 0x23041708005029e 0x21ec03284330166 0x18443c389bd00c6)) (q (w 0x1841c4818d10a2 0x164618019117e 0x2f2446082d904d9 0x18c43d88c30712) (w 0x8c400c88bf00c2 0x1c60c6885110ce 0xc142a68dd50dc9 0xb645d28bad0eee)))) (q (q (q (w 0x1c4410847d070e 0x23e42f0800510ce 0x230c03286110f0a 0x634428806310f6) (w 0x1600c88bf00c2 0x14095804d1181 0x2144031887b1186 0x13c40774005831a)) (q (w 0x18e0cf874a80c3 0x1b9438980910d35 0x1e1447c87870462 0x1c611a81be80cb) (w 0x34d2077c53108c1 0x244519412b810e 0xa3c351807e831b 0x14a44f14225831e))) (q (q (w 0x29427c426d8bfa 0x1122141c52519ba 0x21611f8a6b010a 0x74a033c0670291) (w 0x46a0a4c1fd046a 0x15fc2bd832707f6 0xeb402a41d39522 0x8446f40558762)) (q (w 0x2a605488828043 0x8cc06f86991c01 0xb9e29182e6865b 0xa82197c3d717a9) (w 0xc0024339844e 0x2ff46238cb8869b 0x330c1ee812b1622 0x10f403c828e8257))))) (q (q (q (q (w 0xc0c12640798876 0x246c3d589410296 0x370430a878d0f0a 0x22d42108519112e) (w 0x2f746df8e04849b 0xe2643887fd070f 0xe241c5c321197d 0x1a942fd438990e2)) (q (w 0x934209838b0c82 0x259c09e88cb11a6 0x9bc2f0882b0cae 0x64001800511ba) (w 0x16c40d087708007 0x16941c988dc827b 0x19820d0c8cb0032 0x43c683424d8032))) (q (q (w 0xe362d28be48717 0x9fa1c7c513173d 0x52c2d8427f8a2e 0x232c3f788708727) (w 0x4ae0958bcc872f 0x23744428abb1085 0xe4c1e5439d8032 0xc3413e439386da)) (q (w 0xdb413ec1fd02d6 0x1ed402187b6873f 0x642b340438016 0xec600c856c875b) (w 0x21621d9c0191191 0x6445243b78032 0xf6600c88dc8773 0x21ba1edc01911ad)))) (q (q (q (w 0x6446843dd8032 0xfd600c87c087e3 0xaaa156c0190559 0x6447d42ab8032) (w 0xe9600c83a487ef 0xb12093c019024d 0x6416e42c58032 0xc4e00c831285bb)) (q (w 0x29ba00cc01902cd 0x91c06781b517d6 0x61c26f40cf8316 0x120b3c55b019e) (w 0x12dc00241878976 0x742ad80ce836b 0x62c00e8166819f 0x35e00e849301ae))) (q (q (w 0x2ca2030c24900c1 0x1c741fa416789de 0xfee242863e848f 0x9c2203c4850b5d) (w 0x10ac19e42718856 0x46e122811a867b 0xb5a008c51f0021 0xa5404242498492)) (q (w 0xb5e30783d8810b 0xa02019c03303cd 0x2c14741e78012 0x34606883a08503) (w 0x8a0f5c00703d5 0x10c1fa4023890a 0x39627b80e48087 0xa6a147c7a90041))))))) (q (q (q (q (q (q (w 0x106c247429b8016 0x10463f983da8743 0x21cbc39707b1 0x17fc13f40018986) (w 0x1056216800484ff 0x1220ec42f0009 0xefc00243bd877a 0x109e2698004877f)) (q (w 0x12216c4d50009 0x1364002442f89ae 0x3ae0758004886b 0x12074c0e90009) (w 0x126c1e240058972 0xf0624d83c0878b 0x392218c49b0861 0x327417e40e58286))) (q (q (w 0xb0e2ff82c285fb 0x6d213fc5fd04fd 0x83c2924449884e 0xf3c2f3420f9766) (w 0x11461198b04879f 0x116620d879717b1 0x10844268983109d 0x16b44ac445d8836)) (q (w 0x7d4679445f8a32 0x162c42d44658a32 0xddc06c446b90aa 0x43c4244475855e) (w 0x21545998d0308ea 0xedc42986110f0e 0x6f436e822288eb 0x36bc15a8331041a)))) (q (q (q (w 0xb344238465060e 0x331431b83771092 0x11d4300841b109a 0x1bf448d88f90106) (w 0x1e1c3c687850f22 0xedc42987ad0c22 0x340c32785e110aa 0x216a0dec46b069a)) (q (w 0x2f9c01d42238b2a 0x1944014403b837a 0x11741a640298076 0x36451980910e26) (w 0x177c42380291092 0x23e43c3803b1a8e 0x6f41db86110f0a 0xee03381be8053))) (q (q (w 0x88c0dec651145d 0x88e2f08d030052 0x9c448c8357009d 0x2f9c4bc846a84e3) (w 0xa6014822310ae 0x16541ed86d71145 0xb1c027422385aa 0x75c2e4850119c2)) (q (w 0x341a22ec90906af 0xd5c22e80451322 0xfc42c183da808b 0x1161c8804486af) (w 0x13c32580a70341 0x337465f41a199ba 0x10ac58d41e583ca 0x14f41b0868e88bb))))) (q (q (q (q (w 0xeb40688267112e 0xa4c15087850f1e 0xd448f80f30c2a 0xfe41dd83f31766) (w 0x5440aa83ab05fe 0x181430f8579038e 0x144c46c87c31a0e 0x229c44283d91196)) (q (w 0x1174453841b1636 0x341c0d085cf17ca 0x794014823f069a 0x23d446340d1808a) (w 0x2fec0b8859507b6 0x341c11f85a507ae 0x130c66641a18382 0x320422e82228757))) (q (q (w 0x341c1a681a117ca 0xa40e080d10382 0x341a068c1e5008a 0xa406881c103ae) (w 0x7cc21f40d183ca 0x2b9451a81890a56 0x54413541a180f6 0xbc453d899f011a)) (q (w 0x93460c8356811b 0x7bc047835a83af 0x93463c8356811f 0xd6e4bc80208447) (w 0x62429a836b0349 0x7842b8858d03d6 0x1bfc0bc8a49056a 0x26743af86e300fa)))) (q (q (q (w 0xb1419684510d32 0xd6c1d985190032 0xee41f883f50836 0xf74183812703ae) (w 0x2a411183b7059e 0x6421786348033 0x661ab824d0cba 0x6401b8c3b07b1)) (q (w 0x10bc5a5401986ae 0xe9c1fe8c4c824f 0x10b421a803482f3 0x9341bb802083af) (w 0x373c14540198032 0x641ab41938326 0x88e1c588848033 0x6d2126c3bd0369))) (q (q (w 0x3a4002428b877e 0xefc2bc42c5806a 0x1f1a196c51f0b96 0xef42bf43578a42) (w 0x256c128867e86b7 0x7040148075044e 0x106c4f18d8b0312 0x16642cb87bd069a)) (q (w 0xede30787851a0e 0x6d2040c0670101 0xefe20a845307aa 0xefc1eaca970009) (w 0x51413443bf882a 0x4be09787f087e3 0xfce28985a912b1 0x574422824910e5)))))) (q (q (q (q (q (w 0x96c47e82bf0462 0x92612580211692 0x56c2a5805f0785 0x144c46681850ab6) (w 0x1c54389815d108a 0xbd444382bf1426 0x924037845506a6 0x182420b8605059a)) (q (w 0x1e1c31e89bd0496 0x139c01088d50c22 0x236a0adc5e1090a 0x1842c186350cba) (w 0x92c15f856f1a32 0x105c30887870e26 0x1e02030c5150042 0x60c19141858636))) (q (q (w 0xfe6215831b0787 0xbca216c23f0c16 0x10ac23b42f386a6 0x11162228020886b) (w 0x18f2179c08705e5 0x31e4697445189ce 0xb1e163831c88a7 0xf14025814d080d)) (q (w 0x8c207841507be 0x13bc17c82f706a6 0x291445b414d94d6 0x1054126431d910e) (w 0x21ca1e2ca6b09de 0x23e418ec82d063a 0x11144c486190f0a 0x704228845305e2)))) (q (q (q (w 0x114e6c78880880f 0x10541e28d75051d 0xd8c27a8a94878b 0x1e143d58899116e) (w 0x50c1f843638c32 0xd8c199c3310666 0x5fc1e288db105a 0x1e3c3c889b30106)) (q (w 0xf1c16684450c32 0x34ba1f8c45114d6 0xf1422844659312 0x6940a282a0878b) (w 0x2fe405b82b8828b 0x9a40b281c301ba 0x51419b821f0442 0x1040d386bf0db6))) (q (q (w 0x22641858309034a 0x1bf43aa8363110e 0x18643c880830f0e 0x26cc0bf88db105a) (w 0x34bc2b786190f1e 0x92c23283f1078a 0xf1c17882cd088a 0x10663c845114d6)) (q (w 0xc8c0c8815505b5 0x11543028c7904c2 0xd4c2428023029a 0xbe417b804102ce) (w 0x101c2288a6b09de 0x2de149842c8083 0x812020c1c10081 0x34bc1758155135e))))) (q (q (q (q (w 0x175c69740dd8762 0x290459680dd0546 0x12240c284550272 0xbcc04382f1059a) (w 0x13bc2228041179a 0x1060e0845114d6 0x105427383d51675 0x139c1df82f481bb)) (q (w 0x23e4228831d028b 0x10406e86110f0a 0x14541188b9e81bb 0x217446a8873116e) (w 0x5961188da0829b 0x69451583c70311 0xd8c04c830d05ea 0xc7416585990606))) (q (q (w 0x20b446d8873116e 0x23e406e845110ba 0x26cc0bf87850f56 0x37602086130f1e) (w 0x22e31e81170115 0x139c06e8b3b0082 0x185a06ecc190042 0x534273841507aa)) (q (w 0x45e06e84850082 0x236c045815b089d 0x121402084e710ba 0x45e08b856f01ba) (w 0x139c08b808b1675 0x1412045c0210082 0x1214045865d0826 0x3122045c4e701ba)))) (q (q (q (w 0x1bc22a8139165a 0x139c31e82cd1692 0x1a8404040dd8912 0x285c5a480fd1bf6) (w 0x2ac444386e5059e 0x2174439823101ba 0x1e143c888f90106 0x2c402084330c22)) (q (w 0x18f2040cd2f0116 0x20401040dd83da 0x45e1668b488103 0x18f2040cc190101) (w 0x139c3b2806f022e 0x8c4697856f02b6 0x10442e88db10e6 0x290401080810116))) (q (q (w 0x10ac05e408189ce 0x139c60980808117 0x236c199882c8103 0x217403088d4817b) (w 0x139c0a2863c822f 0x2efc13b80bc8273 0x23341b183030a26 0x246c46d88b7105a)) (q (w 0x20c3c287ab0f1a 0x1e1c3aa89dd0f22 0xbd41e380bd8c1e 0x139c1be863d059a) (w 0x4e4157808104de 0x23320a2c0411a5e 0x46c1638899036e 0xc4c05e411b83a2))))))))) (q (q (q (q (q (q (q (q (w 0x46c16682f5078e 0xabc09c814504be 0x1e3448d808104de 0x2f669780410c1e) (w 0xafc44382cf19dd 0x2f4273804110ba 0x4e63a3885c8237 0xd5408d41458082)) (q (w 0x10405e845114ca 0x5360d582a08237 0x221c5098527173d 0x105412f885d057e) (w 0x1e1c4de80bd0236 0x1fe205ec0410c1e 0x3184147411b8a42 0x112c59680810236))) (q (q (w 0x37427380bd0912 0x122427380410896 0x169409640dd817a 0x7442bd88990626) (w 0x4b612f8605022e 0x298414680a10231 0x144c14c8183119a 0xb3c56f88e5108a)) (q (w 0x45c42e82bf110e 0x183c3c6891b025a 0x2f406e84170c12 0x2f601080810082) (w 0x121422583531a21 0x1bc09c40dd89ce 0x2f406e84850c2e 0x56a08bc0210082)))) (q (q (q (w 0x10442e88db00c2 0x33a020c117017a 0x66c28340618532 0x11c4215844b01ba) (w 0x51401040bd89ce 0x319465080bd00de 0x10459d84710856 0x2040208ad10102)) (q (w 0x1062738c131832 0x2063bd80eb19d9 0x13ea05ec1ff05b9 0x24740a0406380c6) (w 0x146c13a40cf8bda 0x231c43684531296 0x1f9447240dd9162 0x4661848b44822f))) (q (q (w 0x4b61b583af0d1d 0x23206fc0df194d 0x10740da408d8a4a 0x131431c4139885e) (w 0x51609086848283 0xef4688415b89ee 0x5fe217813902cf 0xbd401a80e91241)) (q (w 0x3a6160892d077a 0x61a0c1c41b15b5 0x172c02780eb02ce 0x10bc28f80e90b9a) (w 0x3ae1af85e681d3 0xa820b3c2690b32 0x107458d4185834a 0xab40538a10830f))))) (q (q (q (q (w 0x172c0c9804f0156 0x16943bd40ab8b9a 0x66e17882b28327 0x22dc6c580690309) (w 0x80c45487c50b12 0x70e16482a0836f 0x362c42e841b024d 0x56c0a341ed8592)) (q (w 0x1af43328253134e 0xa8403a819d044e 0x2d2c42e85991332 0x12fc46680e90306) (w 0xaf433c8d8b01f2 0x25943e28589116e 0x183c3c6891b0f0e 0x10438488a91132))) (q (q (w 0x94c01f41ff8326 0x1a9c113809f0cca 0x1b9411882a11b26 0x21cc0338b4b10ba) (w 0x183c3c288f90f8a 0x12fc6c5848b08ae 0xfe02088a90cf2 0x20b4332814f16d9)) (q (w 0xa846c98075044e 0x362c01f819b10ba 0x1f14074841b0916 0x217201fc0411152) (w 0x122c03781eb17b6 0x7b40c4815d03e6 0x16642cb866506c2 0x1f14466851313a6)))) (q (q (q (w 0x2264307878d1236 0xfc0ff41ed91b6 0xfe02087091132 0xcda0ffc3630309) (w 0x1af4332814704a6 0xd8c0ce822704d2 0x16644cc82a100ea 0x3a40c18b4b10ba)) (q (w 0x19e46c58069097e 0x1f142c488b7057a 0x1e143d5878712ca 0x226430787910106) (w 0xfc02087091152 0x9ec0b0817c840b 0x1b0c113809f0cca 0xa846c980750d4e))) (q (q (w 0xc34187885d0462 0x23e43e288731696 0x122c22b860f0f0a 0x22a433c84bf1b16) (w 0x2ac3bd409f8082 0x106c04f82450336 0xfc182820501d2 0x34bc0c981ed0a5e)) (q (w 0x1c2445488db1132 0xec402c403f8082 0x21740fb819102d2 0x22643e2862d02c6) (w 0x89c34f405991b6 0x25940b188e500fe 0x1fe6c5860f0f0e 0x9a46f685990449)))))) (q (q (q (q (q (w 0x27403f818306c6 0x259411b8a4500ce 0x20c3c288f90f0e 0x1fe6c5860f0f22) (w 0x27e42e843103ed 0x37b406f836304d1 0x21cc02c8183013e 0xaf46c5806f00fe)) (q (w 0x1f143168589116e 0x20c3c386fd12ca 0x236c44c860f0f22 0x221c02087091152) (w 0x100c04a81a880ff 0x2c7441682b103f6 0x11f415b82bb0f12 0x11bc23480db06ba))) (q (q (w 0x1f14217841d000a 0x1e344f087870dfa 0x28cc0488a51046e 0x27e307878511f2) (w 0x362c47280670671 0x8dc04f841b0916 0x183c3c288f90f8a 0x20b417d854a80cf)) (q (w 0x5a45d983b1108a 0x27e28f88990322 0xa8410d8dfd0569 0xafc6f682cf1426) (w 0x362c037809f10ba 0x21cc0c3841b0916 0x34bc2b7807f00ce 0x1e1c37e89bd0f8a)))) (q (q (q (w 0x1e44041878d13c2 0x22a446d88990c1e 0xfc44380410e12 0x4e41de8ddc80cf) (w 0x99c150407f885e 0x1fc055c41b1b16 0x7146f6836110ba 0x20c3c287c50bca)) (q (w 0xcac45b85130f22 0x183c3c689e11236 0x99c0e1885c81b7 0x183c3c287c500fe) (w 0x36c4e983610156 0x2334289832b116e 0x1e143e28d2f00ce 0x183c3c6891b13c2))) (q (q (w 0x1c2445488db1132 0x19e01f88870082 0x362c03781ff00b1 0x25943e28589057a) (w 0x22a446d860f0f0e 0xc2c55880410e12 0x30da02cc8870612 0xafc1508075044e)) (q (w 0x362c037809f10ba 0x1640c3841b0916 0x1e344f087c51a5e 0x22a446d88990c1e) (w 0x19c55880410e12 0x106c03f4059807e 0xa841648d8b10ba 0xfcc19581a5116e))))) (q (q (q (q (w 0xc2c1848059119a 0x1c2401f888700ce 0x246c4f087c51a5e 0x236c44c860f0f1a) (w 0x24e201fc0411152 0x1d544b287130bb2 0x1dec0e8859080b3 0x19e12082f10336)) (q (w 0x74a01fc03f0041 0x9041788b4b04ae 0x1fe0348ba880eb 0x8d40388281034e) (w 0x904046409f868e 0x6843008a14811b 0x2ae2cb8599054a 0x19ea06dc23d1691))) (q (q (w 0x3aa06fc3d107a6 0x58e2cc80eb879e 0x84a0b4cba90541 0xcc407f8c290b32) (w 0xa5c10d830d0402 0x14bc07484af0306 0x5f6157856f0c5a 0x21740fe84af024d)) (q (w 0x15cc2268bdf0586 0x64e3d580210f8a 0x5f446685130b56 0x1eac47c89650f8a) (w 0x1a40ad833482fb 0x8740b0821280d3 0x8045778ba9157e 0x88403482970406)))) (q (q (q (w 0x3a40648183108a 0x15bc316852f0a3e 0x169415780210f8a 0xbc40b68d9e82b7) (w 0x27c5f882bc8337 0x25943aa87c50ae6 0x20c3c287ab0f0e 0x22dc454860f0f22)) (q (w 0x2c042cc809f8042 0x183c3c287ab0b12 0x16ac2898021116e 0x69413b81688343) (w 0x211411080690387 0x68442e81270336 0x21cc0ad88cd0b56 0x16243e28b0102fa))) (q (q (w 0x1e344ca878712ca 0x1e4404187850f56 0x8445b88a90c1e 0x1f442e4127855e) (w 0x22a4262863300ea 0x1d6074851f0082 0xa8404d83690355 0x59c27a8c110696)) (q (w 0x3a4257818300ea 0x25943e2803f0702 0x1eac3c687730f0e 0x236c454860f0f0a) (w 0x64a03ec0210082 0x1f446685130bda 0x1e3448d87870b12 0x22dc454860f0f0a))))))) (q (q (q (q (q (q (w 0x34bc46d81270042 0x345203ec041007e 0x8408e80690026 0x211418b83b482b7) (w 0xf8c6028ac1009e 0x13d4608834b0122 0x60c0ad816707c2 0xfc1c080e900ea)) (q (w 0x1dcc3c389650f8a 0x20c3c287ab0f1a 0x236c454860f0f22 0x3aa03ac0210082) (w 0x3a610d81f505be 0xe040cd885d013e 0x21cc3c880830f8a 0x246c2898589129a))) (q (q (w 0x1dcc2cc87850f56 0x8445b860f0f1a 0x3ac03f81c2813f 0x27c422822102ea) (w 0xb74289894d0b32 0x1f44398075119a 0x34bc01f8381024e 0x1e1c4b285890f8a)) (q (w 0x1eac3c6891b0ee6 0x183c3c880830f0a 0x10446d88b71152 0x61203ac2af0042) (w 0x2ea411b809d1536 0x843e28ab110e6 0x8ec036407d910e 0xd3c140822b0452)))) (q (q (q (w 0xaf436780b5068e 0x9ac14a806f105a 0x874166815d04ca 0x4645778ba9066a) (w 0x1f141848201165e 0x26544b287850b12 0x8843c880830f1a 0x26f438a885d047e)) (q (w 0x22dc454860f0f0e 0x11c0b4406d8042 0x1b414b85b50616 0x14bc28f80c9108a) (w 0x25943e2856f0c5a 0x16943c880830f0e 0x1e143d585891602 0x8445b88a90c1e))) (q (q (w 0xe8c1dd837e808f 0x74275840f07be 0x21744168493010a 0xd041508ae715fa) (w 0x1a0c0b4801b036e 0x1f141c081a7034a 0x26cc3c389bd12ca 0x2c043c880830f1e)) (q (w 0x183c3c287ab0b12 0x16ac01088b71152 0x1b60cb8047119a 0xd3c03fc2670311) (w 0xa4c0788347013f 0xafc2b941278a26 0x2ea40ef812702b7 0x16243e2806d0616))))) (q (q (q (q (w 0x20c3c389650f0a 0x22dc454860f0f22 0x11c46685130042 0x404367406d910e) (w 0x3f6169833701fa 0xc2c19a81250289 0x211411080fd030a 0x11c46685ab00da)) (q (w 0x1f1401f8b0100fa 0x23e43c389650b12 0x1e4404187850f56 0x236c45b88a90c1e) (w 0x11e44380210082 0x274036c59702cd 0x2ac44398ba9046e 0x1f644380210f8a))) (q (q (w 0x124c042801d1bc5 0x2bf44e9882d06ba 0x1a0c669801b119a 0xc2411081a7108a) (w 0x3f442e8341060a 0x1b45738d8b1752 0x6e01087c50702 0x3c2042c22102c5)) (q (w 0x77c0ad8293013e 0x4c46685130796 0xc2c5d48085108a 0xe0403e801b023a) (w 0x25942c487c5007e 0x246c3b98787137a 0x26cc3c288f90f1a 0x183c3c880830f1e)))) (q (q (q (w 0x10446d88b71152 0x1d402388870042 0x9fc2b940139a5e 0x2ac44398ba9046e) (w 0x6e44380210f8a 0x25c441680ab10b9 0x8446d87c500c2 0xf8c1f2834a80c3)) (q (w 0x2334289894c80fb 0x1f4560884500c2 0x16642cb80910036 0x11c009803d1822) (w 0x25942c48d2f007e 0x246c3b98787137a 0x1e143d588f90f1a 0x22a430787910106))) (q (q (w 0x8402088db116e 0xdd412e401380ea 0x3b417f83a4808f 0xdc4052828507fe) (w 0xc54027805d0816 0x13e122808d062e 0x28c030c0ab1059 0x2e3c0b8854f0022)) (q (w 0x5cc42e884502c2 0x236c1ba851f00ce 0x26543c389bd12ca 0x34bc00986110f1a) (w 0x10445487c5007e 0x12a407b84408023 0x6140e784c5068e 0x1c444b2803900c6)))))) (q (q (q (q (q (w 0xe62d4841b0f0e 0x1bc14f81d51059 0x26cc0b68bdb04ca 0xcd2033c2f10f1e) (w 0x2114110805b0242 0x217401c830f00ce 0x1c4c5ef822f0462 0x1f143c880830f0e)) (q (w 0x246c2f685130836 0x5fc22b86110f1a 0x4446688731152 0x34bc009804111b6) (w 0xbc40b6875a80b7 0xa9c03c885d105a 0x1c4c5ef822f0462 0x1e44041891b12ca))) (q (q (w 0x1664289841b0f8a 0x21143c687870eaa 0x21cc02d82dd1442 0x18443c6891b11b6) (w 0x4c0bf80411152 0x4446685131a5e 0x26f44b280aa80b7 0xa74127812280cf)) (q (w 0x20b40a788450442 0x1c4c11a803900ce 0x1e44041878708ae 0x144c20d87c50c22) (w 0x13c42e80678b56 0x2334454817f0b4a 0x7c08885dc80df 0x13c5d98315075a)))) (q (q (q (w 0x13e23c808d0336 0x29402e8dbd0521 0x13c42e8061048a 0xb744e9817106ba) (w 0x44466805b00de 0x259446d87c51152 0x1e3448d8787137a 0x34bc00980410c22)) (q (w 0xc42e04011807e 0xdd454c4031808e 0x1e1c4dc8712808f 0x144c0488887046e) (w 0x11e42d28047119a 0x21cc52881711466 0x1e1447c8011110e 0xfc69780130c22))) (q (q (w 0x274c1ae846c809f 0x24402785c1119a 0x246c23c88731466 0x18443c288f90f1a) (w 0x44443803f0026 0x50c2f28334809f 0xc2c30887910106 0x1494107832480b7)) (q (w 0xe408e805b105a 0x19c389885d0476 0x1f14308878708ae 0x106c2d58513110e) (w 0x10445488db030e 0x13c01888cd0022 0xe601f8d2f0026 0x88456083e301d5))))) (q (q (q (q (w 0x20b403c84c5054e 0x1c4c15f823b1766 0x1e4404189650836 0x274c28988870f8a) (w 0x1e1c3aa85991236 0x16e0b8878d0ee6 0x16c02ec41d08cd 0xe416e89d306ba)) (q (w 0x22a40278031119a 0x236c23c83810022 0x104308878d1236 0x8401f8d2f0026) (w 0x4e5d5835e8023 0x3322018c0df0311 0x68c5c780b50a66 0xb4419b81e1028e))) (q (q (w 0x1a40d286b90062 0x1e1c4b2822101fa 0x1e44041878d132a 0x184c3c287ab1296) (w 0x30ec00840318b56 0xfe6e880048073 0x77404e850b0035 0x162445b887310ba)) (q (w 0xe455880d91152 0x26f447c87ab0106 0x1e1c3c2879112ca 0x4463c80410c22) (w 0x11bc23e8b5a8037 0x373462f805d009f 0x18ea02dc139000a 0x13c233405d94ca)))) (q (q (q (w 0x4e4002805d163e 0x197463c842f083a 0x221c20d8bba809f 0x13c454887311aa) (w 0xe400d80110082 0x10bc20e805a809f 0x30431b405b8cba 0x147c2bd865d0c6a)) (q (w 0x13e008804f0b6e 0x217420d8513035d 0x16c4548873119a 0x10400d8c79009e) (w 0x326a00dc0210022 0xa04027c41b098a 0x1d544b2858f0a5a 0x18545d88787046a))) (q (q (w 0x16e0b0841b0a2a 0x163c57381f30311 0x26f4389805d8b1a 0xafc42e86190f0e) (w 0x18644385150f8a 0x8a426280cb1699 0x19e1a38281037e 0x57c02a836d0d1d)) (q (w 0x10fc21d81050a2a 0x106c28a80670a5a 0x18202ac58f0b1a 0x4446a803918f2) (w 0x1fa030c0411152 0x1fa034c3490686 0x3d421d8bf7079a 0x106c00b83a100d2)))))))) (q (q (q (q (q (q (w 0x2d4c07d80c280d3 0x80c05e406f80f6 0x9ca03ac12f04ee 0x21140a788b701be) (w 0x2b9c38a8cbd1746 0xe444382bf059e 0x18543c38965137a 0x15bc00d85e10c5a)) (q (w 0x217402088a90f8a 0x84030801118f2 0x6e12387ac8023 0x1c0048c4f0f59) (w 0x38c5a640078016 0x106c4b28711087a 0xe61f7813c8013 0x1864678ab910d9))) (q (q (w 0x1c1c15b80e103d1 0x4203ec2370232 0xd1c0a6407f8382 0x79c0188ac0810b) (w 0x21429685990026 0x193c02b40138a26 0x1044bc8a8e8063 0x25d202bc011037a)) (q (w 0x36c4be406180c2 0x36840308583076e 0xb3c1a6841b01b2 0xe5403f89790052) (w 0x4402b81bd009a 0x1e140b2867e809b 0x196202bc7e50c2a 0x1042c48057021e)))) (q (q (q (w 0x1f9403f80110052 0x1944314057809a 0x106c0b2871280c3 0xff430a878700c2) (w 0xd3402080311a1e 0x1343f2807f0052 0x2e9418286510c82 0x182018c01100ae)) (q (w 0x227c308878d06b2 0xc406c8c370fca 0x2e9432083050b4a 0xd3402087e500ae) (w 0x1fc00880290ca2 0x1f45284031809a 0x21a443e82cf060e 0x1c4c02bc5170a26))) (q (q (w 0x1e1447c87870dfa 0x162406e87910106 0x27743c287ab11f2 0x18630a87870eaa) (w 0x15e2898057118d 0x106c4018af3113d 0x169402b8713082e 0x1845d28641065e)) (q (w 0x20c4ee82d901b2 0x1d5437e891b11f2 0x1e1c3c687850f22 0x1040188be70c2a) (w 0x440148651069a 0x2a3a018c04d00fe 0x1043c387130836 0xe443f28377069a))))) (q (q (q (q (w 0x177c05983950466 0x4403f80290062 0x13600c80318c2a 0x2b940ec86d50541) (w 0x1b8c37f802d056a 0x19fc34c8307059e 0xecc05480cf0a26 0x2f9c0de82d907b6)) (q (w 0xf74118804d0ade 0x106c1fa807f0052 0xd3402080310772 0x177c00c402d8022) (w 0x460088031005a 0xb60f5826d04b1 0x25940c18ba30a2e 0x17fc3098787137a))) (q (q (w 0x8d414081da8063 0x13c3aa803111ca 0x1664309878712ca 0x1062108cc08063) (w 0x8aa026c0590f0d 0x2bec425404f820e 0x1e5202bc815105e 0x21b442b88c70462)) (q (w 0x1864a4821080b3 0x1e1c4de805d14a5 0x346202ec5150c2a 0x1ec14d40658022) (w 0x4441582151b06 0x20b4170806e80ff 0x259403f82e90b12 0x184c3c389bd1316)))) (q (q (q (w 0x22a4032885d1166 0x35640d740658042 0xdc008887114fa 0x9fc226406f90ba) (w 0x2114030887280ff 0x194037882d1202 0x18601088a910ba 0x972032c01108d5)) (q (w 0x22cc2db805706ba 0x183c3c689e100ca 0x15e0308219109a 0x259421f84170235) (w 0x184c02e8787110a 0x234c415853d00f6 0x86401b80110f86 0x225c0a9884280cb))) (q (q (w 0xb9a037c0111056 0x22cc160816f0322 0x300a042c5b70a3e 0x20cc40c8875086e) (w 0x1d5403780bb190e 0x22cc30a8787010a 0x21da032c21900ca 0x162c05d88a1010a)) (q (w 0x19445386130f0e 0x15e008806100ae 0x163c3d3804f178d 0x1e1c4b289bd0b1a) (w 0x106c47788970c26 0x8c403d88e5082e 0x21c44698a7d1056 0x18401b80110f86)))))) (q (q (w 0xd5a027c85d00ae 0x225c44a88430aaa 0xbc2db88711056 0x132c221402f8022) (w 0x107c0f9820b0312 0x8bc51a826d11ca 0x1684174841d0c16 0x25944c589bd17ae)) (w 0x1ec00d86130f0e 0x15c017882d0a3e 0xbe030804f10ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31608652914097814383393942218866687913352927346709),(1,631425591254474176301477593212),(2,120960373178458),(3,195733740748805),(4,1032527225502692247679283970078),(6,1787965339641208836),(7,8892371093253520957593),(8,253),(9,151404298543577825995121266492958878278574498137365259319039377412),(12,1917048),(13,12215287813),(15,11275534473),(16,2080888),(17,959382182841122972),(19,1842014031989407748),(20,17114234932),(21,14943574136288721600516),(22,6247281769338271876866740802961452),(23,628946386260955585197594583125),(24,4464621022629088346165),(25,842272647731691668),(26,13691617436),(27,1917053),(28,4132570630350069678110),(29,119997324875349309469663236),(31,990907377548197978),(32,4464553468634811818037),(33,117661972004869),(34,17114652855),(35,8781708652006201696422),(36,596759038692835039703073423528),(38,113944874443368299990908981),(40,207266330951709),(41,127008023158965),(42,321048433906380497912857035063793865502991775481085956),(44,126039372167908453981749330),(45,4464594001031323885609),(46,4464593997731044171780),(47,16107577515),(49,427889248835059742),(51,470965917551810995147875068118817579352068),(52,309074350790723615499100484920452877677315788124659716),(54,911158025127079012171409227780),(56,1787965339506991108),(58,6937213027505272988817666328707126),(59,93700606421159527641382971),(60,841827035144225535293424549892),(62,3568546645195166872922370810909554457855713284),(63,3813849399190056737252450980600938174448107524),(64,1085496715363180634),(65,3547457),(68,972894631594729629),(69,140754602877141),(71,7969952818726497132709),(81,1040449724912754841),(86,959370087005331609),(87,940942035619001954950856482852),(91,1017930626056495273),(93,229256563482677),(98,195724143550532),(99,767553957406898157617884225540),(100,8781690634857973473449),(102,13209017279141536088102),(104,140202162446388),(105,1531292598487629901),(106,767598994579597709721581092902),(107,8523301086746266378393),(114,15975290243231277899801),(115,959366238378991769),(116,500948815519637470450995168336996032897028),(119,846844682422695425173577195542),(122,4464472393944639283225),(124,1612349146651091017),(127,175926021586973),(129,15385147557460670873604),(132,13209003790334295916614),(133,9445818451460476879000),(134,1148536116775182519),(135,17114734779),(137,8781695141207319666846),(138,1396220891536728102),(139,1053968764762734642),(140,1441214007192543279),(143,53171269989662569628597167924030169106),(148,7018411948854286449054533474811925),(149,64987621932511118841028729),(150,1062183687162683063663138996291),(152,117110136447129),(153,7969822189595540005000),(154,118211795583124),(159,841827035218026043279745056772),(160,4464521940138549551129),(164,8458019849992731988934586936836100),(165,1612345298024710191),(167,118209782292633),(171,129205368479898),(172,19949416089176902293667844),(175,2804202359321729925138),(181,255039224581488759049782706180),(188,591805464962424588981524570248),(189,1324087980348211239),(192,255039224581425708654999519236),(193,186923084324941),(194,4169315466720074498052),(196,1747438439814627332),(198,170434436227127),(199,1783467236833591300),(202,8671005645374336860327),(204,1769983375986360324),(206,1805985234970443780),(207,220457316237342),(210,213860246470686),(211,217708537167902),(212,215509513912350),(213,213859440934916),(214,108208158978402740492623910),(216,563016479579480093),(217,70126220838730839413260441),(218,120960373571674),(220,72846340749793457857699976),(229,855784546662342809),(230,27506124907062259125280772),(233,76775460533160478512660650),(235,14832468058),(239,21475344429),(242,17114734775),(243,2804139310576415580188),(245,3136288802389744779285),(248,28110846098317549125206020),(249,213860716535812),(254,31133049908326391034822660),(259,1153054009718202543),(260,108202661236107752769912862),(262,218259165700100),(265,307032101584111000490510352388),(266,1135006073419169829),(273,1148556459149066298),(274,462804125310120418611111156824989814112260),(277,37480131907816965250711556),(278,129205368488123),(292,11364338392907079131156),(294,1058466872805662810),(302,130857387475127),(307,124835942883499305475727364),(312,9408911461311208661179),(318,421967250557172201111140512029459985088516),(320,382843904430669842),(321,9408807862024956977305),(323,7010587006258583486614),(324,6652907672143294846633571762028569),(325,1058466872805679194),(336,213312839319556),(337,959367338091905177),(339,32705069103504498339286810189331334589155639443460),(340,138554170310740),(341,64382236690005368275009700),(342,101716906541208),(353,15237474523479162675251),(354,8117513260516687315034),(363,25234997372),(371,129205166981284),(372,1711436583582212125),(377,8117526771866264838297),(382,9445881501856065781943),(384,76171108344370893684162716),(385,1540281106178498585),(397,959382731254735001),(398,11438125357665502019736),(399,990910129816936596),(403,76773726363573865208463530),(404,1612350795918204966),(405,108210962428585053182926921),(406,129208120107098),(407,1076489516377096350),(409,792315780175081872368882360324),(412,508961185597636612),(414,968391031363322009),(415,72846340961481333786484887),(422,2089050),(424,11953868503918762827842),(429,1058470171004715098),(434,1531273906924200013),(449,1441220606476812317),(451,1153061708514181278),(452,9445881522198909255734),(453,140204645892283),(454,140200283398255),(455,544992185868279858),(457,7424248313858473830319408588374083),(459,9298194941127789527099),(460,4464553468634677567541),(461,855786745685713044),(462,1135009371954053173),(463,51509674140279809705900216194512863236),(469,563016479982395451),(470,131957033582760),(472,131957033337000),(480,113263389532251),(481,963871487609348248),(484,544986138151632964),(491,140203773485214),(492,16912449656),(493,16107110512),(500,12175328522440708546626),(507,9298194943330705801340),(508,7859263336088996323497),(509,959379434062266504),(514,8560329700476840362153),(516,1513271052884099148),(520,8855473083361713324142),(522,14295916634),(524,563016479982395465),(526,14430134362),(531,14832803930),(538,990910129817165977),(547,1153040266091430085),(548,117112082874458),(550,4464553466435654311989),(556,4612127421224354021426),(557,1032550203062307902870994173993),(558,129207046414519),(559,1612347497383583817),(561,12617996332615760011289),(569,118211795869897),(581,544982289659535380),(588,9445881516149314109622),(597,8117540287059636199510),(599,12617982821817884532767),(624,138551216799855),(640,140203505017034),(670,1135017065582338117),(697,544989436820758578),(708,14363033683),(713,1153040265822584984),(723,11438116335072815579174),(734,118211594346649),(737,132507192058014),(758,1612350795918270511),(759,1085498917473976536),(771,1711436583984865309),(788,1153054010053828780),(820,1612420071593664610),(827,138552223965370),(831,227055728476210),(882,1396149973036736534),(883,544992185868263474),(889,815249400968618132),(894,3416379),(897,4464575984433589985302),(904,3416411),(905,229254751731762),(907,3252549),(918,17114734823),(921,118761685950662),(928,15168323765),(929,15772303541),(932,16107151365),(934,13209012797537443446854),(938,3416421),(953,3481969),(954,127008023158985),(956,17047568509),(957,15973834939),(958,94909974836499244401467418),(961,1396149973305188390),(978,195719982514212),(981,3383639),(1010,15705358435),(1021,120960709206164),(1033,1085496718383702182),(1138,66527030820914),(1145,66527366266918),(1146,66527836299302),(1148,3383607),(1150,1387141674136051732),(1152,132506923622569),(1162,11437373172956055093273),(1165,3481959),(1168,129205234262170),(1172,11438125366461595041960),(1180,1603335349118509092),(1189,1540287703517159503),(1190,108211478892380371997573199),(1193,3800470677031586553897),(1194,828762948696719399),(1197,66527030706212),(1202,3416405),(1209,186931338715141),(1217,14430150806),(1221,3416445),(1223,68727597662268),(1226,3481897),(1227,208915598639163),(1240,8458532399486750099253676430778418),(1241,3514649),(1246,3416373),(1255,196819494158374),(1257,196819964190790),(1262,23892639749),(1264,3481929),(1267,13135613054937746448420),(1281,208915598639157),(1293,1396163716932083743),(1295,140754602647735),(1296,13208364209366475661353),(1305,170428262178838),(1314,1396163717200535577),(1317,108208159095515022501929030),(1324,12617996334815924117529),(1325,68727597662261),(1339,131955623436372),(1342,138554169589859),(1345,17114316911),(1346,140203505017022),(1352,8670987631525918818479),(1368,139650460467263),(1375,1441214007326769193),(1376,1657386792661942313),(1382,1878059874593038386),(1384,118211795673241),(1422,1477242805352472646),(1430,13624737989),(1431,1333126515751460872),(1433,1878059875398467634),(1438,13134464626585258762260),(1439,121510330695877),(1440,117661368910023),(1451,1396146124410445846),(1458,1387163115082653732),(1459,1135009372893577279),(1479,1333127614860410916),(1487,544989437089210418),(1488,1085496717980688559),(1500,544983389171138582),(1515,1531292598890307604),(1516,1711436583985127484),(1518,140203907727550),(1519,1878054926387961875),(1522,140203705983159),(1523,17114734827),(1532,195717969240100),(1543,108209781791925588034134052),(1546,1612347497383321641),(1547,1148547113099509926),(1552,1148520721666203814),(1553,124259244089522),(1557,169331434946613),(1563,544989437089194034),(1571,112162871140533),(1574,574473699433001613256558190728),(1582,1396148323769171990),(1583,126457461932231),(1584,15772238011),(1586,972895731106373791),(1600,131953878605882),(1615,17047715953),(1622,14832804012),(1631,17114734782),(1632,544989436485001269),(1633,968391031027835033),(1638,68727597662267),(1640,140203236450487),(1646,140201558532279),(1654,132507192090782),(1663,8855473093253559672903),(1667,16913400042),(1669,102265185853589),(1670,846777347407716521),(1671,140201558532283),(1676,17047716074),(1680,9408920472356874223670),(1684,17047617661),(1689,1058449278673223853),(1693,15503868091),(1698,918837140468826260),(1708,1135024768069632083),(1726,131956831395942),(1733,544982289659494429),(1735,1080963973643755579),(1745,93700606493219322716291184),(1748,990909030104211609),(1752,8486475169637231820950),(1760,9298122893429356421191),(1779,132506923417758),(1781,93701049016916508178088039),(1783,36573142359167619555549221),(1786,1860040527677186101),(1797,1711499812279394396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462923 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22a2027c0110551 0xbe3968021005e 0x154c00785c30225 0x41c47e400f8146) (w 0x4fc296822b0872 0x163c3aa8965137a 0x185402d87870b1a 0x443e18843042a)) (q (w 0x21c414c80d680af 0x184a030c011089a 0x18429e8897009a 0x29f46ac801100ae) (w 0x217401788b511a6 0x34ea026c0370022 0x17402d8885083a 0x15e00887c31086))) (q (q (w 0xcfc1cc841d08d1 0x15540a7840510e2 0x11f44698a7d00ae 0x40c3c340578022) (w 0x13401b805680b7 0x204a026c02f10ba 0x97202bc5530322 0x238202ec32d06f2)) (q (w 0x130c52d40618022 0x1be50d807e80cb 0xba445b88730b3e 0x262c47c87ab0b42) (w 0x6c30987870f0a 0x18442e804d00ae 0x2c4081805c80af 0x1e1c4b289730b6e)))) (q (q (q (w 0x15c026802f0c2a 0x34c037405780c2 0xba445b858910e6 0x262c47c87ab0b42) (w 0x184c3c3878512ca 0x15c030885d0036 0xf4c0f181ea8037 0x24e44f38bf916ca)) (q (w 0x444218215167a 0x26f44b28755112e 0x18bc5b240578022 0x21140b0893913ce) (w 0x26f44b287551132 0x240430a878700ae 0xbc00d800f009a 0x3e39688a910ba))) (q (q (w 0x2f9c00c401b8042 0x3e007801b0033 0x6e4ad81e103cd 0x256a017c05b0c1d) (w 0x239411a82811bde 0x6c42cf818903e6 0x2334289804d8b42 0x217400780610f8a)) (q (w 0x104c01f850680af 0x21c201fc41d08f2 0x37d41188885143e 0x18543c387850e26) (w 0xd3420d86570052 0x15c5f3800f0fca 0x10c017400f8022 0x1941a640438986))))) (q (q (q (q (w 0x3e02b800f0052 0x3c4548be7009d 0xd141b08384801f 0x62439481ab0812) (w 0x27844728235004e 0x82027c60f0f1a 0x3e0078019001e 0x17f428b80d30059)) (q (w 0x1c026402d8bfe 0x26f42d0802d0eaa 0x1e309878712ca 0x2362016c85d00c2) (w 0x441a6841b0062 0x3c0168029000e 0x1c53b88a6800f 0xf6a003c011001e))) (q (q (w 0xf64007802d8b2a 0x122003c011000e 0x16dc28f84130aa6 0x414083825a801f) (w 0x1262db877a8063 0x2352026c0110739 0x2ec2c588870092 0x238442e86110f0e)) (q (w 0x4464f801111b6 0x195c04588b48093 0x43c44280410022 0x445f38a7d069a) (w 0x1e146fa82228083 0x1c02088d880af 0x10600880490052 0x16e5f3810f10fd)))) (q (q (q (w 0x108438982311a41 0x9c417088b11856 0x16c46788810b92 0x1e1c4de80bb0b16) (w 0x1c014834d0c22 0x2a12020c0410092 0xec41b9805b9a1e 0x2e3c0b88c170a92)) (q (w 0x234c28f85c9009a 0xa442182150b06 0x35202ec0110bc2 0x3240d9854902e2) (w 0x196008855b0eea 0x62c542811510e1 0x1be0088c1702e2 0x22140488a3310e1))) (q (q (w 0x2d04138898319a2 0x54402f806500de 0x140428f85c90af6 0x4401480071a0e) (w 0x15e008805680bf 0x1784024805f00b9 0x1e1447c878d132a 0x1042ca80410c22)) (q (w 0x22644a5804e8083 0x121430081f1116e 0x2bc12a803108e2 0x167c2ca82e11406) (w 0x2334422851302c2 0x26f43d589dd0b42 0x1e1c3c287551316 0x10400384330c22)))))) (q (q (q (q (q (w 0x1c4a018c85d00c2 0x23cc1048231018e 0x246c3c385130292 0x18443c288f90f1a) (w 0x13e02088cc8093 0xdb4479814b02f5 0x1084389823100e2 0x1e3448d87870a26)) (q (w 0x944124405d8c22 0x11c4057820d0e26 0x63c364805d116e 0x26f40cb86070056) (w 0xb8428987550b42 0x18443c3898b0b3e 0x1054040800480bf 0x280c44384bf00be))) (q (q (w 0x277442e80bb1a32 0x18443c387551316 0xc40208007009e 0x184694801100c2) (w 0x13e5f380368063 0x232c6be80111196 0x15c30c405f8022 0x144c1a688b50842)) (q (w 0x17c045801117ce 0x195c00380410052 0x103417e40658062 0xdc032406f99ba) (w 0x162032c03117ce 0x2ec64040598b2a 0x2841eb864a80f7 0x9146108291055a)))) (q (q (q (w 0x5c40bb88710632 0x8540268b8f1a0e 0x4446c80291086 0xdbc0748048809b) (w 0x3e429b8109023a 0xc643258a8307ae 0x15c442823110e2 0x22d42108cc10e26)) (q (w 0x246c3b98513069a 0x27743c880830f1a 0x1e1c3aa88d90b32 0x12600881970c22) (w 0x22143be81cd1981 0xc143728871021a 0x274c0a584e10b52 0x260c233809106ba))) (q (q (w 0x134024842b08e2 0x1bf4289834d11b2 0x23e43c6891b132a 0x1e1c3aa89dd0f0a) (w 0xa402f80650c22 0x4400380410062 0x1c41a288928093 0x1e940578255090a)) (q (w 0x162026c2e102c2 0x174458810d041a 0x1b242cf818f009a 0x165403d85a10056) (w 0x26f44ee80490c0e 0x18443c387551316 0xd34014805f00ca 0x1e02080070062))))) (q (q (q (q (w 0x662014c4150891 0x4444240318b42 0x12600888428083 0x225a026c0111169) (w 0x4446540578022 0x17600888d880b3 0x20aa02fc011114d 0x441ec40658022)) (q (w 0x1ee008887080e3 0x1f0a03fc01111a5 0x442d340858022 0x23600886768117) (w 0x341a04ec01107ed 0x4416b409f8022 0x28e00883008143 0x422052c0111bd5))) (q (q (w 0x440d640a98022 0x2be0088a7c8157 0x14f2059c0111495 0x4427040b58022) (w 0x2f60088dc08177 0xa060c0110711 0x441c540038022 0x31e00883968187)) (q (w 0x82008c01116cd 0x3260038019000e 0x317c23780a71bcd 0x32e20e828b036a) (w 0x36c2067c4790a19 0x14ea025c04b014e 0xa2400b8175165e 0xe1c238804a814f)))) (q (q (q (w 0x33c09b8cbe8097 0x932067c4130216 0x10742de40d3883a 0x61f4800081ab) (w 0x10740eb80d30589 0x1c4064802c81a7 0xb61258007800e 0x166328d0b0009)) (q (w 0xa446d803f1659 0x109c2258da90b2a 0xa6003842b08e2 0x112c1a081e70a59) (w 0x265c25f84c9098e 0x262c46685130b42 0x65c30887870eaa 0x11c44438029005a))) (q (q (w 0x12aa014c0610856 0x10ac22b8427000a 0xf042be400588e2 0x8c1a98473038e) (w 0x4b420480f51132 0x834389823b02be 0x9c1a087290f4a 0x131c676844b031e)) (q (w 0x333401b84bf0992 0x165428985a111b6 0x23344438845105a 0x2246328ad1000a) (w 0x27743c7842b08e2 0xa430887870eaa 0x1e1447c8929000e 0x1603080290c22))))))) (q (q (q (q (q (q (w 0x236c06a803f0195 0xdc2ca84bf0986 0x144548887199a 0x47c15b402980c2) (w 0x20c2d0858b056a 0x1e4402886fd17be 0x8dc22c86110f0e 0x221c439851305aa)) (q (w 0x2ac400288cd1152 0xe2002c02900c2 0x7f429a84630b5a 0x31745ab831102d6) (w 0x1eac2128423122a 0x1e14389891b11f2 0x26430a87870f1a 0x17a40514029846e))) (q (q (w 0x148c6998505189a 0x1c20984850046 0x21140b882868073 0x22641b38017139e) (w 0x85c00a80910072 0x20b418280bf0172 0x4140808383063a 0x36a414580f300a2)) (q (w 0x22dc3e2841503e2 0x23e43c6891b097e 0x20c3c789b30f0a 0x23342d083d30f22) (w 0x1c219859511b6 0x62411d81aa802b 0x13243b787130726 0x5401584211296)))) (q (q (q (w 0x246c00288b70f8a 0xf4c3c287ab0f1a 0x162c01b8595199a 0x144c4c585a1110e) (w 0x5646686110f0e 0x6243b5839304cd 0x22a4266894d0062 0x162c2d080150b12)) (q (w 0x246c3d583d30b2a 0x1844666878d0f0a 0x1f1445b88870a26 0x160308005119a) (w 0x11c45ee866908cd 0x195c215833d040e 0x12641bd40158826 0x79424486570e66))) (q (q (w 0xe660a8054802f 0x1201fc657019d 0xc0c053404f809e 0x195c037804a80ab) (w 0xd9c4a580548097 0x9e404a816a80ab 0x1a037c2370f06 0x18a422340958506)) (q (w 0x124c00e83a90372 0xa7c32b84130ac2 0x30dc02f40a3800e 0x28c1c7804d002e) (w 0xd340f2807b046e 0x2f9c03f85190082 0x28e0278059000a 0x134001802900f5))))) (q (q (q (q (w 0x1fc28c80850bc2 0x1ba001c06517ce 0x246c47c842908be 0x1e343c28b33159a) (w 0x8dc18386150f0e 0xc01f80c100ae 0x2f9c03f8085069a 0x10405180650cae)) (q (w 0xe0278059000a 0x17c0268015002d 0x1bd420d84211236 0x79403d80a512a6) (w 0x1fc28c8041069a 0xc024800517ce 0x164a00ac04f00b2 0x5c404882910642))) (q (q (w 0x17c4e78461090a 0x39460a803903fa 0x2594388891b0f56 0x1e143c787910eaa) (w 0x8bc11d87870f1a 0xa408b861900f6 0x104c01f804d0842 0x146404285e1069a)) (q (w 0x12432b8be700fe 0x29a00bc06500b2 0x12c02680bd01ca 0x117c03480a500be) (w 0x278448d858f11f2 0x1e143c88965132a 0x15c30c87870f1a 0x2142f0834d002e)))) (q (q (q (w 0x2f9c03f85190082 0x1640018049000a 0xe027801500ca 0x563df802f1145) (w 0x252c11d83930355 0x1dbc10688b10cfe 0xac0c4818f01a2 0x220428985a10b16)) (q (w 0x131c4ee87ab118e 0xb41a68e0b0992 0xa62ca8da2802f 0x21b401cc18d1305) (w 0xfe2ca888100ee 0x1d543c280170009 0x1e3448d87871316 0x5e2ca80030c22))) (q (q (w 0x1c6d4831b0051 0x382c25f8017007e 0x1e1c3c2898b11f2 0x29da00bc0030c22) (w 0x1e1c4c58e0b0986 0xc002834d0c22 0x1eac0774017802e 0x39c04e402991f2)) (q (w 0x1b9c02f403f800e 0x90c03d8237007e 0x164020834d012a 0x12e0038005002e) (w 0x1c6618b3f0869 0x106c06880c6809f 0x1a602f802d069a 0x5c020804b009e)))))) (q (q (q (q (q (w 0xd04047404b800a 0x57404687550f4a 0x184415180ad0f0e 0x5c02c8243007e) (w 0x19a01fc0070926 0x941698d8b0232 0xd942b9823b0026 0x1eac4a584210a26)) (q (w 0x1dcc0418013805a 0x1e443aa89650e22 0x2843c3878d0f0a 0xd341c0803f00be) (w 0x164020805d010a 0x12c0268003000a 0xa544aa4025802e 0x16406380ab047e))) (q (q (w 0x1c1a6804d0842 0x1864048878d1236 0x108401280570e06 0x141a6804b009a) (w 0x9600b80590082 0x1ccc1ae87430165 0x1c02c84710856 0x18643c6891b00d2)) (q (w 0x5c0018041000a 0x1e140148712807f 0xf0a014c6150f0e 0xca2025c0070526) (w 0x13e1b681fd0302 0xa4418280ff0541 0x52c0488171034a 0x8840278461139e)))) (q (q (q (w 0x1eac3c6891b010a 0x18643c880830f0a 0x1c02c8513047e 0x4641668d0c809f) (w 0xfe40fe80890046 0x13c02482090526 0x21428988e50476 0x1e44041878d1236)) (q (w 0x121403d80590c32 0x1eac4a58421000e 0x16402e86190f0a 0xd343c880e5069a) (w 0x18643c288f9148a 0x4c02f402380ca 0x1c443b980830046 0x1e143c8875512ca))) (q (q (w 0xe0430c87870f1a 0x17402c8041010a 0x134002834d0006 0x4e00b8025007e) (w 0x1ec02c804f0411 0x26448d87ab1296 0x1e343c28093012e 0xc02e86190e06)) (q (w 0x134002834d0842 0x2f402b802500ca 0xfc00b80590026 0x1600780368007) (w 0x1c65682f30069 0x15ec0aa8812801f 0xc2a985b70a3e 0x5e6948013806e))))) (q (q (q (q (w 0x147c02381550af5 0x11400b40238b92 0x8dc15a40258006 0x15ec6c7886d0376) (w 0xd6640862f0b2a 0x1e1c4c586fd1c16 0x172428f80130c22 0xdc01280170006)) (q (w 0x5e0aa854e8027 0x1c001851f0e81 0x2d0400b4025883a 0x16dc28f85790af6) (w 0x9400bc0030026 0xfe1a68d28804b 0x14c0034025804a 0x106443b40478006))) (q (q (w 0xeac454404f90ea 0x940098047009e 0x34a4009c01717ce 0x147c0228034802f) (w 0x1a012c5c91c16 0x9400b4035816e 0x18443c3898b0dfa 0x4e01b80130006)) (q (w 0xe402f401780c2 0x1e1438988f90836 0x2e7c308804d0f0e 0x8dc1a68be7015e) (w 0xc00b804500f6 0x27a012c0130082 0x9400180170046 0xe61828a848047)))) (q (q (q (w 0x134210855b1362 0xce2023c5c9069a 0x2afc027c09b05a6 0x11c02480111466) (w 0x1342108713015e 0x8dc1a680850046 0xc00b804500f6 0x1e1447c87870082)) (q (w 0x17430887910106 0x122a011c013004a 0x2c7402f818f0076 0xb4c168835d1306) (w 0x2bc28b807d182e 0xd34042852f0e26 0x27843c386fd046e 0x5c43c880830f1a))) (q (q (w 0x1e1447c8a330122 0x11403d805d0c22 0x106c4c1805e8077 0x4451980910076) (w 0x11403d834d0116 0x15c3c288f90082 0x5c01286110046 0x1f2011c0030026)) (q (w 0x22c0088a33009e 0x8c0268b9f0a2e 0x1e4437e88f90106 0x17430887870f0a) (w 0x11403d8237004a 0x10404280030a5e 0xe00b834d0026 0x311a008c12b000d)))))))) (q (q (q (q (q (q (q (w 0x744490852306b6 0xdc009c0070102 0x8e03080178006 0x963e2802f1151) (w 0x90407380230162 0x8e03080070006 0x2b40f782ef001d 0xc01280070546)) (q (w 0x12007c0170162 0xd0406240058046 0x21c17984551a8a 0x574607403b800e) (w 0x13942c58d450b62 0xac1f6876f0076 0x144c2d08a210e9a 0x1d544c589951236))) (q (q (w 0x1f144228873119a 0x1430887870f1a 0x124c2f08003010e 0x1c011800f002e) (w 0x160588017004a 0xdc17686f31a65 0x3e0038241195a 0x11545968c610ef1)) (q (w 0xc0438489001e 0x4a002c007000a 0x1f144548779005e 0x1840588003000a) (w 0x3e0878002800b 0xa7c0034005800a 0x8e1498006802f 0x1a012c263000d)))) (q (q (q (w 0x904003402f85da 0x10604380068077 0x84a022cc47000d 0xaac0034047805a) (w 0x14e6a28006809f 0x1a02bc39b000d 0x72c00340338066 0x1a6056800680cf)) (q (w 0x1a037c02d02b1 0x4c4003407781ce 0x1e3a1800680fb 0x34203fc02d0449) (w 0xb400d4081805a 0xcbc291857a8037 0x27c01980570276 0xbc029806902a2))) (q (q (w 0x10418f813509ca 0x74a016c0050006 0x72401780338a46 0xd3401d809f01a6) (w 0x55a017c003000a 0x173c1eb8d0f0266 0x5e00b801d0ef6 0x1405885950029)) (q (w 0x34a200ac02d005e 0x2c4021401d800a 0x29dc00e834d002a 0x14001803b00ee) (w 0xbe002803e805b 0x7e410180ff031d 0xfb41b685b1001a 0x144c0bb876f0a72))))) (q (q (q (q (w 0x16842cf802b08b6 0x231c43688b10822 0x262c04f856f1082 0x20c2ca803f8e92) (w 0x1e143c8891b11f2 0x1430887870f1a 0x56017802d002a 0xc6403383d70ef5)) (q (w 0x27c00e8015005b 0x30a00ac0050006 0x17243bd401d805a 0x236c017c09f005b) (w 0x165400a80050006 0x7600e8060802b 0x10600a834d00c1 0x7600a801d0005))) (q (q (w 0x5a021c01500c1 0x1fc6c580b50902 0x1ec04280b117be 0x16642cb878712ca) (w 0x4402f841b00ba 0x10402180030076 0x27c00e80150c22 0xb402c4011800a)) (q (w 0x27c0088513002f 0x1400a80430006 0x14e0fe82c28023 0x8e403e805f095e) (w 0x21428985ed0cfe 0x1e3448d807b00ba 0x7430887850f56 0x540268421000a)))) (q (q (q (w 0x10c00880170082 0x1400a8003013e 0x2afc07f80468023 0x8840428003055e) (w 0x5e00a800500ba 0x16428980bb1441 0x5c1828061150a 0x17404f85970b32)) (q (w 0x20c3c6891b00f6 0x1400e86110f22 0x1600a80110092 0x34a4008c0130005) (w 0x10ac0034013806e 0x52a00bc037002b 0x6a438b835106ce 0x144018818f0036))) (q (q (w 0xc0c3b780750726 0x167c289802b1296 0x22dc41684210b42 0x10cc0cb8005055e) (w 0x262c01b80030ade 0x9bc3c3875513ba 0x246c3c287ab002e 0x6e00986110f1a)) (q (w 0xa45dc8239073d 0x26421084f509ee 0x21cc45b882d14b2 0x277400b88cd0036) (w 0x1e143aa88f90f56 0x4c00286110f0e 0x5e002804a8027 0x26411c827d0585)))))) (q (q (q (q (q (w 0x1dbc1c9801710da 0x1eac4a583030056 0x1c4c4c5891b11f2 0x10843c3878d0f0a) (w 0x144c00a88b10c1e 0x209c3df88c70b42 0x14009834d17ce 0x332009c0370ade)) (q (w 0x308418c851102e2 0x5e0018023006a 0x1e2009c5950025 0x78c0818bd700e6) (w 0x22a4261841b17b2 0x1d544b2898b13ba 0x4600886110f0e 0x6e01b8d290026))) (q (q (w 0x4c00d8be714ed 0x4a419d80008027 0x9c0ce87230d6a 0x25943888bd707a2) (w 0x1e1c17282e30016 0xabc307898f0792 0x620d84c30006 0x6c1a6856f0026)) (q (w 0x544027400b806e 0xb342918a91064e 0x2c001803b131e 0x2e8401283268027) (w 0x1fec29182e703a2 0x11740ca8013097e 0x4e001800b0076 0x5e2003c415000d)))) (q (q (q (w 0x1214209877b0bde 0x22dc02a88988037 0x760028845105a 0x265400f84bf0036) (w 0x1eac3c6891b13c2 0x143088785119a 0x4c00580070bc2 0x72401940238006)) (q (w 0xb3400e801b195a 0x7c01d8023131e 0x1e3448d89e1132a 0x18443c288cd0f56) (w 0x2c00385e1000a 0x34a400880030026 0x3e0078007806e 0xc01d85231845))) (q (q (w 0x33fc1fd80448023 0x1ac5dc822d06ba 0x252c472839300de 0x22c413783190842) (w 0x144c015876f007e 0xabc2ca85a1118e 0x3c001834d003e 0x1e3448d898b0ade)) (q (w 0x20c3c287ab11f2 0x1e1c3aa89dd0f22 0x1c00880050c1e 0x453b400b8016) (w 0x1c1a6856f0016 0xa000c037001e 0xdc00085b70ef6 0xb401b40079a52))))) (q (q (q (q (w 0x60018001000e 0xc087800780c2 0x17b411c80528017 0x1084181807b11ca) (w 0x21400a804d002e 0x1e143d5878d1236 0x17400280650c22 0x1841a680590a26)) (q (w 0x2c04f80010016 0x100424283a6801f 0x2a4560835d017a 0x18443c6891b0ee6) (w 0x4024805900ba 0x3c1d68005003e 0xdb4161400f8016 0xe340d3807b001a))) (q (q (w 0x252c472800f0b56 0x5402684210606 0x1e143d580850006 0x17400280650c22) (w 0x1841a680590a26 0x2c04f80010016 0x340178006801b 0x1e2006c0030016)) (q (w 0xccc5ef8047020e 0x2f94182807b03be 0x47401e83d70c96 0x106c0018085055e) (w 0x1403289650306 0x22007c513069a 0x18c0c286b5098a 0x20403d4009833e)))) (q (q (q (w 0x22008c91b0bda 0xd340428003055e 0x1e3400884570f0e 0x174006805f0c1e) (w 0x2600080070016 0x5dc5ef82a7094d 0x23d403d83eb07ce 0x242d480810152)) (q (w 0x246c3888755010a 0x144c472800f0f1a 0x20c02c834d0836 0x17430787870f22) (w 0x3402f80070016 0x106c0a040098002 0x1b42d581848023 0x3c026894b0656))) (q (q (w 0x27843b980850012 0x1e143d5878d1236 0xd3400887910106 0x17c307878700b2) (w 0x2c02e800500ca 0x27c000800d000e 0xe419940098016 0x166402e8085008e)) (q (w 0x240018011055e 0xd343c389650306 0x19430787910106 0x1c005805d000a) (w 0x6000800d00be 0xc00083e100b5 0x2c04f8009000e 0x82001c0710003))))))) (q (w 0x1600080190002 0x1654002800107b5 0x6 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h54 h58 h59 h61 h63 h64 h81 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462923 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4005,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1129 7),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z443,Z4086,Z443,Z443⟩,Z1349,Z2258,Z3351⟩,⟨(R u6 Z648 6),(R Z1531 u96 96),(R u112 Z2477 112),Z3602⟩,⟨(R u81 Z925 81),Z1799,(R Z2752 u125 125),Z3841⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4023,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1181 32),(R u57 Z2076 57),Z3098⟩,⟨⟨Z506,Z4118,Z506,Z506⟩,Z1416,Z2285,Z3413⟩,⟨(R u7 Z691 7),Z1579,(R u121 (R u81 Z2529 81) 121),Z3665⟩,⟨(R (R Z976 u28 28) u52 52),Z1846,(R u54 (R u50 Z2771 50) 54),Z3881⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4044,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1249 121),(R Z2142 u58 58),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z556,Z4138,Z556,Z556⟩,Z1462,Z2334,Z3491⟩,⟨Z739,Z1693,Z2626,Z3733⟩,⟨(R (R Z1025 u5 5) u17 17),(R (R Z1900 u69 69) u97 97),Z2838,Z3933⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4065,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1307,(R (R Z2194 u44 44) u59 59),(R Z3312 u96 96)⟩,⟨⟨Z599,(R Z4167 u63 63),Z599,Z599⟩,(R u32 Z1494 32),Z2363,Z3559⟩,⟨(R u50 Z860 50),Z1749,Z2692,Z3789⟩,⟨(R u54 (R u6 Z1076 6) 54),Z1958,Z2859,(R Z3977 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4009,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),(R Z2035 u48 48),(R u121 Z2944 121)⟩,⟨⟨Z466,Z4102,Z466,Z466⟩,(R Z1370 u123 123),(R u112 Z2262 112),Z3375⟩,⟨(R u70 Z661 70),(R u32 Z1536 32),(R u112 (R Z2484 u111 111) 112),Z3614⟩,⟨Z931,(R (R Z1824 u44 44) u52 52),(R u54 Z2757 54),Z3860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4029,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1210 u96 96),(R u57 Z2083 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R Z4122 u63 63),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1423 u96 96),(R Z2299 u61 61),Z3427⟩,⟨(R u7 Z701 7),(R u32 Z1589 32),(R u50 Z2551 50),Z3696⟩,⟨Z988,Z1851,Z2812,Z3903⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4049,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u81 Z1260 81) 121),Z2161,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,(R Z1479 u125 125),Z2339,Z3505⟩,⟨(R u112 Z772 112),Z1704,(R Z2642 u123 123),Z3750⟩,⟨Z1039,(R u54 (R u6 Z1915 6) 54),Z2843,Z3945⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4071,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1319 u122 122),(R (R Z2219 u111 111) u123 123),Z3320⟩,⟨Z616,Z1500,(R u112 Z2368 112),Z3568⟩,⟨(R u81 Z873 81),Z1757,(R Z2696 u114 114),Z3818⟩,⟨(R u70 Z1091 70),(R u7 Z1973 7),Z2890,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4013 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R u112 Z2051 112),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4108,Z474,Z474⟩,(R Z1374 u123 123),(R u112 Z2266 112),Z3382⟩,⟨(R u70 Z670 70),Z1546,Z2488,Z3620⟩,⟨(R u81 Z939 81),Z1831,(R u54 Z2761 54),Z3864⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4033,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1220 57),(R (R Z2112 u73 73) u97 97),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z527,Z4128,Z527,Z527⟩,Z1433,Z2309,Z3439⟩,⟨Z709,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2610,Z3712⟩,⟨Z998,Z1869,(R Z2830 u63 63),Z3911⟩⟩,⟨⟨⟨Z315,Z4054,Z315,Z315⟩,Z1277,(R Z2167 u122 122),(R u112 Z3293 112)⟩,⟨⟨Z574,Z4159,Z574,Z574⟩,(R u32 Z1483 32),(R Z2353 u48 48),Z3514⟩,⟨(R u81 (R u65 Z824 65) 81),Z1715,Z2678,Z3763⟩,⟨(R u81 Z1048 81),(R u54 (R u6 Z1924 6) 54),Z2847,Z3957⟩⟩,⟨⟨⟨Z424,Z4075,Z424,Z424⟩,Z1334,(R u112 Z2250 112),Z3327⟩,⟨(R (R Z631 u69 69) u73 73),Z1514,Z2374,Z3574⟩,⟨Z898,Z1777,(R u54 Z2704 54),Z3825⟩,⟨(R Z1105 u118 118),Z1979,(R Z2906 u118 118),Z3992⟩⟩⟩,⟨⟨⟨⟨Z162,Z4018,Z162,Z162⟩,(R u32 Z1168 32),(R u57 Z2067 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z484,(R Z4112 u63 63),Z484,Z484⟩,Z1409,Z2273,Z3388⟩,⟨(R u70 Z677 70),Z1573,(R u57 Z2499 57),Z3653⟩,⟨Z952,Z1838,(R u54 (R u50 Z2766 50) 54),Z3874⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4038,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1232 57),Z2135,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4134,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1453 u61 61),(R (R Z2325 u111 111) u125 125),Z3469⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨Z1003,Z1880,Z2834,Z3921⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4060,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1293 u28 28) u58 58),Z2181,Z3301⟩,⟨⟨Z579,Z4163,Z579,Z579⟩,Z1488,(R u112 Z2359 112),Z3522⟩,⟨(R u81 (R u65 Z834 65) 81),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2682,Z3780⟩,⟨(R u6 Z1063 6),(R u70 Z1944 70),Z2854,Z3969⟩⟩,⟨⟨⟨Z434,Z4080,Z434,Z434⟩,(R (R Z1345 u28 28) u59 59),(R u112 Z2254 112),Z3335⟩,⟨(R u6 Z641 6),Z1526,(R (R Z2406 u48 48) u63 63),Z3579⟩,⟨Z916,(R (R Z1794 u67 67) u97 97),(R (R Z2747 u118 118) u125 125),Z3835⟩,⟨(R u7 Z1120 7),(R u71 Z1997 71),Z2910,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4006,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1130 7),Z2017,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z446,Z4087,Z446,Z446⟩,Z1353,Z2259,Z3353⟩,⟨(R u6 Z650 6),(R Z1533 u96 96),(R u112 Z2479 112),Z3606⟩,⟨(R u81 Z926 81),Z1803,(R u54 (R u50 Z2754 50) 54),Z3854⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4026,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1186,(R u57 Z2078 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z507,Z4119,Z507,Z507⟩,Z1417,Z2289,Z3415⟩,⟨(R u7 Z694 7),(R Z1581 u96 96),(R u121 (R u81 Z2532 81) 121),Z3670⟩,⟨(R (R Z977 u28 28) u52 52),Z1847,(R u54 Z2777 54),Z3895⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4046,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 (R u81 Z1251 81) 121),(R (R Z2143 u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z557,(R Z4139 u63 63),Z557,Z557⟩,Z1468,Z2335,Z3498⟩,⟨(R u32 Z745 32),Z1695,Z2627,Z3735⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R Z1901 u69 69) u97 97),Z2839,Z3935⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4066,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1312,(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨(R Z601 u5 5),(R u32 Z1496 32),Z2365,Z3563⟩,⟨(R u50 Z863 50),Z1751,Z2693,Z3792⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u7 Z1965 7),(R u54 Z2862 54),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4010,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R u112 Z2042 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4103,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1371 u123 123),Z2263,Z3376⟩,⟨(R u70 Z664 70),(R u32 Z1537 32),(R u112 (R Z2485 u111 111) 112),Z3615⟩,⟨Z933,(R (R Z1825 u44 44) u52 52),(R u54 (R u50 Z2758 50) 54),Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4030,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1213 u96 96),(R u121 Z2093 121),(R Z3103 u123 123)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4123,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1426 u96 96),(R Z2301 u61 61),Z3433⟩,⟨(R u7 Z703 7),(R u32 Z1595 32),(R u54 (R u50 Z2560 50) 54),Z3707⟩,⟨Z990,Z1852,Z2813,Z3905⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4051,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,(R Z2164 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z566,Z4156,Z566,Z566⟩,(R Z1480 u125 125),Z2346,Z3508⟩,⟨(R u112 Z778 112),(R u50 Z1705 50),(R Z2644 u123 123),Z3754⟩,⟨(R u81 Z1041 81),(R u6 Z1918 6),Z2844,Z3949⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4072,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1320 u122 122),(R Z2220 u123 123),Z3321⟩,⟨Z622,Z1506,(R u112 Z2369 112),Z3569⟩,⟨(R u81 Z876 81),Z1758,(R Z2697 u114 114),Z3820⟩,⟨(R u70 Z1095 70),(R u7 Z1976 7),Z2891,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4014 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u112 Z2054 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,Z1403,(R u112 Z2267 112),Z3384⟩,⟨(R u70 Z673 70),(R Z1560 u63 63),(R u57 (R u50 Z2490 50) 57),Z3623⟩,⟨Z942,Z1833,(R u54 Z2762 54),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4034,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),Z2117,Z3200⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,Z1449,Z2311,Z3441⟩,⟨(R u71 Z714 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2613,Z3713⟩,⟨Z1000,(R Z1874 u5 5),(R Z2831 u63 63),Z3915⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4057,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,(R Z2168 u122 122),Z3295⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,(R u32 Z1484 32),(R u112 Z2356 112),Z3515⟩,⟨(R u81 (R u65 Z828 65) 81),Z1730,Z2679,Z3775⟩,⟨(R Z1054 u69 69),(R u54 (R u6 Z1925 6) 54),Z2849,Z3959⟩⟩,⟨⟨⟨Z425,(R Z4076 u63 63),Z425,Z425⟩,Z1336,Z2251,Z3328⟩,⟨Z633,Z1516,Z2380,Z3575⟩,⟨Z903,Z1778,(R Z2726 u61 61),Z3829⟩,⟨(R u7 Z1113 7),(R u71 Z1988 71),(R Z2907 u118 118),Z3993⟩⟩⟩,⟨⟨⟨⟨Z164,Z4020,Z164,Z164⟩,(R u32 Z1172 32),(R u57 Z2070 57),Z3095⟩,⟨⟨Z490,Z4113,Z490,Z490⟩,Z1410,Z2276,Z3390⟩,⟨(R u70 Z679 70),Z1575,(R u57 Z2502 57),Z3656⟩,⟨Z954,Z1839,(R u54 Z2767 54),Z3875⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4039,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),(R (R Z2138 u44 44) u58 58),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4135,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1454 u61 61),(R (R Z2326 u111 111) u125 125),Z3470⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨Z1004,Z1881,Z2835,Z3927⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4061,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1295 u28 28) u58 58),Z2185,(R u112 Z3302 112)⟩,⟨⟨Z580,(R Z4164 u63 63),Z580,Z580⟩,Z1490,Z2360,Z3524⟩,⟨(R u81 Z840 81),(R (R Z1745 u66 66) u114 114),Z2683,Z3783⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u70 Z1946 70),Z2855,Z3971⟩⟩,⟨⟨⟨Z437,Z4081,Z437,Z437⟩,(R (R Z1346 u28 28) u59 59),(R u112 Z2255 112),Z3337⟩,⟨(R u6 Z642 6),(R Z1528 u96 96),(R (R Z2407 u48 48) u63 63),Z3589⟩,⟨(R Z919 u17 17),(R (R Z1795 u67 67) u97 97),(R (R Z2748 u118 118) u125 125),Z3837⟩,⟨(R u7 Z1122 7),(R u71 Z2000 71),(R Z2911 u118 118),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4007,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),Z2023,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,Z1354,(R u112 Z2260 112),Z3372⟩,⟨(R u6 Z651 6),Z1534,(R u112 (R Z2482 u111 111) 112),Z3611⟩,⟨(R u81 Z928 81),(R (R Z1820 u44 44) u52 52),(R u54 Z2755 54),Z3858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4027,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R u57 Z2080 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z510,Z4120,Z510,Z510⟩,Z1421,Z2294,Z3417⟩,⟨(R u7 Z695 7),(R Z1584 u96 96),(R u54 (R u50 Z2547 50) 54),Z3682⟩,⟨Z982,Z1848,Z2806,Z3899⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4047 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1255 121),Z2150,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z559,Z4153,Z559,Z559⟩,(R Z1476 u125 125),Z2336,Z3500⟩,⟨(R u32 Z751 32),(R u50 Z1696 50),Z2630,Z3746⟩,⟨(R u81 Z1035 81),(R (R Z1904 u69 69) u97 97),Z2840,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4067,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1317 u122 122),Z2198,Z3318⟩,⟨(R Z602 u5 5),(R u32 Z1497 32),(R u112 Z2366 112),Z3564⟩,⟨(R Z866 u17 17),Z1752,(R Z2694 u114 114),Z3803⟩,⟨(R u70 Z1086 70),(R u7 Z1967 7),(R u54 Z2863 54),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u112 Z2045 112),Z3052⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4104,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1372 u123 123),Z2264,Z3378⟩,⟨(R u70 Z667 70),(R u32 Z1539 32),(R u112 (R Z2486 u111 111) 112),Z3616⟩,⟨(R u81 Z935 81),Z1828,(R u54 (R u50 Z2759 50) 54),Z3862⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4031 u63 63),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1214 u96 96),(R u121 Z2096 121),Z3158⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4126,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R Z1427 u96 96),(R Z2302 u61 61),Z3436⟩,⟨(R u7 Z704 7),(R u32 Z1601 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3708⟩,⟨Z992,Z1860,Z2818,Z3907⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4052,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1274,Z2165,Z3291⟩,⟨⟨Z569,(R Z4157 u63 63),Z569,Z569⟩,Z1481,Z2348,Z3509⟩,⟨(R Z786 u96 96),(R u50 Z1707 50),(R Z2645 u123 123),Z3756⟩,⟨(R u81 Z1043 81),(R u6 Z1920 6),Z2845,Z3951⟩⟩,⟨⟨⟨Z391,Z4073,Z391,Z391⟩,(R Z1321 u122 122),(R (R Z2221 u111 111) u123 123),Z3323⟩,⟨(R (R Z627 u69 69) u73 73),Z1512,(R u112 Z2371 112),Z3570⟩,⟨Z882,Z1760,(R Z2699 u114 114),Z3823⟩,⟨(R u70 Z1097 70),(R u7 Z1977 7),Z2902,Z3988⟩⟩⟩,⟨⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z1158,Z2060,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z480,Z4110,Z480,Z480⟩,Z1404,(R u112 Z2268 112),Z3385⟩,⟨(R u70 Z674 70),Z1571,(R u57 (R u50 Z2493 50) 57),Z3629⟩,⟨(R Z949 u67 67),Z1834,(R u54 (R u50 Z2764 50) 54),Z3868⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4036,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u57 Z1226 57),Z2124,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R Z1450 u61 61),Z2320,Z3446⟩,⟨(R u71 Z717 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨Z1001,(R Z1875 u5 5),(R Z2832 u63 63),Z3917⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4058,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1291 u28 28) u58 58),(R Z2169 u122 122),(R u112 Z3296 112)⟩,⟨⟨Z577,(R Z4161 u63 63),Z577,Z577⟩,(R u32 Z1485 32),(R u112 Z2357 112),Z3517⟩,⟨(R u81 (R u65 Z830 65) 81),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2680,Z3776⟩,⟨Z1057,(R u70 Z1938 70),Z2850,Z3961⟩⟩,⟨⟨⟨Z431,Z4078,Z431,Z431⟩,Z1339,Z2252,Z3331⟩,⟨(R u6 Z635 6),Z1517,Z2393,Z3577⟩,⟨Z905,Z1780,Z2738,Z3830⟩,⟨(R u7 Z1116 7),(R u71 Z1991 71),(R Z2908 u118 118),Z3994⟩⟩⟩,⟨⟨⟨⟨Z187,Z4021,Z187,Z187⟩,(R u32 Z1174 32),(R u57 Z2072 57),Z3096⟩,⟨⟨Z493,Z4114,Z493,Z493⟩,Z1411,Z2280,Z3401⟩,⟨Z686,Z1576,(R u57 Z2505 57),Z3658⟩,⟨(R (R Z973 u28 28) u52 52),Z1842,(R u54 Z2768 54),Z3876⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4042,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1237 u17 17),(R (R Z2140 u44 44) u58 58),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4136,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1457,(R (R Z2328 u111 111) u125 125),Z3472⟩,⟨(R u71 Z729 71),(R u1 Z1653 1),(R Z2620 u59 59),Z3722⟩,⟨Z1013,Z1886,Z2836,Z3929⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4062 u63 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1296,(R (R Z2191 u44 44) u59 59),(R u112 Z3304 112)⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,(R u32 Z1492 32),Z2361,Z3547⟩,⟨Z845,Z1746,Z2690,Z3784⟩,⟨(R u6 Z1069 6),(R u70 Z1949 70),Z2857,Z3973⟩⟩,⟨⟨⟨Z440,Z4084,Z440,Z440⟩,(R (R Z1347 u28 28) u59 59),(R u112 Z2256 112),Z3339⟩,⟨(R u6 Z644 6),(R Z1529 u96 96),(R u112 Z2472 112),Z3591⟩,⟨(R Z921 u17 17),(R (R Z1796 u67 67) u97 97),(R (R Z2750 u118 118) u125 125),Z3839⟩,⟨(R u7 Z1124 7),(R u71 Z2003 71),(R u57 Z2926 57),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4008,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R Z2033 u48 48),(R u121 Z2943 121)⟩,⟨⟨Z463,(R Z4089 u63 63),Z463,Z463⟩,Z1369,(R u112 Z2261 112),Z3373⟩,⟨(R u6 Z653 6),(R u32 Z1535 32),(R u112 (R Z2483 u111 111) 112),Z3613⟩,⟨Z929,(R (R Z1823 u44 44) u52 52),(R u54 Z2756 54),Z3859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4028,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1202,(R u57 Z2081 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R Z1422 u96 96),(R Z2297 u61 61),Z3422⟩,⟨(R u7 Z697 7),(R Z1585 u96 96),(R u54 (R u50 Z2548 50) 54),Z3690⟩,⟨Z986,Z1850,Z2807,Z3900⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4048,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u81 Z1257 81) 121),Z2156,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z564,Z4154,Z564,Z564⟩,(R Z1477 u125 125),Z2337,Z3501⟩,⟨(R Z761 u48 48),(R u50 Z1701 50),(R Z2641 u123 123),Z3749⟩,⟨(R u81 Z1037 81),Z1905,Z2841,Z3940⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4068,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1318 u122 122),(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨Z610,Z1499,(R u112 Z2367 112),Z3566⟩,⟨(R u81 Z872 81),Z1754,(R Z2695 u114 114),Z3817⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),(R (R Z2884 u52 52) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R u112 Z2048 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4107,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1373 u123 123),Z2265,Z3380⟩,⟨(R u70 Z668 70),(R u32 Z1540 32),(R u112 Z2487 112),Z3619⟩,⟨(R u81 Z937 81),Z1829,(R u54 (R u50 Z2760 50) 54),Z3863⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4032,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1216,(R u121 Z2102 121),(R u54 Z3178 54)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4127,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1428,Z2307,Z3437⟩,⟨(R u7 Z706 7),(R u32 (R Z1608 u28 28) 32),Z2594,Z3710⟩,⟨Z994,Z1863,Z2819,Z3909⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4053,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1275,(R Z2166 u122 122),Z3292⟩,⟨⟨Z570,Z4158,Z570,Z570⟩,(R u32 Z1482 32),(R Z2351 u48 48),Z3512⟩,⟨(R u81 (R u65 Z821 65) 81),(R u50 Z1710 50),(R Z2646 u123 123),Z3757⟩,⟨Z1045,(R u54 (R u6 Z1921 6) 54),Z2846,Z3955⟩⟩,⟨⟨⟨Z421,Z4074,Z421,Z421⟩,Z1322,(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨(R (R Z628 u69 69) u73 73),Z1513,Z2372,Z3572⟩,⟨(R (R Z897 u66 66) u114 114),Z1763,Z2700,Z3824⟩,⟨(R u70 Z1100 70),(R u7 Z1978 7),Z2903,Z3991⟩⟩⟩,⟨⟨⟨⟨Z161,Z4017,Z161,Z161⟩,Z1163,Z2064,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z481,Z4111,Z481,Z481⟩,Z1405,Z2269,Z3386⟩,⟨(R u70 Z676 70),Z1572,(R u57 (R u50 Z2496 50) 57),Z3635⟩,⟨Z951,Z1837,(R u54 (R u50 Z2765 50) 54),Z3873⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4037,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1229 57),Z2126,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z538,(R Z4131 u63 63),Z538,Z538⟩,(R Z1451 u61 61),(R (R Z2323 u111 111) u125 125),Z3467⟩,⟨(R u71 Z720 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨Z1002,(R Z1876 u5 5),Z2833,Z3919⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4059,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1292 u28 28) u58 58),Z2170,(R u112 Z3298 112)⟩,⟨⟨Z578,Z4162,Z578,Z578⟩,Z1487,(R u112 Z2358 112),Z3521⟩,⟨(R u81 (R u65 Z832 65) 81),(R (R (R Z1743 u66 66) u97 97) u114 114),Z2681,Z3778⟩,⟨(R u6 Z1060 6),(R u70 Z1940 70),Z2853,Z3967⟩⟩,⟨⟨⟨Z433,Z4079,Z433,Z433⟩,(R (R Z1344 u28 28) u59 59),Z2253,Z3333⟩,⟨(R u6 Z638 6),Z1525,Z2395,Z3578⟩,⟨Z907,Z1789,Z2742,Z3833⟩,⟨(R u7 Z1118 7),(R u71 Z1994 71),(R Z2909 u118 118),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4022,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1178 32),(R u57 Z2074 57),Z3097⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,Z1415,Z2283,Z3412⟩,⟨(R u7 Z688 7),Z1578,(R u121 Z2525 121),Z3661⟩,⟨(R (R Z975 u28 28) u52 52),Z1844,(R u54 (R u50 Z2770 50) 54),Z3879⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4043,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1246 121),(R (R Z2141 u44 44) u58 58),Z3246⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4137,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1460,Z2329,Z3488⟩,⟨(R Z735 u111 111),Z1661,Z2623,Z3724⟩,⟨Z1019,Z1892,Z2837,Z3931⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4063,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1306,(R (R Z2193 u44 44) u59 59),(R u112 Z3307 112)⟩,⟨⟨Z596,(R Z4166 u63 63),Z596,Z596⟩,(R u32 Z1493 32),Z2362,Z3548⟩,⟨(R u50 Z858 50),Z1748,Z2691,Z3786⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z1952 u118 118),Z2858,Z3975⟩⟩,⟨⟨⟨Z442,Z4085,Z442,Z442⟩,(R Z1348 u59 59),Z2257,Z3341⟩,⟨(R u6 Z647 6),(R Z1530 u96 96),(R u112 Z2473 112),Z3593⟩,⟨(R Z924 u17 17),(R (R Z1798 u67 67) u97 97),(R (R Z2751 u118 118) u125 125),Z3840⟩,⟨(R u7 Z1127 7),(R Z2005 u111 111),(R u57 Z2927 57),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
